import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2705829 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138553901154406) (lf 57349) (lf 57349)) (lf 3154436111) (lf 4058707078566841466894) (lf 1859763)) (node (lf 3154255887) (lf 855784546461073558) (lf 1794139) (lf 9445881521099734106302)) (node (lf 51131384569883) (lf 69823216672815) (lf 123710025162959) (lf 3342663)) (node (lf 30239321546759) (lf 12027664488512367419398) (lf 9076870067985174806694) (lf 123156577386536))) (node (node (lf 13221568645) (lf 35737416622121) (lf 12396576851988690042896) (lf 16443547861)) (node (lf 1812127763) (lf 1548349) (lf 68725718605909) (lf 3252619)) (node (lf 423372451980984342) (lf 35738221944865) (lf 123710025212065) (lf 3342685)) (node (lf 819750800968704134) (lf 44535120453701) (lf 128108541542568) (lf 116560447045686))) (node (node (lf 11208351879) (lf 1466419) (lf 6107619411) (lf 17114833147)) (node (lf 1745029) (lf 95509714830349899919622172) (lf 123709890977949) (lf 3162407)) (node (lf 15100813469) (lf 1153027620231053472) (lf 55531981545509) (lf 3219847)) (node (lf 1044931881915957384) (lf 745551) (lf 1648378493358686254) (lf 139650862661696))) (node (node (lf 9731907717) (lf 522450545680990244) (lf 1098999269653364932) (lf 9445872513900345131228)) (node (lf 14429642887) (lf 7084401006900703232156) (lf 6510338139) (lf 3326259)) (node (lf 10773132750418941878276) (lf 125908377215173) (lf 61029942616135) (lf 98966515908636)) (node (lf 7315365933) (lf 15906513101) (lf 811059) (lf 123159664394326)))) (node (node (node (node (lf 1106053) (lf 139654889193596) (lf 1106053) (lf 1106053)) (lf 4058562945784431820814) (lf 14027448463) (lf 958565)) (node (lf 113809185431687) (lf 1107989974220062870) (lf 6241869851) (lf 9408965512754617893054)) (node (lf 10805813403) (lf 140200686117051) (lf 140202699579599) (lf 3260747)) (node (lf 56628540137479) (lf 127007486189767) (lf 57731273498665) (lf 100067638165556))) (node (node (lf 1351813) (lf 35737416605713) (lf 123709085573265) (lf 17114783959)) (node (lf 1269907) (lf 33539064504349) (lf 53332555767837) (lf 3350935)) (node (lf 2214830097) (lf 292768064666468384) (lf 1013431976714698912) (lf 3342691)) (node (lf 26940786663461) (lf 3837283095438648967176) (lf 68726792429645) (lf 126456051843126))) (node (node (lf 13356032135) (lf 3959873587) (lf 14698586323) (lf 17114816699)) (node (lf 954862087519223940) (lf 139101174472891) (lf 139103322218709) (lf 3326247)) (node (lf 15100813457) (lf 55530505183301) (lf 4280113054993776934948) (lf 85771570872336)) (node (lf 483375) (lf 1794255) (lf 140203773255855) (lf 125357748158536))) (node (node (lf 110512261111941) (lf 12685058213) (lf 52232641372183) (lf 9335178535360133824700)) (node (lf 963870385950048390) (lf 4362592315) (lf 69825498701903) (lf 3309885)) (node (lf 95119098552453) (lf 125908377182341) (lf 61029808136231) (lf 116558702215196)) (node (lf 15906250925) (lf 15906611405) (lf 2056437) (lf 138552827412566)))) (node (node (node (lf 1089541) (lf 16040468655) (lf 16040845519) (lf 8389566549)) (node (lf 1187857) (lf 8254890043) (lf 14967070931) (lf 141304224555201)) (node (lf 14832345229) (lf 140200551866551) (lf 1843297) (lf 3211601)) (node (lf 100617059377319) (lf 127007083520135) (lf 7047258153) (lf 123157382692916))) (node (node (lf 4764803079) (lf 97318524493969) (lf 123709085524113) (lf 16577650871)) (node (lf 1286291) (lf 68723839311925) (lf 68725718556749) (lf 3326217)) (node (lf 6509830161) (lf 141300197744817) (lf 1153045214430625952) (lf 3342701)) (node (lf 468396903785332744) (lf 114912455614601) (lf 139104127590605) (lf 109964048269376))) (node (node (lf 40134925950981) (lf 12282405043) (lf 981902380739747986) (lf 68726792364093)) (node (lf 47832446984211) (lf 106115557138589) (lf 139103053717709) (lf 3260715)) (node (lf 1351717) (lf 55530236715013) (lf 130307497435301) (lf 116557896908816)) (node (lf 1532079) (lf 6241787981) (lf 1007733) (lf 139651399532616))) (node (node (lf 7379454313395251101828) (lf 30239992635415) (lf 51682885550102) (lf 69826438225983)) (node (lf 10738647176) (lf 69823350956087) (lf 6376087639) (lf 3227973)) (node (lf 125906229502117) (lf 1630279) (lf 495453140528185382) (lf 126454307012636)) (node (lf 15906349229) (lf 5436465223) (lf 2056439) (lf 1835104)))) (node (node (node (lf 4630814725) (lf 12819226767) (lf 53331750412361) (lf 7852433461)) (node (lf 7674638247921714299016) (lf 4501284810151336230938) (lf 1810525) (lf 3162371)) (node (lf 6375612439) (lf 1581121) (lf 53332622934048) (lf 3195229)) (node (lf 127005875314855) (lf 963883583378350214) (lf 128108608659625) (lf 138550545711156))) (node (node (lf 9597689991) (lf 106114751766673) (lf 1728595) (lf 8389615675)) (node (lf 1286277) (lf 33538661785629) (lf 105180088500219139439820828) (lf 3178789)) (node (lf 53330676293661) (lf 869299194305052832) (lf 15504023779) (lf 3309935)) (node (lf 128104447402121) (lf 1044945627757707400) (lf 138554371571884) (lf 125357211287616))) (node (node (lf 92918464454791) (lf 837769598330101906) (lf 63777379336260) (lf 563017030879117372)) (node (lf 47832446984199) (lf 139101174472861) (lf 9298167940976811278492) (lf 3211569)) (node (lf 55528894308389) (lf 11953940565911115702276) (lf 9003056068993060733092) (lf 1179664)) (node (lf 4094042157) (lf 7315628109) (lf 1007715) (lf 126458065109076))) (node (node (lf 112710479126669) (lf 30239925518358) (lf 1108007568553951382) (lf 69826371108926)) (node (lf 10404369013426366930962) (lf 4228341815) (lf 8523604055) (lf 3162439)) (node (lf 1368103) (lf 47833655336967) (lf 9076870068535266394278) (lf 98967321215016)) (node (lf 3288719399) (lf 7449731143) (lf 2056419) (lf 1867876))))) (node (node (node (node (node (lf 155653) (lf 139653412798566) (lf 155653) (lf 155653)) (lf 7449468967) (lf 14027448519) (lf 1728691)) (node (lf 5301739535) (lf 1107989974220161190) (lf 6376104027) (lf 9445881521099733975230)) (node (lf 51131384602653) (lf 8523341879) (lf 140202833862871) (lf 3162443)) (node (lf 56628540153895) (lf 12027736546106405347334) (lf 1908841) (lf 1376296))) (node (node (lf 1155205) (lf 26941189333009) (lf 12396644407632502292496) (lf 16443547829)) (node (lf 3422740499) (lf 35738222026805) (lf 51133398294557) (lf 3260675)) (node (lf 423372451980984334) (lf 292768064666468384) (lf 123710025113761) (lf 3318163)) (node (lf 1035923583082487942) (lf 40136939708425) (lf 128108541313192) (lf 117659958689846))) (node (node (lf 13355835527) (lf 3691421747) (lf 5839151123) (lf 16980599003)) (node (lf 1745077) (lf 95509714816837451367415836) (lf 139103053766869) (lf 3211559)) (node (lf 106113677893777) (lf 1153027620096835744) (lf 59930162274341) (lf 3277179)) (node (lf 1044931881915941000) (lf 181425459019852) (lf 1648386740299874350) (lf 116561655005256))) (node (node (lf 92918464454789) (lf 63775701377074) (lf 1761367) (lf 9445872513900345131196)) (node (lf 14429905047) (lf 9298010295745849426076) (lf 53332690001999) (lf 3178813)) (node (lf 10773348923201055662084) (lf 125907571875973) (lf 61029808365639) (lf 100066027552796)) (node (lf 11879686309) (lf 14027432077) (lf 679987) (lf 125358687682646)))) (node (node (node (lf 1204357) (lf 11879702695) (lf 14966972615) (lf 958549)) (node (lf 113811198713999) (lf 9076653868811560468630) (lf 6376087635) (lf 141304359002337)) (node (lf 103914654638235) (lf 106115691372719) (lf 1008928926708973774) (lf 3293515)) (node (lf 10846928735012546469894) (lf 113812943986823) (lf 7047274569) (lf 105565196386356))) (node (node (lf 1613957) (lf 35737416572945) (lf 123709085556937) (lf 17114783927)) (node (lf 1466515) (lf 68723570860085) (lf 68725987057741) (lf 3178761)) (node (lf 4362346525) (lf 35738289045536) (lf 1153045214564941984) (lf 3178861)) (node (lf 22542605918217) (lf 468414498119122952) (lf 68726792429613) (lf 1490998))) (node (node (lf 7305658333200028598407) (lf 3691405331) (lf 14295916691) (lf 2072701)) (node (lf 1237015) (lf 139100906021045) (lf 139103322218701) (lf 3162411)) (node (lf 15101075617) (lf 42336097181701) (lf 4280131071041755185188) (lf 92368640737296)) (node (lf 163831125229612) (lf 14631420108) (lf 139654017630414) (lf 126457259802696))) (node (node (lf 11342585993) (lf 1098981675319574692) (lf 51682885648454) (lf 9445872510601273245884)) (node (lf 1319063) (lf 69823350956091) (lf 6510338127) (lf 3326269)) (node (lf 125905692598437) (lf 954875284611965060) (lf 495453140528414790) (lf 117658213859356)) (node (lf 11611185293) (lf 14832738445) (lf 2007267) (lf 139652339056726)))) (node (node (node (lf 2483101701) (lf 12819226791) (lf 14966972559) (lf 8389566517)) (node (lf 26940249612297) (lf 4228341811) (lf 16846151899) (lf 141304291885280)) (node (lf 8117414157133615939724) (lf 140200551833775) (lf 53332690051153) (lf 3293521)) (node (lf 96218610196615) (lf 127008023109831) (lf 57731139051561) (lf 125356405981236))) (node (node (lf 2617434119) (lf 106114751783057) (lf 1008921229322191048) (lf 2056315)) (node (lf 1482899) (lf 35738221912093) (lf 51132995575837) (lf 3293455)) (node (lf 6510092321) (lf 141300197744801) (lf 1859683) (lf 3211631)) (node (lf 468400752277372936) (lf 1044949476249747652) (lf 139104127590573) (lf 116561118134336))) (node (node (lf 40134926016521) (lf 12550840499) (lf 1744981) (lf 563017031416119388)) (node (lf 3691175943) (lf 139101174472885) (lf 139103053717661) (lf 3309867)) (node (lf 29140078370853) (lf 55531042086981) (lf 9003074085041039229124) (lf 123154966773776)) (node (lf 12483674284) (lf 7315529805) (lf 958563) (lf 117661971955796))) (node (node (lf 86321394720901) (lf 34638307581975) (lf 122609976533143) (lf 69827176546398)) (node (lf 1946378259) (lf 4362592303) (lf 8523604059) (lf 3260741)) (node (lf 810742502202318980) (lf 47834058006599) (lf 131407277777095) (lf 1277980)) (node (lf 15906218125) (lf 6376005711) (lf 2023651) (lf 138553498501216)))) (node (node (node (lf 9463472261) (lf 16040583343) (lf 53331750412305) (lf 16980549861)) (node (lf 7674638256168252850316) (lf 12819341499) (lf 53332555817045) (lf 3187075)) (node (lf 6375858209) (lf 35738356260913) (lf 436900847076114464) (lf 3244381)) (node (lf 127004935774343) (lf 1035941177416278150) (lf 128108608430249) (lf 139650057355316))) (node (node (lf 10134560903) (lf 106114751733905) (lf 5839167571) (lf 8523833435)) (node (lf 1482909) (lf 68723570810925) (lf 105181121531399715726917660) (lf 3227941)) (node (lf 53330676293649) (lf 1153027620231151792) (lf 15436906723) (lf 3342703)) (node (lf 792726454291169416) (lf 1044949476249747592) (lf 1957999) (lf 126456722931776))) (node (node (lf 11342520455) (lf 1482805) (lf 63777849122884) (lf 563013732344234044)) (node (lf 12282159251) (lf 139100905971885) (lf 1826911) (lf 3244337)) (node (lf 55528088969221) (lf 117111747322053) (lf 9003074083391570215076) (lf 138548129792016)) (node (lf 7315267629) (lf 7315496973) (lf 1007699) (lf 1736788))) (node (node (lf 112711552868493) (lf 34088551759894) (lf 1108003719927611542) (lf 141304358756543)) (node (lf 102265051635858) (lf 69823216705591) (lf 8523604047) (lf 3211591)) (node (lf 30239724216359) (lf 56629748359175) (lf 8781695141208057757862) (lf 100066832859176)) (node (lf 4228259887) (lf 5302181903) (lf 2056403) (lf 138553766936676))))) (node (node (node (node (node (lf 155655) (lf 2064508) (lf 155655) (lf 155655)) (lf 4228243471) (lf 14966989007) (lf 9224480056518695862450)) (node (lf 9961593105863934074886) (lf 1107989974220161174) (lf 6241869907) (lf 9445881521099197104318)) (node (lf 270233571774644236) (lf 8523341871) (lf 140202833862863) (lf 3195211)) (node (lf 56627600613383) (lf 12027736550504854511622) (lf 7047274597) (lf 138549740404776))) (node (node (lf 11074117765) (lf 35737416622097) (lf 123709085573321) (lf 16443416757)) (node (lf 369322658980085779) (lf 35738222026781) (lf 53332555767885) (lf 3293443)) (node (lf 423372451980951566) (lf 35738289143856) (lf 141302345490593) (lf 3162467)) (node (lf 1035927981531652230) (lf 44535120453641) (lf 128108407095464) (lf 123157516910646))) (node (node (lf 11208417415) (lf 3959857203) (lf 12470404365078758055954) (lf 16980598971)) (node (lf 12147990661) (lf 106115557187765) (lf 139103053766813) (lf 3227943)) (node (lf 123708011454621) (lf 1613893) (lf 4280131071041755430980) (lf 3309947)) (node (lf 385069) (lf 1695949) (lf 140203773452495) (lf 117661166649416))) (node (node (lf 11342520453) (lf 63775231590436) (lf 52232641470535) (lf 9445872513900345000124)) (node (lf 118209782145171) (lf 1564735) (lf 69825498701911) (lf 3195197)) (node (lf 10773348927599370608644) (lf 125908377247941) (lf 61029808365607) (lf 105563585773596)) (node (lf 12685025453) (lf 15906480325) (lf 549502932790951986) (lf 126458199326806)))) (node (node (node (lf 1204359) (lf 12819243183) (lf 16040714439) (lf 958517)) (node (lf 113261375783055) (lf 4228358203) (lf 4501428942933745877018) (lf 141304359002305)) (node (lf 12684894365) (lf 140200686117047) (lf 1144037465621479630) (lf 3342667)) (node (lf 10847144907794660253702) (lf 127008023060679) (lf 7047274537) (lf 109963242962996))) (node (node (lf 1105927) (lf 11215841098488869093392) (lf 114912724066449) (lf 16577781975)) (node (lf 10403111059) (lf 35738221977645) (lf 53332555702301) (lf 3227913)) (node (lf 6509830173) (lf 35738154827808) (lf 9445746397716005126304) (lf 3195245)) (node (lf 26940786663433) (lf 468418346611163144) (lf 1639370194458083372) (lf 138550679928886))) (node (node (lf 1122313) (lf 3959840787) (lf 14698602707) (lf 68727732019293)) (node (lf 3691175955) (lf 139100906021021) (lf 123709890863261) (lf 3195179)) (node (lf 123708011454609) (lf 55531042054213) (lf 130307766132933) (lf 100065222246416)) (node (lf 1433773) (lf 1679437) (lf 131407076245678) (lf 1638472))) (node (node (lf 13490069641) (lf 1499191) (lf 51682885648406) (lf 2089087)) (node (lf 1237129) (lf 35738356211759) (lf 8523620447) (lf 3350935)) (node (lf 125906229469349) (lf 1026932878649892996) (lf 495453140528414758) (lf 123155772080156)) (node (lf 15906218149) (lf 8707854109071898083468) (lf 2007251) (lf 125359358771296)))) (node (node (node (lf 4630585349) (lf 11745419407) (lf 16040714383) (lf 7852564565)) (node (lf 6493974569610265067656) (lf 8254906427) (lf 14698569883) (lf 141304291655872)) (node (lf 4228128795) (lf 864796144299327662) (lf 53332690051105) (lf 3227987)) (node (lf 127005338443943) (lf 118211393151111) (lf 7047028777) (lf 126455917625396))) (node (node (lf 4764917767) (lf 106114751766697) (lf 941365585509941392) (lf 8523849851)) (node (lf 1745043) (lf 68723839311917) (lf 68725718556701) (lf 3326223)) (node (lf 35736342732817) (lf 141300197728433) (lf 6913040483) (lf 3244399)) (node (lf 468400752277356552) (lf 936859236700815496) (lf 139104127393965) (lf 117660629778496))) (node (node (lf 9740205138888510980100) (lf 12550856883) (lf 522468140014780484) (lf 563017031416119356)) (node (lf 5838659591) (lf 106115557073053) (lf 139103053652125) (lf 3326251)) (node (lf 55528357437477) (lf 55531042021381) (lf 9003074085041039229092) (lf 125353990062096)) (node (lf 1417261) (lf 6241755205) (lf 958547) (lf 123159530176596))) (node (node (lf 95117487743109) (lf 34088551858214) (lf 1108007568553951430) (lf 69827176546366)) (node (lf 3959660571) (lf 69823350956079) (lf 69825364418639) (lf 3293509)) (node (lf 1026915284316102788) (lf 56630151028807) (lf 131407277777063) (lf 138548935098396)) (node (lf 8707709976289488437388) (lf 7449747535) (lf 2023635) (lf 139653010145376)))) (node (node (node (lf 1122437) (lf 16040452239) (lf 53331750395977) (lf 16980549845)) (node (lf 7674638256168252850312) (lf 12685107355) (lf 68725987057755) (lf 3195139)) (node (lf 6375858203) (lf 35738356260897) (lf 53332622835744) (lf 3277149)) (node (lf 127005875364007) (lf 1035945575865442438) (lf 128108474212521) (lf 105565330604086))) (node (node (lf 11208302727) (lf 797232803100295312) (lf 6107603027) (lf 8523833403)) (node (lf 1745053) (lf 68723570810909) (lf 123709890978005) (lf 3309861)) (node (lf 10805813393) (lf 1153027620231151776) (lf 1876069) (lf 3252619)) (node (lf 1044931881915957412) (lf 1044949476249731208) (lf 69826438291535) (lf 1572928))) (node (node (lf 13490004103) (lf 33538661834789) (lf 14832804051) (lf 141304224653501)) (node (lf 14429642899) (lf 139100905971869) (lf 53332690034775) (lf 3227955)) (node (lf 55528894341157) (lf 125907840344261) (lf 9003074085041038983332) (lf 139647641436176)) (node (lf 4094009381) (lf 14027432133) (lf 1007667) (lf 138552693194836))) (node (node (lf 918828892453707908) (lf 100617327796375) (lf 1108007568553853078) (lf 140203773386943)) (node (lf 119859250946194) (lf 8523341883) (lf 123710025195735) (lf 3227975)) (node (lf 25841275035655) (lf 56630687948871) (lf 9076843046387410583718) (lf 105564391079976)) (node (lf 7449485359) (lf 7449862223) (lf 2056371) (lf 139653278580836))))) (node (node (node (node (node (lf 141838207991812) (lf 2080894) (lf 141838207991812) (lf 141838207991812)) (lf 7449600047) (lf 16040730831) (lf 1024117)) (node (lf 96216999387271) (lf 1107986125593821334) (lf 8255152219) (lf 9445881518900173848766)) (node (lf 3394471143134332141580) (lf 106115691405495) (lf 140202699612375) (lf 3244363)) (node (lf 56628540203047) (lf 118211393167559) (lf 57731273498697) (lf 139649252048936))) (node (node (lf 13221601413) (lf 35737416605737) (lf 114912858284177) (lf 17114783975)) (node (lf 1237139) (lf 68723839311931) (lf 68725987057749) (lf 3326211)) (node (lf 1318945) (lf 35738289143840) (lf 1153045214564942032) (lf 3309923)) (node (lf 1384489) (lf 468418346611163204) (lf 1941613) (lf 125356540198966))) (node (node (lf 13355901063) (lf 3557187603) (lf 14430150867) (lf 17114816731)) (node (lf 14295670941) (lf 106115557187741) (lf 123709890928845) (lf 3309863)) (node (lf 12953329809) (lf 46734412161093) (lf 4280131071041755430948) (lf 3342715)) (node (lf 483373) (lf 1794253) (lf 140203773452463) (lf 123158724870216))) (node (node (lf 13490004101) (lf 63775701377060) (lf 52232641470487) (lf 9445872513899808129212)) (node (lf 118209782145159) (lf 35738356244535) (lf 6510338135) (lf 3277117)) (node (lf 99517413531813) (lf 125907840311429) (lf 56631493189671) (lf 109961632350236)) (node (lf 11879686285) (lf 13758931085) (lf 2023669) (lf 1753174)))) (node (node (node (lf 9798992004) (lf 11879702671) (lf 13893165199) (lf 8389566565)) (node (lf 113261375774854) (lf 4094124083) (lf 14967087323) (lf 141304358772929)) (node (lf 14832378013) (lf 140200686117039) (lf 1144036915530088654) (lf 3178833)) (node (lf 10847144912193109417990) (lf 118210990497927) (lf 7047258185) (lf 116560312827956))) (node (node (lf 1543577607) (lf 106114751783081) (lf 123709085556881) (lf 16577781943)) (node (lf 14161240211) (lf 35738221977629) (lf 68725987057693) (lf 3293449)) (node (lf 4362346513) (lf 106115691421873) (lf 1153045214564843680) (lf 3309933)) (node (lf 468400752277372964) (lf 468418346611146760) (lf 1639378441399271468) (lf 139650191573046))) (node (node (lf 40134925950983) (lf 11289668611578937106450) (lf 14430134419) (lf 68727731888189)) (node (lf 5838659603) (lf 106115557138605) (lf 139103322218653) (lf 3244331)) (node (lf 1008911880453062800) (lf 46734143692805) (lf 128108474179749) (lf 109960827043856)) (node (lf 1532077) (lf 5436448837) (lf 139654017433774) (lf 138551887888456))) (node (node (lf 13490266249) (lf 34638307680279) (lf 47834259308566) (lf 69827243532351)) (node (lf 1319049) (lf 4362592311) (lf 69825364451415) (lf 3178821)) (node (lf 125905424130181) (lf 1026937276964839556) (lf 468430992672604198) (lf 125354795368476)) (node (lf 12684992653) (lf 1695823) (lf 2007219) (lf 126458870415456)))) (node (node (node (lf 4630618117) (lf 16040452263) (lf 1712209) (lf 7852564533)) (node (lf 7674566190327676371080) (lf 3959840795) (lf 9224371956933029675162) (lf 141304157438144)) (node (lf 4228128791) (lf 1144019871287689390) (lf 53332622934096) (lf 3178845)) (node (lf 100616656707719) (lf 127008023044231) (lf 128108608659657) (lf 1474612))) (node (node (lf 4765048839) (lf 97318390276241) (lf 1008921229322190992) (lf 8389615707)) (node (lf 12147990675) (lf 68723839311901) (lf 68725718491165) (lf 3326235)) (node (lf 53328528777233) (lf 141300197728417) (lf 194620404039779) (lf 3285391)) (node (lf 97318121824393) (lf 8560226109437932765320) (lf 130307430383788) (lf 123158187999296))) (node (node (lf 9731907719) (lf 12282388627) (lf 63777849122898) (lf 563017031415988284)) (node (lf 5838921751) (lf 139101174472877) (lf 8265136760400524181660) (lf 3178801)) (node (lf 29139809902597) (lf 11953940561512800755716) (lf 8707908163813707907236) (lf 126453501706256)) (node (lf 3288703013) (lf 7315497029) (lf 958515) (lf 125358553464916))) (node (node (lf 95118293082253) (lf 34088551858198) (lf 999917328870719638) (lf 69827176415294)) (node (lf 6107144219) (lf 8523358271) (lf 6376054863) (lf 3342661)) (node (lf 1026919682631049348) (lf 56630687899719) (lf 9076870068535266394310) (lf 139648446742556)) (node (lf 1433647) (lf 6375989319) (lf 2023603) (lf 126459138850916)))) (node (node (node (lf 11074084997) (lf 1450033) (lf 53331750363153) (lf 16980549813)) (node (lf 7674638256168252833928) (lf 9224227824150620029082) (lf 53332555816989) (lf 3227907)) (node (lf 6375858199) (lf 35738356162593) (lf 53332488618016) (lf 3293533)) (node (lf 127005875298439) (lf 1646665) (lf 128108541542600) (lf 109963377180726))) (node (node (lf 13355786375) (lf 864788446912544912) (lf 5704933395) (lf 13946306041455445753914)) (node (lf 1482885) (lf 95507501207548606221221916) (lf 139103322218715) (lf 3326245)) (node (lf 12953329821) (lf 9445602264933595480224) (lf 59930162520133) (lf 3187075)) (node (lf 1044928033423917192) (lf 647245) (lf 69826438291503) (lf 138551351017536))) (node (node (lf 110512261111943) (lf 32988906012708) (lf 14832804037) (lf 141304224522429)) (node (lf 12282159239) (lf 139100905906333) (lf 69825498701915) (lf 3309875)) (node (lf 55528894275589) (lf 112713432342661) (lf 1892455) (lf 92369446043676)) (node (lf 7315234853) (lf 14832771277) (lf 811091) (lf 139652204838996))) (node (node (lf 1171471) (lf 105015642742935) (lf 9076798001593970114710) (lf 9445881521099734106334)) (node (lf 1286173) (lf 4228309039) (lf 140202833862875) (lf 3293511)) (node (lf 56628003282983) (lf 56630687883271) (lf 9076870068535266164902) (lf 117659019165736)) (node (lf 4228243495) (lf 7449731087) (lf 1859795) (lf 1884262))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x202e09582ef064d 0x11aa406c37708d5 0xa22407c37d09c6 0xa12140c2810bee) (w 0x18d433b428984a2 0x11b2409c3031023 0x176c22a48158876 0xc3c0e948178ca6)) (q (w 0x176c33b43098612 0x206e2cd83b69033 0x199a40ec68f0a61 0x11d2333c66b0bd2) (w 0x9e2335c6290a12 0x11c240fc56f0bc2 0x13b4409482186ee 0x1a0410b828a9047))) (q (q (w 0xb3416f81d30626 0x17ac2ae48258cce 0x5ec13a45578aae 0x1b3c0b181cb0602) (w 0x1a7c34d86a10d72 0x15e22aec0070d32 0xc52413c5f70c02 0x20a633f86850c56)) (q (w 0x20ae2fa85fb0cfd 0x42608480a901f5 0x19dc416c5dd04ed 0x20c62f1846c905f) (w 0x35c419c24304ed 0x18743208660906b 0x20e621d8456906f 0x195a41dc62908f1)))) (q (q (q (w 0x35c237483d8c6a 0x17d423e483f8876 0x14041c3847788ee 0x2106346883688fb) (w 0x15aa421c5f10cc1 0x1a3433248458a6a 0x1d0438248478c82 0x212e32086649093)) (q (w 0x2136169861f108d 0x1992427c68f0a55 0x2146345864105b6 0x1522429c38f0095) (w 0xe342be48558bbe 0x21661c6847a90af 0x99242dc6350ce5 0x176c339485d8486))) (q (q (w 0x116a430c46b10bf 0x218e254845b8c16 0x19d2432c35b08c1 0x190433148678c6a) (w 0x21ae1c7847690d3 0x212a436c2f10ced 0x30c3b4484b8d16 0x8d40e9486f8ec2)) (q (w 0x21ce306885c90e3 0x806102820104e9 0x97a102c2e50655 0x1e3a12fc2670bae) (w 0x1f6a133c61f0c3a 0x21d63cb85d78186 0xf0c36987230e15 0xffc43048778396))))) (q (q (q (q (w 0xe3c00743ff87f6 0x21ee172828490f3 0x187c43ec2d30cc9 0x72c35486d490ff) (w 0x22062f6847a8dab 0xa02441c62b0509 0x10ec22c4885832e 0x2226184833a910f)) (q (w 0x1992445c5e10a91 0x74a446c2dd0c3e 0x2f43c7488f8c8a 0xeea437c86f0176) (w 0x74a448c3b907ba 0x95c007489383c6 0x225e0c88280912b 0x116244cc31103a5))) (q (q (w 0x52c3c5489b9032 0x4fc3db489d8f22 0x1494332489f8282 0x228e2d386669143) (w 0x21aa443c60b110d 0x18ec33b486b89fa 0x17d43018286914b 0x22a63218496914f)) (q (w 0x1162455c62b050d 0x1b4c0e548ad8bc6 0x166c0cd81c08da7 0x22c6267888c915f) (w 0xa1a459c1e3047d 0xc4c45948b5912a 0x22ce14081c1037e 0x209445bc5ef0cc1)))) (q (q (q (w 0x8d40b381c2904b 0x22ee40c846c9173 0x3a45ec631050d 0x1ebc45fc0df01b6) (w 0x4fc16c83429183 0x23160ac825e9187 0x98a463c2f104e9 0x212439948c98bc6)) (q (w 0xcaa424c5c10786 0x190433f48cb85ee 0x233e39e869e919b 0x16e2468c0070d9e) (w 0x16e62a9855903da 0x234e16582db03a5 0xf0c00388cf0e0d 0x23561218260919f))) (q (q (w 0x151a46bc73d0e0d 0x139423548d98bb2 0x23762d8855291b7 0x9d246fc5b10aa9) (w 0xb7c0e948e18486 0x1aa435342cd859a 0x11542ef85448d4f 0x238e12a86048d53)) (q (w 0x194a472c25503a5 0xbc447048e78c6a 0x1864254845691d3 0x1ee41a687b091d7) (w 0x23be21d846a91db 0xcb2324c64903a5 0x87c19648f18562 0x23d61a6845491e7)))))) (q (q (q (q (q (w 0x1a7e350869f000d 0x1e4a350c6110cad 0x1a8247bc78d069a 0x1b5439d48f98562) (w 0x1e9c1a6879e91f7 0x23fe1eb865291fb 0x24060ce88e50509 0x74a481c25104d5)) (q (w 0x23440e54905832a 0x241e0b8890291a3 0x23e415885dd04c5 0x1b3c0e548f98c22) (w 0x24262f082748d9f 0x242e22b85db0ca5 0x74a383c7070785 0x176c32b490d858a))) (q (q (w 0x992488c455121f 0x226a489c619115a 0x16cc2aa489b89b6 0x245e1a28458922b) (w 0x1a48cc5dd0ced 0x146234cc69b0d32 0x32c238469b8952 0x247626d85189237)) (q (w 0x9ea48fc34508a9 0x1904340492185de 0x249625487629247 0x81c2e082eb11f5) (w 0x9e247dc6730cee 0xda42ac49278486 0x24a603b809a86d3 0x24ae13185dd0cad)))) (q (q (q (w 0x1e1a496c2410509 0x1df23bfc77f09ca 0x20e23c3c79d0332 0x10ca497c6190952) (w 0xf8e04e809507c6 0x1462219c2ef11c1 0x111c23c4931825a 0x24d6115832c9267)) (q (w 0x243249bc2bd0ec9 0xbdc33b490d859e 0x12d4350493989f2 0x17842a346a1857a) (w 0x23a49ec2651277 0x13e42384215842a 0x177c2b5493f86ee 0x78c135494188de))) (q (q (w 0x250e0f486630bfa 0x21da4a2c4b508ad 0xc5a07bc0f501ee 0x74a4a3c1cd039e) (w 0xb1c0e949498b8e 0x252e1a0833d03ca 0x253622684fd08e9 0x18c4072844f08f5)) (q (w 0xc342818682929f 0xb540e949518c62 0x185422c4953858e 0x255e3dc88ed12ab) (w 0x195a4acc5350ad9 0x256e3088635096a 0x73c129817504d5 0x11c024828692bb))))) (q (q (q (q (w 0x258620685ce92bf 0x258e2de85bf10ed 0x15e24b2c5df0add 0x84c0d149678a72) (w 0x25ae01e80f092d3 0xa1c142895f12d1 0x204a4b4c0e308f6 0xc2c4a9496d89f2)) (q (w 0x14c24b7c3410686 0x25ce26589718856 0x1602040c08101ed 0x3c24bac5bb06e2) (w 0x82c1a04977803a 0x25ee0ce828292f3 0x25f629a83770add 0x11ba4bfc6071079))) (q (q (w 0xdc42b7498192ca 0x261618381d29307 0x261e315830d0505 0x25424c4c5bb0aed) (w 0x259423549518d1e 0x181c22b498b86ee 0x1f2a4c6c4b50876 0x6824c7c5950b1a)) (q (w 0x686109827f008a 0x26463f383770f99 0x224a4c9c37708dd 0xfc2be4893841a) (w 0x265e3058944932b 0x125a4ccc4db1021 0x13e440a499b81f6 0x17ac300826a933b)))) (q (q (q (w 0x26861088340933f 0xc241a082110d01 0x26961f085309347 0x11da353c6a7000d) (w 0x140c23b49a789fa 0xa84172833c9353 0xc2c4bc82829357 0x26be2c887f8935b)) (q (w 0x1eaa4d8c19f050d 0xc4c44c49b381ae 0x26d610b82829133 0x18ac32083130d02) (w 0xa241098286936f 0x18bc4bd49b984a2 0x26ee317828892f7 0x12c4dec37108d5))) (q (q (w 0x27061c883ba937f 0x3a24e1c5031075 0x1d62005c00b0012 0xadc4ad40e98456) (w 0x27161bb87ba92b7 0xa224e3c20b0501 0x14d42b749c99132 0x273631a89389397)) (q (w 0xa224e4c62b1391 0x234a4e7c30d0c56 0x2524e8c251136e 0x74a4e9c03d0082) (w 0x26224eac2d70592 0x18644a2498986e2 0x7340e882e2928b 0x2754108892285c7))))))) (q (q (q (q (q (q (w 0x27662fe868093af 0x271e18589c70681 0x1bc24edc54d0cc1 0x235e1ab83c311ae) (w 0x1eb24eec5950f99 0x17c434349df81ae 0xd343fd46858d0a 0x10410a46878f9e)) (q (w 0x85630f88508083 0x237a428c05f115d 0x186c48a48af8c36 0xda6310836891bf) (w 0x248248ac58712f9 0xb6c4a1497d81ae 0x240631789009287 0x24c21ffc4f507fd))) (q (q (w 0xcd44eb49e1895e 0x2096320882493af 0x1a352c6a5000d 0x1a8c003469d8d3a) (w 0x1a8e36581ca800f 0x72a365c6cd0395 0x1b7412741cb8da2 0x1b4636f824e8d9b)) (q (w 0xf0a127c6e1049d 0x1c141e146dd8e06 0x1b8638483c28dbf 0xf0a381c70b0785) (w 0x1c5422243c38e1a 0x1c163948536888b 0x14da384c7270a6d 0x1d0c31f45378e4a)))) (q (q (q (w 0x1c363a3863e8e17 0x1b0231fc7450c7d 0x1cfc37c46c18e7e 0x1a8e39f86a28df3) (w 0x14da36ec73f0db9 0x1d0437245378e7e 0x1c563a087188dcb 0x1a7238cc7410e59)) (q (w 0x1d04365469d8e82 0x1b7e3a086de8d97 0x1aea356c73d0d59 0x1cf436246bb8e7a) (w 0x1bc639e86f08d8b 0x1b3237ec73d0df9 0x1cf422246cd8e7a 0x1bce39b86f2888b))) (q (q (w 0x72a003c737000d 0x1cdc37041cb8e6e 0x1abe39186ae8dc3 0x1bd2359c7230d65) (w 0x1c8c37f46f58e46 0x1c4e39187128dff 0x1a9238fc7230e3d 0x1c8c38146a58e46)) (q (w 0x1ad637686b48e07 0x1ada35fc6ed0d7d 0x1bb436446b78dda 0x1ac637686b08d93) (w 0x93a375c6ed0dd5 0x187c4a1424f8dda 0x1c8e48082808ddb 0x25a2197c32f13ad))))) (q (q (q (q (w 0x18ac41247258c62 0x1ca60ac893c8e4f 0x982396c2ef1069 0x1dd239bc1591116) (w 0x234239ec2af0562 0x98c0ab8247048a 0x185c39b473f84be 0x1d06157832c8e6f)) (q (w 0x1d0e17780d704ed 0x6643a2c62f0af9 0x13fc28283ca8e8f 0x24060f88664904b) (w 0x78c0bb493d8b6e 0x66c2cd8851037e 0x25a618188349287 0x220a4ebc24304c5))) (q (q (w 0xbdc19349e39132 0x279e060800e93cb 0xabc4f249e9816a 0x1a0c10d831493d7) (w 0x1a7a4f6c641119a 0x11b4238844306f2 0x13dc278870293df 0x27ce06f800e93e3)) (q (w 0x27d63d3858f0f3d 0x3a4fbc5850ffd 0x24f433049f9832e 0x18243068792927b) (w 0x11841f2893c93f7 0x187441b864113fb 0x20409249ff8992 0x20609280830242)))) (q (q (q (w 0x202a041c2b71015 0x185c1304121855e 0xc3c1a04a0182b2 0x2612197c9d5065e) (w 0xd0c19e82330472 0x280e1858340930b 0x28164c289d50466 0x252197c32f0679)) (q (w 0x9aa503c20d0432 0x25741298a098052 0x1bb410681d312bb 0x233a505c343067a) (w 0x16da506c43f087a 0x199413583e903da 0x283e2f885f70cc6 0x223a508c8ad04c5))) (q (q (w 0x223e333866503d2 0x282a509c6410d05 0x5d2505c2d30c3e 0x17f4135802903da) (w 0x74a50ac6670cca 0x146250bc2390466 0xb9419c4a1989da 0x287618182769437)) (q (w 0x11ea50fc4df1149 0x60c4ac4a218bf6 0x289627085189447 0x1792513c24b04ed) (w 0x126c512453f8a7e 0x28ae24d84549453 0x284a516c4df0a31 0xfa42db4a2f8c52)))))) (q (q (q (q (q (w 0x28ce2f182769463 0x28b20e5c1cb0dcd 0xf9c03e4a2d893e 0x28de177832a946b) (w 0x15ba51cc4db0ced 0x13b433c4a3b8306 0xe2c1da4a3d8606 0x29061f48664947f)) (q (w 0x9d2432c4d110c9 0x60413c4a438bba 0x291e3468a12948b 0x19da524c49908ad) (w 0x18f42768a4b85fa 0x3f607e8112949b 0xd0c19c830d0d25 0x293e275851c8227))) (q (q (w 0xcaa528c2490bc9 0x18e432b4a5385e6 0x295e314868894ab 0x29660fd81fd0ce9) (w 0x296e0fd81fd0cf1 0x16ba52ec68d10d1 0xf4c52fc6dd0e56 0x76c52f4a6183b6)) (q (w 0x7e45218a5894c7 0x1b743874a4383f6 0x16ba533c42114cb 0x17842b74a6983b6) (w 0x29b629a85e494d7 0x1aa2537c1d90cb5 0x2952538c5a906a6 0xd42b74a73854e)))) (q (q (q (w 0x7f40fc895894eb 0x182429a854694ef 0x116c1a98a0c94f3 0xff42b54a7b88ae) (w 0x1dd253fc3f714fb 0x29d2168c2d305a2 0x1a7c36d4a758066 0x2a0617282748db7)) (q (w 0x1c1a541c5350a89 0xb4c4814a858832 0xf642a54a878c3e 0x1b543984a8987aa) (w 0x19da546ca691517 0x2a461758a8f8c7a 0x201c549c68d0f79 0xf642a24a95900a))) (q (q (w 0x189631287dc952f 0x41254cc38d0aed 0x16ac2a54a9b854a 0x14741fa8672953b) (w 0x76432a4a9f89d2 0xba41934aa18b56 0x23645504aa3854e 0x76c53748d98b56)) (q (w 0x2a86223885894df 0x19da312c61f0c49 0xf4c3544aa585ca 0x18f433a46a9879e) (w 0x1c0c39785ac954f 0x2aae39d85c09553 0x9fe344827f08fd 0x195a556c4a70a31))))) (q (q (q (q (w 0x89c3694aaf8c6e 0x39c23d4ab18442 0x21b2559c631071e 0x15ba55ac2770bba) (w 0x14d42c48a2307f2 0x76c2a345898306 0x2ade1b884769447 0x202255cc38d0775)) (q (w 0x12bc28c4abb89da 0x260e4c1847e957b 0x137e27484df0e05 0x19e2515c43d1455) (w 0x126428c4abf8b76 0x2b0e20686889583 0x2b16065837108fd 0xee2563c3870795))) (q (q (w 0x2ad2564c89106de 0x841d94ab585e2 0x7b433440218776 0x2b3610d85cc9597) (w 0x9ea567ca2f119a 0x11da568c4770196 0x3a569c38f01ce 0x101c2e74ad5889e)) (q (w 0xe9c1fb851c95af 0x8945294ad98832 0x294e53b832a844b 0x15121bac37514f9) (w 0x29f630783490b52 0x293a56dc3e506d9 0x29fc28e4a4f8832 0xe0601b838094ff)))) (q (q (q (w 0x183c2d48353102d 0xbb40c382748b53 0x2b760c48278902f 0x2b7e1fa83f10ad5) (w 0xbcc5294a7f94fe 0x2b86283847494a7 0x19520b0c1df02c1 0x10341cd4ae38562)) (q (w 0xe622b9c57315cb 0x2b9e023840b08e6 0x1f2574c4e70a31 0x6e04d809d0036) (w 0x2032575c1390d35 0xbc41934aed8bb6 0x5e4065828095df 0x2bce212852e95e3))) (q (q (w 0x8c1f5811100f9 0x25e04b809d03ce 0x2cc088c05d001d 0x148445041e781e2) (w 0x324006807087d7 0x18ac197452181e2 0xd3422d432f861a 0x26c631789b09143)) (q (w 0x1a3c18689c71295 0x2bde1a683aa95eb 0x11ec280803f0735 0xf44ca4af988f2) (w 0x2bee0718478932b 0xcba4f0c4ed13c1 0x1a34491432f8d1a 0x38c453847a95fb)))))))) (q (q (q (q (q (q (q (w 0xb544d1895295ff 0x2c06205839a9347 0x205234dc4db0d35 0x35c40a4b0389ce) (w 0x2c1e0658814960b 0x2c2634c86ef06ad 0x20e2585c077013d 0xfe41c148398c16)) (q (w 0x2c3e0938518961b 0xce2588c5b30cd1 0x139c28b4b138472 0x2c5e16a8338962b) (w 0xa040bc89651019 0x259641082e50196 0x2c661bb858b1022 0x147258dc4a712fd))) (q (q (w 0x23d258ec13309ce 0x86c4da48f58c2a 0x2c7e223847a936b 0x11821ffc3ff0801) (w 0x26d43244401868a 0x26d644c86850d06 0x1182590c84d0f09 0x5345024b2386c2)) (q (w 0x28160738b1e829b 0x2c9624e84dd0a31 0x29be15a8a6f0659 0x122e241848b08ad) (w 0x2baa593c02b08c1 0x139c4984b2989ca 0x17141c485769657 0x4bc46543898c4e)))) (q (q (q (w 0x2cbe2828684965b 0x90c598c2af04c5 0x18b423d4b338c16 0x2cde16c8666966b) (w 0x199242cc62d10b1 0x1a3430d8b3985b2 0x190416b86629677 0x58a59ec5b30c36)) (q (w 0x16c43344b3f8d76 0x2d0e214852e9683 0x2d1623c840b08f5 0xcaa5a3c1330a31) (w 0x18d44364b498456 0x11d402384789697 0xe561ca8476969b 0x2d3e17781330655))) (q (q (w 0x1a0a5a8c04508f5 0x2d2a566c67f159a 0x184c1314b5389ca 0x7025abc24316ab) (w 0x18744324b5980b6 0x2d325adc44710cb 0x199a5aec5f10bf6 0x52c29549a5934a)) (q (w 0x10ac2944b5f8d22 0x10ac1ae83b496c3 0x11f443583ca96c7 0x6f4109834090d7) (w 0xe56070839496cb 0x2d8c4354b678a02 0x21ae02e80e1071e 0x22a25b1c5390ab1))))) (q (q (q (q (w 0x1a4443e48a989fa 0x2da6178832490fb 0x2dae27f8647092d 0x2db620284070d09) (w 0xf8423085fb0cc1 0xed25b7c61d07ba 0xbc413b4b7180ce 0x11345a64b738486)) (q (w 0x2dde0f188de96eb 0xc9a5bcc44f10b1 0x10141da4b7b8272 0x2df6070847700ba) (w 0xc9a5bfc19b037d 0x113423c4b818266 0x2e16273846a9707 0x3c25c3c199037d))) (q (q (w 0x2e2e06f8b8980ba 0xa025c6c13b0659 0xc341404b8f954a 0x132430e84609723) (w 0x132434588369727 0x2e5e0cc8286972b 0x2bfa5ccc29b0ccd 0x2e6e318803d007e)) (q (w 0x24ca5cec3c70a19 0x4ac4f549338c62 0x2e7e24c866893d7 0xc925d0c06f01e1) (w 0x1b140c74295852a 0x2e960f581729747 0x9e25d3c2b1064d 0x2fc0074ba99062)))) (q (q (q (w 0x2b525d6c0b31757 0x18b423b8479072e 0x2ebe05c800e95ab 0x8442e74bb18162) (w 0x5b4129826a9767 0x21c61178870976b 0x11ba5dbc62f0505 0x120c1e14bb98876)) (q (w 0x18b45504bbb87b2 0x238e31788e29543 0x2ef617d830110ed 0x62a5dfc2dd0ec9) (w 0x2f062b5856f0406 0x24425e1c5390e8d 0x11344544bc5894e 0x10ac1e548a9897e))) (q (q (w 0x162c3ff4bc7884a 0x7c414d81d29793 0x6ea5e5c6650cc2 0x2b8200ec029003a) (w 0x1472570c629089a 0x11da5e6c41f0262 0x16645e14bcf81c6 0x36452281629787)) (q (w 0x1b4c36786a50d76 0x2f4e0ef865a97a3 0x87610e84150b99 0x2f4e15d8bd304c1) (w 0x254c4d185fd1359 0x18ac186868f067a 0x9e401b846e9347 0x1c0c31f49ad81b2)))))) (q (q (q (q (q (w 0x2f5e39985c097ab 0xadc5ecc12b064d 0x2f762818bce97b7 0x259a102c2051105) (w 0x12a44984967833a 0x2f86276893097bf 0x217c2364be38952 0x2f96560866890bf)) (q (w 0x9e25f3cb9b01e1 0x16dc3314be981ae 0x5c446f4beb8996 0x20be181882e97db) (w 0x2fbe2d382a10cd1 0xe9a54cc5391531 0x136c3424bf187ae 0xf941b54bf38b76))) (q (q (w 0x1a242fd847e97eb 0x18d4272867297ef 0x2fee2d6865497f3 0xb1631182c51769) (w 0xe625fec3a10a2d 0x2ffe3a38579081a 0x30060cd83910af9 0x228a601c3e10aa5)) (q (w 0x1bcc3734c058542 0xd02373c2c106ae 0x10142984c07828e 0xfc42ed88da9813) (w 0x18bc4b34a9f953e 0x302e20b851c92cf 0x3036315830d15f9 0xee2607c1e90b6d)))) (q (q (q (w 0x16144e54c1186e2 0x2de606e8b789397 0x15ba4d2c4cb1349 0xccc1404ab7956e) (w 0x1a3459e433381e2 0x304e3108b22967b 0x28125b7c3df16dd 0x187c43e4a058c62)) (q (w 0x2ed63118bb490fb 0x16a253cc58514f1 0x18c457f45a98962 0x896097822495ff) (w 0x27fa4a1c0091285 0x186450849ff8d16 0x283e2f38a0e9423 0x29c2488c6111221))) (q (q (w 0x18543544a718c22 0x17562ea890e8d53 0x2852487c629159d 0x8bc5b24a158c3e) (w 0x536348814c959f 0x1ca24d1c13f1345 0x75c46c47298c2e 0x9fe318827e91b3)) (q (w 0x26d257ac14515e9 0x17cc2bf49b58c56 0x17c4a1457b8af6 0x250e30689d68aff) (w 0x1aa24ebc4b114e1 0x183c46c46a987a2 0xee40158ac88c1f 0x29c60ac887291b3))))) (q (q (q (q (w 0xf0a5b2c167150d 0x152260ac49b094a 0x305e29a81590c2e 0x6ba60cc60d04c5) (w 0x1c142f24c1b94ee 0x34413786a7183b 0x11b4408837906ee 0x57c1324c1f88d6)) (q (w 0x308e34588cc9843 0x1d92612c18304f1 0x186422c4c27899e 0x30ae05f88be9853) (w 0x9d236dc6db0459 0x15b2616c28d051e 0x30be0fe81fb1212 0x1812618c05b001d))) (q (q (w 0x2cda619c6410c56 0x174c22b4b378d1a 0x65c0df45d38bbe 0x240644c3580b6) (w 0x126428f4c37801a 0x18a4226847e9873 0x34412582789877 0x12c447f8454987b)) (q (w 0x31060eb8164987f 0x12bc20f81370a3d 0x311627388209887 0x311e27684e70fd5) (w 0x31263fc858f0f99 0x22ea625cc470a31 0x35c27c88bb8606 0x4b40988748989b)))) (q (q (q (w 0x189c4a48580989f 0x314e20f87cc98a3 0x31562f785e7172d 0x14b2604cc090a55) (w 0xf2a62bc4250a0a 0x12423b4c5989fe 0xfc23b4c5b808a 0xe344a64c5d8076)) (q (w 0x13bc339494d8c5a 0x20b433a4c5f8c76 0x31863808382905b 0x318e21784290795) (w 0x24f4632c5b30cc1 0x14741e8851898cf 0x31ae247850a98d3 0x702636c41910ed))) (q (q (w 0x1ffa637c05b032e 0x1b1c0c64c718b7a 0xbdc5c04c738d4a 0x31de247850c98eb) (w 0x48a54cc5971531 0x16642bc4c79810a 0x1d6a63dc5390332 0x1aaa20fc7cf083e)) (q (w 0x1a9435e46ab8d32 0x1b140c54c7d82c6 0x13d433c418b8d9e 0x29ec2438bd498ff) (w 0x139433c4a7b8bca 0x2ac25eac5e50e16 0x3206193832d05ce 0x113c31880e508f1))))))) (q (q (q (q (q (q (w 0x32160ac82649907 0x7e0e0801f0379 0x14c245bc5fd116d 0x166c2bc4c878296) (w 0x214a644c6010bee 0x322e0708c5b18ba 0x180c2fa80e30509 0x24ce0718932991b)) (q (w 0x12e636e87170971 0x18450b80750129 0x13d41b9846a991f 0x7340e882e09923) (w 0x138c26e87069927 0x325e0fe85c0992b 0xa044f1819111c9 0x24ae25a892a91cb))) (q (q (w 0x2cc264cc8990d11 0xd1c4674c9b8c32 0x2e5e3178b96993b 0x31ea64fc4a7168d) (w 0x129c22b4ca18c5e 0x329601f83989947 0x329e38386fd0705 0x9d2654c0e3050d)) (q (w 0x60c13a4cab8aca 0x32be0c181b2995b 0x3c2656c2431959 0x13cc4b140a7814e) (w 0x4dc254851e9963 0x32d6181827a9967 0x246a630c6a718c1 0x2fa248dc28b06e2)))) (q (q (q (w 0x136c4094cb78486 0x32ee068846c9973 0x25aa57ec62715f9 0x4ac465496b808a) (w 0x32fe07180f0997b 0x2ad2660c0d708e1 0x2a40074ab581ae 0x2c400740a98056)) (q (w 0x331648c82749987 0x1a9a663c8a708f1 0x332e1e18cc9819e 0x151a234c46904f5) (w 0xa02666c1dd03c2 0xab436a4ccf81c6 0x29ac4634cd18546 0xd3460b4a6b8306))) (q (q (w 0x334e0ab81b4982f 0x2602355c6ab00a9 0x194a4c0c37f01b2 0x331266ac6370942) (w 0x11a46624cd789b6 0x11a60c182f114d6 0xe6a5a8c04916a1 0x18d432a4cd98092)) (q (w 0x33760a8825e99b7 0xe6a66fc05701e1 0x129c4504ce18086 0x2c662728b1899c7) (w 0x5862a481610a89 0x19ca672c24504c1 0x6c2673c4e90b7a 0x89c0da4ce98ad2))))) (q (q (q (q (w 0x29942114ceb82aa 0x56c1aa854894cb 0x6141bf89ca99db 0x33be1758aa6830b) (w 0x14a2678c28d10cd 0x60434f4cf38862 0x60c5d44cf58d9e 0x18dc241865299ef)) (q (w 0x18e4155865499f3 0x33f61a2888699f7 0x1a9a67fc4a50a3d 0x1b2c3614d01806e) (w 0xfcc1fb83a69a07 0x340e681818c9a0b 0xbae17a82eb0da5 0x30fa55ac4f91569))) (q (q (w 0xfe41e14d078876 0x342e08c83269a13 0x17642b64d0d823e 0x34461fa88769a1f) (w 0x139c06b88310e85 0x345606b8b029a27 0x26025d4c0d71751 0x81c2b649818312)) (q (w 0x6a41304d1783fe 0x3466121832511c2 0x346e112841b10ed 0x2d2242ac34d10a9) (w 0x178c4754d1d8276 0x186c2aa4d1f9936 0xc401b81b29a43 0xacc1754d238706)))) (q (q (q (w 0x1a2c5094d25865a 0x1bd41758c7e9a4f 0xc92694c35711ae 0x34ae3688293051e) (w 0x2a5e1a98a9708a9 0x25644e583f90b85 0x1cec5348a790352 0x1792534ca770e62)) (q (w 0x5544b14a77890e 0x216a696c959035e 0x1c7425d4d2f87f2 0xf0425d4d318dc2) (w 0x182c2508aae9a67 0xfc424d8706955f 0x14742358c690a32 0x30f44674d358876))) (q (q (w 0xb4c5df4d378306 0x1d8c4e78764977f 0xa4c3684d398eee 0x6d40fc818e8527) (w 0xdc0d84d3b8362 0xb4c3488a149a7b 0x350638b84ba9a7f 0x350e0b281c70da1)) (q (w 0x351633486330ce5 0x1cac6a3c63917f5 0x352625086dd10ee 0x63a6a5c6390ca9) (w 0x31040b281b3038a 0x1b2469d41659a76 0x1b746a48d409a9b 0x351e1538d469a9f)))))) (q (q (q (q (q (w 0x5926a8c63f0bc9 0x1a7435286c30d7a 0x1eb442687ae9aa7 0x6c462081b29aab) (w 0x541d18b089aaf 0x18bc31588029ab3 0x34941954d5b850e 0x35765488d259562)) (q (w 0xb026afc2af04bd 0x15a433c41cb8396 0x216c1fc88769ac3 0x35961be88769ac7) (w 0x13d431a8d070785 0x15ac69d4d6789de 0x21dc36583fd0d86 0x35a60d881b503f2))) (q (q (w 0xab46b5c15d04bd 0x19e42438d089adb 0x1a94684c2eb0cee 0x20441038d629adf) (w 0x2ec3b24d6390b6 0x128c49c878b1ae3 0x33ac1754d73890e 0x4d40818055064a)) (q (w 0x1c0c3588ab11aba 0x31fa6baca910786 0x1e74317828905ca 0x11ac1be87bb07f2) (w 0x288c0d74d778876 0x9cc18086d302aa 0x19cc63f85d90c7a 0x1a9c1e183f91aee)))) (q (q (q (w 0x32c30580cf0d4a 0xd5421d846b006a 0x1b746ba8d409447 0x35d60aa81ae9a83) (w 0x1b1c6848ab1031e 0xbdc63f4d099522 0x288c6a0cd4107f2 0x10ec235803507aa)) (q (w 0x288e1a68355102a 0x1bf40518a6d0705 0xfe41e187070d4e 0x29b601a885b0c6a) (w 0x29b45118d410f15 0xd422b83d51ae6 0xd341aa881508d6 0x288e305843b08b2))) (q (q (w 0x1a943538a691a55 0x29a629a85e50146 0x7fc695c2c30649 0x6bc0c781c9038a) (w 0x150469d80550456 0x179437286c90d62 0xe0c05186fb0e02 0x71601a8a6918c2)) (q (w 0x34aa0e4c3d508d6 0x92455881af02aa 0x14d40c185e504de 0x3443528c610dd2) (w 0x11ac01a8d710392 0x30244b983ca8393 0x1e6c3b0868b0282 0x7243c888f70f32))))) (q (q (q (q (w 0x120424384a30942 0x205421d860b0782 0xd341aa853d0932 0x29e40d489588393) (w 0x332a0d4ca630b86 0xd5401a845707aa 0x1b96305843b08b2 0x1f04380c2151391)) (q (w 0x1eaa4acc7bf0f3a 0x298e40382151392 0x3d40808ab10645 0x1c5c25d812b0246) (w 0xa24352869905ca 0x20243d68627019e 0x32c4ac8a631002 0x11ac01a83d50932))) (q (q (w 0x7241aa88150876 0x1b941be83fb160a 0x182c22b84590392 0x10ec23588151446) (w 0x29a6059800e94c7 0x9446ad80bf033e 0x2c143d24c618fde 0xdf45318c611a57)) (q (w 0x11ac40a80cb0dca 0x115c22c8a230392 0x7263cb843b0c16 0x26343cb80bb0ee5) (w 0x2fc0f341c98392 0x79e0a58d3f0d0e 0x14f440a80cb0fe2 0x2c1469c46e58f2e)))) (q (q (q (w 0x1db2511c3190176 0x10ac62c4a638176 0x1a3c62b881d0a56 0x1e4447b889d0f36) (w 0x26342508a6d1446 0x32c0e483190dca 0xf5424c846b102a 0xd341aa853d08ae)) (q (w 0x726305843b08b2 0x317c1c185630bc9 0x152372c3c1090e 0xdf46ae8165026a) (w 0x1c6c37288d70976 0x1b0437c86bf0d62 0x1bbc37b86f50de2 0xf5458483570146))) (q (q (w 0x59237cc46b006a 0x1b7438386b90d8a 0x288e0678b088e37 0x1b2435380d102c9) (w 0xddc536c3c30d7e 0x59262bc3730746 0x235c1d18377183e 0xf0c36486bf0c6a)) (q (w 0x646748ca6983f 0xfe460f834f002a 0x355a630c4a110b6 0x35c26a0c5e504e2) (w 0xddc536878b0946 0xf5451183730746 0x1b240b24a6d806a 0x356e29b87050d72))))))))) (q (q (q (q (q (q (q (q (w 0xf5458480d10df1 0x121c62b846b006a 0x11ac01a83d51272 0x11ac40a860b14da) (w 0x35843dd46f98876 0xa0414382e50c5e 0x15ea536c17904a2 0x60c3dd8597157e)) (q (w 0x1ec4536879d04e6 0xdc4065878b0f72 0x29b60bc843b08d6 0x1b340c786e51ac9) (w 0x1b3636586c30d9e 0xbc42348b0d0cf1 0x89c55886ff0d9a 0x6c40fc8a6d1522))) (q (q (w 0xd3c00a8019036a 0xf5430586f90006 0x205421d846b006a 0xd41ea860b18c2) (w 0x11a640a843b08d6 0x1b3601a83d51445 0x356c2f284870e35 0x3502372cd530146)) (q (w 0x1be638286bd090e 0x34435386a50786 0xdcc1d183770dca 0xd41ea843b0d9a) (w 0x1edc06b89588e37 0x1eaa536c0cb0f16 0x179412088071156 0xba40914abf890e)))) (q (q (q (w 0x12ec042812b01ee 0xf0c43b87170d6a 0x353438240858dba 0x48a35ac1b10ace) (w 0x12ec09582e901ea 0x34ec36187150d96 0x2afc04283fb06fa 0xd4065843b0d6a)) (q (w 0x8ac0d8817903f2 0x1c22042c1b5044e 0x121c1c185e50dfe 0x2c1404243fb8782) (w 0x1c6c00a801914da 0xf5424c88150c16 0x216234843b08d6 0x1e2c35ac0bb1a71))) (q (q (w 0x21dc1538d4e8e2b 0xa9c6a5471b8942 0x1c646a386ca94db 0x1c6c1be8d3b0d86) (w 0x6d40d881f9044e 0x1c661ea80150032 0xdcc1d183770dc9 0x182c38a87190d9a)) (q (w 0xd41ea80cb0876 0x2c2400c81b08d9b 0x1c566ac83770306 0x1c661a78373119d) (w 0x2144c68b050d99 0x182c22b845908d2 0x72440a843b08d6 0x1afc2b38d56810b))))) (q (q (q (q (w 0x28c24386f70bca 0xf5458488d706ae 0x271c3d64469806a 0x159e1a182d3121a) (w 0x52c2b386911009 0x6d410f87970fe2 0x182c23485678032 0xdf41bb88150196)) (q (w 0x317a234c43b08d6 0x28c24385e50ac6 0x11a400a8d5911ae 0xf54305837706fa) (w 0x205421d846b006a 0x1b0435f816488d3 0x159c1ab86ef0dee 0xd3c1b986e48acf))) (q (q (w 0x32c21d860b0ace 0x35622b3c03507aa 0x11a42b386c1819e 0x10ec235803507aa) (w 0xfe463f4469902a 0x9cc13883fb194e 0x356458480190362 0xf5401a80d10e2a)) (q (w 0x1a9c35286f884e3 0x356421d834f0e32 0xf5401a80d10e2a 0x182c234827107f7) (w 0x9c640a843b08d6 0x1fd440485f110f9 0x355412889cf050e 0x1e6c5c8878888d3)))) (q (q (q (w 0x33c34c446988d2 0x6c400c8c410d72 0x5e436080350366 0xf5424c80cb08d2) (w 0x1a441a14567806a 0x2c142b346c185a6 0x205421d846b04e2 0x64674838284e3)) (q (w 0x1c1c60f86fd069e 0xd4305885b07f2 0x159e40a843b08d6 0x1d8235ac3190d69) (w 0x1e443cd878915ea 0x159c58286b58d6a 0x128440a83d50196 0x216c35a456784e2))) (q (q (w 0x356446b80d107f2 0x12842b380150746 0x32c0428271131a 0x182c22b845907aa) (w 0x205421d846b006a 0x1a9c6b740858392 0x147418f8c7e8393 0x88443b83f107f2)) (q (w 0x5fc43b42719522 0x2e8c367456786fa 0x329c1fc8c7f05ea 0x33ac13881b30ace) (w 0x6c2366cd711522 0xbec13986d302aa 0x30541fc8c7f0602 0x1b3406886a70d4a)))))) (q (q (q (q (q (w 0x205421d846b006a 0x9c2366c4a90936 0x2e3402a4271844e 0x30542b386b1199a) (w 0x182c29a837d1a5a 0x1abc68446f98936 0x4ec17a80550d62 0xfc41fc851d18fe)) (q (w 0x2a4413886f9194e 0x10ec23580351ae2 0x1b34254849b102a 0x9cc6ba86ce84e3) (w 0x31fc049830105f6 0x30541f883f90a3a 0x34435586a70d3e 0x11ac01a86cd04e2))) (q (q (w 0xf543cb88150876 0x6a2049c34d06aa 0x8843818ca70e72 0x9c605d87768353) (w 0x6a4357c3f11639 0x18fc14882948353 0x6a43578703038a 0x17920d4c0351ae2)) (q (w 0x2c140d441c58522 0x10ec23583d50c16 0x12a4253849b102a 0x1e5c049834d06aa) (w 0xe8c1fd86e48127 0x10ec406834f06e6 0x31fa0d4c03507aa 0x641fc81b104e6)))) (q (q (q (w 0x1c546ac8b09194e 0x108214ac03501a2 0x6458e81b50456 0x1b7446b870f002a) (w 0x1abc1fdc49b07aa 0x182c04981a90f7a 0x24e40a843b08d6 0x18fe01a8cc91829)) (q (w 0x2ec3b189bb0ee1 0x203c1fc8c7f05ca 0x10ec23580cb0c7e 0x87c6ba46b18952) (w 0xc0413983390d9e 0x31fc09382e505f6 0x30541f883f90a3a 0x1ac406886a70d3e))) (q (q (w 0x10ec235803505a2 0x3512139c4a9094e 0xce439185ef03d2 0x31fc31782e5050a) (w 0x18fc40783f90f2a 0x10ec23580cb0f12 0x1d8416c813f0932 0x2c1425387990952)) (q (w 0xa12139c81504e6 0x21343bb463f861a 0x1e22358c0bb0eea 0x179c2f7863f160a) (w 0x190434682d90cca 0x1ac43cc879b0ec2 0x1264065835504e6 0x24c25484a7102a))))) (q (q (q (q (w 0x11ac01a8a2284e7 0xa0409f87628d9b 0x15a465346e58672 0x1b94172867907f2) (w 0x6d40d8821f02f2 0xb4436680150032 0x11ac01a82950196 0x126435842958f2e)) (q (w 0x2cea168c4a9094e 0x1e6c3c987610c82 0x6a414a82d10f32 0x2054305809304e6) (w 0xf5424c843b08d6 0x21425484a70936 0x10ec305845708b2 0x24e0cf857c810b))) (q (q (w 0x17c43198aa50509 0xc1c18581d28353 0x22c214ac28504e7 0x19043d287630d16) (w 0x1ac612888aa85a3 0x1b02366c7ad1012 0xab412f46e58296 0xc6c48c46f982a6)) (q (w 0x64132825f036a 0x1be41ea81c9002a 0x97a0e4c60b08b2 0x292a387c15303b2) (w 0x296c36747938c7a 0x18ec1e1487d8e1e 0x22c633c867707f2 0x6d42f08ccd1ab1)))) (q (q (q (w 0x1b3c0a9826504be 0x1e4c43e88b1060a 0x26ee0ed81b490fb 0x115c22c83d510f9) (w 0xd4353869f0c16 0x21f640a843b08d6 0x88418d86d51161 0x18ec1fc8d309447)) (q (w 0x6ca525c6770cf2 0xd5c1d18377031e 0xbac36786f50d8a 0x326c5118a4b05ea) (w 0x33c43e4a239522 0xbec4524aa5902a 0x54c584855d0e32 0x90c068887302b2))) (q (q (w 0xf5440a846b006a 0x10ec305845708b2 0xc0e487bc914b 0xd43058457154a) (w 0x21440a843b08d6 0x97c0f085ae957f 0x229257ac1590e52 0xa52452c87302ae)) (q (w 0x19943d585f10bfa 0x199c3fc861b0b66 0xd5412f82a10d22 0x20540658aa502ae) (w 0x182c22b849908b2 0x34ea586c8a50876 0x2a3a59dc3a306ee 0x54c2ae4b8d85f6))))))) (q (q (q (q (q (q (w 0x2c3455f455d8486 0x91c43e4abf810a 0x11640ac835504ca 0x1572586c60b0876) (w 0x2afc3f8455d82b2 0xd451187be957f 0x11641ea881508d6 0x182c131843b08ae)) (q (w 0x12841558d629447 0x21f412382631446 0x11ac0ab815902a6 0x182c22b845907aa) (w 0xaec6b14a238876 0x9140e487bf0942 0x288c132825f048e 0xf5440a846b006a))) (q (q (w 0x10ec305845708b2 0x216c25182c09447 0x1b8c69d85690ace 0x1c3c36786a30d8a) (w 0x6c40da824503f2 0x55c00a826504be 0xf5440a846b006a 0x10ec305845708b2)) (q (w 0x288c18c8aa51747 0x288e55f8085160a 0x19cc14983f90e05 0x34ea149c5dd1232) (w 0x6c436785670d8a 0x203c40688d6954b 0x18f41468676957f 0xbac1018678983f)))) (q (q (q (w 0xe8c52d82c10366 0x329c38188770dd6 0x129c252849b182a 0x34a43734c15983e) (w 0x307c60a83f906e6 0x21f41238263157e 0x11ac01a815702a6 0x126c22c88eb102a)) (q (w 0x115c2538b0d094a 0x21f2373c60b0876 0x99412381c91746 0x11ac01a84570dce) (w 0x229440a843b0c16 0x1fc20e4ca23010a 0x201c3b982cd1096 0xc92373c7f90c36))) (q (q (w 0x9743678ab105e6 0x1c2424385e5048a 0x1a9458483770e32 0x10ec0ab81590d3e) (w 0x6d243ec03507aa 0x2ac41128b3b0d56 0x1a7435286cf0d86 0x31e2355c0350d3e)) (q (w 0x2a9435983c10912 0x2ac4115831b0642 0x540d881b503f2 0x99412f82450d56) (w 0xd41ea86f910fa 0xc86315863e8637 0x1b9c40487ad0f7e 0x90412286cf03ee))))) (q (q (q (q (w 0x121c25184a10bca 0x2c241bb87190e12 0x5640a9869f0d4a 0xf5424c843b02ae) (w 0x333432885ae8783 0x1b0c59d8b090e52 0xf54353869d0e62 0x11ac01a845708b2)) (q (w 0x178412f88150876 0xb02244c60b04ca 0x2a9437184a30942 0x6d438781f90d46) (w 0x91424480150362 0xc6c1e0826504be 0x115c22c83d50196 0x10ec23580350c16))) (q (q (w 0xdcc1ab43c1902a 0x1c5c38e86dd0de6 0x1c22244c3d50976 0x18fe1b983770e06) (w 0x235c377837d0a6d 0x193c2f2863f06ae 0x354234ec3d50912 0x1aae1b9863f0e06)) (q (w 0x21440a80cf0781 0x18ac14543c18392 0x1d8c16c879c8d67 0x12c425087068dc7) (w 0x21f661387b68dcf 0x1b3a452c2ab19c9 0x34ca511c2e905e6 0x1c2453b43bf877e)))) (q (q (q (w 0x11640ac83d50e32 0x10ec121887308ae 0x2c22586c3770c16 0x2cee22b845907aa) (w 0x2e8e24382910e19 0x2cea60ac15710e5 0x10ec3058a71161a 0x1fca613cc150d4a)) (q (w 0x31063fa8791109a 0x11521e0cb050781 0x7141314bfd97fa 0x18fc38c82470d56) (w 0x129422c81c58876 0x2ff4355c43b0936 0x205423580350c16 0x129c5fe4c578876))) (q (q (w 0x10ec235860b18ae 0xc7429b8bd497fb 0x147437786f30546 0xfc41fc835704c6) (w 0xfec0018247101e 0x10ec235860b0636 0xc6e252849b102a 0xc6c01a80d1184d)) (q (w 0x2ff421d846b102a 0x2c246ac8cd28637 0x179455f870887f7 0x54c37582c10522) (w 0x98c13286f70dea 0xa46001824706ae 0x6c412281f91549 0x55c60a870f04ca)))))) (q (q (q (q (q (w 0xa445848d5907f6 0xd4475860b0636 0x2ff440a843b08d6 0x182c22c84a50936) (w 0x10ec30584570876 0x182c65181c90782 0x72604283c10876 0x91c353873115e9)) (q (w 0x1294253829186aa 0x56422b845904ca 0x205423580350c16 0x2140e483c10876) (w 0x55c6af84ba810b 0xf0c37086a70e3a 0x72627b80cf01aa 0x16cc31588991425))) (q (q (w 0x186c32086610f56 0xb0434587f08583 0xc8c1228ab08637 0xb941578c9b0256) (w 0x18ac38e8a130976 0x1e9c34587030dc2 0xc6e24c831b0fda 0x20120e2c3790389)) (q (w 0x72423783f70636 0x115c1ea848b09b6 0x139c305843b08b2 0xde438c41c9900e) (w 0x724042431b868e 0x138c38f83be8393 0x16bc52f82af0e5e 0x122c37c825f1512)))) (q (q (q (w 0x56421d84570e52 0x11bc0188d3c8647 0xc8c042403181aa 0x2120e4c1c90c16) (w 0x201a0e4c1c909f2 0x126440287f90582 0x2a5426d843b08ae 0x1eac4d187728647)) (q (w 0xf0640387f10f7a 0xa42191c4f90645 0x115c22c82651512 0xc8c0ac803102b2) (w 0x21421d860b0392 0x156c0128ba48393 0x18ac1868a46804b 0xc8e06a846e8523))) (q (q (w 0x1dd21fdc6910fe9 0x1efc3d687f31346 0x1a2c3db45379012 0xfec3e045af8d1a) (w 0x13c1d643fb8b5e 0x54c15c825e8de7 0x1c7e12386a68e1f 0x1ca413283551776)) (q (w 0x13dc0ac845708b2 0x34434c4abf8876 0x12ec244871708de 0x344052471787aa) (w 0xff42b88708974b 0x2c341e1817b0bca 0x1a9c2ae8bd10e16 0x2e9400386a51676))))) (q (q (q (q (w 0x26b460a82a90202 0xf5412182630916 0x10ec305845708b2 0x11ba003c87302a6) (w 0x235c34f81c501a2 0x1c5c27184e5192a 0x116424583d5000e 0x26b43058c1508ae)) (q (w 0x3072003c43b0486 0x9e413b81830cde 0x7240038084838b 0xf0a003c1c914e2) (w 0x72612386a709ee 0xd5c2b881ab0759 0x332a0d5c6f70e0a 0x98c34e846f09ee))) (q (q (w 0x12c425389450392 0x10ec22c848b08ae 0x88c21141c98c16 0x1c440be83ad0366) (w 0x1b7c43b8379009e 0x1cbc5fd417d91ae 0xbc1d683570dea 0x5f41fb83f308de)) (q (w 0x54c2ee824504ba 0x1bd438442238062 0xcc1d6857106ae 0x11bc1f983fd005e) (w 0x193c34e817d0bca 0x54c11182630556 0x129c4a281c90062 0x116424584570962)))) (q (q (q (w 0x35a20bec60b0876 0x91415d81f9154a 0x97c0d881b50bc2 0x40ab801504ca) (w 0x116424584b102fa 0x5f621d860b08ae 0x726315830d0d05 0x88e1bc804f0755)) (q (w 0x97625882211a91 0x108e192811b0659 0x21212ec60b04ba 0x2afa0bec00702fa) (w 0x182c0be81590062 0x6aa0bec0850876 0x3441f983fd0d4e 0x1a742f2846f1996))) (q (q (w 0x98c25384b10c9e 0x115c22c88730916 0x26b43058c15128a 0x15c20d5c43b0486) (w 0x13dc373466f8306 0x6ac042470b8d3e 0x5f4538817d000e 0x264c1d18164800f)) (q (w 0xd5c35380a308de 0x1f0445f88aa82cb 0x35543c4417d8f3a 0x5f423488c1130e) (w 0x41409584f902fb 0x1b8438e84990976 0xa3c27381b102f2 0x5400b86d1052e)))))))) (q (q (q (q (q (q (q (w 0x59400880030032 0xf0c35e86c70dde 0x122c12087030dba 0x182c22b845907aa) (w 0x350a082c4f70876 0xfcc37941ab8d7a 0x1bd4381835707ee 0x1400080310356)) (q (w 0x116424583d5020a 0x21421d860b08ae 0x33c0524105800e 0x3dc54d40a581e6) (w 0x6d40bf82271562 0x5400b8d3b0362 0x4ac05286a70032 0x1c0c1e18d310d8e))) (q (q (w 0x122c08284f707aa 0x182c22b8459010a 0xde419140178876 0xd5c37a86bc81e7) (w 0xbc01983ad1aae 0x41fb83f308de 0x355c019846e805f 0x235c35e8379009e)) (q (w 0xbe000802f0e06 0x1e243c5830d1425 0x21fc3ce404f8f36 0x17dc1fd804f04a2) (w 0x9443d6404f8bfa 0x5e40be804f0f32 0x4400c80150362 0x13e426d80a50d4e)))) (q (q (q (w 0x5c24c83c31a62 0x122c22b83d5005e 0x1c305810508b2 0x21427b843b010a) (w 0x233a00bc08509ce 0x13e27884f7005e 0x1e243c586410391 0x17e42a940f78f36)) (q (w 0x1e2c34680f6820b 0x1c6465340f78f36 0x1d0c23781830496 0x10ec06b84f712fa) (w 0x2da4081832a82fb 0x13c12580a48357 0x25f40c0817c814b 0x115c22c83d50916))) (q (q (w 0xe0a14bc43b0c16 0x1bec001834f0e2a 0xbc69886df014a 0x122c06b84f708de) (w 0x182c22b845907aa 0x171c61140a58876 0x289a191c8d30c4e 0xc8c3dd435781a2)) (q (w 0xc8e30f884d1096 0x5a1c1c5b302e5 0x192c0428007014a 0x69c04284e7034e) (w 0x69c27380848747 0x12ee31c8a5088d3 0x1b4609f814b0ed9 0x20e236ec0cb1325))))) (q (q (q (q (w 0x263453146e1894e 0x1b840d380070f22 0x2cc4f987628ddf 0x1ad635a80bb017e) (w 0x1e243cd89a30ec1 0x1c377898d0d6a 0x1ad637087bd034e 0x92c5d2811d06ad)) (q (w 0xc6c38a8ca68ddf 0x1c042843b005e 0x13dc23786ef034e 0x214245845901ae) (w 0x1ad422b84b1034e 0x29235ac43b0c16 0x21435a801709ce 0x21427c81a7000e))) (q (q (w 0x89c2114017834e 0x13dc38d40a584ba 0x11ba12ec221044e 0x33c37881650d3a) (w 0x1c1c1e186bd0d8e 0xbc27b89f1009e 0xbc27b80a4805f 0x2142458459000e)) (q (w 0x115c258898d0dc2 0x69c00b843b0c16 0x5412e81b4805f 0x11644c686e10032) (w 0x5c30584570962 0xbc21d81a7010a 0x13e17686d2805f 0x5c0428297005d)))) (q (q (q (w 0xe8c4024017834e 0x333415f4017802e 0x2962b38c1a805f 0x6bc10181ff10cd) (w 0x1b4a0b2c63514b2 0x16ac2f2824d014a 0x29629a85470c9a 0xf0212ec64d0a7d)) (q (w 0xa5e41c84a7096a 0x11bc32a85430149 0x179412680a3005e 0x33c4369402f8a6a) (w 0x63c0d7860f192e 0x179432a854102ca 0x329c23780a304ba 0x1ce431a8005005e))) (q (q (w 0xa3c127402f8e06 0x15042a185e50caa 0x1bac01786a70062 0x13d431a8d670d92) (w 0x11641aa834d052e 0x20e424184b50962 0x1c042860b0876 0x6ca017c017034e)) (q (w 0x1ab4558822500aa 0x159c383870310ee 0x298c3c84055994e 0x150c53680548147) (w 0x11bc65380a502aa 0x142418703019e 0x214305843b09ee 0xbc41c81a713ae)))))) (q (q (q (q (q (w 0x15600b834d06aa 0x150c6918a6d1561 0x3540c2803108de 0x1c1c38186fd0d3e) (w 0xd541a6805509ee 0x5c4eb860b0876 0x21401788390906 0x182c21d8459034e)) (q (w 0x1562788ca6805f 0x2a72052c2f910ed 0x329c1a680a502aa 0x11bc0bd818307ee) (w 0x140688c3d06ae 0xbc4eb860b0876 0x69c0428483002e 0x10ec018870a82cb))) (q (q (w 0x20e40b281a7010a 0x19520c7c01706aa 0x1c2c04241af8bba 0xd5441c8165034e) (w 0xbfc0524165802e 0x604237827b07ee 0x63c0aa816501b2 0x5c01789d70876)) (q (w 0x69c04288390906 0xbe305843b08b2 0x1520b2c5e10e85 0x30f4237818307ee) (w 0x1621d800501a2 0xd4c27b84f10e0d 0x7ec27880a480ab 0x9ec0aa83f71a46)))) (q (q (q (w 0x604018818508de 0x15437e869f01b2 0x11541a98355000a 0x5c21d860b11ea) (w 0xc662087b6800b 0x79a02ac0f70f31 0x285207bcd551856 0x1e743e083fb13a2)) (q (w 0x3dc22c41558f7e 0x10ec018805502aa 0x139c24c84db0c16 0x5c29e802f1072) (w 0x13e40d38085000e 0x202202ac1a7010a 0x14f426d8d3f109e 0xc40a58017010a))) (q (q (w 0xbc41c849908d2 0x1e6207bc1a7000e 0x21426d80f716be 0x20e424c84690062) (w 0x3de0d38007005e 0x61454b8ced1a6d 0x182c21d85350b12 0xc8c3e04155802e)) (q (w 0xc407b878b0f7e 0x126401784db000e 0x120c02a815508d2 0x13e40d380851072) (w 0x2012018c1a7010a 0x10ac2db4055805e 0x190410a85270cc2 0x168207bc61f0d16))))) (q (q (q (q (w 0xdc465383b90abe 0x151407b88fc82ab 0x27b431387a90a6a 0x212c33082cb0b4e) (w 0x182c3d7868b0c82 0x126418c853d09b6 0x1c0440340f78c3e 0x6161fb846f0196)) (q (w 0x94434582151369 0x33c0aa846e831f 0x3c016805d0d3e 0x69c3e880b3017e) (w 0xd141aa834d0e0e 0x63c13884b308b2 0x1543f880f7030a 0x5c29e860b0876))) (q (q (w 0x20e424c84830062 0x69c04284db08d2 0x13e40d380070f2e 0x2a5a003c1a7010a) (w 0x182c21d8d3102ca 0x11a4018802f002e 0x69c0428483000e 0x69c0028084802f)) (q (w 0x5f422c4005800e 0x25f400b81810966 0xc4305843b09ee 0x2140028483000e) (w 0x1a3c3f84005834e 0x5e12189ac800f 0xc22017c14b0fe1 0xc61a08343059e)))) (q (q (q (w 0x243402ac3090679 0xc6018822f046a 0xd041a182d50611 0xd0c11a8308810b) (w 0x143c140f7867a 0x596164887082ab 0x5f618488710681 0x1a3407b82d70592)) (q (w 0x17342ba81ba830b 0x73411a81671172 0xf2450785b70cfe 0xfa40a580ef09ae) (w 0x213452e80bb01ee 0x1a34320861f05a6 0x79e0a58184831f 0xb1459e88711111))) (q (q (w 0x63e34682d3031e 0x223c162864517d5 0x1b0411786ed10e2 0x21c210ac61f05a6) (w 0x9361a1833d060e 0xb244ea88711405 0x29d45e0424f849a 0x9c62a1816284bb)) (q (w 0x98214bc2b10cb5 0x340423742bf8bba 0xbbc06b897d06ae 0xb3e27b84f10786) (w 0x1b4a191c59916c5 0x195a1d1c2a3055a 0x5043b943c1857e 0x3c0cb82828847))))))) (q (q (q (q (q (q (w 0x31448181671132 0x18ac12882dd016e 0x2c843be42dd8c3e 0x89415a86d288d3) (w 0x4bc25889f1064e 0x13c627387f08917 0xbbc24582a7064d 0x5040a487650e92)) (q (w 0x14fe25a81270296 0x159e311816d0645 0x221a2bac34511da 0x1a3c0184589869e) (w 0x162467987668c1f 0xb3c124848b0e92 0x183c3b282ef0e86 0x1eac0aa853f0176))) (q (q (w 0x136c21d84b50962 0xb3e27888390932 0x6ec1e5820d16d9 0x122e5b5819307c2) (w 0x9a4084800f0a4e 0x14fe05980bf01de 0x3ec296805b0915 0x2fc134853f001e)) (q (w 0x234c4f685f50166 0x212c07f86610596 0x190430f82d10d16 0x143bd87ad1aaa) (w 0x139c41c849909b6 0x1d7a168c2cf09e2 0x212c44682a11016 0x11a4320861f0d16)))) (q (q (q (w 0x20e424c80050f0a 0x27b42fa853e88d3 0x212c33082cb11a6 0x1efc320861f0d16) (w 0xacc40542cb8296 0xc6c653818710ee 0x11bc01b824908b2 0xbbc4be874306ae)) (q (w 0x1dcc25982cb0917 0x136c305843b0282 0x13dc41c84830932 0x1162165c46901ae) (w 0x10ec296cd3107aa 0x1a2c295453f8c16 0x122c30787bf0b13 0x11a4165853f0966))) (q (q (w 0x13c416782d101ae 0x136c305843b09ee 0x139c41c84830932 0xb3e0658bb88597) (w 0x37c168c1971155 0x55405980bf001e 0x5f2165c2cb04a2 0x3de07b82c705aa)) (q (w 0xb2c3cb417d8d1e 0xb2e02d80f0858f 0x2e445f8469801e 0x292245c1410162) (w 0x20d44a182ff0576 0x14fe06f8884814b 0x91c13182a314f5 0x11641aa85350d3e))))) (q (q (q (q (w 0x75c17988768c8b 0x97c1968327048a 0x193609582af1936 0x1dec3b1817d0f39) (w 0x1d7c4d1877c8d5b 0x1d8c44f86ac8d6b 0x5043b246ad8a22 0x2f0c3dd46bd8296)) (q (w 0x1ec2360c8ed06ee 0xe7c36046eb9742 0xdc405c88bf0dd6 0x1bac1a7869e8d83) (w 0x11bc06580cf01aa 0x10ec0be88870d82 0x1af400286ad0d6a 0xb8c11a864888df))) (q (q (w 0xc3412681c90682 0x11bc3b282e38d1e 0x120c32584b10e0e 0x13dc163825b1072) (w 0x1435686b509b6 0x14da237c4f10d7a 0x136c35e846f0b12 0x13c428888390932)) (q (w 0x98c1a7871e88df 0x182c21d80f308b2 0x235a079c4f70786 0x177400c86550a86) (w 0x3cc22c826304be 0x10ec25882b109ee 0xb1c23784830c16 0x13dc29640f39072)))) (q (q (q (w 0x182c21d80f308df 0x20e427885110906 0x125c06d80fa81e7 0x10ac2e683cb18aa) (w 0x52c3d88527084a 0xe7c4ab452d8bda 0xc445e5861b0a5a 0x18ac33f86830626)) (q (w 0x1df43ce86410d16 0x136c002843b0f7e 0x3cc25a80ff0932 0xc4e278814b1072) (w 0xc4c296c4f70c99 0x3cc25982c70906 0x6143d643139072 0xa443be464d8f3a))) (q (q (w 0x1efa377c7850ef6 0x1bbc326858905c6 0x96c24c84db000a 0x12d416380ff09e2) (w 0x14b4189883901e6 0x20e424180f30966 0x13dc05240f3858e 0x3cc41c84b10906)) (q (w 0x20e4241846f058e 0x182c21d84f10a22 0x17942a08162814b 0x1a9c34c870d0d72) (w 0xaa408082b9174a 0x21cc13184590032 0x5c12180a5096a 0x182c21d82c701e6)))))) (q (q (q (q (q (w 0x29641c8483000a 0x3ce311816d1205 0x2e403788c101e1 0x29440341018fa2) (w 0x51416c824c814b 0x109410c808c82c7 0x2c5a163c3b50096 0xd3435542e3846a)) (q (w 0x32c4e743138c16 0x1de43bd877d102a 0x103433f446f800a 0x14b61ce840b09e3) (w 0x284c49184110a15 0x1a6644c88e48cff 0x1e143af813f065d 0xb8a355c77b0efa))) (q (q (w 0x1dd41868699027e 0x4fc3b942e38f5a 0x205406582e3030a 0x12a43de80050d56) (w 0x2945828839094e 0x15045d185e485c7 0xc4c61446b98d4e 0x1ae2189c4a70876)) (q (w 0x116413282631842 0x1dd405d87988d73 0x1d7c05d87788ddf 0x1e5c16e87aa8de7) (w 0xb6c0b3890285bb 0x1d840b3c9c90c3e 0x1bbc37982dd0ec6 0x205400280d70196)))) (q (q (q (w 0xb8c5a384a9094e 0x19143fc42db814a 0xfc41db8ca70b3a 0xdc428e8d35082e) (w 0x10ec22c834508d6 0x1f3403781330c16 0x126c21d846b006a 0xd418984a5094e)) (q (w 0xb6c21d846b102a 0x55405282e3168e 0x1e240a5860e85b7 0x1a6216ec7a50f3a) (w 0xc341a08235160e 0x22743c587910d1e 0xc2171c46f05ba 0x2562018c9cf01d6))) (q (q (w 0x2ec3b284b51856 0x126416e80310f6e 0x1efc25a87648063 0x205406589cf0176) (w 0xb8c41c803107f6 0x2712018c46f05ba 0x2c1401842dd8aea 0x1232018c0a505b6)) (q (w 0x2ec3af42e38c6e 0x3c12882d08627 0x2ec05980bf0ec6 0x12d406580050626) (w 0x16c0328a6885a3 0x205406b82d08627 0x122c3c442d19072 0x1d8406b846f8ef2))))) (q (q (q (q (w 0x20e425a82d10f22 0x1e92168c005102a 0x2054065816701ae 0x59e00287810fe6) (w 0x2012245c4cb0795 0x2f2c144448d8d16 0x187c34580cb1372 0x1e1440a862b0c82)) (q (w 0x1b322bac0050ef6 0x26fa307c7ad13f2 0x16c0c981bb041e 0x212c13488d3001e) (w 0x2cc05f860f0c3e 0x10ec2ba88150196 0xb4441c81670932 0x29458280a505b6))) (q (q (w 0x10ec18d845882cf 0x20a2107c4a30c16 0x166c29184250b9a 0x11641a283b9076a) (w 0x83c3c6806f01e2 0x11ac1b8846f0ec2 0x73418c860b0876 0x1de43c48699039e)) (q (w 0x1a2c32080cf000a 0x205406587910f32 0xc4168883902ce 0x205406b80a505b6) (w 0x6459d4031814a 0x1fbc5e187ec82cf 0x11be21b83b485a3 0x12842f285410d39)))) (q (w 0x116423580190c9e 0x21cc131894508ae 0x15d651183268a83 0xc6c32a85431675) (w 0x11642ee82470032 0x182c21d826304be 0x60f955e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,57180443811881),(3,141304358510688),(5,117659959222405),(11,391858251249393671),(13,515044718053547161499015979150),(14,96768366002309),(15,1044931881915957381),(16,1044949476249747589),(18,604186074244249544311061151885),(23,12953329760),(24,9408406988325363818548),(32,13825794191),(39,14905261980171605827628),(42,9445881489759759859872),(64,232755699263818610753075855377),(65,68723839262749),(66,9445881489758954455197),(73,74357498236005667501957255),(75,8154397717272777048200),(81,123151745187868),(82,567510734029381717),(83,10738622600),(84,13221716102),(116,79169199677481),(121,1031427681043259561),(123,9445881489758484693149),(126,544759510679549847462585974924),(128,76773025265688126920654902),(130,9261364533069216522436),(132,12483567771),(136,110510717608068),(137,76170591646364754343493792),(144,35737819324445),(166,1139534413736370321),(170,92365956767829),(176,5922750837791199965689772211765252),(177,77380587521253595527061661),(178,1139516821281841321),(179,2353007127724150102368928108003334),(190,9408852893622244475037),(194,1148557006153785504),(197,17531416839961858464342022),(199,77078356052849585382924457),(208,105014636109975),(212,9261089781600605954142),(213,38386826159930250604445725),(215,563013732343971891),(226,67793203938282689045187290295360102422),(228,9445881521098123124919),(229,37479061866046405432672284),(243,1148557008301465769),(256,30239925592079),(258,77075773310486788989911072),(263,28110735422355059039772690),(266,77380587521253595392843936),(270,16040902799),(273,3837314620635906121735),(274,4362461201),(294,9445602263833748250784),(295,9445872482560169549984),(302,727940178971584252433408524311),(303,4026966052),(307,139104663273524),(312,88255606532848564664836100),(313,106115691372716),(319,5172633490890096238072543470608551),(320,104465886920854),(324,1107989974220185750),(328,1148557008100139191),(329,2576098779594782961546606078746642),(330,9076667379610442629270),(331,4612208495363965329461),(351,554006529867948068),(352,77380661434350473758605366),(354,1031430430090764457),(355,37388614636064592880750408825736069255),(357,92919471194247),(358,139100905914525),(359,83018967064646),(360,67707151633324070153257056),(365,9408406988326034923605),(366,33234594565452172490619266906098016320),(369,4612109407376003186714),(373,1819524072808636460),(388,140200686117036),(393,12148088969),(397,27204041057644087159070738),(400,1148524020133937302),(401,9003051565391419875492),(407,1148557006153900192),(409,9482495749231247278216),(427,47832917008403),(436,8560320698775009263749),(442,3837386691975651647561),(448,12027664488512367419431),(449,76473302878739515617616004),(452,9408884439714182586569),(458,122060220784775),(465,1819489987679658030),(479,12839492374438441771036),(480,4612208486565724725284),(481,224306412503116),(497,554659404659050867546205044872),(501,76473782561664169179316385),(509,1157564200911634496),(511,38387453479846891496267846),(512,1098999269653364805),(527,9298059812248247607377),(529,15100813340),(537,35737819324454),(546,14647120165776485146642),(557,6174711876),(564,761196308023361668),(567,554659404806737431020709216392),(571,122060220711062),(574,1013428127551529110),(580,20605062413339159585956242541011763204),(581,1139534415615705294),(582,141304358772860),(604,29017651170518961356374044),(605,4612208489865736052791),(623,1824027674583752780),(632,77380661420849020725223623),(656,4300366066397728991315568547201156),(662,633902378359595182179548192902),(667,76166975773727347460980764),(671,104465886945415),(672,20771540431366234617561439641723641906),(683,1062977070777794724),(686,2576009637333004807194080471728132),(691,1040457421158785193),(697,1076488417469587590),(698,1783461190593511456),(701,1071984270166769830),(703,8523422693281852891271),(708,9408979012007554154656),(724,68726255427661),(727,1157565308946088000),(732,76171329691790631067287748),(745,6644531285),(746,68725651431484),(747,1482836),(775,37782141979270992187793414),(786,134702322122836),(799,30226798351064124178899015),(804,140204578291884),(806,77075736376471746442166326),(819,1153060608667254972),(821,1148536116574019782),(823,4058752127206894788649),(831,633902378470275643323539177662),(834,1153061708313116862),(835,9298185943824139460677),(844,1148518521837527190),(845,1004356048922083357),(847,218254266122244),(848,563017029335293981),(849,213858904293420),(850,222652312633348),(851,224851335888900),(852,468429892288651341),(853,77075219664922918087098396),(854,77077322854956099363471388),(855,436896997912928321),(856,1148518522441482390),(857,9408695262138332397718),(858,77077322859516874266574876),(859,3350811),(860,171522918315097257803761849005425089986566),(861,3252517),(862,123705863176220),(863,3350821),(864,31905183998267545309291568922995761216),(866,3252519),(868,3350823),(869,216057927548972),(871,217707194990636),(872,106113677393948),(873,222105241501740),(874,224854020571180),(877,121332028120386467543837097988),(878,680100174420918345),(879,216060075294796),(880,68725987008597),(881,9334903781686459678748),(882,1139534413736353968),(883,1783494178157273166),(885,7084310920612490575936),(886,1153060604975915181),(888,3252549),(890,3318085),(892,35737685041193),(894,3252551),(895,3318087),(897,222657145061452),(898,224307217989731),(899,217709342736460),(900,222108194734179),(903,29140078370845),(905,3318097),(913,1040435979809554582),(914,8486470663287281696936),(915,633902378470230605125892939926),(916,486445941139087401),(918,47833118335029),(923,3837377668281373466665),(926,1134992872366907445),(927,35061062616829163183874054),(928,292763116058705949),(929,47833118335026),(930,8560329705973257527462),(931,8560329705973257527465),(959,9371909852130196578344),(963,8523260544995784310824),(969,8523595835),(1029,35738154885149),(1030,463922444504809545),(1031,463924093772251215),(1032,69827377741886),(1033,69827377741879),(1034,51682885672982),(1035,463906499438460975),(1036,69825297276990),(1037,69823140833611887920095368),(1038,9408852908468268966048),(1039,3837386676579804168214),(1040,463922444504735766),(1041,69827377766455),(1042,140202833862860),(1043,1071984270166614182),(1044,633902378359559148983006216366),(1045,1153061708313116883),(1046,572017629976780822),(1047,69825297047574),(1048,51682885394454),(1049,34088551882774),(1050,47832917008437),(1051,9445881522748330311893),(1052,6174728277),(1053,1148539965200285846),(1054,572025879938170940),(1055,47834460635191),(1056,9408979018054733832385),(1057,9445872512251077689564),(1058,495453140528439366),(1059,9408979022452780179644),(1060,4095636601008770613294),(1061,9408979022453115945148),(1062,1148557007965921461),(1063,9408852909568585900192),(1064,1040442026653720711),(1065,64987179143083960426365063),(1066,35062686146501874832449572),(1067,74357498236005668642955430),(1068,1040449725517078678),(1069,69827377872990),(1070,63775365832740),(1071,572017632124526614),(1072,572017632124526662),(1073,53332018757661),(1074,1139527817807634633),(1075,69827377872958),(1076,9445881522748867313852),(1077,1031448024156020871),(1078,572024229194113079),(1079,5637570588),(1080,106115355779241),(1081,3691421732),(1082,688180),(1083,3320765255823988736044),(1084,968384434159108228),(1085,1107986125593690175),(1086,9335047902374241239068),(1088,1108020212937572502),(1089,1148522370866495638),(1091,5839167556),(1093,4280113054991763529764),(1095,77380587606836832189685934),(1096,1044947826982305928),(1097,105015844151461),(1098,100617327526020),(1099,855784546259771542),(1100,140200551833772),(1101,8227819877804515295294),(1102,810736450055700532),(1104,55531511914569),(1105,1153060607593250925),(1106,563013729055580196),(1107,116010759012502),(1108,1139534415481462938),(1110,63777379221555),(1111,9335097462319832735908),(1112,15053115172981817532478),(1113,5172588911144595985586886911590536),(1114,9076622334266440728708),(1115,1153060608667254963),(1116,8560158544446727987336),(1117,572008835561480214),(1118,968374537145335958),(1119,12282159236),(1121,1153060605781213341),(1122,55529364168745),(1123,571992890495352870),(1124,63777244938293),(1125,69823350833184),(1126,9445881522749001547998),(1127,3320765255821304053764),(1128,2140029502323630850052),(1129,139100905971886),(1130,522450545815232548),(1131,30226466255621554296102916),(1132,8560316187477995470984),(1133,572010484829143110),(1134,76473561146694288360972484),(1135,9335097462319832473764),(1136,34088551882790),(1137,75566866777478066511241399),(1139,572025879938302044),(1140,571992890495377446),(1141,436895898602479645),(1142,8412616123095850721344),(1143,51682885673030),(1144,562985691106377760),(1145,97311141625888),(1146,454914145604223049),(1147,8412616116498780954676),(1148,563000536660975669),(1149,38387896237737305700835372),(1150,8412616117598292582454),(1151,4612235521359776161861),(1152,77380587633871627382128813),(1153,1098981675453816996),(1154,1040433780048076967),(1155,9003042535651304448173),(1156,54429986775078),(1157,563013732344234069),(1158,106115557138606),(1159,77380661434351023514378446),(1160,563000536661000252),(1161,46733808017444),(1162,463926292795432998),(1163,108309680660562),(1164,69825297104947),(1165,609126650398519927660924878935),(1166,122602056810528),(1167,887272904441110610),(1168,35737819201558),(1169,9445881522749001547966),(1170,6715317457704702353462),(1171,30240126844950),(1172,62870636653085369849487502),(1173,4612208482717434028061),(1174,1107989974219931699),(1175,436896998315434013),(1176,53332622934045),(1177,122060220833975),(1178,292766963879641105),(1179,7084252354570109820981),(1180,69827176357953),(1181,4280131071041755045924),(1182,77380587633871626778149068),(1183,572013783363952662),(1184,4058752127208035762198),(1185,4026982453),(1186,562996688168853533),(1187,139650863194285),(1188,1148549312122667180),(1189,9445602264932655825053),(1190,1040455223679312073),(1191,118210789040275),(1192,9408965501208202059959),(1193,106115557081245),(1194,55531042127940),(1195,8412616123095850827840),(1197,572025877857574941),(1198,9003038032051945513128),(1199,1107994922022486151),(1200,139654017376430),(1201,38387490413869084560539692),(1202,453117490250211826354417614911),(1203,8781695141208258961583),(1204,69824827285557),(1205,11208491143),(1206,69827377684535),(1207,9445602261084499345565),(1208,9445746396615486808224),(1209,9445872500153832251552),(1210,9076838540034976899143),(1211,10738647173),(1212,9445602264932722991264),(1213,1040435979809603759),(1214,47833118335014),(1215,69827377725500),(1216,468430991934283783),(1217,4990022472863264745527480802885670),(1218,9445602263833748177041),(1219,1148524020133937318),(1220,9076843046387409870919),(1221,3837386689776091471910),(1222,68725315903517),(1223,126457259827241),(1224,117661166788679),(1225,463918595878494230),(1226,9076843046387410083975),(1227,68725181661213),(1228,122604070346814),(1229,619037123143232545580559597714),(1230,69824827531286),(1231,124807187701924),(1232,9445809432165856174240),(1234,9445872500153832145056),(1235,1013430327111630998),(1236,1148541614467629206),(1237,1153027618216861757),(1238,391858251249369095),(1239,15301681193),(1240,1040432131183132807),(1241,12214525975),(1243,9445881522744773197999),(1244,1107986125795221654),(1245,4021858607171692167176),(1246,109407715909714),(1248,8560329696077853819015),(1249,1148541614467727510),(1251,9445602261084432236694),(1253,56631627399206),(1254,69827377684545),(1255,1148524020133961878),(1256,9445881522745175892149),(1257,6494006103054195196039),(1258,139101174472878),(1260,9445881518900173586611),(1261,633901773896676369315980345541),(1262,13422633001),(1263,1135007169977704471),(1264,69827377766429),(1265,1148518522240204950),(1266,69823350931488),(1267,14295384198),(1268,1745030),(1269,69823350874141),(1270,633902378470275642222282490038),(1271,14647138180724011745284),(1272,222657480679500),(1274,1026930678417924150),(1275,15435898981),(1277,15302295669),(1278,5192923331761572835450359744471250),(1279,9408979013657022865618),(1280,454896551270432809),(1282,968391031162069127),(1283,7047444454062500708488),(1284,1098981675319574661),(1285,77380587534764394274947232),(1286,3136320334185749331972),(1288,46733808074805),(1289,9445881522749001416894),(1291,106115355779217),(1292,69825498677280),(1293,869298093987987519),(1294,69822679760918),(1295,69825498669118),(1296,1130538760830238870),(1297,217707664891948),(1298,53332488708128),(1300,53332421550112),(1301,522470889196527684),(1302,572010485097168925),(1303,9445881522747390746814),(1304,130307430523052),(1305,45633893752854),(1306,887303695062114436),(1307,35737819283488),(1308,122604070322238),(1309,3837386691973973729321),(1310,69826371133495),(1311,7674777890300112208007),(1312,77380587633871627382005948),(1313,69822679752751),(1314,247725470047715335),(1315,9408979023552426025150),(1316,121503820193874),(1317,2576173057811192995662985037332508),(1318,8523620411),(1319,53331616145440),(1321,3837386693622905561120),(1322,563013731270230075),(1323,9408965508355497582782),(1324,69827176046639),(1325,69825296998447),(1326,9408979022453853921468),(1327,4575283472122610548780),(1328,4575283472122811891761),(1330,3542180230654153293840),(1331,3320778767723590647824),(1332,12147802244),(1333,38387232159441056772317225),(1335,4612208486566060204064),(1336,55529028624425),(1337,563013731270271035),(1338,468430992672219143),(1339,4280086028997496553522),(1340,59380540940324),(1342,4612154448320548937801),(1343,3837386691975785865248),(1344,105007051849766),(1345,4280131071041889673284),(1346,14610258205025279508553),(1347,1139516820879220900),(1348,4280113054993441464356),(1349,200664764760108),(1350,37480722140567033904218156),(1351,69825297104955),(1352,69825297129531),(1353,141304359002176),(1354,141295700901952),(1356,9076870067985376272585),(1359,4685909891720273322016),(1360,1040449725718405270),(1361,68723839295520),(1363,69826370846779),(1364,4021840617514677665836),(1365,1837529677708247086),(1366,563003286044188704),(1367,68725584339004),(1368,1819489987478298665),(1369,968389382095954055),(1370,69824827367479),(1371,67103315764160739926622246),(1372,8560329699926614810760),(1373,1144052852139499615),(1374,563003286043754525),(1376,121502545199136),(1377,77078245480477032680317118),(1378,9076798001593969074199),(1379,981902929958609095),(1380,70126110207819738898301060),(1381,76473782561661418051313829),(1382,77380661420849021262217422),(1383,77379812613877415105822880),(1384,8191322751502737924134),(1385,999917328266616967),(1386,1040453574142902404),(1387,139654017458350),(1388,3837359659931050475552),(1389,1067478469435760772),(1390,463901001544548359),(1391,468430992672694351),(1392,140202431144134),(1393,4612235521360849805365),(1394,1076486768202145926),(1395,122608969900183),(1396,53332488675360),(1397,436900846606229533),(1398,553999385324347465),(1399,571992890830938144),(1400,104465885880343),(1401,9445746397715132653728),(1402,110016824845891426551504937),(1403,3837377677628094857224),(1404,609136020865038158979241525385),(1405,1108007568553951415),(1406,9408979019154983493822),(1407,118210789040294),(1408,1035950523265114246),(1409,53332153114646),(1410,51682885673015),(1411,83019436843093),(1412,30225949719762040749342724),(1413,62870636653085369849487496),(1415,88517196365916),(1416,76473782561666368001245357),(1417,7121298999746791473297),(1418,53332488675408),(1420,55313042283370591749333065),(1421,572025878663045180),(1422,53332153073729),(1423,1108003720128938134),(1425,9003042553245503996105),(1426,563003285842878496),(1427,1098999269653364869),(1428,4685909891720541642781),(1429,53332488675357),(1430,69823350833169),(1431,9445881514501254799550),(1432,522453294460059677),(1433,382841706145816605),(1434,1040449725517054102),(1435,9408979018054733668509),(1436,77380587633871626241056925),(1437,287232315396014416789659238404),(1438,1148557008569901229),(1439,14647165178680061501444),(1440,76473782561666368001384636),(1441,9445746397715132317841),(1442,1108003719927685270),(1443,53332622934081),(1444,292768063391268881),(1445,572025878461554743),(1446,1108007568553951367),(1447,53330676473904),(1448,1108003719927357575),(1449,4686035998007800373303),(1450,68723503702066),(1451,68723503718453),(1452,1044931881915957383),(1453,1139528917520589001),(1454,138003609215111),(1455,1139534415682830529),(1456,8302034753246612496544),(1458,9334921796642577686697),(1459,123709488226439),(1460,571992890830938160),(1461,9408852908469007302810),(1462,1153061706366836926),(1463,1153060607123661005),(1464,936859236700815493),(1465,571992890495377430),(1466,1108007568822427783),(1467,9335097462319832506541),(1468,127008023060627),(1469,436884902144081949),(1470,7933032307332180639879),(1471,8560329674634894049415),(1472,53330676531260),(1473,1108007568822427798),(1474,53332153090118),(1475,8560329682331811217544),(1476,110511657238663),(1477,110513200824455),(1478,69825297080375),(1479,6752256010987735302238),(1480,1148524020133838998),(1481,1139534415078768836),(1482,1148557009039925461),(1483,1040432131183288470),(1484,9445872506202152755387),(1485,118209782030471),(1486,1144037465621381325),(1487,9335178535360133562461),(1488,110512261300374),(1491,562985691710398496),(1492,51682885427238),(1493,12147900550),(1494,1482886),(1495,10537287814),(1496,1286278),(1497,139654017433777),(1498,1031427681311695017),(1499,1040435979809603750),(1500,47834460635158),(1502,38386715538020300621275180),(1503,1139514621720789020),(1505,1040457421293019305),(1506,4612208489316181639228),(1507,123709689569481),(1508,15435898953),(1509,77380587633871626241040558),(1510,53332622778385),(1511,122060220711095),(1512,16617114660564635238629881849370001412),(1513,4612208486565254938669),(1515,1765472083670319150),(1516,35738289143837),(1517,68723839320093),(1518,1148541614467629239),(1519,53332622876701),(1520,69825498677277),(1521,69825498619933),(1522,626473226745202394265299959840),(1523,968374535937245319),(1524,47832447205414),(1526,9335097462319832539309),(1527,9335178535359059173437),(1528,4021858626415561875526),(1529,1153061705090981983),(1530,1067469673342738564),(1531,631423777755100336306609701014),(1532,572025879535558743),(1535,40878466961410820634091620507504132230),(1536,74357498236005667703169159),(1537,73753035317191154398240964),(1538,1153060607592603709),(1539,1153027620231053457),(1540,1153045214430617760),(1541,114905475432480),(1542,1148557009173881015),(1543,130307430383793),(1544,1044945627622998087),(1545,1031445275242807497),(1546,30240126869509),(1547,31435871794169839217975337),(1548,4026966066),(1551,69825297096763),(1552,522473085669359621),(1553,9408979023553500029150),(1554,463901001544704022),(1557,12282405015),(1558,33539064520742),(1559,3837386668333064380454),(1560,92918531563652),(1561,77078356151936474907336882),(1562,1044935730206638215),(1563,116560313417863),(1564,121502545084448),(1565,9408839397120100843670),(1566,47832447107091),(1567,4612235521359306440781),(1569,563003284634443793),(1570,463924093772177430),(1571,139652338819167),(1572,15302459497),(1573,1144031959606591520),(1574,8523538487),(1575,85771571437601),(1576,77077544414117043620905126),(1577,109957673000977),(1580,1148541615004565708),(1581,122060220457095),(1582,122060220211335),(1585,123709689569425),(1586,77380587633871626845257901),(1587,77380587633871626241147053),(1588,53332622811168),(1589,1008928926910300366),(1590,240187571441019956135555612716),(1591,1044935730676441223),(1592,126452360929359),(1593,30829305680793252013326340),(1594,69825498456124),(1595,1144037465621504206),(1597,9076870067985376010409),(1598,30224768984008543076139012),(1599,572017631654699070),(1600,14905261978522136944672),(1601,122060220588179),(1602,522473085669359657),(1603,1153045214430625985),(1604,8781690621112601616550),(1605,999917328266281095),(1606,118211661512887),(1607,58337533764411983830040709),(1608,572004986935435337),(1609,864795044384989340),(1610,1783478785128718412),(1612,77078245480485829779841196),(1613,382841706011574301),(1614,222854899623056136557652131844),(1615,563003286044188737),(1616,1071983720276615337),(1617,563013731605979218),(1618,963883583378350217),(1619,30830929165428868883472390),(1620,1108003718115508390),(1621,4095641109555126394930),(1622,463904850171043881),(1623,3837386668332997222408),(1624,38387490413871833339609132),(1625,436895898468065297),(1626,69822679662614),(1627,47832447229990),(1628,122604070346807),(1629,423386199232012307),(1630,69823350833181),(1631,118209782218888),(1632,51682885550135),(1633,10537189508),(1634,572008833883758630),(1635,9076798001592157913238),(1639,118210252169382),(1640,1842007985816510510),(1642,563013732344225877),(1643,1004372540053184550),(1644,1035941177416278183),(1645,572025879938302012),(1646,11073454133),(1647,87970997739655),(1648,1035941177416278159),(1649,563005485268770889),(1651,572024229798355023),(1654,35062686146509021791985669),(1655,69826370871355),(1658,143617668984422448746939432964),(1659,3800452665381587591190),(1660,563013732344258651),(1661,563013732343963701),(1662,13221158997),(1663,436895898468458528),(1665,30829748429675369062522886),(1666,468426593351049284),(1667,4612235521359440683085),(1669,427877702889340951),(1670,52231164887063),(1671,554003234286264358),(1672,33551012273072582468943916),(1673,53332152950839),(1674,53332153114679),(1675,468430992672546863),(1676,35061247124809994245414953),(1677,240187571441019951737509085201),(1678,436884902143926289),(1679,436895897461628957),(1680,9335115478367811158180),(1682,122106193546838133239447581),(1683,9408979023552627589310),(1685,8264961052936927633493),(1687,572025878461669447),(1688,37480242601799905253621788),(1693,727940178934492589958258294790),(1711,35737684967453),(1717,55529364168749),(1718,55529699713069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2705829,get4 s2705829 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2705829 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115c13286b902cd 0xb6c3f8464588b2 0x1a1c5e188008c9f 0x1a7612b8b968d0f) (w 0x10ec22c86c108d5 0x1ab435a817d0c16 0x8d41a0417d8d7a 0x1d92360c68f061a)) (q (w 0x2c1c34c86c102fa 0x1435e86ad0d6a 0x5f632780a5131a 0x10ec0be82430a81) (w 0xc416d80a50c16 0x1c9c2da869882fb 0x141427f88bf0796 0x21f43b285890172))) (q (q (w 0x1aac29b832f0b5e 0xcba29bc6bd0d5a 0x1df43bd87850296 0x148c2e688cc8a83) (w 0xee41da859b084a 0x734315860b122e 0x22ca291c06f0d32 0x148c29687870b36)) (q (w 0x118c229806f186e 0x18ac0a480050876 0x148e320814b0f3a 0x255c24c861b18c9) (w 0x1a64291852d88ae 0x1efc32085af160e 0x182c21d814b0f3a 0x14b2291c0050a82)))) (q (q (q (w 0x1bac32085af073e 0x32c34c86c10f7e 0x1504291864d102a 0x182c21d853701fe) (w 0x1ae463e4523800a 0x115c22c801903ba 0x2054068887304c6 0x5f42918243002e)) (q (w 0x294002860b0876 0x193c018825b05b6 0x5040a48748802f 0xd4158860e82fb) (w 0x15f40ca82cc8a47 0x186c2cc85391096 0x15d2296c627099e 0x6434f8b3b1ada))) (q (q (w 0x128c123825f0636 0x49c2118c9b055e 0x10ec22c8457006a 0x2e843e744238c16) (w 0x13fc05880fc8a6f 0x1c9c2c482df03e6 0x191412082850622 0x1a64315868b019e)) (q (w 0x126429b8ba10f3e 0x1d9c065843b08ae 0x1eb207ec0cb1742 0x14b43d441f38d0e) (w 0x186c3fb431191fa 0xa144db8b971796 0x1d8a296c6410c56 0x1794120852d0622))))) (q (q (q (q (w 0x1a2c06786a50e12 0xd3c698848703e6 0xe7c1bb8373069a 0xd41b880cb01fa) (w 0x116422b83d50932 0x2e5c3e540fd8876 0x2e84383879f06fa 0x97c18d80190d3e)) (q (w 0xabc2518241048e 0x108c0aa80fd1936 0x11ac29180350196 0xb6c32780a5102a) (w 0x10ec22c845707aa 0x3f63058031002e 0x1ae400c82ad18f9 0x90c068887304c6))) (q (q (w 0x148c22b845901fa 0x5c40a846b006a 0x14305843b0062 0x12a43bb4017814a) (w 0x5e00b88068063 0x29612689c713a9 0x1d1a07ec251172d 0x7ce2cd8b970c02)) (q (w 0x85216dc4f9002d 0x35c4ce42158d22 0x17942b18ca68623 0x33c14983738636) (w 0x19cc1fc80350c16 0xdca149c43b08d6 0xfe414980d104de 0x11642358673006a)))) (q (q (q (w 0x20e440a84b10942 0x182c21d86351022 0x1a440b1426f802e 0xa4e31f85e482c7) (w 0xb142ce88710385 0x12a43b9437382da 0x4fc243c8390847 0x2d94139853e8a47)) (q (w 0x148c00787f31a56 0x52c05980bf04de 0x11a2291c2db02aa 0x6ea234c8150196) (w 0x11a2296c19300b6 0x55429180b3017e 0xb6c137446985b6 0x148e254883884df))) (q (q (w 0xd141b882c711d9 0x11ac079853f032e 0x205406b879d08b2 0x1e72163c60b0876) (w 0x83444b899d01ae 0x9a446981930376 0x148c3db8149058e 0x3bc0758765001e)) (q (w 0x1efc05d80b3017e 0xb6c0aa801704de 0xe7c16e426988d2 0x32c375845908d6) (w 0x9a4305843b102a 0x1e5c16d815508d2 0x9a61a78c9c82ab 0x80c0c686c91555)))))) (q (q (q (q (q (w 0x19e466283f90ad2 0x11ac01a800505e2 0x63600b88150876 0xfe465382b312c5) (w 0x4ac33c831b064e 0x128c1ea82f7019e 0x2ec41c84590ebe 0x2a4440a846b006a)) (q (w 0x554002843b05b6 0xcb2137c60b002e 0x128414942c783ae 0xa4e305843b0c6a) (w 0xbdc067820f1495 0xf5440a846b139a 0x20e4305843b08b2 0x11641d08b1d002e))) (q (q (w 0x55421d82db08d6 0x2e843cf42dd8c16 0x3c2ce8c6e8743 0x1d62234c7c70fda) (w 0xc4e18980f10292 0x8a418984690f49 0x258c1598329043e 0x4ac3538ca706aa)) (q (w 0x19e452588b107f2 0x24e417b80cf0c76 0xd40658a91139a 0x5c40a843b08d6) (w 0x2ca43b9431387aa 0x2fc41c84590626 0x9bc16e80bb0166 0x5c0aa843b05b6)))) (q (q (q (w 0x55416d818d0c16 0x2f0c4b08c7a82ab 0x5543cb418d8c5e 0x9be0ef826082ab) (w 0xd3418d82470525 0x77c00c8270848f 0x9c6158865504be 0x2e8400780b10ecd)) (q (w 0x1b441d086d10a7e 0x33c35380110f7a 0xf0c12386bb04e2 0xb9425086e7094e) (w 0x251431a8d070196 0xd442d83f908b2 0x115c21d860b08d6 0x182c21d8811102a))) (q (q (w 0xb6c0aa8017000a 0x1eec0b18800848f 0x1baa0b1c1990ee2 0x292a052c537014a) (w 0x14441ea89eb05ee 0x2e3a138c43b08d6 0x144424481630c76 0x58c067820e82c7)) (q (w 0x32c1a7834d06ee 0x29434886ea82c7 0x52c3de40a58a6e 0x9c40b180a5041f) (w 0x10ec40a80cb08d6 0x91c16d8155002e 0x14743f740a5910e 0x126c067831a82c7))))) (q (q (q (q (w 0x221c1a6837705a2 0x10ec2358371014a 0x19e2138c2db102a 0x31d2149c2eb12c6) (w 0x34c43818293055a 0x18ec49c429387aa 0xa4e1be829285a3 0xa0418e819902c5)) (q (w 0x19e42ee82e504c6 0x329c1f883f90ce6 0x2a444f582d10526 0xd406583d50c16) (w 0x1f340f987fe82c7 0x74c0ea89628527 0xc1c18587930cf2 0x2c4007853f05ca))) (q (q (w 0x1fc2168c7730172 0xa4c3de82d10936 0x1fc2149c37107aa 0x10ec14982d191d6) (w 0x11ac13881630196 0x55400b843b102a 0x294443824705b6 0x58e0f681d2814b)) (q (w 0x1eaa123c6c50e0d 0x143c18839014a 0x2961e883a6800b 0x1a7c36783011161) (w 0x307c00c81dd0d4e 0x1164132826307aa 0x25a400b42718486 0x254a002c00502aa)))) (q (q (q (w 0x4fc126896f045e 0x5564b08578802f 0x3224140821b12c1 0x7ce0cc81f3172e) (w 0x237a149c3d51a61 0x139c5a342db82d6 0xc1e1e983a685bb 0x2dfa189c8df03a5)) (q (w 0x52c10a431b8b36 0x166c1c888d8863b 0x2ed44cf83128653 0x6fc0e1820b11a6) (w 0x5b4037859d0627 0xf460a183388743 0x149a234c0651861 0xf141e383e10a1e))) (q (q (w 0x15da244c93d0cc2 0x5b418945239766 0x15540158bf48627 0xdbc40d45378ab2) (w 0x8445d98ad7078a 0x66c42883910af6 0x61c2b6454180be 0x15d630884548ac7)) (q (w 0x16263b082d90f15 0x183e05c80a7001d 0x18fe2e286271845 0xfa4322c48f09ad) (w 0x193e1c583ca8c9b 0x402245c4bf0915 0x16ec2bd41018282 0x1a9e2e283988d0f))))))) (q (q (q (q (q (q (w 0x3a355c0191421 0x82c0d246ad92be 0x1ad61508a1a834b 0x288a35cca8b0b59) (w 0x57443b46bb967e 0x3de09f80f68d7b 0xdfe1bf837d119d 0x1a1a360c18911a1)) (q (w 0xcc4637468786e2 0x252441346cd8a7e 0x13a375cbb704aa 0x8bc447404f85ce) (w 0x97a173c8c305b2 0x59e30c8a1102ce 0x1572377c1dd0395 0x834447455d82ae))) (q (q (w 0x1c0659e83088de7 0x104450947098d06 0x1cfa385c6410d02 0x3014394470d8e1e) (w 0x7a4184471184be 0x4fc4618869067a 0x2ddc139471585b2 0x259a38bc33d0686)) (q (w 0xb5c4ea82731342 0x156238bc5390e2e 0xe0e30d85530706 0x634139822f0675) (w 0x179c2f585228e33 0x18cc0938665067e 0x31fc339851d05ca 0x329c1f783f907e2)))) (q (q (q (w 0x20e424c84a50936 0x236c40a8371006a 0x148e336843b09ca 0x1eaa38dc9af0f05) (w 0x52c38b871d8622 0x160c291871f8fe2 0x1562393c0050e36 0xa84443834519ba)) (q (w 0x1c6c30d85390e4e 0x148a393c0050b06 0x93438e45238b06 0x143938523005e) (w 0x1d1e43881c08a47 0x52c18887170f3d 0x31243b3892f0f8e 0xb64482874700de))) (q (q (w 0x1c9c29182d70592 0x148e3ff80050b06 0x284c385848f0795 0x211c43483e90e02) (w 0x1c6c30d88070c4e 0x1d862e38afc8e4f 0x1c6c403870113aa 0x23ac3b947278e4e)) (q (w 0x52c3f887798876 0x1e0640380f7030a 0x211c509848f0cfd 0x1e1e30d86270e02) (w 0x79e40381e70fe1 0x1e1e0c2814b0f0d 0x1c9a3ccc5c70af1 0x1429187ff0f02))))) (q (q (q (q (w 0x1e064d988148a47 0x12a42728b0f0e2e 0x2ec3b9871b0b06 0x1e5c38d85830e3e) (w 0x1e5a38bc523000a 0x24140de471f85a6 0xb140b682db10e2 0x2f7c3b9481b8a72)) (q (w 0xc7405d87f109ca 0x1c5e38b85230f2e 0x24143c6806f0e8d 0x21f616b82c905a6) (w 0x1ffa38bc7170ffd 0x34543d747278e4e 0x63c326886890ff 0xc7405d8807109a))) (q (q (w 0x63e22987970c3e 0x1e541d089f70fed 0x21f40c7464d8f96 0x148c38b87270c9a) (w 0x1eaa0c7c0050b06 0x14e416d83110e32 0x148e33685831892 0x148c6248787100d)) (q (w 0x16543c18bc908c6 0x36c3914523873e 0x23ac0f3464d84e6 0x3c32687ab0622) (w 0x1e5c438801f16b2 0xb5c21d89050ee6 0x2f2416982d90592 0x63c2ca87830a46)))) (q (q (q (w 0xe0a00fc0050b06 0x23ac3b980b9122e 0x96c348843b0fe2 0x63e38d85830c16) (w 0x1a443f880bb090d 0x1c6c29c818f0f2e 0x63e00f80050ffe 0xc8e1b1816f0645)) (q (w 0x121e3f88bb10ef1 0x205441c80d104e1 0x10ec12189ad11b6 0x121a138c4e50c16) (w 0x3a243cc490afe 0x2f92291c6cd0c9a 0x1d341db81310aa2 0x8ec1178ad70be2))) (q (q (w 0x66c428857b0afa 0x186c346831b0722 0xc8c007806f0a72 0x1b34007431b8c36) (w 0x1394058831b076f 0x1e9218dc61b0646 0x148c3b1464d8a46 0xc44326892f0636)) (q (w 0xb6c30d86910646 0x1e7a18dc5830a72 0x2e413880b1076e 0xc6c3e3892f0ece) (w 0x1e5c3488583090e 0x118c6238b048637 0x1a3418d88068647 0x28242a08a688637)))))) (q (q (q (q (q (w 0x1d1a1dbcc490b06 0x22e41db8253120a 0x187c40d8c4900de 0x7c34684530636) (w 0xc6e0028583031e 0x9c43d486cd1761 0xdcc3ca892f0ee2 0x1fbc401806f0fee)) (q (w 0x9c62c187cb13ee 0x1f1c3c6892f0ecd 0xb4c48281c100de 0xb5c19a82c905b2) (w 0x160c0c782710636 0x7c3468691000a 0x2e4291871c831f 0x14e416d864b152a))) (q (q (w 0x206c3cb892f0ee6 0x2f2462487830fe2 0x1a440c7839f0b2a 0x7e0028583003e) (w 0x1dca0c7c2110b99 0x93c00b814b05a2 0xe843cb83110f56 0x5e21d87cd0ff2)) (q (w 0x205424781c91365 0x21a442383e909ae 0x3dc30d851109ce 0x201c3fc81e70c82) (w 0x5e2298783002e 0x1b344758bb10ee5 0xe843cb83110f56 0x1f343c187f90fe2)))) (q (q (q (w 0x161400b8691152a 0x10ec00285830b1a 0x1c7200bc01f0c96 0x1e0c03787470322) (w 0x160c16489d50f9a 0x142c68017000a 0x139c3c040f7803e 0x1bc0f387470322)) (q (w 0xb244ea87cd0f06 0x3dc002858d0b06 0x1200bc01f002e 0x5e00f80170b16) (w 0x15f200fc21112cd 0xc243b040f782aa 0x1c320aac9d505ae 0x5c3de41c983ee))) (q (q (w 0x74c4828798802f 0xd7446e41e78c4e 0x17e02f83288423 0x9c632184c50cd1) (w 0xe8a168c5cd1245 0x1354330431b8d4a 0xbd439f43298b62 0xd762ae8260866b)) (q (w 0x24f21d0c24510ed 0x1c2c16843b787c2 0x121e14d82e085a3 0x1a921dbc3b70cc1) (w 0x16d43334523869e 0x259a2a0c2cd03a6 0x54c130464d8b8e 0x2bc24a84508d9b))))) (q (q (q (q (w 0x2be12a88e3053e 0x30ea14fc0271469 0x18b454c44518a0e 0x1c5e30388e6892b) (w 0x2a32194c61b0651 0x185c610471983b6 0x1d1e2c68cae8e4f 0x305a3b0c62b1931)) (q (w 0x18c466347798b26 0x1e1e30a8cec8f03 0xa5a3cac61315c5 0x18445e242978c26) (w 0x20563098bd28f33 0x24aa40dc611187d 0x1a3438a48518c26 0x21f630386568e2b))) (q (q (w 0x1522442c187185d 0x17f40d448898c2a 0x20609480808353 0x2142094c147191d) (w 0xd344aa4851857a 0x190c25f8488911b 0x198c60783428913 0x22ae0238698913f)) (q (w 0x12641a281050cd1 0x22c65208868820b 0x9ac434895d02c5 0x11620b1c9b713a2) (w 0x22fc078486984d2 0x22e62828af29167 0x58e30f825102c5 0x1ffa460c9890cf1)))) (q (q (q (w 0x2b9c3b048cf8306 0x171c2cb828b0b02 0x2bc0e9864d033a 0x2be44c862b0a72) (w 0x324c168829b0629 0x23460a58a0a8ec3 0x115a46ec255015d 0x160c21d8887020a)) (q (w 0x1e0a082c60b000a 0x234c05748df8b1a 0x187c40386410c9a 0x1ffc29c8bed04a2) (w 0x2be2c1871b11be 0x236a472c9dd0f05 0x329a357c43b0d5e 0xd441c84a50936))) (q (q (w 0x236c357843b08da 0x24e201ac43b09ca 0xbdc33c46af8c66 0x139446d85611073) (w 0x74a473c0050876 0x9c41e548dd91ba 0x186c16688dd0b66 0xb02138c64d0c82)) (q (w 0x1a2c1e584ff097e 0x1dcc49787f10583 0x114c231838904e2 0x160c47285390422) (w 0x1ffc136871b0c36 0x9c6002879711be 0xdc42be817912f9 0x35c00285831772)))))))) (q (q (q (q (q (q (q (w 0x1ffc29c88070c4e 0x1eac00b871b11be 0x17cc30082848c9b 0x9c439687aa91bb) (w 0x1c8a138c0170f2e 0x15f410d8371059e 0x160c317819d12ce 0x11aa167c539000a)) (q (w 0x18bc17b84f91182 0x201c2c188c18876 0x237c3ff853904e2 0x1c7400280170e36) (w 0x3a138c271100e 0x2bc32648ed8722 0x14231845304e2 0x1ffc29c88c0815f))) (q (q (w 0x142c1871b11be 0x2bc38e8017015e 0xa2c1728678815f 0x15f42bd86010b76) (w 0x236c23683710196 0xb72138c4e50c5e 0x1584235464d8932 0x1c764fb87f88ac3)) (q (w 0x7040f1802902ed 0x31240378583170e 0x2bc002871d0332 0x230461580fc9183) (w 0x3f6002871d015e 0x23063d5872d0f2d 0x221c5dc83451821 0x1eac06b80050b06)))) (q (q (q (w 0x14624806f01fa 0x9540f340fd815e 0x66444c8bb70c02 0x24166088bb883cf) (w 0x2e1248bc21b0319 0x2bc5e183710876 0xd4401492381fa 0xd44738806806b)) (q (w 0x2c0a01ac0051792 0x4142d986990196 0xc00081670542 0x186c3ff880f11ae) (w 0xf5405780051792 0x10ec22b849b110e 0x3f429e80350c16 0xe4918797002e))) (q (q (w 0x160c16781e70319 0x160c29c82db000a 0xd605780fd000a 0x1eaa001c0030fe1) (w 0x41600b80031a26 0x1e5c082872d0f49 0x402001c0170006 0xb042358c3709f2)) (q (w 0x10942158371073a 0x1f3403783bd0772 0x160c21d845308c6 0x9b400180fd015e) (w 0xd444383451792 0xe00b88c1000a 0xc4a00bc06f0f99 0x142c180b308d2))))) (q (q (q (q (w 0xe00180fd015e 0x24f201ac1590e21 0x13441e540af8c86 0xc3438540fd8986) (w 0x4160aa88468203 0x59e19f8233111d 0x18743208901106d 0x1b8c0e489d4831b)) (q (w 0xa8c55841c98542 0x1e5c39487f88583 0x98c172892c859f 0x904145433f864e) (w 0x27541318273033a 0x109631782a105ae 0x1a92234c1571a75 0xd942ad471182ae))) (q (q (w 0x722394c61d0b62 0x1bcc1a141c98632 0x8340e946f3867a 0x6643178bfe901f) (w 0x230638c8546911f 0xda629c816f06d1 0x16ec2bd88271235 0x176c40c867305ca)) (q (w 0x9c631784e504e2 0x22da413c9171941 0x22de2fe860313fa 0x235e15282b30da5) (w 0x239e15482b90da5 0x57c39383511115 0x222e122826286a3 0xb942c08601176d)))) (q (q (q (w 0x217c40c83710b76 0x217e317846d08e2 0xb1e15682c704bd 0x11c2480c6171909) (w 0x245e06c8279006e 0x32841b885bb10c1 0x66413848619786 0x2f4248dc59b04e3)) (q (w 0x248e121815902a6 0x142a495c3a30659 0xb82285c3c5078e 0x110423642e1853a) (w 0x1a7c06a89ee925b 0x24be2218cba81ab 0x31a428e8a2d1509 0xc040bd88e09293))) (q (q (w 0x1be419a832492ab 0x1be64ba846a866b 0x67c14582e517b1 0x98c120800f01be) (w 0x1dcc157862f0c1a 0x255e05a80c1017a 0x5243a080e90f05 0x36c34e4959824e)) (q (w 0x25764f5876c8d3b 0x52c34884250de5 0x132430e860d0f7a 0x10964ab80c1117e) (w 0x136c5af84f90f81 0x206437c867892af 0x1e5c21287f08df3 0x31344f58762884b)))))) (q (q (q (q (q (w 0x1ddc09087ae92c3 0x258621280bd12c2 0x2524b3c9690f81 0x1a443794087810e) (w 0x250c15087bd12eb 0x1e740e4897492fb 0x3c402d897d0ef6 0x1e720e4c02d0c1a)) (q (w 0x3c0e4814b12ce 0x258426484250c3a 0x1f020e4c0c1016a 0x1e223bdc79d189a) (w 0x10940e4879b189a 0xf7420383ca8393 0xa844ba877a87bb 0x255c306883104c6))) (q (q (w 0x32c264861d01d6 0x1dee0e4842512c2 0x10d450382330681 0x304c4ea807d01da) (w 0x2c3328c67017a 0xf2c32184490912 0x1a442988c0916de 0x1e2455a878b113a)) (q (w 0x13240e4877b0f36 0x2e212861d08c6 0x24bc0e281ff0da9 0x110c0688c3d06ae) (w 0x90c3068a710aba 0x346439894303ba 0x34406cc0d91489 0x25a43d240d18486)))) (q (q (q (w 0x109400587910fea 0x3b635786648017 0x2aaa0e2c93b1401 0x9cc39141c98daa) (w 0x1abe1b68b92884b 0x1dee001800b0fb5 0xd041a1821313a9 0x16745b683bc8f13)) (q (w 0x4023c8c70106c2 0x1c9c1bf41018c56 0x19fc261893c86ff 0x18ac148830d0a16) (w 0x10da285c6410c3a 0xd843c883bd16de 0x1eac4d98cf68f23 0x130c2248460913b))) (q (q (w 0x26cc238493b8c3a 0x2c9c45f495789ce 0xb442618449112e 0x255c315830d0cfe) (w 0x187423187ff06ee 0x2d400748978a22 0x245c17f8d0292af 0x259e1218c2492c3)) (q (w 0x2bc2173c4d305cd 0x22744c58471061a 0x1f344c8878309ce 0x203244ec4630ffe) (w 0xabc3b1497d8bc6 0x73c18a49898f3a 0x2ac12c4991839a 0x134c59c40ab8c0a))))) (q (q (q (q (w 0x35c45d42598c3a 0x187459386ae8c0b 0x2fcc4a046af8992 0xedc0a5881c9177) (w 0x2076264861d0c82 0x16c42648c5916bd 0x2f4170499d972a 0x212c2248b6b0186)) (q (w 0xf2a170c61d0992 0x52c298848916de 0x21a244c4c90c3a 0x2d450b800f00ae) (w 0xb244ea8435010f 0x319c6098b27053e 0x112449d866504b2 0x2dbc30e83cb0c86))) (q (q (w 0x966264814b0a62 0x132414fc14b1811 0x2db406184869343 0x141460485270282) (w 0x26b65e487cc9347 0x1d840cd823f0375 0x3c0a48c9302ee 0x30405a80ef0bea)) (q (w 0x212c4ff8531017a 0x187432083b7031a 0x3ac24388830992 0x30c45b8531017a) (w 0x19041db818d1096 0xf2a077c4c90c3a 0x122211fc2e11346 0x1aba170c4c9053e)))) (q (q (q (w 0x18741db8b6f0bf6 0x276c49d44898992 0xb42357c61d0c86 0x63408684871926) (w 0x1d86264861d1096 0x2312282c5050c7d 0x235c640463f855e 0x1074256851e9347)) (q (w 0xbb4110832a936b 0x1c0c69242ed9346 0x203447d49a3945a 0x6d231dc4410c76) (w 0x1442a583af14c2 0xd2411186a502b6 0x235c196415b8e06 0xa842d381c48447))) (q (q (w 0x56430e8665106e 0x49c50541c58c82 0x29e453f86bc8693 0x2ac411143af8a6a) (w 0x1af609687768447 0x36449782fb06b9 0x2a3c2ae435d8486 0x24bc1ae826101b2)) (q (w 0x4b43b240d98486 0x1c6c01a87f886bb 0x26de3c188fb8f2e 0x26de4db82d30f79) (w 0x1a14498c4db1261 0x6a4dfc30f0b92 0x105c3a58a170116 0x146428b8127026e))))))) (q (q (q (q (q (q (w 0xb5c4ea89bf0efe 0x1df407e875f0592 0x1344269849908c6 0xc242e486848117) (w 0x6a342c2d713aa 0x1a142098c4f142e 0x1af416b82c9024e 0x45c418401b8796)) (q (w 0x1e5c3fc8a011232 0x145c20b835d0036 0x6e15084e70a32 0x22c00d8b2b177d) (w 0x126426984c309a2 0x51c0b3401b936e 0xd4061879a8117 0x59e30e88470ffa))) (q (q (w 0x49c30e8641113d 0x126427385190d7a 0x1e0c0b384d109a6 0xd2428c41678e36) (w 0x134c59587648693 0x1f0432086650932 0x23ea0b3c61d02ce 0xcf2342c7830186)) (q (w 0x5643cb474b824e 0x198c2d387f90a8e 0x139433b86330bb2 0x1dfc172874a8eff) (w 0xd2427289fb0a32 0x1c6c30e86850932 0x6c0b384e50f06 0xd4061878a8693)))) (q (q (q (w 0xd7428c46858f72 0xd24342849909a6 0x6c3c1816709ca 0x26f41da401b8e36) (w 0x2194036843902cf 0x1fe446287968693 0x56a3a5c7830d0b 0x1f34640892f0832)) (q (w 0x192c0b183490f56 0xcb43fc80e9082e 0x20dc24f893d07ca 0x201c3b986090c82) (w 0x146428e87830ff2 0x1d2c063871b0c3a 0x4cc273801b0542 0x56e00d864d0036))) (q (q (w 0x268c063c0c70ee5 0x31a454f87830d0a 0x4cc2728a910a3a 0x56e00d82a102b6) (w 0x201c320864d0cc9 0x31c3cb41638c3a 0x1c6c3fc80351346 0x14746348499153e)) (q (w 0x139454887830a32 0x6c0ad813302c6 0x22741b0893a8037 0x20dc2d881010796) (w 0x60c4d98278806b 0x31e3ff87ab0486 0xa440808c6b0069 0x1e5c3ff88df018e))))) (q (q (q (q (w 0x1ef440382d302aa 0x162201ac01b08c6 0xd43c140c7977e 0x31e09680c6806b) (w 0x2ba40adc12d0ee5 0x190433284d30932 0xd640380350c3a 0x28b40fb870f10ed)) (q (w 0x31a416c877313aa 0x147454f879309ca 0xb4c3c1879709ca 0x9cc1198c068693) (w 0xb640968c4f0dc6 0x183406c89d505ae 0x1e0c06382a109ca 0x31e3de80350692))) (q (q (w 0x22c3ac8b2318a5 0x17ec319867705ca 0x146428e84990cca 0xd406384e50c3a) (w 0x30c3cb408b8036 0x36460f80d08693 0x313a068c60d09ca 0x1874379898509a6)) (q (w 0x18143d540d9824e 0x36627280d909a7 0xd22c4c12d0ec5 0x1ef404580c701b2) (w 0x245c3888260806b 0x1834027892f0486 0x106459187cc809f 0x120422482e910ee)))) (q (q (q (w 0x13c3d5862b0cfe 0xc9c28e8c6905ca 0x118c1968221044e 0xd400d83490c3a) (w 0x139c56087830542 0x6e01a8133100e 0x1c4c381863b0841 0x147463482eb153e)) (q (w 0xcb4113822b064e 0x4cc3c182a109ca 0x3b200dc0350036 0x139430e85190932) (w 0x4cc01a801b02c6 0x1d0200dc7f1006a 0x33c06a40358256 0x2bd41a4404f93de))) (q (q (w 0x2a5454f87030e5e 0x6c24f864b0ff2 0x146463487830a22 0x139c096871b0a3a) (w 0x31e05e87728117 0x2a7c28e408b8116 0x1e0c31f8348819f 0x33a045c0c70116)) (q (w 0x22c3fc40d589ca 0x30c06083828117 0x239c38640d986c2 0x262c410817f0066) (w 0x81c2e040ed8c1a 0x58e2ed88190ce6 0xe9469d8157009d 0x3b40b1846b06f2)))))) (q (q (q (q (q (w 0xd243258a9501a2 0x10e402e816681a3 0x2d423080ed801e 0x3443e683610182) (w 0x1c1c38186c30e66 0x192c54a80cf0dbe 0x146424f84990c3a 0xed2068c51d082e)) (q (w 0x139c06841638c9e 0x6c0458783018e 0x139c63440d18a22 0x14e406c40d181a2) (w 0x3662c188e50ffe 0x22c3c180d10b1a 0x34409680c681a3 0x10e420083aa81a3))) (q (q (w 0xf2a0b3c80d06ee 0x2f43bb42eb884e 0x36646f80d886f3 0x177c2b5817f0b85) (w 0xe0e40683771316 0xe0c69d815710e9 0x1ce4027800100a2 0x1e0c38187070d8e)) (q (w 0x1a5427380030cda 0xb7458e849f0832 0x26d418c85111a26 0x177c12e84708707) (w 0x6a1d2c80d06ee 0x6e06885110706 0xe0e26e849f0a31 0xed200dc01b0f99)))) (q (q (q (w 0x3b459144018222 0x147424c84170182 0x3b605a83610a32 0x1d0416382210e7d) (w 0x1e5c016860d055e 0x2d406080c3001e 0x6c27380ec8843 0x6e063808b0c3a)) (q (w 0x6a076c8191019 0x22a00dc0d10266 0x201a00dc01b01b2 0x412045c01b112e) (w 0x34628c88070932 0x36609381850d79 0x22e30e80d10115 0x211c068c2a11285))) (q (q (w 0xdfc660463b8c3a 0x1ff43bb8803093e 0x1264634892f0c76 0x6c05e80d90a32) (w 0x127c653464d8486 0x157c660877707e2 0x90c48b864d0c76 0x22c28c849918d2)) (q (w 0x6c05e80d90a3a 0x250a06cc0c30f2e 0x2a5406c41038206 0x36630283190c96) (w 0x1c0c43b88e71ad5 0x2a54045463b945a 0x201a045c3190c96 0x2a5428887ab0a16))))) (q (q (q (q (w 0x142e18c84630c96 0x18ec2df83050cf1 0x1f3448d87930ffe 0xc1663487f90f56) (w 0xd0c1a0821913a9 0x8ec0358147013a 0xc1618287728433 0x1dcc1a8804f1291)) (q (w 0xc1406189fb0ff2 0x2f400d815b019e 0x33e1a480d90a16 0x3660678d130f79) (w 0xebc007869d0ffd 0x1eac38c853f0182 0x7ec17282e90ff2 0x21d41578741064e))) (q (q (w 0x1ef4634864b0706 0xc00d80cf01b2 0x4cc3de40d9818e 0x1d92067c0d9019e) (w 0x22c3de40d9817a 0x4b4045cd130c0a 0xc160c2880682b7 0x1dcc3de8a9505cd)) (q (w 0x4cc302861d0c96 0x22e00d815b0116 0x223c16d88ab100d 0x14e42cc88611786) (w 0xf0c36483a50ffe 0x31a420c849f0f56 0x69c231851d0a32 0x33c00d812d073e)))) (q (q (q (w 0xef2045c0c70116 0x1f341b0815b8b3a 0x1bc0ad42e7802e 0x105c173415b86c2) (w 0x24ec17542e78a3a 0x1d241b0815b085a 0x22c17342eb8ece 0xbaa1d7c01b019e)) (q (w 0xebc0968131017a 0x22e00d80cf0116 0xeb41d3801506b1 0x543788c94802b) (w 0x22e273808a819f 0xc4a108c5ff0421 0x11942b542eb8b3a 0x51c3c843138bbe))) (q (q (w 0x1c744d68017060a 0x157c288866d1526 0x6c045858b0b06 0x157c173871c802f) (w 0xb9e045801b0b16 0x13943de8017100d 0x2b04082401785ce 0x139c00b861d0ffe)) (q (w 0x1ea43028802802f 0x1eac302880685cf 0x23b41dc43ad802e 0xda403780b506c2) (w 0x5c62383ac86d3 0x1eac68987bd08c6 0xf2c1088864802f 0x56c49d83b90806))))))))) (q (q (q (q (q (q (q (q (w 0x8461b0861d00de 0x6c1d6c71d135a 0x134a1d7c08b0b06 0x6c3de830509ca) (w 0xeb2182c017024e 0x4cc18243ad8b06 0x162c3d84017802e 0x9c440343058f76)) (q (w 0x2e1c007816903ce 0x1a74061806f0afe 0xebc00b85830036 0x209a0f3c08b1892) (w 0xda41cc853f1132 0x2f0c29c840d05b6 0x5c1d781e71942 0x118c00d808b0b06))) (q (q (w 0x24e427c8aec802f 0x22e00b87f08037 0x118c0f3c81d05c1 0x2e4a138c08b0f7a) (w 0xe9c40683450872 0x14c4295841709b6 0xb6e1bb84c90296 0x1f32170c9a11339)) (q (w 0x8fa1b4c8e505b6 0x2e54425818d0b62 0x1ef20c6c4c90c3a 0x534173436986d2) (w 0x14c426d8b6f086a 0x13240a5829f0a56 0x9c41b487bb05c2 0x1a443de42718116)))) (q (q (q (w 0x5f2138c08b04e2 0xa3468b86a50446 0x110c53a805300a2 0x59c196832b0bbe) (w 0x136c074880d1042 0x14c429381270292 0x1f34264861d0912 0x9c404588e50f06)) (q (w 0x5f600d880682cf 0x22c3e68319031a 0x9c20b3c16704e2 0x22c0b3868b02fa) (w 0x14c20b3c7ff0f9a 0x30c1db85f50ec2 0x1874320868b13fe 0x1a440f3417d8992))) (q (q (w 0x88e23187bd03cf 0x30c3cb863f018d 0x22c3c182230ff2 0x1a444d0825884e3) (w 0xb840c642598f7a 0x30244ac8772831b 0xc43a83cb017a 0x16c412c83611276)) (q (w 0x304c2fd861d0cc2 0x9c404584c902ce 0xcd418f891885c3 0x14a426d842104c6) (w 0xb45e382af12b2 0x2f4306800f0ee6 0x112c43a88070182 0xd8449d80031826))))) (q (q (q (q (w 0xb8434582590992 0x59c3c1808b04e2 0x88e111808a82cf 0x264a12cc93f0f3d) (w 0xabc5ec42719466 0xc640be880685c3 0x31a0bec08b0446 0xc43a82e793d6)) (q (w 0x5f6111817d063f 0x52c4ba81650681 0x22c264818d0f82 0x59600b83fb0c3a) (w 0x88e3db87010fe9 0x24ec56785510cc1 0x143c4ea86430d5e 0x52c14f8b5f12ea))) (q (q (w 0x88c264818d0f82 0x187423183fb02ca 0x16741084165802e 0x212c345823e8423) (w 0x16cc2d884c90c3a 0xc644038223972a 0x22c0b3817d02ca 0x1ef434882da82cb)) (q (w 0x59c0be82110f9a 0xc7c0b2417d8116 0x5960b383ad02fa 0x59e3cb831d0f79) (w 0x1ffa077c68b01dd 0x16bc0e2416582ca 0x1df43dc878b0016 0x132400b846303ce)))) (q (q (q (w 0x5f64fd808b02ca 0x121c23688831365 0x149c05e80eb09b6 0xedc45b84390a62) (w 0x1a2c42581f113fe 0x18740058641172a 0x22c0b284c9002e 0x7ca0bec17d0632)) (q (w 0x3bc00541c5917e 0x59400b846303ce 0x30020bec17d0116 0x7c62ff85f50b36) (w 0x31240bec0c302f9 0x90c598877283e7 0x3bc3de81c50f56 0x1c6c05e879703ce))) (q (q (w 0x59423189fb0182 0x30c04581f302fa 0x5f60958a3681df 0x5c00585af0319) (w 0x22c06180ef02ca 0x5c111800a831b 0xc6406180ef02ca 0x2162005c08b031a)) (q (w 0x140c23a401781c6 0x3be1a688888117 0x21f20b2ccd90501 0x111c23a418d894e) (w 0x4ee09d8934838b 0x11d20f3c44f15f1 0x232422b41f38bda 0x88e0bd8cf48423)))))) (q (q (q (q (q (w 0xa6211fc5a70f29 0x177c23540f581ea 0x25e214ccadf07e6 0x1a2c48742db8426) (w 0xa7408580fa863b 0x73c08440ad815a 0x1994333861b0b6e 0xf2421a40ad815a)) (q (w 0x304c1db40fb878e 0x112425f864301f6 0xa7408440fb8c3a 0x2b423c85e70cca) (w 0x190c1e3844d1152 0xc3f384bf0a56 0x4265a6839a815b 0xf1c1e481490869))) (q (q (w 0x42e25f852b0a4e 0xa763d9800b0f69 0x2b421880fb0fb5 0x2b625f85270216) (w 0x2b207dc0490515 0xc7e348810b89fa 0x1f9a19ac2d70ccd 0x2c3ed431f863e)) (q (w 0xc7e18f83698006 0xb4c0b882730679 0xe1c23a4171950e 0xebe1a68a82875b) (w 0x2bca1d6c5010759 0x52c1e583b78a02 0x108600187e687f7 0x25cc1fd842d8fb6)))) (q (q (q (w 0x52c34884c9063e 0x10c660483ca87f7 0xc7c348897307f6 0x38c28743fb8296) (w 0x10d44d289d5138e 0x1a442958c090a62 0xfec0a5832f063e 0x5c4468431f829a)) (q (w 0x5c60a58691049e 0x110e18f84c90859 0x110c07189770a41 0x133c127814d02e2) (w 0x52c1fd831f0992 0x17fc2c0414d8d22 0x308a0b8c62d08ea 0x100c1e5424f8c52))) (q (q (w 0x259c50e8802863f 0x1e5c3d587830486 0xc7c23b80cb029a 0x12fc0a586910a5e) (w 0x101c2e6431f8996 0x1a44517824f061e 0x52c348852f063e 0xc7e280848a861f)) (q (w 0x32d43cd430f861e 0x5c40bc87ab124e 0x14bc23b84070196 0x122c28083930a0a) (w 0x52c0a68691061e 0x3444d28434861f 0x52c64386911812 0x1e5c0a687ab0d22))))) (q (q (q (q (w 0xf2c21780d1861e 0x14ac27e8c09190e 0x122a187c6910296 0x34618780d10852) (w 0xc3c068831f0a5d 0x2d0a068c14b0d22 0x12fc11e83cb0a02 0xcf44d286f3041a)) (q (w 0x187c37282d30dda 0x346348814b01a2 0x281c217801d00f9 0xb5c4ea82190f12) (w 0x1ac1a183411186 0x8360a586910476 0x10d464384bf0795 0x83634880d1041a))) (q (q (w 0xea210cc5e71085 0x8f63cf87a111fa 0x1e3c169c8f70751 0x166411e89430f1a) (w 0x5342fc85790b06 0xd0c15082db042a 0x1a4411783410436 0x1e3216bc4170296)) (q (w 0x52c10a826705a6 0x160c11e89430c36 0x19842f5861b0af2 0x11ec57c837105ae) (w 0x29c227804d0432 0x2dbc1f080c901ba 0x8342658c87082e 0x230c16d8215029a)))) (q (q (q (w 0xd0410d83430542 0x52c0688691045e 0x1a4411782db003a 0x269200ec0d10296) (w 0xf2c0a5869113aa 0x76348810b003a 0x11dc06588330f55 0x179c0f9420d85ca)) (q (w 0xc64106816683e7 0x100c068833d029a 0x74280814b0a5e 0x20ca0b3c9d50d22) (w 0xb6c0dd420d8606 0x59c0328029045e 0x11dc07080dd001e 0x74280852f0806))) (q (q (w 0x76348814b01a2 0x25cc1db810b0795 0x760a58691003a 0x2882045c6290115) (w 0x220433040d18be2 0x196a0b3c0d10432 0x143210ac6590ba2 0x86623b847b0922)) (q (w 0x8f642d868708d5 0x349a046c4130119 0x1a52133c6290a06 0xb4e33386690c82) (w 0x11e216bc2bb0d99 0x17c42fd86331472 0xc3e09b8abc85b7 0x2e0218fc5a70429))))))) (q (q (q (q (q (q (w 0xc3d0434185de 0x143da43a98f46 0x31d2214c29d07f7 0x5144a5442f8562) (w 0x1104277880c828b 0x177411f85568887 0xac412f826302a2 0xc00587d4847f)) (q (w 0x119628383ca8897 0x120c23544878a12 0xf5405244898882 0x93e281824e814b) (w 0x11ea248c2f11059 0x18c407189331602 0x4e457744d3888e 0xc76281831c8a17))) (q (q (w 0x2d82287c2b11635 0xfdc43b44cd899a 0x103c20a8bf68a43 0x10fc22b453f8c52) (w 0x145c08d851e8aff 0x16be201839a8237 0x115a2dbc4c712e1 0x13ac28b45d18baa)) (q (w 0x1a3c281852e8bd7 0x17e617d8aa68be3 0x15ce344857308fd 0xe062b683810ad5) (w 0x32b2302c6071215 0x17544cb463b8606 0x182c2e8463f896a 0x126445185448ba3)))) (q (q (q (w 0x173a2a2c45b0bbe 0x19362be8577042e 0x177660c85dd10f9 0x16042bb81990b49) (w 0x110467c846a8b4b 0x19660a5884e8c9f 0x16e2056c68b0159 0x222a1d9c3b31806)) (q (w 0x129c40446678546 0x215422a467f8006 0x12ac28f46858c2a 0x102404a4687883a) (w 0x8cc4a9469d813e 0x103420884768467 0x1b1e096851e8d5f 0x1b360f081db0659))) (q (q (w 0x2e0a371c5390e89 0xabc1bc46e589fa 0x1c360978b4886f3 0x1c461e283c909b1) (w 0x1c4e07380e5001d 0x63e340818f0675 0x21219dc2490445 0x8cc4c24085827e)) (q (w 0x2dd41cd423392de 0x18c457d468195c2 0x1ce620b8b148e33 0x101c201882b0cd5) (w 0x1cfe17886748807 0x2b72378c6f10029 0x13b441c474594ea 0x18a4380870a8e97))))) (q (q (q (q (w 0x1a3431487088e17 0x1d86346870a8e13 0x9f6301827d08fd 0x177c23a83710ad5) (w 0x85c2be477d8872 0x18b41c685390b2e 0x11da2e5c5cb0b9e 0x19c088477f871a)) (q (w 0x1e261e28b9c8223 0xe9a391cb130e45 0x13a420c867307f2 0x1e2e20c851687f3) (w 0x7bc03e44e989d2 0x7be1cb8b3480fb 0x18c412b80e5050d 0x1e4627088768f1f))) (q (q (w 0x125a3cdcd170ce9 0xcaa054c4610152 0x181c66d449783b2 0x209e3238acc903b) (w 0x1a0c5e5821b1199 0xbc468e482b8c82 0x173e10d85ce905b 0x9e01383e706d5)) (q (w 0xf9e3c680bb0ecd 0x18ac34485fd0505 0xa661f882988f1b 0xfc614d81e5101d) (w 0x972012c02507d9 0xfb6238846b0bbe 0x2b0a235c00b1009 0x1a8a1ccc3990816)))) (q (q (q (w 0x24a407c2f305d2 0x24a418c62f0722 0x19a2049c62f072e 0x2434483483989a2) (w 0x26c2421c62304e6 0x2cc5d5825101be 0x2dc062800e908f 0x160433e828a816f)) (q (w 0x1cf449b87be818b 0x19f609787528517 0x166434c816b1869 0x10f425082e28d33) (w 0xff4241884885c7 0xc9433b867503fa 0x20f431a879507b2 0x224a250c6070562))) (q (q (w 0xf4c43b483d84aa 0xcb4193865b03f6 0xcd232dca6f14e6 0x127463643358b6a) (w 0x16d663485190a3a 0x133c30d868b1055 0x212e30d8b40899f 0x1a9438b834b060d)) (q (w 0x16fc4b186d3014a 0xc940ed8654860f 0x32ac25d41db856a 0x13bc18384670492) (w 0xddc408835704e2 0xc1a138c6071302 0x19c4497880d0882 0xddc4c0827105f6)))))) (q (q (q (q (q (w 0x1c5c1e98bf084e3 0x81c42d40a5814a 0x1ffa183c81105f7 0x1a34080434b91be) (w 0x2b627f80ac8203 0x17c2094c1cf0251 0x184c67d43578296 0x104e209853e88cf)) (q (w 0x20e2201c5090805 0xc2c42144bb8c3a 0x17c63088cd48a7f 0x2bda2a0c4d50a81) (w 0x18541d7458f8b1e 0xb5e30982d6875f 0x2f9a338c0e1001d 0x184c1e0483981be))) (q (q (w 0x1a161a686848783 0x16921a8c61706a1 0x186433345a58c5e 0x1f3c2c588008c2f) (w 0x1e7c2c587a88ccf 0x11c67e83b89087 0x213e0028583001e 0x20143cb89450ee5)) (q (w 0x3c4053884f0172 0x52c21d800300de 0x160c0158904909f 0x52c07880cb000a) (w 0x189c188880690ab 0x1eac4b580470afa 0x29c42a88bf001e 0x14e40a5858301e2)))) (q (q (q (w 0x14427834b0e36 0x213e42887728623 0x17400788050162 0xc3cb831100ce) (w 0x21564b688068623 0x141a5839114d1 0x218467e83b290c3 0x1c6c1a585390c46)) (q (w 0x218600285830006 0x29c38e805f001d 0x2fc430806f06e6 0x14229814b0622) (w 0x8fe67e823e80bf 0x13341b884db11dd 0x1dcc2dc83b30282 0x188c4438997068a))) (q (q (w 0x20142c1843b0f2e 0x1c6c1a585390006 0x160c11f4311800a 0xc4411fc60b000a) (w 0x1438d88050f7a 0x2012188c00300be 0x1ef43cb871d047e 0x3c1a283b90722)) (q (w 0x2ec05880b9110e 0xc02f80050b06 0x201202fc31100de 0x17c0018773131a) (w 0x8fe4e6879c80bf 0x1eb2188c56110b5 0x247c2b34373989a 0x312447288510f2e))))) (q (q (q (q (w 0x1a621c8c4b5135a 0x14e45e1888f008e 0x1eac1b8883e8767 0x239462489ad0766) (w 0x1402f84630b06 0x90c05b87968ac3 0x15f40bc819b17d2 0x1dcc1d987ab0ac2)) (q (w 0x14e431388050722 0x118c4728c49135a 0x160c21d860b0006 0x1eaa05bc05f000a) (w 0x2394231888f12da 0x26b462485390b06 0xe460028003100a 0xe440cd84f90479))) (q (q (w 0x23944d68805100e 0x142c1843b0006 0x235205bc05f016e 0x181c15d881d03be) (w 0x18dc2418656847b 0xece00187d68723 0x107467f44838fc6 0x1ecc05b87b48ac3)) (q (w 0x81c1fa81c88acf 0x204442d851712c6 0xa3c14682768b73 0x14e42cb8856851f) (w 0x2c3ec46378c5a 0x34ba34cc7e50006 0xfcc42d43f787ee 0x1394556471b87ea)))) (q (q (q (w 0x7fc10385708fcb 0x9dc4d58262907f 0x100c29748578486 0x14ac1ef852e90c3) (w 0x42608481f290cb 0x207a440c2690755 0x2b1a443c58d0306 0x12f46094889899a)) (q (w 0xdc4568488f8892 0x107c28e489394d6 0x13944b280ec883f 0x27bc36740ed86ee) (w 0x2fc05986ac912f 0x10fc134489d84a2 0x227e22d8457087a 0x22f2451c0e11711))) (q (q (w 0x228c53448a984a2 0x113c4e148ab817e 0xbbc38648b781ba 0x18242c28a82917b) (w 0x22341ec8a0c9187 0x23d2464c34d08b6 0x234653e84b10bbe 0x183a476c4e5060d)) (q (w 0x11c007460f9146 0x29e07880b9014e 0x1472084c5ed0211 0x16b42f848ef8832) (w 0x2c422f8c7310786 0x192447147318c36 0x343c32948e383a6 0xcac2d681f903fa)))))))) (q (q (q (q (q (q (q (w 0x29bc43b82f314a6 0x23de381872f1546 0x147a14cc2990785 0x181c47b465b8cb6) (w 0x7e40fe857091ef 0x194a2b8c83f0656 0x23ee255851707a6 0x2f3247ec6d50be1)) (q (w 0x2b142b7490589da 0x178c21c85df04f2 0x60c2c68892920f 0xf24413489385e2) (w 0x103e2078ce0904f 0x19cc15c83f51779 0x10f41e789431032 0x145c475845b0bb6))) (q (q (w 0x2f7c3b543f58952 0x14740ec8d108ce7 0x296c50f879318d2 0x4cc19589e50e96) (w 0x22e41e541d985ee 0x1e4e4b980ad0e97 0x196245cc2bd1285 0xb143cb490b89fe)) (q (w 0xf561ea88fe858b 0x189c341c6470d05 0xece00583b291ff 0x7ba487c1ef001d) (w 0x92c19d491781c2 0x209e28388268677 0x16fc0c388850411 0x82248cc3010402)))) (q (q (q (w 0x8042df81871486 0x18e443e491b8602 0x10e4651487d8556 0x31343f3491f88fe) (w 0x24de0ff86ee926b 0x9e413b828f11d6 0x11dc23a80cb0872 0xa3c49b49398486)) (q (w 0x27a249bc27904ee 0xe3c4f4493d81c2 0xaf4063493f88f6 0x2c224a2c8051286) (w 0xf5c00c8543005a 0x181422d800f087e 0x2c405c88731946 0x25143ed84a70c1a))) (q (q (w 0x20144a182bd0ee6 0x2de41c68400928b 0x1bbc2768c1e8803 0x169c16749499236) (w 0x2cdc194878311be 0x201c54a81850c82 0x3fc32583191292 0xb3a46fc4d5027e)) (q (w 0x1e0c2d385b10b06 0x7c408286690c9a 0x3c06885ed0bfe 0x2de4316838d10b2) (w 0x32c05c88df0ffe 0xc6407f84d5126e 0xf141b487e70c96 0x24c449c42cf8542))))) (q (q (q (q (w 0x1936254862d071a 0x20cc13c81ff0d81 0xfd440341ff8486 0x11ec23b862909b6) (w 0x21da360c8eb0872 0x20ea46fc91b19ce 0x32c46f88071262 0x6432687ff03fe)) (q (w 0x176c21c843f087a 0x12a415488eb08b6 0x250c0ee82cf0ee6 0x96c18c83cd10e6) (w 0xda43f3864b0486 0x18a45498826859f 0x17cc2c185589273 0x2e0c3fc87450bce))) (q (q (w 0x239c26d83530d4a 0x201c48d83f511be 0x32c3608ac71272 0xd1400c87ff03fe) (w 0x5440ee82a90c9a 0x176c2ef843f087a 0x23ac439894308b6 0x1f9c32582430952)) (q (w 0x90c4a441ff86d2 0x1e0c4aa86ee86a7 0x3c26d81f1183e 0x1ffc5bc885915aa) (w 0x24dc06580b906a6 0x7c63b987e70486 0x250a1a9c0cb0419 0xda4325887303e2)))) (q (q (q (w 0x2b841e541f183fe 0x3c3fc838f0e16 0xda43f380b114e2 0x2e409f81850f06) (w 0x1dcc0f88807152a 0x192c18c82cf03fe 0x230c5f7894283e3 0xd141b0845f0ff2)) (q (w 0xf2a0ffc7ff0c3a 0x7fc49d83b5080a 0x1741c7847701a2 0x2d6c49e8aa113d2) (w 0xda43f381f10fb6 0x18a42838b8281a3 0x1f34068894483e3 0x10ac41383ca81a3))) (q (q (w 0x1fc41ab8629000e 0xb3e45c877283ff 0x29c167445f8982 0x13f422f85290762) (w 0x29e00e88050296 0x22e43b98cb90999 0x7fc40380a7158e 0x741c68387100a)) (q (w 0x2012053c7f10296 0x19620ffc36910aa 0x16dc412874b097a 0x17c3ed81ff000e) (w 0x1fc40a580a70fce 0x1f9c49e89a6814f 0x201c5af880512da 0x2012167c4bd1216)))))) (q (q (q (q (q (w 0x13f449a43b192da 0x12f44858807059e 0x32c50e8806859f 0x17c3f389a715c2) (w 0xb3e12182cf0fb6 0x201c1a98cb908ed 0x10ac3a54353900a 0x741a9800706ae)) (q (w 0xb3c0a5805f0fce 0x1d2a1a9c7f1014e 0x1e3f880070b6e 0x30243f384c90761) (w 0x24f423e43b7876e 0x1a44402896d0fce 0x27a21dbc14b076e 0x10ac1ad83b500ba))) (q (q (w 0x1c40383b70796 0x29c16783530fb6 0x1f3406887f10296 0x1f9c02f8874800f) (w 0x1c3cb814b1156 0x34543f3405f8f9a 0x175c02f80a78fe2 0x1f32068c0070f2e)) (q (w 0x34400387971156 0x38434d8476859f 0x1f6c0598bab071e 0x1fc409f80c30ee6) (w 0x1c3e68797024e 0x1e16780d100be 0x221c51d811f1211 0x13b4403405f8306)))) (q (q (q (w 0xaf425785dc81a3 0x49c34d8718859f 0xd4e09f87730fe2 0x180c1908a19100d) (w 0x12a409380e306a6 0xd4e09f87730fe2 0xda42738aad1009 0x49c3f883530fce)) (q (w 0x139c187880486a7 0xc3e3f887e706d2 0x2d40608ab3001d 0xd4c3ed830f088e) (w 0x51c09f87590ee6 0xc3e00387ab0f9a 0x95c5bc844f0e49 0x228c5d08977001e))) (q (q (w 0x2e445f435381c6 0x1f9405e87da86b7 0x1dcc11987590262 0x1fc4336869313c2) (w 0xd4c3f38369100a 0x4b455687da8263 0x3c05c877313d2 0x139c40280df01b6)) (q (w 0xede1a987e706d2 0x3c0cb819f0695 0x10ec47587730172 0xd2e1a987e7000a) (w 0x1f6c0608b8b001d 0xc845c882570696 0x1f340988807076e 0xc3c3f880070f56))))) (q (q (q (q (w 0x14fc4d780048263 0x93419e87db0f06 0x1a4c4e3890d0186 0x273c45587e706d2) (w 0xc3c09887971856 0x30e00387ab0f9a 0x2012098cb8b13d1 0xf41da424d86d2)) (q (w 0x4c43ed40498092 0x52c1a987e7016e 0x1f3400387ab0186 0x1fac05b87de800f) (w 0x1dac05b87688263 0xf401d8280861f 0x16e408a82e2807b 0x204460f851911f6))) (q (q (w 0x1c5c0f0863509da 0x97a08ac4a70c16 0x77e15d881d03be 0xb8e40886b512fd) (w 0xd2e25384af0ed1 0x1f821dbc6a914cd 0x12a43e9442b8896 0xece1d987e28897)) (q (w 0x23fa1b3c3670795 0xad436a445f89fe 0x1da4001876a856b 0x1306389890e88fb) (w 0x131626284d50795 0x133600186e11009 0xeea26ac4dd1259 0xf761dc857b07ba)))) (q (q (q (w 0x9ea26ec61910b9 0x2cba19dc2770676 0x19c456a44ff8b8a 0x14a406e8ad48a53) (w 0x14fe4ca89c08a53 0xf722bdcbc70041 0x1ed2022c03b008a 0x23321eec7b30006)) (q (w 0x1d622dcc5c50a12 0xa8c68145d798a6 0x193607e81048be7 0x5e468181f701ed) (w 0xac45ab41f78abe 0xaec13786548ce3 0x13c4084426f8c26 0x140c084c5e903e6))) (q (q (w 0x130c30e80a889e3 0xf1c05740a98c86 0x103446640af8986 0xf1e31485090cd6) (w 0x20ca261c4db17bd 0x46e28f811b0232 0x25fa2f4c2570641 0x2df208ac4a7022a)) (q (w 0x25342bd4387870e 0x25401f85ae8cab 0x19ae20780771252 0x19aa0ecc4ed03b1) (w 0x138c477466b843e 0x2ee05d87968d37 0x1a061e485070d01 0x7ec16383a104c5))))))) (q (q (q (q (q (w 0x14621d0c327065a 0x178c13746a9893a 0x1ad6096876884df 0xcb43ca81d7057d) (w 0xafe156860d0d9a 0x1b061ab868f0805 0x1e5a135c26b0f2d 0x96c06442898512)) (q (w 0x2ce05987968193 0x1e5a05fc0bf0f2d 0x188c3cb461f8c3e 0x94612887968c47) (w 0x1e5a129c2530f2d 0x96c0b9416d82da 0x5de12d817682e7 0x1e5a366c9030f2d))) (q (q (w 0x234c3cb46e18dda 0x1c2e4cf87968ddb 0x1e5a312c6250f2d 0x2eb43cb4713909a) (w 0x1d1612d8c368e4b 0x1e5a3a5c9b90f2d 0x3cc3cb46b18d62 0x2ae12d80aa81e7)) (q (w 0x1e5a3bdc25b0ef5 0x96c01242eb85d6 0x96e4238796804b 0x1e5a3f2c8a90f2d) (w 0x22ac3cb4847913a 0xd5445687268f2f 0xbe417f86d286ab 0x1aac12f484d8d4a)))) (q (q (q (w 0x1a444d284308d57 0xa9e15382b48863 0xad61c68b710801 0x166c0b881a10d11) (w 0x17ec23b83890b8a 0xe3431684750bfe 0x6861cf800682e3 0x2b1a1c4c0070f79)) (q (w 0x219a200c4bf0996 0x32c44334475977a 0xc40244bf9022 0x17162e584948997) (w 0x1a1242ac50310c1 0x186410845938b26 0x60406982788423 0x54e0a989ba8303))) (q (q (w 0x140c1ab83df0cb1 0x19661ec85ac84f3 0x23e2342c18311d1 0x81c4704859894e) (w 0x22e43b542038406 0x56432c4207817a 0x19660e388a508ce 0x27a242ec0cd1099)) (q (w 0x2d408883b50716 0x6bc3d6486186c2 0x6be306894304c6 0x221e3b182bd0f59) (w 0x1dc43af8183196d 0x249a103c207057a 0x1e14400818313be 0x6bc44382070fd2))))) (q (w 0x111c30185f5050e 0x9405e85a70b62 0x124023834908ba 0x165c43083cb073a) (w 0x18840ad83bd076a 0x111c22485ff06c2 0x12c0b50222 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(2,6980034645),(3,1581128),(5,16980287575),(10,802216581217963559589350285382),(11,1040449725517078711),(13,572013783363952705),(14,139103322169537),(15,8560329707621518287023),(16,1044949476249747589),(18,1031441426817876169),(19,116561655931021),(23,12953329760),(24,9371648620262064889941),(26,35737685065757),(30,104465886683271),(32,13825794191),(34,70126220915305778919956615),(39,1787980734951661572),(42,9445881489759759859872),(47,3837386690324706287657),(62,918838238302544004),(64,28412560945290357556559889),(65,68723839262749),(66,1153061705292841117),(67,527420794269345416290111684740),(69,1148541614467727558),(70,122607224619151),(73,8560329705974398378119),(75,8154397717272777048200),(81,123151745187868),(82,4686036001855420047430),(83,123159664304183),(84,9335052420825128517766),(85,619044377583625474091058118709),(86,140204712927451),(87,9445872510600736366805),(89,1204276),(91,15100207189),(93,1286196),(95,1089588),(97,15033966664),(98,42374132410403302446526724839958691990),(99,1744924),(100,954848892708487221),(103,17281992426353354334483322461829537862),(104,17046446175),(106,572010484829118496),(108,117110873784348),(116,79169199677481),(118,55313042188794999574552649),(119,3837377684775725768740),(121,1031427681043161140),(122,4501284810151336230941),(123,76775866388575340004229286),(125,74356280566225577106915463),(126,139103053717710),(128,1148557007093506231),(129,418865005472260125),(130,9408979022453518598337),(132,633902378212016725990781411528),(133,1153060607929049303),(136,13490077833),(137,76170591646364754343493792),(138,69827377766485),(141,3579096242847157248053),(144,35737819324445),(148,869289845570257029),(152,1144038014773264510),(157,436884902009708561),(162,9445746381771072979101),(166,139103321989303),(169,4021858611570007154696),(170,1148557008704118973),(176,5922750837791199965689772211765252),(177,65894131933376791251583111),(178,69520835587228885514117270),(179,77380587570808036982833302),(182,125905424130100),(184,9408879931166014693577),(185,774711505958502453),(187,1026915284114505781),(190,35737819283485),(192,30239925542919),(194,1148557006153785504),(197,17531416839961858464342022),(198,563017030140862524),(199,5192928283521803732410460347547836),(208,1646785),(210,1035927981732978822),(212,1130504121851306078),(213,38386826159930250604445725),(226,1108007568553976006),(228,4095636594410358423596),(229,37479061866046405432672284),(236,8523620417),(237,4612235521357964099629),(239,69827377405997),(243,609136020865038153478327918729),(247,1040449725516660871),(248,140202431144086),(249,134705074331846),(251,42207978913407579308308911862795526150),(255,17046364215),(256,30239925592079),(257,61026586763311),(258,77075773310486788989911072),(262,69822679785494),(263,15100813376),(264,50583239622709),(266,68726725247036),(268,76775866352537745550262422),(270,16040902799),(273,17531453724441157293981700),(274,4362461201),(281,9445602261083425579153),(286,572025875844210733),(287,7084369449264026935350),(291,162184005533772),(294,1015895),(295,1148557009174143191),(296,12282388532),(297,12550823988),(300,60453006167588072375894038),(301,15503646772),(302,727940178971584252433408524311),(303,4026966052),(307,1148557008301646014),(308,27203967239142594794635270),(309,1098981675118133300),(311,563017029201076269),(312,2576175538225112369901912153579564),(313,106115691372716),(316,1148541614467686593),(318,74357129229051205103542439),(319,5172633490890096238072543470608551),(320,104465886920854),(324,1107989974219931700),(325,1135012669683114037),(327,33539064520726),(328,1148557008100139191),(329,37480242601799905253564444),(330,9076667379610442629270),(331,563009333223759925),(332,123314270987379752888311884),(334,1139528366354497600),(335,1153045214430617793),(339,1842040971433844782),(346,1040449725382860996),(351,562985691106353184),(352,14905261979071758606377),(354,1031430430090666036),(355,35737685041184),(357,92919471194247),(358,139100905914525),(359,68725986730013),(360,77380661434359820144066734),(361,76473561164705937688625340),(363,562979093835259945),(365,1130521714037350462),(366,53332488675393),(368,35738289086493),(369,58337164770965571198763100),(371,117106511716405),(373,9335083936123962064948),(374,14905261975772418277405),(381,572025878461538351),(386,1035937878343753792),(387,69827377741871),(388,140200686117036),(391,1013427578130890780),(392,38388006931717495716503634),(393,4058752127208572772435),(397,19647295310230786880356356),(398,9408979014756534509774),(399,130300517253180),(400,1148524020133937302),(401,1143967637505220663),(404,9445872513899338244253),(407,1148557006153900192),(409,9482495749231247278216),(410,9445872497405053116589),(413,2287643987311497232388),(415,609121813219200139942907256864),(416,53330676514871),(420,1744948),(421,954848891298914397),(424,468429891483115525),(425,118210990366880),(426,522473087816867845),(427,1148541614467711169),(429,12282208407),(430,864776896872185889),(435,1031444175261311109),(436,2072663),(441,1135007170179334231),(442,3837386691975651647561),(444,9371905325438677262389),(447,2089338280268098717592686298546194),(448,807170154911494033511581073480),(449,436899197472735261),(451,968387732828618887),(452,589888),(456,563013731471810620),(458,122060220784775),(460,631424986976031819071848169606),(464,287229292823183937741552787488),(465,1819489987679658030),(466,727940178971566247382023061544),(468,1139528367697477686),(470,9076811512392852299977),(471,3984965150914137202761),(472,138546988638263),(473,139103523487844),(475,257522056869101150337180958736),(479,12839492374438441771036),(480,563000534983155748),(481,224306412503116),(483,9445881522746920943823),(488,7121298999746992775313),(490,563017031415865413),(494,1139528367697559616),(497,554659404659050867546205044872),(499,109955995041820),(501,76473782561664169179316385),(502,727940178971566247381821734952),(504,12819341489),(506,38386973864499873858363421),(507,69827377619015),(508,38387896246746154290192452),(509,963875880353570880),(511,38387453479846891496267846),(512,9335065932723656401095),(513,1153061706769506511),(519,126457260597391),(521,9408807865323961368719),(527,76169705981937644399738912),(528,16980295765),(529,85768417288277),(530,1040437629076996246),(532,1139528366354661440),(533,139103255052384),(534,16980295892),(535,572025878662881333),(536,76472860116370242340880544),(537,35737819324454),(545,572013783632502857),(546,14647120165776485146642),(549,7896161280001246412829),(552,1148538315932745878),(557,6174711876),(559,9445881510652964200638),(562,1148540514956067020),(563,68726724976693),(564,5963285945831363350983996258435077),(565,14295203927),(567,554659404806737431020709216392),(570,314474552969038610054706028588),(571,122060220711062),(574,1139528367697264668),(577,1139536064413335652),(579,140202699579596),(580,51133398310982),(581,139103322218702),(582,141304358772860),(584,572017630178107414),(586,1071983720276877513),(587,292768064733552672),(592,4686036000755103023157),(604,29017651170518961356374044),(605,9335178530960543686844),(607,38388006922695450907066412),(608,8523364151434700537988),(609,122602056753181),(610,139103053660317),(613,8322211925),(614,6510272597),(615,77078356160945324436471965),(617,8486470664937690030214),(618,53332421566486),(622,46732935602212),(623,1824027674583752780),(628,572010485164662857),(632,633902378212016725990982738120),(639,9445881510652964102334),(642,1148557008704381135),(645,4685909879624235933725),(647,4686035998007666155573),(656,28715308972093318854197292),(657,14942245545809868374022),(660,127008492937348),(662,792729753027379335),(667,73753035317191154599526564),(671,74357498236005668173193351),(672,9445872489157440684189),(674,5192923313018499665892159401910340),(683,1062977070777794724),(686,314454301432251563378183651334),(688,436895898267099168),(689,4058752127208773836847),(691,1013427578131185728),(696,3837386676580475330592),(697,347129557624275221013604289479664110583942),(698,563000536661114948),(701,8560302679977648242821),(703,63777849122835),(708,819740900598399009),(711,454910296508121096),(713,3726656680789190975524),(722,71939609689777462985670839),(724,68726255427661),(727,1035942826683719814),(730,309514329740787404001386004512),(731,9445746392767196111008),(732,77380661434359820211380431),(738,9371986446866886279369),(741,9372022475663905243337),(743,139654017433791),(744,68725651447868),(745,6644531285),(746,68725651431484),(747,109960827248721),(750,68725651243061),(756,1148524020133707923),(757,53332488618063),(760,123315045737117300424278060),(761,2068966730215651793863039443591174),(764,69826370822199),(770,68726725247061),(775,968384431541952648),(779,46733606740021),(783,16980549684),(785,16443547700),(786,134698496589876),(795,1040457422434017446),(797,572013781216305193),(799,68725181480989),(802,8265145769249046364316),(804,140204578291884),(806,77078356151939223887921345),(807,4612208495363898400838),(810,70126220946838673094656133),(812,110016861793418370311692329),(813,2535588431865418743148354831089696),(819,1135033563357347945),(821,569512871704839009955736592433),(823,4058752127206894788649),(824,68723839262773),(825,7895909078422180773973),(830,1008885487811174433),(831,9371513496330056687701),(832,9408947489558740263112),(833,9445881518899100082366),(834,4685936901221664596009),(835,563003284903239712),(844,139103657705574),(845,436896997912944672),(846,7637744768020833730696),(847,218254266122244),(848,563017029335293981),(849,213858904293420),(850,222652312633348),(851,77077839584549018143350918),(852,563003286044237856),(853,46733271146501),(854,9076694401208206639236),(855,131406069620886),(856,1148518521434718260),(857,9408695262138332397718),(858,954848889419759649),(859,3350811),(860,4021840609816753848364),(861,30225543850846280074174468),(862,1144000075715584033),(863,3350821),(864,1148541614467702977),(866,3252519),(867,53332488618013),(868,3350823),(869,216057927548972),(870,1098981675453677620),(871,217707194990636),(872,106113677393948),(873,222105241501740),(874,224854020571180),(877,121332028120386467543837097988),(878,680100174420918345),(879,216060075294796),(880,1153060604707446836),(881,8560329707622524969126),(882,1108009218089869462),(883,1783494178157273166),(885,77077581330118790929023142),(886,139100905914420),(887,37479061866046405432614940),(888,982955826953629079724622422086),(889,77380587606836832525320352),(890,3318085),(892,609136323133165828765366542398),(894,3252551),(895,3318087),(896,1148557008569901247),(897,222657145061452),(898,224307217989731),(899,217709342736460),(900,77078356178959722744570049),(901,124807187562548),(902,35738288988177),(903,29140078370845),(904,1135030266232430748),(905,1148557007965921332),(906,1148557009576534173),(907,69827377856604),(908,122060220809399),(909,69827377635407),(910,15436906601),(911,139101174472756),(913,571986635831251618216702820497),(914,1097780),(915,55528894382085),(916,9335083949870810767524),(918,47833118335029),(920,9335178527112722612397),(923,3837377668281373466665),(924,114905475416151),(926,1134992872366907445),(927,572024230267854903),(928,292763116058705949),(929,47833118335026),(930,116558702633013),(931,463901001410486280),(933,1107986125392363572),(944,9408979014206107541697),(956,3800484189480675614761),(957,9372085527150213128245),(958,74357129229002821289697363),(959,1040453574143320214),(960,999917327058518166),(963,3837377684775725506565),(964,139653010940109),(965,436900847076106313),(966,9408911456361728368806),(967,118209782268051),(968,29319956358351318570876972),(969,9445881522747591958688),(970,563017030878896181),(971,118210990178356),(972,563003285440069692),(973,38387896273771601955930159),(1010,968374536339898420),(1029,35738154885149),(1030,463922444504809545),(1031,213859374194732),(1032,69827377741886),(1033,69827377741879),(1034,563000534513369133),(1035,463906499438460975),(1036,69825297276990),(1037,563017029335531597),(1038,69827377856572),(1039,3837386676579804168214),(1040,463922444504735766),(1041,69827377766455),(1042,140202833862860),(1043,9445881518899636953303),(1044,633902378359559148983006216366),(1045,77380661434359821083853020),(1046,4685909879623900274705),(1047,69825297047574),(1048,8560329705973458854023),(1049,34088551882774),(1050,47832917008437),(1051,9445881522748330311893),(1052,118209782218887),(1053,1148539965200285846),(1054,860288146155643045),(1055,468430990793498671),(1056,9408979018054733832385),(1057,1035937877672665142),(1058,495453140528439366),(1059,135253286379572),(1060,4095636601008770613294),(1061,9335178527112722751676),(1062,2324537475457372700676),(1063,85770296270901),(1064,68725181423645),(1065,64987179143083960426365063),(1066,9445881507353758130336),(1067,77378373619188434813231126),(1068,563003285440045109),(1069,69827377872990),(1070,2324537475457708244996),(1071,69822218338743175975985174),(1073,53332018757661),(1074,1153045214564819104),(1075,69827377872958),(1076,287229293081465383518948442118),(1077,1031448024156020871),(1078,572024229194113079),(1079,5637570588),(1080,106115355779241),(1081,3691421732),(1082,688180),(1083,3320765255823988736044),(1084,968384434159108228),(1085,1107986125593690175),(1086,68725651234869),(1087,9371765713852376473685),(1088,2109593453679396780227621541707782),(1089,1148522370866495638),(1090,468430989786751023),(1092,557140121105158536195325821085),(1093,63775701426229),(1094,55531042127945),(1095,1031448024424554697),(1096,1044947826982305928),(1097,67103315660577396190797865),(1098,100617327526020),(1099,232759024215713978697287647236),(1100,140200551833772),(1101,8227819877804515295294),(1103,4280059003000813330438),(1104,55531511914569),(1105,118210990178439),(1106,563013729055580196),(1107,116010759012502),(1111,9335097462319832735908),(1112,77380661434362020106969276),(1113,100616052473988),(1114,9076622334266440728708),(1115,140202833797267),(1116,68723168157725),(1117,5192928265382676990855906528378902),(1118,35737819226129),(1119,12282159236),(1120,20605386951702276787986697789051879460),(1122,55529364168745),(1123,571992890495352870),(1124,32946955209650388519141380),(1125,69823350833184),(1127,126447528517671),(1128,4612154448319676522569),(1130,522450545815232548),(1131,1819489987679600669),(1132,8560316187477995470984),(1133,572010484829143110),(1134,124807321936022),(1136,34088551882790),(1137,631423173033954123608812273836),(1138,13423149161),(1140,571992890495377446),(1141,436895898602479645),(1142,572025878663061551),(1144,562985691106377760),(1145,97311141625888),(1146,454914145604223049),(1147,2535558723117864623443701752406048),(1149,4612235521360111845453),(1150,309515236103133249541041930284),(1152,55528894382121),(1154,69825498521617),(1155,609133602643964089856338354214),(1160,563000536661000252),(1161,46733808017444),(1162,463926292795432998),(1163,127008023134343),(1164,4685941425712012869679),(1166,122602056810528),(1167,4990022472862822023681257518145621),(1168,35737819201558),(1169,1764713253186938012756388855562244),(1170,6715317457704702353462),(1171,30240126844950),(1173,14905261974673376526368),(1175,51682885427219),(1176,122602056810525),(1177,122060220833975),(1178,14362337335),(1183,9076766475297066918038),(1184,4058752127208035762198),(1185,4026982453),(1187,139650863194285),(1190,1040455223679312073),(1191,118210789040275),(1192,9408965501208202059959),(1193,106115557081245),(1194,571987392802971689),(1195,14295285892),(1197,572025877857574941),(1198,8264843976389180268597),(1199,1107994922022486151),(1200,16949563708181030193928527322701692967),(1201,38387490413869084560539692),(1203,463901001746030614),(1204,69824827285557),(1205,11208491143),(1206,69827377684535),(1209,9445872500153832251552),(1211,10738647173),(1213,1040435979809603759),(1214,463922444504735795),(1215,69827377725500),(1217,4990022472863264745527480802885670),(1219,1148524020133937318),(1220,7084369465202650300469),(1223,126457259827241),(1224,105565935550637),(1225,463918595878494230),(1226,9076843046387410083975),(1227,68725181661213),(1228,122604070346814),(1229,619037123143232545580559597714),(1232,9445872500154369171649),(1236,1148541614467629206),(1238,15436677225),(1239,15301681193),(1241,12214525975),(1242,436891499951816733),(1253,56631627399206),(1254,69827377684545),(1257,6494006103054195196039),(1258,139101174472878),(1260,9445881518900173586611),(1262,13422633001),(1265,1148518522240204950),(1266,69823350931488),(1267,14295384198),(1268,1745030),(1269,69823350874141),(1270,633902378470275642222282490038),(1272,222657480679500),(1274,1026930678417924150),(1278,5192923331761572835450359744471250),(1280,454896551270432809),(1282,968391031162069127),(1295,69825498669118),(1297,217707664891948),(1298,53332488708128),(1300,53332421550112),(1301,522470889196527684),(1303,9445881522747390746814),(1304,130307430523052),(1308,122604070322238),(1309,3837386691973973729321),(1310,69826371133495),(1311,7674777890300112208007),(1313,69822679752751),(1315,9408979023552426025150),(1316,121503820193874),(1318,8523620411),(1319,53331616145440),(1321,3837386693622905561120),(1322,563013731270230075),(1323,9408965508355497582782),(1324,69827176046639),(1326,9408979022453853921468),(1327,4575283472122610548780),(1330,3542180230654153293840),(1333,38387232159441056772317225),(1336,55529028624425),(1338,468430992672219143),(1339,4280086028997496553522),(1343,3837386691975785865248),(1344,105007051849766),(1348,4280113054993441464356),(1352,69825297129531),(1354,141295700901952),(1360,1040449725718405270),(1361,68723839295520),(1364,4021840617514677665836),(1367,68725584339004),(1368,1819489987478298665),(1371,67103315764160739926622246),(1372,8560329699926614810760),(1373,1144052852139499615),(1374,563003286043754525),(1376,121502545199136),(1379,981902929958609095),(1380,70126110207819738898301060),(1381,76473782561661418051313829),(1385,999917328266616967),(1388,3837359659931050475552),(1389,1067478469435760772),(1392,140202431144134),(1394,1076486768202145926),(1396,53332488675360),(1397,436900846606229533),(1407,118210789040294),(1413,62870636653085369849487496),(1420,55313042283370591749333065),(1422,53332153073729),(1423,1108003720128938134),(1426,563003285842878496),(1427,1098999269653364869),(1430,69823350833169),(1432,522453294460059677),(1433,382841706145816605),(1440,76473782561666368001384636),(1442,1108003719927685270),(1445,572025878461554743),(1446,1108007568553951367),(1447,53330676473904),(1448,1108003719927357575),(1449,4686035998007800373303),(1450,68723503702066),(1451,68723503718453),(1453,1139528917520589001),(1454,138003609215111),(1459,123709488226439),(1460,571992890830938160),(1463,1153060607123661005),(1464,936859236700815493),(1465,571992890495377430),(1468,127008023060627),(1469,436884902144081949),(1472,53330676531260),(1473,1108007568822427798),(1478,69825297080375),(1480,1148524020133838998),(1484,9445872506202152755387),(1485,118209782030471),(1487,9335178535360133562461),(1491,562985691710398496),(1492,51682885427238),(1495,10537287814),(1496,1286278),(1497,139654017433777),(1499,1040435979809603750),(1507,123709689569481),(1509,77380587633871626241040558),(1510,53332622778385),(1511,122060220711095),(1515,1765472083670319150),(1517,68723839320093),(1518,1148541614467629239),(1519,53332622876701),(1520,69825498677277),(1521,69825498619933),(1532,572025879535558743),(1541,114905475432480),(1542,1148557009173881015),(1545,1031445275242807497),(1546,30240126869509),(1548,4026966066),(1553,9408979023553500029150),(1558,33539064520742),(1561,77078356151936474907336882),(1564,121502545084448),(1569,563003284634443793),(1570,463924093772177430),(1571,139652338819167),(1572,15302459497),(1573,1144031959606591520),(1574,8523538487),(1575,85771571437601),(1576,77077544414117043620905126),(1581,122060220457095),(1582,122060220211335),(1585,123709689569425),(1588,53332622811168),(1592,126452360929359),(1593,30829305680793252013326340),(1595,1144037465621504206),(1601,122060220588179),(1605,999917328266281095),(1606,118211661512887),(1608,572004986935435337),(1615,563003286044188737),(1618,963883583378350217),(1620,1108003718115508390),(1622,463904850171043881),(1625,436895898468065297),(1630,69823350833181),(1631,118209782218888),(1632,51682885550135),(1633,10537189508),(1634,572008833883758630),(1639,118210252169382),(1640,1842007985816510510),(1643,1004372540053184550),(1644,1035941177416278183),(1647,87970997739655),(1649,563005485268770889),(1655,69826370871355),(1666,468426593351049284),(1669,427877702889340951),(1670,52231164887063),(1671,554003234286264358),(1673,53332152950839),(1674,53332153114679),(1675,468430992672546863),(1676,35061247124809994245414953),(1677,240187571441019951737509085201),(1679,436895897461628957),(1680,9335115478367811158180),(1711,35737684967453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2705829 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dca024c3df09b1 0x56e40287f1059e 0x11240128bc7017a 0x6be00587e6804b) (w 0x961a48025088e 0xf7c21b81af0e21 0x1dac16787e8835f 0x3f40ad42078fc2)) (q (w 0x56e0d783b50716 0x223c2638bc702c5 0x3c02e8c1306c2 0x58e01280c1016a) (w 0x2ba20d7c427147d 0x10c04b438b824e 0x1fc41c58739076a 0x56c0d780fd040e))) (q (q (w 0x122021c05d0932 0x11dc1da80fd091e 0x174070838f070e 0x3c0b183490086) (w 0x2f460980c1016a 0x3ea012c361004a 0xc7c2ab4043808e 0x25e30386528093)) (q (w 0x8b207dc2411105 0x7ec36b88770836 0xbec50f415b901e 0x1cbc55486a309be) (w 0x19442d684e90e56 0x6be101867482c7 0x149a103c60d1661 0xdc0c542fb978e)))) (q (q (q (w 0xa340f08162806f 0x634253871711f6 0x58e30586351022 0x23520c5c2e51065) (w 0x125c19341d783ae 0x1ae41fe8cee851b 0x7e4687431f9552 0x4cc47b436194b2)) (q (w 0x238401988328717 0x1384275838a8067 0x3c1b18b708717 0x1e642a183c0873b) (w 0xef625382b1052e 0x1e2a1c0c5c30701 0x17641fc43c19a0a 0xf7e2a5854914be))) (q (q (w 0x400983850b1d 0x1b7c35f86fb02c2 0x3bc21e86150786 0x2b417d40ef8bbe) (w 0x1e4a056c5030d16 0xf2a0b0c6910296 0x2be012829f015e 0xc3ef84c90c3a)) (q (w 0x740a587eb12e6 0x2ba0b0c69102c2 0x1a440a589730992 0x1f4a057c4210fb6) (w 0x2bc30e862512d2 0x740b0864b0842 0x58634889a0815f 0x58414fc01d0859))))) (q (q (q (q (w 0x1994321843082c3 0x1f6c0a586910c3a 0x58400e84210916 0x10d403e808685f7) (w 0xa7c29880c116de 0xbec16482d913aa 0x1a440b0814b0916 0x16c41e5407d815e)) (q (w 0x2be17c8834810f 0x73420284071051 0x28c43324161839e 0xc040d7429f8cc6) (w 0x1c1c53286f0835f 0x16f427a83fe85f7 0x3cc3c143fd8e36 0x16d4527879081e7))) (q (q (w 0xebe2c383ae87ff 0x1e82213c2f10941 0xc3f5442d924a 0x1a9c2be44318fbe) (w 0x176c04b44378af2 0x2dc3d140978aea 0x22a224c7a50f42 0x204c3ef408b871a)) (q (w 0x123e3ee845d8f42 0xf161e283c909ad 0x125e03e814d0f45 0x3a0e1c1c30f05) (w 0x18a434144c78166 0x136640d88fc8993 0xbac1b7838708dd 0xbae02e838f0012)))) (q (q (q (w 0x1c7c38983e914b9 0xf941f083b487d3 0xfa630f83e888df 0x17b4301815104d5) (w 0x16c3c181ef036a 0x1e0a26fc0e1009a 0x204c3bb416d82da 0x18fc22e44e18ec6)) (q (w 0x200a22ec2a109c2 0x134408874709be 0x200a298c05b0f06 0x137c29887470606) (w 0x137e02d8783009a 0x137c10f82e3100d 0x138424784b50f56 0x136c281845d11ca))) (q (q (w 0x20e462e80bb00b6 0x74451880501e2 0x1c9407087f10296 0x3a171c7e70692) (w 0x310c3bb445d817e 0x11da247c7d10eba 0x144406144df923a 0x137a270c2e3073e)) (q (w 0x4b41f344df90f2 0xd2c498886e87cf 0x14c617180bb0692 0x150e45084191551) (w 0x78422b843d07ce 0x1464303860507a6 0xf9e2e884db0a2e 0xf4e28b83d30a85)))))) (q (q (q (q (q (w 0xd2c27083e70a61 0xf9e17180bb0692 0x181c3188847123d 0x1064363453181c2) (w 0x14c43b18607113e 0xd241a587e7005a 0x14c43cf82e30176 0x14c617187e70e4a)) (q (w 0xdc41cb8a3b0f95 0x150e3e8862908fe 0x150c1e984eb113d 0x177c21c802d01c2) (w 0x3c0f08457087a 0x176c32b87e7022a 0xb8c302860708ae 0x2cc05f853113ba))) (q (q (w 0xb8c05d83490696 0x13843c183e710ea 0xf9e2eb851e87a7 0x1f42270c127028e) (w 0x32cc3a744eb822a 0x13a43ae45318ece 0x12a428f889f026e 0x175c30585310ee6)) (q (w 0x2fc059800f005a 0x201a09bc2e30176 0x1bcc24c877317c2 0x14c60a3871f0c3e) (w 0x150e54a8be10ee5 0x201409b85310632 0xb8c21182e307a6 0xe7c1c441378176)))) (q (q (q (w 0x21d40d081368a63 0x152605f8528826f 0xf141e58645104e 0x1a3438983e90e2a) (w 0x187c1a481370c52 0x14443f383d3100a 0x19145c1413785c6 0x1c5407583c50796)) (q (w 0x187c0c2871307d2 0xb2a0c2c6290692 0x2fc059800f01c2 0xf1609383e68597) (w 0x49c05f80eb09bd 0xb2c0a383c50166 0x61440280bb0696 0x4dc3f385110692))) (q (q (w 0x13ac3e1418585c6 0x2ec21187da8597 0x1e2423b434b8692 0x3ac007887905d6) (w 0xd243cb8147017e 0xd2c27042eb8166 0xf9a1e2c51105d6 0xd0a1e9c0bb189e)) (q (w 0xc641e9823b0a86 0xf1405d871f0c96 0xbae1a5851105d6 0x1f6c45081150ff9) (w 0xd2c43882c50596 0xb161a482eb100a 0x201a165c4e10685 0xb1416582a112fe))))) (q (q (q (q (w 0x201428886930696 0x4dc0c2853105d6 0x4de17187e70632 0x11ea0c2c0e30e95) (w 0x2b9434442c590f2 0xb8e0a38cde8597 0x1122175c22f0a59 0x1634002434392da)) (q (w 0x13344cb876c8697 0x2dc21d84cb0176 0x16c3c14137826e 0x4de09b887480b7) (w 0x4a404f8409011d 0x1840a381cd0472 0x23e4fe866080c3 0x4a63d380250f3d))) (q (q (w 0x18a45a88b910f55 0x20121e2c00f01c2 0xc2c5e583d39022 0x1eac199828105ca) (w 0x136c2868c770926 0x201c5a68b51168a 0x384078814b078a 0x1e7a199c0b5001e)) (q (w 0xe7c06143e7979a 0xb8c3a684ed07ce 0x384078814b0f4a 0xbaa061c0b5001e) (w 0xbae09b81cd02ee 0x201c19986310185 0x1d32061c0b5078a 0x136c43c87a507ce)))) (q (q (q (w 0x17bc5a68b1f0d5a 0xb8c061814b0bce 0x2d400780e101e2 0xcce409848e8187) (w 0x2f343a443c5883e 0x20144a182bd0ece 0x22e436843e7826e 0x4dc1f383e98fe6)) (q (w 0x2c7c26d88790296 0x2d42f3861d169a 0x3c417180bd0186 0xcdc334440981c2) (w 0x6fc3c143378cc2 0x49c2eb851c883f 0x6fc02f87828927 0xcdc56d854d0aa2))) (q (q (w 0x2aec276848e80bf 0x26b4249805f091f 0x124e45c87f280bf 0x15440df8cad0f05) (w 0x124c19b8adb0a9a 0x17c36887f50606 0x200a02fc1370296 0x1d5c3f787cb120a)) (q (w 0x316c23b837100be 0x2f448b883b16ba 0x384078814b05c6 0x17e20484610186) (w 0x6fe3ab8bcd0f95 0x258c25685d70a35 0x2e341818a3d143e 0xc6448c8b8d0396))))))) (q (q (q (q (q (q (w 0x1f420e5c1370486 0x7740e5875d179a 0x6fc09b894310e6 0x6fe26d89170666) (w 0xf2c1f2884107cd 0x26b40df81f10a12 0xb8c05e89170186 0x118407080f1024e)) (q (w 0x6fe02f84db0812 0xbe070802f01e1 0x136c0178ac1037d 0xbe07080f1024e) (w 0x3f41f4848f0789 0xbc41d839500be 0xb8c05e80c3026e 0x384078814b024e))) (q (q (w 0x1e0c175808c805f 0x3340bc855d0096 0x4dc181882f198a 0xaa443984db005a) (w 0x4dc01282e31286 0x38405a887908ee 0x249c393885c8097 0x250c0bc82b911c2)) (q (w 0x90c175808d10a6 0x11dc01282e3005a 0x4dc07080b510f2 0x17c480878280bf) (w 0x94121804b0ffa 0x21e458f8629026e 0x2f43b980e1016a 0x3a017c0c3005e)))) (q (q (q (w 0x2a4563404b96f2 0x17e1c7844716b6 0xc3a046c1330cf9 0x37c4b587e50256) (w 0x2a609383490e4a 0x2a2061c9cd0fcd 0xbdc1e940a98176 0x4cc05141bf89f2)) (q (w 0x22c2051c0a90256 0x2c1d440a98c82 0x185c43b41cb8f46 0x1aa215cc49b094a) (w 0x23241d742e38722 0x9f62fb827c85d7 0x2292199c629104d 0x189c2dc43378c26))) (q (q (w 0xf163148680872b 0x8ca0b8c50902e1 0x190438441438286 0x18600480608467) (w 0x4221aac61906a9 0x18a427841098bce 0xd860fe836087a7 0x13221f3c627086d)) (q (w 0xdf41fe43e98612 0x23e30e808e87fb 0x9c2204c1571245 0x8d43c142718b16) (w 0x8de11b8782846b 0x1e0a0b4c1690f05 0x8ec3c1422f845e 0x10de2cc87828477))))) (q (q (q (q (w 0x1e0a247c59d0f05 0x8c43c144938b36 0x6de0db87828463 0x1e0a035c06b0f05) (w 0x1943c1406f80de 0x18e031878280cb 0x1e0a02cc0590f05 0x6443c141b98372)) (q (w 0x64e0c987828323 0x1e0a0cac1950f05 0x6643c1419b8336 0x5ae0b587828333) (w 0x1e0a0b7c16f0f05 0x65c3c1406980d2 0x6f60de8782832f 0x1e0a0ddc1bb0f05))) (q (q (w 0x69c0d141c18382 0x5d60d381748347 0x168a0b9c1a702e5 0x69c2d0449b834e) (w 0x1c60d38070894b 0xbe408f82ff0b69 0x32b449382d7022e 0x207208fc1830486)) (q (w 0x28920a9c2bb02a6 0x7b40b941a7893a 0x15f20b9c5590aa6 0x1bc1dc42f98332) (w 0x13262df879a895b 0x1ee43d880250f65 0xa1c315880689bf 0x2ec43ea819703b2)))) (q (q (q (w 0x90415787690282 0x18340a8826504be 0x13860cb800e84cb 0x13ae31589d90505) (w 0xbe2278c2030ac5 0xe4432d42f98c5e 0xe4628c851f07e6 0x3a286c60b0afd)) (q (w 0x70228dc0650f1e 0x1bc20f452d80de 0x2edc0b482728a63 0x18c46544543883e) (w 0x8dc031809e8aa3 0x65c57f406380ea 0x16c0dc88b48aa7 0x6644c341b980ca))) (q (q (w 0x27c01c809a8aaf 0x1a3c0ff87e68073 0xf400741ff8f56 0x180437c45639166) (w 0x32c140828705ca 0x15d6317819910be 0x15fe459805b001d 0x13c000805108d1)) (q (w 0xaac44540018d8a 0x6f2028c6cb009f 0x5a40dd446982de 0x20cc06589768b0f) (w 0x128617b84a08b1f 0xa022ccc05b005d 0x5922cdc19701ce 0x18c42238b1f168a)))))) (q (q (q (q (q (w 0x167603580f082cb 0x38c0788b9b1985 0x14fc010800e8b43 0x165c29c85cb080e) (w 0x861c6862d092a 0x23121b7c36f070d 0x31423b43878562 0x5c1c686030bfe)) (q (w 0x1542062c0e30c52 0x38c0b244078332 0x17845408a5682cb 0x60c3378a3b0b76) (w 0x3ac30182c4892b 0xb16059826b017e 0x14fe06f81971721 0x111c0048b9b005d))) (q (q (w 0x242238598805f 0x74c12a85428b2f 0x107c11a822f02ee 0x5de24981990382) (w 0x38c00b8199114d 0x154e43c85528a87 0xc6a2cccb790041 0x335c44945a3819a)) (q (w 0x30445945ad8306 0x102e2058cd88b63 0xee01d803f163d 0x68a2dac1990a35) (w 0x3943c782850426 0x69420f421384ae 0x20f40e041a58386 0x74a2dcc281050e)))) (q (q (q (w 0x226412a82810322 0x13e41d2419193c6 0x1822e5c3c30d92 0x1942c3406180ea) (w 0x95c471800f046a 0x6642f786010c06 0x21ca03ac5570a7e 0xaac20440198032)) (q (w 0xe622c3c87316ae 0x180462885790926 0x7340e885c70bfa 0x1d42ab853f0332) (w 0x17a203ac30d0c4e 0x19426341d181b6 0x3434406439980b6 0x10dc37144c79326))) (q (q (w 0x16e420f45578332 0xbd42df88668ba3 0x216c68b852085eb 0x14d44b18675108a) (w 0x5742a345218c6a 0x22322a3c6130b56 0x15163f6834d0a8a 0x11422f3cc151099)) (q (w 0x6ea2f4c39b01ba 0xc342cd45f582a2 0x191c2f4899a8bef 0x17a61e4844d0a0e) (w 0x3c4a7840b1905 0x102e02d80650a36 0x1eac41980cb1705 0x141c517829105ca))))) (q (q (q (q (w 0x116a148c1370c52 0x1dca19ac3350932 0xc2419e813f10c6 0x228219ac34d066a) (w 0xcd416c87730952 0xa463fc82910796 0x3f42838087106d 0x2aa043c7610466)) (q (w 0x190438986650592 0xe5432640ab8c3a 0xa6c14f40fd8c3a 0xe7214dc3151322) (w 0x1d1a14fc44f1916 0x5343d0422b8456 0x2e62164c7b300fa 0x149c1e589ed07c2))) (q (q (w 0x99c00e87190216 0xe54245882b0bda 0xa6a085c5030c52 0x19043608bdd053e) (w 0x10541e384030436 0x140c0f9824f0916 0x2b613380ad0802 0xf2c21a806107d1)) (q (w 0x1b041ab82790a52 0x7442b141f38a06 0x86e186814b0182 0xa7e27f845f0795) (w 0x9e436083c50795 0x200431d87ac84f3 0x3042bf43159012 0xcf60a58335816a)))) (q (q (q (w 0x14bc29584bd178d 0xcfa1abc5b7104a 0x147c24c86690542 0x175c046839d8c1a) (w 0x113c284827e878b 0x3c020821d081e 0x65c11b8063013a 0x105c099839c80c7)) (q (w 0xf1411b81bb00c6 0x1ef40c886410c52 0x6e42d9816b0fe2 0x18a43d580e30322) (w 0x18e34b859f0c36 0x38c079874b0dd9 0x18a42cf80630f56 0x5e44c140638d2e))) (q (q (w 0x14cc46e85510cf6 0x38c31486010bfe 0x16cc0b5855484ff 0x113c619439d8c36) (w 0x19400743e184ae 0x7b40e143e980b6 0xfa41e281e983d2 0x644320862907c2)) (q (w 0xae43eb41ed81c6 0x5e44e5857107de 0x11fc2a8837119b2 0x136c0f685ed0bde) (w 0x18a4046851f0a3a 0x38c0c8839d03aa 0x2363de85d7135a 0x7ac34e80410129)))))))) (q (q (q (q (q (q (q (w 0x1ac11b81c30382 0x25404687f0812b 0x9fc03180e30322 0x1ffc3d58697135a) (w 0x147c16f8b9e80c7 0x186c09385d7029e 0x16bc04c408d8b66 0x220c284841304fa)) (q (w 0xc9c2f482e506ce 0x65c150865f001e 0x8dc09e81bb03ea 0x49c0e78641011a) (w 0x5ac34b85b30816 0x1ef401380e30322 0x5ac1f0855b0fe2 0x1a5c2cf861b0b66))) (q (q (w 0x26b413f80e30322 0x16e40b484e0804f 0x19a42eb8c388133 0x2640e181e5046e) (w 0x7a4314864107c2 0x272c3fc40998322 0x5e433d847f06e2 0x17b42f78551050a)) (q (w 0x6441ce86290132 0x1a5c4d6827f01c6 0x102c09380270fe2 0x9e3d580630ffe) (w 0xb82031c1b901e1 0x357c09982c70d76 0x3c00880b908fa 0x14f403180df01b6)))) (q (q (q (w 0x112c23e40638b3e 0x175c058851f163a 0x644078809507d2 0x87c3a040958266) (w 0xa405c81c308fa 0x37c06d83e9001e 0x18ac0318133012a 0x81c17280fa80c7)) (q (w 0x23409e847d05c2 0x25621586410322 0x2662eb8b1d0fcd 0x347c3e18c450fa5) (w 0x32c04c813d08fa 0x10ac214809501b7 0x10a403186990b3e 0x70a04ac42b135a))) (q (q (w 0x5ac046806b046e 0xd4401682ea81bf 0x2c43e287d3001e 0x175c0a78b1d0172) (w 0x11f468f826481f7 0x3ec11b813d0386 0x26207dc42b0852 0x14d453f80fb00d6)) (q (w 0x19040c880df0906 0x36c093842b0852 0x18c04a842b0852 0x10ac21486990396) (w 0x1a5c4d6802700c7 0x25605f857e804f 0x2cc35880bf09c1 0x2cc04a80eb0133))))) (q (q (q (q (w 0xc9a013c0270f56 0x1640dd409590f6 0x39c3f24059832e 0x1ac58540db832e) (w 0x8941e5875902c2 0x293c3b988770a82 0x73c0e686411452 0x1d5206fc56103aa)) (q (w 0x4f41d78225011a 0x1dcc3ff8a5f10ee 0x15845148a4f01be 0x75419986410c96) (w 0x87c19382a31a3e 0x73416882e50656 0x4cc3ed87cd0c52 0x1eac07181910f7a))) (q (q (w 0x26b403187f1004e 0x129c527865a804f 0x183440282b1155e 0x1ef43ed81330f9a) (w 0x1eca013c7f1004e 0x38c04c406387f6 0x9e01387ab011b 0x2663d080050f45)) (q (w 0x1f6c06fc0050fcd 0xf0a013c9ad004e 0xd045148a4f19a2 0x1ffc2b08243102e) (w 0x1ef43ed81330f9a 0x167a073c7f1004e 0x3ee0dd81c102da 0xb0c13484a908a9)))) (q (q (q (w 0x9d461680cd0bc6 0x16c07d817904f6 0x2cc374800f005a 0xa3410f8703017e) (w 0xbbc2b08a29149e 0x182c0998b4f0682 0x15841c587fe82c3 0x5842538133193e)) (q (w 0x39c3ed87cd135a 0x9e3f887bd004e 0x182c15884a70721 0x129c1a2845a81cf) (w 0x6e62428a7682c3 0x145a0e6c4190bd5 0x38c4c4411b8236 0xb943578127064e))) (q (q (w 0x99c12784cf10aa 0x18a4281868b063a 0xb9439e8326839f 0x3c444181270282) (w 0x1eb438c80e30c06 0x79645b83e90a06 0x172435780e30535 0x99c12781cf0212)) (q (w 0x7943458641063a 0xca441241cf8a06 0x7a6320868b099e 0x9c05b81cf0fcd) (w 0x18a40f48772839f 0xa6a0f4cb33100a 0x99c12781090b92 0x140c3458641063a)))))) (q (q (q (q (q (w 0x1f9c13681e9100a 0x73e01380b7039e 0xf1c24c843908ad 0x1a2c18e81091056) (w 0x159c3df85030c52 0x4263058027039e 0x1dcc0a08cbf0f55 0x19c445b83e910a2)) (q (w 0x42401380b70fce 0x3ac35741098f7a 0x1a2c18e824f10aa 0x9c05b87e7100a) (w 0x20e0418772839f 0x42404680bb0f56 0x2241e54109839e 0xe601c809d00f2))) (q (q (w 0x9c05b81090fcd 0x49c04a40278f7a 0x38c38c8cbf0c06 0x9e01387da8113) (w 0x140c45b83e90111 0x122c41540898c52 0x4fc11a8054812b 0x156346808505b2)) (q (w 0xc342e68217199d 0x1eac080c101181a 0x2f3426d85728213 0x17f40e180610eb6) (w 0x6444418169046a 0x38c646800f07d2 0x1eb418685f703a2 0x9c31481090fe6)))) (q (q (q (w 0x1f3c080879e80c3 0x6f2030c02700c2 0x238411a810182f2 0x8cc17283090b3e) (w 0x42609b8629148e 0x2f7c0c787010a89 0x54408484db0a12 0x1dcc4a188730542)) (q (w 0x4dc4d6860b0c52 0xe2402a86410d1a 0x201401380610632 0x17dc0e88bae80c3) (w 0x4dc42887ab0ee6 0x34c0c4881e8213 0x73444f418f86f6 0x182c0c787f1094e))) (q (q (w 0x1c3ff8109135a 0x9c13c802700c2 0x26b406f40278fb6 0x512013c7db004e) (w 0x21411a822f0612 0x154c00740618d1e 0x1dcc042c0b10172 0x1fc40138d1f0213)) (q (w 0xb4a0a2c7ab0f7a 0x14242f683cb08de 0x7c443c847708f6 0x2c405c810d021e) (w 0x39c402862901d6 0x1bc3de860f024e 0x2ccc3b940eb804e 0x1fc40a280eb0f7a))))) (q (q (q (q (w 0x2b634580ac81d7 0x79415880890f55 0x19c44024089815a 0x3ac04480ad021b) (w 0x2263ed87bd004e 0x1fc43f388590995 0x1bfc39d838081d7 0x294c53f83a319a2)) (q (w 0x22407541458a6a 0x1bc05c88b2831f 0x2dc3f341cd8282 0x63e044818f039f) (w 0x7463da84cd0f6d 0x1f6c044818f0ace 0x63e36b822c8113 0xb1420f820b0dd9))) (q (q (w 0x187c247816d0386 0x18a43fc879700de 0xedc28f41e5900a 0x29fc25480911452) (w 0x2ec0938773029e 0x1ffc29a839f0f2e 0xa84479409183ca 0x1e5c16281c3024e)) (q (w 0x5b431181e580de 0x7a631487f9091e 0x49c53f8a2911ed 0x129c3ff85350f2e) (w 0x1fc404881e90b52 0x1f9c3de8089004e 0x2b40134091800a 0x18a44238bdc83d3)))) (q (q (q (w 0x20a0f6c7ab03d7 0x7a40f688050176 0x37c04887bd0112 0x160c0f280268123) (w 0x188c0b687bd0c52 0x79604480910e3a 0xadc48883450091 0x201405d8773096a)) (q (w 0x22438e816d0842 0x7440f280910b06 0x1f6c0f281cf03ca 0x1240d080268093) (w 0xccc19483ca804f 0x12634686410ec2 0x87403c846514ad 0x295a03cc09d013e))) (q (q (w 0x27410e80790a12 0x22611d83d080f3 0x7e4019828d0be5 0x4cc1778b4f0682) (w 0x157c3de80918866 0x2763f880270f56 0x174206fcc4901bd 0x24c0cc80e30b6a)) (q (w 0x189c0e8c4370a72 0x87c2fa854a83cb 0x293c2b0832b14be 0xef41a681331456) (w 0xb940ea87cd0ff2 0x1e3c140819107d2 0x794624860b01c6 0x1ef43f880270332))))))) (q (q (q (q (q (q (w 0x11c2e841e5813a 0x10dc37183e7132a 0x7a60cc86270a72 0x9c04e81e501be) (w 0x37e345810a813b 0x27401387ab021a 0x27405b87e70f7a 0x140c07187808217)) (q (w 0x9c0858199013a 0x27604e80b70fce 0x124c25683630095 0x42e31b819b071a) (w 0x2b840b888910795 0x4361c6849300de 0x3ac0f2c027013a 0x7b612687e681d7))) (q (q (w 0x7040f188990dd5 0x664249806f0a62 0x78c68a879c83c7 0x79407587b70f6a) (w 0x3a075c027013a 0x26a42bd844f008a 0x1f9c4a6838d0116 0x2dc013809d0926)) (q (w 0x664667404581d6 0x11401387ab061a 0x1a2423980f08117 0xce411a81b70c92) (w 0x15e42bb819512a6 0xa4204ec13f0c4e 0x19b454a8805072a 0x130c3b940eb8632)))) (q (q (q (w 0x3ac02a81958466 0x1560228027100a 0x2a428384c509ad 0x55430d8233020a) (w 0x1f32054c68d072a 0x175c08d405580aa 0x2742e389530112 0x8d40b58100813b)) (q (w 0x274172830911c2 0x338c3fc84370a72 0x9c4288773094e 0x1f3402a808b008a) (w 0x156013810d0fe2 0x11401380750f55 0x15602a80a700aa 0x73c347810d03e5))) (q (q (w 0x116013804500aa 0x101a02ac16d0a6d 0xd1404b408b84a2 0x188c2aa85590b4e) (w 0x15204bc53902da 0x15630f8539086e 0x3ba04ec25304d5 0x4e44da845515b2)) (q (w 0x1f343b9834d0952 0x118c2af87f90c16 0x2ec08680551892 0x1ef40138045100a) (w 0x10dc04b40558fe2 0xd341e080ee812f 0x1f343fc88d111ea 0x43425384631892))))) (q (q (q (q (w 0x114013855f012e 0x1563f88055094e 0x1fc402a84cd0fcd 0x25e4fa809880ab) (w 0x156022813700a9 0x1a2c30f85050129 0x15440285030c4e 0x1eaa04ac027008a)) (q (w 0x22e01380450116 0x22c05d80830f79 0x2dc3f38045012a 0x1f6c022813700aa) (w 0x6646678074808b 0xb041934055861a 0x2ac449540838656 0x1c0c04182e905e6))) (q (q (w 0x1f345148561149e 0x1143f880838266 0x2565698bb08117 0xa840a2884b0ff1) (w 0x1b409e8078814f 0xc9c3ac821f05ca 0x105c053813b065a 0x142428e83cb098a)) (q (w 0x38c0f8809509b6 0x16341cf86410cda 0x347c3b980450ffe 0x22c00181330f56) (w 0x1e600187e70fe2 0x1e409980e71009 0x233c21940798fe2 0x65203cc079008a)))) (q (q (q (w 0xe243bc87f90092 0xc3f387ff0f7a 0x1252024c079008a 0x11e423b85fb06e2) (w 0xa40b9408b8c52 0x23742f781610ab2 0x1eac18680e30642 0x1f9c1cf849b0f7a)) (q (w 0x201467187f9000a 0x1143ff858d0092 0x201408f80790712 0x11402487ff0712) (w 0x2922014c7f100f2 0xf4c2dd882b0efa 0x18a43458c23015a 0x85c0d140498a06))) (q (q (w 0x10e02186890d66 0x2224192866b0eb1 0x22640a082b10e1a 0x10c3b987bd05ca) (w 0x180c226885112a2 0x1c6407188050bf6 0x18a43d5804917ba 0x32c04540438a06)) (q (w 0x1634281804312ce 0x1ffc01480450c16 0xa601480b70fce 0x632021c147065d) (w 0x1b3a024c2ab0c72 0x1e6286869f10fa 0x1dcc16684c50cd1 0xf2c0ce88eb08de)))))) (q (q (q (q (q (w 0x3142f684390222 0x2de400b845102e2 0x2560718641071a 0x1ef4053c0a901d5) (w 0x11404a87cd0106 0x25640287f10052 0x5ec41985a31a31 0x90c0c0843305de)) (q (w 0x1ef405383888153 0x305405488050fe2 0x11430580950f56 0x21643f840958052) (w 0x67c5d840a7812a 0x38c05387bd1722 0x25442887730052 0x88c17f88e0814f))) (q (q (w 0x20540c0850d00f2 0x1eac1218c150092 0x2542538045014e 0x2e442740498fe2) (w 0x37c2818529100a 0xe22014c0290092 0x132c3f8859510b2 0xa43f380b7000a)) (q (w 0x38c1024029808a 0x1172024c2510146 0x14da04acc8315a6 0x235c3b940a78e16) (w 0x293c2b087030176 0x1dca056c0a31452 0xd4c26d813d15d6 0xc9c05687cd012a)))) (q (q (q (w 0xa24074822105ca 0x1fc431480e30092 0x11401487ab0146 0x28a438140498f7a) (w 0xfcc4838455079e 0x2bac176851f09b6 0x2ec3b984a90272 0x18a43ff858d0306)) (q (w 0x2563de860b0fe2 0x6b406683851101 0x924616828f0302 0x158438388770dfa) (w 0xd045278221044e 0x1f345a781331452 0x31601480ba815b 0x14a4570835f0795))) (q (q (w 0x37e1c68171056a 0x105c06f89dd0159 0x4e4575851f09b6 0x157c06287730952) (w 0x1fc42318029012a 0x4dc02287bd0092 0xa40f580498052 0x22c0658920812b)) (q (w 0x1ffc2c681830a06 0x22c28185488117 0xa402480950f56 0xa409b87bd008a) (w 0x2dc26687f08053 0xffa014c0290fce 0x3342f340458d0e 0x90c0c08cad12ce))))) (q (q (q (q (w 0xa601487da8093 0xb5a045c0e30511 0xaac52a40958486 0x305430580a8815b) (w 0xafc0fd8044818b 0x4cc5c082e9065a 0x37e17483fe808b 0x18a40e28b4d0595)) (q (w 0x4843b940e7888e 0x250c15084ba81d7 0x1874268846107ca 0x39c065818a81df) (w 0x18a4077848708f2 0x39e3208029088e 0xbbc0998ba71009 0x19c43f940ef81ce))) (q (q (w 0x1eac3de80e701de 0x712073c0290692 0x18a45ad848700be 0xa2c4a1834880bf) (w 0x17c1a487ab017a 0x1ca202fc02901ce 0x18042cf873d02d6 0x174405e8127064e)) (q (w 0x64407882e50d5a 0x24502803b032e 0x38c0b2808d001a 0x121c314802909a6) (w 0x1ef402f80291266 0x111c071893e8013 0x18a4014805f0012 0x362cb89e88013)))) (q (q (q (w 0xfc07d403b8052 0x70a01fc39b19b2 0x17e034848f02de 0x202a034c68d01f9) (w 0x1eb43df87750e7a 0x71c5548466811b 0x11e406e89e681cf 0xa43148447169a)) (q (w 0x1dbc1c3876481df 0x1a34043808e81f7 0x23e223864109a2 0x1a4043853b0155) (w 0x111c31484d10d1a 0xabc24f83a080d3 0x1ef420c80bd0ee6 0xf3426d851d0a32))) (q (q (w 0x3bc28485070796 0x362043c0290c1a 0x21c055c133025a 0x21e01483490052) (w 0x20142eb804300d1 0xf2c26d80290a3a 0xe7c07785090a0e 0x2f43ba4043810e)) (q (w 0x141c1e5808f025a 0x3bc01480430a12 0x2af40634043810e 0x10c07784db0052) (w 0x1dcc05e80288087 0x1db2021c043025a 0x1fc2034c2af017a 0x10e07785030086))))))))) (q (q (q (q (q (q (q (q (w 0x1f3c30e8b2712ad 0x21e223810d122e 0xbcc047c80f031d 0xafc68d832d064e) (w 0x3640d382b11546 0x147424c8087157a 0x136c01480090a32 0x141c1e583cd0a06)) (q (w 0x2602180ef0a12 0x2f43b384db1579 0x21e021802901de 0x1f22004c03b0011) (w 0xabc23088c506ca 0x1f3c3b3861d09a2 0xba4460403b8f62 0x14d4193832d05e6))) (q (q (w 0x56404680171002 0x1efc3fd873d0b22 0x2f401d8b5b004a 0x141c1e583cd088e) (w 0x183402180ef0a12 0xee04380178052 0x5c26d8abd01f5 0x3bc01d80bd004a)) (q (w 0x1a004c0090052 0x2600480178086 0x2aa01dc13306b9 0xd240148009002e) (w 0x3bc28187f10052 0x5e0ec88068013 0x6ea021c0090f7a 0x21e2f783e91596)))) (q (q (q (w 0x49409180a101f1 0x2241f182e500fe 0x175c35b806b0476 0x293c2b0851d0786) (w 0x201c16c84ed149a 0x144400487db100a 0x4fc07f84810792 0x45440340438086)) (q (w 0x10e00480430fb6 0x1dca018c0310fbd 0x1f6c03fc80717c6 0x10e02180898012) (w 0x180423f84110b01 0x38c0cc8551114e 0x342046c3930c5a 0x1cc66140a18012))) (q (q (w 0x1ef411d8039013e 0x175c035813d03b2 0x201c050851d082e 0x2440340398012) (w 0x10c01c808880e7 0x7643de40398f9a 0x21cc37789428087 0xa1412b8bae8113)) (q (w 0x2ec2050c6310b36 0xb400740ab832e 0x2c405c802d913e 0x4cc01c40d18c1a) (w 0x15443c7808681b3 0x8d416a81130156 0x126428887bd04e6 0x49c07180a10352))))) (q (q (q (q (w 0x36401c87ab0a2a 0x80c044408780e6 0x129c28a8b8d147a 0x80c33c40a181fe) (w 0x28404340ab8602 0x21e01c807301b2 0x28603984e901a1 0x2ac068c1150111)) (q (w 0x21c05040ef971a 0x4cc00387b0810f 0x21e3ed80870072 0x13b4050c0090d79) (w 0x21ea07cc039010e 0x115c064881904ae 0x38c035809f0046 0x313c01d823b0c62))) (q (q (w 0x183428b8417024e 0x28407c85890846 0x3ba011c039010e 0x36405080f907ea) (w 0x1ad401c80870046 0x68a011c039010e 0xc2c198807713a6 0x180446e8295050e)) (q (w 0xee0ec80728073 0xdac45781511225 0xe430d8173068a 0x38c09e81430172) (w 0x24143ac40398c62 0x126c3de87ab0072 0x1f3401d80730046 0xe60398115100a)))) (q (q (q (w 0x1f343ff87790ff1 0x21da01cc0230072 0x10f415483470992 0x84422d85d30bb6) (w 0x12a438788eb09d2 0x1f3440387730ffe 0xe600480230072 0x7240da81f90361)) (q (w 0x19e42748151009a 0x126426281f50d3a 0x1cc411c807705ca 0x1c8c0d481d50b66) (w 0x1d6416c813f084a 0x20c5268bcd0f7a 0x8c071855f09da 0x1de08a88048077))) (q (q (w 0x1cc01c87ab0076 0x7841ef40398f9a 0x2a242a58a2b0e6e 0x338c0ac834d0b26) (w 0x1cc011860d0ff2 0x1fa01cc7cd0072 0x22201cc0390012 0x2554253803b949a)) (q (w 0x20e52680d080ff 0x31407f807312aa 0xc6a043c0390046 0x18341788d190066) (w 0x31403f409f92aa 0xe400480310952 0x20a018c0870046 0x143404f895517c2)))))) (q (q (q (q (q (w 0x240188807182a 0xfe2018c0230072 0x55c55486f506b2 0x196419b8a010e5e) (w 0x71c12284670556 0xe624e84ab0c6a 0x167203fc1fd0391 0x2ecc23440838292)) (q (w 0x1e3c2bc8393001e 0x14e40cc82f90126 0x1b3a043c4370c62 0x1952049c2ab0576) (w 0x2d41f440a1871a 0x3c405883e8816b 0x34c066869e818b 0x5fc1b081b281a3))) (q (q (w 0x366157850a81a7 0x8bc4bd805f1129 0x14e441880f70616 0x17e31781990926) (w 0x14e40cc84370af1 0x5740af889681df 0x3ee347835681f3 0x1fda07ec0250ff5)) (q (w 0x1f43de40ff804a 0x52403585b08203 0x33e28980ce80d7 0x1f7a077c62f01dd) (w 0xc43ed41058062 0x44634c8800821b 0x44e1bb88bb1041 0x1f7208dc4970f69)))) (q (q (q (w 0xdc2b6411f8592 0x46c3f440378ad6 0x1f40a687ae8237 0x21dc41f88668243) (w 0x110c05281df12c6 0x13c1bb858b07fa 0xc43f5404f8c1a 0x48e01487df0fea)) (q (w 0x4963d180090f5d 0x4e640480090fd1 0x4ee3e080090f69 0x50e3f080090fe9) (w 0x1efa0a2c1cb0f59 0x7744394147853a 0x342c43641499286 0x2da20a6c2f116e6))) (q (q (w 0x546156860d03ae 0x53615886350299 0x18c407282570529 0x55629a854681cb) (w 0x2941fe827108e9 0x57e2c5844306ee 0x177413180cf12f9 0x162c306800506ee)) (q (w 0xe9c1eb8214819f 0x236a0b0c41d0956 0x2b20b5c63504de 0x1b4c2ca860d0072) (w 0xe62ca800511da 0x39c02980d310ed 0x2b62ca80a505f6 0x2b40ac83370a41))))) (q (q (q (q (w 0xff405287030072 0xddc2ca80050886 0x5432782988073 0xddc30680050d72) (w 0xbea00ac6d50dee 0x5540a9816b00a6 0x110c1fe80a50072 0xe61bb8595000a)) (q (w 0x1f52029c11b0fc1 0x4843fa40ad823e 0x34e09c80530012 0x1f8a073cbc71571) (w 0x348208dc7fd0012 0x1f9a090c4370a72 0x155c3d0413980e6 0x2c08f41538fae))) (q (q (w 0x14e2158053016e 0x1f42069c0d30275 0x1daa08fc7c50012 0x1f7a0aac7770012) (w 0x10ec188416b8052 0x2ea44b0883482df 0xeb20b8c24309ce 0x18b42e28021089e)) (q (w 0x18bc0e887e68043 0x14427d8bd682e7 0x17e20bdc81310ce 0x5e40fb85790b76) (w 0xbc40a888e90066 0x1eac402801d0f7a 0x18b400485390272 0x3740708bae82ff)))) (q (q (q (w 0x743ce418b818a 0x2e43b9418d8f5a 0x1e3c17284c105c2 0x66407188a70502) (w 0x1bc24980e6831f 0x2ac08c88ca81cf 0x3341aa8c731486 0xcc3b980bd0fb6)) (q (w 0xbc447489eb16e6 0x2ae09c818f0f56 0x46641c85b5197d 0x204c26d858f0a51) (w 0x201408c87ab0606 0x2ac3de801d0296 0x1ffc3f381390ff2 0xd6c06240ab8fe2))) (q (q (w 0x39e4a680e6818b 0x6ec1cb8169001d 0x173c1f482350b4a 0x333c3c784250c02) (w 0x38c2a1808d0aa2 0x5ea046c0090332 0x8f431a860d035e 0x5cc0bf87ab0606)) (q (w 0x4e43f380ab086e 0x6fa055c7f10ffe 0x2dc3ed80ab0016 0x1ef208cc0ab0fe2) (w 0x1f6c3f887ab067a 0x2ac3f880b70232 0x2ac00583b08233 0x1dec40241698232))))))) (q (q (q (q (q (q (w 0x5ce33680ab084e 0x5ce0b9896d0159 0x1fc405b811902d2 0xfa42fa41198156) (w 0xa0c120825704c2 0xcb4193821f05ca 0x6640358759025e 0x20143d586270562)) (q (w 0x1cb40b5860d100e 0x2dc08c816b0016 0x201a0b4c0ab0fe2 0x5ac3de87ab0436) (w 0x2ac3f880b70232 0xf344f8417b82d2 0x57414f86d301f2 0x20d446a82e505fe))) (q (q (w 0x1dcc4d982bd015e 0x1fe440280610d1e 0x9b430683890f7a 0x2c0b4817b100e) (w 0x1fc405b811902d6 0x7c0e040618156 0x155c07b840d194a 0x10dc317819901de)) (q (w 0xec4055401f8a72 0x118c336801f0f56 0x2ac03080250016 0x7e0f4801e81ef) (w 0x118c03080250f56 0x3e6055872d0156 0x15f205ac0b501e1 0x201a023c19b008e)))) (q (q (q (w 0x2d44f480470c4e 0x1fc407b80f9041e 0x11e0308539086e 0x103400f8bb30a59) (w 0x11240a9819901de 0x5cc01484370a7a 0x18402380290fbe 0x2ac3f880b708c6)) (q (w 0x25b4088401f8ffe 0x4e2023c7a908c6 0x1862af801f03b2 0xc9c0fd80df0f99) (w 0x4cc15888f1057e 0x4cc2738c69100a 0x184005855f003e 0xafc0ad832681bf))) (q (q (w 0x2a8c63488f105c6 0xac409984e7163a 0x7c3068463028a 0x22fa030c0610abe) (w 0x66431785d10182 0x37c249806f00c2 0x37e689801e80c3 0x1842af8091003d)) (q (w 0x246235813880c3 0xaac15d8171003d 0x157c09c80ef9286 0x3bc40240918122) (w 0x3de03087bc81df 0x3e63b180750eed 0x1eac03a86bd1895 0x3dc05e80f9095e))))) (q (q (q (q (w 0x157c00f84630122 0x1eb403a87be81f3 0x118c00580f91012 0x23203ac09100c2) (w 0x4ec02a87eb010e 0x1840488075024a 0x1eaa030cc4d00ab 0x7c02a84e50aea)) (q (w 0x7a02ac0610abe 0x62a030c55f1046 0x245c4f44075827e 0x1543f34087888e) (w 0x1ed202ac0f7001a 0x34543f5408d8942 0x7c01480918fbe 0x7b403080550abe))) (q (q (w 0x124c1c688d880c3 0x184011810b00de 0x18602a855f003e 0x15d43ce850f0f41) (w 0x7c272805500c2 0x7641ee40f78abe 0x1fac33f82dc81f3 0x7c01487df0f82)) (q (w 0x201208cc0550abe 0x2014046811901ee 0x46407c81190abe 0x23602a855f003e) (w 0x201a02fc05f02ed 0x58a07bc0550052 0x1e8404b879f0a7a 0x3dc27280610aea)))) (q (q (q (w 0x154402855f003e 0x3e602a87da812f 0xe07c8003012d 0x1bc02a802900bd) (w 0xea403b87a080bf 0x7c001805f00ef 0x23403080550abe 0x4fc062400381ee)) (q (w 0x1f4c3d18c470ce6 0x157c00f808d0006 0xe03080550052 0xd1405c842d08b5) (w 0xe3456487a1095a 0x42c03784930a86 0x15403080030046 0x1eea001c55f003e))) (q (q (w 0x1ec202ac00301be 0x1d0c27380d71042 0x82202ac24300aa 0x8044428203107e) (w 0x170a02fc243030e 0x13dc36a89410e76 0x17c0a480af01ae 0x1ec41bb8cc106ee)) (q (w 0x7c001872d060a 0xc3ff405580aa 0x1862738cc080bf 0x2363e6805f06ee) (w 0x2d4065860d10ad 0x2343f881ff0296 0x15609c826d00aa 0xdf41e185db11f5)))))) (q (q (q (q (q (w 0x18436a846d09aa 0x151c05784e701ae 0x1ef2046c53509e2 0x2c07740978e5a) (w 0x1dbc2c2808c81bf 0x201a046c60d1172 0x1543f8814b01f6 0x31a41bf4097812e)) (q (w 0x184096892f0706 0x23407e877509ce 0x2c05e80df012e 0x4e402a80250486) (w 0x7c02287ca80ab 0x33a022c2b10006 0x1b72030c37702c2 0xb9460c82810bc6))) (q (q (w 0x1eac19a8127064e 0x236158891502f2 0x175415f84b70029 0x131c0958aa303f6) (w 0x56158803505c2 0x23604680bd0ec6 0x131c27b85c30625 0x1b0c39983a50562)) (q (w 0x49c15f857100a2 0x18341bb808d066a 0x1ef402289ad0f9a 0x91a028c0550006) (w 0xe9463484890d36 0xddc27382dd0266 0x1b1412e8112811b 0xb942ef8a23091a)))) (q (q (q (w 0xd417084c70452 0x1d6c0a087750e7a 0x2343f8806b066a 0x1efc40487cf06ee) (w 0x1443338111028a 0x14600580550006 0xe82046c0550f55 0xac4306865b0956)) (q (w 0x147420d808e812f 0xafc0fd809709c6 0xac459288f1064e 0x1e32047c335024e) (w 0x15bc0bc84eb0a4a 0x16ec39d85c306fa 0x8a429a80370daa 0x1d643fc88071546))) (q (q (w 0xcb417281fb024e 0xac40128055064e 0x1ac00f8335024e 0x1443de808f0fe2) (w 0x94001871d011a 0xde005880500a2 0x234403853f13d1 0x9c201bc139006e)) (q (w 0x1eec3ce87b1047a 0x110c43b405197f2 0x1e7c03083fd0b56 0x1143ca8a911086) (w 0x23ec0288b530562 0xc30684e511da 0x57a022c0370c6a 0x1463ce87b10292))))) (q (q (q (q (w 0x13d427781030971 0x25fc408832707b2 0x114c17882b1103a 0x1e7a028c01f00a2) (w 0x11400f8051009e 0x2c01b8373006e 0x1b0c22186de808b 0xddc2de80a507da)) (q (w 0x1ea4421879f10b6 0x13e00184e5189a 0x2d4065896d04b1 0x13c00f87f10296) (w 0xdc1b98045006e 0x25b401b400b8016 0xe7c0038037047e 0x25a40a2400b8016))) (q (q (w 0x1ef2005c0370016 0x1a022c037139a 0xcf43f8805f1632 0x11ac0058037008a) (w 0xc8c3f8400b8fce 0x9c3ef81310f5e 0x11a01bc0030016 0x262022c0370006)) (q (w 0x11462687a102de 0xd0c01b800b09ca 0x512022c0370016 0xde01b8045189a) (w 0xc0058027100d 0x11608a87d8804f 0x13943d9816f00c5 0x2c0018045085e)))) (q (q (q (w 0x27342b34047804e 0x9c00580470fe2 0x13e2c580ec808f 0x20141ee81d9004d) (w 0x1f0a028c00b008e 0xc08880270036 0x11c40283dd0996 0x27ac187401b8016)) (q (w 0x144215801b039a 0x2c023880507ba 0x7a00dc027006e 0x9c0058003008a) (w 0xff422185ca803f 0x9b42c58377014a 0x1c00f8027006e 0x13c003401f8036))) (q (q (w 0x7c08884cb015a 0xdc013801b0632 0x1fc2005c0030016 0x2c3f3401b822a) (w 0x7e08a87ea8017 0x250a013c58b000d 0x118c092813b06f2 0x1ef201bc00b0012)) (q (w 0x2a01bc03705ce 0x222022c1d900e6 0x1ecc2768a4d07ea 0x1f041218919006e) (w 0x24022879d0f76 0x1f0408a80030016 0x2c00480450f66 0x1c9c3fc4045806e)))))))) (q (q (q (q (q (q (w 0x3c1d1886b0d4a 0x90c05c80b11286 0x90c48c87f101d6 0xcc23180450156) (w 0x2c5b980cd05e2 0x176c2b4873e808f 0x6400984590756 0x4e30683a30d4a)) (q (w 0x2794192812f0db5 0xbc401981510d56 0x1f3200ccb73019a 0xcc47480190026) (w 0x2dcc06684dd05e2 0x118c05582431232 0xdc02387db0016 0x4e43de87ab008a))) (q (q (w 0x2ec2009c00b08c6 0x2c001871d10d6 0x7643f887730026 0x764055858b0f9a) (w 0x27ac009800b08c6 0x2c23181390f7a 0x2c00680228027 0xce00980198342)) (q (w 0x1fc201bc0750015 0x2c402801d803a 0x12c41ea845a808b 0xaac04984bf088a) (w 0x159406685e516aa 0x219c470827709e6 0x246423183031026 0x8f431a860d0486)))) (q (q (q (w 0x118c05580450016 0x118c05580270016 0x21440aa40278016 0x34c00680370fbe) (w 0x242318033004e 0x9e00983190016 0x36005800d0025 0x1d8c00686a10f41)) (q (w 0x1e940c680370c6a 0xc6401387af0066 0x3600580090026 0x1ef2009c00b0212) (w 0x162009c01313d6 0xdb40a782310a9e 0x1e2423080bd062e 0x31dc2e885ef04aa))) (q (q (w 0x2d14205819712be 0x5944998b1f0182 0x8c22380b509a6 0x18c400480030a22) (w 0x8e005800d01c6 0x3406281410fe1 0x1eda009c0130046 0x79c1f4402792ba)) (q (w 0x3407186310006 0x27ac3b940038016 0x4e00987bd0067 0x183465f8127067d) (w 0x2c00680e30c62 0x50c0a080c4806f 0x2c23180850046 0xfa401b4023801a))))) (q (q (q (q (w 0xde157800d04ae 0x4d40a180830eb9 0xa14172832716f6 0x8c0aa82af006e) (w 0x2423180130276 0x2c00680e30c62 0x663f880190027 0x52c65f806f0005)) (q (w 0x64009800d0016 0x1d9434287708007 0x137a005c0030ec6 0xc157898914e2) (w 0x97c0ac8128801b 0x2f4005800d1286 0x361cf800308a6 0x1e843d9882d0ea1))) (q (q (w 0x1e8406c87b28027 0x59c2a684a48033 0x105c18a83bb076a 0x136c28c851d094e) (w 0x2e4009887908ee 0x2409e810f0162 0x4e00180f1024e 0x2c00c8d1f0f79)) (q (w 0x2434a800d0026 0x4940a480488017 0x24231800b1006 0x16641b7400b8006) (w 0x2e410c87890096 0xe34550862d0012 0x302c1da400d8efe 0x49c00680c90056)))) (q (q (q (w 0xe345bc8aa101e2 0x2e005877f09b6 0x360ec820d0f39 0x3409280a90275) (w 0x374070800f0022 0x1834231800b0196 0x18ec3ce400b8006 0x3600181d90f76)) (q (w 0x19c02e800f16f2 0x8ac3ae40138016 0x4c40181250276 0x19c02e800f16f2) (w 0x118c005804d00da 0x1fb2005c0030012 0x5e43f7863714e2 0x50c3db88e90d0a))) (q (q (w 0xc231800b0f4a 0x36043800c8017 0x3401881d90f65 0xde41a0400d8016) (w 0x34092813b0246 0x2e005800908c6 0x11641df81b90525 0x29c421f850d0e0a)) (q (w 0x1f543908c15013e 0x27ac68c806919a2 0x255434282f1029a 0x1e940a187b70486) (w 0x2c001860d08c6 0x2e409e85a08017 0xbdc013870d0ea6 0x10c3db80030016)))))) (q (q (q (q (w 0x2cb43a6400b80e6 0x55c001860d0152 0x13402b80e9036a 0x3c070814101e2) (w 0x2c05880b90006 0x2e400581410b42 0x22f402b875c801b 0x24001812501e2)) (q (w 0x3c070800b0282 0x118c00680b10172 0x2e400581410b42 0x1ef423181390066) (w 0x18f415480f48017 0x9dc43980cd0aba 0xc12183030302 0xc02e89dc801b))) (q (q (w 0x1fbc0ec88028027 0x101410c862d0033 0x241c784770776 0x384001858d0b06) (w 0x8e00189dd0026 0x111c0f780ff131d 0x384001858d0b22 0x1d140a08022804f)) (q (w 0x38400980f1004e 0x46c0ec87ec8027 0x641c683b906c6 0x16442c1800908c6) (w 0x8e00580030b1a 0x9e3e381d9023d 0x2c2ca84630046 0x2de400c40238006)))) (q (q (q (w 0x16340048067001e 0x165423180270006 0x12c013402b8006 0x118c01580190046) (w 0x4c2c685950012 0x12a00cc00b0006 0x16343ff40238142 0x8c4ee40278006)) (q (w 0x4c2c18019004e 0x2e3de800b0006 0xa009c39f000e 0x2440387ff0c76) (w 0xea00cc0870f56 0xc4aa800d1046 0x4c0058319020a 0x2a006c0190012))) (q (q (w 0x36402800d003a 0x1e427d80d10dcd 0x255418188131066 0x25412188070302) (w 0x343ed8003182a 0x263d580090032 0x2c086802f13d1 0x363f880090026)) (q (w 0x1041e5807b0135 0x3943c783930472 0x3c631894f0426 0x25dc078883900e2) (w 0xc006814b0dca 0x38c318800b0026 0xc00989dd0012 0x5c1470013))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8052374135008961297316442509058089),(1,434216),(2,6980034645),(3,1581128),(4,1761333),(5,864759303813726261),(10,2535558723118159757835332705755165),(11,17046446145),(13,123153826160725),(15,9371909828490696507477),(16,9371986446867557441737),(18,15369674953),(20,2089172),(22,44130662878837564213149769),(26,35737685065757),(28,38388006922701498959175721),(30,104465886683271),(31,69520835587228884573519912),(33,12885942369),(41,1139528361791193152),(45,9195020328),(50,9195003944),(57,1761406),(59,7896161326732772384822),(62,139103321989175),(63,4095636594410358448172),(64,28412560945290357556559889),(69,1108003718585311284),(72,9371909876321398562871),(76,963886880704495670),(78,1098981675722113076),(81,100609676443681),(83,604184865318366881486663352372),(87,47832715681845),(89,1204276),(91,15100207189),(93,1286196),(95,1089588),(97,117656268021825),(99,1744924),(104,218256749289476),(106,572010484829118496),(109,968374534258720808),(115,1040455223410761768),(121,1031427681042202664),(128,139103320932407),(144,9335115477818054836264),(152,1144038014773264510),(155,1581108),(156,1032278),(162,117659959001142),(170,85770363387932),(181,14228111444),(182,125905154768936),(186,1026915284114505769),(190,35737819283485),(194,1108003718115483700),(201,96218475716648),(203,100616522227752),(210,70126183859667699789512744),(213,38386826159930250604445725),(221,792724804889280552),(222,1044931881714614312),(225,1044931881580167208),(236,8523620417),(237,4612235521357964099629),(246,1753212),(255,1157548813655220406),(269,1148541614333370551),(294,1015895),(296,12282388532),(301,15503646772),(331,563009333223759925),(335,9445881510652964077758),(339,1842040971433844782),(359,68725986730013),(363,562979093835259945),(365,1130521714037350462),(378,572025879065534511),(387,69827377741871),(399,2576135920818977133846715372519468),(413,2287643987311497232388),(420,1744948),(421,56630687997993),(436,2072663),(442,3837386691975651647561),(460,9194340392),(473,139103523487844),(501,76473782561664169179316385),(504,12819341489),(507,69827377619015),(516,215419098289421144135301373970),(527,1044926384022028328),(536,1144053407936053374),(539,128108608659496),(548,963886880704430134),(557,6174711876),(558,9798991924),(565,14295203927),(571,122060220711062),(581,139103322218702),(583,128108474212392),(584,572017630178107414),(592,572025878998425653),(613,8322211925),(614,6510272597),(620,2535603288052326241976796079046700),(646,6174711827),(657,14942245545809868374022),(660,127008492937348),(691,1013427578131185728),(707,37782141844153106822406162),(726,64984448741187540274831401),(760,123315045737117300424278060),(783,16980549684),(785,16443547700),(824,68723839262773),(854,9076694401208206639236),(869,216057927548972),(870,1098981675453677620),(871,217707194990636),(880,1153060604707446836),(886,139100905914420),(929,47833118335026),(963,3837377684775725506565),(1029,35738154885149),(1032,69827377741886),(1038,69827377856572),(1041,69827377766455),(1050,47832917008437),(1060,4095636601008770613294),(1069,69827377872990),(1074,1153045214564819104),(1075,69827377872958),(1076,287229293081465383518948442118),(1077,1031448024156020871),(1081,3691421732),(1087,9371765713852376473685),(1101,8227819877804515295294),(1122,55529364168745),(1123,571992890495352870),(1131,1819489987679600669),(1133,572010484829143110),(1142,572025878663061551),(1149,4612235521360111845453),(1175,51682885427219),(1178,14362337335),(1187,139650863194285),(1197,572025877857574941),(1203,463901001746030614),(1204,69824827285557),(1206,69827377684535),(1228,122604070346814),(1238,15436677225),(1239,15301681193),(1254,69827377684545),(1262,13422633001),(1272,222657480679500),(1308,122604070322238),(1313,69822679752751),(1333,38387232159441056772317225),(1338,468430992672219143),(1367,68725584339004),(1368,1819489987478298665),(1371,67103315764160739926622246),(1440,76473782561666368001384636),(1445,572025878461554743),(1459,123709488226439),(1460,571992890830938160),(1511,122060220711095),(1517,68723839320093),(1532,572025879535558743),(1592,126452360929359),(1608,572004986935435337),(1630,69823350833181),(1634,572008833883758630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2705829 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1d0c006c0090fcd 0x514229800b0486 0x1024439400b8012 0x2bc27382ff125e) (w 0x243f38003106a 0x2012009c009028a 0x2c18c801300a6 0x19c43de400b8012)) (q (w 0x161a009c7ab0016 0x139c00cc2ff125e 0x760068003106a 0x20d2011c9690019) (w 0x1ffa00cc0030032 0x136c4328807053e 0x1fc40a581ff0032 0x20d41728023003a))) (q (q (w 0x4c00680d712ce 0x2e00480030016 0x170416b85e31921 0xe400087350d9e) (w 0x204417e885b060e 0x2c3d540138006 0x10c449a80988017 0x2c0148009100a)) (q (w 0x2441180908033 0x2643f880190052 0x4c200cc0090016 0x26401480190046) (w 0x1fc2005c0090016 0x7c3e9401983b2 0x3200fc029003b 0x943e6402388d6)))) (q (q (q (w 0x8c16787f0804f 0x9c3fc402b818e 0xc01182bd118a 0x13e40094027818e) (w 0x4e006800b04da 0x12dc08383db052d 0x1b3c00089f1023a 0xba417982271562)) (q (w 0x545ed80350256 0x2314013800b04da 0x3400180c7057a 0x4c40340018046) (w 0x8c00087bd0436 0x1f6c013802b0016 0x2772000c00d000a 0x26bc0018001004a))) (q (q (w 0x32005c0030002 0x7a006c80506d2 0x1da009c0090016 0x4c004800b12da) (w 0x21fc3ef4015801a 0x2c0148013002a 0x25b43f34013801a 0x4c3f884490262)) (q (w 0x2c0148009001a 0xa400e800c8027 0x35200ac0090016 0x11c42208849022e) (w 0x16ec2bb837111b6 0x14e4317881111f6 0x18d427288ed17f2 0x160c30687df0fb2))))) (q (q (q (q (w 0x3400980010b1a 0x5400580290006 0x4c2009c015099a 0x1c2b380290942) (w 0x4c3f8800d0b2a 0xc2c680090016 0x2dc00d40078002 0xecc3f187fd100a)) (q (w 0x2c01480070fae 0xc00480010b22 0xe17885ac8003 0x4da003c0010691) (w 0xfc401e40098002 0x2e0cb81bd083e 0x3600780650349 0x64c376809d03a5))) (q (q (w 0x16c0e1841f0dc2 0x4059845d0002 0x1c01480168027 0x2fc059802c802b) (w 0x4dc3de40178002 0x5600080150037 0x29a00dc0010035 0x7600080070c46)) (q (w 0x7e00080e108b9 0x1f6a011c0010175 0x40594025800e 0xae00080be804f) (w 0x188a016c0010c3d 0x4128402f8002 0xce00086cc8063 0x96a01ac0010dd9)))) (q (q (q (w 0x40b640378002 0xee00080a28073 0xe6201ec0010309 0x407940418002) (w 0x11e00080da808b 0x22a01fc001007d 0x21ac00640018002 0x3601c8027091e)) (q (w 0x21a2024c2f10355 0x178c125837514ea 0x9ec13a8cc50bc2 0x12410f81bb02f2) (w 0x126178860b0946 0x235c286852308b5 0x6240dd821f16d2 0x2ada025c179030e))) (q (q (w 0x331400f85e109b6 0xbc4024804b04ea 0x1040808039004e 0x1dcc00687cd135a) (w 0x543f387f10046 0x9426588050abe 0x1f400187bc803f 0x5400f87f10fce)) (q (w 0x4e401284cb100a 0x136200fc0250996 0xfdc0ed85e30492 0x29ac17888c705ea) (w 0x163430886350306 0x2074557831e8083 0x5a024c5f1054e 0x31c40ed80490962)))))) (q (q (q (q (q (w 0xbc440888670b7e 0x343e681390c6a 0x18442af853d08c6 0x243de80150fe2) (w 0x7c01280b70fce 0x201a006c0150fe2 0x1c29e80290082 0x7c00680090f7a)) (q (w 0x543f8400d804a 0x4c32e801c802b 0xbc01c8121086e 0xf2c3198b408027) (w 0xbc26d84fd0cee 0x34419d40178916 0x5c2948011003b 0xacc15282210d9e))) (q (q (w 0xbc44058cbd0542 0x243de80230ee6 0xa9403f8490803f 0x202c65e80cb0566) (w 0xfbc1c9850108ee 0x4c0118773003e 0x2dc3f380210272 0x1ef40038029002a)) (q (w 0x343ff80250012 0x136c01585288027 0x1f9c00988051696 0x243de80b70272) (w 0x9400680150ffe 0x226c294400d8f56 0x3a009c011069e 0x11c00ac02b004e)))) (q (q (q (w 0x52010c00d003f 0xe400285830016 0x843f3800d008a 0x6409c4005804a) (w 0x2d9c00b400b88c6 0xb940078035179e 0x4013803d0d5a 0x3431880310056)) (q (w 0x2e039800b100a 0xc401586ad179d 0xb944cc800d0c62 0x343188001004e) (w 0xc9c15b8154802b 0xec00082e50046 0x3423180150c62 0x7640b5400b8016))) (q (q (w 0x1fc43f380070996 0x2c06140158016 0xdc1a58802802f 0x1c0b58005001a) (w 0x1c00a80170052 0x7b2002c00b0fce 0x27340b5400d8016 0x2dc00587e7000e)) (q (w 0x1400587e7001a 0x10c3f840058036 0xcc4a381748017 0x401e80350056) (w 0x6002802d0c62 0x1fe2004c0090015 0xe3c01f4005800a 0xb6c07883eb08ee))))) (q (q (q (w 0x3c5b380e100b6 0x87c150802b004e 0xb43b9817d1016 0x2e004802305e2) (w 0x34426d80810459 0x4c29486d90966 0xac36786cb08b6 0x290c15982a5069a)) (q (w 0x39c0be880b0f9a 0xbc43ed800b0ee6 0x2401180050c12 0x28e2004c805000e) (w 0x443c385290bb2 0x74367400b8b22 0x32f415982a50442 0x1f6c00582f11016))) (q (q (w 0xc3ff80230ee6 0x1c004800505e2 0x7c3d540038fce 0x19b400087aa800b) (w 0x1f9c00180050632 0x8c3b94001900a 0x400387db12b6 0x273412640018036)) (w 0x6403801b0002 0x80070051 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h56 h59 h60 h64 h74 h76 h92 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2705829 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4152,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1141 21),(R Z1983 u167 167),(R u121 Z2943 121)⟩,⟨(R u15 Z308 15),(R Z1388 u92 92),Z2276,Z3259⟩,⟨Z681,Z1571,Z2413,Z3651⟩,⟨Z944,(R Z1787 u33 33),Z2646,Z4025⟩⟩,⟨⟨(R u65 Z65 65),Z1187,(R Z2034 u56 56),(R u121 Z2980 121)⟩,⟨(R u1 Z417 1),Z1500,Z2335,Z3322⟩,⟨(R (R u15 Z747 15) u143 143),Z1620,Z2465,Z3749⟩,⟨(R Z983 u81 81),Z1819,(R (R Z2695 u120 120) u124 124),Z4054⟩⟩,⟨⟨(R u65 Z126 65),Z1235,(R u57 Z2076 57),(R u121 Z3132 121)⟩,⟨(R u76 (R u74 Z500 74) 76),Z1524,Z2359,Z3498⟩,⟨(R u76 Z816 76),(R Z1657 u92 92),Z2551,Z3868⟩,⟨(R Z1040 u92 92),(R u37 Z1879 37),(R (R Z2829 u53 53) u56 56),Z4078⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z1310 u28 28) u154 154),(R Z2164 u108 108),Z3205⟩,⟨(R u76 Z547 76),Z1547,(R u15 Z2386 15),Z3561⟩,⟨(R Z904 u17 17),Z1752,Z2600,Z3944⟩,⟨(R u21 Z1085 21),(R u101 Z1934 101),(R u57 Z2927 57),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4167,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1154 u151 151),(R u101 Z1988 101),(R u60 (R u57 Z2948 57) 60)⟩,⟨Z333,(R Z1392 u92 92),(R u37 Z2285 37),Z3263⟩,⟨(R u74 Z698 74),Z1583,Z2425,Z3666⟩,⟨Z956,Z1797,Z2651,Z4034⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),Z1196,Z2046,(R u121 Z3037 121)⟩,⟨(R u74 (R u65 Z437 65) 74),Z1506,Z2342,Z3328⟩,⟨(R u15 Z779 15),(R (R Z1630 u64 64) u160 160),(R Z2483 u108 108),Z3774⟩,⟨Z990,(R Z1841 u164 164),Z2770,Z4058⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1248 57),(R u121 Z2096 121),(R u121 Z3144 121)⟩,⟨(R u74 Z510 74),Z1530,Z2367,Z3506⟩,⟨(R u76 Z821 76),Z1724,(R Z2565 u178 178),Z3896⟩,⟨(R u21 Z1050 21),(R u101 Z1895 101),Z2852,Z4106⟩⟩,⟨⟨Z183,(R u74 Z1331 74),Z2188,Z3209⟩,⟨(R Z564 u79 79),(R u15 Z1556 15),Z2390,Z3603⟩,⟨Z921,Z1758,Z2613,Z3950⟩,⟨(R u85 Z1106 85),(R u101 Z1939 101),(R u121 Z2931 121),Z4131⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1159 85),(R u101 Z1998 101),(R u57 Z2952 57)⟩,⟨Z353,(R u21 Z1456 21),(R u101 Z2313 101),Z3306⟩,⟨(R u74 Z715 74),Z1592,Z2435,Z3690⟩,⟨Z967,Z1801,(R u60 Z2662 60),Z4041⟩⟩,⟨⟨(R u1 Z92 1),Z1214,Z2055,(R u121 Z3041 121)⟩,⟨(R u76 (R u74 Z486 74) 76),Z1513,Z2346,Z3359⟩,⟨(R u15 Z786 15),Z1641,(R Z2487 u108 108),Z3817⟩,⟨(R (R Z1013 u28 28) u148 148),Z1851,Z2796,Z4067⟩⟩,⟨⟨Z157,(R u121 Z1265 121),(R Z2112 u97 97),Z3178⟩,⟨Z528,Z1538,Z2372,Z3522⟩,⟨Z883,Z1728,Z2586,Z3907⟩,⟨(R u85 Z1066 85),(R u37 Z1907 37),(R u57 Z2915 57),Z4113⟩⟩,⟨⟨Z190,Z1355,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3231⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z1560,(R u15 Z2395 15),Z3635⟩,⟨Z927,Z1765,(R (R Z2619 u59 59) u179 179),Z3954⟩,⟨(R u85 Z1111 85),(R u37 Z1959 37),(R u121 Z2935 121),(R (R Z4137 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1169 85),Z2016,(R u57 Z2956 57)⟩,⟨Z402,(R Z1470 u157 157),Z2329,Z3317⟩,⟨(R u15 Z731 15),Z1606,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3743⟩,⟨Z971,(R Z1813 u97 97),Z2677,Z4048⟩⟩,⟨⟨(R u65 Z115 65),Z1222,Z2064,(R u57 Z3112 57)⟩,⟨(R u76 (R u74 Z496 74) 76),Z1517,Z2351,Z3488⟩,⟨Z793,(R Z1653 u92 92),(R u121 Z2516 121),Z3824⟩,⟨Z1025,(R Z1868 u108 108),(R (R Z2803 u117 117) u120 120),Z4071⟩⟩,⟨⟨Z173,(R Z1282 u81 81),(R (R (R Z2141 u10 10) u44 44) u170 170),(R (R Z3182 u64 64) u190 190)⟩,⟨Z532,Z1542,Z2379,Z3546⟩,⟨Z898,(R Z1737 u33 33),Z2591,(R (R Z3914 u56 56) u120 120)⟩,⟨(R u21 Z1078 21),(R u37 Z1913 37),(R u57 Z2923 57),Z4117⟩⟩,⟨⟨Z288,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2219 u108 108),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z643 u5 5),(R u15 Z1565 15),(R u15 Z2401 15),Z3642⟩,⟨Z936,Z1774,Z2642,Z4017⟩,⟨(R u21 Z1130 21),(R u37 Z1970 37),(R u121 Z2939 121),(R (R Z4144 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4153,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1142 21),(R u101 Z1985 101),(R u121 Z2944 121)⟩,⟨(R u15 Z309 15),(R Z1389 u92 92),(R u37 Z2278 37),Z3260⟩,⟨Z687,(R u15 Z1572 15),Z2414,Z3661⟩,⟨Z945,(R Z1788 u33 33),Z2647,(R (R Z4030 u56 56) u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),Z1188,(R Z2035 u56 56),(R u121 Z2981 121)⟩,⟨(R u1 Z420 1),Z1501,Z2336,Z3323⟩,⟨(R (R u15 Z748 15) u143 143),(R (R Z1627 u28 28) u160 160),Z2470,Z3756⟩,⟨(R Z985 u81 81),Z1822,(R (R Z2698 u120 120) u124 124),Z4055⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1239 57),(R u57 Z2080 57),(R u121 Z3137 121)⟩,⟨(R u76 (R u74 Z501 74) 76),Z1525,Z2361,Z3500⟩,⟨Z817,(R Z1658 u92 92),Z2560,Z3870⟩,⟨(R Z1041 u92 92),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2830 u53 53) u56 56),Z4103⟩⟩,⟨⟨Z179,(R (R (R Z1311 u10 10) u28 28) u154 154),Z2170,Z3206⟩,⟨(R u76 Z548 76),Z1551,Z2387,Z3598⟩,⟨(R Z906 u17 17),Z1754,Z2606,Z3945⟩,⟨(R u85 Z1103 85),(R u101 Z1935 101),(R u57 Z2928 57),Z4125⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1156 85),(R u101 Z1995 101),(R u60 (R u57 Z2949 57) 60)⟩,⟨Z336,Z1393,(R u37 Z2287 37),Z3293⟩,⟨Z700,Z1584,(R Z2430 u79 79),Z3668⟩,⟨(R Z957 u17 17),Z1798,(R u60 Z2655 60),Z4035⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1199,Z2048,(R u121 Z3038 121)⟩,⟨(R u74 (R u65 Z440 65) 74),Z1507,Z2343,Z3351⟩,⟨(R u15 Z780 15),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2484 u108 108),Z3810⟩,⟨Z992,(R (R Z1842 u44 44) u164 164),Z2771,(R (R Z4061 u56 56) u120 120)⟩⟩,⟨⟨Z139,(R u57 Z1251 57),(R u121 Z2100 121),Z3158⟩,⟨Z512,Z1533,Z2369,Z3517⟩,⟨(R u76 Z822 76),Z1725,(R Z2567 u178 178),Z3900⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2853 u117 117) u120 120),Z4107⟩⟩,⟨⟨(R u76 Z184 76),(R Z1336 u92 92),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3210⟩,⟨(R u76 (R u74 Z592 74) 76),Z1557,(R u15 Z2391 15),Z3604⟩,⟨Z922,(R Z1760 u97 97),(R (R Z2615 u59 59) u179 179),Z3951⟩,⟨(R u85 Z1108 85),(R u101 Z1940 101),(R u121 Z2932 121),Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1166 85),(R u101 Z1999 101),(R u57 Z2953 57)⟩,⟨Z370,(R u21 Z1458 21),(R u101 Z2316 101),(R (R Z3311 u120 120) u124 124)⟩,⟨Z721,Z1597,Z2437,Z3694⟩,⟨Z968,Z1808,Z2663,Z4042⟩⟩,⟨⟨(R u1 Z102 1),Z1216,(R Z2058 u120 120),Z3105⟩,⟨(R u76 (R u74 Z488 74) 76),Z1514,Z2347,Z3388⟩,⟨(R u15 Z787 15),Z1642,Z2488,Z3820⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z1865 u108 108),Z2797,Z4068⟩⟩,⟨⟨Z160,(R u121 Z1268 121),Z2117,(R (R Z3179 u64 64) u190 190)⟩,⟨(R u15 Z529 15),Z1539,Z2374,Z3524⟩,⟨Z894,Z1729,Z2588,Z3909⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1908 37),(R u57 Z2916 57),Z4114⟩⟩,⟨⟨Z284,Z1358,Z2214,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z619 15),(R u15 Z1561 15),(R u15 Z2398 15),Z3637⟩,⟨(R Z930 u81 81),Z1770,Z2626,(R (R Z3957 u56 56) u120 120)⟩,⟨(R u85 Z1112 85),(R u37 Z1960 37),(R u121 Z2936 121),Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1170 85),Z2020,(R u121 Z2977 121)⟩,⟨Z403,(R u85 Z1475 85),Z2330,Z3318⟩,⟨(R u15 Z734 15),Z1608,(R (R Z2459 u64 64) u176 176),Z3745⟩,⟨Z972,(R Z1814 u97 97),Z2683,Z4049⟩⟩,⟨⟨(R u65 Z116 65),Z1225,(R u57 Z2067 57),(R u57 Z3117 57)⟩,⟨(R u76 (R u74 Z497 74) 76),Z1518,Z2353,Z3491⟩,⟨Z797,(R Z1654 u92 92),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3825⟩,⟨(R Z1036 u92 92),(R Z1869 u108 108),Z2806,Z4072⟩⟩,⟨⟨(R u76 Z175 76),Z1288,(R (R (R Z2143 u10 10) u44 44) u170 170),(R (R Z3184 u64 64) u190 190)⟩,⟨(R u76 Z541 76),Z1544,Z2382,Z3547⟩,⟨Z899,Z1749,Z2592,Z3916⟩,⟨(R u21 Z1080 21),(R u37 Z1915 37),(R u57 Z2924 57),(R (R Z4120 u56 56) u120 120)⟩⟩,⟨⟨Z289,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2220 u108 108),Z3247⟩,⟨(R (R Z665 u69 69) u79 79),Z1566,(R u15 Z2402 15),Z3644⟩,⟨Z941,Z1775,Z2643,Z4018⟩,⟨(R u21 Z1131 21),(R u37 Z1971 37),(R u121 Z2940 121),Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4163 u56 56) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1143 21),(R u101 Z1986 101),(R u121 Z2945 121)⟩,⟨(R Z323 u5 5),(R Z1390 u92 92),(R u37 Z2281 37),Z3261⟩,⟨(R (R Z692 u10 10) u142 142),(R u15 Z1573 15),Z2416,Z3663⟩,⟨Z946,(R Z1791 u33 33),(R u60 Z2649 60),Z4032⟩⟩,⟨⟨(R u65 Z67 65),Z1190,Z2042,(R u121 Z2982 121)⟩,⟨(R (R Z429 u10 10) u137 137),Z1503,Z2340,Z3325⟩,⟨(R (R u15 Z749 15) u143 143),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2471,Z3765⟩,⟨(R Z988 u81 81),Z1825,(R (R Z2699 u120 120) u124 124),Z4056⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1242 57),(R Z2086 u33 33),(R u121 Z3138 121)⟩,⟨(R u74 Z502 74),Z1527,Z2365,Z3501⟩,⟨Z819,Z1712,(R Z2562 u178 178),Z3871⟩,⟨(R u21 Z1044 21),(R u101 Z1889 101),Z2849,Z4104⟩⟩,⟨⟨(R u76 Z181 76),(R (R (R Z1312 u10 10) u28 28) u154 154),Z2181,Z3207⟩,⟨Z554,Z1553,Z2388,Z3599⟩,⟨(R Z908 u17 17),Z1755,Z2607,Z3946⟩,⟨(R u85 Z1104 85),(R u101 Z1937 101),(R (R (R u57 Z2929 57) u59 59) u185 185),Z4126⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1157 85),(R u101 Z1996 101),(R u60 (R u57 Z2950 57) 60)⟩,⟨(R (R Z350 u69 69) u79 79),(R u21 Z1449 21),(R Z2299 u173 173),Z3294⟩,⟨(R u74 Z709 74),Z1586,(R Z2432 u79 79),Z3670⟩,⟨(R Z959 u17 17),Z1799,(R u60 Z2656 60),Z4038⟩⟩,⟨⟨Z88,(R Z1205 u56 56),Z2050,(R u121 Z3039 121)⟩,⟨(R u65 Z443 65),Z1511,Z2344,Z3353⟩,⟨(R u15 Z781 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2485,Z3811⟩,⟨Z995,(R (R Z1843 u44 44) u164 164),(R (R Z2776 u53 53) u56 56),Z4063⟩⟩,⟨⟨Z141,(R u57 Z1254 57),(R u121 Z2102 121),Z3166⟩,⟨(R u15 Z524 15),Z1536,Z2370,Z3519⟩,⟨Z823,Z1726,Z2579,Z3902⟩,⟨(R u85 Z1060 85),Z1905,(R (R Z2855 u117 117) u120 120),(R (R Z4110 u56 56) u120 120)⟩⟩,⟨⟨(R u76 Z185 76),Z1341,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3211⟩,⟨(R u76 (R u74 Z593 74) 76),Z1558,(R u15 Z2392 15),Z3613⟩,⟨Z924,(R Z1761 u97 97),(R (R Z2616 u59 59) u179 179),Z3952⟩,⟨(R u85 Z1109 85),Z1957,(R u121 Z2933 121),Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1167 85),(R u101 Z2000 101),(R u57 Z2954 57)⟩,⟨Z400,(R u21 Z1462 21),(R u101 Z2320 101),(R (R Z3315 u120 120) u124 124)⟩,⟨(R u15 Z727 15),(R Z1600 u79 79),Z2439,Z3701⟩,⟨Z969,Z1809,(R u60 Z2667 60),Z4043⟩⟩,⟨⟨(R u1 Z103 1),Z1219,(R Z2060 u120 120),(R u57 Z3106 57)⟩,⟨(R u76 (R u74 Z489 74) 76),Z1515,Z2348,Z3390⟩,⟨Z791,Z1647,(R u57 Z2490 57),Z3821⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z1866 u108 108),Z2799,Z4069⟩⟩,⟨⟨(R Z163 u12 12),(R u121 Z1274 121),(R (R Z2138 u44 44) u170 170),(R (R Z3180 u64 64) u190 190)⟩,⟨(R u15 Z530 15),Z1540,Z2375,Z3525⟩,⟨Z896,Z1732,Z2589,Z3910⟩,⟨Z1076,(R u37 Z1910 37),(R u57 Z2917 57),Z4115⟩⟩,⟨⟨Z285,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2217 u108 108),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z621 15),Z1562,Z2399,Z3639⟩,⟨(R Z932 u81 81),Z1771,Z2627,Z3959⟩,⟨Z1128,(R u37 Z1961 37),(R u121 Z2937 121),Z4140⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u85 Z1171 85),Z2022,(R u121 Z2978 121)⟩,⟨Z404,(R u85 Z1481 85),Z2332,Z3319⟩,⟨(R u15 Z740 15),Z1609,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3746⟩,⟨Z980,(R Z1817 u97 97),Z2689,Z4050⟩⟩,⟨⟨(R u65 Z117 65),(R Z1231 u120 120),(R u57 Z2070 57),(R u57 Z3118 57)⟩,⟨(R u76 (R u74 Z498 74) 76),Z1519,Z2356,Z3495⟩,⟨(R u76 Z814 76),(R Z1655 u92 92),Z2541,Z3854⟩,⟨(R Z1037 u92 92),(R Z1870 u108 108),Z2823,(R (R Z4075 u56 56) u120 120)⟩⟩,⟨⟨(R u76 Z176 76),Z1293,(R u74 Z2150 74),Z3199⟩,⟨(R u76 Z542 76),Z1545,Z2383,Z3557⟩,⟨Z901,Z1750,Z2593,Z3917⟩,⟨(R u21 Z1081 21),(R u101 Z1932 101),(R u57 Z2925 57),Z4122⟩⟩,⟨⟨(R Z298 u69 69),Z1381,(R Z2221 u108 108),Z3257⟩,⟨(R (R Z670 u69 69) u79 79),(R u15 Z1569 15),Z2409,Z3645⟩,⟨Z942,Z1782,Z2644,Z4019⟩,⟨(R u21 Z1133 21),(R u37 Z1972 37),(R u121 Z2941 121),Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z4164 u56 56) u120 120),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1144 21),(R u101 Z1987 101),(R u60 (R u57 Z2947 57) 60)⟩,⟨Z332,(R Z1391 u92 92),(R u37 Z2284 37),Z3262⟩,⟨(R Z695 u142 142),Z1580,Z2420,Z3665⟩,⟨Z954,Z1796,Z2650,Z4033⟩⟩,⟨⟨(R u65 Z68 65),Z1193,Z2044,(R u121 Z3036 121)⟩,⟨(R u74 (R u65 Z434 65) 74),Z1504,Z2341,Z3327⟩,⟨Z777,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2482 u108 108),Z3773⟩,⟨Z989,(R (R Z1839 u44 44) u164 164),Z2753,Z4057⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1245 57),(R u121 Z2093 121),(R u121 Z3143 121)⟩,⟨(R u74 Z504 74),Z1529,Z2366,Z3505⟩,⟨(R u76 Z820 76),Z1723,(R Z2563 u178 178),Z3872⟩,⟨(R u21 Z1046 21),(R u101 Z1891 101),Z2850,Z4105⟩⟩,⟨⟨(R u76 Z182 76),(R (R (R Z1314 u10 10) u28 28) u154 154),Z2183,Z3208⟩,⟨Z558,Z1554,(R u15 Z2389 15),Z3602⟩,⟨Z920,Z1757,Z2610,Z3949⟩,⟨(R u85 Z1105 85),(R u101 Z1938 101),(R u121 Z2930 121),(R (R Z4129 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1158 85),(R u101 Z1997 101),(R u57 Z2951 57)⟩,⟨(R (R Z352 u69 69) u79 79),(R u21 Z1452 21),(R u101 Z2304 101),Z3300⟩,⟨(R u74 Z710 74),Z1588,(R Z2434 u79 79),Z3689⟩,⟨(R Z962 u17 17),Z1800,(R u60 Z2661 60),Z4039⟩⟩,⟨⟨(R u1 Z90 1),Z1213,Z2052,(R u121 Z3040 121)⟩,⟨(R u65 Z450 65),Z1512,Z2345,Z3357⟩,⟨(R u15 Z785 15),Z1634,(R Z2486 u108 108),Z3816⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R Z1844 u44 44) u164 164),(R (R Z2777 u53 53) u56 56),Z4064⟩⟩,⟨⟨Z151,(R Z1256 u17 17),(R u121 Z2106 121),Z3168⟩,⟨(R u15 Z525 15),Z1537,Z2371,Z3521⟩,⟨(R Z827 u79 79),Z1727,Z2583,Z3906⟩,⟨(R u85 Z1062 85),(R u37 Z1906 37),(R (R Z2856 u117 117) u120 120),Z4112⟩⟩,⟨⟨(R u76 Z187 76),Z1353,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3227⟩,⟨(R u76 (R u74 Z602 74) 76),(R u15 Z1559 15),Z2394,Z3632⟩,⟨Z925,(R Z1763 u97 97),(R (R Z2618 u59 59) u179 179),Z3953⟩,⟨(R u85 Z1110 85),Z1958,(R u121 Z2934 121),Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u85 Z1168 85),Z2011,(R u57 Z2955 57)⟩,⟨Z401,(R u21 Z1464 21),Z2325,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u15 Z730 15),(R Z1603 u79 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3742⟩,⟨Z970,Z1811,Z2676,(R (R Z4046 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z104 1),Z1220,(R Z2061 u120 120),(R u57 Z3111 57)⟩,⟨(R u74 Z491 74),Z1516,Z2349,Z3449⟩,⟨Z792,Z1648,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3823⟩,⟨Z1021,Z1867,(R (R Z2802 u117 117) u120 120),Z4070⟩⟩,⟨⟨(R u76 Z172 76),(R u121 Z1277 121),(R (R (R Z2140 u10 10) u44 44) u170 170),(R (R Z3181 u64 64) u190 190)⟩,⟨(R u15 Z531 15),Z1541,Z2377,Z3545⟩,⟨Z897,(R Z1735 u33 33),Z2590,Z3911⟩,⟨(R u21 Z1077 21),(R u37 Z1911 37),(R u57 Z2918 57),Z4116⟩⟩,⟨⟨Z287,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2218 u108 108),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z622 15),(R u15 Z1563 15),(R u15 Z2400 15),Z3641⟩,⟨(R Z934 u81 81),Z1773,Z2641,Z3960⟩,⟨Z1129,(R u37 Z1969 37),(R u121 Z2938 121),Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1182,Z2029,(R u121 Z2979 121)⟩,⟨Z405,Z1496,Z2333,Z3321⟩,⟨(R u15 Z743 15),Z1614,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3747⟩,⟨Z982,Z1818,(R (R Z2694 u120 120) u124 124),Z4053⟩⟩,⟨⟨(R u65 Z118 65),(R Z1232 u120 120),(R u57 Z2074 57),(R Z3129 u53 53)⟩,⟨(R u76 (R u74 Z499 74) 76),Z1521,Z2358,Z3496⟩,⟨(R u76 Z815 76),Z1656,Z2547,Z3866⟩,⟨(R Z1039 u92 92),(R u37 Z1873 37),Z2824,Z4077⟩⟩,⟨⟨Z177,(R (R (R Z1309 u10 10) u28 28) u154 154),(R u74 Z2161 74),Z3200⟩,⟨(R u76 Z546 76),Z1546,Z2385,Z3560⟩,⟨Z903,Z1751,Z2594,Z3943⟩,⟨(R u21 Z1083 21),(R u101 Z1933 101),(R u57 Z2926 57),Z4123⟩⟩,⟨⟨Z300,Z1384,Z2222,Z3258⟩,⟨Z671,(R u15 Z1570 15),Z2411,Z3649⟩,⟨Z943,Z1785,Z2645,Z4024⟩,⟨(R u21 Z1140 21),(R u37 Z1974 37),(R u121 Z2942 121),(R (R Z4150 u56 56) u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
