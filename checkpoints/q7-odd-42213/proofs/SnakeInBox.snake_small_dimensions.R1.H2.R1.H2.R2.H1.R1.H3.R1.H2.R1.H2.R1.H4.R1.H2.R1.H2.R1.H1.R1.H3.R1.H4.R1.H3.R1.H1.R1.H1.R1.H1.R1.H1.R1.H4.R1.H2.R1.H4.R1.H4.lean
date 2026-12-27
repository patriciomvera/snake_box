import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15302156388) (lf 57349) (lf 57349)) (lf 55528894308389) (lf 127008023044231) (lf 130857387475110)) (node (node (lf 11342520453) (lf 125358553464916) (lf 11342520453) (lf 11342520453)) (lf 1925293) (lf 7449731143) (lf 679987)) (node (lf 10182836931262867980292) (lf 3959857203) (lf 15101272277) (lf 3244301)) (node (lf 33537051025429) (lf 103916399665309) (lf 140202833862863) (lf 3178845))) (node (node (node (lf 873787397950718084) (lf 125355600674856) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 1044953874766020804) (lf 15638257833)) (node (node (lf 95118293082253) (lf 15772418144) (lf 95118293082253) (lf 95118293082253)) (lf 11879686309) (lf 6510223437) (lf 1007675)) (node (lf 117108525670533) (lf 34638307680279) (lf 14967087323) (lf 3211553)) (node (lf 8117414157133615939732) (lf 12819292335) (lf 53332622934096) (lf 3219847))) (node (node (node (lf 11074183301) (lf 136351522422836) (lf 11074183301) (lf 11074183301)) (lf 127005875364007) (lf 1679555) (lf 892973)) (node (node (lf 1187857) (lf 139654620758136) (lf 1187857) (lf 1187857)) (lf 4058562945784431820814) (lf 5839151123) (lf 69827176546398)) (node (lf 14429905047) (lf 12416639145) (lf 6510321693) (lf 3260715)) (node (lf 999887088542466190) (lf 581699) (lf 9445746397715736690848) (lf 139647641436176))) (node (node (node (lf 13355901063) (lf 14362894422) (lf 13355901063) (lf 13355901063)) (lf 128104984289447) (lf 7315628109) (lf 1076488969238724782)) (node (lf 3422724115) (lf 401455) (lf 51682885550102) (lf 3187075)) (node (lf 972878684649324680) (lf 4094124085) (lf 1826911) (lf 3211591)) (node (lf 15100813457) (lf 117111747289221) (lf 61029942616135) (lf 139648446742556)))) (node (node (node (node (lf 548871) (lf 1925283) (lf 548871) (lf 548871)) (lf 55528894275589) (lf 13356277897) (lf 57731273498665)) (node (node (lf 1187977) (lf 136353669906516) (lf 1187977) (lf 1187977)) (lf 1532067) (lf 14027448519) (lf 2039989)) (node (lf 12147925139) (lf 3959840787) (lf 1843417) (lf 3277077)) (node (lf 51131384569877) (lf 1564735) (lf 14967070935) (lf 3293535))) (node (node (node (lf 4630585349) (lf 136350717116456) (lf 4630585349) (lf 4630585349)) (lf 30239321546759) (lf 1044953874766020744) (lf 1925227)) (node (node (lf 918828891648401540) (lf 15301697636) (lf 918828891648401540) (lf 918828891648401540)) (lf 12684992677) (lf 15101206735) (lf 8255283293)) (node (lf 47832446984211) (lf 34088551858198) (lf 1810525) (lf 3195173)) (node (lf 12819112087) (lf 1144019321196298414) (lf 141302345490653) (lf 92368640737296))) (node (node (node (lf 1105927) (lf 116560447045686) (lf 1105927) (lf 1105927)) (lf 8486322024707295297670) (lf 1794255) (lf 1957999)) (node (lf 2951695233922430500872) (lf 16040468655) (lf 50583239802948) (lf 141304358887647)) (node (lf 12282159239) (lf 16711622837) (lf 6241755165) (lf 3277107)) (node (lf 999903581216882830) (lf 1630403) (lf 1876069) (lf 98966515908636))) (node (node (node (lf 22541129293831) (lf 15302418532) (lf 22541129293831) (lf 22541129293831)) (lf 128105521225897) (lf 15906513101) (lf 7315726385)) (node (lf 10134659219) (lf 3288703017) (lf 118761685827734) (lf 3252619)) (node (lf 1270046982634954770) (lf 4094124085) (lf 69825498701911) (lf 3342663)) (node (lf 15100813457) (lf 56630687948871) (lf 56631493189671) (lf 12080930868)))) (node (node (node (node (lf 1204357) (lf 17046986878) (lf 1204357) (lf 1204357)) (lf 99517413531813) (lf 14564253833) (lf 8121032805)) (node (node (lf 15944059559941) (lf 126458199326806) (lf 15944059559941) (lf 15944059559941)) (lf 3288703013) (lf 16040714439) (lf 136354744402100)) (node (lf 117110136283283) (lf 29140480991253) (lf 6376104027) (lf 3227927)) (node (lf 103914386186381) (lf 8523341879) (lf 17114587351) (lf 3228003))) (node (node (node (lf 4630814725) (lf 13087703092) (lf 4630814725) (lf 4630814725)) (lf 56628540137479) (lf 745549) (lf 1007723)) (node (node (lf 9731956871) (lf 15435915366) (lf 9731956871) (lf 9731956871)) (lf 15906349229) (lf 14027432081) (lf 8188166204)) (node (lf 1237139) (lf 105015642742935) (lf 6241869909) (lf 3326245)) (node (lf 12819062927) (lf 4094042145) (lf 141302345490593) (lf 13087408144))) (node (node (node (lf 2617434119) (lf 126456051843126) (lf 2617434119) (lf 2617434119)) (lf 468400752277372964) (lf 1053962173398220994) (lf 8523735119)) (node (lf 114910844559501) (lf 12819226767) (lf 50583239688212) (lf 140754602934462)) (node (lf 12416376981) (lf 4094124083) (lf 121510733455517) (lf 3326271)) (node (lf 6509830173) (lf 11953868503918561476612) (lf 59930430971973) (lf 116558702215196))) (node (node (node (lf 9731907719) (lf 1925187) (lf 9731907719) (lf 9731907719)) (lf 8560118009301034123400) (lf 14832738445) (lf 60480387940400)) (node (lf 1220629) (lf 401449) (lf 14564384981) (lf 3326211)) (node (lf 12550643867) (lf 499765) (lf 12913153249393756520526) (lf 3260747)) (node (lf 417827) (lf 12027736546106338197510) (lf 468430992672604198) (lf 1597475)))) (node (node (node (node (lf 1335431) (lf 13087604776) (lf 1335431) (lf 1335431)) (lf 125906229469349) (lf 15638143173) (lf 15638257893)) (node (node (lf 9887797121270329483268) (lf 139652339056726) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3020201997) (lf 8781650092566125265038) (lf 141303956185273)) (node (lf 12147925125) (lf 29140413874196) (lf 6376087635) (lf 3244315)) (node (lf 121508719730837) (lf 11732696719070832541742) (lf 53332690051153) (lf 3309935))) (node (node (node (lf 13221568645) (lf 125356405981236) (lf 13221568645) (lf 13221568645)) (lf 127005338443943) (lf 745539) (lf 893029)) (node (node (lf 11745222791) (lf 16643981419) (lf 11745222791) (lf 11745222791)) (lf 7449485359) (lf 5839167571) (lf 2089087)) (node (lf 1499287) (lf 101167352037526) (lf 6510321749) (lf 3326247)) (node (lf 14966513807) (lf 4161142816) (lf 9445746397716005191888) (lf 125353990062096))) (node (node (node (lf 11208302727) (lf 139650191573046) (lf 11208302727) (lf 11208302727)) (lf 97318121824421) (lf 7315529805) (lf 110621361574202983892762670)) (node (lf 7674638256168252850312) (lf 1450033) (lf 52232641372183) (lf 17249059064)) (node (lf 14564139157) (lf 12685107355) (lf 121510330736797) (lf 3227973)) (node (lf 10805813393) (lf 13758931077) (lf 468429893160960036) (lf 126454307012636))) (node (node (node (lf 11342520455) (lf 17046683715) (lf 11342520455) (lf 11342520455)) (lf 876603) (lf 5436465223) (lf 1007699)) (node (lf 29139004465157) (lf 97318390276241) (lf 16711885015) (lf 3227913)) (node (lf 14698111123) (lf 33538661785629) (lf 15101321435) (lf 3211601)) (node (lf 1351717) (lf 14430036103) (lf 130857454854342) (lf 14362632278))))) (node (node (node (node (node (lf 155653) (lf 15436374118) (lf 155653) (lf 155653)) (lf 55528088969221) (lf 8486466157489704943750) (lf 1908841)) (node (node (lf 1122437) (lf 126458065109076) (lf 1122437) (lf 1122437)) (lf 1433763) (lf 5302181903) (lf 67076786634802)) (node (lf 10182981046450943836164) (lf 3557187603) (lf 1777877) (lf 3293455)) (node (lf 33537319477269) (lf 103915996946589) (lf 15101321423) (lf 3211615))) (node (node (node (lf 1089541) (lf 126455112319016) (lf 1089541) (lf 1089541)) (lf 30239724216359) (lf 972891882010476680) (lf 16712016101)) (node (node (lf 112710479126669) (lf 136354475212896) (lf 112710479126669) (lf 112710479126669)) (lf 12685025453) (lf 53331750395921) (lf 8523833435)) (node (lf 117110136348821) (lf 30239992635415) (lf 14832853147) (lf 3244321)) (node (lf 8117414157133615939724) (lf 140200551833775) (lf 53332622934048) (lf 85771570872336))) (node (node (node (lf 13221666949) (lf 139650057355316) (lf 13221666949) (lf 13221666949)) (lf 127005875298439) (lf 1794253) (lf 7315693645)) (node (lf 44533509398541) (lf 11879702695) (lf 102157552558725185994768402) (lf 69827176546366)) (node (lf 12282159251) (lf 136901614297257) (lf 6241820749) (lf 3309867)) (node (lf 999903581619568790) (lf 680003) (lf 9445746396616225063072) (lf 10469269532))) (node (node (node (lf 13356032135) (lf 15033172035) (lf 13356032135) (lf 13356032135)) (lf 101716705222821) (lf 3984911095072614285324) (lf 1144045712696787118)) (node (lf 5570207763) (lf 3288719377) (lf 122060287959238) (lf 3195139)) (node (lf 972878685320429704) (lf 4094124061) (lf 53332690034775) (lf 3227975)) (node (lf 10805813393) (lf 125908377182341) (lf 61029942616103) (lf 11274616867)))) (node (node (node (node (lf 548883) (lf 16643981347) (lf 548883) (lf 548883)) (lf 88253503491431971867082756) (lf 14564335815) (lf 8121032807)) (node (node (lf 11342585993) (lf 139652204838996) (lf 11342585993) (lf 11342585993)) (lf 1925307) (lf 14966989007) (lf 1876181)) (node (lf 14295408787) (lf 92484965266054652776169490) (lf 16711950553) (lf 3293461)) (node (lf 3394471143134332141580) (lf 4228341815) (lf 17114587355) (lf 3318163))) (node (node (node (lf 4630618117) (lf 139649252048936) (lf 4630618117) (lf 4630618117)) (lf 56628540153895) (lf 1044953874766004360) (lf 893035)) (node (node (lf 918828892453707908) (lf 15772450916) (lf 918828892453707908) (lf 918828892453707908)) (lf 11611185293) (lf 14027448465) (lf 8255283261)) (node (lf 47832446984199) (lf 30239925518358) (lf 53332555817045) (lf 3227941)) (node (lf 12819112079) (lf 4228358193) (lf 123710025212065) (lf 98965710602256))) (node (node (node (lf 1543577607) (lf 117659958689846) (lf 1543577607) (lf 1543577607)) (lf 1384489) (lf 1925327) (lf 8523735143)) (node (lf 2951695242168969052172) (lf 12819226791) (lf 50583239802900) (lf 141304358887615)) (node (lf 14429642887) (lf 16711622825) (lf 105180088500219139439820828) (lf 3309875)) (node (lf 1318945) (lf 1613893) (lf 59930162520133) (lf 100066027552796))) (node (node (node (lf 22541129293829) (lf 15435874371) (lf 22541129293829) (lf 22541129293829)) (lf 8560118009301034123428) (lf 14027432077) (lf 7315529777)) (node (lf 10403094675) (lf 3288702993) (lf 999917878962077846) (lf 3260675)) (node (lf 1270064576834273307) (lf 4094124061) (lf 69825498701903) (lf 3162443)) (node (lf 1335331) (lf 56630151012359) (lf 61029808136231) (lf 12214255651)))) (node (node (node (node (lf 1335429) (lf 98967321215016) (lf 1335429) (lf 1335429)) (lf 95119098552453) (lf 15637995657) (lf 7047258153)) (node (node (lf 24740957921293) (lf 14362173526) (lf 24740957921293) (lf 24740957921293)) (lf 4094042157) (lf 13893165199) (lf 2039929)) (node (lf 10537312389) (lf 33538661720085) (lf 6241869907) (lf 3277079)) (node (lf 121506572230797) (lf 8523341871) (lf 17114587343) (lf 3309923))) (node (node (node (lf 9463472261) (lf 116560312827956) (lf 9463472261) (lf 9463472261)) (lf 88859811084653856798556166) (lf 647235) (lf 1941739)) (node (node (lf 113809185431687) (lf 15772467302) (lf 113809185431687) (lf 113809185431687)) (lf 15906218125) (lf 123709085556881) (lf 8188035132)) (node (lf 12282159251) (lf 855785096552431766) (lf 51133398294557) (lf 3211559)) (node (lf 14966546575) (lf 34088887386144) (lf 123709890961617) (lf 116557896908816))) (node (node (node (lf 4764917767) (lf 12214689846) (lf 4764917767) (lf 4764917767)) (lf 468396903785332744) (lf 1679437) (lf 8523735087)) (node (lf 6493974569610265067656) (lf 16040583343) (lf 990910679573102740) (lf 1153061708313116862)) (node (lf 12416376969) (lf 4228341811) (lf 123709890928845) (lf 3350935)) (node (lf 6509830161) (lf 11953940561512599404548) (lf 59930162274341) (lf 117658213859356))) (node (node (node (lf 9731907719) (lf 1925315) (lf 9731907719) (lf 9731907719)) (lf 8560118009301034107016) (lf 15906480269) (lf 60480119504944)) (node (lf 29139004465171) (lf 3288670225) (lf 14564384981) (lf 3350935)) (node (lf 14698127515) (lf 4094009373) (lf 12913288357932669026382) (lf 3293515)) (node (lf 811043) (lf 14430101703) (lf 495453140528185382) (lf 1335363)))) (node (node (node (node (lf 1597575) (lf 116559507521576) (lf 1597575) (lf 1597575)) (lf 125905424130181) (lf 14564237449) (lf 128108608659625)) (node (node (lf 86321394720901) (lf 125359358771296) (lf 86321394720901) (lf 86321394720901)) (lf 7315234853) (lf 1712209) (lf 1153058409375531192)) (node (lf 14295408773) (lf 32988905898004) (lf 8255168603) (lf 3277083)) (node (lf 121508719730829) (lf 12819325111) (lf 53332690051105) (lf 3342703))) (node (node (node (lf 10000375941) (lf 126455917625396) (lf 10000375941) (lf 10000375941)) (lf 100616656707719) (lf 876635) (lf 7315693645)) (node (node (lf 13892706439) (lf 16644923512) (lf 13892706439) (lf 13892706439)) (lf 4228243495) (lf 6107603027) (lf 69827243663455)) (node (lf 1761431) (lf 104465886920854) (lf 53332555767837) (lf 3162411)) (node (lf 14966841495) (lf 4026925088) (lf 8302034753247350751392) (lf 126453501706256))) (node (node (node (lf 13355786375) (lf 14227767363) (lf 13355786375) (lf 13355786375)) (lf 101716168335525) (lf 6241755205) (lf 140203773452495)) (node (lf 7674638256168252833928) (lf 3288719401) (lf 51682885648454) (lf 17249059040)) (node (lf 828750302433935496) (lf 12819325083) (lf 1008927827197329612) (lf 3293509)) (node (lf 15100813469) (lf 15369674949) (lf 486445941139210276) (lf 10469859356))) (node (node (node (lf 9731907717) (lf 17047249022) (lf 9731907717) (lf 9731907717)) (lf 10994736881380318609442) (lf 6376005711) (lf 1007667)) (node (lf 46731190509573) (lf 97318457409704) (lf 1777879) (lf 3293449)) (node (lf 981886983818403986) (lf 4094074925) (lf 123710025162959) (lf 3244369)) (node (lf 29140078370853) (lf 15503777927) (lf 130857454854310) (lf 15033172003))))) (node (node (node (node (node (lf 548869) (lf 1925155) (lf 548869) (lf 548869)) (lf 29140078338053) (lf 14027382981) (lf 7047274597)) (node (node (lf 11342520453) (lf 14227955796) (lf 11342520453) (lf 11342520453)) (lf 1532079) (lf 7449862223) (lf 2040037)) (node (lf 10182981059645553156100) (lf 3959873587) (lf 16711885013) (lf 3178773)) (node (lf 51129505521685) (lf 103916332548268) (lf 17114603743) (lf 3244383))) (node (node (node (lf 1409359877) (lf 11275165736) (lf 1409359877) (lf 1409359877)) (lf 25841275035655) (lf 1044949476048404616) (lf 15638241449)) (node (node (lf 95118293049477) (lf 139653010145376) (lf 95118293049477) (lf 95118293049477)) (lf 11879686285) (lf 6510223377) (lf 8523833403)) (node (lf 7822230220957683957892) (lf 34638307581975) (lf 14967070875) (lf 3293473)) (node (lf 8117414157133615890572) (lf 17114325175) (lf 53332622835744) (lf 9663963152))) (node (node (node (lf 13221798021) (lf 12214362166) (lf 13221798021) (lf 13221798021)) (lf 6715398561535624495238) (lf 1925325) (lf 7315693613)) (node (lf 44532435656713) (lf 12819243183) (lf 1744981) (lf 69827176415294)) (node (lf 14429642899) (lf 16711622839) (lf 51132995575837) (lf 3326251)) (node (lf 999903581619568782) (lf 811075) (lf 6913040483) (lf 10940022812))) (node (node (node (lf 7305658333200028598407) (lf 15033983072) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318121808009) (lf 14027432133) (lf 7449976913)) (node (lf 3422740499) (lf 3288703017) (lf 999917878962077846) (lf 3219847)) (node (lf 972878685320413320) (lf 499771) (lf 69825498701915) (lf 3260743)) (node (lf 15100813469) (lf 8412670172895966150788) (lf 57731273252903) (lf 11275624488)))) (node (node (node (node (lf 9518817198302440767492) (lf 16644333688) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88255274378863047984037892) (lf 14027382921) (lf 7047274537)) (node (node (lf 1384585) (lf 123159664394326) (lf 1384585) (lf 1384585)) (lf 1053944579064430754) (lf 16040730831) (lf 1876149)) (node (lf 99516339626131) (lf 1482805) (lf 2040025) (lf 3326229)) (node (lf 3394471143134332092428) (lf 8523341883) (lf 140202699579599) (lf 3342687))) (node (node (node (lf 2483200005) (lf 100067638165556) (lf 2483200005) (lf 2483200005)) (lf 56627600613383) (lf 647245) (lf 909419)) (node (node (lf 1171471) (lf 136354743648356) (lf 1171471) (lf 1171471)) (lf 15906218149) (lf 123709085573265) (lf 8255152189)) (node (lf 1252030384766599174) (lf 34088551759894) (lf 6510321755) (lf 3260709)) (node (lf 14966841505) (lf 4228358177) (lf 141302345490649) (lf 100065222246416))) (node (node (node (lf 2617319431) (lf 123157516910646) (lf 2617319431) (lf 2617319431)) (lf 26940786663461) (lf 1794243) (lf 7449927759)) (node (lf 97316510998665) (lf 11745419407) (lf 46734747664404) (lf 140754603065566)) (node (lf 14429905047) (lf 1116994424628740264) (lf 123709890978005) (lf 3162431)) (node (lf 2214830097) (lf 55531042086981) (lf 59930162520101) (lf 10469531676))) (node (node (node (lf 1188959098322862084) (lf 15436636262) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 8560081976655523119240) (lf 14832738501) (lf 60480388137040)) (node (lf 10403111059) (lf 401453) (lf 122060220711062) (lf 3293443)) (node (lf 1270064576834265106) (lf 4094074925) (lf 69825364451415) (lf 3195211)) (node (lf 303139) (lf 56630687883271) (lf 495453140528414790) (lf 12215148598)))) (node (node (node (node (lf 1597573) (lf 100066832859176) (lf 1597573) (lf 1597573)) (lf 125905692598437) (lf 14564335813) (lf 66527500738601)) (node (node (lf 9887652997286160605188) (lf 15772336214) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 7315267629) (lf 16040845519) (lf 17249018073)) (node (lf 12147990677) (lf 32988906012708) (lf 8255152219) (lf 3293463)) (node (lf 103914386137229) (lf 69823216705591) (lf 9371954918371161194702) (lf 3342691))) (node (node (node (lf 10000343173) (lf 117659824472116) (lf 10000343173) (lf 10000343173)) (lf 88859811120685952352403462) (lf 745551) (lf 1958123)) (node (node (lf 11745239183) (lf 136354877866086) (lf 11745239183) (lf 11745239183)) (lf 3288719399) (lf 15101206673) (lf 67077457805372)) (node (lf 14429642899) (lf 104465954168998) (lf 6241869853) (lf 3227943)) (node (lf 14966841499) (lf 4161241136) (lf 141302345474257) (lf 117657408552976))) (node (node (node (lf 4765048839) (lf 15772074038) (lf 4765048839) (lf 4765048839)) (lf 468400752277372936) (lf 5436448837) (lf 69826438291535)) (node (lf 7674566190327676371080) (lf 16040452239) (lf 1761367) (lf 140203706269886)) (node (lf 14564139159) (lf 8254906427) (lf 123709890928797) (lf 3178821)) (node (lf 1297089471455658000) (lf 14295867589) (lf 486445941139456068) (lf 123155772080156))) (node (node (node (lf 11342520455) (lf 16643981379) (lf 11342520455) (lf 11342520455)) (lf 385069) (lf 8707854109071898083468) (lf 59380607877168)) (node (lf 46731190509587) (lf 401425) (lf 15101272279) (lf 3178761)) (node (lf 120407060603027) (lf 499757) (lf 123710025195735) (lf 3342667)) (node (lf 1351843) (lf 15503843527) (lf 128108608413863) (lf 1597603)))) (node (node (node (node (lf 1335443) (lf 117659019165736) (lf 1335443) (lf 1335443)) (lf 6641602578041397330052) (lf 15638143185) (lf 16712016103)) (node (node (lf 95117487743109) (lf 126458870415456) (lf 95117487743109) (lf 95117487743109)) (lf 7315365933) (lf 6510223439) (lf 1040507)) (node (lf 14295670933) (lf 846777897163456660) (lf 6376087579) (lf 3293467)) (node (lf 6936696433977169445004) (lf 140200551866551) (lf 53332689952801) (lf 3252619))) (node (node (node (lf 11074117765) (lf 12080472116) (lf 11074117765) (lf 11074117765)) (lf 127005875314855) (lf 12175328519692063703106) (lf 7315693613)) (node (node (lf 13892968591) (lf 17046683755) (lf 13892968591) (lf 13892968591)) (lf 7449468967) (lf 5704933395) (lf 69827243532351)) (node (lf 12282159239) (lf 101717107974313) (lf 6510321741) (lf 3195179)) (node (lf 14966841487) (lf 1597507) (lf 9445746397716005191840) (lf 15771762704))) (node (node (node (lf 11208351879) (lf 14228676692) (lf 11208351879) (lf 11208351879)) (lf 101716705222823) (lf 7315497029) (lf 140203773452463)) (node (lf 1204243) (lf 26941189333009) (lf 51682885648406) (lf 17249009888)) (node (lf 972865490509791368) (lf 104466222637210) (lf 1008927827197329564) (lf 3342661)) (node (lf 1319057) (lf 14295801989) (lf 1062977070777794724) (lf 15771861020))) (node (node (node (lf 92918464454789) (lf 117661971955796) (lf 92918464454789) (lf 92918464454789)) (lf 1433773) (lf 7449747535) (lf 811091)) (node (lf 46732801187861) (lf 97318457409680) (lf 16711885015) (lf 3326217)) (node (lf 1286173) (lf 4094074909) (lf 140202833862871) (lf 3342673)) (node (lf 55528357437477) (lf 127008023109831) (lf 1071984270166769830) (lf 15033720928))))) (node (node (node (node (node (lf 155655) (lf 1335403) (lf 155655) (lf 155655)) (lf 55528894341157) (lf 15637995717) (lf 66527500755045)) (node (node (lf 11342585993) (lf 15772319828) (lf 11342585993) (lf 11342585993)) (lf 1925295) (lf 6375989263) (lf 2040021)) (node (lf 10537312403) (lf 3691405331) (lf 16711950553) (lf 3227925)) (node (lf 51131384602653) (lf 103916332482716) (lf 140202699612375) (lf 3277151))) (node (node (node (lf 2483101701) (lf 15771959336) (lf 2483101701) (lf 2483101701)) (lf 56628003282983) (lf 1044953874094915720) (lf 16712016041)) (node (node (lf 112710479093893) (lf 126459138850916) (lf 112710479093893) (lf 112710479093893)) (lf 15906250925) (lf 12396644407632502292496) (lf 8255135803)) (node (lf 1237015) (lf 34088551858214) (lf 122060556427418) (lf 3178789)) (node (lf 12819112091) (lf 17114325167) (lf 53332488618016) (lf 10939924496))) (node (node (node (lf 7231862348606289805445) (lf 13087719478) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486285992611741450374) (lf 1695939) (lf 130307833036972)) (node (lf 1771031555610981269512) (lf 11879702671) (lf 51132995510293) (lf 69826371108926)) (node (lf 118209782145171) (lf 12416622761) (lf 6241820701) (lf 3227955)) (node (lf 999903581619536014) (lf 1614019) (lf 106993846205060452603936802) (lf 92369446043676))) (node (node (node (lf 1122313) (lf 15301640259) (lf 1122313) (lf 1122313)) (lf 101716705222793) (lf 14832771277) (lf 7449976881)) (node (lf 3025491222364862709779) (lf 26941055115281) (lf 122060287959190) (lf 3227907)) (node (lf 1269787) (lf 33539064504349) (lf 53332690001999) (lf 3293511)) (node (lf 123705863938193) (lf 1630279) (lf 61029808365639) (lf 12080021539)))) (node (node (node (node (lf 1106053) (lf 17046683683) (lf 1106053) (lf 1106053)) (lf 88255274414894044026257412) (lf 15638143175) (lf 66527500754985)) (node (node (lf 1155085) (lf 125358687682646) (lf 1155085) (lf 1155085)) (lf 1417261) (lf 14966972615) (lf 1745077)) (node (lf 117108525670547) (lf 33538661834773) (lf 1794139) (lf 3211543)) (node (lf 86322065875085) (lf 4228309039) (lf 14967038159) (lf 3162467))) (node (node (node (lf 4630683653) (lf 12080144436) (lf 4630683653) (lf 4630683653)) (lf 56628540203047) (lf 630851) (lf 876643)) (node (node (lf 1216014783430647814) (lf 139653278580836) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12684992653) (lf 15101206733) (lf 8188166236)) (node (lf 1252047976952643590) (lf 105015777091751) (lf 53332555816989) (lf 3309861)) (node (lf 12819062935) (lf 4228259873) (lf 141302345490641) (lf 9664225296))) (node (node (node (lf 4764803079) (lf 125356540198966) (lf 4764803079) (lf 4764803079)) (lf 22542605918217) (lf 1925339) (lf 7449927727)) (node (lf 114908697043081) (lf 16040452263) (lf 414377900465750036) (lf 140754603065534)) (node (lf 118209782145159) (lf 4228358203) (lf 123709890977949) (lf 3277119)) (node (lf 53328528777233) (lf 55531042021381) (lf 55531981545509) (lf 13087506460))) (node (node (node (lf 1188972292462395396) (lf 876611) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 8560118005452542083208) (lf 13758931085) (lf 60480388137008)) (node (lf 84672462880915) (lf 3288670225) (lf 123709622509781) (lf 3318163)) (node (lf 10537361555) (lf 4094074909) (lf 69825364418639) (lf 3244363)) (node (lf 319523) (lf 12027664488512300269574) (lf 495453140528414758) (lf 548899)))) (node (node (node (node (lf 1204359) (lf 11274838056) (lf 1204359) (lf 1204359)) (lf 99517145063557) (lf 14027366537) (lf 8121032745)) (node (node (lf 9887797112474236461060) (lf 136353804124246) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4094009381) (lf 16040714383) (lf 17249018041)) (node (lf 14295474325) (lf 32988906012692) (lf 6241869851) (lf 3326231)) (node (lf 121506572181645) (lf 69823216672815) (lf 1843297) (lf 3285391))) (node (node (node (lf 11074084997) (lf 123157382692916) (lf 11074084997) (lf 11074084997)) (lf 100617059377319) (lf 876623) (lf 1941613)) (node (node (lf 13892722831) (lf 139653412798566) (lf 13892722831) (lf 13892722831)) (lf 4228259887) (lf 1008921229322190992) (lf 7248511036)) (node (lf 1237127) (lf 104465954168982) (lf 53332555767885) (lf 3309863)) (node (lf 12819030159) (lf 4161241120) (lf 141302345474209) (lf 123154966773776))) (node (node (node (lf 10134560903) (lf 136351656640566) (lf 10134560903) (lf 10134560903)) (lf 468400752277356552) (lf 6241787981) (lf 69826438291503)) (node (lf 7674638256168252850316) (lf 8781505959783715618958) (lf 52232641470487) (lf 141304358969569)) (node (lf 12416360585) (lf 12819341499) (lf 123709890863261) (lf 3195205)) (node (lf 1319069) (lf 15369609413) (lf 486445941139456036) (lf 125354795368476))) (node (node (node (lf 1122439) (lf 16644595832) (lf 1122439) (lf 1122439)) (lf 483373) (lf 1695823) (lf 1007715)) (node (lf 46732801122323) (lf 97318524493969) (lf 15101272279) (lf 3211529)) (node (lf 12550627475) (lf 499741) (lf 140202833862875) (lf 3178833)) (node (lf 1368227) (lf 15503909063) (lf 131407143297191) (lf 14228414548)))) (node (node (node (node (lf 1597587) (lf 123156577386536) (lf 1597587) (lf 1597587)) (lf 8412526040113556504708) (lf 15638077577) (lf 136904835915945)) (node (node (lf 112709673787525) (lf 15033262176) (lf 112709673787525) (lf 112709673787525)) (lf 3984766962290204639244) (lf 53331750412305) (lf 1007707)) (node (lf 99516339626117) (lf 1499191) (lf 4501428942933745877018) (lf 3178785)) (node (lf 8117288054694580748428) (lf 17114325179) (lf 53332555735073) (lf 3187075))) (node (node (node (lf 13221601413) (lf 15772057652) (lf 13221601413) (lf 13221601413)) (lf 127004935774343) (lf 1695949) (lf 893005)) (node (node (lf 927837190414786694) (lf 17047576702) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449600047) (lf 6107619411) (lf 69826438225983)) (node (lf 14429642887) (lf 12416639157) (lf 53332555702301) (lf 3244331)) (node (lf 855771900466610318) (lf 565315) (lf 9445746397716005126304) (lf 136349106503696))) (node (node (node (lf 11208417415) (lf 14362001475) (lf 11208417415) (lf 11208417415)) (lf 97318121824393) (lf 5167947789) (lf 140203773255855)) (node (lf 1543675923) (lf 3288719377) (lf 47834259308566) (lf 3162371)) (node (lf 972878685320429716) (lf 1548349) (lf 1008927826794610844) (lf 3162439)) (node (lf 1843361) (lf 15369543813) (lf 1892455) (lf 136349911810076))) (node (node (node (lf 9731907717) (lf 123159530176596) (lf 9731907717) (lf 9731907717)) (lf 1417379) (lf 6375989319) (lf 811059)) (node (lf 46732801122309) (lf 3691421747) (lf 15101272277) (lf 3178765)) (node (lf 51129505521691) (lf 4094009373) (lf 15101321431) (lf 3277139)) (node (lf 29139809902597) (lf 118211393151111) (lf 127558852591782) (lf 15301640227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x230e1f4856709b5 0xc72462c60b10a1 0x1b12463c11f042e 0x12e426e48c98d3a) (w 0x1abc33c84c89197 0x233e33c86c4919b 0x160c0e380610931 0x82468c2c50592)) (q (w 0x2a2469c0770106 0x1634271446f88de 0x235e111832691ab 0x1cfc106827b072e) (w 0x1b9c37086e90e4e 0x2fa46cc00d0dbe 0x148422848db85aa 0x11c60ce81a108e2))) (q (q (w 0xca246ec64b0d85 0x238636288df8cf6 0x238e2c1857908a1 0xca2472c68109b9) (w 0x12e426548e785fe 0x23ae09d84e691d3 0x23b60b7810d0339 0x23be09881370041)) (q (w 0x23c62bd83f309c9 0x23ce165832f0491 0x17b247ac1df02c5 0x140c44448f78b8a) (w 0x142445148f98a1a 0x140c41948fb8a1a 0x23fe3d0876c91fb 0x20a2480c4b909b5)))) (q (q (q (w 0x572481c3470692 0xe9c146490583be 0x1424281887e920f 0x210c2c884e69213) (w 0x13ec446490b906a 0xe94199490d8a12 0x2446313869a921f 0x17fa489c3a5066d)) (q (w 0xfdc2ff4915847a 0x24661fb84e8922f 0x1b0248dc57f09cd 0x1424452491d8cf2) (w 0x204c1a58840923f 0xfe427549219206 0x1b12491c59109d7 0x1c3c09649258722))) (q (q (w 0x249e0eb81be8e1f 0x24a63e4811d0fa1 0x134a495c50d1081 0x75c0e0492d87aa) (w 0x24c628487d4925f 0x204a499c2ff0631 0x222249ac81b023a 0x1c5249bc841023a)) (q (w 0x1e2c3b946ef8dde 0x1c5613d843d0e86 0x8249cc23b0671 0xe2419b493b87f2) (w 0x9ec3798744927b 0x24fe33f85d88e8b 0x23aa4a0c3890771 0x75c0ae49438b22))))) (q (q (q (q (w 0x251e3ce8710928b 0x24a408a81171065 0x204c1a0882c9253 0xd1c19f88149293) (w 0xd043e549499292 0x1194214494b8f8e 0x1e743c2494d884e 0x1bcc38b47118e22)) (q (w 0x203443b80208e2f 0x20941a0885290ef 0xd041a58856929f 0x13ec286889692a3) (w 0x25561fc84e892a7 0x24ea1cec39d0519 0x7dc137493b8792 0x12e4266495783ea))) (q (q (w 0x256e2ba84ea92b3 0x1b124aec57f09c9 0x1a04266495f8d46 0x1d0e3a1827a92c3) (w 0x9c24b1c5230b79 0xce24b2c621047e 0x5d42934967847a 0x25a646784dc82eb)) (q (w 0x25ae09f81350041 0x4ec3fc886111dd 0x21743fb88ee92db 0x7dc19c87ec91df) (w 0x4f4099802092df 0x25ce43d885912e3 0x1ada4bac2010635 0x150435949778c72)))) (q (q (q (w 0x25ee2ac892c92f3 0xeea4bec08902b9 0xdc418a497f85e2 0x8044c1c2ff1303) (w 0xd1440e884b130b 0x223c34488350696 0x1a7435949878d0a 0x262e1a488329313)) (q (w 0x26361a283491059 0x824c7c391064d 0xc524c8c113020e 0x44c0b249938402) (w 0x4cc4b888d3132b 0x57c08388d292e3 0x34a4b8c97102c6 0x14942ca418f831e))) (q (q (w 0x71c0df848f0b2b 0x26663cf873a932f 0x266e081827b0e0a 0x26413d89990dfd) (w 0x266634083168133 0x15a44c7867b1249 0x1cfc3ce86e6933b 0xab4139499f801a)) (q (w 0x94a4d0c647054e 0x1b9438749a38062 0xc52372c00d0dc6 0x1e743b749a585fe) (w 0x26a633b85d6934f 0xee24d5c56909b5 0x19fc19349ad8722 0x26c617f8326935f)))))) (q (q (q (q (q (w 0xea24d9c2010bb1 0x26d60e381c106b6 0x1752378c6f30de1 0x25da379c4c90cfa) (w 0x26e629c89b786e2 0x184c4ddc20104a1 0x26fe34e86ae937b 0x132a4e0c3911361)) (q (w 0x1b324e1c53b01fa 0x18e442749c58b22 0x27261d286ce938f 0xee24e5c68710f9) (w 0xdc41dd49cd85e2 0x27461788254939f 0xdc44e9c6410d61 0x275e33386b093ab))) (q (q (w 0x273a4ecc58909cd 0x12942d249db85e2 0x277e31c86ae93bb 0x20e24f0c69d0a72) (w 0xdc435949e38d0a 0x1b9c00649e58d3a 0x1a1445746e78dd2 0x279e25c89aa8dd3)) (q (w 0x9ea4f4c45d0d5d 0x19ec18b499f933e 0x1cfe39f827a93d7 0x27b626586790d5d) (w 0x17524f7c67b0d5d 0x1dbc21e49f18cee 0xe0c1c0828c8edf 0x27ce33c86b28703)))) (q (q (q (w 0x5cc29349f58992 0x13424fcc58b13ef 0xbc44de49fb8a76 0xd760b8835c937b) (w 0x263c4fec67b0d89 0x1b8436f800c93ff 0x1b8629d85a28dbf 0x1584500c3a50da9)) (q (w 0x28162b085a29407 0x14e42d14a078daa 0x282e2c586d49413 0x223a506c5970db5) (w 0x28464bb8a0f8d0a 0xcaa509c17308a1 0x1a041954a1585fe 0xdc43584a1789be))) (q (q (w 0x286e34b83369433 0x68250ec56109cd 0x28406b4a1f82de 0x288e33d86b29443) (w 0xf8c2694a25862e 0x20742b4882a944f 0x28ae0b780ee9453 0xe7c36a4a2d821e)) (q (w 0x28c603d80d4945f 0x270a519c1730341 0xd2c34d4a358972 0xc5a51bc2450a1a) (w 0x267251cc37d01fa 0xd144b8499d8442 0x10f447f878292e3 0x28c604d8a3091ff))))) (q (q (q (q (w 0x284629c83711421 0x821acc3590709 0x7040ad816f0102 0x9141a584df024e) (w 0x26441f382cb074a 0x2fc0fb83c900c6 0x28ee03186d50596 0x59251ec2cd017d)) (q (w 0x14341a58a3f811a 0x25c628689709483 0x11c40ae816f11a5 0xa1426f8385024e) (w 0x29044b8824504fa 0x26441fa850d1476 0xf9c0fb87bd0f46 0xc342fb80630792))) (q (q (w 0x11c60e981d10396 0x3642588a0b08a1 0xa1c16182cd0596 0x290412248d38112) (w 0xf240fb899112e2 0xd14122497180c6 0x14340fb8a4102ca 0x264407884ca9323)) (q (w 0xf241fa808911a6 0x264629c85f700c6 0x283450884b908e2 0x12e44c844718396) (w 0x26465068a1103ba 0x28ea521c2ef0775 0x158425287a303ae 0x14e44e185a30b4e)))) (q (q (q (w 0x11c44c883f50972 0x11c65068a110bee 0x14340b181b70da9 0x9140ee80890696) (w 0x7dc1668493017e 0x19e426d499180c6 0x1ecc17a83ba9423 0x4e44894a3b83ba)) (q (w 0x58c0e58a3a948b 0x2344248a17024e 0x8844de881b047a 0x1a14440837107ce) (w 0x143434b868710fa 0x13f44a1447188e2 0x11c650684711477 0x72c0e988d30f55))) (q (q (w 0xfd436a85610b46 0x14e42fb83c90596 0x1a1c41989e71086 0x11c41f383f7106a) (w 0x7444b887c891a7 0x14e450349718396 0x20cc4b889e71086 0x281e41a83e70d0e)) (q (w 0x34a506c4a50b4d 0xbe404382730556 0x264450687ab03ba 0x28bc1d2828d048a) (w 0x25c45048561140e 0x7dc4f3884311a6 0x20fc2fb806307ce 0x1a5c34388330a72))))))) (q (q (q (q (q (q (w 0x11c41fb88350bea 0x143434d44718d12 0x18c0fb8a3691a7 0x1b024b8c4710bea) (w 0x4e419b49918ca6 0x17d41a288d2940f 0x1a744924a2f88e2 0x2122523c569146f)) (q (w 0x22024cec687133a 0x1a6c4c58685137a 0x8844ce887d09fa 0x1a1c40d888b0d0e) (w 0x279c1fb89869317 0x262c1f3850d0d36 0x25c411c82cb0d9e 0x17d42fb8471145e))) (q (q (w 0x210c4de88ae930f 0x261c41586890d0a 0x25c416582390d9e 0x17dc1108471145e) (w 0x25c617f899288e3 0x21644158985115d 0xd141a586851086 0x2294285869b0d12)) (q (w 0xd141a58244930b 0x261436782cb11a6 0x1b324c2c06303ee 0x17d44c249878b0a) (w 0x284a2fac4710bee 0x238c0e381c30926 0x15fc2dd49858792 0x2676343888a9317)))) (q (q (q (w 0x2264509c4b909bd 0x57c040812712d6 0x3f43f081e502ca 0x216417f831701e2) (w 0x222c4de882b047a 0x1a143438697115e 0x7dc11083710a16 0x11c445283c907ce)) (q (w 0xf2c269496b8bea 0x25ac3448842945f 0x226c4de883692d7 0x25ac36b86850d12) (w 0x292611084710bea 0xc5a525c1d71481 0x49c0b08a4d81e2 0xbfc110808d0656))) (q (q (w 0x292440f823d109a 0x20dc1b886950d2e 0x17d44b586d70d12 0xd1450345f588e2) (w 0x29262a386b292d7 0x19fc2eb4a4f86fa 0x19f42f64a518632 0x29562a388e894a7)) (q (w 0x1b0252bc0bd0389 0x151c2654a598c96 0x297605081a494b7 0x138a52fc65d0519) (w 0x51c2744a618aea 0x29962e285ee94c7 0x29223abc7a10ead 0x18c19c4a678d3a))))) (q (q (q (q (w 0x7e418e4a6980c2 0x29b6248866294d7 0x29be32a86570e29 0x16e2538c67d0be1) (w 0xb2c1234a738a52 0x29de02c816294eb 0xce419b8a6914e9 0x2992534c14109d2)) (q (w 0x19dc2f64a758c96 0x29ee25785c294f3 0x238e418883f11c5 0x29a44b7c14112dd) (w 0x29f6041899494d3 0x1b3253fc6390d61 0xd40af4a818c92 0x14a4269403582c6))) (q (q (w 0x2a1608a831c9507 0xcd2543c0b505ad 0x29c426f42418482 0x13be27784e694e3) (w 0xb2c198805f0489 0x2a2627b81628663 0x3c408a8a5b0fbd 0x2a3602d85fe9517)) (q (w 0xce2378c6f10019 0xe8c1ce4a8f80b2 0x2a461428386873b 0xcd2549c5470d6d) (w 0xb2c19c4a95859e 0xfec2144a97866e 0x2a6e2be84e69533 0x2a7611083890665)))) (q (q (q (w 0x29aa54fc64b0cdd 0x192436a4a6b86be 0xccc16681c69543 0x17142f842cd8742) (w 0x2a9615082fa9547 0x1eca553c0b70931 0xc7c4b742f385e6 0x2aa62b085bc92df)) (q (w 0x57a555c0fd14b5 0x1a743614aad8272 0x2ac61bb87ca955f 0x1b42559c3770fb1) (w 0x19ec1948ab58712 0x10f44d38758956f 0x18e431f89a787a6 0xa341cf86d09573))) (q (q (w 0x236e24b88da9577 0x28f2237c03f08dd 0x7dc198405d80ba 0x100e1e484028663) (w 0xf92330c6350cc1 0x13d447843e5878e 0x9160fb824491e3 0x91a124c1f70491)) (q (w 0x18d4331424783ee 0x191e31986468cc7 0x87a10ec1f50439 0x7dc479421f83ea) (w 0x28f619f8a4491e7 0x8d2536c63514d9 0x7bc119423583de 0xc2e0f8830a8467)))))) (q (q (q (q (q (w 0xf4a261c3c30985 0xf041f743d3877e 0xfc61e083f087df 0xf42105c1ed0415) (w 0x18b432c43d1877e 0x171e31785c68cb3 0x83a106c1ed0419 0x52c491420f83da)) (q (w 0x259603c89649247 0x28c24b9c81112e5 0x18cc4d04a3183c6 0x26160ed89849343) (w 0x2ae253ac60514e9 0x18b45374ab98c56 0x234616388d094df 0x2362534c31f14d1))) (q (q (w 0x1bb400648d983da 0x1b8e371800c8ddb 0x9ea006c6eb0019 0x1cf413d46eb8e76) (w 0x9ee3a0827a8e77 0xc2a39ec7470615 0x1d2c18547418e92 0x1d1e3b5843c8617)) (q (w 0x10f23a4c76d0879 0x1dcc21e474b8ee2 0x10f63ba843c8ed7 0x171a261c77f0985) (w 0x1e542e3476d8f22 0x1dce3c985c68ee3 0x1d322e3c78f0b8d 0x1e7c3af474d8f3e)))) (q (q (q (w 0x1bae3cf86ea8ebf 0x171a3a3c79f0e8d 0x1e8439445c78f3e 0x1b8e3d086e28e53) (w 0x1d2239dc7a10e75 0x1e7437c47498f42 0x1c1e3ce87068df3 0x1cd2395c79d0e55)) (q (w 0x1e743ac47358f3a 0x1d8e3ce87628eb3 0x1db239ec79d0e79 0x1e5c396476d8f3a) (w 0x1d963cb87648e5b 0x9ea006c7970019 0x1e5c3a5427b8f2e 0x1bee3c586fa8e97))) (q (q (w 0x1c2a381c78b0e05 0x1e2c38e470b8f16 0x1c963c587248e3b 0x1d9a3adc78b0eb5) (w 0x1e2c3c447678f16 0x1bb63c586ec8eeb 0x1d423b5c78b0ed5 0x1d4c39847518ea6)) (q (w 0x1ce63a987388e63 0x1c3237ec7530df9 0x21cc010470d8ea6 0x111e22380208ea7) (w 0x821e3c3c70041 0xef4010477f8fe2 0xf261e48020877b 0x82220c4410041))))) (q (q (q (q (w 0x2064010444d889a 0x1e2e43480208f13 0x823c7c85d0041 0x2184010479190f6) (w 0x1e5642380208f27 0x823cbc86d0041 0x20c4010479d90ca 0x1e863d880208f3f)) (q (w 0x1142010c7cf0041 0x1fd4228401f803e 0x5600a84508f63 0x1ec200dc01b08a1) (w 0x20243a944519012 0x1dfe0f5877e8ea7 0x1dc21dec7f30779 0x7cc3b9477183e6))) (q (q (w 0x171e0f985c68ee7 0x1e223b6c1f30ed9 0x20043c547898fca 0x1e3e3fb878e8f17) (w 0x1e4a3c8c8110f21 0x1fb43ca47938ff2 0x1e5e40187968f2b 0x1e7a3cec7fd0f39)) (q (w 0x1e9c3d0479f8fd2 0x863e280208f43 0x29423d3c3bf1571 0x24fc18a47b18402) (w 0xc044cf47c58402 0xc5c0ff87cf8606 0x7c43b47ed8636 0x1fc645d80150036)))) (q (q (q (w 0x1fd609e8133078d 0x6a408c36f0775 0x87a40cc5770b02 0x2594418c26f0542) (w 0xc5a423c23f0c42 0x3f4266485d85fe 0x42c08d878890c3 0x21a6325883a90cb)) (q (w 0x109a436c2f50771 0x4cc09e87f50792 0x21ee308883890e7 0x213a49fc611115d) (w 0x184444049658c22 0xdc41bb87c894a3 0x246048818c9573 0x2af609e81330f11))) (q (q (w 0x2afe09e81330f3d 0x264a560c23d0bf5 0x2492561ca7f0cf6 0x1d541e84ac58d4a) (w 0x175c33b86ae958f 0x2b2e25085a69593 0x19f418e81f90bb1 0x2b3626884c901e2)) (q (w 0x267a4b0c961062d 0x17ba567c227045a 0x2b462e2864b0456 0x10f24afc56512bd) (w 0x19b2569c49d0942 0x8ac5324ad58c76 0x18ac316866e95af 0x7bc0f6825095b3)))))))) (q (q (q (q (q (q (q (w 0x2b760a280ee95b7 0x180256fc10d02de 0xc1c1944ae187ee 0x2b9607884cc95c7) (w 0x2b9e30b86131159 0x168a574c52b0991 0x942575c52b0aca 0x1a0a576c5cf046a)) (q (w 0x164436a4aef8b96 0x2bce05881c695e3 0x17c2565c5371595 0x2bde2e28af58456) (w 0x1fc246ac3f311a9 0x17b257cc58f0b12 0x2bf62e28afb8c96 0xcaa57fc67b064d))) (q (q (w 0x175c3ff4b018452 0x19b20f9c1ed03e6 0x192c3364b03890a 0x2c1e0a584ea960b) (w 0x219c584c6390ba9 0x169a585c3bf078a 0x18c43584b0d8a72 0x1a7453f4b0f8c56)) (q (w 0x2b22589c8811623 0x1aba58ac6390a72 0xd3c4644b178c62 0x2c6e18286829633) (w 0x1aca58ec58f09c9 0x2c861b58b1f8d42 0x2c8e15b82b90d85 0x2c961e183bf0991)))) (q (q (q (w 0xadc15a8aff1645 0x2c9e01785da95ff 0x138a594c7470eed 0x1bc43ae4b2b87ee) (w 0x2cb61df802f07a2 0x2a1a597c4f109cd 0xe943684a878742 0x2cce31785d69663)) (q (w 0xcb259ac67f0be1 0xc9a59bc2b7056a 0x18ac58b4b39856e 0x2cee2e28682962f) (w 0x1bca59ec2930d6d 0x2d063218b3f879a 0x1aba58fc365163d 0x190c22a8b4393e2))) (q (q (w 0x2d1e02985f0968b 0xae615c82b514c9 0x2d1a5a4c5c50bad 0x11541e84b4780a2) (w 0x2d362e285d49697 0x176a593c203164d 0x1b025a7c45b08c2 0x1b125a8c6310c5a)) (q (w 0x17e25a9c38d0d4a 0x17145a34b5587ee 0x2cce3158b3296af 0x2d6632282930d61) (w 0x1aa42e6c5cd0d05 0x27c64f886b096b7 0x2d6632289a916b1 0x1e2a5aec02d04a5))))) (q (q (q (q (w 0x2d7e00a801f0036 0x2cf25b0c45d0879 0x1b743684b3d852a 0x2d96278891896c7) (w 0x13925b3c14d0675 0x31a5b4c3e70ac2 0x174c35b40af815e 0x18ac31785d4818f)) (q (w 0x2db635286c296d7 0xf225b7c14b0f15 0x11644664b71803e 0xdd44cf4b7388aa) (w 0x2dde1c486ce96eb 0x2de616d82e50e85 0x1e4a5bdc3930771 0x225400f80150036))) (q (q (w 0x1d3e3a7839896fb 0x2dfe1fc814f09d1 0x13225c0cb530e29 0x12042f84b838976) (w 0x8ac2e2860915ae 0x2e1e2788b2a970b 0x10a25c4c3e709c9 0x15943b54b8b87ee)) (q (w 0x15943b74b8d8ad6 0x12ec5744b8f8ad6 0x2e462c8888a95d3 0x21e25c9c6490d8d) (w 0x19643374b958b22 0x2e6631c8674972f 0x168a251c4a30b4d 0x1b3445f4b9b8a82)))) (q (q (q (w 0x18e43794b9d8c6a 0xfe45b84b9f8a72 0xf642154b7187e6 0x1aba5d1c4b11743) (w 0xdd41dd4ba58d3e 0x2ea61fb84e4974f 0x2eae4a683e5084d 0x912470c39111c1)) (q (w 0x9162ff85f9059e 0x10825d1c07f1745 0x10825d6c4290072 0x8ac1284baf87ca) (w 0x1b3416986609763 0x12c42114bb38da2 0x139203fc07f07b2 0x1b021ecc3f9029e))) (q (q (w 0xe841204bb58d3a 0x2ede05880d28483 0x9b25dccb2510b5 0x1541f74bbb83f2) (w 0x190c1e688cc977b 0xe3c1178326919b 0x2f06118832a977f 0x2f0e23e84790bd9)) (q (w 0x2f161f582310be1 0x1e2a5e3c58709c5 0x19242f74145828a 0x2f2635986770daa) (w 0x1ae42fc85f50bf5 0x157c221855c9797 0x157e0e886e08abb 0x17025e6c1270665)))))) (q (q (q (q (q (w 0x2f462c18bcf8952 0x70c0e082d1017d 0x2f563258bb497a7 0x19ba247c48f0805) (w 0x4640b24bd78c72 0x4dc3c44bd98106 0x18e44f84bdb8262 0x13dc09d891a97bb)) (q (w 0x2f7e31b85dc9237 0x2f72546c0591519 0x5042734bdd86e2 0x2f8e308882097c3) (w 0x19d25f2c14109d1 0x4dc0b14be7894a 0x2fae03881dd17d3 0x1e225f6c64b0d8d))) (q (q (w 0x2c1a5f7cbd90262 0x15c0b24bf18ac2 0x4ec0af4bf382be 0x1b7c3aa83d297eb) (w 0x41c089878897ef 0x17e423885fa97f3 0x2a561698a9497f7 0x293a5fec6510d81)) (q (w 0x18142eb4bff8d3a 0x158c2d14c018b8a 0x2cf41dd4c038a5a 0x14642654c0586ea) (w 0x7c41934c078a22 0x18445854c0983de 0xdc45614c0b90ce 0x303e34e8682981b)))) (q (q (q (w 0x1f32608c689105d 0xddc5334c1382e6 0x305e27c88ea982b 0x2c924cac0811329) (w 0x133442d4c198a72 0x307607583bc9837 0x1a1c60fcc1910b5 0x308e0ef85bc9843)) (q (w 0x148c2928c2110c6 0x275e4eb86c2984b 0xf0c613c2ff0d05 0x2f62614c69d078a) (w 0x30a4417834903be 0x218a615c6d710f2 0x30946158c2d9832 0x3096422868710b6))) (q (q (w 0x143461281790779 0x30ae2b4855e984b 0x71a617c5471649 0x3072618c6d305aa) (w 0x30bc3e64c1d8236 0x30d630888669867 0x30de09083dd09a5 0xbfc18b836f0f99)) (q (w 0xefc30885d49873 0x7842dd4c3b878a 0x30fe25a85ba987b 0x304a620c6391875) (w 0x302c345885b1472 0x309443a884505fe 0x216c6178c12984b 0x304e612882f0d1e))))) (q (q (q (q (w 0x30141dd80c30131 0x7441bb85a70316 0x1443787ef0a82 0x2243d74099885e) (w 0x169c28184a502ba 0x1ec281815c8187 0x30c0e987af085f 0x140c51340c383ae)) (q (w 0xef406185291816 0x49c04c87cd02de 0x59c1e183c109be 0x26660e838b071e) (w 0xf0c1e0812709bd 0x196c1fa85f88187 0x306404c885a82cf 0xe9c05e81c68133))) (q (q (w 0x294053828d002a 0x5bc1af83bd034a 0x1f341db817103ae 0x166c43c8561024e) (w 0x240426f85290a76 0x25640788bb91356 0x21c43f983c110b6 0x289e04c83bf0786)) (q (w 0xc72612c6150bb1 0x26aa10cc3470432 0x266a621c3c30782 0x7442cd8b3d056a) (w 0xedc1da83170d42 0xbfc1b889b10d06 0x1443787ef0786 0xef2002c3c50016)))) (q (q (q (w 0x1f343d7816f085e 0x30740e581d103a6 0x205c1a388c6885f 0x1f340b783bd05e2) (w 0xee41db835f06ee 0x49c002882f085e 0x289c26284df09b6 0x304c1e183c10132)) (q (w 0x251c39f4005908a 0x1fbc4738361025e 0x266005800910de 0x3064417868f10b5) (w 0xee41498aff0132 0x13cc4a14099876e 0x21e460c885b085f 0x57204cc85f0132))) (q (q (w 0xef4089807b09f6 0x74c3e687af02de 0x266e09d81cb03a2 0x21e4513c4fb1285) (w 0x218c4cd80990722 0x2114431800510be 0x16ec2578014800b 0x13dc09d857f11e2)) (q (w 0x15ec25485ba8133 0x21c404c83bc9337 0x7c257898a8133 0x13dc438899b0132) (w 0xf0426f409983be 0x256442d499b8786 0x20c0ae80f10236 0x57257fc3bf0a12))))))) (q (q (q (q (q (q (w 0x2bfa59ec4d30072 0x217c0ef899b024e 0x2bfe60980050132 0xd3260ecc2f10b5) (w 0x1a3c0ae815f011a 0x5bc3e68c1d0a02 0x49c57f83bd01d6 0x26442f86931336)) (q (w 0x16609800503be 0xef204cc5810da5 0x2c9257fc01f002a 0x1a2c4334c138a52) (w 0x304c42d8c1d9882 0x8046124005800a 0x582609c3c5077e 0x5bc3e64c25811a))) (q (q (w 0x3116551886a9883 0x2eba623c5850da5 0x1a2c42d4baf975a 0x312e27a8a9a9893) (w 0x572626c61d10d5 0x313e08981a50066 0x13a2628c08302b9 0x7744be4c5387e6)) (q (w 0x774043815a98ab 0x3166343887498af 0xdc41db4c5b800a 0x30b6616885a98bb) (w 0x253262fc2ef0771 0x30b2630c3f70c3a 0x30a46084c2d98b6 0x161451b887898b7)))) (q (q (q (w 0x14a46114c638ac2 0x1a24433882f136e 0x30b428586d70d0a 0x21e2611c00510ea) (w 0x21d46118c5b98b6 0x29fa002c845000a 0x318c0024c2386e2 0x1b0a002cc2d108a)) (q (w 0x14a42dd4c2d8722 0x2a042f64c658936 0x1392540c3c50782 0x28dc5ca4c6787fe) (w 0x1aac2ea4b958ac2 0x17c27c84e898d3 0x17c2744c6b8bfe 0x31be610886298db))) (q (q (w 0x1a1c3428a8d1755 0x31c6007861d07f6 0xca2639c1db0b79 0x316a63ac2ff0722) (w 0xddc1dd4c5b8dae 0x75c3d787cd05ea 0x49c0ae8c550396 0xc5a63bc5031336)) (q (w 0x30e44174c7986de 0x3c461cc11d022e 0x2c43d74c7798ee 0xeec1c482f5038e) (w 0x241c0e34c7b876e 0x21c43f980b10142 0xe2405681c6920f 0x1ebc17a83b90196))))) (q (q (q (q (w 0xd7c0d2808f120e 0x1f340eb817118f6 0x16642cd853b01e2 0x216c5dc84cd0a52) (w 0x136c093856118ee 0xefc1e183c11336 0x21140028c4310f2 0x2c1a047c00500ee)) (q (w 0x1460f84f1172a 0x23e422808f10be 0x572056c8d101b1 0x15fc27540cb80ee) (w 0x216a2ccc4f7027e 0xefc07889591872 0x572468c59910be 0x1dc28488d1026e))) (q (q (w 0x14047886303be 0x266c42f4005908a 0x23462928962811f 0x108a483c4af0b75) (w 0x134a4b1c4af07ae 0x256c00d4b9587b6 0x6c57f495b91e2 0x30e60e683ba95ff)) (q (w 0x319a57fc87115fd 0x258c4ad4c43827e 0x256e03b813f07f2 0x16ea4b1c2b30c8d) (w 0x4ec0474c678b06 0x31de0ae808f824e 0x2b9263dc68d1815 0x31f642d83bf0786)))) (q (q (q (w 0x31de054803318ed 0x31fe2ba857b15fd 0x16ec2b084db10be 0xf0c1e08c77096a) (w 0x32061c883b498ef 0x1ebc2c282f510f2 0x31dc23580a30b76 0x67c0d082af06be)) (q (w 0x14a407e87cd03ca 0xefc1e18bb9099a 0x31f442d882f000a 0x11ae422850918f6) (w 0x1b4a63bc5770a4d 0x2bfa63dc48b091a 0x30742354c838af2 0xf141e18c0e88d7))) (q (q (w 0x321651c87cc983b 0x20c2114c878aae 0x1b5c61488789913 0x154c643885a9853) (w 0x321c63185b8990f 0x11ac43a82ff1852 0xdd44e945b9908a 0x30a60ed85ba93a7)) (q (w 0x16e46084c878aae 0x217a2dcc46b10ea 0x2a042b08c7f1202 0x219c1e08afd10f2) (w 0x1a1c342885b189a 0x180c2dc846b10ea 0x21e46318a809823 0x2a061e0860515fa)))))) (q (q (q (q (q (w 0x31dc626c54f1909 0x318e5e5865b15fe 0x21ac6318c0f10f1 0x216c43382ff1502) (w 0x1a243438685105e 0x21141e283c31822 0x16e42358875000a 0x2a0615886468b73)) (q (w 0x21d42dc8c5b1089 0x42c1de45b988d6 0x30462548afe981f 0x20bc42d82ff1899) (w 0x304434486870a4e 0x11ac43a8005108a 0x122c64140058b72 0x16e425785b9000a))) (q (q (w 0x1623588750a0e 0x1ada235c2f10ce5 0x1463745b986e2 0xfdc6358244908b) (w 0x46c6074c118c3a 0x3136078885c981f 0x144318c191891 0x1642288751816)) (q (w 0x2042422c1f90bb9 0x7441db4c5b83a2 0x31ae03b844698c7 0x1322637c13b02b9) (w 0xfec2fc4c838a72 0x322e6058874990b 0x109a646c1270655 0x2dc457f8a6318d6)))) (q (q (q (w 0x276400288710fe6 0x58a635c0050282 0x5042738337035a 0xe2419d4c8f800a) (w 0x9f443682471923 0xcfc1a0821d03a6 0x1ebc43185dd191e 0x12bc23483f907ee)) (q (w 0x50421584270962 0x952635cc6b000a 0xe2419d8c8f8442 0xbbc0e983b91927) (w 0x325e48d8862992b 0x2464435860f192a 0x23404488170f5e 0x21d40a08c6b00ce))) (q (q (w 0x139a635c0050d0a 0x21b263fc4af18fe 0x2e8c3d78c9583a6 0x8844ec8aff1922) (w 0xd0440b860f0be2 0xfdc43583c50782 0x109c2448c7f10c6 0x140a080830856)) (q (w 0x1f344fd885a95ff 0x58407881130236 0x10ac63f886315fe 0x5041df8c6b0106) (w 0x2bfe002868510ea 0x31025d1c11d1835 0xefc1e184cd01fa 0xef4345885b01de))))) (q (q (q (q (w 0x55c0a9808300ee 0x306e002833f105e 0x49c0ae81d70f99 0x133426f80f101fa) (w 0x31241df83c30782 0x1419f882f1836 0x21e260dcaff10be 0x137c4d581271226)) (q (w 0x306c00283c30782 0x21e2620caff10be 0x31ae0028569147a 0x23d2620cc4110c5) (w 0x2bfc42f8c1b0186 0x13346244aff9882 0xefc0ef815f01e2 0x306e60d83c31882))) (q (q (w 0xefc1e180f11745 0x4cc04183bc9747 0x1457f8c1b00ae 0x306e11e826e95ff) (w 0x4f4620c07702c5 0x31fe0f2815e9893 0x49c0a084df10bd 0x326e1e183c11933)) (q (w 0x306443181e51865 0x30cc572815e9867 0x216c04783bf0786 0x306464b4ae58d16) (w 0xed2619c68b10b6 0xe241da4c9d85e2 0x32860e983ba993f 0x16ec12b88630626)))) (q (q (q (w 0x22420f82f10f5e 0x15840eb815d00ce 0x133426d852901e2 0x216c43087cd1772) (w 0xf04619885f0d16 0x2bfc30183bf0786 0xcfc4178341102e 0x1464d800515ca)) (q (w 0x15cc388812c883f 0x10e400580090866 0x137c26d8005063e 0x1ae41e183c10017) (w 0x107c43184f710be 0x107c2818c1e8867 0x13ec20f44338866 0x1c461a089668873))) (q (q (w 0x217c4f3850910c5 0xf04345885b0872 0x107e2198879083e 0x3112219c3a50669) (w 0x243c40b8221047a 0x31ac093882f1826 0x26ac26d84df10f2 0xf0461088750c22)) (q (w 0x107c43380050786 0x1ebe60988168873 0xd141a0882f10ea 0x1421c8861867e) (w 0x1221cc41f10ce 0x234534486190c2 0x2dfc48c8c0f02c2 0x219c43080050282))))))))) (q (q (q (q (q (q (q (q (w 0x10e442f84f3083e 0x1ebe04687ae8873 0xcda21cc439183d 0x180c58548618282) (w 0x23447a4ae5883e 0x2ee61b88b1095ff 0x2b9434d86d710f2 0xd142858689105e)) (q (w 0x218c20f8867000a 0x2342154ae58872 0x21d420f8c34981f 0x1ebc43a4c1f95ca) (w 0x1ebe20f886715ca 0x23d2619c439192d 0x1ebc60988170682 0x21d421c8863000a))) (q (q (w 0x30c20f886715ca 0x218c2848c3310be 0x326c54b40c38872 0x216c61787cd0702) (w 0x17640fc868f063a 0xefc43887f31746 0xcfc20f8867078a 0x307c00280c3105e)) (q (w 0x107e0ef815e8187 0x10e601c804302c1 0x31623d7c3db0185 0xed23d7c7af1816) (w 0x2e8e1c48ae585b2 0x29b2609c6851615 0x24542fd8335058a 0x1b5c046823d04e2)))) (q (q (q (w 0x30843098863102e 0x180c34288670d36 0x181443580051826 0x1434609868510ce) (w 0x57c20d815a90cf 0x32640eb841b8186 0x14ec3e684cd01e2 0xefc1e183c1164a)) (q (w 0x21ae3d7885b000a 0x31f2609c08d02c5 0x77c20d4c1f8f5e 0x143f987f5183e) (w 0x106e43588630186 0x30e20d83df0185 0x30e06188671915 0x106e1e283c115f5))) (q (q (w 0x21e4625800b10bd 0x218c04783c30782 0x94439a82348017 0x106c18889d30e7e) (w 0x307434e8393071a 0x1fbc17883b50016 0x205c18f800910de 0x216c1df84cd0682)) (q (w 0x20bc1b883c30f5e 0x306400280c3067e 0x872004c7af10b6 0x185c004400b8556) (w 0xd141a08875102e 0x9ba004c0050186 0xcaa047c621010a 0x7c3c740c391ca))))) (q (q (q (q (w 0x876443801b002a 0x1e3a155c39f06b9 0x1e3a3d7c1090232 0x267a3f7c1070226) (w 0x2efc195838b01be 0xb243314867864e 0x1184288843c8593 0xe541cb871490d7)) (q (w 0x2a9e2558aa691cb 0x2bee07b80ff0de1 0x3ba60ec53913e9 0x12bc00d41118222) (w 0xd5c1464c1f8952 0xb4378886a9843 0xc5435983170d62 0x1f3e3e78316985f))) (q (q (w 0x25e2619c1371289 0xdec359497986fa 0x2342818164986b 0x3166044815a988b) (w 0xbfc18180310dc9 0x1b9626383170636 0x832635c61b1229 0x1bb4395812b1602)) (q (w 0x1ada63ec7430e7e 0x1d0c2a18c8b8536 0x3dc57d86ed087a 0x11fc18b831501fe) (w 0x284c2f486830a36 0x325e1b888cb0972 0x125e16a84970cc1 0x322e1bd8c8b0629)))) (q (q (q (w 0x326613e82850709 0x4ac195805509bd 0x328e23c83f09937 0x25a61c8856912d1) (w 0x1f9c0f681f11301 0x1f9e1788ada83db 0x25aa56dc3e709c1 0x14a44c44ca58712)) (q (w 0x24e60a78938994f 0x7ca654c6030fcd 0x1f8c31287ff0c72 0xce20f9c6031952) (w 0x4f419c47ff829a 0xa8c6104ca98476 0x85c040831d04e6 0x9ca655c80503d6))) (q (q (w 0xd5c1c382a3011a 0x20140f5831d0702 0x4e419b8a9703e6 0xd6c0774387867a) (w 0x1dfc1c38211051a 0x7cc40281eb1956 0xce411d8337152e 0x1dfa0f5c33d0272)) (q (w 0x7ac0f9c1090232 0xcf409c83390476 0xd6e30b87e683d7 0x1f8c1c3c6891016) (w 0x53427641eb83d6 0x1f9e48e84dc8eff 0x57a402c12711e9 0x201403a81df03e6)))))) (q (q (q (q (q (w 0xd6c3f141f3824e 0x247631388d2900b 0x32ae0f881ef131d 0x1b02656c74b0985) (w 0x23a2657c69d0ad2 0x14e44944cb18a72 0xd1c2d18c570a82 0x1b443f187a50ac2)) (q (w 0xc3436e835b094a 0x49c655880f0b2e 0x30241c481f10656 0x1fac344880b03de) (w 0x15845b1435b83d6 0x165c1ad85a51967 0x30241c48cab101e 0xd6e0f587eb0d12))) (q (q (w 0x2240ad83471009 0x74c3e187a5022a 0x49c1ad81cb03a2 0x202c0f781f10656) (w 0xd6e0f587eb0d12 0x7ca3d2c34718ad 0xe1c3f183470a12 0x1fac0f881ef0656)) (q (w 0x7ae1ad87fb03d6 0x7b20f7c4f509cd 0x142c34d41eb83d6 0x7c629c84ca83db) (w 0x56a0f9c509147d 0x3c4517435b811a 0x1f0e2c285bc870f 0x170a3f1c08d02b9)))) (q (q (q (w 0x13fc2e147eb8916 0x201624d85a48ff7 0x2892405c3e7084d 0x2462407c3710a72) (w 0x13ec48c4a2f826a 0x28fe0eb87e29233 0x1db23b9c3c50ee5 0xf143b8476d878a)) (q (w 0xf161e285c68ee3 0x1eba239c47312c5 0x13ec51745c7823a 0x258e3038aa28f5f) (w 0x2d5a517c60714c9 0x13e46304aa38c0e 0x21ae315886a96af 0x2bf2568c60d15a1))) (q (q (w 0x181c5a44afd8c0a 0x23362a188cc9813 0x211a4adc4fb12b5 0x18445844847801e) (w 0x24607d80909613 0x2e9a5acc29116b1 0x182456b4ba785da 0x211e03c884695af)) (q (w 0x2d125a0c5431681 0x150c5b94b4588ae 0x109c0218baa96e7 0x183c30a88a698c3) (w 0x32d610089329957 0x14de29585370879 0x267a4d9c5c51365 0xadc1a780df168e))))) (q (q (q (q (w 0xcac1288319062a 0x7ac11582ff1362 0x9441498314933f 0xa4e11582ff133e) (w 0xbfc14980250631 0x2fda149c31f000a 0x26bc2f7499f83d6 0x2d1e4558b5e935f)) (q (w 0x2d7e3a487830ae5 0x71c0e481d702f5 0x10f429884c88393 0x7ac378899f17ef) (w 0x4a4183832a996f 0x150c4f484c89973 0x1acc0178b7493d3 0x2dd60f584cb0992))) (q (q (w 0x40265dc2bd0cb1 0x32f60f586df0e0a 0x83a65fc34706b5 0x4240af4cc18522) (w 0x26a453f4cc3826a 0x4c43ce4cc58c72 0x18d452f4cc7826e 0x1fac2de4a5f8c02)) (q (w 0x4a40958cbc8fd7 0xad415e86729993 0x2ff633c8bfc9997 0x295a666c3750d65) (w 0xabc6104a57874e 0x24bc0cf81a105a2 0x14409742af8386 0x1c52097c329064e)))) (q (q (q (w 0x17642eb845d0c7a 0xfdc53042d183d6 0x1a8c2b686c094c3 0x333e0f081c09843) (w 0xfc2668c8df0d85 0x15bc38a4cd38ed2 0x1bca66ac1eb0ada 0x7ac53746f38c0e)) (q (w 0x1fb60f587ec94df 0x1b7a567c1eb159d 0x7ac00646df83d6 0x1b8e0f586e2801b) (w 0x1b9a378c1eb0de1 0x7ac37646e783d6 0x1d0e0f587428ddb 0x1cfa3a2c1eb0e89))) (q (q (w 0x7ac375473f83d6 0x1cee0f5873a8dd7 0x2e0213dc1eb04f5 0x7ac38a4b8183d6) (w 0x2de60f58b788e2b 0x325a596c1eb1659 0x7ac4334c9783d6 0x23960f588e490cf)) (q (w 0x1f3a372c1eb0dc9 0x7ac61747cf83d6 0x2bee0f58afa985f 0x87a0f5c1eb18f9) (w 0x44c43b4c7d808a 0x1cdc1194cd7820e 0x1a2c4474cd98dda 0x2d5630c8b5499b7))))))) (q (q (q (q (q (q (w 0x1bd266ec6ed0e85 0x1bb43974cdf8dbe 0x15a42d14ce1841a 0x5400d879c99c7) (w 0x10f2672c8a1003e 0xe2c5bc4ce78de2 0x2e6a674c3b70776 0x19fc2f74ceb83a2)) (q (w 0x51c2734ced8656 0x33c6100831899df 0x1a8434f86430e29 0x9aa679c6b30d6e) (w 0x69267ac271006e 0x2a5a159c2b30562 0x1e042a54a97867e 0xb4670454b8e8e))) (q (q (w 0x19b23c0c315062e 0x338632886c108f6 0x1d3a387c6e30e1d 0x10042ff474f84f6) (w 0x13ec4be4401847e 0x33de06f8cbc92fb 0x33e62b385630edd 0x151c67dc0fd1449)) (q (w 0x33fe28184d299fb 0x1802680c3dd0236 0x18d46424d03847a 0x1dbc3b183f0990b) (w 0x45452a87dc9a0b 0x3a40b24d0781e2 0x8ac4d84d0982c6 0x343634e88dc9a17)))) (q (q (q (w 0x2152687c64b17ad 0x2ca42534d11866a 0x30842b4856f08b2 0x192c54f87e70ce6) (w 0x17ca594c8710c52 0x190438a4b899712 0x345608587529a27 0x221a68bc22b04a9)) (q (w 0x59268cc8cb0d16 0x1bc46694d1b8236 0x347611085fa99a7 0x1a0a68fc0f7110d) (w 0x44c0ad4d218982 0x349609484dc9a47 0x349e08481190ea5 0xbea53bc05f14ed))) (q (q (w 0x34a614382810c42 0x34ae09a810b02c1 0x12e4696c68f110d 0x34c60a081629a5f) (w 0xf22501c6351405 0xf22699c04301d6 0x78c0ae8113020e 0x34de14082fa9a6b)) (q (w 0x80412b4d39850e 0x34f638784de9a77 0x20fc09381150f49 0x88442a89b1065a) (w 0x1b542fd8389074a 0x18d45604d3f8c6a 0x350608a87dc9583 0x1f7408f810d0ea5))))) (q (q (q (q (w 0xed41af8377063a 0xb6431a86d50712 0x34e412c825d047e 0xf2408f817a9a87) (w 0xc740e185f901d6 0xcb41af81cb024e 0xea41c88c810772 0x97412c8d43117e)) (q (w 0x202431a8221047e 0xb64227828b050e 0x18d42fd831f1a72 0x18d468e89b081d7) (w 0xe4436a88be82f7 0x20fa68ec6350712 0x34a468e80eb02f6 0x21546948ac081d7))) (q (q (w 0x1cea075cd3901d6 0x8cc1688733052e 0x194432986770d46 0x2d4c363892500a2) (w 0xe444ff88e11902 0x177c16c88710c52 0x180c07585610496 0x5ee69c861b1156)) (q (w 0x22fa168c6351a05 0xa042fe8a5f02f6 0x215414588090c6a 0x17e20bdcd3905a2) (w 0x34e431a817b04c2 0x58408d8d1482f7 0x240409388870a06 0x22541f385610186)))) (q (q (q (w 0xfec110825d04be 0x2b0442a80eb07ee 0x17ec69c817b1a52 0x23d2075c6351a52) (w 0x234284817b8272 0x2f0c5df87149203 0x19dc3518459053a 0x2a7c3398b6d0cf6)) (q (w 0x18a4305864b11ba 0x3ac45982d910e2 0x340e16c8c810722 0x19dc2f684d91651) (w 0x182c32588dd0d8e 0x345607588b305b2 0xd04694c1390665 0x182c16c8b289a87))) (q (q (w 0x33ca594c0eb1166 0xfa428d85730b36 0x130426f84dd0d06 0x21c419582310dce) (w 0x1cec3c1873f0b8a 0xc944334cf38c52 0x81c1048cf30256 0xeec18a83170716)) (q (w 0xb644388629076a 0x3ac45982ff177e 0xc5417f8d1099e7 0x100a688c1f904c6) (w 0x1424214815d00c2 0x69423780d1010e 0x3c429487dd1142 0x25644fa8cfd183a)))))) (q (q (q (q (q (w 0x1a2c1e58887070a 0xe240e58d110bba 0x13541b883b50776 0x18cc225828b0502) (w 0x3516075830d05b2 0x16ec2e1857d0db1 0x69427b846f01a2 0x14a407887dd1142)) (q (w 0x27d44b08cfd183a 0x1a2c1e58887070a 0xe240e58d110bba 0xa2c14083b50776) (w 0xdc418682d90c66 0x27d63498d45112a 0xe44688caf1117d 0x18d46a188551a8b))) (q (q (w 0x15f436a4d478712 0x351c1da4d498c6a 0x21526a3c2d906e2 0xe241c88d4b9a86) (w 0x353e2c286d49a9b 0xb646a8c3710769 0xdc46798d4a9aa7 0x22546a983891a9a)) (q (w 0x27d64fa88ab1a8e 0x4c4679c2170ea5 0x1e9413781371a8f 0x1f743de8115010e) (w 0xd1c1dd81d103a6 0x1b542c288a105b2 0x327c4fa883f0c6a 0xcf419a4c9f85b2)))) (q (q (q (w 0x22fc5d18c8110aa 0x27d441f82d9193e 0x327e34688aa9747 0x231c0a181490ea5) (w 0x33526a5c33d0672 0xe444928aaf0cae 0x18a434e8d4b10aa 0x195e07588b310e2)) (q (w 0x258c26cc4d90659 0x14e429885729a9b 0xc8c26f8b7507d2 0x21c43148683060e) (w 0x3ac4598231045e 0x175c1e7820a8647 0xc8c35586ad0de6 0x1cfc39d872b0f06))) (q (q (w 0x17143148d4d045e 0xdd407588b30c0e 0x341c1ad432386ca 0xc8c26e8127068e) (w 0x92c16c83b90396 0x28244504323907e 0xeb436a85610b0a 0x22fc31a83230712)) (q (w 0x1f7432b8d4b10aa 0xdd41bb83651682 0x20fc3478d2f110e 0xd7c07588b30c0e) (w 0x20fc44a8c9f1746 0xe246a2432393ea 0xa742eb46578c6a 0xd1c54446ab852e))))) (q (q (q (q (w 0x1bce0e581d11142 0xd1c08a813b02b5 0x72c41f87dd1513 0x2e8c09d86f29747) (w 0xb6432b83b9107e 0x24e4679826e8de7 0xcf419c8147067a 0x27d441f86f310aa)) (q (w 0x21c3de46f38646 0xc7408a87dd039a 0x195c1da83b906be 0x99c13287ff10aa) (w 0x27d441f83230de6 0xe246a8426585b2 0x18d434486cf107e 0x31f4215426785b2))) (q (q (w 0x126c28686890d0a 0x1a540b243238502 0x20fc1b88a2501e2 0xc8c58681cb0d12) (w 0x14e41a5808704de 0x99c17e8687110e 0x99445d82870502 0x228436b898684cf)) (q (w 0x99445d863504ce 0xc8e093833884cf 0xee0d1803b0341 0x32020d1c6051a1d) (w 0x4e419c46f386e2 0x20fa4fac34b130f 0x215416c86890de6 0x22fc13288bb13ea)))) (q (q (q (w 0xc0c567426584ce 0x2cd44c742678602 0xdd438a46f38456 0x1b259ac36513eb) (w 0x4ac5384ba399be 0x99417d4a7187da 0xbea132c2870502 0xa1c1408c7d8496)) (q (w 0x354c08a883e99bf 0x18d436681bb18ae 0xa1c14082fd04d2 0x9941dc81d10fba) (w 0xb641c48cdf104e 0x343e0e88d4099e7 0x33ce31a8cf30d9d 0x1d4a697c1070ea5))) (q (q (w 0x2fae6848beb132a 0x3506083813118ad 0xbec2cb86270db9 0x99467982870502) (w 0x3516395873e99e7 0x14c43574d4b8416 0x1d245a58d4d8d3e 0x2f0c25387790eae)) (q (w 0x175433a803108aa 0xb6443886290bae 0x18e407588b30b8a 0x30430186251156) (w 0xa1c14082fd05f6 0x311a3abccf304ca 0x34e23bcc6350712 0x22ea5a5c2650c4e)))))))) (q (q (q (q (q (q (q (w 0x22fc5e1cb4b1a06 0x3c44be4c478eae 0x9a43ff4cf3862e 0x311c42a82651a72) (w 0x311e07b870e8fff 0x345459483891799 0xbf417d80c104d2 0x22ec13282870502)) (q (w 0x22543ab88bf1696 0x2f0c42a42658ffe 0x9963ab88bf04ca 0xe4437984d913fd) (w 0x97c12344d98456 0x18c636425f80b2 0x1d5e3a2879a8de7 0x140c21383cb1611))) (q (q (w 0x258c1f3828704be 0x1714132822104c2 0x22cc69c868b1156 0x9642ee47ff81d6) (w 0x29cc2644b2984c2 0x29641e585610db2 0x19dc33e849b1652 0x29942f786731156)) (q (w 0xa1c14082fb0c96 0x99411082d90c66 0x221c07588b30d26 0x22cc30586b90ffe) (w 0x1b5233ec50901d6 0xe243bc81650b5a 0xeec1da80f10396 0x18d425c8371099a)))) (q (q (q (w 0x22fc143825f05b2 0x1ffc44380eb0cfa 0x209c59483cb04ba 0x16b6319826519be) (w 0x22541da83891a91 0x327c41f85ad06e2 0x22ac33e88bf05b2 0x12d413084288b5b)) (q (w 0x97c14082fd05f6 0x22cc4b183e7050e 0x1424132822101d6 0x269a2d6c8a10b5a) (w 0x1a7c4cf85f107d6 0xbc07b845d0cee 0x289460e86b30d6e 0x884438862906e2))) (q (q (w 0x172407588b304ca 0x16b43ff88870a72 0x307233ec68d107e 0x2ca441f83cb06e2) (w 0x19f43078827193e 0x22cc13286330b92 0x16b43ff888701d6 0x181c16c86748c67)) (q (w 0x3ac45986331156 0x193c38a467d8936 0x29ce43886290ef3 0x18cc18686930d21) (w 0x17c3a94b298ffe 0x350408a8047197e 0x7443de87dd01a2 0x109412e81cb03a6))))) (q (q (q (q (w 0x16b44b183e704b2 0x88445986331156 0x3ac132825f04c2 0x29ca12cc3cb050e) (w 0x169c355834f0a56 0x126c12c83bb0772 0x176422e83cb084a 0xa1c12f82d91812)) (q (w 0x12042e287ff110e 0x181c4b183e714ca 0x22cc31988ab0b5a 0x2ca441f822101d6) (w 0x1092295c26504c2 0x97c1e585d30cfa 0x22ac4b183e7050e 0x88407588b30c66))) (q (q (w 0x2b3233ec26504c2 0x1ffc443867d0a72 0x18cc45585ad0c0e 0x20fc29580eb1166) (w 0x14ae132825d1652 0xd7c1dd82591839 0x1ffc44382d90a56 0xbec594883f0b5a)) (q (w 0x22ea12cc2870502 0x273a295c2590d12 0x1a5453b45ad85b2 0xc7c12485ad0396) (w 0x96445d80eb050e 0x14ac41f826504ba 0x286c0d684e68a57 0x97c0a084fd02c6)))) (q (q (q (w 0x99412e828701d6 0x96445d852b10aa 0x97c6308160835b 0x100c12e8687050e) (w 0x112c075823b035a 0x215413282610d0a 0x4e412c88bb0a56 0x22ec286852b10aa)) (q (w 0x96445d88d304b2 0x34dc132825d04c2 0x303441f40eb850e 0x1a1445541ad8d12) (w 0x97634e86b084b3 0xdc4561834b104d 0x1a24342883f1156 0x26dc455425f91a6))) (q (q (w 0x1a1c44385390d0a 0x3432130c689107e 0x8844e042658722 0x2b042fd88550a57) (w 0x2c4445f46338c6a 0x1a2441f83710dae 0x96412f82611142 0x97e2968a6e84b3)) (q (w 0x1682130c3891a19 0x12e4264467d8ad2 0x1f740438bea8d2b 0x72c0e981d10f7a) (w 0x96431388268fff 0x96431188ab035a 0x9662b088ea835b 0xc52311c3cb1505)))))) (q (q (q (q (q (w 0xc1419348d38602 0x15ac32a86c091d7 0xb406f8cdc8cab 0x29ce0a18a2c9437) (w 0x29de10183cf0bb1 0x262a541c38d16d9 0x2ff426d498b89ea 0x19945574acd88f2)) (q (w 0x1cfc11486e68ccb 0x26441a789f49653 0xbc433a49919192 0x2d2e1d28d4e93eb) (w 0x1b525e1c22b1165 0x14443574bcd8712 0xda43584beb8d3e 0x14f438a4bfd8d42))) (q (q (w 0x337e3108ac098db 0xb4645983e705a1 0x180c3058ac11165 0x2d2e31a8b4a9a07) (w 0x34561ba82ed0769 0x272269bc3cb12b1 0x272636e88bf0c6a 0x22fa69cc4ff0b75)) (q (w 0x1c52501c5691406 0x1cec3994d4985c2 0x354e22b86749a9f 0x19b26aac5611a39) (w 0x355e31f86af08ae 0x8ca6acc6390cd9 0x5342774d4f9a9e 0xe4c1c687429ab7)))) (q (q (q (w 0x3124693815e9abb 0x4e40ef833f0a12 0x358653c88dc9abf 0x358e09c833f066d) (w 0x335431f8d530d5d 0x21c431483b506ca 0x1a74361865313a6 0x150c28088869aa7)) (q (w 0xd942948cd50b7a 0x354c33386b10d5e 0x18a44e986530db2 0x1a7436186b910e2) (w 0x27a26a9c561035a 0x77c6a949e98972 0x357c42a8391146e 0x215412c8a369aa7))) (q (q (w 0x354c44a84f71abe 0x474683888684b3 0x354e28488a09a0f 0x692570cae11165) (w 0x33f444340a98152 0x357e083810b0fba 0x1ef2649cc930769 0x19c64982ef18aa)) (q (w 0xdc43a98d5f02ba 0x96441f81df0272 0x7ec3f64c93904e 0x359643886290636) (w 0x5743ee80710151 0xe4c6b280f1030a 0x111414083bb076a 0x572054c0490a52))))) (q (q (q (q (w 0x1fb43de80f100e2 0x2a41728b2305de 0x21c43148c930092 0x4e41b889890d3a) (w 0x142412c883f03be 0x2cf26b3c341104e 0x1f7467e88870236 0x14a42848d67189e)) (q (w 0x77c09c83711312 0x359259ec259107e 0x3c402480a91646 0x354c01a815f1926) (w 0x77c4c4869d104e 0x20fc1b88139167a 0x964140828b070a 0x357c3a940a99142))) (q (q (w 0x58c01a815f00ea 0x77c59e80a91aa6 0xe1441f83710272 0x228412c82810516) (w 0x61457d854a8153 0x1214288886b00a2 0x217419486c3076e 0xbfc1c889c1146e)) (q (w 0x262423080a910aa 0x18a434e83710d62 0x228412c883f10e2 0x9660388c328153) (w 0x5bc01f846f0ea6 0x45c26981a1034a 0x177259ec2810aaa 0x2742204c4130812)))) (q (q (q (w 0x2746413822100ce 0x17ea627c1cd10d9 0x345c4598a5f0826 0xa0404487bd05de) (w 0x19c14588090c6a 0x2414413885513a2 0x2f0a209ca3d1a0e 0xe24198832d0c02)) (q (w 0x49c41386350daa 0x232c509856107ce 0x34b409380a9117e 0x142451e88550826) (w 0xcc645080a9117e 0xcc4209c34703e5 0xcc64508d0703be 0xed41db82f503a9))) (q (q (w 0x161431a86d50712 0x34741da49059142 0x274642a882705e2 0x322c1488c650ce9) (w 0x1a8453f4bc38536 0x18a45e187810e7e 0x24125e1c31510e2 0x3dc64d86e70e46)) (q (w 0xb443884b919fa 0xdc417f885d062a 0xcc45a5883f10aa 0x241645080a9117e) (w 0xad402886e71785 0x21c41da89b10652 0xbfc18a802d03be 0x18d45e6837110ba))))))) (q (q (q (q (q (q (w 0x2cf43ee80f30b0a 0x27441258905110e 0xdc442e81df0b0a 0xa045a58855070a) (w 0x2a445f88a10516 0xcc66a98331107e 0x2254482c4f71285 0x228405488bf0662)) (q (w 0xcc63088c9e8153 0x274605481ad1176 0x2a40d686171175 0x6b430588ba967b) (w 0xa4418a4b4b8152 0x18cc4594bc38f02 0x180c59e88271696 0x18ce4e8883f0152))) (q (q (w 0x22842c28d1d1361 0x2b0442a89d1107e 0x17ec1108b3d104e 0x2d2c4598633117e) (w 0x2a605486030c6a 0x358c319c3891191 0x15a445f8a3710aa 0x32fa450c0a9117e)) (q (w 0x194463649d1822a 0x32bc4c4852d13aa 0x35441c9869d06e2 0x20fc438862905e2) (w 0x22fc2b48b531142 0x2042560c8270152 0x1f743de8b3d85de 0x2d2e0e581d703ba)))) (q (q (q (w 0x29645e6c6770bdd 0x8844598c658c96 0x2a42b48d4319be 0x2fb416889aa98db) (w 0x15a46368389119e 0x81418a42d18152 0x1ccc39d86e306da 0x26ac15e85eb0466)) (q (w 0x4a409588cf0d8e 0xbfc47089c10722 0x15a45a988710c52 0xb4442a42058152) (w 0x22fc560824b040a 0x347a168c8a1107e 0x7ec45581eb0d16 0x217418a802d0402))) (q (q (w 0x228617f88710c52 0x2a2467c22b1971 0x1ae44e448e198b6 0x6b4054859705a2) (w 0x27261a089129357 0x348a560c3411489 0x18d43674c6d8102 0x1dc06c4c9385a2)) (q (w 0x1684088849b0ea6 0x68404d85290ab6 0x6d40de81bb033a 0x165c075844f088a) (w 0x1ef45ce85610152 0xddc0e581d30fba 0xe241da83b906be 0x165c36e82f11926))))) (q (q (q (q (w 0x6b468382d10d72 0x2b6c52f41118152 0x20241408221064a 0x107406d41b58516) (w 0x1d4c10b809b04e6 0x350404387a5026e 0x74c3ff87dd0f7a 0x2a407581cb03a2)) (q (w 0x2ddc1db41bb868e 0x221a0dec2d10c6a 0x7e40eb8b15188a 0x86418e87dd1156) (w 0x6ec0de835f06ee 0x1b746838827068e 0x6b441f85970222 0x14f425141118152))) (q (q (w 0xe2c1c788a08377 0x4444d58855076a 0x209c178811106e2 0xa0609586e6837b) (w 0x1cfa222ccb90186 0x9344d844a38716 0x81c3a147a5876a 0xfb468c86ed1156)) (q (w 0x137427088b30982 0x21c43148325036a 0xc5c18a802d05a2 0x4444d5885505fe) (w 0x2b4c4cf8ae8836b 0x238433a81030942 0xbb414d82070e0a 0x4ac39f86df0de2)))) (q (q (q (w 0x6d465c80c3088a 0x21c4314838b071e 0x2a418b8315005a 0x4444d5885505fe) (w 0x18ec1e684628187 0x1a9c3b7853715a6 0x171425c86831186 0x1d0c11980950206)) (q (w 0x1b9c39986ff0e0a 0x1b8c36f86f10dda 0x74409581290f02 0xca417682f505c2) (w 0x30c1da83b71362 0x6f412588710c52 0x2a418b8315005a 0x4444d5885505fe))) (q (q (w 0x19d204ac11106e2 0xbb414d83bb0b3a 0x6d61188a708187 0x26ac42a8d550129) (w 0x18ec59f810285a3 0x1b7c3c08cf90e0a 0x166c09581290dce 0xb441db832903a2)) (q (w 0x92c43886290186 0xc540168095037a 0x215417f80a9062e 0x4441b881111356) (w 0xaec15f85ee812b 0x1ec56f87528187 0x56c3ee87bd00b2 0x72c0e881d31a1e)))))) (q (q (q (q (q (w 0xe241db81118152 0x50419f83370672 0x22520dec095112a 0x22aa168c09519e6) (w 0x88445989bd16aa 0xb4433d833b14b2 0x25444a81410c6a 0x74c3de81cb0712)) (q (w 0x20fc05482f10776 0x225431a8d11037a 0xcda168c389012a 0x50416888270682) (w 0xb461c48095112a 0x2bc2222c11b02c1 0x27f467944638c6a 0x5042318537917e))) (q (q (w 0x1ef40e58095112a 0xb4405483b703a6 0x14da231c1bd107e 0x74c3de8463074a) (w 0x50405483b70396 0x6f441f8095112a 0x4ec4be41bd85a2 0x72c0e98d0f0f7a)) (q (w 0x225432b80a9076e 0xb460de8855012a 0xed44d8824d0629 0xb4441f846385fe) (w 0x215404a88950cae 0x3438942d1837a 0x37c0168537825e 0x239c4d8831500a2)))) (q (q (q (w 0x2a2441f82ff10ba 0x74c3ee87bd010e 0x21c41db81cb03a2 0x25444a86570152) (w 0x215416888270c77 0x13ec61241bd837a 0x221c37087dc85a3 0x2a408e81151a1e)) (q (w 0x8841158ae08dff 0x282405447ff8c6a 0x74c4be87bc9143 0x34b2461c0a90396) (w 0x20fc37f88c31142 0x225409d8095112a 0xdc40de46ff812a 0x13ec4aa41bd8dfe))) (q (q (w 0x22861a089388dff 0x44c08386ff0ea5 0xdbc3ee8095112a 0x238627d8a3e8dff) (w 0x8042e2829304a5 0x24e627d8c128527 0xce41c481111399 0x25444a833f066e)) (q (w 0x17c44594111904e 0xc9c1f383f70cfe 0x225427d87ff09ca 0x195c0de8561012a) (w 0x26ae04a88950fff 0x20fc08887ff10a9 0x4464138095112a 0x1d4c05f811318a9))))) (q (q (q (q (w 0x112c14384fb160e 0x6f42b08095112a 0x2d2c0e181c702de 0x1ffe0de85610712) (w 0x34d44618c5f0f79 0x13943a980830226 0x202427d8cef07b2 0x6f42b08095112a)) (q (w 0x230e0898d2e9013 0x20224dec1d318bd 0x1ffe08888270ffe 0x202651c86811385) (w 0x1f743ff89ab10a9 0x2a441381111012 0x1ffe29c89888223 0x4444d5cb2f110d))) (q (q (w 0x6f42b08095112a 0xd1c08a82d08223 0x44404a88951387 0xb4445088c2947f) (w 0x44404a88950682 0x297e27d87e29143 0x215431d86ff11c1 0x225451f883f1142)) (q (w 0x108a31dc111012a 0x1d41e584fb07f2 0x22540788d2709a2 0x169c24d82d1012a) (w 0x44404a8895068e 0x18ec3ee853b03a2 0x202441f41118152 0x2a431d87dd0222)))) (q (q (q (w 0x158404a88951356 0x25444a813b037a 0x25430b8826812b 0x22ca088c1ad1176) (w 0x340c04a41bd8c16 0xb4608881ad1176 0xbfc268c371062d 0x3c408a883f0c77)) (q (w 0xf9c2fc81bc8dff 0x6b445d863509b6 0x2602413c0950c06 0x23cc13688a183f2) (w 0x5bc5e981c31a7e 0x180c075844b0ea6 0x81445f82ff012a 0x56c088824b107e))) (w 0xb4442a86ff03ae 0xea7 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,67),(5,810740302977540228),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(26,972878685320429701),(29,8117414157133615939717),(46,113260906021007),(63,972890232742617221),(71,8523224517305122979973),(72,27808430067862573416587269),(74,1925224),(76,9445881514501254799550),(84,1925216),(86,4564057206446336809721012212007047),(87,5476443726140886613743508215889926),(97,468430992672546863),(99,454914144530300965),(101,972865490509791367),(117,1925297),(136,1925288),(151,10256777048639016419346),(162,8412683654553561759844),(179,140203303690447),(186,999920078253432979),(189,1013428675763691656),(199,435803256654214220941869826184),(209,69825901404208),(214,2040043),(218,468430991934283783),(221,53331481591825),(222,129208052293737),(228,67103426624814250410000526),(245,1182075622925584638699248678375628351238979588),(246,1153058409375604920),(247,123709958054038),(248,53332018872340),(249,1013411082570825876),(258,8670541719628612542504),(261,10773132750418941878276),(262,10773348923201055662084),(263,10773348927599370608644),(268,1031427680908943508),(270,981901280825409620),(271,1026919682631049348),(281,10847144907794660253702),(282,10847144912193109417990),(288,127005942538415),(290,8560329690579020873862),(291,1035923583082487942),(292,1035927981531652230),(300,972863841108107399),(302,8523710524),(303,2576140873485902440565880637571116),(304,12818833511),(306,8523669559),(307,2150190453584401461496005454520324),(317,1806001728584532012),(320,119989097627488584571437060),(329,262474724200294771623815618598),(341,140200350539933),(343,4746633559128831132592460893700244),(345,8744747577974843482260),(348,468430992873758767),(356,139654017433777),(358,8191183131675536392342),(360,1925303),(377,954842291477291049),(389,14905230450026009223186),(401,101167352037399),(408,129204763959401),(428,103915929829531),(429,828755250907365524),(430,104466222637213),(448,8633927506343123763357),(451,990910679572062229),(462,9408893424920318804130),(478,80273342496835),(482,213861857525859),(483,887298196832829572),(484,896305396087570564),(488,1459212463857246212),(489,1459221259950268420),(492,999917878961954951),(498,1026937276964839556),(503,1468220762757849094),(504,1468229558850871302),(512,1044962121572753543),(513,1035945575865442438),(516,1062975419496824969),(521,1013409433303384212),(525,69825968529475),(527,1013428675763421332),(535,17114521813),(537,140200082071718),(540,972885833756622981),(542,15053020595190753755202),(544,923326993851793540),(546,7969952807728293412997),(547,932334193106534532),(550,986377388634980484),(552,119860593524899),(561,279256165937225769),(565,60480119504937),(567,108313439240333),(568,1121523314164293729),(569,1941645),(583,1035950524204638342),(587,16040902799),(593,14610298722576773791788),(609,14757800630218742456338),(616,3557179412),(620,4685941425714160394281),(629,999917878961684615),(631,1013431976379195542),(661,91817744195637),(667,212945636320753039272520499204),(677,2150173130585465956269840052797468),(686,123160135106716),(687,53332622876701),(714,9371954918370892693659),(716,15101255815),(726,11878703136),(732,7248511029),(739,99515802632276),(742,4501496501875354517541),(762,1121523314164293758),(785,972894627433259077),(793,12818833502),(797,3691421716),(803,15906472108),(810,572024229798355023),(811,129207045185591),(812,13503584176538181550126),(816,131407076245678),(817,139654017433774),(818,69826303893566),(830,572010485164728400),(842,50583374045252),(853,468429893160902701),(879,1751936540138848260),(880,436900846605959197),(881,1769950938648330244),(882,230282539526695494737429979142),(883,1787965337157812228),(884,139654687866980),(885,1751958533056086060),(886,1823994134176776196),(887,3318039),(888,1842008532686258180),(889,118761685573767),(892,3252489),(893,3318025),(894,3350793),(895,129203153575991),(897,3318031),(899,3252501),(901,3318037),(902,3350805),(903,2435213424755130548228),(904,127005875314838),(906,262470492037476332793191841836),(907,3350807),(910,3318043),(914,3318049),(916,3219749),(917,3252517),(918,3285285),(920,3350821),(922,3252519),(924,3350823),(925,1769972931565568044),(926,14646976032994075500562),(927,1783483730447679532),(928,14757656497436332810258),(929,1819512527466643500),(930,1842030525603495980),(931,14352044320389790793794),(932,14499618272979467206722),(933,14794766178158820032578),(934,3187007),(935,38085074311363111413989420),(936,3350847),(937,4766915956643040094381836814286935),(939,1652879341253935148),(940,3252549),(941,3318085),(943,3187015),(945,3252551),(946,3285319),(947,3318087),(949,14942340130748496445506),(950,218259904036963),(951,14610298737421724516418),(952,224307217989731),(953,222108194734179),(954,3318111),(956,2251609940426824538008949281472556),(959,122060220711095),(960,2028404386586195586886435954900998),(964,756685010740740136),(965,1026900988382969956),(967,954843394345042004),(968,1143994578694602878),(969,963850593599782998),(970,819735405523927094),(971,1035908187637710950),(974,1008886589873487968),(975,810728206269186100),(976,657604719426961424),(978,2287666511357753499685),(979,490941842641690628),(983,15503909011),(984,3984965149811403989012),(993,9445881507354093748384),(994,3837377668281373466665),(999,2150098844208105591415719610859524),(1009,972870438983221396),(1011,572017632124526614),(1013,9445746396616225054880),(1014,2150098844208105591415721020260358),(1015,954849442665644116),(1016,1117012568181407864),(1018,887309742778802308),(1021,9445746396616023736480),(1023,69825498619964),(1026,114905475432480),(1028,53332018634781),(1029,1044953873960206407),(1031,53332018634772),(1032,29140279623709),(1036,9408893443614701092999),(1043,129198925209682),(1048,4706083584322330999130647692378244),(1058,1062977070777794597),(1059,8523422683936004055175),(1070,32989040254996),(1072,118210252177591),(1074,959359089606967336),(1075,17614360195764021198591594200123359236),(1076,1035926878865449012),(1077,15053034108739421585474),(1078,4161011729),(1081,70125667355336137044459652),(1083,1116972980930379896),(1085,1026919679208005684),(1104,11073396786),(1121,129203153576070),(1122,1035927977974374454),(1123,6936804533563372576901),(1124,8523595838),(1125,51682885672982),(1126,6778691661),(1127,463918594066292755),(1128,9445746396066468855963),(1129,32989308690468),(1130,140202229817551),(1131,279253416822562857),(1132,1416241616446957777358985134688689933623803908),(1133,131401304367238),(1134,69827176489022),(1135,67624126308374),(1136,968366839154524308),(1137,1013432525396541492),(1138,2576128490155799620174094440783916),(1139,34088551882774),(1140,50583374045204),(1141,34088820334630),(1142,6936791011218812985484),(1143,116558367064148),(1144,123709488226454),(1146,1013428675763421320),(1147,495453140528439366),(1148,14563606612),(1149,14563606624),(1150,119309091897396),(1151,12950091770787864870978),(1152,123707407655081),(1153,101716973256744),(1154,17114603735),(1155,8302034753247350726816),(1156,14563410004),(1157,7969804170247281492020),(1158,14563410006),(1159,1148519072331514006),(1160,1153058408301527209),(1161,140200082071702),(1162,1044962120432017577),(1163,127558852731046),(1164,15503909014),(1165,1843415),(1166,140754199969961),(1167,139652540383328),(1168,101712879058984),(1169,140202229817479),(1170,69827176415287),(1171,855770251199168654),(1172,81919253839900),(1173,119309092192308),(1174,990910679573176468),(1175,999885439275024526),(1176,119307481382940),(1177,30240126828564),(1178,756686656652083240),(1179,1116974629257904180),(1180,968375086297120918),(1181,968383332164452484),(1182,101167351906367),(1183,1144039658134380649),(1184,12818186272),(1185,17114530007),(1186,972863841242349704),(1187,3252503),(1188,101708449873960),(1189,833251696594714652),(1190,1044953874564694152),(1191,101712006660136),(1192,101716167950390),(1193,14563606614),(1194,118761685434503),(1195,1044936279962443912),(1196,47834460618772),(1197,1053968221987332231),(1198,1013428677844189334),(1199,69825498669118),(1200,382843355748802580),(1201,544992186539229222),(1202,1026920778719633462),(1203,1040432681274646678),(1204,572010484828921878),(1205,16711663799),(1206,10134519894),(1207,118209849516195),(1208,454896551404675113),(1209,1143997327339405366),(1210,454896551270359060),(1211,6778748988),(1212,67076719288349),(1213,972894631258988692),(1214,968361890882420881),(1215,4026867744),(1216,3557179428),(1217,3691421732),(1218,70730462401132714161053846),(1219,12349530278),(1220,8523579452),(1221,1013430876867526816),(1222,136901613240372),(1223,69822679760934),(1224,2576168109073350389668759342694461),(1225,454896551270432809),(1226,7969822195093433720965),(1227,628941247698974383220416757902),(1228,45633759518740),(1229,5839020054),(1230,139654687866964),(1231,30225949706249592599789572),(1232,8744801638214412869768),(1233,3837233538248413872133),(1234,32989040255012),(1235,262473514794756239832709087236),(1236,554002134774620196),(1238,69822679744544),(1239,4058752127206357917734),(1240,34088551882790),(1241,3837386693623106936873),(1242,76774980719648480066453646),(1243,6778748981),(1244,55531847458869),(1245,3837377660034230853670),(1246,53330475032593),(1247,8523710556),(1248,69822679785510),(1249,968373437029654678),(1250,140754603065559),(1251,125356540272694),(1252,140200014848150),(1253,136903559659604),(1254,4161085472),(1255,3557163040),(1256,815244452025311382),(1257,999469),(1258,8187715629),(1259,572024227046588465),(1260,120411020517526),(1261,3557105696),(1262,53332622442513),(1263,8188108892),(1264,69825767153749),(1265,136901278072884),(1266,8523579445),(1267,572010484829167686),(1268,67076048461901),(1269,67623992074260),(1270,59379802611732),(1271,7248511027),(1272,486445941139210300),(1273,6174695484),(1274,59380607877161),(1275,122060556427421),(1276,140202498285725),(1277,436895897662758932),(1278,69825297104947),(1279,572008833883758630),(1280,140203706269879),(1281,1058446524256346199),(1282,122602056810528),(1283,12752191671),(1284,53332622876704),(1285,140203706245310),(1286,53332488224785),(1287,136903559774294),(1288,67626274054214),(1289,47834460635158),(1290,30240126844950),(1291,391851654179504150),(1292,8188166197),(1293,2150098843603384418180325745795078),(1294,118761685434463),(1295,8117414157133615890579),(1296,62870636653085369849487502),(1297,6174507059),(1298,50581561843732),(1299,2089175),(1300,9371909852130196578344),(1301,86321730322579),(1302,117108525678739),(1303,544996034964398118),(1304,936835043887792261),(1305,8117553784115428565140),(1306,436896998315434013),(1307,8523595831),(1308,46732801359901),(1309,17114800343),(1310,17114259637),(1312,136900540366996),(1313,32988100558865),(1314,17114267831),(1315,69825498636343),(1316,67075914039325),(1317,136900540342420),(1318,81917643235378),(1319,67075913981981),(1320,1026937271394050132),(1321,495453140528291910),(1322,47834460299284),(1323,9408839390520346411162),(1324,69827176489054),(1325,46734747344916),(1326,66497856833787026402869393),(1327,968366839355850900),(1328,1040455223679320279),(1329,972895730301067411),(1330,495453140528439334),(1331,69824693108765),(1332,8486475169635755286696),(1333,828761847171096613),(1334,139654017376430),(1335,314470321470415540720478142508),(1337,117110270566547),(1338,69825901404198),(1339,3837377684775725506565),(1340,554003234286264390),(1341,9445746396616225038496),(1342,972878685320487045),(1343,8188108860),(1344,15906472125),(1345,8523726907),(1346,846777897163456669),(1347,8781474434586324025489),(1349,9150400294014161690706),(1350,127558852092039),(1351,828762946817564807),(1352,103915594285212),(1353,59379332644893),(1354,131403989049519),(1355,100617462079638),(1356,8560329700476370092167),(1357,1148541614534877334),(1358,828762946816958503),(1359,572016533284118576),(1360,140202632265839),(1361,544992186538844167),(1362,97318457376933),(1363,1071978770998018193),(1364,9445746396616224669791),(1365,46734747541533),(1366,972878686864015508),(1367,8523726910),(1368,100066027610166),(1369,126454307012669),(1370,140754602934335),(1371,9445881505698315427862),(1372,12080873533),(1373,77380661348778229326250146),(1374,824251100920053800),(1375,824257697989820468),(1376,17114259625),(1377,55529364168745),(1378,69825297080375),(1379,1747442840008957956),(1380,486445941139406884),(1381,53332018831392),(1382,572008835561693263),(1383,2150190453584585897409895756611588),(1384,572013784303329321),(1385,15053020599039849799746),(1386,495453140394049613),(1387,495452590638030889),(1388,7181500464),(1390,118207835963539),(1391,118209647976595),(1393,34088551628819),(1394,11878776892),(1395,136354743525417),(1397,572010485097603104),(1398,400189345532024710323142247254707551936518),(1399,4501496501875354673202),(1400,140203706212542),(1401,8191210140627239051399),(1402,3837386691973973729321),(1403,3837386693623241170985),(1404,1117015317564457080),(1405,15089819494550180372486),(1406,69825901404230),(1407,1013428675763576982),(1408,247725470047715335),(1409,486445940736655439),(1410,572016533284118608),(1411,122060287959175),(1412,66527232278596),(1413,15301673027),(1414,53332018855968),(1415,876604),(1416,8523653180),(1417,1026937271796531260),(1418,468429893093990436),(1419,876636),(1420,69825297096763),(1421,549493036112371767),(1422,972895730905170070),(1423,753723),(1424,6174498845),(1425,69827176046639),(1426,6174711875),(1427,3984965149810598518789),(1428,17613609726801645310645872814238875652),(1429,127008492945623),(1430,3099395315889445421062),(1431,122060220833942),(1432,140754602934455),(1433,58830852235300),(1434,32039854985043497655443502),(1435,30239858483222),(1436,247725470584791078),(1437,549495786166698034),(1438,238713322386726929),(1440,57181383336013),(1441,486445941139406916),(1442,57181383303245),(1443,1026940575633997924),(1444,486445941273698340),(1446,486445941273698372),(1447,468429892825489444),(1448,8523702366),(1449,8523595835),(1450,130857387729111),(1451,1121523315238346888),(1452,57181383041069),(1453,4021845122763840700453),(1454,3837107435808439205893),(1455,311992929976338370547801489474),(1456,123314455468331288261861442),(1457,1148554259455525054),(1458,127008023158934),(1459,118210252169382),(1460,972895727079120967),(1461,58830852235332),(1462,69826370846779),(1463,8412683654554367066212),(1464,70730204196258027511496836),(1465,5704917069),(1466,20272877098944614066588075082010214406),(1468,1819512527466668073),(1469,69822209974304),(1470,981902380337037398),(1471,118761685704839),(1472,2576128491365168170659189658861612),(1473,50583642480708),(1474,463926292258414633),(1475,127008492937429),(1476,549710667369743584149977751590),(1477,8560329700476840444040),(1478,122408425186410819356295234),(1479,119688342092277903713206338),(1480,1004420928631717972),(1481,131400163115070),(1482,1031445275444158612),(1483,906210193905181372407999758382),(1484,57181383295024),(1485,53332622442525),(1487,468429893093990468),(1488,8560262142083711697029),(1489,2435051291319650533380),(1490,7248511067),(1491,368672),(1492,1040453574210543766),(1493,70126110225840184721735812),(1494,1044953874766020741),(1495,70126110225840185393381574),(1496,3837386668332997222436),(1497,1153061707776245966),(1498,8523726942),(1499,6493974569610130817159),(1500,8523653173),(1501,8560081976655522889765),(1502,1468220762757849127),(1503,56628540227631),(1504,463901001544548359),(1505,2028404386586195586889184733970438),(1506,3837386691974577709063),(1507,1148538315999994054),(1508,631416522428763731119649030182),(1509,1148554810150944999),(1510,554003234286264358),(1511,9445746397715736682656),(1512,1153045214162182304),(1514,8523669598),(1515,60480119676976),(1516,972878686729797765),(1517,92369111253032),(1518,57181383196725),(1519,1044961020786016365),(1520,122060287959223),(1521,1026913082138239016),(1522,118761685827767),(1523,486445940870610961),(1524,972878685320315015),(1525,7248535643),(1526,69825901346878),(1527,534845714237464599089778835496),(1528,118761685311583),(1529,972878685320413319),(1530,972895729361354900),(1531,1010191111727405922576937549890),(1532,756691059061342248),(1533,1121527164670107745),(1534,7248240693),(1535,69824693051421),(1536,59380540940324),(1537,53332421566496),(1538,6174384160),(1539,52232909922324),(1540,544994935452770340),(1541,15301812291),(1542,6778429481),(1543,1044953874766004393),(1544,1121523315238158504),(1545,972878685924491414),(1546,8523522077),(1547,16711925975),(1548,6510256195),(1549,70126220762173494038659208),(1550,53332018757692),(1551,1053966022494265479),(1552,69826371084375),(1553,8188108853),(1554,972878685924409492),(1555,549493036112338997),(1556,8302034753247350751389),(1557,572010484829167645),(1558,69827176546359),(1559,20272877106370138091793196425368715270),(1560,77380661294717441678770326),(1561,972863841108033671),(1562,67076383744045),(1563,990910679572783237),(1564,32988570296337),(1565,66527702065219),(1566,8302034753247350751377),(1567,8302034753247350358161),(1568,972878685320429703),(1569,999917878962151559),(1571,210469755947025351500909035524),(1572,972878686864015495),(1573,140202833797270),(1574,81917643251765),(1575,4160987153),(1576,972865490509791365),(1577,118761685901462),(1578,118757323341969),(1579,828755250236260497),(1580,828750302433935505),(1581,53329871110173),(1582,4161183776),(1584,70126110225840184721842312),(1585,53330475188253),(1586,572014334193680422),(1587,8302025743848535875744),(1588,4538367472025710657597),(1589,1040457421293019305),(1590,6789163015433608151173),(1591,972895727750643848),(1592,136904701575303),(1593,9445746397716005191837),(1594,69822679785494),(1595,1148541614803345562),(1596,29140413816852),(1597,1153061706366836926),(1598,97318457409577),(1599,8302007711854417330324),(1600,69823015346224),(1601,53332018872388),(1602,129208187412615),(1603,8302034751047790600349),(1604,972891882010476677),(1605,50581092057133),(1606,83016819294246),(1607,752158315597078536),(1608,100616455241791),(1610,6510067729),(1611,1182079706314373075551227054238247840911638534),(1612,12685050031),(1613,391858251249369095),(1614,4161241129),(1616,53330340872209),(1617,1468229559052197894),(1618,16711606335),(1619,14832099388),(1620,101167352062087),(1621,1035953266741813289),(1622,2150158273189152981948456065581074),(1623,69826371133527),(1624,53332153114644),(1625,1148554259455262815),(1626,454893802491289620),(1627,17614299395585093018868970260237697028),(1628,47832447107091),(1629,13503584176538181550119),(1630,19949194611137382822494212),(1631,815244452025254036),(1632,10773348927599706152964),(1633,7969961814929628725395),(1634,57181383131172),(1635,123155436830816),(1636,215421516141055859897210675204),(1637,57179973738535),(1638,8188035117),(1639,8302034716959037333646),(1640,572017629976780822),(1641,30830486412040401280090116),(1642,2576128491667288936085707345477676),(1643,1116979029250982008),(1644,252559716987521837668862312452),(1645,117662039179350),(1646,262463237744553761983627837444),(1648,572024230133956687),(1649,572010485164728352),(1650,1008926177124515936),(1651,262470492037476332790507159556),(1652,14905446626106859135008),(1653,6510329885),(1654,4058752127205888016406),(1656,454892702778335252),(1658,8560118009301034123397),(1659,19949194611138482535448580),(1660,119687567288493311217205314),(1661,414377898989232157),(1662,46733271146525),(1663,120960574849172),(1664,14765695109),(1666,262474119257666047147430658054),(1668,972878685320405128),(1669,463904850171043881),(1670,8523669566),(1673,269902968419197943425664499758),(1674,507949),(1675,3837386668332997222408),(1677,7969952807728964501637),(1680,549493036447842323),(1681,6789122481387224498309),(1682,423386199232012307),(1684,104465954168998),(1685,7969961830872748548232),(1688,7969961814929762943112),(1689,7342691439533838475398),(1690,534850247008262334054359171206),(1691,108307734503444),(1692,8302034753247149424800),(1693,3837377660034230853640),(1694,215426352397799705313294729220),(1695,631420452987776003434855243921),(1696,828755250706014353),(1698,1319612968828518444),(1699,8670784959095850066054),(1700,262470492037476332793191866412),(1701,262460819671553603842240454660),(1702,7248502869),(1703,262474118076930293647676858374),(1704,4161183792),(1707,67077592121421),(1708,60480119677008),(1709,1013431976379195575),(1710,1819524075560099884),(1712,4685968447862754295870),(1713,12752183477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2543018d3f0379 0x23ce08881ad1176 0xbac15a836119b9 0xc9c1dc83b70252) (w 0x74c0e4838911ce 0x8c47987bd017e 0xa2c14387530022 0x21c4314844f0896)) (q (w 0x22fc25c82ff1936 0x2154054883f040a 0x444046824b05a2 0x32fc25c88270ac2) (w 0x215444a81d70dfe 0x3212008c11105a2 0x440de80950c06 0x460d688bb012a))) (q (q (w 0x2544048331107d 0x6f605481ad1176 0x230c49980751775 0x25430180eb01e2) (w 0xa1e07f86e6840b 0x26c4110820511c1 0x444e1883f0cae 0xb4442a81bd0fba)) (q (w 0x17c6a340118222 0x3ac1a3827104e6 0x44400880950c06 0xe3c64b88b281d7) (w 0x17e464d832b0716 0x280c42a82ff11ce 0x18d450983e709ba 0x25430188710c52)))) (q (q (q (w 0x2a425c8011024e 0x20fc04680ea8153 0x2252054c1110152 0x4600880a90276) (w 0x221c34586111155 0x6b445d80950022 0x25624086728023 0x2a63b581fd0e85)) (q (w 0xfc4027805504a9 0x19ca088c4df01d7 0x33da0d6c48508f6 0x232c26d81bd80a6) (w 0x284a102c0090972 0x1d8c08080eb01be 0x2421e876f0e1a 0x1a0c3298aec8517))) (q (q (w 0x1ce407286a31842 0x1d843b486e30e92 0xb4602983bf01d6 0x2b641688acd0129) (w 0x341426f409589b6 0xee40c183b485a3 0xcc623f84de8307 0x2e0a225c3ed09bd)) (q (w 0x1d7421e83d30a22 0x9540258a12889f 0x1a0a116c22d07da 0x9e631882790e82) (w 0x18a63ae83d317ed 0x15bc26d84811769 0x14c434f86b28c6b 0x1bfe32286b08caf))))) (q (q (q (q (w 0x2b5c65c862d19cd 0xd4c18547538456 0x95c15a823486a7 0x15412947bd84a6) (w 0xc417882568fbb 0x1a8435848278052 0x21561df899e907f 0x334a438c6d90b79)) (q (w 0xe4426c832d0452 0x12e426f847f1336 0x345c6608252910f 0x1bb4669872f0456) (w 0x94c6608254912b 0x22ce22d899e9157 0xcb245dc029133d 0x15cc1c88cd10bd6))) (q (q (w 0x11fc3718cd30f06 0x230e17a8674917f 0x238631586311431 0x23ce100836f0635) (w 0x2ed45a884810e29 0x27a421e499b8782 0x26ae2b6856f0d3a 0x2ed446482bf1335)) (q (w 0x1d9c5bc80949337 0x39434185c507e2 0x245a989250e1e 0x145421a84db00a6) (w 0xf3c22d88cb0972 0x14561ba86fe812b 0xfc237fc1fd04a1 0x1d8c07289c39676)))) (q (q (q (w 0x120421e876f0de2 0x2540298bb50d3a 0x136c265845b0012 0x12e426683cf1196) (w 0x19741d386ce812b 0x120423c846a8d9f 0x89c15f8a649407 0x1ab45bc83b50732)) (q (w 0x1bc407286830d42 0xfa421e876b0ea2 0x34123a8c0530b8a 0x12046ac4a039406) (w 0x125c36a4a3f88f2 0xfa43a9875094e3 0x28fc682475180a6 0x2404a85310ea2))) (q (q (w 0x136c02984cb08b6 0x12e426683cf1196 0x9e43a98cd2812b 0x18bc34180e5001a) (w 0x25431884370876 0x133422d8009079e 0x12e426d80530996 0x4a44cf40959196)) (q (w 0x9442f5823484f3 0x1ac421e829b0e72 0x9d417283750902 0x266c5da8a370d3a) (w 0x116c0048b530a62 0x232c25c84db00a6 0x1d465c985fc8e73 0x9424cdc6ef0259)))))) (q (q (q (q (q (w 0xe6413a82bb041e 0x1a843568b79076a 0x1d341e287310d06 0x3943aa875d0eb6) (w 0x269c4cf83d307d2 0x20fa1ccc05308b6 0x209c1cc474d86ca 0x267a1ccc5310972)) (q (w 0x22ee45d822b1346 0x280a4d1c50918a9 0x14c41cc81291176 0x133422d80090e72) (w 0x12e426d80530996 0x2b6204ac0951196 0x25604a839985e2 0x1ce61f482270e29))) (q (q (w 0x2fb237fc6ff0e7d 0x17fa45dcc65153a 0x15146734a038486 0x2d72299c0fb0a66) (w 0xb412b4545804a 0x2a761788a89804a 0x266c5bc4acd840a 0x2b6e07d870e9337)) (q (w 0x14c06f8009159a 0x2b8646584b909b6 0x2ba6318862f0d05 0x2bb604a85471599) (w 0x311a16ec2dd0e7d 0x2cfe0048b3b81fe 0x14c5a5c0090e1d 0xbfc0fd88d896bb)))) (q (q (q (w 0x14c59d48d98402 0x2c40324b3b8012 0x37c0048ada96ef 0xd4c240876a95b7) (w 0x2d4433d89fd0d82 0x240ff870e86a7 0x266c12b49fd80a6 0xc641808b5d0052)) (q (w 0x136c266805313fa 0xf124cdc8cb0972 0xf4c4d3875507d2 0x1ab622d86ad0d06) (w 0x13424fec7730d05 0x2541cc899b0606 0x266e284815e89a3 0x2d762a185310edd))) (q (q (w 0x94a16ec2e705b9 0x1cfc16e82b51746 0x234a16ec0090dce 0xdac35a42e786d2) (w 0xb7412848d38d42 0x1342567c009159e 0x232c25c84db1676 0x2d2e06f8b4a9727)) (q (w 0x13465c98ae109a1 0x2b8612882230e7d 0x22ce26588b30999 0x24ca5c9c22b10cd) (w 0x22ca5cec0ff03fe 0x2eee5ce84b9196a 0xdb41b08b7915c1 0x8045e9c2ff062a))))) (q (q (q (q (w 0xd541c7873e97ef 0x1dcc1778683076a 0x7ec6748b9303aa 0x2ba40048bd306e2) (w 0x12e41aac72305fe 0x3f400486e70dda 0x1b9c3768bbb17ee 0x12e417f8ae9173a)) (q (w 0x1dce09581290012 0x62a5ddc5470991 0x22540b68ba3039a 0x13244cf842d0862) (w 0x1b9c38c84b90a8e 0x5b6004812b0252 0xc8428f81810765 0x6065c981cd0cf6))) (q (q (w 0x1cfc22f829702d9 0xe2c4cf825115d2 0x13241928321071e 0x1b9c25c85470306) (w 0x136c004812b0252 0xbc446582050972 0x13444658773012a 0x2e8c0fe818082db)) (q (w 0x345c3a982510c5a 0x814669822b15ae 0x131c00481290256 0x12e426d8773012a) (w 0x5b41e684d11196 0xe3c1c586fe8303 0x60421b8183064a 0x254102816d0dce)))) (q (q (q (w 0x232c094812b0ee6 0x8145dd800909a2 0x232c25c8773012a 0x2b320b6c2f109a2) (w 0x1dcc04a816d01f6 0x18a20b6c4d11196 0x3fc57d847908aa 0x132c2648b170b42)) (q (w 0x232c26d80530a72 0x6060b680090972 0x744102418b95da 0x12e426485a3005e) (w 0x136c01781bc840b 0x2425c88cb0992 0x2540c58204837b 0x332a0c0c16d0302))) (q (q (w 0xb743b489bb1946 0x1bc43768acf0e86 0xf3c14e83030602 0x13343d883190636) (w 0x62e1008b330012 0x1bb43738bd30e1d 0x232c25c84db00a6 0x62c07f80f70012)) (q (w 0x2ccc26d88cb00a6 0x6060c084b90402 0x8140b6418b95da 0x2560c080950316) (w 0x94a0b6c04f0fb9 0x5b426f80510096 0x60622e867482db 0x10f2005c03d0015))))))) (q (q (q (q (q (q (w 0xcd201ecad30302 0xde418d418183ee 0xc0c378418b83f6 0x1ec418c83cf10d6) (w 0x94e10084cb099a 0xc0c14bc47f1a79 0x133418c8253079e 0x94e10080090972)) (q (w 0x39a1d9c301159d 0x159c4d344378252 0x13460d6843c88bf 0x11ae23d848508d5) (w 0x2c3c0ff8629934e 0x301c2a183710636 0x12e400484cb099a 0x1ad422e899e8dff))) (q (q (w 0x5b4187867b098e 0x3dc07f84b90622 0xa5c5ae47198012 0x3fc25c816d0dce) (w 0x2c3c14bc00901ee 0xc4418787190992 0x1342187c6ff0972 0x2de432b86b708ba)) (q (w 0x12e45748371163e 0x134628d86828623 0x2457d86ed0621 0x131c18780f701fe) (w 0x117431447198dfe 0xc4c314c6570d6e 0x2ba4263871902da 0x1bfc07f84b9061e)))) (q (q (q (w 0x137a38cc009012a 0x1c4c3a9c47f025a 0x12e457d800d087a 0x1c4e07b80ff0012) (w 0xbc41da8d5d0ae5 0x14e43b587490f06 0x2423585430a22 0x7ec18984b915d2)) (q (w 0x2ba438c84c9052e 0x12e404a86ff061e 0x1a0c32283b2852f 0x137c66985c51812) (w 0x1c4c38784350a36 0x5b412980ff01ee 0xa5c1008b411666 0x94e04a80090972))) (q (q (w 0x150c356827909bd 0x132c2668c07062e 0xbfc64d8ae9173a 0x14e41aa42798972) (w 0x3dc37386ed1556 0x12e417f8c9b04f2 0x132214bcb9d0012 0x2bec37682970622)) (q (w 0x254004827901ee 0x12e417f8c9b173a 0xadc4d8427984a6 0x1bb43a182231376) (w 0xc5407b836906f6 0x326c13c82011266 0x94c17f8b9d15d2 0x27f2129c0090972))))) (q (q (q (q (w 0x1cba13cc6bb0c96 0x22ac14bc3d30eb6 0x11fc26f804b00a2 0x44d3830f8002) (w 0xc4e00489a68623 0x1a344544355805e 0x10d60ef899a8767 0x3d429946ad8272)) (q (w 0x1aee35e86828a67 0x1aec35ec12915c5 0x11ac5af46bb860e 0x2a240c18cbc88d7) (w 0x22aa37fc00905e2 0x4ac11484df009e 0x221a389c7290dc6 0x1bfa38cc3910d7a))) (q (q (w 0x1af401787190256 0x6141db46ff8722 0x4414641898312 0xe060088380851b) (w 0xe723adc0111309 0x4455d439d8022 0x5600880148ee7 0x7a00dc0110035)) (q (w 0x4440c401f8022 0x1f760088b708f63 0x307a40cc01112b5 0x44157486b8022) (w 0x32e42a281008023 0x10f422a85a6855f 0x2465e86f103a2 0x1cb41074545805e)))) (q (q (q (w 0xa6c10748878e12 0x1a0c1a88740912b 0x2254393872d078a 0xd5428d8beb0cae) (w 0x1c01784c7162e 0x254129830f02da 0xf1434143518972 0x32dc1e980e10eaa)) (q (w 0x25425c83550a36 0xf161a8802f0012 0xcc23a0c3b31079 0x2541a883c51696) (w 0x12e4129802f0e82 0x14402588aa8663 0x3304075835189be 0xfc426f43c582da))) (q (q (w 0x1ca43b283c51696 0x26fc2b987830f0e 0xcc4216843108ba 0x131c12980950972) (w 0x11fc1a84331805e 0x1c1438487470e5a 0x1c00081010e82 0x11fc68243518012)) (q (w 0x245a584df078b 0x1d2437787528ecb 0xb43de87330e6e 0x243b28003004a) (w 0xba466a400386a2 0x1a0c65e83051512 0x1db411482230d76 0x150c5ae870d055e)))))) (q (q (q (q (q (w 0x12e44d5869d0a8e 0xabe04a800904a6 0x3302174c6a11635 0x1c240b6822d0e5a) (w 0x94c25c8101197a 0x2d2c26f422d8012 0xc3e216847f061e 0xcca35dc0150f3d)) (q (w 0x28f43f046ef8292 0x89c07547098f96 0x1bd439d875f0e5b 0x2d2c03684df0dee) (w 0x1bd60b6825104ae 0x1b426f872d04a9 0x1c2c080800701be 0x1cbc3af86eb0df6))) (q (q (w 0xec437a820f0e4e 0x1adc0e881d306ea 0xd5422a845d0b4e 0x2542b1856704a6) (w 0xbc29c8b1f162e 0x18a237ac4b91906 0x2c5c04a800906ee 0x12e4641802f0a72)) (q (w 0x1bee467822c8c53 0x1af419682290a89 0x117e2b1845e8e5b 0x11742d383ad0d6d) (w 0x3324396845f08aa 0x2c5c01786f50c52 0x159c2b185391906 0x2412980950972)))) (q (q (q (w 0x1174188899e88bf 0x1d0426486570d6e 0x3d407d854706ee 0x2412980950972) (w 0x83c11382508623 0x2de435b83750e76 0x1e0c3ba845d0e52 0x254198857316be)) (q (w 0x2c7c22f800904a6 0x18a625c84c9005e 0x1c0b688870201 0x225416d82508deb) (w 0x113c2f487310e8a 0x38466684df0d06 0x10c428d8beb01be 0x2541988629045a))) (q (q (w 0xc4422f800904a6 0x12e4264802f163e 0x12e4264802f061e 0x2d7a187c253012a) (w 0x33dc198c4df08fe 0x117c00482530972 0x2a742a180950a22 0xc3c288854306a2)) (q (w 0xc4412980950972 0x942187c2530e82 0x2de444a8183064a 0x1b7c37684df0e4e) (w 0x19ec2b98c9b08fe 0x195c35986b70f06 0x151c59083770e26 0x25425c80f501f6))))) (q (q (q (q (w 0xc3c22f800904a6 0x1db42688572889f 0x88c13d873f0f0e 0x1bd465e80e11972) (w 0x2466484df08fe 0x1adc22e8b5e89a3 0x117c26883750cae 0x137c23f86fb163e)) (q (w 0x94c264802f1992 0x12e41878009089e 0x332419844d1812a 0x117c00482530972) (w 0x254288844f061e 0xe6454e84d10a86 0x2abc4e98d5c861f 0x38426f86830bce))) (q (q (w 0x1dac1a8822d19ee 0x1a744f480030ade 0x12e4129856d0622 0x2a7404a8009061e) (w 0xaba001c2530e82 0x136436184c90c5a 0x1a7400183910dfe 0x25425c830f0ade)) (q (w 0x7541dd400384a6 0x301c004846a845b 0x132c2a18cb1012a 0x1332157c4b90006) (w 0xc3e25c8003104e 0xc3c157856f134d 0x25460384cd0012 0x12e400184cb0a86)))) (q (q (q (w 0xabe1c787428007 0xe12987410005 0xc3e12a804b09bd 0x2b24188ca6b0d6d) (w 0x1ce415c825086a3 0x11fc68287150573 0x19140b68cf709be 0x1acc35b86a10ba6)) (q (w 0x2412980950cae 0x12e426483cf1682 0x38465e444f8006 0x174c2e5816d0d06) (w 0x117e004851b17d6 0x2aba235c04b04a9 0x2c8c12882bd0576 0x17143de44d18d3a))) (q (q (w 0x4012802d14ee 0xae43a140258202 0x1aa432286830612 0x2bba15cc5c50bae) (w 0x26f403644d98d52 0x89c5328255057e 0x4041458745000e 0x1be43838b7906ea)) (q (w 0x1dac58f83cf089e 0x320c6588cf9087a 0x12e42b385630a72 0x2d040048253012a) (w 0x37c19842278006 0x894187428b8012 0x1d1c3758b7908fe 0x40465e87050e16)))))))) (q (q (q (q (q (q (q (w 0x2bbc4df42258012 0x894070828b0d3a 0x113c1e7837508be 0x12e447484c9163e) (w 0xc5a08253012a 0x245af428b844e 0x14240ae430f8a22 0x11ec2428d58889f)) (q (w 0x89c5a08095061e 0x1752113c0030516 0xc3e2e282b916b6 0x9638387350049) (w 0x1c3b582b91a09 0x136459a86b08573 0x134415c84df01ca 0x29bc16842b98d3a))) (q (q (w 0x1a0c361830901ca 0xae40fe85cf1aba 0x15bc3b5869d0972 0x25428880031682) (w 0x341215cc0070012 0x37c07084df061e 0x12e400382b9099a 0xc5a0856f0ed6)) (q (w 0x24113828b0a22 0xd9439e42b9812a 0x173c2e986830d62 0x13341e786e702da) (w 0x1a743b782b9004a 0xa2c28882270ade 0x2412980950972 0x1cfa012c0031682)))) (q (q (q (w 0x1b9c0c182510576 0x174c322816d05ba 0x132435b80f501f6 0x151c1bb8b2114aa) (w 0xc00484b9004a 0xd7c54287da804b 0x2c3c19f81f90a8e 0x20f44298b33162e)) (q (w 0x960018253004a 0xf12113c8e516bd 0x4a465c84df0456 0x2d0400484b9000e) (w 0x2542888003004a 0xb4616e8ae08573 0x1b9c2e5864505d2 0x1b9c16842dd8012))) (q (q (w 0xdfc35a42d18012 0x234c2eb82d10cee 0xddc063816d05ba 0x132414580f501f6) (w 0xc01284b90996 0x174c0b682dc818f 0xd941ba82d08517 0x5b42eb86770d62)) (q (w 0x88c1c782c085a3 0x1cfc5bc8487090a 0xb0637386ed16ba 0xb0409587190661) (w 0xb440fe85cf05d2 0x2425c83cf0516 0x14e400180251682 0x31c15c80950a22))))) (q (q (q (q (w 0xa2e31c8002804b 0x2c9c1b283750449 0x94266828b13e2 0x31c28885470572) (w 0x2d0412980950972 0x23d2001c3990006 0x1b9a012c5090112 0x137c07d80f507da)) (q (w 0x12e45a084cb0ede 0x31e31c8350812b 0x2c0a112c2ff1935 0x18e45f58b5f08f6) (w 0xa2e1128afa84a7 0xae61df8acb134d 0xb0600f801b0d75 0x9a41318bdf0cdd))) (q (q (w 0x322c3c0426385b2 0x1e04148803c84d3 0xbfc112831515f6 0xb4607b80030972) (w 0xb7621684310ae5 0xba600a801f0f11 0xa2a184c3a70519 0x4ac59b428b8972)) (q (w 0xe3c35e83b90dce 0x2c7c6028742861f 0x2054187c30f06a3 0xd5432286b6878b) (w 0xe3c1c583ad0e86 0x1dac38381010d7a 0xbc2b1856719f2 0x26c023445f83a2)))) (q (q (q (w 0x832268c217090f 0x322c39584d98ba6 0x117433d8cf9062a 0x204c1b886b70d66) (w 0xeec15b83b68b9f 0x18a61b8835186a2 0xbc592830f105a 0x1aa647484b90992)) (q (w 0x167467c876b148a 0x2c942b1856708aa 0x117a2cec4b90992 0x16e441646b58516) (w 0x1adc1d688de8d77 0x2c9466486f593d2 0x12e4264845d005e 0x1dac22f83c48df3))) (q (q (w 0xbc2b1856719f2 0xeb466488de878b 0x27a42d386b703a2 0xf161e2845508ba) (w 0xc341a3833f1292 0x12e4264802f164a 0x165c34986dc8df7 0x29141e288148dff)) (q (w 0x13240178b250006 0xc3a1e2c8e90972 0x31c15c471388be 0x12e4264802f01e2) (w 0x13443ca42b991d2 0x1eb40988137010e 0x7440e98cbf0e12 0x23a407882b90396)))))) (q (q (q (q (q (w 0xae625c84c90796 0x13240178b25061d 0xae422f88e90972 0x158c2b38cf90ed6) (w 0x23a425c84c9164a 0x213a15cc30d078a 0x117437a445f8d1a 0x117c268c4b90992)) (q (w 0x169c0e58cbf024e 0x3c415c83cd08aa 0xf1425c84c911d2 0xc5215cca3d061a) (w 0x1acc10683c58cf6 0x1aec1b886390c82 0x1cac35ac6b5105a 0x158c2b38cf9087a))) (q (q (w 0x12e42648b25005e 0x1aec2dc86f88deb 0x169c0e886f508ba 0x132447482b90b3a) (w 0x158459880030972 0xc37d42b98dfe 0x1ad4354459d91d2 0x33e421e876b0e56)) (q (w 0x2c942b185670006 0x23a425c84c9005e 0xec416846a98b3a 0x74437c828b007a) (w 0x115422e85a70d76 0x159c2ce86a9079a 0x12e42648b250ac6 0x1c4a01ec2b911d2)))) (q (q (q (w 0x158c2b38cf90ed6 0x1a3445742d1805e 0x2c9418682d1079a 0x16e2168c4b90992) (w 0xb44421828b16c2 0x1324474803d10b2 0x159c2b18b250972 0x2545518544807b)) (q (w 0x75c45b87e101ea 0x4e44578cbf12ce 0xcfc15c882b0d1a 0x23a40788003061a) (w 0x158c59284b90992 0x1f0204ac03d0ace 0x4e43148c5703a6 0xf407882b91086))) (q (q (w 0x23a401780950b9e 0xc25c84c9164a 0x1dac22e85b88517 0xd0415c828b1086) (w 0xbc01e80950b9e 0x158c47484c9164a 0xf600184b90ace 0x23a407880c708bd)) (q (w 0xc21a881e812b 0xae60e58cbe8517 0xddc37683510516 0x49c06f8cc90256) (w 0x3c4186847f09be 0x23a425c84c9005e 0x1bac1c7832c8517 0x40465e870500aa))))) (q (q (q (q (w 0x10d63a2877085a3 0x1a0c1c785cb0bd2 0xb4407086bd1972 0x33341bb8cc909be) (w 0x2d7c28d8beb0cae 0x2c7c04a828b05a3 0xbc1868005007a 0x25647484b90992)) (q (w 0xc3a145c1df03e5 0x15cc26887850eea 0xbc35b83771992 0x132422e8431085a) (w 0x10b622f830f8972 0x13241e6830d000a 0x23a401e80950972 0x7344d187a8812b))) (q (q (w 0x4ac1bb86ed06a2 0x137c09380df1992 0xbc078800308fe 0xb4447484b90992) (w 0xc4a48347103e 0xbc1868005007a 0x25447484b90992 0xf342164095963e)) (q (w 0xc34002803d012a 0x25625c84c911d2 0x17742f6861b10a1 0x2d7c427847f090a) (w 0x19dc18a81f90ba6 0x18dc35986570cf6 0x205441686bb06e2 0xf2c002803d0006)))) (q (q (q (w 0x10b625c80950992 0x322c18a85d30f01 0x89417f85b906e2 0x12e426484cb01ee) (w 0x1eac043844e8863 0xddc3768351039a 0x37c664812b03be 0x12e423f84df024e)) (q (w 0xb44001881301e2 0xc2168431106e 0x13240178005007a 0x25458f84b90996) (w 0x1aec2dc830e85a3 0x1401e82d108ba 0x12e404a84c90996 0xb4628487e2812b))) (q (q (w 0xc543c082910769 0x137c09382d0861f 0xd841b6874286a3 0x113e1bb87c6885b) (w 0xcfc47480f1018d 0x28f4457445f812a 0x117e04a868d08be 0x1aca268c1e503e5)) (q (w 0xdc42e9851b878a 0x167640985458b72 0x7cc0f28ab912ed 0x16741a08545106e) (w 0x177430c88228a8b 0x11fc24281f90bda 0x19ec33b8b5f062a 0x18dc22e86b30cae))))))) (q (q (q (q (q (q (w 0x204c41085b906e2 0x117c2a283cb164a 0x23a407884b90992 0x1676001803d012a) (w 0xd0422f8a451085 0x8322cec0950b3a 0x19ec6458315052e 0x16e41b8845d0d66)) (q (w 0xbc22f85450b3a 0x12e447480f10992 0xf604a803d0006 0x256452891f15fd) (w 0x71a14bc5c50bb1 0xe9c618445f892e 0x16761d386d28a8b 0x49c0aa880b09bd))) (q (q (w 0x189416881f302ab 0x15143b945cf811a 0x75c0ef87d48a8b 0x75c0ee87a28bb3) (w 0x18a60eb87c68bd3 0x6b2354c5390079 0x4540f946b585ea 0x14442a18b5e8d77)) (q (w 0x1aa4002803d0deb 0x1bee65f881e8df3 0x21ac37fc0830f11 0x1c2628485bb02ba) (w 0x1c4e008816f02e6 0x14a42b080030fca 0x104c23f8a13024e 0x176400181150df6)))) (q (q (q (w 0x1bee23f8a13024e 0x8403a893111e9 0xa2c38cc1090232 0x1bec3e387d5068e) (w 0x11fc0018a13024e 0xa2e354803d0df2 0x1d437cc50911e9 0xf42a3828a8df7)) (q (w 0x1ca631c85da8517 0x88411e85f31139 0xe9423f8485066a 0x14442a1886316be) (w 0x207c145833f007a 0x57a2f9c6a90006 0x7942848bd9157a 0xcfc00187c7022a))) (q (q (w 0x2d7c23f8a128e5b 0x8dc1c088c7077a 0x60419a81270286 0x14441d289130292) (w 0xf42a3872d0a86 0x49c5094181867e 0x1f345af891308fe 0x150c19f85110302)) (q (w 0x17cc354803d0a8e 0x14240b041818516 0x7cc409428b811a 0x151c3e481e50006) (w 0x17ce01e8539106e 0x44c08381370f3d 0x1aa601e85470f92 0x1aa4396c50902c5))))) (q (q (q (q (w 0x41c089879f00ea 0x79400188130be6 0x14e441b85470f92 0xcc22f9c181007a) (w 0x20bc28884b9024e 0xcc601e85390a86 0x794354c2d11025 0x14e441b85470f92)) (q (w 0x6041988003007a 0x2c40c78cce8e63 0x20e413182f50f56 0x2d7c1298485035a) (w 0xf2c41b882f0ac2 0x44c0ab84cd0f3e 0xcc439880f1020e 0x20dc3e481e50be6))) (q (q (w 0x12e429c85470a86 0x604409803d0a22 0x1d439641818006 0x41c0898abf0f3e) (w 0x1e720c7c1e50682 0x1bd2131c1070226 0xcc601e853910c6 0x2f740d682ed0419)) (q (w 0xc5407f86df0e4e 0xbfc094885d0dca 0xdc40018863044a 0x12e423f84df0a72) (w 0x17cc560884c8be7 0xc29c881f0662 0x832198c181007a 0x165c2ec45f38e4e)))) (q (q (q (w 0x1cb607882d08deb 0x214442786190bb9 0x1ac42f686370ba6 0xf2c33d867f03f2) (w 0x1cb426683170636 0x11fc24284df024e 0x165c28884b916be 0x205419886f50012)) (q (w 0xdc401e85430006 0x3c4384472d8302 0x1c22398c5290ac2 0x1b9402487890226) (w 0x5bc0b98731099a 0x14a42b083a50386 0x49c4e481270012 0x12e45af847f09be))) (q (q (w 0x242cb85110006 0x150c39683310dea 0x1bd60c08371007a 0x1ea4384c509187d) (w 0x252c52287ca8e5b 0xf42a386f50006 0x94c5e181ac8deb 0x11fc26f812906e2)) (q (w 0xf42a1851116be 0x89417f831f000a 0xcc42cb86f50972 0x27c20c0c0030302) (w 0xe6c146425396b6 0x25cc0b143318742 0xe6e48f8995011a 0x20ac42c81e50682)))))) (q (q (q (q (q (w 0x1f8429c88a50006 0xe860c0803d0a8e 0xc41583470d75 0x22942a387e103ca) (w 0x1aee0c0803d0a72 0x217423f80f106a1 0x1aec421837116be 0x22943f083a103ca)) (q (w 0x12e429c85470a86 0xc415803d0a22 0x1c3a01ec18110f2 0x2c9426d802f00a6) (w 0x232c47480df0992 0x60601e85390972 0x136c0298b3f11d1 0x132a1a8c8cb0972))) (q (q (w 0xa7a102c4b9040a 0xdb431e820705da 0x25c34186a70e7e 0xbfc3808bbf0b8a) (w 0x1b9c4cf8cd3087a 0x2bec22a847906a2 0x7440e980df005e 0x23a42d084c9040a)) (q (w 0x136c02980090b46 0x274204bc8cb0972 0x6c010420583ae 0x277214fc015003e) (w 0x14e404b435183a6 0x226a22ac03d0743 0x1a9e41b863d8d1a 0x2d7235dc16f0021)))) (q (q (q (w 0x1bd61e786e7147e 0x11a422080790849 0xacc0cf864702de 0x1e631285dd08e6) (w 0x109625c8adb0995 0xe3c0c182b5064d 0x267c322873f084a 0x1adc359845d0cf6)) (q (w 0x6f407d83770dce 0x132c2648b1f01be 0x12e426d80530012 0x8143ea41839196) (w 0x4544cd41bd903e 0x151c2ec80030f8e 0x191e093828a884b 0x109432381150e31))) (q (q (w 0x1c4a212c547024e 0x1f943e381150b0a 0x6f42ec8425068e 0x14a446581270006) (w 0xa2a0dec1830a8e 0x204c4a4882d031e 0x1d40b7879e831f 0x1fa40ad80110102)) (q (w 0x44c37d879e8023 0x460f28011020e 0x1f240f280030d51 0x189441c44258a8e) (w 0x13341e584270dea 0x1094078815702b2 0x63c09485850022 0x6f440988370f92))))) (q (q (q (q (w 0x14c0c185290a8e 0x232c09384db07ce 0x4600480030972 0x60e2c5859319c9) (w 0x4622a803d0021 0xc435885d31165 0xc6c266867b0606 0x8b20c7c4b9062e)) (q (w 0x1bc14c82910192 0x94c23c84830f02 0x10c418a86e516ba 0x1bdc3908b3f05fe) (w 0x37c07f86e30dce 0x12e45558371031e 0xdb4103831480df 0x24001806e8193))) (q (q (w 0xe3c4d8406f80a6 0xba20c7c6591976 0x1bc26d41bd8036 0x12e422a80111196) (w 0x14ec3f04011807a 0x8b648f8c1280df 0x14ec0ad81d70fc1 0x20ac04a808d012e)) (q (w 0xf446581270006 0xd1c07880978022 0x94e00880031056 0x25c29d81150fc1) (w 0xc4158347012a 0x4401e88cb024e 0x25612984b90996 0x20ac16883a11149)))) (q (q (q (w 0x75c07881270006 0x3f43f0803d1196 0x25e00880951086 0x94e1c782e10771) (w 0x1f843e082f51021 0x8b40e581e503d2 0x21641a08181114a 0x232c09380031056)) (q (w 0x4401e80951086 0x4404a88430c76 0xaec1194011812e 0x1e5c3108914807b) (w 0x25e0538014812b 0x60603a813702b5 0x2fba116c1310d75 0x142414cc15f17e6))) (q (q (w 0x15a440f82e983be 0x3122212c0030022 0x11560ef84318a12 0x1e2409b85091881) (w 0x77c21281090232 0xc0088569103e 0x1cdc3b383f0884b 0xaf402a84838466)) (q (w 0x137c668832d0bd6 0x441c8856f0972 0x8b43e346478006 0x1f944748a550a52) (w 0x14a411646a98006 0x3ec01787c70992 0xc3f284b90d52 0x32e28480ca8d53))))))))) (q (q (q (q (q (q (q (q (w 0x1bc401186a90f12 0x77c2b088171356 0xc0088569103e 0x14a4627872c8d53) (w 0x3c408a88e90f8e 0x191c093812b0d52 0x10944a483910d7a 0x15842b4881f03be)) (q (w 0xba2212c0030022 0xaf424142e99292 0x1b1c4ff84810bd6 0x136c02980030722) (w 0x120e00888cb0972 0x42408c84550f11 0x120c4a4881505d2 0xc21283a1103e))) (q (q (w 0x1a0c070830a85d3 0x269c58f89bf0b96 0x1dac34e802f098e 0xe8632986c28617) (w 0x1a744f484b90615 0x10960f9884c8617 0x270a22ac1f30d4d 0xfc2070c00701c2)) (q (w 0x404000802d052e 0x137c1a3845501c2 0x15bc3a487610d3a 0x15a42ec856d0012) (w 0x4b4000810081c3 0x13242a380e101be 0x15b417484b90616 0x1c3434e89e90ade)))) (q (q (q (w 0x4400489ab0e2e 0x109409c8cbe81c3 0x8b2080c5d9068e 0x2954080422d803a) (w 0xba4008856901c2 0x1f2c218802081c3 0xd1c52a85d90faa 0xa5e04686f88203)) (q (w 0x464080430b8f3a 0x38407881150212 0x38617480110ad2 0x3ee07d85d9197d) (w 0xeda080c28b1135 0x40410c835f0572 0x10f429984c9079a 0x12e407d86f11992))) (q (q (w 0x4ac0938009068e 0xf3c346810081f7 0x133422d843d0de2 0x15a425c80fb11d2) (w 0xe4435e82e9068e 0x384323812b024e 0x442b6856f0012 0x1d437c863c81f7)) (q (w 0x1bc41e783470616 0x23a4266845b087a 0x3ec07881090232 0x191c35e81270256) (w 0x15bc00480e10722 0x4425c85690ada 0x2d745ba40e185d2 0x23240968393128e))))) (q (q (q (q (w 0x14c1e08b530d3a 0x4446584b909b6 0x232c25c84cd01be 0x12e426d8bb50902) (w 0x40607080fb8022 0x4b606f84c716e9 0x179c34180e506a5 0x4b447485311a0a)) (q (w 0x2ed44f483930902 0xf045a9869d1192 0x232c25c84db00a6 0x38408080e58022) (w 0x4b63518a588203 0x38607084830201 0xc40989491201 0x442b48837105a))) (q (q (w 0x39407d810181c2 0x14a443840e58202 0x77c16880f111d2 0x191c41b81270a12) (w 0x39424185610ad2 0xc34980e11026 0x56a070c0110d72 0x39607880fd0bb2)) (q (w 0x3ee36186670769 0xdc435889d51aba 0x15bc3b581018d3a 0x4407080090ada) (w 0x86625c84c90a86 0xed2145c3411201 0x40407042b99646 0x15bc34e89e90ed6)))) (q (q (q (w 0x8641df80110ada 0xa6c01884d88433 0xba61b886b10636 0x2d72185c6530cdd) (w 0x132407b80ff0dce 0x1cac1744353899a 0xd4c34e84c716ba 0x136c0298bb50902)) (q (w 0x3372174c4b90012 0x30d458c80f701fe 0xafc17489890996 0x232c26d8bb500a6) (w 0x12e434e88c90012 0x86407080110006 0x33d410f826a8023 0x8660f282d081c3))) (q (q (w 0x4431686311859 0x15a4480889e85d3 0x209431686310d82 0xba4429833f0006) (w 0x22c2174c011107a 0x18b4110823d0bde 0xc41284330c5e 0x214c19f82e9117a)) (q (w 0xeca174c011107a 0x4542e7435396d6 0x22fc0ed83cf1152 0x1a0c183886f0876) (w 0x12e426f862f0c62 0x13421d9c3cb113e 0xecc1a943cd822a 0x1abc2a385390fb6)))))) (q (q (q (q (q (w 0x20f400188250c56 0xd4e008863105d2 0x1f6c44f81150431 0x18ac35785470a72) (w 0xd4c1d9c1270c62 0x4441e8003104a 0x1ac41d58ad886a7 0xcb400886310c56)) (q (w 0xd4c09584df00aa 0x232a174c4b905d2 0x209441e82e90766 0x4447080030022) (w 0x4609c841e8007 0xba60a4814310ed 0x17ea1a9c331066d 0x141c48843b394da))) (q (q (w 0x57a20fc6d7079f 0x11a212c1e50a16 0x11562ee843b88e6 0x9c2240c53919c5) (w 0x15a446544838c4e 0x125e24b81c489a3 0x304a052c0a50339 0x1a3445644d98a1a)) (q (w 0x4c409b88768a67 0x173e5a087148b97 0x25da155c2ab0519 0x14e42e588c706be) (w 0x7e458a45e79146 0x81400185e68bd7 0xddc35b4205879a 0x18e4317c5470bcf)))) (q (q (q (w 0x81600182050fbe 0x1fc231ec5830fe1 0xc29946478b16 0x192c53c4205840a) (w 0x199e09887948a67 0x1a9e03a813711e9 0x1e2a155c3810555 0x1aee0af86a98262)) (q (w 0xe0418e46e38302 0xf9421546e5822a 0xf965d5843f0912 0xc2a102c6890409) (w 0x15466946f19646 0x1bde1c988c88deb 0x8be327822f0bdd 0x1e7a37cc63f1a25))) (q (q (w 0x155c00f46fb8262 0x44c3e447018a9e 0x342409b879f182a 0x210c0ef82971482) (w 0x9c214bc08d083e 0x100c00780631062 0xf2c21584270912 0x189c25c84d50992)) (q (w 0x19b2386c0031082 0x13241e5842b0936 0x18e43868bfb0c92 0x189c29c84b91072) (w 0x20dc34280031082 0x2104495808d052e 0x1eaa102c2050006 0x1e7a14bc4b51186))))) (q (q (q (q (w 0x1b0a386ca7d1a12 0x1a744ef42bd857a 0x19d423e866e8e1f 0xc49082048e27) (w 0x197c36a42058496 0x191e2c986468e33 0x58a15cc3930571 0x2340f289950b96)) (q (w 0x812396c59711f6 0x1cb43ef47319846 0xc25c82051556 0x16e426383168e73) (w 0x18e41b8873d97ba 0x293410c474185fe 0x8143a089508ea7 0x27ac50c475f8006))) (q (q (w 0x1d7c39c476586e2 0xc2a39cc003115a 0x1d041cd478385c2 0x1a7455587e103ca) (w 0x165c10284b90e62 0x2ee4102439b8dae 0x1cc43a088588e63 0x1b5c102839b0686)) (q (w 0x10ac24484028737 0xe6c39c4731884e 0x23d403a878a8737 0x26543718139020e) (w 0x30543eb850b03ca 0x1aa2371c6d7115e 0x10940c0850b132a 0x1f5c18b81db01e2)))) (q (q (q (w 0x1b8c42782ff149e 0x22bc34e820506e2 0x1ce41cd834b0dae 0x1b8e35c86d88737) (w 0x189410d83df0bb9 0x1b8c52288c08e73 0x1ce2371c3410006 0x10ee10d83df0876)) (q (w 0x3c404687858b96 0x215c17f8371062e 0xe6c00186e3040a 0x1f7c1b887528f0f) (w 0x215c3c382ff1472 0x1b8e10280030dc6 0xe6a3a9c03112c1 0x1f7a1cdc6e30d0a))) (q (q (w 0x86607880fd0432 0x1e42333c1370ccd 0x16e2371c1370262 0xdc460e83150ba6) (w 0x1bd23c3c2ff0a72 0x137c465832b08fe 0xe6c36e46f58972 0x21343a0889a8f7b)) (q (w 0x1f360788a4a8e83 0x8123edc2ff0de9 0x1f343eb47e39372 0x213c17f8a39144a) (w 0x8141b885390fc6 0xe6c09c87410f9b 0x27923a0c2050f7a 0xe6c36d480b8a72))))))) (q (q (q (q (q (q (w 0x209e1a589129023 0x28e42ec88fb1825 0x814001884d05fe 0x21be0e98a0c9063) (w 0x204441387cd1061 0x1ef41cd834b0e82 0x1d064f58a7e8737 0xe6a072c06701c9)) (q (w 0x31b21cdc7bd0d0a 0xb0c12447bd83ae 0x1f36139826f0493 0x14e412583ed04d1) (w 0x204610280f705fe 0x289407f80f70fb5 0x137a3edc53906e2 0xdc451284b91022))) (q (q (w 0x9a2408c2050a72 0x92c40882698256 0xdc451280f705fe 0x306a408c2050a72) (w 0x124c21148278c36 0x150c29887148927 0xd0448088a29063 0x1e1445648718006)) (q (w 0x1cb404681510ebe 0x12e41028aab0fbe 0xc5a0a8c0031146 0x215c17f81510432) (w 0x8141b888a310e2 0x1f8c45641518006 0x172c51280f10876 0x23429c820506e2)))) (q (q (q (w 0x1ffc46042198006 0x1e1c102472d86e2 0x204413487da8ebf 0xbfc51280f70ebe) (w 0x86439689c910ae 0x21d412581510a72 0x546102800306e2 0x31ca10cc6371431)) (q (w 0x5cc0cf42698b0a 0x1e161d2896a8ebf 0x5441cd834b1239 0x2454208827082a3) (w 0xfa4673439b847a 0x8c466e43ed87da 0x1f6e25286728f0f 0xc6445980310999))) (q (q (w 0x133648988c08633 0x1f8e17c82f70519 0x16923ffcd450419 0xe3c66e4811893a) (w 0xbd45f348718716 0xabe1c582ae90f3 0x1702443c2ff1471 0x3f43f048ab8a16)) (q (w 0x231e0ff88d89167 0x342a225c12b0895 0x62c3f648cf8722 0x2e605c828c8317) (w 0x56a469c0831a45 0x1dc43b48d980ee 0x23a602f85fe91bf 0x1f1a480c61717c5))))) (q (q (q (q (w 0x185c3f2491d8c2e 0x24c6308889a923f 0x204a4a3c08d12ad 0x185c41149518c2e) (w 0x256e248842292af 0x229a1d9c3b30bfd 0x20c46f49618c16 0x2d224b3c16f11bf)) (q (w 0x74c03649738c12 0x1b041c68a6e80db 0xe7c18446c18d8a 0xe7e25580d48613) (w 0x58a4c2c1d10775 0x10b24cdc3450272 0xd14556499f8dda 0x26ae2c581bc934f))) (q (q (w 0x78c53e8abf02c5 0x272618087149387 0x5aa4e8c1e51551 0xcc44b5451d8a3a) (w 0x1de6326877893bb 0xe9409c845f1401 0x27960fd831488bf 0x1fba4fec3ad0b45)) (q (w 0x13d453047ef822e 0x28062798be093ff 0x26ca333c1390ccd 0x164c52b49b38c12) (w 0x28fe2798d2a941b 0xf321ccc6170731 0x7a438443cd868e 0x13661a584d88e13)))) (q (q (q (w 0x2e8a527c60f1a2d 0x2467b4a578012 0x10de183843694c3 0xe6a21dc0850875) (w 0x18ac37c439b8c42 0xfb61e083ec8df3 0x5523bcc62d0ef1 0x10ec03c415382a6)) (q (w 0x55600486f480f3 0x10da1e0c3c1117d 0xdf467e44378982 0x8b6083822c8deb) (w 0x2aa2063c611018d 0x77c5e848bf8396 0x7b61a581ec94d7 0x292c26c813704c5))) (q (q (w 0x15e431e4a7783ae 0x12bc25480148c7b 0x164c32d8aa694f3 0x295e0138a56950b) (w 0x196254ec60d04a1 0x5cc0e147578eae 0x2aa62c08bce954f 0x203415586470b39)) (q (w 0x164c1d387188b3b 0x28405b839e8e33 0x2ab65e688dc873f 0x208a542c3f51509) (w 0x2aee65588210c0e 0x22da55ec4a918cd 0x136a560c8af0c0e 0x181c40145e18bc2)))))) (q (q (q (q (q (w 0x18444b04acd9002 0x2b3e30887d692c3 0x2b6611e839d0669 0xa56dc6111001) (w 0x182c41d4ae18c22 0x1bee09b86fa95c7 0x8d2574c12718e9 0x12b42dd4235809a)) (q (w 0x2bbe0398b7695db 0xce257fc65b0da9 0xfec5774b0383ee 0xb6c5bd4aef8486) (w 0xd4e5818352961f 0x71a58cc68b0fad 0x2c962c18b1b816e 0x2dc0e3848b01b1))) (q (q (w 0x2cde162828c964f 0x357259fc6871091 0xdcc3a14b4985da 0x2d241dd436386c6) (w 0x1a8c28f4373876e 0x1d0a28fc56d097e 0xc5a1b3c36706f2 0x192430043018602)) (q (w 0xde627087e707ce 0x13fc1ed84b50855 0x43e0878a1e8fcf 0xeea50fc4ad0439) (w 0x2d261b6831b0522 0x158c0c78ad30ce1 0x1e6c18f80050ace 0xcac02a84e0831f)))) (q (q (q (w 0x13fc5ca44e18256 0x2d76345884e8ce3 0x7ec0f54b618402 0xe345bc4b6b8402) (w 0x2daa5b8c3bb076e 0x2dae18f800505fe 0x3525bac175003d 0x137201fc03f0072)) (q (w 0x1c140814b93897e 0x349236fc0090dbe 0x130426e4b958982 0x26c25a5c6df1696) (w 0x1ea25cec3970446 0x1eda5d1c2f105ea 0x2c406a4bbb90da 0x1194246801a9787))) (q (q (w 0x2c060958b00979f 0xca436284d704f1 0x1bb41ca86a516da 0x9e617f8b01118e) (w 0xe1e3e283870635 0xd9c07980f90dd9 0xc6c1818b2c86cf 0xbfc115832a89af)) (q (w 0x6fc2ca81c68d4b 0xa4a2cac0b5164e 0xe543a142938456 0x8045998292918f) (w 0x14fe29f85a68527 0x28be4b9824d145d 0x942593c3891a15 0x2e5436f4235846a))))) (q (q (q (q (w 0xbee15182fa965b 0x2db628180890855 0x295a5e8c22b19d9 0x293c0da82511972) (w 0xafc3a74a578456 0xedc17682ae97a7 0x128429f4bdf8776 0x264c26b87c48a7f)) (q (w 0x1c40ad44d78402 0x19341f488f68f8b 0x2fbe08b84d297c7 0x2fde25884ab0379) (w 0x14be2b1852f0b45 0x33fa609c24300c9 0x61442e4c1f87b6 0x94c1b14187830e))) (q (q (w 0x5821b1c76b17be 0x30923fac4d30fea 0x4a41404bdf8a06 0x30861c5873a8503) (w 0x1cda612c53f06c5 0x182c3ec47378ece 0x2fbe2818bee9863 0x1cfc37682811781)) (q (w 0x30fa5e0c38b055e 0x1c45db4c3f83ce 0x311606f86de976f 0x311e67883671325) (w 0x313e0e881d30f45 0x315e41583911029 0xc5262fc34502bd 0x1ccc104873b06c2)))) (q (q (q (w 0x4ac064823319b2 0xbfc4d886bd0652 0x319e291855a8467 0x6940ce84670b66) (w 0x50448c45b381b6 0x1116041844498db 0x312a639c5390d65 0x16445f04c4b8282)) (q (w 0x224c42988bd09f6 0x21841c486c29907 0x290a642c62d0c62 0xe644a74c9383a6) (w 0x1b1a4a7c853190a 0xccc27383890ac2 0x21861a28860990b 0x21841c4862d0d8d))) (q (q (w 0x218627e8141143a 0x214c430894f1171 0x21864cc84ca90a7 0x214e44988531905) (w 0x26124a7c61d0bf1 0x9c128498585e2 0x28761118b289333 0x2ca617f8b6b0629)) (q (w 0x316a576c58315d9 0x29d44404c5b85e2 0xce444582210d0a 0x4e438888831226) (w 0x184c33749138686 0x73459e4a758c72 0x325e16983a89907 0x15ec27a83f309c5)))))))) (q (q (q (q (q (q (w 0x328e07e885c993f 0x1e024fcc55113f1 0x3352655c6410c72 0x1cfa65bc37506ca) (w 0x1eaa65ecc05163e 0x4c43d04cbf8112 0x57c5f980890106 0xdec4f24cc182ca)) (q (w 0x2cb65968b4a93cb 0x3ba5a5c52d0879 0xf242714ccb828e 0x3346347878e999f) (w 0x2402521ca430f41 0x128456a4cd387ae 0x2b5634988f88943 0x33663428c0d1101))) (q (q (w 0x3376350869f0df1 0x20cc4898cd91035 0x187c60d49138d12 0x8642ee4c1b8686) (w 0xc6c18b81f90cf6 0x7dc2ff421986e2 0xb0266cc7f907ee 0x94266fc58d0b0e)) (q (w 0x33960fe8973052a 0x2002673c1f70c01 0x1e7c674cc0d0d0a 0x1f3404382fc99db) (w 0x7d400c827f04d6 0x2c0a677c28303ee 0x743ca83450cce 0x33ba581c0190026)))) (q (q (q (w 0x177c677c34b0c4e 0x33c64068b03063e 0xe446788d0b0f11 0x64344879f1606) (w 0x2c0e406801d0026 0x74406868919d9 0x1f92676c0190026 0x177c18f8ced19de)) (q (w 0x1e143ca4ced901a 0x2034581879119da 0x2c0e00e80130032 0x33b61a5861f128d) (w 0x200c6768ce90f11 0x2034344879f1606 0x203600c8013003a 0x25ba581c33f12dd))) (q (q (w 0x12cc643496f8682 0x33a634787e8990f 0x74009878f06e2 0x199c19d4ced8032) (w 0x33be1c483910f2a 0x15c2678c42f0f21 0xbc453a48ff91fe 0x18843c5878919e7)) (q (w 0x64009801d0c32 0x126c60787e499eb 0x19bc33683cb05e2 0x1a2c3c5863913e2) (w 0xc3c78ced0a06 0x4c00e8cf519b2 0x1a2c56d466d8032 0x64009801d0f1e))))) (q (q (q (q (w 0x746774adb8cda 0x303e0fb80190026 0xd1c16c8d510f3d 0x247c046894704da) (w 0x7d400c8013003a 0x200c336860303ee 0x268c0c787fc99df 0x4a40788afb1956)) (q (w 0xbfc18b8225024e 0x1e7c26f84db06e2 0xf9c16c82fd0f2a 0x17fc1368341068e) (w 0x247c125808d128e 0x2b6c25c8cef181e 0x9fc336860319b2 0x1fcc14181f703ea))) (q (q (w 0x64009801d100e 0x339a0c7c6491006 0x29fc3c541f587ee 0x134c29486b684db) (w 0x18e43f485c704ff 0x1e243c78ced181a 0x101c20780030f16 0x180430186190c42)) (q (w 0x63c0fa87f90bf6 0x4c00e81f71006 0x1a2c136418f8032 0x4743cf83170cf6) (w 0x64009801d01e2 0x2f7431186b683eb 0x1e7c345878b0c72 0x33b428181f50d1e)))) (q (q (q (w 0x7430180030f1e 0x1e7a0fac0190026 0x1acc33d868f1326 0x134c04685290f12) (w 0x33b428184d50e62 0x177c345878b098a 0x4c00e8019031e 0x1e541a0894684db)) (q (w 0x7410082ff0fca 0x2d3217ec0190026 0x2b3413683cb0c72 0x63c2ef868b0f16) (w 0x7d400c8013003a 0x101e305800284db 0x9b60c7826d0fee 0x2344a381590e61))) (q (q (w 0x256430783cb0fca 0x13542ef80190006 0xbf418d415981e2 0x1a2c3cf878b062e) (w 0x5643c78ced0b8e 0x63c0fa826d01e2 0x203400c8013003a 0xf2c2e9827e82b3)) (q (w 0x345e2874a83eb 0x2d6c28980e30986 0x362e288070fe6 0x190c006898919e1) (w 0x269410481f513e2 0x33b43c784f305fe 0x7400987930c0e 0xbc133400d8032)))))) (q (q (q (q (q (w 0x26cc4c98b5912c6 0x13a43c483b507ce 0x2d9c0a0896f0712 0x1fcc0fb800d0f2a) (w 0x33b43c784f3100e 0x7400987930c0e 0x25bc3f2400d8032 0x217418d87950402)) (q (w 0x82600c8013003a 0x33b410480f10019 0x6400e80130f26 0x1a2c400400d831e) (w 0x4c00e878f001a 0x743c78ce90032 0x1e42006c0190026 0x7427d82651286))) (q (q (w 0x1e540c780190026 0x64009801d0f26 0x1fa4581880d02b2 0x7400981590f26) (w 0xdc464e42098032 0x7dc5b3838904cf 0x64009896f0f12 0x740098793003a)) (q (w 0x163422841f78032 0x2c9c3ca426d8b0e 0x9fe00c8013003a 0x25b42c88a710391) (w 0x177c14489c10f22 0x6400e80130f26 0x7dc3ca827f0456 0x110c00e80190026)))) (q (q (q (w 0x640098789031e 0x155c48341c9803a 0x3dc07f853684ff 0x13ec27342fd85fe) (w 0xea2221c13b081f 0x8240fb8289144e 0x740ac87930506 0x1c52144c0190026)) (q (w 0x1a8c2f6845188fe 0x23743258bed0cee 0x130e40387f30722 0x130c289caf10f21) (w 0x21741b0836d0cc2 0x114c21f85df0506 0x1e5417f860b177e 0x130e00e80190026))) (q (q (w 0x8c433089c10a25 0x4c00e842d0dda 0x201c3f982830032 0xcaa141c43f0bbe) (w 0x1b9c10682311546 0x201c3f9873f0e56 0x72c4b68a5e8a27 0x7400987930776)) (q (w 0x8c417e45c78032 0xa44289838b1362 0x26940e4824b0fe6 0x130c07b80ff0506) (w 0x63c14482ff177e 0x7dc3ca800d0f26 0x4c40681590412 0x7242e3801d0032))))) (q (q (q (q (w 0x3dc07f828301e2 0x3417f8bbf0986 0x8240fb87950512 0x20340c781590f26) (w 0x3600c8013003a 0xe443c8826d081d 0x63e00c8013003a 0x740ac84fb0f25)) (q (w 0xd320e4c0190026 0x3134118c15f14be 0x63c1db81cb0392 0xc343c9869312da) (w 0x8240fb8795001a 0x4c00e880d02b2 0x3dc143400d8032 0x8241b8800c8027))) (q (q (w 0x6625e84ca801b 0x17b20acc55314f5 0x2e920c7c5ef177a 0x1a2c3c741c98a5a) (w 0x8262aa84d283ef 0x16f2136c57d09dd 0x181454f428388ce 0xa262a685bc850f)) (q (w 0x103e2a389f314b5 0x1a741c889d71901 0x13dc09d895c8987 0x171e3468b468a27) (w 0x1e5a2e9c63f0d5d 0xf24301860b0bfe 0xbc44d64601801a 0xf2409d84e88c47)))) (q (q (q (w 0x198a330c4fb001a 0xb3e2ff85f9059e 0x9122e3c6110b8d 0x2840ce466d8c3a) (w 0x1d2e3428b468d47 0x21dc30b800303ed 0x111c3308b7d0d0a 0x7de006844d0882)) (q (w 0x7de0fb8c0d0f15 0x27541bd82070789 0x3c41b887408f2f 0x1a2c3c5850309a6) (w 0x1e2a3a0c00d078e 0x1d04294868b136e 0x156c12d80788e83 0x3c428481d706b6))) (q (w 0xcac65c81270632 0xbfc51c8c9b053e 0x180404a82210f2a 0x1a1443b81510c16) (w 0xf241e383bd168e 0x1e3c25c81f70f12 0x1134330874116fa 0x1e600684470882))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,1491011),(4,67),(5,98967322140813),(6,163),(8,1013428675763691668),(9,14647097636781151133702),(10,119860593524869),(12,50583239294995),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(18,123707407384721),(26,972878685320429701),(29,8117414157133615939717),(30,10847144917140509089798),(31,7674732831760427630725),(46,113260906021007),(54,9740317738225044078596),(55,9371648620262064889941),(60,8006544527211679744053),(63,972890232742617221),(71,8523224517305122979973),(72,27808430067862573416587269),(75,981897979001675909),(76,9445881514501254799550),(82,56825896815999337094086789),(84,17614319690372888063741565640026431525),(86,4564057206446336809721012212007047),(87,5476443726140886613743508215889926),(92,837764099563708551),(97,468430992672546863),(99,6789217052029650509916),(100,55528894382125),(101,1013397887156125831),(112,574473093789347045242760929446),(114,55616122157887351930658825),(117,98531291680769657035685929),(125,572024230200721468),(128,222109872504885),(135,8117526762517664342163),(136,6612323053149434420283905973493782),(150,69825901346907),(151,10256777048639016419346),(162,8412683654553561759844),(169,8560172057443156287570),(170,252566065286988412263367589892),(172,9445746394417000456352),(179,140203303690447),(182,3837314625581896466439),(186,999920078253432979),(189,1013428675763691656),(192,828755250907349127),(193,1148541065248735328),(195,418865005472260125),(196,51131451678741),(197,2150098844208105591414070947512326),(199,98531513050719486512644174),(209,69825901404208),(214,57180980633648),(218,468430991934283783),(221,53331481591825),(222,981897982156013608),(228,7248552027),(245,1182075622925584638699248678375628351238979588),(246,1153058409375604905),(247,123709958054038),(248,53332018872340),(249,1013411082570825876),(250,65289853238753650522161189),(251,657599221733957673),(258,761165517469425716),(260,8302007727799953236116),(261,10773132750418941878276),(262,10773348923201055662084),(263,10773348927599370608644),(268,1044961020785106964),(270,981901280825409620),(271,1026919682631049348),(274,391858251249393671),(275,17614218290707897049534109230584750124),(278,999920074294010003),(279,468430992672481327),(280,614083549412727512119473520788),(281,17614340000019892293831591029203386408),(282,5963285945831363328468749115490313),(288,127005942538415),(290,8560329690579020873862),(291,1035923583082487942),(292,1035927981732978822),(297,3691372576),(300,972863841108107399),(302,8523710524),(303,2576140873485902440565880637571116),(304,12818833511),(305,1008892638194090080),(306,8523669559),(307,4161183785),(308,9445881507354093748381),(310,1148541614467752086),(316,172881056695237271456018378784256697712644),(317,1806001728584532012),(319,8302034751047588905117),(320,14647106643980540108804),(321,77379554490087315038904480),(323,572016533216993328),(324,77379554490088964776173728),(325,15100993705),(326,102266259734690),(329,3837386693622234521641),(331,68009788903053015204364340),(332,65288783476253002818551848),(341,9408654724793481052317),(343,1819512527802261548),(345,8744747577974843482260),(348,69827176136751),(350,572024227046481959),(352,981897982156111924),(356,139654017433777),(358,8191183131675536392342),(359,1144041864204763334),(360,1013402835629555860),(366,1576329145255452749),(371,3959857188),(372,1116993323036344440),(377,954842291477291049),(381,103915728519336),(382,212951378866001689299296362502),(384,32989308690452),(388,140200551743650),(389,572016533283668015),(391,2028404387190916764624879892971526),(392,6789217052028778020901),(393,32040223973969267557703684),(401,101167352037399),(408,105015642783906),(424,6510329873),(425,101167352086678),(426,32040223973969267557703701),(428,103915929829531),(430,104466222637213),(433,262470492037476332792990400541),(435,262463237855265752723526688774),(441,1819524075560075296),(444,8523143429417253658646),(448,851279847053607069),(451,4462664967279476049690038114787364),(460,8121049129),(461,8523373144340304363689),(462,1148522920622260386),(463,7637731257222756966536),(464,69827176153135),(473,1144041864204501158),(480,1947346557761475209648865485570052),(482,67623992074276),(483,887298196832829572),(484,896305396087570564),(486,123707206213789),(487,1153058408905506985),(488,1459212463857246212),(489,1459221259950268420),(492,999917878961954951),(498,70126110225840185325715588),(502,262474421489161483201370275844),(503,1468220762757849094),(504,1468229558850871302),(512,1044962121572753543),(513,1035945575865442438),(515,66527366406229),(516,1062975419496824969),(519,46733270949908),(521,1013409433303384212),(525,69825968529475),(527,1148554809278136489),(530,9187491959789122142356),(534,1819512527668027438),(535,17114521813),(536,1013411083510349959),(537,140200082071718),(538,32040297805993102333558828),(539,391843405895991315),(540,972885833756622981),(541,125905423990917),(542,15053020595190753755202),(544,923326993851793540),(545,1818839),(546,972894629849645189),(547,932334193106534532),(549,463918595878346759),(550,986377388634980484),(551,92369446215720),(552,2150170653798176453410861072367660),(554,70126147029229947958919301),(559,1148544363716337824),(561,279256165937225769),(565,3837138962656239214599),(567,108313439240333),(568,1121523314164293729),(569,1941645),(576,572010484829167648),(577,9187307307807158878344),(579,59243416400319521383055493),(583,1035950524204638342),(585,7969930302377627345032),(587,8818579617206003564698),(592,495453140394188877),(593,14610298722576773791788),(609,8523317303),(614,9150413823506755076216),(616,572010484829167638),(619,257522056647699677509469937670),(620,136900540366998),(624,423386197420032007),(629,999917878961684615),(631,1013431976379195542),(649,15101255878),(650,8188108845),(653,50581561843748),(654,1270067325613342747),(655,572007736318550042),(661,91817744195637),(663,436899197472735261),(665,572024779621326918),(667,212945636320753039272520499204),(671,53331481591837),(674,77380661294707545201705110),(677,2150173130585465956269840052797468),(686,123160135106716),(687,53332622876701),(714,42207532655818064223487422742362464392),(716,15101255815),(718,5192928282917045557590630790832248),(726,11878703136),(729,36059609722020470617676920475280834696),(732,7248511029),(739,8043708269822936555625),(741,136349576364152),(742,4501496501875354517541),(743,17614380564840006992585488338237374508),(745,8188035149),(748,10805313564),(752,4095650118955552137298),(755,7248511005),(756,10804756496),(757,743151119899566165),(761,14315123785353289572356),(762,1121523314164293758),(785,69822679687200),(788,92369781587996),(791,7248453661),(793,12818833502),(794,69824827506767),(797,3691421716),(798,1117016417612955768),(803,1148554259388268664),(810,572024229798355023),(811,6107603004),(812,13503584176538181550126),(816,118207298977924),(817,139654017433774),(818,69826303893566),(819,10134519862),(822,9187518989085145628806),(824,1031448024491663508),(830,572010485164728400),(842,50583374045252),(849,56825896815999337094086801),(850,463901001746030614),(851,1013428675763576967),(852,1026903737162039396),(853,468429893160902701),(854,123707407655060),(858,57180980633617),(861,564565946697515071767783178340),(862,47832917008403),(864,314473646016437503046470615084),(871,140754603008175),(879,3099179116718851145732),(880,436900846605959197),(881,139648111247486),(882,6789217066326187851933),(883,1787965337157812228),(884,139654687866980),(885,1751958533056086060),(886,1823994134176776196),(887,855785096552431751),(888,572024230133956655),(889,118761685573767),(890,5704687645),(891,8523595823),(892,4021795574920528740398),(893,98966181019700),(894,3350793),(895,756685010942083112),(896,1013431426018943123),(897,3318031),(899,3252501),(900,123709958094993),(901,3318037),(902,534845714200535080495066693684),(903,8523653212),(904,127005875314838),(905,59380607868976),(906,262470492037476332793191841836),(907,3350807),(908,17114456239),(910,3318043),(914,3318049),(916,57181383196708),(917,3252517),(918,9372062948129248026677),(920,70126184012817578937352326),(922,3252519),(923,2679079),(924,129757741392005),(925,1769972931565568044),(926,32644834507272614939369522),(927,1783483730447679532),(928,959346993972412469),(929,1819512527466643500),(930,1842030525603495980),(931,14352044320389790793794),(932,14499618272979467206722),(933,1121516167808778340),(934,884795),(935,38085074311363111413989420),(936,70126220825214540153864254),(937,3136216737647807332357),(939,311994441502579288907440308268),(940,3252549),(941,8301953676907440742550),(943,8117553768722064375948),(945,3252551),(946,7248191508),(947,3318087),(949,14942340130748496445506),(950,218259904036963),(951,14610298737421724516418),(952,224307217989731),(953,9445881505701738938530),(954,3318111),(956,33551491928950896100589612),(959,122060220711095),(960,2028404386586195586886435954900998),(961,69826236973103),(962,17114800311),(963,17614360195764928077432756408097587204),(964,756685010740740136),(965,1026900988382969956),(967,954843394345042004),(968,1143994578694602878),(969,963850593599782998),(970,819735405523927094),(971,6778429485),(974,1008886589873487968),(975,810728206269186100),(976,657604719426961424),(978,2287666511357753499685),(979,490941842641690628),(983,15503909011),(984,1148541615004549255),(990,828755250706038917),(993,9445881507354093748384),(994,6789122477538799657095),(998,574473698252265855907775185030),(999,2150098844208105591415719610859524),(1005,495453140125351953),(1006,8043748802220791185540),(1009,837766848812695697),(1011,8560320698225253294216),(1013,9445746396616225054880),(1014,2150098844208105591415721020260358),(1015,86321663098964),(1016,1117012568181407864),(1018,4462664967282427898093082556563588),(1021,9445746396616023736480),(1023,262473513614020486333089488900),(1026,114905475432480),(1028,53332018634781),(1029,69825498619957),(1031,53332018634772),(1032,53332622827552),(1036,125909182636167),(1043,69823915520293541906776200),(1048,262471398990104467996261335084),(1055,7248248891),(1058,1062977070777794597),(1059,8523422683936004055175),(1065,7181353014),(1066,3689691126247949647876),(1070,32989040254996),(1072,414377898989232148),(1074,959359089606967336),(1075,17614360195764021198591594200123359236),(1076,1035926878865449012),(1077,123709689569415),(1078,4161011729),(1079,6510313489),(1080,262463237929061735117369688068),(1081,70125667355336137044459652),(1083,1116972980930379896),(1084,59380608016401),(1085,1026919679208005684),(1091,46732935602205),(1098,10773389486384832880644),(1104,11073396786),(1109,9445854485756463677600),(1113,9371648620261259255829),(1117,55617339886213689806479454),(1119,9445746396616224137249),(1121,59380607877137),(1122,1035927977974374454),(1123,122106193731488467680346156),(1124,8523595838),(1125,51682885672982),(1126,6778691661),(1127,572013781216305193),(1128,9445746396066468855963),(1129,828750302903713925),(1130,140202229817551),(1131,279253416822562857),(1132,828750302433935495),(1133,131401304367238),(1135,136349240860792),(1136,876597),(1137,1013432525396541492),(1138,2576128490155799620174094440783916),(1139,34088551882774),(1140,1044962120431755399),(1141,34088820334630),(1142,6936791011218812985484),(1143,116558367064148),(1144,123709488226454),(1145,454892702174257172),(1146,1013428675763421320),(1147,495453140528439366),(1148,14563606612),(1149,14563606624),(1150,119309091897396),(1151,262472306053458114634320543810),(1152,125355600846953),(1153,101716973256744),(1154,17114603735),(1156,14563410004),(1157,7969804170247281492020),(1158,14563410006),(1159,1148519072331514006),(1160,1153058408301527209),(1161,136903426236500),(1162,1044962120432017577),(1163,127558852731046),(1164,15503909014),(1165,1843415),(1166,756690507426242588),(1168,101712879058984),(1169,140202229817479),(1170,69827176415287),(1171,855770251199168654),(1172,81919253839900),(1173,119309092192308),(1174,990910679573176468),(1175,999885439275024526),(1176,1026943868463816800),(1177,30240126828564),(1178,756686656652083240),(1179,1116974629257904180),(1180,968375086297120918),(1181,968383332164452484),(1182,101167351906367),(1183,1144039658134380649),(1184,12818186272),(1185,17114530007),(1186,972863841242349704),(1188,101708449873960),(1189,833251696594714652),(1190,1044953874564694152),(1191,136905171460294),(1192,810740300024455220),(1193,14563606614),(1194,118761685434503),(1195,1035920281392980070),(1196,47834460618772),(1197,8818516559115780128904),(1199,69825498669118),(1200,126459139006569),(1202,1026920778719633462),(1203,1116979029653659768),(1204,572010484828921878),(1205,16711663799),(1206,10134519894),(1208,454896551404675113),(1209,486445391383175204),(1210,454896551270359060),(1211,6778748988),(1212,67076719288349),(1213,972894631258988692),(1214,968361890882420881),(1215,4026867744),(1216,3557179428),(1217,3691421732),(1218,53330340814877),(1219,12349530278),(1220,8523579452),(1221,1013430876867526816),(1222,136901613240372),(1223,69822679760934),(1224,2576168109073350389668759342694461),(1225,454896551270432809),(1226,7969822195093433720965),(1227,628941247698974383220416757902),(1228,3837138962656239099909),(1229,1121515066753286280),(1230,139654687866964),(1231,262463237855265752722788368388),(1232,8744801638214412869768),(1233,123705125666961),(1234,32989040255012),(1235,1121515066753286292),(1236,554002134774620196),(1237,9408843893572164190248),(1239,4058752127206357917734),(1240,34088551882790),(1242,76774980719648480066453646),(1243,6778748981),(1244,55531847458869),(1245,3837377660034230853670),(1246,53330475032593),(1247,8523710556),(1248,69822679785510),(1249,534845714311305616930475409460),(1250,140754603065559),(1251,125356540272694),(1252,2150158270771006118239079124811820),(1253,136903559659604),(1254,4161085472),(1255,3557163040),(1256,9445746396616224645215),(1257,999469),(1258,8187715629),(1260,120411020517526),(1261,3557105696),(1262,136901479989410),(1263,8188108892),(1264,69825767153749),(1265,136901278072884),(1266,29140413947945),(1267,572010484829167686),(1268,67076048461901),(1269,67623992074260),(1270,59379802611732),(1271,7248511027),(1272,486445941139210300),(1273,6174695484),(1274,59380607877161),(1275,122060556427421),(1276,140202431127709),(1277,436895897662758932),(1278,436900847075975229),(1279,127008694296791),(1280,122060220833975),(1281,1044962120432017543),(1282,122602056810528),(1283,12752191671),(1284,53332622876704),(1285,140203706245310),(1286,1148531716178313370),(1287,136903559774294),(1288,67626274054214),(1289,47834460635158),(1290,30240126844950),(1291,391851654179504150),(1292,8188166197),(1293,2150098843603384418180325745795078),(1294,2150098843603716459575852614696964),(1295,68010121088617062100770900),(1296,62870636653085369849487502),(1297,6174507059),(1298,50581561843732),(1299,2089175),(1300,9371909852130196578344),(1301,86321730322579),(1302,117108525678739),(1303,36574064813484140019458089),(1304,936835043887792261),(1305,8117553784115428565140),(1306,436896998315434013),(1307,8523595831),(1308,46732801359901),(1309,17114800343),(1310,17114259637),(1311,968391030222250120),(1312,136900540366996),(1313,44131105681782115089588256),(1314,17114267831),(1315,69825498636343),(1316,67075914039325),(1317,136900540342420),(1318,81917643235378),(1319,4464575966839121977352),(1320,1026937271394050132),(1321,495453140528291910),(1322,47834460299284),(1323,299612925378793129475670614032),(1324,69827176489054),(1326,66497856833787026402869393),(1328,1918587497101152796676),(1329,972895730301067411),(1330,495453140528439334),(1331,69824693108765),(1332,8486475169635755286696),(1333,140752589619407),(1334,139654017376430),(1335,314470321470415540720478142508),(1337,117110270566547),(1338,60479917916201),(1339,1121519463860248672),(1340,123709689569413),(1342,972878685320487045),(1343,8188108860),(1344,15906472125),(1345,8523726907),(1346,140203236384913),(1347,8781474434586324025489),(1348,468400752277233669),(1349,9150400294014161690706),(1350,127558852092039),(1351,828762946817564807),(1352,103915594285212),(1353,59379332644893),(1354,131403989049519),(1355,100617462079638),(1356,8560329700476370092167),(1357,1148541614534877334),(1358,463897152650002468),(1360,140202632265839),(1362,97318457376933),(1363,8191340761509778399382),(1364,9445881507353825239200),(1365,46734747541533),(1366,4685968447862754230310),(1367,8523726910),(1368,100066027610166),(1369,126454307012669),(1370,140754602934335),(1371,9445881505698315427862),(1372,12080873533),(1373,1035953269896061033),(1374,1013430876934627488),(1375,824257697989820468),(1376,9371981942711529709673),(1377,55529364168745),(1378,69825297080375),(1379,1747442840008957956),(1380,486445941139406884),(1381,53332018831392),(1383,1026906485068472348),(1384,572013784303329321),(1385,15053020599039849799746),(1386,16711884884),(1387,495452590638030889),(1388,77077544224957611994587298),(1390,118207835963539),(1391,118209647976595),(1392,66527232188501),(1393,1035926878462746676),(1394,11878776892),(1395,136354743525417),(1396,83021651173429),(1397,572010485097603104),(1398,8302025743848468381841),(1399,1040432129304043655),(1401,8191210140627239051399),(1402,3837386691973973729321),(1403,3837386693623241170985),(1404,1117015317564457080),(1406,69825901404230),(1407,1148544913472348350),(1408,391843407506776071),(1410,572016533284118608),(1411,122060287959175),(1412,66527232278596),(1413,15301673027),(1414,53332018855968),(1415,69822142816288),(1416,8523653180),(1417,1026937271796531260),(1418,468429893093990436),(1419,876636),(1420,117108458160156),(1421,8191286718314249896081),(1422,972895730905170070),(1423,753723),(1424,6174498845),(1425,69827176046639),(1426,8301967182756507205777),(1428,17614035662355989179312936250324959236),(1429,127008492945623),(1430,28412966872730374338822148),(1431,122060220833942),(1432,140754602934455),(1433,58830852235300),(1434,32039854985043497655443502),(1435,860289795288826018),(1436,247725470584791078),(1437,3136266277794537988117),(1438,238713322386726929),(1439,136901412159542),(1440,57181383336013),(1441,486445941139406916),(1442,57181383303245),(1443,1026940575633997924),(1444,29140078297108),(1445,123314344747336098625716290),(1446,486445941273698372),(1447,468429892825489444),(1448,8523702366),(1449,8523595835),(1450,130857387729111),(1451,1121523315238346888),(1454,117110202990646),(1455,311992929976338370547801489474),(1456,7859132660222821474341),(1457,1148554259455525054),(1458,127008023158934),(1459,118210252169382),(1460,972895727079120967),(1461,17614035657403322253988199937570127876),(1462,1044952225498562705),(1463,8412683654554367066212),(1464,14905541226988136898592),(1465,5704917069),(1466,8191345273908451582099),(1467,7305658333200229924999),(1468,1819512527466668073),(1469,69822209974304),(1470,981902380337037398),(1471,118761685704839),(1472,2576128491365168170659189658861612),(1473,50583642480708),(1474,463926292258414633),(1475,127008492937429),(1476,549710667369743584149977751590),(1477,8560329700476840444040),(1478,122408425186410819356295234),(1479,119688342092277903713206338),(1480,1004420928631717972),(1481,51683154124822),(1482,51682885427219),(1483,906210193905181372407999758382),(1484,57181383295024),(1485,53332622442525),(1486,571987392802971689),(1487,468429893093990468),(1488,8560262142083711697029),(1489,11275468849),(1491,368672),(1492,1040453574210543766),(1493,70126110225840184721735812),(1494,1044953874766020741),(1495,70126110225840185393381574),(1496,3837386668332997222436),(1497,1153061707776245966),(1498,8523726942),(1499,792721505079361671),(1500,8523653173),(1501,1008885487811149856),(1503,56628540227631),(1504,144296839149656701945826493130459018575876),(1505,7674566190327542120583),(1507,1148538315999994054),(1508,631416522428763731119649030182),(1509,1148554810150944999),(1510,554003234286264358),(1511,1076480171736342663),(1512,4058752127205888040982),(1513,38085258972461381534007340),(1514,8523669598),(1515,60480119676976),(1516,972878686729797765),(1517,92369111253032),(1518,57181383196725),(1519,959367887042298004),(1520,122060287959223),(1521,468430992874070095),(1522,118761685827767),(1523,486445940870610961),(1524,972878685320315015),(1525,7248535643),(1526,69825901346878),(1527,120960574849181),(1528,118761685311583),(1529,972878685320413319),(1530,972895729361354900),(1531,981899629007347752),(1532,756691059061342248),(1533,1121527164670107745),(1534,7248240693),(1535,69824693051421),(1536,59380540940324),(1537,53332421566496),(1538,6174384160),(1539,52232909922324),(1540,544994935452770340),(1541,15301812291),(1542,6778429481),(1544,1121523315238158504),(1545,69822771817639228533178503),(1546,8523522077),(1547,16711925975),(1548,6510256195),(1549,9187518980837935972488),(1550,53332018757692),(1551,125908847075476),(1552,14499618258134516482092),(1553,8188108853),(1554,262472608100391523362330116125),(1555,549493036112338997),(1556,8302034753247350751389),(1557,572010484829167645),(1558,69827176546359),(1559,20272877106370138091793196425368715270),(1560,1035913684323213340),(1561,972863841108033671),(1562,67076383744045),(1563,990910679572783237),(1564,32988570296337),(1565,66527702065219),(1566,8302034753247350751377),(1567,8302034753247350333585),(1568,972878685320429703),(1569,999917878962151559),(1570,3099179117818564100100),(1571,2150185501824244315472405742198790),(1572,972878686864015495),(1573,140202833797303),(1574,81917643251765),(1575,85771571437601),(1576,972865490509791365),(1577,118761685901462),(1578,118757323341969),(1579,1144014372185038888),(1580,828750302433935505),(1581,53329871052829),(1582,4161183776),(1583,9187451426842921320596),(1584,70126110225840184721842312),(1585,53330475188253),(1586,572014334193680422),(1587,1008927826794610843),(1588,4538367472025710657597),(1589,1040457421293019305),(1590,15503909047),(1591,972895727750643848),(1592,136904701575303),(1593,67076719550524),(1594,69822679785494),(1595,1148541614803345562),(1596,29140413816852),(1597,1153061706366836926),(1598,97318457409577),(1599,8302007711854417330324),(1601,29139809837073),(1602,534855083523314634201018392686),(1603,8302034751047588880529),(1604,972891882010476677),(1605,50581092057133),(1606,83016819294246),(1607,752158315597078536),(1608,100616455241791),(1609,53330340814865),(1610,6510067729),(1611,1144045709810942134),(1612,12685050031),(1613,391858251249369095),(1614,4161241129),(1615,15101255887),(1616,53330340872209),(1617,382838957366747165),(1618,16711606335),(1619,14832099388),(1620,101167352062087),(1622,2150158273189152981948456065581074),(1623,69826371133527),(1624,53332153114644),(1625,1148554259455262815),(1626,454893802491289620),(1627,314468810017979606455774847022),(1628,47832447107091),(1629,13503584176538181550119),(1630,1783483732729380896),(1631,98965240840208),(1632,972878685320413200),(1633,7969961814929628725395),(1634,57181383131172),(1635,123155436830816),(1636,215421516141055859897210675204),(1637,968374535534575763),(1638,8188035117),(1639,67103352950414751847989380),(1640,815231805896556628),(1641,923346236781568105),(1642,2576128491667288936085707345477676),(1643,1116979029250982008),(1645,117662039179350),(1646,554002682785316910),(1647,9408843898519966613556),(1648,572024230133956687),(1649,572010485164728352),(1650,3837386693621563334694),(1653,6510329885),(1657,7382802473),(1660,119687567288493311217205314),(1661,414377898989232157),(1662,46733271146525),(1664,14765695109),(1668,972878685320405128),(1670,8523669566),(1674,507949),(1677,7969952807728964501637),(1680,549493036447842323),(1684,104465954168998),(1688,7969961814929762943112),(1689,7342691439533838475398),(1690,534850247008262334054359171206),(1691,108307734503444),(1692,8302034753247149424800),(1693,3837377660034230853640),(1696,828755250706014353),(1698,1319612968828518444),(1700,262470492037476332793191866412),(1701,262460819671553603842240454660),(1702,7248502869),(1703,262474118076930293647676858374),(1704,4161183792),(1707,67077592121421),(1709,1013431976379195575),(1710,1819524075560099884),(1712,4685968447862754295870),(1713,12752183477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e42e4850d0d21 0x109a03cc741061a 0xc3018095811a 0x19845be83c9078e) (w 0x342208447089a 0x1d043c781f70f12 0x189c04a415180f2 0x1e2403c81510fe2)) (q (w 0x11341e483c703ee 0x1e60068441088e 0x25603c86890f3d 0x21dc2e3820519a1) (w 0x11343308b7d012a 0x1e7c0068441088e 0xb34123409580f2 0x7de30e8bb282a3))) (q (q (w 0x1a3c43b80030f1d 0x111c3308b7d0d12 0x1e7c006844d0882 0x1d2c3f8407980f2) (w 0x1e2403c86170c26 0x1104223844d012a 0x1bc438a4079801a 0x152429a836b06fe)) (q (w 0x12fc5f584da812b 0x826280820884b7 0x2c1a14fc3411951 0x15d458342cd8af6) (w 0x6b43288bb48633 0xdae15783b886b7 0x26fc670809514fd 0x1e4a04ac6390d3a)))) (q (q (q (w 0x1e4a1dec133027a 0x1e22e3c07b00e2 0x21ac00f8601802a 0x1b5c3e14661895e) (w 0x1cc5e146918a0e 0x18741fa8bae80e7 0x1d2e51189928e83 0x29fa3c7c2f11539)) (q (w 0x125427147c38cf6 0x23a412245f98bf2 0x15642a880148fe7 0xb5616a86628fef) (w 0xeea3fcc1d10b4d 0x67a3fec29d052a 0x75c116480382de 0x67c1ac81a4845b))) (q (q (w 0x93c646815c86b3 0xddc61c424f80ce 0x20362ba84e6900f 0x1bce13786f30f99) (w 0x121a435c67718d1 0x45c10443e387c6 0x16541618b768413 0x34e2161c0b1132e)) (q (w 0x12bc4d045958aaa 0x1ce61ef87390856 0x23761bb8391076d 0x1e7a474cab90d6d) (w 0x4d4274490780ee 0x251e0e98cbe923f 0x1f763ee83f30029 0xb3c21f848d0e81))))) (q (q (q (q (w 0x119c1604741929e 0x20b24a7c5210916 0x1a7449286c5194a 0xb0425488aa92bb) (w 0x77c2ab854f11c6 0x9a44df884291c7 0x18e44bb8ab911c6 0xb02134c50b1072)) (q (w 0x752471c4b3095a 0x24f2390c73b0e42 0x44c62849638282 0x1fac46882c092df) (w 0xcc05381650d2e 0x79428581a50342 0x14a44df40338226 0x18e41af8ab90066))) (q (q (w 0x20e458886851072 0x33cc49040338d0a 0x1b5c5e5869b0c92 0x142c34980331086) (w 0x2532019c6851072 0x160424782c10106 0x192436685770afa 0x18242e2800f0bde)) (q (w 0x24844c6822b1076 0x142c34986d70d36 0xcc41d86851072 0x26344348ad6814f) (w 0x1a1441c86931242 0x29c42180331076 0x18141788bd6891f 0x3002468c6851072)))) (q (q (q (w 0x204c040826f03f2 0x1814532822111a2 0x210c24788690c72 0x20ec3428839014e) (w 0x1b5c13440338066 0x20e417881a31086 0x189c40985290d0a 0x29e019861d1076)) (q (w 0x7943e4854711d1 0x1f2434c8a7c891f 0x277c2b085470b7a 0x1a44421869d17aa) (w 0x20ec4198639091e 0xcc285861d1a02 0xce05386851072 0x15844ae85851085))) (q (q (w 0x123e17a8806814f 0x23463d586998f92 0x142c2de81e903ca 0x1a1413440a7814e) (w 0x1e7a053c0a70a52 0x2632134c13f026a 0x2486349892115a2 0x2240468ba30345)) (q (w 0x29c36b88431076 0x120a4aec6851072 0x8ac0d1881305b2 0x257447a8abf105a) (w 0x181453282211242 0x20e4019883b10d2 0x1b5c421850b0d0a 0xcc37d41a3814e)))))) (q (q (q (q (q (w 0x248608384248907 0x29fa4aecba3100d 0xfec3cf89211572 0x120c30e86870e82) (w 0x29c36b88430d3a 0x142c34288390066 0xce05386970346 0x20c25584931461)) (q (w 0x1d245c7812c814f 0x20b2096c7610ec6 0xfdc5d941a38722 0x15f427183f30907) (w 0x1d2664f82ce8927 0x2d324c9cca70b7d 0x28724cbc6390c0a 0xc43764305860a))) (q (q (w 0x38613e80e09343 0x712096c12d031d 0x2ae461c418f82e6 0x340413449ad8f92) (w 0x275e345887a9367 0x232c017805314c1 0x2464571405389b6 0x126c33e88350276)) (q (w 0x2b8a511c8370a52 0x156c27d8bc707ee 0x296e511884308ce 0x177252fc1d30b4d) (w 0xf2c0ce8a619502 0x1324050821501e2 0x1b3416987730996 0x21ec0f186dd16c6)))) (q (q (q (w 0x20d425c84b712a2 0x148c511884314b6 0x1fa42ad855d0892 0x1a4c233894f0a52) (w 0x1a62366c8330c06 0x119c25482c10a9e 0x1b3434cc4b50f56 0x12a44ff82c08d9b)) (q (w 0x1b364eb86cc9447 0x12ac41b8a5f0f55 0x14a424d82c10952 0x1fe43e44a5b88ce) (w 0x296c2a68551106e 0x138a3fcc5290936 0x20d452dc3f709f6 0x253c3fc88330006))) (q (q (w 0x253c22147f98d9a 0x125e24b86d48887 0x1f244fc84ab0581 0x169c52f81d10f56) (w 0xc41984670936 0x14a43668443106a 0x153447188d094bf 0x20cc52f88370aaa)) (q (w 0x1b3422188350006 0x19cc1718cd491a3 0x2c843d58a590c7e 0x15343e488e310d2) (w 0xa7433e88370aaa 0x210c34e8989137e 0x20d4001883311a2 0x1b343fc883b0886))))) (q (q (q (q (w 0x14a424d883d105e 0x110e34c883685c7 0x2f1c4a784490905 0x137c0938d348907) (w 0x1a1c419855d0972 0x1fa425b840d18e2 0x165c171884108ce 0x11245d983e70886)) (q (w 0x120e2418835129e 0x17fc197834b0cd9 0xb8c420861d18e2 0x253c36884491766) (w 0x11240fb869b0906 0x7de4a782e31082 0x7de0fb82e31255 0x210c60b867d1069))) (q (q (w 0x253c294849b03ee 0x7de17188410886 0x7dc197c6870ab5 0x210423384430b2e) (w 0xa8456c41f785c6 0x19b631c89f48907 0x270a197c449065d 0x2c403c467d8112)) (q (w 0x57449781070226 0x1a5c53e469983b2 0x251c28686990df6 0x14a42d381d91082) (w 0xb0425b8523129e 0x119c0fb82e30936 0x20e20fbc4430b2e 0x2ae4294868b12ee)))) (q (q (q (w 0x110c2cb81f70aba 0x110c2cb8467065e 0x20e20fbc2e31082 0xb8e41986390d16) (w 0x7441e58bef0f91 0x126c0fb85a71612 0xcbe34588390b8a 0x182c1978297106d)) (q (w 0xb8e17188330936 0xb8c197c6871081 0x18e446142e39066 0x1a2c25a88390f56) (w 0x1a1c420860b0936 0x171458444439066 0x2fbc1e583db1072 0x110c41b85410f92))) (q (q (w 0x7dc17186871082 0x192c6b042e39066 0x129465f84228887 0xf2c27d85a70936) (w 0xddc0e889f30992 0x148e00188350a8e 0x1a6600189051069 0xddc34c89891085)) (q (w 0xfcc5d946998a8e 0x26242b088430a46 0x20dc36e81d10b46 0xc41a86930d32) (w 0x148a34cc3770a8e 0xc41a869907ee 0x148c28988368a47 0xc41a869907ee))))))) (q (q (q (q (q (q (w 0x169c33583ba8a47 0x7442a083770d6e 0x19245aa88688cd7 0x13241aa84ca8d33) (w 0x1fe609d8c548d9b 0x16f2461c5911085 0x32b2468c5c103ee 0xce228cc51901c6)) (q (w 0x158c36648e3828e 0x14943ee46cd8972 0x26cc48f8b2f01de 0x13c426983d50fd2) (w 0x52c27889548a4b 0x17c41f3891e925f 0x1a2c11588390b8a 0x2464409879f1076))) (q (q (w 0x13cc497808d0106 0x17c641689d70276 0x1f742ac82ef1359 0x17c45008a630a42) (w 0x1e7c409810b0a4a 0x24bc65f808d0106 0x149619784f30fd2 0x242a2f8c6ab1a95)) (q (w 0x4ec27984d50d72 0x1f2449489448d57 0x15fc0ef88d09217 0x1b64485866b106e) (w 0x4ec29284f3098a 0x149619786ab0d26 0x2b72355c5530581 0x9a4273417782ee)))) (q (q (q (w 0x24be34e8990923f 0x11a4a2c55113ed 0x15443af49478426 0x1e7c4a3828c8ebf) (w 0x34c23280b1016a 0x67c0b887e301b6 0x1f8e05187e903b2 0x1aaa0f3c1e70b75)) (q (w 0xe444de46ab8a9a 0x198e1698662928f 0x253e03b83fb1825 0x25561ab82a3166d) (w 0x26464e9867b13c9 0xf424d9c4b100e5 0x27c23a40298052 0xfec501409f87c2))) (q (q (w 0x11d61bb87d087c3 0x1e24e1c11f008d 0x1f7a4fbc10d023e 0x280e44488411472) (w 0x20cc42080031069 0x1a7407d8a1894bf 0x5e407740fb86e2 0xf541e381bd0216)) (q (w 0x25743d4417987ba 0x29962818c5512bb 0x29c6085811b088d 0x5745168083088d) (w 0x29c428186290f8e 0x6f2532ca7114ca 0x1d3a53dc54d0aa6 0x207c67186b30d42))))) (q (q (q (q (w 0xedc16f82eb14f6 0x14a43d481cd100e 0x209418f84d318aa 0x1bfa16fc3770a06) (w 0x18a43e3815d145a 0xb7a175c8650a06 0x5e6175886502f2 0x2ee53280bb129d)) (q (w 0x18e4409837113e1 0xf6c41089010d1e 0x2e6441042df8796 0x109c24d86030c32) (w 0x140c5d182df0846 0x2bbc03b86871052 0x207405d817907f6 0x2ee006881b16ca))) (q (q (w 0x29fc3298b45196d 0xcca0bcc69d0cda 0x90c4a78c490356 0xb7e34588ac8357) (w 0x57c01a810b00f1 0xcda175c5030356 0x69e08580ef034e 0x290a1edc5030889)) (q (w 0xb040e581dd06e2 0x1134220868f05d6 0x57a175c3db088e 0x69e281810b034e) (w 0x140c0d381ab05d5 0xbc464883b4834f 0xdc448541ab8486 0x3034456424386ee)))) (q (q (q (w 0x1dc12181aa85d7 0x20c3cf41ab8a06 0xdc455c8243145a 0x20c03c44458a06) (w 0x140c08b8a2d02ba 0x185469d44478396 0xbbc0e687d70f92 0x1d2c0c488f2889b)) (q (w 0x18541008257075e 0x11343dc8cbf0f46 0xcfc03380890d16 0x42c08d80788313) (w 0x111c0c4815d075f 0x11144bf85030396 0x13140d3868f0356 0x21020c4c00d0272))) (q (q (w 0x1a1c345818905d6 0x1c4405d41898d1e 0x2ee09c84c50312 0x1adc15b84590e29) (w 0x301458f83bb076e 0x13c0268a168313 0xfc439b803c809b 0x6ae09b87c4834f)) (q (w 0xf6194803d0655 0xdd41da82950d61 0x77c285899a852b 0xfc60b881c485d7) (w 0x60a222c60b12ad 0x5041de41838b0a 0x111e2bf8d5a877b 0x29aa226c589182d)))))) (q (q (q (q (q (w 0x784592466d8a12 0x48609083e283c3 0x288a1f1c3fd0bf1 0x1540d343fd895e) (w 0x15160068544834f 0xa4a2fcc60919c9 0x13ec11842938c12 0x182604287388463)) (q (w 0x32f204ac6110129 0x2417e46b1962e 0x1bfe5a8892e85fb 0x62239bc1d11849) (w 0x14242144189962e 0xf5c2154739811a 0xe861d087428f8b 0x254210ccd370431))) (q (q (w 0x117442a48f38d1a 0xc4798900925f 0xc301821891e7 0x146c31b88448433) (w 0xdc41e584c70b72 0xd6415481a48c6f 0xacc1ac400b8016 0x11bc1ac42b388e6)) (q (w 0x57443987f288df 0x1e2202c417080a 0x59c3d88577003e 0x10142e185bb0db2) (w 0xacc2ee8cd307be 0x18dc26485290016 0x24740f2821901e2 0x1424479830d1556)))) (q (q (q (w 0x180c25c8901088a 0x2e349800d0006 0x10165ba813700f1 0x3dc07f82250781) (w 0x101621d84048783 0x101443d83c112c9 0x253429485110952 0x15844ac84c90e72)) (q (w 0x284c46583cb07ce 0xb441a0812702a6 0x180c25c859703e6 0xf3404685090006) (w 0x8644b043c18016 0xf2c21383fb15c6 0x41c089895900f2 0x180c1e683c101e2))) (q (q (w 0x2c04685090006 0x2b8c07884128783 0xc6188aab14aa 0xf361e0800b0972) (w 0x7cc16883cb02a5 0x29542a380f10992 0x2c00186030972 0x54c34687c882a7)) (q (w 0xbfc0aa44058782 0x7cc168894b024e 0x86407880f701fe 0x2c12584050dea) (w 0x2e1e685df0782 0xf040058153159d 0xd52005c1df0006 0x54e26484cb162e))))) (q (q (q (q (w 0xe7210cc5e11769 0x5bc3004355801a 0x5a428f439d82e6 0x97414d89a482d3) (w 0x9f454843c186f6 0xf245f2879484fb 0x1a7c28886b2879b 0x6941548046880b)) (q (w 0x104e233846506b2 0x245a20bcb3904a1 0x28c4d9443b8c32 0x11ce36c87ea88cb) (w 0x174a0aac5e502a9 0x11ec5da445b88b6 0x75c553451f88fa 0xa222f0c58b0ba7))) (q (q (w 0xf9420142898af2 0x1ec609d81628f2b 0x2eba3f5c39d0341 0x30da422c42108da) (w 0x153c29348f38aaa 0x13ec5d4491782e6 0x252e2c88a5a923b 0x69a3fcc4fb0ff1)) (q (w 0x32e435e8a130bca 0x2f02094c0030252 0x5cc24b41a7977e 0x136025804c892f) (w 0xd9e4d283671265 0x1624276877f0fe5 0xb0e2c982c28bcb 0x31020d5c1dd0355)))) (q (q (q (w 0x2a6a3bfc13f09f6 0x2d323f9c4f7026a 0x1c5c097494f8c0e 0x12ec25e843d11ca) (w 0xcbc419412f8d02 0x12ee37d890a865f 0x20cc29485411a02 0x59225ec813011a)) (q (w 0x15a437b46fb822e 0x13ec3bf870c8def 0xafc1da470d997e 0x1ddc4d684a70ce6) (w 0x18fc66e874705c2 0x20f435986b70d3e 0x14a43558477105e 0x2104291883302fa))) (q (q (w 0x30f2355c8370066 0x13fc24787ab096a 0x239634e89d28e2f 0x277a4abc591170d) (w 0xee41da886b0b3e 0x196412a82bf0052 0x1d1c3cc87551976 0x20bc41e81c90ed6)) (q (w 0x2d1423e82f10c72 0x1d1c563459f8c26 0x80c34f886b0cb3 0x184c56489df0d6e) (w 0xddc49442038c72 0xafc05485d68eab 0x29fc1da86770d3e 0xbc453a847d107e)))))))) (q (q (q (q (q (q (q (w 0x184c31c89f5168a 0x129c0e5886c8153 0x1cec3bd8595057e 0xb043b087630b02) (w 0x1d5412d897b01d6 0xdd41b28ab90936 0x152c287883709fe 0x167c10180a906ee)) (q (w 0xbc453a847d0d72 0x255c41a89f5168a 0x184c31c883b1066 0x2caa075c82f107a) (w 0x297c101c57d09ea 0x96e3098693098a 0x1b7453a86491389 0x3ac2628a5f04b6))) (q (q (w 0x1a4c178883b0c26 0x20dc0ed87fa81d7 0x1c54418852d1066 0xc2c294849b168a) (w 0x33843e4870f13ea 0x1a74472874d012a 0x1a4c07588430db2 0x18e4309882f107a)) (q (w 0x3ae197809585e2 0x1f242a08033106d 0x10ac1e58b9e84b7 0x143441b84a5197e) (w 0x1874309849b0066 0x20ec04a884101d6 0x18e430982f10cea 0x18e45178a74812b)))) (q (q (q (w 0x20cc104883681d7 0x2d143bc8d4d0392 0xd941ba89f501d6 0x253c05483cb1572) (w 0x18e4309882f107a 0x96c47440a9812a 0x20b44c6867c81d7 0x2542e280eb15ea)) (q (w 0xf2c21183e70f56 0x24ac24d8879197e 0x20dc309863913ea 0x2a605488410066) (w 0x29f4684806100f1 0x2a45a640eb82c6 0x25631c80950c26 0x2a631c81c915a5))) (q (q (w 0x96e29c85251065 0x20e2185c09513c5 0xc2c409432f812a 0x19f60ed88d08b3f) (w 0x2e82234c4690bb9 0x230c48f473b810a 0xfdc41d83e715fa 0x1cec134c26909d2)) (q (w 0x1cee34288390c4e 0x1d5634282691071 0x2d5c41d860517cd 0x1eac17a8755010a) (w 0xcc41b873b0962 0x1cee34288390c72 0xb8c34b85eb0de5 0xcc41b883b0c0a))))) (q (q (q (q (w 0x11434b87cc85c7 0x337c5d982e30856 0xfdc41d8afd1086 0x189c18f83e707e6) (w 0x3c39d86851072 0x2f1c00a42e3810a 0x20ec5fd87410cb6 0x109c1e583dd132e)) (q (w 0xcc41b808505c6 0x1cec34288390c4e 0x216342883904d2 0x1f241a5813b0f79) (w 0x9a6019883703a2 0x96e019825b106d 0xcc41b8a0509cd 0x20b4134814d04b6))) (q (q (w 0x34d2042c755010a 0x96e27283f90112 0x156a042c0850b3d 0x87a134c43f0892) (w 0x9c413782a10082 0xb8e3138c6108e2 0x20ec1718a4b11d1 0x14e42e486390c0a)) (q (w 0x8141a58033106e 0x278c4198085106a 0x7442a085a68067 0x81629c8694810b) (w 0x204c04686870065 0xe4463140338616 0x1e7c109808e8617 0x1434019408f8286)))) (q (q (q (w 0x1b6433e87c88067 0x20cc4a885230afe 0xcc420852509ee 0x20ca109c8370496) (w 0xcc420800b0176 0x84e41b8213106a 0xe82238c9fd1191 0x18fc2388b8d1aba)) (q (w 0x2c7c639882f107a 0x20cc29c89bf199a 0x2ec10988430d3a 0x84c38888128427) (w 0x23f425e42138272 0x8f448782128743 0x209c153840888e3 0x186c56c821504d6))) (q (q (w 0x2b62135c23d18d6 0x11c41358847011e 0x252411e82130fd2 0x20ca047c24b063e) (w 0x25440942138d16 0x2544420426b811e 0x297a047c08f0066 0x20e4019808f0d16)) (q (w 0x1a2c197408f84d6 0x13b42fb86d484d7 0x23e636808e865f 0x96a204c4f5106d) (w 0x11c60a0825b89f6 0x139c36884f50db9 0x12f60a683a50b22 0x35742738b8d0811)))))) (q (q (q (q (q (w 0x34342b089d31aae 0x210c4348bd50d3a 0x2b8c52f814d097a 0x20ec417883d098a) (w 0x10260198841011e 0x140c485896f120d 0x29cc3e481d71066 0x102433588330f92)) (q (w 0x1b4225ec8370272 0x6242d3455b8ac2 0x167e2a083770313 0x15543e48ab90d55) (w 0x42c14f879e8bd7 0x254409894917be 0x34043458abf1072 0x17ac2048833063e))) (q (q (w 0x12f42cb808f15c6 0xcc42084091066 0xf740fb8422811f 0x116435741f79a02) (w 0x1baa14fc53d0b42 0x74c3864409871e 0xbc1e944598396 0x1d645698b83180e)) (q (w 0x169c5d386b10e8a 0x11641298acb0b46 0x14e42918b1f0f92 0x254416882f107a) (w 0xcc420808f106e 0x25444198a5f069a 0xcc420808f1026 0x20d204ac81304d6)))) (q (q (q (w 0x20b441b8525148e 0x291c41b426b811e 0x68a1e9c08f105a 0x1a6441c41a3811e) (w 0x68c55784598e1e 0x20cc29c83d3106a 0x16820d1c83704d6 0x9ae41b849d0ace)) (q (w 0x21c05188030fc5 0x74c4fc87ab0582 0x14e42d288331252 0x254135849d0a52) (w 0x75c23b81a31086 0x20dc2b38ceb0f92 0x25412583a084d7 0x3322160c8370a72))) (q (q (w 0x20b441788cb0abe 0xe3c37c43a1811e 0x19e425f83290d5e 0x12ea1e9cb1f0d02) (w 0x158c1f3873703ee 0x20f41e984dd09be 0x20cc047882d105e 0x1a7c39b41f791fa)) (q (w 0x49c121890b0d66 0x20bc41e88fd03ee 0x2ada0fbc08f105a 0x1b3439b845b1992) (w 0xbc1d085610ac6 0x12e426584c90c22 0x20f404681f70006 0x68c4218095105e))))) (q (q (q (q (w 0x210436e82c104d6 0x20dc047882d0066 0x68c4a18842812b 0x25604a883509f6) (w 0x20e443d8639052d 0x2c419849b0d16 0x2540198841106a 0x79e2aa81e68347)) (q (w 0x1f9a0fbc5850129 0x180c4a8887b0116 0x22e04a80331082 0x2ae404586ab0e2d) (w 0x165c0fb81e70f92 0x25441a800b1066 0x22e0d180331082 0x1f242aa85851851))) (q (q (w 0x20d40058833091e 0x68c0198841012a 0x20cc27f808b0f56 0xcc42088350016) (w 0x252045c843012a 0x1f22045c08b1236 0x14a42a385bb03b6 0x25427a83fd08b2)) (q (w 0x15fc04585251066 0x275c42041a3812a 0x1d2441a41e78066 0x180c0f388330016) (w 0x1ae404a80331082 0x21a455741e78116 0x22c047882d0722 0x2ae427f867c83ef)))) (q (q (q (w 0x68c2b08a5f0986 0x7dc0f38aaf1192 0x23c41683910db2 0xcc04586b9012a) (w 0x165420585bc8347 0x1b6455c855503b6 0x68c35c80950986 0x297c045808f105a)) (q (w 0x22c46485610066 0x7de0ef8c6e83cf 0xe440d183f703cd 0x79e045808f105a) (w 0xfdc41a800b0425 0x254019884110f6 0x30b204ac1e70346 0x21a457185ed0cee))) (q (q (w 0x68c1f380951076 0x2104047882d0116 0x88c20b40338066 0x23e1be885c8117) (w 0x25618c82cd0035 0x5740af80870699 0x4dc47986a88347 0x79e00588810a02)) (q (w 0x79c0af82d10699 0x2c44081170a02 0x79e1868693063e 0x1e2a109c13b0461) (w 0x84c08981070b32 0x1a4c18f81e7111e 0xc7c10941e7861a 0x2152109c30d0d26))))))) (q (q (q (q (q (q (w 0x1174109888f1936 0x31cc33c84c90b72 0xbfc07b80ff0a72 0x32cc59642139136) (w 0x1a4c3d28b010712 0x21744d2802d05fe 0x90e44d8a47115e 0x40c35e838f0945)) (q (w 0x834397872b0e16 0x1384596426b805a 0xa441dd859b052f 0x84c121826b1916) (w 0x269401682ff1152 0x3134121c89b10ba 0xb060eb817d03ce 0x1ee41c881d3076d))) (q (q (w 0x13cc21781a3115e 0x313442e82131102 0x1a4c0eb81e71136 0xdc409d830d063e) (w 0x10bc51c888083cf 0xbfc2a08989115e 0x84e0f387d706e2 0xb360f386f50fad)) (q (w 0x42c08d85990791 0x77c0d142d18a26 0x23740e687b905a2 0xb34440826d115e) (w 0x1f5c109889b09ee 0x1a4c400813b03ce 0x1aa20f3c30d063e 0x140c61b8c551866)))) (q (q (q (w 0x4dc3544213822e 0x2d1c161878a84db 0x5c40b9816f051a 0x7644008927038e) (w 0xb0e05180a104da 0xc244278a47115d 0x1e2a166c8010662 0xb460df80b101de)) (q (w 0x2dc0dc8945168d 0x5243c541b98146 0x164c5a3414994e6 0x49c4b4431993f2) (w 0x22bc0a4c149109e 0x6e40e283190743 0x76404d819505a2 0x2d1a1e4c0a30322))) (q (q (w 0x5121e9c5790b06 0xf2444781458296 0x6e40e283d31136 0x26c05181d905a2) (w 0x2d1a0cac191032a 0x223a0dcc58f0b12 0xf4c44d81b9148e 0xf2613681c085a3)) (q (w 0xea445780b505a2 0xcc41848357109e 0x7644008191032a 0x64604d80a30142) (w 0x194067c0cf0931 0x71c1ff82cb05a6 0x1e2c0b9814b0036 0x26c0ec810f0342))))) (q (q (q (q (w 0x28c0dc80b50322 0x64c0a281c0832b 0x28c0ec81b9032a 0x213a0a2c0b50136) (w 0x28341d04195948e 0x64c5a3889b0382 0x2b20c9c5510aaa 0x34424c40ad895a)) (q (w 0x346457865f05ae 0x84a168c09b04d9 0x16c06743a180e2 0x19424480d880b7) (w 0xb2c16982c500b6 0x5cc00d82d1038e 0x64c08781a10f16 0x64404d80a303b2))) (q (q (w 0x33e0a2888f016a 0x2d404d82c50585 0x64e2a88a32821f 0x33402c8a870329) (w 0x16408780d880b3 0x22bc0a2888f016a 0x12541e9889b0632 0x6440c98b470916)) (q (w 0x16606780a303b2 0x1643c58a730329 0xc641e988af1136 0x28c0a2888f019e) (w 0x164c0e240598136 0x5dc5b740cd8612 0xcc44278a47111e 0x5c440083f10382)))) (q (q (q (w 0x20041988194819f 0x43c0a481be821f 0x22bc06781b9111e 0x6842aa889b019a) (w 0x200402c828d02e2 0x2d1c05b809b0142 0x28c0ec81910326 0x1c444804059822e)) (q (w 0x223c456800312c2 0x1c43c540cd9102 0x7640df82c302de 0x9b405181b907a6) (w 0x41c07740cf8136 0x9b405881b30f16 0xb34067410f8136 0xf4c44d80a1021e))) (q (q (w 0x33e05181b9111e 0x1e2c0ba819b06b9 0x2d40588b47051a 0x28c0508801016e) (w 0x342087c0cf0136 0x223c056889b09a2 0x52c02b806100be 0xa340938b470f16)) (q (w 0xfc40e3817302de 0x764400810f038a 0x220404d80a30142 0x19202cc0cf00b2) (w 0x16c06c848904da 0xa3464b82cb058a 0x16e40083090662 0x16c142826d1369)))))) (q (q (q (q (q (w 0x16e40083090662 0x16c5a381730791 0x33c04d80a303b2 0xf2202dc0a100b2) (w 0x76402d878b02de 0x149a02dc0cf0136 0x2d1c3c580ef032e 0x6dc05b80b10362)) (q (w 0x26c067805900b6 0x22406d40598146 0x79c456405b88ce 0xd2c6a0405f889a) (w 0x22b42868c5480c3 0x2d1c02f888f0582 0x22bc1d2884f00b6 0x255429480331312))) (q (q (w 0x6740cf835f0702 0x200405b80b5020e 0x16e0b7805903b2 0x35c233848b168d) (w 0x6740cf89550a42 0x16c0e081071002 0x9b40b7805903b2 0xe2c1c78b2880b7)) (q (w 0x20842318a2501fe 0x22a412188ad00c2 0x17e06e81d902fa 0x223c2c88a37115d) (w 0x33202fc56100be 0x17c4278ccb12d6 0x1c045a385591102 0xd7c29481990a42)))) (q (q (q (w 0xe0401980b70386 0x7640b781bf016a 0x41c0cf405f9002 0x1640ec826d00be) (w 0x67202dc05b02de 0x7640b7805b020e 0x764232405b80b2 0x1862998a5880bf)) (q (w 0x2fa2056c3070609 0x4c403c40cd80ee 0x245a068c0cd019f 0xaec3c340d78af2) (w 0x43e17f88e70656 0x25bc0ae807700f1 0x5262c384e6828b 0x1e20a5c5531259))) (q (q (w 0x5d65ec8cc30efe 0x29a20bbc47b0b4d 0x24e401a80790f5e 0x6460a084fb0efe) (w 0x34820c9c4450005 0xdf412e41958606 0x2264005888a832f 0x1f4c00587d08333)) (q (w 0x2df4005821c8337 0x298c40687dc8343 0x52a0a3c4f5028e 0x2c441414b89fe) (w 0x2ff438a41b19122 0x97414d831a8367 0x15043e841b786f6 0x14f412f41b98a72))))) (q (q (q (q (w 0x2c3c2168b70837f 0x79e33d8a188383 0x306a10ec5770da1 0x124420882c90906) (w 0x3448a85fb0736 0x90e11e83430c3e 0x124448886cb0cc5 0xcd448a85fb0486)) (q (w 0x90e11e83430c3e 0xca12fc6890065 0x213c31c86890b72 0x90c42685390d0a) (w 0x2162142c243167e 0x1a2420f80331772 0x90c342884f0696 0x303412f4243850a))) (q (q (w 0x2054342884f050b 0x4e4012429b8486 0x3542012c29b068a 0x90c0128ba3194a) (w 0xdd43a240258536 0x96012825e8583 0xe1a161c6871035 0x14a43a542c58402)) (q (w 0xd1414d42c5858a 0x13e41fb87408597 0x73c5cd42cd8c3a 0xb4622d83d0839f) (w 0x1e1430e8a6d0e81 0x18742868bfb152a 0xb2c14d86850d0e 0xb2e343887e8537)))) (q (q (q (w 0x207c142c2851135 0xa6c01286850486 0x155c2a78014804b 0x1a140758c60802b) (w 0x7941a5808d03e6 0x12e42628aab0fc2 0x2aac3f041f38c3e 0x1a141718a4103ae)) (q (w 0x7cc452834b011a 0x226425c84c50066 0x1c520f9c6890a1a 0x3034374424396e6) (w 0x7cc41586890066 0xa6e202859e83e7 0x1a140f984c50599 0x158c5c941f3933a))) (q (q (w 0xb4e31c8b42859b 0x3522181c2f51941 0xbb435b8b1f0c7e 0x8ce15a823285db) (w 0xdc434386851625 0x1a4c47c869a856b 0x1bb2182c61f0696 0x324157812b005a)) (q (w 0xcac65c8315062e 0xbfc18f80051362 0x292c0dc86b68257 0x21fc186808d05c6) (w 0x220431c83050dae 0xdc43438ad50d0a 0x97c1a582b503e6 0x6ce4ea81b2856b))))))))) (q (q (q (q (q (q (q (q (w 0x1a9c03c81311241 0x1f52171c1e5132a 0x1a240198aab14ee 0x33a182c2b50972) (w 0xc1444640cf826e 0xc1e36b81ec860b 0x7b436b8b1103e5 0xcc18283710c3e)) (q (w 0xc6634287d683db 0x1a144ca8bf30d51 0x3c41a581e5084a 0xad401980fd0632) (w 0xdc4012885d0a0e 0x1a2418281ed0066 0x6044ca86ba83db 0x3c44bb87d703ae))) (q (q (w 0xd2c1b88a39144a 0x1a14012853905fe 0x7b415a86890066 0x14417e41818a1a) (w 0xad6555825e83db 0xbfc19481ed064d 0x31d409384ec83db 0x204450826e85fb)) (q (w 0x139c2fa813500f2 0x7cc5e586c909c6 0xd2c34d802505fe 0xc1630f840109fa) (w 0x29b416485f701c1 0x38429585fa81c3 0x187c3428033059e 0xf8c18280250d72)))) (q (q (q (w 0x1a24019834b09fa 0x1d5a070c1810c3e 0xcb20c0c391071e 0xc7c0028329015a) (w 0x941c881f2815b 0x142c14188aa83e7 0x26632d80988507 0xa0c0de8c0d168d)) (q (w 0x1a24019858503be 0x1b5c10e86850132 0x1a1414240998712 0x7cc04c881f043b) (w 0x14450d409981c2 0xca418a831705c2 0x141da8d151362 0x1a841b882ff063e))) (q (q (w 0x1a1441288211846 0x99c01286890066 0x38404c86890066 0x22c5808c468133) (w 0x80417f831f000a 0xa0e09d8b1c83e7 0x3312142c37712fd 0x7d631c89f103ea)) (q (w 0x1e2039c1dd00e5 0x11b4633405b80b6 0x2a940d2819d008e 0x28c406d80b505f6) (w 0x77402d811300f6 0x74414242cf80e6 0x165c41082cf0fae 0xa1604c80e10d0a))))) (q (q (q (q (w 0x9b41e3810b02b9 0x18745b6808907ba 0x9b6006850503ba 0x1ce03982850d0a) (w 0x1c406c82d90775 0xad2142c1dd0162 0xa1413688810972 0x1643eb81d106ee)) (q (w 0x1ce04c80730d0a 0x324a136ca8d1531 0x2084344803306e2 0x1ee4142c09901c2) (w 0x16a039c0730d0a 0x16e1d0821300f6 0x16c2ac84ab168d 0x1640ee81170ebe))) (q (q (w 0x164586888080b3 0x264042849b0fae 0x16e14287b90936 0x16c0e880590fad) (w 0x16614287b90132 0x16e13b82751651 0x142318b0110e1 0x3fc02d82ff063e)) (q (w 0x22a41b88a2501ee 0x164440825f0a72 0x3844108099004a 0x166507868500e6) (w 0x14e431c83111629 0x3c44378cc080b7 0x1bd4512850d0c52 0xdc4606881b0a72)))) (q (q (q (w 0x38434486870066 0x16e2039c0590132 0x18e404c80858a72 0x38460682c300b2) (w 0x1cc1a4803300b2 0x1ce4d48a1880b3 0x384012831f1821 0x251c3d9402580b2)) (q (w 0x2d41d381c480b3 0xaac1c086a28133 0x386086816f0132 0x2640ce80a10555) (w 0x6e00d8600821b 0x1aba109ca791759 0x2a3421342758a8e 0xddc3e9427787f6))) (q (q (w 0x35415280aa850b 0x153c00d40ab81b2 0x6a152c5570e02 0x121447f401b803e) (w 0xb3e32886f8856b 0xa92170cd4f131d 0x141c36b86911552 0xc16313830685f7)) (q (w 0xcc1be8a491625 0xc1e34e86890d0e 0xcc2dc85471115 0x22bc34486390d0e) (w 0xc1e1828685060e 0xc1c3ec8bd50fc1 0xc1e2b08305004a 0x23744c48185062d)))))) (q (q (q (q (q (w 0x1ce2188c37705fe 0x16bc2d8808d01d6 0x189c283834b079e 0x115c3bc40eb860e) (w 0x1752183c66f0cea 0xf9c04684270796 0x171431c860515fa 0xa2e145884e8633)) (q (w 0x18240ef866709b1 0x141c31383190516 0x342145c2650696 0xcc47a81df17b2) (w 0x2341a585070633 0xd2c28382e2864f 0xb8c53387d885c7 0xa2c441832706e2))) (q (q (w 0x333a145c0250d0e 0x6443bf87cd0082 0x34245208627004a 0x1cc2020c34b011a) (w 0x1b8c26c40438086 0x3c02142e383be 0x77c520804105c6 0x94006828b011a)) (q (w 0x141c31380eb060a 0x18e43e1873c8083 0x1814075c3710087 0xb8e115878e8517) (w 0x2572182c38b0811 0xf743984327896a 0x1e04321876e8663 0x3cc07c8c9b0dce)))) (q (q (q (w 0x217435b86790d3e 0xbfc1be8c8b0d66 0x1acc23c8a108687 0x25ea1a4c37d0686) (w 0x17440a9435d822e 0x54e25c89e90d5e 0x54c33d81550655 0x32c40948a13005e)) (q (w 0x4a629c8003040a 0x2c6a0a9c5931355 0x1a2c48041558b26 0xfcc141432b9052) (w 0x147c2b585a08507 0x5cc0778788870f 0xf540ae81bd00ee 0x34045f7811717b6))) (q (q (w 0xc40e40ef8a06 0x10142b9439b9036 0xea634680328743 0xf1e31c868b1041) (w 0xf263e3844f14cd 0xca1e7c68f0065 0x113c1b881238246 0x18a40788c5e87a7)) (q (w 0x99437a8a25102a 0x1a24019813b06e2 0xf8e29c80251046 0xf8c1f8c9431055) (w 0xf8e34384f91036 0xfce1b885411449 0x1fc1fecbdb18a9 0x10fc01282590806))))) (q (q (q (q (w 0x74c3d481d10f8e 0x4a03fc50d07c6 0x20541ffccf90896 0x209440b81390b46) (w 0xffc50444018972 0x10040af43ff8972 0xffc40a83450c52 0x97c1b886f5144a)) (q (w 0x208c2298825102e 0x1a1c40d8539004a 0x1fe03f83e3103a 0x1241a28151121d) (w 0xffc2008013102a 0xdc437a8a250c52 0x944118825102e 0x143403f41518a72))) (q (q (w 0xffe658881c80ff 0xffa200c1150065 0xdc451243ff81e2 0x206c1ff807e8813) (w 0x32c203fc3e30d0e 0xfcc3e343ff81e2 0xffc40d8935022e 0x16240de43f381e2)) (q (w 0x2194583813f18a6 0x163462143ff9036 0xf244158149037a 0x4540848789027e) (w 0x14e420480330232 0xfcc40e84fd07fe 0x1ada08ac0f100fe 0x272418b43c98c7e)))) (q (q (q (w 0xedc1dd82b71692 0xffe29685a287e7 0x20540e983451981 0x54c4158a470902) (w 0x143437a87c703ae 0x1fc343881b04be 0x102e1f1881d022a 0x28c2208c5390585)) (q (w 0x143412c441797ee 0x1ea40e887c70f12 0x9a4116841703a6 0x165c22480b70d0e) (w 0x7443e381150816 0x34a116c1d30f52 0x20aa069c1c512aa 0x20541ab8a47092e))) (q (q (w 0x943f289dd051a 0xf2c10241c58f8e 0x2d40e282a9008e 0x1ec04d819d01a6) (w 0x1f1c0b987a90fca 0x14340ae4047903a 0x206c0238bdb0112 0x6f40e987a90396)) (q (w 0x1fc116868703a2 0x34e20583e3022a 0x18a4060804707f9 0x11e343881b02fa) (w 0x20ac64a8389092d 0x1ea44d38815148e 0x5f43148025008e 0x190c35b4047903a))))))) (q (q (q (q (q (q (w 0x6f42868046838b 0x240c2868298808f 0x1dba116c6290d26 0xf240a88cf907fe) (w 0x205c116803306e2 0x54623b817d104a 0x20740a88a290b45 0x102c20880d3008e)) (q (w 0xb0c03f811507c6 0x1f1c37a82c2808f 0x1e22023c25f008e 0xac4510809f0162) (w 0x5bc0b883850546 0x1fe051819f034a 0xeec50c82910789 0x287a04fc36d0ffa))) (q (q (w 0x4fc5b240d38966 0x5462a3818c822b 0xca0c6c3830065 0x47401942118422) (w 0x8b618e8032823b 0xca12cc8ed0065 0xc34092411f823e 0x4260848032824b)) (q (w 0xca08cc1190065 0x85c0194269868e 0xa3619e8032842f 0xd3214cc33f0065) (w 0xc3410f42a9861a 0xac61c08032843f 0xca161ca3d0065 0x2b7c019431d9516)))) (q (q (q (w 0xcfe5ec8032867b 0xca1a3c30d1931 0x2a5c019434d9986 0x31e063803286af) (w 0xca155c2ab0065 0x1674019436d8dca 0xe0e6b180328703 0xd62118c30d0461)) (q (w 0xc345014359861a 0xf164e18032870b 0x104a1f1c30d08dd 0x27dc01943fd861a) (w 0xace18682b28817 0x68a0bac1750065 0x16c01941a3861a 0x386070803280b7))) (q (q (w 0x1fa019c10d0065 0x94441407f861a 0x1bc40d9410d9112 0x1a7431c8ce11a9a) (w 0x23220d9c611119a 0xad634e86c3056a 0xc3607f87530635 0xd0a208c113090d)) (q (w 0xd242d043438a82 0x1acc31883430ace 0xdf418f80050a82 0xd2624787be8687) (w 0x1982209c371079d 0x2d1438a44178952 0x33cc4fa82bf08fa 0x35342e742bf8c72))))) (q (q (q (q (w 0x2974155441f8c72 0x13d45c544258562 0x10e3028042885b 0xac2160c3650581) (w 0x2252019c0330132 0x26631c86411a8a 0xfe4211805709d1 0xfe627888d480af)) (q (w 0xf32225c299066d 0x15fc27743cd801a 0x3a46808078889b 0x12bc1ea80570296) (w 0x1e202bc44d09ea 0x340402b84f5012a 0x139c0768526812b 0x327c04a801f0aea))) (q (q (w 0x6a00fc4f500ae 0x7c2a9854d193e 0x15e0b78078803f 0x1a74464829519a9) (w 0x3a60cd87de812b 0x1dc27d813f02b9 0x44c0838440852b 0x110629488be87ab)) (q (w 0x225a226c25f112d 0x10c44844599396 0x10e1b88897004a 0x269422ec3050be5) (w 0x283a232c0ff03da 0x225c22c844d0086 0xdc431b8c1c8087 0x572226c5390812)))) (q (q (q (w 0x18e43ff445992da 0x1acc64586b70d42 0x45c04787d288cf 0x10040b2446f81e2) (w 0x10fc25680aa88f3 0x168c2b3829a88fb 0x207440f844f0f8e 0x6de07881b68537)) (q (w 0x33e2241c29f0dfd 0x122637385a50376 0x136a05ec0bd0931 0x159c32683e914a6) (w 0x122e255801a87d3 0x1f1c0e888170535 0x165c0be8541103e 0x1acc34f82ec8537))) (q (q (w 0x1c405980aa85db 0x29c40f481170236 0x1c6256843f0fca 0x13743228643044d) (w 0x1adc1da88210d3e 0x113c34586b313e6 0x205c4128139102a 0x7c40e84770b2e)) (q (w 0x134c29482d9024e 0x11f406c803f00e2 0x7a403884ad02ba 0x113c17683b4807f) (w 0x2bb40f085290712 0x209401f807b17b6 0x2dc0f48477102e 0xfc2aa8aec807f)))))) (q (q (q (q (q (w 0x123c3e3403f83d2 0xfe01f80718f52 0x2ae35c81db08e5 0x794059c4170b75) (w 0x1554055882b0b02 0xfe2248693007e 0x1c2055c6930655 0xf3a038c1e50e12)) (q (w 0x19c41e5882117ba 0x1c206cca7b09a6 0x1c601f8a7b0b0a 0x29ec03885850b75) (w 0xf1c12e4071807e 0xf4c038882b0237 0x1c601f80ab01b2 0x1c419381170f8d))) (q (q (w 0x13fc055803f01b2 0x1c62b38810807f 0x15141c48ae51441 0x75c5188bdb02aa) (w 0x6c0a984ab016e 0x2ae3d483710f8e 0x366051807b07f9 0x1fc06c8bb70f11)) (q (w 0x67c1ac82a302de 0x2ac2ac80a3034a 0x75c08b83cf0f52 0x1a4c3e386dd13f2) (w 0x74c4e7407f807e 0x207c03f80ab85ea 0x208203fc3cf007e 0x20945c08515183e)))) (q (q (q (w 0x26242968529053e 0x1bdc1e7869d06e2 0x36640b803f103e 0x14a406c847701dd) (w 0x20ac51483711312 0x207c26a81d700fe 0x1f1c08b83cf007e 0xfc40f84d50536)) (q (w 0xfc217881c807f 0x15941ff403f9056 0xdc408d803e80ff 0x1a1c414403f879e) (w 0x1af4187403f807e 0x3be342882881b3 0x8841c48b6718ad 0x1ae43058c650d8e))) (q (q (w 0xd84180411b8c96 0x67e09d825a82a7 0x1f940e987a90b22 0x64c40e855f0f8e) (w 0x20ac01f881b0bbe 0xfc40d8a0917aa 0x246c40f419381de 0x2c07741e18326)) (q (w 0x207c0f0881d05db 0x64e01f881b0326 0x69604d811f0349 0x1134102805303e1) (w 0x12e4005881f0536 0x206c0128829103a 0xf5c0a34053807e 0x9b42108789048a))))) (q (q (q (q (w 0x27fc27a84170426 0x51e1fb86190fca 0x5e00b8a630489 0x123401b8469096d) (w 0xf7c5d6842717ee 0x9dc5e7826c83c3 0x186400b81e10f12 0x13ec0a383f716aa)) (q (w 0x208c30c8053002f 0x14c1fb85e50326 0x14e0c988230c32 0x5c1fb86190bc9) (w 0x51e27b8be0802f 0x13d461f86b50f51 0x1f1c47f80530ac2 0x150c2888547103e))) (q (q (w 0x14c40b88250a72 0x64e01f881b09aa 0x13d42b08be118ad 0xe4c3a18b8d103e) (w 0x192c6ab8d0d069e 0xa7435c8817104a 0x64c4df869d0d66 0x14e00b882300a6)) (q (w 0x7443d4819f0f8d 0x14a0c9c7e503a6 0xfc40778017088a 0x11341d4401789f6) (w 0x2c301881f00a7 0x206c00b881d0736 0x239a00bc0ef007e 0x1192028c9b100a2)))) (q (q (q (w 0xdc420482ff1916 0x78633d8c8a833f 0xfc2cb855d002d 0x26241b883a883e3) (w 0x1132109c0170a52 0xfc40d839b0c06 0x20940cf42458752 0x205400b85290b92)) (q (w 0x13541d4803f1036 0x16444154245848a 0x11c43d442138426 0x169c12287e5094a) (w 0x84c0c980170a52 0x180c029419383e2 0xfc40d81930736 0xbb440d405381de))) (q (q (w 0x3be029881f007e 0x5c2ab854f0379 0x5a0c9c053103e 0xaa41d441f1994e) (w 0x5c2d481470d0a 0x14c40f80ef103a 0x7c4249882a8427 0x2074029881f09ea)) (q (w 0x84c0f8c44f01de 0x2f842d581908427 0x14c40f84f5002e 0x5d2122c0ef103a) (w 0x20540f885b71946 0x206c2278213048a 0x207427a8017007e 0x1f1c029881f01de)))))))) (q (q (q (q (q (q (q (w 0x1e241ef8c8883e3 0x1f7425488f1026a 0x7c42ab854f0326 0x3bc40e84f51032) (w 0x1f9400b8053103e 0x108c1e582d2802f 0x4d430187890106 0x23c42bd8c43108a)) (q (w 0x153c0de87dd0952 0xfc3f285290aae 0x14e27d80171042 0x574289840d1315) (w 0x79427d8bf90276 0x2462029c59900a6 0x15ac08d40ef8276 0x209432584a1025a))) (q (q (w 0x20842e284d5102e 0x5c0778abb1046 0x46e4148053103e 0x11c08d8a271055) (w 0x107a029c053103e 0x274c3a6878319c2 0xa2c12f411b8d3a 0x9441180171042)) (q (w 0xfc40d800b1052 0x4a2096c053103a 0x32c466488cb0ace 0x20a4480839a8253) (w 0x14c096881f008e 0x1ada023c03f002e 0x20842a38639089e 0x1f1c01f881b002e)))) (q (q (q (w 0x1a0451c4017808e 0xfdc289403f899e 0x1ccc1c78c20808f 0x1c06f803d11ce) (w 0x254c275400785fe 0x26c201ec13f09aa 0x3352029c397057a 0x2f546ab8a830726)) (q (w 0x1a744e9864b1a1a 0x4b63258aac81bf 0x2f3400980550bd9 0x1acc512873f0cee) (w 0x27b202ac371163e 0xe4407d413f8a72 0xe5c1e088c68327 0x7c629c8848837b))) (q (q (w 0x2134424800b1095 0x91607889748427 0x2dea01fc0fd007d 0x10f41b982c11646) (w 0x74c0dd807f0ed6 0x18e4564407f8d3a 0x9b6139801681fb 0x4be0048387025d)) (q (w 0x2362139c14106ad 0x15a44644277826e 0xa6e30b80028517 0x5a03ac075002d) (w 0x5a020c0411586 0x1ebc03c426f84de 0x1a7466e8b96853b 0x1db43cd824d0d06))))) (q (q (q (q (w 0x2dac39f87451972 0xaf610081ff05fe 0x1ca119c2331361 0x8d412b40738402) (w 0xb4e31f8b04846b 0x144176c02d1889 0x21fa193c8e70603 0xd3e001832b879e)) (q (w 0x863ce81d10041 0x1ed43df800b0f65 0xa640e5843086e7 0x4640848078870f) (w 0xa641c386ad072f 0x1edc0e687d4870f 0xdc1ab836d189e 0x72c08c815b00f6))) (q (q (w 0x4e41c3800d0532 0x2a3c515879c806f 0xd5e14c840102b6 0x1edc1cdc29918b1) (w 0xdc1ab87d5039a 0xf1e1c381cb0272 0xf1c08e8c1510fd 0x72c45283570faa)) (q (w 0xdc09c83870586 0xf1e14c877e86af 0x3c41e38cb10fa5 0x42401084011252) (w 0xdc1c381cb0802 0x224627402183a2 0xd5c01081cb02b6 0x1e821c3c2990272)))) (q (q (q (w 0xe1c1cd8a8f1456 0xd5c0e9802102b6 0xdc09c82990396 0xde49880028043) (w 0x26fa195c3a90656 0x264c29483ad0cca 0xd5e0e5849b0b7e 0x2f8a141c4fb0505)) (q (w 0x50c51543878c0a 0x56627f81588287 0x10421cdc58d1655 0x13ec0ba407b80f6) (w 0xf1e316875682eb 0x19621e1c3c30a31 0x18b40c043bf877e 0x7600e80e08303))) (q (q (w 0x262070c653059d 0xc7449b40998c56 0xc762c58496859f 0xca15cc69d0571) (w 0x764212403383b2 0x3f630880fc87a7 0x5a1f8c1ff16d5 0xff634d834b8696)) (q (w 0x5a17cc2f9002d 0x189c00b42118422 0x103630d801687ff 0x5a208c625002d) (w 0xbdc00b44218c42 0x21e043801685ef 0x5a046c08d002d 0x1f400b40818102)))))) (q (q (q (q (q (w 0x85e10b801680fb 0x5a1a0c341002d 0x8dc00b428d851a 0x8e611c8016846f) (w 0x5a11fc23f002d 0x85400b423d847a 0x86e10d8016842b 0x5a11dc23b002d)) (q (w 0x9c400b426984d2 0x91e1258246802f 0x17fa125c24b0551 0x2342134271847a) (w 0x14345d542a989f6 0x79e0f38980884b 0x1b7a213c3710589 0x38e07189f30a82))) (q (q (w 0xc5426b868102d9 0x11ec202818882db 0x23400b44318b4e 0xd04046826e887b) (w 0xbe403e80da887f 0x8ec03c407d813a 0x6bc0c680a4813b 0x29608f81a90612)) (q (w 0x47e45c80251161 0x63609d895309c9 0x57c0ae824b0119 0x6be4a989428353) (w 0x86e10d83df08a9 0xcc600785030661 0x1be2222c25d1131 0x4f403c44498a6a)))) (q (q (q (w 0xde2227cd0902c6 0x1e2191c23d0646 0x21c0b1437980ea 0x11963fb8c3688ab) (w 0x11a609e813300f1 0x1512213c615084d 0xeec0e585910276 0xe8c123447185e2)) (q (w 0x1e43d788e3066e 0x584041808d00ee 0x1a2c43f43a38282 0x91e1ec824688e7) (w 0x29fc07889eb0239 0x8fc2fe43d983ea 0x24f41db447d87f6 0x217407881f4891b))) (q (q (w 0x15841108b888927 0x125632588bb190a 0x110e5f68b690885 0x46224bc2690459) (w 0x12660ae81630496 0x8b224ecd1b089d 0x9ba250c119042e 0x1e2124c26d0492)) (q (w 0x71c0b781710172 0x115c5af40b98386 0x11409c824882e3 0x135400787310872) (w 0xffc046834b004a 0x1e54212400f8a1a 0x94342823b0d0e 0x11628683ff011a))))) (q (q (q (q (w 0xffc04686870849 0x11412480630d0a 0x2341a5802504de 0x87c12f404587fe) (w 0x100c03180170542 0xd2c0128bab07ca 0x11428683ff011a 0x135400786850d0e)) (q (w 0x218c06f400f843a 0x3c451860b113e 0x8f41a08986808b 0x876022889d00c7) (w 0xea444d8615069d 0x87e00788a3043a 0x874137c29b08e5 0x5b21a7c00f1146))) (q (q (w 0x118430a82010006 0x1a741b886b31432 0xf941a7889a87cb 0x3c451821d043e) (w 0xda435e8c2e843b 0xbfc34e8ac5072a 0x8740c9884c843f 0x309c10f8434869f)) (q (w 0xea41e08053044a 0x172423984b90c6a 0x11434e889f10c6 0x130a022c21d109a) (w 0x7e424b405386ca 0x116c30885db02f2 0x194c34e80950c72 0xd7c1bb87d50802)))) (q (q (q (w 0x249461680530986 0x11444d834f0722 0x218c34e821d109a 0x11600788a3113e) (w 0x228a01bc3a9006d 0xc3a029c00f0656 0xed435e8bbf0466 0xe3c17f846300a2)) (q (w 0x5e61a08a44812b 0x228a10ec00308e5 0x87e44d800f04de 0xaec10f86151375) (w 0x21340bc82db076a 0x218c0298371012a 0x229400788a3113e 0x11fc26e4053808a))) (q (q (w 0x109c44d421f89be 0x8ce43f89090d16 0xb945bc82af11d5 0x228c14d823284df) (w 0x1d3c6a84233801e 0x79c32082e71306 0x8f420685fe8577 0x3c10e88a285b7)) (q (w 0x227c0f382bb0cd2 0x9b20f3c053008a 0xb6442683410822 0x21e17a87b7010e) (w 0x1c9c182805101b1 0xbfc31d802d041a 0x227c4318291010e 0x8cc0f381f906e2))))))) (q (q (q (w 0x10442ee40879136 0x273c0e580c107c6 0x331c0c185448183 0x3043db809b0146) (w 0xacc22e828f06b2 0x119c29481850faa 0xbfc31d80f1005a 0x14c02288a5113e)) (q (w 0x79c0fc83710dba 0x72c6a8889b0466 0x1160078087139e 0x1144268341140d) (w 0x8cc0438d510712 0x1c82022c89b0752 0x3022029c37706ca 0xf1c0da894f1342))) (q (w 0x1d0c35e866f0e26 0x1d341ba83ad0762 0xf62043c6390c22 0x1844001887f1212) (w 0x104c00788a3008a 0x114308800310fe 0xce2007c00f1146 0x458476))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,1491011),(3,262474117966281354402810994707),(4,67),(5,123703179010133),(6,163),(7,15033172055),(8,1013428675763691668),(9,14647097636781151133702),(10,1013431426018943109),(11,8560118009300832550952),(12,50583239294995),(13,14631420108),(14,77077212075463598836686900),(15,15101255893),(16,12281348129),(18,2040039),(20,1459212463857246217),(25,631416521395984781813470076980),(26,972878685320429701),(27,8264686333359188254772),(29,8117414157133615939717),(30,122060220194936),(31,414377899526103069),(32,1121520009051865141),(33,14362280022),(34,828762946817548328),(35,15503990999),(38,47832446869511),(40,34088551882759),(41,32040076269394694353723408),(42,18279035134983241735290211186082431020),(43,86322065752196),(44,64078381673879059237888041),(45,55616048406948653157752884),(46,113260906021007),(47,112710479126663),(48,572014334193680454),(49,15503646760),(54,9740317738225044078596),(55,9371648620262064889941),(56,53332153065504),(57,486445941139087401),(58,9195020328),(60,9798992004),(61,882795697455374469),(62,7674624745369370665000),(63,4685950429614276362257),(64,9195003944),(66,59380138156085),(67,20937795367648283765832886421761146913),(69,3837170492802037260324),(70,1122344),(71,30240126771220),(72,27808430067862573416587269),(74,32039744250527063038402607),(75,981897979001675909),(76,4021651445437459374084),(78,824250550828695592),(79,3557138464),(82,77076068386338228367564852),(83,7969925792728068792453),(84,15053020601239342817346),(85,6509994001),(86,32038821863774984626946052),(87,5476443726140886613743508215889926),(89,8302034753247485034656),(92,549702807765550169408197017732),(93,15503892663),(94,8781650092566125265071),(97,468430992672546863),(99,6789068418397198057524),(100,55528894382125),(101,1013397887156125831),(102,118759605141639),(103,1237124),(104,972878685320437892),(105,8302016734450324480084),(107,15101288605),(111,4685950433464244953154),(112,4685972954210288287802),(113,29319550552490896521216004),(114,55616122157887351930658825),(116,9150598488138068492316),(117,57181383335989),(119,1892567),(125,8523333685),(126,66527232229412),(128,222109872504885),(132,10000425012),(134,116556286443604),(135,17614360195764928077464281604348329988),(136,6612323053149434420283905973493782),(138,127008023158919),(140,10000310324),(141,38387379746923139444678722),(142,14295408692),(143,8053940326),(144,69218862224589580804358277),(145,117108525670452),(146,7822122130718134927413),(148,164712784304815400008827147735835892482052),(149,32040260853936719080628262),(150,572014334193418278),(151,21103644608691702647850617573237776428),(159,59380138156052),(161,100615851245715),(162,7969714102104635900050),(163,123709958054071),(164,1148538315999994006),(165,123709353992340),(168,3136216726102398369804),(169,3959857172),(170,9408771827179080302737),(172,1153045213960839328),(179,140203303690447),(180,698236568946338024480699547666),(182,2109620688964945342835172097466404),(184,2555846082366163945044986089291842),(186,118209849327668),(187,436901396831920160),(188,17114259496),(189,1013428675763691656),(192,33551454981412405790564396),(195,418865005472260125),(196,29319845731931171890626592),(197,2150098844208105591414070947512326),(198,999917328064774230),(199,8191340761509778399374),(200,118209849516192),(201,8523276341),(202,549493036447866899),(203,69826236555293),(204,9371959417022582866041),(205,8301998720048258031644),(207,262473514868579249871428952104),(208,68010121097625910757654649),(209,614083548195143307569361199157),(210,66497856775238581174181940),(211,17614360247760827874246398087079804932),(212,74961370629289954537275445),(213,101165003055239),(214,57180980633648),(215,140202161930326),(216,8486515701484524347494),(217,38387859362267405551681589),(218,468430991934283783),(219,81922139529261),(220,116558702321757),(221,53331481591825),(222,14905541226988338339893),(223,314470321470447075263718572076),(224,14905541226987667136544),(226,55531511849020),(228,7248552027),(231,53332622417937),(240,67626139557933),(245,1182075622925584638699248678375628351238979588),(246,3173222820734921252885),(247,123709958054038),(248,954863183070994486),(249,262474724126444744934194225181),(250,7969952787933996818492),(251,1013428677843779720),(257,140203236532439),(258,53332153114692),(260,123709353918621),(261,10773132750418941878276),(263,10773348927599370608644),(264,95118829191208),(265,7896161326732369723446),(266,125905692565544),(267,90718635196456),(268,4685945929314257789010),(269,8560320655888888143912),(271,47834259382294),(274,391858251249393671),(275,17614218290707897049534109230584750124),(278,846777896022474804),(279,468430992672481327),(280,74961333735801807118172213),(282,727940178934492593807220351012),(283,100617059360808),(284,127005338427432),(285,100616522227752),(286,127005875298344),(287,127004801294376),(288,127005942538415),(289,2150158272886810824055760099852332),(290,671091873842372649),(291,569519521424225352752196542505),(292,574473698252265853157117050920),(293,1116994424627699753),(295,534838459464552835211485028361),(297,3691372576),(300,6936696433976699617332),(301,8191322731717904744593),(302,8523710524),(303,2039860),(304,12818833511),(305,1008892638194090080),(306,8523669559),(307,4161183785),(308,12415565864),(309,17614299400537456790225941803330404373),(310,8560118009300698333224),(311,14905446623357677412390),(312,1044962120432017448),(313,118209782341684),(314,67077457747997),(315,101165808386183),(316,172881056695237271456018378784256697712644),(317,1806001728584532012),(318,12685009052),(319,8302034751047588905117),(320,14647106643980540108804),(321,1761487),(322,117658213859389),(323,572016533216993328),(324,9445746396066469290144),(325,69825498636350),(326,101717106917416),(329,463926290647785513),(330,118208238616711),(331,232759024621528839717965176836),(332,12416639028),(333,66526292647977),(334,127008022511748),(335,67076719624269),(338,123709890871453),(340,1044953324339101736),(341,9408623198495906701364),(343,1819512527802261548),(344,851275997957562420),(345,8744747570827816501301),(346,314468810054886610900305330238),(348,8523317295),(350,79328117759321851060638122166286821143110069889867813),(351,2150192940043946080510455950180393),(352,224857241919534),(353,17114259508),(354,65289853040595266313822249),(356,139654017433777),(357,136904230830164),(358,53332421566486),(359,1116974629257887796),(360,1459233355115044868),(361,572014334193565773),(362,139654017433743),(365,1040457421293019176),(366,1576329145255452749),(367,136353737015396),(368,21103644621060826027381917074181128198),(369,56628540153892),(371,3959857188),(372,1116993323036344440),(373,136904298651784),(374,3099219652964123844614),(377,954842291477291049),(379,97318524297256),(380,97318390079528),(381,1148554809277939869),(382,8191322751507100000309),(384,207992666979528472166406479893),(385,6510051345),(386,1751958533391704108),(387,2190757759855823119718147621781548),(388,140200551743650),(389,572010483016982557),(390,46733271146501),(392,69822679785501),(393,32040223973969267557703684),(396,1013428675763306548),(398,9408875425915441774749),(401,69822255308792517060386856),(403,25389729855899471700000789),(407,77077544396111991228653718),(408,8560325195777566638213),(414,118208037281844),(415,972878685320290356),(416,12416639016),(417,3579060193707361107997),(419,12685008949),(420,136349106503709),(421,16711622696),(422,7969961814928219332660),(424,6510329873),(425,101167352086678),(426,140200551833772),(427,9445746397709762961441),(429,69825968332848),(430,118761551667357),(433,262470492037476332792990400541),(435,262463237633904823839481896966),(437,14905446623357610328096),(438,6789185535631103860788),(441,9150598488138068394000),(444,80273543823400),(448,5192928282917045557585681981571124),(449,12752183348),(450,9150539909450900611122),(451,56631627538511),(459,10000318516),(460,8121049129),(461,1148544913069760719),(462,927853683961716870),(463,7637731257222756966536),(464,12913288357932668928060),(465,9408812373321232867476),(468,1876020),(471,14295408774),(473,1144041864204501158),(478,100615448461398),(479,32039855012066195602448388),(480,69822679785517),(481,262472003489934794403223273493),(482,59243416400315122732539956),(484,6174646332),(486,7969961794035753451574),(487,1744948),(488,1459212463857246212),(489,631415917375819351915316256820),(490,923326994590113926),(492,972894624480534588),(493,117110337618053),(496,127558852468871),(500,468430992605634639),(502,262474421489161483201370275844),(503,1468220762757849094),(504,2150150837085366486082543937691666),(505,2150158270771006118242927549612052),(508,140202162692303),(510,1153058409375531048),(511,16712015912),(512,10537312308),(514,6376087612),(515,66527366406229),(516,6174449684),(517,86321663098932),(518,128108608659496),(519,46733270949908),(520,15638241320),(523,15101280465),(525,69825968529475),(527,2150192940043761667114563650568236),(528,15638257704),(531,7969952773090388123689),(534,8560329705424642769032),(535,17114521813),(536,3579096242846217764896),(537,140200082071718),(539,391843405895991315),(540,972885833756622981),(541,127008962699430),(542,1044936280432230440),(543,1044935730005311528),(544,9445746394409080692769),(545,65289927034751440615432254),(546,1144031960344739900),(547,123709488275639),(548,32946660030213413698650141),(549,104465886789684),(550,1044961014141591605),(551,7969822202790014943364),(552,2150170653798176453410861072367660),(554,7969822190144960208936),(556,7969714097155893919830),(557,8187912261),(559,1148544363716337824),(561,279256165937225769),(562,972894631326097541),(563,2150163217090148449205513728860164),(564,12282159236),(565,3837138962656239214599),(567,7896165812187706089525),(568,9445881501853313105961),(570,116558702215229),(572,7969822190145429897268),(574,1071984270166253608),(576,572010484829167648),(577,314473645795076574162090213437),(579,59243416400319521383055493),(580,17614238553307437315169369662513266692),(581,119860794851473),(582,828762946816933920),(583,237585),(585,65289853040595266313838645),(586,534855083523314625403381678183),(588,614083548195143307568555794473),(590,7969952807730508202120),(592,846777893941313576),(609,8523317303),(614,9150413823506755076216),(649,15101255878),(653,50581561843748),(654,1270067325613342747),(663,436899197472735261),(667,212945636320753039272520499204),(671,53331481591837),(674,9445881505701604622486),(677,2150173130585465956269840052797468),(685,140754602672223),(687,53332622876701),(726,11878703136),(729,36059609722020470617676920475280834696),(732,7248511029),(739,963850594338021462),(741,136349576364152),(742,4501496501875354517541),(745,999919526551462038),(748,10805313564),(752,1148538314254688406),(755,7248511005),(756,10804756496),(760,144297005587189137069596036043523271991300),(764,463926289976598566),(785,69822679687200),(791,7248453661),(793,12818833502),(797,3691421716),(798,1117016417612955768),(803,1148554259388268664),(810,572024229798355023),(811,6107603004),(821,794653),(822,17181712591),(850,463901001746030614),(862,47832917008403),(864,314473646016437503046470615084),(871,140754603008175),(880,436900846605959197),(884,139654687866980),(885,1751958533056086060),(886,1823994134176776196),(887,855785096552431751),(888,572024230133956655),(890,5704687645),(892,4021795574920528740398),(893,7969952807728964673672),(894,3350793),(895,38386863166017186210267197),(897,3318031),(899,3252501),(900,123709958094993),(905,59380607868976),(906,262470492037476332793191841836),(908,17114456239),(910,3318043),(914,3318049),(916,57181383196708),(918,9372062948129248026677),(922,3252519),(927,1783483730447679532),(929,1819512527466643500),(930,1842030525603495980),(931,14352044320389790793794),(933,454914143926263849),(934,884795),(935,38085074311363111413989420),(936,70126220825214540153864254),(940,3252549),(941,8301953676907440742550),(946,7248191508),(947,3318087),(949,14942340130748496445506),(950,218259904036963),(951,14610298737421724516418),(952,224307217989731),(953,9445881505701738938530),(954,3318111),(956,33551491928950896100589612),(965,1026900988382969956),(968,1143994578694602878),(969,963850593599782998),(971,6778429485),(979,490941842641690628),(983,15503909011),(984,972895729361354888),(994,8560320693277115916424),(999,2150098844208105591415719610859524),(1005,495453140125351953),(1013,544755884492395821133022265478),(1014,2150098844208105591415721020260358),(1015,86321663098964),(1016,1117012568181407864),(1017,140202833797267),(1018,4462664967282427898093082556563588),(1020,14429618321),(1022,7315234848),(1026,114905475432480),(1027,3221463057),(1028,53332018634781),(1029,69825498619957),(1030,1013430327178879126),(1031,53332018634772),(1065,7181353014),(1066,3689691126247949647876),(1070,32989040254996),(1072,414377898989232148),(1075,17614360195764021198591594200123359236),(1079,6510313489),(1081,70125667355336137044459652),(1083,1116972980930379896),(1084,59380608016401),(1091,46732935602205),(1113,9371648620261259255829),(1122,1035927977974374454),(1124,8523595838),(1125,51682885672982),(1127,572013781216305193),(1129,828750302903713925),(1131,279253416822562857),(1133,131401304367238),(1135,136349240860792),(1136,876597),(1139,34088551882774),(1143,116558367064148),(1144,123709488226454),(1147,495453140528439366),(1148,14563606612),(1149,14563606624),(1154,17114603735),(1156,14563410004),(1158,14563410006),(1161,136903426236500),(1165,1843415),(1166,127008492937366),(1169,140202229817479),(1172,81919253839900),(1175,4021840605965778468868),(1176,1026943868463816800),(1177,30240126828564),(1181,968383332164452484),(1183,1144039658134380649),(1184,12818186272),(1185,17114530007),(1189,17114652887),(1190,1044953874564694152),(1197,8818516559115780128904),(1199,69825498669118),(1200,126459139006569),(1201,118209849516095),(1202,1026920778719633462),(1203,1116979029653659768),(1207,972865490979569797),(1208,454896551404675113),(1209,486445391383175204),(1212,67076719288349),(1214,968361890882420881),(1215,4026867744),(1216,3557179428),(1217,3691421732),(1218,53330340814877),(1220,8523579452),(1224,3557138473),(1228,3837138962656239099909),(1231,262463237855265752722788368388),(1233,123705125666961),(1234,32989040255012),(1239,4058752127206357917734),(1240,34088551882790),(1243,6778748981),(1244,55531847458869),(1246,53330475032593),(1247,8523710556),(1248,69822679785510),(1251,125356540272694),(1254,4161085472),(1255,3557163040),(1256,9445746396616224645215),(1257,999469),(1260,120411020517526),(1261,3557105696),(1264,69825767153749),(1266,29140413947945),(1267,572010484829167686),(1271,7248511027),(1272,486445941139210300),(1273,6174695484),(1274,59380607877161),(1276,140202431127709),(1277,436895897662758932),(1279,127008694296791),(1280,122060220833975),(1284,53332622876704),(1285,140203706245310),(1290,30240126844950),(1294,2150098843603716459575852614696964),(1298,50581561843732),(1299,2089175),(1301,86321730322579),(1304,936835043887792261),(1306,436896998315434013),(1308,46732801359901),(1309,17114800343),(1311,968391030222250120),(1315,69825498636343),(1318,81917643235378),(1319,4464575966839121977352),(1320,1026937271394050132),(1323,299612925378793129475670614032),(1324,69827176489054),(1325,15503966423),(1328,8560320686679240712356),(1335,314470321470415540720478142508),(1337,117110270566547),(1342,972878685320487045),(1343,8188108860),(1346,140203236384913),(1348,468400752277233669),(1353,59379332644893),(1360,140202632265839),(1367,8523726910),(1368,100066027610166),(1369,126454307012669),(1370,140754602934335),(1374,1013430876934627488),(1376,9371981942711529709673),(1377,55529364168745),(1378,69825297080375),(1381,53332018831392),(1384,572013784303329321),(1385,15053020599039849799746),(1392,66527232188501),(1395,136354743525417),(1396,83021651173429),(1397,572010485097603104),(1401,8191210140627239051399),(1403,3837386693623241170985),(1404,1117015317564457080),(1407,1148544913472348350),(1408,391843407506776071),(1412,66527232278596),(1413,15301673027),(1415,69822142816288),(1416,8523653180),(1419,876636),(1420,117108458160156),(1423,753723),(1430,28412966872730374338822148),(1432,140754602934455),(1433,58830852235300),(1434,32039854985043497655443502),(1437,3136266277794537988117),(1438,238713322386726929),(1440,57181383336013),(1445,123314344747336098625716290),(1447,468429892825489444),(1449,8523595835),(1454,117110202990646),(1456,7859132660222821474341),(1457,1148554259455525054),(1458,127008023158934),(1471,118761685704839),(1474,463926292258414633),(1475,127008492937429),(1478,122408425186410819356295234),(1480,1004420928631717972),(1482,51682885427219),(1484,57181383295024),(1485,53332622442525),(1486,571987392802971689),(1496,3837386668332997222436),(1497,1153061707776245966),(1498,8523726942),(1500,8523653173),(1501,1008885487811149856),(1503,56628540227631),(1507,1148538315999994054),(1508,631416522428763731119649030182),(1512,4058752127205888040982),(1513,38085258972461381534007340),(1514,8523669598),(1515,60480119676976),(1520,122060287959223),(1528,118761685311583),(1529,972878685320413319),(1530,972895729361354900),(1534,7248240693),(1535,69824693051421),(1536,59380540940324),(1537,53332421566496),(1541,15301812291),(1542,6778429481),(1548,6510256195),(1550,53332018757692),(1555,549493036112338997),(1557,572010484829167645),(1558,69827176546359),(1562,67076383744045),(1565,66527702065219),(1567,8302034753247350333585),(1573,140202833797303),(1574,81917643251765),(1575,85771571437601),(1578,118757323341969),(1580,828750302433935505),(1581,53329871052829),(1582,4161183776),(1584,70126110225840184721842312),(1585,53330475188253),(1590,15503909047),(1593,67076719550524),(1594,69822679785494),(1595,1148541614803345562),(1596,29140413816852),(1597,1153061706366836926),(1598,97318457409577),(1599,8302007711854417330324),(1601,29139809837073),(1603,8302034751047588880529),(1605,50581092057133),(1607,752158315597078536),(1609,53330340814865),(1610,6510067729),(1614,4161241129),(1617,382838957366747165),(1623,69826371133527),(1624,53332153114644),(1626,454893802491289620),(1627,314468810017979606455774847022),(1628,47832447107091),(1634,57181383131172),(1636,215421516141055859897210675204),(1642,2576128491667288936085707345477676),(1643,1116979029250982008),(1645,117662039179350),(1648,572024230133956687),(1653,6510329885),(1657,7382802473),(1661,414377898989232157),(1662,46733271146525),(1664,14765695109),(1670,8523669566),(1674,507949),(1684,104465954168998),(1688,7969961814929762943112),(1689,7342691439533838475398),(1702,7248502869),(1703,262474118076930293647676858374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751072 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23dc5da80c308a1 0x1a742e28a6f0d86 0x191410385d68183 0x60e11589ae81b3) (w 0x6a0c2c2ef149d 0x105a0f3c2890b06 0x13fc2e085bd0a9a 0x1d40408078841b)) (q (w 0xa9c156826c80eb 0x8ec0a78338843b 0x3c446414f851a 0x2124001884a8467) (w 0xa262c88b3084db 0x67e4dc8539033d 0x168a108c21106d9 0x216c0dc84750862))) (q (q (w 0xab61a08d30854f 0x17b215dc58508bd 0x18fc3bc42d987d6 0x77c15d405580aa) (w 0x9a410882aa8577 0x5241ea801a8423 0xa0c491813b0352 0x43a0a4c4fb001a)) (q (w 0xbd43ed410f824e 0xbbe36e828885cb 0x67a187c1d70461 0xcae001819f9126) (w 0xc19581791095 0x234c083809c8657 0xe9409c815b0666 0x2760eb808d0682)))) (q (q (q (w 0xcae001832b1119 0x2584305844d1139 0xcae513832b0c06 0x2341a08a7d089d) (w 0x293410d8458869f 0x7941a7826d05fe 0x142404686f50336 0xdc4005888f0822)) (q (w 0x14240f2834e86b3 0x182c0758358869f 0xcae513832b0362 0x7742f081550035) (w 0xccc11d87ee86b3 0x4e41d281d702b6 0x74415343338682 0x166c64542a78fa2))) (q (q (w 0x190c2dc409f813e 0x1c54135853d06db 0xe2c166821f013e 0xc9c17680e3165a) (w 0x18ec5df81b5005a 0xccc42482ff1306 0x2341b882a702fa 0x21f4441885b110a)) (q (w 0x87e195887f144e 0x19cc33a864d0df1 0x105c1b9850f05ea 0xe2c2dd87090936) (w 0x49c23388e70a52 0x3c40ef85850352 0x260c31d8bbf005a 0xdc415d884905fe))))) (q (q (q (q (w 0x216c44286930a12 0x87c513832b1106 0xaee208821a843f 0xbfc135809f052d) (w 0x27e31d8983005a 0xcac441860b043d 0x1adc01787a6843f 0x1f2c60e8657081e)) (q (w 0x12943d681e31562 0x7c42d185a708f6 0xe8a0f8c1cb109a 0x5d40f8814f072e) (w 0x7c610f84fb04d2 0x10c425283770bd1 0x5d40e585a30b4e 0x14e418f800504d2))) (q (q (w 0xc411785f084d7 0x5d2117c5c51612 0x1f54134832b83ae 0x300411786b70a8e) (w 0xea444d86390e9a 0x87c135889f113a 0x3c409f41f183e2 0x223c02d8639027f)) (q (w 0xc44682690752 0x5d20f8c1f1043e 0x2a82117c26903be 0x8bc0f8426b8712) (w 0x90c33a422f843e 0x2a4a121cd4d0e26 0xcce34980e9050a 0xcca1b9c1e508f1)))) (q (q (q (w 0xc1d4888f0c72 0x1424046826906e6 0x87c0f8822f0667 0x7c41d4896083e3) (w 0x8c1df41f1843e 0x2c24477852d0a7a 0x22140eb815b018e 0x1714200826910fe)) (q (w 0x2341d4888107d2 0x220c305887d043e 0x8be51381f110fe 0x1424046826906e5) (w 0x8be10f822f072f 0xc621d1c1d10a5d 0x15241df43198a12 0x1adc01883870d3e))) (q (q (w 0x22145848cc514fe 0x220431c85c50c16 0x8bc3e884750752 0x289c43e8883043e) (w 0x2314136403183e2 0x2274203888c83e3 0x215432682d8843f 0x1acc31f87a70cee)) (q (w 0x14e460e86570d6e 0xaa41ef829c845f 0x10ec11f83f70842 0xe6c4a6801a85b3) (w 0x108404684fb178e 0x49c197438787ee 0x8844d88a150712 0xc2197c5910bfe)))))) (q (q (q (q (q (w 0x10842264387870e 0xe6e1c382330062 0x67e001819f04d9 0x89407b80ff125d) (w 0x12e46588205010a 0x67c4b28611111e 0x67e1c382330736 0x5c15083550669)) (q (w 0x10840468341087e 0xc40cf8355847a 0xf5c63b81a0833f 0x57403c85dd01da) (w 0xa940f2821b0566 0xc540cd80f103f2 0xbfc0468a390c76 0xdc42cb83550426))) (q (q (w 0x67c101850902ce 0xfec076c0310842 0xace01884210bfe 0xc4159823f01d9) (w 0x223c30880ea81db 0x2c018820301da 0x4c403a40eb833e 0x5dc1b140ed82ca)) (q (w 0xc7c002853b0abe 0xbe406d41779596 0x9b20cfc1d90142 0x8f421941d992ca) (w 0xea40ec423f851a 0x3324166812883b3 0x7441d181768253 0x814658802f0252)))) (q (q (q (w 0x4fc063402f911e 0xbc13485390c72 0x76429c83a9162e 0x3ac018823f000a) (w 0xdc446402f870e 0xbe1c380eb005e 0xde01782030061 0xcca063c0eb0751)) (q (w 0x31c447861101d6 0xbe017800b006e 0xc41fb842104e1 0xdc1978848806f) (w 0xbc018842107ee 0xc9c1828704806f 0xc2063c02d0206 0x1ff40c040eb86aa))) (q (q (w 0xb942d281ad0716 0xbd42528c9510f2 0x1c41b1412983a6 0x1c60e883a30a7e) (w 0x27c1038007018d 0x21244c1885d000f 0xa9c1b8817d01d6 0xc42ef803710fa)) (q (w 0x4fe017887f110a 0xd0c4c180070c75 0x19e41128d4e800f 0x1e5c53f812b17fa) (w 0x23ba095c3710c72 0x1424046815d0436 0x77c0958881081a 0xdc431d809501e2))))) (q (q (q (q (w 0x21f442d88850bbe 0x212409f8031006e 0xb5a01bc02f01d6 0x8e41d380b505ee) (w 0xc400682110cba 0x2d601782a7006e 0xeec2b385631669 0x12940dd82530b4a)) (q (w 0x2d43d981d305ea 0x21f443f885b110a 0xbc0758849070e 0x9a40468318805f) (w 0x522017c02f006e 0xa2401bc7cb03ae 0x2d634986dd1012 0x99c44880c30e9d))) (q (q (w 0x19dc35086170536 0x146c35981fb0c62 0x1ae405a853906e2 0xa2410f40b5805e) (w 0x1a4c36e80b5109a 0x30e55a8266816b 0xbc34986dd0b22 0x2efc58f805481d7)) (q (w 0xdc44f28657010a 0xa6c07588910a72 0xc7c00282ff0c2e 0x15601780b50732) (w 0x18ec09380e5149d 0x15444e86a505e2 0x1a4c05a831f0496 0x3dc00c4055805e)))) (q (q (q (w 0x1bd434980368033 0xde02a857d028e 0xdc352812703dd 0xde01780550afa) (w 0x79431d80f117e9 0x13dc12588870fb2 0xdc3498c4b10a2 0x117a01bc055005e)) (q (w 0x1614017897f0396 0xdc0f8805506e2 0x7ec433863a810b 0x293c171804b004e) (w 0x21417f822b0d4a 0x6c442f889305e2 0xbc02a800b006e 0x12e00987ce806f))) (q (q (w 0x164409d891d006d 0xda43508c7280ab 0x2d62358a14810b 0x303444786190899) (w 0xa6c02a888d006e 0x59c0d040e5805e 0x174c284861904fe 0x303444786f50336)) (q (w 0x3940ef8585006e 0xbc14d83a50272 0x2d4025403780aa 0xe2c1c78a1d0e7e) (w 0x3dc07f899108c6 0xdc401b821310ba 0x165c449885f0c2e 0x15414d80e505e2))))))) (q (q (q (q (q (q (w 0x250419b4037805e 0x12e14c80210282 0x8ac196826b17a1 0x168c1c4855a80ab) (w 0x2d629c82f10772 0x343e5825b0f59 0x26412140e58276 0x293c327802701d7)) (q (w 0x3454178818305c6 0x96c3dd412b8c2e 0x4ec072812b1566 0x2c7c58b8c19001a) (w 0x32740e981d10a72 0x1b7405a8021156a 0x164401780370d26 0xd9407540b59296))) (q (q (w 0x185c4bf825306ea 0xd9409540e585e2 0x14c418340eb993a 0x11c404c828f1792) (w 0xe241d6838b071e 0x293c01380e501d6 0x12c426822b05c6 0x218c34986dd05e2)) (q (w 0xbba025c617113e 0x12c44e40998d26 0x296c05a802f006e 0x15f402a404b8b22) (w 0x1562be84e7024e 0x212a025c9050095 0xdc017829b0586 0xafc46b40b58096)))) (q (q (q (w 0x1adc4f782c103fa 0x2e6405480fd0392 0x2c7c1d4888f0c72 0x224c42f80370a72) (w 0x2d4446861705e2 0x2a6017829b0096 0x90c31c83a9111d 0x94c1dd837506ca)) (q (w 0xa6c178889310be 0xdc0178617016a 0x7f466240e58096 0xe2c1d4888f057e) (w 0x224c42f8c9d0cae 0x3ae017829b0c2e 0x1ddc12a80c5094d 0x1c4c12187470446))) (q (q (w 0x18e45a08d4d13ea 0xdd41b283a9111e 0x217c01b80e501d6 0x185c05a85971126) (w 0x12c14d80a905e2 0x2644244037805e 0xdc4248c4b006e 0xcf427d81448097)) (q (w 0x261204cc1d70802 0x262054c7d108ea 0x1ae45c8813b0186 0x1b7401780370152) (w 0x2d601b887f0d26 0x22e17f808b06cd 0x13d402a82031105 0xbc0258617016a))))) (q (q (q (q (w 0xd845e9404b806e 0xb9464989bd0ffa 0x15630b81d310f2 0xa840ce848700ad) (w 0x3541638c7d0546 0x12c43f7805781b6 0x28c02f83d70112 0x17843d981550036)) (q (w 0x2a402a888103ae 0x21fc44286b9181a 0x212409c83a5005e 0x1a9415e4055806e) (w 0xbb404a838b0ace 0x99c0168b2d01c6 0x18ec4c1807106e2 0xbfc4f28b010c2e))) (q (q (w 0x12c43e887f00aa 0xdc017888510b6 0x295a054c2c300ab 0x122205ac61705e2) (w 0x32e401381d3094a 0x6d41718a4f016a 0x2d630b82f10456 0x964236807b00f1)) (q (w 0x35416382b107a6 0x1004051805f01b6 0xca03dc08903ae 0x31f2019c58b02e6) (w 0x1ec061c2c70542 0x28c25880db01aa 0x22454280330036 0x2d444181290f66)))) (q (q (q (w 0x1004054884903ae 0x216c442800d054e 0x21fc43e802f0c2e 0x15602a804b006e) (w 0x25bc30c83e100f1 0x70c0b7845f0a12 0x72c3e885850272 0xe246068881139e)) (q (w 0xbc01b805504ce 0x10ac69984288153 0x12d430c89a30112 0x70c0e380b11212) (w 0x1ecc2c2813908be 0x22041c480a9091e 0x273c60682670396 0xbc02a8597001a))) (q (q (w 0x89a054c0371092 0x2e5416e8405035a 0xe2c15783f10eea 0xdc41338983012a) (w 0x2a417f89e50c2e 0x165c42d88850d72 0xdc025887d00aa 0x25601782f1005e)) (q (w 0x242412740a98586 0xc94190825504a2 0x17fc477875a8163 0x220410786190046) (w 0x33cc3898180816b 0x8ac44180b50c72 0x1c9c1c582f10442 0x1bb205ac885060a)))))) (q (q (q (q (q (w 0x32e412a804d00d6 0x9fc30b82af016a 0x161444285971212 0x77c17888070fa2) (w 0x21f404a80a91092 0xdc017885b0096 0x5c426e404d80aa 0x1a7c4fa87130d6e)) (q (w 0xdd44e986410cf2 0x147421b40b585e2 0x1ac3768105172a 0x1c7412882570452) (w 0xc14157804d0e0a 0x22141c580b1016a 0x21240ef85970c2e 0x24a435c885b0152))) (q (q (w 0x21f402a82f1100e 0xdc04a802f0096 0x8c0658078809b 0x19c484815c80d7) (w 0x1ac50e80b184aa 0x216c44281c302de 0x1ae0ef85970c2e 0x49c47780230159)) (q (w 0xed435e836500d6 0x1614442804d1a2a 0x24a43e880a91092 0x21f402a82f1100e) (w 0xdc04a802f0096 0x21c1d48880809b 0x2c442d88850446 0x24a40ef85970c2e)))) (q (q (q (w 0x23ba035c2f1100e 0xee41da806b014a 0x201c3e8804d0712 0x2a442482f1001a) (w 0x12c43e8055012a 0x13601b86b9005e 0x1ae140899904a9 0x2bcc03c4087864a)) (q (w 0x2dc15240ad91de 0xd7c0568a31034a 0x74019897f01a6 0x343e8892903aa) (w 0x1ecc0ef85850b2e 0x2b60d683a0803b 0x13744f985290e11 0x21c00e8377015a))) (q (q (w 0xabc39f871f0eea 0x165c30b8885060a 0x12c43e858505e2 0x15435c802f10b6) (w 0xe2c1c4804d0f66 0x2a44248095071e 0x115c3b7401d806e 0x27d438986b7010e)) (q (w 0x274c32080b50d3e 0x185c442801d06ea 0x2a442482f10b2e 0x216c025887d00aa) (w 0x7635c802f006e 0x88c391806b0659 0xed41bb805303aa 0x13400e8d150772))))) (q (q (q (q (w 0x221417880a91092 0x1542cb861710b6 0xbc01b804b10fa 0x454487ec803b) (w 0xdd4010897e805f 0x50422540379322 0x13617f89e48097 0xdaa029c13906b1)) (q (w 0x8040b6405584de 0x21e1b8846280d7 0x25631d83271305 0x1a4c36e85911765) (w 0x24ea054c01d07f2 0x2341ed84e9147e 0x2b627883410282 0xddc67585410861))) (q (q (w 0x7400f80a88163 0x2c60e880b08153 0x164400e8b870151 0x1be037888a8153) (w 0x2d608381130f21 0x18c43168c2d10a5 0x70c0b78074816f 0x26f435f82e4818b)) (q (w 0x1444cf40cb86a2 0x34e5ce839108c6 0x26c05083090171 0x75c3d8409b801a) (w 0x22d430282de8143 0x39608b87d68173 0x110a059c9d90165 0x2ca075c39115d2)))) (q (q (q (w 0x1152059c57f0276 0x14e444540fd83d2 0x13e41ff869a820b 0x4ae4ec801a8253) (w 0x6a09fc5b50855 0x52627a88f1101a 0xac20aac0810575 0x343b9416d801a)) (q (w 0x5c6006887282df 0x1fd20b9c00d0555 0x3449d4177801a 0x606006821082fb) (w 0x1ea052c00d0149 0x34019407b801a 0x3600680ac8067 0x1d2056c0d70035))) (q (q (w 0x328c42b40d78216 0x10bc460418386fa 0x22d427d80b901d6 0x2e444388888173) (w 0x87410a85dc8173 0x22b41eb835301d7 0x1fc424a86030c0a 0x50427d828313b2)) (q (w 0xd042668341011a 0x2e442b8141116a 0xdbc0e8897f0fbe 0x63205cc8a30fbe) (w 0x234210894d15f2 0x316c1fb84fb09aa 0x2e63ef88a30172 0x22220a3c57f028d)))))))) (q (q (q (q (q (q (q (w 0x2e41b7801f1946 0x312c460418d8fbe 0x215c00f888917fe 0x2e63ef80b9031a) (w 0xbfc07980f90a6d 0x66e17f8384831b 0x58c0af810700e9 0x41c0be84e8833b)) (q (w 0x75c09d815d12de 0x2e4046817d89f6 0x55c0a188768343 0x25bc0c8817d00ee) (w 0x233c09d885703ae 0x13ec05c88c10342 0x22b205cc8b5144e 0x14a0abc9b9089a))) (q (q (w 0x3bc05c417d874a 0x22cc4fd87e08173 0x69648988488343 0xb4a0d6c36f0615) (w 0x6d62b28b8d15a6 0x229a0ddc293115d 0x303442741d9981a 0x4a448d86da83df)) (q (w 0x4a627c89430696 0x7620f8c6850171 0x6ea0ecc129004a 0x12543f041bb919e) (w 0x7ba0fdc1d70276 0x7c409481d90376 0x72c4ed41bb8172 0x4a40dd83450322)))) (q (q (q (w 0x2dfc03c41298172 0x28ec09441918226 0x111c44d40b98172 0x1a2c58888ac8253) (w 0x17ea0ddc8c106e2 0x5aa0ecc23d081a 0x1304073817f0a2e 0x9ec3a1871b0dda)) (q (w 0x5ae28186fa81cf 0x289407f83131839 0xf242b385630a72 0x2e444b88b91586) (w 0x1d40ad417f8a72 0x17fc1fd88da83df 0x18640b3805d0bf6 0x225c52388c080bb))) (q (q (w 0xd0419141678172 0x75c53981ee83e3 0x7be08b83410272 0x22240f781cf0fbd) (w 0x23042b481d30902 0x59c42b80b9112e 0x3c465888f8839f 0x1efc0ee815b02c6)) (q (w 0x2e444b8139039e 0x2340b388570682 0x80e1b78c92839f 0x80c3df824518a9) (w 0x222447c868b115a 0x225c460836f1856 0x215c09c81cf0172 0x237c0ae41cf82ce))))) (q (q (q (q (w 0x222447c8a73022e 0x1cb4101c1d70272 0x59c42b81cf0fbe 0x158c0e8836282cf) (w 0x22e443a853f0ace 0x33ac42b80b9112e 0x1b4c63d895a839f 0x172c62e83dd0712)) (q (w 0x6a436e86470fe2 0x45c1ae81d713f2 0x165c04681cf0fbe 0x22b4606850302ce) (w 0xf7405341cf8d16 0x27e40d487f10b96 0x1efc3ef811706ba 0x73c0e581d303a2))) (q (q (w 0x11320e7c1670a06 0x73c44488ad0822 0x276c0e788891372 0x12c420a8a60840b) (w 0xbe40cf82150b66 0x172c62a85450136 0x2240eb841102aa 0x73c4dc88888137)) (q (w 0x81e0938c58833f 0x67c456817f0135 0x3c41b881670ac2 0x215c0cd85390812) (w 0x8140e987bf1112 0x26e0e785970dba 0x73c444841102ad 0x92c10388ca82af)))) (q (q (q (w 0x26c4dc88ad02ae 0x14e40eb840901e2 0x73c44488570336 0x74c3df80b9112e) (w 0x25fc0bc409b840a 0x80c3ef81d106de 0x55e04d8167098a 0x165c2b083a516c5)) (q (w 0x15a0bcc1670136 0x28c258805f07ae 0x3c43df808900a6 0x30342048303115a) (w 0x1f7c1d2809d03ae 0x222429c83710abe 0x26c0b3817902ae 0x58402283ae80a7))) (q (q (w 0x6ec5ff8888808b 0xd2202bc7df1182 0x17e02988a30e12 0x17c04dc5290b71) (w 0x161434588ad0c72 0x14c02b88a30fbe 0x17c51c888880bf 0x17e42b82ff0fbe)) (q (w 0x55204ec0c502b9 0x3c431d40c58226 0x172c0aac1a90227 0x228c28481e5018a) (w 0x31642b805f00a6 0x14240f2815510ad 0x2fa0aac0531146 0xe740c7803b068e)))))) (q (q (q (q (q (w 0x9fc55e8c3f0fe2 0x14c451850903ca 0x4dc19483890136 0x2c4446085850b96) (w 0x22b431c8155024e 0xbfc02f8371018a 0xee02988a310ae 0x127201fc547007d)) (q (w 0xd040ef801101ae 0x4cc03a40118a02 0x1d620880ea80bf 0x26e284808d02f5) (w 0x14c451803b0682 0xec64187be8077 0x335c2e581a8817f 0xec12580cd14fa))) (q (q (w 0x14c45181e50a12 0x170c257863c818b 0x1b6433682a50b7a 0x228c02b81e50a12) (w 0x2fc3ef405780a6 0x186422f8182817f 0x222401f83cb0856 0x161460688ad0d16)) (q (w 0x12d43ef85090076 0x228c05f81e90112 0x117a01fc05300ae 0x4e41d281c700ba) (w 0x161460688ad018a 0xfc0f280570076 0x5f201dc0531146 0x14242c280c5190e)))) (q (q (q (w 0x14c4518057007e 0x2e4021403b8076 0x14341ff83fc807f 0x1a144db888080a7) (w 0x28d401d85410d0e 0x6e44db403f807e 0xec34286870fae 0x1bd4165403f807e)) (q (w 0xfe01d803f0faa 0x22ba02bc6f51101 0xea02ec84f04ca 0x1a1445340bf8d0e) (w 0x1b5c02940c5804a 0x104062868500ba 0x14e1be803f0076 0x14c01d808d05d5))) (q (q (w 0x1a1402b4053807e 0xec02980bf181a 0x1a1402087d680a7 0x14c01f83710076) (w 0x75c076819c807f 0x335452c40418696 0x23ba029c69d0a86 0x75c1a5819d14fa)) (q (w 0x315409386a480af 0x18ec07883030f66 0x23e4424805706e2 0xec01288831226) (w 0x229a02bc0bf007e 0x14e40128685136e 0x8cc407805680bb 0x143402040eb8172))))) (q (q (q (q (w 0xec01f80eb01e2 0x3fc1b8822e8083 0x3034306840901ee 0x15c29c805d0082) (w 0x10601d80b90466 0xd2c0ce8a7d01a1 0xfc01d850703ca 0x9940d240578082)) (q (w 0x31202ec0251106 0x274c02940c5981a 0xe341c9869d0012 0x3144c488e11a1a) (w 0x1ba2029c37100ba 0x10c02981e505f6 0xec05c8057181a 0xee02080bf007e))) (q (q (w 0xcd201fc1b517a9 0x2a44484041846e 0x2a442c4043916e 0x191412e40539096) (w 0x2a4452405786f6 0x2a445e405d911a 0xe440f640b99126 0xb9c1808328817f)) (q (w 0xbb2062c2ff072a 0x18ec4d28051017e 0xdc41c88c750622 0x3462e280d8817f) (w 0x10b206cc5cd0629 0x3de4ff80eb882e 0x3fe45780a9111d 0x55644082db1091)))) (q (q (q (w 0xbf411085610ea1 0x1920abc3911382 0x1961fd847d05aa 0x222a0b3c4b10915) (w 0x5e605488a5003e 0x13fc106815903cd 0x1f4a0bdc6d902b3 0x222a0bec7e10152)) (q (w 0x182c01f417f803a 0x14f45a5403f8076 0x63e0f08c348307 0x2b20cdc1b30075) (w 0x155427f814b157a 0x212c00f8848815b 0x2b60ed80ac803f 0x182c470841b01bd))) (q (q (w 0xe34060414b8076 0xedc06885350a92 0xec1b886071312 0x34605687d68183) (w 0x67644c868b0039 0x1cc3a5846100d5 0x1ae1b8803b0c2a 0x1ce21083f702ad)) (q (w 0x55e00184b90431 0x18e40fa80f10ec9 0x31b4447419f86e2 0x69601d861112c2) (w 0x23400e82c9002d 0x76416d84910d16 0x6ce1a0803b047a 0x20340a484170f89))))))) (q (q (q (q (q (q (w 0x22744488141011a 0x180c48681a50366 0x223c04680f68293 0xec30886031262) (w 0x740c9819881ef 0x10a20d2c03b0d16 0x1e20dac3f50952 0x25bc0d4810700ca)) (q (w 0x270463a8221024e 0x196046803b0d26 0x52411981a51095 0x3de07b82d901ee) (w 0x52442881930085 0x31e207bc0f70076 0x14417f8009031a 0x108407541498722))) (q (q (w 0x258c07d40eb811a 0x2fc428418d8682 0x63601d8043031a 0x794032c1b500c9) (w 0x24343e9808d0842 0x1ae4031884b0292 0x14040cf41a58466 0x69444c801d111e)) (q (w 0x3dc44882330076 0x3ae4ff80ea81ef 0x21320c6c0f7031a 0x227407b8c6d00e6) (w 0x3de01d818d00ba 0xe241a0823d1a51 0x22440c980fb1096 0x63620681b281f7)))) (q (q (q (w 0x1ae4046850900c9 0x10340a487d303ca 0x3dc448818d1096 0x246c07b803b033a) (w 0x8cc16c889c80cb 0x5ea032c06501ee 0x77c01d86b90d26 0x220207bc065001e)) (q (w 0x3c00580f71772 0x4fa07bc03b00ca 0x4fe2808d0107ba 0xec4278965033d) (w 0x2c008817e82f7 0x31340ae418d8076 0x56409f80cf06e2 0x77c280808d0842))) (q (q (w 0x5fc280818d02f6 0x194007800b01ee 0x4fe34580f78076 0x35e0af80d702c5) (w 0x76424882c90879 0x84c0aa8341047a 0xec00e840d0b92 0x740c9888a82ab)) (q (w 0x2c07b813f02aa 0x19426a800f0076 0x3c00881b081ef 0xec03284d501ee) (w 0x21444b08492827f 0x3c0d88501027e 0xec03284d506e2 0x6c434580f7114e))))) (q (q (q (q (w 0x3c26a803b01ee 0xf7414e406580ca 0x10841fb81150552 0x1a2c281817a81ef) (w 0x5c0e585ac822b 0x4541a0823d093a 0x5e210808d0a06 0xc5a003c00700c9)) (q (w 0x124a09fc31505da 0x5c44783710c22 0x3dc34585030076 0x556470800681ef) (w 0x5c26285df01ee 0xc540168296802f 0x24fa07bc2ff062e 0x222c44c8003089a))) (q (q (w 0x10840c9803b003a 0x56600b85df00ca 0x6840c6c13b061d 0xc7c00e86931116) (w 0x13ec16c808d18c2 0x10841fb82a90796 0x177c032801702b2 0x1cc0ac419d8076)) (q (w 0x202c4244073833a 0x15a400b807303e2 0x21620acc5df00ca 0x5c039801d00c6) (w 0x3ec0ac80178076 0x232a00bc0170bbe 0x279c2b48cb11676 0x4ec141812a80c7)))) (q (q (q (w 0xfdc4a6807389f6 0x3ee27d808d0842 0x60c1b64017802e 0x159c2b187450ed6) (w 0x25407b838b055e 0x2efc04f80c906e2 0x1c1a182ff0012 0x342003c4c511c2)) (q (w 0x256345850307b2 0x6a40c78b1f021d 0x2434981cb030e 0xec42e80f3063e) (w 0xa440d3409f86e2 0x3cc04f83bb18ba 0x2694470802d012a 0xbfc004811310ba))) (q (q (w 0x13140aa83710a06 0x5c003823312c2 0x67a003c03b0d16 0x1a2c07f86070a06) (w 0xec00b80070086 0x127402f80d6800f 0x460088232805b 0x1a2c281800702f5)) (q (w 0xfcc078817680bf 0x624294853d1a02 0x2561b885030012 0x159c2d2849f0bd1) (w 0x2c460188e1012a 0xb40e5808d0012 0x4600883410a06 0x5c4022405f80be)))))) (q (q (q (q (q (w 0xd0404685030662 0x3fc301819e808b 0x5c281868b008a 0x1c02f884b0076) (w 0x15b40c3854a800f 0xedc31584610ade 0x2412e89891192 0x5a2022c39106e2)) (q (w 0x19540df86ff0e3a 0x2e5407b8ac5037a 0x32bc00481550782 0x17e2b4869d0d8a) (w 0x2d4c02b81bf1311 0x17c4288b5d06e2 0x25e44708caf053e 0x131400b80090ad2))) (q (q (w 0x131402240578d3a 0x140c0bd800700ae 0xf0a008c0110d16 0x2abc32180d9090a) (w 0x223c12e885d1192 0x131417f83910d16 0x1161b8869d1126 0x72c06081ef0fa5)) (q (w 0x140c345802d111e 0x24022884b0682 0x444488893000e 0x101c45b4007802e) (w 0x5c00380311116 0x64c42840118076 0x55c02f8848805b 0x25e4470829f005a)))) (q (q (q (w 0xec00380170ad2 0x84a022c0110d3a 0x1c022806504ca 0x220a022c03b0022) (w 0x6dc0ad405780c6 0x14b40eb81390d82 0x31cc4c482a70a7a 0x15a402b808d06e2)) (q (w 0xc7c00380170012 0x4434e80450682 0x4404d82328023 0xad2008c0450682) (w 0x2435985430a62 0xe441b8880b0d3a 0x5c01888991126 0x44003887d0076))) (q (q (w 0x1bd41a787d2808b 0x31cc44680451096 0x226434e887d06e2 0xec00b80070062) (w 0x6340be40078022 0x3c400486930162 0x1354029837110ba 0x13140bc803b000e)) (q (w 0x1eb2008c03b000e 0x4ec0eb81170346 0x2c432a87cb00fe 0x1a4c34e80bf005a) (w 0x5c05b800909e6 0xec00384d50022 0x11600f884c8063 0x31d40288371027d))))) (q (q (q (q (w 0x131417f83910292 0xc4022800709aa 0x44262800709aa 0x202c05f88488023) (w 0xc3400c822e8063 0x222c45b81051372 0x2a426a83710062 0xec0088007002e)) (q (w 0x14a42ec80b28033 0x21344c486f509ee 0x135405f83711092 0xc600c8011000e) (w 0x4ec2bf83890139 0x5f407881e503da 0x174443863b09ee 0x64018888b00a6))) (q (q (w 0x1c05484d50022 0x178c55740118076 0x1a4c11840198722 0x6401640318076) (w 0x231400880171382 0x66008803b002e 0x4400c860b116d 0xec00380a9002e)) (q (w 0x5c0fd87d88023 0xab41a0803b0152 0x1c00884fb011a 0x5c24a88828033) (w 0x3427d81410682 0x2f82006c0070022 0x6400686e10ac2 0x13ec04682ad0396)))) (q (q (q (w 0x642006c0070022 0x2340b08019820e 0xb60a0834109f6 0x342ec836f0919) (w 0x23415681cb005a 0x440a0834109f6 0xb4003400d800e 0x13dc07e402d8022)) (q (w 0x318c0e6805d0f82 0xdbc19b8389076e 0x1354006802d02fa 0x5041a0803b0152) (w 0x1d2006c0070022 0x25841a9807307ae 0xd0400b803b011a 0x3400380110282))) (q (q (w 0x1f2c46787d8800f 0x2d8418d400d800e 0x45c006836f10ba 0x2122008c0f1000e) (w 0x92c050401780b2 0xb6003803b0d26 0x3440481ad1091 0x92c0b08011005a)) (q (w 0x46003803b0d26 0xbfc63c81d702f9 0x58c26a801100a6 0x1a4c125816101e2) (w 0x108a008c0070076 0xb40928439100a 0x92c0b181cb02c2 0x2d94003803b0d26))))))))) (q (q (q (q (q (q (q (w 0x24742b083f70f5e 0xc2008c13b0022 0x4d4085802d83ae 0xdbc64987ac8063) (w 0xc40068007035a 0x41c01640318f5e 0x2024006402d826a 0x1c0188017005a)) (q (w 0x1dc03c87af0112 0x1f02006c0110106 0x3445b8053030a 0x20c03b80790f5e) (w 0x135400880670112 0x3601d80070152 0x21fc39f80131969 0x10ec5b283611136))) (q (q (w 0x884114889d08c6 0x2e7446783910276 0x17444f83c11382 0x1354004800d109a) (w 0x3627d803b000e 0xdc464984270f71 0x1a2c5bf83af0ff2 0x46006803b000e)) (q (w 0x25bc14a81430799 0x4e0a0831f03ae 0x1c3d98b3d0fa1 0x1dac24f87a2802f) (w 0x5c4048aeb0b4a 0x4c62781c1171a 0x214c0a0800918aa 0x114c00384d5063e)))) (q (q (q (w 0x184441401780e6 0x202403087d8805b 0x13a42b083e7005a 0x5c00c814117c2) (w 0x346368011001a 0x1a2c21381288023 0x1f5200bc0070076 0x315400987b71906)) (q (w 0x98a00cc141000e 0x1bd43ea402d96fe 0x5c43f8019005a 0x33ea008c011001a) (w 0x218200bc88b00de 0x3200cc88b00de 0x15845cd40138026 0x7441b780171402))) (q (q (w 0x2a4452801302fa 0x34008803b09aa 0x2a45bf80b48027 0xadc0c540178076) (w 0xebc02483b70776 0xc7c42980070012 0x641b780f109aa 0x5c0be81d106de)) (q (w 0x44452801301e2 0x3401d80a909aa 0xec30b891b09f6 0x291c05f400d800e) (w 0x171c09087928023 0x2c40be80c701ba 0x1ed444781f90356 0x18ec6498971134a))))) (q (q (q (q (w 0x34004846f06e2 0xec02688e1098a 0x9340884013800e 0x159c3528a1501c6) (w 0x3dc17681ff0ece 0x18ec4c080b1055e 0x134004808706e2 0x4c00382ff1602)) (q (w 0x238412584c50022 0x4601d80070d26 0x9741c6852d01c1 0x241458caf1312) (w 0x4408a401386e2 0x342138cda8023 0x5e280803b000e 0x1e401c82091631))) (q (q (w 0x3cc2ec8bf302ca 0xe2c4d283f101ba 0x18ec0898427071e 0xec003808706e2) (w 0x5c00682330a02 0x1c34988e10496 0x3400882330076 0x5c2138b5c802f)) (q (w 0x3400882330a02 0x54a008c03b000e 0x3940684017818a 0x3e413c40198d16) (w 0x24047808b01e6 0xb600382ff1602 0x309a018c68b115d 0xfc3b8863f025e)))) (q (q (q (w 0x66c3a18745137e 0x13434e8539010a 0x224c43e8899173a 0x9b400e80070012) (w 0xec00680110466 0x34c54489328073 0x2b145ca83f105e2 0x222c4428b9d0ad2)) (q (w 0x2411980390536 0x44136801d000e 0x66201cc03b001a 0x9b400e8039017e) (w 0xfe01d800d0022 0xa040ca86a50ed9 0x240ff81eb008b 0x12639f82ff000e))) (q (q (w 0x2a2447789a305e5 0x1c01f829b0046 0x3c4008803b0072 0x144022810280a3) (w 0x1a7400480491266 0x13400b873f0e0e 0x2e7401f829b110a 0x9b400e80390332)) (q (w 0xec003800d0022 0x1ca402882d0808b 0x1160228201196a 0x740cc81f30059) (w 0xe401f829b110a 0x1c006801104da 0x1d64022402d8076 0x1a7401680170e7e)))))) (q (q (q (q (q (w 0xfc14d8885009a 0x9b401c8199173a 0xec0038011003a 0x29c2324011801a) (w 0x5741de801787ba 0x78c08b85030112 0x1f4c00880ab0f6a 0x202c44c402d801a)) (q (w 0xec016801d10fa 0xb60068233001a 0x336c01d8427000d 0xe6006802d0a02) (w 0xe34178835b0df1 0x14c42a182b9056a 0x21f40cc84451312 0x165c1b88039003a))) (q (q (w 0xec0038009005a 0x336a016c00d1126 0xe60068007181a 0xdf401c8cfd10f9) (w 0x1ee2016c00d005a 0x324c001868b00d6 0xec003802d06e2 0x1e2a01cc00d0466)) (q (w 0x574099813d002e 0x1c03585030112 0xec01680030022 0xe434581e3022e) (w 0xc0358006802f 0x2c6201cc03b005a 0x6200bc039002e 0x1c01d8501084e)))) (q (q (q (w 0x8cc3358017802e 0xe342244019801a 0x65c4c482b906b6 0xbc4133837d0012) (w 0x2ec22f403f800e 0x72c01f80310b0a 0x1404162801112fe 0x1c00b837d0032)) (q (w 0x340098232802f 0xc00b801d1116 0x323a006c03b005a 0x654376833b00d2) (w 0xe340ea873f0eda 0x25fc01787250712 0x4040a5899104ce 0x165c01c82f1007e))) (q (q (w 0xdc415c8139001a 0x1c00880090d3a 0x5c442801d1116 0x185c01d802d0006) (w 0xea4003c0070076 0x4600383ce801b 0x27d2009c00704bd 0x20412440178df2)) (q (w 0x183c5d8401980f2 0x1c09d8098805b 0xc6003832a805f 0x26fc5578b1f01c1) (w 0x2fc437040398a72 0x1f2c084807903a2 0xbc4be80890932 0x1c0ee813b09f6))))) (q (q (q (q (w 0x4b201dc0cb0f5a 0x8b201fc3910456 0x1c0914045800e 0x13600381088093) (w 0x82a028c0070231 0x1c4944057800e 0x17e003816c80b3 0xb3a030c0070585)) (q (w 0x1c19f4063800e 0x19e003834c80cb 0xe02034c00702e5 0x1c1c1406b800e) (w 0x1ce00383c480df 0x16a03ac00702e9 0x1c14c405b800e 0x1fe003840080ef))) (q (q (w 0x102a040c0070239 0x1c1344085800e 0x22e0038216810f 0x9ca010c0070041) (w 0x1c250408f800e 0x2660038396812b 0x60204dc00706e5 0x1c18c409d800e)) (q (w 0x286003814e813f 0x1ea052c0070149 0x1c019407b800e 0x1e003804a8067) (w 0x33c03c804d02bd 0x77c025c0cd00ca 0x29e00988a280cb 0x27e043808d013d)))) (q (q (q (w 0x228a054c17f1111 0x7444c40ab80ba 0x3c05540b3912e 0x21c0e88622801f) (w 0x7743fc807500b2 0x21241c88c950f66 0x4443e40b58022 0x21fa05ac0b5016f)) (q (w 0x220a05ac0b50022 0xe24528812d18da 0x50419c8221000e 0x44444800d00ee) (w 0x1f2a003c0b7016a 0xc600280b10062 0xe444af80050071 0x21c0184039800e))) (q (q (w 0x1c01c89650076 0x7745dd4031801a 0xe4404380750396 0xfc077889c8073) (w 0xc442689310072 0x27844564031801a 0x1c018800d1146 0x53431983368063)) (q (w 0x13402880788073 0x50427d808d02c2 0x282201dc0a10682 0x1dc01c404d8042) (w 0x247412383388073 0x1d603b808f09f6 0xec0a680390ac2 0x278444640318062))))))) (q (q (q (q (q (q (w 0x340038031111e 0xdfc0498150800f 0x1e00980068063 0xe61a0823b0ddd) (w 0x338458881c90905 0x1a742b48c0b0c22 0x215a047c00d0c72 0x213a049c889009a)) (q (w 0x291c2b48881009a 0x23c049404d801a 0x15a40088a47009a 0x29a026c013000e) (w 0x1c008887f15c2 0x1e006804d1136 0x21c0ef80ed02bd 0x13604080070a02))) (q (q (w 0xde2024c0490159 0x4ec0338163006a 0xd627b808703be 0x12a033c07f18fd) (w 0x1c2cb81df11f6 0x22c1744081810e 0xe40428045066e 0xe4020805e8073)) (q (w 0x10628080648073 0x17e04c80eb0fb1 0x170420b850f0ae1 0x17c17883b90396) (w 0x158426182c10f1a 0x232431686530ca2 0xe442cb8265155e 0x17e35c86d9000e)))) (q (q (q (w 0x23244c48441076d 0x1b6402f8377000e 0x274202fc3910d72 0x26fc46482850a52) (w 0x17c4478639088a 0x142435c86d90722 0x46a02fc00d000e 0x215c4e3801f0c22)) (q (w 0x340038853109e 0x192004c00900be 0x2403b80070a12 0x213c01f88a68013) (w 0x4c004401f801a 0x212401f810c8013 0x1bac3938056807f 0x2c026888080af))) (q (q (w 0x1360068009000e 0x15c33f800105c1 0x335422d8b4f0baa 0xd941ba862d0ca6) (w 0x26fc12e8aaf1192 0x1a7400486390c22 0x136026839104ca 0xee41b28357002d)) (q (w 0x194c2b0856d193a 0xbc455788c906b6 0x1c1c8804d0c2e 0x1ae434986d90012) (w 0x9740248ab0802f 0x5c4b289c704da 0x2426a8007000a 0x444404017801a))))) (q (q (q (q (w 0x3400480070016 0x11602c80448093 0xa4000802b015d 0xeac33a84a707a2) (w 0x1d743be87031192 0x2d3c1608743196e 0x2c2cb87291666 0x1bc41ba8365000e)) (q (w 0x184400486390d3a 0x40fc80448003 0x974670835f06ee 0x18e430889bf1876) (w 0x1c00583410092 0x5c010869d0012 0x7e403b80448003 0x37c39f8735046a))) (q (q (w 0xd945878b0b0732 0xdc1dd835f06ee 0x84000861705e2 0x1c0058017063e) (w 0x7a000c00d0012 0x22b401288a70c1a 0x2142005c00d0002 0x40404017850e)) (q (w 0x194c328841e803f 0x2c445eb802986ea 0xbc43a680051172 0x44309803f0c72) (w 0xae00f800b0002 0x2c31c82f1002d 0x5e0158025003e 0x2c445eb811f0051)))) (q (q (q (w 0x18e43a6801715a2 0xbc40058613007e 0x140008011003e 0x3a413080388017) (w 0x1a7426a800704ea 0x2c1a088ad0c72 0x2400080111112 0x9041d94007801a)) (q (w 0x1c45a823d0842 0x2c1a080010d72 0x2c01083b88003 0x1ba000c00105e2) (w 0x4c00580010712 0x21c046816a8003 0x226c05887d703ae 0x22bc00e80870082))) (q (q (w 0x14000800d115a 0x2c4017817c800f 0x400280110166 0x2404f805c8013) (w 0x1fc02d40098002 0x5e2f387de8017 0x1c31c85390016 0x1c00880a90c0a)) (q (w 0x2e0008009010e 0x225c00580350155 0x2a2004c0010012 0x24001800b8022) (w 0x7e00080070c0e 0x1c6418e809700e5 0x4c404580190832 0x12c0ad83a70b96)))))) (q (q (q (q (q (w 0x1fc0eb809d04ee 0x404680871182 0x172c04582488033 0x18a014c087026e) (w 0x159c675402b8972 0xedc01882ae806b 0x137a018c37701ea 0x1dbc140803107da)) (q (w 0x12e404881c50ed6 0xddc0e88c030a72 0x1f40b74031806a 0x10742b0827d0dba) (w 0x172c01485a3012a 0x1efc0ee8c590096 0x1f7c0e8802b0062 0x1400785390032))) (q (q (w 0x230445c85df000e 0x7c046808710ae 0x400480110152 0xec0594005813e) (w 0xa003c0010022 0x44054801d1582 0x3400285df000e 0x18446040078002)) (q (w 0x1600280070002 0x226400280fb116d 0x400540078002 0x457088ae8013) (w 0x1e0038009001a 0x1e00380110039 0x18e4367809d002d 0x4408685390dba)))) (q (q (q (w 0x230400288b5115a 0x3400080070b2e 0x1404f88a2800b 0x2a2002c013000e) (w 0x152003c0010026 0x1da43b386fd00da 0x2e14013804f07de 0xb42fc8a4f15ee)) (q (w 0x1407f80b90456 0x229a004c00d0002 0x2b9c309860d004a 0x1a005c00d000a) (w 0x15842af40078022 0xbc09d817d123a 0x14c17880090086 0x1c45786150006))) (q (q (w 0x2600680050002 0x1d42b081050b45 0x4400480210282 0x2cc05580050002) (w 0x230445786150006 0x140008011000e 0x2bdc45b4009801a 0x22bc289804707ce)) (q (w 0x2cc0068001000a 0x230430a800300a6 0x340028001115e 0x2cc0a38011000e) (w 0x230445786150006 0x4400280010012 0x225a001c00d000e 0x44001801d035e))))) (q (q (q (q (w 0x5744b381c28013 0x6a007c1d700fe 0x192403d806b073e 0x8ac4b985ef03f2) (w 0x22400e88ad0b8a 0x1403f803302ce 0x35200bc011001a 0x1ec05180db0186)) (q (w 0x5c45a8a850036 0x1fc044803302ce 0x21bc3ef87bf0bd2 0x22e436e863900e2) (w 0x2429c88ad10ea 0xc00e88571146 0x340038011000a 0x2600180610016))) (q (q (w 0x237c03c805103ed 0x13d42be87f3007a 0xc0048011003a 0x25cc0fe841e802f) (w 0x8ac2f7864f0c9a 0x1400586390b8a 0x6631c874d000e 0x1faa00fc9cd0009)) (q (w 0x11dc20f4015802a 0x2c1af8375002a 0x4dc2e583bb000e 0xe241c5838f001e) (w 0xbc443a88b9003e 0x77c13f807f115a 0x44002801d0b0a 0x28ac0a2400f801a)))) (q (q (q (w 0x5200fc07f03be 0x562c2835f15fe 0x39a010cc9d0009 0x1adc263867b1602) (w 0x18e400589f114fe 0xe3c1c58007000a 0xfd405e40058042 0x197450584170036)) (q (w 0x54002828f00d2 0x4dc2e58023014a 0x9fc007801f024e 0x215c00c88b500fe) (w 0x161445c88ad10ea 0x34008801d03be 0x2e31780e8800b 0x18e42cb88fb000a))) (q (w 0x400e88ad0166 0x60068011000e 0x26c033808308d1 0x42cb88fb00ee) (w 0x18e40058011003a 0xc00e88ad002e 0x3400880070012 0x26))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h32 h44 h56 h58 h59 h62 h64 h76 h79 h100 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4002,(R u1 Z3 1),(R u1 Z3 1)⟩,Z898,Z1811,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u76 Z181 76),Z4116,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1064 85),(R u37 Z1970 37),(R u57 Z2928 57)⟩,⟨(R Z480 u12 12),(R u57 Z1242 57),(R u76 Z2262 76),Z3375⟩,⟨Z677,Z1532,Z2416,Z3742⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4026,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z936,(R u100 Z1865 100),(R u100 Z2683 100)⟩,⟨⟨Z287,Z4136,Z287,Z287⟩,(R u85 Z1103 85),(R u56 Z2025 56),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z503,Z1353,(R u101 Z2304 101),Z3470⟩,⟨Z720,(R u79 Z1596 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4047,(R u65 Z69 65),(R u65 Z69 65)⟩,Z980,(R u101 Z1890 101),(R u62 (R u56 Z2768 56) 62)⟩,⟨⟨Z353,Z4166,Z353,Z353⟩,(R Z1154 u151 151),(R u57 Z2080 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z548 76),(R u76 Z1428 76),(R u62 Z2345 62),Z3522⟩,⟨(R u79 Z772 79),(R u37 (R u1 Z1672 1) 37),Z2486,Z3917⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4084,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1022,(R u37 Z1913 37),(R Z2855 u120 120)⟩,⟨(R u1 Z414 1),(R u56 (R u32 Z1191 32) 56),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3318⟩,⟨(R u76 Z615 76),(R u32 Z1501 32),Z2382,Z3644⟩,⟨(R u79 Z812 79),Z1756,Z2600,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4008,(R u1 Z11 1),(R u1 Z11 1)⟩,Z903,(R u100 Z1848 100),Z2651⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z4121,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u85 Z1069 85),(R u101 Z1985 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨(R u76 Z488 76),(R u57 Z1254 57),(R u100 (R u76 Z2267 76) 100),Z3417⟩,⟨Z690,Z1553,(R u79 Z2421 79),Z3755⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4031,(R u1 Z39 1),(R u1 Z39 1)⟩,Z944,(R u100 Z1869 100),Z2700⟩,⟨⟨(R Z296 u69 69),Z4142,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1107 85),(R u100 Z2042 100),(R u62 Z3166 62)⟩,⟨Z528,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2329,Z3489⟩,⟨(R u79 Z756 79),(R Z1601 u96 96),Z2464,Z3900⟩⟩,⟨⟨⟨Z88,Z4054,Z88,Z88⟩,Z988,(R u101 Z1895 101),Z2806⟩,⟨(R Z376 u136 136),(R u85 Z1159 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3245⟩,⟨(R u79 Z555 79),(R u76 Z1436 76),(R u62 Z2349 62),Z3559⟩,⟨(R u79 Z776 79),(R u101 (R u65 Z1698 65) 101),Z2541,Z3944⟩⟩,⟨⟨⟨Z147,Z4088,Z147,Z147⟩,Z1033,(R u101 Z1934 101),(R u56 Z2872 56)⟩,⟨(R u65 Z434 65),(R u56 Z1195 56),(R (R Z2220 u105 105) u123 123),Z3322⟩,⟨(R (R Z639 u5 5) u15 15),(R u62 Z1507 62),Z2388,Z3651⟩,⟨(R u76 Z821 76),Z1782,Z2610,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4016,(R u65 Z21 65),(R u65 Z21 65)⟩,Z920,(R u100 Z1853 100),(R u56 Z2658 56)⟩,⟨⟨Z258,Z4126,Z258,Z258⟩,(R u21 Z1077 21),(R u101 Z1996 101),(R (R u122 Z2998 122) u126 126)⟩,⟨Z495,Z1296,(R u37 Z2278 37),Z3425⟩,⟨Z705,(R u32 Z1560 32),(R u79 Z2427 79),Z3769⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4037,(R u1 Z45 1),(R u1 Z45 1)⟩,Z956,(R u37 Z1875 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u79 Z331 79),Z4148,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1111 85),(R u100 Z2050 100),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 (R u76 Z539 76) 79),Z1384,(R u62 Z2335 62),Z3496⟩,⟨(R u79 Z764 79),(R u32 Z1620 32),Z2471,Z3905⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4058,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1011 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),(R u56 Z2814 56)⟩,⟨Z395,(R u85 Z1169 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u76 Z594 76),(R u21 Z1452 21),Z2362,Z3612⟩,⟨(R u32 Z793 32),(R Z1734 u36 36),Z2553,Z3950⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4092,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1040,(R u101 Z1940 101),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨Z459,(R u56 (R u32 Z1200 32) 56),(R u100 Z2251 100),Z3327⟩,⟨(R u79 Z647 79),(R u62 (R u32 Z1513 32) 62),(R Z2404 u15 15),Z3666⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1788 u36 36),(R (R Z2618 u59 59) u179 179),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4021,(R u65 Z26 65),(R u65 Z26 65)⟩,Z924,(R u100 Z1858 100),(R u100 Z2676 100)⟩,⟨⟨(R Z270 u5 5),Z4132,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1082 21),Z2009,Z3096⟩,⟨(R u76 Z499 76),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3445⟩,⟨Z716,(R Z1579 u15 15),Z2437,Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4042,(R u65 Z65 65),(R u65 Z65 65)⟩,Z969,(R u37 Z1882 37),(R u62 (R u56 Z2764 56) 62)⟩,⟨⟨(R u79 Z343 79),Z4156,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u21 Z1133 21),(R u57 Z2067 57),Z3211⟩,⟨(R u79 (R u76 Z544 76) 79),(R (R Z1391 u89 89) u123 123),(R u62 Z2341 62),Z3506⟩,⟨(R u79 Z768 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2482,Z3910⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4064,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1016,(R u37 Z1908 37),Z2832⟩,⟨Z404,Z1182,Z2188,(R (R (R Z3312 u96 96) u120 120) u126 126)⟩,⟨(R u76 Z607 76),(R u85 Z1481 85),Z2373,Z3635⟩,⟨(R u79 Z805 79),(R u100 Z1751 100),(R (R Z2565 u58 58) u178 178),Z3954⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4101,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1057 21),(R u37 Z1959 37),(R u57 Z2924 57)⟩,⟨Z476,Z1220,(R u100 Z2257 100),Z3353⟩,⟨(R u79 Z657 79),Z1517,(R u79 Z2412 79),Z3690⟩,⟨Z883,(R u100 Z1800 100),(R (R Z2641 u113 113) u123 123),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4004,(R u1 Z5 1),(R u1 Z5 1)⟩,Z899,Z1817,Z2647⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z4117,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u85 Z1065 85),(R u37 Z1971 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z481 u12 12),(R u57 Z1245 57),(R u100 (R u76 Z2264 76) 100),Z3388⟩,⟨Z683,Z1543,(R u79 Z2417 79),Z3752⟩⟩,⟨⟨⟨Z35,Z4027,Z35,Z35⟩,Z941,(R u100 Z1866 100),(R u100 Z2687 100)⟩,⟨⟨Z288,Z4138,Z288,Z288⟩,(R u85 Z1104 85),Z2026,(R u57 Z3117 57)⟩,⟨Z504,Z1355,(R u101 Z2311 101),Z3471⟩,⟨Z721,Z1597,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3896⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4049,(R u65 Z70 65),(R u65 Z70 65)⟩,Z982,(R u101 Z1891 101),(R u62 Z2770 62)⟩,⟨Z369,(R u85 Z1156 85),Z2086,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z550 79),Z1429,(R u62 Z2346 62),Z3524⟩,⟨(R u79 Z773 79),(R u37 (R u1 Z1677 1) 37),Z2487,Z3941⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4085,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1026,(R Z1931 u166 166),(R Z2856 u120 120)⟩,⟨(R u1 Z415 1),(R u56 Z1192 56),(R (R Z2217 u105 105) u123 123),Z3319⟩,⟨(R u76 Z616 76),(R u32 Z1503 32),Z2383,Z3645⟩,⟨(R u76 Z814 76),Z1758,Z2601,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4011,(R u1 Z16 1),(R u1 Z16 1)⟩,Z904,(R u100 Z1849 100),(R u56 Z2652 56)⟩,⟨⟨(R u100 Z186 100),Z4123,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1073 85),(R u101 Z1986 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨(R u76 Z489 76),Z1256,(R u76 Z2268 76),Z3418⟩,⟨(R Z695 u142 142),(R u32 Z1554 32),(R u79 Z2424 79),Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4033,(R u1 Z42 1),(R u1 Z42 1)⟩,Z945,(R u100 Z1870 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z298 u69 69),Z4143,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1108 85),(R u100 Z2044 100),(R u62 Z3167 62)⟩,⟨Z532,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2330,Z3491⟩,⟨(R u79 Z758 79),(R u32 Z1608 32),Z2465,Z3901⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4055,(R u1 Z90 1),(R u1 Z90 1)⟩,Z989,(R u101 Z1896 101),(R u56 Z2811 56)⟩,⟨(R Z377 u136 136),(R u85 Z1166 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3246⟩,⟨(R u79 Z556 79),(R u76 Z1440 76),Z2351,Z3560⟩,⟨Z777,Z1712,Z2547,Z3945⟩⟩,⟨⟨⟨Z153,Z4089,Z153,Z153⟩,Z1037,(R u101 Z1935 101),(R u56 Z2875 56)⟩,⟨(R u65 Z437 65),(R u32 Z1196 32),(R Z2221 u123 123),Z3323⟩,⟨(R (R Z642 u5 5) u15 15),(R u62 Z1510 62),Z2390,Z3661⟩,⟨Z830,Z1784,Z2613,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4017,(R u65 Z22 65),(R u65 Z22 65)⟩,Z921,(R u100 Z1854 100),(R u56 Z2660 56)⟩,⟨⟨Z261,Z4127,Z261,Z261⟩,(R u21 Z1078 21),(R u101 Z1997 101),Z3052⟩,⟨(R u76 Z496 76),Z1305,(R u37 Z2281 37),Z3427⟩,⟨Z706,(R u32 Z1562 32),(R u79 Z2428 79),Z3773⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4039,(R u65 Z62 65),(R u65 Z62 65)⟩,Z959,(R u37 Z1878 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z333,Z4149,Z333,Z333⟩,(R u85 Z1112 85),Z2052,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u76 Z541 76),(R Z1388 u89 89),Z2336,Z3500⟩,⟨(R u79 Z765 79),(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2472,Z3907⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4059,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1013 u28 28) u148 148),Z1905,(R u56 Z2815 56)⟩,⟨Z400,(R u85 Z1170 85),(R Z2165 u105 105),(R Z3261 u125 125)⟩,⟨(R u76 Z599 76),(R u21 Z1458 21),Z2366,Z3613⟩,⟨(R u32 Z797 32),(R Z1735 u36 36),Z2560,Z3951⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4094,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1041,(R u101 Z1941 101),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨Z465,(R u56 Z1201 56),(R u76 Z2253 76),Z3328⟩,⟨(R u79 Z648 79),(R u32 Z1514 32),(R Z2406 u15 15),Z3668⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1796 100),(R (R Z2619 u59 59) u179 179),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4023,(R u65 Z27 65),(R u65 Z27 65)⟩,Z925,(R u100 Z1859 100),Z2677⟩,⟨⟨Z284,Z4133,Z284,Z284⟩,(R u21 Z1083 21),Z2011,(R Z3103 u123 123)⟩,⟨(R u76 Z500 76),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3446⟩,⟨Z717,(R u79 Z1591 79),Z2439,Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4043,(R u65 Z66 65),(R u65 Z66 65)⟩,Z970,(R u37 Z1885 37),(R u56 Z2765 56)⟩,⟨⟨(R u79 Z344 79),Z4157,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u21 Z1140 21),(R u57 Z2070 57),Z3225⟩,⟨(R u79 (R u76 Z545 76) 79),(R (R Z1393 u89 89) u123 123),Z2342,Z3517⟩,⟨(R u79 Z769 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2483,Z3911⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4081,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1017,(R u37 Z1910 37),Z2849⟩,⟨Z405,(R u32 Z1187 32),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3314 u96 96) u120 120) u126 126)⟩,⟨(R u76 Z612 76),(R u85 Z1487 85),(R Z2376 u126 126),Z3639⟩,⟨(R u79 Z807 79),(R u100 Z1752 100),(R (R Z2567 u58 58) u178 178),Z3955⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4102,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1960 37),(R u57 Z2925 57)⟩,⟨Z477,(R (R Z1230 u96 96) u120 120),(R u100 (R u76 Z2258 76) 100),Z3357⟩,⟨(R Z669 u69 69),(R u62 Z1518 62),Z2413,Z3691⟩,⟨Z894,(R u100 Z1801 100),(R (R Z2642 u113 113) u123 123),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4006,(R u1 Z7 1),(R u1 Z7 1)⟩,Z900,(R u100 Z1845 100),(R u56 Z2648 56)⟩,⟨⟨(R u100 Z183 100),Z4118,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1066 85),(R u37 Z1972 37),(R u122 (R u121 Z2974 121) 122)⟩,⟨(R Z485 u12 12),(R u57 Z1248 57),(R u76 Z2265 76),Z3412⟩,⟨Z684,(R (R Z1548 u96 96) u126 126),(R u79 Z2418 79),Z3753⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4028,(R u1 Z37 1),(R u1 Z37 1)⟩,Z942,(R u100 Z1867 100),(R u100 Z2689 100)⟩,⟨⟨Z290,Z4140,Z290,Z290⟩,(R u85 Z1105 85),(R u56 Z2031 56),(R u57 Z3118 57)⟩,⟨Z510,Z1358,(R u101 Z2317 101),Z3473⟩,⟨Z723,(R u79 Z1598 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3898⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4051,(R u65 Z71 65),(R u65 Z71 65)⟩,Z983,(R u101 Z1892 101),(R u62 Z2771 62)⟩,⟨Z371,(R u85 Z1157 85),Z2117,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z551 79),(R u76 Z1430 76),Z2347,Z3525⟩,⟨(R u79 Z774 79),(R u37 (R u1 Z1678 1) 37),(R u57 Z2490 57),Z3942⟩⟩,⟨⟨⟨Z139,Z4086,Z139,Z139⟩,Z1027,(R u101 Z1932 101),(R u56 Z2862 56)⟩,⟨(R u1 Z420 1),(R u32 Z1193 32),(R Z2218 u105 105),Z3320⟩,⟨(R u76 Z617 76),(R u62 (R u32 Z1504 32) 62),Z2385,Z3647⟩,⟨(R u76 Z816 76),Z1763,Z2604,Z3982⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4012,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z906,(R u100 Z1851 100),(R u56 Z2654 56)⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4124,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨Z491,Z1288,(R u100 (R u76 Z2269 76) 100),Z3420⟩,⟨(R Z697 u142 142),(R u32 Z1557 32),Z2425,Z3757⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4034,(R u1 Z43 1),(R u1 Z43 1)⟩,Z946,(R u37 Z1873 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z300,Z4145,Z300,Z300⟩,(R u85 Z1109 85),Z2046,(R u62 Z3168 62)⟩,⟨(R (R Z533 u12 12) u15 15),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u62 Z2332 62),Z3493⟩,⟨(R u79 Z760 79),(R u32 Z1609 32),Z2467,Z3902⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4056,(R u1 Z91 1),(R u1 Z91 1)⟩,Z990,(R u101 Z1898 101),(R u56 Z2812 56)⟩,⟨Z391,(R u85 Z1167 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u79 Z557 79),(R Z1442 u96 96),Z2356,Z3606⟩,⟨(R u32 Z791 32),Z1729,Z2548,Z3947⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4090,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1038,(R u101 Z1936 101),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R u65 Z443 65),(R u56 (R u32 Z1197 32) 56),(R (R Z2222 u105 105) u123 123),Z3325⟩,⟨(R (R Z644 u5 5) u15 15),(R u32 Z1511 32),Z2394,Z3663⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,(R (R Z2615 u59 59) u179 179),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4018,(R u65 Z23 65),(R u65 Z23 65)⟩,Z922,(R u100 Z1855 100),Z2662⟩,⟨⟨(R Z268 u5 5),Z4128,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u21 Z1080 21),(R u101 Z1998 101),(R u122 Z3090 122)⟩,⟨(R u76 Z497 76),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3428⟩,⟨Z714,Z1566,Z2429,Z3774⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4040,(R u65 Z63 65),(R u65 Z63 65)⟩,Z962,(R u37 Z1879 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u79 Z334 79),Z4151,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1130 21),(R u100 Z2055 100),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨(R u76 Z542 76),(R (R Z1389 u89 89) u123 123),(R u62 Z2339 62),Z3501⟩,⟨(R u79 Z766 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2475,Z3908⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4060,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1014 u28 28) u148 148),(R u37 Z1906 37),Z2823⟩,⟨Z401,(R u85 Z1171 85),Z2170,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u76 Z601 76),(R u21 Z1462 21),Z2368,Z3632⟩,⟨(R (R Z799 u12 12) u15 15),(R u100 Z1749 100),(R (R Z2562 u58 58) u178 178),Z3952⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4097,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1044 21),Z1957,(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨Z466,(R u56 (R u32 Z1202 32) 56),(R u100 Z2254 100),Z3351⟩,⟨Z651,(R u62 (R u32 Z1515 32) 62),Z2409,Z3670⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1797 100),Z2630,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4024,(R u65 Z31 65),(R u65 Z31 65)⟩,Z930,(R u100 Z1861 100),(R u100 Z2681 100)⟩,⟨⟨Z285,Z4134,Z285,Z285⟩,(R u21 Z1085 21),(R u56 Z2019 56),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u76 Z501 76),(R Z1335 u89 89),(R u37 Z2291 37),Z3447⟩,⟨Z718,Z1592,Z2444,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4044,(R u65 Z67 65),(R u65 Z67 65)⟩,Z971,(R u37 (R Z1888 u5 5) 37),(R u56 Z2766 56)⟩,⟨⟨(R u79 Z346 79),Z4160,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1142 21),(R u57 Z2074 57),Z3227⟩,⟨(R u76 Z546 76),Z1422,(R u62 Z2343 62),Z3519⟩,⟨(R u79 Z770 79),Z1659,Z2484,Z3913⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4082,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1020,(R u37 Z1911 37),Z2850⟩,⟨Z406,Z1188,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3316 u96 96) u120 120) u126 126)⟩,⟨(R u76 Z613 76),(R (R Z1496 u89 89) u125 125),(R Z2378 u126 126),Z3641⟩,⟨(R u79 (R u76 Z808 76) 79),(R u100 Z1753 100),(R Z2590 u113 113),Z3956⟩⟩,⟨⟨⟨Z179,Z4114,Z179,Z179⟩,(R u85 Z1060 85),(R u37 Z1961 37),(R u57 Z2926 57)⟩,⟨Z478,(R (R Z1232 u96 96) u120 120),(R u76 Z2259 76),Z3359⟩,⟨Z671,(R u62 Z1519 62),Z2414,Z3696⟩,⟨Z896,Z1808,(R Z2643 u113 113),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4007,(R u1 Z9 1),(R u1 Z9 1)⟩,Z901,(R u100 Z1847 100),Z2649⟩,⟨⟨(R u76 Z184 76),Z4119,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1068 85),(R u37 Z1973 37),(R u122 (R u121 Z2975 121) 122)⟩,⟨(R u76 Z486 76),(R u57 Z1251 57),(R u100 Z2266 100),Z3415⟩,⟨Z687,(R (R Z1550 u96 96) u126 126),Z2420,Z3754⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4029,(R u1 Z38 1),(R u1 Z38 1)⟩,Z943,(R u100 Z1868 100),(R u100 Z2693 100)⟩,⟨⟨Z291,Z4141,Z291,Z291⟩,(R u85 Z1106 85),(R Z2033 u36 36),(R u57 Z3124 57)⟩,⟨Z512,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2325 u105 105) u125 125),Z3488⟩,⟨(R u79 Z753 79),(R u79 Z1599 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3899⟩⟩,⟨⟨⟨Z87,Z4052,Z87,Z87⟩,Z985,(R u101 Z1894 101),(R (R Z2803 u120 120) u126 126)⟩,⟨(R Z374 u136 136),(R u85 Z1158 85),Z2135,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z554,(R u76 Z1434 76),(R u62 Z2348 62),Z3557⟩,⟨(R u79 Z775 79),(R u101 (R u65 Z1692 65) 101),Z2511,Z3943⟩⟩,⟨⟨⟨Z141,Z4087,Z141,Z141⟩,Z1032,(R u101 Z1933 101),(R u56 Z2863 56)⟩,⟨(R Z429 u137 137),Z1194,(R (R Z2219 u105 105) u123 123),Z3321⟩,⟨Z618,Z1506,Z2387,Z3649⟩,⟨Z818,Z1765,Z2606,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4015,(R u65 Z19 65),(R u65 Z19 65)⟩,Z908,(R u100 Z1852 100),Z2656⟩,⟨⟨Z247,Z4125,Z247,Z247⟩,Z1076,(R u101 Z1995 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨Z492,Z1294,Z2276,Z3424⟩,⟨Z702,(R u32 Z1558 32),(R u79 Z2426 79),Z3765⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4036,(R u1 Z44 1),(R u1 Z44 1)⟩,Z954,(R u37 Z1874 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4147,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1110 85),(R u100 Z2048 100),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z534 u12 12) u15 15),Z1372,Z2333,Z3495⟩,⟨(R u79 Z762 79),(R u32 Z1614 32),Z2469,Z3904⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4057,(R u1 Z92 1),(R u1 Z92 1)⟩,Z992,(R u101 Z1901 101),(R u56 Z2813 56)⟩,⟨Z392,(R u85 Z1168 85),(R (R Z2142 u58 58) u170 170),(R (R Z3259 u123 123) u125 125)⟩,⟨Z558,(R u21 Z1449 21),Z2359,Z3610⟩,⟨Z792,Z1732,Z2551,Z3948⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4091,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,Z1039,(R u101 Z1938 101),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R (R Z455 u89 89) u105 105),(R u32 Z1199 32),Z2250,Z3326⟩,⟨(R u79 Z645 79),(R u32 Z1512 32),Z2399,Z3665⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1787 u36 36),(R (R Z2616 u59 59) u179 179),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4020,(R u65 Z25 65),(R u65 Z25 65)⟩,Z923,(R u100 Z1857 100),(R u56 Z2665 56)⟩,⟨⟨(R Z269 u5 5),Z4130,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u21 Z1081 21),(R u101 Z2000 101),(R u122 Z3091 122)⟩,⟨(R u76 Z498 76),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2285 37),Z3430⟩,⟨Z715,Z1571,Z2435,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4041,(R u65 Z64 65),(R u65 Z64 65)⟩,Z967,(R u37 Z1880 37),Z2753⟩,⟨⟨(R u79 Z335 79),Z4153,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1131 21),(R Z2061 u120 120),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 (R u76 Z543 76) 79),(R (R Z1390 u89 89) u123 123),Z2340,Z3505⟩,⟨(R u79 Z767 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2477,Z3909⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4062,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1907 37),Z2824⟩,⟨Z403,Z1180,Z2183,Z3296⟩,⟨(R u76 Z605 76),(R u85 Z1475 85),Z2370,Z3633⟩,⟨(R u79 (R u76 Z804 76) 79),(R u100 Z1750 100),(R (R Z2563 u58 58) u178 178),Z3953⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4098,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u21 Z1046 21),Z1958,(R u57 Z2923 57)⟩,⟨Z469,Z1214,(R u76 Z2256 76),Z3352⟩,⟨(R u79 Z656 79),(R u62 (R u32 Z1516 32) 62),Z2411,Z3689⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1799 100),Z2639,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4025,(R u65 Z32 65),(R u65 Z32 65)⟩,Z934,(R u100 Z1863 100),Z2682⟩,⟨⟨Z286,Z4135,Z286,Z286⟩,(R Z1102 u150 150),Z2020,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z502,Z1341,(R Z2299 u173 173),Z3469⟩,⟨Z719,(R u79 Z1595 79),Z2450,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4045,(R u65 Z68 65),(R u65 Z68 65)⟩,Z972,(R u101 Z1889 101),(R u62 (R u56 Z2767 56) 62)⟩,⟨⟨(R Z349 u69 69),Z4161,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1144 21),(R u57 Z2076 57),Z3231⟩,⟨(R u76 Z547 76),(R u76 Z1423 76),Z2344,Z3521⟩,⟨(R u79 Z771 79),(R u37 (R u1 Z1666 1) 37),Z2485,Z3915⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4083,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1021,(R u37 Z1912 37),Z2852⟩,⟨(R u1 Z408 1),(R u32 Z1190 32),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3317⟩,⟨(R u76 Z614 76),Z1500,(R Z2381 u126 126),Z3642⟩,⟨(R u79 (R u76 Z810 76) 79),(R u100 Z1754 100),Z2594,Z3958⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4115,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1061 85),(R u37 Z1969 37),(R u57 Z2927 57)⟩,⟨Z479,(R u57 Z1239 57),(R u100 Z2260 100),Z3372⟩,⟨Z675,(R u62 Z1520 62),(R u79 Z2415 79),Z3703⟩,⟨Z897,Z1809,(R (R Z2644 u113 113) u123 123),Z4001⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
