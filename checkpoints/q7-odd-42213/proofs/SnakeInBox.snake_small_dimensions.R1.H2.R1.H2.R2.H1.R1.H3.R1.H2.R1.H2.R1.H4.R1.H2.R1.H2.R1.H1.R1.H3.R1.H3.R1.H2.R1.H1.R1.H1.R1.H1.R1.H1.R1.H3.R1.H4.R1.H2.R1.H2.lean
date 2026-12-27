import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2579618 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 117658213859356) (lf 548869) (lf 548869)) (lf 8560118009301034123400) (lf 44535120453701) (lf 1062977070576468132)) (node (node (lf 9887797121270329483268) (lf 15033172035) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12953460911) (lf 6375989319) (lf 17114718415)) (node (lf 14362534034) (lf 68723839311931) (lf 52232641470535) (lf 68727731888189)) (node (lf 106113677893777) (lf 106115691421881) (lf 139103322218701) (lf 3178813))) (node (node (node (lf 4630585349) (lf 15033720928) (lf 4630585349) (lf 4630585349)) (lf 1053944579064430754) (lf 119310502125705) (lf 8781695141208057757862)) (node (node (lf 44531361898505) (lf 13422649416) (lf 44531361898505) (lf 44531361898505)) (lf 483379) (lf 53331750363153) (lf 129757943038128)) (node (lf 119859250946194) (lf 106115557187765) (lf 123709622493385) (lf 2089087)) (node (lf 24741763391493) (lf 565315) (lf 69825498701903) (lf 3342667))) (node (node (node (lf 4765048839) (lf 15771959336) (lf 4765048839) (lf 4765048839)) (lf 8707709976289488437388) (lf 12175328519692063703106) (lf 1908937)) (node (node (lf 12013707411) (lf 139652339056726) (lf 12013707411) (lf 12013707411)) (lf 103915996881045) (lf 8265082710607389065360) (lf 2023603)) (node (lf 103914654638229) (lf 7084401006900703232156) (lf 14698569883) (lf 3195139)) (node (lf 6912548903) (lf 14295834821) (lf 140202699579599) (lf 3244399))) (node (node (node (lf 4899020805) (lf 13087801408) (lf 4899020805) (lf 4899020805)) (lf 16040452263) (lf 7315497029) (lf 1941709)) (node (lf 5704687637) (lf 1531963) (lf 51132995510293) (lf 16577781975)) (node (lf 270353) (lf 8523341871) (lf 68725718556749) (lf 3227941)) (node (lf 26940786663433) (lf 98531217785703672605851654) (lf 123709890961569) (lf 116557896908816)))) (node (node (node (node (lf 1106053) (lf 15771861020) (lf 1106053) (lf 1106053)) (lf 483375) (lf 57729259986953) (lf 1892455)) (node (node (lf 112711552966797) (lf 876611) (lf 112711552966797) (lf 112711552966797)) (lf 106114751766673) (lf 14027448519) (lf 140203773452463)) (node (lf 163848) (lf 35738221977629) (lf 6308945990) (lf 68727664771132)) (node (lf 105563922071696) (lf 106115691389089) (lf 121510330736797) (lf 3350935))) (node (node (node (lf 9463472261) (lf 16912769148) (lf 9463472261) (lf 9463472261)) (lf 7315267629) (lf 8560262142083443769540) (lf 1908841)) (node (node (lf 114910844559501) (lf 117661971955796) (lf 114910844559501) (lf 114910844559501)) (lf 12550824083) (lf 14027448521) (lf 811091)) (node (lf 51131384569883) (lf 139100906021045) (lf 123159866671304) (lf 69827176546366)) (node (lf 99517413531813) (lf 1614019) (lf 6376087639) (lf 3277149))) (node (node (node (lf 13355786375) (lf 12080144436) (lf 13355786375) (lf 13355786375)) (lf 7449485359) (lf 1925325) (lf 1925227)) (node (node (lf 12013756563) (lf 138553498501216) (lf 12013756563) (lf 12013756563)) (lf 9002839869819446395028) (lf 5704933395) (lf 1859795)) (node (lf 8117414157133615939724) (lf 4362592315) (lf 53332555817045) (lf 3293443)) (node (lf 6912532487) (lf 14295801989) (lf 53332690051153) (lf 3252619))) (node (node (node (lf 40134926016521) (lf 123158187999296) (lf 40134926016521) (lf 40134926016521)) (lf 8781505959783715618958) (lf 15906513101) (lf 15906480301)) (node (lf 83418980840616371454885892) (lf 8254890043) (lf 50583239688212) (lf 8389615675)) (node (lf 6509830161) (lf 140200686117039) (lf 105180088500219139439820828) (lf 3211559)) (node (lf 468396903785332744) (lf 113812943986823) (lf 1013431976714764448) (lf 9664552976)))) (node (node (node (node (lf 1204359) (lf 12080930868) (lf 1204359) (lf 1204359)) (lf 1433773) (lf 468418346611163204) (lf 61029808136231)) (node (node (lf 5301985295) (lf 16912449603) (lf 5301985295) (lf 5301985295)) (lf 12953460905) (lf 16040714439) (lf 16040960177)) (node (lf 10404369013426366930962) (lf 68723839311901) (lf 8191327264458147414166) (lf 139105067049149)) (node (lf 417827) (lf 106115288670369) (lf 9298167940976811278492) (lf 3211591))) (node (node (node (lf 11074117765) (lf 11274838056) (lf 11074117765) (lf 11074117765)) (lf 11879686309) (lf 8560262142083443769480) (lf 7047028777)) (node (node (lf 7674638256168252850316) (lf 15772319828) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 32988906012708) (lf 123709085556937) (lf 2023669)) (node (lf 51131384569877) (lf 139101174472885) (lf 8255168603) (lf 1148555360443678942)) (node (lf 11342749829) (lf 1613893) (lf 8523604055) (lf 3211625))) (node (node (node (lf 11208417415) (lf 117659824472116) (lf 11208417415) (lf 11208417415)) (lf 4228243471) (lf 1794243) (lf 1007723)) (node (node (lf 3556941843) (lf 138553901154406) (lf 3556941843) (lf 3556941843)) (lf 507954) (lf 14698586323) (lf 2072821)) (node (lf 6375858209) (lf 8523358271) (lf 51133398294557) (lf 3211529)) (node (lf 127004935774343) (lf 56630151028807) (lf 436900847076114464) (lf 85771570872336))) (node (node (node (lf 110510650499207) (lf 138551351017536) (lf 110510650499207) (lf 110510650499207)) (lf 35737416605737) (lf 13758931085) (lf 1957999)) (node (lf 99516339626117) (lf 12819325107) (lf 121510330671253) (lf 17114833147)) (node (lf 6509830173) (lf 35738356260897) (lf 139103322218715) (lf 3195179)) (node (lf 101716705222823) (lf 127008023109831) (lf 1859683) (lf 10940022812)))) (node (node (node (node (lf 1597587) (lf 1597603) (lf 1597587) (lf 1597587)) (lf 1433763) (lf 468418346611146760) (lf 495453140528185382)) (node (node (lf 95667176464518) (lf 116561655005256) (lf 95667176464518) (lf 95667176464518)) (lf 1466419) (lf 1712209) (lf 130857723297968)) (node (lf 102265051635858) (lf 68723570745373) (lf 9076798001593970114710) (lf 1139548161054572732)) (node (lf 1466531) (lf 869299194305052832) (lf 6510338139) (lf 3195211))) (node (node (node (lf 13221798021) (lf 117659019165736) (lf 13221798021) (lf 13221798021)) (lf 11611185293) (lf 876621) (lf 15638257833)) (node (node (lf 3422724115) (lf 126458199326806) (lf 3422724115) (lf 3422724115)) (lf 99517816152213) (lf 15101206729) (lf 2007219)) (node (lf 103914654638235) (lf 103915996946589) (lf 16846135515) (lf 1148553160883421374)) (node (lf 1368103) (lf 11953832472922519257092) (lf 123710025162959) (lf 3244397))) (node (node (node (lf 1140924423) (lf 15772057652) (lf 1140924423) (lf 1140924423)) (lf 12819243183) (lf 5436448837) (lf 2056427)) (node (node (lf 3557007381) (lf 17046683755) (lf 3557007381) (lf 3557007381)) (lf 105565532881064) (lf 14698569875) (lf 2007221)) (node (lf 1318945) (lf 516155) (lf 53332555767837) (lf 3227925)) (node (lf 1384489) (lf 56630687948871) (lf 123710025212113) (lf 105562780467216))) (node (node (node (lf 110512261177481) (lf 14227767363) (lf 110512261177481) (lf 110512261177481)) (lf 11215908654132681342992) (lf 1695823) (lf 13503584176538449985582)) (node (lf 810733704834072708) (lf 9224227824150620029082) (lf 9002984002601856041108) (lf 17114816699)) (node (lf 4362346513) (lf 35738289143856) (lf 139103053766813) (lf 3326251)) (node (lf 6789194545579406164104) (lf 8486430125394151096454) (lf 15637979301) (lf 10469531676))))) (node (node (node (node (node (lf 548871) (lf 123155772080156) (lf 548871) (lf 548871)) (lf 8560118009301034107016) (lf 57729259987013) (lf 1099005867595432100)) (node (node (lf 86321394720901) (lf 15033983072) (lf 86321394720901) (lf 86321394720901)) (lf 11879702673) (lf 7449731143) (lf 17114718383)) (node (lf 14362534022) (lf 68723570860085) (lf 51682885648454) (lf 68726792364093)) (node (lf 123705863938193) (lf 106115691421873) (lf 123709890863261) (lf 3244349))) (node (node (node (lf 2483200005) (lf 15436374118) (lf 2483200005) (lf 2483200005)) (lf 1417261) (lf 119311039013061) (lf 9076843046387410583718)) (node (node (lf 44531361882121) (lf 15772221512) (lf 44531361882121) (lf 44531361882121)) (lf 417811) (lf 12396576851988690042896) (lf 1007715)) (node (lf 1286173) (lf 106115557187741) (lf 123159866687700) (lf 69827243532351)) (node (lf 29139809902597) (lf 581699) (lf 6510338127) (lf 3178833))) (node (node (node (lf 9597689991) (lf 138549740404776) (lf 9597689991) (lf 9597689991)) (lf 1433647) (lf 1695949) (lf 1908905)) (node (node (lf 14161191059) (lf 126458870415456) (lf 14161191059) (lf 14161191059)) (lf 6936804533563976614036) (lf 1728595) (lf 2056419)) (node (lf 103914386137229) (lf 9298023808194401697964) (lf 16846119067) (lf 3227907)) (node (lf 56627600613383) (lf 117111478853765) (lf 1008928926708973774) (lf 3285391))) (node (node (node (lf 40134925950981) (lf 109964048269376) (lf 40134925950981) (lf 40134925950981)) (lf 12819226767) (lf 7315628109) (lf 1941677)) (node (lf 46731190509573) (lf 4228358203) (lf 50583239802948) (lf 2056315)) (node (lf 532513) (lf 1040447) (lf 51132995575837) (lf 3260709)) (node (lf 57727649128487) (lf 98531217821735768159698950) (lf 123709890896033) (lf 117657408552976)))) (node (node (node (node (lf 1204357) (lf 138548935098396) (lf 1204357) (lf 1204357)) (lf 876591) (lf 57729796874309) (lf 61029942616135)) (node (node (lf 918828891648401540) (lf 1925187) (lf 918828891648401540) (lf 918828891648401540)) (lf 12953460909) (lf 14966989007) (lf 131407143362735)) (node (lf 262152) (lf 68723839311925) (lf 51682885648454) (lf 563017030879117372)) (node (lf 123156108116112) (lf 106115691323553) (lf 139103053717661) (lf 3178821))) (node (node (node (lf 10000343173) (lf 17046986878) (lf 10000343173) (lf 10000343173)) (lf 4094009381) (lf 7969930299079227113608) (lf 7047274569)) (node (node (lf 97317584773257) (lf 123159530176596) (lf 97317584773257) (lf 97317584773257)) (lf 837768498751226002) (lf 15101206735) (lf 811059)) (node (lf 33537319477269) (lf 139100906021021) (lf 1794139) (lf 69827176415294)) (node (lf 11611218085) (lf 1630403) (lf 8523604059) (lf 3342685))) (node (node (node (lf 10134610055) (lf 13087703092) (lf 10134610055) (lf 10134610055)) (lf 4228243495) (lf 1695939) (lf 893035)) (node (node (lf 14161240211) (lf 139653010145376) (lf 14161240211) (lf 14161240211)) (lf 9002857884217955877012) (lf 6107619411) (lf 1859763)) (node (lf 8117414155484147122316) (lf 69823350956091) (lf 68725987057755) (lf 3326211)) (node (lf 88859811084653856798556166) (lf 7822338331541218279556) (lf 53332690051105) (lf 3187075))) (node (node (node (lf 4899282953) (lf 126456722931776) (lf 4899282953) (lf 4899282953)) (lf 1450033) (lf 14027432077) (lf 16980484301)) (node (lf 99516339626131) (lf 12819341499) (lf 117112149942421) (lf 8523833435)) (node (lf 6510092321) (lf 105565935583406) (lf 105181121531399715726917660) (lf 3227943)) (node (lf 468400752277372936) (lf 127008023060679) (lf 1013431976714698912) (lf 15771762704)))) (node (node (node (node (lf 1335431) (lf 12886237248) (lf 1335431) (lf 1335431)) (lf 1417379) (lf 360328107062231048) (lf 495453140528414790)) (node (node (lf 9961593105863934074886) (lf 16913031292) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879653521) (lf 16040845519) (lf 15906709713)) (node (lf 102814874558611) (lf 33538661785629) (lf 9076798002144061571222) (lf 139104127525053)) (node (lf 811043) (lf 7121298999747529801888) (lf 1826911) (lf 3227975))) (node (node (node (lf 13221601413) (lf 13087604776) (lf 13221601413) (lf 13221601413)) (lf 12685025453) (lf 8560262142083443753096) (lf 1621353597059530792)) (node (node (lf 7674638256168252850312) (lf 138552693194836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 32988906012692) (lf 14027432137) (lf 2056437)) (node (lf 2213753419977885646860) (lf 106115557073053) (lf 4501428942933745877018) (lf 1148555360443678910)) (node (lf 12148121765) (lf 46734412161093) (lf 8523604047) (lf 3228009))) (node (node (node (lf 13355901063) (lf 123157382692916) (lf 13355901063) (lf 13355901063)) (lf 7449600047) (lf 1925339) (lf 1941739)) (node (node (lf 5704425491) (lf 139653412798566) (lf 5704425491) (lf 5704425491)) (lf 409638) (lf 14295916691) (lf 16980549845)) (node (lf 34087008157710) (lf 4362592303) (lf 68725718605853) (lf 3244301)) (node (lf 127005338427527) (lf 56630687899719) (lf 53332622934048) (lf 10939924496))) (node (node (node (lf 110512261111943) (lf 139650862661696) (lf 110512261111943) (lf 110512261111943)) (lf 35737416605713) (lf 15906611405) (lf 69826438291535)) (node (lf 117108525670533) (lf 12819325083) (lf 9003002018649834406084) (lf 16980599003)) (node (lf 35736342732817) (lf 35738356162593) (lf 123709890977949) (lf 3244331)) (node (lf 128104984289447) (lf 127007486173319) (lf 13060772241828601151522) (lf 92369446043676)))) (node (node (node (node (lf 873787397950718084) (lf 13423108168) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532079) (lf 114912455614661) (lf 135805189808295)) (node (node (lf 113261375774854) (lf 117661166649416) (lf 113261375774854) (lf 113261375774854)) (lf 434227) (lf 53331750412361) (lf 1071986469257216176)) (node (lf 119857237680274) (lf 95507501207548606221221916) (lf 123709622509781) (lf 1139548160517701820)) (node (lf 1859747) (lf 869299194036617376) (lf 53332690001999) (lf 3244363))) (node (node (node (lf 1105927) (lf 123156577386536) (lf 1105927) (lf 1105927)) (lf 15906218149) (lf 647235) (lf 15638257865)) (node (node (lf 369322658980069395) (lf 14362173526) (lf 369322658980069395) (lf 369322658980069395)) (lf 103916265447589) (lf 123709085524113) (lf 2056439)) (node (lf 86322065875085) (lf 139100905971885) (lf 14832853147) (lf 9408965512754617893054)) (node (lf 3154452519) (lf 11953868503918561476612) (lf 140202833862871) (lf 3309933))) (node (node (node (lf 2751537159) (lf 138550545711156) (lf 2751537159) (lf 2751537159)) (lf 16040468655) (lf 6241787981) (lf 1941613)) (node (node (lf 5704491029) (lf 17047576702) (lf 5704491029) (lf 5704491029)) (lf 12886417588) (lf 8043744303020015894674) (lf 16443416757)) (node (lf 270365) (lf 8523341883) (lf 68725987057741) (lf 3277077)) (node (lf 26940786663461) (lf 47834057990151) (lf 123710025212065) (lf 9664225296))) (node (node (node (lf 756683911430455428) (lf 14228676692) (lf 756683911430455428) (lf 756683911430455428)) (lf 106114751783081) (lf 5436465223) (lf 17114718439)) (node (lf 954848892909928580) (lf 1548349) (lf 9003002017000365523092) (lf 16846119099)) (node (lf 6509830161) (lf 35738289143840) (lf 123709890928845) (lf 3178801)) (node (lf 8560118009301034123428) (lf 8486466154191170060422) (lf 15906414757) (lf 13087506460))))) (node (node (node (node (node (lf 548883) (lf 126454307012636) (lf 548883) (lf 548883)) (lf 483373) (lf 40136939708425) (lf 1099008066618687652)) (node (node (lf 95118293082253) (lf 15435874371) (lf 95118293082253) (lf 95118293082253)) (lf 106114751766697) (lf 7449862223) (lf 16040714415)) (node (lf 2214764553) (lf 68723570860061) (lf 6308946002) (lf 68727664902236)) (node (lf 123708011454621) (lf 106115691421857) (lf 139103322218653) (lf 3277117))) (node (node (node (lf 4630683653) (lf 1335403) (lf 4630683653) (lf 4630683653)) (lf 3288703013) (lf 114912455598217) (lf 9076870068535266164902)) (node (node (lf 44533509398537) (lf 138551887888456) (lf 44533509398537) (lf 44533509398537)) (lf 12550840499) (lf 12396644407632502292496) (lf 1007699)) (node (lf 33537319477275) (lf 139101174472891) (lf 119311374647496) (lf 69826438225983)) (node (lf 10773096719422698307588) (lf 680003) (lf 8523620447) (lf 3293521))) (node (node (node (lf 10134560903) (lf 139649252048936) (lf 10134560903) (lf 10134560903)) (lf 3288719399) (lf 1679555) (lf 15638012073)) (node (node (lf 10403111059) (lf 15033262176) (lf 10403111059) (lf 10403111059)) (lf 9002857885867424759972) (lf 5839167571) (lf 2056403)) (node (lf 8117288054694580748428) (lf 1564735) (lf 9224371956933029675162) (lf 3252619)) (node (lf 3154436103) (lf 13490495621) (lf 1144036915530088654) (lf 3309935))) (node (node (node (lf 2751602697) (lf 116561118134336) (lf 2751602697) (lf 2751602697)) (lf 16040583343) (lf 14027432133) (lf 16980484301)) (node (lf 46732801187861) (lf 4094124083) (lf 50583239802900) (lf 8523849851)) (node (lf 794657) (lf 8523341871) (lf 68725718556701) (lf 3309861)) (node (lf 57727649128485) (lf 118211393167559) (lf 1013431976714764496) (lf 123154966773776)))) (node (node (node (node (lf 1335429) (lf 139648446742556) (lf 1335429) (lf 1335429)) (lf 876603) (lf 44535120437257) (lf 57731273252903)) (node (node (lf 918828892453707908) (lf 1597547) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879686289) (lf 16040730831) (lf 9372022478413690945710)) (node (lf 2147647496) (lf 35738221912093) (lf 135804250415255) (lf 68726725247036)) (node (lf 303139) (lf 106115557171377) (lf 139103053652125) (lf 3227973))) (node (node (node (lf 11074084997) (lf 98967321215016) (lf 11074084997) (lf 11074084997)) (lf 7315234853) (lf 8560226109437932765320) (lf 7047274537)) (node (node (lf 6493974569610265067656) (lf 126458065109076) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1482805) (lf 123709085573265) (lf 679987)) (node (lf 51129505521685) (lf 106115557138605) (lf 6376104027) (lf 69826371108926)) (node (lf 99517145063557) (lf 1728707) (lf 69825364418639) (lf 3318163))) (node (node (node (lf 11208351879) (lf 109963242962996) (lf 11208351879) (lf 11208351879)) (lf 3154436111) (lf 1794255) (lf 909419)) (node (node (lf 1220629) (lf 15435915366) (lf 1220629) (lf 1220629)) (lf 9002857885867424645268) (lf 5839151123) (lf 1728691)) (node (lf 8117414157133615890572) (lf 4362592303) (lf 53332555816989) (lf 3350935)) (node (lf 96218610196615) (lf 1630279) (lf 53332555735073) (lf 3219847))) (node (node (node (lf 79791760605864921497911300) (lf 12885778496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 35737416622121) (lf 14832738501) (lf 16980484269)) (node (lf 117108525670547) (lf 12685107355) (lf 121510599237829) (lf 8523833403)) (node (lf 2214830097) (lf 139650796044462) (lf 105181121517887267174711324) (lf 3309863)) (node (lf 468400752277356552) (lf 118210990497927) (lf 1013431976446263456) (lf 138548129792016)))) (node (node (node (node (lf 1597575) (lf 548899) (lf 1597575) (lf 1597575)) (lf 1532077) (lf 468414498119122952) (lf 495453140528414758)) (node (node (lf 96216999387271) (lf 17046683715) (lf 96216999387271) (lf 96216999387271)) (lf 12953460881) (lf 16040714383) (lf 15906513073)) (node (lf 120407060603027) (lf 68723570810925) (lf 9076770979996205891734) (lf 1139548161054703836)) (node (lf 1351843) (lf 869299194305118384) (lf 53332690034775) (lf 3342663))) (node (node (node (lf 11074183301) (lf 109962437656616) (lf 11074183301) (lf 11074183301)) (lf 15906250925) (lf 630851) (lf 1908967)) (node (node (lf 7674638256168252833928) (lf 139652204838996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 29140413874196) (lf 15101206733) (lf 2007267)) (node (lf 3394345040695296950284) (lf 139101174472877) (lf 14967087323) (lf 1148555360443547838)) (node (lf 12148056197) (lf 46734143692805) (lf 123710025195735) (lf 3342697))) (node (node (node (lf 13356032135) (lf 126455917625396) (lf 13356032135) (lf 13356032135)) (lf 4058562945784431820814) (lf 1053962173398220994) (lf 1958123)) (node (node (lf 46732801122323) (lf 16912449643) (lf 46732801122323) (lf 46732801122323)) (lf 507942) (lf 14698602707) (lf 16980549813)) (node (lf 51679194202126) (lf 69823350956079) (lf 53332555767885) (lf 3211535)) (node (lf 783718705347707014) (lf 47833655336967) (lf 53332622835744) (lf 92368640737296))) (node (node (node (lf 110510650499205) (lf 13422362691) (lf 110510650499205) (lf 110510650499205)) (lf 35737416572945) (lf 15906480269) (lf 69826438291503)) (node (lf 117110136348821) (lf 12550824091) (lf 8117540287063797563540) (lf 16980598971)) (node (lf 53328528777233) (lf 35738221944865) (lf 139103053766869) (lf 3260715)) (node (lf 97318121808009) (lf 127008023044231) (lf 1892579) (lf 98966515908636)))) (node (node (node (node (lf 1409359877) (lf 14228414548) (lf 1409359877) (lf 1409359877)) (lf 1925295) (lf 128106595147973) (lf 9076870068535266394310)) (node (node (lf 1187857) (lf 123158724870216) (lf 1187857) (lf 1187857)) (lf 3959857203) (lf 53331750395977) (lf 130857723101360)) (node (lf 119859250954395) (lf 95509714830349899919622172) (lf 119311441764553) (lf 9335178535360133824700)) (node (lf 1351717) (lf 869298094524989600) (lf 69825498701911) (lf 3260747))) (node (node (node (lf 2617319431) (lf 126455112319016) (lf 2617319431) (lf 2617319431)) (lf 15906349229) (lf 745539) (lf 15638257833)) (node (node (lf 10134659219) (lf 15772336214) (lf 10134659219) (lf 10134659219)) (lf 103916265447573) (lf 14027399313) (lf 2023651)) (node (lf 121506572230805) (lf 139100905971869) (lf 16846151899) (lf 3162371)) (node (lf 56628003282983) (lf 117111747322053) (lf 140202833862863) (lf 3342701))) (node (node (node (lf 4899020807) (lf 139650057355316) (lf 4899020807) (lf 4899020807)) (lf 12819226791) (lf 7315529805) (lf 1639370194860736556)) (node (node (lf 3556941829) (lf 139654889193596) (lf 3556941829) (lf 3556941829)) (lf 12416614568) (lf 1744981) (lf 17114783975)) (node (lf 4362346525) (lf 8523341883) (lf 53332555702301) (lf 3293467)) (node (lf 22542605918217) (lf 56630687883271) (lf 123710025179297) (lf 13087408144))) (node (node (node (lf 900799099506311300) (lf 14362001475) (lf 900799099506311300) (lf 900799099506311300)) (lf 11879702697) (lf 6376005711) (lf 16040911055)) (node (lf 954862087049461892) (lf 35738222026805) (lf 9003002018649834291348) (lf 9372081034554964132026)) (node (lf 6510092321) (lf 35738289045536) (lf 139103322218709) (lf 3211569)) (node (lf 8560081976655523119240) (lf 8486466157489704943750) (lf 1099008067021586628) (lf 109961632350236))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10469859356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 876589) (lf 44535120453641) (lf 1099008067021340836)) (node (node (lf 112710479126669) (lf 15436636262) (lf 112710479126669) (lf 112710479126669)) (lf 11879686313) (lf 4058707078566841466894) (lf 140203773452495)) (node (lf 262164) (lf 35738221977645) (lf 5839142982) (lf 68727664902204)) (node (lf 123708011454609) (lf 106115691389105) (lf 139103053717709) (lf 3309885))) (node (node (node (lf 4630814725) (lf 1925283) (lf 4630814725) (lf 4630814725)) (lf 4094042157) (lf 119311039013001) (lf 9076870067985174806694)) (node (node (lf 44533509529617) (lf 139651399532616) (lf 44533509529617) (lf 44533509529617)) (lf 12148170899) (lf 123709085573321) (lf 1007667)) (node (lf 33537051025429) (lf 103916399665309) (lf 123159866687688) (lf 69827176546398)) (node (lf 10773132750418740527108) (lf 811075) (lf 69825364451415) (lf 3178845))) (node (node (node (lf 11208302727) (lf 105565196386356) (lf 11208302727) (lf 11208302727)) (lf 4228259887) (lf 1794253) (lf 15638012073)) (node (node (lf 12013723795) (lf 15772418144) (lf 12013723795) (lf 12013723795)) (lf 9002857885867424759956) (lf 6107603027) (lf 2056371)) (node (lf 8117414157133615939732) (lf 4362592315) (lf 1810525) (lf 3260675)) (node (lf 6912598055) (lf 14295867589) (lf 1843297) (lf 3342703))) (node (node (node (lf 4899086345) (lf 117660629778496) (lf 4899086345) (lf 4899086345)) (lf 16040452239) (lf 14832771277) (lf 16980484269)) (node (lf 46732801122309) (lf 4094124059) (lf 46734747664404) (lf 8389615707)) (node (lf 4362346513) (lf 140200686117051) (lf 68725718491165) (lf 3326245)) (node (lf 468400752277372964) (lf 127007486189767) (lf 8302034753247350751392) (lf 126453501706256)))) (node (node (node (node (lf 1597573) (lf 11275624488) (lf 1597573) (lf 1597573)) (lf 10994736881380318609442) (lf 57729796874249) (lf 56631493189671)) (node (node (lf 1171471) (lf 1925315) (lf 1171471) (lf 1171471)) (lf 106114751733905) (lf 14966972615) (lf 16040960209)) (node (lf 1269787) (lf 68723839311917) (lf 9076798002144061571270) (lf 139105067180253)) (node (lf 319523) (lf 106115557105825) (lf 8265136760400524181660) (lf 3293509))) (node (node (node (lf 13221568645) (lf 105564391079976) (lf 13221568645) (lf 13221568645)) (lf 7315365933) (lf 8560262138234951729288) (lf 57731273269289)) (node (node (lf 7674638247921714299016) (lf 14227955796) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 33538661720085) (lf 14027448465) (lf 67076786634802)) (node (lf 51131384602653) (lf 106115557138589) (lf 6376087635) (lf 572024230268092478)) (node (lf 12148088997) (lf 1859779) (lf 6376054863) (lf 3342691))) (node (node (node (lf 13355835527) (lf 116560312827956) (lf 13355835527) (lf 13355835527)) (lf 7449468967) (lf 1925327) (lf 876643)) (node (node (lf 1946329107) (lf 15772467302) (lf 1946329107) (lf 1946329107)) (lf 4161159206) (lf 14430150867) (lf 9224480056518695862450)) (node (lf 4228128795) (lf 532543) (lf 68725718605909) (lf 3178761)) (node (lf 127005338443943) (lf 47834058006599) (lf 53332622934096) (lf 3342715))) (node (node (node (lf 92918464454791) (lf 15772155968) (lf 92918464454791) (lf 92918464454791)) (lf 35737416622097) (lf 15906480325) (lf 15906480301)) (node (lf 117110136283283) (lf 16845873339) (lf 121510599237781) (lf 114248139091603012690067514)) (node (lf 4362346525) (lf 1581121) (lf 123709890978005) (lf 3162411)) (node (lf 97318121824421) (lf 127007083520135) (lf 1013430876934635680) (lf 139647641436176)))) (node (node (node (node (lf 1335443) (lf 1335363) (lf 1335443) (lf 1335443)) (lf 1925293) (lf 468418346611163144) (lf 468430992672604198)) (node (node (lf 113809185431687) (lf 17047249022) (lf 113809185431687) (lf 113809185431687)) (lf 7084346957107568115856) (lf 8781650092566125265038) (lf 130857723298000)) (node (lf 120409073885339) (lf 68723570810909) (lf 9076798002144061472918) (lf 1139548161054703804)) (node (lf 1368227) (lf 869299194305118368) (lf 69825498701915) (lf 3162443))) (node (node (node (lf 13221666949) (lf 116559507521576) (lf 13221666949) (lf 13221666949)) (lf 12684992677) (lf 745549) (lf 15638257865)) (node (node (lf 1204243) (lf 123159664394326) (lf 1204243) (lf 1204243)) (lf 32988905898004) (lf 14027432081) (lf 2007251)) (node (lf 88521223397525) (lf 139101174472861) (lf 14832853203) (lf 1148555359906676926)) (node (lf 6641602578041397330052) (lf 46734412128261) (lf 140202833862875) (lf 3178861))) (node (node (node (lf 1122313) (lf 12080472116) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 1679437) (lf 1925347)) (node (node (lf 1946329093) (lf 16913358972) (lf 1946329093) (lf 1946329093)) (lf 106115288703145) (lf 14430134419) (lf 2007253)) (node (lf 51681207517210) (lf 8523358271) (lf 68725987057749) (lf 3244303)) (node (lf 1035923583015338118) (lf 56629748359175) (lf 53332488618016) (lf 98965710602256))) (node (node (node (lf 110512261111941) (lf 13423370312) (lf 110512261111941) (lf 110512261111941)) (lf 11215841098488869093392) (lf 8707854109071898083468) (lf 13503516619794991923246)) (node (lf 117110136283269) (lf 16845856923) (lf 9003002018649834406036) (lf 17114816731)) (node (lf 53330676293661) (lf 292768064666468384) (lf 121510733455517) (lf 3309867)) (node (lf 128104984289445) (lf 7896134315035445444742) (lf 15906709701) (lf 105563585773596)))) (node (node (node (node (lf 2483101701) (lf 14362632278) (lf 2483101701) (lf 2483101701)) (lf 1925307) (lf 119311039013063) (lf 9076870068535266394278)) (node (node (lf 26939175854089) (lf 126457259802696) (lf 26939175854089) (lf 26939175854089)) (lf 3557187603) (lf 53331750395921) (lf 130857454665904)) (node (lf 981886983818403986) (lf 95509714816837451367415836) (lf 123709622509769) (lf 1139544861982818492)) (node (lf 29140078370853) (lf 1597507) (lf 6510338135) (lf 3293515))) (node (node (node (lf 4764803079) (lf 11275165736) (lf 4764803079) (lf 4764803079)) (lf 15906218125) (lf 876635) (lf 128108608430249)) (node (node (lf 10403094675) (lf 138552827412566) (lf 10403094675) (lf 10403094675)) (lf 101716973625493) (lf 15101206673) (lf 2023635)) (node (lf 121506572230797) (lf 139100905906333) (lf 14967070875) (lf 3187075)) (node (lf 2751782919) (lf 13758963909) (lf 140202699612375) (lf 3211631))) (node (node (node (lf 2751537157) (lf 12885450816) (lf 2751537157) (lf 2751537157)) (lf 11745419407) (lf 6241755205) (lf 2072813)) (node (lf 5704425477) (lf 12886417576) (lf 51132995624981) (lf 17114783959)) (node (lf 6509830173) (lf 516143) (lf 68725987057693) (lf 3178789)) (node (lf 57727112241189) (lf 98530627489893313900199942) (lf 123709890961617) (lf 109960827043856))) (node (node (node (lf 900812293645844612) (lf 14362894422) (lf 900812293645844612) (lf 900812293645844612)) (lf 106114751783057) (lf 7449747535) (lf 16040911023)) (node (lf 10134634630) (lf 35738222026781) (lf 1761367) (lf 2072701)) (node (lf 53330676293649) (lf 35738154827808) (lf 123709890928797) (lf 3244337)) (node (lf 8560118005452542083208) (lf 1646665) (lf 1099008067021586596) (lf 116558702215196))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdea377c6510ddd 0x23860ae88df869e 0x140a471c3d30a05 0xb32472c3d90b36) (w 0x1caa161c2c30d72 0x239e1b182cd8dca 0x138a474c4c50a09 0x882475c7050d4a)) (q (w 0x1caa1b3c36706d2 0x11c404548ed8d4a 0x1c7c359871a91df 0x1c7e2cf85088e37) (w 0x23c614d80e10565 0x23ce36f85c10a1d 0x23d630b86ab05a5 0x41a47bc3d30a11))) (q (q (w 0x169447348f981c2 0x11c4236814a91f7 0x180435a860691fb 0xd840dd82ce8c03) (w 0x1d7c3b981a5041e 0x1cf43a1873f0e8a 0x1b2c30f4607800e 0x6bc16548ff8d82)) (q (w 0x13ae36684eb1203 0x240e35f86c50e61 0x1bcc482c65f0e29 0xbb409049078da6) (w 0xb42484c145029a 0x2436395890b8d4e 0x13d2487c6ad0a09 0xb4227ac4fd0d6e)))) (q (q (q (w 0x1bc438a44fd8536 0x131427249118da6 0x245636f85129227 0x141248bc6e50e11) (w 0x246e26289198b62 0x144628886bf0a2d 0x13e228bc5b907ca 0xaca48ec0f70786)) (q (w 0x9740eb491f81b2 0x248e32f885a9243 0x1c52492c65f1165 0x6bc0ff49278d76) (w 0x24ae37887189253 0x21cc496c65f1221 0x210a497c86510e2 0x24c641b8845125a))) (q (q (w 0x24aa499c7cd0f31 0x24de19889358daa 0x24e6417864510c5 0x188a49dc65f0bf9) (w 0xfac28a493d87d6 0x25063528726927f 0x1c5a4a1c3bd09e5 0xfb428849458de2)) (q (w 0x25261a8872a928f 0xb1a4a5c5bb128d 0xa14110494d8d82 0x94412682ce929f) (w 0x9461de84f4849b 0xad24a8c2910739 0x197c38d49538536 0x1ae4363871692ab))))) (q (q (q (q (w 0x1b54369884e92af 0x1ddc3d6879e92b3 0x8824adc20f0882 0xa9c163495d8d06) (w 0xe524b0c0ef12bf 0xfb400d49638522 0x259e341869892cb 0x25a636a83310e31)) (q (w 0x4cc2a382fb0e31 0x1d343bc4133826a 0x1adc28a4135841e 0x25ae26784f68ef3) (w 0xe524b6c8ed0a05 0x25be19881a906ce 0x25c619e86d50e31 0x13da4b9c6f50441))) (q (q (w 0x10c24bac58b0da6 0x1c6a4bbc42f08ca 0x25ee2c689798cca 0x80a4b2c3ab12c9) (w 0x139a4bec1af0522 0x16d44a3497f898a 0x2606375872a928f 0x15124c1c65f0d2d)) (q (w 0x16042f249858de6 0x262632f8698930f 0x83a4c5c6ad09cd 0x14ec2f447778eee) (w 0x263e2c28970931b 0x1c524c8c4910d19 0x4542a249938d72 0x23b4282499589b2)))) (q (q (q (w 0x191c1488200932f 0x9462c482509333 0x10ca4cdc3c109f1 0x17f24cec49900ae) (w 0x1a6a4cfc46508d2 0xb3a4d0c4990cc2 0xf0430149a386a2 0x269e37d86ce934b)) (q (w 0xaca4d4c4b30865 0x5ac2e949ab8d5a 0x110449987be935b 0x25224d7c6771267) (w 0x26ce4d189b18d4e 0x5ac4dac35706f9 0x26e63788730936f 0x1dcc4ddc7c90e85))) (q (q (w 0xec42fe49bd800e 0x65c0ec81d4937f 0x270e19d82209383 0x270a4e2c54709f5) (w 0xd5c16649c38652 0x1c4dd879a938f 0xa6c15849bb8882 0x272e2ce85029393)) (q (w 0x17524e6c1590165 0x19ac2fe49cf8b4a 0x274e14d82ce93a3 0xcfe195833f0441) (w 0x26a4eac1af0bfd 0x1d343a549d784be 0x1d360b585d68e97 0x1544ecc19703a9)))))) (q (q (q (q (q (w 0x27760b5837c93b7 0xee24dfc9bf09c5 0x1e5c4efc73f0f16 0x3ac4af49e18882) (w 0x278e2c989c692bf 0x1b3a4f2c6e50e09 0x39427249e78de6 0xa6c1b182ce93d3)) (q (w 0x27b61d8860293d7 0x1a64244866908a9 0x1a5a4f7c3ab0d3e 0x7524f8c69f046a) (w 0x8824f9c25703e2 0x122434f49f58df2 0x27e606d87f493ef 0x1c124fdc4990bad))) (q (q (w 0x27fe2ff89fd8cb6 0x1d0e3a28743000d 0x1d1632d819d0c01 0x280615a86ad09c9) (w 0x1c22501c4d5134d 0x4d43e34a058616 0x28262308704940f 0x1e5c39f87b70cb9)) (q (w 0x3342744a0b8882 0x283e0e78220941b 0x83a508c0e112a5 0x6744f649bd937a) (w 0x38435382b293db 0x1b3a502ca050616 0x83a509c6f90552 0x1aac16747738ee6)))) (q (q (q (w 0x285e1a2873a942b 0x286627286a50e09 0x110250dc06b0829 0xc84110479b8f36) (w 0xce41938220943b 0x28863528708943f 0x15642744a2389c6 0x289e32f85fe944b)) (q (w 0xad2514c237058d 0x3844fc4a2b81c2 0xaae06482aa93f3 0xb2a516c0850481) (w 0x19b438e4a2f8532 0x28ce0b285d49463 0x1f524e7c165139d 0x17fa51ac06b00ce))) (q (q (w 0x5c43fb4a378cda 0x1a9c3954a3982fa 0x1cfc39e80069477 0x28f61b182d48e7f) (w 0x1cf251fc55909c9 0x174a39ec00713be 0x5c42e949df8ab2 0x27d632c89f49483)) (q (w 0x41a521c0650fc5 0xd3c16a4a45819a 0x29263788732948f 0x281a4f9c19713e5) (w 0x1cac12986770696 0xa6c1694a078e4e 0x29361ab837a9497 0xb4a527c59f1181))))) (q (q (q (q (w 0x294e2838a518d5a 0xdf252ac3c90c05 0x3740864a57869e 0x296e04280b094b3) (w 0x1c2252ec59f0ba9 0x29861598a5f8d4e 0x10ca531c3c909e9 0xf042794a658782)) (q (w 0xacc06684fa94cf 0x20e42ce884494d3 0x29b61a789d294d7 0x1392537c0e50565) (w 0x133c2894a71819a 0xbdc17a86ce94e7 0x29de176834294eb 0x287253cc3170fed))) (q (q (w 0x6d41644a1d865a 0x180c23785fe94f7 0x29fe0b1810a94fb 0xdfa540c4cf09f1) (w 0x2522541c31102de 0x11a434c4a858b62 0x1ac0f54a878d3e 0xf4c2d885089513)) (q (w 0x141c35486129517 0xe5c13f8a1c951b 0x15944894a8f8736 0xa241b34a9181b6) (w 0xb12549c397073a 0x8d438b86c70462 0x2a5e2b284e4952b 0x143a54cc5b90a1d)))) (q (q (q (w 0x53254dc4d50b6a 0x1943ef4a9d830a 0x235c50e4a9f80d6 0xccc1104aa18662) (w 0x6141ce43238646 0x19cc33a895a9547 0x2a9e3548616954b 0xe6a554c5b111cd)) (q (w 0x12c42f74aab8502 0x1f8a557c581155b 0x16e42f64ab1897e 0xf343134ab38956) (w 0x22fc2d888dc956b 0x6e41e68622956f 0x2aee55385069573 0x2af625c86410d3d))) (q (q (w 0xb0a539c51b14e5 0x187255fc02b005a 0x18b444f4ac18ce2 0x196c3024ac38c62) (w 0x97402881d4958b 0x2b1e32f871683ab 0xb0a564c6350d31 0x1243114acb819a)) (q (w 0x1ad436582c4959b 0x1ad436582c8959f 0x2b4e23485ee95a3 0x187a3a5c74b000d) (w 0x99434e4ad58dba 0x188a56bc2810736 0x2b662fa86350dc2 0x2b6e17d8345072d))))))) (q (q (q (q (q (q (w 0x1a8253dc6d914f5 0x28a41644add8c82 0x2b7e2dd89149453 0x402570c9f50e65) (w 0x3ea080c1030022 0x13da081c0110012 0xc941104ae38afa 0xf345604ae5866a)) (q (w 0x2b9e0728a969583 0x1ca2574c5f50c39 0x1b945424aeb8dca 0x1cd434189f495db) (w 0xc443fe4aef8e72 0xd1439a4af1914a 0x2bce35386e305a2 0x2bd6196828b0739))) (q (q (w 0x1c5457bc6c30c09 0x1cdc35d873895f3 0x1ce601988ee8e6f 0x752477c04d13ad) (w 0x196437e41d5832e 0x1a3632a868c8dfb 0xfe21fec3ab07f9 0xeac1fb43f98756)) (q (w 0x136e1d684da87ef 0x145a1e5c3a90795 0x65c0eb45178a3e 0xfee1d583fa83af) (w 0x24820dbc195036d 0x19544c84921832e 0xaae17a82aa9323 0x72a32ec64b0cb9)))) (q (q (q (w 0xe841dd41cb831e 0xee61d083b88777 0xf8a1efc3a307bd 0xe8c1f043e38746) (w 0x19e6326867887c3 0x17ca33bc64d0ced 0x6340d245f38c9e 0x69e0c681a6834b)) (q (w 0x26924a5c51f1295 0x1b4451b49a58dae 0x28de36b8a5493af 0x2a5252ac6d115f1) (w 0x85c4f74a958676 0x2a963268aa493df 0x181a4b7c19512dd 0x1d24003418d831a))) (q (q (w 0x1d063a080068c0f 0x83a003c747000d 0x1dc410747478ede 0x83e3ba820e8e93) (w 0x11023b7c7970881 0x1e7422047718f32 0x1e5e3cf84408eeb 0x17ca220c7a10881)) (q (w 0x1f3c37745f38f5e 0x1d1e3e587468ddf 0x1d023b7c7cb0edd 0x1f343a447418f9a) (w 0x1dc63e687708e93 0x1d823acc7c90eb1 0x1f243b547618f92 0x1e363e4878c8ed7))))) (q (q (q (q (w 0x1eca3c9c7c90f25 0x1f0c3b147998f92 0x1e3e180068ec7 0x1dd2107c7c3041d) (w 0x1eb43ae47758f86 0x1e3e3d6878e8ebb 0x181a3cec7ad0f49 0x1eb43cb46078f5a)) (q (w 0x1d9e3c487668f2f 0x6a3c4c88f0035 0xeb400d444b8896 0xea61d4801a875b) (w 0x6a3cfc88d0035 0xeac00d439f873e 0xebe1d7801a8757 0x6a222c4450035))) (q (q (w 0x20cc00d445188a2 0x1e9643b801a8f43 0x6a3d6c87b0035 0x224c00d47af90c2) (w 0x1f0e44b801a8f67 0x6a3e4c87f0035 0x220c00d47cb910e 0x1f3e425801a8f9b)) (q (w 0x6a3eec7dd0035 0x6422a401b8ff6 0x1fee40c84548033 0x1152007c00f08a9) (w 0x209c3fd4015802a 0x1e26413878888ab 0x1e7a155c1990555 0x205c1cf479f904a)))) (q (q (q (w 0xebe0cd83ae873f 0x1e820c9c1930be5 0x206c3d245f3901e 0x1e9640e87ac8f43) (w 0x1eca3d6c8130f5d 0x20ac3e147af9052 0x1f0e40f87c88f67 0x1f323e4c8230f95)) (q (w 0x20443e747cb9042 0x1f3e3e987dc8f9b 0x2a5200dc7f10035 0x1adc27547d38daa) (w 0x1f7616b896e89d7 0xeb23fdc34f09f9 0x13dc27a84d30786 0x202a40cc6d30afa))) (q (q (w 0x26f2413c3090616 0x68c419c29f053a 0x2992425c2b70566 0xb42430c4b90c82) (w 0xa1c1a04877869e 0x1c6c38a86a10dea 0xd0632186d10cbe 0x21ee33084b50d2d)) (q (w 0x21fe2db85bd0029 0xaca441c36309f9 0xa9c16448878536 0x191c218488d835e) (w 0xc24526488f8972 0x21341e988549127 0x25be33d8698912f 0x9941b54a658c7a)))))) (q (q (q (q (q (w 0x2a5637889b90e6a 0x142426683d50e85 0x6b41644af98a0a 0xc2c18887f495f7) (w 0x2bfe25585e495fb 0xc444704b018b7a 0x2c1618488e09607 0x187c33181cf13e9)) (q (w 0x1b7433d8a650e66 0xb42583c6430bea 0x98c0564b098532 0xd41624b0b84b2) (w 0x132426389ba961b 0x2c3e06d810c9377 0x25ca4c5c98b0565 0x8d638d8719046a))) (q (q (w 0x25ce0de81c31379 0x882588c6f10e69 0x185213fc28904fe 0x165c4c04b138382) (w 0x2c5636285149303 0x243258bc5990ba5 0xa844de4b1986c6 0x2c7658482ca9637)) (q (w 0x11842744b1f819a 0x2c8e15182d09643 0x174a592c0cd09cd 0x2ca62a48b278b2e) (w 0x2c5a595c6df1621 0x34c0834b2d8a92 0x2cc635682d0965f 0x1e12599c6f50e31)))) (q (q (q (w 0x1d6a18fc31f041e 0x15345934007800e 0x2c9e238808c8eb7 0x1cb259ac1c10c2d) (w 0xe7a59bc3630b4a 0x23ca59cc0ef01ee 0x161c4a14b3b87ca 0x2cfe0678606967b)) (q (w 0x3c00a80190f59 0x2d0e35382ce9683 0x1eca5a2c1bf05a5 0x2d1e46d800f002a) (w 0x1caa5a4c54709c9 0x16c085435d86ba 0x2d36035810a9697 0x175a4e2c0cd1389))) (q (q (w 0x1c1c46a4b4f8aae 0xc6a5a8c64b0ca2 0x19443824b538f02 0x2d5e28e84f696ab) (w 0xa843574b5981ea 0x2d76374870896b7 0x24725afc6df0e75 0x924394491d8db6)) (q (w 0xe842714b61848e 0x9243964b63874a 0xb7c1614b65848e 0x9145a18b6096cf) (w 0x1d1c3bd4b43848e 0x1e8a5b5c27916d3 0x2db625187a38ede 0x143a5b7c35b059d))))) (q (q (q (q (w 0x2dba5b8c6e107d6 0x14742894b6f8542 0x6745174b73899e 0x2dd62508862945f) (w 0x65c32a82611385 0x2de6355861696ef 0x2dee123824505a9 0x1c325aac64b16a9)) (q (w 0xc045ae4b7d844e 0x1e00380e896ff 0x4325c0c67b11a1 0x184a5c1c05f01be) (w 0x202a5c2c481090a 0x1dfa5c3c331065e 0x19ec34f477f8e86 0x34c067856c9713))) (q (q (w 0x1e6c3ba87430f52 0x2d5e2678b569717 0x2e3616586c70e31 0x1c9a5c7c6d50662) (w 0x1caa5c8c6510c9a 0x2e561a58b938dda 0x2354436893711b1 0x2e3636a8b8c972f)) (q (w 0x18725ccc67b0e6d 0x19ec31d8b9b87d6 0x2e7e26784fa973b 0x1c9a5d0c06b082d) (w 0x2e8e2d085d508fe 0x2d625d2c34b06f5 0x21d45acc6db099e 0x2ea624d8416974f)))) (q (q (q (w 0xdea5d5c0390751 0x10625d6c3010692 0x8c0f44baf8942 0x2ece32e87049763) (w 0xb4a5bec22916f9 0x3dc3d74bb583ba 0xcc44148aa0976f 0x1b7c33d86249543)) (q (w 0x133c07a84fa9773 0x2eae0ca8baa9777 0x1cea5a0c86f1681 0x1f0433b4bbd8dc6) (w 0x2f062d0872a977f 0xdf25e1c2950fdd 0x1bb43944bc586a6 0x13e42368590978f))) (q (q (w 0x2f2e34089b89793 0xcec5e6c6671289 0x641d54bcf8daa 0x116422e88ea97a3) (w 0x2f561178a0a97a7 0x26f25ebc7c70ced 0xc045d249bd861e 0x9b41388776974b)) (q (w 0x3d419e8b6697b3 0x2f761aa837c97b7 0x6400780150f85 0x1b2430e4bdf917a) (w 0x18ec1f5867b0a32 0x2f8e361873a97c3 0x2ee45f0861d03aa 0x7561f586e10cf6)))))))) (q (q (q (q (q (q (q (w 0x2ee636d80ef1335 0x138a5f0c4cf0a31 0x1d540494be5898e 0x26c64d882d08eab) (w 0x2b825f3c36715dd 0x2b86145828106ce 0x7525f4c1c103d1 0x19ec54341d58c76)) (q (w 0x19ec5708beb8c76 0x14742678b7097db 0x2fbe37a871696e3 0x2d2c5978b830e85) (w 0x2fc600a8baa9707 0x2fce2d085970f2d 0x2fd62d085970f35 0x2d1e46d8019168d))) (q (q (w 0x174a5fbc0db020d 0x127c2eb4bf98aae 0xa2c140822097f7 0x6640ca82c497fb) (w 0x2f3e5e7836697ff 0x1cda600c6c70591 0x3dc00d4c038d12 0xa541ce4c0581ea)) (q (w 0x1fc41978bfe980f 0xf941f68bd09813 0x302e07783aa97a3 0x3012606c4cf1239) (w 0xd444d84c0581de 0x187413089d89363 0x3bc27c4c0f8c46 0x304e17d870c9823)))) (q (q (q (w 0xeaa586cb0d058d 0x133c1f6841d1822 0x114215441d981a 0x305e26b83ac982b) (w 0x53260cc6e50e4d 0x1a0c3994c1b810e 0x19942c38910983b 0x308627882ca983f)) (q (w 0x17525d7c067175d 0x308e24d84110902 0x133c28e841d0a1d 0x2f161378bc4883b) (w 0x21e2612c0db152d 0x2e142ea4c2796c6 0xee43c787ba970b 0x8bc0128c298cba))) (q (q (w 0x2da413b4c2b89ca 0x30b60eb81fc96d3 0x30be1a681c7059d 0x1ddc30381c905a5) (w 0x11fc23d86129863 0x10425c2cb851867 0xa40584c35879a 0x9cc1bf40298166)) (q (w 0x30e62d185d4986f 0x2e7261dc5bf0a1d 0x19c430a4b9d8dbe 0x1c2437186a30e76) (w 0x30fe1858706987b 0x482620c49107f1 0x12842ea4c43818a 0x5dc4ef4c4582f6))))) (q (q (q (q (w 0x312625385ec988f 0x1c62625c48f07f9 0x19ec5704c4d8bb6 0x196c3004c4f8dba) (w 0x2b360238acc98a3 0x13e2629c6610d41 0x1a444a24c558dae 0x29243418ae5072a)) (q (w 0x3166166884298af 0x316e57a8367072d 0x317641a862b1079 0x187262fc6410865) (w 0x2b443014c61879a 0x319619b87f298c7 0x319e35886bd0c05 0x173a634c4d109f5))) (q (q (w 0x2a9c4714c6b8b3e 0x198c0d985fe954f 0x31be2fd84fa98db 0xb1c36386cd0e3a) (w 0x31ce2fa85fe98e3 0x145253dc0f714f5 0xf0427a4c75899e 0x3dc07785f298ef)) (q (w 0x315e5e78c5698f3 0x196c63dc4990d39 0xcdc2c5892a98fb 0x320657c879a98ff) (w 0x320e0c0827f0739 0x105a642c7610f35 0x133c2794c8787a6 0x299e2908a669913)))) (q (q (q (w 0x25aa63bc52118ed 0x15f438d496b8a36 0x323625c86a09917 0x323e2a585950ba5) (w 0x32461878b7d06fd 0xb4459181c71635 0x12e42f64b1b85aa 0x139264ac51f1927)) (q (w 0x1f6a297c52d0a5e 0x12fc2098c9780ce 0x32661d083a30932 0x60c64bcc970215) (w 0x32642f58c9b82b2 0x1ddc3ae8110993b 0xdf404f827302a6 0x61408587db10be))) (q (q (w 0x1fe440a81590306 0xe941d185068223 0xe9407084e68ebb 0xb5c4a84c9f8742) (w 0x32860b0810a92a3 0xa543ed8ca380ca 0x2af464e8874994b 0x88447382650b26)) (q (w 0x205c11c8367112a 0x1b641654c9d9116 0xbcc64e82d10532 0x20c46528399068a) (w 0x6140a6814712a2 0x255444885571102 0x33406d87f9065e 0x137461384e70a8e)))))) (q (q (q (q (q (w 0x327c42483a1074a 0x32962fa86ce993b 0x13da653c0ff0a25 0x2c3a654c4f3006e) (w 0x5c42eb4b0f82e2 0x32b62ab8b629957 0x5c4657c0d9020d 0x32ce0be81069963)) (q (w 0x289265ac4e710f1 0x1a0c39b4a2581b6 0x32b436b8878996f 0x32ee2cf8a409973) (w 0x20c265ec6d709ed 0x18a4318805712fa 0xe841d184110826 0x32fe3ae887c92fb))) (q (q (w 0x1b6c27b8cc18a36 0x150464e88791672 0x147c2f24cc38a76 0x1b4438c4cc58972) (w 0x61465787f8998f 0x21e466085e902b2 0x14fc6618849193e 0x1ac427b4cc38a76)) (q (w 0x3643fc4cc98a26 0x1c6417d83370566 0x1b7c5794ccb9122 0x332c666c6e5112a) (w 0x21e443e86af0dae 0xe9414d8c9f0eba 0x14ec29f8543074e 0x20c416b8a28999f)))) (q (q (q (w 0x42c44a806b17ce 0x28a6445881711f6 0x23ec51486df1129 0xe9c1d286af0532) (w 0x21d466681650a7e 0x2ce436d84f70a3a 0x32b43ae887910fa 0x334629d853f0a82)) (q (w 0x22541b185a502ad 0x21246688891126e 0x59429d810f199e 0x2242661ccc31102) (w 0x141c43e4ccf8da2 0xe941d1851d19a3 0x150c667890499a7 0x2412667c8910a76))) (q (q (w 0x17aa66ac53b0a86 0x12e443a4cd7897e 0x1d2404f875499b3 0x2dec0858153061e) (w 0x10ec1be837b175a 0xd3c0018889102a 0x27e087800382c6 0x10ee661885f199e)) (q (w 0x18723aac6d31209 0x1b743438cc387ce 0x1b7433d8730999f 0xe941748b5a99b7) (w 0x129c2f34b5b874e 0x1b845cd4cdd8b72 0x197c368871499bf 0x1cda671c6f119c3))))) (q (q (q (q (w 0x339e3408ce58b7a 0x33a600c800f073d 0x151c5b14ceb8956 0x1b644464ced90f2) (w 0xbb4197811e911b 0x33c6176811c99df 0x1052679c59f0ba5 0xe841d18cf58c62)) (q (w 0x303a67cc06919ef 0x221437083eb0bea 0x18a4318862d10ea 0x8ec0db4cfb9062) (w 0x33fe19b871a99fb 0x133c65e4d018cbe 0x24fe370893e9a07 0x2cd61d383a31669))) (q (q (w 0x1b44682c3370e31 0x33ae25a8cea9a0f 0xb0a684c6b11255 0x33da685c1af05ae) (w 0x18dc6074cf780d6 0x17d437083eb1a1b 0x21d467d8b35110a 0x20c43ae8cf710fa)) (q (w 0x266a687c3311a16 0x21f4688c8750a3a 0x32b43ae8cf710f2 0x16ec6014d139062) (w 0x29d437e822106ce 0x22142fa86e10d9e 0x222c40b8cfb166a 0x32fc37ec8310876)))) (q (q (q (w 0x32c0648d131102 0x6d40d981af073e 0x32e68788910db2 0x1b3426b8cef0595) (w 0x300e152812094eb 0x32c36c8cef0596 0x344443c4cef8876 0x1bf44408cad19ee)) (q (w 0xb2c16b832d1062 0x29d467780c90592 0x343c06586d91122 0x32d2065ccbf0876) (w 0xe9406580cd1672 0x162c38e40cb8742 0xcd438b46fd8da6 0xb4253ac6d10de2))) (q (q (w 0x19b453a4cef868a 0xbb42c3871894eb 0x170408e811b0032 0x29d463f83671656) (w 0x1b5c44588170de2 0x1b5c678871899f7 0x1aba678cc9f10f2 0x343e1d383a50dc6)) (q (w 0x7743b0c7610349 0x1c8c04089d30ea6 0x174c2eb83130146 0x1abc08682b30266) (w 0x15f4440817112a6 0x41d28cf10a8e 0x22540878435074e 0x3643ae887d19f6))))))) (q (q (q (q (q (q (w 0x21e436b8d0f0ff2 0x332a040c29b193e 0x2042c586af0dc6 0xa6c1d383a50dfe) (w 0x20664f88790dae 0xa44051c1810165 0x15c24c88310fb6 0x17540e0808f0142)) (q (w 0x59416981550216 0x3332050cccd0b26 0x221405088810b76 0x225436f86cf0bea) (w 0xe9435786e30dca 0x133c36b810f074e 0xaca050c75d10fa 0x1fe4099c0d9062e))) (q (q (w 0x21e404088910142 0x2124155829b193e 0x247a040c43b0196 0x27c42f40a18536) (w 0x326466c40cb8102 0x32e06588908557 0xb7a21ac6f1131d 0x1c8e16382cb035e)) (q (w 0x1b5406480bf067a 0x21e406d84e68ea7 0x32661d083a50a36 0x2fc08e82ed0e45) (w 0x32c3a986d50192 0x2b8a064c43b0102 0x1fec424411d8da6 0x20442f80c90e47)))) (q (q (q (w 0x32a428d8cd08193 0x32fa3a9c3a50746 0x1b4c2be8753099e 0x6b416f4753873e) (w 0x1c520d6c2c70596 0x6b2668c5470cca 0x36c3fc833d1806 0x212436a84e7019a)) (q (w 0x21e41d083a5193e 0x32c040843b0ea6 0x24d23a9c0c9073e 0xcf426e8c270a8e) (w 0x21241d08a250ff2 0x89c18f4c03993e 0xdec5a18b5b19b3 0x22541a88cf186fa))) (q (q (w 0x205464f8a251806 0x5f437f83a11112 0xa6c66c4c0390be 0x1abc1bd8b430542) (w 0x162c3aa86e306fa 0x222440a83a50ff2 0x1d561a886ff074e 0x21220d6cb390359)) (q (w 0xbd417681ad160a 0x217c21d8123023e 0x220460188790da6 0x204064839f0ea6) (w 0x24b444a40c98196 0x3243fc87550b16 0x22040be8c0310f2 0x20442f80cb0ea6))))) (q (q (q (q (w 0x32625685ec8103 0x13e2065c58112f1 0x13da17ac4f708da 0x18bc59a443b9792) (w 0x1d56185837a8ea7 0xbde17b82f30e69 0xdf2496c1650ba5 0x222c6754b3584ea)) (q (w 0x142e285887c9793 0x17aa601c29b0d5d 0x15ec27a4cd9830a 0x143c029851299d7) (w 0x442c2811a99f7 0x34461a789dc9a1f 0x7f2689c30b11e1 0x180a68ac0570526))) (q (q (w 0x162c6804d178796 0x3466033810a9a03 0x1a7a68dc3c10bf9 0x16744e34d1d8526) (w 0x34860d788309a3f 0x22524cdc6d71335 0x5459d8d238b4a 0x13dc2a3853b0ba6)) (q (w 0x1474267888b05ea 0x14743698b3c9677 0x150c08f4b3d899e 0x14fc08d411f8dea) (w 0xe9c1d28c029a4b 0x34a625484329a4f 0x15062a0853b09ed 0x2c9a695c3311a15)))) (q (q (q (w 0x2bc5cf8181065a 0x1f6c2a3839b072a 0x15c1a2808f0932 0x5544be8c450ba6) (w 0x1d7443e810b02ae 0xb5c08781650522 0xbb4179839482ab 0xa4407a8d2d8232)) (q (w 0x33dc41882d702aa 0x133c28e84f282ab 0x174c2a3875d10fa 0x21d41e081651a5f) (w 0x556004801102aa 0x13cc4cd813d01f1 0x21d409ec51d0782 0x173a698c4cf19ee))) (q (q (w 0x34d63808d338932 0x1d7443e84cf0279 0x4f6008800902aa 0x12bc04b89cd0ba5) (w 0x13dc17a80150a8e 0x34d405a40978a82 0xacc09d81371996 0x212406680f909e2)) (q (w 0x21c48441378dc6 0x46c00a85418302 0x333444a853f0b82 0x25c2768ccb0dca) (w 0x24008888b026e 0x133c37188490536 0x2d409f87f8812f 0x174c24c815902e2)))))) (q (q (q (q (q (w 0x24b209bc5470b9e 0x332c06682b30e02 0x1bc04b8137173e 0x21d462287db0522) (w 0x21f46988831027a 0x44693875d0dc6 0x554424829b0012 0x31fc17b8118812f)) (q (w 0x33344488d230dbe 0x164c00886d71a4e 0x4f60b28b3a826f 0x25f40c084a10fb5) (w 0x33dc41882d712a2 0xcbc07a813d10ea 0xb5c1488d2c827b 0x2cea09fccf71062))) (q (q (w 0x5c409f8875148a 0x4dc424813d0ff2 0x25c65f80110dae 0x150c09040978dae) (w 0x151c4b881378dea 0x4464f884916c6 0x1fe209eccad1122 0x21e41d0813d144a)) (q (w 0x327c4244097812e 0x1b4c36a813d90f2 0x4fc65c8890827f 0x217c001889082ab) (w 0xe0878081012e 0x46a04bc011026d 0x4de00887190a76 0x4409b82ed0231)))) (q (q (q (w 0x2040aa8003012e 0x21246768970826f 0x2412276c879193e 0x25c09b84ed0b16) (w 0xe001808102aa 0x21243698c9f10f1 0x25c4c781378e32 0x1c620aac585066e)) (q (w 0x47c08c82ed027e 0x14ec68741198022 0x46a08cc1550232 0x4fc66a411f8022) (w 0x25c276411f823e 0x21f428d8081023e 0x25e00188810eba 0xd44444881519e1))) (q (q (w 0x1aec3628cfa827f 0x263c09c813682ab 0x25c0aa85850bd2 0x22043ae887d023e) (w 0x55a04bc0810006 0x25c2c98163069e 0x204087811910be 0x1c6a04bc0031102)) (q (w 0x5bc1bd410f95a6 0x27e04f88908233 0x22141fa81d115b1 0x15fc63b411f8c56) (w 0x27e04b809e826f 0x21fa09cc53f1319 0x55e2f785e90962 0x36c176c15b020d))))) (q (q (q (q (w 0x33ec3588a6689db 0x46c2678d250a76 0x13b443c80110202 0x20400188810ff2) (w 0x46c4a38cbe8a87 0xc44080110a86 0x164c47345438102 0x252c28888950e03)) (q (w 0x24163ae887d07da 0x2252484c4b10bcd 0x55c42489479106 0x614445857f16b2) (w 0x252e1df842a82af 0x151c66e80150962 0xe841d2888b09c6 0x26362dd8c9492fb))) (q (q (w 0x6140ab897d10f1 0x14c0c281010272 0x217c2a18905008a 0x220404b8891013e) (w 0x179a029c0810006 0x25e29d853f0556 0x56c04b8187192d 0x25e43a87f90236)) (q (w 0x4062a3857f184d 0x25c0c282ab0bde 0x27c42f801100a6 0x14e04080031102) (w 0x2124066832f1a15 0x20c443c8c9f09ce 0xe841d28cf71982 0x147c65f408190ea)))) (q (q (q (w 0x1492040c081012f 0x330404b811b9932 0x14c040c0810ff2 0xc440809f10be) (w 0x61419781468007 0x27e0b1837a80a7 0x55e17d8139869e 0x21d40018c9b028e)) (q (w 0x3d465a4543812e 0xe841d28543019a 0x330443c8c9f1092 0x330408d45438202) (w 0x25e04b85430ff2 0x36c42480530ff1 0x139c64f8547019a 0x21e41d083a5184e))) (q (q (w 0x150e14886a08237 0x20604b808110bd 0x1a5a04bcb030ff1 0x1241d6490584b6) (w 0x2694016842909a6 0x12e443083c114ce 0x25f640b8cf710ea 0x217c3ed834f1669)) (q (w 0x36c3fc81850306 0x5644be8879020e 0x273617d837a92fb 0x217c39c834f0296) (w 0x36c3fc81850306 0x5640018107019a 0x2c0c64d87f895a7 0x7ec023807c966b))))))))) (q (q (q (q (q (q (q (q (w 0xa440c382d70406 0x28dc43a8b3510be 0x180c5698879134a 0x17fc32f88910cc6) (w 0x2044be8831035e 0x545e4497d8db2 0xaae15585ee95a7 0x1bcc25a84ab15a5)) (q (w 0x222c32f87150bde 0x21f45548894966b 0x12ac56985b50b6e 0x222c2f785e9096a) (w 0x25f436c8b351122 0x2c94164497d8102 0x2d6c0884b25835e 0x1f6c09c8bc5069e))) (q (q (w 0x217c06d87f90306 0x22241d2811b09ce 0xc21e83a1000a 0xaac088c4dd02b2) (w 0x291427b411b8102 0xaac0ac811b10f2 0x1b64040897d0d92 0x21d43a988308237)) (q (w 0x18d43208643110a 0x13da08dc11b0557 0x40404b443d89a6 0x151c613857d1122) (w 0x21d2080c11b012f 0x42c02b806710c2 0x564040811110f2 0x40442f81870fb6)))) (q (q (q (w 0x44647388908203 0x4423a9c5930dea 0x164c36c8753158e 0x222c5fe8281143a) (w 0xd9c17c4111902e 0xa94088889513ea 0xa041458bfd143a 0x446001888b102e)) (q (w 0x124c3a9c01519d1 0x222c350869f08e6 0xaac2ec81110a6a 0x9741cd41118236) (w 0x254450e827d03f6 0x33e441881af05ae 0x12e425f88750fb6 0x222c40b81110bda))) (q (q (w 0x40615581010102 0x2b4a088c65f17dd 0x217a2ecc4ab1116 0x25e08d8101012e) (w 0x1a72080c88b0ea5 0x134c4cd411b84b2 0x25f62fa86028ea7 0x10524c2c5b51309)) (q (w 0x41a569c3a10746 0x1b445634b3582de 0x12d42c185ee958f 0x4f604b813c9677) (w 0x31fa5acc35106f1 0x21dc42f4bc58da6 0x16d42854bc9830a 0x349c37185450b26))))) (q (q (q (q (w 0x134400183a50746 0x2cec2bf85ef0bb2 0x25c424829b1792 0x1512285c13d0102) (w 0x1cda2ecc5b70dee 0x2b8a59dc48b091a 0x2cec066810109a2 0x11a417d83670566)) (q (w 0x1b4c488892b047a 0x22425e4c88b102e 0xa6c5e48bef8266 0x1c6417d891e9793) (w 0x225437288910da6 0x247e371829b1792 0x349c48f8b0510bd 0x21f42dd8946923f))) (q (q (w 0x20448f85e50eba 0x212428587f9027a 0x15f45f74081812e 0x4f428587f90102) (w 0x20604b88490536 0x10a204bc3e70851 0x1b1438a413d8782 0x119423484f30a17)) (q (w 0xd4416844698da6 0x135467d491f8536 0x2f263788ac6928f 0x25525f7c0870169) (w 0xcf45634c7f867a 0xbec5634c978de2 0xcf449a88949933 0x309c3fc813f0a8e)))) (q (q (q (w 0x13741d0817d144a 0x2044408cad1122 0x217a09fcc9f1092 0x1a7a09fc13f193a) (w 0x123434c49358952 0x40415586a1184f 0x444379858717fa 0x205c32f8ac712aa)) (q (w 0x4fc43c86d31116 0x212405087f89937 0xbec1988337193b 0x326e42f88911936) (w 0x5943838c7d0ba9 0x2f9c39985930dc6 0x84414083690d06 0x225436f888b102e))) (q (q (w 0x28741918c9c98fb 0x222c40b82fb18fa 0x22043ae887d10be 0x333263ecc9b0102) (w 0x5c438485d30b26 0x22043ae887d0abe 0x1ae417c4c9d8102 0x2e7c4fa822106ce)) (q (w 0x3340a588fd0112 0x59408081070b12 0x222c40b85bf0b82 0x225404088810006) (w 0x1b6c5148ba691fb 0x1c2442482990a8e 0x2bcc0668d270d5e 0x1fe447e8165020e)))))) (q (q (q (q (q (w 0x21e41d383a5193a 0x225436f885f027e 0x204440875d10fa 0x1e0a5d3cc7d1936) (w 0x349c074831b0eb2 0x88c0b2810715e6 0x205c3fc88fd17ce 0x21e400280011116)) (q (w 0x225436f885f027e 0x2d6c63e875d10fa 0x60408881174e 0x28a4350841d10e9) (w 0x1abc38282990cb6 0x12641d383a515e6 0x4fc43c86db0bae 0x174c2c98be70516))) (q (q (w 0x1d7443e86df1116 0x205c64d80811102 0x2e9c18b884910be 0x225400081710abe) (w 0x291464d80811102 0x204440800102e2 0x33423a814a8003 0x126408387f90d3a)) (q (w 0x175408085470abe 0x16fc2e081590ba6 0x1a0c5f383990b26 0x4108828106d2) (w 0x205c44a86df18fa 0x21f442f80031116 0x326c04088810eba 0x2044408c9b11f6)))) (q (q (q (w 0x222440a8b688003 0xa644e681ac800b 0x5f41b7834f10ee 0x1b6c04088810002) (w 0xb2a074c13f10f2 0x42c17d81e11a42 0xd3c523837d0272 0x2ce4074839f054e)) (q (w 0x204440800102fa 0x3a609f88790db6 0x33dc43a8cd31335 0x21e426781af1062) (w 0xfb421741ad827e 0xaac43a83c119a6 0x4fc43c883119ee 0x43402b81af01d2))) (q (q (w 0x40be81ad019a 0x15120d6c0811102 0x4042a3859302aa 0x126425485d70baa) (w 0x191c03989770862 0x22040018cd307da 0x2212001c4cf0102 0x7f40dc81d10c2e)) (q (w 0x2ebc02b87db0526 0x21d4155811f15a6 0xe9c1d083a30006 0x40be813f10f2) (w 0x6b407480811102 0x1af42c98cfa8007 0x334c1e089a51a5e 0x20c467b82ab10ea))))) (q (q (q (q (w 0x40be81ad0006 0x133c36d80811102 0x32fc074813f10f2 0x1752000c0010e46) (w 0x190409e40038b26 0x1a62040c3e50952 0x5dc1bd40e98d0a 0x47e340869e8203)) (q (w 0x1a7209ec3f90a1d 0x5ac1bd413f9676 0x7861e08c88835b 0x13ca155c4d50a25) (w 0x1b242fe441d8dae 0x180c67e85fc88eb 0x24ea391c6b70d92 0x1b4c27947598da2))) (q (q (w 0x15f448847838afa 0x20560ae88928fb7 0x1cc240bc5470e39 0x16f45e548758b76) (w 0x23f611c81b69127 0xb2a488c62b0c25 0x17d45ce4977867a 0x2b4e48782d29453)) (q (w 0x5400780190f49 0xfd460b4b399162 0x2d6e37085110a26 0x2da60d782a50589) (w 0x1a624a7c27b129d 0x1c6c19f867f04fa 0x2f2e2628506974f 0x10cc248804907f9)))) (q (q (q (w 0x1b7430e4c178852 0x188437083f698fb 0x14b42204c898c3e 0x1b743124c9b88c6) (w 0xd844ad4c9d8cf6 0x25c44234c9f86b6 0x25c606d80e10fee 0x1fda65ac039036d)) (q (w 0x39c3a54cb9867a 0x155c5114cbf81aa 0x15c426a89849983 0x129c2588014930b) (w 0x333648782d09997 0x1c5411e82eb0441 0x56c6574cd38e32 0x20ce41982b299ab))) (q (q (w 0x30ea0f0c6d703c1 0x1c2261dc6df09aa 0x5a42ea4cdd862a 0x33b6337860499d3) (w 0x1c324a1c57b1285 0x33c618a82b1045a 0x86e108821b0685 0x33de16980410a0d)) (q (w 0x33e62d88357132d 0x2bee36d80f715f5 0x23a2606c51d1819 0xbec5264cfd8b3e) (w 0x34862c985049a1f 0x4324a0c9410a09 0x19944a24d2380ca 0x1b7c2dd8b109a4b))))))) (q (q (q (q (q (q (w 0x6440c782d29a4f 0x64635d8ac6831f 0x266a696c1b313ad 0x2922697c4cf0a3a) (w 0x34d633d8d318dba 0x10425cdc5f51735 0x164c39b4d3788c2 0xf2a69dc6711a73)) (q (w 0x16743934d3d88de 0x155c4894d3f8dca 0x350e36e87349a83 0x32225dcc4d31771) (w 0x2da26a2c6210912 0x2da616b86d90642 0x2aaa6a3c16d0219 0x316c57a8a1d06ce))) (q (q (w 0xf0436b84fa9557 0x35260b28cf298b7 0x188a49ac6811269 0x2b926a5c1d107de) (w 0x122c2f74d4d8d06 0x12e429085ee9a9f 0x354e01c83ca9aa3 0x355633284b50d41)) (q (w 0x2b8a087c581021d 0x2b8e26786d30a36 0x1cd26abc33712f5 0x196c34b4d598dc6) (w 0x64e1d381929ab7 0x21820f0c51d03c1 0x1b6c5dd43a78a42 0x299e36b8a6690c3)))) (q (q (q (w 0x442234c46708d1 0x147404041118da2 0x2eee3258c9a8103 0x2062483c575120d) (w 0x1b745f648198a42 0x2e9e31e8ba697db 0x188631086bd0c49 0x2f4a312c44917d9)) (q (w 0x1b5462b4bd38ac2 0x63c06b8b3e97db 0x2cfe2c28c7e81af 0x1c6c5c686c518dd) (w 0xcf42c58b8d8e32 0x645f84c5781ea 0x31765618c5c97e3 0x38e07380e30635))) (q (q (w 0x70e0e1805b03d1 0xb4a39ec18f0e79 0x1e743dd4c6f8382 0x326e237871a98ff) (w 0x354a446c0ef1119 0x13342834d5d88da 0x14926b0c3d31abf 0x358e2f485eb0972)) (q (w 0x63c13b80050efd 0xb8c17282ce800b 0x285650a86148eff 0x184a6b2c249048e) (w 0xcec38d4d6787a6 0x14842f2433b8cce 0x6142f74d698972 0x35ae25c85210afe))))) (q (q (q (q (w 0x302a6b6c3d30a0d 0x153c2714c0b81ee 0x63c3a5873d0882 0x35c615182d29adf) (w 0x35ce2b08a0909c5 0x138c38480251379 0x69a4dec18f09ca 0x16945274d75844a)) (q (w 0x1f442af87ec949f 0x16c41b189969aef 0x57c0b487d0932f 0x3c00c87ce82d3) (w 0x17a26bcc7eb002a 0x161438e4d4f9a9e 0x1b7c2dd85189af7 0x12d42c185ea9afb))) (q (q (w 0x360628d87829aff 0x360e25385bd0bd5 0x30da6c2c30f0e11 0x1242884c3782f2) (w 0xfac54d4d87808a 0x169c3934d898dc2 0x16c44a04d8b8dd6 0x363e2d485049b1b)) (q (w 0xf826c8c90b0e51 0x37c3a58d938f2a 0x2cbc0858107007e 0xedc2734d95831e) (w 0x1e443b8874101be 0xb54591804107c2 0x16a42838d9502a2 0xede0c784c511d2)))) (q (q (q (w 0x1ad635a86c909f5 0x1e462ea845b0ba5 0x2a92503c18f140d 0x63c4254aa5831e) (w 0x25ce0c789729097 0x1d0239fc18f0e7d 0x63c4dd4741831e 0x1d2e0c7874a9377)) (q (w 0x181a3a1c18f0e85 0x63c3bb4607831e 0x4d60c781348eef 0x1d1a3b9c18f0ee5) (w 0x63c3a44747831e 0x83e0c7820e8e93 0x256a57cc18f15f1 0x63c5ec495b831e))) (q (q (w 0x2dae0c78b6a97b3 0x2e0a18fc18f063d 0x63c5c54b83831e 0x1e0c780069717) (w 0x2c6a618c18f1861 0x63c6404b1b831e 0x327e0c78c9e9903 0x32fa419c18f1065)) (q (w 0x1264350418f831e 0x27e1ab809e997f 0x3656303876d0395 0x2e6a6cbc7750f51) (w 0x181c3bb4b9b8c6e 0x366e3a187c09b33 0x9cc4ad4d9d8cee 0xd5c0d64d9f96da)))))) (q (q (q (q (q (w 0x368e24a80ae9b43 0x1d3e036873f0e9d 0x36960d286070ec9 0x6400780150f95) (w 0x12cc34b4da7918e 0x1d2c2204da98cca 0x2a8e1918aa29b57 0x18526d6c1810731)) (q (w 0x7046d7c2d30d56 0x36ce1a284fc9b63 0x326a6dac6430d31 0x35345244c9b88da) (w 0x1b2c35c8ac49a9b 0x264e36389928d73 0x1ff444c815b11f1 0x38406c87fe958b))) (q (q (w 0x5326dcc2b31b6f 0x283a6ddc23f047a 0x1e9c2b44a0f832e 0xfe4288476f8ede) (w 0x8c6d247a796b6 0x274a6dec2b10566 0x327c4ad8aeb049e 0xc5418185610a9e)) (q (w 0x7441fa86229b7f 0x16543cd4dc18dc2 0x92433b4dc38b36 0x15940728a609b8b) (w 0x29be1848a6e9b8f 0x26b26e4c3b31b55 0xac2154dcb8aae 0x13ea6e6c3c309ea)))) (q (q (q (w 0x2ad26e7c6db01ee 0xa444204ab58372 0x195425c86969ba3 0x18c46e84dd38ca6) (w 0x375e2ab84e49bab 0x151c2ab871b11ad 0x18dc68d4dd98ca6 0x346e32b86530dae)) (q (w 0x107c2fe86b10c39 0x375445186970846 0x195c32986550c52 0x376e06689528847) (w 0xb126eec6350c3d 0x7b40ce8b099612 0xa446bc884100ca 0x113c224826b052a))) (q (q (w 0x1b6c1c3834508a6 0x108c1c18db310b2 0x1ac0fb88408847 0x3341e681090c42) (w 0x1ab40dc82c70a0e 0x195416882d50532 0x15430e4b099612 0x2eac2fc8ddf8c3e)) (q (w 0x1b0436682a709f2 0x195c32a82c3058e 0x19546ef46cd8db6 0x378e31a8de18cae) (w 0x22f45848d1b1145 0x1b6c1a28de30dc2 0x1b3407780f70f12 0x21641c383830846))))) (q (q (q (q (w 0x1b6416244239b66 0x7cc42081e7033a 0x18a442c826b0372 0x136c36c86ce8d9b) (w 0x3784366862707ea 0x114c32a86590022 0x1e2226dc8590cae 0x2c3416386cf0186)) (q (w 0x136c36c86570cb2 0x36cc42c8383070e 0x1e4c1f040c38846 0x1b741b644238f36) (w 0x30e10f821d0186 0x30c26dc29919dd 0x1b3603481ec8187 0xb3a584c59311d1))) (q (q (w 0x7040f54b0d8382 0x2c3614d8b0c9a37 0x18b46e84de3868a 0x37960e082d49ba3) (w 0x35e416181611489 0x2164420828f03ee 0xe1c1a284fd1bca 0x114c06188cf0706)) (q (w 0x24a20fbc449089e 0x35e40b0810b00ae 0x216442081b9051e 0xd1427e8de505aa) (w 0x11242278453070e 0x30e0fb80c3119e 0x194c1e086d70bf9 0x1b3445141f78cae)))) (q (q (q (w 0x113c14a8d7904d6 0x17fc0ce844908a6 0x175a1c1c6530cae 0x369c40481750ab2) (w 0x22c42298449089e 0x24a60bd85d68d9b 0x22c4366832f1bb2 0xe0c6e981f71b4e)) (q (w 0x17fc34b8cb50932 0x194c32a82170bfa 0xa546bc88410cae 0xe0e2248453089e) (w 0x346a366c1750bad 0x19046ecc8a300d2 0x35e4420826b0706 0x1124229844f052a))) (q (q (w 0x38408443839ba2 0x37a62d285ce9bcf 0x374c24c8da70aae 0x112432a86410d2e) (w 0x37643298453089e 0x195432c873311b6 0x1b5c36888b111ae 0x35e46e883830d62)) (q (w 0x113c224826b052a 0xe0e42080c308a6 0x114e37285a50e4d 0x41a6e8c72505a9) (w 0xa441c14dd382c2 0x37660c385ee8707 0x22f26f5c6dd0e65 0x236c32b8cdf132e)))))))) (q (q (q (q (q (q (q (w 0x30c1c188cf1bd6 0x18826f6c6590caa 0xa3c3f54def879a 0x2e8420b884100ce) (w 0x6e451e4dd59baa 0x37ac46d86211be3 0x19540618383119e 0x126434b40c38cb2)) (q (w 0x228c32a86531baa 0x30e6f680c3079a 0x233a6c9c74b1b25 0x30e06183830c6a) (w 0xe0e46b86fd1011 0x22c26eac0370795 0x7de1e68bcb03ee 0x18726f0cde113b1))) (q (q (w 0x195c66f88bd03ee 0x32d42fe41f78caa 0x378430f4ded8bfe 0x37ce17d82ca9bc3) (w 0x194c32a84bf0d2d 0x87410b82971beb 0x2fc1d54df78186 0x16744d84df9806e)) (q (w 0x9ac4db88da9363 0x21bc6fb89b7918e 0x1b746f04df78186 0x87432b86551bee) (w 0x37de0b189b49bc3 0x37826fdc57f0bd5 0x37f631c8de18c6a 0x275632b865313a9)))) (q (q (q (w 0x26de06189b710dd 0x277251dca3b059d 0x1b7439d8dff868a 0x195432c88c7136e) (w 0x26de061886f04d6 0x202407880eb0f11 0xde417d83110586 0x26e439d88d7068a)) (q (w 0x9ac32a86590dba 0x7c40e880c310de 0xb52075cde103de 0x6e407588db06a2) (w 0x141a075c0c310de 0x1ac44ea40f19662 0x195c32a80eb0c3e 0x1ac46bd40eb9bc2))) (q (q (w 0x6e446b88090c3e 0x274c17d830b0612 0x194c32a865906f2 0x30c437826b0cae) (w 0x236c36e873a8f13 0x195432c834506a2 0x3ac3c488589af7 0x30c4378d7b136e)) (q (w 0x3602075cde10c72 0x133c6544789899e 0x25b24dbc57d0da6 0x187c36e88db06a2) (w 0xfd445e8dfd12db 0x21bc32b865500aa 0xf3407585930186 0x1da411587489af7))))) (q (q (q (q (w 0x16ec68888c69b03 0x30c43780eb04d6 0x26ce4d988da9c03 0x164c061886f1c02) (w 0x195c30f81b901d6 0xfdc6fe86e10caa 0x18826bdc44f1af6 0x26ca6fec6551bfa)) (q (w 0x37f40dc81f318fa 0x30c43786570caa 0x7ce07585931bc2 0x35ec31d861b03ed) (w 0xfac45e896d03e6 0x7cc1e68d7b0c76 0x195c32a80eb0b26 0xe0a075c0c310de))) (q (q (w 0x196417d83090616 0x6744e441f38ca6 0x534149873883ef 0x371c2a380cd1012) (w 0x235c1a18a231316 0x1b5c36883b11162 0x5640fb85ff0c02 0x194c10f821706fe)) (q (w 0x30c437826b0cae 0x384274421f855a 0x1c741d885470687 0x235c45886d10bfa) (w 0x87c17d830b03e6 0x21bc32b86530cb2 0x1b644ea41f38186 0x21d20f9c1f310b2)))) (q (q (q (w 0x87e32a86590dbe 0x17fa1c1c5471a65 0x2de44d1461b8dae 0x9ac6ff47398382) (w 0x2a9a404c0c310de 0x9ac688487587a6 0x7cc14b8df5118e 0x30c437821d042e)) (q (w 0x85e1ee8aba83e7 0x21d210ec22b06fd 0x164c45e82978382 0x196439987370dbe) (w 0x233c40488b18caa 0x20260f9862901d6 0x7cc40486411145 0x202432288409013))) (q (q (w 0x23dc45e48d783e6 0x1ccc39b86df0b26 0x3ac46786550cb2 0x5fc14987ea8cb3) (w 0x228c32c834506fa 0x30c437826b11ae 0x1c1232cc8091082 0x7ca404c6e70a9e)) (q (w 0x1ac53f48d78c86 0x7045bc82ce92db 0xd3c07588cf1367 0x22f41e980c310de) (w 0x228c07588cf043e 0x18a446b88410c82 0x3ae32c88c703e6 0x7ce35886c10589)))))) (q (q (q (q (q (w 0xdf210fc1c11475 0xd44135865982c6 0x30c43780eb11b6 0x3ae32188408187) (w 0x223a437c06b03d9 0x1541fc488f8a42 0x235e3728706917b 0x27224eac3510e59)) (q (w 0x67415b4aa78616 0x2de62ce85ce9577 0x2b22699c0e11315 0x2b2606186530caa) (w 0x36d269ccd390ba9 0x35ee06186530caa 0x22c46f0c3451bc9 0x1a6431486411146))) (q (q (w 0x210432986550186 0x22c656488cf1af6 0x3746fac0d11861 0xd6c59187409bfb) (w 0x9e40138b6b0efa 0x10641eb82251aca 0x1ac5d081eb03d2 0x2746bd88410382)) (q (w 0x112432088a30982 0x12644458649089e 0x1a6431488cf0d3a 0x236c32986550186) (w 0x5ec08542799162 0x21043f5844980ca 0x1a7434c8647097a 0x113e06186530caa)))) (q (q (q (w 0x1b640f4819d0c09 0x195c6bd88410382 0x126420c83b1119e 0x18a425f87eb00ce) (w 0x1a7425c88a30d32 0x192606186530caa 0xa6c3218c6f1081 0x233c34c864910b2)) (q (w 0x192606186530caa 0x9e232bc035036d 0x142213ccac90c92 0x3446d546498b3a) (w 0xa7614e82b09083 0x2daa42cc2a1059d 0x19cc393488b96de 0x153c5f248b18b42))) (q (q (w 0x236e3a387b6919f 0x1faa252c7a30949 0x5f40bc88c7097e 0x12e422788c68f47) (w 0x194c32a869d1146 0x1a743d18b4d0186 0x3ac06186530caa 0x30c32986550d32)) (q (w 0x117c2eb40c384f2 0x27a075c49d0832 0x1b4c5ab427985f6 0x1743a0877c889f) (w 0xb42329c27700c2 0xab416e465585ca 0x1fae03584188f47 0x1d0a451c4bb0bcd))))) (q (q (q (q (w 0x2e6a463c773037e 0x14b43824ac98dc2 0x5945fc4b578dce 0x1ba4181870696df) (w 0x35ee00e80069737 0x29026ffc17d0ea9 0x15542eb4e018abe 0xfc01e8a529c07)) (q (w 0x381e020874a9c0b 0x1dda704c7490ed1 0x35ca705c3550696 0x161467f4e0d898a) (w 0x298e0798a629c1f 0xb52708c5470bd1 0x12fc34e4e138372 0x385e35186149c2b))) (q (q (w 0x38662cf890f10ed 0x274a5fdc55b17f5 0x1dca70dc37903b6 0x72410b4e1d8ec2) (w 0x274c0ed82b0842f 0x57c4ef41db86f2 0x387e2ab870893bf 0x2692710c3b509d1)) (q (w 0x151c2eb4e238c82 0x389e36885fe9c4b 0x254a714c0e70e85 0x167c2824e2b833a) (w 0x38be02d81089c5b 0x38c601f804103d5 0x58c0834e3387c2 0x41410e81a69c6b)))) (q (q (q (w 0x141a10ec1eb03ce 0x306271bc74b07ba 0x16b42818e398906 0x1dd43d4856a9c77) (w 0x10b425c85228ad7 0x38c42834775885e 0x1b9c38447a98e96 0xd3458d4e318a9e)) (q (w 0x32e61988cb89c7b 0x38fe2b985831681 0x131427285cb020d 0x141c02081e89c83) (w 0x1b8c3934e4380b6 0x2cfc4654e458e3a 0x392637487069c8f 0x10b2725c6bb0c45))) (q (q (w 0x1fa4726c4bb0c82 0x172c4f088a1118a 0x15c035805f00ca 0x42408383cd0902) (w 0xec41d0845f0a0e 0x131427284e70a5e 0x16144384e4f91d2 0x1d2c6ba8e429ca3)) (q (w 0x1ca23b3c7670f52 0xcf449547a986a2 0x1fdc43888730db2 0xcf4378880c9ca7) (w 0x54a72ac95519c2 0x24c1a4837b05ce 0x1102049c26d17b2 0x151c4368e530ac2))))))) (q (q (q (q (q (q (w 0x1ac6f28d9285cf 0x58c53f834f1696 0x14b42d882e71caf 0x23a4283848101b6) (w 0x37c069875d0ece 0xb9e26282ad1c9e 0xc6c115822703d9 0x39666b9870d0dd2)) (q (w 0xf747218d751c65 0x1e043c2873f0ec6 0x7a23b1c7670f2a 0x1d940e08d1b1aea) (w 0x394a3c0c6071b26 0x38ce43487f71ca2 0x131427184611cb1 0x19472687d89ca3))) (q (q (w 0x1d8c7198e5100ae 0x21a422083b310c6 0x1d9c28383cd10da 0x138c1d882ad0eba) (w 0x20323b1c4c51b1e 0x19043ba4e339c8e 0x16c472b87628eeb 0x37c06d82e70b3e)) (q (w 0x12043ae8e4f01a6 0xb9e47484c50a0e 0x1d8e67b8a2f1c85 0xcbc3b18b131b25) (w 0x193432788070db2 0x1aac33c86148ec7 0x7046f282d306be 0x1f1c2838763076e)))) (q (q (q (w 0x1314156875d0ece 0x1e6c2f388c48ec7 0x1d0c24c845b02b2 0xf543f585250216) (w 0x13843b183ff00d6 0x33427f84dd0a8e 0x1d7406980df01b6 0x1f1e2628d8f0a0e)) (q (w 0x28be0f48d7503d5 0x1c2c2f4858511a9 0x231440387870636 0x192c328820d040e) (w 0x42c220860702b2 0x1ac1d983d50a4a 0x1f1c271876307fe 0x13fc26e85b11b1e))) (q (q (w 0x120406d80cd0b26 0x34c3ae87670a0e 0xdbc26282ad01be 0x23a472782e70b3e) (w 0x84202873c85cf 0x8420289e08ec7 0x1f1e28381090902 0x139c22f88e90a5e)) (q (w 0x20c4589c4c509ca 0x391e1738d75907e 0x21142fa86dd1a19 0xec1ee85a7107a) (w 0x20c441a873d13c2 0x343624083cd107e 0x20d2726c61105a9 0x29fc02b84050eea))))) (q (q (q (q (w 0xf3427f84dd0762 0xb9c41784c50a0e 0x394601f8a7e9c9f 0x20fc41884410e96) (w 0x14b441785070902 0x24ac67c88449ca7 0x394c2b08843067a 0x1b6472784e30a8e)) (q (w 0x36c3f980d301be 0x20bc26288e91c8e 0x363c2204e4f85ce 0x20c468683d50e96) (w 0x120406980df107e 0x391c47484c50a0e 0xf541db4d0d85ce 0x14b4220874b1c6e))) (q (q (w 0x20fc4188d0d09c6 0x141c24080d301be 0xb9c72388e9098a 0x38de3538d729a1b) (w 0x394e262815105a2 0x42c3bac0570ee9 0x211421a88431ca6 0xec41d988350b62)) (q (w 0x141c1e684ff09ba 0x1fcc41d88e9098a 0x34341738e4701b6 0x149425d808a886b) (w 0x36ec2f485eb036a 0x5344218e0f171e 0x10d427185470ac2 0x20ec0c28d0d08ae)))) (q (q (q (w 0x33426284ff09ba 0x393c19788e90b26 0xb9c72380db0fe6 0x21b2173c8e90b3e) (w 0x10d63258651187e 0xc7618e820f0f09 0x1f1a686c0190f99 0x1aba3e3c3a110ae)) (q (w 0x1d8c328864f053e 0x1f1c28381091626 0x117c1d0852f1c5e 0xb9c26284e509ce) (w 0x248c38a429f91d2 0x16142d8885d0de2 0x216c36889f910a6 0x25cc10e452f81c2))) (q (q (w 0xf840498c910eca 0x1942b087570c0e 0x11045c1806b00b6 0x58c53f8bad0a0e) (w 0x1d9c3ca85af1b1e 0x14bc26280d301c2 0x21244748857108e 0x16e14f82e701c2)) (q (w 0x129c25d800f0115 0x8fc33586f30a4a 0x1c642f5814d0bd2 0x161470783370da2) (w 0x3432049c0c3030a 0x1e0210ec00f002a 0x21341db83dd0eea 0x158427183b10766)))))) (q (q (q (q (q (w 0xf342408d8f0882 0x16c049885b0a0e 0x212442b88530ece 0x33407089f901a6) (w 0x131427f84dd053e 0x16e474859305ce 0x8fe06f805f0211 0x35d202dccfd00b6)) (q (w 0xb9c02d882d01c2 0xb9e25c8428853f 0x197c56e43b78c76 0x216c671885c8a5f) (w 0x1d9e31b8c9c8eaf 0x36aa3bac3011c91 0xe723c0c3b5079e 0x1bc468347958662))) (q (q (w 0x2b7600e8bb08f8f 0x2ec600e802303d9 0x341e328864f0d5d 0x254a1aec6ed06b9) (w 0x197c34e4d0d8346 0x36ee32084289aeb 0x63614d819f0319 0x1bb637682e30e55)) (q (w 0x18d433d85f518f9 0x15842a7879a9c8f 0x394e368892a9c9f 0x395e32f86410c01) (w 0x1dca14ec3030539 0x18121a4c34906a6 0x343272cc6d10e26 0x2e5c42b4d0d81ce)))) (q (q (q (w 0x396e3538704972f 0x295272ecce310e1 0x197c4aa82fb1576 0x23142c288069577) (w 0xecc1ea87809cbf 0x26e4175895c8f03 0x65411b86bd15de 0x1b443208e570bfa)) (q (w 0x30c3788ac70cbe 0x23f601888fc92bb 0x39860cf8313056d 0x3772731c67b1bd5) (w 0x377636e85f50cf6 0x1d92732c3d50a0d 0x224c10e47658f1e 0x21743ab85710b02))) (q (q (w 0x17f210ec0c310a6 0x1af42fe4e678d86 0x39ae31a85fc9cd3 0x39b642e8ddd10a9) (w 0x6e40e08ddd11a1 0x39c633681b69cdf 0xdea1f0c1c107c1 0x3772098c131025a)) (q (w 0x17d47354e738372 0x215449186d11cd7 0xd9e06183669ceb 0x1f72110c0c30441) (w 0x30c19f47dd8186 0x287e0618a1e867f 0xc8a50ec0c31439 0x30c57243238186))))) (q (q (q (q (w 0x270e06189c295cb 0x3a547c0c3151d 0x30c549400f8186 0x8d606182349527) (w 0x5213fc0c304fd 0x30c00c40158186 0x21fe061887e8033 0x2f9a570c0c315c1)) (q (w 0x30c5f64be78186 0x2ff60618bfc97db 0x2f3a555c0c31555 0x30c6274bcf8186) (w 0x2f460618bd0989f 0x334a641c0c31905 0x30c4a74cd38186 0x2e9e0618ba6929f))) (q (q (w 0x2fc2665c0c31995 0x30c5514bf18186 0x283e0618a0e9547 0x2352061c0c31a99) (w 0x37744114d4d96aa 0x1f3273bc1971056 0xd343bb4e79801e 0x16e0ec805a9cf7)) (q (w 0x256a5a9c74716a5 0x643d74e7d86b2 0x129c665800f1cff 0x129c5a34e818962) (w 0x543e44e838962 0x2872742c00f0032 0x6144a84e878d06 0x3842724951865e)))) (q (q (q (w 0x2172745c8471d13 0xa6c67b4e899d12 0xe52747c18f1d1b 0xcb41b34e879d0e) (w 0x3a4e1cd839d1d23 0xa1450e8367072d 0x1c32749ce9304f6 0x1b6417d82c90d72)) (q (w 0x1ae616b8d0b035e 0x6bc32186d918c5 0x342c06d8b8698c7 0x138c1d886b89d2b) (w 0x3a54066829f098a 0x1ae6489829f019a 0x39e274ac66306cd 0x3a6600c8e97802a))) (q (q (w 0x16a43c0884d126a 0x190c6b18d7f0ae6 0x164c27f84dd0522 0x138c28381851092) (w 0x27e406980e110a6 0x1ae4744829f0b3e 0x198c2ff45a9898a 0x16a448946b98356)) (q (w 0x6ac33186008b53 0x35b44354e9b8c86 0x3a7641789390c72 0x1b2c32d8c130595) (w 0xec474e86030c02 0x6bc43880cd09c6 0x3a2c36c805b105e 0x16a648985a9098a)))))))))) (q (q (q (q (q (w 0x1374429809313f1 0x33469580e1019a 0x131427f859f09ca 0x24e14f85a90b26) (w 0xb1c3ee82a5129d 0x1b541988bff0586 0x258e5e789628fbb 0x304e00780190be5)) (q (w 0x1b541988bff12c5 0x34ae2c2892a92c7 0x1e563ca8b69129d 0x15c49cc939085d) (w 0x1e0443183cd0762 0x34c26284e30a0e 0x1e449c4e9d90be 0x3a74085817b0fb2))) (q (q (w 0xec41e6878110c6 0x244c06984e30a0e 0x13742e385950a46 0x16c417885f09fe) (w 0x36c2724523898a 0x148c434898f0fee 0x21cc37884c51d16 0x2532049c5a90126)) (q (w 0x131474745238d62 0x1e06185870c8b53 0x24e63a5803f0a0d 0x13140be80d30216) (w 0x263e35382b0929b 0x1d344a684590881 0x1314271802516c6 0x24e453f494d9226)))) (q (q (q (w 0x422084c501a6 0x26f471e8d929273 0x2dfc2718e05080a 0x101626285071b0a) (w 0x141c0858e050ec5 0x183c09a81928ec7 0x2c8c6b886af069a 0x381c28340b98172)) (q (w 0x11041a78a471646 0x38343538876937b 0x1314240850696c7 0x1d0c3dc865c9c0f) (w 0x42c1b882d50082 0x361428380b9080a 0x26f42988b571c62 0x138c01280011c0e))) (q (q (w 0x24c5bf8913098a 0x10b205cc09316c6 0x10163228e8100f2 0x2344298c63912f9) (w 0x1b6420288a507a6 0x1d8c0bc87ed035e 0x404989390a56 0x232427180250762)) (q (w 0xf3448980d30b3e 0x16c42185070902 0xb2a202c4c50172 0x191430186cb02ae) (w 0xecc45281af0db2 0xec405c8843080a 0x131448980cd09c6 0x39fa202c09300b6))))) (q (q (w 0xde23b1c00f002a 0x1ee61588dbd044a 0x1dda49cc60f0395 0x216a4bec2fd060e) (w 0x24c20280b90ff6 0x101618887f28173 0x1c224dec0e110a5 0x16544a64b63931e)) (q (w 0x197c300494d8b36 0x138c1d88dbd8c86 0xa7c05c84c5035e 0x38f617d88e09c0f) (w 0x161436881571255 0x3a244a689bd13f2 0x13140498e0709ca 0x938172)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,122602056712224),(2,1176501089039917271056484411686916),(3,207993875794555023565875363844),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(20,7674638256168252850309),(41,68010194790009567702106260),(45,57180443811881),(64,118211795869897),(73,38085074496031039651766357),(75,70126220906302428560302276),(79,8523358268),(80,4026966045),(81,62871263855893024783581320),(97,77078356160925530878091426),(100,8302034751047723122833),(101,139103322087612),(107,1823994134915096582),(113,782403796863485137507091390469),(116,1062977069301235887),(117,3837359658831538552840),(120,5839044670),(128,436884902144081949),(129,116558702747783),(135,9335065929974206136480),(136,16980082875),(140,35738289143837),(141,1071986467646464175),(142,9335065929974743187604),(143,1148545462288638128),(152,418870503634346005),(153,68723033915421),(154,1842030525603495980),(155,1013427027636887700),(156,532540),(158,4990042282019735149658621567631494),(159,9408911464059450671280),(170,1130525566757953671),(171,1548353),(180,85771571437601),(198,21103644531929143125007023640412209156),(199,15089819494550180372486),(200,16980566204),(201,27381252195),(210,1315075283132653572),(211,1315079681447600132),(214,53330676531260),(219,810742502202318980),(225,468430988847120391),(229,10847144907794660253702),(234,9408879931166014644392),(235,126455515504774),(237,2398355985748044693545),(240,120960709206217),(249,1112492474403037348),(251,11073454133),(263,1806001728584532012),(267,57181517570055),(269,1135012671898681519),(270,76473634699426770881085492),(271,572013783833624617),(272,102266259734690),(282,76473561092628549555568802),(287,5704589317),(294,3355828239),(296,7969952819276588228756),(316,12684615745),(319,869296994543485073),(331,3837386689776091471913),(334,68723436593188),(335,92365956767829),(341,9076798003793396162710),(353,846777897163456660),(358,69827377741886),(371,8560302678878136615108),(374,237588),(378,9002984002601856114836),(379,1148553159809392795),(398,307041168638452088749129302044),(399,307041168527758110209454997532),(401,869298643609600157),(413,139102986346669),(415,1139514621251829917),(416,76472675594872015193186460),(417,50583239688245),(420,1783483730917580844),(430,8523595835),(435,1148524020670759074),(449,121510061416542),(463,80273342496835),(467,123709353959560),(468,887298196832829572),(469,896305396087570564),(470,950348591616016516),(471,124804368744580),(475,8523409190730717511876),(476,1459208065542299652),(477,1459212463857246212),(485,954875284611965060),(495,12027664488512367419398),(496,98530332314965985013850118),(497,12027736550504854511622),(507,963883583378350214),(508,1035941177416278150),(509,1035945575462789254),(510,1035945575865442438),(514,6198808639032118452264),(526,990910679573217476),(529,2150187984958800258232302042628102),(538,105561505751093),(541,5111771402567281864138860839272596),(542,9003002018649833898131),(544,15053020595190753755202),(546,923326993851793540),(548,6509895697),(549,932334193106534532),(551,9335043411426850447508),(552,986377388634980484),(553,69827377872993),(554,119860593524899),(564,1139529467276435661),(570,1099008067021463748),(594,262472305868950137102397882384),(621,1564851),(629,7859263343236157448361),(630,696349),(634,990910679573102740),(638,507957),(645,1139544861982818515),(648,999917878962077846),(651,1013428127551529110),(657,1112492474403037332),(663,139102181204144),(664,1099005315826131108),(672,544759511306770669516230901905),(673,1062977069368484009),(693,2515281263158786803703400460992540),(724,15089828512195668254741),(748,9408852908469007302810),(761,756685010740740136),(768,129757942939812),(771,1823994134176776196),(781,1062977070576607396),(784,1071984270166769830),(786,9408879921819226218658),(804,69825498636358),(809,1480779323962796200058799742124041),(810,4161249339),(811,810742502202318997),(812,4362584112),(814,200118431744044),(827,1648378493358686254),(828,1648386740299874350),(838,1144045712428351662),(858,1022438075987951764),(860,1099005867595243689),(870,436899746758762513),(886,69825297096763),(887,15053110685878018850874),(894,9335178530960543547549),(896,14966317181),(909,139104060407996),(911,6510272582),(913,8560239617486827618436),(923,140203706269886),(924,4685941425713019625513),(926,22972247214609227875139588),(927,1751936540138848260),(928,1769950938648330244),(929,1787965337157812228),(930,127556503052325),(931,1751958533056086060),(932,1769972931565568044),(933,1842008532686258180),(934,53332488618049),(935,178283314408939000453610389508),(937,972894630990479507),(938,562985691710398496),(939,990890882524741684),(940,139103792021700),(941,572010485097168925),(942,712771),(944,1787953244006555652),(945,1135026966690889852),(946,2662693),(947,1148544912062988454),(949,3252519),(951,2150173130585465956269840052797468),(952,14499618272979467206722),(953,1783483730447679532),(954,68726725025851),(955,1819512527466643500),(956,9076901584935490994326),(959,4094124070),(960,563009333223759925),(961,9335065929974743187652),(964,1139534415213011140),(966,3252549),(967,3318085),(968,53332622811168),(969,3252551),(970,76471679362599595768299680),(971,14942340130748496445506),(972,3252585),(973,14610298737421724516418),(974,3318097),(975,80273342496875),(976,900800198816596040),(977,12416516149),(978,954843394345042004),(979,4503229787095005882048728666259588),(980,69827176546369),(982,864771401797632064),(983,1134987379439861884),(985,1143994578694602878),(988,1338799984786681399450123550998534),(993,963850593599782998),(995,1148557007965921437),(996,1035908187637710950),(997,1008886589873487968),(998,810728206269186100),(999,657604719426961424),(1001,1139511872942645421),(1005,1148557009039925461),(1006,77078355922229802220986516),(1013,468418346611146793),(1021,532533),(1028,68726725238869),(1034,69823350874141),(1035,9335178535360133562461),(1036,76472860084835697019748486),(1043,1134992872366907445),(1049,2150098844208105591415719610859524),(1056,2150158270771006118239077111218180),(1061,2150098844208105591415721020260358),(1068,4161232934),(1072,8117535783463230546077),(1079,468414496642506788),(1082,3837386689776091471910),(1083,532530),(1085,130857454805197),(1087,1148541615004549255),(1089,1040437),(1091,4026966036),(1093,314468808874110320605791567888),(1094,959367887847760019),(1095,8301994210404135673992),(1097,1148557009711014095),(1099,8486403092793753395252),(1105,68010268698602296885641361),(1112,572024229798355023),(1118,1035941177416278183),(1123,2150098843603384418182525842767876),(1127,68725584339012),(1131,69827377856572),(1133,1643872141999194156),(1135,4362567712),(1136,4362567709),(1137,463922444504809545),(1138,463924093772251215),(1139,8523849822),(1140,6308946005),(1141,563009333223923780),(1142,69825297276990),(1143,13825794191),(1144,5704745013),(1145,9408812373322977894598),(1146,57181517430822),(1147,56631157776457),(1148,5704687648),(1149,8523849825),(1150,98967322140813),(1151,1071984270166614182),(1152,9002857884217955917972),(1153,140203706269907),(1154,1062977069368352943),(1155,16980336853),(1156,68010268698602297154412704),(1157,1007678),(1158,8523595838),(1159,6308945971),(1160,495452590436851782),(1161,50583374045204),(1162,9408839395470833500310),(1163,69827377725500),(1164,8523538514),(1165,8523538517),(1166,7969952822025367494789),(1167,8523358261),(1168,126456656355462),(1169,130304208502836),(1170,130306355986516),(1171,1139546511787262172),(1172,53332488618001),(1173,1148557009576755388),(1174,6510329948),(1175,8117432152838212583488),(1176,8117324066447155691560),(1177,13540387581146570522690),(1178,1148545462221480112),(1179,1148557007965921461),(1180,88859700516782703827542022),(1181,1139544861714432196),(1182,74357498236005668642955430),(1183,8523368657784919367830),(1184,69826371108951),(1185,73752777004220180550230217),(1186,1148557009576886460),(1187,9076798003793396162695),(1188,69827176415297),(1189,7969930301278451712136),(1191,869296994543542434),(1192,1013416031178530973),(1193,3557064724),(1194,16980345020),(1195,139104060145843),(1196,139104663273524),(1197,262470492037476332793191841836),(1198,1148557008100204740),(1199,9002857885867424587923),(1200,9002970478057333629075),(1201,9408978994412817653929),(1202,7933005284632488460420),(1203,1148547662922252463),(1204,1139548159443738805),(1205,9003024538847128756372),(1206,4899479593),(1207,1148547662922703024),(1208,76473782453559626918526997),(1209,2150190453584585897409895756611588),(1210,9335025395928627650708),(1211,76473560916982665657426068),(1212,139102986543292),(1213,139101979771037),(1214,14905446628856040955950),(1215,47834460618772),(1216,69825498669118),(1217,139104194724048),(1218,1139534415481462938),(1219,9335065933273479381197),(1220,139104194724016),(1221,382843355748802580),(1222,1148541614467653792),(1223,67623992074276),(1224,1144045712428294318),(1225,139104060407987),(1226,9224371956933029240979),(1227,1040471),(1228,7416460413525734768776),(1229,972894631594893460),(1230,8560262138234816569353),(1231,1099005867595538637),(1232,1071984268421759057),(1233,69823350849574),(1234,1044959372659728548),(1235,74357940935341590908985522),(1236,8560262140434176311432),(1237,45633759518740),(1238,53332622934081),(1239,274854729019115366590001463342),(1240,69825498636353),(1241,468430990793490473),(1242,69823350833184),(1243,9335065929974877429893),(1244,1148557009711120606),(1245,262468981064678267941168398340),(1246,1008905279020638229),(1247,73753182904654535104045138),(1248,95668719894569),(1249,1139514621721690274),(1250,9002970490152766119957),(1251,69827377741889),(1252,4026966052),(1253,572010484829143110),(1254,103908211408928),(1255,8523620432),(1256,9335151507164628623556),(1257,4161183782),(1258,69826371108929),(1259,1139538264241578148),(1260,95668787273862),(1261,109413085282471),(1262,53330676531248),(1263,53332622876701),(1264,262470492037476336092465086468),(1265,122604070346817),(1266,69827377856604),(1267,76473634987712128990462130),(1268,414377900465627165),(1269,8523259942),(1270,1099005867594391589),(1271,8781695134059420057773),(1272,130857454665901),(1273,101716705206406),(1274,1148555905367113890),(1275,1071984268556165296),(1276,98966516178965),(1277,114905475416096),(1278,130300517498972),(1279,73753035303646265017843804),(1280,414377898519330836),(1281,74357940935341591244529842),(1282,563000536660975669),(1283,314473646127153998484904353836),(1284,563017029805252677),(1285,32947139699609123953328172),(1286,81919790981188),(1287,1040433780048076967),(1288,5704687652),(1289,77078097897519442973646995),(1290,495453140528119846),(1291,9408965512754617892927),(1292,563009333223923732),(1293,468414498119122985),(1294,869298644079460514),(1295,851279847053607069),(1296,68725651431484),(1297,563000536661000252),(1298,53332018757661),(1299,1139544861714432164),(1300,140203236450505),(1301,46732801359908),(1302,71333560125763489279221905),(1303,88255421988844984502124548),(1304,9335178535359059820717),(1305,6510329936),(1306,92368641007625),(1307,1044959372659425413),(1308,105563586043937),(1309,69825297104934),(1310,1040422),(1311,436895898602283028),(1312,53332622934045),(1313,963849490866184201),(1314,1220640),(1315,532518),(1316,1148557009711120574),(1317,434214),(1318,69823350931488),(1319,139652338819167),(1320,679974),(1321,5839044646),(1322,1139540462862368932),(1323,4362469408),(1324,29139205685253),(1325,62870636653085369849487502),(1326,53332153073696),(1327,68725651243059),(1328,563000534983155732),(1329,990910679572783237),(1330,1148547662855143593),(1331,1013430876733325513),(1332,604181237950603217833564741682),(1333,9371909852130196578344),(1334,4362510374),(1335,382841706011574301),(1336,81919790981202),(1337,9076811516241478590614),(1338,140204712665261),(1339,9298023808193998979227),(1340,7084252354570109820981),(1341,959367887847833733),(1342,1099005867595505828),(1343,532488),(1344,9002984003701568995476),(1345,68723839205405),(1346,69827176357953),(1347,130857454641328),(1348,468414496642506790),(1349,69825901289545),(1350,495453140528324678),(1351,58337681387915715420618897),(1352,68725315903517),(1353,77076142290422957662797969),(1354,9408979023552426016954),(1355,562996688168656916),(1356,74357239914028594649227462),(1357,9076811514592278274246),(1358,68010194790013415992754316),(1359,109960826789897),(1360,869298644079460476),(1361,68009198625294443101831325),(1362,314470321470415540720478142508),(1363,68723839246372),(1364,8523849815),(1365,9408708773487171616928),(1366,8302025743848334500000),(1367,9335065929974206242976),(1368,1013427577928990736),(1369,1013428677844263072),(1370,9076870067985173766183),(1371,1144052858179518559),(1372,9076843046387409543207),(1373,1139531665157562388),(1374,130856984846512),(1375,846777897163235461),(1376,9076843046387409870919),(1377,126457259827241),(1378,954873082634895413),(1379,16980590780),(1380,130857387614409),(1381,846777897163456533),(1382,9076843046387410083975),(1383,1022420481855627428),(1384,1022418282630906004),(1385,6308945958),(1386,9408911461862038323366),(1387,8707800057628622971040),(1388,127008023036070),(1389,869295893890195517),(1390,468396903785209861),(1391,9408852906269715611798),(1392,9408947493955041632418),(1393,1139534415213011092),(1394,1139516821281816738),(1395,562996688168853533),(1396,1108016365787996358),(1397,69827377872958),(1398,69827377684545),(1399,9408947485158747242658),(1400,9298059818841827450941),(1401,140204243140731),(1402,869295895300382880),(1403,1130537662727880868),(1404,14647138180724012105732),(1405,7859141737249454235781),(1406,810733703222796349),(1407,1013431976714764495),(1408,1148541614803321039),(1409,8389140509),(1410,4362510365),(1411,9408879913571211092130),(1412,14965989461),(1413,7047444454062500708488),(1414,56629010014249),(1415,53332018438152),(1416,1148557009710989502),(1417,477429394961874964),(1418,9261373529272213880982),(1419,53332488708128),(1420,1040478),(1421,32040334546338520517099524),(1422,9002857884217016221758),(1423,9002857884217015517205),(1424,490942942623146004),(1425,507923),(1426,604170356437490935423776211012),(1427,887303695062114436),(1428,572010485097603104),(1429,1148557008100319422),(1430,53332421550112),(1431,5704515603),(1432,679998),(1433,1139544860908814523),(1434,4362313748),(1435,8523726945),(1436,981901280825409620),(1437,140201759989950),(1438,1139528917520589001),(1439,139103321890973),(1440,981897982156210240),(1441,8523227183),(1442,3355779079),(1443,1144034165945630846),(1444,121501739794452),(1445,2751725575),(1446,4899282976),(1447,563003285440167968),(1448,16912310332),(1449,262462633392378466706752110620),(1450,8389484636),(1451,68726725271643),(1452,69823350931504),(1453,69823657410009289765077124),(1454,68725651243067),(1455,9408965508355497582782),(1456,69827176046639),(1457,563000534983155748),(1458,69825296998447),(1459,7084396500551491420308),(1460,106115422920873),(1461,32038895664264827462058000),(1462,262470492148165809933201719312),(1463,68725987065941),(1464,1040453574143418569),(1465,9076798001594171465878),(1466,7379562373944026071057),(1467,1139542110049312935),(1468,572010485164728400),(1469,401455),(1470,68725651152941),(1471,68725651284027),(1472,1148556459484610662),(1473,1787975785739788320),(1474,3837386691975785865248),(1475,869298644079050780),(1476,1148545463832150192),(1477,20605184100368234123130393486312914948),(1478,76473561092642294189170836),(1479,9335043399330074755220),(1480,8523702366),(1481,69825297104955),(1482,69825297129531),(1483,8117134914162153488436),(1484,140203236507838),(1485,68726724976693),(1486,1148544913740849353),(1487,9003002018100078477460),(1488,468418346611163177),(1489,572024229395554336),(1490,572025876515348512),(1491,76473265994280557752893597),(1492,3837359659931050491912),(1493,108312969494662),(1494,68723839295520),(1495,468427692459982865),(1496,468400752277233669),(1497,13429792702690358820908),(1498,27490542460937),(1499,76170185763930494244798588),(1500,972894630990749843),(1501,15053034108739421585474),(1502,9408947493956987895931),(1503,1783486482179801134),(1504,572024229395554366),(1505,1144020420103487504),(1506,1148557007496159389),(1507,69826370846779),(1508,17114833084),(1509,5839167558),(1510,1148557009576493229),(1511,9408978994413287415970),(1512,65894390187793823386845316),(1513,68725181653069),(1514,32947139699609123953328189),(1515,1837529677708247086),(1516,14905446628855839596585),(1517,76472417268391341102235805),(1518,571992890025566240),(1519,981902380337037398),(1520,9076798001594171441302),(1521,9408947493957323702462),(1522,50583642480708),(1523,9408947485158948569250),(1524,468430988847120392),(1525,1148544912331448496),(1526,77078356160925530475372706),(1527,62871706577752443885592712),(1528,981897982156251301),(1529,122408425186410819356295234),(1530,119688342092277903713206338),(1531,5704515613),(1532,563003286044188704),(1533,563003284902903825),(1534,106115355779234),(1535,1098981675520925859),(1536,9261364504478491115668),(1537,67076786634805),(1538,959366236432547868),(1539,869298094524858513),(1540,9002880403865561489436),(1541,7859209291242790887558),(1542,968391031363379333),(1543,74357498236005667501834374),(1544,73752444949314404689027219),(1545,8043708269822064246824),(1546,65289669010057028514799751),(1547,591805464962424588981524570308),(1548,69827377872990),(1549,66498484090639526938181777),(1550,1148555360443285679),(1551,140204712829133),(1552,604181540181999570305777287332),(1553,3837359659931050475552),(1554,68725181661213),(1555,1062977069435707568),(1556,4021732521227411881988),(1557,269898736994379865885369737277),(1558,574473697957081921931403395206),(1559,56629211316271),(1560,2150190453584585924434242635448324),(1561,468430992672694351),(1562,896273505820680260),(1563,35738154803217),(1564,53331683303456),(1565,1148538315999994054),(1566,42374132388109497791028127430919815206),(1567,563017030878896181),(1568,1076486768202145926),(1569,119859250946199),(1570,53332622778385),(1571,436900846606229533),(1572,8302034751047723458720),(1573,1035950524204638342),(1574,76473782561664169179316385),(1575,1148544911525945506),(1576,127556503502957),(1577,127557309145264),(1578,972894631594852500),(1579,1139544860438995101),(1580,9297915687712309362728),(1581,990909030104375444),(1582,126457260343401),(1583,972891882211803272),(1584,9076870068535266394183),(1585,882806694182461588),(1586,9334921799940239065116),(1587,135805256892580),(1588,9003002020299101733012),(1589,53332488675408),(1590,1099005867595309229),(1591,6912622633),(1592,5132053810961823121390707389276308),(1593,1099008067021627556),(1594,9076770979996407218326),(1595,1013430876733251732),(1596,7859128219301800099880),(1597,130857722839121),(1598,9408911461862038323398),(1599,2990417),(1600,2150168177918503742550628840783876),(1601,58337607609948269104570513),(1602,10810269458237556883522),(1603,3837386685927331012616),(1604,589329584920792348176835461254),(1605,1139540463198052540),(1606,1062977070509400240),(1607,563003285842878496),(1608,563000535318634528),(1609,1013431976446206112),(1610,1013431976379097248),(1611,140204712566941),(1612,16980590653),(1613,139101979844796),(1614,1148545463832068262),(1615,314468809833471633322033012780),(1616,139272),(1617,335889),(1618,9224480056519031406770),(1619,74357129233564152391417990),(1620,9003002018649834406021),(1621,53332488618013),(1622,68725986992195),(1623,3557031965),(1624,6509994013),(1625,6510092308),(1626,887308094182588581),(1627,140202632265903),(1628,1139514621720789020),(1629,53332488675357),(1630,990910679573217428),(1631,129757942775889),(1632,563003285440069692),(1633,74357719601440902302261449),(1634,1013431976714756297),(1635,139104999932092),(1636,549711876332749477534313398420),(1637,1013429776953188487),(1638,6308945982),(1639,9408884439714182586569),(1640,1139548161054449757),(1641,76473782561661418252648610),(1642,434205),(1643,1013431976714305681),(1644,8302034753246813757597),(1645,140204511650014),(1646,563017029805056045),(1647,8781695141208057897161),(1648,16980590812),(1649,17114833116),(1650,1148548761964372158),(1651,140202833731774),(1652,53332622835729),(1653,8302007727800557535380),(1654,9003029034199143522468),(1655,1564722),(1656,563000534513369133),(1657,53332488675360),(1658,328801260268757000),(1659,47834259144711),(1660,8523538497),(1661,9076798002144061571207),(1662,6510272597),(1663,1139540462862344349),(1664,139102516682909),(1665,990910679707459732),(1666,9335178535359059861661),(1667,7181320242),(1668,1148557009778081980),(1669,869298094323605652),(1670,46732801286149),(1671,103912372183072),(1672,6510092336),(1673,68725181521973),(1674,8560050449808729710601),(1675,604184865207686419244234604676),(1676,4899209233),(1677,468430989316923400),(1678,1071984268623028369),(1679,572025878663061569),(1680,14965989458),(1681,22542136016913),(1682,1148557009576632508),(1683,1148557008301646014),(1684,8560262141533687939208),(1685,9408979022453115682973),(1686,1139538264241643693),(1687,118211795820692),(1688,1148557009174192318),(1689,46733808074805),(1690,140204712976574),(1691,4021858626415561875526),(1692,9408911438763300356128),(1693,140200484135007),(1694,1067469673342738564),(1695,572025879535558743),(1696,563003285574426644),(1697,1148555359436914878),(1698,589329584920792349826102902918),(1699,15944260919304),(1700,6510313559),(1701,74357498236005667703169159),(1702,16912310364),(1703,1013430876934627488),(1704,1013430876733251744),(1705,954875284611965093),(1706,1139538264174731440),(1707,139101979811997),(1708,1148553159809417339),(1709,130857454665837),(1710,995412079304810661),(1711,5839044627),(1712,56630687899667),(1713,8302034753247216566432),(1714,468430989384081446),(1715,4058752127208774099017),(1716,1013431976714739913),(1717,1013427027637182621),(1718,56630687973449),(1719,170158797455621243920695779439963656994820),(1720,311315),(1721,563017029335531597),(1722,139104194527408),(1723,9297861653862831333392),(1724,981897982155816976),(1725,207993875794555023565875388422),(1726,9408852905719624155286),(1727,1013431975707672733),(1728,10884056418588134064165),(1729,9408852908468201922720),(1730,563017029805154349),(1731,999917878961578119),(1732,8523409192380991725769),(1733,69826371084375),(1734,8523726935),(1735,6107619410),(1736,8523726910),(1737,252563344724350999821138575364),(1738,252559716987521837668862312452),(1739,12876304794493026664514),(1740,262463237744553761983627837444),(1741,1652857348336697348),(1742,274853519207743932435632537604),(1743,144294679032498808326202026140991415001134),(1744,69825498456124),(1745,72240992499850645983035528),(1746,19948899517284195091136516),(1747,1008926177124515936),(1748,1139541563179376841),(1749,262470492037476332790507159556),(1750,7121298999746992775313),(1751,60480119693350),(1752,60480119693353),(1753,1564725),(1754,130857722839209),(1755,116558701961237),(1756,954848886936477746),(1757,972891882211819716),(1758,139101375635620),(1759,2576175536713549185944262510354485),(1760,8560329705974398263431),(1761,119687567288493311217205314),(1762,1648378493358686257),(1763,562996686692458525),(1764,17614096571487847391846150224063021060),(1765,563003286044188737),(1766,66498890031625530464845957),(1767,8117526774614708363397),(1768,69826438225958),(1769,163857),(1770,954875284611965077),(1771,563003285440184340),(1772,8302025743848535761041),(1773,9999654948),(1774,17114652838),(1775,9076870068535266394247),(1776,12818636841),(1777,105010273099817),(1778,6912720937),(1779,5704687624),(1780,69825498677328),(1781,1148555359906750654),(1782,73753182904654541010337960),(1783,1071984270166507591),(1784,1368191),(1785,9002826357370357186621),(1786,17614360195764928003663795611616059396),(1787,8523358256),(1788,7342691439533838475398),(1789,8302034749398522790045),(1790,2150190453584585937947240675246101),(1791,563003284097843253),(1792,68725987065885),(1793,436895898468458528),(1794,5838544903),(1796,1328620168083259436),(1797,14905541226988472623148),(1798,563017029469773901),(1799,1139540463197888669),(1800,1013431976445870173),(1801,1368126),(1802,1071986468787191953),(1803,554003234286264358),(1804,6510272577),(1805,2398355985748044619813),(1806,32038674249289998237212676),(1807,563017030140862524),(1808,414377899861377029),(1809,124259109773476),(1810,121502545084448),(1811,1139540463667921060),(1812,119989023840511190087385094),(1813,11073396756),(1814,6510272594),(1815,2751627271),(1816,68725584339004),(1817,9372085499664435773468),(1818,532500),(1819,562996688169050163),(1820,572025878461669447),(1821,572025877991931983),(1822,12684107805),(1823,8302030241949530955840),(1824,436901396496424980),(1825,3837314625581896466439),(1826,626471413061253009550160543838),(1827,17114652870),(1828,68726724984891),(1829,9261310487124506099878),(1830,61029808136254),(1831,119688268305299409180672066),(1832,4765261831),(1833,140204712886460),(1834,1139531664151527452),(1835,139101711401124),(1836,9335070436322008604836),(1837,68726725247027),(1838,1148538864144449600),(1839,1139532208941039644),(1840,238715522013962260),(1841,140204511649982),(1842,47834259333127),(1843,1130537662728175812),(1844,1112523264218693828),(1845,134156258173124),(1846,810739200848347188),(1847,1148556451766411303),(1848,9335119953376042066052),(1849,17114652711),(1850,9334935305788366569524),(1851,10939777126),(1852,65894058146388948185825332),(1853,14905446628856175214636),(1854,262470492037476332793527386156),(1856,9298172442926567202940),(1857,9371959419221405409406),(1858,1035947774888738918),(1859,631421660474564911840047268002),(1862,47834259169287),(1864,9408708777335999340706),(1865,77076142272406910355652768),(1866,1148548210060943522),(1867,8043708269822869651508),(1868,981897982156111924),(1869,13154754729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2579618,get4 s2579618 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2579618 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x394a05cc6710e6d 0x38145c5494d867e 0x3a4a703c0df0216 0x38143a54e53830a) (w 0x41c0858b2f01be 0x1d0c06f8b129cff 0x54459182d50082 0x11043cd8bcb1cfe)) (q (w 0x4744c5af1cff 0x3a2e049852d0ac2 0x24c29685611d11 0x1b640d78df29d13) (w 0xa6458d827306ee 0x19c1a788771b26 0x42c43887ed1c0a 0x2f2c0ac81850306))) (q (q (w 0x33406f80d31ac6 0x12042b5845f09ce 0x3a2c464880b1796 0x164c26284ff09ba) (w 0x4049852d0a8e 0x1c6214fc4ed053e 0x117c273897102ae 0x167c29684c50ad6)) (q (w 0x24dc36a86f10dfe 0x55e2d780930a8e 0x16bc0ab85631cfd 0x167c049852d053e) (w 0x6bc29841578002 0x381c720429f8db2 0x120429685cb0aaa 0x151c3ab43779796)))) (q (q (q (w 0x55c04988491d12 0x25c61b3839a82af 0x39f258dc0590215 0x13f4443835f062a) (w 0x22046f9c4410b52 0x155c29681570ac2 0x882703c5af0126 0x7f4720c27d050e)) (q (w 0x16bc2b54e7d8c8e 0x1314273845f0a5a 0x167c4de8cd51102 0x381c0ab82ad0126) (w 0x14b42d78df2937b 0x55c04985610002 0x1da449c86ae9be7 0x3542d487410dde))) (q (q (w 0xd6422f84e701ce 0x15ac169850706be 0x16c6f985af09fa 0x26f42e380930a5a) (w 0x414d84c51d1a 0x2ec6d2456b82ae 0x139c01381290626 0x15ac07289530566)) (q (w 0x55c746829b0002 0x2ee049805b098a 0x36c0708e3310b9 0x225404983771626) (w 0x23a405d8e8b11ba 0x2ee2bc8b408127 0x1a84094c25b1385 0x19942598da90e2e))))) (q (q (q (q (w 0x5400d41578daa 0x14ca189c00f0032 0x191c34f43778dce 0x54609456b8972) (w 0x1bbe12581ca8b53 0x15aa49cc0bd0f99 0x26f61488647182e 0x2da4322894f0405)) (q (w 0x2ffc3ca4c13835e 0x248c6da47958daa 0x36a61da8dc89b4b 0x36d606980df0e95) (w 0x10624f0c3a113c1 0x265c0494dc988b6 0x37ce11682b08127 0x381e3948dc506f1))) (q (q (w 0x399a719c4ab0bd5 0x3384321865f0da2 0x3a263b5879a9cff 0x2332745c45b0821) (w 0x193c3268d67053e 0xec402d8093107e 0x1cf6012873c9acf 0x38d2592c6d91649)) (q (w 0xa8c44484390e7a 0x1abc14c8b251ace 0x16c41f864f0ca2 0x1cf60498857098a) (w 0x131439e8e510a0d 0x201c72988c48e7b 0x192c38285650aae 0x1f72412c651104a)))) (q (q (q (w 0x2e5c46a854714e2 0x131439e886d104a 0x236442b805b107e 0x240239ec0931236) (w 0xbec71a80cd0db2 0xb5c436864b0e0e 0xa6402d883f10ae 0x1314328873d0d5e)) (q (w 0x201a412c0930c9e 0x33406d82cb067a 0x209446a8e350daa 0x1abc14c82d710da) (w 0x6bc32784c50ca2 0x16c41f88570e7a 0x1314601405b8126 0x16c049864f0ca2))) (q (q (w 0x24e06d880c80b7 0x2d4a39ec0db1005 0x204a412c253045e 0x6ac4eb48899812) (w 0x275e33f861e9203 0x29c61488e870e6d 0x1a72592c4bf0bdd 0x1c4c13e8b978d0a)) (q (w 0x16744744c039386 0x197c32185fe9813 0x394633682209acf 0x1052729c6710c3d) (w 0x34f2630c67118c2 0xde30185ff006e 0xb0c15281a90441 0x160c00c4d3d858e)))))) (q (q (q (q (q (w 0x2aa442e4e878ae6 0x3a7612787289d1f 0x365274fc03d0e9d 0x9946694ea1807a) (w 0x6c41e54cd39372 0x3a962558c029d47 0x2af261ac4991869 0x1802753c68304fa)) (q (w 0xda754c661077e 0x7ca685cd0b159e 0x9744eb41f3835e 0x3a1c74b4eab8736) (w 0x19c3eb4e878ae6 0x39043418da49d2f 0x1bfc408832b067e 0x15c42c08e989d5b))) (q (q (w 0x3ac602e81089d5f 0x262a759c6710c41 0x167c4d64eb5804e 0x3ade0dc82d2935b) (w 0x3ae62b0854f12b5 0xd2246dc8db0cb9 0x198c34e43498ec2 0x3aee25a85ee8ec3)) (q (w 0x10b2489c0e11225 0x23e275ec057079a 0x198c3504ebf82c6 0xf741ec8daa9d83) (w 0x3ace1e68eb29d87 0x39ea762c4990821 0x1b0c6b34e7b868e 0x3a2763c6d119c2)))) (q (q (q (w 0xcae195833f1c82 0x1bcc25584b517e1 0x338476383411cfe 0x3b2614d8a6e8683) (w 0x2032765c22b0639 0xec44bf4ecd81ca 0x2ee2c680ba9d9f 0x72a768c1951acd)) (q (w 0x68c0c64d819b02 0x8d612c8234831b 0x3b4e24784890bd5 0x1cd476aca7506cd) (w 0x3b6619b892a9daf 0x1bc439984931621 0x3b6e0bd8d229623 0xada76ec5710b51))) (q (q (w 0xe846d44edf85f6 0x212e730884a8743 0x28f26d4c67d0c41 0x199c1b34e618382) (w 0x3b8e11b81b69dc3 0x3b9669a8ee11289 0x326a773c67d0d2d 0xe465a83cb066a)) (q (w 0x197c31a85fd0bfe 0x188265ac5f50da2 0x39c43014ee984ae 0x1a62738c6d10bfa) (w 0x313c33d8d351dc2 0xf140da86029dc3 0x3bb664d83ca9dd7 0x12a43504eef836a))))) (q (q (q (q (w 0x1bcc5fe83bf17e2 0x2622778c5ff0bfa 0x18a43f88ae50cfe 0x4445fe4989866e) (w 0x289e3688a269de7 0x3bd631481950336 0x2b1c08886c31de1 0x34c2778c65f0da2)) (q (w 0x34c676a8ae50d12 0x3b867708ef1114d 0x259a344c6890c3d 0x2b1c1928ae517fa) (w 0x1bc441186290cbe 0x18a4770496791a6 0x17f41988eee9dc3 0x17d432f8cb50bfe))) (q (q (w 0x32d63148c5d0da2 0x197c0d88eed0bf9 0x3bb636885f51ace 0x3bbe27f8a4f11d1) (w 0x3bde357829b10ad 0x3be641a880f1de1 0x2b1c2a386c3137d 0x26fe368865f12aa)) (q (w 0xbb277dc1d90f45 0x19047784efd93f2 0x14be25c852e9de3 0x259a77fcef11139) (w 0x3bd4316891b1dc2 0x2ff44c4496780b6 0x262619b8325100a 0x262419b83311df9)))) (q (q (q (w 0x18b477a896700b6 0x5641cc496780b6 0x3c00a87a09313 0x3bc44534ee18032) (w 0x3bda780cbc91dfb 0x2ffa77bc6510c9e 0x246c7804f0385ae 0x67476785309e03)) (q (w 0x21744698a110da2 0x151c68487348a63 0x1bc427e8913068a 0x215476a8d429227) (w 0x164c29886f11226 0x20ac48988108a63 0x246c47485931e02 0x34263148ef89227))) (q (q (w 0x342416b89631df9 0x3c0c407496380b6 0x246c48986d512c6 0x3a9c429491392ce) (w 0x213442e87f5147e 0x2b9426288f1105a 0xbec198833713f2 0x258e489891b12ce)) (q (w 0xcc44b188f11021 0x2aea489c91305f6 0x19fc57249638a8e 0xa4477689678d32) (w 0x1bfc40888551246 0x6bc6854a3f8c52 0x14c44744d0985ae 0x18ac51f80e11cee))))))) (q (q (q (q (q (q (w 0xffc48d805b196a 0x23c2298c4dd1226 0x28fc2988d0b85f6 0x244c1ff8cb50c56) (w 0x3422298c4dd00b6 0x32d429886d50662 0x244c1ff805b0c52 0x19f45a0453189ba)) (q (w 0x326c56386990de6 0x37b42fe82370462 0x1b4432f85f50bfe 0x18a40ec862d10d6) (w 0x28fe1f38da89227 0xcae409832b0175 0x151c19589e90fed 0x131472e865f158e))) (q (q (w 0x20bc42386290dfe 0x246c43986f11226 0x1a22195c53100b6 0x1a2636e8221141e) (w 0x1a5a4e8c3bf13a1 0x8845a0867f0952 0x204c56381110de6 0x106c77449e98cbe)) (q (w 0x270c33f86970d32 0x34b42fe83bf13d2 0x18b4431886b0bea 0x1b5431488130c62) (w 0x109473e49e98cbe 0x218c34c86a116ee 0x270c194862b04fa 0x1b0c2fa8ac710d6)))) (q (q (q (w 0x20bc0d78dbd0bfe 0x18a4409865f13d2 0xcac36a853100b6 0x10962a384e28657) (w 0x14c633d867d168d 0x1adc35981170a89 0x2dde33e8cc2822f 0x1a5a64dc2570d31)) (q (w 0x98464d4cb58d0a 0x330e0b788029937 0x34266f682310bfd 0x36a637985790e39) (w 0x3b7273ec1b91d65 0x1bcc2d44eb3955e 0x31ce31a8c729d9f 0x1c52728c6f51ca1))) (q (q (w 0x37b276ec66b0b1a 0xac2774c7150d86 0x394438d4eed831a 0x3be619f8e518e32) (w 0x67c1584f018b0a 0x48629f81209e07 0x2c9a29fc6d11a55 0x147c6c44b278066)) (q (w 0x26de28d89b69a57 0x28fa6c4c6411d51 0x1b6462b4a3f8c76 0x1f7616b87dc98af) (w 0x3b426b3c6d11acd 0x1b647754ea98336 0x2dde31d8b769da3 0x26ea76ec6d11db9))))) (q (q (q (q (w 0x132c6c749bb874a 0x346e3168d1a9b1f 0x364a73ac6ff1ce9 0xb5c6094d938746) (w 0x3a4e16b8e929827 0x34f23cac2d70f29 0x1b4477c4d3d97fe 0x3c063688f009dd7)) (q (w 0x108a10ec21d10b5 0xb5c53844238746 0x3b0e1d18ec294e3 0x25326b2c1c71ac9) (w 0x27a4489494d8b0a 0x27a65c88a069227 0x257a503c9bb1add 0x31c26b7c6d5067a))) (q (q (w 0x3d416186d50b16 0x1b447544c71867a 0x1e5619887949d53 0x3ab26e3c3171b8d) (w 0x1ac0844ead867a 0x12a4342869e9e0b 0x3c261f4842c9e0f 0x432785c1af1acd)) (q (w 0x3c3e0bc8f0d80ce 0x1c72788c4ad0fbd 0x399e2a383b11cce 0x108a789c6411275) (w 0x4a434b4f158076 0x1940bc810a8253 0x9c4376831e9e2f 0x5f44ee837b04da)))) (q (q (q (w 0x42c02b842c8ddb 0x3c6e06d87f09e33 0x34d478ec25d1bb9 0x96429a87369e3f) (w 0x19040ab86990b1e 0x1a0c64b8ce10cbe 0x55e3788ac71386 0x1fca2c7c2830165)) (q (w 0x3b3442e4f2181b6 0x21fc00c8e789d9b 0x3c8e2de8e798b6e 0x1392792c0db1009) (w 0x18a4262897f1cce 0x18b44614e6780b6 0x18b44694f279076 0x39f43964f29908a))) (q (q (w 0x28ee2ce89cb1476 0x2d1c6d48ecd12fd 0x18c44538b7713a2 0x8dc2fe83b1108a) (w 0x17d402d86291bda 0x3b36368865f18e6 0x272c722848313d1 0x1b8c19584c50b3a)) (q (w 0x27446d349e98e3a 0x27462fa86d116ee 0x197c36884250e39 0x106c23283ca9c8b) (w 0x74c4f9869b0837 0x88433f89d70c3a 0xaec72286bb0dea 0xec401c82d91a5a)))))) (q (q (q (q (q (w 0x13742fa8c730bfa 0xcac1b78629098a 0x197c368805b1dea 0x270c34186968577) (w 0x1bc40ab8ac70972 0x4a44df41578cbe 0x302479384b90a5e 0x317416c81571e52)) (q (w 0x131426e865f0576 0x3bd4195836f0c52 0x6e4523412980b6 0xb661a88a3a8577) (w 0x18a4684896f1d99 0x17d432f86d100b6 0x8dc35d8e4492df 0x31cc2628ded12de))) (q (q (w 0x1b442fa85fd0762 0x25be02d86290cbe 0x33844f9c6bb13ad 0x138c4e185471936) (w 0x17d42fe83b1137e 0x227251dc65f0da2 0x28ec4b74ecd8c62 0x16c77a8629098a)) (q (w 0xec4690895c92df 0x3ca4671854709c6 0x16c262896f18ba 0x20ec4e88ecc92df) (w 0x39144f486bb0de6 0x31cc3048223046e 0x17f41d884e30a8e 0x18a432f86d10bea)))) (q (q (q (w 0x27a64b784c500b6 0x131402d862905b1 0x148c4e842d98656 0x4c4401833d1b52) (w 0x138c09482d906a2 0x17f41d8897f019a 0x17d44f48ded12de 0x18a4195865f0da2)) (q (w 0x20ea094c4c500b6 0x16c09482d91d9a 0x3024793412992de 0x4a64b7805b0252) (w 0x17d463982371bd9 0x14bc1358b588263 0x1b44314813118ba 0x14ba16cc2fb0cbe))) (q (q (w 0x270c62e84b9120a 0x25bc4df82d91476 0x18a4262865f0252 0x4a602d8ef50656) (w 0xb6672089ef0d11 0x138c2a38ce31ddd 0x7bc5324523898a 0x197c3688c731bba)) (q (w 0xec429188ca920b 0x1b4432f85f50bfa 0x4a4482805b0c52 0x16145d3496f9236) (w 0x3b9a4e8cea90cbe 0x16041e58bf10972 0x25bc4e883410ae2 0x17d463985fd0362))))) (q (q (q (q (w 0xdbc02d862909ba 0x197c36881290656 0x25be17d89c88683 0x27a66b3819d0561) (w 0x41a4f7c7fb0655 0x27ec3504a3b93f2 0x5dc5d3c37f04d6 0x3ab42a382fb0fea)) (q (w 0x21743ab8853128a 0x18a419586ff13de 0x4a432f86d100b6 0xadc0ce8dbc8eaf) (w 0x399c27382fb0762 0x197c3688129098a 0x1cb4305850293df 0x302446183570b62))) (q (q (w 0xd04195805b098a 0x1af4449460b8eae 0x160417d89e91d0a 0x338c4a2829b0ae2) (w 0x1cb632f86d111a6 0x9f47808ec91019 0x18ac75488a70a5e 0xd04305832b0e5a)) (q (w 0x338a396c05b0252 0x338c2c289f91692 0x1cb630584c50e5a 0xd4414d8e8d0f71) (w 0x27bc06a89bf05f6 0xcac262872d0002 0x4a40ec805b0c52 0x1fd40b98a3a8e5b)))) (q (q (q (w 0xa4c13e87d71e02 0x2154315884d0a5e 0x3aa41a0860b0e5a 0x5ce094832b00b6) (w 0xcf44bf85230e79 0x1b0c6de83b11c8a 0x5cc26281af1ace 0x2ccc110432b8252)) (q (w 0x2b521a0c6d51386 0x65c0cd882b0cf6 0x6400783ae8a47 0x2b1c752860b802a) (w 0x359c2b885810d86 0xcac0d78ea91d8e 0x1752094c12902e6 0x1bcc38a4173880e))) (q (q (w 0x197c09889548657 0x161c2d4472d8c6a 0x134c4ba47578aea 0x59452e49bf81da) (w 0x27be2c58cfe93d3 0x1a7a52ecd311255 0xd427a4ad58cfe 0x2fc61e48a371667)) (q (w 0x272a604c06b0219 0x5321d1c3a3074a 0x2692041c08301e6 0xe721d2c5f50c6e) (w 0x88211ac397046a 0x161c18949cb84b2 0x36f62c58da98aea 0x28da722c5471a91)))))))) (q (q (q (q (q (q (q (w 0x1ffa733c5f50362 0x1f5a746c57d0b0a 0x12fc56a4ea5897e 0x14ca56acef90526) (w 0x14ce2d384cb0dd6 0xd6c4368e051b01 0x247c084888706c2 0xa6c4a982d105a6)) (q (w 0x19c46f780f08dd7 0x18f46c0ce131b22 0x1824375884706a2 0x21b470446eb83b2) (w 0x17411583710396 0x41c44382e30496 0x254c16882d30212 0x241442e4def8536))) (q (q (w 0x76430486eb1bde 0x7fc31f88628dd7 0x221c0dc805706e2 0x13f41698109020e) (w 0x7fe14d8953033a 0x1bac0ff8e35108d 0x13346ca41ff85b6 0x1334683874886e3)) (q (w 0xb8c0e58d950ed2 0x92c00f8e050456 0x13f41698109110e 0x1bae000829b12a6) (w 0x2b4c3b4ce7d1281 0x3b43e649058c92 0x38260b881069bdf 0x29743fa857d10a6)))) (q (q (q (w 0x25644cb885d178a 0x7fc375884f1022 0x7fe304812903b2 0xa6c4a98bb50dd5) (w 0x21746988a92976b 0x1f5c71a8847132e 0x2ed4416881100ca 0xb74084810702b2)) (q (w 0xdc20ffc60903fe 0x3334569850506c2 0xd1469a43718002 0x16744824bb589fa) (w 0x34c66988ee4920b 0xb4c709c0410a11 0x25d426885c49cfb 0x15f42908d69147e))) (q (q (w 0x3ab60c18cd68b8b 0x115400a80190751 0x2efa763c3c9078e 0x14244a08af90906) (w 0x8d60c2823495f3 0x14125dfc1590215 0x116420a4ecd8986 0x3b9e0b288529dcb)) (q (w 0x2504282825311d9 0x6fc00348ed95f2 0x8d619b823495f3 0xdc65698e1306e1) (w 0x3462709c6f319c1 0xd2c5ec4eef82f2 0x8d2780c37f06f6 0x265400c423585ba))))) (q (q (q (q (w 0x19942db83129e57 0x1b743ed8cdb1126 0x224e40688030de2 0x21143f7863d15a9) (w 0x2b56415806b00ce 0x162c56a8a7f10e5 0x274411a4ad58da6 0x162c369882b15aa)) (q (w 0x265c0ff80d91126 0x364449858b19c6 0x21a211ac99703fe 0x232c5e289d18ff6) (w 0x3be40e985c495ab 0x1b4c41588a71032 0x2b5411a8ce30b16 0x33427f88930b16))) (q (q (w 0x8d64cb81ff01b2 0x336c1a285931999 0x8d445a86f11a6a 0x316a11ac9970252) (w 0x20662c585c5819a 0x2e2a449c29b1d6d 0x1e4401f8ad588f6 0x363c6a4810b0baa)) (q (w 0x225452781650e3e 0x1bfc5da84ff11b2 0x8d40ff80dd132e 0x8d62688c5a83ff) (w 0x338275bc5871d31 0x1bc4094884f0afa 0x3be60ff899710ba 0x297438c89cd108d)))) (q (q (q (w 0x1bc409489591022 0xd1477c885302ca 0x265c0ff885d1a6a 0x3cb62478e4694bb) (w 0x336c52e85750b86 0x4a442784ff1df2 0x265c0ff885d0de2 0x29762ba8eb683ff)) (q (w 0x141275bc4cb0a09 0x1ab41584ef9899a 0x3cc63718ce09e5f 0x31ca5ebc13517ad) (w 0xe3c5cb4f338da2 0x266a1c7cae50e26 0x197c1e0864108ea 0x134427944758da6))) (q (q (w 0x2c4279ac6d30aea 0x7045694f379daa 0x36a434086989e73 0x3354671865f0c86) (w 0x20126d4c291178a 0x36a43f94f3b99aa 0x31ba6d4cbc519aa 0x36a479d8f3d8536)) (q (w 0x3b344ba4da9978a 0x335408387f7019a 0x25d66d4859f02ca 0x151c3898c7b0ba1) (w 0x1c4c09f85c28ba3 0x338c09fc7370aea 0x123c1fb45c38d06 0x148c313863b18f7)))))) (q (q (q (q (q (w 0x3b3600981970336 0x4c25dacbb512e9 0x1a7279dc65f0c6a 0x170a79fc7ef095e) (w 0x170e572836717fa 0x142479c83d31069 0x19ec7668cda9e83 0x1b7437887211a62)) (q (w 0x34c636984ff1b52 0x41c3fb84c31031 0x149c0b28caf0a0a 0x20662cf85c709fe) (w 0x170a6d4c58b19c5 0xcc419a83251022 0x1bc456384ff0b8e 0x20ac47b8efc8b87))) (q (q (w 0x19fc1104efd8662 0x3bcc08886991a5a 0x234c32f85f50c6a 0x2174198882b1dfa) (w 0x190447b88629dfb 0x197c3418b3b0d2e 0x3d0e60f85751682 0x39747a182590ba1)) (q (w 0x1fdc0af859f0dfe 0x211c4e1868318ae 0x3c7c43545d19026 0x211c40989c30ba2) (w 0x18122e8c6f1158e 0xb5c0f94c219842 0xcd41b380c283e7 0x13ea78fcbc91cbb)))) (q (q (q (w 0x3c00a83ad01f2 0x19ac76384550032 0x1b0c5634f438da6 0x1b4c2c58d049e8b) (w 0x39fc3798ec69a0b 0x1a0409f4e7f99c2 0x15d41c0838d1b4e 0x307c67189450fb6)) (q (w 0x212a09fc65f0da6 0x2b9412180d91c5e 0x232c4068c8b05f6 0x2254422882b11b2) (w 0x27bc27f813f10ba 0xe3c56b413f8cbe 0x369c1108ed51676 0x1f6c2ba83251042))) (q (q (w 0x307c53a8ce3128a 0x13ca1c0c65f0da6 0x220c429438d8d8a 0x1f6e64388c2871f) (w 0x1b4c27d80cd1575 0x38cc249869c9097 0x195c27d4a758956 0x2ff45cb46578c0a)) (q (w 0x336a192c32515ca 0xec450d4ad78b6e 0x234c45383d31096 0x3174671885d108a) (w 0x1b1453386d30e5a 0x1f6a396c57d19c2 0x1a6434e86350932 0x6cc41082210d0a))))) (q (q (q (q (w 0x161c6d3806b1842 0x18c436186c70de6 0x2b1c779811112aa 0x208436983311dfe) (w 0xb7c16447db8cbe 0x12ac34286970bf2 0x17e636284fb1d8e 0x17e459dc0cd0219)) (q (w 0x229c1a0816f00d6 0x395449789311056 0xcec36981290dfe 0x1bcc32f899319c6) (w 0x1b1453389550662 0x39422fcc57d19c2 0x161c6d3499395ca 0x321e73f8b978aea))) (q (q (w 0x240472080e90441 0x190c32f86c30dea 0x38be0b68d1881d3 0x3aa467080e91cfd) (w 0xcc40f940e98afa 0x39460e08a5283e7 0x39fe0e083d314a5 0x1a2c0e983f30c4d)) (q (w 0x2a341a280b887e7 0x129c2f240b981e2 0x3e277fc5211dab 0x142c3c14f47817a) (w 0x15f43698ec71e86 0x3d2622a83ac8a17 0x298c3628edd002a 0x3b1c2858783137e)))) (q (q (q (w 0x1ab46b6450b8afa 0xcec1a0478390ee 0x26fe2c985088677 0xd1469d40b98172) (w 0x13fc5278efc9e97 0x15762ae85d69dfb 0x9b41be4f4d893a 0xab42e185d09e9f)) (q (w 0xd561aa8f4e8ba3 0x20bc4228d310b85 0xc941e98ec49e9f 0x3b1c31488351ea3) (w 0x3ba441e83b10782 0xcd41988f3b0cae 0x255436186c50de6 0x203c32f86d319c2))) (q (q (w 0x3d4c2a38a409ea7 0x27bc3f98f4f0b3a 0x229a7a7c65f105e 0xec41e08ec71ea2) (w 0x3cec32b88d31e52 0x1b1437983350662 0x33844aa882b0d86 0x4a437f892f19c6)) (q (w 0x33ca497c65f0da6 0x2062679c92f0a8e 0x3cec4ba88199a62 0x25d632f86d3128a) (w 0x162c4ba815f1019 0x21720afccf3125e 0x57e0af88470b86 0xab42e88efd10e5))))))) (q (q (q (q (q (q (w 0xd6c776415f82be 0x170e14d8b451df2 0x255417d8b910746 0x167467086e30e56) (w 0x225c76245d182be 0x19041d8869d109a 0x2044774865717fa 0x1b4c19883351e76)) (q (w 0x1b1436189550cbe 0x1f6232bcce10dea 0x1a5c141864116ea 0x28e42ea84990d3a) (w 0x204c4238c570676 0x1c9c33885d10cae 0x167432f8ce10dc6 0x2e4c0c645d182be))) (q (q (w 0x3be42e182b1168a 0x167417d8b910536 0x5d43e7418d8746 0x5c00680130fe2) (w 0x19c434e82951de6 0x63456386e30e4e 0x28e42c5859d0cbe 0xc9474c418d8b16)) (q (w 0x20421d1c3311022 0x1a7477981951842 0x1b1c37187270ce2 0x1b4c1d18ac70d86) (w 0x28e42c385750cbe 0x174c2e78499031a 0x16742e885470b16 0xcc46f643a382be)))) (q (q (q (w 0x33844aa86c3066a 0x12640c645c38cbe 0x151c2ce85d30b9e 0xcc40988854831b) (w 0x19f434c41318cbe 0x3bc47798c5d1dc2 0x15d42c3818d0262 0x18c44898ef50b86)) (q (w 0x57c1d186290c5a 0x4c632f86d31e9e 0x13fc4988a6b1291 0x774797415f8dc6) (w 0x1054527887511c6 0x13fc46988a707a6 0xf0462e815f1b42 0xab479d884b0762))) (q (q (w 0x338c36981290dfe 0x255417d8ce10d8a 0x295416084fa82bf 0x9d479f418d8da6) (w 0x3b1c342837f04d6 0xcec72a8177031a 0x1bfc498885d1056 0x1bcc3628ce30cbe)) (q (w 0x7764aa82fb19c2 0x3384160c6e31509 0x57e094815f03ba 0x4c40af85471359) (w 0x232c09f83808263 0x4c441d87db071e 0x57e6f188c2827f 0x200a0eec7fb10a5))))) (q (q (q (q (w 0x338c4a2858b1c7a 0x4fc434865f0da6 0xa0c11043818262 0x4fc54288688507) (w 0x1b8c09883811196 0x574687438f99c2 0xe3c2c5880310d2 0x4c41c088cb027e)) (q (w 0xe3c1608ac6871f 0x4fc43483811196 0x164c520413f8262 0xe0637189488583) (w 0x3b1c00c83af1cb1 0x161c2ba8015001e 0x1b4c1c68718871f 0x2ffc408438d8782))) (q (q (w 0x170e3698b8c8747 0x15b22e8c2fb06fd 0x17c52c456d9b2e 0x1a165c888d88caf) (w 0x1f6e186827106fd 0x19de39382530ced 0x364a393c73f0f15 0xf3478c473f9d86)) (q (w 0x1b3c15c8c5a8f17 0x212e298869e8573 0x105c20880210775 0x244e1e980b890eb) (w 0x1d2a40cc8191769 0x1422497c0dd01a2 0x215a498c5d5080e 0x24c23eec86d0fba)))) (q (q (q (w 0x2e2a498cf4d1b86 0x1e44284847b0a9a 0x15722a6c5d50ba6 0x1b42a68dc3093e) (w 0x1d0c3a087511262 0x3be2036c01d019e 0x1f7403680070b3e 0x42c066801d1c0a)) (q (w 0x76409486ff020e 0x4c440c81650002 0x132c56a406d9c32 0x14142ea85d30f22) (w 0x742cf86850a12 0x1bfc083810b1c0a 0x1b60b2806d0002 0x4c632283c10859))) (q (q (w 0x127e35485010c25 0x2e9a2a6c6451349 0x338c563854705f6 0x26e22aec6f10cbe) (w 0x1af460186810916 0x3aa46718ac7071e 0xe3e37881af1e16 0x184e569860d0a11)) (q (w 0xca415284eb0d9d 0x13ae37886dd0d12 0x1d46435862b10c5 0x3c00a83af0bf9) (w 0x11a424680191d8e 0xa442a18699120e 0xeb2234c65f0da6 0x18ac42647dd801e)))))) (q (q (q (q (q (w 0x33476f481990aa 0x1b0c36986b50e3a 0x24c60668e34920f 0x4fc396c9970e59) (w 0x21ac73f88629293 0x322c4a48331105e 0x197c38a86c514ce 0x25d609f857d0da6)) (q (w 0xdec135815914e9 0x286a4d6c35116b2 0x26b47634a1b87a6 0x25d44a485f9031a) (w 0x1c5417d86c50de6 0x197c09f857d1916 0x24c463b418d8da6 0x10cc02484288bf3))) (q (q (w 0x25d644b80b89293 0x3a4d6cb311ad9 0x228a51cc4a90966 0x309c64348a38306) (w 0x190c32f82910a86 0x200a52ac06d10d2 0x1b452a8b051b52 0x2b5667c88ca950b)) (q (w 0x2a1652a806d150a 0x1b4542838f10a5 0xe3e0368a5515aa 0x3c454687250a11) (w 0x634074838e950b 0xe3e2c988e2831b 0xdea5acc15b0215 0x360217fc34b05fe)))) (q (q (q (w 0x18fc6a5434b86a2 0x30225bac6c90d7e 0x56c6044b8d82de 0x77603681dc9727) (w 0xa7c56a86d309d5 0x18e44808a5503ba 0x17d40368821027e 0x1ac5ac406d831a)) (q (w 0x170c198882f027f 0x776036872d0afa 0x15f40ee8cb90b85 0x20ba0eec06d0e5a) (w 0xcc44aa44eb9e0a 0x15f40ee80cd09d6 0xd020eec06d0e5a 0x19b43d08ee107e6))) (q (q (w 0x1bcc07780f70cd6 0x25a42e1871b0d76 0x77440d88630662 0x15f40c685f50e5a) (w 0x7fc0c641dd80da 0x197c64d89f287e7 0x270c2fa8ce10c6a 0xfcc2be818d09d7)) (q (w 0x1b42be895500da 0x1fc40b7810a8b87 0x6544078bdb00d6 0x7741b783f30b86) (w 0x13ae40d84ea8b87 0x13ac4958cf9114d 0x1b4c0ee83f30b86 0x3a4036857d031a))))) (q (q (q (q (w 0x96c0fe406d80da 0x283c1108acd11fe 0x1b0415382a50752 0x1b4c1e0893a83bb) (w 0x63403685f50c6e 0x9dc3a3877a80db 0x13ae1a8884487e7 0x170e2dd851f0a1d)) (q (w 0x41a336c2fb16a1 0x643cf472d82ca 0x143a3bdc015001e 0x185247fc4cf0a36) (w 0x1856327864d0c5a 0x143a480c67d15d1 0x544083493b8d6e 0x1dea52ac0e113e7))) (q (q (w 0x13ca56ac5710b02 0x19344884ae99d8e 0x26ac27249118c9e 0x237e0b588de9357) (w 0x30fa463c1bb118d 0x4b43864b518cb6 0x22cc1d388a4974f 0x118432e4bb59192)) (q (w 0x37446382d297b7 0x18725ffc29b01a2 0x33824edc61f13b6 0x331a601c6f30ae2) (w 0x33ec1fc4c278de6 0x2194036886698af 0x326e0328d46990f 0x32e60cc819b0d9d)))) (q (q (q (w 0x331e0b181610fb1 0x33ce427812910a1 0x34c63f080671131 0x352e03681290f49) (w 0x5c0068013103e 0x36a62478dcc9b2f 0x3b526e1c3e50a1d 0x5640864dcd8b72)) (q (w 0x38f6248869c9bc7 0x370e2dc851f1b85 0x2a7e51a8a9f1069 0x16e46244e55821a) (w 0x2f441db4c498a3e 0x640078e850752 0x2ce272cc51f002a 0x143a754cbdf0252))) (q (q (w 0x1b7c4dc4ec58d92 0x122400a83f89dab 0x3ba625a8e989dbf 0x249a064c5b90191) (w 0x1ac449d49278d62 0x3bb636f85c29277 0x24fe28f80ff127d 0x1aec2d48c4d0f29)) (q (w 0x3fc1b185151bca 0x313619886d51806 0x313477ac0ff0a21 0x1f2428f88830f9a) (w 0x3fc28a493f927e 0x1ecc225893e989b 0x3a3249fcc0317a2 0x28ec2be884f0142))))))))) (q (q (q (q (q (q (q (q (w 0x1c5c19882fb0b0a 0x361c21584310bee 0x56449d81551b0f 0x546e68c490b72) (w 0x300c5e8893f1996 0x3fc28b493f8a3e 0x361a77ec01308aa 0x373462485b902b2)) (q (w 0x1adc1d68ccb002a 0x3bf45e8893f0d8a 0x252a49fc51f1806 0xfb428f84b1008a) (w 0x2c5635d8b149297 0x2c5449387790e29 0x16041f6894b0cd6 0x220c3e647798a3e))) (q (q (w 0x11143d98195171e 0x2abc0c280fb0ef2 0x147c49f8581167a 0x249e00c800f0ef3) (w 0x31f249fc00901fd 0x2824a5c68707e2 0x7408340a1862e 0xf745294aaf8216)) (q (w 0x2dfc3b94b8f8392 0xbc0fe4d879922 0x2ca77ec1b10c06 0x1546ee4f19830e) (w 0x15ec2794f2f9c8e 0xc547814f3f9d8e 0x6d45688a369e07 0x3d3e1378b6c95a3)))) (q (q (q (w 0x25ae36d80f512d5 0x36627a8cb7b06f9 0x2abc08582a1007a 0x2c8c7a882d105aa) (w 0xeac1d6850e807b 0x1e94430801a9b33 0x3d4e2a385570abe 0x3d560668e091809)) (q (w 0x321c7abc05b10cd 0x1a9c5a88600990f 0xc2c15b82b3033a 0x4a403688aa96a3) (w 0xb5c50e8d3c9eb3 0x65c0cd86229a7b 0x207c37083eb1eb7 0x17042df8e989ebb))) (q (q (w 0x33ca7b0c1d51ebf 0x1152679c85100da 0x1e4c3b94f638ae6 0xa843a443df87be) (w 0x3d9633c87bf05a6 0x3d9e2dd89031dd9 0x32e2799c65f1e65 0x3cca7b4c4cf0da6)) (q (w 0x3d8a7b5c829032a 0x117c7454f638b06 0x3da63788f689d17 0xdea7b6c5bb1da9) (w 0xd446c84f6f8622 0x3d7631b8f5c9ee3 0x5327b9c5470e19 0x65430d4f758afe))))) (q (q (q (q (w 0x1c1c32d861b8336 0xf442084f778dca 0x1b7c7b44c339866 0x18ac4d2881a9ed3) (w 0x3de60cd81950c52 0x3dee37186df1971 0x654368865f0c09 0x160c4844f7d8336)) (q (w 0x38a606a8e289213 0x18660e483d70c31 0x3547bfc4c909c9 0x66c0ca8e229f03) (w 0x3e0e1fc88fe9c47 0x1392556c57b1559 0x1b541d14f859442 0x29f27c3c8110662))) (q (q (w 0xb2253ec19b032a 0x6540098199180a 0x3e2e0b28b4c9f13 0x3e364088c050595) (w 0x20425e3c35b178d 0x3340708f1b12ee 0x20424bbc1950332 0x25de07089770daa)) (q (w 0x3e32539c5bb14e5 0x66417d830b0622 0x17a27c6c1950026 0x3e0a7c7c5b50ade) (w 0x6a7c1c44d0b6a 0x288454b4f9182b6 0x15fc4b54a218aca 0x3b4e76983f692d7)))) (q (q (q (w 0x3e4e2bd856f08a9 0x329a7cac0e10dd5 0x27a653c5bb0dbe 0x37c3034f978616) (w 0x146c62a4f9981a6 0x379e0358de69f37 0x316a7cec6db09e5 0x301427d4e459c8a)) (q (w 0x3e7e36d85470abe 0x72e1e78e890395 0x33ea744c5b919f5 0xb6463e4fa18b6a) (w 0x18f436186f70df2 0x31a216cccdb0cf6 0x12fc6ec4c698db6 0x17d4633862298fb))) (q (q (w 0x13f40034dd98c6a 0x23727d1c0011646 0x6bc42e4fa58aae 0x12742ad85d69f4f) (w 0x24061f889009f53 0x19421984bd0fdd 0xe45994fab80ae 0x266c1e087229667)) (q (w 0x3ebe2cd85089f5b 0x254a7d8c0d11b29 0x11407f4fb381b2 0x3a0c28b842b017a) (w 0x250c2b78bd1168e 0x3a0e28e84cf1056 0x217407a8e091019 0x67474188cb1bb6)))))) (q (q (q (q (q (w 0x3340f083c10dae 0x3a0e45a8d2f006a 0x20347418b93114d 0x22d40d780f5108a) (w 0x254c42e4b93819a 0x2e4e066819d1726 0x145429a848f1d8d 0x2d6e37084cf16b6)) (q (w 0x6bc3a180d110b9 0x12742cc88450f36 0x175c2e9806b00ba 0x2364083810b155e) (w 0x13dc2a388a7112a 0x2e4c26781651d06 0x21127dac8b50dae 0x217408581af00d6))) (q (q (w 0x15fc4068fb302b6 0x3ece36b84f7033a 0x151c7da849b0bad 0x13dc7d988cb02ca) (w 0x2e4c2678e83114e 0x14425c9c8b50dae 0x2fa27d9c4910926 0x1740854be980d6)) (q (w 0x3ede0b288ca9f6b 0x232c7418f8b114d 0x3ee645a8b930a36 0xbec439828f1b59) (w 0x13f44e48345069e 0x42c40680670fde 0x21140d7885d195e 0x229c0ce81651f72)))) (q (q (q (w 0x2e4c28d88cb1d06 0xfc454c4b93916a 0x15bc6644a998dc2 0x1a72657c4cf0b6a) (w 0x1b6c6084cc988ca 0x3a0e2bd8eba9823 0x3ee6117822906fd 0x14842a38d491195)) (q (w 0x3eee269875318b6 0x3ef606c8317056d 0x1c7a608c4d31821 0xb4c1258d950082) (w 0x254c46580d109fa 0x225418b880d1ad6 0x1b446e81d90536 0x229c4c48fb49f7f))) (q (q (w 0xc0c6188fbf1b2a 0x34406e82fb062a 0x254c4e483450496 0x225446c84fd05a6) (w 0xa6c0ec806d11ba 0x351434f49898522 0x21740ce89889a8b 0x3efe0a885089313)) (q (w 0x230445a81af1311 0xc0c46349899726 0x3c0c06880dd1f83 0xa6c16989531392) (w 0x67444a88d910ba 0x3f0e422806d11ba 0x2e9a7e2c56f18d1 0x3eac08581090256))))) (q (q (q (q (w 0x23746b58521101a 0x1c42164ba780da 0x3d547dd4d6b87de 0x1fbc25e8d6b0f66) (w 0x196c5d388cb0892 0x6d42fa83c10bfa 0x18a47948631114e 0x3d567e186db108a)) (q (w 0x3eae46080ef1f75 0x2dec02f8d9b0cf1 0x35c40f381e91b5e 0x17e72881c107b2) (w 0x232a5bdc4bd1ad5 0x2dec3f78ba70892 0x17c4698e6b0cb6 0xf047d587b30076))) (q (q (w 0x67444a81b50c82 0xeda5d3c6db1182 0x1fbc22488cb0a42 0x35ae1f7863b16f6) (w 0x2112211c4810845 0x23047aa8fc3174e 0x17ec65f87ea974f 0x212a2fdc6350762)) (q (w 0x1fbc7db8fc5097e 0x1b6c73586610c6a 0x232c1978f749097 0x38bc224808b101a) (w 0x39ac330884b013a 0x5640d981b50bf6 0x234c085826b019a 0x39fc035886f1e0a)))) (q (q (q (w 0x21140ce8ba7114e 0x23047aa8fc30db6 0x17ee261899a813b 0x2e4c45a89890139) (w 0x27470c8872813b 0xeda425cb931182 0x225402f88d30782 0x390c1e68521033a)) (q (w 0x232c29085fb0a0e 0x23040ce80cd1096 0x4da02fc8b51726 0x32cc40688cb01ea) (w 0x274439805f166a 0x2e4c46081d91f86 0xbec7b9405f916a 0x134c077896118b6))) (q (q (w 0x39ac6b5865b0f66 0x17c79481b50782 0x27416f806d11ba 0x23040ec8fc30db6) (w 0x2eea02fc8b51726 0xa843848707026a 0x3c4168890b079e 0xdd41388373199a)) (q (w 0x1ac437810b04da 0x236402f88a70c62 0x1b446e819d112a 0x230404e8873116a) (w 0x2a9c7d3405f9726 0x23740ce805f108a 0x2e4c46088b500da 0x9da02fc09d10e6))))))) (q (q (q (q (q (q (w 0x1d24303877d1636 0xdfc1bd82470eee 0x9de318886e813b 0x175c2e9847d0945) (w 0x1d263de865c8bf7 0x5160a28a770299 0x39aa22cc4590775 0x1df63688f331d46)) (q (w 0xbec69983b11575 0xec44b1484b92aa 0xaaa437c4e709ca 0xec45a842ab8b6a) (w 0xb5c14881fa92c7 0xede1f583b69313 0x163a53bc57709ed 0x3bc27b458f812a))) (q (q (w 0x151258dc6db09a6 0xaac2da80bf0d76 0x3d1c07c84cf195e 0x15bc28d84f71952) (w 0x175a05fc4d50dae 0x1a825c9c55717a6 0x12d45d3c6610c86 0x110c22685909777)) (q (w 0x2f441f2800e995f 0x122c2338e9897a3 0x2f4697448b8a6a 0x2b4c55c8508997f) (w 0x33ae1e38cea9573 0x26a6b5c56f1d31 0x1ac587426784ce 0x366e1328220961f)))) (q (q (q (w 0x3c3a721c99710a1 0x2407c4ea39b6a 0x301e0c08c069eab 0x2acc7578ebb1d31) (w 0x12ac7744ebb9806 0x35fc74385e89dd3 0x16d47744e879566 0x366a7b9c5e90bde)) (q (w 0xbac350869f047a 0x15ac3388c18847b 0x2acc7418d6a9b37 0x10527b9c51b1ee6) (w 0x27e46914f7587ae 0x5640c381850fae 0x3eae0328d1a9f4f 0x2a8e0c28eab1545))) (q (q (w 0xe62755c5571a91 0xa844634fb78646 0xd6c1b08b529f77 0x3f1619187f49f87) (w 0xb327e3c5a510b9 0x3aac4294fc98b3a 0x16c31488111546 0x2a5a551c12910b6)) (q (w 0x131455187f513f2 0x3c52551c12910b6 0x12042d38c0f1c1a 0x1b945e588e9079a) (w 0x215c5518c4f10ba 0x4a442d86291022 0xb7402d88550bea 0x2a8c36e8e8e9547))))) (q (q (q (q (w 0x4a442d863103b2 0x2a8e02d862d10aa 0x140e60c8ac10a05 0x20446278beb1ec1) (w 0x2fae2598c529583 0x18d45434c538c82 0x2fe42c98c3c9d1f 0x3e9c42d88530aae)) (q (w 0xe6c17d80c302b2 0xb740e08de1072a 0x214442e86df1022 0x21540ec862d1546) (w 0xa547d587d68187 0x30e42a80c304d6 0x20446278e8f1ebd 0x214442e80c30cf6))) (q (q (w 0x3f141ce4c3d9546 0xb74085815902b6 0x1ac61e8be70422 0x30c6278ac1109a) (w 0x764408885d0dbe 0x3bca061caa310a2 0x35aa551c28115ca 0x1b5c0f080811286)) (q (w 0x3a62560c51b099e 0x13da61ec6d71e7e 0x30f42b782ab017a 0x20b46e08e670f9a) (w 0x1b842fa8a990dae 0x2b0442688190c62 0x2b0631484cf0a36 0x304289853d0d9d)))) (q (q (q (w 0x31c36740c1817a 0x13dc27c853916b6 0x1b8436b84cf0182 0x1b8448040c18bea) (w 0x14f63308e6a818f 0x31c74c89019d8e 0x370473387cd0182 0x206431885f5105a)) (q (w 0x1b5c3148811109a 0xfac245842896b7 0x38940f04d6b96e2 0x3a642bb87f502ea) (w 0x126425e84b30fae 0x4320bac1e10102 0x15c03c87d702f6 0x34bc06681750866))) (q (q (w 0x2154316882d0782 0x2d6c1e081e11ad6 0x103c2ea41758c52 0x5d428e884d0216) (w 0x13ec07687f496b7 0x1b9438285470abe 0x39d42fe885b0cb6 0x5945ad4d6b8dae)) (q (w 0x284c3444b5b8b4a 0x1a245ad885c8d13 0x370473387cd0d72 0x1b842fa86d7105a) (w 0x147442688190c62 0x18a4267881102ea 0x5d4560885282eb 0x13dc654893882eb)))))) (q (q (q (q (q (w 0x30f42b782ab1f42 0x1b8436b84cf1532 0x284e00580c09273 0x2432560c1711811) (w 0x214c486c3630b4a 0x2174712c51b16b7 0x1f3426786e10d12 0x18d435c8dc11cce)) (q (w 0x3aae40885f50dae 0x3044298ec71ad5 0x31c3048eab1272 0x133c370868910ba) (w 0x1ae46e08e670f9a 0x20442fa86d70c6a 0x16946308c188183 0x284c035851b10a6))) (q (q (w 0x180c74c884d0762 0x6dc3308923074a 0x1b5c0ba88111bda 0x18d406385f50dc2) (w 0x1a2600580c1105a 0x7b41ae8b6512b5 0x5942d28c2301d6 0x284c035851b10a6)) (q (w 0x3b1c0ce884d0a56 0x17f463983b10782 0x212434482230cc6 0x1b5c0ba881110ae) (w 0x20b431a80c70bea 0x27b420a40eb8182 0x21341e6806b03d2 0x39b45ce8e470372)))) (q (q (q (w 0x18d42fa860910ba 0x151c01a84fa8d13 0x196c33189e5036e 0x39d4735860310b6) (w 0x18d42fa86090dae 0x8945a187728d73 0x7ac0f48bc70f26 0x11ec0dc867107c6)) (q (w 0x10543f58ad90c3a 0x213401d83f500d6 0xec41e483c10f9a 0x133c27f88570d72) (w 0x18d42fa86e10c12 0x304416868901d6 0xfe2060c1750dae 0x1a075cc3b128e))) (q (q (w 0x7041698add0546 0x2124084810b02e2 0x5d426e841507ae 0x27521f1c06b0762) (w 0x1a6c33886898b4a 0x2ebc3eb8293095e 0x214c0be855d10ba 0xf0442683b101d2)) (q (w 0x99a074c1750c86 0x1743a14267892a 0x12e440c449580c2 0x214402d884e9273) (w 0x123424589b8928f 0x151c24c85cf1f8e 0x6c42a649d590a6 0x177c2f18eba8a9b))))) (q (q (q (q (w 0x12646f449ed99e6 0x284e4f688530a8e 0x284c42e86df13a9 0x32aa4eaccf313da) (w 0x15e43fa85470932 0x3abc42984671d32 0x1b343eb49d593aa 0x1b362a38499097a)) (q (w 0x594429854713f5 0x23ec42d49ed90a6 0x391c79783f693f7 0x27b2509c81907ef) (w 0x5b47864add8972 0x3ba42b987f513f2 0x27b425f87d7109a 0x27b64f684b9109e))) (q (q (w 0x27b4611c56f1dd1 0x391c47d885c9877 0x216c2338e990912 0x206461d885313aa) (w 0x284c5bc885c98c3 0x151c24c8c61089a 0x5d44288c3b10a6 0x1b344294a1393da)) (q (w 0x15dc3fa8a131876 0x12a474c46cd93da 0x1b362338a130d9a 0x175a4f6cc6b10a5) (w 0x19c20b4a1382ca 0x1b8428783cd16f3 0x14dc427805b10a2 0x3ba442687d70ade)))) (q (q (q (w 0x12642ef84b9097e 0x217229bc6cd0916 0x30ee29c88fb19b6 0x126425789290fad) (w 0x12be29b88530a8e 0x122c2578c3b1d31 0x216c29b885308ce 0x126450944af93aa)) (q (w 0xf441d045378a8e 0x13a420b84c907ae 0x213c4fc806709ca 0x3dcc74387d70a56) (w 0x177c2f184bf1dd2 0x126442b853710a6 0x2154366848b0a8e 0x122e56e884d095e))) (q (q (w 0x3f0a257c90311e5 0x308c4f649d586a2 0x16c42785470932 0x122e366848b10a2) (w 0x12362468489095d 0x1c32366c6631cd5 0x1e3443a49ed98a2 0x1fd44fc8b348f1b)) (q (w 0x308e7af8cda95bb 0x2172572cae51de1 0x297261dc9b50aba 0x318667981e10102) (w 0x3aba6b5c17d1875 0x33cc6b588531b86 0x342436486bd04d6 0x211c32f86410da2)))))))) (q (q (q (q (q (q (q (w 0x1b0c67088111546 0x190432f86d11a12 0x1b442e8871c9a13 0x9ac61d45d18cbe) (w 0x35ae4088aa3108e 0x147c75d85850311 0x17446b58cf310a6 0x39043eb86f502f2)) (q (w 0x2a8c4238d090526 0x626320881104d6 0x14bc42986411875 0x5ac42945d18312) (w 0x1a2261dc1890a5e 0x17545b28d9f08fe 0x215c4248b950f22 0x217459485d107fe))) (q (q (w 0x214c61d86410aba 0x318442781890a5e 0x30ec2ae885d0b4a 0x19040c4852f10a6) (w 0x3a64245832a8ba3 0x2b945f586a11e0e 0x19040c485d1108e 0x62636888110cbe)) (q (w 0x2902195c6df1e6d 0x1b7c76b45d18b4a 0x28ee0ac8a3a95cb 0x2ca625e86471a39) (w 0x3b525b2c2951b59 0x139a5cac6810b82 0x69e0d383b50046 0x1caa063c635018d)))) (q (q (q (w 0x3ba42f246778cee 0x168424d85ce97d7 0x1c144128c189877 0x1b94166891705c6) (w 0x31862af8cba904b 0x32ee2f6848b0bd1 0x342606f89bb09c5 0x11f421681070762)) (q (w 0x2e4c5fc8b4f0932 0x11ec39f4d1d8aae 0x175477c85090f22 0xffc6478aaf0b3e) (w 0x2144679852710b6 0x149e2e3803b10ae 0xfb43238d1d109d 0x1cfe01d88570a3a))) (q (q (w 0x1b7c68ec90d10b9 0x12e027804b0a32 0x1fd406785991b55 0x1f5c02580b30302) (w 0x1264250849d0936 0x164c01d88571092 0x35ae36f8be68943 0x60405680851a3a)) (q (w 0x42c03387d70096 0x12842eb855f0fea 0x41c55785931022 0x21c7af8d1c815b) (w 0x60405980b50096 0x1f5c24c855f0fea 0x2b462285d50ba6 0x1cfc4268529099e))))) (q (q (q (q (w 0x12e29382910b8e 0x60407c8b27173d 0x84404a858f015e 0x174c24c85471326) (w 0x1b4c00480110baa 0x35ac72e8bcc812b 0x1b4c056cfc70dbe 0x171c40881890a52)) (q (w 0x12c42d40af8b26 0x2be0378527015e 0x2132025c06f0095 0x1cfa250c51d1a32) (w 0x14a22c7c52700e6 0x12c3eb858f0942 0x2b2025c5270b8e 0x21344088c450b26))) (q (q (w 0x252056c6d30312 0x2b43eb806f015e 0x14a429382911022 0x171c025885b0312) (w 0x3a423488468097 0x316a04ac9230c86 0xfa409840ad81da 0xa5470a40af80e6)) (q (w 0x164c473885c81d3 0x216c28a85110dbe 0x133c28e83ed0312 0x223c6f2882c8263) (w 0x21541b1890d10a6 0xfb436f86e110ba 0x216a234c131008a 0x164c250c18911ce)))) (q (q (q (w 0x213428e846919f6 0x291427a4511899e 0x10ac0b2848b0a2b 0x3d7c2e183bd10a6) (w 0x11a467d851110ba 0x14741f68131008a 0x32ea022c4cf109a 0x3cc6f741318b76)) (q (w 0x162452087f487db 0x164c49644698a8e 0x3a62293c5470a23 0x214c2dc858f8af6) (w 0x133c65e85350a4e 0x216c04a8a5c8a4f 0x1a6c3388452812b 0x196c42982930c86))) (q (q (w 0x20b43eb809513ca 0x215442683e3175e 0xec40ba80c10782 0x32f4429848b0a8e) (w 0x5c44124095899e 0x114e2d2892c87c7 0x256267809518a9 0x2bac06b824f0eed)) (q (w 0xd8c7da8107147a 0x215c4248d2f109a 0x56c267811d10b6 0x216c48b83050632) (w 0x15fc26787f5023a 0x114206bc0950a8e 0x2f441e18545018a 0x2bf452640c5899e)))))) (q (q (q (q (q (w 0x61c0c18159108e 0x19c24c87d70bce 0x31442684150822 0xec42898cfb079a) (w 0x13d435886b31276 0x47442d80d709ee 0x5d42678811012a 0x169423440958a4e)) (q (w 0x254681857b10a6 0x174c0be83e2812b 0x133c61e8b5a81af 0x3d52182c4470886) (w 0x37e42a243c38022 0x16e474c43e389e6 0x33417644698b6a 0x41a2e1c0950a4f))) (q (q (w 0x15fc2f3873f82b2 0x10640338ea4911f 0x13cc1d8888f0932 0xfb40228cfb0d62) (w 0x11a42e187f50afe 0x334182890d10a6 0x2562678175012a 0xf46d0822706f9)) (q (w 0x3462182c17d06a2 0x2c8c57c45c382f6 0x389404a488f85aa 0x105c22c8414812b) (w 0x248e1e38b9e88b3 0x3b9a496c6d7173d 0x3d0a520c1591ee6 0xd9c5958b110b7e)))) (q (q (q (w 0x1bc44958715066a 0x20442af885b0da6 0x151c04a885d0dbe 0x2de442643358fea) (w 0x12e43eb8499079a 0x23fc65d85e5030e 0x217436f851b0b76 0x31257cc175012a)) (q (w 0x13dc27a86b3077a 0x2dcc022850f07da 0x133c40883ff0a3a 0x2bf604a885d0dbe) (w 0x3ed40838d7b0215 0x2c4642480ff016e 0xf2636b83c9173d 0x137458847cd8f9a))) (q (q (w 0x2bf442681231482 0x2e7c359873096f3 0x1e6c24a84150762 0x215c42484790922) (w 0x5d404a885d0dbe 0x1bdc4ca4b9f879a 0x213405b8b9f1d32 0x2de428c83ed15fa)) (q (w 0x133c04a885d0dbe 0x20b23e6c3ed0f9a 0x12e67d804b169a 0x290436f84cf0f9a) (w 0x2be4429809510ba 0x12a3e6cafd109a 0x25442e86df099e 0x110c06083f88097))))) (q (q (q (q (w 0x14640918b108183 0x21343e6804b0182 0x1b7c26784dd15fa 0x214c04a885d1482) (w 0xfb427a404b95f2 0x2134022851d077a 0x1f5c05b85408183 0x33400e8067000e)) (q (w 0x3047da81070216 0x152c0258f5f0b7e 0x48c5e2885b0ab6 0x290457c8853066a) (w 0x25442e84dd1092 0x89c01e404b8a8e 0xcd60d689dd016f 0x15060be88571092))) (q (q (w 0x6243fa855f10b5 0x3d7c2a3884d0182 0x25442e85bb10a6 0x3b1c33084768183) (w 0x311424c87d7010e 0x164c2af87f50baa 0x211c0be85bf0b82 0x3d7c2dd88530096)) (q (w 0x3042a3809510ba 0x30460f885a8183 0x30604a885d1ebe 0x1f363788cd30e69) (w 0x3042a3851b17d5 0x214c0be8a44932b 0x12c4238447132a 0x15061a78540888f)))) (q (q (q (w 0x111e2a384471245 0x111a491c1830bcd 0x126c61c44478dae 0x2c463a1879b1483) (w 0x214a5bcc6d30f99 0x12c2a0c8470a82 0x1bdc6118f82973f 0x2e7c28d899519f6)) (q (w 0x25442e86df099e 0x151c0608afd088e 0x2fe5cf80bf132b 0x2bf606784950f35) (w 0x41c08585670aa6 0x11e42488f6d10b6 0x215c42480bf1d32 0x26543fa816f088e))) (q (q (w 0x30447f804b108e 0x2e7c04a885d0dbe 0x1bdc0628514817f 0x151c05f884d17a2) (w 0x1fd40b784471022 0x23fc0258847132a 0x2b7c06086df19f6 0x146c267809510ba)) (q (w 0x15bc2c740bf973e 0x31617989ca8183 0xce01984710795 0x1a7c39886f91c81) (w 0xbac11989ca888f 0x37400f895288e3 0x6e4729455394b2 0x163e51a88348acf))))))) (q (q (q (q (w 0x20024caca9f0211 0x296642889cb81b2 0x213454fce2f0fad 0x13644d34adf81b2) (w 0x269e34785e489b3 0x33d25cfc6d918d9 0x13544f34bcd80d6 0x1b640d98cec93cf)) (q (w 0x20dc094883897d7 0x29e653c88709847 0x2f6a413c2b1104e 0x3b1c2fe4c398f7a) (w 0x23f423b4c3d8dae 0x13cc2bb83c291fb 0xdda27cc4d109f2 0x16a21bbc4c70a9e))) (q (q (w 0x1b3262ac56f0af6 0x256a366c6d70782 0xdec386824708ba 0x31b66488b7f06fe) (w 0x351a064c1870191 0x35747994cbd81b2 0x256a669c65f1cd6 0x24ca17fc2ff1e9a)) (q (w 0x245c3838e0708c6 0x1b94384852d0dca 0x24ce57582cd090a 0x20ba676c6ad1cc9) (w 0x39da67ac81305b2 0x2622681c7210c12 0x3794408880f0c86 0x654681882309fa)))) (q (q (q (w 0x148a681c345032e 0x340c1b34d198c76 0xc2c36d88109a07 0xf942574d1d9f1a) (w 0x147c2f28f630d02 0x389a6a3c4b90b76 0x66c0ca865f0c82 0x115466884e49abb)) (q (w 0x66465c89e70986 0x4c09487c30336 0x25dc3688017001a 0x1b7c7b48b95103a) (w 0x5c3788d4b0f86 0x39da0cdc013001a 0x1047d149e78c56 0x3c408382d5155e))) (q (q (w 0x336c12c89f49973 0x183416a4cd19712 0x1b5c6524d7b81e2 0x29ce36f8a72994b) (w 0x368616886ef05a5 0x1c1a684cd0909d1 0x36b618783790452 0x3a2c4f2845d1a6d)) (w 0x1a6f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,122602056712224),(2,1176501089039917271056484411686916),(3,207993875794555023565875363844),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(20,7674638256168252850309),(25,116561655931021),(27,73753035303672658330419349),(30,3911007016940120408096),(34,7933059317380843896884),(37,7933059324530689548340),(41,68010194790009567702106260),(45,6980034645),(47,139649050722388),(54,16980287575),(64,118211795869897),(65,66498779238544706290983045),(73,1144000075715485717),(74,968391029953650740),(75,70126220906302428560302276),(78,17613609744134317460637572168098660356),(79,8523358268),(80,8389042205),(81,62871263855893024783581320),(86,8117526774615043711123),(87,7859249837935705792647),(91,32038969482773467524112416),(92,1148475086497046598),(93,9335047910077265846336),(95,968391029953372212),(96,8302030245798761365556),(97,7121253929659750842409),(98,860284847150874779),(99,15503909071),(100,8302007728900203356305),(101,139103322087612),(107,38388006936217796809031732),(113,782403796863485137507091390469),(116,1071986468787331217),(117,5172623584951930333818784113606856),(120,5839044670),(128,436884902144081949),(129,116558702747783),(135,9335065929974206136480),(136,16980082875),(139,9039904516195933970589),(140,35738289143837),(141,1071986467646464175),(142,9335065929974743187604),(143,1148545462288638128),(144,122608030015634),(148,16979255381),(152,77077323008161508278665268),(153,68723033915421),(154,1842030525603495980),(155,1013427027636887700),(156,532540),(158,4990042282019735149658621567631494),(159,4899282973),(162,5111711971772587458231506138464396),(170,1130525566757953671),(171,77078356097885582193500322),(175,8486511185232728072233),(180,85771571437601),(185,3579091728801565245449),(186,968391029953470516),(196,139101711269940),(198,139103657697367),(199,15089819494550180372486),(200,16980566204),(201,27381252195),(205,17114833059),(210,1315075283132653572),(211,88254721147695765486141477),(214,53330676531260),(219,810742502202318980),(225,468430988847120391),(229,1182078345683406479799258878105598260983160838),(234,9408879931166014644392),(235,126455515504774),(237,2398355985748044693545),(238,315820422545321557051095735418349363150980),(240,120960709206217),(249,1139546508364259497),(251,11073454133),(255,139103724535895),(263,1806001728584532012),(267,57181517570055),(269,1135012671898681519),(270,9076608801475580919860),(271,572013783833624617),(272,102266259734690),(282,990912328840585364),(286,8560226103939770482850),(287,5704589317),(294,3355828239),(296,7969952819276588228756),(307,16040190086),(315,40135395975204),(316,12684615745),(319,869296994543485073),(321,837766849014022289),(331,3837386689776091471913),(334,68723436593188),(335,127006747828393),(341,9076811514592278274198),(348,41543364945224170936768836971764555941),(349,1368129),(352,122602056810525),(353,846777897163456660),(358,69827377741886),(364,1148544913472037026),(371,8560302678878136615108),(374,237588),(378,9002984002601856114836),(379,1148553159809392795),(383,1416241615948984106293171650433804747728486429),(386,572015433302425665),(393,981897982155915292),(398,307041168638452088749129302044),(399,307041168527758110209454997532),(401,869298643609600157),(402,76473265890690621108625570),(405,9408979006508989161634),(410,3911146629078526181408),(413,1139531664151920802),(415,1139514621251829917),(416,9335043392732535292066),(417,50583239688245),(420,32038932580268223836233732),(421,1044962115666501697),(426,571992889958408224),(430,8523595835),(435,1148524020670759074),(440,4685932413567103205380),(443,563001636575420442),(448,137997232881729),(449,121510061416542),(454,9335043411976606261436),(455,1004359347591594057),(463,80273342496835),(464,262470492295739760873408970758),(465,1098981675520778292),(466,127007888842916),(467,123709353959560),(468,887298196832829572),(469,896305396087570564),(470,950348591616016516),(471,124804368744580),(475,8523409190731657060548),(476,1459208065542299652),(477,1459212463857246212),(481,98966516703367),(484,990910129816895621),(485,954875284611965060),(495,2150148367250544283765036835766278),(496,98530332314965985013850118),(497,2787925302296982284059550938786404027631575174),(502,7859123709654858776628),(505,32038674262801896899411984),(507,1148544912935469256),(508,1035941177416278150),(509,1035945575462789254),(510,1035945575865442438),(514,6198808639032118452264),(525,954878033323925636),(526,990910679573217476),(529,262474119442187531080121769990),(530,121501739794500),(538,105561505751093),(541,5111771402567281864138860839272596),(542,9003002018649833898131),(544,15053020595190753755202),(546,923326993851793540),(547,631423777755145376151845019810),(548,6509895697),(549,932334193106534532),(551,9335043411426850447508),(552,986377388634980484),(553,8523620444),(554,119860593524899),(556,97926828689894800309157892),(564,8302039254097393516596),(568,105016045478050),(570,1139529467276370068),(581,121510062096436),(582,9408839395470833492175),(586,1787969188669833225),(591,4058752127208572772435),(592,905322489671565364),(594,262472305868950137102397882384),(599,77077802650529574596239558),(620,74357940935341589365407891),(621,1564851),(629,1144006668691431464),(630,696349),(634,990910679573102740),(636,73752555643291295095881863),(638,507957),(641,4990047236500343923830607028346962),(645,76472860107361944916836532),(648,14966071388),(650,990910679573102624),(651,1013428127551529110),(657,127558852305022),(659,1220637),(663,139103322054832),(664,1076487319165960318),(665,572007736318550042),(667,14832771169),(670,134155922415812),(671,1148557008301424797),(672,123158188687412),(673,1062977069368484009),(678,1017930627264356485),(681,3557031941),(686,9408979015847454973984),(691,9076843046387409870887),(693,1071980419862626473),(694,2515281262251981731506388558430236),(711,900812294114836489),(724,981897982156013608),(737,6510157841),(738,990909030104375317),(744,69825498677277),(748,9408852908469007302810),(761,756685010740740136),(764,1013430876733251649),(765,101553347930352102320373776),(768,129757942939812),(771,1823994134176776196),(773,124809201172684),(777,57731273441367),(778,58830784634918),(780,495453140528209927),(781,129757943079075),(784,1071984270166769830),(786,9408879921819226218658),(804,69825498636358),(809,1480779323962796200058799742124041),(810,4161249339),(811,29139809861637),(812,4362584112),(814,200118431744044),(822,16912982123),(827,13503588686185123004494),(828,1648386740299874350),(834,17046528094),(836,69826371133505),(838,1144045712428351662),(858,1022438075987951764),(860,571992681198255481459246620724),(870,127007888842925),(885,459414994304696340),(886,21104009714349000537387433498736140316),(887,10847144917140509089798),(894,9335178530960543547549),(896,14966317181),(909,139104060407996),(911,6510272582),(913,8560239617486827618436),(915,1463706163987136516),(918,794644),(923,140203706269886),(924,4685941425713019625513),(926,1008892084881104917),(927,1318932),(928,1769950938648330244),(929,1787965337157812228),(930,127556503052325),(931,1751958533056086060),(932,224307687555116),(933,1842008532686258180),(934,53332488618049),(935,178283314408939000453610389508),(936,1035937878343753792),(937,972894630990479507),(938,562985691710398496),(939,9335047913926496157736),(940,139103792021700),(941,572010485097168925),(942,712771),(944,130855843791021),(945,1135026966690889852),(946,2662693),(947,1148544912062988454),(948,70126220505419381507416103),(949,3252519),(951,2150173130585465956269840052797468),(952,14499618272979467206722),(953,1783483730447679532),(954,68726725025851),(955,1819512527466643500),(956,628950012817067022547109953668),(957,119860593524843),(958,76473265994276162055504041),(959,4094124070),(960,563009333223759925),(961,56630687899713),(964,1139534415213011140),(965,8560226109437797523488),(966,119989724897865631441428550),(967,3318085),(968,53332622811168),(969,3252551),(970,1139516820744904864),(971,14942340130748496445506),(972,3252585),(973,14610298737421724516418),(974,3318097),(975,80273342496875),(976,900800198816596040),(977,12416516149),(978,954843394345042004),(979,4503229787095005882048728666259588),(980,69827176546369),(982,864771401797632064),(983,1134987379439861884),(985,1143994578694602878),(988,1338799984786681399450123550998534),(993,963850593599782998),(995,1148557007965921437),(996,1035908187637710950),(997,1008886589873487968),(998,77078356160953570572337314),(999,657604719426961424),(1001,1139511872942645421),(1005,292758717542432797),(1006,65894242622850079749456006),(1013,468418346611146793),(1021,532533),(1028,68726725238869),(1034,69823350874141),(1035,9335178535360133562461),(1036,1035937877538447412),(1042,314474552821482679559315161116),(1043,9298023790043533295652),(1049,2150098844208105591415719610859524),(1056,2150158270771006118239077111218180),(1061,1139531657708478484),(1068,4161232934),(1072,8117535783463230546077),(1079,1139457440472277012),(1082,97926828689898649003040838),(1083,532530),(1085,130857454805197),(1087,1148541615004549255),(1089,1040437),(1091,4026966036),(1092,9002839869818438942748),(1093,314468808874110320605791567888),(1094,959367887847760019),(1095,207993876163598002426910777348),(1097,1368117),(1099,8486403092793753395252),(1105,68010268698602296885616785),(1112,572024229798355023),(1118,1035941177416278183),(1123,262463237744544753136515039236),(1127,68725584339012),(1131,69827377856572),(1133,4021867631414518071340),(1135,6510092348),(1136,4362567709),(1137,463922444504809545),(1138,463924093772251215),(1139,8523849822),(1140,6308946005),(1141,563009333223923780),(1142,38387158331941711673573380),(1143,13825794191),(1144,5704745013),(1145,9408812373322977894598),(1146,57181517430822),(1147,56631157776457),(1148,5704687648),(1149,8523849825),(1150,584374197137547174708000391333),(1151,9076811516241478590662),(1152,9003051559345247076557),(1153,140203706269907),(1154,1044962115666583639),(1155,626468994877572400713564594212),(1156,68010268680581851062206621),(1157,1007678),(1158,1040481),(1159,6308945971),(1160,58830784897094),(1161,1148475086497046601),(1162,9408839395470833500310),(1163,69827377725500),(1164,8523538514),(1165,8523538517),(1166,7969952822025367494789),(1167,8523358261),(1168,126456656355462),(1169,68010268698602297355378833),(1170,130306355986516),(1171,5152358504997523792227912499404993),(1172,53332488618001),(1173,1148557009576755388),(1174,990910129817288852),(1175,1842008535035191302),(1176,1220673),(1177,314474552821518694062750154812),(1178,1148545462221480112),(1179,1148557007965921461),(1180,8486515698733597663284),(1181,1103503968993730758),(1182,74357498236005668642955430),(1183,10134634629),(1184,69826371108951),(1185,73752777004220180550230217),(1186,1148557009576886460),(1187,963886880570277940),(1188,8560262142083443753095),(1189,9408884439714182652111),(1190,9408979012004332454045),(1191,869296994543542434),(1192,1013416031178530973),(1193,3557064724),(1194,16980345020),(1195,139104060145843),(1196,139104663273524),(1197,262470492037476332793191841836),(1198,1148557008100204740),(1199,9002857885867424587923),(1200,9002970478057333629075),(1201,8559852238092166930452),(1202,7933005284632488460420),(1203,626468995062089370050976153762),(1204,1139548159443738805),(1205,1013428127954018461),(1206,4899479593),(1207,12684009508),(1208,77076142272404161777909920),(1209,2150190453584585897409895756611588),(1210,631418940649680115974363865140),(1211,139099160354837),(1212,139102986543292),(1213,139101979771037),(1214,14905446628856040955950),(1215,47834460618772),(1216,69825498669118),(1217,139104194724048),(1218,1139534415481462938),(1219,9335065933273479381197),(1220,8560158544446459527332),(1221,382843355748802580),(1222,1148541614467653792),(1223,67623992074276),(1224,1144045712428294318),(1225,9335151500565344010402),(1226,109962438246420),(1227,1040471),(1228,7416460413525734768776),(1229,972894631594893460),(1230,8560262138234816569353),(1231,1099005867595538637),(1232,1071984268421759057),(1233,69823350849574),(1234,1044959372659728548),(1235,8818611144054810575064),(1236,8560262140434176311432),(1237,414377898989232148),(1238,56630687899710),(1239,274854729019115366590001463342),(1240,69825498636353),(1241,468430990793490473),(1242,69823350833184),(1243,1139534415213011077),(1244,1148557009711120606),(1245,32039670540121858879045636),(1246,4665511347147453021144332090482857),(1247,14965989446),(1248,95668719894569),(1249,1139514621721690274),(1250,9002970490152766119957),(1251,69827377741889),(1252,4026966052),(1253,963856087936049173),(1254,103908211408928),(1255,8523620432),(1256,123158187999285),(1257,4161183782),(1258,38387305766268417840873500),(1259,9076843046387410395302),(1260,95668787273862),(1261,74357719601440902301991080),(1262,53330676531248),(1263,53332622876701),(1264,32039854985043498058162180),(1265,122604070346817),(1266,69827377856604),(1267,89618654240841),(1268,6510272592),(1269,8523259942),(1270,8560172045896539406396),(1271,1139540462392582301),(1272,130857454665901),(1273,6375858196),(1274,1148555905367113890),(1275,1071984268556165296),(1276,98966516178965),(1277,1135006070667485236),(1278,130300517498972),(1279,73753035303646265017843804),(1280,414377898519330836),(1281,74357940935341591244529842),(1282,563000536660975669),(1283,20771337580030681127413450389388836868),(1284,563017029805252677),(1285,32947139699609123953328172),(1286,81919790981188),(1287,1040433780048076967),(1288,5704687652),(1289,6510313552),(1290,495453140528119846),(1291,9408965512754617892927),(1292,563009333223923732),(1293,3837386685926861209641),(1294,869298644079460514),(1295,851279847053607069),(1296,562996686692261908),(1297,563000536661000252),(1298,53332018757661),(1299,139103792021668),(1300,140203236450505),(1301,46732801359908),(1302,71333560125763489279221905),(1303,88255421988844984502124548),(1304,9335178535359059820717),(1305,6510329936),(1306,92368641007625),(1307,1044959372659425413),(1308,119860794826885),(1309,98966852304981),(1310,1040422),(1311,127007486189734),(1312,53331616145440),(1313,963849490866184201),(1314,1220640),(1315,532518),(1316,1148557009711120574),(1317,434214),(1318,69823350931488),(1319,139652338819167),(1320,679974),(1321,5839044646),(1322,52232507088949),(1323,4362469408),(1324,963869286773473301),(1325,62870636653085369849487502),(1326,9335047913926496256052),(1327,68725651243059),(1328,563000534983155732),(1329,990910679572783237),(1330,1148547662855143593),(1331,1013430876733325513),(1332,604181237950603217833564741682),(1333,9371909852130196578344),(1334,4362510374),(1335,382841706011574301),(1336,77077212224100530763669666),(1337,1148541614467752086),(1338,8707876633667238756512),(1339,73752555643291296035217556),(1340,9298023790044271583285),(1341,959367887847833733),(1342,134155989524643),(1343,532488),(1344,9002984003701568995476),(1345,68723839205405),(1346,572014334193623110),(1347,130857454641328),(1348,468414496642506790),(1349,69825901289545),(1350,495453140528324678),(1351,58337681387915715420618897),(1352,68725315903517),(1353,77076142290422957662797969),(1354,9408979023552426016954),(1355,562996688168656916),(1356,8523409190731657134287),(1357,9076811514592278274246),(1358,68010194790013415992754316),(1359,810727102663262237),(1360,869298644079460476),(1361,139101174374562),(1362,314470321470415540720478142508),(1363,68723839246372),(1364,8523849815),(1365,9408708773487171616928),(1366,8302007727800557576352),(1367,262149),(1368,1013427577928990736),(1369,1013428677844263072),(1370,9076870067985173766183),(1371,1144052858179518559),(1372,9076843046387409731671),(1373,1139531665157562388),(1374,130856984846512),(1375,846777897163235461),(1376,436889298781052948),(1377,126457259827241),(1378,954873082634895413),(1379,16980590780),(1380,130857387614409),(1381,846777897163456533),(1382,9076843046387410083975),(1383,1022420481855627428),(1384,8560248618089079537797),(1385,6308945958),(1386,1139534415615606891),(1387,1148555359436939483),(1388,127008023036070),(1389,869295893890195517),(1390,810733700538441780),(1391,900818891184513045),(1392,9408947493955041632418),(1393,1139534415213011092),(1394,77078356178955873983930530),(1395,562996688168853533),(1396,73752592545788292178264270),(1397,69827377872958),(1398,69827377684545),(1399,9408947485158747242658),(1400,9298059818841827450941),(1401,140204243140731),(1402,869295895300382880),(1403,1130537662727880868),(1404,68010194889106354106433588),(1405,7859141737249454235781),(1406,2150158270771006149771421865385993),(1407,1013431976714764495),(1408,1148541614803321039),(1409,8389140509),(1410,4362510365),(1411,9408879913571211092130),(1412,14965989461),(1413,7047444454062500708488),(1414,56629010014249),(1415,436895897998401565),(1416,17614238560733868883469583798646128644),(1417,477429394961874964),(1418,1130522268155822230),(1419,53332488708128),(1420,1040478),(1421,990910679572979859),(1422,9002857884217016221758),(1423,9002857884217015517205),(1424,490942942623146004),(1425,507923),(1426,1013430876934242449),(1427,108313439338637),(1428,130855373971601),(1429,1148557008100319422),(1430,53332421550112),(1431,5704515603),(1432,679998),(1433,990910679572848773),(1434,4362313748),(1435,8523726945),(1436,981901280825409620),(1437,9999482888),(1438,1139528917520589001),(1439,139103321890973),(1440,981897982156210240),(1441,8523227183),(1442,3355779079),(1443,1144034165945630846),(1444,121501739794452),(1445,2751725575),(1446,4899282976),(1447,563003285440167968),(1448,8560172024452035813396),(1449,262462633392378466706752110620),(1450,8389484636),(1451,68726725271643),(1452,237576),(1453,123157382946868),(1454,68725651243067),(1455,9408965508355497582782),(1456,69827176046639),(1457,563000534983155748),(1458,869299194304897169),(1459,7084396500551491420308),(1460,106115422920873),(1461,32038895664264827462058000),(1462,262470492148165809933201719312),(1463,68725987065941),(1464,1040453574143418569),(1465,9076798001594171465878),(1466,1040447525889581191),(1467,1108012517094449353),(1468,77078356160941475810156706),(1469,8560329692229227651207),(1470,68725651152941),(1471,68725651284027),(1472,1148556459484610662),(1473,1787975785739788320),(1474,3837386691975785865248),(1475,869298644079050780),(1476,1148545463832150192),(1477,20605184100368234123130393486312914948),(1478,328798509677649940),(1479,6912925703),(1480,8523702366),(1481,563003285440143392),(1482,140204712845519),(1483,9335061429123894853728),(1484,140203236507838),(1485,68726724976693),(1486,1148544913740849353),(1487,127558516908205),(1488,468418346611163177),(1489,572024229395554336),(1490,572025876515348512),(1491,114362968047785),(1492,3837359659931050491912),(1493,108312969494662),(1494,68723839295520),(1495,468427692459982865),(1496,468400752277233669),(1497,13429792702690358820908),(1498,9297771570875100463176),(1499,76170185763930494244798588),(1500,972894630990749843),(1501,123708816883881),(1502,9408947493956987895931),(1503,1318920),(1504,572024229395554366),(1505,1144020420103487504),(1506,1148557007496159389),(1507,8523726907),(1508,17114833084),(1509,5839167558),(1510,40136872591401),(1511,9408978994413287415970),(1512,8043748802220925706402),(1513,68725181653069),(1514,32947139699609123953328189),(1515,33551602663459632861003820),(1516,14905446628855839596585),(1517,200118431686700),(1518,571992890025566240),(1519,981902380337037398),(1520,9076798001594171441302),(1521,9408947493957323702462),(1522,50583642480708),(1523,9408947485158948569250),(1524,468430990994645028),(1525,1017926228882399405),(1526,77078356160925530475372706),(1527,62871706577752443885592712),(1528,8560307184677793996933),(1529,122408425186410819356295234),(1530,119688342092277903713206338),(1531,5704515613),(1532,563003286044188704),(1533,563003284902903825),(1534,106115355779234),(1535,32038969451243321189277717),(1536,9261364504478491115668),(1537,16980386011),(1538,959366236432547868),(1539,869298094524833937),(1540,40134926139412),(1541,7859209291242790887558),(1542,968391031363379333),(1543,74357498236005667501834374),(1544,972894630655205523),(1545,7416460411876467294344),(1546,65289669010057028514799751),(1547,591805464962424588981524570308),(1548,69827377872990),(1549,66498484090639526938181777),(1550,1148555360443285679),(1551,140204712829133),(1552,4949492319302013511410096564224164),(1553,1139528367697362984),(1554,68725181661213),(1555,139102986657980),(1556,4021732521227411881988),(1557,269898736994379865885369737277),(1558,574473697957081921931403395206),(1559,56629211316271),(1560,2150190453584585924434242635448324),(1561,3837386691974577856580),(1562,941361730507317316),(1563,35738154803217),(1564,224307687497772),(1565,572010485164662857),(1566,8707908162163903733966),(1567,563017030878896181),(1568,1076486768202145926),(1569,119859250946199),(1570,53332622778385),(1571,436900846606229533),(1572,1013428127551529120),(1573,1035950524204638342),(1574,74356907868128918665052294),(1575,1148544911525945506),(1576,127556503502957),(1577,13758963888),(1578,8302030245798761267240),(1579,4990042282019735149658621567631559),(1580,9297915687712309362728),(1581,990909030104375444),(1582,126457260343401),(1583,972891882211803272),(1584,68725987008541),(1585,882806694182461588),(1586,9334921799940239065116),(1587,135805256892580),(1588,8117553797861740028052),(1589,53332488675408),(1590,20771337597365468639362080463514992672),(1591,6912622633),(1592,1139527816062607517),(1593,134156258173092),(1594,9076770979996407218326),(1595,1013430876733251732),(1596,7859128219301800099880),(1597,1004420378071195782),(1598,1013430876934512785),(1599,2990417),(1600,2150168177918503742550628840783876),(1601,58337607609948269104570513),(1602,10810269458237556883522),(1603,1139528366354661440),(1604,589329584920792348176835461254),(1605,1139540463198052540),(1606,1062977070509400240),(1607,563003285842878496),(1608,563000535318634528),(1609,1013431976446206112),(1610,1013431976379097248),(1611,140204712566941),(1612,16980590653),(1613,22541934690321),(1614,1148545463832068262),(1615,314468809833471633322033012780),(1616,139272),(1617,335889),(1618,9224480049370997866674),(1619,77077323008161510291816582),(1620,9003002018649834406021),(1621,53332488618013),(1622,68725986992195),(1623,1135030266232430748),(1624,6509994013),(1625,6510092308),(1626,1062977069368598703),(1627,140202632265903),(1628,391859351230611484),(1629,8302034751045911183412),(1630,29139004432392),(1631,968391031363133587),(1632,563003285440069692),(1633,1008892084880941089),(1634,1013431976714756297),(1635,12886081569),(1636,1071986467445186736),(1637,1013429776953188487),(1638,6308945982),(1639,9408884439714182586569),(1640,631419546256477264223803900066),(1641,9335151506614537322696),(1642,434205),(1643,1013431976714305681),(1644,8302034753246813757597),(1645,140204511650014),(1646,563017029805056045),(1647,8781695141208057897161),(1648,16980590812),(1649,17114833116),(1650,1148548761964372158),(1651,140202833731774),(1652,53332622835729),(1653,1013428677710028948),(1654,47833655173127),(1655,1564722),(1656,563000534513369133),(1657,139102583685172),(1658,9408879931164470018088),(1659,47834259144711),(1660,8523538497),(1661,9076798002144061571207),(1662,6510272597),(1663,1139540462862344349),(1664,139102516682909),(1665,140200686117036),(1666,1139548158973976733),(1667,7181320242),(1668,32039928803546090068017158),(1669,12684271669),(1670,46732801286149),(1671,103912372183072),(1672,6510092336),(1673,68725181521973),(1674,8560050449808729710601),(1675,604184865207686419244234604676),(1676,127007083225214),(1677,56628070391816),(1678,959356339216719933),(1679,572025878663061569),(1680,14965989458),(1681,22542136016913),(1682,1148557009576632508),(1683,1148557008301646014),(1684,8560262141533687939208),(1685,1040455223679312073),(1686,1139538264241643693),(1687,118211795820692),(1688,954873081829687305),(1689,46733808074805),(1690,140204712976574),(1691,4686036001855420047430),(1692,9408911438763300356128),(1693,140200484135007),(1694,73751596254952032952402068),(1695,572025879535558743),(1696,563003285574426644),(1697,1148555359436914878),(1698,589329584920792344876689965190),(1699,9408852905719019888797),(1700,6510313559),(1701,1139490979067232343),(1702,16912310364),(1703,1013430876934627488),(1704,1013430876733251744),(1705,954875284611965093),(1706,1139538264174731440),(1707,139101979811997),(1708,1148553159809417339),(1709,130857454665837),(1710,16980189347),(1711,5839044627),(1712,56630687899667),(1713,8302034753247216566432),(1714,57181517258799),(1715,139103388901540),(1716,1013431976714739913),(1717,9408839394919600980130),(1718,56630687973449),(1719,1139511872942481555),(1720,311315),(1721,563017029335531597),(1722,139104194527408),(1723,9297861653862831333392),(1724,981897982155816976),(1725,57731273383998),(1726,9408852905719624155286),(1727,1013431975707672733),(1728,1044962115666501694),(1729,9408852908468201922720),(1730,563017029805154349),(1731,119688268305298858082418720),(1732,13758963876),(1733,69826371084375),(1734,8523726935),(1735,745559),(1736,8523726910),(1737,30830486416546749686530052),(1738,252559716987521837668862312452),(1739,16980295843),(1740,609133602681357510002217107588),(1741,68009493737166973990576222),(1742,274853519207743932435632537604),(1743,144294679032498808326202026140991415001134),(1744,1324114368895713286),(1745,72240992499850645983035528),(1746,8781460923787038916660),(1747,1008926177124515936),(1748,552187756411311228135876927621),(1749,262470492037476332790507159556),(1750,563017027993190445),(1751,60480119693350),(1752,60480119693353),(1753,1564725),(1754,1842018981268070406),(1755,116558701961237),(1756,954848886936477746),(1757,972891882211819716),(1758,1139532216055480348),(1759,2576175536713549185944262510354485),(1761,9076811512392852299977),(1762,1648378493358686257),(1763,68725181423645),(1764,3837341644433029365768),(1765,563003286044188737),(1766,8302025743849005637833),(1767,8117526774614708363397),(1768,69826438225958),(1769,163857),(1770,954875284611965077),(1771,563003285440184340),(1772,1040440378728431780),(1773,9999654948),(1774,17114652838),(1775,9076870068535266394247),(1776,12818636841),(1777,10804690952),(1778,6912720937),(1779,46734143561769),(1781,1148555359906750654),(1784,1368191),(1785,490925348289396781),(1786,17614360195764928003663795611616059396),(1787,8523358256),(1789,8302034749398522790045),(1790,2150190453584585937947240675246101),(1791,563003284097843253),(1792,68725987065885),(1793,436895898468458528),(1794,5838544903),(1796,6509797396),(1797,14905541226988472623148),(1798,563017029469773901),(1799,1139540463197888669),(1800,1013431976445870173),(1801,16980345051),(1803,554003234286264358),(1804,6510272577),(1805,2398355985748044619813),(1806,32038674249289998237212676),(1807,563017030140862524),(1808,414377899861377029),(1809,14295834787),(1812,14647097636781151133702),(1813,11073396756),(1814,6510272594),(1815,4899184657),(1816,68725584339004),(1817,1013431976714690720),(1818,532500),(1819,562996688169050163),(1820,572025878461669447),(1821,572025877991931983),(1822,1062963875161890992),(1823,8302030241949530955840),(1824,102266461036706),(1825,117659824807988),(1826,7859258841832868290647),(1827,17114652870),(1828,68726724984891),(1829,9261310487124506099878),(1830,61029808136254),(1831,119688268305299409180672066),(1832,56630687875113),(1834,900812294114770964),(1835,139101711401124),(1836,557138912068617926376649146470),(1837,68726725247027),(1838,9408979023550479835298),(1839,1139532208941039644),(1840,8523669545),(1841,140204511649982),(1843,1044962121438535813),(1844,1112523264218693828),(1845,134156258173124),(1846,810739200848347188),(1847,1148556451766411303),(1848,76473118397796776538341508),(1849,17114652711),(1851,10939777126),(1852,77077323039681759478710324),(1853,1819512527936544812),(1854,51682885386247),(1855,56630687899689),(1856,9298172442926567202940),(1857,1013428677710028960),(1858,1035947774888738918),(1860,74357239914028594649227399),(1862,1139534415614607388),(1863,130857387532464),(1864,9408708777335999340706),(1865,9408708771837098868896),(1866,1148548210060943522),(1867,810727102663262217),(1868,981897982156111924),(1869,13154754729),(1870,572024227046481959),(1871,178283314409033577145766584324),(1872,252559716987521837668862337028),(1873,123615801330887424781459462),(1875,1148541613527916713),(1876,9335034403677772824780),(1878,1013431976714281105),(1880,4899110919),(1881,5132006769542672493382499042590760),(1882,3136216737647807332357),(1883,6308978775),(1884,2535563671855448907461402672087084),(1886,8560226109437797523465),(1887,5704785973),(1888,127557308907693),(1889,262474421489161483201370275844),(1890,9076820523440800456902),(1891,119861063303365),(1892,46733606690845),(1893,307041168638452088749129244700),(1894,74357719596932903822712958),(1895,9335183018066892357672),(1896,1044959371854258309),(1897,68010194884595608055971974),(1900,9408979022452780179613),(1901,53329065574417),(1902,139104999809181),(1903,8486484173537817460935),(1904,981897982156275784),(1905,851279296895164548),(1906,3837287601237500936200),(1907,123157382332449),(1908,1013429776953016372),(1909,1139531663682060445),(1910,9408852905719624179910),(1911,4899479569),(1912,1139521219596877986),(1914,8191327264457341681798),(1915,12080472146),(1916,6308945939),(1917,12415574057),(1918,73753035303652865040760965),(1919,8302034753247149416649),(1920,122106193731489567527477280),(1921,562979093835259945),(1922,4899282964),(1924,70125372315538792245166215),(1925,139103388999849),(1926,40134322061329),(1927,40136536653841),(1928,8301976199304294498320),(1929,1139544861311574212),(1931,4362412049),(1932,68009752068149049088393352),(1933,89620667342869),(1934,140203236253871),(1935,1148557009710751906),(1936,756690505009790997),(1937,9408852910117267865652),(1938,1035913683047981077),(1939,1035951070872674400),(1940,1144040760464621673),(1941,75566055071188231870718099),(1942,140203236516047),(1943,17114652807),(1944,16980344955),(1945,16980435108),(1946,1139531116745236676),(1948,56631157776425),(1949,9335151506612389576872),(1950,6912647209),(1952,900812291363815511),(1953,626469296850763880140341936284),(1954,16980402364),(1955,810733704968315012),(1956,65894242622850078675615876),(1957,140195182403647),(1958,436891499951816733),(1959,17614096561584327188257083269163917359),(1960,35738289037344),(1961,4361203391989789400602839052197981),(1963,963875880353570880),(1964,139103254085719),(1965,1108013067185733795),(1966,127007083225174),(1969,1013431426018992285),(1970,38085258972469627065827366),(1971,9408911458012673679558),(1972,1148557007630540963),(1973,15503483004),(1974,1148557009174143191),(1975,562985691710226461),(1976,8523726913),(1978,3837386678229943779335),(1979,8560248606540583379004),(1980,117108927963239),(1981,9408938474112543907963),(1982,16980148387),(1983,50583239294995),(1984,50583239565331),(1986,563000536660934676),(1987,1139516820946182196),(1988,9002970475858108899356),(1989,6510157865),(1991,8302021240249378316448),(1992,702641815212294177),(1993,1013431426489106595),(1994,459414996452286504),(1995,69827377504309),(1996,1824004582758588422),(1997,8302003224201265709204),(1998,8117540287063797563573),(1999,527425932573040667241065750621),(2000,74357239927539943622721671),(2002,9372080965826292457557),(2004,563003284903239712),(2006,574469468081893935421320233092),(2007,53332153065542),(2008,2068969203677620443952951140073476),(2009,1076479072627450006),(2010,4899209223),(2011,58337681351883070110957725),(2012,59927746158624),(2013,262463237486290336104581316612),(2014,68723033800733),(2015,47833453944865),(2016,20771337532983820851159295846537904132),(2020,572025878663061566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2579618 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb346e0c2531831 0x13412f89d89bd3 0x2e5a12fc621092e 0x18e47334b978afa) (w 0x636304818c9bdb 0x25826f7c6db1f11 0x3d41f649618db6 0x37e62c28eac87db)) (q (w 0x250a568c0f715a1 0x147c6e649438a42 0x381e26a8fa09b9b 0xeda5bdc63b16f5) (w 0x133c7cd43b78a3e 0x12362e0848c9c2b 0x286a712c6d11e75 0x11c411e4a1b8c5e))) (q (q (w 0x12be2e084ae847b 0x55a5ebc64d17ad 0x115472c41578c82 0x1df632f877c9c4f) (w 0x2fa2729c3cf1f5d 0x1b64610462f8c5e 0x30861a68f5097d3 0xae272cc20b1e9d)) (q (w 0x6640ee42b98db2 0x367e72c8d9e83bb 0xfea6c3cb551b0d 0x2d546364ca7994e) (w 0x229431588d098db 0x399625c8b889cb3 0xa4449a8ba71d31 0x24e631488191272)))) (q (q (q (w 0x216a5d3c0011625 0x77c3754e6781c2 0x38414d82d312a6 0x1d145b14e7580b6) (w 0xc2c1d884e10f02 0x1d16072888689c3 0x25fc066866d0595 0xd2c46e466d8252)) (q (w 0x138c72788710697 0x2f2c1e683db1c8e 0x16c31484c50252 0x3a9c50f43db8002) (w 0xf6a50fc80b11ba 0x3346da82c905ae 0x76431987990f6a 0x19b4000860907fe))) (q (q (w 0x17d47688b9f03ba 0xa7c1d8805b0c52 0x26220eec6d9035e 0x2e7c0d78b69141e) (w 0x7744bf43db8bea 0x1dc20eec29f0762 0x39d442e45ad8b5a 0x38342d385ac8cdb)) (q (w 0x216c42b86e511d2 0x26fa2d3c0010252 0x19b472382d9079a 0x16b60ee86091a32) (w 0x7742d68f950b4d 0x16c0ec86330f62 0x32320eec60907fe 0x23f46c445a78cc6))))) (q (q (q (q (w 0xefc29e45ad8cc2 0x20246158be48a7b 0x131421b854f1c62 0x3c1d58e46886f) (w 0x19b65a38019002a 0x19b41f38b0904bd 0x12e402d86290a62 0x14c648d8d1903ba)) (q (w 0x1a6c30f825713b5 0x2174573880c8f63 0x160c3d8867b11ba 0x14f435886d90b5a) (w 0x4a429883bf0cc2 0x12e402d8629098a 0x14c648d81dd0bea 0x20323dac6f715ad))) (q (q (w 0x1ed409488dd1522 0xf247ec91b0a62 0x26fe0b1897f861e 0x21cc0c18f170fdd) (w 0x15cc5848cd90bd6 0x14c43da884511fa 0x77625c81dd1236 0x3362298c34f1af5)) (q (w 0x23f625c85731612 0x23f44068093152d 0x131402d853110e6 0x265c469812911ba) (w 0xf746da48fd83ba 0x21b443584411626 0xf7471b82d287bb 0x131402d886b0c1a)))) (q (q (q (w 0xf764748bcb0902 0x25fa298c53100b5 0x17ac0ac8139069e 0x14c446688050ae6) (w 0x16dc00081dd0972 0x33624bfca9111fa 0x29c44fc4a0f8ae6 0x35ec58987f3068a)) (q (w 0x201c40287f10c5a 0x2a444bf83dd141e 0x14ac0ee84b900b6 0x1fc647e85b70002) (w 0x1b2c1528b9f0441 0x287c36c81af0596 0x20a406680db1cce 0x151c39f85ea92ff))) (q (q (w 0x210c753897f09ca 0x4a43f888d10c5a 0x12e402d8629098a 0x23f42db872103ba) (w 0x21ac316882e8fe3 0x283e32d88d691fb 0x25fc5d34a1f85f6 0x210c48d88dd1d4e)) (q (w 0x4a446a88d10c5a 0x25fe0ee805b0c52 0x2172538c3cd1795 0x14c4070887312a2) (w 0x234c46c880d1626 0x25fc548800103ba 0x2da4070893895af 0x14c41108b130f5a)))))) (q (q (q (q (q (w 0x643bd800f002a 0x3a9c49a8e8508aa 0x43f881dd15ae 0x18a4350866318a6) (w 0xf723bdc4b900b6 0x393c6c343dd8002 0x18cc0bc87991842 0x14c424088cd0fce)) (q (w 0x131402d88e90a0e 0x10dc00081dd07ba 0xa4414983ff12fe 0x38dc76145318ef6) (w 0x183406f80d305a6 0x16c21b8bcb1626 0xe1c39b460d898a 0x18321c3c9350d02))) (q (q (w 0x14c4306c83d107e 0x44bf81dd07fe 0x1836000860c8a63 0x366a319c30f186d) (w 0xf722d8c2910b62 0x77430685b119f2 0x14c44bf83ff086e 0x35fc1c38e8487bb)) (q (w 0xe1e41181851556 0xb8438281bb1d71 0x8844858dad05aa 0x27c41a282590cb6) (w 0x1e2a12cc7370d2e 0x12e41df8d7f02b2 0x1a0412c45318b26 0x23f42988e85126a)))) (q (q (q (w 0x201448d8f29070e 0x2f2c2c984811522 0x1fc425c862911d2 0x39d442a882303b2) (w 0x18b4466897f0002 0x7760ee805b07ba 0x187a12ccc4f1711 0x1b7436189f504ae)) (q (w 0xf760bc837c870f 0x27c425584b50cd9 0x1c84314867b0f6a 0xbc61645318426) (w 0x1a8425a83cb0012 0xa1c3318e9b0356 0x18a4108853118ba 0x16c64f3881a8a63))) (q (q (w 0x336c39b8f1d13e9 0x183639085b10cf6 0x345a336c4ab092d 0x1a5c34f866103de) (w 0x32ec4fc895283df 0x178c2b9819d035e 0xf2c2ec86030bbe 0x19b40f784b5002a)) (q (w 0xbcc39886b10d7a 0x27d40048055009a 0x137412e81d70442 0x209a026c7371206) (w 0x7be14d81290ae6 0x6740d78a111031 0x1bdc3988c670bc7 0x12ac25a80150796))))) (q (q (q (q (w 0x2c243068c5d0c52 0x137402d81dd0a62 0x178c301477b8012 0x198435886bd0796) (w 0x243bd8697088e 0x2c243068c5d0c52 0x77429887210b62 0x3b82223c4dd00b6)) (q (w 0x2622f1ce850c56 0x125c34f82630526 0x4a441340998956 0x7bc79544978536) (w 0x6c440c8451092e 0x178c62e819d035e 0x176224bc05b03ba 0xf2c77e80c5084a))) (q (q (w 0x1af424b86030762 0x178c37b87310d62 0x111c1fd887b0132 0x1cdc4818d03009a) (w 0x16c431484c509fe 0x2c243068c5d0e42 0x16c0ee84dd0a62 0x1ff43158804809b)) (q (w 0x1fec57388708133 0x1314094805b0132 0x180c019814a818b 0x45c2ec86c9006e) (w 0x109617582f30ae6 0xdc3648b490bb1 0x206436c82cb019a 0x18a42628425018a)))) (q (q (q (w 0x2c2430686810bc6 0xbc417582f31a06 0x14c402686830442 0x77439085b109ba) (w 0x3f40a542f180b6 0x3140f78ead0116 0x6c424b88190022 0xbac178819d035e)) (q (w 0x88462e8d0305e6 0x1c842d8868313ea 0x183402686810bc6 0x77426e85311612) (w 0x14942f2408b80b6 0x137427f853b018b 0x39404c41ef83ba 0x7bc2ec857312a6))) (q (q (w 0x20641e585fd0d1e 0x18a40ce81af0362 0x13434085e318ba 0x1afc35e86b10c1a) (w 0x1374298808b15de 0x77439085b11612 0x2461641ef80b6 0x17fc1e5802f0d22)) (q (w 0x1ac435e81ef18ce 0x16c4314808b15de 0x2c243068c5d0e42 0x77402d84dd0a62) (w 0x312017c04d0d06 0x2c2401784b509fe 0x254a026c1dd09ba 0x6740d7881901ca))))))) (q (q (q (q (q (q (w 0x160c23680990c02 0x31740178661009a 0x13742988b090c1a 0xbe0ee805b0c52) (w 0x13645286311085 0xbc2628919114d 0x564708402f83ba 0x100c2c9810b09c6)) (q (w 0x131428388e90812 0x77426e852500b6 0x235a017c02f09fe 0x6840f38229044e) (w 0x235c11689c88117 0xefc71340c5862a 0x18241db80c71a56 0x1b9c29687088343))) (q (q (w 0x8a624a810a83df 0x127470142f197ea 0x1745c58cb2876f 0x155c0be810b00c2) (w 0x41a201c5550a92 0x42c02e84099b6a 0x2243348476884b 0x21940178866888f)) (q (w 0x18dc1e28602892f 0xb9417182d08a5b 0x17d431b893c85cb 0x2bdc56345318dc2) (w 0x33ea29dc6d10cbe 0x3b822a4c6df0b76 0x10f22aac56f0af6 0x106c3d8443d81da)))) (q (q (q (w 0x18740da81af0837 0x39ac63985f50dc2 0x14122f1c6d90c6a 0x22b2211c5070846) (w 0x2c92306c12900da 0x234a348c5850306 0x25ec2dd82fb013e 0x1dee09488b91bf2)) (q (w 0x1dee3bd8d5710d5 0x37e23ccc4950ee5 0x22e43bd8e850b72 0x16d46fc477b8252) (w 0x1dee09488b90ef6 0x1dec456851b0d21 0x1a4403688b88d23 0x22e2348c77b115a))) (q (q (w 0x16e457f460d8c1a 0x25e23f8ce850ef7 0x12c41fc48278b0a 0x110c2f281550a1e) (w 0x29321fcc6c50d76 0xbec19b886b02ce 0x1f9c37888d3104e 0x300c3f88edd0d22)) (q (w 0x212a348c60d0b0a 0x2cfc42a87f181c2 0x1a4428d88ad0b0a 0x120471c46918c1a) (w 0x4ac0968916904f 0x11fc23e8c188257 0x11fe185837e825b 0x6363ff818d1015))))) (q (q (q (q (w 0x212e421806d106d 0xa6c1688adb0565 0x23f662b893a91d3 0x23d22f4c57f0bd1) (w 0x24e631689198382 0xfea484c90917a1 0x3b421fdc0110ea6 0x3643d7885b0c82)) (q (w 0x1b243b1880b07d2 0xfec4cd856f0afe 0x14840668c7719d6 0xfee45f802f1166) (w 0x24f6268856f14cd 0x25fe01783a71165 0xfec4bf80570211 0x36ea1fdc8bf0c12))) (q (q (w 0xfec1e0893d1d02 0x22fc01788b30a42 0x2da44a781fa87f7 0x1fb24bfc2d7035e) (w 0x18444a049e782f6 0xd3c0be833493f3 0xcd644888d510e2 0x2372548c64312fd)) (q (w 0x198c6814ad7932e 0xa445328b0715b7 0xbc67e88c894cb 0x1884027826895cf) (w 0x2372027c63503a6 0x22fc4648e47120a 0x1d4c69785210842 0x1d43d781b701de)))) (q (q (q (w 0x2dec36683a50c52 0x18b4468804d0782 0x192446e40759086 0x14e41538ca50dba) (w 0x3b446058c690f5e 0xf341e085f51052 0x32c4405426989a2 0xd462d85770843)) (q (w 0x9a6134885b036e 0xf9c45f876309a2 0x10cc5da842d0a3a 0x1b3429e8b7b00ea) (w 0x137436b83a50782 0x18b446886310c52 0x1d6421804d097a 0x1a2443882950145))) (q (q (w 0xec4512880b11de 0x14c41f584bd085a 0x17d45ce88dd018e 0x6844648ac90ce2) (w 0x28c0388c0e8147 0x2b9c45f83eb0dc2 0x13431480751166 0x210c31688d10bea)) (q (w 0x1d622488c880e3 0x210c03887ed0972 0x11243f640a3809a 0x1c642180710d13) (w 0x24f429080970ec5 0x14f405180711192 0x2b9c45986d70782 0x18b4468804d0c52)))))) (q (q (q (q (q (w 0x19c459b40719086 0x2e7446e8ac9012f 0x22fc0d088c90bea 0x210c31688d100e2) (w 0x2cdc464404d809a 0x237456481a10ce2 0x164c56940719c8e 0x12a433e825f0372)) (q (w 0x241446440a3947e 0x14f40518763127a 0x22fc57388b30dae 0x1c672388dd00e2) (w 0x2322051c57718b5 0x1d8c49e84d104d2 0x1b5c1d286cd0a7a 0xfbc45f8ae71166))) (q (q (w 0x1c603883eb07ce 0x300212fc63513b5 0x13241d042698d66 0x19f627484e5098e) (w 0xbfa512c3f515b1 0x5dc2d083550fb6 0x168c3cd42ff988e 0x28fe00083048fb7)) (q (w 0x218257bc55b0e09 0x15842524aff8b16 0x3346974b078a9e 0x2092592c1071613) (w 0x14cc2e98917024a 0x37a2092c59d0a96 0xfb469745338b3a 0x1d2a022c84d008a)))) (q (q (q (w 0x3ed408582a300c2 0xfb6424834505a2 0x1cd43718a0b0e09 0x215c2cc844107da) (w 0x20445f382231092 0x217428886df093a 0x175c2e9847d012a 0x2132025c04b02ca)) (q (w 0x12e0b2804b164a 0x16fc52e8f430e29 0x2f144088ae50656 0x217437884dd12b2) (w 0x12e025885b012a 0x1dc424a8ee5082d 0xfb633c87bf0f82 0x1f067418f231975))) (q (q (w 0x1cdc77489f119a1 0x2096408867b0f6a 0x2e0a4acc17d169d 0x2efc3e04ae582c2) (w 0x1f0604a851b10ba 0xa0a592c3cf1751 0xe3c2f54283851a 0xe3e35b88fc851b)) (q (w 0x269247ecf990eed 0x2cde3648723005a 0x2d262ab84c509c5 0x30e25bdcd5f000d) (w 0x19744044b8b826a 0x235a5cec7bd0882 0x1b5c6394ba79f72 0x2e863188ba09753))))) (q (q (q (q (w 0x12925dac4bf0bcd 0x5dc3ad4bbf825a 0x1b44518417785fe 0x28c602c874285ff) (w 0x3a625f2c55f1955 0x300633d87b510f6 0x2d32337c66f1879 0x12c4238c0f82fa)) (q (w 0x1f0603587c110a6 0x14462dd851110a5 0x214a615c7210185 0x30b62c985bb1b96) (w 0x872412c6351049 0x2b7210ec7210b8e 0x8a43cd4add8b0a 0x385c3824229965e))) (q (q (w 0xdf432e82450492 0x2eb4648895b06a6 0x8a261bc7970f76 0x8a659683b71482) (w 0x21446798aed10b5 0x31b42eb4aed812a 0x315e2af83111873 0x29765bc8b9514b9)) (q (w 0x1c12636caaf1d85 0x31ce2ad85cf08ba 0x59438f8ef918d9 0x5941144c6d8b3e) (w 0x9de13582768453 0x87a646c3b30fd5 0x389442a83630b4a 0x213c615885d12aa)))) (q (q (q (w 0x25c34e421f905a 0x87c245865f1546 0x213c615885d1022 0x12746464097905a) (w 0x165c4248a0a843f 0x155c42b80d70b42 0x275416840d7909e 0x2e4c6b981710d5a)) (q (w 0x35c11786e510ae 0x1b943848705045e 0x27ea06bc84f0aae 0x213c615885d012e) (w 0x391a04bc853105a 0x347c42a885d14e2 0x33cc4a38ae70c5a 0x27ee416884f10a2))) (q (q (w 0x18c442a8a291099 0x3d92538c82d0c5a 0xd3424186a71b0a 0x36bc16a893905a6) (w 0x213c2ab884710ae 0x21340ea88550382 0x29c4427882d185a 0x75642389fb10ba)) (q (w 0x2e2a200c40112b1 0x1a8c61787051b0a 0x138c20086170d56 0x2dfc42b81c114a2) (w 0x39aa200c84f0aae 0x1cec35986e313fa 0x18d42fa89db04ba 0x213c2718e6d0762)))))))) (q (q (q (q (q (q (q (w 0x294642e88550cf6 0x1edc167834d0e8d 0xed61da8bdb118e 0x17d47238c350f61) (w 0x196c1da867b0c6a 0x1a9426487051b0a 0x100442a8a510d5a 0x1b7c6168a7103aa)) (q (w 0x27ec424885710ba 0x20b4427855716fe 0xbc206bc0d7108e 0x5f4376821f1646) (w 0x2134318884910ae 0x5dc1a8885b0312 0x2134427884910ae 0x5de416885b0312))) (q (q (w 0x21743788c9911bd 0x211c06b885b02ee 0x7b204bc853012e 0x1c9a010c021004e) (w 0x21d470280631df2 0x18e1e78b250b36 0x225a06bc59f10a1 0x35c28483cd1c8e)) (q (w 0x12c428885d07fe 0x122c20f8b3281af 0x391c6278b89036e 0x190440886cd074a) (w 0x378469d8dae82ef 0x21540eac1c115a6 0x35c426882d02ee 0x35e025885110ba)))) (q (q (q (w 0xf3442a81b90ecd 0x167c2848f3915a6 0x214c06b809682ef 0x7b670c885081af) (w 0x20b442980970f82 0x87e42680d7108e 0x1140668b350fe9 0x87c0f683ff1a5e)) (q (w 0x214c04b80d7108e 0x130c35c8854808b 0x21443728e3b1162 0x22c3a540d7812a) (w 0x26bc22081c1042e 0x14cc42480d7193e 0x31cc1668ef91a7e 0x4941e086e50b3a))) (q (q (w 0x215c04a88511a3e 0x126c031408b905a 0x22c4268297135e 0x14cc69f812518e6) (w 0x1b944288d1f0b3a 0x212442b8045012a 0x25c26e882d10a6 0x1b7c2888a5c808b)) (q (w 0x33cc04a80bf10ba 0x5dc42e40639022 0x18c4426817510a2 0x18c42d8045105a) (w 0x140a045c09710a6 0x1ae42ce86bf0986 0xf042fa88510116 0x18c40ba8855109a))))) (q (q (q (q (w 0x216c02286290c5a 0x214c416809700c6 0x1b742fa8ab8808b 0xf6442688550c7e) (w 0x1142cd8509079e 0x18e4298b5b10ba 0x1e5c3b68c6d0ddd 0x10435284cb18e6)) (q (w 0x2b4c66685090a0a 0x1140ec884910ae 0x33cc42d885300c6 0x116429859f09fe) (w 0x215c0c482291099 0x2144025884f1092 0x216a031c853008a 0x12c427806316de))) (q (q (w 0x22e022885110a6 0x624426849b0805 0x174c2ea8bf910b6 0x25e0be884910ae) (w 0x25c42780bf0ba5 0x214c045884702fa 0x36d2045c04510a2 0x1665b6810b00b2)) (q (w 0x41c2cc82290882 0x3b9c5c98b4f08fa 0x12c031884f10b6 0x214c42488570a82) (w 0x116045804510a2 0x12e148863d1711 0x276a031caed108d 0x18d42fa8bd70486)))) (q (q (q (w 0x24cc33884850602 0x1b945758dad059a 0x211c1a8884910ae 0xbc42888550dc2) (w 0x22e0228063109e 0x2b7404bce2512a9 0x11442a808b10b6 0x22e4238063109e)) (q (w 0xa843a3875f034d 0x268c112826d0d5a 0x22c0e0862f1a36 0x18c427885700d6) (w 0x3792045c847105a 0x3b1466f40bf86a2 0x215437083eb0c76 0x2bac4f18671017e))) (q (q (w 0x21340c4851f10b6 0x213c01788510116 0x211c022835100c6 0x33344284063905a) (w 0x209402285930b76 0xd3c031885d008a 0x7045234063908e 0x20b403188550117)) (q (w 0x8740224063908e 0x26fc09c40bf8dbe 0x2044577834501af 0x1142dd884910ae) (w 0x75a092c8470dbe 0x7ec1018175808e 0x5de14386430356 0x1a0c03182db024a)))))) (q (q (q (q (q (w 0x1e0c42640bf817e 0x39e2092c85110aa 0x148460b8d69077a 0x30409284b90c8e) (w 0x2fc428802f109e 0x11403188470d02 0x9ac1ee87d6817f 0x18c092856b1652)) (q (w 0x211c05f8045069e 0x3ba4321869e824b 0x1cc437c86f71c82 0x2fc09285bb0dbe) (w 0x2fe03180451022 0x19cc4f287751d71 0x2bac32d8dad0cea 0x190c6d286990dca))) (q (q (w 0x2154031884910ae 0x2fc42e884f06a2 0x5e43eb4125908e 0x18c1358293136a) (w 0x25409281a7908e 0x3c2092c0bf10ba 0x33cc42d8aeb1c9a 0x19c47b841ed90a2)) (q (w 0x21741a881ed024a 0x2fe4238855017e 0x2540d38d550ef9 0x18f4022818919e6) (w 0xb52092c063017e 0x26ba0d3cbd7049e 0x8245bf85610a9e 0x36b41668485034e)))) (q (q (q (w 0x214404a884f15d6 0x49442d86e51b02 0x211c424885706a2 0x18c05f863d0c12) (w 0xb642de8c00824b 0x2fc31e812510ba 0x18e022881100c6 0x2fe42a881912e9)) (q (w 0x1f5c092c0671941 0x3b020d3c045097e 0x20446b581ed8516 0x18c022885d0b76) (w 0x1fd46e18ade8413 0x6140c380c1020e 0x4c457c84cf02b2 0x217402286df0a36))) (q (q (w 0x23c09381528263 0x3c41e6866d0e16 0xd1432d815b05da 0x1cc439b869d0dc6) (w 0x1a042de87f515c2 0x151c24580c10afe 0x23e02280631022 0x5640c38e970215)) (q (w 0x16f477f85eb109a 0x49e02280630956 0x2fc03582d91059 0x1144088d69109a) (w 0x115c7618e6c82a7 0x141474c81b90996 0x16dc77c8ad30a12 0x42c55781530b26))))) (q (q (q (q (w 0x23c093804510ae 0x4c44288cf310b6 0x25c20a9c85d00c6 0x1a74025866905ba) (w 0x1ed433d8ee91d32 0x5646a880bf189e 0x49c022881102a6 0x2144679885b011e)) (q (w 0x12e42e80630262 0x35a44a18b011cf1 0x23e02280bf0a42 0x2fc2b58de11059) (w 0x16f439b83670516 0x215404780c10d02 0x12c35886bf0dba 0x18c408813110a2))) (q (q (w 0x822025c85d008a 0xbc428848b0c86 0x18c42780c3105a 0x17aa047c04b008a) (w 0x69c05fccd91476 0x16ec0478cc5109a 0x12c427802f10a2 0x12e022806310ba)) (q (w 0x23e02280bf00c5 0x19c40748a9f0fe9 0x216c39786651aae 0xd8c16882cd0d4e) (w 0x213c047859308d2 0x12c0318045012a 0x1092047c04b1c86 0x215c1d9844102c2)))) (q (q (q (w 0x25472140bf9092 0x209c05f884f0183 0x106420b8e1310b6 0x3ba43eb852b00ce) (w 0x21340478499097e 0x251a047c04b008a 0x1c040228cc51ad2 0x12c047818910b6)) (q (w 0x2fe4cb804a811f 0x30e2c984a10095 0xa445dd84691c85 0x30c4268631105a) (w 0x23c025804500c6 0x3a6721804a8187 0xd8c51e856715d5 0x254370877d10b6))) (q (q (w 0x20b41488bbb01d2 0x213440c86310bea 0x18a4025804500c6 0x33144284063811e) (w 0x1140618063017e 0x19c46ad89e4808b 0x216c1b1864115d6 0x122c2a3804b0312)) (q (w 0x7244d74063808a 0x16ac27183b30742 0x1ca412786ad0b66 0x28f459182d10e56) (w 0x212442b83631216 0x213402285470096 0x19f2022c84f00c6 0x30402240639d62))))))) (q (q (q (q (q (q (w 0x15fc49140458096 0x23e28f89088097 0x139a04acdd115a5 0x277c40040bf9376) (w 0x11ac04640c1916e 0x11c41318b0b0166 0x1c5a046ca1d065a 0x2a8c29740b3864a)) (q (w 0x1cdc238869c8187 0x2f7c2de86810956 0x197c56385710b02 0x3a6378881f19c2) (w 0x38ca093c3591be9 0x2af463d41318b7a 0x313c7238f2f1732 0x17d412f41538cf6))) (q (q (w 0x346a0c4c6dd0cf6 0x69e13582951486 0x22e2104ca1d0089 0x85e41c81891bca) (w 0xbec19b89cb110d 0xd1458688b8843b 0x2554645839919a6 0x1b4432f8aa30186)) (q (w 0x87e41c821d103e 0xcc412fc57d12a9 0xa5e69a88b884c7 0xb6625c863b04b1) (w 0x112178c1251135 0x12e44de432596d2 0x15c42c08bde876b 0xf76198804487b3)))) (q (q (q (w 0x117c504421d843a 0x11452c888687d7 0xbec40f8a1d0646 0x16dc2de8bde8803) (w 0x159406d8f848807 0x2374360873a88bf 0x2a1416482690ce2 0x3341a28593093e)) (q (w 0x26b46b688f707a6 0x15c45288d10212 0x25fc0fc86450c72 0x2da44a781af05ae) (w 0x7343d742699052 0xb2457d8aa101de 0x6e41698299058a 0xb5c03686db04d2))) (q (q (w 0x22343d74269835e 0x2b444bf8203008e 0x2da44a782690c52 0xb5c0368829035e) (w 0x11a62a3845284d3 0x202a235c0ef176d 0x122e06680f505da 0x15c58580310119)) (q (w 0x20a4651810b0fda 0x56c1c28aa1065e 0x1b6c16382c9170e 0x23626d848b1086) (w 0x2b4431a8c6f11a1 0x122e14c82a70f5e 0x18dc038449f94f6 0x2b4c2808e2c80e3))))) (q (q (q (q (w 0x2344250c1c11ca2 0x34bc46488bf00e2 0x13264218bb90a42 0x1ac085815b170d) (w 0x127c3d784c9114a 0x11ac421848b058e 0x3a2400a448b8db6 0x15c1d3449f9c0e)) (q (w 0x25ac405815b0216 0x67429382c88993 0x234426488a50c5e 0x210c36d86c10dc2) (w 0xbd2264c96b1016 0x202c264849f0a4e 0x122c36d851b12d6 0x382440544c9899e))) (q (q (w 0x136e46480cd01ea 0x7a446881b91449 0x1ac161819d0c5e 0x2e1c0b88b4c89c7) (w 0x136c69788a509c6 0x13442184c91192 0x1284464448b8916 0x132603888d08943)) (q (w 0x5c45a688a50942 0x132226dc8431192 0x122c45f84db07f6 0x122c09f88a48917) (w 0x2ff41c9413f9086 0x70426443939052 0x1fb4452806503d2 0xe4c0ac8181169a)))) (q (q (q (w 0xb1c16182a5033a 0x4fc5c3880b01ea 0x13442186db011a 0x60465187ec811b) (w 0x1d603a87ec827f 0x2e1c03a82950731 0x1d6421880b027e 0x4fe2fa8635173d)) (q (w 0x5943968aaf111d 0x13744648075068a 0x1d64218891055a 0xb2c11c8367156d) (w 0x20a466682d10532 0x53436d8345117e 0x25ac0c280f50afe 0x37ec43f87ae8727))) (q (q (w 0x265c45f41138226 0x122e405807512d6 0x21c13f80a90225 0xe6465187ed0106) (w 0x51c414848b11ba 0x61407a857f029a 0x2e1c40580750726 0x146c7c740759086)) (q (w 0x2d3403888a48107 0xfec25040719086 0x2a645f8e7f114a 0x2d340838b091149) (w 0x2a403888d08227 0x1d4421815b0226 0xcb4144839880e3 0x2a66768b4480eb)))))) (q (q (q (q (q (w 0xdfa089c5591165 0x1214505427f82fa 0x2d02144c2cd0e52 0x3a821c9c6d71202) (w 0xa8c7dd43fb86be 0x2c6c65487ac8917 0x2b9c45944a18db6 0x3a5435044c9917e)) (q (w 0x136e14a84bd0732 0x952271c9971151 0x93433a81c71686 0x31cc636424d86c2) (w 0x95628286a50996 0x17a2280c30316b9 0x92c7654503830a 0x144616982d105ca))) (q (q (w 0x30a2230c4611851 0x254c50c84e9004e 0x15ec1de85148a4f 0xfa61f484288a2b) (w 0xbe2299c17117ed 0xbe61108d0313ea 0x4cc18b855f14bd 0xfc6368d928a83)) (q (w 0x1c7c2ea879108f6 0x2abc085859f191e 0xfac614456782ca 0x1c1450084e90346) (w 0x155c35686a519e2 0xc5c46b41a39bae 0x20dc65187e08bd3 0x14d42f74637805e)))) (q (q (q (w 0x384500463d8bda 0x230401788b48c7f 0x1ae63388d8c8cdb 0x77640e81dd103d) (w 0x1b06400802f0ffd 0x1b3645c802f1159 0x18dc41c8ca30fc5 0x1bb614a8f188c6f)) (q (w 0x19720d1c0e10345 0x128e22e84a318fe 0x22fc26482690119 0x155c2af87fe811b) (w 0x1bbe32d89e484d3 0x22da380c54718b5 0x25f4780470b9eb2 0x136400c472786aa))) (q (q (w 0x13862708a2289b3 0x2d02397c0e11a81 0x19be4fa86f70cde 0x4d23afc6a7187d) (w 0x1d7c1594767861e 0x1db67c588a48ebf 0x226a3bec0d91015 0x2b9a3d8c8a503fe)) (q (w 0x221a3e0c1291a82 0x3bc16547d78616 0x17c1d247f5854e 0x16562ca8eb69023) (w 0x29821eac3d50a11 0x13862ab830b09c2 0x4168848b05a9 0x1a1e3438ce48917))))) (q (q (q (q (w 0x76a40cc34f10d1 0x3f020edc30b0536 0x2a3a412c001062a 0x2092416ca931d22) (w 0x29da412c0d501ce 0x332c3ee484789a2 0x3d22258c4b1094e 0x192429147dd801e)) (q (w 0xf341d587cb0f86 0x20bc20288429093 0x21363798ea8880b 0x213e432812910cd) (w 0x10223eec0150fb9 0x42a204c0011696 0xaa426c48519a62 0x13660dc8c9c8553))) (q (q (w 0x3c123aac34f0ea9 0x1c1a429c00117fe 0x37cc3834855862e 0x3c0c4294857862a) (w 0x2ffc44348538536 0x216e14d80011e06 0x13da42ec163105d 0x1bcc2ba86d307c6)) (q (w 0x21d6197804487c7 0x1c6a43fc5bf0b51 0x22362a3855918ca 0x26e2447c59f1075) (w 0x1b7c2e088f30922 0x13cc2df8ec6912f 0x133c44b87570f9a 0x1b436988390dbe)))) (q (q (q (w 0x157c1604897901e 0x150442148f39086 0x3fc0d987f49213 0x14e439a8367065a) (w 0x11463c843b09ee 0x171c40786d71212 0x144c67d88970246 0x225c47984cf0dbe)) (q (w 0x318441c4539908a 0x211444b88430a72 0x14e429988368a73 0x225e79081068a73) (w 0x14cc41c8c611095 0x41c57e810a91e7 0x38042eb847d0b32 0x3d3441f88310abe))) (q (q (w 0x151c58b490982e2 0x11424a89370f36 0x41c66a810b019e 0x3d3448488431482) (w 0x23cc28e883502e2 0x20c429c8533106e 0x16a229cc845107e 0x308c2c68579172a)) (q (w 0x35aa2c6c7c7178a 0x2c723e3c80f0cc6 0x1b640d982410276 0x35ac022828b0666) (w 0xd1426a8545101e 0x1f1c36f86f70e6a 0x1cd41a284fd0fe6 0x1e6a2a2c6df0dee))))))))) (q (q (q (q (q (q (q (q (w 0x2cbc2d18b6d1462 0x2fe45a78229165a 0x2dcc2c747c782ca 0x53441b8c430302) (w 0x2abc06687c70296 0x20fc418810b020e 0x1b7c2c6884302ca 0xccc0448457042a)) (q (w 0x24d22c7c80f1ad6 0x23ce6b5828b0c82 0x52c0a480cd0e7d 0x12243b041499886) (w 0x2142e187d48913 0x20d424485190292 0x16a4340890311e6 0x85436f85450b1e))) (q (q (w 0x35ac14587f30666 0x1b8c4fe4149901e 0x121a244c7310d3a 0x2442d1849b07a2) (w 0x38a40c78773173a 0x6cc0228953053a 0x18641208837033a 0x115c33480890b12)) (q (w 0x19ec2d4883d18ba 0x14dc24486710d02 0x210c41f8831106a 0x2462a382230dbe) (w 0xa2c3408c530b51 0x210c29b8488853b 0x24414e85470dbe 0x35ac14583330b1a)))) (q (q (q (w 0x2abc3e34091901e 0xa760b2810b1726 0x5240488577106e 0x1634421883f1062) (w 0xa545f740918fe6 0x147412841498302 0x12640a48a35106a 0x15c08385d5019a)) (q (w 0x59414e810b106e 0x164c2e085bf0b52 0x210c41f88310122 0xf22048c7f30b1a) (w 0x23c402243c981e6 0x112243c2fb065e 0x14e404845379f3e 0x3d040e54091908a))) (q (q (w 0x72e41f8831106a 0x31cc0e583ff0acd 0x2b4c16886a506be 0x39f428285950a12) (w 0x20fc2cf8ef9121e 0x24441c858d1086 0x24642285390fe6 0x4220e5cef90acd)) (q (w 0xb7229cc06101ba 0xcbe1cc839b065e 0x17bc2a2c5bd18a9 0x244c41e45678bda) (w 0x163e09287d48b1b 0x37740c4825d02a5 0x18d412c415398ba 0x211441a858f097e))))) (q (q (q (q (w 0x1634048883b101e 0x203c28d883902a6 0x20d442280911076 0x31f42a285ec82a7) (w 0x24441d84bf030e 0x20d40a9858f108a 0x966092883482a7 0x1d603a82dd0735)) (q (w 0xb760e381c911f9 0xb740dc8ddd1079 0xb5435682a109ca 0x151c03a834505a2) (w 0x9643ea818719ae 0xa2c111883f1062 0x20e42dd880f1ad6 0x54c4228837005e))) (q (q (w 0x159a03ac0911076 0x263441c41538a42 0x12e40a98837005e 0x6140ac889682a7) (w 0x20ec422807502a6 0x2b2c02242598122 0x13f4083823b05bb 0xe2c1c283890d3a)) (q (w 0x339c340834506ce 0x16a21b3c1590972 0x31546b485b70a2a 0x96441b852106ce) (w 0x20ec03a815302b2 0x1d640788450122 0x24603a89971071 0x17bc759859318b1)))) (q (q (q (w 0x12e428f83630bda 0x299a0a9c0750122 0x20da12cc4cf18aa 0x564048825917ee) (w 0x54e0a981850fe6 0x56444b8081106d 0x147c0a98ab3030a 0x243403a41538122)) (q (w 0x243441d42599076 0x256a0a9c07502a6 0xd940a7812d06ee 0x174c2e78c73045e) (w 0x1b944f282cd0e12 0x53e2d2835d0aae 0x31721aec5a500e9 0x16c41c4367818e))) (q (q (w 0x2f544f24377906e 0x1b942ab8d371c3e 0x19da1c2c5a10b2e 0x126c2e487710f7e) (w 0xe2e5d38e0a8713 0x2e545bc8c1f10fd 0x2d5a28ac6df101e 0x72a2a2c1350e92)) (q (w 0x367c4ac41cb8b3e 0x20c469788371726 0x168c2cc8835107e 0x2eb441f81cb1072) (w 0x5f4417456782c6 0x18ec732458d82a6 0x20bc20288e08b93 0x25ac02246198fe6)))))) (q (q (q (q (q (w 0x1d261a780d68cef 0x261a07ac0f50089 0x221c0224771896a 0x3c8438d82fb0662) (w 0xcc66ab85810cca 0x38cc22081590849 0x19f42a385630aa2 0x20c43f98f211d62)) (q (w 0x33622a8c479107e 0x16e425585510b0a 0x46c3994551906a 0xc2c530411b8d06) (w 0x11342df80ea8ac7 0xa9e153804481d7 0x24023e3c54b0ba5 0x1b4457487f8dae))) (q (q (w 0x8944c7489791aa 0xc1c7dc837f187e 0x7f415f820091c3 0xafe19c80448403) (w 0x1120d4c1a90089 0xb2402242c5858a 0xb1e16380448593 0x112190c3210089)) (q (w 0xb2c022432d865a 0xb0e16180448597 0x3f207cc2ad01f1 0x1b6402240fd855a) (w 0x3be07780448673 0x11215ec2bd0089 0x1b5402240f781ee 0x1b6636d80448dab)))) (q (q (q (w 0x11216bc2d70089 0xc9c02242a5854a 0xca61948044864f 0x1120d7c1af0089) (w 0x6d402241b38366 0xb6e15682da836b 0x1120dbc2ad036d 0x2bd4022433d867a)) (q (w 0x23ce55f80448db7 0x1123e9c7d30089 0x2b3c02248fd9386 0x242658f80449203) (w 0x112430c8610089 0x2474022490f96ce 0x248e49b8044923b 0x11249bcb870089))) (q (q (w 0x2fb40224943980a 0x253e5558044928f 0x1124b5cbcf0089 0x25a4022405380a6) (w 0x25c664b804492d3 0x1c8a10dc2ad0435 0x30340224723855a 0x25fe59f804492eb)) (q (w 0x1124c7cc0b0089 0x304c02249a39b9e 0xa7e14f8044935b 0x1124dccc630089) (w 0x1e5402249bb9d26 0x25464a880448f2b 0x112444c8890089 0x31c4022495f92be))))) (q (q (q (q (w 0x26fe1568e70937b 0x1124e1cd2d0089 0x3b4402249e39ade 0x27ee785804493eb) (w 0x1120f9c1f30089 0x2fa4022415782ae 0xd061a080449403 0x1120ffc2ad03fd)) (q (w 0xab428542b98572 0xcee19d80448a17 0x112504cad10089 0x34f40224a1d9ea6) (w 0x28c66f78044944b 0x51251dc2ad1e8d 0x3e740224145855a 0x29461568ee29487))) (q (q (w 0x1124c4c9890089 0x25840224a599822 0x2976634804492c3 0x1122d6c2ad0b59) (w 0x2fac02243db87b6 0x29c61568ef694bf 0x13e253bcb9f0089 0xab41e144f9855a)) (q (w 0x25e15680968787 0x1122f1c5e30089 0xab459b4a7b95fe 0x12862508044950b) (w 0x112046c08d0089 0x11ac02247f58fea 0x2a3e1568fac88d7 0x112156c2ad0f61)))) (q (q (q (w 0x98c022407180e2 0x4fe09f804484c7 0x1123d8ca910089 0x804022482d905a) (w 0x139c3568a2a808b 0x134c5ba83ac8403 0x60443b88669457 0x19c46f0873690ef)) (q (w 0x16ec0e0862d1b5e 0x62445c4a91915a 0x353c42687189527 0x2a7e40f80c2909b) (w 0x226c550c0db00c5 0x151c45488bb153e 0xf6423c85850d82 0x14b62fa852c953f))) (q (q (w 0x2aae6c188830cd9 0xbec4bc8c271d51 0x22a454f8aab11e2 0x25e41ee895492f3) (w 0x43c4264979953e 0x43e36a83dd0a4a 0x1b02292ca9f12a9 0x149417d83370e8a)) (q (w 0x22a454f8979021e 0x61427686c0821f 0x22a2087c8a9021e 0x14960c286c109da) (w 0xe641478dd30fc5 0x23c407082fb19de 0xa3e45485250536 0x1ab461289510d81))))))) (q (q (q (q (q (q (w 0x132414788a905a2 0x26ec3368363021e 0xa3e40f8525051e 0xd8c16685931ac5) (w 0x149408784c90a8e 0x21f445d8a0a8e8b 0x1ca42428709045e 0x16ac3a289e50dca)) (q (w 0x1d1608784c9059a 0x1b943a28b311ae5 0xd8c08784c91152 0x4b441384168e8b) (w 0x1ab40718a96825b 0x13f4168848b16a6 0xdbc0dd820f0f0a 0x22a408784c91176))) (q (q (w 0x8bc172828f1072 0x242c38240e385aa 0x38e08784c901c6 0x88c6818c4f0731) (w 0x22e427e82e516a6 0x22ec1b781c10376 0xa3c41c8525103e 0x159417d87450cda)) (q (w 0x22a408784c901c6 0xb641fb40e385aa 0x8fc3a5844108f2 0x7042a785611172) (w 0xb5438482a3037e 0x22ec071890b05a2 0x43c264887d103e 0x19b414788391152)))) (q (q (q (w 0x313c45c40e38e8a 0x18da107c81f0382 0x1b0443a863796ca 0x22a408784c90aca) (w 0x1e160718345051e 0xb4c0e08e631171 0x1e1438486a70dc6 0xa3c41c810f0992)) (q (w 0x38c1a287450cda 0x64c26f86ae8f0b 0x704374818f0e12 0x3c0c16988c7037e) (w 0xa6c44380e701aa 0x132443e88bb0f0a 0xa3c41c88a9021e 0xa3c1078838831f))) (q (q (w 0xd140c782fb0732 0x1d14336852501c6 0x309431b86c08327 0xbec0c982d30d5a) (w 0x22a408784c9031e 0x38e0718345051e 0x43e0738eb5056d 0x15ac4cc82611449)) (q (w 0x226c02b80cd0db2 0x38bc085810719aa 0x1f8c4008291103e 0x38c0ac8187030a) (w 0x230444187b0831f 0xe74200836904ba 0xa4440f818f0736 0x63c6d982d6831f))))) (q (q (q (q (w 0x63c27e82d68327 0x2eec201420f9072 0x22e2147c291196e 0xd6c32d8c311752) (w 0xa3c46080c511ae 0x3442008243041e 0x221c45f819d0046 0xe6417d821d1392)) (q (w 0x38c43e88bb0326 0x63c16b829b0522 0x272c08340c59072 0x3140c9c159030a) (w 0x31641c818f05ae 0xb441ac8bff11d1 0x64c10f88bf1e06 0x21f445d829b0f46))) (q (q (w 0x18020c7c0c503b2 0x64e33086a108ca 0x83e37c82a50d9d 0xb2a10ec2fb0595) (w 0x2ba210fc2a5064e 0xa3e28d84cf0dae 0x3662193c6df17c1 0x26dc08e80bd19f6)) (q (w 0x29cc2dd86df099e 0xc043b3435b8a36 0x71c00f8e1c89bf 0x149614d82d3056a) (w 0x15ae2db85731d59 0x145a31bcc1518e9 0x15ec2b78019197e 0x398462a46af83c2)))) (q (q (q (w 0x3bb42148b470c8e 0x3e4c00783ab0752 0x12e40408e27002a 0x7842b7857b0d5e) (w 0x2a920f0c51f099e 0x18441508d370a8a 0x2bac33a82d505a2 0x14222a2c62b059a)) (q (w 0x36ba357cad30ed2 0x1aba04ac1c1012a 0x3bc2357cd810e4a 0x22ca392c3dd103a) (w 0x5223a2c81d1e3e 0x9a444c87e10966 0x174c02b806b00ca 0x2ce43a281650216))) (q (q (w 0x16ec2df85c11156 0x1b7c40e8d6b0b26 0x16fc3984745916a 0xb2a3b3c6df0dee) (w 0x14ec23686c71baa 0xf744aa8ac71de2 0x22bc3a4453b8672 0x2b9a3c2c8790ed3)) (q (w 0x76467a47a38252 0x1ec444188728f63 0x2a642da83928f63 0x2d021c9c4cf0a36) (w 0x2e82426c57b0ade 0x42c0ac85e70932 0x12843d8882f00d6 0x23fc67d83cd109a)))))) (q (q (q (q (q (w 0x78454c88630726 0xe4e37084cf0a36 0x128650c8b210a4d 0xefc33086410bf9) (w 0x179e11d81b68a4f 0x18023d8c4630cb9 0xe52322c645035e 0x28e4219484d8502)) (q (w 0xa6416448e98c82 0x6b41a489c892a3 0x11c434c40e781ce 0x18b454944719492) (w 0x57440049799072 0x59e0b387e29333 0x81610287b11735 0x3345ef85770469))) (q (q (w 0xbc408388a918a6 0x6143f188b7053a 0x22fc099880110ee 0x10041cc8bc902b2) (w 0xa6c43e88bb19de 0xc940bb8220846b 0x19ec341823505ae 0x219c148881f0d02)) (q (w 0x22dc6818d3882ef 0x1a7c06286630932 0xa440ec86430d32 0x8d640f89bb02b2) (w 0x1a7c3f1849919d1 0x28ca178c6471652 0x164c34f83258932 0x164c19244018e6e)))) (q (q (q (w 0x33bc3218400864b 0x31445b82350536 0x219c0ec829102ee 0x19045a6889a82ef) (w 0xcbc40042359072 0x2b6c11a815902e2 0x100a11ac69f0d3a 0x22dc34e87370cc2)) (q (w 0x8d634e8adb046a 0xc9445b84b50805 0xda410b43258e6e 0x22e210bc325068a) (w 0x20e440f8c4f034e 0x69c10b8234834f 0x22e44bc8db0834f 0x69c338867b0d06))) (q (q (w 0x5de43381771072 0x175a0d3c4670b21 0x197c61e421782d2 0x1f4211ac5910c16) (w 0x32f43f643259252 0x200c65e87e4865f 0x15c2a0832e8803 0x8d42ba8401064a)) (q (w 0x119c25c84bd0952 0x10bc21480570932 0xc962a386410782 0x16442688ddb1335) (w 0xff41d2853d033a 0x1b5c27f806d195e 0x432197c5c7064a 0x1f42200c5d7133a))))) (q (q (q (q (w 0x10040ac817b09b6 0x1fdc17d8469101a 0x36f44058b5114c2 0x151c32083c11c46) (w 0x100e69780cd0102 0xf0459e8f350469 0x1002040c0810c82 0x334201846982e2)) (q (w 0x151c32083c11a5e 0x272c23488008807 0x19041e0832f0806 0x15f4385432f8a8e) (w 0xe940ce8fbc8807 0x23244018caf07fa 0xff61978403064a 0x1a7a201ccc70219))) (q (q (w 0x6dc00c81f50922 0x266c016823b01f2 0x1af435f8c670bfa 0x12e432083c10dae) (w 0x11a61d3857b127a 0x61c4cd802b00f5 0x312c1da85ed150a 0xe9c25c86410782)) (q (w 0xb400c83aa876b 0x388c2fa83a516ee 0x15c03c84028923 0x17b4055869e8807) (w 0x1d4c066840300f6 0x305c6258e230756 0xed41e086410972 0x24f42bd84690922)))) (q (q (q (w 0x2ae19283fd074e 0x1dc0158a851335 0xe9c05580778782 0x2152055c64107fa) (w 0x232c2fe86e50cb6 0x1b5c5b989150d7a 0xc960f084cf0782 0x314c11881f5036d)) (q (w 0xc9429a85911b12 0x34bc32080771476 0x78440180811192 0xc920fac32f0156) (w 0x232a192cd2f017a 0x196c34787670bd2 0xc9422880350c02 0x7d421981a70a6a))) (q (q (w 0x78404088c91006 0x388c19780ab1a5e 0x164201ac6410782 0x1b240398527074e) (w 0x13e44cd8475151e 0x1b5c01a80090786 0x3e2004c6410782 0x13d436484d317e2)) (q (w 0xf0436b800909e6 0x34a400a40098c82 0x1c8c1d6852700e6 0x298c21e86c909a2) (w 0xf0436b8e2309e6 0x2ba01ac0090c82 0x1f7439183ad0952 0x19041e08e2309a6)))))))) (q (q (q (q (q (q (w 0x5425483e88103 0x1f3c0bd84008157 0xeac3e58429097a 0x2044cd80cd01da) (w 0x2ac2bf85471c46 0x2401a85890aee 0x23a2057c3c10c82 0xd42bb80af00ee)) (q (w 0x2632083c10012 0x1f7405589f50895 0x9444cd88470d92 0x190436b8e2301ea) (w 0xd61e0800914b2 0x10a452184b90469 0xeac222844b075a 0x2452c86411c46))) (q (q (w 0x252203bc0350782 0x2472055c0ab0966 0x1da057c9f50d92 0x2405783c10156) (w 0x326c41d40778c82 0x126410b88030fca 0x266c066893d006a 0x11444a484bd0a8e)) (q (w 0x29647118641015e 0x13441e080091486 0x1a5402240ab80ee 0x12402a80ab0c8a) (w 0x388c05784511292 0x1dc268899b14b2 0x1261e086410012 0x4340b081690fc9)))) (q (q (q (w 0xd4024842f00ae 0x13444cd80cd127a 0x1dc2288949097a 0x2452c8e23015e) (w 0x28a004c3c10c82 0x3d452e403581ea 0x5c40bd87d11af2 0x27a40bb40498782)) (q (w 0x1f8c2ce87ee80ef 0x175403b8a6b1db6 0x348c421407796a2 0x33403b87ed0147) (w 0x19041e084d118b6 0x12f450981650a8e 0x1de004851d0932 0x182c4d285e70bf9))) (q (q (w 0xf0436b80771472 0x1de25484b30c82 0x643b183ad0a6d 0x12a42598a39002a) (w 0x2be69187f28157 0x35dc057855f0145 0x2ac52e80cd01ea 0x284c2a3816500ee)) (q (w 0x12f424c83c11c46 0x5ec59d8c5a80ef 0x1f8c36480650aea 0x1b42fe883917be) (w 0xf0436b80770cbe 0x12f4004851d0c82 0x316a03bc4a90966 0x6744f285471bb6))))) (q (q (q (q (w 0x241445f40a3874a 0x196c32f8a2b0146 0x391c7358ded00be 0x388c26e829f074a) (w 0x147432083c10dae 0x28e03b8009083e 0x39a2055c499139d 0x2be39b8be70d1e)) (q (w 0x5ec3f482550fcd 0x340c05785930baa 0x72a057ce9b0932 0x1b5c0bb80af10da) (w 0x2d8c0668700815f 0x7d61858b5102d3 0x190471183ff015e 0x147405183c1097a))) (q (q (w 0x1dc0d7819d0012 0x28e26e80ab00be 0xada055c3c103e9 0x1242ea40af82d2) (w 0x340c2c9853505b6 0x1fba024c7330e62 0x5a64f285d702f6 0x17542e58ad305e1)) (q (w 0x6e40248169149e 0x1a5434781fd0406 0x1804361860b0cb6 0x19040518c67134a) (w 0x12a425984bd0932 0xf0403b8e9b084e 0x8d2024c0090a3a 0x1f8a051c58b0aea)))) (q (q (q (w 0x5a64f3806d02f6 0x19142fe819d120d 0xf0436b865f1cae 0x167c45f417b8c82) (w 0x175c2ea854702f6 0x1240b480770932 0x126004851d097a 0x1de26984d10fb9)) (q (w 0x36462d85771005 0xc0c2924169819a 0x221c4a981090456 0x369c46281690dd6) (w 0x22dc38588c903b2 0x12cc25480770092 0x5ee00485210a3a 0x21a434a82bb03f9))) (q (q (w 0x5ec0d789ad0c8a 0x109c32083c11c46 0x12cc25480770092 0x42a0bdc0090a42) (w 0x85e03281f582da 0x85c01ac0351005 0x20ec25e87e51b4e 0x12cc25480770092)) (q (w 0x43210bc0090a42 0x19410b816902c2 0x12f43f28da71076 0x12cc25480770092) (w 0x2b2024c0090a42 0x5ec02440658aee 0x15471581fc8093 0x3cc3e58073085a)))))) (q (q (q (q (q (w 0x1242bb806518b6 0x5a45a888690522 0x147438588c90c82 0x19600485210782) (w 0x1a9c0ce8c510e0d 0x200c18b81331f7a 0x232432083c100ca 0x24290851d0e16)) (q (w 0x1141358a8280cb 0x10b44d6805510d2 0x268c07787cb00e6 0x19041e08e2318b6) (w 0x1c32022c0090a42 0x1142a384ef043a 0x1c2c46480490dae 0x196c00485210a3a))) (q (q (w 0x269436583c10c8a 0xd43208065035e 0xd6004852100ca 0x26e416b874910d1) (w 0x2324462888101ea 0x24290851d0e16 0x1cc78440458782 0x268c077844b00ab)) (q (w 0x369c0228caf18b6 0xf0471181af1b12 0x147438580490c82 0x11601a80090a42) (w 0x24d446488d71195 0xc5c58288690522 0x1c2c46486411006 0x19600485210a3a)))) (q (q (q (w 0x19407980ed0895 0x190402480551c46 0xa4434f40658782 0x1a043c080ad90d2) (w 0x316c2a389e51196 0x18046d3865b00ca 0x12432083c11b12 0xd428e870b1192)) (q (w 0x1960048521008a 0x190434080ab0159 0x147438588c90092 0x6740048521008a) (w 0x1ae434d40ad80ca 0x316c2a389e50cb6 0x21a4401829101da 0x22dc46580ab1f7a))) (q (q (w 0x11428e870b1192 0x112c0ce80090a42 0xf04320804900aa 0x2b403281b11c46) (w 0x2ae18580ae80ab 0x1984055854310d1 0x1940ce80551b4e 0x1243208035008a)) (q (w 0x148428e870b1192 0x2040d740358012 0x13444d285270a9a 0x190436b80350d92) (w 0x11679e88c2806b 0x134429387dd16ee 0x1b5c35f86c909a6 0x2429080351076))))) (q (q (q (w 0x10b41f3804480ab 0xf0433181b7005a 0xd441d80490c82 0x112032c0090a42) (w 0xf0436b80651cd6 0x2429080351076 0x16247de880280cb 0x232402483c10b5a)) (q (w 0x148401a851d0e16 0x7b40db40ad8012 0x200c2bb8c5b01e6 0x21a402486411f7a) (w 0x232402a80350156 0x2b46d3851d0e16 0x1940048521033a 0x1541d2804480ab))) (w 0x2429080351076 0x8b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,122602056712224),(2,1176501089039917271056484411686916),(3,207993875794555023565875363844),(4,14497259721),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,468412297619251205),(20,7674638256168252850309),(23,15100207189),(25,116561655931021),(26,117111478624352),(27,73753035303672658330419349),(30,3911007016940120408096),(34,117111478026293),(36,14295900361),(37,68010268680586249578455185),(38,138549740404841),(39,8781690615065086386311),(41,68010194789996373361197108),(44,556719566379226814980351567588804981424149),(45,6980034645),(47,139649050722388),(49,3911124121526622298132),(54,16980287575),(56,9298118385984391315508),(58,106114147401768),(59,117112150016204),(64,65894316432344375341645877),(65,1013430327111753888),(69,6912745513),(70,9298122889585092427828),(71,4564091872093458728512109260570781),(72,117660697559080),(73,1144000075715485717),(74,572014334193623081),(75,1139537714083070005),(76,1035937875927834652),(78,17613609744134317460637572168098660356),(79,8523358268),(80,8389042205),(81,76473118388803323393851596),(84,47833655091207),(89,626473226745202405267799023778),(91,32038969482773467524112416),(92,1148475086497046598),(93,9335047910077265846336),(95,262468980880201815603684622340),(96,8265105201110352314453),(97,1139534414273323170),(98,1013427576855248936),(99,15503909071),(100,8302007728900203356305),(101,139103322087612),(107,563008231967301694),(113,1013427578131193942),(115,2150175604046770442497308924117013),(116,1148557008301637718),(117,77078097834465200302645448),(119,117107988783156),(120,5839044670),(122,117108525670452),(123,117107988668468),(124,702643465285042229),(126,954845044417790005),(128,436884902144081949),(129,116558702747783),(135,46733271146501),(136,16980082875),(137,9298113844446847803421),(139,9039904516195933970589),(140,35738289143837),(141,9408965512754483560623),(142,9335065929974743187604),(143,1148545462288638128),(144,122608030015634),(146,598033),(147,17614360195766439160938313898084442116),(148,16979255381),(149,572025874367619093),(150,4686036001855554265096),(152,1148541614803247264),(153,68723033915421),(154,1842030525603495980),(155,1013427027636887700),(156,532540),(158,4990042282019735149658621567631494),(159,15503564852),(162,5111711971772292256281481385705525),(164,7674768878700193783944),(167,4686036002956273950786),(169,110513871978536),(170,1130525566757953671),(171,9408979004859318812724),(175,8486511185232728072233),(179,963849490866380833),(185,3579091728801565245449),(186,126455515504777),(187,140202094542912),(196,140203236114600),(198,5755942653981862035484),(199,1013427576855248949),(200,16980566204),(201,127557107581092),(205,17114833059),(208,127008694264009),(209,4612122914325319295017),(210,1315075283132653572),(211,9298167940976811319452),(212,95119098552372),(214,53330676531260),(215,11342749748),(217,11611185204),(218,11074052148),(219,774711505958502453),(225,468430988847120391),(229,563008234047856712),(234,1148475086497046569),(235,126455515504774),(237,562985691710398505),(238,1013427578131259555),(240,123709488275657),(247,68725852823612),(249,1139546508364161076),(250,1946296328),(251,11073454133),(255,139103723774005),(256,382843355278901268),(258,1639378990081204277),(260,869298643609600052),(263,77078097897519442973646900),(269,1135012671898640437),(271,9002853371271070253108),(272,102266259734690),(276,477434892520071234),(286,1044949475578585250),(287,5704589317),(294,69825900986415),(300,123158255697960),(303,139103322153148),(305,1139534415078629428),(307,16040190086),(308,954848891298914397),(315,97311678341156),(316,12684615745),(319,53330676514864),(321,102266460979345),(324,21104030036376312666483325587518111788),(326,557139516273066095543455465545),(327,8302025744948517314766),(331,9408979005958091751510),(334,563008234047840322),(338,12550823988),(339,12013690932),(340,74357940935334443680751763),(341,9076811514592278274198),(342,8523359642333554999349),(348,5071211535724672348083226605297716),(349,1368129),(350,103916265185332),(351,103915459944500),(352,122602056810525),(353,846777896022474804),(354,9002857885867223318580),(355,9002857885867223187508),(356,9002839868169239298100),(357,9002857882567748780084),(358,69827377741886),(363,106115288604724),(364,9408879932814342496418),(365,12886417461),(366,846777896021688341),(370,499771),(371,8560302678878136615108),(374,237588),(378,9002984002601856114836),(379,1148553159809392795),(380,631407757643117854173751951514),(383,1139548159443697837),(386,572015433302425665),(393,981897982155915292),(398,307041168638452088749129302044),(399,307041168527758110209454997532),(400,106115557187636),(401,869298643609600157),(403,9408839394920943370390),(404,139100906020916),(405,9408979006508989161634),(406,106115557072948),(408,76472860048802502356410408),(410,138551351017569),(412,2007092),(413,1139531663682060340),(414,139100905775156),(415,1139514621251829917),(416,9335043388884110295092),(417,50583239688245),(420,32038932580268223836233732),(421,76776087749504217673031745),(426,571992889958408224),(429,9408979012007084335266),(430,869287093569577000),(435,968387732761280617),(440,4685932413567103205380),(443,963886879764971560),(448,137997232881729),(449,121510061416542),(450,21104029996760719920057768123914829890),(451,631425288912419899384035377314),(452,172883715272960446481429991568464832700482),(453,1000293939749523462321034723360),(454,9335043411976606261436),(455,609140554521360683072675758280),(457,8523409190181766955072),(463,80273342496835),(464,262470492295739760873408970758),(465,1098981675520778292),(466,127007888842916),(468,887298196832829572),(469,896305396087570564),(470,950348591616016516),(471,124804368744580),(475,436895898267099168),(476,1459208065542299652),(477,1459212463857246212),(484,990910129816969349),(485,954875284611965060),(490,51682885574663),(492,9335065932723589333078),(493,1044962120096358452),(494,139101174472756),(495,2150148367250544283765036835766278),(496,98530332314965985013850118),(497,5131999341297973902823682334802054),(501,68727664648261),(502,171520758116787438012234728710075478032402),(505,32038674262801896899411984),(507,1148544912935469256),(508,621515421257923492424256774349),(509,252559717614711136174987091972),(514,9298023796647515365416),(516,224855832469536),(525,334877398370301189759007104410694945407108),(526,990910679573217476),(528,1134992876326625333),(529,262474119257706582842947469318),(530,1842018981738201120),(538,105561505751093),(539,562999987039543368),(541,5111771402567281864138860839272596),(544,15053020595190753755202),(546,923326993851793540),(547,8117504253867792375965),(548,6509895697),(549,932334193106534532),(551,9335043411426850447508),(552,986377388634980484),(553,8523620444),(554,119860593524899),(556,97926828689894800309157892),(559,68725181480989),(560,490931946432856068),(565,9298118361792853803060),(568,631425893670504636228209975458),(575,562985691106377760),(579,106115556941909),(580,631423777755100332456842076252),(581,477415648314859524),(582,1148536666665394383),(586,1787969188669833225),(587,1013427578131185728),(591,74357239914028594649202823),(592,37782326446712278569287700),(593,4021755042524284944400),(594,262472305868950137102397882384),(599,9408911453064871403718),(600,68010121084113462272213138),(612,138552828133500),(620,1148545463832068135),(623,15089999660526313381934),(624,8559852253486671994933),(625,117661972291668),(629,1144006668691431464),(630,696349),(634,990910679573102740),(638,507957),(640,68725651234869),(641,8302034751048126046365),(645,76472860107361944916836405),(648,37480611406061045452939292),(650,77078356043844036737695784),(651,1013428127551529110),(657,127558852305022),(659,134155586871497),(662,1099005316161634437),(663,139103322054832),(664,127008023060646),(665,6510256157),(668,4899381253),(669,9335007370531914924084),(670,134155922415817),(671,1148557008301424797),(672,68725986730013),(674,314474552821523201510735331372),(676,9408852906269715611783),(678,1017930627264356485),(680,5132006767728951695541232697253928),(681,3557031941),(682,8302030245798761529416),(686,9408979015847454973984),(689,563000535318700052),(691,3407811281447620062973521100677160),(693,1148541614735728785),(694,2515281262251981731506388558430236),(710,905315890588090401),(711,92368641007656),(714,6510305367),(723,1044958822098403501),(724,981897982156013608),(728,109962102554729),(737,6510157841),(738,990909030104375317),(740,1148544913673625776),(744,69825498677277),(748,9408852908469007302810),(753,8781713155605829156916),(756,572025879400980509),(761,756685010740740136),(764,1013430876733251649),(765,101553347930352102320373776),(768,129757942939812),(771,1823994134176776196),(774,139103657705574),(777,57731273441367),(778,58830784634918),(780,1135012670489198632),(781,129757943079075),(784,1071984270166769830),(786,9408879921819226218658),(791,56629748113444),(793,68723839180817),(795,4990007617582904262690735348285575),(798,1013430327178821792),(799,50583239565348),(804,69825498636358),(809,1480779323962796200058799742124041),(810,4161249339),(811,29139809861637),(812,4362584112),(814,200118431744044),(822,1144038014773264510),(823,42374233824927200414550757396375158848),(827,1013428127953821748),(828,1648386740299874350),(830,32039928803546089866297350),(834,17046528094),(835,1148544913673674942),(836,1134986279256858665),(838,1144045712428351662),(840,1139537164662710374),(855,1044962115666698327),(858,1022438075987951764),(864,1013427578130890780),(870,1035951623716372582),(874,16980549684),(876,16443416628),(877,869295894763405364),(885,459414994304696340),(886,8301971688004395319432),(887,130300651741276),(894,9335178530960543547549),(901,139103255052384),(909,139104060407996),(911,6510272582),(914,9335007374931906953268),(915,122106193731489567057715232),(918,794644),(919,563003285574426677),(923,140203706269886),(924,4685941425713019625513),(926,1008892084881104917),(927,1318932),(928,1769950938648330244),(929,1787965337157812228),(930,64987585093062865529241641),(931,1751958533056086060),(932,68726590816321),(933,1842008532686258180),(934,53332488618049),(935,178283314408939000453610389508),(936,1035937878343753792),(938,68723839246368),(939,9335047913926496157736),(940,139103792021700),(941,572010485097168925),(942,712771),(943,4612172442925298786324),(944,130855843791021),(945,1135026966690889852),(946,2662693),(947,140203706245335),(948,954831846116966465),(949,3252519),(950,1135017065582436393),(951,2150173130585465956269840052797468),(952,1139534415682797773),(953,1783483730447679532),(954,68726725025851),(955,1819512527466643500),(956,628950012817067022547109953668),(957,1013430876934693071),(958,1134992876326264853),(959,4094124070),(961,56630687899713),(962,116556621840449),(964,1139534415213011140),(965,8560226109437797523488),(966,119989724897865631441428550),(967,3318085),(968,53332622811168),(969,3252551),(970,1139516819939524660),(971,14942340130748496445506),(972,262465353659940037060821401609),(973,14610298737421724516418),(974,3318097),(975,80273342496875),(976,900800198816596040),(977,8322211925),(978,954843394345042004),(979,4503229787095005882048728666259588),(980,69827176546369),(982,864771401797632064),(983,1134987379439861884),(985,1143994578694602878),(986,140203236532443),(988,1338799984786681399450123550998534),(992,53332153114644),(993,963850593599782998),(995,563003286044237856),(996,1035908187637710950),(997,1008886589873487968),(998,77078356160953570572337314),(999,657604719426961424),(1001,1139511872674177076),(1003,68723839246356),(1005,119687567288493311418531906),(1013,468418346611146793),(1016,139102985560117),(1018,9002970478055991173172),(1021,532533),(1028,68726725238869),(1032,9371986438069853077588),(1034,69823350874141),(1035,9335178535360133562461),(1036,123158187999295),(1042,309517049491786097645614063637),(1043,69827377619015),(1046,77076142272396464391069748),(1049,2150098844208105591415719610859524),(1056,2150158270771006118239077111218180),(1060,574474001959604417141375287428),(1061,756672912958324776),(1062,869299194305118383),(1063,1139528367697559616),(1064,954873081829687328),(1065,4612163440123956338729),(1067,563017027187785773),(1068,4161232934),(1069,4612163432977130758185),(1070,105564390883361),(1072,8117535783463230349364),(1079,1139457440472277012),(1082,106115556941876),(1085,130857454805197),(1087,1040451374985887949),(1089,1040437),(1091,4026966036),(1092,9002839859916190416924),(1093,314468808874110320605791567888),(1094,626468993622959552742105456680),(1095,1008898681883779112),(1097,1368117),(1099,68176902283348),(1105,68010268698602296885616785),(1112,572024229798355023),(1118,1035941177416278183),(1123,262463237744544753136515039236),(1127,68725584339012),(1131,69827377856572),(1133,4021867631414518071340),(1135,6510092348),(1136,562985691106353184),(1137,463922444504809545),(1138,463924093772251215),(1139,8523849822),(1141,563009333223923780),(1142,38387158331941711673573380),(1143,13825794191),(1144,5704745013),(1145,846777894210412596),(1146,57181517430822),(1147,56631157776457),(1148,5704687648),(1149,8523849825),(1150,1139514621251829812),(1151,9076811516241478590662),(1152,1022420481855488052),(1153,140203706269907),(1156,9002857874864321495061),(1157,1007678),(1158,1040481),(1159,7084396493404397273140),(1160,58830784897094),(1161,1148475086497046601),(1163,69827377725500),(1164,57181517430825),(1165,8523538517),(1167,8523358261),(1168,126456656355462),(1169,1148557007965921332),(1170,130306355986516),(1171,5152358504997523792227912499404993),(1173,1148557009576755388),(1174,990910129817288852),(1175,1842008535035191302),(1176,1220673),(1177,314474552821518694062750154812),(1178,1148545462221480112),(1179,869298640253255708),(1180,6912786473),(1181,1103503968993730758),(1182,123709756711113),(1183,10134634629),(1184,69826371108951),(1185,959348643239198748),(1186,1148557009576886460),(1187,77078356160925530475216948),(1189,9408884439714182652111),(1190,9408979012004332454045),(1191,9408708773485896532020),(1192,9002839860471583375411),(1193,3557064724),(1194,16980345020),(1195,139104060145843),(1196,563003285440168001),(1197,262470492037476332793191841836),(1198,1148557008100204740),(1199,9002857885865813893172),(1200,959370087072161844),(1201,8559852238092166930452),(1202,7933005284632488460420),(1203,626468995062089370050976153762),(1204,1139548159443738676),(1205,9408978994413287260212),(1206,4899479593),(1207,12684009508),(1208,140204712370228),(1209,2150190453584585897409895756611588),(1210,968391031362986036),(1211,139099160354837),(1213,139101979771037),(1214,14905446628856040955950),(1215,139103321694260),(1216,69825498669118),(1217,139104194724048),(1218,1139534415481462938),(1219,9335065933273479381197),(1220,8560158537849188417588),(1221,382843355748802580),(1222,1148541614467653792),(1223,7859209280796557885492),(1224,1144045712428294318),(1225,9335151500565344010402),(1226,109962438246420),(1227,1040471),(1228,963856087936147489),(1231,1099005867595538637),(1232,1071984268421759057),(1234,1044959372659728548),(1235,8818611144054810575064),(1236,8560262140434176311432),(1237,414377898989232148),(1239,274854729019115366590001463342),(1240,69825498636353),(1241,468430990793490473),(1242,69823350833184),(1246,1139527816062410804),(1247,76473118397796775732740149),(1248,95668719894569),(1249,1139538264241578036),(1250,9002970490152766119957),(1251,69827377741889),(1252,4026966052),(1253,963856087936049173),(1254,103908211408928),(1256,123158187999285),(1257,4161183782),(1258,38387305766268417840873500),(1259,9076843046387410395302),(1260,95668787273862),(1261,74357719601440902301991080),(1262,53330676531248),(1263,53332622876701),(1264,32039854985043498058162180),(1265,1139511871331786804),(1266,69827377856604),(1269,8523259942),(1270,8560172045896539406396),(1271,1139540462392582301),(1272,130857454665901),(1273,6375858196),(1274,1044959371853865012),(1275,1071984268556165296),(1276,4685936917166730829863),(1277,139103388901428),(1278,130300517498972),(1279,73753035303646265017843804),(1280,584376011005927966967048994868),(1281,74357940935341591244529842),(1282,563000536660975669),(1283,20771337580030681127413450389388836868),(1284,1044952223887433780),(1285,32947139699609123953328172),(1286,81919790981188),(1287,130300651741244),(1288,5704687652),(1290,495453140528119846),(1291,9408965512754617892927),(1292,563009333223923732),(1293,463918595274473513),(1294,4361203381411245748106015319760948),(1295,130304812507261),(1296,562996686692261908),(1297,563000536661000252),(1299,139103792021668),(1300,140203236450505),(1302,71333560125763489279221905),(1303,88255421988844984502124548),(1304,959367886638841884),(1306,92368641007625),(1307,1044959372659425413),(1310,1040422),(1311,69826102698049),(1312,53331616145440),(1313,8117540287063797563444),(1314,1220640),(1315,532518),(1317,434214),(1318,69823350931488),(1320,851272699623800885),(1321,5839044646),(1322,52232507088949),(1323,4362469408),(1324,972894630654926900),(1325,62870636653085369849487502),(1327,1017926228882333748),(1328,563000534983155732),(1330,1148544911525879970),(1331,1013430876733325513),(1332,604181237950603217833564741682),(1334,4362510374),(1335,382841706011574301),(1336,7181320245),(1338,8707876633667238756512),(1339,127558516842548),(1340,9298023790044271583285),(1341,9335020892328060756020),(1342,134155989524643),(1343,532488),(1344,9002984003701568995476),(1345,68723839205405),(1347,130857454641328),(1348,468414496642506790),(1349,69825901289545),(1350,495453140528324678),(1352,77077507516134644167376937),(1354,9408979023552426016954),(1355,562996688168656916),(1356,8523409190731657134287),(1357,9076811514592278274246),(1358,68010194790013415992754316),(1360,3911124121526622298141),(1361,139101174374562),(1363,68723839246372),(1364,8523849815),(1366,8302007727800557576352),(1367,262149),(1368,1013427577928990736),(1369,1013428677844263072),(1370,9076870067985173766183),(1371,1144052858179518559),(1373,1139531665157562388),(1374,130856984846512),(1376,436889298781052948),(1377,126457259827241),(1378,954873082634895413),(1379,16980590780),(1380,130857387614409),(1382,9076843046387410083975),(1385,6308945958),(1386,1139534415615606891),(1387,139654889177175),(1388,127008023036070),(1392,9408947493955041632418),(1393,1139534415213011092),(1394,1787975785739788305),(1397,69827377872958),(1399,9408947485158747242658),(1400,9298059818841827450941),(1401,140204243140731),(1403,563017030879158349),(1409,8389140509),(1410,4362510365),(1411,2535563672762438451610998977085456),(1414,56629010014249),(1415,436895897998401565),(1416,17614238560733868883469583798646128644),(1417,477429394961874964),(1418,1130522268155822230),(1419,53332488708128),(1420,1040478),(1425,507923),(1427,108313439338637),(1429,1148557008100319422),(1431,5704515603),(1434,4362313748),(1436,981901280825409620),(1438,1139528917520589001),(1440,981897982156210240),(1441,8523227183),(1442,3355779079),(1444,563003285574426692),(1445,2751725575),(1446,4899282976),(1447,563003285440167968),(1448,8560172024452035813396),(1449,262462633392378466706752110620),(1450,8389484636),(1452,237576),(1455,9408965508355497582782),(1456,69827176046639),(1457,563000534983155748),(1458,869299194304897169),(1461,32038895664264827462058000),(1464,1040453574143418569),(1467,1108012517094449353),(1468,77078356160941475810156706),(1469,1764777630602932318445909328314372),(1470,68725651152941),(1471,68725651284027),(1472,1148556459484610662),(1473,1787975785739788320),(1474,3837386691975785865248),(1476,1148545463832150192),(1478,328798509677649940),(1479,6912925703),(1480,8523702366),(1481,563003285440143392),(1482,140204712845519),(1483,1139532216055480416),(1484,140203236507838),(1485,68726724976693),(1486,1010196854899825853960200667180),(1488,43985364631593),(1489,572024229395554336),(1490,572025876515348512),(1492,129757875970212),(1493,108312969494662),(1494,68723839295520),(1495,468427692459982865),(1496,468400752277233669),(1497,13429792702690358820908),(1498,8302034753247350358161),(1502,9408947493956987895931),(1503,2576175536713659888928352843087888),(1504,572024229395554366),(1505,1144020420103487504),(1507,8523726907),(1508,17114833084),(1509,5839167558),(1510,40136872591401),(1512,8043748802220925706402),(1513,68725181653069),(1515,4095636594410358423596),(1516,14905446628855839596585),(1517,200118431686700),(1518,571992890025566240),(1519,981902380337037398),(1521,9408947493957323702462),(1522,68725986951197),(1523,9408947485158948569250),(1529,122408425186410819356295234),(1530,119688342092277903713206338),(1531,5704515613),(1532,563003286044188704),(1533,563003284902903825),(1534,106115355779234),(1535,32038969451243321189277717),(1537,16980386011),(1539,869298094524833937),(1540,40134926139412),(1543,53331213426729),(1548,69827377872990),(1549,66498484090639526938181777),(1550,1148555360443285679),(1551,140204712829133),(1552,4362461216),(1553,1139528367697362984),(1559,56629211316271),(1560,2150190453584585924434242635448324),(1561,3837386691974577856580),(1563,170158797841039024103484407978871717634080),(1564,2535541388632694783153534759567392),(1565,572010485164662857),(1568,1076486768202145926),(1569,119859250946199),(1570,53332622778385),(1571,436900846606229533),(1572,1013428127551529120),(1574,74356907868128918665052294),(1575,1148544911525945506),(1577,13758963888),(1578,8302030245798761267240),(1579,309514329593235973809167925277),(1581,990909030104375444),(1582,126457260343401),(1583,972891882211803272),(1587,135805256892580),(1589,53332488675408),(1590,3911173667720398561356),(1593,563017030140936269),(1595,1013430876733251732),(1598,1013430876934512785),(1600,2150168177918503742550628840783876),(1601,58337607609948269104570513),(1602,10810269458237556883522),(1603,1139528366354661440),(1604,589329584920792348176835461254),(1608,563000535318634528),(1609,1013431976446206112),(1610,1013431976379097248),(1617,335889),(1619,5172583969359294525661622545039494),(1620,9003002018649834406021),(1622,68725986992195),(1624,6509994013),(1625,6510092308),(1626,1062977069368598703),(1627,140202632265903),(1628,391859351230611484),(1632,563003285440069692),(1633,1008892084880941089),(1634,1013431976714756297),(1635,12886081569),(1636,1071986467445186736),(1639,9408884439714182586569),(1641,9335151506614537322696),(1642,434205),(1643,1013431976714305681),(1644,8302034753246813757597),(1645,140204511650014),(1646,563017029805056045),(1648,16980590812),(1649,17114833116),(1651,140202833731774),(1656,563000534513369133),(1658,9408879931164470018088),(1659,47834259144711),(1661,9076798002144061571207),(1662,6510272597),(1663,1139540462862344349),(1664,139102516682909),(1665,140200686117036),(1666,1139548158973976733),(1667,7181320242),(1668,32039928803546090068017158),(1669,12684271669),(1670,46732801286149),(1671,103912372183072),(1672,6510092336),(1673,68725181521973),(1674,8560050449808729710601),(1677,56628070391816),(1678,959356339216719933),(1680,14965989458),(1682,1148557009576632508),(1683,1148557008301646014),(1687,118211795820692),(1688,954873081829687305),(1689,46733808074805),(1690,140204712976574),(1691,4686036001855420047430),(1695,572025879535558743),(1697,1148555359436914878),(1698,589329584920792344876689965190),(1699,9408852905719019888797),(1700,6510313559),(1701,1139490979067232343),(1702,16912310364),(1703,1013430876934627488),(1705,954875284611965093),(1706,1139538264174731440),(1707,139101979811997),(1708,1148553159809417339),(1710,16980189347),(1711,5839044627),(1712,56630687899667),(1714,57181517258799),(1715,139103388901540),(1717,9408839394919600980130),(1718,56630687973449),(1720,311315),(1721,563017029335531597),(1722,139104194527408),(1726,9408852905719624155286),(1727,1013431975707672733),(1728,1044962115666501694),(1733,69826371084375),(1735,745559),(1736,8523726910),(1738,252559716987521837668862312452),(1739,16980295843),(1740,609133602681357510002217107588),(1742,274853519207743932435632537604),(1744,1324114368895713286),(1745,72240992499850645983035528),(1747,1008926177124515936),(1748,552187756411311228135876927621),(1749,262470492037476332790507159556),(1750,563017027993190445),(1751,60480119693350),(1752,60480119693353),(1753,1564725),(1755,116558701961237),(1756,954848886936477746),(1759,2576175536713549185944262510354485),(1760,572025878461538351),(1761,9076811512392852299977),(1762,1648378493358686257),(1763,68725181423645),(1764,3837341644433029365768),(1765,563003286044188737),(1766,1013430876867518665),(1769,163857),(1772,1040440378728431780),(1773,9999654948),(1774,17114652838),(1775,9076870068535266394247),(1777,10804690952),(1778,6912720937),(1779,46734143561769),(1781,1148555359906750654),(1784,1368191),(1787,8523358256),(1790,2150190453584585937947240675246101),(1791,563003284097843253),(1792,68725987065885),(1794,5838544903),(1795,9076811514592278274183),(1799,1139540463197888669),(1802,1013428127954141332),(1803,554003234286264358),(1804,6510272577),(1805,2398355985748044619813),(1807,563017030140862524),(1808,414377899861377029),(1809,14295834787),(1812,14647097636781151133702),(1815,4899184657),(1816,68725584339004),(1818,532500),(1822,1062963875161890992),(1823,8302030241949530955840),(1826,7859258841832868290647),(1827,17114652870),(1828,68726724984891),(1829,9261310487124506099878),(1831,119688268305299409180672066),(1833,53332153065545),(1834,900812294114770964),(1836,1135033563357347945),(1837,68726725247027),(1838,9408979023550479835298),(1839,1139532208941039644),(1840,8523669545),(1841,140204511649982),(1845,134156258173124),(1847,1148556451766411303),(1849,17114652711),(1851,10939777126),(1853,1819512527936544812),(1855,56630687899689),(1857,1013428677710028960),(1862,1139534415614607388),(1863,130857387532464),(1870,572024227046481959),(1871,178283314409033577145766584324),(1873,123615801330887424781459462),(1876,9335034403677772824780),(1878,1013431976714281105),(1880,4899110919),(1884,2535563671855448907461402672087084),(1886,8560226109437797523465),(1887,5704785973),(1891,119861063303365),(1892,46733606690845),(1893,307041168638452088749129244700),(1894,74357719596932903822712958),(1895,9335183018066892357672),(1897,68010194884595608055971974),(1900,9408979022452780179613),(1902,139104999809181),(1903,8486484173537817460935),(1904,981897982156275784),(1909,1139531663682060445),(1910,9408852905719624179910),(1911,4899479569),(1912,1139521219596877986),(1914,8191327264457341681798),(1916,6308945939),(1917,12415574057),(1919,8302034753247149416649),(1921,562979093835259945),(1922,4899282964),(1926,40134322061329),(1927,40136536653841),(1928,8301976199304294498320),(1929,1139544861311574212),(1933,89620667342869),(1935,1148557009710751906),(1936,756690505009790997),(1938,1035913683047981077),(1939,1035951070872674400),(1942,140203236516047),(1943,17114652807),(1944,16980344955),(1945,16980435108),(1948,56631157776425),(1950,6912647209),(1954,16980402364),(1957,140195182403647),(1958,436891499951816733),(1963,963875880353570880),(1965,1108013067185733795),(1966,127007083225174),(1969,1013431426018992285),(1971,9408911458012673679558),(1972,1148557007630540963),(1973,15503483004),(1974,1148557009174143191),(1975,562985691710226461),(1978,3837386678229943779335),(1979,8560248606540583379004),(1980,117108927963239),(1981,9408938474112543907963),(1982,16980148387),(1983,50583239294995),(1984,50583239565331),(1986,563000536660934676),(1987,1139516820946182196),(1989,6510157865),(1992,702641815212294177),(1995,69827377504309),(1996,1824004582758588422),(2002,9372080965826292457557),(2004,563003284903239712),(2008,2068969203677620443952951140073476),(2009,1076479072627450006),(2010,4899209223),(2011,58337681351883070110957725),(2015,47833453944865),(2020,572025878663061566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2579618 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0c37b85271b4d 0xf9c49c88c280ab 0x54479c4065879a 0x15c461810b1bca) (w 0xf04032842d1c8e 0xd441d80490c82 0x24290851d116e 0x164c50b82d480cb)) (q (w 0x7046d78ad30ce2 0x2ae41d88c31e4e 0x1dc1d582a70d9d 0x14f47978e4713ea) (w 0x19402a80ab0bea 0x22dc32086d71c46 0xd400485210a3a 0x6cc3004065808a))) (q (q (w 0x3af40f440ab8cc6 0x230c79381c11272 0x19463386dd033a 0x148401a883b0092) (w 0x1961e086410012 0x3d4401812f020d 0x1c1c2a38c5b019a 0x1afc2fe865b13ca)) (q (w 0x19041e086d70d7a 0x19446586e5008a 0x148428e870b1192 0x3c9c04a40ad8012) (w 0x275a04ac83b1186 0x8843e580af83a6 0xae462d86fb01de 0x369c03b89e50a8e)))) (q (q (q (w 0x39ac5bb89f50cb6 0x2542fa83a50a7a 0x2ac03288cb015a 0x1c2c4648035008a) (w 0xf0436b8e23116e 0x24290851d0c82 0x209c30889ae806b 0x2b4c3248b911282)) (q (w 0x27941b0855b0a96 0x1162ce80011f92 0xdc2032c90d0069 0x1674569864913f2) (w 0x3af430b409581ba 0x2342055c1c103d2 0xffc05588cd0396 0xd402486410782))) (q (q (w 0x1e2c6af40ab80da 0x2e3c62b8aa7000e 0x20bc0838b85155e 0x54c2c6883d1086) (w 0xd426e85950156 0x1904024806d0002 0x315c5bd40ab8782 0x2a9c702859b0f16)) (q (w 0x41c557810b0c26 0x54c2c6883d105e 0x1342ca800109ba 0x23340e540ad80da) (w 0x2ac02680ad0c5a 0x12432083c107fe 0x2342026c06d006a 0x1654307842315ee))))) (q (q (q (q (w 0x1a8c355850705a6 0x17f432d864f0d52 0x1aac35485f119ee 0xf0436b83ff009a) (w 0x13603680350c82 0x396c28385cb0f15 0x2ae56982d30d5a 0x20fa056c3ff0395)) (q (w 0x2ac05688cd0382 0x3cf403840ab8cb6 0x2ac421833511a2 0xf04026819d0c02) (w 0x1b401a80490c82 0x377412b8b88809b 0x1341d2805f0312 0x194024864109ba))) (q (q (w 0x1a5c24980a2809b 0x197c60f895d19c6 0x2429086410782 0x28e35e8be280e3) (w 0x5dc0388749117d 0x134038c8bb1182 0x402480090a3a 0x1474038404d80ca)) (q (w 0x19400080490012 0x3342a386b48013 0xf040b285d3020e 0x12601a80090b3e) (w 0x3912038c4d10101 0x67401a8953019a 0x19044d281af00e2 0x124293804d0a9a)))) (q (q (q (w 0x1c12004c0090dae 0x32d447e40358dc6 0x1366c78c6c8093 0xdea038c7a31095) (w 0x21fc2d440818716 0x2b662e83670157 0x32a427b80bd1b31 0x31541558e070b6a)) (q (w 0xd9c05686e10dae 0x133c0f0880f18ba 0x5645da40ad8a36 0x2efa076c107132a) (w 0xec420a841100ce 0x34dc07680cd09ea 0x21141f183cd1086 0x1ed470385b51536))) (q (q (w 0x20c4407883f0a56 0x78441a80ad0b8e 0x146c54c8c550dc2 0x146c2f240ad899e) (w 0x2b405540ef896a 0x2ae28d84cf1532 0x164c2dd8b191089 0x3ce59a882e815b)) (q (w 0x12c62a87f30192 0x7844ca80ed097e 0x91c3cc41518a36 0x3dbc5418c910216) (w 0x20bc2a3816f16fe 0x1f5436c80c909ee 0x20fc71780cf01b2 0x210c0f088351062)))))) (q (q (q (q (q (w 0x146c26780cd023a 0x1fcc025858e823b 0x20d40a884ab023a 0x16a2025c51b03c2) (w 0x2b40258c5501de 0x13dc358838e8097 0x15bc2da80ed019a 0x133c055804b089a)) (q (w 0x210a025c1e10a36 0x12c04840ab91ce 0x20c441f87488123 0x12c41c8071015b) (w 0x1d2a025c091105e 0x6cc165403f807e 0x20bc47d80748123 0x3864025883b00e2))) (q (q (w 0x1f1a038c04b1076 0x37044c040ed8b2e 0x1eec505874717e6 0x1c0c32e8c3b0f6e) (w 0x306a08ec22f01df 0x12c12c41518b12 0x5a43a4882e82d3 0x1d5a0bdc83f1062)) (q (w 0x1c441c8515172a 0x2112038c17b1086 0x5a44178071060a 0x12c41d8831107e) (w 0x25a468587188097 0x210a038c04b106e 0x9e44aa4169938e 0x1544767416982d2)))) (q (q (q (w 0x20dc0a98ce10662 0x61c72a417b8096 0x33642f58f2102b2 0x20dc0a985b90956) (w 0x378a0e9c04b06ee 0x20dc66c85eb1e42 0x61c51a41ed8096 0x54c41a85eb03da)) (q (w 0xddc0bd80aa83db 0x12c0a9860918ba 0x1fca055c169105e 0x197c67f888d0ba2) (w 0x20c441f814f1086 0x53e0258837105e 0x279463982e30239 0x1b941668e1f0aae))) (q (q (w 0x2ac0a7883a823b 0x372c42140ab82d2 0x1d4417884519c6 0x53e02588370156) (w 0x1f320b4c66b0b51 0x308c36886df0b76 0x1f5210bc04b101e 0x87641a8ead1dde)) (q (w 0x1fcc2028f211441 0x12c41b8cc5043a 0x16ec10b8843105e 0x211411ac075043b) (w 0x2ae0a7883b0156 0xc2c07089631a65 0x2ac017883884a3 0x12c41b814f1076))))) (q (q (q (q (w 0x53e114883a8157 0x260c04b825b0675 0x17d431a899f1aaa 0xe41e5814f0da2) (w 0x1b4432f8f331cd6 0x20d4418880f107e 0x2ac41e804b106e 0x12c6e58836829f)) (q (w 0x20bc08e807484ab 0x20dc418883f04aa 0x2c6403a411d8096 0x1ed443d85a884af) (w 0x20e406386350cf6 0x9660258837005e 0x21144e38257105d 0x210c08e883b04b2))) (q (q (w 0x2ac41e8835029e 0xbc12a883a823b 0x12c41b88390f46 0x3bac3f9414f905e) (w 0x20dc407883b188e 0x2b24130882f0096 0x4740a9814f0a62 0x95442180ab107a)) (q (w 0x53c0d0883b105e 0x2ac41e811d02a6 0x47623e8b9c8157 0x19ec42284eb15d5) (w 0x21120a7c6711086 0x9564f28705177a 0x138412a865b0bc5 0x53c30f89db04ba)))) (q (q (q (w 0x17d40558593105e 0x20dc42185570dc2 0x53e055835d0096 0x211212ac5a50155) (w 0x338c42242578cf6 0x53e055814f0b4a 0x16cc1b189af15d5 0x14ac2b089d90486)) (q (w 0x210c42285a913ca 0x196c32f82590cc2 0x18240558831107e 0x53c41d804b106e) (w 0x187c30e83f11bbe 0x106a12cc6e10bea 0x9642fe85ff0072 0x1b842fa861d0096))) (q (q (w 0x1cec4f5884484b3 0x1acc19c89d904ba 0x377c30f81b904b2 0x1b842fa80ab0b26) (w 0x19c41b18aea84b3 0x1b4413cc84304b2 0x96214fc25904ae 0x295457542ab84ae)) (q (w 0x12c41b80ab0556 0x802155c2590ce2 0x17f42ff83b1033a 0x25c421420181c2) (w 0x3cc43d440978556 0x5a210bc217108a 0xd0438d86f30d16 0x85c41783dd00e2))))))) (q (q (q (q (q (q (w 0x20ec2fa880f1386 0xa7c12c8671029e 0x96412b8279012e 0x278c3f940718c6a) (w 0x1ca47988842812f 0x20f433a836515d6 0x1ab4437414f80e2 0x3b7a0b4c0e514de)) (q (w 0x1b1428785e507f2 0xbec04f882e842f 0x95441d895502f6 0x105c69b811c82f7) (w 0x1dcc09a874307ae 0x18cc06980df174a 0x1f5451a8f0f02f2 0x20fc41786191d5a))) (q (q (w 0x20dc31585931062 0x374a08ec8430096 0x12041eb83a101a6 0x28d429584170832) (w 0x12d425f85a90faa 0x4740e981ed0932 0x53c0558593107e 0x20dc038883d0c56)) (q (w 0x106208ec17b0096 0xecc24e83b7020a 0xf5c117867d1416 0x155c70f838513ca) (w 0x1b9431585970b42 0x41408e883a820b 0x20c441f817b1086 0x20f4055804b106e)))) (q (q (q (w 0x91470b410580e2 0x331441d411d96c2 0x20d405585930b4a 0x267c5e84105820a) (w 0x180c016842f0866 0xf1426a86c90d6e 0x1d3a016c80f0c82 0xf40858aaf04e6)) (q (w 0xd3c42e8b2f06fa 0x135c01683ad0076 0x20dc418880f107e 0x41403a882f0096) (w 0x25c421402d87fe 0xd3c06b8ebf09da 0x20dc418883f05be 0x20ea01dc82f0096))) (q (q (w 0xdfc421821d0ace 0x6d448782fb067a 0x41c3f980cd01c2 0x2114055885d09da) (w 0x20dc0828075105e 0xec2f983ff0096 0x164c0168cfb00ea 0x41442286df0156)) (q (w 0xee6718842805b 0x12c41b884512b2 0x20ec0828075105e 0xea04bc02d0a3e) (w 0x164083403b97a6 0x166404b803b0882 0x21140558831107e 0x147c41d817d07fe))))) (q (q (q (q (w 0x20dc0828075105e 0x20ea01dc02d0096 0x2ac016851f0b46 0x5ac61b402d8076) (w 0x20c441f85990077 0x210c03a882f0aae 0x256202cc04b106e 0x210c3158059093a)) (q (w 0x20bc038883d0156 0xb441a810500ea 0x2114671804b106e 0xb605585a3020a) (w 0x211401682351075 0xbc447402d820a 0x20dc01688390156 0xc447c2402d8096))) (q (q (w 0x151c02588370fe6 0xd8c1444059805a 0x2a5c27484c70766 0x1d437287090632) (w 0x20fc50c8059105e 0x1fcc01685471062 0x3c840258837106a 0x2a8202cc04b106e)) (q (w 0x11e40258837107e 0x210c2c085710b52 0xb42a3883500b2 0x2b442140598fe6) (w 0x1c602c802d0b0a 0x69426383b31909 0x18fc27284e9004e 0x7145a9409781c2)))) (q (q (q (w 0xc6a055c2e505aa 0x2ac7cc87870caa 0x20fc04b89d500c6 0x1c2411781231062) (w 0xb42a389e50dca 0x20bc025883700ea 0x210c2d4847900e2 0x1642c285830ae6)) (q (w 0x8a202cc835005a 0x16441d8831107e 0x16641a804b106e 0x291c52b80a51d3d) (w 0x41c06980df14fe 0x1641ff883102fa 0x151c3a6804b106e 0x28341654063805a))) (q (q (w 0x1d60a9882e80e3 0x162031c05900c6 0x1fcc79080f302a6 0x1d2025c04b106e) (w 0x12c2c28843015a 0x164031883b005a 0x25ec08d833e805b 0x12ba025c4b30cca)) (q (w 0xb2a02ccbd10d02 0x56c2884063819a 0xa6c4a981070566 0x29641580c280eb) (w 0x115400a800f1b31 0x16ec5ca89870032 0x300c25c80a50dbe 0x4a407140ab8a3e)))))) (q (q (q (q (q (w 0xdbc0bb40ad89ba 0x34e6db88868187 0x248c76c80d785f6 0x36dc17640f39256) (w 0x1b42c28e8d0e4a 0x2ac05280c3015a 0x41436880f2820b 0x2ac05280c300da)) (q (w 0x1b142ed850e814b 0x2ae38b871b0d76 0x24fa061cc03124d 0x220c0f9400b8016) (w 0x10ac2fb843081e7 0x135c6e180f300f6 0x32400587790022 0x30c1f284a70a2e))) (q (q (w 0x147c05287210cd6 0x1c4400b80b28023 0x24ec00580ab0ef2 0x145c2dc8c491b9a) (w 0x29439083e5094e 0xf7203dc0110a3e 0x160438d82fb01a6 0x44707807b0186)) (q (w 0x46052872103c2 0x44052899701c5 0x15f41ee838c8023 0x142a03dc0110a42) (w 0x3e2052c521127a 0x12c477f8d051b52 0x31dc05286c509a6 0x1ec7118a67127a)))) (q (q (q (w 0x46008857d0a42 0x3342be873f1a9d 0x1cfc03689ca80f7 0x61403d84f7099e) (w 0x1ee2be86d31a9e 0x1ec28d806d031d 0x1bfc4928e0e80f7 0x36dc03a40a580f6)) (q (w 0x22bc1b786ff014a 0xf2c7be40a580f6 0x397c2f540ab801a 0x1fa40ac815b095a) (w 0x16e403a8125020e 0x171c05280ad01c2 0x17aa052c36f0dfe 0x16140c281611e22))) (q (q (w 0x2b42dc8ac511f2 0x4403d80a51132 0x146c601850a80f7 0x355c06b871a814b) (w 0x22d2059c5810cca 0x300c59c40c39106 0x1fc456a80748193 0x38403d836f0dfe)) (q (w 0x1d603d80b30192 0x1d403680a5031d 0x3a344aa407580f6 0x1ac08583dd02b6) (w 0x214203dc899005a 0x1ec3ca8159030e 0x98a03dc01100ea 0x85a03dc07b00ea))))) (q (q (q (q (w 0x1b1435d85b91532 0xeac07f8b14814b 0x127c007801908aa 0x1aec36280a50cca) (w 0xf7400889690e36 0xc4a052cc0300ea 0x1ec2dc80b389da 0x2942c085851806)) (q (w 0x115407f87a68193 0x34e00a800f0032 0x35e0cc81950595 0x143a079c44b01f6) (w 0x2b1c35d870f1c7a 0x1b541ee82c70722 0x144a07dc2a709ae 0x135c07d80bd0322))) (q (q (w 0x2acc255807507ba 0x2942c080c901a6 0x2b1a05ec0111806 0xf7405e80f302aa) (w 0x1ec26e80750daa 0x160406480d30b0a 0x2f60088c03014a 0x2c7d98aa31ae9)) (q (w 0x34c25580bd001a 0x160460180110192 0x4c079400b814a 0x2a8c008c017001a) (w 0x1b5403d84dd0b0a 0xdb2052c07507ba 0x197c088869d04ca 0x177c2f080a50732)))) (q (q (q (w 0x1614008832b0016 0xf7436a807b09ba 0x16042b880b300ea 0xf744aa807b0b0a) (w 0x2b403d400b80ea 0xa6c3dc400b8016 0xd6427e40118002 0xd8474e89d280f7)) (q (w 0x195c3038726814b 0x1e6c252878c815b 0x104400e803e8167 0x155c50c401d8832) (w 0x9a4089880a807f 0x22d409488c0817b 0x2b60e180ac8193 0x3382069c1af0059))) (q (q (w 0x219c07488c10702 0x16144cc40f38016 0x2c43380f301f7 0x9ac4da40f38b26) (w 0x2c5268866820b 0x44e17d80e91182 0x44c25a80f30bd5 0x29d4141816681e7)) (q (w 0x1bcc37a80f317be 0x2c433881f19c2 0x44c07d81130cbe 0x343a079c00b10ce) (w 0x2c43380f302b2 0x1ca2079c0e91182 0xd5c082869d0ce2 0x1b8c40084ab02ba)))))))) (q (q (q (q (q (q (q (w 0x2554563858507b2 0x3a432f88c101e6 0x2f72074c00b10ce 0x110404084df16c2) (w 0x5fc5fd80ed0f2e 0x80c01640818dca 0x1f241ed802c81db 0x3ce314862b0c62)) (q (w 0x251207dc8750585 0x1b541ee892308e6 0x44e15382c8820b 0x22aa0a7cb490f45) (w 0x19444e41538b3e 0x1412032c8cb1156 0x313c4fb415d8b5e 0x18d4723867b07ee))) (q (q (w 0x18d45438da682cf 0x1b0c66d4179818e 0x5e20bdc5c11296 0x2084627867b0ece) (w 0xda4532818882f3 0x333c02a417f9042 0x5e4410863502ce 0x5fc39986c30d66)) (q (w 0x294a02ac67b0dba 0x187430f83cd0372 0xb541e684d882ff 0x5fc051834501e2) (w 0x902051c6dd0cf6 0x12145eb41898516 0x2cd4438418f8f52 0x5f466141919016)))) (q (q (q (w 0x1f8c01787e0835f 0x12e432089828387 0x43b488b2838b 0x7b6321875883a7) (w 0x11520f9c6d11e25 0x3bd4101c5b50b72 0x1dba10bc51b078e 0x4ac4f28d8b08b6)) (q (w 0x18d473b865b0d5e 0x11ec40e88231752 0x42c78287eb082a 0x39fc035802f0c62) (w 0xb41cf879f0f42 0x171c1d48bab0762 0xea471181dc8257 0x41a095c7c30256))) (q (q (w 0x26346a381591e36 0x1a5c4c8893a83bb 0x151c4f2865b0bfe 0x80c0ee87b30bca) (w 0x35741df86410f5e 0x78428f84b90f4a 0x8645d583af1eba 0x10620eec4ff0752)) (q (w 0x17943e7849900ce 0x151c68e87ad18fa 0x186c32d870511ae 0xec410183cb0a36) (w 0x1b940ee87a10752 0x11943468696843b 0x1ecc10e84430cc2 0x1f2431583a90432))))) (q (q (q (q (w 0x23e210ec1dd0f42 0x17ac3d2833902b2 0x11b423283c714fa 0x23fa11ac5bb0752) (w 0xf2c267851b194e 0x77436f85bb046a 0x187c2a389a6846b 0x1ecc10e89e50dc2)) (q (w 0x196c51387af032e 0x80c5d583af0bfe 0xea453e83cb0a36 0x377411a421d83ba) (w 0x1eb211ac3a9032e 0x11b417d801b153a 0x3f44c5831704a2 0x1e9401983cb01c2))) (q (q (w 0x8d410e86d70672 0x289c3d781dd0762 0x85a07ec3af1756 0xb41d88bcd079a) (w 0x1e841d480fd0c86 0x3a8c220421783ba 0x87668488cf160e 0x3c3c27384c70949)) (q (w 0x87610e882912ee 0x1ebc5838ae51c9d 0x342410e87ad0016 0x1fac20a847b07ae) (w 0x85c3d283cb08ae 0x18d401687c900d6 0x1e7c07e86290c86 0x171c1d483b1073e)))) (q (q (q (w 0x6a07ec1dd0f42 0x1f476381330ad6 0x1a7c0fe829b0d02 0x2eac1ff86431312) (w 0xea40cb812b0522 0x77600587af01fa 0xea40ee80091035 0xa4432181fc83bb)) (q (w 0x12e425f812b00fa 0xea40cb8bab03ba 0x4ae00587af01fa 0x18d40168a1b0f91) (w 0x1eba0eec3b10c86 0x3f43e1800b1552 0x3dda095c12b0f66 0x352c3d78d1d03ba))) (q (q (w 0xea471187a11026 0x4ae09580fd0f86 0x39dc1e985b10171 0x388c3d0812b1056) (w 0x4ae07e87c30752 0x1f0c095802f0f49 0x345420a40fd81fa 0xf343e78bcd005a)) (q (w 0xec41d78623175e 0x1f2c1d481971756 0x2abc640412b81fa 0x7760b2859f1b1e) (w 0x294209882712b5 0x2e6c18a81fd00ae 0x34743d680f30522 0x156c2a588d70712)))))) (q (q (q (q (q (w 0x3de4318802d13ca 0x65c1d8839f0f3e 0x1ebc37280fd0f96 0x1e841d78bab144e) (w 0xea430d865b1c46 0x38419c40a58c52 0x196c2ff80f389d2 0x1e942ab89e5042f)) (q (w 0x3f43e583b1014a 0x2eac3148a270f5e 0x85c47540a5875e 0xec47bc87a50aae) (w 0x289c3d780fd0f96 0x29473b83af1756 0x18a052c3a90c52 0x155c66084e905f6))) (q (q (w 0x6642ab834300c7 0x5f467f87ac842f 0x25dc5878c090036 0x2ac3d0802d08da) (w 0x20a46ae8d670cbe 0x3f43e58bab075e 0x85a055c7a50752 0x1e94055855701e6)) (q (w 0x3f43e58bab0762 0x1143e140ab8752 0x148c095865b0dc2 0x2945d586351752) (w 0xea40558e230f42 0x1d2a022c0fd0f96 0x34406e84951eea 0xbec220879b0596)))) (q (q (q (w 0x279446b855b0a96 0x3ce06686e51162 0x34743d68d0316c9 0x2ac1d4821305f6) (w 0x12542e6810a8257 0x152c220879b003a 0x1a8c3868c330ab6 0x36400d812b0e0e)) (q (w 0x20ac5d787cf01a2 0x1143e4865b01e6 0x2ac36b8e230f42 0x66407e87cb014a) (w 0x1e7c1cf83b11756 0x15c085401d8752 0x2f6401681fd01e7 0x204c0be827f04d6))) (q (q (w 0x6c61988750f2e 0x157c2ad854b0d46 0xbec3868e490e0e 0x196c2fb801d0596) (w 0x33436b81970332 0x388c3d080450f92 0x3f43e580a50156 0xe7c1d88bab0752)) (q (w 0x21d416f401d8f3e 0x3f43e5855f0036 0x1c247bd882a842f 0xb2c17d8217122e) (w 0x1b5c0cc8bab0592 0x85e05584cf0752 0x152c3738cdd1765 0x3743a587bd0882))))) (q (q (q (q (w 0xf5c24e821701a2 0x2f343f587c307a2 0x186c321802d1436 0x33402287c9003a) (w 0x1e841d8839f0f3e 0x3f43e580ab1c46 0xb200ec0a50752 0x186c22e86430fd6)) (q (w 0x1ecc4f2865b01de 0x298418a812b0606 0x2ebc3e7839f0f3e 0xea40558e230f42) (w 0x150400d83b1014a 0x3022077c0fd0f96 0x1062095c7eb0b9a 0x7f402b810d0b9a))) (q (q (w 0x4ac01686430526 0x1f3c0cb8bab01de 0x2ac71187a1175e 0x1f2c1d880a50752) (w 0x15c08640ef81fa 0xa4c40981fd02fa 0x28c401682d70c86 0x4ae0cb855f0256)) (q (w 0x204c32d8d1d0e19 0x65c32189890bfe 0x250c10b421d8dae 0x286c60487c302e2) (w 0x3bc095821d005a 0x2ebc02287cf0f92 0x2945d583b1075e 0xea40558e230f42)))) (q (q (q (w 0x7600e80fd0f96 0x1a745938da30d19 0x204a022c29513de 0x1f3c24c8045060a) (w 0x1ecc03f8baf0fd6 0x197c6cb802d1ed2 0x744148f6b1ace 0xec41cf83af0f3e)) (q (w 0x29410c82131756 0xea40558e230f42 0x3df400ec0fd0f96 0x1b7c78f40458f5e) (w 0x11403687c3014b 0x24343e540ab8f5e 0x1ebc05587b30016 0x13cc2c580f88157))) (q (q (w 0x3f603687ae81df 0x5f460481f31dc1 0x4ac4fd802c8257 0xebc54080cd0257) (w 0x1b4c22284510896 0x1eb43c487cb008a 0x1f0c3d7801d0156 0x28fc3d9421381fa)) (q (w 0x85e1d5879f064e 0x114422583af0255 0x1e243e58045088a 0x1ebc00e80ab0f5a) (w 0x2a52095c0fd0f86 0x12545fa87b3041e 0x164c10b850d0216 0x1e7c2eb849d0ba6))))))) (q (q (q (q (q (q (w 0x1f2c0be839f075e 0x1e8405587ad0f12 0x6c06782130a3a 0x151c07e87c314f6) (w 0x1b4c09580cd09f6 0x7402283ad0f5e 0x34405687b28257 0x18a460487c91792)) (q (w 0xb4735819d14a2 0x7b432f8605137e 0x741cf83af0f3e 0x1e243e5817d0da6) (w 0x2ac3d680fd0f86 0x2ae00e87af0256 0x3b8428e80ef1501 0x3f43e1812b0156))) (q (q (w 0xeb43d7801d0da6 0x11422284510896 0x2b6323802c8157 0x1eb44c983830ec1) (w 0xe7c3cf83050b4a 0xebc3028231008a 0x1ebc32f86d1003a 0x8443d9868d0422)) (q (w 0x39ac52881b71792 0x7b4368865f0c0a 0x112c3d7801d075e 0x253400d40ef808a) (w 0x1a0c070810702de 0x11142288ea91eda 0x2ac3d280450896 0x3bc3e5800b0f5a)))) (q (q (q (w 0x161455d40fd8f5e 0x7407088150036 0x2c3d680fd0f66 0x2ac3d280ef0f96) (w 0x1e8c44b40ef8f5e 0x11600b804481fb 0x3bc2095c6d90fe9 0x1e8c0c641ed9aba)) (q (w 0x84e39787a2831b 0x2ab210bc4bf0dd9 0x1b7c07542198a42 0x52625b814881d7) (w 0x307210ec3691099 0x3e1c4a3423186d2 0x9565fc87a2846b 0x334a0abc00902ad))) (q (q (w 0x19fc02742578da2 0x96632588da809f 0x2872131c16314ad 0x10dc3d14265803a) (w 0x9ce32689ae84d3 0x47213cc64b1415 0xc2c3af411d8492 0xa0e2ab8b068493)) (q (w 0x19ba024c7130091 0xa1401642899026 0xa1e143802c850b 0xb20d4c1a90059) (w 0xa44016427b84f6 0xa56321802c8523 0xb214fc6390059 0xa4c01642ab85ae))))) (q (q (q (q (w 0x9f613e802c8527 0xb20f8c1f10059 0x1bc016407980f2 0x1ce039802c80df) (w 0xb20e6c1cd0059 0x74401641cf839e 0x6ae0d5802c83a3 0xb20d8c1b10059)) (q (w 0x7e401641fb83f6 0xb60fe802c83f3 0xb7a0dbc1d9036d 0x76403f41fd83b2) (w 0x76632683ec80ff 0x58c6fb80b7013d 0x2dc1bd42b986a2 0x1aec62640b786fa))) (q (q (w 0xf740058ac70a52 0x114475483ad0756 0x11422280ab0896 0x1ebc1d7801d03e6) (w 0x22c3d640ab81de 0x39ac3e482950156 0xebc00e865f0bfa 0x22e07787af0daa)) (q (w 0x2daa055c54b162d 0x49452382d30542 0x7ac6b2862f044a 0x1f240e0806b01df) (w 0x190414a86350f42 0xb9a0f9c79f0c52 0x196c72d42c78a3e 0xce4069860285af)))) (q (q (q (w 0xb9607f8d7c85bf 0x6e456c862f0f91 0x180c0ce83ab03d2 0x7cc00e83af0672) (w 0x8ec0db42e780d6 0x1e9211dc6030bfa 0xb9c11d86d71bce 0xb9e0f9801d075e)) (q (w 0x740f9888305bd 0x24b2173c2e7075e 0x164c06685d30a8e 0x59428c87a5020e) (w 0xb946d380ff0452 0xeb400e839f0f3e 0x1b7c2258451088a 0xb9617387b30756))) (q (q (w 0x1f2472388830f65 0xb94318862b05be 0x7cc1d5801d075e 0x1e9414e8da685cb) (w 0xb943d08009058e 0x22c00e839f0f3e 0x112c22884450756 0x1b5c30141f383e6)) (q (w 0x271415b42c7852a 0x243d042e596c6 0x29a2176c63105cf 0x1c3438385470d4e) (w 0xb940ce86050cb6 0x9744e042e58dae 0xb7e14a82de84bb 0x391c178c9e50f65)))))) (q (q (q (q (q (w 0x39dc50786008627 0x22c0f98635032a 0x2e8218cc7c9003a 0x279460c8dbf08fa) (w 0x1e841e6865b0ce2 0x3d747ad86011912 0xc640ca81971cee 0x1b840f98635018e)) (q (w 0x1e7c1cf8f3d0f92 0x13fc04583af003a 0x80c756807c8633 0x155c14887cb005a) (w 0x2d4450c87ad0a8e 0x6c330819701c2 0x654300865b1b8e 0xc6414a801d03e6))) (q (q (w 0x80c2a38cc50116 0x196c50c85570f96 0x1804330808b01c2 0xa5400e81f3032a) (w 0xeac30e42038632 0x1ecc1d7867b0a46 0x7a44b987c88633 0xc5418182af0c6a)) (q (w 0x34436b82e50476 0x1e7c1cf806b1812 0x195c26783af003a 0x22c10187a505da) (w 0xabe10187a505ce 0xabc163819503e5 0x80c3d283af003a 0xa7c18c42af82ca)))) (q (q (q (w 0xebc00e82e4858f 0xc2c10187a5099e 0x151c53042e78116 0x6c27a80d9062e) (w 0x1f2c28d801d01f2 0x22c10187a5055e 0x31f409287ce85db 0xb9c3d682ed0afe)) (q (w 0x1f2c0f0851b0f42 0x80e10187a5055e 0x3a0c6a780770839 0xabe00e857f030a) (w 0xabe1578cd50035 0x158a173c0a10035 0x6c27a80d90a8e 0x1eb400e808b01f2))) (q (q (w 0x24c427a40f9855e 0xabc3d680f90afe 0xa5434f40f9803a 0xa4425f821704ce) (w 0x58402b806b0f9e 0x38d43d681070212 0xabe07c85210f42 0x3764349828d0f91)) (q (w 0x6540cb86030c0a 0x1b5c27d84c3075a 0xebc00e81851da6 0x14843d082030f86) (w 0x36400d80cd01f2 0x37643e4428d855e 0xeb44718195032e 0xebc00e82e50986))))) (q (q (q (q (w 0x22c18585210f42 0x164c07c82030f86 0x1eb42908ed30bd6 0x65e07c8203051a) (w 0xbb60c18eef0f9d 0x12ac25a807705c9 0x1eb418583af003a 0xbb40cb808b051a)) (q (w 0x36400d828d0f5a 0x3e429087a1055e 0x1dc2bf82e680ef 0x35243e140778116) (w 0x3e603b87cb0406 0x72c0ee81651481 0xe7c07c81978ab6 0x80c3e1808b0f3e))) (q (q (w 0xb1a03bc0770f96 0x84c3e540f98dba 0x1e9410187c3005e 0x2d841f9407780ee) (w 0x7403582de83bb 0x80e0858077075e 0x1e8425c851f18bd 0x42c02b801d0406)) (q (w 0x1f3c43a8c068407 0x1dc0ad81610036 0x36c084428d8406 0xaac03588750036) (w 0x80a146c28d00ee 0x11e433e42af9f22 0x336475885471ec6 0x18141658693019a)))) (q (q (q (w 0x6540cc83390c06 0xebc00e879f03e6 0x666157828d00ee 0x16ec146c8e70f65) (w 0x66604581990b26 0x32544c685930519 0x56404581990f42 0x58c3d641998406)) (q (w 0x3e420ccc2030332 0x80c0cc87a50cee 0x7bc61c419980ee 0x2bca0f7c5d708fa) (w 0x5942e987090b26 0x99422987b30dbe 0x22c03b81990f96 0x146406b83aa8407))) (q (q (w 0x174c0838593019a 0x1e9426786d901fe 0x114c3d986df02ca 0x1dc0cc87cb04ca) (w 0x3fe10182fb0116 0x1814066865b007d 0x7cc43a819501ae 0xebc00e81fd0672)) (q (w 0x1f2c299801b00ee 0xb7c07f808b0332 0x6e03b83af003a 0xbec0be81ef0ba5) (w 0xce40f983a31112 0x99407f85330036 0x1dc1cf81990f96 0xeac189401b8116))))))))) (q (q (q (q (q (q (q (q (w 0x18b40ca865b0f92 0xce416f86030bfa 0x18a403b83af003a 0xbc3e5855700b6) (w 0xfe045801b0f86 0xb5206bc0f90f65 0x151c17840f99e96 0xeb41d584fb1c8e)) (q (w 0x18d432d8603032a 0x3c143e480cd1cd6 0x2416f87a11cfe 0x1f0c01f87a50db2) (w 0x741d780770036 0xaac046401b8116 0xf4c29c8d94803b 0x7c15a408b8082))) (q (q (w 0xb2a00fc0dd0212 0x270414f408d8db2 0x19ec361861d0c4e 0x3dfc30340ff99b6) (w 0x7ce1558394832b 0x80e143827d0441 0x99633083c70c01 0x198414882950d41)) (q (w 0x2d402180b084fb 0x8e401881b68087 0x3ea018c60508ee 0xbc27140b181ea) (w 0x13fc0ff860c816b 0x8e6036889881f7 0x21aa146c0cd1c29 0x15443442af8726)))) (q (q (q (w 0x38469788aa856b 0x74431042c7819a 0x6c451b41d187de 0x22720d8c29f0bea) (w 0xd8c6c842e58012 0xefc32089a885cf 0xbc61a8893285db 0x216213dc27b0441)) (q (w 0xc4e1388bd91cf6 0xc66180830f118d 0x230a18dc46304b1 0x5e6465886902f2) (w 0xc96461862b05c9 0x200a193c5bf1b4d 0x1b7c72e432f9dba 0x227403582948663))) (q (q (w 0x1cf4455843b0a3a 0x41c0858a87019a 0x56c35986c51b4e 0x8c434185bf0b82) (w 0x8246b58bfd1006 0x2084196832110ea 0x3cf414a43218dbe 0x1bdc2e08da7150e)) (q (w 0xda41188683196e 0x28440183230502 0x230c46488210642 0xb2140c6df00aa) (w 0x30c4056831503ee 0xd6444e80d100ae 0x56409281070216 0x92c5b283990fca))))) (q (q (q (q (w 0x7c1a282910372 0x220427e8f3d1496 0xa6c0998803118a 0x41a0fbc0551186) (w 0x340c0ac81a905ba 0xa4415581f3129e 0x2d2c3a042dd9042 0xe643df8159155e)) (q (w 0xa8c1a28ae10cf2 0xb54338848304a6 0x70449c8db105a6 0x22040fb82dd04a7) (w 0x1b7c02a88c31042 0x46a0fbc8c90502 0x349438a88fd08ce 0x46e36a86f10cca))) (q (q (w 0x2a5459582eb0221 0x208408d8da70b7e 0x232438586df172a 0x2cac66d815e8503) (w 0x57e378870b0b7e 0x369c60f81691155 0xcbc3858b9502be 0x21a4140815f1b4e)) (q (w 0x23243858b950de2 0x2a5408b87cc82bf 0x45e36f85bf0af2 0x307c5cb83270f99) (w 0x1b7c5ca88210da6 0x200c341833e8503 0x2f240b4829508e2 0x1b7c43488210cbe)))) (q (q (q (w 0x1c2c14088ab02be 0x1a0c3b341699192 0x1b7c08d88fd1682 0x26aa140c331172a) (w 0x15d416ec86501ca 0x2ec3fb82fb0a8e 0xa041988b9519c6 0x307c16e42eb9792)) (q (w 0xbec2a382eb1682 0x2e5467180bb0fee 0x2ee5e482810662 0x11600680130089) (w 0x23e2140cdb11159 0x6a468142dd82ca 0x1984664860485d7 0x2b433d81d08643))) (q (q (w 0xc9e1a28b6483a3 0xcbe76385891259 0x1d8a198c0090ed9 0x11433d86250ece) (w 0x17047478762866b 0x1d9c0228c4f1732 0xcee26e84c90cf6 0x12dc0f480690fd9)) (q (w 0xc84452869d033a 0x17043b18c530cc2 0x1ccc39b86b30d86 0x1b7c0228ae10ece) (w 0x24d4294848c80d3 0x2e243b38a870ec6 0x1324148867b053e 0x1a04246869e8643)))))) (q (q (q (q (q (w 0xd060048e58867f 0xaac0f982eb0585 0x25540f682568687 0x3cca1abc65f12ce) (w 0x18d41ab435d80be 0x340440643579546 0x24453436181b2 0xd9e3618a2686cb)) (q (w 0xda614f81cf13ad 0x6621b6c1c11429 0x15c400780150032 0x2e5467183718b02) (w 0x289c6aa8d5286ef 0xbbc36182030bfa 0x1bfc022895519c2 0xbbe14a86d10cbe))) (q (q (w 0x289a1c0c00b10c9 0xa1c35043839e8a 0x18021c2c2950cc6 0x4f21c4c29501a6) (w 0x4f636f85bb0a92 0x38fc23c8f05012d 0x26ac18b83150fee 0x21b442f854701c2)) (q (w 0x2f443408f66812f 0x33142c185730ec6 0xe2218ac0450b76 0x1d8a18bcec70cc2) (w 0xe2e31a80c710f6 0xe1a1c6c63510f5 0x19ec5c4838793e2 0xae015807c871f)))) (q (q (q (w 0x20b21c8cde511a1 0x39fc468439f830e 0x234405088048747 0xe9e0c28fb6874b) (w 0xea644f81250fcd 0x6a03ec1cd00f9 0x3e00c8015001e 0xa445c48a870956)) (q (w 0x5633d87b5053e 0x3fc31380511af9 0x1b0c33d89030dba 0x1a7200cc5bb19b6) (w 0xfc400784b50cd2 0x3bec15e40198032 0x13cc2ee839b0732 0x12d434e846f09f6))) (q (q (w 0x3c7668bfd0af6 0x16ec35986c50df2 0x1c845cc8e630d0e 0x5436e867b0f6a) (w 0x34009807681ff 0x3a0c0074077802e 0xaf609287ec839b 0x146c55980830399)) (q (w 0x73c0278d448107 0x7362fa829f0cfe 0xe6e0d586631751 0x73614881cd074d) (w 0xeae1cc83451211 0x3a1d6c5211925 0x8641d685bd0b6e 0x17bc239800e8433))))) (q (q (q (q (w 0xeb628f8c490c7a 0x21921d7c6410b4d 0x8a445243b59eae 0xd7c18e43bf9122) (w 0xd3c05b431d86b2 0x310428740b78002 0x1cd439b86c502aa 0xa542ae41558dbe)) (q (w 0xf0e21a88d48783 0x3a1e0c16b0781 0x1b7c5ca80eb0236 0xefa1e2c6ff008a) (w 0x10945ce43c791aa 0x32445c98b550002 0x155c2eb85d308fa 0x202406f84608797))) (q (q (w 0x227c01d8107119e 0x175c2e9847d0796 0x2d540008b931922 0xf041e381630aae) (w 0x311c2c98aee8077 0x119c04c8385047a 0x2f245ca800f1dba 0x16c431486f119c6)) (q (w 0x37e07586df0e42 0x22e411ec62b1135 0x138472c87a301be 0x308409a40df8c52) (w 0x32442eb847d173a 0x2d545bf85d31726 0xf0600081630aae 0x14a406f83c51cb2)))) (q (q (q (w 0x4a411e860c8797 0x18c20584a2847b 0x91416782991cb6 0x4d41a6837d04de) (w 0x32442eb847d173a 0x2dfc65685d31726 0x39640be855716aa 0x34c19c83cb047a)) (q (w 0xee294803b01be 0xec0be88af016d 0xed440980ba8077 0xec431886b0c56) (w 0x37e14e887080c7 0x217c436886500c6 0x724008403b8076 0x942008ca6d069e))) (q (q (w 0x18e4348169052a 0x232444088c50e91 0x14a403183c5047b 0x21a4315805b116e) (w 0xec45588c3113a 0x4606a80108077 0x2012031cb051015 0x91646880d58d22)) (q (w 0x1322128c163016d 0xdc438d426f81d2 0x261214ccb950cce 0x1a0c007822105e6) (w 0x3db45ca80cb0532 0xdc417740cb9a4e 0x23541284299972a 0xed601d829905e7))))))) (q (q (q (q (q (q (w 0x3c33480890481 0x2bbc39a81a90dee 0x90636f85bb19ce 0x176434182f706d5) (w 0x16ec26a85730ece 0x12ac08f42f78dbe 0xa540698193001e 0x18402e8004823f)) (q (w 0x29fc09282630416 0x12220c9c0010e92 0x2c8c0c9420b8d02 0x902131c3450327) (w 0x16ec1318aef050e 0x201c3a442418dbe 0xc4418080010482 0xec09c82fb061e))) (q (q (w 0x94209cc3b51d7e 0x66209cc1391142 0x66600b800d0026 0x4e2120c8cd04a1) (w 0x94209cc03b0332 0xbc09c82639176 0x22bc12841398076 0x125a09cc139050f)) (q (w 0x331c78642998532 0x25c3fb8ead0fb2 0x25e2dd8dc701c2 0xa4c3fb856b023d) (w 0x218c09287d909da 0x218c14c8871012e 0xec09c8865092e 0xa1468183968077)))) (q (q (q (w 0x4e60dc81fa812f 0xa661eb81c911e9 0x3a1b5c9df1009 0x202a082c1050656) (w 0xf141e3432b8176 0x2d5414e439785ba 0xe5c1dac0010aae 0x2940fb43978a52)) (q (w 0x2084461889d0c56 0x29601d8721072e 0x61443a80970739 0xa1413d40978556) (w 0x36cc39a83990df2 0x356213dc2fb0e7e 0xbec19687091a06 0x38413d88f0850b))) (q (q (w 0x2940cc85bb0dbe 0xac0fc427b8076 0xe541a181031242 0x25c19681a9073e) (w 0x9ec01d82910556 0x2942dd81991ad6 0x19c45af402b8076 0x5242e0800e814b)) (q (w 0xd146db805702aa 0xb4439687e10216 0x14a40758165024a 0x22ac44c803b0536) (w 0x60441641038056 0xb045f341558556 0x55419687ff017a 0x49406687e10686))))) (q (q (q (q (w 0xa444a78159020e 0xaac29480eb020a 0x1b7c01d88ab0206 0x2f60158899103a) (w 0x2843ff8db3074d 0xa446b5821101d7 0xe0445985bb103a 0xac01d836f017a)) (q (w 0xe7c09287e08207 0x207405e81030556 0xae01d802b1132 0x1f04461862b1139) (w 0xdbc0bb805b01c2 0x142205ec02b0076 0x22a444c83d302a6 0x2f601580bd115a))) (q (q (w 0x22641e9862b0171 0x2f407186cd005e 0x3ca05cc02b0076 0x34c4a780ed02b2) (w 0x5dc02d86290b62 0xac1b787210522 0x2f601d80b90556 0x1654284848503b1)) (q (w 0x294c0e38a8d1ac2 0x22a445583d30c56 0x2f444c8879115a 0x7d205ec02b0e42) (w 0x20741cf81c31a62 0x38c04b802f0d82 0xac05c82ab017a 0x12c007402b8076)))) (q (q (q (w 0x1b7c3788b95022e 0xa6c67884a08077 0x25e0be88f88097 0xec43885570095) (w 0x14cc3fb807707fe 0x2744015809701c2 0xee43b281a4812f 0xadc4c58561045a)) (q (w 0xc2c5028249021e 0x2e541b840b981c2 0x40e0ac8754817b 0x3b2408183151015) (w 0x12e466285ed017a 0xac04b851f0b76 0x13942618dc28207 0x26aa082c5471c7e))) (q (q (w 0x151c05e810514f2 0xac08180e1198a 0x25e04b85bb0dbe 0xc24459803b0ffd) (w 0xee43280770616 0x9fc1bd82250691 0xac4159802302fa 0xec14d8865115e)) (q (w 0x8e04b802b1156 0x12e41c28db315dd 0xac36f80230b76 0x2f24264402380ee) (w 0x7ba01dc2fb0616 0x25e3d182550aae 0x272411288bb01cd 0x41bf8097110e)))))) (q (q (q (q (q (w 0x232201dc03b02d6 0xffc01d870b0172 0x221a01dc0230056 0x14fc36040118022) (w 0xbec18583090992 0x8c01d86cd0022 0x27845e98c6a8023 0x53c3e088e5004a)) (q (w 0x131443683ff04d2 0x219c43484c90aae 0x444358497109e 0x2192008c0230056) (w 0x117a008c0110ff6 0x231412840238622 0x1140ab82f2804b 0x4401580250782))) (q (q (w 0x21a40ab80de8077 0x401d886d1026 0x23a01dc0110056 0x228c0c184310ae6) (w 0x147c0cc84bb00f2 0xec43658070808b 0x1c619c86010bfe 0x55c015408f8cb6)) (q (w 0x3a04bc1990022 0x6642c1857300b2 0x1662dd8cc50a3e 0x2e640580db0321) (w 0x2d543a48bf70fed 0x56402c80010172 0x25c662898d0a8e 0x25e01d802b0b76)))) (q (q (q (w 0x5c0068013007d 0x2324299880a807f 0x288c1d889ec8173 0x36e01f8156817b) (w 0x21f406d87490991 0xec01784971176 0xee008802b012e 0x219440e815703a5)) (q (w 0x4601580110076 0x23a01dc5bf001d 0x49c396408f85f6 0x13204bc29b05a2) (w 0x54c026c1650f22 0x1cd206dc8ab115e 0x3c2df86f71b66 0x2b4148893518a6))) (q (q (w 0x37e008802b0dbe 0x3b40fd807303ad 0x39e14880ad043a 0x5dc2628a711625) (w 0xdbc00080e101be 0x36c45441038022 0x40c45680df01b7 0x22cc34180ea81bf)) (q (w 0x37c25c83810d3e 0xa4401580ad06de 0x37e08180770022 0xa440f982eb01cd) (w 0x12f40c540e78556 0x824341869f157a 0x2072075c875129e 0x3ac073403f807e))))) (q (q (q (q (w 0x37c05682910556 0x4601f802b0022 0x187c31183f504cd 0x95c671402b91de) (w 0x444498ddc81bf 0x252c25a800e81cf 0x16ec66d86c3071e 0x5ec00740eb8f6a)) (q (w 0x23aa081c67b0ece 0x17fc301865b0762 0x4162fa80d30672 0x2e5408d8767001d) (w 0x88415282c8821f 0x34c19c8369006e 0xa7c01f85f5027e 0x49e1798870822f))) (q (q (w 0x44082c29f0209 0x4120a9c55701ce 0x43c09341058aae 0xfc08286dd0cf6) (w 0x3772082c01101ce 0x21a40aac0110576 0x98c4334105820a 0x35a0b5c1050f46)) (q (w 0xda466782210552 0x34c19c853d0a5a 0x1b7439085f5027e 0x5aa06bc1d1053e) (w 0x17d40bf415382a6 0xa7c0a988b702d7 0x4436e81050cf6 0xa7c5438102820b)))) (q (q (q (w 0x2d3a0a9c2910cf6 0x2e240ac83210932 0xa7c02a894f046a 0xfc08282ab0522) (w 0x41607380110dba 0x47c06b81f1022d 0x1ed436e803f1bba 0x35e08280e70022)) (q (w 0xd7c1ea8ef91b29 0x41627e859f15a6 0x2abc08580d107f5 0x59439684fd05a6) (w 0x1e1443241178536 0x19ec08788b302a6 0xfc00886dd01ce 0xc051411f81ae))) (q (q (w 0x540ac84991156 0xaac148894f1712 0x22a414f815510ca 0xfc00880e7023e) (w 0x944438400381ae 0x344c76482448023 0x39e714883281af 0x47e18186e91c3d)) (q (w 0xb546d883450149 0x83c11040a58382 0xa94153812082ab 0xf343628eec8243) (w 0x2962dd8939014a 0x24619c82bf0121 0xe62014c02900fd 0xb2c681819d04ee)))))))) (q (q (q (q (q (q (w 0x1fe19c88750122 0x346a048c901006d 0x5ee46888a500d6 0x30220bfc2a51405) (w 0xb520c0cb4b1f32 0x2a24189818106e6 0x2920c1c62d0382 0x70407740a58c5a)) (q (w 0xc645d88e2081df 0xd645ff41919512 0x13220ccc4fd0212 0x34d445241a5852e) (w 0x70e00186311586 0x70c51480bb11a1 0x70e001803f0c5a 0x1f6a0e3c527001d))) (q (q (w 0x2e0c5fc8b930156 0xea0e8ccad02ca 0x1b7c5958b950236 0x33045ed870c8077) (w 0x39c3b9411b8aae 0x41af8359168a 0x2ec46a40e78536 0x343407341d3807e)) (q (w 0x1e8c0bb81d30006 0x3942ac819481cf 0xd7c5a2831d0eee 0xb8c14d8d0d0002) (w 0x5dc00181d301ce 0x39ba073c34f0f46 0xc01f832b12f6 0x16fc07282fb001e)))) (q (q (q (w 0x254c4e481e70b82 0x39c111819f15de 0x70c36f8003007e 0xd141a787a302ee) (w 0x24dc5b2868881cb 0xec43885330172 0xfc3d1817701ca 0x2e61a78003068a)) (q (w 0x13a2072c8c71495 0x742010c0211762 0xc37f85571a9a 0x3c7c0b440b98172) (w 0x232445b803b0dbe 0x22da073c03f0f46 0x391c51483cd1796 0x18b431888c3113a))) (q (q (w 0x1c840fb41958006 0x16c45b8819033f 0x2e407386ff032a 0x18ec1c340b9868a) (w 0x12e433d8e630b92 0xce01981888387 0x5ee46880a502f5 0xa0e8c1b30589)) (q (w 0x564204417b82f6 0x151c32e85eb0f7a 0x12d422b87090e0e 0x7f479e81d083a7) (w 0x6cc01941d190d6 0xce293866914be 0x74414583951df6 0x1acc00181d305f6))))) (q (q (q (q (w 0x19ec37186c70d86 0x1cd437b800f0e6e 0xfc36f8aef19ce 0x6ce01781770b76) (w 0x16ec39b867b02f6 0xbc1a781771a4e 0x71a0bdc3450172 0x2b0c35986c30dee)) (q (w 0x1b7c2dd80eb0e6a 0x18a46738003007e 0x1b340e1889a838f 0xfc3168631038e) (w 0x16ec57741c38006 0xd3c0bb41c78dbe 0xbc0bd8223038e 0x2e601f83450172))) (q (q (w 0x2e0439b417b8cb2 0xdaa0e8cb2b1bca 0x74e468886b1aae 0x75e69a833b10e1) (w 0x164c0018b0d03a6 0x74e2df85c1001e 0x23541c88335077d 0x17040e9803b10e2)) (q (w 0xc01f80e703a2 0x1bdc019800e81cf 0x1cd434086b30d86 0x21ac6b582850e6e) (w 0x122a019c6df007e 0x862ab8d4d0042 0x74e37f80030172 0x1bfc0e9819f10d1)))) (q (q (q (w 0x74e05c817b01ce 0x79e6ee8f2f04b9 0xc0e98de51186 0xe420f7cd110172) (w 0x79c001803f0176 0x1bfc01041f18006 0xc0e980b903e2 0x2c344b5402183de)) (q (w 0x84434817903ee 0xfc39081d303de 0x22da010c0b90006 0x2e4010817713ba) (w 0x27740af402180b6 0xc1b78379061e 0x39a0e9c0210172 0x39e02d817703e2))) (q (q (w 0x1c120f7c29b1e05 0xca0f8c709045e 0x7c2019c1771a86 0x2e407385571216) (w 0xea0f9c1d30042 0x5e40fb8d03161a 0x74c0bb81f310d2 0xfc39080210446)) (q (w 0x8602d80b90006 0x339c39a86f7001d 0xe2a01dc5bb0dbe 0x3794468867b0f6a) (w 0xc1bc82fb0196 0x32e010803f0172 0xec33d8d7f1009 0x64201dc5bb0e6e)))))) (q (w 0x3c59181310a8e 0x201444f8d7f05ee 0x16ec000836f119a 0x79c188803b131a) (w 0x379406583110076 0x841bc837d02b2 0x1dc0b90006 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,67),(1,17114497064),(2,1176501089039917271056484411686916),(3,207993875794555023565875363844),(4,1745097),(5,16980385985),(7,14631420108),(8,138551351017578),(10,1148544913673560104),(12,5172603778213643898598333277913261),(13,9798992004),(14,9298122889581065306152),(15,3557179397),(16,9408848400463614877744),(17,68725181521949),(18,15033172033),(20,4219236426773901274538279150075945),(21,74357498236005668642996367),(22,8560081975006121230376),(23,15100207189),(24,4949492319301976595413297862713385),(25,347129557137445387369586756034942835621940),(26,137997098778716),(27,73753035303672658330419349),(29,77076954055204606306689072),(30,3911007016940120408096),(31,1736867),(33,7674638256168252833927),(34,574472188497092523602652307496),(36,626467785730337810705343070260),(37,4612100396327182442516),(38,477438191860432983),(39,1040435979339817095),(41,68010194789996373361197108),(42,1148544913606451296),(44,1148541614467653789),(45,6980034645),(47,139649050722388),(49,1134992876326363189),(50,1144037457097556040),(52,42374254122188759253699946481671544870),(54,16980287575),(55,79723788034088),(56,71335183493280218613456948),(57,110510113611816),(58,139103321989173),(59,1335349),(60,110510650499112),(61,483381),(62,60452748093337568881442856),(63,5172492347589442752993755727822889),(64,314474552821496182661750202385),(65,123709488275616),(69,1764750396224299499497015348617234),(70,7859159749997756579892),(71,70123748560647611488903220),(72,4949482411549683983873408609984564),(73,1144000075715485717),(74,4685909891718393954325),(75,262474421747321311995067990020),(76,1035937875927834652),(78,17613609744134317460637572168098660356),(79,8523358268),(80,8389042205),(81,1148545463832264791),(82,9408852905719019397161),(84,47833655091207),(85,68725987041312),(86,15638011944),(87,9076843046387410395271),(88,7859182271294428389428),(89,144297005485757288962770558487691243569168),(90,1013427578130653271),(91,7114072096),(92,1148534458916790320),(93,1148557007630123072),(94,8560027909265772159036),(95,262468980880201815603684622340),(96,8265105201110352314453),(97,139652204494901),(98,1013427576855248936),(99,15503909071),(100,1144053407936053374),(105,11073388584),(106,1139537164662259740),(107,8486515639903349907509),(109,1008923978503086164),(111,1148557008704274632),(113,1013427578131193942),(114,262463237744585287182563033092),(115,631417127703420350219290148926),(116,139103322161238),(117,9408884439714115543202),(118,8560118009300698333224),(119,3911178174617419587592),(120,5839044670),(121,1122336),(122,117108525670452),(123,117107988668468),(124,140195182403622),(125,139095066730549),(126,8322375767),(127,9408879932815147802814),(128,436884902144081949),(129,1148545463832207564),(130,252569087675405498722608807940),(135,77078356160950271567216692),(136,16980082875),(137,9002839860471584153652),(139,459420492735356968),(140,35738289143837),(141,13429792688945993580588),(142,572014334193311791),(143,563003285439995957),(144,122607560253492),(146,598033),(147,16913006716),(148,16979255381),(149,959370085729984564),(150,4686036001855554265096),(152,1148541614803247264),(153,68723033915421),(154,1842030525603495980),(155,1013427027636887700),(156,8560118009300697546791),(158,631418941572179510276503748808),(159,15503564852),(162,5111711971772292256281481385705525),(164,923344037020311688),(167,53332153114692),(168,64382863906313925882445969),(169,1148544913002471464),(170,5172623589183318235867086624931892),(171,1148557006690598964),(174,5839142991),(175,9408848389469840867369),(179,9408879926766961434786),(180,9408848389469840867381),(181,1108016365787996247),(185,3579091728801565245449),(186,126455515504777),(187,140202094542912),(188,8265109688217842221120),(189,1148534458916806704),(191,74357940935341591244529716),(192,14942245545809667235872),(193,32040334631912962227970089),(196,8707732500884695056524),(198,702629718503645212),(199,314473645979548504753575411756),(201,37781625380359987836321832),(202,9408848400463682076757),(203,4612163453320444960834),(204,3911007010341842657288),(205,17114833059),(207,77078319168370286485373024),(208,127008694264009),(209,4612122914325319295017),(210,77076917161763740505129046),(211,9298167940976811319452),(212,95118829191208),(213,11611185192),(214,53330676531260),(215,123155771826209),(216,127007888285736),(217,631417429935172502996862369836),(218,11074052148),(219,774709854475821097),(225,9408852904069013774422),(226,139104194666697),(227,9408852905718281765026),(229,563008234047856712),(230,571996307606765938570853326888),(231,127005338427432),(232,77077212323179718739738665),(234,1148475086497046569),(235,9408879913567720742976),(236,20937592538597162213973322438581534738),(237,562985691710398505),(238,314473646126955815360006520848),(240,123709488275657),(243,140203236253737),(246,139101711376572),(247,68723033874473),(248,68727664771117),(252,6789194543930004275240),(253,8560118009300832780328),(254,12886417449),(255,139103723774005),(256,9003074085040836747317),(257,102266460979240),(258,1639378990081204277),(261,631423777164741471153597423708),(265,53332153114677),(267,1013416028762390664),(268,1148541614333436064),(269,1135012671898640437),(271,9002853371271070253108),(272,102266259734690),(276,477434892520071234),(280,1148555360443310255),(284,1139520662726672456),(285,73753035303663857673084969),(286,138553498271809),(287,5704589317),(288,15435874369),(294,69825900986415),(296,868417),(297,42374132316308372414724405368986288169),(299,1139537714150539464),(300,490934144717930540),(303,139103322153148),(306,127557644689572),(311,1013427578130628694),(313,33551455035463848864268334),(316,4021795574921199894572),(318,114362968186920),(319,53330676514864),(320,8486457097507515826217),(321,309517049787042104611669819408),(323,14227767361),(324,5172635964956933644354340502487104),(326,1013428127954141205),(327,8302025744948517314766),(328,12953460776),(329,11879456808),(330,1908776),(332,57181517455367),(334,563008234047840322),(335,15638257704),(338,12550823988),(341,106115287646248),(342,8523359642333554999349),(343,8302003224200056979520),(346,1148544913605656640),(348,69826102444097),(350,138548129792073),(353,846777896022474804),(354,9002857885867223318580),(355,8265109729449125257237),(357,9002857882567748780084),(358,69827377741886),(363,130300517253171),(364,9408879932814342496418),(365,12886417461),(366,6510256181),(367,124257967702056),(370,123159597285448),(371,1040494),(374,118761014763656),(375,9335065932173699252264),(376,38388006936220543708831804),(377,16912449601),(378,9002984002601856114836),(380,631407757643117854173751951514),(383,1139548159443697837),(386,572015433302425665),(393,14905446628855235551270),(395,8043739796121449824296),(397,490943490566766636),(399,307041168527758110209454997532),(401,869298643609600157),(402,1035951073892573280),(403,869298092712796223),(404,139100906020916),(406,106115557072948),(407,65894390228328969214861460),(408,1135024212408016937),(412,2007092),(414,139100905775156),(415,9408884431467107180720),(416,1135033564229763177),(417,77076142290418558675877928),(420,32038932580268223836233732),(421,76776087749504217673031745),(426,571992889958408224),(427,1139537713546404002),(429,9408979012007084335266),(430,1144053409076199508),(432,76776124557403081585106965),(434,139652271947848),(435,139105067139236),(436,1108012517094187048),(438,495453140528119849),(440,1139534415615680718),(443,140204712927447),(448,1139534415010627648),(449,139103791710372),(450,13960060968),(452,129755525840936),(454,130857387696333),(455,9408970008657193992354),(457,8523409190181766955072),(461,127007888613416),(464,262470492295739760873408970758),(465,9298194909239469219881),(466,1135033560404377653),(467,68009198652316040866054301),(468,126457260146790),(469,604173076778830475428352131093),(470,8744770119065946103968),(471,123708548448429),(474,8389402709),(475,436895898267099168),(477,1459212463857246212),(481,138551350878261),(484,990910129816969349),(494,139101174472756),(495,2150148367250544283765036835766278),(496,98530332314965985013850118),(501,68727664648261),(507,1148544912935469256),(528,1134992876326625333),(538,105561505751093),(544,15053020595190753755202),(547,8117504253867792375965),(548,6509895697),(551,9335043411426850447508),(553,8523620444),(556,97926828689894800309157892),(559,68725181480989),(565,9298118361792853803060),(575,562985691106377760),(579,106115556941909),(581,477415648314859524),(586,1787969188669833225),(612,138552828133500),(630,696349),(638,507957),(640,68725651234869),(641,8302034751048126046365),(648,37480611406061045452939292),(663,139103322054832),(665,6510256157),(668,4899381253),(669,9335007370531914924084),(670,134155922415817),(672,68725986730013),(674,314474552821523201510735331372),(676,9408852906269715611783),(681,3557031941),(682,8302030245798761529416),(693,1148541614735728785),(694,2515281262251981731506388558430236),(714,6510305367),(737,6510157841),(738,990909030104375317),(753,8781713155605829156916),(756,572025879400980509),(764,1013430876733251649),(765,101553347930352102320373776),(771,1823994134176776196),(774,139103657705574),(778,58830784634918),(786,9408879921819226218658),(791,56629748113444),(795,4990007617582904262690735348285575),(809,1480779323962796200058799742124041),(822,1144038014773264510),(827,1013428127953821748),(834,17046528094),(835,1148544913673674942),(870,1035951623716372582),(876,16443416628),(877,869295894763405364),(885,459414994304696340),(887,130300651741276),(894,9335178530960543547549),(901,139103255052384),(909,139104060407996),(911,6510272582),(918,794644),(923,140203706269886),(924,4685941425713019625513),(926,1008892084881104917),(927,1318932),(929,1787965337157812228),(930,64987585093062865529241641),(931,1751958533056086060),(932,68726590816321),(935,178283314408939000453610389508),(936,1035937878343753792),(938,68723839246368),(941,572010485097168925),(942,712771),(946,2662693),(947,140203706245335),(949,3252519),(950,1135017065582436393),(951,2150173130585465956269840052797468),(952,1139534415682797773),(953,1783483730447679532),(954,68726725025851),(955,1819512527466643500),(957,1013430876934693071),(958,1134992876326264853),(959,4094124070),(961,56630687899713),(962,116556621840449),(967,3318085),(969,3252551),(973,14610298737421724516418),(974,3318097),(977,8322211925),(980,69827176546369),(986,140203236532443),(1001,1139511872674177076),(1003,68723839246356),(1013,468418346611146793),(1021,532533),(1028,68726725238869),(1032,9371986438069853077588),(1034,69823350874141),(1035,9335178535360133562461),(1036,123158187999295),(1042,309517049491786097645614063637),(1043,69827377619015),(1056,2150158270771006118239077111218180),(1060,574474001959604417141375287428),(1065,4612163440123956338729),(1067,563017027187785773),(1069,4612163432977130758185),(1072,8117535783463230349364),(1082,106115556941876),(1089,1040437),(1091,4026966036),(1093,314468808874110320605791567888),(1118,1035941177416278183),(1131,69827377856572),(1135,6510092348),(1136,562985691106353184),(1139,8523849822),(1142,38387158331941711673573380),(1144,5704745013),(1145,846777894210412596),(1147,56631157776457),(1148,5704687648),(1149,8523849825),(1150,1139514621251829812),(1151,9076811516241478590662),(1152,1022420481855488052),(1158,1040481),(1160,58830784897094),(1161,1148475086497046601),(1164,57181517430825),(1165,8523538517),(1167,8523358261),(1174,990910129817288852),(1175,1842008535035191302),(1192,9002839860471583375411),(1193,3557064724),(1195,139104060145843),(1197,262470492037476332793191841836),(1199,9002857885865813893172),(1200,959370087072161844),(1202,7933005284632488460420),(1206,4899479593),(1207,12684009508),(1208,140204712370228),(1210,968391031362986036),(1214,14905446628856040955950),(1215,139103321694260),(1222,1148541614467653792),(1223,7859209280796557885492),(1227,1040471),(1232,1071984268421759057),(1240,69825498636353),(1241,468430990793490473),(1242,69823350833184),(1246,1139527816062410804),(1248,95668719894569),(1251,69827377741889),(1252,4026966052),(1254,103908211408928),(1257,4161183782),(1262,53330676531248),(1266,69827377856604),(1273,6375858196),(1278,130300517498972),(1279,73753035303646265017843804),(1280,584376011005927966967048994868),(1283,20771337580030681127413450389388836868),(1284,1044952223887433780),(1288,5704687652),(1295,130304812507261),(1299,139103792021668),(1300,140203236450505),(1302,71333560125763489279221905),(1303,88255421988844984502124548),(1307,1044959372659425413),(1310,1040422),(1312,53331616145440),(1313,8117540287063797563444),(1314,1220640),(1317,434214),(1324,972894630654926900),(1325,62870636653085369849487502),(1339,127558516842548),(1343,532488),(1348,468414496642506790),(1349,69825901289545),(1350,495453140528324678),(1352,77077507516134644167376937),(1356,8523409190731657134287),(1363,68723839246372),(1367,262149),(1368,1013427577928990736),(1370,9076870067985173766183),(1371,1144052858179518559),(1374,130856984846512),(1376,436889298781052948),(1377,126457259827241),(1379,16980590780),(1380,130857387614409),(1382,9076843046387410083975),(1385,6308945958),(1387,139654889177175),(1388,127008023036070),(1393,1139534415213011092),(1397,69827377872958),(1400,9298059818841827450941),(1409,8389140509),(1410,4362510365),(1416,17614238560733868883469583798646128644),(1420,1040478),(1425,507923),(1438,1139528917520589001),(1441,8523227183),(1445,2751725575),(1446,4899282976),(1449,262462633392378466706752110620),(1450,8389484636),(1452,237576),(1464,1040453574143418569),(1468,77078356160941475810156706),(1470,68725651152941),(1471,68725651284027),(1478,328798509677649940),(1481,563003285440143392),(1482,140204712845519),(1484,140203236507838),(1486,1010196854899825853960200667180),(1489,572024229395554336),(1490,572025876515348512),(1494,68723839295520),(1504,572024229395554366),(1505,1144020420103487504),(1507,8523726907),(1508,17114833084),(1510,40136872591401),(1515,4095636594410358423596),(1516,14905446628855839596585),(1518,571992890025566240),(1522,68725986951197),(1523,9408947485158948569250),(1534,106115355779234),(1537,16980386011),(1540,40134926139412),(1543,53331213426729),(1551,140204712829133),(1552,4362461216),(1559,56629211316271),(1569,119859250946199),(1570,53332622778385),(1575,1148544911525945506),(1598,1013430876934512785),(1600,2150168177918503742550628840783876),(1601,58337607609948269104570513),(1603,1139528366354661440),(1610,1013431976379097248),(1617,335889),(1622,68725986992195),(1624,6509994013),(1625,6510092308),(1627,140202632265903),(1628,391859351230611484),(1635,12886081569),(1642,434205),(1643,1013431976714305681),(1645,140204511650014),(1648,16980590812),(1658,9408879931164470018088),(1662,6510272597),(1663,1139540462862344349),(1665,140200686117036),(1667,7181320242),(1669,12684271669),(1670,46732801286149),(1677,56628070391816),(1680,14965989458),(1691,4686036001855420047430),(1695,572025879535558743),(1697,1148555359436914878),(1700,6510313559),(1702,16912310364),(1711,5839044627),(1712,56630687899667),(1714,57181517258799),(1717,9408839394919600980130),(1718,56630687973449),(1720,311315),(1721,563017029335531597),(1728,1044962115666501694),(1735,745559),(1736,8523726910),(1742,274853519207743932435632537604),(1744,1324114368895713286),(1749,262470492037476332790507159556),(1750,563017027993190445),(1751,60480119693350),(1752,60480119693353),(1753,1564725),(1756,954848886936477746),(1762,1648378493358686257),(1764,3837341644433029365768),(1773,9999654948),(1774,17114652838),(1775,9076870068535266394247),(1778,6912720937),(1779,46734143561769),(1781,1148555359906750654),(1784,1368191),(1790,2150190453584585937947240675246101),(1791,563003284097843253),(1792,68725987065885),(1794,5838544903),(1805,2398355985748044619813),(1816,68725584339004),(1818,532500),(1827,17114652870),(1829,9261310487124506099878),(1833,53332153065545),(1837,68726725247027),(1840,8523669545),(1845,134156258173124),(1847,1148556451766411303),(1849,17114652711),(1853,1819512527936544812),(1855,56630687899689),(1878,1013431976714281105),(1884,2535563671855448907461402672087084),(1891,119861063303365),(1893,307041168638452088749129244700),(1911,4899479569),(1916,6308945939),(1917,12415574057),(1922,4899282964),(1938,1035913683047981077),(1942,140203236516047),(1943,17114652807),(1945,16980435108),(1950,6912647209),(1958,436891499951816733),(1984,50583239565331),(1989,6510157865),(1995,69827377504309),(1996,1824004582758588422),(2002,9372080965826292457557),(2004,563003284903239712),(2008,2068969203677620443952951140073476),(2010,4899209223),(2015,47833453944865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2579618 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32e45d80010e91 0x8401d80e90992 0x18d4075403b80b6 0x74411181b28323) (w 0x5dc2dd803f038e 0x122a0e3c00300b6 0x21ac6818223047e 0x71c0f38003119a)) (q (w 0xec05c80031bca 0x37c45240218042 0x35cc12c403b9452 0x7b446840df9cb6) (w 0x27244a982fb104a 0x233456189d303be 0xa7446841c78c5a 0x233443581c702ae))) (q (q (w 0x18b405c803f1586 0xc0008021032a 0x39cc4e9415782f6 0x40a0e3c1570172) (w 0x18a433d85e30cc2 0x39ac16b82ce8207 0xec46ee83390372 0x5dc3d1814f0aae)) (q (w 0x5ec0ab81c70206 0x2e601080b9032a 0x26340ac8f25020d 0x1b345618059029f) (w 0x2e401080030c5a 0x2e401781c303ce 0x2e72010c0030042 0x2e4c2eb85fb0936)))) (q (q (q (w 0x1e743db811b06ea 0x2dfc3bb8747026a 0x23f205cccad0aae 0x1b7c5e4810f0d06) (w 0x47cc8cb2821f 0x39bc46a83128237 0x43c0be8b4b0236 0xc010803f0ff6)) (q (w 0x164c1a28cb6826b 0x23f440080c10202 0x2f2417d8d0b12e2 0x4d4264805b007e) (w 0xc1b7815f0183 0x1a43388db08203 0x2ec4688e6f10e2 0x16c0bb8003007e))) (q (q (w 0x1a608080e7068a 0x343408f8f8101c9 0x2df437f8d4d0002 0x9b405c40bb8aae) (w 0x1bfc6a680b984ea 0x37a072c55716fa 0x37e35386ad0542 0x37a080c0010539)) (q (w 0xb3c24182a11d72 0x440c836d1366 0x9c46b281c1118a 0x230c45b819f10d2) (w 0x16c03486ff076a 0x43a034c0030042 0x234445c8bc912de 0x2df405c40df8f46))))) (q (q (q (q (w 0x40406f40b98aae 0x18b4466803f03ca 0x5da06fc0030042 0x37c0ca410199fa) (w 0x79c0d2406980d2 0x39c1a281d681bf 0x57a060c0690182 0x1a400180c100aa)) (q (w 0x173c4d0800e80ab 0xca060c5930b7e 0x178c060865b006a 0x9ac31a80c703ce) (w 0x155c034867b0c12 0x15405d80e502ee 0xce02d80030042 0x2a9c18588191c35))) (q (q (w 0x5e402a86ff033e 0x22dc03486090e42 0xd6019800300b6 0x3c37b85bf1a85) (w 0x31c0f385e30cc2 0xcc45b80350cf6 0xce034800300b6 0x1e8c01d860901bd)) (q (w 0xc019863100d2 0x292c0818100806b 0x1bfc2ab8d4d0172 0xcc0f18069006a) (w 0xcc0ca80030042 0x60201ac3770067 0x379418988a506e6 0x234446a8e6f014a)))) (q (q (q (w 0xcc0008021006a 0xcc01f81910006 0xd6019802f04de 0xee79e832d04a5) (w 0x35ac36f80010e42 0x5dc2dd837710e2 0xcc01f802f006a 0x1ed400c40558006)) (q (w 0x15200cc2110cf6 0x35ac00c88d10c5a 0x5dc2dd837710e2 0x9ac001803f006a) (w 0xd6019802f0042 0x160c2a3820b001d 0x60a02acead0ad6 0x90400081c10c2a))) (q (q (w 0x22843a440698006 0x1a60348001006a 0x1a402c80a51009 0xc01980350046) (w 0x8e019803f0322 0x21f445d87490069 0x8e0198023005e 0xea43ec887504a5)) (q (w 0x5dc00086df0e42 0xc0198023005e 0x12fc02a4069807e 0x9ac0928de700d2) (w 0x16ec36f80350042 0x8c0bb800307fe 0x6ca02ac033005e 0x35ac6f28223068a)))))) (q (q (q (q (q (w 0xd1411281b280d3 0xd40108de50c5e 0x2e600180330046 0x1ac05c8f250211) (w 0x227a02ac00300aa 0xd401f886300d2 0xbc01181770b76 0xd602a80030066)) (q (w 0xd402c80a5029d 0xbc01181770006 0xebc6b540358066 0x16ec00c8d6a80ab) (w 0x5dc01f81908033 0x166019802f0046 0x18b4561805510d5 0x5dc2dd8059006a))) (q (q (w 0x9ac019802f0046 0x86001803f0042 0x8e138830f06fd 0xce1a3830b10b5) (w 0xa1a01ac38d001d 0x1ed401a40558042 0xec3a240358cf6 0x21e401f87210dbe)) (q (w 0x8402a88650c5a 0x8445680db0006 0xc0f387368077 0x12dc3f040598cf6) (w 0x19a444c869d188a 0x164c2e0800f0c4a 0x19ec3b3803f189e 0xc390874500b2)))) (q (q (q (w 0x154432803b1156 0x79c00140598042 0x2ad428440698076 0x37ac2c986c315a6) (w 0x19ec36e80691732 0x8402c88a90076 0xc0108a908077 0x2b4c07c828080b3)) (q (w 0x18b40e080591152 0x8401d8003115a 0x313c00c81668007 0xfc01d800305b2) (w 0xe010805510ca 0x94200cc0670ca5 0x15d400740218786 0x1b7c60f8b9516f2))) (q (q (w 0xfe18b800e8077 0x8202ac2251cf5 0x8600180770076 0x166001819b0075) (w 0x14428c406785e6 0xa540164051917a 0xd3c0c9402d81a6 0x83410380699142)) (q (w 0x19e033807784a2 0x5c00680130035 0x4e3a488a4801b 0x2ac5208fa91b55) (w 0x1cb40b2853901a2 0x400940178532 0x21ac00b88708027 0xec033886310da))))) (q (q (q (q (w 0x29600680010006 0x29405cc06710d1 0x13f2052c0030012 0x2ee45282bd064e) (w 0x5e08b8911002d 0xd7c04b40c1879a 0x22840b284fd0aa6 0x6746ed40db913e)) (q (w 0x19a404481890296 0x1a040078c430b12 0xd1439a87370dee 0x36c060851909fa) (w 0xec26783330176 0x88c10a80010006 0x22600686df17ce 0x150429c8807012d))) (q (q (w 0xe9427e8a4b0496 0xec044842101b6 0x2f9c11180010006 0x67c004800d0dbe) (w 0x34001803b014a 0x182400081168113 0x2963a48178812f 0x25c05dc8c51192)) (q (w 0x4001803b0e42 0x22600680890c12 0xec438800900cd 0xb204bc00d0006) (w 0x1e6c3a18d710372 0x3ea4520829300ae 0x1f64557810b0156 0x218c14c812502ca)))) (q (q (q (w 0x4033886d10d6 0x2405c80970112 0x1440fc40678006 0x6c398806f0d02) (w 0xb140c580f70d8e 0x1b6c4b083430162 0x2f9c155832d0352 0x133c36f80670522)) (q (w 0xc04480090db2 0x1dac6d04051801a 0x3ea4003879b0546 0x2dc4318fb51482) (w 0x59455780ab0e5a 0x81c034886c800f 0x3ed45884067841a 0x1c4318f4d019e))) (q (q (w 0x2ac5578067016e 0x426e81650e5a 0xec0a981270c12 0xc044805116e2) (w 0x23140524007801a 0xec3908127000e 0x1440a986090002 0x1d42003c00d0006)) (q (w 0xc00480070042 0x2641918a2c8043 0x99434084c10a82 0x198c0d583850d32) (w 0xc9401d83410c52 0x2f9c10882910006 0x84004800d0dbe 0x29da010c0070006))))))) (q (q (q (q (q (q (w 0x2f9c155832d1202 0x2406980770ea2 0xd0431486df0042 0x3400180070076) (w 0xec3fd88708043 0x146006800302a6 0x37fc2a983c30691 0x58c553847f044a)) (q (w 0x14400181530076 0x350a028c00d0042 0x31c6d981cf0512 0x18a40288ddd0bea) (w 0xc0108153000e 0x401d87210176 0x3400180210c12 0x4fc0e78154800f))) (q (q (w 0x1460068ddd0bea 0x1b7c01080070db2 0x42a003c003099e 0x41c47080d10032) (w 0xc2c23f837b048e 0x80c14a833e8033 0x4f434087310df2 0x1b7c28d81e1099e)) (q (w 0xa7c0754021801a 0xc0038021001a 0x860f78198800f 0x76a012c02510d1) (w 0x1db400340338066 0x19e00680030076 0x218a034cf8b000d 0x1c03488a10066)))) (q (q (q (w 0x320c22487de80df 0x85403487fd0666 0x150477d806f17ce 0x3400386df00ce) (w 0x76a037c0030012 0x18c40cf8869069e 0xec03788c9000e 0x1bc172800d0006)) (q (w 0x24033403b8006 0x4c43140678006 0x19c45086ff00df 0x94c44f406780d2) (w 0x2f9c196813f1586 0x1b7c390806900ce 0x34000803b000e 0x9401dc0030012))) (q (q (w 0x1c318819e80cf 0xc02c8009113a 0x42201dc0670076 0x2f3403583b1051a) (w 0xec47f83cd000e 0xd6a02cc0030dbe 0x140c3fe4067801a 0x2284019813310c6)) (q (w 0x3ac56140338536 0xec0f080070c52 0x227a034c00d0006 0x13dc2aa8a991232) (w 0x229401986d9131e 0x15240f0800700b2 0x23fc1e6851b099e 0xc01d80670dbe))))) (q (q (q (q (w 0x49a003c00d00d2 0x17042df800f183e 0x522019c003000e 0x3354085880b00ae) (w 0x23240b28c450fda 0x164c0018033183e 0x17042df800f0b76 0x3b1c4964033800e)) (q (w 0x161c08380cd0077 0x1c2e085bf001e 0xc5c00140598006 0x1c2e085bf001e) (w 0x58c3aa40338066 0x41c7da884080cf 0x5942a980ab1482 0x16ec21a806710d2))) (q (q (w 0x17042df800f08ae 0x19e0008033000e 0x16ec0018325033d 0x101c00b4069800e) (w 0x59408585d5081e 0x19c0a98069002f 0x1bfc00385930002 0x58c00c40338066)) (q (w 0x17042df803e8033 0xce0018033000e 0xfe07a887502a1 0x174c06685470075) (w 0x307c19840679812 0x1c2e085bf001e 0x59403340698006 0x16fc2e085930006)))) (q (q (q (w 0x200a033c033000e 0x302406680d9065e 0x17042df800f0006 0x1c2dd80670066) (w 0x1ac066810880ef 0x56c40185890076 0x16fc007800300ee 0x16ec03380330b82)) (q (w 0x2d340194077800e 0x200c01f87e48113 0x58c0ad816110d2 0x19c03b808902b2) (w 0x16fc00785bb0006 0x4a01fc0070b82 0x218c01f88a100b2 0x1660018009007e))) (q (q (w 0x9f2033cc1f1149 0x3c2c985d50932 0x1c02c85c10b7e 0x4ec11882f880ef) (w 0x11dc36186cb0286 0x198401d84470062 0x1b7c00186d71d8e 0x1c2e085bf001e)) (q (w 0x1a42a087fd001a 0x174c2ea85470932 0x164003803f0b26 0xc6001800900ee) (w 0x21843fe8e0100cd 0x3c2c985d30a8e 0xfc0b280311d8e 0x1c2e080030b7e)))))) (q (q (q (q (q (w 0x259431b801a80b3 0x290c52c80f5034e 0x25d459e83bd05ea 0xc436c80590a3a) (w 0xc26786df02ca 0x17042df800f0b76 0xb92018c00d000e 0x16ec0188003007e)) (q (w 0x103405f4007800e 0x221a018c5d50936 0x77201fc9531d96 0x8a202ccba50102) (w 0x19e000800711b2 0x19c2d286850061 0xedc086806100ba 0x1c061800701c2))) (q (q (w 0xc447c88988063 0x194432687a88063 0xc60b2803080c3 0x17fa033c0610609) (w 0x197c1004069853e 0x20a03bc5f50c6a 0x206571825f0282 0x1dc4601877b001d)) (q (w 0x25e7d288b48113 0x266220892f020d 0x2962da85b9051d 0x3a055c2fb03d9) (w 0x9e205cc5890aee 0x13a438284c70766 0xcdc0f640bb89ca 0x3060068220817f)))) (q (q (q (w 0x14ea061c00d17f9 0x3402440cf801a 0x36e00681668093 0xe9a06fc00d0399) (w 0x3410140e5801a 0x3ae006838e81cf 0x222006c00d06ad 0x22628d857d014a)) (q (w 0x2960de811d03d5 0x3de0fd817501d9 0x1a62fa86d700d1 0x21452d80430135) (w 0x5340a2821b0466 0x2164cb80c88087 0x185a04dc36719c1 0x25437540f9849e))) (q (q (w 0x40606c8ac0812b 0x40e37580dd0209 0x2002082c60d11a1 0x21b2086c80b00da) (w 0x236446a87a90016 0x219a087c6510c9a 0xe0445941178016 0x49e1eb8458823f)) (q (w 0x15a208bc117117d 0x10fc46c8b550bd2 0x812099c64b0872 0x214c49785010f7a) (w 0xaba09acf050152 0x234403a80d5102a 0x3a445f40d59172 0x1d406b886a8277))))) (q (q (q (q (w 0x230206bc8d1115a 0xc4460413d82ee 0x21ca0a0c0031196 0x1c46e807504a2) (w 0xc1443540758276 0x234c00388b88277 0x1de36880768287 0xbba0a2c08901d1)) (q (w 0x16d4007414984ae 0x336c79683f68297 0x5361ae80070de2 0xce46e8033117d) (w 0xc06480311195 0xffc019814d09ba 0x237400388be8067 0x3240a281488193))) (q (q (w 0x220c1ff81430066 0xd1406f810c8067 0x247c27e80d910e2 0x13fc26481050dd6) (w 0x3ec1ff80951192 0x19ec0b540958066 0x25446e810d8dba 0x13fc07d8105053e)) (q (w 0x33fc09d40338066 0x201446680010b16 0xffc018865f0202 0x35a04ac8b90066) (w 0x25604a88c301aa 0x2f340dc83cd15b1 0x39ac0ce83b103d2 0x18c4368865f1e66)))) (q (q (q (w 0x25401980d580d6 0xbfc1e68e4a81af 0x162c5e681b9046e 0x22a41d881e9036e) (w 0x18d4735819d0072 0x1b4432f8f3300ee 0x200403586310bea 0xcc06b870b0202)) (q (w 0x3540744039812a 0xcc04a803900ef 0x12742b684528073 0x2f343f5852b08f6) (w 0xf2411d83b11d8e 0x17d431a86d70172 0x234446a8001018e 0xc426e81011016))) (q (q (w 0x18c401c88bf1192 0x3022018c3ff0066 0x20c0ac81850efa 0x22fc0358a7f10e2) (w 0x2546f388b2812b 0xc601980390062 0xc406480d50285 0x303c0bb40398066)) (q (w 0xe438580959182 0x1dc01880c90066 0xcc01881430192 0x2adc29c88ec8063) (w 0x3ec27f87210002 0xffc3b640398062 0xce01880fb0066 0x13f41a280ff0021)))))))) (q (q (q (q (q (q (q (w 0x232427f84c901fa 0x41401c88dd0066 0xc601884ff01f6 0xce3268d3f1189) (w 0x3c1449787ab0265 0x16c00080a9026a 0x1c43340398c62 0x3ed404c407790e6)) (q (w 0x5942cc85a31f52 0x4f400388d9002e 0x36cc1cc40178002 0x61404188b5090e) (w 0x28440680171196 0x4f400380770522 0x22540358020802f 0x4f400388d9002e))) (q (q (w 0x232a010c8830062 0x1d2204cc8b7000e 0x286003889511b2 0x220c01880210196) (w 0x2a644a81028043 0x232c27e834501bd 0x234c439880d0152 0x65c6a440a987fe)) (q (w 0x32e46688851186 0x167c0b281730215 0xad406540d78e3e 0x14241af808a8197) (w 0xa6c27e82d31df2 0x6142bf8cd70b26 0x221443588050752 0x35c065800307fe)))) (q (q (q (w 0x844418cd50152 0x115c640408b8062 0x37e284800f079e 0x217c67a85930b7a) (w 0x22c3da801510da 0x14e405480d70196 0x220c0188cd51b1e 0xd4c00240158042)) (q (w 0xdec1bf88e101a2 0x14e4777805d175a 0xc2c53f81631c6a 0x37a002c031002a) (w 0x15ac75681310b26 0x22b440283a90afe 0xffc46688d31186 0x35c01c40159b1e))) (q (q (w 0x3c04380428073 0x331c2bf84bf0262 0x36c00181590fee 0x5401c80cb0f6a) (w 0x42c0848159019a 0x1bfc66a80d70a72 0x427f88830062 0x18c402d806b07fe)) (q (w 0x144b68021000a 0x6740738138800b 0xacc4a982e10efe 0xe0a00ac29b007e) (w 0xd843964021852a 0x1c00581411196 0x220c0648077027a 0xa6c6fe403187fe))))) (q (q (q (q (w 0xc444180168073 0xc60008066802f 0x49a01fce35002d 0x1dcc3c78607092a) (w 0x2f72021c62b0eee 0xbf43158043023a 0x3840308163013e 0x27a021c0d101ba)) (q (w 0x5c01f8043060e 0x2043fc4043800a 0x220443e889110f2 0x38406c80310086) (w 0x5c7cb8017007e 0x10e0b488ca8063 0x16e45d800711b1 0x17643e80071129))) (q (q (w 0x272413f80550359 0x5f47da860712fa 0xa6c03a8c2f0086 0x37402e805b06de) (w 0x17401f801901a2 0x5e00280170062 0x132c24280f903b1 0x23dc6b68a8d0d52)) (q (w 0x2a2c6b083d30c56 0x5e00280170eba 0x1600b8f3d0009 0x5e1fb81e70d0d) (w 0x22aa00cc117116d 0x162c2274031823e 0x203445388b5007f 0x2c46540439182)))) (q (q (q (w 0x1560648019000e 0x22d202ec0ab11e1 0x3a445b406785ba 0x1047df810a80eb) (w 0xfc40240419c0a 0x33407080d9115a 0x13fc44180c8807f 0xacc055886a8103)) (q (w 0x227c0a1803f123e 0x227201fc29b09fe 0x229c431800b121a 0x229c48f8005000e) (w 0x2042043c005000e 0x1442045c00709ba 0x22d44788a110a66 0x16c43980550116))) (q (q (w 0x94414d84ff000e 0xfc043888300b6 0xfe04084ff000a 0x7fc46087fb02ed) (w 0x20601f81051106 0x1408280090559 0xfe01f80810992 0x226c0038883114d)) (q (w 0x21e00280090103 0x32c46dc80ab0fed 0x38400a408b8536 0x22c05f82db10ca) (w 0x140408087015a 0xfc14d824d1962 0x22bc02e886c802b 0x21c0028081002a)))))) (q (q (q (q (q (w 0x56043800700ce 0x20429980bf1001 0x5404388a910ce 0xc0424015800a) (w 0x3cf400a84ff00da 0x3840214015807e 0x2c1448f8cb3019a 0x54002800709fe)) (q (w 0xc1c17e80388087 0x17614d8c2f0002 0x272411283470071 0x32cc02e837f06f6) (w 0xa6c617800102fa 0x19e07e88ba80bb 0x5401f804300ba 0x10e08788c4802b))) (q (q (w 0x64017806d023d 0x15403b40198e16 0x6427f888300ab 0x176163889c8033) (w 0x5600a87fb0031 0x22d200cc2391135 0x1c45388cb03c2 0x167c46a804c8103)) (q (w 0xfc00a88830192 0x61466a818c809b 0x232400188710432 0x18c2bf85f8810b) (w 0xc02688c9010a 0x229444180c911ba 0x56002803f002a 0x229a019c0330395)))) (q (q (q (w 0x200201fc89b000e 0x22d2026c80d000e 0x2401f40638006 0x384025408591f6) (w 0x21400188b5012e 0x5400286ff11f6 0xce2e380328097 0x41c2a384c30b89)) (q (w 0x5946a488a11a0e 0xcc031829b0396 0x1400a804b0426 0x22dc06288668067) (w 0x21600480628097 0xeb2043c2910d3d 0x20435080e10e7e 0x4f405682910972))) (q (q (w 0x220c01f80770132 0x1baa040c033000a 0x1d3a045c75d1f62 0x4244f981611df2) (w 0x348465b4097820e 0xa4442b80e50d4a 0x218c45387fd0072 0x1d7414d80091142)) (q (w 0x38403184fd068a 0x25c070806305ca 0x7c1af80410116 0x1d7427e807b05a6) (w 0x20466a89970536 0x7e0198015000a 0x2eb4470875d0139 0xdbc21a830b02c6))))) (q (q (q (q (w 0x7c71a80d101ba 0x4dc0314039802a 0x7a020c03f009a 0xe40028041123e) (w 0x10606c80e1019a 0x14020805d116d 0x7c3eb80390066 0x38c433401f802a)) (q (w 0x3cf40d081428067 0xe601f8e35027a 0x7c01c80e10109 0xe60028883007e) (w 0x2400181a31169 0x1401c8099007e 0xe6441801f002a 0x227a017c02f0109))) (q (q (w 0xbc45380171e7a 0xe427f801f000a 0x84c465401f9106 0x2272017c003116a) (w 0x1400488a10396 0xe400f802f002a 0x16e40a540059106 0x2b403c804505da)) (q (w 0x164c64a40158a3e 0x16f40758cda803f 0x9ca017c0350956 0xcf437e4035849e) (w 0x140bf4039800a 0x3b1c022c0c10083 0x4fc063836905be 0x1419c86e10bea)))) (q (q (q (w 0x1e648680c880bb 0x16540ec407b9362 0x3c41a68a8d1ac2 0x206729862b07a6) (w 0x6c402884d31091 0x391c36e8339052a 0x28a028c0051e5e 0xfdc723848f0c6a)) (q (w 0x13fc4488081020a 0x229403d88dd00f2 0xc3401e40798012 0xf61a8816f06f6) (w 0x32433b807b9016 0x232446a8891117e 0x412040c00500f2 0xa544528a8b1b02))) (q (q (w 0x2041a884ff0012 0x4141a08912810b 0x2414a88a5005e 0x20427f80791192) (w 0xd2a042c08511ba 0x22941d18635002e 0x13fc03c88c90012 0x6a03cc0850102)) (q (w 0x3b4023846b0226 0xa541488a0903f6 0x1415580d30672 0x202a023c07910e2) (w 0x2434464867716b2 0x22fc00488a500d6 0x11e00280470192 0x22941d180db15ad))))))) (q (q (q (q (q (q (w 0x21c427f801d0012 0x76002804700f2 0x1438e84f10119 0xd440d7837a808f) (w 0x1e4486886880f3 0xf7417d80390112 0x289c36186cb008e 0x34c32f8389052a)) (q (w 0x26201cc0050672 0xf7401c807711be 0x1b0c365804705f6 0x197c14a8a270712) (w 0x34c03683390112 0x1841284039800a 0x20602d825080f3 0x6201cc0390039))) (q (q (w 0x7401c84dd0012 0xf741288c86810b 0x1b0c365862b008e 0x3ccc5138389020a) (w 0x34c19c865f052a 0x21400e803900ce 0x24340324039800a 0x1c26e808906ca)) (q (w 0xe47c58047803a 0x7f44de880280cb 0x14000836f007a 0x1c6c3618a00807b) (w 0x21a41ee8ac712ae 0x197c317819d007a 0x35446588c3000a 0x11c03280430112)))) (q (q (q (w 0xf600e80070072 0x2400c890d0129 0x1b401e803909ba 0x740368075003a) (w 0xa5404d4019807a 0x44200ec00501a6 0x1f201cc0050652 0x7ec07b80ed030e)) (q (w 0xa5414880831412 0xaac00480d300ba 0x23ec00c403d800a 0x1a5c2a386ee8087) (w 0x19c416685930bd6 0x6d451b404795d6 0x23ec44e405d800a 0x19600c8009007e))) (q (q (w 0xaac1488df103f5 0x34c0218295004a 0x1644ee4025800a 0xd440be8dad1782) (w 0x1da021c6e50002 0x16c00c80010e92 0x15c5ac4059804a 0x2c4076804d00cf)) (q (w 0x1fbc14980590556 0x26403280070b86 0x140698025052a 0x1c3a4813c800f) (w 0x9402d80190002 0x2445081ca800f 0x2542012c0070032 0x6e408482d3019a))))) (q (q (q (q (w 0xa4407681fb00ae 0xaac0698339052a 0x35c0124057800a 0x1e0c4614025800e) (w 0x15c44e886900a2 0x265c01288cb0012 0x462003c00709fe 0x19dc1a887fd15e2)) (q (w 0x1bfc004889b007e 0x218a012c0050032 0x24012889b007a 0x14603c8080804b) (w 0x16ac3088d370165 0xb9c51e81250b66 0x1d4402cc00111ce 0x12c4368393055e))) (q (q (w 0x171c26e805100ee 0x64003802507fe 0x9401e80c4804b 0x22840374025800e) (w 0x6437f800900ae 0x58c1a78cb8807b 0x12e00c84dd1606 0x13e073804f0181)) (q (w 0x3d4083812f0fed 0x13c152808d019a 0x235c17d812b0036 0x360432d834513ca) (w 0x21ac03481b10736 0xa5406980191516 0x244c435404f800a 0x13c439802f0ea2)))) (q (q (q (w 0xffc14a80570096 0x1e0038025007a 0xd545d2882707bd 0x228401f889f0e72) (w 0x2d2c0118b4d1586 0x2e940c789c6804b 0xfa017c6e506aa 0x1824011802f169a)) (q (w 0x9600c8009004a 0x1c1a009c8a10025 0x1a9c15087090636 0x9b41b98375059e) (w 0x7043178d1b044a 0x19dc402402f80d6 0xbc45c88c3007b 0x5bc0be86ff0026))) (q (q (w 0x6ec544402f800a 0x36b4180837517ae 0xd4417887a9025a 0x1ac04086e500c2) (w 0xbc30480130c62 0x6400086ff0012 0x19dc44d4013804a 0x9600287fd113a)) (q (w 0xf82009c013000d 0x13346b88d5f02ba 0xbe00087930e86 0xbc3b980091141) (w 0x2abc5a5802300d6 0x640858c21175a 0x434465402382c6 0x8c009402f8c6a)))))) (q (q (q (q (q (w 0x117413c4013800e 0x398444f402383e2 0x2434012404b8012 0x8c4f24025807e) (w 0x2e8c2af8be50eb6 0x31f43ef40238dca 0x227428d85551946 0x12c06380250046)) (q (w 0x226c01f88630002 0x92011c0190012 0x8e004802302b6 0x29430a82251115) (w 0x18c40e0862f1a36 0x231402c402580d6 0x18c400c84dd1186 0x1d941dd404b8046))) (q (q (w 0x1fac01383eb145e 0x18bc68d8025014e 0x1b9403586310382 0xf445c4027800a) (w 0x2d34486804b004e 0x1426e80190046 0x16c0778142804f 0x8c0358631004e)) (q (w 0x22e404188c2804f 0x4f40418098807b 0x5c40b6803d004a 0x8c5a68159004e) (w 0x8e5a68022804b 0x45406080af0035 0x2e401d81470082 0x4fc19c80f510ea)))) (q (q (q (w 0x31c2fa863500ba 0x21a2013c0050dc2 0x20c401403b8726 0x11a01dc03b004e) (w 0x22dc1b18ca31562 0x18d400c890d0076 0x13200cc15b02b2 0x4f403b802702b6)) (q (w 0x9401181590032 0x372200cc013000e 0x1faa011c76f07d6 0x7c413c845d07d6) (w 0x9631886e513ca 0x227a013c9970031 0x218c06d8ac303aa 0x2627f800906ca))) (q (q (w 0x1c009802701ae 0x484029403b8032 0x15fc03f83a919ae 0x56406683ff100a) (w 0x21ac461806b0216 0x1ac4698b59000a 0x21d406183aa807b 0x17c439880d043e)) (q (w 0x13fc19c802f002e 0x13740028159019a 0xf4035810b07fe 0x2d640048e7f1e0a) (w 0x1c004806b0076 0x1e01380190026 0x1b9403580230049 0xce440b80708013))))) (q (q (q (q (w 0x23c4f24013800a 0x7b200bc005017a 0x5f44e6401987ba 0x8e00188b506a2) (w 0x1b2c0118a450595 0xce43c288b3144e 0xa54069817d000e 0x3cc0164023800a)) (q (w 0x10c18f877f0372 0x9ac5a182270a66 0xd444da806106f6 0x8e002802302fa) (w 0x289c19e86c30025 0x1414a80d30cbe 0x8c46c80b68027 0x8e0be80070006))) (q (q (w 0x1c001890d1169 0x19fc022800e804b 0x3712013cac90a7a 0xba45e381c11746) (w 0x26d41bd8bd90626 0x1f140be835100c2 0xb446c8250805b 0xc0128b4b0236)) (q (w 0x8e003802302fa 0xc46c829d11b9 0x18bc0a1402d800e 0x7b40ce800d007e) (w 0xb40948013019e 0x21cc299880d10ea 0xc0008025121a 0x360028023000e)))) (q (q (q (w 0x21d44af88f30035 0x27f40384013800a 0x24044ff401b800a 0x4c03980368047) (w 0xaac161890101da 0x1c19c88750522 0x4e002829501a6 0x8e00283390045)) (q (w 0xb0a00cc0050031 0xbec01140258122 0x1c19c80248047 0x1419c4025800a) (w 0xbe0028328805b 0x25fa01bc0050fa5 0x145a9403b800a 0x10e00285e2807b))) (q (q (w 0x33a022c005027d 0x140244047800a 0x12e00280d28093 0x302002c0050555) (w 0x302027c0410486 0x1c02280430cfe 0x1584027895a80a3 0x27944048775001e)) (q (w 0x271c32d8661090a 0x2bac33880431b5a 0x4003802d06a2 0x31c37280450bea) (w 0x415c404f8dc2 0x3400188cb118a 0x18bc44e4053800e 0x11c00c819d0096))))))))) (q (q (q (q (q (q (w 0x1c006805310d2 0x11e006823d0033 0x200c2b280230e11 0x12c14a80050026) (w 0x3984011c0071156 0x2324372804710d2 0x1c00188cb0032 0x11b40074019801a)) (q (w 0xbc37a80410e3a 0x31c3708e6b00a2 0x1e8c46488b70cbe 0x1c00688ab005a) (w 0xb4013400f8bea 0x1b8406380450bea 0x1dfc115803c804f 0x270446b81e90486))) (q (q (w 0x377c30f865b0372 0x18d42fa80070086 0x19c4173402d8dc2 0x18c40358123005a) (w 0x21a40118027113a 0x3c37288c5009e 0x1c45580031196 0x7c405d402d801a)) (q (w 0xb4401873d0aca 0x22740358631025a 0x13c4348023004e 0x1b9445588c50002) (w 0x232c00c88c3001e 0x3e00680070006 0x232c007891b116d 0x3400388ab0006)))) (q (q (q (w 0xdbc01d8010801f 0x122008c00f00c2 0x7401083710956 0x1ea00cc2950096) (w 0x32446a80010022 0x46007801909fe 0x4575864d0571 0x44010c351003b)) (q (w 0x13fc02d87488047 0x4600880010046 0x14bc01b825b0181 0xfa011c039038a) (w 0x8c049804d171a 0xc06480630076 0x7f427f8079000e 0x44010802786de))) (q (q (w 0x2840134021801e 0x46010800f0022 0xc336899701d1 0x742644021800e) (w 0xc33683510042 0x46008800f000e 0x21c07b826103f5 0x2aba00ec0050522)) (q (w 0x35cc00a8a07198e 0xb4427686ad0fee 0x21c4372886d07fe 0x1c4328b230032) (w 0x28f200ac4ff00ee 0x2bac33980150392 0x13fc03b801910e2 0x7403b886b06c6))))) (q (q (q (q (w 0x13fc00081a10972 0x1ffa00ac2950096 0xa4400980ed00ce 0x12c0038865000a) (w 0x19c405401d852a 0x14148801301da 0x8614a804b10e2 0x18440f882830821)) (q (w 0x28f414c85450742 0x218c3a881250b56 0x2c8c372872b0c12 0x9e57586730c9a) (w 0xa440128a1f0d31 0x2bac3388027000a 0xd8c00e82950096 0x38c417d801a804f))) (q (q (w 0x4013401b8a9e 0x4400c80150042 0xd451e4027801e 0x1b943958aeb090a) (w 0x5c2b0802706c6 0x12c00086e50036 0x64010801d052a 0x117a00bc00f0022)) (q (w 0x4c012804d05f6 0x8400b8077000a 0x13fc0088015003a 0x3c00c82950096) (w 0x21c40fe8022800b 0x2c73088d08027 0x13fc00680550026 0x61400f400b8342)))) (q (q (q (w 0x21ac276880511ce 0x6840038e61115a 0x19c45e18abc8027 0x7043168daf1946) (w 0x2c00980770286 0x13fc008800f0342 0x2e0038003000a 0x6fc0dd85b31b39)) (q (w 0x2c6411f8d911646 0x3984009c363147a 0x34000803100aa 0x1c00284ff0022) (w 0x5e7308004802b 0x2c640ad85ab0011 0x2d34318806b025a 0x3400088af1132))) (q (q (w 0x54003800b000a 0x1400080170026 0x1ac02d80ee8003 0xa2004c03f0c62) (w 0x85c0ac84bf159a 0xac08587ef1786 0x13fc01f806b1946 0x17d431a80c70dc2)) (q (w 0x403b800911a6 0x3c00380030016 0x600284ff0022 0xc33680b50065) (w 0x3c0088001000e 0x0 0x0 0x0)))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h27 h28 h44 h58 h59 h60 h64 h76 h91 h114 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u27 (R u15 (R u12 Z518 12) 15) 27)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2579618 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3951,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1040,Z1819,(R u114 Z2590 114)⟩,⟨⟨(R Z270 u5 5),Z4085,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u120 Z1217 120),(R u37 Z1969 37),(R u120 Z2840 120)⟩,⟨(R (R (R Z561 u76 76) u79 79) u91 91),Z1504,Z2181,Z3168⟩,⟨Z817,Z1633,Z2369,Z3598⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4000,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R Z1075 u69 69) 85),Z1853,Z2643⟩,⟨⟨Z360,Z4108,Z360,Z360⟩,(R u57 (R u27 Z1248 27) 57),Z2029,(R (R u120 Z2911 120) u128 128)⟩,⟨(R (R Z670 u69 69) u79 79),Z1527,Z2260,Z3211⟩,⟨Z895,(R u37 (R u1 Z1666 1) 37),Z2390,Z3670⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4029,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1128,(R u37 (R Z1888 u5 5) 37),(R u120 (R u114 Z2685 114) 120)⟩,⟨⟨(R u65 Z440 65),Z4132,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1331,Z2059,(R u121 Z2938 121)⟩,⟨Z709,Z1547,(R u101 Z2320 101),Z3319⟩,⟨(R u27 Z945 27),(R u114 Z1752 114),Z2425,Z3821⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4066,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u85 Z1168 85),(R u37 Z1911 37),(R u120 (R u114 Z2791 114) 120)⟩,⟨(R u12 Z475 12),Z1447,Z2135,(R u121 Z3039 121)⟩,⟨(R u15 (R u12 Z782 12) 15),(R u27 Z1571 27),Z2346,Z3491⟩,⟨Z995,Z1788,Z2474,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3956,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1050 21),Z1828,Z2594⟩,⟨⟨Z293,Z4091,Z293,Z293⟩,Z1222,(R u101 Z1985 101),Z2850⟩,⟨(R (R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44) u140 140),Z1512,(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z824 u76 76) u79 79),Z1638,Z2373,Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4014,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1080 21),Z1865,Z2647⟩,⟨⟨Z395,Z4114,Z395,Z395⟩,(R u121 Z1280 121),(R u120 Z2043 120),(R u57 Z2926 57)⟩,⟨Z681,Z1533,(R (R Z2275 u76 76) u124 124),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z920,(R u101 (R u65 Z1692 65) 101),(R u15 Z2395 15),Z3746⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4036,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1133 21),(R u101 Z1892 101),Z2700⟩,⟨⟨(R u65 Z449 65),Z4139,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1338,(R u57 Z2074 57),(R u121 Z2942 121)⟩,⟨Z721,(R u15 Z1556 15),Z2330,Z3325⟩,⟨(R u27 Z956 27),(R u114 Z1758 114),Z2437,Z3854⟩⟩,⟨⟨⟨Z160,Z4070,Z160,Z160⟩,Z1180,(R u101 Z1934 101),(R u120 Z2795 120)⟩,⟨Z484,(R u21 Z1456 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨(R u15 Z786 15),Z1588,Z2351,Z3500⟩,⟨(R (R Z1013 u28 28) u148 148),Z1798,(R Z2484 u128 128),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3984,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1060 85),(R (R Z1839 u44 44) u164 164),Z2613⟩,⟨⟨(R u15 Z320 15),Z4099,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u120 Z1226 120),(R u101 Z1996 101),(R u120 Z2889 120)⟩,⟨(R Z643 u5 5),Z1516,Z2218,Z3194⟩,⟨(R u21 (R u1 Z847 1) 21),Z1649,Z2379,Z3644⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4020,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1103 85),Z1869,(R u60 Z2667 60)⟩,⟨⟨Z403,Z4119,Z403,Z403⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2048,(R u121 Z2930 121)⟩,⟨Z690,Z1539,(R u37 Z2290 37),(R Z3258 u128 128)⟩,⟨(R u114 Z925 114),Z1712,(R u15 Z2401 15),Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4040,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1143 21),(R u101 Z1898 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u12 Z462 12),Z4152,(R u12 Z462 12),(R u12 Z462 12)⟩,(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59) u155 155),(R u121 Z2096 121),(R u121 (R u114 Z2977 114) 121)⟩,⟨(R u15 Z734 15),(R u27 Z1560 27),Z2336,Z3352⟩,⟨Z972,Z1771,(R (R Z2457 u44 44) u176 176),Z3896⟩⟩,⟨⟨⟨Z174,Z4077,Z174,Z174⟩,Z1193,(R u101 Z1938 101),Z2806⟩,⟨Z502,(R u85 Z1484 85),Z2161,(R u121 Z3132 121)⟩,⟨(R u12 Z790 12),Z1609,Z2358,Z3519⟩,⟨Z1020,Z1808,Z2488,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3992,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1065 85),(R (R Z1844 u44 44) u164 164),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4103,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1235,Z2011,(R (R u120 Z2907 120) u128 128)⟩,⟨(R (R Z665 u69 69) u79 79),Z1520,Z2222,(R Z3207 u128 128)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1656 u128 128),(R u15 Z2386 15),Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4024,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1108 85),(R u37 Z1876 37),(R u114 Z2677 114)⟩,⟨⟨(R u1 Z414 1),Z4126,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1322,(R u120 Z2054 120),(R u121 Z2934 121)⟩,⟨Z700,Z1543,(R u101 Z2310 101),(R Z3262 u128 128)⟩,⟨Z936,(R Z1735 u50 50),Z2413,Z3813⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4045,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1157 85),(R u37 Z1906 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u12 Z471 12),Z4160,(R u12 Z471 12),(R u12 Z471 12)⟩,(R (R Z1442 u91 91) u124 124),(R u121 Z2109 121),(R u121 (R u114 Z2981 114) 121)⟩,⟨Z777,(R u27 (R u15 Z1565 15) 27),Z2342,Z3415⟩,⟨Z989,Z1782,Z2463,Z3903⟩⟩,⟨⟨⟨Z186,Z4081,Z186,Z186⟩,(R Z1206 u56 56),Z1958,(R Z2830 u56 56)⟩,⟨(R Z506 u76 76),Z1496,Z2167,(R u121 Z3144 121)⟩,⟨(R u12 Z794 12),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2365,Z3525⟩,⟨Z1036,Z1814,(R u114 Z2583 114),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3952,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1041,Z1821,(R u114 Z2591 114)⟩,⟨⟨Z284,Z4086,Z284,Z284⟩,(R u120 Z1218 120),(R u37 Z1970 37),(R u120 Z2841 120)⟩,⟨(R (R (R Z563 u76 76) u79 79) u91 91),Z1507,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3178⟩,⟨Z818,Z1634,Z2370,Z3601⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4004,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1076,Z1855,Z2644⟩,⟨⟨Z366,Z4109,Z366,Z366⟩,(R u57 (R u27 Z1251 27) 57),(R Z2034 u56 56),(R u57 Z2923 57)⟩,⟨Z671,Z1529,(R (R Z2272 u76 76) u124 124),Z3227⟩,⟨Z897,(R u37 (R u1 Z1672 1) 37),(R u15 Z2391 15),Z3689⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4032,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1129,(R u101 Z1889 101),(R u120 (R u114 Z2686 114) 120)⟩,⟨⟨(R u65 Z441 65),Z4134,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1335,Z2064,(R u121 Z2939 121)⟩,⟨Z714,Z1548,(R u101 Z2322 101),Z3321⟩,⟨Z946,Z1753,(R Z2430 u79 79),Z3823⟩⟩,⟨⟨⟨Z157,Z4067,Z157,Z157⟩,(R u85 Z1169 85),(R u37 Z1913 37),(R u120 (R u114 Z2792 114) 120)⟩,⟨Z477,(R u21 Z1449 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3105⟩,⟨(R u15 (R u12 Z783 12) 15),(R u27 (R u15 Z1572 15) 27),Z2347,Z3493⟩,⟨Z996,Z1791,Z2476,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3959,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1052 21),Z1830,Z2600⟩,⟨⟨(R Z296 u69 69),Z4092,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1223 120),(R u101 Z1986 101),Z2851⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44) u140 140),Z1513,(R (R (R Z2196 u11 11) u59 59) u171 171),(R (R Z3183 u58 58) u190 190)⟩,⟨(R (R Z825 u76 76) u79 79),Z1640,Z2374,Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4016,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1081 21),Z1866,(R u60 Z2655 60)⟩,⟨⟨Z396,Z4115,Z396,Z396⟩,(R Z1282 u91 91),(R u120 Z2045 120),(R u57 Z2927 57)⟩,⟨Z683,Z1536,Z2276,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u114 Z922 114),(R u101 (R u65 Z1698 65) 101),(R u15 Z2398 15),Z3749⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4037,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1140 21),(R u101 Z1894 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z450 65),Z4140,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1339,(R u57 Z2076 57),(R u121 Z2943 121)⟩,⟨Z722,Z1557,Z2332,Z3327⟩,⟨Z959,Z1760,Z2439,Z3866⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4072,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1182,(R u101 Z1935 101),(R u114 Z2796 114)⟩,⟨Z491,(R u85 Z1475 85),Z2152,(R u57 Z3117 57)⟩,⟨(R u15 Z787 15),(R (R Z1600 u79 79) u91 91),Z2353,Z3501⟩,⟨(R (R Z1014 u28 28) u148 148),Z1799,(R Z2485 u128 128),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3988,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1061 85),(R (R Z1840 u44 44) u164 164),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R Z323 u5 5),Z4100,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u120 Z1227 120),(R u101 Z1998 101),(R u120 Z2897 120)⟩,⟨Z650,Z1517,Z2219,Z3204⟩,⟨(R u21 (R u1 Z849 1) 21),Z1653,Z2382,Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4021,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1104 85),Z1870,(R (R Z2670 u50 50) u56 56)⟩,⟨⟨Z404,Z4122,Z404,Z404⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u120 Z2049 120),(R u121 Z2931 121)⟩,⟨(R Z692 u142 142),Z1540,(R Z2299 u173 173),(R Z3259 u128 128)⟩,⟨(R u114 Z927 114),Z1723,(R u15 Z2402 15),Z3795⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4041,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1144 21),(R u101 Z1901 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u12 Z463 12),Z4153,(R u12 Z463 12),(R u12 Z463 12)⟩,(R (R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59) u155 155),(R u121 Z2100 121),(R u121 Z2978 121)⟩,⟨(R (R u15 (R Z745 u11 11) 15) u143 143),(R u15 Z1561 15),Z2339,Z3375⟩,⟨Z981,Z1773,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3899⟩⟩,⟨⟨⟨Z177,Z4078,Z177,Z177⟩,Z1196,(R u101 Z1939 101),Z2823⟩,⟨Z503,(R u85 Z1487 85),Z2164,(R u121 Z3137 121)⟩,⟨Z791,Z1614,Z2359,Z3521⟩,⟨Z1022,Z1810,(R Z2511 u50 50),Z3943⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3994,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1066 85),Z1845,Z2640⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4104,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u57 (R u27 Z1239 27) 57),Z2016,(R u120 Z2908 120)⟩,⟨(R (R Z666 u69 69) u79 79),Z1521,Z2250,(R Z3208 u128 128)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1657 u128 128),Z2387,Z3665⟩⟩,⟨⟨⟨Z88,Z4025,Z88,Z88⟩,(R u85 Z1109 85),(R u37 Z1878 37),(R u120 Z2679 120)⟩,⟨⟨(R (R Z429 u11 11) u137 137),Z4127,(R (R Z429 u11 11) u137 137),(R (R Z429 u11 11) u137 137)⟩,Z1325,Z2055,(R u121 Z2935 121)⟩,⟨Z702,Z1544,(R u101 Z2311 101),Z3263⟩,⟨(R u27 Z941 27),(R Z1737 u50 50),Z2414,Z3816⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4048,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1159 85),(R u37 Z1907 37),Z2753⟩,⟨⟨(R u12 Z472 12),Z4161,(R u12 Z472 12),(R u12 Z472 12)⟩,(R (R (R Z1443 u76 76) u91 91) u124 124),Z2112,(R u121 Z2982 121)⟩,⟨(R u15 (R u12 Z778 12) 15),(R u27 Z1566 27),Z2343,Z3417⟩,⟨Z990,Z1783,Z2465,Z3904⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4082,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1213,(R u37 Z1959 37),(R u120 Z2837 120)⟩,⟨(R Z507 u76 76),Z1500,Z2168,(R u121 Z3150 121)⟩,⟨(R u12 Z795 12),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2366,Z3545⟩,⟨Z1037,Z1815,(R u114 Z2586 114),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3954,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1046 21),Z1822,(R u114 Z2592 114)⟩,⟨⟨Z287,Z4089,Z287,Z287⟩,Z1219,(R u37 Z1972 37),(R u120 Z2842 120)⟩,⟨(R u12 Z576 12),Z1510,(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z819,Z1635,Z2371,Z3602⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4007,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1077 21),Z1857,Z2645⟩,⟨⟨Z372,Z4112,Z372,Z372⟩,(R u121 Z1268 121),(R Z2035 u56 56),(R u57 Z2924 57)⟩,⟨Z674,Z1530,(R (R Z2273 u76 76) u124 124),Z3231⟩,⟨(R Z906 u50 50),(R u37 (R u1 Z1677 1) 37),(R u15 Z2392 15),Z3694⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4033,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1130 21),(R u101 Z1890 101),(R u114 Z2689 114)⟩,⟨⟨(R u65 Z443 65),Z4135,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1336,(R u57 Z2067 57),(R u121 Z2940 121)⟩,⟨Z719,Z1553,Z2325,Z3322⟩,⟨(R u27 Z953 27),(R u114 Z1754 114),(R Z2434 u79 79),Z3824⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4068,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1170 85),(R u101 Z1932 101),(R u120 Z2793 120)⟩,⟨Z478,(R u21 Z1452 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3106 57)⟩,⟨(R u15 (R u12 Z784 12) 15),(R u15 Z1573 15),Z2348,Z3495⟩,⟨Z1002,Z1796,(R Z2482 u128 128),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3960,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1057 21),Z1831,Z2604⟩,⟨⟨(R Z298 u69 69),Z4093,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1224 120),(R u101 Z1987 101),Z2858⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1514,Z2206,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1643,Z2375,Z3635⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4017,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1083 21),Z1867,(R u60 Z2656 60)⟩,⟨⟨Z400,Z4117,Z400,Z400⟩,Z1288,Z2046,(R u57 Z2928 57)⟩,⟨Z684,Z1537,(R u37 Z2278 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z923,(R u101 (R u65 Z1703 65) 101),Z2399,Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4038,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1141 21),(R u101 Z1895 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z459,Z4148,Z459,Z459⟩,Z1340,(R u57 Z2080 57),(R u121 Z2944 121)⟩,⟨Z723,(R u27 Z1558 27),Z2333,Z3328⟩,⟨Z968,Z1765,Z2450,Z3868⟩⟩,⟨⟨⟨Z164,Z4073,Z164,Z164⟩,Z1187,(R u101 Z1936 101),(R u114 Z2797 114)⟩,⟨Z492,(R u85 Z1481 85),Z2154,(R u57 Z3118 57)⟩,⟨(R u12 Z788 12),(R (R Z1605 u79 79) u91 91),Z2354,Z3505⟩,⟨(R (R Z1015 u28 28) u148 148),Z1800,(R Z2486 u128 128),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3989,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1062 85),(R (R Z1842 u44 44) u164 164),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z332,Z4101,Z332,Z332⟩,(R u120 Z1228 120),(R u101 Z2000 101),(R u120 Z2901 120)⟩,⟨Z651,Z1518,Z2220,(R Z3205 u128 128)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1654 u128 128),Z2383,Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4022,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1106 85),(R u37 Z1874 37),(R u120 (R u114 Z2674 114) 120)⟩,⟨⟨Z405,Z4123,Z405,Z405⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u120 Z2051 120),(R u121 Z2932 121)⟩,⟨(R Z693 u142 142),Z1541,(R u101 Z2304 101),(R Z3260 u128 128)⟩,⟨(R u114 Z929 114),Z1727,Z2409,Z3800⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4043,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1154 u151 151),(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z469,Z4158,Z469,Z469⟩,(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59) u155 155),(R u121 Z2102 121),(R u121 Z2979 121)⟩,⟨(R (R u15 (R Z746 u11 11) 15) u143 143),Z1562,Z2340,Z3384⟩,⟨(R Z983 u91 91),Z1774,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3900⟩⟩,⟨⟨⟨Z180,Z4079,Z180,Z180⟩,Z1199,(R u101 Z1941 101),Z2824⟩,⟨Z504,(R u85 Z1490 85),Z2165,(R u121 Z3138 121)⟩,⟨Z792,Z1620,Z2361,Z3522⟩,⟨Z1027,Z1811,(R u121 (R u114 Z2516 114) 121),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3996,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1068 85),Z1847,Z2641⟩,⟨⟨Z353,Z4105,Z353,Z353⟩,(R u57 Z1242 57),Z2022,(R (R u120 Z2909 120) u128 128)⟩,⟨(R (R Z668 u69 69) u79 79),Z1524,Z2251,Z3209⟩,⟨Z883,(R Z1658 u128 128),Z2388,Z3666⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4027,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1111 85),(R u37 Z1882 37),(R u120 Z2680 120)⟩,⟨⟨(R u65 Z434 65),Z4128,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1326,(R u120 Z2056 120),(R u121 Z2936 121)⟩,⟨Z704,Z1545,(R u101 Z2316 101),Z3317⟩,⟨Z943,Z1749,Z2416,Z3817⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4049,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u85 Z1166 85),(R u37 Z1908 37),(R (R Z2776 u50 50) u56 56)⟩,⟨⟨(R u12 Z473 12),Z4167,(R u12 Z473 12),(R u12 Z473 12)⟩,(R (R (R Z1444 u76 76) u91 91) u124 124),Z2117,(R u121 Z3036 121)⟩,⟨(R u15 Z780 15),(R u15 Z1569 15),Z2344,Z3447⟩,⟨Z992,Z1785,Z2468,Z3905⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4083,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u120 Z1215 120),(R u37 Z1960 37),(R u120 Z2838 120)⟩,⟨(R Z509 u76 76),Z1501,Z2169,Z3155⟩,⟨(R u12 Z796 12),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2367,Z3546⟩,⟨Z1038,Z1817,(R u114 Z2588 114),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3955,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1048 21),Z1825,(R u114 Z2593 114)⟩,⟨⟨Z288,Z4090,Z288,Z288⟩,(R u120 Z1221 120),(R Z1983 u167 167),Z2849⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44) u140 140),Z1511,(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z823,Z1637,Z2372,Z3603⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4008,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1078 21),Z1862,Z2646⟩,⟨⟨Z373,Z4113,Z373,Z373⟩,(R u121 Z1271 121),Z2042,(R u57 Z2925 57)⟩,⟨Z677,Z1532,(R (R Z2274 u76 76) u124 124),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z908 u50 50),(R u37 (R u1 Z1678 1) 37),Z2394,Z3742⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4035,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1131 21),(R u101 Z1891 101),(R u120 Z2692 120)⟩,⟨⟨(R u65 Z446 65),Z4136,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1337,(R u57 Z2070 57),(R u121 Z2941 121)⟩,⟨Z720,(R u27 Z1554 27),Z2329,Z3323⟩,⟨(R u27 Z954 27),(R u114 Z1755 114),Z2435,Z3825⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4069,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u85 Z1171 85),(R u101 Z1933 101),(R u120 Z2794 120)⟩,⟨Z479,(R u21 Z1455 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨(R u15 Z785 15),Z1583,Z2349,Z3496⟩,⟨(R (R Z1011 u28 28) u148 148),Z1797,Z2483,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3982,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1837,Z2610⟩,⟨⟨Z300,Z4094,Z300,Z300⟩,Z1225,(R u101 Z1995 101),(R u120 Z2888 120)⟩,⟨Z618,Z1515,Z2217,Z3192⟩,⟨(R u21 (R u1 Z842 1) 21),Z1646,Z2377,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4019,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1085 21),Z1868,Z2657⟩,⟨⟨Z402,Z4118,Z402,Z402⟩,Z1305,(R u120 Z2047 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z687,Z1538,(R u37 Z2287 37),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u114 Z924 114),(R u101 (R u65 Z1704 65) 101),(R u15 Z2400 15),Z3774⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4039,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1142 21),(R u101 Z1896 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u12 Z460 12),Z4149,(R u12 Z460 12),(R u12 Z460 12)⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u121 Z2093 121),(R u121 Z2945 121)⟩,⟨(R u15 Z727 15),(R u27 (R u15 Z1559 15) 27),Z2335,Z3351⟩,⟨Z969,Z1770,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3872⟩⟩,⟨⟨⟨Z173,Z4074,Z173,Z173⟩,Z1190,(R u101 Z1937 101),(R u114 Z2798 114)⟩,⟨Z495,(R u85 Z1482 85),Z2156,Z3129⟩,⟨(R u12 Z789 12),Z1606,Z2356,Z3517⟩,⟨Z1016,Z1801,(R Z2487 u128 128),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3991,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1064 85),(R (R Z1843 u44 44) u164 164),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z333,Z4102,Z333,Z333⟩,Z1229,Z2009,(R (R u120 Z2906 120) u128 128)⟩,⟨Z654,Z1519,Z2221,(R Z3206 u128 128)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1655 u128 128),Z2385,Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4023,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1107 85),(R u37 Z1875 37),(R u114 Z2676 114)⟩,⟨⟨Z406,Z4124,Z406,Z406⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u120 Z2053 120),(R u121 Z2933 121)⟩,⟨Z698,Z1542,(R u101 Z2307 101),(R Z3261 u128 128)⟩,⟨Z930,Z1730,Z2411,Z3810⟩⟩,⟨⟨⟨Z141,Z4044,Z141,Z141⟩,(R u85 Z1156 85),Z1905,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u12 Z470 12),Z4159,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1431,(R u121 Z2106 121),(R u121 (R u114 Z2980 114) 121)⟩,⟨(R (R u15 (R Z747 u11 11) 15) u143 143),(R u15 Z1563 15),Z2341,Z3385⟩,⟨(R Z988 u91 91),Z1775,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3901⟩⟩,⟨⟨⟨Z183,Z4080,Z183,Z183⟩,(R Z1205 u56 56),Z1957,(R Z2829 u56 56)⟩,⟨Z505,(R u85 Z1493 85),Z2166,(R u121 Z3143 121)⟩,⟨Z793,(R (R Z1627 u28 28) u160 160),Z2362,Z3524⟩,⟨Z1028,Z1813,(R u114 Z2579 114),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3998,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1073 85),Z1849,Z2642⟩,⟨⟨Z359,Z4107,Z359,Z359⟩,(R u57 Z1245 57),Z2026,(R (R u120 Z2910 120) u128 128)⟩,⟨(R Z669 u69 69),Z1525,Z2254,(R Z3210 u128 128)⟩,⟨Z894,Z1659,(R u15 Z2389 15),Z3668⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4028,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1112 85),(R u37 Z1885 37),Z2683⟩,⟨⟨(R u65 Z437 65),Z4131,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1328,(R u120 Z2057 120),(R u121 Z2937 121)⟩,⟨Z706,Z1546,(R u101 Z2317 101),Z3318⟩,⟨(R u27 Z944 27),(R u114 Z1750 114),Z2420,Z3820⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4065,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1167 85),(R u37 Z1910 37),(R u120 (R u114 Z2790 114) 120)⟩,⟨(R u12 Z474 12),(R (R (R Z1445 u76 76) u91 91) u124 124),Z2124,(R u121 Z3037 121)⟩,⟨(R u15 Z781 15),(R u27 (R u15 Z1570 15) 27),Z2345,Z3488⟩,⟨Z993,Z1787,Z2472,Z3906⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4084,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1216,(R u37 Z1961 37),(R u120 Z2839 120)⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z1503,Z2170,Z3158⟩,⟨Z797,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2368,Z3547⟩,⟨Z1039,Z1818,(R u114 Z2589 114),Z3950⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
