import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2722680 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1335363) (lf 155653) (lf 155653)) (lf 4094009381) (lf 1761367) (lf 17114833147)) (node (node (lf 918828892453732493) (lf 17046683702) (lf 918828892453732493) (lf 918828892453732493)) (lf 171527438237720) (lf 139103053717709) (lf 3522841)) (node (node (lf 118207768879251) (lf 136354877866086) (lf 118207768879251) (lf 118207768879251)) (lf 55531042021381) (lf 13134568224772871192612) (lf 3440993)) (node (lf 15100747921) (lf 14027432133) (lf 139104127590605) (lf 136349106503696))) (node (node (node (lf 2483134469) (lf 1925283) (lf 2483134469) (lf 2483134469)) (lf 7449468967) (lf 9076798002144061571222) (lf 1153060609606910172)) (node (node (lf 10403111059) (lf 16643981379) (lf 10403111059) (lf 10403111059)) (lf 68723570745373) (lf 69825498701903) (lf 3522861)) (node (lf 10268876937) (lf 56630687948871) (lf 13208364209916567371814) (lf 3539303)) (node (lf 10773132750418740527108) (lf 100949364644900102929432590) (lf 1144045712696983758) (lf 125354526933016))) (node (node (node (lf 4765048839) (lf 15436415078) (lf 4765048839) (lf 4765048839)) (lf 11879686313) (lf 123709622493337) (lf 9445881521099733975230)) (node (node (lf 46732801187861) (lf 117661971955796) (lf 46732801187861) (lf 46732801187861)) (lf 69823216705567) (lf 140202833862863) (lf 3178821)) (node (lf 837756402579759250) (lf 8486430125394151096454) (lf 66527500755045) (lf 3473785)) (node (lf 10846928735012479320070) (lf 114912858284177) (lf 679987) (lf 123155772080156))) (node (node (node (lf 110511187370119) (lf 15772057652) (lf 110511187370119) (lf 110511187370119)) (lf 103366241173668) (lf 14832853147) (lf 3195139)) (node (node (lf 117110136283269) (lf 139652339056726) (lf 117110136283269) (lf 117110136283269)) (lf 17248526513) (lf 15101321437) (lf 3424597)) (node (lf 14832607389) (lf 12175328519692063703106) (lf 893035) (lf 3473791)) (node (lf 1044931881915957384) (lf 14698569875) (lf 17114783975) (lf 117658348077086)))) (node (node (node (node (lf 1204357) (lf 14227767331) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 1540278906820018198) (lf 17114816699)) (node (node (lf 43432789811215) (lf 14228676692) (lf 43432789811215) (lf 43432789811215)) (lf 12685107355) (lf 8265136760400524181660) (lf 3522847)) (node (node (lf 118208171532435) (lf 16644923512) (lf 118208171532435) (lf 118208171532435)) (lf 125907840344261) (lf 130307766132901) (lf 3539297)) (node (lf 1335331) (lf 14832738501) (lf 1135037413930401964) (lf 86871619387416))) (node (node (node (lf 78582687194285503361908741) (lf 16912769148) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 16040468655) (lf 123709622509781) (lf 1153060608667254972)) (node (node (lf 7748434236364146507923) (lf 17046683715) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103916399665309) (lf 52232909938719) (lf 3506485)) (node (lf 1269787) (lf 12027736546106338197510) (lf 131407277777063) (lf 3441009)) (node (lf 99517145063557) (lf 14966972615) (lf 7449976913) (lf 136349643374616))) (node (node (node (lf 10134610055) (lf 16912810108) (lf 10134610055) (lf 10134610055)) (lf 3691421747) (lf 136904298930377) (lf 141304359002361)) (node (node (lf 117108257235091) (lf 14227955796) (lf 117108257235091) (lf 117108257235091)) (lf 69823216607263) (lf 122609976598687) (lf 3227975)) (node (lf 981886983952621714) (lf 114912455614601) (lf 128108608659657) (lf 3219847)) (node (lf 127005338427527) (lf 1008921229322190992) (lf 2023635) (lf 136349911810076))) (node (node (node (lf 110511187370117) (lf 548918) (lf 110511187370117) (lf 110511187370117)) (lf 103366241058964) (lf 16846119067) (lf 3326211)) (node (node (lf 7822230220957885309060) (lf 15772418144) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1597507) (lf 15101305049) (lf 3359063)) (node (lf 10671579287) (lf 1925325) (lf 1941739) (lf 86871082516496)) (node (lf 1417379) (lf 1531270608053633044) (lf 25233924200) (lf 10604077086)))) (node (node (node (node (lf 1335431) (lf 15033172003) (lf 1335431) (lf 1335431)) (lf 11611185293) (lf 122610110881943) (lf 1711436586065690684)) (node (node (lf 927837191354310790) (lf 15033983072) (lf 927837191354310790) (lf 927837191354310790)) (lf 16845856923) (lf 9298167940976408625308) (lf 3309861)) (node (node (lf 963857191877664902) (lf 17047576702) (lf 963857191877664902) (lf 963857191877664902)) (lf 125907571875973) (lf 1062977070778040484) (lf 3457381)) (node (lf 811043) (lf 14832738445) (lf 7449927727) (lf 98966247473176))) (node (node (node (lf 13221601413) (lf 1376310) (lf 13221601413) (lf 13221601413)) (lf 16040452239) (lf 123709622509769) (lf 1720444884831944766)) (node (node (lf 46731190509587) (lf 15034024032) (lf 46731190509587) (lf 46731190509587)) (lf 16980091061) (lf 69825364418591) (lf 3211577)) (node (lf 10404369013426501148690) (lf 127008023060679) (lf 9076870068535266394310) (lf 3391859)) (node (lf 125906229502117) (lf 14966972559) (lf 1657385143260479536) (lf 10469269532))) (node (node (node (lf 13356032135) (lf 13087703092) (lf 13356032135) (lf 13356032135)) (lf 12550824083) (lf 9150593986187843240136) (lf 17249067257)) (node (node (lf 99516339658901) (lf 139652204838996) (lf 99516339658901) (lf 99516339658901)) (lf 17114325167) (lf 9371950412022486253726) (lf 3244363)) (node (lf 1279055281468424212) (lf 128106595131529) (lf 128108608430249) (lf 3441021)) (node (lf 92919941079177) (lf 5704933395) (lf 2056371) (lf 10940039198))) (node (node (node (lf 110512261243017) (lf 14362001462) (lf 110512261243017) (lf 110512261243017)) (lf 34638307680295) (lf 139103053766869) (lf 3514795)) (node (node (lf 30238247673863) (lf 126459138850916) (lf 30238247673863) (lf 30238247673863)) (lf 811075) (lf 6913040483) (lf 3490135)) (node (lf 1302681) (lf 1794243) (lf 1941613) (lf 9664118800)) (node (lf 1925295) (lf 121510599237781) (lf 136905708339416) (lf 139648580960286)))) (node (node (node (node (lf 873787397950718084) (lf 15435874339) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433647) (lf 122609976533143) (lf 139105067180221)) (node (node (lf 10134659219) (lf 15436636262) (lf 10134659219) (lf 10134659219)) (lf 68723570860061) (lf 53332690034719) (lf 3195179)) (node (lf 1261021641035644936) (lf 7822338331541218279556) (lf 1892455) (lf 3408231)) (node (lf 1859747) (lf 6376005711) (lf 69826438291503) (lf 13423018008))) (node (node (node (lf 7231862348606289805445) (lf 14228455508) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288702993) (lf 119311441666201) (lf 140204310388927)) (node (node (lf 46730922074117) (lf 1925320) (lf 46730922074117) (lf 46730922074117)) (lf 139100905971885) (lf 140202833862875) (lf 3178813)) (node (lf 102814874558611) (lf 118211393151111) (lf 9076870068535266164902) (lf 3375481)) (node (lf 8412526040113556504708) (lf 6510223437) (lf 1007715) (lf 10469531676))) (node (node (node (lf 13745036271621) (lf 123157382692916) (lf 13745036271621) (lf 13745036271621)) (lf 33538661720085) (lf 6107586587) (lf 17249050849)) (node (node (lf 117110136316053) (lf 14362173526) (lf 117110136316053) (lf 117110136316053)) (lf 1564861) (lf 23623114846) (lf 3440973)) (node (lf 12684861595) (lf 8560262138234951729288) (lf 136904835670185) (lf 3359103)) (node (lf 128104984289417) (lf 14698586323) (lf 1126035161941164210) (lf 10603749406))) (node (node (node (lf 15944059559941) (lf 876598) (lf 15944059559941) (lf 15944059559941)) (lf 3691421721) (lf 139103322218709) (lf 3211529)) (node (node (lf 47830836371463) (lf 138553766936676) (lf 47830836371463) (lf 47830836371463)) (lf 1859779) (lf 13134568226422340206660) (lf 3211615)) (node (lf 1286297) (lf 5436448837) (lf 8389501005) (lf 117657408552976)) (node (lf 1417261) (lf 990910679573217428) (lf 8389615707) (lf 12080930868))))) (node (node (node (node (node (lf 155655) (lf 1597603) (lf 155655) (lf 155655)) (lf 3020201997) (lf 52232641470535) (lf 16980599003)) (node (node (lf 918828892453707908) (lf 1638467) (lf 918828892453707908) (lf 918828892453707908)) (lf 171531867422744) (lf 121510330736797) (lf 3277083)) (node (node (lf 87421443301511) (lf 138553901154406) (lf 87421443301511) (lf 87421443301511)) (lf 11953868503918561476612) (lf 13134568226422339960868) (lf 3473761)) (node (lf 1843353) (lf 14832771277) (lf 139104127590573) (lf 138548129792016))) (node (node (node (lf 4630618117) (lf 16643981347) (lf 4630618117) (lf 4630618117)) (lf 7449600047) (lf 9076770979996205891734) (lf 1153060609606910140)) (node (node (lf 12013723795) (lf 16644595832) (lf 12013723795) (lf 12013723795)) (lf 11658617006051033448476) (lf 53332689936415) (lf 3440943)) (node (lf 14563877013) (lf 47834057990151) (lf 13208337187768711561254) (lf 3285391)) (node (lf 10773348923200854310916) (lf 14027448519) (lf 1076488969238724782) (lf 126454038577176))) (node (node (node (lf 10134560903) (lf 1376363) (lf 10134560903) (lf 10134560903)) (lf 11879653521) (lf 136903762026697) (lf 9445881521099197104318)) (node (node (lf 46732801122309) (lf 123159530176596) (lf 46732801122309) (lf 46732801122309)) (lf 34638307647519) (lf 140202699612375) (lf 3227973)) (node (lf 981871590655615122) (lf 8486466157489704943750) (lf 8121032807) (lf 3506553)) (node (lf 96218610196615) (lf 123709085556937) (lf 1666398938913718322) (lf 125354795368476))) (node (node (node (lf 110512261111943) (lf 136351522422836) (lf 110512261111943) (lf 110512261111943)) (lf 103366241173652) (lf 14967070931) (lf 3227907)) (node (node (lf 6641530511650192507012) (lf 125359358771296) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 2105533) (lf 15101321433) (lf 3473749)) (node (lf 1302559) (lf 1695949) (lf 909419) (lf 3506559)) (node (lf 1044931881915941000) (lf 1744981) (lf 17114783959) (lf 123155906297886)))) (node (node (node (node (lf 1335429) (lf 14228414548) (lf 1335429) (lf 1335429)) (lf 12685025453) (lf 1540282755446259734) (lf 9372081034554964132026)) (node (node (lf 96217938911367) (lf 14362001475) (lf 96217938911367) (lf 96217938911367)) (lf 16845873339) (lf 9298167940976811344028) (lf 3178789)) (node (node (lf 118208171532423) (lf 16912449643) (lf 118208171532423) (lf 118208171532423)) (lf 112713432342661) (lf 128108474179749) (lf 3375461)) (node (lf 303139) (lf 15906480325) (lf 1957999) (lf 10200834072))) (node (node (node (lf 10000343173) (lf 17046683683) (lf 10000343173) (lf 10000343173)) (lf 12819226791) (lf 119311441764553) (lf 2089087)) (node (node (lf 1220629) (lf 17047249022) (lf 1220629) (lf 1220629)) (lf 139100906021045) (lf 69825364451359) (lf 3522869)) (node (lf 17044376608787) (lf 118211393167559) (lf 128108608413863) (lf 3457393)) (node (lf 125906229469349) (lf 16040714439) (lf 7449944145) (lf 138548666662936))) (node (node (node (lf 13355835527) (lf 17047027838) (lf 13355835527) (lf 13355835527)) (lf 3959873587) (lf 123709622395033) (lf 141304359002337)) (node (node (lf 99516339626131) (lf 15772319828) (lf 99516339626131) (lf 99516339626131)) (lf 11732412989545260630046) (lf 140202699579551) (lf 3342663)) (node (lf 1286173) (lf 119310502125705) (lf 128108608659625) (lf 3375485)) (node (lf 783718705347707014) (lf 1728595) (lf 2023603) (lf 138548935098396))) (node (node (node (lf 110512261111941) (lf 1597494) (lf 110512261111941) (lf 110512261111941)) (lf 4228309031) (lf 9224371956933029675162) (lf 3350935)) (node (node (lf 1237015) (lf 136354475212896) (lf 1237015) (lf 1237015)) (lf 565315) (lf 15101305041) (lf 3408215)) (node (lf 12819095703) (lf 1695939) (lf 1958123) (lf 10939924496)) (node (lf 1532077) (lf 1531270608053633044) (lf 1153058410315186392) (lf 15771877406)))) (node (node (node (node (lf 1597575) (lf 15033720928) (lf 1597575) (lf 1597575)) (lf 15906218149) (lf 122609976631495) (lf 208915598884924)) (node (node (lf 11879456905) (lf 15301640259) (lf 11879456905) (lf 11879456905)) (lf 9224227824150620029082) (lf 1826911) (lf 3326245)) (node (node (lf 963857191810515078) (lf 138555109113976) (lf 963857191810515078) (lf 963857191810515078)) (lf 125908377247941) (lf 1044961022799544484) (lf 3506533)) (node (lf 1351843) (lf 15906480269) (lf 8523735119) (lf 10200989720))) (node (node (node (lf 11074183301) (lf 1376323) (lf 11074183301) (lf 11074183301)) (lf 8781505959783715618958) (lf 136904298930391) (lf 1720444884026638398)) (node (node (lf 46732801122323) (lf 15302459492) (lf 46732801122323) (lf 46732801122323)) (lf 16980091053) (lf 69825364353055) (lf 3227961)) (node (lf 87421711769747) (lf 118210990497927) (lf 9076870068535266394278) (lf 3424627)) (node (lf 125906229436549) (lf 8781650092566125265038) (lf 1657385143260282928) (lf 11275567132))) (node (node (node (lf 7305658333200028598407) (lf 13423247412) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1482805) (lf 8265118743802991411352) (lf 17249067233)) (node (node (lf 117108525703317) (lf 123159664394326) (lf 117108525703317) (lf 117108525703317)) (lf 17114325151) (lf 1843297) (lf 3260747)) (node (lf 1279055281468424204) (lf 8560262142083443769540) (lf 136904835899593) (lf 3473789)) (node (lf 128104447402149) (lf 6107619411) (lf 1859795) (lf 11275583518))) (node (node (node (lf 6198790635083801870468) (lf 15033172022) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 34638307680279) (lf 121510733455517) (lf 3522821)) (node (node (lf 47832447000599) (lf 15301697636) (lf 47832447000599) (lf 47832447000599)) (lf 1614019) (lf 15504023779) (lf 3539287)) (node (lf 15100797081) (lf 1925339) (lf 8389501029) (lf 13087408144)) (node (lf 1532067) (lf 119311307415701) (lf 140754200363224) (lf 1376291)))) (node (node (node (node (lf 1089541) (lf 15436374118) (lf 1089541) (lf 1089541)) (lf 3288719399) (lf 135804653068439) (lf 141304224653501)) (node (node (lf 10403094675) (lf 1925187) (lf 10403094675) (lf 10403094675)) (lf 33538661785629) (lf 53332690001999) (lf 3244331)) (node (lf 10268893333) (lf 8412634141899923931268) (lf 61029942616135) (lf 3424615)) (node (lf 1351717) (lf 7449747535) (lf 140203773452495) (lf 116558433779736))) (node (node (node (lf 1105927) (lf 14362673238) (lf 1105927) (lf 1105927)) (lf 1369121227842879504) (lf 136903762043033) (lf 140203773386943)) (node (node (lf 46732801155093) (lf 16644636792) (lf 46732801155093) (lf 46732801155093)) (lf 139100905971869) (lf 123710025162959) (lf 3309887)) (node (lf 120407060603027) (lf 127008023044231) (lf 9076870067985174806694) (lf 3408249)) (node (lf 1368103) (lf 5436448785) (lf 1007699) (lf 13423050780))) (node (node (node (lf 1188959098322862084) (lf 125356405981236) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11363464594523139899412) (lf 12765696389844703002650) (lf 17249018081)) (node (node (lf 99516339626117) (lf 15772336214) (lf 99516339626117) (lf 99516339626117)) (lf 17248542897) (lf 193520556818512) (lf 3359055)) (node (lf 14832345243) (lf 8560262142083443769480) (lf 1117020816129425608) (lf 3383707)) (node (lf 792726454291169416) (lf 14295916691) (lf 17114800375) (lf 13087522846))) (node (node (node (lf 24740957921293) (lf 1925174) (lf 24740957921293) (lf 24740957921293)) (lf 8120623157) (lf 123709890928797) (lf 3326221)) (node (node (lf 47832447049751) (lf 139653278580836) (lf 47832447049751) (lf 47832447049751)) (lf 1613893) (lf 13134568226422340206628) (lf 3318163)) (node (lf 1286289) (lf 7315529805) (lf 8389500973) (lf 123154966773776)) (node (lf 3288703013) (lf 972894631594852500) (lf 8389615675) (lf 442403))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1638435) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315365933) (lf 1540282755446358086) (lf 16980598971)) (node (node (lf 17043571204103) (lf 1638595) (lf 17043571204103) (lf 17043571204103)) (lf 4228358203) (lf 139103053717661) (lf 3522845)) (node (node (lf 118208171548823) (lf 139653412798566) (lf 118208171548823) (lf 118208171548823)) (lf 11953940561512599404548) (lf 125909316706469) (lf 3490145)) (node (lf 1843345) (lf 15906513101) (lf 139104127393965) (lf 139647641436176))) (node (node (node (lf 4630683653) (lf 16644333688) (lf 4630683653) (lf 4630683653)) (lf 91277957943850287122137102) (lf 9076798002144061472918) (lf 1153060609606779068)) (node (node (lf 12013756563) (lf 16912449603) (lf 12013756563) (lf 12013756563)) (lf 12685107381) (lf 69825498701855) (lf 3326257)) (node (lf 14563877001) (lf 56630687883271) (lf 13208364209916567142438) (lf 3375473)) (node (lf 99517413531813) (lf 14966989007) (lf 1144045712696787118) (lf 10201423896))) (node (node (node (lf 11208302727) (lf 1925288) (lf 11208302727) (lf 11208302727)) (lf 797232803100295312) (lf 119311307448473) (lf 9445881518900173848766)) (node (node (lf 83417800140907063963435012) (lf 125358553464916) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 69823216672815) (lf 122610245099679) (lf 3342661)) (node (lf 981886983952629915) (lf 119310502125765) (lf 8121032805) (lf 3539321)) (node (lf 127005338443943) (lf 123709085524113) (lf 2056439) (lf 126454307012636))) (node (node (node (lf 110510650499205) (lf 138550545711156) (lf 110510650499205) (lf 110510650499205)) (lf 99517749035156) (lf 14967070875) (lf 3252619)) (node (node (lf 7822122132367603810436) (lf 126458870415456) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 2105521) (lf 15101321425) (lf 3490133)) (node (lf 10551960982613777399830) (lf 1679555) (lf 876643) (lf 3539327)) (node (lf 10994736881380318609442) (lf 186922681647172) (lf 16577781975) (lf 125354929586206)))) (node (node (node (node (lf 1597573) (lf 14362001443) (lf 1597573) (lf 1597573)) (lf 15906250925) (lf 12617996332616565440534) (lf 2072701)) (node (node (lf 927828394321764486) (lf 14362894422) (lf 927828394321764486) (lf 927828394321764486)) (lf 12819325083) (lf 9298167940976811278492) (lf 3195173)) (node (node (lf 711652314142883974) (lf 16913358972) (lf 711652314142883974) (lf 711652314142883974)) (lf 125908377215173) (lf 130307497435301) (lf 3391845)) (node (lf 319523) (lf 13758931085) (lf 8523735143) (lf 10939990040))) (node (node (node (lf 11074084997) (lf 17046986878) (lf 11074084997) (lf 11074084997)) (lf 16040452263) (lf 136903762043093) (lf 1720444884832075870)) (node (node (lf 29138736029715) (lf 14228717652) (lf 29138736029715) (lf 29138736029715)) (lf 12685058221) (lf 69825364418639) (lf 3506487)) (node (lf 32437673631771) (lf 127007486189767) (lf 127008828350631) (lf 3482023)) (node (lf 125905424130181) (lf 13893165199) (lf 7315726417) (lf 139648178307096))) (node (node (node (lf 11208417415) (lf 12080037940) (lf 11208417415) (lf 11208417415)) (lf 12550840499) (lf 136904298930329) (lf 17249067261)) (node (node (lf 117108525670547) (lf 136353669906516) (lf 117108525670547) (lf 117108525670547)) (lf 12819325087) (lf 8265145767599913156766) (lf 3162443)) (node (lf 15944730714125) (lf 128107132035269) (lf 136904835915977) (lf 3391869)) (node (lf 1035920284480454790) (lf 5839167571) (lf 2056419) (lf 139648446742556))) (node (node (node (lf 92919001391241) (lf 1638454) (lf 92919001391241) (lf 92919001391241)) (lf 4228309015) (lf 123709890978005) (lf 3416479)) (node (node (lf 30238650343447) (lf 138553498501216) (lf 30238650343447) (lf 30238650343447)) (lf 581699) (lf 9445746397716005191888) (lf 3424599)) (node (lf 10671595673) (lf 1794255) (lf 1925347) (lf 11275468816)) (node (lf 1433763) (lf 186922681532436) (lf 140754200477928) (lf 136350046027806)))) (node (node (node (node (lf 1335443) (lf 15301640227) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 122609976631447) (lf 1711436586065690684)) (node (node (lf 14027202705) (lf 15302418532) (lf 14027202705) (lf 14027202705)) (lf 1548349) (lf 53332690034775) (lf 3227943)) (node (node (lf 1253401) (lf 139654620758136) (lf 1253401) (lf 1253401)) (lf 125907840311429) (lf 1062975421309026468) (lf 3539301)) (node (lf 1368227) (lf 1695823) (lf 8523735087) (lf 10201096216))) (node (node (node (lf 13221666949) (lf 1597608) (lf 13221666949) (lf 13221666949)) (lf 1450033) (lf 123709622509721) (lf 14093884496544365527102)) (node (node (lf 46731190542357) (lf 15436677222) (lf 46731190542357) (lf 46731190542357)) (lf 16980091037) (lf 105785658223678075989245982) (lf 3309881)) (node (lf 102815008792731) (lf 127007083520135) (lf 8781695141208057757862) (lf 3506547)) (node (lf 6641602578041397330052) (lf 1712209) (lf 1657385142991847472) (lf 98966515908636))) (node (node (node (lf 1122313) (lf 116560312827956) (lf 1122313) (lf 1122313)) (lf 4094074901) (lf 9150593986187843240088) (lf 141304224751841)) (node (node (lf 99516071190661) (lf 125358687682646) (lf 99516071190661) (lf 99516071190661)) (lf 140200551866527) (lf 193520556818512) (lf 3293515)) (node (lf 1279055281468375052) (lf 7969930299079227113608) (lf 136904835899561) (lf 3506557)) (node (lf 128104984289445) (lf 5839151123) (lf 1859763) (lf 98966650126366))) (node (node (node (lf 7379454313395251101828) (lf 15301640246) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 34638307581975) (lf 139103053766813) (lf 3547567)) (node (node (lf 47830836371475) (lf 15772450916) (lf 47830836371475) (lf 47830836371475)) (lf 1630403) (lf 8634112179769926238370) (lf 3391835)) (node (lf 1302673) (lf 1053962173398220994) (lf 7315693645) (lf 13422952464)) (node (lf 1925307) (lf 121510330671253) (lf 2056315) (lf 1376419)))) (node (node (node (node (lf 2483101701) (lf 1925155) (lf 2483101701) (lf 2483101701)) (lf 7449485359) (lf 9076798002144061571270) (lf 141304224522429)) (node (node (lf 12013707411) (lf 1597547) (lf 12013707411) (lf 12013707411)) (lf 68723570810925) (lf 69825498701911) (lf 3309867)) (node (lf 10268893321) (lf 8412670172895966150788) (lf 61029942616103) (lf 3457383)) (node (lf 55528894341157) (lf 6375989319) (lf 140203773452463) (lf 117657945423896))) (node (node (node (lf 4764803079) (lf 15033761888) (lf 4764803079) (lf 4764803079)) (lf 11879702697) (lf 123709622493385) (lf 9445881521099734106334)) (node (node (lf 29139004465157) (lf 16913072252) (lf 29139004465157) (lf 29139004465157)) (lf 1564735) (lf 140202833862871) (lf 3350935)) (node (lf 102815008776339) (lf 8486466157489772093634) (lf 1908841) (lf 3424633)) (node (lf 56628540203047) (lf 6510223377) (lf 1007667) (lf 116558702215196))) (node (node (node (lf 110510650499207) (lf 126455917625396) (lf 110510650499207) (lf 110510650499207)) (lf 103915996995749) (lf 14967087323) (lf 3162371)) (node (node (lf 117108525670533) (lf 136353804124246) (lf 117108525670533) (lf 117108525670533)) (lf 2105535) (lf 193520556818512) (lf 3375445)) (node (lf 121508719730843) (lf 8560262142083443753096) (lf 1049465172316979368) (lf 3408255)) (node (lf 1044931881915957412) (lf 14698602707) (lf 16712130791) (lf 13423067166))) (node (node (node (lf 42333143965709) (lf 16643981366) (lf 42333143965709) (lf 42333143965709)) (lf 8120623129) (lf 139103322218701) (lf 3178773)) (node (node (lf 47832446984199) (lf 15435915366) (lf 47832446984199) (lf 47832446984199)) (lf 55531042086981) (lf 107598382910851810972958756) (lf 3375457)) (node (lf 1843357) (lf 7315497029) (lf 68726792429645) (lf 125353990062096)) (node (lf 4094042157) (lf 990909030104334484) (lf 8523833435) (lf 1335350))))) (node (node (node (node (node (lf 1106053) (lf 1638563) (lf 1106053) (lf 1106053)) (lf 90673421238059478307602444) (lf 1540282755446358038) (lf 17114816731)) (node (node (lf 25840603766799) (lf 14227767363) (lf 25840603766799) (lf 25840603766799)) (lf 8254890043) (lf 139103053652125) (lf 3359007)) (node (node (lf 118207768879239) (lf 16643981419) (lf 118207768879239) (lf 118207768879239)) (lf 117111747322053) (lf 130307766132933) (lf 3514795)) (node (lf 1008893188419813520) (lf 14027432077) (lf 1067481769849749676) (lf 85772107743256))) (node (node (node (lf 4630814725) (lf 16912449571) (lf 4630814725) (lf 4630814725)) (lf 11879702695) (lf 9076798001593970114710) (lf 1139548160517701820)) (node (node (lf 14161240211) (lf 16913031292) (lf 14161240211) (lf 14161240211)) (lf 16980091067) (lf 69825364451415) (lf 3424565)) (node (lf 972861642219094152) (lf 12027664488512300269574) (lf 131407277777095) (lf 3408241)) (node (lf 125905692598437) (lf 16040730831) (lf 7449976937) (lf 15771828248))) (node (node (node (lf 13355786375) (lf 16644374648) (lf 13355786375) (lf 13355786375)) (lf 1466419) (lf 136903762026649) (lf 9408965512754617893054)) (node (node (lf 99516071190675) (lf 126458065109076) (lf 99516071190675) (lf 99516071190675)) (lf 69823216672799) (lf 140202699579599) (lf 3211591)) (node (lf 981886983818403986) (lf 110514274869385) (lf 136904835916005) (lf 3187075)) (node (lf 127004935774343) (lf 941365585509941392) (lf 2023651) (lf 10469859356))) (node (node (node (lf 92919001325701) (lf 139650057355316) (lf 92919001325701) (lf 92919001325701)) (lf 846776247694688404) (lf 14698569883) (lf 3293443)) (node (node (lf 7822230220957885309074) (lf 15033262176) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 140750240579760) (lf 17248821471) (lf 3539285)) (node (lf 10551960982613777367054) (lf 1794253) (lf 1007723) (lf 83572547584016)) (node (lf 1433773) (lf 186922681647124) (lf 2039929) (lf 126454441230366)))) (node (node (node (node (lf 1204359) (lf 14362632278) (lf 1204359) (lf 1204359)) (lf 12684992677) (lf 122610110882003) (lf 208915598884972)) (node (node (lf 927837191354318991) (lf 15033172035) (lf 927837191354318991) (lf 927837191354318991)) (lf 12550824091) (lf 9298154428528259072156) (lf 3227941)) (node (node (lf 963857191877664914) (lf 17046683755) (lf 963857191877664914) (lf 963857191877664914)) (lf 117111478853765) (lf 1062977070778040516) (lf 3424613)) (node (lf 417827) (lf 15906611405) (lf 7449927759) (lf 11275534360))) (node (node (node (lf 13221568645) (lf 12080971828) (lf 13221568645) (lf 13221568645)) (lf 16040583343) (lf 119311441764505) (lf 1720444884832075838)) (node (node (lf 46730922074131) (lf 14362935382) (lf 46730922074131) (lf 46730922074131)) (lf 12685058205) (lf 52232641437727) (lf 3522871)) (node (lf 50029859676187) (lf 113812943986823) (lf 131407143297191) (lf 3359091)) (node (lf 99517413499013) (lf 16040845519) (lf 1657385143260479568) (lf 86871887822876))) (node (node (node (lf 13355901063) (lf 12080144436) (lf 13355901063) (lf 13355901063)) (lf 12148170899) (lf 136903761928345) (lf 141304358969569)) (node (node (lf 117110136283283) (lf 138552693194836) (lf 117110136283283) (lf 117110136283283)) (lf 17114325179) (lf 9371954918371161129118) (lf 3195211)) (node (lf 10478020865789331144716) (lf 119310502109321) (lf 136904835915945) (lf 3416479)) (node (lf 1035923583015338118) (lf 6107603027) (lf 2056403) (lf 10603487262))) (node (node (node (lf 110512261177481) (lf 14227767350) (lf 110512261177481) (lf 110512261177481)) (lf 3691307031) (lf 139103322218715) (lf 3449251)) (node (node (lf 47830836387863) (lf 139653010145376) (lf 47830836387863) (lf 47830836387863)) (lf 680003) (lf 1859683) (lf 3473751)) (node (lf 1302685) (lf 1925327) (lf 2056427) (lf 98965710602256)) (node (lf 1532079) (lf 121510599237829) (lf 140754200477912) (lf 138549069316126)))) (node (node (node (node (lf 1597587) (lf 15302156388) (lf 1597587) (lf 1597587)) (lf 15906218125) (lf 118211661586583) (lf 208915598770236)) (node (node (lf 7674638247921714299016) (lf 15435874371) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 68723570860085) (lf 69825498701915) (lf 3162411)) (node (node (lf 1677910037) (lf 139654889193596) (lf 1677910037) (lf 1677910037)) (lf 125908377182341) (lf 1062977070777794724) (lf 3359079)) (node (lf 1466531) (lf 5436465223) (lf 69826438291535) (lf 13087473688))) (node (node (node (lf 13221798021) (lf 1638568) (lf 13221798021) (lf 13221798021)) (lf 3288719377) (lf 136903762043081) (lf 140204578824415)) (node (node (lf 29138736029701) (lf 1638507) (lf 29138736029701) (lf 29138736029701)) (lf 103915996946589) (lf 123710025195735) (lf 3326265)) (node (lf 120407194837147) (lf 127008023109831) (lf 9076843046387410583718) (lf 3252619)) (node (lf 8412490009117514285188) (lf 6510223439) (lf 1657384043480219696) (lf 10469425180))) (node (node (node (lf 13745036271623) (lf 117659824472116) (lf 13745036271623) (lf 13745036271623)) (lf 3557072917) (lf 1794139) (lf 17249050873)) (node (node (lf 117108257235077) (lf 126458199326806) (lf 117108257235077) (lf 117108257235077)) (lf 1144019321196232862) (lf 193520556818512) (lf 3342667)) (node (lf 10537361557) (lf 8560226109437932765320) (lf 128108474212521) (lf 3539325)) (node (lf 128104447385737) (lf 14430150867) (lf 1728691) (lf 10603642910))) (node (node (node (lf 1155085) (lf 15435874358) (lf 1155085) (lf 1155085)) (lf 11437260579116744491030) (lf 123709890928845) (lf 3383707)) (node (node (lf 47832446984211) (lf 136354743648356) (lf 47832446984211) (lf 47832446984211)) (lf 1728707) (lf 1876069) (lf 3490139)) (node (lf 1843359) (lf 1679437) (lf 7315693613) (lf 116557896908816)) (node (lf 1053944579064430754) (lf 990910679573217476) (lf 8523849851) (lf 12080021539)))) (node (node (node (node (lf 4630585349) (lf 1335403) (lf 4630585349) (lf 4630585349)) (lf 4228243495) (lf 8191327264458147414166) (lf 139104127525053)) (node (node (lf 14161191059) (lf 1925315) (lf 14161191059) (lf 14161191059)) (lf 68723570810909) (lf 53332690001951) (lf 3326251)) (node (lf 14563877015) (lf 1630279) (lf 13208364209916567371846) (lf 3506535)) (node (lf 55528357404677) (lf 7449731143) (lf 140203773255855) (lf 123155503644696))) (node (node (node (lf 4764917767) (lf 15302197348) (lf 4764917767) (lf 4764917767)) (lf 97318524493969) (lf 136904298930389) (lf 9445881521099734106302)) (node (node (lf 46731190509573) (lf 17047289982) (lf 46731190509573) (lf 46731190509573)) (lf 69823216705591) (lf 123710025162911) (lf 3547567)) (node (lf 120407194820755) (lf 7896134315035445444742) (lf 7047274597) (lf 3449251)) (node (lf 56628540137479) (lf 123709085573321) (lf 811091) (lf 117658213859356))) (node (node (node (lf 92919001325703) (lf 12080472116) (lf 92919001325703) (lf 92919001325703)) (lf 99517816152213) (lf 16846135515) (lf 3187075)) (node (node (lf 117110136348821) (lf 138552827412566) (lf 117110136348821) (lf 117110136348821)) (lf 1548465) (lf 23623114832) (lf 3391829)) (node (lf 14832345237) (lf 647245) (lf 1117020816129196200) (lf 3441023)) (node (lf 1044928033423917192) (lf 14430134419) (lf 16712130775) (lf 116558836432926))) (node (node (node (lf 9887797121270329483268) (lf 16912449590) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8120606745) (lf 139103322218653) (lf 3408153)) (node (node (lf 87421443301523) (lf 15772467302) (lf 87421443301523) (lf 87421443301523)) (lf 55530505150469) (lf 13134550210374361710628) (lf 3408225)) (node (lf 1253521) (lf 12249124497688531337228) (lf 68726792429613) (lf 15771762704)) (node (lf 7315267629) (lf 990910679573102740) (lf 8523833403) (lf 1597475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2466190849b0809 0x9a248dc54310ed 0x18c248ec0db0352 0x2486163891f8bee) (w 0xf92491c3cd080d 0x7da492c60f0b76 0x18c2167c2cf05a2 0x15441ab49278b76)) (q (w 0x1c363a7870c9253 0xabc131492b8e4e 0x178c263841c925b 0x24c63ad86e8925f) (w 0x1d32499c4a51241 0x24de37f89358e9e 0x15f449cc4d90c1e 0x172c2ea85329277))) (q (q (w 0x24fe2c6862e927b 0x25062e485cf0c79 0x55e0ab809b0281 0xf9a4a1c6010c41) (w 0x178c2104945879a 0x25263ad8758928f 0x184c318894b8e96 0x624a6c5f70962)) (q (w 0x10224a7c0ff0206 0x1724212495181f6 0x12ec195841f883e 0x38418783fa92a7) (w 0x255e49a872692ab 0x23b24acc5af0c1e 0x147a4adc6570cb6 0x110c42a495d89e2)))) (q (q (q (w 0x22b24afc86310a6 0x23324b0c447089e 0x258e4b088bb088a 0x1ea43cc84430f35) (w 0x1134458496592c6 0x112c45d4967889e 0x1e7a4b3c96711d6 0x259c3d487990892)) (q (w 0x1d643ad873892d3 0x1804326862492d7 0x25be06c83f892db 0x1b724b8c5590be5) (w 0x1fb24b9c6e90eb6 0x170a4bac8eb02ee 0x245a397c6770e5e 0x1b3a4bbc6510cae))) (q (q (w 0x5c43f149798e92 0x18924bec18312f7 0xac44b6497f8c02 0x260e3d587ad1303) (w 0x1d644c2c75b0df9 0xfa24c4c4dd130f 0x262e1e6840512e6 0x19b44c6c6ff09b5)) (q (w 0x26462a185b4931f 0x264e338870509b9 0x2656458843911a5 0x265421a844b115d) (w 0x265619980528897 0x24524cbc2d30c81 0x26664bb89130c9a 0x266e38e872d0ddd))))) (q (q (q (q (w 0x20c443e897110d9 0x267e3a786de933b 0x155c28749a18dfe 0x26164c286e89347) (w 0x269633686ff09bd 0x261420249a78dbe 0x19dc3ac86329353 0x135e26b89ab8dfa)) (q (w 0x1c124d6c3310a6d 0x263c36f47058e0e 0x26be1988422931f 0x1b824d8c5f70c59) (w 0x16ec31649b38e7e 0x26de4c783ec936b 0x188a4dcc30707ed 0xccc21249bb8c02))) (q (q (w 0x7da212c5e30996 0x64c0d281ab11ea 0x26fe199841e937b 0x1eba4bfc64b12fd) (w 0x1d6c3a549c182f2 0x27160d281f69387 0x271e3da80d90f79 0x7da4e4c5cb04c5)) (q (w 0x113c43149cb8482 0xc1c1ff49cd90a6 0x176c2ef88e0939f 0x22b406c885293a3) (w 0x27563ad872493a7 0x275e43180d91199 0x1b524ecc1ab04c1 0x7941b0869d0df6)))) (q (q (q (w 0x27762ef85ee93b7 0x278645d89df915e 0x33c4f1c24f04c5 0x279e067801893cb) (w 0x624f4c5590be1 0xac431249eb8666 0x794335869e93db 0x27be0bc87bc8d3f)) (q (w 0xfaa4f8c0fb0f6d 0xf5c1fc49f3924e 0x27de16782e693eb 0x18924fcc2b1034a) (w 0x34c42a49fb8576 0x18ca4e3c9c701a2 0x12141fc49fd8b1a 0xd641c0835a93ff))) (q (q (w 0x209445180189403 0x10e422788dc9147 0x22ec21d88ae9407 0x1cb43714a039406) (w 0x281e1f48a058e22 0x15143d04a0989fe 0x163429f89589417 0xfb2506c5f70ae6)) (q (w 0x1c1c3724a0f934e 0x284e32485ec9423 0x27aa50ac18310b1 0x60c46149eb85ea) (w 0x28660c188d2942f 0x77a273c4e70c49 0x1cf250dc193032a 0x267c39d4a1d8e7e)))))) (q (q (q (q (q (w 0x288625b89be943f 0x11aa511c75b0e2d 0x1a740f24a258c06 0x289e2ed85ee8d3b) (w 0x1d624bfc47912fd 0x18cc4c889d593aa 0x71c0f049918b1a 0x11fc4fd4a298aa2)) (q (w 0x28b650f85e89457 0x28be12081a503c5 0x1d64518c927080d 0x1bf4519c6770dd2) (w 0x8f40f04a3589ba 0x93408981f7009a 0x28e5178a1b0146 0x1f463e887db0031))) (q (q (w 0x1f6e08281070202 0x203c446894f0fc1 0x127451a47db8fb6 0xcdc19688ae929f) (w 0x28de39f8750946b 0x185a4f3c0e113cd 0x117c2ec4a398ae6 0x28f62ee85f09477)) (q (w 0x234251fc483139d 0xe2c2c44a418ca2 0x291618685129487 0x1774523c4430be1) (w 0x1cfc3764a498a56 0x1014526c75f1497 0x2946300863c949f 0x1a6c529c7370cc5)))) (q (q (q (w 0x84c2c44a55800a 0x78a52bc50f0a26 0x29662c4820d0426 0x7da52dca490f31) (w 0x1b42155c2ab0572 0x294e1b0800514a6 0x19dc52ec74b0c1d 0x19b43a6861294bf)) (q (w 0x298e49b861294c3 0x27141324a6589be 0x299e39b86d0938b 0x1012534c5b909f5) (w 0x9340fb4a6b893a 0x29be2c0850e94db 0x29c612886050bb1 0x19a2539c9870c61))) (q (q (w 0x93c05446698cd6 0x144c1068a428cd7 0x290e0d5851103c6 0x183c4d2c9a50e99) (w 0x24cc252898894eb 0x183c2d4862c94ef 0x1bf43a5875f09aa 0x1ba437686770cde)) (q (w 0x1eac24e85f7080a 0xf3432886570f5a 0x1bc638386f08ddb 0x6453cc0cb13c5) (w 0x1bb43ce4a7b923a 0x296c3cd87990662 0x17dc30746ed863e 0x29f606083e694b7))))) (q (q (q (q (w 0x14ac53fc5dd0bd9 0x184a376c6ed1503 0x26a426c4a838bee 0x2a164d084d89353) (w 0x21d2543c27910e1 0xf342024a898ae6 0x298e53184d89517 0x21ba546c98509b1)) (q (w 0x18240fb4a8f84f2 0x1a0633a86809523 0x21b2549c3bd09b9 0xf9c1e688710662) (w 0x1ed605a87b4952b 0xfb454bc9b30ea1 0x144c2b882fb0c1e 0x16ec1f34a998a22))) (q (q (w 0x1d443728a9b8c26 0x1a9c354866f0ce2 0x199433180048d4f 0x15cc28788d48cc7) (w 0x25cc53546658ae2 0x22ca54ec3cd07ce 0xdf43074a9f8ae6 0x2a8e05d884c9543)) (q (w 0x62357c6750d5d 0x98c48e8aa5849e 0x2a9e0e281f6923b 0x214a554c573107d) (w 0x1aaa555c86d04f2 0x1d4430746758cea 0x2a543708a890cde 0x1aae52a81e48cdf)))) (q (q (q (w 0x1b8637683311555 0x144c017838b0631 0x29560d58a430a22 0x176430581ef0395) (w 0xc641ef824f06ce 0x143c28880370032 0x2a56028819505ea 0x7bc305836714ad)) (q (w 0x18ac30681950396 0x641ef824f0bb2 0x6542ee85130366 0x72c0f3858883df) (w 0x15a452a81ef0716 0x14ac028819505ea 0x183419883e30a5a 0xda454a41ef8dc2))) (q (q (w 0x144401b81ab0632 0x18ac37081ef0a1e 0x14b429585dd05ea 0x7be306833107c6) (w 0xc641b486511529 0x143c28880370356 0x1944425460b85ea 0x182c2b48a55152b)) (q (w 0x2202305c60d05ea 0x19444338a5584f2 0x14ac2ee81ef0c16 0xcc41f186ed0a5a) (w 0x194445f41ef9502 0x1a6e34d81e48c17 0x183c556ca9707cd 0x2ac62dd860e955f))))))) (q (q (q (q (q (q (w 0x1b743a58ab387ce 0x2ade2dc84f8956b 0xd82305c3310c15 0xabc53d46d18da2) (w 0x2ae615281f694f7 0xef455dc1750ee9 0x2afe3ee8abd89be 0x1d6433689330dfe)) (q (w 0x2ad430786770e9a 0x17dc33785f7153e 0x7bc54083310c16 0x1eec53d883683df) (w 0x182e028819505ea 0xaa615b82a903ed 0x182c37042b7923a 0x1bb40f780b50662))) (q (q (w 0x98c0d48aa483df 0xa2c4e2460b84d2 0x1f32145c56f0ba2 0x6540e5466f94f6) (w 0x184a48ec0510dc3 0x1b7c3a683e50b76 0x1cb439549c58cda 0x16dc53dc7030e57)) (q (w 0xf7c5384aa589be 0x2b0605a87ba94e3 0x17b2561c20f04c5 0xa541304ac58cae) (w 0x2ec3da4ac7848e 0x2b261de87748f6b 0x14ac565c5dd1589 0x2b3e2c18510959b)))) (q (q (q (w 0x1233fc99f0cfd 0x21fa32ec65f0cba 0xcc445e465f84f2 0xf9a0f7c1ef159a) (w 0x136236fc66d0dbe 0x2b4e4bb8ad1893a 0x19dc3748a6b12ed 0xc7c2f68ad30dfa)) (q (w 0x237c1e6852b0bba 0x15bc548467783de 0x19fe33f83e69523 0xade0ca82b70395) (w 0x137c1de81750ef1 0x238449987e115a7 0x1d7437f88710ca2 0x2b560f786771502))) (q (q (w 0x114c30783450cc9 0x194447085f10bee 0x177456a866d0e9a 0xf8c296852b09a6) (w 0x7be33b8a8103de 0x199624e8a8d14d5 0x2d43374677879a 0x9e436e886707ce)) (q (w 0x3cc20486e90eb6 0xc7c17a86511102 0x2a540288195079a 0xc7c54081ef0cee) (w 0x180431f41ef8dda 0x2a561e68a6a8cdf 0x7ba56ac0ef0fad 0x110c46041ef959a))))) (q (q (q (q (w 0xbc00c4ad78662 0x78c2eb824f07fa 0x182c0d2820b04ca 0xf6c00c4ad993ce) (w 0x279c13285d90352 0xadc2468ad914da 0xcfc1b1836d06de 0x17c4145842d0886)) (q (w 0x14ac2ee81c50c16 0x65402889e70a5a 0x2a34205428b85ea 0x191c425849d056f) (w 0x3cc17182630ba2 0xea448e822b1062 0x17c4216883b067e 0x14bc29585dd063e))) (q (q (w 0x65402889e70dda 0xa2c5408a4905ea 0x144a145cacd09a6 0x19c43aa452f862e) (w 0x7bc0e288388c17 0x1d3430746718516 0x1d362b9866d8cda 0x17742f88ad71159)) (q (w 0x24760f7828b0a56 0x2314374857314bd 0xd2c0798a430816 0x1274229886f0396) (w 0x17c4338891d0802 0x233c5408a410bee 0x177418f828b1196 0x14ac028819509a6)))) (q (q (q (w 0x2b340f786ed0a5a 0x215454786ec8517 0x13720f7c1ef0516 0x212a338c40b130a) (w 0x213248ec83b093a 0xa2c429498581e6 0xcb4436428b865a 0xa2e376828b04f2)) (q (w 0xcfc376c42d0be1 0x14ac0f7828b05ea 0x7bc52385dd00a2 0x22f20f7c52b0bba) (w 0x17742f88acd089e 0x2a72145c1ef0a56 0x1c4c28149e78182 0x111c2f84a498e0e))) (q (q (w 0x2a3621d85f094bf 0x2b360f7852b0bba 0x29f256bc44f0be1 0xf9a4d3c3cd134e) (w 0x108441d4ad98156 0x2b7614f8a6295b7 0x108256fc5730c1d 0xa743084ae187ae)) (q (w 0x5c43f84ae38af6 0xd844bc86f895cb 0x177456b44b5896a 0x1d6c3748a8a8df3) (w 0x22fc54f8a5a92f3 0x1b741f282fb14ae 0xf344bc860d0e96 0x127424f8ae492f3)))))) (q (q (q (q (q (w 0xdbc18f897915af 0x17c4227833f06c6 0x2ae24bcc05105ea 0x25e451a4ab9855a) (w 0x17c4227833f0a5a 0xbd40f785dd0a56 0x19441458051159a 0x17c42278a5f115a)) (q (w 0x2a040f785dd0a56 0x18b44ea85b083df 0xcfe13c88728517 0x14ae289838b0a21) (w 0x2a040f7865b11dd 0xfea296ca810ca2 0x1d6c385497987ae 0x10242df851e946b))) (q (q (w 0x2b3605a89449503 0x172c311850904c1 0x14262f985ef0b8a 0x982573c43313b9) (w 0x83431185d10412 0x2bae2c6862c95d3 0x2bb6096812f13b5 0x1d7a3acca350eb1)) (q (w 0x293431a4aef8e7e 0x10fc2f74af19246 0x151c279853695e7 0x196c5734af58bba) (w 0x2be651b870e95ef 0x107257dc4bb0839 0x108a57ec3dd096e 0x25cc1f34aff87be)))) (q (q (q (w 0x243455c49739246 0x19fc08c4b018562 0x18444e187168cff 0x1c5e27885730a42) (w 0x17dc4e1caad0c25 0x2c0e4cd8408955b 0x982582c0b51559 0x2c1e0f5824d036e)) (q (w 0x13b2584c19b04d1 0xeac2d24b0b891e 0x165c2cc89da961b 0x2c462df8522961f) (w 0x1ca2589c54d0be1 0x148438d85b10e7e 0x17dc2c687168e53 0x16342b987288e2f))) (q (q (w 0x12c4490472989e2 0x2c5e49585b0962b 0x185258cc5b90a3d 0x1c3a54bc3eb152e) (w 0x281427c470f8e7e 0x2c6e2b88622940b 0x1c72577caef0e35 0x21c576471d8e5a)) (q (w 0x2c7e14f894c963b 0x4ac04280870d55 0x2160b28167025a 0x1b92096c5730c21) (w 0x1c42355c5731492 0x151c2f847118e5a 0x1744131472d8bba 0x140a590c6251493))))) (q (q (q (q (w 0x98c0cd85d11636 0x13a43124b1b84d2 0x1cf651b873c9647 0x17dc51bc5e90c26) (w 0x2c465888408964b 0x17a2593c9310e71 0x2c9c203496b92d6 0x2cae1e68b298bd2)) (q (w 0x189423c847f01c9 0x2cb6003800f0cb2 0xd5209ac1350525 0x29344914b2f85f6) (w 0x2cce4b5891e9663 0x9a2570c42915c1 0xf9a59ac02b005a 0x72a50fc5e9143e))) (q (q (w 0x231a0e5c22b009a 0xf3446b422b8b1a 0x28d43744b37918e 0x9a251ac4ff0dd3) (w 0x2cc458a4b398156 0x14da59dc0fb0962 0x2c9c2f44b3d808e 0x2cfe06c83fa964f)) (q (w 0x255e30789570b6d 0x18fa5a0c4b11655 0x2d0e2f0853b0b9a 0x14da5a2c5d504c1) (w 0x2d142884b478bc2 0x2d2e2ea82649693 0x18fa5a6c3d7167d 0xb1c4a64b4f8452)))) (q (q (q (w 0x19a63348004929b 0x5440aa807b15d9 0x2d4e25b841e96a3 0x107a4abc5f712ad) (w 0x6cc1324b55897a 0x2d66278852096af 0xd6a5adc3cd143d 0x2b0c1324b5d866a)) (q (w 0x2d7e25e89469587 0x44a5b0c73b0bd1 0x16c25b1c009000e 0xa545844b658b1a) (w 0x2d9e27885229613 0x6da5b4ca4d080d 0x2dae13283fb061a 0x43a5b6c3cd1609))) (q (q (w 0x392087c111001e 0x18ca088c00f000e 0x1cfc38d4b6f95de 0x2dc623c83f88e37) (w 0x2dce15982a703ed 0x185a4b9c3cd12e5 0x1a22305c6e50c16 0x299c36146898d7e)) (q (w 0x15e4372c30506c2 0x17143224a678ae6 0x3ec43b46438c86 0x93c08946458fce) (w 0x72e0ca81ca8227 0x16820e6c1950399 0xbd41a145a18ad6 0x168e2b585a28687)))))))) (q (q (q (q (q (q (q (w 0xd0219ec2f50679 0xbe427a434185ea 0xc76179831c89eb 0xc6a18cc2f30631) (w 0x10c44a9431b85e6 0x73e0ca81ce92a7 0x161a2d2c56b0b49 0x15a42c445878ad2)) (q (w 0x6de0c981b68b13 0x6e20dac1930369 0x177c37641b98326 0x2d362178b4c8ddb) (w 0x24b2586c56b1619 0x6340e04b7581a2 0xc1617583048383 0xca2193c2ed064d))) (q (q (w 0x62c0d0432985da 0xc0e17583028343 0x10920d1c18b0345 0x18c51444258216) (w 0xae615c8ae89453 0x2c1a52cc56914b1 0x14fc3944ae983e6 0x1c5e29f87168e53)) (q (w 0x2c3a533c56114cd 0x64c4fc4b078ac6 0x2c3e32c8b2293f3 0x12333c6670009) (w 0x19cc01440058cc2 0x198634b81e48053 0x81a0f2c69903c9 0x1a8c11242078d42)))) (q (q (q (w 0x19ce3668360844b 0xd8234bc6cf06c1 0x1b541b046998da6 0xd8636b83608d43) (w 0xe821bfc6d906fd 0x1bd422d43a18db6 0x116e37b845a8d47 0x170a366c7310b85)) (q (w 0x1cd42e146cf8e66 0x1a1e3ad86868b87 0x1a8a1d0c75b0741 0x1d3c36646a38e9e) (w 0x1b3e39f86ce8d9b 0x1a1222dc70708b5 0x1afc01446858d7e 0x81e35f82068053))) (q (q (w 0x19ca330c7470cc1 0x1d2434646738e8e 0x163a480048d1b 0x1a5a0f2c74903c9) (w 0x1cdc34746978e92 0x1a5639b86948d1f 0x1b0a359c7370d65 0x1cdc36446bf8e6e)) (q (w 0x1a6639186988d87 0x1a82333c6fb0ccd 0x1af434946a18df6 0x19ee35e867a8d27) (w 0x1ada352c6bd0d49 0x227c00c46b78d7a 0xdae1b580188d7b 0x6217bc2f70031))))) (q (q (q (q (w 0x1ffc00c42f385e6 0x1b4e44e80188d93 0x62174c2e90031 0xbe400c42f585ea) (w 0xd961b2801885f3 0x621b8c3710031 0x225400c46d5906a 0x1b6644280188daf)) (q (w 0x6236dc8890031 0x22ac00c46f5914e 0x1bee44680188def 0x62383c86b0031) (w 0x1e5c00c47239132 0x1cce44880188e63 0x6239ac8510031 0x5c1ba40198ee6))) (q (q (w 0x1cde4018374802f 0xdd2006c00d06e9 0x208439b40138026 0x1af641086bc86eb) (w 0x1b2227ac19909e9 0x207c36946c98312 0xba640082e88da7 0x1b5217cc19905f1)) (q (w 0x205c36b46d58fea 0x1b6640386d88daf 0x1bd236dc80b0db5 0x20b437b46f59052) (w 0x1bee40786fa8def 0x1c8a383c7fd0e0d 0x1e3439847239036 0x1cce40987328e63)))) (q (q (q (w 0x6239ac7f90e69 0xbac53340198ed6 0x1cfe2aa8a428e6f 0x1d1e30b85710a29) (w 0xffc1ed830f05ed 0x6da3a4c47907f2 0x1d3e1328ac3005a 0x3400980171145)) (q (w 0x1304009475b9212 0x854312476b8972 0x19b43ae47738b0e 0x15cc2fb8b150cdb) (w 0x77c10481b88f2f 0x6ac12782648fff 0x12bc25486a09007 0x20862c6885c902f))) (q (q (w 0x216a41ac1a904c9 0x151443a48518a8a 0x22162a288b290d7 0x2312444c54511f1) (w 0x1dcc310488d8a8a 0x22461fb838b0ee7 0x2240b28b1d02cd 0x1c4427d416782ce)) (q (w 0x22660198260912b 0xc0a44ecae9049a 0x16e4307489f8d82 0x229e386893509f6) (w 0xf3e1e883cf14a5 0x283a455c0b507d9 0x84c2c34a0f816a 0x18941308a43871e)))))) (q (q (q (q (q (w 0x294e2e285cb0c46 0x299e2ef842d0bdd 0xd82574c6010c81 0x108a58ac3b70772) (w 0x126426c4b1d8b9e 0x2dde01a80e49647 0x2a25bcc24d0269 0x137a5bdc3df0212)) (q (w 0x261c26c4b7d962a 0x2e0624b84d896ff 0x1f5a5c1c5e315d1 0x161a5c2c88105a6) (w 0x249c1f34b87871e 0x1bfc37e899f1292 0x130c3ad492789b2 0x19bc5c183af1713))) (q (q (w 0x2e045be4b8b8bc6 0x132c1698b829703 0xe340414b8d8c9a 0xb1c25286328107) (w 0x33c07082e8871b 0x2e461978354971f 0x2e2c5c9c38f0c49 0x24ba5c5c6011376)) (q (w 0x11c43ad492f8656 0x18044dd8625071e 0x2e5e24089b8972b 0x107404d80e113d5) (w 0x11c4261846b07f2 0x10ac4978b970eb6 0x178c30083d7104a 0x2e6e07083f89733)))) (q (q (q (w 0x2e76278858d0a3d 0x2e7e18f83311202 0x244400680130ded 0x2e8e3268ae89743) (w 0x18c25d2c3b909bd 0x13ec40a4ba78582 0x1da25d4c18b0322 0x26fa5d5c17b02de)) (q (w 0x15cc27c4bad8216 0xbac1788893114a 0x2ec62fb812c975f 0x1984151c6b90545) (w 0x15cc4534287850e 0x183c2b382868d73 0x159c30742878c2e 0x2ed621583f89767))) (q (q (w 0xa143174bb781be 0x12d635084b50d3a 0x184a5dcc4c9083d 0x191a5ddc2990bf6) (w 0x42c4514bbd8bc6 0xbac1f24bbf8212 0x19344dd4bc185de 0x1794198841c9787)) (q (w 0x2ece2b08bb2978b 0x2d625e3c1fd0c2d 0xf3a5e4c21d0436 0x2f041f383ed05fa) (w 0xac415787ca9797 0x2f3e27884f8979b 0x18925dac3d71769 0x99e15882670ba2))))) (q (q (q (q (w 0x2f462b385630c59 0x2f4e4858981121d 0x18425eac3310a61 0x2eda5ebc57f03fa) (w 0xdc1794bb787ae 0x29a65348bd697b3 0x3400b80130dad 0x2f1e0ff8bc697af)) (q (w 0x2f6e1eb842b135d 0x2c0615888291601 0x2f625eec16f0291 0x17fc3174bd98326) (w 0xfec1c4848c97bf 0x2f8e38e874097c3 0x2f9604b83630121 0x24925f3c01705e9))) (q (q (w 0xd6a5f4c37906f6 0x4c37d4beb876a 0x2fb646d8017001a 0x93c0678ac316d5) (w 0x7ec5344bef92aa 0x29a649a870d03fe 0xde43078af909f1 0xf5c5e24bf18afa)) (q (w 0xcc41ad4bf38856 0xfec1c4831a97eb 0x2fde00480cf07f2 0x245a5bfcb7f123d) (w 0x4325fcc7ef094a 0x10845fdc41d009e 0x2ffe2fb8a6297fb 0x17342984c01894a)))) (q (q (q (w 0x125c3504c038c7a 0x125c3684c058942 0x2d44934c078942 0x244400b8ba09813) (w 0xf5c21683f89743 0x303632489ba9817 0x2442607c5730b6d 0x982608c56f0c7a)) (q (w 0x3042609c1970326 0x17441324c118ad6 0x305e0af80e4982b 0x2ae4167859d0c85) (w 0xef44ab4c19855a 0x306e157826892af 0x2f9a55dcabb0fb9 0xbd25f3c32b0666))) (q (q (w 0xf5c4aa4c1d819e 0x30862fc860e983f 0xd62611c331083d 0x1b82612ca01063a) (w 0x1b8629b8531045a 0x309e1ad8a010791 0x13d2614c3a506b5 0xbc1a944f58ada)) (q (w 0x33c1fd4c2b86b6 0x13644d083e6985b 0x226644c8262985f 0x168a618c9490c5d) (w 0x2e0c528822f845e 0x30365c98c0c9867 0x251a61ac04306a9 0xf7c17b4bfb97f6))))))) (q (q (q (q (q (q (w 0x13644c3862c986f 0x3b607687e09873 0x221a61dc3a70b49 0x1041934c3d9782) (w 0x1c4c50883e4864f 0x2fc427c85bb187f 0x2492620c3790afa 0x24d44cf857d05fa)) (q (w 0xe6c1cb851e8afb 0x249625184dc8737 0x1072621c5710c2d 0x2e41f64c458986) (w 0x16ec51b43ed8602 0x1c0450e85e8946f 0x14ca624c4d9188f 0x176c31585310a5a))) (q (q (w 0x312e1d583408a5b 0x2840a44c4d8a4e 0x177c21d85ee989f 0x12441b3848a98a3) (w 0x124624f87d28917 0x129441d85e31095 0x1c143a14c53893e 0xc340db4c5589b2)) (q (w 0x3166158826298af 0x316e20385bb15d5 0x31762c685f712b1 0xa2e2c685f70515) (w 0x4b262fc6550bdd 0x289a630c75d126a 0x9ec4184c638c9e 0x139a633c82f18cb)))) (q (q (q (w 0x141c3b944e789c2 0x31ae39585ae98d3 0x2a5a636c037036d 0x281a54bc5b90b7e) (w 0x2a5c30a84f90b76 0x2a5e32d85f2940f 0x1c345b04c6f889a 0x3196632884696c3)) (q (w 0x2cf2638c44d18c5 0x19d412d4b3d808a 0x19445134c738336 0x1bf44988406944f) (w 0x16341de84d698eb 0x31de49b84da89af 0xa7c1de8c798c26 0x1ecc3b688490bee))) (q (q (w 0x5e40bf86571096 0x289c48e4c7b944e 0x1294513884a98fb 0x177c21081050fa6) (w 0x124c0c1883d07ae 0x31f60c1883d18fa 0x212263acc7509b1 0x31ec41e4a839506)) (q (w 0x26241c64c7b8306 0x1f4c2c683bd18ff 0x212c0bf81710eda 0x17742ed88311082) (w 0x31ec0c1883d0bde 0x32061c5858698f7 0x137263dcc7d18f5 0x320e1de8c7d988e))))) (q (q (q (q (w 0x3192642c545107d 0x19343374c6598f6 0x321e1e68c7498f7 0x17ba644c83b123a) (w 0x9b43184c8b8cae 0x32364988949080e 0x1b74309825507cd 0xf342fb8c8d0e96)) (q (w 0x323e0bc87b2991b 0x101c375899f14fa 0x5c43e980fb093e 0x60c41e883b079a) (w 0x31964188c651072 0x1f4a648c67b00fd 0x25244998c9382e2 0x17dc14f86130e96))) (q (q (w 0x21244ee86511096 0xbda4eec5df1916 0x154c2f84c9580c2 0x31944ee8c8e992f) (w 0x20f4418827b108e 0x127c56d49dd8306 0xf7c41d4adb8926 0x2b6e24f8c5315b6)) (q (w 0x29ee2da8a7b09bd 0x912629c3bd09bd 0x5fc17386430452 0x1fd44228583059e) (w 0x91632682b11786 0x137c2c58c6b0e05 0x294c2a283bd0c7a 0x5fc3b6883f0c02)))) (q (q (q (w 0xe3c244845d048a 0x2f0c32689810ae2 0x3122122c83d0562 0x127c4914c658a7a) (w 0x323e3e9883b18d7 0x326607580ff0202 0x98a64dc0fb1245 0x10842618145054a)) (q (w 0x20ec2f183df0152 0x5c43e98adb1936 0x1b541278c991062 0x144414a8c4295b7) (w 0x2d5c0d985d504d2 0x17a429e8c851887 0x277441782451092 0x1bfc49a818302f2))) (q (q (w 0x323a122c701143a 0x323e0758103020e 0x32660938061106d 0x24c41228adb191e) (w 0x20bc41c81790dfa 0x9160c1883d13ba 0x178c2118333106d 0x1b5441d83cb191e)) (q (w 0x354063894507ce 0x267c49882450156 0x20f441c86ff0dfa 0x9160c189dd105e) (w 0x137c0bf83bd0ed9 0x9160c1883d048a 0x324a56dc0d51885 0xac45414c43894a)))))) (q (q (q (q (q (w 0x2cd40934a83852a 0x31c4f14c8f81aa 0x2a0c64786d5193b 0x310c26c86ff126a) (w 0x20c41638c92991f 0x323c64c80ab124e 0x2102621c84b1886 0x22640dd851d127a)) (q (w 0x162c2de853d04ee 0x2a0c1c686310bd2 0x1abc49a8949143a 0x1c2437f86fd0e02) (w 0x1f4c25282c709b2 0x41c08081050daa 0x310c07588311912 0x20bc41c82451096))) (q (q (w 0x9160c1883d13ba 0x1a6c60285951871 0x184c30782a10af2 0x2e0437f89351776) (w 0xef462e451d8bee 0x20cc3f9851c9507 0x1476513884b1086 0x322c158850914a5)) (q (w 0x14744248b818cae 0xa0c35a86b70d66 0x5e43d98245108e 0x20bc0c1883d022a) (w 0x172c62c424593ba 0x2774158882e8507 0x84c2868c6c8a3b 0x17442eb8623167e)))) (q (q (q (w 0x36428e826304d2 0x14764ee882f048a 0x1db416383bd129d 0x20ec326817f1096) (w 0x3ac08181070fa6 0x20f418d8061024e 0x311c26f46b3806e 0x1ade18688368d6b)) (q (w 0x20c45ec84810d66 0x175c1278b3f12de 0x3640c1826304d2 0x14744ee882f048a) (w 0x14764ee882f0562 0x98a359caf90c2d 0x3642eb894f85c6 0x176428281b6980b))) (q (q (w 0x6da282c2651586 0x27744178b3f0d6e 0x15cc49c46b7848a 0x127c63a85bb1887) (w 0x41c081883b0fa6 0xc6c030812701d6 0x6c435b4c59907e 0x9a235bc9dd105e)) (q (w 0x316435b8c5d85c6 0x364282824f0daa 0x123422f883d1092 0x14740bc8b3f0712) (w 0x914602896f0306 0x3172282c9dd105e 0x2cfc28286b7806e 0x20bc12280d9180a))))) (q (q (q (q (w 0x16ec63a450593ba 0x253a531ca63180b 0x91406c85050b96 0x20da282c9dd105e) (w 0x994561803716d6 0x1fd42e485cb167e 0x2774417824501b2 0x21142498c18929f)) (q (w 0x277441785050fea 0x1a2449d816696d7 0x136463a87090b76 0x1db415e883b093e) (w 0xb9c07581070fa6 0x49c3d9817102fe 0x1840bc81f90412 0xc345ec883f036e))) (q (q (w 0x175c1278b3f12aa 0x20cc3f9826304d2 0x91428280d91086 0x60c41e89dd105e) (w 0x7e641b851d1092 0x117c16c86411095 0x1f4c2468c0108ba 0x184093810302c2)) (q (w 0x25545f783890daa 0x3643fa8b3f12de 0x14144a78183107a 0x21244ee882f048a) (w 0x7e414a88370a3a 0x14161878c5688bf 0x3ac081849118e9 0xd52081c061024e)))) (q (q (q (w 0xe0c48e8b6b0686 0x3ac2468c7506c6 0x1b54016812702c2 0x20ec28283ff0206) (w 0xf6c1eb82651586 0x117c2eb83cb07b2 0x36428e883703f2 0x20f44ee882f048a)) (q (w 0x2d2c28941038306 0x1974360830482c3 0x117e4d2861683f3 0xf941f380250009) (w 0x1bfc140899f0d62 0x136407d80f501f2 0x5c43e9849f18ea 0xf3408a88330fe6))) (q (q (w 0x10e441d84451072 0x60c41e810304a6 0x40c227884718ce 0x95c27f4005906e) (w 0x14c40f7853281eb 0x40e18f8a9481f3 0x7be2a384f30a1d 0x20da140c3d70845)) (q (w 0x9f44184491886e 0x1476002878f0a0b 0x1ac641782791061 0x31d437f81170dbd) (w 0x20e441d83cd09b2 0x143c78443086e 0x45e2ed86510bde 0x176c360c6510bd9))))))))) (q (q (q (q (q (q (q (q (w 0x45e08b88368dbf 0x45c282c505108d 0x311a08bc0050f1e 0x154c41b494f8a8a) (w 0x277632885ed134b 0x2b0e15a848512d9 0x1e3a539ca7309b1 0x3e25b5c0050a0a)) (q (w 0x2fbe2ee854709e6 0x20fc60cc58d1082 0x24e461c85730b16 0x2dac08b884b0bee) (w 0x20c40798406988f 0x20c262bc5df1076 0x17b429e852104d6 0x18b42dc85bb18ae))) (q (q (w 0x143c7858d0c66 0x151c2f64c598cae 0x31644208c5d8bba 0x3cc62d4c598cae) (w 0x177441d88311082 0x24c4002878f0bbe 0x3cc4184c679292 0x212c002878f18b6)) (q (w 0x10dc2ae4c5b822e 0x316428c8c5b1076 0x316608b884b16d6 0x210462dc54d106d) (w 0x319c64585ed18b2 0x252462388490cae 0x136437e89311446 0x45e5b581171096)))) (q (q (q (w 0x18b2623c65714cd 0x266c28f4c598b26 0x3062636c40b18cf 0x27542d74c198b16) (w 0x32262c68aeb13ab 0x17c2647c3d707ed 0x32662a98c93886e 0x1db2589c4371625)) (q (w 0x176c4ee4c9f82ea 0xef42b9895893bb 0x1db42fa858b1092 0x5d4320864315d2) (w 0x20ec24f87d305a6 0x277441f8837086e 0x14f451381170926 0x1db62ed86510bda))) (q (q (w 0x24742ef84911915 0x12d248ec1170eda 0x3064309862f058a 0x15ec2bc89351292) (w 0x29d437f86fd1552 0x20cc3f983bd09be 0x127425084971086 0x17dc08b84a51062)) (q (w 0x2474424876d1096 0x212c25287d3193e 0x190225ac1170eda 0x12d4282476d8ca2) (w 0xfda25ac0050f1e 0x27d248ec43d061a 0x30c43a549dd8852 0x163438b812d04d6))))) (q (q (q (q (w 0x20fe2fb8553107e 0x29d64988a231501 0x212c418883f106d 0x212421f85f3144e) (w 0x177442082950562 0x1474423865b15e6 0x1e3a41fc4b5107a 0x2b9c41d800516da)) (q (w 0x2a0625a883d0cb6 0x318c554c449106d 0x20e4540884b1833 0x212428e8847107e) (w 0xa5415782b10f66 0x211a28ec4b5107a 0x1e3c418827d1832 0x1ece25a883d000a))) (q (q (w 0x20fe25a8aa91079 0x1412540c4b112e5 0x20fe002878f107e 0x1412554c3b50b69) (w 0x143c785058cb6 0x98a60cc4b5107a 0x1bac4cf851d15b2 0x5dc3e984b118ae)) (q (w 0xf343d9884b0b96 0x12d441e8ae71076 0x9f442385ef1072 0x1e3c41f8c191062) (w 0x79c16b47d3800a 0x9844d2889d036e 0x17cc2e5889904c6 0x9f4423843f15e6)))) (q (q (q (w 0x20f4002878f1062 0x11e4314483f896a 0x1ecc28e883e913b 0x12d441e81770fa6) (w 0x8244d281b68f67 0x17cc2e5889904c2 0x20f43e9843f15e6 0x14743d982e7096a)) (q (w 0x143c7850516d6 0x18ba25ac4b5107a 0x28141f4450595de 0x1e3c25a86b08a3b) (w 0x14fc27d44b5800a 0xf4c63a46b189e2 0x3cc20447b3892a 0x20fe2a288928fa7))) (q (q (w 0x224c2a28b61175d 0xfdc01a83f8934b 0x1a241638164940b 0x1d9649984a50eca) (w 0x1a143978ac702a1 0x213c37386dd0352 0x1e5405a827907ce 0x1f6409b81050f72)) (q (w 0x4a417882ef0eca 0x17dc07588691066 0x2841748a05110e 0x11842ef84650842) (w 0x5a4086412988ce 0x2294094888f0306 0x119c2108c8b0142 0x220a094c5df08ca)))))) (q (q (q (q (q (w 0x4a60948137886e 0x4a60948a271151 0x4a23b2c279109d 0x267c5e04129826e) (w 0x2dae3e98ac78dd6 0x2f6260cc2ed05de 0x30c61348263049e 0x315e00488030635)) (q (w 0x20ca64fc2b10ec9 0x110c5024ca192e2 0x329604d82e89947 0x119c2218ca307f2) (w 0x267c61e8ca388c2 0xbb444187d30dd6 0x17ba653c88b05de 0x329c3ca8883089e))) (q (q (w 0x22a2654c8690252 0x1b744988a6b0ca2 0x32ae17782ed1782 0x111c1fc8a051949) (w 0x2fba656c46108ce 0x195c4524caf8b16 0x222c6558ca89963 0x329c3ca8cad110e)) (q (w 0x223a654c8690252 0x1e546548cab8306 0x329e4348129194e 0x32a617782ed0fa5) (w 0xff41328c5717b1 0x9e4419884f171e 0x328c65687950b96 0x315e230846706ce)))) (q (q (q (w 0xbac17780b507d1 0x213c06d892c9947 0x1ee409d82e904f2 0x32a4375899f1946) (w 0x223c5638a6a8277 0x221c09d87950306 0x172c2ed88a918ae 0xbb4094888b194e)) (q (w 0x3292094c86905de 0x6cc2c3413b81ae 0x9a4127821305d2 0x354174492d84c6) (w 0x189c49680c718af 0xd9c13d884f0562 0x11a6452846108d2 0x2692496c27b109d))) (q (q (w 0x200a651c4690c1a 0x14f456d82e90136 0x1439d87550bd2 0x2b6e5e0899f1422) (w 0x3ec653c49f18e9 0xba409f87d9195b 0xff421783171116 0x2b6c443813b12de)) (q (w 0x118423482ef1946 0x32ac13d884f08ce 0x11a643481291142 0xffa56dc7d31115) (w 0x2282651c0dd061e 0x21a40948cab84fa 0x2542094c4690f2a 0x14c2234c2ef05da))))) (q (q (q (q (w 0x25462f0859b065a 0x2f52659c1ab04d1 0xbb42044cb58bca 0x13043214cb785de) (w 0x11a656384689973 0x2b1e00b800d05d1 0x51a65dc1a91065 0x9a265ec289055e)) (q (w 0x4ec1748cbd1976 0x32fe0b881449977 0x2941318b750512 0x222a5bac13b1976) (w 0x1104217888f195a 0x5c40a1444185de 0x17942114cbb82f2 0x1cec4cf8c3c9983))) (q (q (w 0x330c22288829987 0x49c0508cba9987 0x331e0388126998b 0x26ba662c0711989) (w 0x26c62b49af8bca 0x222c23487d898af 0x331421c846982e2 0x315c5ba88871106)) (q (w 0x93c0d482e896eb 0xac462bc26304d2 0x9ec5ba884e9993 0x160948869000a) (w 0x188a5bac30d07f5 0x332e2c186010566 0xba20d1c68f0345 0x145a06ec09b01ba)))) (q (q (q (w 0x9f43ca4ccd861a 0x164348005199f 0xbc417785f50e5d 0x334e32a8a2a99a3) (w 0x56c312860517b9 0xfa25eec2b50cae 0xbbc05d8cd10dba 0x2f72668c24905d6)) (q (w 0x2f7600288a10252 0x33562f985550b0d 0x1e5266bc6750e29 0x226442782791976) (w 0x2f740a3828f0512 0x51e094886905d2 0xfec049835100e9 0xb9c2f9812719aa))) (q (q (w 0x98c3b24075888e 0x1d4147c7950127 0x1e5203ac38f0cae 0x1d424480930306) (w 0x240f5828d0272 0x29405080a70136 0x5e465f4075871e 0x10b42104093851e)) (q (w 0x1d4049428f8bbe 0x26c32b86250c46 0x110c4414075814a 0x213c4f388870127) (w 0xd4617682631916 0x10fc5eeccd1110d 0x33545b88bdc99ab 0xd4444781830f2a))))))) (q (q (q (q (q (q (w 0x213c30088a90b8a 0x1714645435184c6 0x221c668879496e3 0x222c5b8842d0876) (w 0x213c05387b906a2 0xd4604d80a504c6 0x195c62882790f29 0x103436686ea8f73)) (q (w 0x1ee444580fb0962 0x9241a881330fb2 0x18044548263109e 0xbbc17680750bea) (w 0x1d6052809b05e2 0x1d414482b5197d 0x4cc64f87948267 0x4a4434814700ea))) (q (q (w 0xfea03ac0051142 0x10b45f041338712 0xfe20a3c3d71816 0x2f841fc41338266) (w 0x66c2b9850086a3 0x29440182651126 0x1bac3868c57197a 0x2e3c0a3888b0fa6)) (q (w 0xbb413c8833109e 0x229417882eb05de 0x19c0b48126814b 0x29c17b81431066) (w 0x1e5409d844706a2 0x32ea052c801014a 0x56c1fc413b8252 0x51e2ac88328287)))) (q (q (q (w 0x175c0ae88990ec9 0x220a0adc3fb07fe 0xba406e815b061e 0x1d4052813b0f2a) (w 0x21a409480051142 0x4ee00288a10126 0x4ec05380930285 0x4a443480a501ba)) (q (w 0x24e03a80051142 0x3292052c137128d 0x213c14a82631132 0x1cbc12382490c26) (w 0x229417882ef0bee 0x37650887550dba 0x1db2052c0a70149 0x308a053c291051a))) (q (q (w 0x14fc4418897086e 0x1b0209dc893175e 0x154c44141438bbe 0x1c4409d814302b7) (w 0x5a44438bc10dc6 0x2f0444580dd1152 0x177c05340dd910e 0x52462780a4814f)) (q (w 0x1f6449988a9014e 0x1b744a4888b01ba 0x221c452888f1782 0x29e3288c50814b) (w 0x2f0206ec6ff09b1 0x294249888f150a 0x22840948869110e 0x29603a8093000a))))) (q (q (q (q (w 0x325c5d7853d0be1 0x176c37187111106 0x1b744988a951152 0x220a094c2ed1782) (w 0x144508129089e 0x1b744988ca90f2a 0x221c03a888f1782 0x24e43480a50126)) (q (w 0x24a052c54f1065 0x2dac44341298306 0x10cc21f888b0277 0x32da0a1c2ef05da) (w 0x225c079858d18ce 0x17bc57385dd1116 0x50c32d82f105da 0x228404981290f2a))) (q (q (w 0x2b6a0a1c869000a 0x112444141498866 0x5220aec53d0be6 0x5720a4c2ef05da) (w 0x228404981430cb6 0x51c4414143800a 0x2ebc374814882bb 0x17b427b853d18c6)) (q (w 0x17b20a4c64f0bb6 0xa46327828d8bb6 0x22a40a4889302b6 0x24c09487950286) (w 0x21a400288a100ea 0x10740278420800b 0x42c19c841e80eb 0xf5c21680748127)))) (q (q (q (w 0x177c2f841298bbe 0x4de0ae81370287 0x108a0a4c4370bd5 0x24ac2d7415b809a) (w 0x29451e415d89f2 0x113460c8794814b 0x4ec3ca4339911e 0x220c09dc44f0886)) (q (w 0x29444582ef05da 0x221a052c869026e 0xce6447843f0672 0x103631e822f0c81) (w 0xce454b45eb8bb6 0x21a409b888b111e 0x32820a3c883028e 0x222c17782ed0276))) (q (q (w 0x4ee4418869026e 0x127457585f71961 0x1b062ac8a468673 0x1e54374c44f13d1) (w 0x2f0436e89311952 0x1d962ed86c1110e 0x22a45358a4d0671 0xbbc17688830eca)) (q (w 0x225c0a3813b1066 0x21a409b888b014a 0x4de02f81e0814b 0x1f6209dc98b110d) (w 0x10ac5cb4147894a 0x333c450433987ae 0x27fa3b2c869014a 0x1ee61eb842f01a6)))))) (q (q (q (q (q (w 0x10e420f84651975 0x41c00788830666 0x22962e7862488cb 0xfe2002c4650009) (w 0x1114662846708c2 0x45c42780d91106 0x5c43ec849f04f6 0x144458469110e)) (q (w 0x333c43480a51142 0x1643480a51142 0xcd427981c7168d 0x17142e78074822f) (w 0x119e0c1876488cb 0x1b32002c005111e 0x12fc5d647658492 0x2ac06c813a9257))) (q (q (w 0x41c65b888a8277 0xc241aa498b81d6 0xc341ff49ff8786 0xf7c0544a3d81b2) (w 0x293608080c7049e 0x28864a98a210025 0x2b1a56dc5410bd1 0x14f45924ac78026)) (q (w 0x2b1e44d8ac695cf 0x41c19989ff1441 0x155c41949ff80c2 0x2d1e10b85889443) (w 0x144a5b5c3db16e9 0x12dc5124b7189e6 0x2e3e32c89ec944b 0x18825d7c27b10d1)))) (q (q (q (w 0xe041c283f70b9e 0x13460b984d097bb 0x17c25f0c2150b11 0x10dc2f74c198a9e) (w 0x176c2f84c238bbe 0x2c4e2ef8b12989f 0x1d3a633c3df135d 0x2946554c9f80e2)) (q (w 0xc341a94ca190d2 0x14f4593898a994b 0x70c22081e1024e 0x17c0fb87d9047a) (w 0x315c12681a502e2 0x364158826304d2 0x200413d8833109e 0x21a405288a11136))) (q (q (w 0xd52220cca10f2a 0x107c030898b874a 0x1841b54c57820e 0xe942e5835b0152) (w 0x32a6195841f0846 0x32ae083810105d1 0x19aa658c06105d1 0x19c1744cbb87b6)) (q (w 0x3ec4454cbd80be 0x49c0b8842f0fb2 0x21a413d884f01b2 0x32843ca80a51142) (w 0x32ec65e4cbf81d6 0x20cc00280eb197e 0x21a413d884f01b2 0x32843ca80a51142))))) (q (q (q (q (w 0x32fe24f84d89977 0x3fc49887d90dfa 0xf6c445866b196e 0x119c4478005149a) (w 0x3fe650879501b2 0x78465b853d1469 0x224c11e81c31116 0x6ac55c8cab05d2)) (q (w 0x994131819b0352 0xbc4175889b1002 0x28d66508795197a 0x17a429e81710145) (w 0x100465b89310e72 0x228465087951136 0xd0420e4cb7814a 0x4cc246836d08ba))) (q (q (w 0x2ae40e285d7198b 0x30c460f82df03b6 0x41c655817917b2 0x32dc445842f169a) (w 0x226c4008a350b96 0x32f406c844108ce 0x9ec4278cbb01fe 0x21a405288a11066)) (q (w 0x26a2220cca10f2a 0x10bc3ec888b093e 0x32f4220812702e2 0x213c06c8cbb01fe) (w 0xbbc176827b1066 0x2944508467111e 0x3fe650879510d2 0x28bc1678b8308d1)))) (q (q (q (w 0x220c244807108ba 0x20043268bc3071e 0x14f465087951136 0x213c15888330bd2) (w 0xf944cf873b04f6 0x3fc44382eb05de 0x294450886908ce 0x5c40a384d88883)) (q (w 0x267c37f8ca10f2a 0x221c17582ef07ca 0x22a4233888f01fe 0x32843ca81790882) (w 0x34465989a4828f 0x213c0a3848b055e 0x119c07f827b1066 0x1e5443480a51142))) (q (q (w 0x71c0ef40ff9942 0x150c0d58897028f 0x35465e82e9134a 0x14f405288a1018e) (w 0x20fa220cca10f2a 0x29445084411966 0x78c4018cbc88d3 0x8f4220883f0356)) (q (w 0x226c40084691572 0x1e5429e80a51142 0x111451e44419942 0x1106220883288d3) (w 0x32843ca84691105 0x28b41f2446981fe 0x228417582ef0917 0x330c4b747d9814a)))))))) (q (q (q (q (q (q (q (w 0x36407f82650bae 0x13fc0cd8ca10f2a 0xbac178873b0e1a 0x22842f484691126) (w 0x11043ec8887014a 0x21a405288a1125a 0xbac176813a8883 0x22a424e8ca10f2a)) (q (w 0x9ec42784411302 0x3fc05288a110d2 0x17a209dc467111e 0x32cc44984698a8a) (w 0x29ac49887390276 0x213c4c082b11152 0xbbc176827b1066 0x223c22080ff10d2))) (q (q (w 0x4ee05288a108ce 0x119e0528baf1141 0x1f6606c842f13e9 0x32f409381071991) (w 0x11040028a4d1066 0x4ec4458467109e 0x17a241fcca10f2a 0xba41998c250a7a)) (q (w 0x220c21c883f01aa 0x267c39d8833197a 0x213c52687d9187a 0x294450800508ce) (w 0x222c07f8ca10f2a 0xc3464748338276 0x6ac5a28512907f 0x20fc51082b1048a)))) (q (q (q (w 0x220c65087950872 0x4ec44588330882 0x916233884f01fe 0x22a456384c3128d) (w 0x147c055858d1952 0x1ce44cf8a2307d2 0x225c2a185e90e76 0xc441848cab135e)) (q (w 0xbbc40082ed048a 0x288400282f105d6 0x1e5421c883f110e 0x29445088831942) (w 0x3fc09d888b1066 0x184614841e800b 0x32ac1748be7158e 0x226c40083110612))) (q (q (w 0x220c21c88331442 0xf741ef8ca10f2a 0x29609d888b000a 0xcac1ac80691961) (w 0x2942878581158e 0x142e983df07ba 0x20cc4418a210872 0x1e54220813b1116)) (q (w 0xf7421040059942 0x3fe0638802814b 0x17ba09dc0c916d5 0x111c2f742458c92) (w 0xbc623c83f685d3 0x49a1f4c0d904c9 0x133a220c02f006a 0x327c093446786ce))))) (q (q (q (q (w 0x4f609e82928f2b 0x144a09cc1390525 0x1941aa429387e6 0x30ac1c5831c80cb) (w 0x5c36d43f386a6 0x20064658013001a 0x1b6a16ac2d516f1 0x30da419c0c701aa)) (q (w 0x179420f84210676 0x21a611485a4909f 0x223e0d5824d04c1 0xc72449c23d1395) (w 0x29f244bc03507ea 0x17945ed489b950a 0xafc16289da925b 0x26a62fb893892df))) (q (q (w 0x272e2b98b6109f1 0x30e24fac5790c1d 0x30c3344a218bee 0x5c3984a358166) (w 0x28f63d3800d0026 0x19ae1ed80cf0cd5 0x289623783dd1449 0x29ae1df83c30025)) (q (w 0x76a542c15f04d1 0x3112563c0330056 0x184a5bcc5e307ba 0x26e25c1c5f7053e) (w 0x1bc449149b988ee 0x2f662278804975f 0xf3424e8baf0b85 0x1fca2e1c191031e)))) (q (q (q (w 0xed404b4baf8aaa 0x2f6e2248c62812f 0x1362581cb030a45 0x2be43074c29894a) (w 0x30de40a85731752 0x20d261ec58d0a41 0x10ac60f483581c2 0x15cc5b08ba8983f)) (q (w 0x323e24f8b2a988b 0x1b225f1cbe30a41 0x1cea364c0c701aa 0x327e2f48573114e) (w 0x2f8e2c68be30bd1 0x101a4aac44512a9 0x63461e49b5936a 0x32a629e8ca18322))) (q (q (w 0x30c2655c5d704c9 0x7140e382ab0d92 0x13cc658c1df0a26 0x195413e8822996f) (w 0x32ee0c1878b0ff6 0x77265ec1ab1489 0x223c0fb8893038a 0x150c3f988190356)) (q (w 0xac440e81890b06 0x9f43fd4cc38a7a 0x27b2664c1830f16 0x17b42e285f309d2) (w 0x32ee66488231976 0x1fcc667c5591009 0x33244118cbb19a3 0x1bbc38e8c3c9977)))))) (q (q (q (q (q (w 0x20641e6849d080e 0x177440480f31056 0x17b4221880d0bb6 0x20142ac89711846) (w 0x20443fd8191031a 0x6ac2c34c3d9976 0x188c130838f0572 0xaf415889ed05ce)) (q (w 0x248c37986af04ee 0x3cc40284431012 0x177c415880d093a 0x17cc2e285cb0bb6) (w 0x63461e853d0bda 0x32ec40887fb031e 0x1bce5ec85f28573 0xae615c878b199e))) (q (q (w 0x1fca0a4c5df0291 0x10ac5ba42b98572 0x9f43c54c3d87ae 0x1c40d58cb69993) (w 0x20143f98819102a 0x62429e85430a8a 0x32de15c8823103a 0x62403881ab1961)) (q (w 0x2ea42798549103a 0x16342d48819100a 0x1fcc252838d09aa 0x1cec38681710f9e) (w 0x1d0c38287391292 0x32dc65d88110bd2 0x208c3fd827d0f16 0x224c4fb4cb18572)))) (q (q (q (w 0x15c45d4888f1996 0x1c34658882b1376 0xac465b85e90e76 0x208c13e878b0fe6) (w 0x1fec40e81890572 0x6ac2ab8b488573 0x98c0d28a6c93ef 0x29b640e818904d2)) (q (w 0x2f525a4c64d0571 0x2f8c4114bd589e6 0x6360c8818d0cae 0x29b25f1c6570571) (w 0x29b60e281c70d92 0x202419d8a951019 0x98c18f80d90d92 0x32ec408893d0a72))) (q (q (w 0x32c624e84da8d93 0x202265bc5511009 0x36429a880d0206 0x1b2413185c70bca) (w 0x1fcc5368cb7127a 0x20443fd827d0f16 0x1ce4498858b1976 0x2f8c41185e90562)) (q (w 0x2d24415818d1032 0x5c466441038572 0x2524081838d0f9e 0x2f8c41185e90e72) (w 0x20443fd8b491056 0x35413441039976 0x205466189f6831b 0x208c2a287f3100a))))) (q (q (q (q (w 0x40c15c82b10cae 0x201465e88148207 0x2dbc29042b99012 0xc661c583188d93) (w 0x1f3e3288c231009 0x201249ec0ab1531 0x2ebc61b49f7886e 0x209c3e7882b0bee)) (q (w 0x27dc2f8853d0206 0x32a440c47cf8bbe 0x176c2ee85f31056 0xf344048af3087e) (w 0x6440c78a230e5e 0x14f453f881893ef 0x27dc38584fb0d62 0x27de0c8818b0ae6))) (q (q (w 0x17cc536c4491009 0x318a5a4cbaf0cb6 0x27dc2fb882b14da 0x40c4138b49102a) (w 0x27de32d87cf101a 0x6440c783cd0d99 0x17dc24e8aea94db 0x177441588191693)) (q (w 0x19444154b6f8bb6 0x17b430785f7175f 0x1c444a4875316de 0x62c2b984fb0e16) (w 0x33443e7880d0322 0x27dc4088103104e 0x2ac17d81608317 0x17b25f1c3e707ca)))) (q (q (q (w 0x32a62fb8baf975e 0x1b744a4872f16de 0x6440c783cd17c6 0x209c66887cf101a) (w 0x6ac4fb88110206 0x20625f1c18b102a 0x32de3168aeb195e 0x2f8c4048a471009)) (q (w 0x29144024cbb99a2 0x2f8c4048cbb0b8e 0x33440c588150356 0x17dc24e862c8317) (w 0x62e0c587f297c7 0x170c40284431011 0x2f643c580f30bee 0x209c66887fb0be2))) (q (q (w 0x20443e7880d0206 0xae43f945c393ee 0x20643ae853f14da 0x170c2e385dd16de) (w 0x203408188270bee 0x33444fb88110f9e 0x1b7c415418b8316 0x29620c5ccd10316)) (q (w 0xae628885130716 0x20542e1c5731751 0x20542a28c448f9f 0x62c4118103104e) (w 0x13cc0d582b893ef 0x20142a8807113ee 0x1fec13e878b0fe6 0xae60c588230206))))))) (q (q (q (q (q (q (w 0x33224fbc2a5111d 0x1fec2ab81e300e2 0x6244fb88930356 0x20140c58823103a) (w 0x2b6c40a41898fe6 0x208c15c88190312 0x1c342e1481d8316 0x207408188270e76)) (q (w 0x20640c488150a82 0x40e0c588230572 0x1fdc14f81790f61 0x9ec3fd41898206) (w 0x6260c48a608317 0x62e081818b0fed 0xae629e85550f9d 0x1fea2e1cb6f1021))) (q (q (w 0x6243c587b184f2 0x313a0c4c1030fee 0xae43f947cf8886 0x20ac2ed86510bda) (w 0x208a15cc70d0bee 0x62415c88158316 0xae61c2850e8313 0x17744158ca11031)) (q (w 0x27a43f948198bb6 0x62438c8819100a 0x20240c58823088e 0x40c3d887f68fe7) (w 0x1fce3f9878b0f63 0x201608182790fed 0x297c2e1cc6f0b85 0x1fcc29e87b10f16)))) (q (q (q (w 0x6243ae818b1046 0x1d742e141899012 0x176c41585f70d9a 0x6241e68191031e) (w 0x13542d58c368317 0x17dc24e8be3196e 0x20445d7875d0dfe 0x32a4536418f98de)) (q (w 0x33440c58189031e 0x62413d88228313 0x40e3fd81030fee 0x40e08188050f15) (w 0x1fea0c4c4490be5 0x334440a41038206 0x20143c588150de6 0x209c40a86570ff6))) (q (q (w 0xed426e41038206 0x299a0c7c4930317 0x2a343c541918ca2 0x40c40685df0f62) (w 0x404633410399a2 0x1bce2fa86408b87 0x20523c5caef15d5 0xe4c5a341038206)) (q (w 0x1fce1c488968f63 0x24aa147c3d7051d 0x193466547f78862 0x201606c88328ff7) (w 0x20fa122c5db0489 0x111409d48098856 0x170e21c85c28277 0x2d62406c54116cd))))) (q (q (q (q (w 0x177407c48118a82 0x20561c18bdc81f3 0x1be23b6c5db0ed9 0x10f43a446f98a9a) (w 0x206629f8b9c8e93 0x27fa40ec6011819 0x19344fc48238872 0x20ae2f18c32904f)) (q (w 0x323235bc0350d6d 0x15144e54833893a 0x225e1578a84907f 0x39e073800901d1) (w 0x3a629a85c70a71 0x207229ac3db17ed 0xd461245398c92 0x1bc3c0481d86b2))) (q (q (w 0x18c451492b908e 0x26457f49cb908e 0x1c0078c1693f3 0xaec52489fa93ff) (w 0x7e2530c48501be 0x192c52841f98206 0x2a161c5862894db 0x2a3601b850b0635)) (q (w 0x2b6e06c8b3f0266 0xb43a7805f05ed 0x2f5a3a7c1930bae 0x6a44254aff91ea) (w 0x40437b4b4784d2 0xb5c1734b67820e 0x79c0f582098412 0x1bda5b7c05f036e)))) (q (q (q (w 0x49c4f1cb6f13c6 0x9a40b88b4716ce 0x8260f38208968f 0x278e134817113c5) (w 0x6dc051853d1905 0x17bc5b189150412 0x1e1448885cb049a 0x238424f826902fe)) (q (w 0x1fc40c188ef168e 0x6de131812702e2 0x6de0db8b3513c5 0x3072104c57509f1) (w 0xd141fc49e381c2 0x109a5a3c9e307fa 0xf925b3c5e307ba 0x2a841f24b6f83f2))) (q (q (w 0x312550c935133e 0x316081865d0cfa 0x331233ec71711dd 0x2d8c0ed8ab9038a) (w 0xd440b882df06e6 0x1c0058a05024e 0xabc15885cb00ce 0x255406c81a904d2)) (q (w 0x2025cec8350bae 0xe461f780390722 0x22f445f8c010fb9 0x2ea60e2855a87df) (w 0xc5c5d488b91571 0x76c0f1839107fa 0x19c005817f05be 0x6a413482af055a)))))) (q (q (q (q (q (w 0x20d42eb895501b2 0x8b40ed4317888e 0x15ac55c88930723 0x1ec63d88038906b) (w 0xff218bc3171739 0xd941b882f3091a 0x2e7618d83fc92ab 0x2ea6252849f11c1)) (q (w 0x2ea43f0849d0fe1 0x2ebe2df84069753 0x14f455c8c491211 0x76c0f18ba90386) (w 0xb6416f82e30c7e 0x255402f883502e2 0x172c2e881970bae 0x36407f81ab04ca))) (q (q (w 0xac4223842f062e 0x156a41ac2af054a 0xb7c0ed81e3038e 0x175c127895500be) (w 0xc5c06c8265032e 0xabc1588447088a 0x2f6622288b897af 0x8cc025853b0ab5)) (q (w 0xeac19e4bdd8386 0x2f7411880530a4e 0x174c17b81c3026e 0x11745ce433d8b92) (w 0x2d0c1d484cd06ce 0x156c1f7859d0c86 0xcf44aa81c3026e 0xa54223842f088a)))) (q (q (q (w 0x224c55c82af0562 0x64c152831717b2 0xb640b8883517ae 0xcf606c811f05c6) (w 0x5141b384611739 0x5c419e83db0cd6 0xa94222831701b2 0x47e41a811f055e)) (q (w 0x64c06c874f12a9 0xfbe2ce80e8867b 0x11862b98b610d61 0x78208fc125023d) (w 0x1b62092c23d024a 0x98c12784450386 0x1674323452781b2 0x258a335c4931752))) (q (q (w 0xb3c335474f9892 0x5c40f8874f1752 0x149c092853d0ab6 0x10bc222831707c6) (w 0x172c6098cb3088e 0x9a40d282630ba2 0x7da092c0d9023e 0x304c22281251172)) (q (w 0x9a40d28263049a 0x28c208fc0d9023e 0x49607d84b1058e 0x47e08f84451161) (w 0x149e25882c71665 0x140a2adc1c303b5 0x23ac2a285730d66 0xb8c17d897111da))))) (q (q (q (q (w 0x14d40cd82950562 0xfa413183fb11c6 0x36412783db01fe 0x1184471466b823e) (w 0x16740cd81ab11ca 0x78411981db0a7a 0x2ae416c82df11da 0x118640988e90562)) (q (w 0xc841dd823913b5 0x147c2d785b11776 0x1c4438c87270ea6 0x15cc22b8501114e) (w 0x162c476835109e2 0x8cc413821911ca 0x14f416782fb1452 0xfec56d889303ee))) (q (q (w 0x934051819b034a 0x98c13488e30bae 0x23a400284611966 0x5e43e0881311ce) (w 0x1240b8817f0ef6 0x49c08388d3009a 0x1ccc08f80d900be 0x118608183170cd6)) (q (w 0x163427f87590c65 0xbec51488e509e2 0xfec56d88930a7a 0x175c12680a30336) (w 0x32cc131826911c6 0x234c258881311d2 0x118447782c7020e 0x49c43981710fc6)))) (w 0x1ccc08f80d900be 0x280c3170cd6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,657604719426961424),(20,130868728892618215167950853),(50,65289669010057028514750597),(58,9076798002144061571207),(65,887303695062114436),(66,3189150858733221330172583010611119795462086660),(73,8191327264457945768071),(75,6493907013966452818001),(81,4746658316116929172625806335336584),(82,9076798003793396162710),(83,140204444410009),(98,163423802254450952530827460612),(110,27918082142),(115,954862087519273109),(116,1071984270166769830),(118,7895918079571503816727),(122,107598235323386771133603861),(124,9187550532977523703905),(127,1031423831812808851),(129,35),(135,117658348617879),(136,954848893111279751),(137,7896021713497137275014),(139,77077581330140232613699719),(143,8265118743251154968729),(146,14094852773211485429791),(148,1121518367436087431),(150,1711436586065633340),(153,972894631594926228),(154,75564874335441879278280861),(155,8560081976655523029127),(156,75564874335441879278264467),(157,1031441426146336915),(158,75564874335441879278280851),(161,136904768684247),(163,8560329674634894049415),(164,1153058409375523017),(171,102265185853589),(173,74356907868128918665224327),(174,33249445004552116728627268),(176,8560320682280187363476),(179,3189150858733424164177580376735060671508693009),(196,1153058409375604937),(197,193528073035870),(198,846776246755074181),(199,193529013477473),(200,140204444410069),(208,1315079681447600132),(209,1787984030600568836),(218,810742502202318980),(219,5192925800991526159960096585711742),(220,1026919682631049348),(224,1324087980348203014),(229,105014636109975),(230,126455112851590),(231,126455515504774),(242,14499618255385133416482),(247,1121526065091354820),(252,30225949706249592599789572),(259,130870204740245898366582796),(260,13134550210374361784388),(274,126941269622481847775969294),(277,1035944471051493460),(279,131407076245695),(290,140204713124056),(307,9445872497403442266260),(320,9076770979996407218326),(321,139104798285972),(323,940872212773482898478650900508),(325,38388006945228844958466096),(326,140754603155688),(327,1121518367436087446),(328,140204444549345),(329,70126147164367078200475797),(337,14314948152665208881180),(340,8633927506343123763357),(341,9335106447525834768546),(347,436900846740488214),(348,8560320698774741164228),(359,1148546560659128482),(362,77078245219249011094184093),(372,1153058410315030681),(376,9335065929974743187652),(377,887298196832829572),(378,896305396087570564),(379,950348591616016516),(380,124804368744580),(385,1459212463857246212),(386,1459221259950268420),(395,8265100711259654004869),(396,1067469673342738564),(397,1026932878649892996),(398,1026937276964839556),(403,1468220762757849127),(404,1468229558850871302),(412,1139528917520589001),(414,2810204269756194895119569514542614755587178628),(415,123151745196057),(416,1035941177416278150),(417,1035945575865442438),(424,623989487689483388551901184148),(432,15053020595190753755202),(434,923326993851793540),(437,932334193106534532),(440,986377388634980484),(442,119860593524899),(447,15495751454661412421644),(454,14093884489946423025695),(456,8818336396986193051784),(461,13208337187768711651407),(464,124825649582289029129879566),(487,2150145892881844370974053398265860),(500,959366238378950809),(502,1531279404347629573),(503,9408884439712303276198),(505,586853704731496090487578239174),(518,77380661420849021262217422),(527,999917878962077846),(530,9408812373322373521543),(544,972885831676248197),(549,119307280056406),(557,15827855906080488570906),(559,563009333559427132),(560,631417127740570579284161142880),(562,1130525566757953671),(563,9371954918370355814558),(564,25233924197),(581,544992735221399620),(584,136903762043048),(602,168),(616,76775091584784699926102169),(619,4685936918816467959825),(627,1139548159779528892),(634,15436906723),(640,554661519836535858324707418208),(642,1616862093402554430),(644,77380587629359780008001717),(654,267426484283635822124312592404),(659,38388007003775639040221215),(661,1044961022799618212),(662,9408961004756541432034),(663,8560320698775009263749),(666,8412688192242479177875),(668,1148557009912176828),(685,6494042136800291520647),(702,1878069770868924493),(707,130307430383788),(708,138554371571884),(720,139654017630414),(721,131407076245678),(722,139654017433774),(737,1040449724912705683),(757,77380661420850670529659086),(773,187475122028604),(801,1153061708313116862),(802,1035914782559625239),(814,14351864145614343290884),(815,138546787033113),(816,14352044302795457003554),(817,14647012050793696116740),(818,572010484829143110),(819,14942159955973048942596),(820,15089733908562725355524),(821,67707705026639085608001632),(822,210564866326636),(823,9445881522749001547966),(824,3579091736498750930966),(825,14352044320389790793794),(826,3547445),(827,572010484829167686),(829,3350797),(830,628941244415021543603325861926),(831,3136315801445440061448),(832,3547417),(834,3547421),(835,3383583),(836,3547423),(838,3219749),(839,3252517),(841,3350821),(842,3252519),(843,14499618272979467206722),(844,14794766178158820032578),(845,14610298719827390726178),(846,14905446625006743552034),(847,15089914065743839068194),(848,14942340130748496445506),(849,15385134048311459332122),(850,3350833),(851,1391681010038964244),(853,12581242465404718710820),(855,3547447),(856,1603340847884836900),(857,196271215050812),(858,66527433597008),(859,141300466098309),(860,1878069771070382116),(862,129202415255684),(863,3252549),(864,1121531561441304745),(865,3252551),(868,314470019275912684102266372134),(870,1878068121400131634),(871,1896082519909613618),(872,14610298737421724516418),(873,80273342496875),(874,92368775725188),(875,1026900988382969956),(876,109960961769604),(877,954843394345042004),(879,17114800360),(880,74357498236005667501834374),(882,262473514794756239832709087236),(884,1121531560635736217),(886,136904768676053),(888,3514711),(889,9445881518899099844731),(890,1134987379439861884),(891,1143994578694602878),(892,136904701452441),(893,963850593599782998),(898,3514721),(899,80273342496822),(902,3416421),(903,3449189),(904,3481957),(907,4686036001307274739750),(909,3449191),(910,3481959),(913,1035908187637710950),(916,4686036001307274641446),(917,3481969),(918,136904701681880),(919,1860053722890649650),(920,684627416702812184),(921,1008886589873487968),(922,810728206269186100),(923,4612176960270029594628),(926,3121529),(927,623997044066210344282984095880),(931,114856402490096809503858748),(932,76472860084835697019748486),(934,229256563998821),(940,3137893),(941,1117012568181407864),(946,15385134050509878386741),(949,9408893443614701092999),(950,1148555360644874430),(953,9445872513899271258316),(965,1616862093402497118),(970,564565947324798962360032346260),(971,4686036000206823546911),(984,76171071275208273185276037),(985,53332421566486),(986,810733700538114069),(988,1139528917520195737),(999,1148554809748136137),(1000,711649014467035166),(1001,12617964804669589348377),(1004,990910129817165977),(1005,689133764974657566),(1017,125359158239381),(1019,1013428127148531847),(1021,140204712960173),(1023,574473093641759578005508784260),(1024,981901280825409620),(1025,1031423831812767891),(1026,815235655193903188),(1028,1031445275377049801),(1030,13208413748962578186278),(1032,13208413752811003355174),(1034,9445872495206566863053),(1035,122407650373614628820762655),(1036,1612358492500041798),(1038,574473094970082794893888102536),(1040,1035926878865449012),(1041,70730610069669692843434119),(1043,77078356106875737340190885),(1045,77380661434351023514378446),(1049,38388006895679902000275509),(1055,563016480653590596),(1063,69823657410009289765077124),(1064,1026919679208005684),(1076,139654017433777),(1077,125352446599222),(1090,125357748330601),(1092,1135032458745421929),(1094,1026937271394050132),(1095,1031427681311695017),(1096,5192923331761314540496532849467602),(1097,1053944579265732770),(1098,15680218908594258329636),(1099,121508182917277),(1100,103366241173637),(1101,3579091735399373381661),(1102,9445872506202488479932),(1103,1747442840008957956),(1105,1116972980930379896),(1106,1153060607593439420),(1107,15385147566807795408932),(1109,1531270607113789465),(1164,12618036870511105556559),(1165,126451958226998),(1166,8449622216635707965641),(1167,1720444885033271358),(1168,14093884498192558907423),(1169,1540282755446382614),(1170,1585320400517718047),(1171,4685909895568832315412),(1172,69823140833611887920095368),(1173,1117003217701371920),(1174,1040449725718405270),(1175,9408812373322977894601),(1176,3383639),(1177,14093884498192760234015),(1178,3416445),(1179,3121505),(1180,563017030879158366),(1181,4612235513113774637133),(1182,574473397570256378651057537109),(1183,1720444884832018494),(1184,1153061708313116883),(1185,1153061709319864540),(1186,186922815889428),(1187,9408839395470833500310),(1188,3383679),(1189,3137917),(1190,4686035992508430213151),(1191,23690420325),(1192,9408884439714182586569),(1193,1013428127551529110),(1194,41875225654401999289194374519241883780),(1195,38388006945228844555436049),(1196,4612235518062315241552),(1197,141303955292256),(1198,13208364209916567396422),(1199,977380083239649332),(1200,136903761535060),(1201,119307280253012),(1202,119305065365528),(1203,119307280253024),(1204,119305065463832),(1205,25703686248),(1206,140204712886460),(1207,21103644591356310488466181658901839906),(1208,1153058408301666473),(1209,423386199433068564),(1210,136347495694366),(1211,141303955308668),(1212,972895731307806868),(1213,123155570753566),(1214,10268442654),(1215,1148557008301629628),(1216,140204712886453),(1217,8117382627536097214488),(1218,810695765172363287),(1219,3137889),(1220,210562987049040),(1221,67405584369311056089612424),(1222,228704928907344),(1223,187473242865744),(1224,38387859348752758043295792),(1225,235851754487888),(1226,64987179143083960426365063),(1227,9445881521099733975199),(1228,141295700902008),(1229,2941271),(1230,140751984853046),(1231,3416405),(1232,2892117),(1233,8707894651363880632489),(1234,138553766912067),(1235,3579060210201847570461),(1236,572025879401341022),(1237,1589840494832894014),(1238,74357498236005668642955430),(1239,8523368657784919367830),(1240,1720444885033402462),(1241,3449173),(1242,115465033918161135642271766),(1243,3579091735399239286804),(1244,8302007727800893153481),(1245,1153061709319864508),(1246,6863004042621361627236),(1247,8191327264457543041159),(1248,86871686496284),(1249,4612235504316674703380),(1250,1878069769795043388),(1251,689132662241525788),(1252,135802303979668),(1253,9150490364358582894712),(1254,977380085454536756),(1255,8117540287063462060180),(1256,136905774579798),(1257,900804048113532980),(1258,1724939137671037008),(1259,9150274193224595308596),(1260,1031427680909017257),(1261,2150158270771006118241827568320546),(1262,1013430876867567764),(1263,1153058408301658198),(1264,1153040265285402710),(1265,7859209291242790887558),(1266,117110606307475),(1267,38386973832974677473402909),(1268,1121531561642631337),(1269,7933005284632488460420),(1270,1153060609606779061),(1271,116558500888604),(1272,702609372706209815),(1273,945888953394594153323787960340),(1274,208915598884941),(1275,125906632220841),(1276,9076770979995400183955),(1277,9445872513898734067869),(1278,1720444883556876350),(1279,995412076083191943),(1280,8560262140434176327816),(1281,119307280253014),(1282,990910679573217413),(1283,7707625167042290613441295746039828),(1284,257522057164249056065618214932),(1285,1026904286045216792),(1286,572025879065829456),(1287,3579051200253008257049),(1288,3514709),(1289,1148557009912512744),(1290,98966314942516),(1291,116558500986964),(1292,117658012614742),(1293,127554691555464),(1294,3449209),(1295,544992735221399572),(1296,572025879535558750),(1297,3383655),(1298,1139534415481462938),(1299,17114800344),(1300,1040442026653720711),(1301,9445872513899069612189),(1302,22885113960),(1303,1044934630963486856),(1305,15237582613719651172374),(1306,123615801299355078483943430),(1307,563016480854794300),(1308,208915598712892),(1309,9076816019291618558130),(1310,981897982155882520),(1311,7969952819276588228756),(1312,1157562007659987028),(1313,130307430523045),(1314,8560320698775009566884),(1315,1121531562716471497),(1316,138001327235220),(1317,3449175),(1318,968373436022988947),(1319,1724930340168548422),(1320,9445881522749001547998),(1321,9445872512250003554485),(1322,139646432878617),(1323,76170960756909156876255428),(1324,9298226493818341236872),(1325,208915733127276),(1326,226507784929388),(1327,1121531562716471449),(1328,1153060607123431581),(1329,4612122919274128310294),(1330,563017030140821564),(1331,140754200223957),(1332,15385147564608570400813),(1333,8634089656273023344775),(1334,9408979023553500029150),(1335,9335097462319832735940),(1336,9335160511064610136211),(1337,572024229395677246),(1338,124825649627337670324174870),(1339,4686035998007330529311),(1340,103366241001619),(1341,495453140125614128),(1342,1531270608053510173),(1343,140754200363239),(1344,4685864854621132079124),(1345,38388006945228844958490641),(1346,9445872497405053149372),(1347,117653515968537),(1348,125352715067446),(1349,1540282755446382662),(1350,1049450876786745509),(1351,116553870123033),(1352,1148555905367113890),(1353,193520556818449),(1354,12618144956902162473030),(1355,136904768757976),(1356,574473397570256365456716374036),(1357,14021056788617746677780),(1358,4685909891720541683732),(1359,125357748363373),(1360,15385147574503101579341),(1361,810694665794953237),(1362,486445940870873136),(1363,70730683680981960566825122),(1364,1657439569220272176),(1365,13423247385),(1366,4686035991410395021332),(1367,4612235516961259929620),(1368,208915598770259),(1369,14021056788619290386452),(1370,1855551773201834004),(1371,13134635782615975370820),(1372,1053946228801650850),(1373,13422018576),(1374,193527469564001),(1375,193527469056030),(1376,900805693085523989),(1377,140204712829085),(1378,139104933036264),(1379,792726454291046533),(1380,109960827248721),(1381,139104932921575),(1382,1531271707766267929),(1383,9335097462319832473764),(1384,193522570109015),(1385,1585384727249690710),(1386,711616573504430103),(1387,1143998424501968983),(1388,186926976639058),(1389,576945348160505239363753648281),(1390,4612235510914549719069),(1391,208915598884965),(1392,9076811516241478590614),(1393,1711436586065240109),(1394,139648245415966),(1395,1049408540555288636),(1396,9445881522749001416894),(1397,1720444884832018526),(1398,17613853160286055090968586459025743899),(1399,3137895),(1400,314473646274691918429740843030),(1401,1153058410315129045),(1402,1121523316177813670),(1403,16711950551),(1404,3121509),(1405,74357239914028594649227462),(1406,9076811514592278274246),(1407,1026940575633997924),(1408,103915996954748),(1409,257522661627167870579594543126),(1410,38388006841633956014825497),(1411,2576140873485644109582156943425570),(1412,99515734925349),(1413,42540407589477549259031706479166587036),(1414,139654017376430),(1415,1139548159779479740),(1416,886468435123296013548869959702),(1417,136904701567177),(1418,15053020599039849799746),(1419,1607845547359404080),(1420,13208422760010325221446),(1421,7221171720671603667255883295662148),(1422,9261373529272213880982),(1423,38388006850630159683543069),(1424,9445872497403912167572),(1425,193520556793887),(1426,572025880273813564),(1427,23019331688),(1428,4464580491881843671062),(1429,4464580491881843695638),(1430,76473782476075430529114247),(1431,7969930299079226622021),(1432,1724930340168572950),(1433,4686036011203080994878),(1434,103366240837765),(1435,1035945576267300947),(1436,103366241058837),(1437,4686035992510107934751),(1438,9076843046387410083975),(1439,7969952822025031950489),(1440,38387859353252509715259414),(1441,77380661366797577248817318),(1442,124807187701924),(1443,544758000333999643855835906182),(1444,14093884498193163231319),(1445,124806717800596),(1446,968391031027835033),(1447,77380661420849018577494191),(1448,3166850110876437549465608523531967169692860433),(1449,8302021240249378193558),(1450,9408852906269715513494),(1451,1031423832416747653),(1452,13208364209916567396390),(1453,544992735355641876),(1454,70126220906302428157116551),(1455,9408852906269715611798),(1457,117658348609669),(1458,13577375654783514107952),(1459,9408839397120100843670),(1460,1724930340168548374),(1461,8449581680389965119635),(1462,38388006850642804537008153),(1463,6896266878942124295345860362944516),(1464,1044962122512498852),(1465,1139539361270186146),(1466,8449581680390569533588),(1467,7822306782151550607506),(1468,1148538315999994054),(1469,7932901679850289528979),(1470,15054128489496455102530),(1471,572025878663118910),(1472,139104932790453),(1473,1711437685778194461),(1474,105011816611870),(1475,130307430523052),(1476,77078171589914098054824056),(1477,633902378470284645573112332408),(1478,140204712845471),(1479,1139548159779504309),(1480,65289669037080275546341511),(1481,9445872513899875115196),(1482,633902378470284644474674446456),(1483,9335025395928628043977),(1484,631425893744188017085154500728),(1485,8117540287063797440645),(1487,7261716721353962852079568195223653),(1488,1144034165945630846),(1489,1148557009710989502),(1490,23623114829),(1491,14093884496543291498527),(1492,1144031963700273247),(1493,10536337424),(1494,8191327264457543114887),(1495,1540285504695230486),(1496,1711437685778587708),(1497,25502392427),(1498,990910129817329812),(1499,8117535783463566090397),(1500,7969961827575153287318),(1501,208915598368797),(1502,9408965508355497582782),(1503,9150553421901131186296),(1504,22817710147),(1505,140204713017532),(1506,8523395679932775022793),(1507,208915598286893),(1508,13208337187768912715823),(1509,6896281739058409687821725311483908),(1510,103915996545052),(1511,13134568226422474448964),(1512,210015244607582),(1513,990891432280555627),(1514,74357719601440902503653577),(1517,140204444491977),(1519,1720444884026376251),(1520,138554371571901),(1521,14093884498193632993367),(1522,4219248806174810695723536633364614),(1523,579421832775745762476176982148),(1524,14021056788617746849869),(1525,8560262138234951237713),(1526,981902380337037398),(1527,1121527164602982497),(1528,37783433336941040001228877),(1529,1040453574143418569),(1530,70126220906306276918108296),(1532,9372080983420290474079),(1533,5172623582533857315642940379562130),(1534,609133602681357536391301628050),(1535,572025878663118908),(1536,572025878662840351),(1537,633902378211985201893505482950),(1538,553996086789464086),(1539,119688342092277903713206338),(1540,38386973864499874327928857),(1541,1121517267924459668),(1543,13577366645385034596400),(1544,1153056760309465214),(1545,12617949347),(1546,138000857333908),(1548,1121531562649387177),(1549,99516809453716),(1551,968391031363379333),(1552,208915598770267),(1553,140754200223945),(1554,574473094970082794893887996036),(1555,574471886044236158666949132424),(1556,193522570108959),(1557,8560262142083443769477),(1558,7969952822025031950483),(1559,436900846606368788),(1560,887312492832915590),(1562,65289669010057028514799751),(1564,572024230268117086),(1565,139654017458350),(1566,1031442526463664276),(1567,196268530483268),(1568,37782769240641937435402317),(1569,563017030409396318),(1571,139104932782293),(1572,66527433597022),(1573,1076486768202145926),(1574,1076488417469587590),(1575,140204444549336),(1576,140754200223897),(1577,23623114769),(1578,25300836446),(1579,534855084371945943980223701127),(1580,1720444884831944783),(1581,136904835915944),(1582,140754200355045),(1583,1139547611433017560),(1584,1724947384947744828),(1585,140204444491992),(1586,128101225603166),(1588,633901773896644844117984641221),(1589,12618009843415648559126),(1590,272378244514564324466885181462),(1591,136904768757913),(1592,140204444491929),(1593,15975623494759893843988),(1594,436900846740586518),(1595,209463475421264),(1596,4612235510914549940284),(1597,1148557009711120574),(1598,544992736026804304),(1599,38387453493361538668879903),(1600,130307430326444),(1602,125355600846953),(1603,436900846740611094),(1604,38387896264764402701156432),(1605,139104933036248),(1607,36573843403006862436851734),(1608,15089778950056423038980),(1609,1121531562716487881),(1610,63778253305456582278062212),(1611,1121531562515169481),(1612,1121531562515161289),(1613,12617996332616766644255),(1614,103366240968851),(1615,563016480854941732),(1617,8117540287063193264261),(1618,70126147119328882568274118),(1619,436896998113927190),(1621,116010624778388),(1622,436896998114123807),(1623,1121523316177100897),(1624,1585336894333050960),(1625,1031427680908943508),(1626,8781695141208057897161),(1628,9445881514501254799550),(1631,193520556761119),(1632,8523368657784919343254),(1635,7969898756286629200020),(1638,8707908163812835532964),(1641,9335178538108174377117),(1643,2924853)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722680,get4 s2722680 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722680 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23b40f0853d0a4d 0x23bc28082b105be 0x1340b887e308c2 0x49c439810711a6) (w 0x1ccc08f80d900be 0x2b6a230c3170cd6 0x76c17489710b92 0x140616f82e303c2)) (q (w 0x175c05186e915b5 0x140413182690b96 0x41c026846111d6 0x19ac399805f024e) (w 0xc5c06c88e902e2 0x15cc4cc4461823e 0x1c344a484fd071a 0x8cc37f86fd0b16))) (q (q (w 0x6da27ec2dd09b6 0x188c16789130f2e 0xef427884fd05ce 0x154424f85871202) (w 0x1e043f688dd0a7a 0x134051889303ee 0x5fc0b881070092 0x49c48488f710fa)) (q (w 0xbec17980710dd2 0x69409983fb0636 0x175c127824d0336 0x304c13485cb0ba2) (w 0x6de06c8cb304c6 0x15cc27ec6b30d61 0x244c45d85511202 0x74c0eb850111ee)))) (q (q (q (w 0x6dc0cd82b1052a 0x6ac18b811f08c2 0x78409b833c8a03 0x6ac15782b1062e) (w 0xcf40388534867b 0x47c16f81ab03c2 0x149e1a18c26867b 0x4040e2835106da)) (q (w 0x228c0fb83db0a6a 0xb8c02685f31212 0xcf40e8812702fe 0x3640c981ab0a02) (w 0xabc15282b1055a 0xc5c08f8461036e 0x224c2ad81f68a03 0xd444aa837300be))) (q (q (w 0x156e0cb85d7049e 0xa94157850104ca 0x3640db82ad0562 0x6de230811f062e) (w 0xac415282af0ab5 0x3641348265055a 0x2552280c11f062e 0x714293455b85ee)) (q (w 0xd441b9836d03ee 0x156c1ed85350202 0x64c18b82b1054a 0x5e40e981a50356) (w 0x744093804d02fe 0x74e08f80d90a02 0x98c6188b4d0225 0x49c0b8804d03a6))))) (q (q (q (q (w 0x140408f80d903a2 0x74624f8c488227 0x1f920e9c7ef11be 0x74c64f88d503a2) (w 0xd441b980a30a7a 0x5e40d5819b08c2 0x17c093810702e2 0x47c2eb83fb05e6)) (q (w 0x64c18b8263049e 0x28e0db80d90a02 0x2ea41728c65026d 0x41c0518bc30c46) (w 0x17c0b881270b0e 0x93c09983fb05e6 0x36413185d10bae 0x6dc230811f062e))) (q (q (w 0x14040d281ab0326 0x327c46f40a38226 0xef43b441d391aa 0x74c62486b5093e) (w 0x66c230810703a7 0x14f40d581b70562 0x75c093817102fe 0x140408980a3067a)) (q (w 0x74a293c11f01b2 0x5c4293855b0202 0x14f40eb812702fe 0x28c15882af067a) (w 0x64c0cd81ab0226 0x47c23081b70a02 0x2942051c0d9062e 0x3f406241138c92)))) (q (q (q (w 0x16d2062c0f301ee 0x316208fc21b0442 0x10a417841b78b76 0x75e4c48aea83a7) (w 0x8860218047083d 0x13ec1be857713b5 0x2bf2178c10309fe 0x19218bc5e50662)) (q (w 0x129c3164065861e 0x12c44da433d8bfa 0x1b2c194437d81de 0x216081808488c3) (w 0x2d42253c10315d9 0x40c58345018206 0x14d6081865c8a4f 0x19a21e7c103079d))) (q (q (w 0x40c331455b8206 0x198e08186668cbb 0x59a333c1030d39 0x40c34f41678206) (w 0x19ae081869a8cd3 0x792330c1030cc1 0x40c5e541e58206 0xa1e08182868d37)) (q (w 0x25ba34ec10313b5 0x40c51a469f8206 0x17c42ee88768207 0x21d42a088768d67) (w 0x1d3e2a48bd48d97 0x78a331c6630ccd 0x1b22333c55900e2 0x1b26278858d0a7e)))))) (q (q (q (q (q (w 0x1da62f685db1101 0x70633586950381 0x30ba34ac43318bd 0x1774482477b892a) (w 0x4c39948358bb6 0x25564748017001a 0xd824b7c49d1441 0x11d451e49898ab6)) (q (w 0x1cc24edc9fb090e 0x27ee1308b35049e 0x28c622e83af1479 0x2ba42cd845d1479) (w 0xe3c32685e118f6 0x28d61588bc31302 0x193463d8a3115d1 0xac45e18981071e))) (q (q (w 0x24641dc86e49463 0x267c49886b507ca 0x1cec39c80bf09ee 0x79c2f48b5b0b0e) (w 0x1e9400285a30a86 0xf3451e84570f46 0x11c43c3879f0f36 0xe3c51e89db08de)) (q (w 0x7dc4fb878e88af 0x1e343d3820d0b0e 0x193422b859f05ce 0xac45e1838f0c02) (w 0x1ea44c085e30f3a 0x115e51a8a310bb6 0x28f42608c490f3d 0x115c321849308ba)))) (q (q (q (w 0x1e8c2ed87a90a86 0xe3c3268a351462 0x115e1588bc31302 0x1fec3d0854503a1) (w 0x1e243d3878d059e 0x28f20e8c45705a6 0x294c2378a510982 0xe3c32681d10f3e)) (q (w 0x1fec1588bc31302 0x1e9c3c68457059e 0x11742638a3c8983 0x12224edc5e314a2) (w 0x9a42718a3187e2 0x44c2f7845d112e 0x1e7426087a90bb6 0x26041c7864d13b6))) (q (q (w 0x1e3422b82cf0426 0x44e1588bc30f4e 0x225c1348b0f1461 0x1e62260c2b10bde) (w 0x1fcc59689fb06aa 0x1e7c1588269161e 0xe9c26087a903a2 0x18043268a3d0756)) (q (w 0x2f0c1098981071e 0x1e3416787fb0562 0x115c08986390f4e 0x127c59c897283a3) (w 0x11bc238879f0f36 0x1e4c4c080fb03a2 0x1e241588bc30426 0x1e3422b82cf05a6))))) (q (q (q (q (w 0x31345b341d18f4e 0x9a412789ff021a 0x13045338c2304c2 0xe3c300864d0dbe) (w 0x13061588bc31302 0x2444fd80970d69 0x61c24489ff06da 0x2fec58783f10f3e)) (q (w 0x225c13485d7049e 0x26041c7860104c2 0x1ea42a2821705a2 0x18ec0e8879d0982) (w 0x83410981130c72 0x1e8416982b11786 0x1e3422b82cf0ff6 0xe2454240918f4e))) (q (q (w 0x15cc28a87a0812f 0x772089c5d50ae2 0x2a9a0e8c1e1005a 0xe642d74457832a) (w 0x1ce44a485930c5a 0x14da1ccc7410e56 0x13062f281c70676 0x18e624d84950da1)) (q (w 0x304210bc2170101 0x18ee0068ba10bc6 0xc3c06b844507fd 0xffc015835493b7) (w 0x3bc2034a31861e 0x9e443d4a358962 0x1b44361832894cf 0x2a1607d8b2a8653)))) (q (q (q (w 0x2a9e2b4856f0c45 0x1ad256dc27b1211 0x17dc49f4aed877a 0x2c1e13e887a927f) (w 0x1a72587c5df1931 0x154c0c44b2d8af6 0x2d4618f88188313 0x7c44868b01154d)) (q (w 0x2c0622188b8954f 0x18fa5b0c1830145 0x156c2304b9d8bc2 0x2c1e583890888c3) (w 0x31ea5d0c0f7080d 0x5c43f54bcb8bc2 0x404064812697ab 0xd404d82f497af))) (q (q (w 0x23d44de851097b3 0x15b42b481f503e2 0x74e1eb81d28ad3 0x23d623c83d71409) (w 0x816100820509f5 0x1a724dec5db1425 0x3f45884a138446 0x1a3c3354b11864a)) (q (w 0x172c1304bdd8342 0x56e028815a97ef 0x18425fdc5910d39 0x113c45c4c0d8bee) (w 0x2c044654c118be6 0x2f8c3af8a4b1246 0x236c2c6849d01e6 0x2c062ed85df1222))))))) (q (q (q (q (q (q (w 0x305e2f984491171 0x299e5538a6710c1 0x23fc5808c1711d1 0x299c2f985ed0bba) (w 0x299e60887a710f6 0x22e2553c58d12dd 0x2a9c46d85df1926 0x23a448680f911fe)) (q (w 0x194432d86571222 0x15b6533856d0ad6 0x24fa47fc07106b1 0x3184317490d857a) (w 0x22e2533c58d0bee 0x15b6422856d0ab2 0x1a72580c3cd07c9 0x2baa2bac5770aea))) (q (q (w 0x12c1a04a4f949e 0x1e9c2b68b068097 0x12842cb862c8f4f 0xe5c0db84048b2f) (w 0x2c1e150869c836f 0x30462fd82970c21 0x27d260bc5f715d5 0x2a824fac73b126a)) (q (w 0x60c3d34c1d879a 0x15b456d48e991d2 0x309e430887b15b7 0x163457585b90a41) (w 0x30de0b887a69867 0x30dc3f580fb191d 0x218442280a31196 0x242447484d30f4e)))) (q (q (q (w 0x197261bc87b0ada 0x6fc588465d81fa 0x87c11185209623 0x21ec13d8c36843f) (w 0x49a61bc56d1212 0x2a4c4744c4581ae 0x31340bf877e989b 0x1dfe2f487430e0a)) (q (w 0x2422626c439198d 0x1dfe3d3856d0efe 0x5e435e81451499 0x49c030806902e2) (w 0x1e9c21c837303ea 0xbec1da835498b3 0x15ac2b78bbc98c3 0x1dfc2498c3711b6))) (q (q (w 0x24442528bd48ad7 0x1dfc474856b0adf 0x251c16b4bbd8f4e 0xf9c1e581710246) (w 0x1e9c0fa81f10156 0x1dfc2498c3711b6 0x17a439d8bbd133e 0x22e20f8c56d1212)) (q (w 0x30dc46d81f118b2 0x7c456d886083e3 0x251c2b741f190f6 0x7c446583d7085e) (w 0x30dc46d88e90f4e 0x15aa0f8c77f0926 0x1294488863b05ba 0x41c08087eb0d7a))))) (q (q (q (q (w 0x1dfc24981f1020a 0xdbc1b48c3711b6 0x7c647487a706e6 0x15b448485450ad1) (w 0x309c42281f10a7a 0x7d63258ae883e3 0xda65f485790b6d 0x1f8a1b7c2fd07c9)) (q (w 0x22021b9c16f02fa 0x1eb22b4c87f1302 0x2463c887ab0122 0x21cc3db864b1455) (w 0xe7c2d7456b8c02 0x17fc5d34397872e 0x17fc14286308adb 0x22c423f87ba8adf))) (q (q (w 0x17ec14c861488ff 0x18ee5e9885e8bff 0x213235ec5bd0c1d 0x1734287477f8ad2) (w 0x1fae0c188ee8f4f 0x18f20dac5830369 0x7c416748458bea 0x7de0f881f6859f)) (q (w 0x1cfa413c1f1104d 0x7c4154473f83e2 0x21860f88a568553 0x2dca43dc1f11571) (w 0x7c415548b983e2 0x360f8800c8557 0x5a009c1f10025 0x7c43b5401783e2)))) (q (q (q (w 0x232e0f88be68ed7 0x224a411c1f11045 0x7c4535489383e2 0x7c60f8845691b7) (w 0x1cba125c24b0e5d 0x17ec125445784e2 0x1e7c0bb87888497 0x60c3e048e992fa)) (q (w 0x2c2430b490982f2 0x19841514911914e 0x28ae2a883528547 0x1ae430b82010341) (w 0x306a100c9350ae6 0x24d44884a578336 0x2d6c39d80ab1223 0x29ae3d585730bd2))) (q (q (w 0x2d44538a570f6d 0x17a45ad873b0156 0x29ac27b887f1512 0x220252bca6b04fa) (w 0x2ae63d68a6b84fa 0x1e4212cc2590c2d 0x2d6a56dc27d04f6 0x2b6c584c7931546)) (q (w 0x9ec3c94a5794ae 0x2d625b9c79115b7 0x5c43f74ba78376 0x18e43478201177b) (w 0x267c1f2830105fa 0x141e685e90e76 0x1cea5e9ca5704a6 0x2f562b985e91222)))))) (q (q (q (q (q (w 0x2f4e52b8bd312f9 0x15cc35c82590401 0x9ec43f4201926a 0x8045f4c86517cf) (w 0xc0417e86390d1e 0x17a439d899f07ca 0x2d6c5e98005079a 0x80652b811511d2)) (q (w 0x23b231cc0ab17a9 0x2d6c31c8bd38306 0x24240608b5a8c73 0x229a613c49f142a) (w 0x309a12cc93504b2 0x295c100849f0c72 0xbac5d286e48403 0x18e62f487430e0a))) (q (q (w 0xa5413281130c2d 0x44e3d08cb30356 0x9424a849b0c71 0x2f32245c3cd0916) (w 0x23e43d58cb3016a 0xf342458a1e8c73 0x5dc3d74a578402 0xdce05a83730f82)) (q (w 0x17ec15147af91d2 0x185c2d78bc7043a 0x1cdc1bc8369183a 0x9408980b50dca) (w 0x1cac1f28bc105f6 0x1cec3a0899f126a 0x94c25a83cd0bd2 0x1ebc25784a90156)))) (q (q (q (w 0x12d410080ab0c72 0x15433f411394ae 0x44e0898b5a8547 0x44c3c8827b1611) (w 0xda413e8aa286d3 0x992089cb5b0226 0x1d1a1b4c1970326 0x1cec1f2893505f6)) (q (w 0x2d2c14a85e9145a 0x238c47681ab1966 0x2ac0c183cd0916 0x285406089088c73) (w 0x122e100848a8e8f 0x1d1a3d7c27b0e0d 0x12d410086390916 0x9ec44041138226))) (q (q (w 0x1c1a245c8670403 0x18e600a800b0022 0x1f5a089c11316b5 0x28b63db874782de) (w 0x183404880b504fa 0x295c05d8ada94af 0x2c2613f8ada94af 0x44c24f8a5716b5)) (q (w 0x2d42b58aa294af 0x15ae306809104fa 0x3043cf817d0f0d 0x2c6a2b5c56b0176) (w 0x21b41aa82fb0fe6 0x102433f831f00aa 0x5dc27587d701de 0x21cc2b482b109d2))))) (q (q (q (q (w 0x1834048827d109a 0x1b74498864d09ee 0xf341f386e30e22 0x44c52b856b1612) (w 0x2d40b787cc8ad3 0x10045d48b5b0ad7 0x2d40be87cc94af 0x295c4778b5b0f5a)) (q (w 0x2422b4c5690f5a 0x2a8e3068a5795b6 0x2e8a58dc27d1099 0x6ac60982cf17ee) (w 0x213443a82b10ff6 0x124c52b827f04fa 0x15a425a81130c1a 0x93444945699572))) (q (q (w 0x304c1348263104e 0x5c43ea48278562 0x30413d8a2c94af 0x2ac25a882714ae) (w 0x2d6c24f81130ad2 0x168c29481da9573 0x79c12081a5145e 0xdb452985870c7a)) (q (w 0xe3c0c181210912 0x26044138bc301a2 0x14a632686010562 0x9ec5adc18310e5) (w 0x27025e6ca151783 0xb3c17349c182e2 0x27dc60987fb1126 0x2f3432682b10a52)))) (q (q (q (w 0x124c1f18ab9096a 0x1faa089c5690226 0x44e2b4811315ae 0x14a642680bb0f25) (w 0x5860d5855702c1 0x2dc2036c06d0ee9 0xef43b845698a96 0x2dc627884fe9573)) (q (w 0x1e425e6c1c303bd 0x30763da87870182 0x309e35a83bd0ecd 0x1eaa61bcaed0edd) (w 0x319643f8c5984fa 0x66c633c5730a05 0x32360d585689907 0x21ca647c49f14ad))) (q (q (w 0x5dc3eb4c9384f6 0x327e0bc87b69933 0x2caa650c27d0f59 0x44c6244ca981de) (w 0xea41d5863c996f 0xebc26643a98686 0x14a65dcae90cde 0x2caa045c1c30116)) (q (w 0x3bc64c4cbd8226 0x32dc65e88730f26 0x9f454288e8997b 0x2a1665b8113197a) (w 0x2d6c59580fb12f9 0x44e0898cb7150a 0x1012351c5f90d45 0xf241aa4a858de2)))))))) (q (q (q (q (q (q (q (w 0x13942d18a509657 0xd641aa8551077e 0x220407d8ae489cb 0x32de24e8c4895cb) (w 0x44a65eca930ecd 0x9d46194cb7996e 0x5bc3c44cc393fa 0x331e58d8790998b)) (q (w 0x9f464ccc9910e5 0x32dc2588cc991d2 0x3ec5a04ccb8226 0x333e13e88e91683) (w 0x2c82664ccb71991 0x32a43c94b218562 0x44c6678ccb1992 0x224c0f14ca9996e))) (q (q (w 0x32de0d589f70aae 0x31244be8b4110e5 0x27c44e04b418306 0x32a45a081129383) (w 0x17c0ed41139996 0x2d0644989f18386 0x156a654c57f0341 0x18ba057c0af0172)) (q (w 0x267c1b745958b2a 0x332613f873086df 0x1fa424e817711cd 0x24c44a481250c5a) (w 0x158c2b385e90e72 0x332e08988790226 0x2ecc4858ad9104d 0x17a439d899f126a)))) (q (q (q (w 0x243c42f8843079a 0x21e2665c1131996 0x17a439d86cd0492 0x332c2b283cd0ace) (w 0x11242f841138226 0x2c3429946cd8ab2 0x2d43d44ccb8a6e 0x11244b84ccf8f92)) (q (w 0x33562aa85f099a3 0x1eb23d8c7b10a2d 0x2b4266cc7cd016a 0x1d8c3184ad18e0a) (w 0x153c53f4cdb8de2 0x18b4657885c99bb 0x69c5674caf95d6 0xf3424e8c7499bf))) (q (q (w 0x338e0b787ec99c3 0x3cc672c1710f51 0x7dc54882d499cf 0x2a4607d8c6a85ab) (w 0x5bc635ccad0fd9 0x21f41e6817d11d6 0x205c3484ce98226 0x13ec27c81a105fa)) (q (w 0x2b7c30b85b9040a 0x284438887550ae6 0x25cc33f80590dc6 0x333c3d4878107ce) (w 0x25d40c1818501f6 0x21f400283cd09a6 0x22ea348c11319d2 0xc7c63048178226))))) (q (q (q (q (w 0x1bfc20484f909be 0x16e449880550e22 0x2ad433f86e3133e 0x1ea422a83e7155e) (w 0x205c2b98171199e 0x23ac1e6840107c6 0x31ac0898ce70226 0xf34674869111d6)) (q (w 0x240222ac11310fa 0x2cc431844f98d62 0x17d448a82c70962 0x1a4607d8b8f1302) (w 0xc7c3f982d109c9 0x22ec20488271746 0x12c402a8931122a 0xf9c4b9867f0dba))) (q (q (w 0x294c34884e909c2 0x60c66780fb0f52 0x23ac32c817d12ea 0x139615884f7079a) (w 0x265a348c16f0f91 0x26643f6860114a6 0x124c24e849f122a 0x139415884f7190e)) (q (w 0x33943f644e59226 0x139440bc0fb01e6 0x1156089887d08aa 0x329c413c1710fd9) (w 0xf340c188eb132f 0x14541278b769663 0xa541348b4504c2 0xf8c55786130ae2)))) (q (q (q (w 0x15465b88ba96ef 0x5f4630cccf0cfe 0x1ea447b8825079a 0x5bc6304ce78226) (w 0x23ac643849f0fda 0xf3459887a919ce 0x44c22a88f7104a 0x1156089887d102e)) (q (w 0x7da40bc58d1631 0x15440a34b19959e 0x154419a881c828f 0x223c5a28b189663) (w 0x77c0f182270556 0x6ac03885570557 0x31860758c749633 0xbcc0fb89cb1799))) (q (q (w 0x144c567824f006a 0x223c1348b4504c2 0x223e2ab81ab104a 0x1f72567c0d11835) (w 0x22fc59d817382e6 0x115443688bd18e2 0x2ade55b8ade979b 0x2cec673c16d0fb9)) (q (w 0x16742964ce990da 0x127c3ee452d8a9e 0x14b449182a905aa 0xc0445a84ef018a) (w 0x1c3c1f286b109f6 0x2b7c55787511366 0x1ae4375814b079a 0x248c24f8ce685ab)))))) (q (q (q (q (q (w 0xf9c1f28301018a 0x16e427d87131422 0x2a7c35c86eb05aa 0x66c0d288bf1162) (w 0x3441b48ce9159e 0x115400283cd0296 0x3164368bcd09ee 0x34659d81710fb9)) (q (w 0x82c1de806d03c5 0x14b42c581f712b2 0x13c445a854f01f2 0xa5430b874b0e5e) (w 0xd84588855a80db 0x153c36f42d59232 0xb54296c8b50603 0xbf403685f905ab))) (q (q (w 0xf9c1f280bf0162 0x1d444988a231366 0x91c12686170e96 0x9a45a58265052a) (w 0x13dc54f83cd06d2 0x48e0918a2680db 0x1d4438786b10a59 0xbf416a424795be)) (q (w 0xf9c1f280bf0162 0x17e427d87131422 0x1bac38c82470b72 0x48c036819b0d72) (w 0x22fc3dd88b1153e 0x141e680c501a2 0x21b45e684f708aa 0xe2c2c4406d917a)))) (q (q (q (w 0x2d2c2898511042a 0x2c60d585551966 0x2cec4be40bf9166 0x34618c8510818b) (w 0x2d1402f808b10f5 0x1f74075831f0332 0x338454e8a990db2 0x22e2fb8b3b12fa)) (q (w 0x22c45f85550dbd 0x31c06a88b30aaa 0x1b443680bf0156 0x6ac459408b88aa) (w 0x1b645e806d0116 0x73a045c31d06b9 0x994113881d00a2 0x1c42ac866703be))) (q (q (w 0x1ba42ee85cb089e 0xd8c1d1808a817f 0xbec1ae408b984a 0x48e17281e081d7) (w 0x3094045834300a2 0x17cc39f80bf0352 0x1c422785c70bba 0xf8c03685590dd2)) (q (w 0x317a036c4550802 0x13442764215889a 0x18841b18367070a 0x4940b942478ee6) (w 0x24c44a488bf10da 0xf3463883e70dba 0xb5661f84fe82e7 0x22c40b88cad0fb9))))) (q (q (q (q (w 0x21b410a83cd089b 0x1b4141845500da 0xf34226886c842b 0x1f9a0b9c1730507) (w 0x2ac0b9444d82e2 0xaaa0b9c455042a 0xd7210ac1ab1436 0x288c17d87251552)) (q (w 0x13c440c858d1412 0x137a155c8e511de 0x267c1ae86ff076a 0x13c450483e705f6) (w 0xf341558677120a 0x199447142ab8caa 0x8d405582ab11f6 0x14402781e10f2a))) (q (q (w 0x3094045831f0686 0x2fc32a819b0352 0x172c2ed82150be6 0x1ba4038844f0df2) (w 0xf8c03681730ab2 0x13e22a83cd0802 0x1cbc5ac8271127d 0x1f72036ca231292)) (q (w 0x21b40bb88bd1676 0x153c32d8a7e8117 0x138c16c876c817f 0x318c13482650ba2) (w 0xa5430583e682e7 0x1c0e78ac68557 0x1db444980e505a2 0x1744126824f09c6)))) (q (q (q (w 0xaac609826102fa 0x22f454f81730156 0xf341f188bf18c6 0x13c22a808b017e) (w 0x5ce0798ce08117 0xaae43687991162 0x114c268ca27117d 0x22c15583e30802)) (q (w 0x18ba045c04f08aa 0x2524397852104e2 0x1634358870b1446 0x2fc45a42ab89e2) (w 0x2fe1e685f70556 0x2bc1b082fd05a9 0xb560be87ba8557 0xc8461082ab07cd))) (q (q (w 0x28443a987d31622 0x1c4c38889311446 0x22d427886b10e16 0x2fc45f82910a9e) (w 0x21b43cc88bd153e 0x13c22a8005079a 0x22e459808b0336 0x22c40798ce109a1)) (q (w 0x114c22a886d0f32 0x13c1f184010116 0x2fe0bb87e68117 0x2922155c5dd1831) (w 0x2d43dd8cd30576 0x2a043ee44e38156 0x138e27180f302ee 0x22fc12284e91301))))))) (q (q (q (q (q (q (w 0x16c2271c86d09c6 0xbc42bb84e983f6 0xcf40de82bf0d3e 0x1cac3b1852113fa) (w 0xc84386836f0e3a 0x31b437586ef0de2 0x12742c684f11246 0x91415588bf116a)) (q (w 0x3cc27184531162 0x10041f1886d0f32 0x13c22a8005079a 0xc62045c8b30116) (w 0xd62898511006a 0x171c178c65b0bd9 0x6ac2aa80b1006a 0xd413240b187c6))) (q (q (w 0x2c218cc5c70b96 0x17c42f684530caa 0x22c2aa81ab0632 0x13c22a840107c6) (w 0x2c632d8cd08117 0x247a271c4550116 0x1d2c4a4872f04e6 0x1e8c07c84ef15be)) (q (w 0x162c2fb849d079a 0x33844b7858d12de 0x1e4c22a808b0ab2 0x13c3cf87ab0f42) (w 0x18c0a3427389c6 0x9cc36f87ac828f 0x13c22a808b0ab2 0xd8c18e892884e7)))) (q (q (q (w 0x3a411488691876 0x18c0e38a29066a 0x195c52985ec8453 0x9cc296c5590562) (w 0x1d52139c4550116 0x17dc43a8adf15a2 0x7da2d8c87f10e6 0x98c134824d034a)) (q (w 0x2aba154c2a90cef 0x2cec1b9c3730ae6 0xf3447688e30bee 0x138c2d880f319c2) (w 0x1b7c47745b184e6 0x1944440469f8ab2 0x22c2d885590ed2 0xc84338471388aa))) (q (q (w 0x2412392c49b076e 0x2ea463a472f8ca2 0x1b7c1e684010ad6 0xca22b5c0f30ab2) (w 0x19fc26f803d0772 0x1db61f3899f0dfe 0x282428e801d1951 0xd5c36882fb0d1e)) (q (w 0x137c02a83b51882 0x23ec3b684f10cfe 0x25cc24a849b0ab2 0xc7c4cf86ff01e6) (w 0xf9c36e89310fa6 0x16c4271869f0ad6 0x9cc00284550116 0x156436f83cd0e26))))) (q (q (q (q (w 0x245a139c4550116 0x15642d882730dbe 0x22c29684550116 0xc245f0427388aa) (w 0x144c28ec51109c7 0x156436685c717ee 0xd3c39f452d8356 0x6ac0b08b4b0ad7)) (q (w 0x14820b0c5590be2 0x2cb22d8c591037a 0x172c0b0468f8af2 0x2dda0b0c1ab04ca) (w 0x1cc42fb87550196 0x18c03587ad1422 0x1eac65b86df07ce 0x2ac0d585590f1a))) (q (q (w 0xa8c65b469f82c2 0x21cc40980f30d9b 0x372389c0ab079a 0xf9c440899f093a) (w 0x2ac2ac83cd0dbe 0x37629681610e26 0x5cc36f882d0d99 0x1a7c38980dd01e6)) (q (w 0xf3429681610156 0x11540458559009e 0x195466840dd84e6 0x6ac15889fa82c3) (w 0x14b6158826082e7 0x6ac399869f849e 0x1c4e34f87068d9b 0x31d424e869f0ded)))) (q (q (q (w 0x5cc366871301e6 0x26f4031806b02c2 0x9cc0d580dd042a 0x11541e6808b0ab2) (w 0x1b7c433404f809e 0x37602788528117 0x1ba20b0cb3b14ad 0x218c0b088670bb6)) (q (w 0x13c432884d0226 0x2c4431416181ba 0x5ce02780dd0226 0x5cc42c8ce10115) (w 0x15640b0879101e6 0x2134089886301ba 0x195c66e408b809e 0x9ce32b85f282c3))) (q (q (w 0x218c06e8559089e 0x13c3c8808b0226 0xd84057897288ab 0x206419e8321064a) (w 0x337442e882106de 0x1bc438e87630cae 0x127449186eb0dde 0x3742ac89bd10ce)) (q (w 0x22c00283cd10b6 0x5cc42c811310c6 0x13c426845501e6 0x25cc0578b1481bb) (w 0x30cc19e81bf09aa 0x1bf43b1885d1042 0x24c43788cdd0e3a 0x127449186570dde)))))) (q (q (q (q (q (w 0x3742aa89bd10ce 0x5cc42c845501e6 0x44c43180050116 0x17b2027c04f109a) (w 0x22e2aa81ab0632 0x122206ecb630881 0x2d1401a417388ba 0x113c4b8436f9966)) (q (w 0x11560d58bf68883 0xd641ae83a30685 0x1b362e385128d3f 0x73a282c50516b1) (w 0x60c4754227844e 0x23ba389c1130ddf 0x196c4398651018a 0x2cec4bd40c58e26))) (q (q (w 0x16d611a85b48e27 0x1ea438ec27910f9 0x1db6089804f0e7f 0x1db23cac0bb1501) (w 0x1e7a3b6c65b018a 0x314027876d067e 0x1db614f8b04818b 0x244a3cac0ef0f29)) (q (w 0x31608980c512b6 0x265a434c49f104d 0x44c3d480c5079a 0x24a60898ce49233) (w 0x24a43f680fb10f9 0x13c38e81131232 0x16a455749198226 0x24a61e685f717c6)))) (q (q (q (w 0x25ee3c988330f59 0x13524cbc65115ad 0x267c4a486ff1252 0x24a61e683e70dba) (w 0x24a406081791381 0x321c57289c1990e 0x2464328804f132e 0x314027897b018a)) (q (w 0x1f2a4bdc9190ca2 0x1eac24e81791136 0x44c1e6897b1332 0x24a24bdc0c5009e) (w 0x2ec52a8929893a 0x19444bd865f132f 0x31648c80c5009e 0x305a48cc2c7163d))) (q (q (w 0x2464484497b8eb2 0x263e4c783e69233 0x31aa377c6ef0f51 0x1ea4377887d02e2) (w 0x282608986ef879a 0x13c50481130e39 0x29262aa85ec9413 0x22c454ec1830f31)) (q (w 0x314089896912e2 0x20d42f64aa99412 0x29f414f860a958f 0x110466e88b48c17) (w 0x2b3c66e87a2959f 0x2b5e0bc87ba959f 0x182e2208a9f0c16 0x1eb2572c4f7079a))))) (q (q (q (q (w 0x1e642ac8aa7051a 0x13c5548acf15ca 0x1eda146ca09018a 0x9e443b4aa984f2) (w 0x2b9613c886c959f 0x3145728cd1067d 0x2c46027828d1412 0x265a58fcae5009d)) (q (w 0x5d43eb49978c56 0x9e46298cbf0ee2 0x2c441f3899f0dfe 0x13c1e6828d0176) (w 0x2c4622088b2851b 0x1e82596c8330f25 0x11043d64b119622 0x15542f94b77917e))) (q (q (w 0x30664b48b11179b 0xa3450480c50226 0x2cb424e89c09877 0x2dda4e0cc3b009e) (w 0x2c442aa85ed0bb6 0xa3450480c51382 0x2c4613c88749383 0xf343b687951459)) (q (w 0x1db602789c104f2 0x1e564398cd110d9 0x2c442aa82790ed1 0x2824062804f0eda) (w 0x22f2146c9c1051a 0x282406287ab0882 0xa3432f40c5851a 0x1f22062c04f018a)))) (q (q (q (w 0x155c08b428d82f2 0x19e63468678822f 0x160418487a70c41 0x31432b8a088d1b) (w 0x13dc2e28246818b 0x30642f788b108fe 0x1e4a123c9690882 0x22d223fc86d0882)) (q (w 0x11fa3b6c7a30882 0x5e43e247a7818a 0x267c53e8ad69383 0x3ec24f84070dd6) (w 0xf3422081710fba 0x3ec5b4838c945b 0x16346628b11893a 0x288c4a48cc2965b))) (q (q (w 0x307453e89730dba 0x94c1e68b2d0f0e 0x15644de87ad093a 0x13c3b68a2d0f32) (w 0x1db63d380c519ba 0x3043ee80fb1501 0x1e6445f824702e2 0x10044b48971048a)) (q (w 0x3143d3876d0bce 0x60c4724247809e 0x12741e6889a8edb 0x25cc07787468f4f) (w 0x127405d87a70f6e 0x914440474784f2 0x1d1c3b4855908a6 0x45420083e304f2))))))))) (q (q (q (q (q (q (q (q (w 0x9e4123476989a6 0x3143ca47a7809e 0x91c02787690f4e 0x20da123c4b5018a) (w 0x1fec1674795889e 0x17aa3fdc6410f4f 0x25b4244836d08ba 0x2ba24dec6010a72)) (q (w 0x2a06300863f075e 0x17b431185531485 0x9a413189c90ba2 0x1e443cc82b11642) (w 0x113c2a985f296d3 0x30661588a5296ef 0x154c2294c1d8cae 0x153444b89bc9877))) (q (q (w 0x142244bc4530426 0x142632b85ed1876 0x17bc28488970b0d 0x2f42284c5391376) (w 0x127449186f10ec6 0x26f666e84b4912f 0x91c645844f116d 0x1e943b488429877)) (q (w 0x1da612386571876 0x18ec15885090bd9 0x225c487876910be 0x183420083e31876) (w 0x142626982470cae 0x21e231dc1790f8d 0x22dc22787a501e6 0x142628482471916)))) (q (q (q (w 0x168a3b4ca490969 0x112445b45a3845a 0x91c28488e71916 0x148413a86348a13) (w 0x1bac38c875d080e 0xac456c89c88c6b 0x18d44cf876510be 0x158c2b383cd093a)) (q (w 0x23f42ed890f0aca 0x2bc22b2c8790bba 0x5dc3f484b1058e 0x239c0c187a501e6) (w 0x176c48788790aca 0x91c2b385630a12 0x91c29e8ac4848f 0x1596224886c8a13))) (q (q (w 0x113c45a456790e6 0x177429e87a30be6 0x1e543c746358cae 0x91c29f86348ecb) (w 0x2ddc45a46358a12 0x195c2ee87a311e2 0x29f40558b688f2b 0x136437f899f185e)) (q (w 0x1eb424e8b2d0f0e 0x195c2ed83cd0f26 0x17cc22788b28f8f 0x28b44e647e98a7a) (w 0x14f42f985e708fe 0x113c3f4808b048e 0x1e542f987650f8e 0x1424123853d07c6))))) (q (q (q (q (w 0x17ca23fc6350cae 0x14f42f3847f12d2 0x217223fc657048e 0x177443b8279183a) (w 0x18d627b847f0a12 0x1d1e2ed874714a9 0x18d6123853f0c69 0x17cc13c87470acd)) (q (w 0x142423f853d0cae 0x306442d4747848e 0x5bc3da47658cae 0x127458887d512e6) (w 0x2084429844910b2 0x17742ed83cd10ce 0x3cc29e86570be6 0x1ed615889d88f2b))) (q (q (w 0x91c25a87650f2a 0x1ed443a42478b96 0x1d1c1238831109a 0x14242e5847f0c6a) (w 0x44c5048846848f 0xcf4194447f848e 0x13541dc81b70b56 0x143c0da8512836f)) (q (w 0x252437f81b6836b 0x1b744cf803f1262 0x30453e89e712e6 0x26320dbc49d079a) (w 0xcf624f899f077a 0x142618881b30a25 0x1bba287c04d0a6d 0x1bbe56d8635848e)))) (q (q (q (w 0xf340bc889b0f6d 0x21b23a3c27b093a 0x1d1c5e0476584f6 0x1e5631a86ef0e8f) (w 0x1ed650d889303c1 0x6d23e3c27b10ed 0x4c00b800d05e6 0x1e9c5748a8108ba)) (q (w 0x25b44dd838f0fea 0x3214279884b0bc2 0x16745e541b58a7a 0x1fd43d388b90fd3) (w 0x6d60da8c851096 0x1f0c44bc49f1135 0x226e1e685450fca 0x226c4c6c54511c5))) (q (q (w 0x226e0b881790306 0x25b4574845d1975 0x8044e6c5e10f4e 0x27660b8840109a6) (w 0x27360b881831399 0x100444d89d90fd6 0x201c0388a1a8fd7 0x17842ce85329137)) (q (w 0x6e403884f3117e 0x7c40e881dd03c2 0xacc15388b91126 0x14f40da889b0fd6) (w 0x225c47241b584a6 0x5c43e281830fce 0x1bbc3ca81b502f2 0x6d631a847f079a)))))) (q (q (q (q (q (w 0xf340e8ccad1099 0x1e4450a81710faa 0x224c0f881dc8a67 0x13cc4fb81ab19be) (w 0x1f9465688748ddf 0x26343cac3cd0a8a 0x1bbc505818302e2 0x1e32299c53d0a66)) (q (w 0x14cc31a47eb9136 0x14f425a87eb036a 0x1e54472453388fe 0x21040c181711632) (w 0x1e8c40d88b510ba 0x6d431a847f0a66 0x14ce3e3885c836b 0x15a618881ad0ad1))) (q (q (w 0x282c3778b730c69 0x14f425a87eb0c6a 0x6dc64f479588fe 0x210632c827b10e6) (w 0x21640b881d10fa9 0x122c32c83cd1082 0x151436b41d18c9a 0x22641318229018e)) (q (w 0x1ed2114c8850a7a 0x8a412687b583e2 0x1bbc4428071145e 0x141f1879503a2) (w 0x1fac0da864d0c6a 0x74623f853d096a 0x1c44788cb70a65 0x1fac3d188b50a8a)))) (q (q (q (w 0x6dc3c842298a7a 0x143d6879f0f0e 0x214c0db87ba8f2b 0x1e5403888b1117e) (w 0xad415881f103c2 0x74415982e1054e 0x14f400284b50452 0x193432c863508fe)) (q (w 0x1d1c42f41b5836a 0x23cc4e686ef121e 0x207c20088430a8a 0x44c29e88fd0f4a) (w 0x6de0da8247120e 0x267c42f8a7d0c75 0x210c479875d0dde 0x243c2a2849d17a2))) (q (q (w 0x6dc32c864d11ce 0x23f43d2881f079a 0x91c48381130a7a 0x1c43da41b7836a) (w 0xacc153884303a3 0x23f43d288b7036e 0x6d448381130a7a 0x252461941b5848e)) (q (w 0x150c08941b79446 0x6d60da86350453 0x1fd215ac27b1235 0x1f4280447f9136) (w 0x91c38e450182aa 0xcb40744635836a 0x183407984e48c77 0x223c47b8247036a))))) (q (q (q (q (w 0x218c423824710fa 0x139612388bb0c6a 0x22e415982cf0fd1 0xac438e88628c6b) (w 0x91e12381b509ca 0x2c6a272c5870c4d 0x4c36c471d84fe 0x32623a3c017001a)) (q (w 0x21323cac0f301de 0x1bbc43547b584fe 0x1c74418853d1236 0x9f43fe827d0226) (w 0x23c20dac1b5048e 0x6ac1b742478a86 0x1c7613e887486df 0x2cc23f4c30914dd))) (q (q (w 0x18402947fd80c6 0x210e58b86b09083 0x217e31083850ee5 0x20a447c58f17f5) (w 0xe4c10b40318062 0x85e21883168107 0x1a5218bc4c316cd 0x17943a743938bbe)) (q (w 0x1d3e21488f48d2b 0xf3a44bc42f17ad 0x150c5b243cf85de 0x7e617581f89137) (w 0xaa2230c2ed08c1 0x15440e842a986d2 0xda62528a9283a3 0x1b9233bcc130ced)))) (q (q (q (w 0xbb419446e585d6 0xca62b0868e85db 0x1bba2b0c5610ae9 0x158c44745758a96) (w 0x1bbe1e9877a8d1f 0x2dba3bdc53f1085 0xaec53c43cf879e 0x14341098c809087)) (q (w 0x174431385d707fa 0x37c134848504c6 0x31a42f942bb8576 0x10fc2e483f70716) (w 0x2bcc2e284790c42 0x3bc65344858caa 0x223e2a28bd48a1b 0x1882479c53f009d))) (q (q (w 0x163423048f58712 0xefc00644618b26 0x2e4c4dd49cd8786 0xcd40e48af49377) (w 0x276656087988393 0x21344f3c0c10f6d 0x28b629f8904942b 0x101252ac33505e9)) (q (w 0x15043d144058a36 0x1514123451b8f42 0x15062a1885c848f 0x25b2537c5431169) (w 0xcc1ff4ac18c6a 0xe7e1cf8a1287ff 0x284e27985491489 0x2bc623884810eb5))))))) (q (q (q (q (q (q (w 0x2bd625a816110f9 0x2c4627981ad0a5d 0x1ed63c987b515e9 0x9e43da4af584fa) (w 0x2c5c0b08862962f 0x15345234af595ea 0x2bd657a84b4948f 0x1ea258bc3770d39)) (q (w 0x1ed457a879104f6 0x1ed40b0878e8f6b 0xf417647b595ea 0x2bd60bb87d4807b) (w 0x133256ac0f315a9 0x2e82266c36306ce 0x2b6c3d443d587aa 0xe041d380129633))) (q (q (w 0x2c6e13d886e8703 0x2cb623883d907ed 0x982598c27d0121 0x7ac16b4b65834a) (w 0x111c6454b6783ce 0x3ec079878896d3 0x2dce66b86b096df 0x22045bbc2790f59)) (q (w 0x2e8622189709727 0x21625e0c5cf07ed 0xb4465c4bcb9926 0x64c0cb852c97ab) (w 0x2e5e2228b968a5b 0x2f5222ac2b108a9 0x18ac5514bd58b3e 0x9f4426827f1547)))) (q (q (q (w 0x2a8e55184791302 0x27b40d585d104c1 0xefc2764bd78562 0x38a60cc43d17f7) (w 0x161c44e4c1d8132 0x1dcc2e882b116ca 0x111c2f9489d88f2 0x30ee1ba82f69867)) (q (w 0x30fe186844507ed 0x1fe25e0cbc10c49 0x6ec0db4c139826 0x317e2228b749883) (w 0x31a62c7832112b9 0x1114038855706b9 0x5fc3b74c6d861a 0xef426980a318e3))) (q (q (w 0x295a64fc27b096a 0x327c26e4a578146 0x214a64fc7430e0a 0x327c2f44ca98146) (w 0xef40bf8770993f 0x1d0c38284dd193e 0x3dc32e4c9f8bd2 0x134c13d8a5681ef)) (q (w 0x197664f849f096a 0x327c24f81710fad 0x174c3f4465d8cba 0x2dc056855a8fd3) (w 0x183413d8b30815b 0x49205bc62b0cba 0x5d465e412592d6 0x17a424e87430e0a))))) (q (q (q (q (w 0x1eb459381250f12 0x2de13e80b70cba 0x197605b865d0f25 0x147a10ac5570429) (w 0x19722dfc5bf0806 0x197605b884d04fe 0x2e14574845514a5 0x124c440864d0562)) (q (w 0x2ba62ab8a4494af 0x312424e849f14ad 0x2de25a80b70cba 0x7600e801f0a05) (w 0x2142281c543016d 0x1ed43d1465d84f6 0x2c9e13d8ca894af 0x4ec1868a5506b1))) (q (q (w 0x2956588844500e2 0x14f4269865d164e 0x21b232ec0b7096a 0x14cc32e886b14aa) (w 0x2dc29e84b50fd6 0x1502281c50314ae 0x4543da80b704fe 0x9f443b45038a06)) (q (w 0x284c0c98a548a67 0x295605187a28cbb 0x6ac1588b4515d1 0x1e342ba8a0a94af) (w 0x29562a18a550146 0x295e1238a5714dd 0x12d405b827d14a9 0x201c2ba4a5589a6)))) (q (q (q (w 0x15d652b81ab1426 0x12d42ba8a5510d5 0x1e8a05bc503016e 0x1fa45cb45038a86) (w 0xd641d183430026 0x11140388c6d165a 0x9f42814343861a 0x20841be8af48aeb)) (q (w 0x28c5e5437d90ce 0x12d405b879f016e 0x20861dd85ae8fd3 0x2f0252ac1830fd1) (w 0x227644e82b1060e 0x1e6421e8adb0f22 0x1fa423c8a550cb2 0x9f44394a57896a))) (q (q (w 0x2ba605b8a5715b7 0x2b6a296c52d0ff1 0x9f44364af5816e 0x196423c889c9623) (w 0x9fc1be489d887a 0x17a439c89311292 0x2c445748aa3113a 0x91c52b8115096a)) (q (w 0x295e070873086fb 0x1492551c0b71925 0x9d65118a7504ea 0x2a8c13d81830f25) (w 0x12c466d81248a4b 0x29d632c8bd6824b 0x1fa423c8a550f22 0x14961be84b50a4a)))))) (q (q (q (q (q (w 0x11e413e8a751099 0xdf4292827f15ea 0x2b6c3f4437d896a 0x60c3da4525816e) (w 0xff21bec52506fa 0x84c2e78587012e 0xac41338b8f0c52 0x149406c84790cb2)) (q (w 0xb1c09243fd86fa 0x2e3c47487930bea 0x2dc30683fd1306 0x2c441be852508f2) (w 0x12d41be8525113a 0x3212092c885016f 0xdf409280b7113a 0x17c39940b78a4a))) (q (q (w 0xdf423c8a74824b 0x2de05b8525096a 0xdf625e84310839 0xff619885510a6d) (w 0x1072292c0691889 0x26a23dac3d70852 0x6f428247e98ae6 0x192c4154505858a)) (q (w 0xa240ac81409307 0x28631281690142 0x5661b3836d078d 0x180c0ac891d10bd) (w 0x23340acc3d908de 0x29560c4885e82d3 0x49a0f9c1f30281 0xd24312828902ae)))) (q (q (q (w 0x180c51280a1083e 0x28623784ed02ee 0x331a0abc4d31432 0x55c4f683499612) (w 0x55e23781b50c06 0x55c512c185078d 0x11bc276836706da 0xd9c1b68a2482af)) (q (w 0x218a512c46f09da 0x1ea443e89ed04f2 0x13b43018a2514aa 0x237253ac15708de) (w 0x13b43018a550142 0x11bc53a8157036a 0xdb453a8181078e 0x28623784ed06ce))) (q (q (w 0x217c1e2818902d1 0x21520abc60308de 0x27b40c1879b04fe 0x2841e2815902ae) (w 0x180c23784ed144a 0x55e00a81f28143 0x215a0acc2b30c51 0x1b6a0b4c855036a)) (q (w 0x10720c0c0b7036a 0x12ec5fd41898656 0x12ec218818883e7 0xd9e0da880a8313) (w 0xf165f681b51001 0x179420e85d30a75 0x11be2f18a6c878f 0xdf2400c4b70141))))) (q (q (q (q (w 0x12fc086437d8bc6 0x1c1c13e873090bf 0x108a52ac183144b 0x1d6c2ef841d10be) (w 0x232c0c1836b14aa 0x217e32c84311002 0xc74536c5570969 0x29d6110835506b6)) (q (w 0x4c0f984bb08f2 0x2004465885f11b6 0x43242fc6590862 0x441ba895302ee) (w 0x4c25d8a749547 0x217c1eb82f711b6 0x20040c18aa31196 0x12d242fc6590862))) (q (q (w 0xb7c0dc8a7583b6 0x25c18482b30562 0xf0c021804d06aa 0x2a8e19984310cb2) (w 0x1884574c5c51639 0x18e03184b495eb 0x2bd41c58b1d86aa 0xf0c218865908fa)) (q (w 0x1cd2551caa30666 0x1c1c0c9826704f2 0x39455183650e62 0x217c23e833902fa) (w 0x34133c1830cb2 0x1c086485f802e 0x133a593c2671547 0x118e20f842308c6)))) (q (q (q (w 0x2cc625085930c65 0x7d21d8c3b1011d 0x4f20fac5e3097a 0x14ba09ec605054e) (w 0x27725c2c1b31696 0x175c20e49dd81be 0xbdc20e4b978b96 0x6d44374bcb85ea)) (q (w 0x151c2894bfb90e2 0x32162fc8328988b 0x321264fcbbb0c26 0xbc52c4c858bf6) (w 0x4960338124805f 0x29660da80b71185 0x5a2654c87b0ced 0x19aa65cc857016e))) (q (q (w 0x155436a4cbb8d86 0x2c00a86d4997b 0x12f42374cc38022 0x33462a884b488df) (w 0x1fe40c9819707d1 0x11fe29e847e99a7 0x228a66bc39d0d39 0x15643f54cdb84f6)) (q (w 0x338666186d90fd7 0x336c008800b002a 0x336e00880150016 0x2c00a87eb0da9) (w 0x336c38347eb8022 0x336e008800b002a 0x2ac1f38295146d 0x64c0cb82651826)))))))) (q (q (q (q (q (q (q (w 0x17a439d899f0ff2 0xfa4405847f1052 0x65c0c98cdb0ff2 0x338441241978f1a) (w 0x5466d852d032e 0x26c20cbc0110016 0x64c29543e992d6 0x7a428885890332)) (q (w 0x8ea0f4c1990326 0x15cc52d423b8d4a 0x14ae13e88a288ff 0x1c1a296c2bf17bd) (w 0xc9c28f46a584fa 0x9f431c43278a42 0x2c31cc8a3032e 0x7a23fcc011002a))) (q (q (w 0x16e444a41e98aa6 0x6d40a486fa912b 0x1b5a0a4ca451016 0x5441481e90ae6) (w 0x1fe440380110016 0x203c221836692d7 0x195c2ac8c230be6 0x2c00a814886cf)) (q (w 0x154c0cc81930022 0x291613c87068293 0x203c4058cc3009e 0x2c00a84370886) (w 0x20b240fc81f0022 0x90c328801912ae 0x25c4414896b046a 0x330c2ac836703ba)))) (q (q (q (w 0x64c008800b002a 0x1fe43f5881f032a 0x195c0a44019900e 0xd2c627414983d2) (w 0x3e429b8a1b161a 0x14fc40d87f50bba 0x6429e81490dae 0x2c00a88070ff2)) (q (w 0x7b40cc81950022 0x5405886d48033 0x6440980110016 0x54008800b0db2) (w 0x4400a800b0c72 0x52651b8a1e8033 0x1cd20cac47b13b9 0x6ac36a41998f5e))) (q (q (w 0x63c1aa41e98a2a 0x2c8c5be418f883a 0xd2e2ac86d883db 0x1f6c21a84a512a9) (w 0xbd41b884271796 0x100417b836506d6 0xb1c0b887d086cf 0x14ac38344278e0e)) (q (w 0x10d621387310bbe 0x14dc298822d0b49 0x1f6e2a185e88c73 0x10d42f8834b0da9) (w 0x10d621b86d88697 0x1cc4383852b0696 0x1b0c193434b884e 0x14ae21b89e8884f))))) (q (q (q (q (w 0x1fae48f8c8b0de9 0x17c456f8cbd15fd 0x24d464586f50bee 0x177c1a587eb0eba) (w 0x641b8836506d6 0x10d45e547eb886a 0x642ef87eb0926 0x17945738638886b)) (q (w 0x1d2c4a4893f0e46 0xdac17a82f90c26 0x17dc1a5862b0032 0xac437a84351146) (w 0x218457f47eb852a 0x2bfa3fac53d0a8a 0x183c56f857103d2 0xdac179837105f2))) (q (q (w 0x1cec49a801906ca 0x1bd42fb87f50bd2 0xdc41b582f305f2 0x10d4451801906ca) (w 0x10d452a88a283d3 0x1b542a886d88ff3 0x1c8c2c585e50a62 0xbd417c89fd0c66)) (q (w 0x13921a5c0190696 0x17142e5848916ca 0xd9c5a6816d08aa 0x1c1c13e8a3d0daa) (w 0xd2c24984a50fa2 0x1fac21a88a305e6 0xdac3fc895503d2 0x5b600c837106ca)))) (q (q (q (w 0x228c2f287db0e45 0x5b43af8a1d086a 0x150c31c872283d3 0xdac17a82f90a7a) (w 0x18ac0f485e90032 0x1d7c50e84351146 0x10d4451819902da 0x66621c86d882db)) (q (w 0x178c17b82f50846 0x7a600c816d0dee 0x1b543a38071031d 0xbd417981e90822) (w 0x12f44aa85e305ee 0xdc41b5816d0dee 0x23fa0c7c01906ca 0x14f436a87470872))) (q (q (w 0x63c3808a1d0bd2 0xd941b582f505e6 0x1d6a0c7c01906e2 0xdc41b5818f014e) (w 0x5b437b801906ca 0x63c0cc841c831f 0x178c00c82f705ea 0x2b7a0c7c16d0dee)) (q (w 0x194461141998b76 0x1cc43a386a50eb6 0xdac0b686f7031e 0x5b600c836506e2) (w 0x1b820c7cb8d0219 0x154c43041e98a9a 0x2abc44a86e28697 0x3324451436787ce)))))) (q (q (q (q (q (w 0xdc43a38443088a 0x104600c836506d6 0x6417b82f307ee 0xd6403783c8886b) (w 0x34c664453186a6 0x15644518181091a 0x2fb417a82f30a62 0xdac1b8874702da)) (q (w 0x10d436a801906ca 0x15643d788a28db3 0x11ec071807106b2 0xbd417983fb0db2) (w 0x1b54129874705ee 0xdc41b2836b086a 0x2822208c4110032 0x1b4c17c88a30fea))) (q (q (w 0xf1436d8bed05e6 0xdac1b2837102da 0x291439844358032 0x1b543a38435089e) (w 0xdac1b283710822 0x2c429844118032 0x1ebc3ad8559086b 0xbd417986d50822)) (q (w 0xd941b583710e8e 0xbcc21a44118032 0xdc43a3855905ea 0x10d600c836506d6) (w 0x177453f86510c71 0xd2c36b853f0e46 0x110c36d83c5009e 0x1b4c17c8559086a)))) (q (q (q (w 0x5b45f682f505e6 0xd941b583710e8e 0x28921a5c4110032 0x1b4c02786db088a) (w 0xbe417984110fea 0x228c0b68bed0302 0xdac1b887470696 0x28921e2c01906ca)) (q (w 0x13c36d83c5167e 0xd2c45181810fea 0xbdc17986d305f2 0xdac1b8816d17da) (w 0x104439a801906ca 0x6062278a2682db 0xfda0f4c5dd03d1 0x5b436a42f98886))) (q (q (w 0xd2e21f8c6282db 0x1d21b8c4bb00e9 0x16ec20443c5896e 0x28632580a08823) (w 0xd4c15cc2b910c1 0x11ee06b83fa886b 0x14c639d893508fd 0x1b4e02f80670df5)) (q (w 0x40d0867900b5 0x1c6c11240018006 0x4cc54683fa8007 0x16f42e089c280b7) (w 0x212a112c6a704b6 0x170643388d116c2 0x28e233cc559117d 0x13c427f87110ea6))))) (q (q (q (q (w 0x187417d89170a7e 0x27241fc83fb052a 0x19e42f885f30b92 0x13fe47d82ab120a) (w 0x2c1a30ec2ab1459 0x1d4c5d286171776 0x13ec45387110dfe 0x1ecc2b985b118d2)) (q (w 0x3cc27888a9121e 0x1c62353c9d11102 0x196c47786a70d72 0x19e42f846a792ee) (w 0xaac482819b0d4e 0x2e8445f461d8c3a 0x13fc06f87cd0c3a 0x13fe0d588fb0336))) (q (q (w 0x1eb427f8443117d 0x170443388d1122a 0x17062ee8a4689ff 0xffa27fc4ff1095) (w 0x131405243ff806e 0x96c14f87cc8c3b 0x22fa353c0ab01a6 0x73c0f381b90276)) (q (w 0x2d8c091804d0dee 0xaac33c8c330dda 0x264c3544123888e 0x1bb44cc8ba90d4e) (w 0x2dca0e7c9151866 0xb9c4cc86a70ae6 0x79c0f5820f05ae 0x15540ea88fb0372)))) (q (q (q (w 0x35c3c283bd039e 0x924091812702fe 0x2414129819b1102 0x60c47784470556) (w 0x22fa091c9151096 0x5c4425812300e2 0x16f409641239726 0x234409184fe825b)) (q (w 0xeac1d7841e8247 0x83e28786e0839f 0xb5e2f2833715f5 0x48a27fc3db1859) (w 0x15ec30b450f94d6 0x84401845bd8542 0x60c051848a8063 0x143c3d6812311a2))) (q (q (w 0x12dc05241239096 0x122e2798c448423 0x19d43a9812d04b5 0x15cc35887150e22) (w 0x11ee187847a825b 0x143e1ed80cf07f1 0x123233cc2b117c1 0x3292353c36306da)) (q (w 0x2ffa354c85b0aa6 0x301461c46d5893a 0x232c195800c8daf 0x1cd453881f08db3) (w 0x13042f28cdf07fa 0x20bc2a084f30ad2 0x12d21fec53d10a2 0x252c56f406780ce))))))) (q (q (q (q (w 0x20ba260c5f71242 0x1d6449f46db8ab2 0x1bde1c1835c8dc3 0x322a37dc3bd18e1) (w 0x214c43284370bbe 0x5a643283e302d2 0x1a5c60385fd15d5 0x19aa391c6c70d86)) (q (w 0x195c5d04427884e 0x214c0b48855105e 0x10ec155416990ca 0x42c0848bca8e63) (w 0x1c0714735909e 0x226c0fd86b08e8f 0x2c425a47598aee 0x144c1c5802e8f5f))) (q (q (w 0x75a017c1ad0a22 0x32bc42d41d78bee 0x1bf449a894915be 0x2a0c3b747d18dfe) (w 0x2c4c42e853f02fe 0x5a4587885b0ae6 0x1f4426d47db90a6 0x17dc0bf876f077a)) (q (w 0x17dc3e8476f82d2 0x12744b947d182d2 0x215c24e876e8fd7 0x2b7c354476f8fb6) (w 0x17dc3e884d5076a 0x14fc5e746a982d2 0x1aa23edc5730fa3 0x24d4525840b063e)))) (q (q (q (w 0x2174575875d0ebe 0x17dc42a895f0b82 0x214c3d7885902d2 0x1ebc42c8c8710c6) (w 0x1e444c2886310a6 0x214c3d788590ede 0x1fa442d440b90c6 0x102c42b8169161e)) (q (w 0x218c42987af10b2 0x177c36d85f08817 0x1b0425a46a9886e 0x127435488568edf) (w 0x214c3d788590816 0x1b6c2f6440b90c6 0x219c42986510bb6 0x1432205c8630816))) (q (w 0x16ec61746a9879a 0x1c8c19346db9272 0x32e2391ca231292 0x152c25a43fd87fa) (w 0xf23 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1918659562391637983241),(1,108505150873358752861700110),(2,67),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,163),(14,13134568226422339477509),(20,130868728892618215167950853),(23,9298203974172413337733),(24,108312969576589),(26,70126147164364328548991125),(30,32040297760945562395926537),(37,1035941177416278159),(39,6235476935654773530676),(45,70427898945374174726889620),(49,13490004103),(50,65289853509024612403519621),(51,10268778629),(54,562167574183426718256319061290772257718327),(58,9076798002144061571207),(65,130302598054029),(66,389300641935207681905832873525591345864708),(69,77380439965325850861543593),(72,684616420914790424),(73,8191327264457945768071),(75,1153060606586691772),(80,9408979012007554146520),(81,1008923426667438233),(82,9076798003793396162710),(83,140204444410009),(86,15089733919008555704326),(87,15089819494548301324294),(88,136904298799273),(91,139102516093015),(95,126458937524254),(98,9482387620504831451221),(104,574473397570472579475550011524),(110,7969957318475283374213),(115,954862087519273109),(116,1071984270166769830),(117,8560262142083443261509),(118,7895918079571503816727),(122,107598235323386771133603861),(123,14647106643980540108804),(124,9187550532977523703905),(127,1031423831812808851),(129,15089819494550180372486),(135,117658348617879),(136,954848893111279751),(137,66527433515093),(139,9408879935013365555335),(143,1657381842846081063),(145,139649050722388),(146,8264902537481343279200),(148,1121518367436087431),(150,37782732347132897147518996),(153,972894631594926228),(154,75564874335441879278280861),(155,8560081976655523029127),(156,75564874335441879278264467),(157,1031441426146336915),(158,9334908288042517389459),(161,136904768684247),(163,1040442026183917703),(164,4612231011162609123348),(171,89620802142363),(172,1153060608667254957),(173,9076770979996205637767),(174,33249445004552116728627268),(176,139104932913321),(179,389300641935232441916208542080267184160785),(180,136901278269492),(182,9798992004),(185,8265145769249046364316),(192,140204444295321),(196,9076811512392852299977),(197,193528073035870),(198,846776246755074181),(199,77078356021291399823638662),(200,140204444410069),(202,1013428127954018461),(203,1335320),(204,208915598712915),(208,1315079681447600132),(209,1787984030600568836),(218,16979255381),(219,15237582619218283315238),(220,1026919682631049348),(224,32038674285319895036256262),(228,9187519006128850985095),(229,105014636109975),(230,126455112851590),(231,1076479072627450006),(232,8523301087845039808665),(233,1139534415213011140),(235,4686036001307006582864),(242,1769972931565568044),(244,75264155684696749931561094),(246,15054128489496454905887),(247,1121526065091354820),(248,1040433780048076967),(249,77379554481080116186833097),(250,1148557008301646014),(251,102266259734690),(252,3689691126247949647876),(256,139646433435701),(258,13134550210374361653293),(259,130870204740245898366582796),(260,13134550210374361784388),(263,74357498236005667501834391),(264,9076811514592278274198),(266,9335083936124767641736),(267,1040455223679312073),(271,13208337187768711503919),(272,999917878961578119),(274,4612068857384620294164),(275,126455716831366),(276,66527366406229),(277,1035944471051493460),(279,131407076245695),(285,1841999188716781584),(290,140204713124056),(291,126459139006569),(293,15237573608719084118071),(300,126035128867289459990110229),(307,9335065929424181543044),(313,139104932921560),(314,1022571721747150195295640870967),(320,9076770979996407218326),(321,1008916277962137685),(323,114852565035825549130694684),(325,38388006945228844958466096),(326,136349710483484),(327,1121518367436087446),(328,140204444549345),(329,70126147164367078200475797),(337,5054790727246398275604),(340,815247201408360596),(341,136904701575337),(346,126451958226997),(347,436900846740488214),(348,9298203974172413665476),(349,139102516584605),(359,140200551743650),(362,15101132828),(363,8523409190731657134287),(372,1153058410315030681),(374,32040297760945562395926534),(376,136905708339425),(377,887298196832829572),(378,896305396087570564),(379,950348591616016516),(380,9187469457737461080260),(384,140204444541097),(385,1459212463857246212),(386,1459221259950268420),(395,1148538315932745878),(396,74659729681894429093699748),(397,1026932878649892996),(398,1026937276964839556),(403,886463599641382996314285588558),(404,37782953658532082238308398),(412,1139528917520589001),(414,1535780805086011409),(415,123151745196057),(416,1035941177416278150),(417,5132024103423785234220576025157785),(420,12080840825),(421,140204444491989),(424,623989487689483388551901184148),(432,15053020595190753755202),(434,923326993851793540),(435,309517654655852341341196681236),(436,1585336894332592145),(437,932334193106534532),(439,70126147101307335890870441),(440,74357239914028594649227399),(441,309521885785518010102913941529),(442,119860593524899),(446,9408852905719624179910),(447,15495751454661412421644),(448,1076480171736342663),(454,14093884489946423025695),(456,8818336396986193051784),(457,139104932864215),(459,1657384043480211527),(460,13909417055807135875151),(461,13208337187768711651407),(463,2251609936497299083896645445173292),(464,124825649582289029129879566),(468,633902378359595182179548192902),(472,1004398385019617423),(482,74357239927539943622721671),(483,71939609662750368669941926),(487,56494340003890612084253989675800248324),(490,1540282755446136851),(500,4686036011203483730014),(502,1531279404347629573),(503,9408884439712303276198),(505,586853704731496090487578239174),(510,9334957823786302119988),(511,990910679572848773),(514,103367253227169749989515346),(517,12080578612),(518,77380661420849021262217422),(520,1540298698364862486),(527,999917878962077846),(530,9408812373322373521543),(531,487302628465918862921509093492559708536876),(538,623991905946996025076798243012),(544,1153058407294771353),(549,119307280056406),(550,126454105686046),(554,1139546510780178601),(555,124826092322162295106363431),(557,15827855906080488570906),(559,563009333559427132),(560,4685972933314735030276),(561,5152341173534668555024111376777366),(562,1130525566757953671),(563,9371954918370355814558),(564,25233924197),(567,1148557009174143191),(573,7969952822025367265413),(575,208915733127269),(578,139104932864213),(581,1121523316177797284),(584,136903762043048),(595,2150128559605231334346751075393563),(602,168),(608,4686036000207293308959),(614,1008928926440464542),(616,136903694811262),(619,4685936918816467959825),(625,9298226492168872698045),(626,76473782489603825087250604),(627,1139548159779528892),(628,13577299093589848334373),(634,15436906723),(636,107603548566656448727916580),(638,4612172463818771234852),(639,972894630655205523),(640,47189743978921096183509524786616369169),(641,1035911485299957784),(642,314473646274736963223181254703),(644,8560320698774204096645),(646,436896998113927193),(647,990910679572979859),(653,8486529178192438960152),(654,623991905946996016830192525476),(658,7969952817074343690373),(659,314470321470415540720478142508),(660,810731501515096085),(661,1121531561575522473),(662,1720444884026351671),(663,8560320698775009263749),(664,207266465685605),(665,126451958202393),(666,1751936540138848260),(668,1148557009912176828),(672,1035926878462746676),(685,1842008532686258180),(688,32946955232168386186657838),(690,136904298930230),(691,136903761068086),(692,1040457421494231173),(693,5111783783479127144862077337116841),(694,1720444882952609823),(695,1720444882952626235),(698,1035911485299957815),(702,1878069770868924493),(707,130307430383788),(708,138554371571884),(714,1720444884831682607),(715,14093884496543895789647),(720,139654017630414),(721,131407076245671),(722,139654017433774),(728,13208337187768711438383),(730,1657421977034227792),(734,208915598254109),(735,108202919607636519708975187),(736,136904701550793),(737,1040449724912705683),(757,77380661420850670529659086),(767,1711436585125765149),(773,5192913421589399154557641049129013),(782,9076784491345179041942),(794,1148557008704086178),(796,76775866388575340004491462),(797,8781695141206782714022),(801,1153061708313116862),(802,1035914782559625239),(814,70126220964851972092272793),(815,138546787033113),(816,1751958533056086060),(817,262463237744553761983627837444),(818,572010484829143110),(819,9187383869000824160409),(820,1842030525603495980),(821,1783483730447679532),(822,210564866326636),(823,9445881522749001547966),(824,3579091736498750930966),(825,14352044320389790793794),(826,3547445),(827,846776247426293908),(828,130305819648181),(829,3350797),(830,628941244415021543603325861926),(831,3136315801445440061448),(832,3547417),(834,3547421),(835,3383583),(836,3547423),(838,77380587552798586611278025),(839,33551491928950896100589612),(840,136350113136668),(841,3350821),(842,1071983720276877513),(843,14499618272979467206722),(844,14794766178158820032578),(845,841831266974903526344485814276),(846,262470492037476332793191841836),(847,574473699433001609407595872390),(848,14942340130748496445506),(849,15385147559110341443610),(850,657599221734514713),(851,1135030266232430748),(852,436896998315253785),(853,12581242465404718710820),(855,3547447),(856,1603340847884836900),(857,1121523865060425782),(858,66527433597008),(859,141300466098309),(860,1878069771070382116),(862,208915598770227),(863,3252549),(864,1121531561441304745),(865,3252551),(868,4685936921015491215398),(869,1035953266741813302),(870,1112516666678870180),(871,1896082519909613618),(872,14610298737421724516418),(873,7895967656007152246870),(874,572025878663061564),(875,4685968444013859758102),(876,8043748802220925706402),(877,4612172460519766794260),(879,17114800360),(880,1607854894349082686),(882,32040223973969267557703684),(884,1121531560635736217),(886,136904768676053),(887,436899197473169428),(888,3514711),(889,9445881518899099844731),(890,1134987379439861884),(891,70125851971419304699134088),(892,136904701452441),(893,810732052076437556),(898,3514721),(899,80273342496822),(902,3416421),(903,3449189),(904,3481957),(905,554643383698486620178784886839),(907,4686036001307274739750),(909,3449191),(910,125352446558233),(913,4605276765218004650449807174307656252156117058),(914,463924093772226582),(916,4686036001307274641446),(917,3481969),(918,136904701681880),(919,1157562008867946598),(920,1121523315238051993),(921,1008886589873487968),(922,609136322985817104540134269060),(923,4612176960270029594628),(926,3121529),(927,136349643374645),(931,6641530511650192507015),(932,76472860084835697019748486),(934,229256563998821),(935,1139534415213011077),(940,111234310058350045316292653),(941,1117012568181407864),(946,13422764085),(948,140754200477925),(949,1148541615004549255),(950,126454105686112),(951,136905708183753),(953,9445872513899271258316),(957,4058770141607484588068),(959,990861195576000564),(965,1616862093402497118),(968,15638257893),(970,52782396809239),(971,4686036000206823546911),(979,1148557008569884834),(983,16711950537),(984,623991905946860888497117528197),(985,53332421566486),(986,9076811516241478590662),(988,1139528917520195737),(995,126451958202421),(999,1148554809748136137),(1000,1603340847884836932),(1001,12617964804669589348377),(1004,990910129817165977),(1005,1603350193733673028),(1013,4685909891720541290516),(1017,125359158239381),(1019,1013428127148531847),(1021,633902378470293669817414828194),(1022,571997214891512034342143697031),(1023,574473093641759578005508784260),(1024,9445872500154771898583),(1025,1031423831812767891),(1026,815235655193903188),(1028,1031445275377049801),(1030,13208413748962578186278),(1032,13208413752811003355174),(1034,9445872495206566863053),(1035,13208440781555660283974),(1036,1612358492500041798),(1038,574473094970082794893888102536),(1040,13577299093589848596497),(1041,8449622213886123122823),(1043,136349710483486),(1045,77380661434351023514378446),(1049,38388006895679902000275509),(1050,136905774579814),(1055,563016480653590596),(1056,60755828093969965861945479),(1057,139100368904339),(1058,9445881518900173848699),(1063,69823657410009289765077124),(1064,1026919679208005684),(1071,76472860107361394691244233),(1076,9150274177280133292119),(1077,125352446599222),(1085,103915996954786),(1090,125357748330601),(1092,1135032458745421929),(1094,1026937271394050132),(1095,815232904804114533),(1096,5192923331761314540496532849467602),(1097,102266461036706),(1099,968391028141875336),(1100,103366241173637),(1101,13577375661930608123952),(1102,76472970819349934492786857),(1103,1747442840008957956),(1105,1116972980930379896),(1106,1153060607593439420),(1107,15385147566807795408932),(1109,1531270607113789465),(1116,139100905914530),(1133,1013429776953188487),(1140,6442696728),(1145,51081027052388001851809844),(1146,9445872513899808006341),(1156,10268442652),(1158,1720480069539831911),(1160,126037195082781245896982629),(1164,378848040028217540419491635231),(1165,126451958226998),(1166,8449622216635707965641),(1168,14093884498192558907423),(1169,1540282755446382614),(1170,1585320400517718047),(1171,4685909895568832315412),(1172,4686035998007800537108),(1173,1117003217701371920),(1174,1040449725718405270),(1175,9408812373322977894601),(1176,3383639),(1177,14093884498192760234015),(1178,3416445),(1179,3121505),(1180,563017030879158366),(1181,4612235513113774637133),(1182,574473397570256378651057537109),(1183,1720444885033345086),(1184,1153061708313116883),(1185,1153061709319864540),(1186,186922815889428),(1187,9408839395470833500310),(1188,3383679),(1189,3137917),(1190,4686035992508430213151),(1191,23690420325),(1192,9408884439714182586569),(1193,1013428127551529110),(1196,4612235518062315241552),(1197,141303955292256),(1198,13208364209916567396422),(1200,136903761535060),(1201,119307280253012),(1202,119305065365528),(1203,119307280253024),(1204,119305065463832),(1206,140204712886460),(1207,572025879535558743),(1208,1153058408301666473),(1209,423386199433068564),(1210,136347495694366),(1212,972895731307806868),(1213,1607854894349082718),(1214,10268442654),(1215,1148557008301629628),(1216,140204712886453),(1217,77078356088885531173904590),(1219,3137889),(1220,262470492037476332790507159556),(1221,67405584369311056089612424),(1222,1026943868463816800),(1223,3579091735399373602836),(1224,38387859348752758043295792),(1226,64987179143083960426365063),(1227,38388006895679902000259097),(1228,141295700902008),(1229,2941271),(1230,140751984853046),(1231,3416405),(1232,2892117),(1233,8707894651363880632489),(1234,138553766912067),(1235,3579060210201847570461),(1236,572025879401341022),(1237,1589840494832894014),(1238,74357498236005668642955430),(1239,8523368657784919367830),(1240,1720444885033402462),(1241,3449173),(1242,115465033918161135642271766),(1243,3579091735399239286804),(1244,8302007727800893153481),(1245,9445881522749269713084),(1246,17181909223),(1247,8191327264457543041159),(1248,126454105686044),(1250,1878069769795043388),(1251,689132662241525788),(1252,135802303979668),(1253,9150490364358582894712),(1254,1013429776953188485),(1255,8117540287063462060180),(1256,136905774579798),(1257,900804048113532980),(1258,1724939137671037008),(1259,9150274193224595308596),(1260,900805697582309397),(1261,990909029500002437),(1263,1153058408301658198),(1264,1153040265285402710),(1265,7859209291242790887558),(1266,117110606307475),(1267,702608274738290709),(1268,1121531561642631337),(1269,7933005284632488460420),(1270,1153060609606779061),(1271,116558500888604),(1272,6494042136800291659911),(1273,945888953394594153323787960340),(1274,207266331443277),(1275,125906632220841),(1276,9076770979995400183955),(1277,56826191981916165036359704),(1279,995412076083191943),(1280,8560262140434176327816),(1281,119307280253014),(1282,990910679573217413),(1283,7707625167042290613441295746039828),(1285,1026904286045216792),(1286,572025879065829456),(1287,3579051200253008257049),(1288,3514709),(1289,1040457422299799716),(1290,810733700538351637),(1291,116558500986964),(1292,117658012614742),(1294,3449209),(1296,572025879535558750),(1297,3383655),(1299,17114800344),(1300,1040442026653720711),(1301,69823436013043914066395305),(1303,1044934630963486856),(1304,66498890031625530464845957),(1305,15237582613719651172374),(1306,12618144951404268347417),(1309,9076816019291618558130),(1310,981897982155882520),(1311,7969952819276588228756),(1312,1157562007659987028),(1313,130307430523045),(1315,1121531562649362633),(1316,1153058410315161769),(1317,3449175),(1318,968373436022988947),(1319,38387896242240905932324934),(1320,9445881522749001547998),(1321,9445872512250003554485),(1323,64381978300462753186365464),(1324,1139533859148005463),(1325,208915733127276),(1326,226507784929388),(1327,1121531562716471449),(1328,1153060607123431581),(1329,4612122919274128310294),(1330,563017030140821564),(1331,4686036001307274756156),(1332,15385147564608570400813),(1333,139646433435673),(1334,15638241481),(1335,126457259958377),(1337,572024229395677246),(1338,96768164659336),(1339,4686035998007330529311),(1340,103366241001619),(1341,495453140125614128),(1342,1531270608053510173),(1343,140754200363239),(1344,9445881522749001294014),(1346,1932095923027591238),(1347,117653515968537),(1348,125352715067446),(1349,1540282755446382662),(1351,116553870123033),(1352,12618009843415648755743),(1353,193520556818449),(1354,12618144956902162473030),(1355,136904768757976),(1356,574473397570256365456716374036),(1357,14021056788617746677780),(1358,15101132824),(1359,125357748363373),(1360,15385147574503101579341),(1361,711652314142883973),(1362,486445940870873136),(1363,572025879065796695),(1364,85765463965721),(1365,13423247385),(1366,4686035991410395021332),(1367,4612235516961259929620),(1368,208915598770259),(1369,14021056788619290386452),(1370,1855551773201834004),(1371,114861087508179586827198532),(1372,79171347423286),(1373,13422018576),(1374,193527469564001),(1375,193527469056030),(1376,1148557008704340130),(1377,140204712829085),(1378,139104933036264),(1379,1153058409374793830),(1380,109960827248721),(1381,139104932921575),(1382,1531271707766267929),(1383,126450682732569),(1384,235853767778391),(1385,1585384727249690710),(1386,86867257270295),(1387,13423026204),(1388,186926976639058),(1389,123153423269913),(1390,4612235510914549719069),(1391,208915598884965),(1392,9076811516241478590614),(1393,1711436586065240109),(1394,13422207001),(1396,1130522268155822230),(1397,1720444884832018526),(1398,66527433596945),(1399,3137895),(1400,9335169515514951745656),(1401,1153058410315129045),(1402,633901773380059439514267467926),(1403,16711950551),(1404,3121509),(1406,9076811514592278274246),(1408,186922815889476),(1409,257522661627167870579594543126),(1410,38388006841633956014825497),(1412,10201538613),(1413,42540407589477549259031706479166587036),(1415,136904567349449),(1416,13422764057),(1418,15053020599039849799746),(1419,507587455961990950708201242668),(1420,136349642825752),(1421,116556353404981),(1422,7969930299079227113607),(1423,60452526457667113508839449),(1424,1153060607593193620),(1426,572025880273813564),(1427,626465669888761004081863123090),(1428,4464580491881843671062),(1429,4543794603582152346310806611296392),(1430,1139531116745236676),(1431,7969930299079226622021),(1432,1720444883154100286),(1433,4686036011203080994878),(1434,103366240837765),(1435,1035945576267300947),(1436,103366241058837),(1437,4686035992510107934751),(1438,9076843046387410083975),(1440,56221507733704562818883719),(1441,77380661366797577248817318),(1442,124807187701924),(1443,544758000333999643855835906182),(1444,14093884498193163231319),(1445,124806717800596),(1446,968391031027835033),(1447,77380661420849018577494191),(1448,1612398076529270885),(1449,8302021240249378193558),(1450,9408852906269715513494),(1451,1031423832416747653),(1452,13208364209916567396390),(1453,10268442678),(1454,70126220906302428157116551),(1455,9408852906269715611798),(1459,139650795937950),(1460,1139547611432919193),(1461,8449581680389965119635),(1462,38388006850642804537008153),(1463,711652309847171095),(1464,13134550211474074664996),(1466,8449581680390569533588),(1467,1143997876691984437),(1468,1148538315999994054),(1469,7932901679850289528979),(1470,15054128489496455102530),(1471,572025878663118910),(1472,139104932790453),(1473,1711437685778194461),(1474,8560320691626036068485),(1475,130307430523052),(1476,77078171589914098054824056),(1477,633902378470284645573112332408),(1478,140204712845471),(1479,1139548159779504309),(1480,65289669037080275546341511),(1481,139648178307125),(1482,633902378470284644474674446456),(1483,999917878962077875),(1484,631425893744188017085154500728),(1485,8117540287063797440645),(1486,9445881521099197178046),(1487,7261716721353962852079568195223653),(1488,1153058408100339881),(1489,1148557009710989502),(1490,23623114829),(1491,13208620918393929523301),(1493,10536337424),(1494,8191327264457543114887),(1495,1540285504695230486),(1496,1711437685778587708),(1497,25502392427),(1498,990910129817329812),(1499,8117535783463566090397),(1500,7969961827575153287318),(1501,208915598368797),(1502,138548733771806),(1503,9150553421901131186296),(1504,77380587498748243787415740),(1505,140204713017532),(1506,8523395679932775022793),(1507,208915598286893),(1508,13208337187768912715823),(1510,1153058409174204585),(1511,13134568226422474448964),(1512,210015244607582),(1513,138548733771872),(1514,1153061707440578735),(1515,9445872502353861976233),(1516,7342691439533838475398),(1517,140204444491977),(1518,32038674276312695781498884),(1519,1720444884026376251),(1520,138554371571901),(1521,14093884498193632993367),(1522,4219248806174810695723536633364614),(1523,138546787590197),(1524,138550545711225),(1525,8560262138234951237713),(1527,1121527164602982497),(1528,37783433336941040001228877),(1529,1040453574143418569),(1530,70126220906306276918108296),(1531,135802303979684),(1532,9372080983420290474079),(1533,139102583947318),(1534,609133602681357536391301628050),(1536,572025878662840351),(1537,633902378211985201893505482950),(1539,119688342092277903713206338),(1540,38386973864499874327928857),(1541,1121517267924459668),(1542,1711437685778645052),(1543,13577366645385034596400),(1544,1711436585125765173),(1546,138000857333908),(1547,1720444885033345118),(1548,77379554490089514330611913),(1549,99516809453716),(1550,6641530511650326749316),(1551,968391031363379333),(1552,208915598770267),(1554,574473094970082794893887996036),(1555,5608458783281478639640),(1556,193522570108959),(1557,8560262142083443769477),(1559,436900846606368788),(1560,887312492832915590),(1561,1153058409375506585),(1562,65289669010057028514799751),(1563,6641476451409213530164),(1564,572024230268117086),(1565,65894242622850078675615876),(1566,1031442526463664276),(1567,8449599694789079015577),(1568,15237762775847829037150),(1569,563017030409396318),(1571,139104932782293),(1572,66527433597022),(1573,1076486768202145926),(1574,7933005268139210096788),(1576,140754200223897),(1577,23623114769),(1578,25300836446),(1579,534855084371945943980223701127),(1580,1134990677303566391),(1581,136904835915944),(1582,140754200355045),(1583,8449568167941815607444),(1584,680096876355838034),(1585,140204444491992),(1586,138548666663033),(1587,13134644787616005259300),(1588,13208337187768913027151),(1589,74959230527719588487643191),(1590,8449568166842304110745),(1591,136904768757913),(1593,15975623494759893843988),(1594,436900846740586518),(1595,209463475421264),(1596,4612235510914549940284),(1597,1148557009711120574),(1598,544992736026804304),(1599,38387453493361538668879903),(1600,130307430326444),(1601,13134824943146173767748),(1602,4612240021110173220910),(1604,38387896264764402701156432),(1605,139104933036248),(1606,1040457421158785193),(1607,6641516970611116269620),(1608,15089778950056423038980),(1609,123153423269941),(1610,63778253305456582278062212),(1611,1121531562515169481),(1612,6442893342),(1613,12617996332616766644255),(1614,103366240968851),(1615,940872212810493491212571754525),(1616,1143997876692525111),(1617,8117540287063193264261),(1619,436896998113927190),(1620,815247201408401556),(1621,116010624778388),(1622,436896998114123807),(1624,1585336894333050960),(1625,1031427680908943508),(1626,8781695141208057897161),(1627,8449514108801221148808),(1628,1139528365549494324),(1629,1472735356159115308),(1631,193520556761119),(1632,8523368657784919343254),(1634,86321863573528),(1635,98966248038452),(1637,76775866388575340004229286),(1638,8707908163812835532964),(1639,9150287705672744869909),(1640,15638257865),(1641,117108928356404),(1642,1121531562515169449),(1643,2150170653798176453410861072367660),(1644,9371648634557662142485),(1646,140754200354985),(1649,136349978918942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722680 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x177c21683d70839 0x1fd62498c488fd3 0x218a3fccc6d0969 0xff6306816907fa) (w 0x2a02403c0250dc9 0x31223d3c5e30f4e 0x178c3fd4813894a 0x1bc25a47fb8c9a)) (q (w 0x18043fa87fa903f 0x21640c18cc690bb 0x225632687a690c3 0x13cc2a4822d0a6d) (w 0x16842d285e50662 0x10602081c08b43 0x23d20e0c4bd1305 0x169620983550716))) (q (q (w 0x30da454c0691929 0x5a443183fd02fe 0x5a44318cc70c1a 0x5a443188610c1a) (w 0xd8c23343fd8c1a 0x232e1e68cac88cf 0x78247ac5410bd1 0x331c20547ff8ffe)) (q (w 0x247e19d8cc091ff 0x16a64d885a909a9 0x102a4aac20517b9 0x26417a440b8bce) (w 0x4a63f48129051e 0x26c4111856f0595 0x1a8435d85f70c62 0xb2e0078746851f)))) (q (q (q (w 0xbd61fb8bd908d5 0x1032350c13f16f5 0x4a460546bb8c0e 0x4a61eb842d140a) (w 0x1c419885511849 0x1fa61ef810c8e8f 0x178c25e841d16aa 0x7e00f830292af)) (q (w 0xbca181c3e11475 0x5b21f0c5130a5e 0x14521f0c3e10366 0x5b228ac1b3062a) (w 0x1e72065c0cb01b6 0x215a06dc79b036a 0x257e42a88630226 0x25ae46681b511b9))) (q (q (w 0x25de06480d706d5 0x14924c1c0cf14ad 0x16140ac4525888a 0x98c127816c82b3) (w 0xb3a2c2c2690366 0xd0421149858032 0x11b423b875a8683 0x270e3298bd49327)) (q (w 0x2824eec65718a1 0x3644c140a18972 0x19762ab865c8973 0x26e24c1c0e11709) (w 0x10c40f949b9887a 0x4f6166813c83e7 0x1cd2166c3dd0789 0x19741a143c58bca))))) (q (q (q (q (w 0xf762e785a48687 0x5b2147cbd1051d 0x44a08bc1170ad2 0x7c428145699416) (w 0x27ea2d2c9f7055a 0x7740f185a5008a 0x15a44fb81ab1126 0x12d4089853d0f1a)) (q (w 0x2cd404e86a48ad3 0x246a04ec26904c2 0x11404e82ad03e2 0x27dc44981dd03c6) (w 0x12d40d5827d0a7a 0x44a04ec1130032 0x15a404e827d10d6 0x240a04ec1830692))) (q (q (w 0x2ecc40345698a86 0x26c22d2c3e507ce 0x340b64405880a 0x32340d580d08d4b) (w 0x177c29540d189e6 0x1cd62528c7e8a57 0x23c20fdc1fb09f5 0x2cec47648078f2e)) (q (w 0x4544748183036a 0x13cc2a489ac93fb 0x12f403a49ad8bca 0x14cc3d14a098bc6) (w 0xef424f8c7c9437 0x212405888bc943f 0xf64236891c944b 0x28b616387ee923b)))) (q (q (q (w 0x6ac4fb889303b9 0x289404e8912946f 0x28ee13e887e9473 0x32dc5f44a459226) (w 0x22f403888891052 0x1eac48981131092 0x3f45814889948a 0xcf453e40fd864a)) (q (w 0x5fc3e587ef0f06 0x23b41e6817902e2 0xcf632f87ab1472 0x32dc481853f11f1) (w 0x197e41480710df2 0x71465480ab12e5 0x78447c853f1206 0x1e0c0378243196e))) (q (q (w 0x248c49886fd1526 0x22f432f87ab01e6 0x1b7c48b887f093a 0x5a451c88ed1052) (w 0xcf4027853d1112 0x1bd2037c90b1092 0x21220b4c1070202 0xcf65e984d30146)) (q (w 0x107c2498c4917a5 0x10e406386f50666 0x233c03788df02d2 0x1e0a32fc0d5067a) (w 0x20a635a83bd02fe 0x244a444c18311da 0x1bc46f852b1052 0x15a45e9833d119e)))))) (q (q (q (q (q (w 0x1bc46f852b1226 0x1bd40a3833d119e 0x20722b4c0d5018e 0x15a40d5865f0a7a) (w 0x35406386f50666 0x14ac48980710872 0xcf4467806f11be 0x78c16f82688ad3)) (q (w 0x22240b4853d0352 0x1c44898569189a 0x233c03788df0a56 0x289c48b4169867a) (w 0x21240b488bc867b 0x15a6197835a82d3 0x13f232fcaf90d61 0x98c13282950336))) (q (q (w 0x12545be44fd8ae6 0x2b7c18246f589b2 0x15fc1028c0c860b 0x227a2bfc9350e1a) (w 0x308434e46738ce6 0x308458a481d86f2 0x177c37448298ae6 0x222663081268dd3)) (q (w 0x227e07784b1175d 0xdee26a837b0c1d 0x308430785bb0b49 0x242e0b888fe8b4b) (w 0x28e616384a514e5 0x21341a481710faa 0x21642fb840b10c6 0xff642983fd10ca)))) (q (q (q (w 0x216437e83b709a9 0x7e2522c8590936 0xf9419181f9804a 0x21541e68a8b07ce) (w 0x216c47a88530cba 0x1c044a7899f143a 0xd7c41784d50dfe 0x218c522893107aa)) (q (w 0xedc24d884d0816 0x102c431834910b2 0x23fc64788588647 0xee42d685a48693) (w 0x267c49a86fd09aa 0x215464d86eb1262 0x213442885450cba 0x100465c8865105e))) (q (q (w 0xc8c42c840b10c6 0x242c3ea885311fe 0x1d3442d43238692 0x2ca432e873b0b76) (w 0x3ec191895f0bd2 0x21341a4890b0faa 0x100465c8865105e 0x214c47f840b10c6)) (q (w 0x242c65f87d48647 0xc8c47a87430e0a 0xc8e205886310b2 0xd2647f86fb10b1) (w 0x150442885c3022d 0x20bc205886310a6 0xc8c42b83fd10ce 0xd2435a411791fe))))) (q (q (q (q (w 0x102c4318859022e 0x102c4308862822f 0x1aea08bc11709a6 0xeb4025432386da) (w 0xd261ba86d88097 0x45a1afc6d303c5 0x27dc08b43ad90f6 0x102e158811687fb)) (q (w 0x21fc05b816918b1 0xb341b880128a83 0x2d141498268859b 0xdc613e88f68527) (w 0x2baa2d2c4c71711 0x41c48f465d902e 0x3ec2dd8ca68d77 0x1ef424f886f15ba))) (q (q (w 0x1bc46746d38fbe 0x130c19146fb91be 0x88c01f86628e9b 0x30c539829d052e) (w 0x1b545108c750166 0x127449486650bee 0x16ec5394297879a 0x29214ec49d18ea)) (q (w 0x2bd2331c5e30986 0x273a332c383070a 0x30c44bc47d588ee 0x31c0808c4c902f) (w 0x26045218268905f 0x32da158c2b11786 0x1ed4247484d80e2 0xeca247c4bb03e6)))) (q (q (q (w 0x123a1d9c32b0976 0x123e1b1836d0656 0x1ed63df809d0f79 0x5223dec43d0fa9) (w 0x150437d47bf853e 0x5a43d5454191be 0x1c142d48a5a8fab 0x1ce43a189351292)) (q (w 0x6322d4c5e90e76 0xac1b541af835e 0x214652c88d286d7 0x2b2a429cae50f31) (w 0x10dc5fd48558a8e 0x196c43948578886 0x15ac068485998ba 0x3462a384f3191a))) (q (q (w 0x19444a48be31101 0x14a443889450dba 0x344436844f086e 0x1cb44378c5d005e) (w 0x3e42c5885510fe 0x14a62a384f310b2 0x2924328896f1101 0x162c42a887f0bba)) (q (w 0x151c279885901f2 0x1cb4294842d10e2 0x131451e40f99062 0x6b60d684b4885b) (w 0x32294c0bb1289 0x28944764315862a 0x15ae0da88d28a8f 0x1274396c3011101))))))) (q (q (q (q (q (q (w 0x20c44d4872c9063 0x15cc436843710e2 0x21cc07c887510fe 0x1aca07cc56502c2) (w 0x3e607c854f0a32 0x15962fc84951271 0x2f8a085c10b123d 0x3e425a46b393aa)) (q (w 0x248c01f846081f3 0xfe24e8a9517c6 0x33640e282a303c1 0xf34416816f1952) (w 0x3e43d680f30a9e 0x314c4d089448547 0x8f433b87850156 0xf2230c2e10486))) (q (q (w 0x1bfc33f87d3174a 0x267c24a849b1262 0x2ac4a289730dba 0xa8c07983cd121e) (w 0x1aa43f8851908c2 0x1eb407c854f14fe 0x45c227844911de 0x22fc07c844f16ee)) (q (w 0x17742a785f111c2 0x10dc155403d9096 0xf6425803d117e 0x177401e8a4711a1) (w 0x1c3449a8ab6807b 0x1adc08b42a38ae6 0x45c06f8c1a88c3 0xf601e88be892b)))) (q (q (q (w 0x122c1898be10525 0xf2189c4f30a22 0xa7c30b448b8602 0x13cc01780d08cef) (w 0xe041ad402f8a9e 0xaaa068c35901d2 0x8d42d943818886 0xaac58089648b67)) (q (w 0xbec316875d133e 0x1e845f781ef0b16 0x12742f385710ae6 0x9401f46b78bee) (w 0x25244d983d507ca 0xfe3a587511262 0x1e6c1e689290c1e 0x127407c87990702))) (q (q (w 0xf435b803d0bee 0x1e6c2e087988703 0x186e30d8be08b83 0x1ade3cd86f91159) (w 0x177435b8a5f0b81 0xc041c045c18a9e 0xf8c0b086fb0f3a 0xf3401f43818b82)) (q (w 0x2f8a01fc49d1252 0x16b42d38cb1130e 0x2ecc3078cdd018a 0xc0401e85f7007e) (w 0x22ba2d3c5c101f2 0x58437d85a70df2 0xe061c085c107c6 0x169e3ce8c6f11a5))))) (q (q (q (q (w 0x153c2ee82f10f3d 0x3e438985c085e3 0x153c01e82f118de 0x17041f181610df6) (w 0xc042a783810b4e 0xaac21b879885e3 0xbc6178873105e2 0x5b2180caf908fd)) (q (w 0xbc425a4381820e 0x15ae2b588c285e3 0x45a2d6c381109d 0x40442745c1902e) (w 0x4145dc45ad8b5a 0x1be601f847e8d6f 0x45a389cb3d16b9 0x15cc488426384c6))) (q (q (w 0x1cc64e68c2a8e5b 0x3b240bc0b5155d 0x3461d40ed81e6 0x10c02680d0801b) (w 0xaae15584b481a3 0x2e6c07083ff1955 0x5c00986a487ff 0xcdc10781ce8d4b)) (q (w 0xaac0178116841f 0x2942416c83d066f 0x22c2418c59b098e 0x2156155884b8886) (w 0x2cec2fb83cd06e5 0x230c03786df007a 0x114c2a680f90ad6 0xaac178811510aa)))) (q (q (q (w 0xa5453c43738802 0x24d440b86110f82 0x10240f786eb0ae2 0x142418f834502da) (w 0x13cc19b81c903d2 0x3e4079837311c6 0x1b7c01e85f7079a 0xbc408a84530a9a)) (q (w 0x230c03781170556 0x72620088550ad6 0x21542b5882d11c5 0x173409a41e98802) (w 0x332c12f82db1126 0x32c0e381471452 0x205c3e0883d0552 0x72443d81e90ae6))) (q (q (w 0xf42fb8b3b0fc6 0xf342a685ed0dbe 0x230c229856b00de 0x3e42ee840110aa) (w 0x6415582f1022a 0x10dc458403d822e 0xf6155803d11a6 0xf601e865b1379)) (q (w 0xba006c0130019 0x45c15581ab0626 0x124441d402f8a9e 0x10dc45e41358556) (w 0x164c19441478df6 0x24e461c82bf058a 0x12742fb87b3053a 0x1407984b50916)))))) (q (q (q (q (q (w 0x72601e82f101f2 0x1d543f0870515a5 0x10dc46a847f1472 0xbc0e482ab01f2) (w 0x7a6306803d0bee 0x1f743aa87051579 0x7a454f8a390c1e 0xf42fb802f01f2)) (q (w 0x72409a848b0c1a 0xf8c5658146805f 0x4d201ec2ab005e 0x26ac26c41358a9e) (w 0x6d409a803c8393 0xaac01783e3028e 0x4d622188bc807b 0x316c56541e9919e))) (q (q (w 0xaac01e81e902c2 0x4d40a3402f805e 0x3e413c802e807b 0x121c352402f85e2) (w 0x120435240f988ea 0x51e560813588e2 0xbca0b0cb790d49 0xfdc502846b0136)) (q (w 0x7a61e186a48137 0x704237816b039d 0xd8c1d38b0a82d7 0x7be191840d0c7a) (w 0x10cc4b48b1f115d 0x22dc57988ad18c6 0x193c148853d0ab2 0x97e26985e70bb6)))) (q (q (q (w 0x2ec214ec0270ce5 0x2072154cc171296 0x32243e88c11072e 0x142b988190a0a) (w 0x1d7c38d870d0b1a 0x17dc57187610e56 0x14fc60b875d126a 0xafe543879c8557)) (q (w 0x196c459808b1555 0x10fc26985e712d2 0x15cc40b82d48117 0x28942fb808b05ab) (w 0x22bc45681b5079a 0x179c219843f12d2 0x22e12f88bf09a6 0x28942fb83cd05a9))) (q (q (w 0x97c45f88ad036a 0x22c32d89de85ab 0x2a5a16aca9d05aa 0xb5445985550116) (w 0x5dc3cb87dc85ab 0x27845e6886d1166 0x179c2428a250cb6 0xb54045825f117e)) (q (w 0x97e4a4890c8117 0x1082045c0b10115 0x15a216ac3df0212 0x57216dc6a511b6) (w 0x2a2429f858d09e2 0x1bea0aec87710ea 0x21cc4378871132e 0xbc608b82790cae))))) (q (q (q (q (w 0x14445fb83090c35 0xbc4189c1ab0d9a 0x2c3c4b885590116 0xc4a178cc970b8e) (w 0x325c2e389710ab2 0x1e4c0bc8a148627 0xc8e08b88331252 0x21cc3cf891912f9)) (q (w 0xc8e08b808b0646 0x1de4194c3bd14ed 0x21c40b8817f0fc2 0x1564191879d0b4e) (w 0x2e0c4f74323961e 0x230c5f1875d126a 0xc8c3cd822b1182 0xc4c08b86570df6))) (q (q (w 0xbc4b88b0f05e2 0x252420242f18116 0x177c4f443139262 0x1d2c1dc87228647) (w 0x15cc29f8adf12b2 0xcde2fb84f10b1a 0xcda1a2c02f10ed 0x25241a283378b2e)) (q (w 0x2abc55a887905de 0x2ec2fb8573132e 0x9e4439865710fe 0x234a177c9710116) (w 0xd1647288e711e6 0x2b4446c833711ad 0x2b7c3a587551292 0x1bec00285f7068a)))) (q (q (q (w 0x22c01782ef0a56 0xcda177c9710cae 0x14ac46043378bee 0x1ac4610829c868b) (w 0xedc38689350fa2 0x2f8c359875d0772 0x233c29f8573068a 0x231c464822b1186)) (q (w 0x22c01782ef110e 0x235214ec9710cae 0xbc4788aa70a56 0x22c471865711f2) (w 0xa76178829d12e2 0x127449480ab1111 0x1c419188d5079a 0x1e844b8865711f2))) (q (q (w 0x236419b88d685df 0x2524002802f0646 0x17dc2b9860f0e96 0x2f442d580c48647) (w 0xc8c24e8be31962 0x1d2c3aa89490e0a 0x25c42fb85730c1e 0x3140a186fa818b)) (q (w 0x195c178855905de 0x1f42062c29d12e2 0xed4386835d05f6 0x14fc60b8c890eba) (w 0x1ca20a1c5730bee 0x199c0ef82350376 0x782177c0710ab2 0x1c2c11a8a23174e)))))))) (q (q (q (q (q (q (q (w 0xbbc0cd86b10ef6 0x163429f857300e2 0x23944ad88e30f3e 0x50a177c559005e) (w 0x1e6c0388345093a 0x31446388c5119e 0x25c432b829d05de 0x1564045802f05e2)) (q (w 0xa7618f8b2e818b 0x180c23882f507f1 0xabe157811685df 0x622178c3a91461) (w 0x982191c5df07ae 0x11fa1a2c1b1055a 0x1cd219bc3371296 0x16ec61c43738b1a))) (q (q (w 0x127407986d6872f 0xedc24d84d48753 0x10860698a3e880b 0x45a21bc899022d) (w 0xcac35b44759672 0x426084841e890f 0x1cc2245c32b18ad 0x13a427d4491842e)) (q (w 0x65408b44d58aee 0x37e06f8116832b 0x45a274caef12b9 0x15e422f44fd89fa) (w 0x93c08b454d8772 0x305c4a58b82849f 0x2dc13e8bfa8a9f 0x41c49645698802)))) (q (q (q (w 0x1b9c3ab8a9a8b2f 0x27c04c8b5e8b4f 0x169c3428154813f 0x6960d281168b4f) (w 0x45a130c261022d 0xa9408b426584ca 0xab61568116854b 0x45a06cc0d9022d)) (q (w 0x94c071426984d2 0x31e063811681c7 0x45a067c0cf022d 0x38408b40d581aa) (w 0x6a60d4811681c3 0x45a12ec25d022d 0x6ac08b424d849a 0x6c60d881168357))) (q (q (w 0x6e20d9c1b3022d 0x28bc08b41b984a6 0x18465a681168bbb 0x45a30dcb57022d) (w 0x2d2c08b464f968a 0x1ade52981168d67 0x45a36bc803022d 0x260408b471b9732)) (q (w 0x1ca65db81168e47 0x45a39accb3022d 0x2e3c08b476193da 0x1f4652681168ef7) (w 0x45a401c805022d 0x1f6408b4805983e 0x3fe07f81168fb3 0x45a40bc9c9022d))))) (q (q (q (q (w 0x28c08b481d968e 0x20b653081168147 0x39a419c9e3022d 0x27ec08b40e784a6) (w 0x21565fb8116907b 0x45a42cc88f022d 0x29e408b485b996e 0x218e590811690c3)) (q (w 0x45a18cc319022d 0xdbc08b42bb8576 0x210e421811686df 0x45a284c509022d) (w 0x2f5c08b445588aa 0x85610a811690cb 0x45a433c89d022d 0x32a408b487b9306))) (q (q (w 0x22261298c1c910f 0x45a287c50f022d 0x13fc08b46798cf2 0x223e4f2811689ff) (w 0x45a28ac515022d 0x94c3ff43e187c2 0x12e625c81168fff 0xb2a065c0cb022d)) (q (w 0x161408b425384a6 0x161651b81168597 0x45a0b4c169022d 0x32ac08b4899982a) (w 0x6360c68116913b 0x45a3eac7d5022d 0xa4c08b45418a82 0x6be0d781168527)))) (q (q (q (w 0x45a479cc9d022d 0x213408b482f905e 0xac61588116909b 0x45a47acb81022d) (w 0xffc08b472d8e5a 0x45e1a2811687ff 0xd16466802f118d 0x1e7447fc27d10e1)) (q (w 0x1634193490b8306 0x9f43ce490d89e2 0x11cc24186a49223 0x120e13d887088e7) (w 0x1d443878c8304c9 0x13fc12782fb15be 0x2dac3d08a0b1612 0x1eac3d685f7087a))) (q (q (w 0x1d263c6800f0e92 0x1e363d4808b0f1d 0x6d446b47498e92 0x1e9c18e478f868a) (w 0x255c003822106aa 0xefc1b1816b097a 0x192c21881c10756 0x5ae0fa846f0032)) (q (w 0x19602e80651145 0x264c3ad83d907f1 0x211a0e0c7bd087a 0x21f44e18279110e) (w 0x7063c680190382 0x7d6304824d0bb1 0x7021d5c08b0969 0xefc0f441c18696)))))) (q (q (q (q (q (w 0x18262188bf483d3 0x20cc1f085d316e9 0x13fc1a9835d008e 0xf86359851286a7) (w 0xb4616882df0465 0x15441e381cb0c8d 0x173c20f89510b36 0xcc42f2841d0ba6)) (q (w 0x11741c1875a8397 0x154663b8b82878f 0x1e9e5e78af9140d 0x20ce1eb842b125d) (w 0xb3457e827b1039 0x4a448083d70862 0x85c43b84b71036 0x221e13e87a2903b))) (q (q (w 0x26c199841f020e 0x240440e85c507f2 0x12dc43b881b0252 0x26e1eb8431042e) (w 0x21dc1fc811b110d 0xc8c4a982d71202 0x1a9240dc3d70862 0xf5c4dc881b0136)) (q (w 0x206e61a82808137 0x5a40ec3d71371 0x254c20f801505ea 0x1714502888901c6) (w 0x5640e83d70862 0x222217acb090e7d 0x10c400a8ae1140a 0x221e3fb849307ae)))) (q (q (q (w 0x221c402850f02d9 0x1f6a443c4310fee 0x99c48986e18dc2 0x21f448a87ed058e) (w 0x1b1c486488991ee 0x1eaa34bc6971446 0x1b86163827d0dc2 0x3284370827d0f11)) (q (w 0x246613e87a08dc3 0x1c2a370c2670dc2 0x5743ed8bf10d2e 0x13c4133887f0bee) (w 0x21d43eb84b30956 0x91c37088791102 0x5b40948a091112 0xfdc28782fb0032))) (q (q (w 0xf5c2188401100a 0x26c28c80051012 0x432094c8870926 0x94c00a8ae10132) (w 0x4a624988870252 0x43410883490845 0x8462188189059a 0x55c1ba84b708d5)) (q (w 0x171408682f312a6 0x2d4c00941578422 0x4e199843112a6 0xb1c0f082351321) (w 0x32840a187ef1092 0x57443f42359232 0x57628c82351102 0x23dc48a81431225))))) (q (q (q (q (w 0xbec1da834d02ba 0x244c4bd8c6682bb 0x1c743d0423591ee 0xd263ae870d16e2) (w 0x305c3198a2d10fd 0x163411ac2350692 0x14f4130819b0246 0x3204313815d06b6)) (q (w 0xf8c0a081eb0512 0x8d4091414185f6 0x99c17182610336 0x7cc1d9853d0b16) (w 0x11ac35281e905b6 0x10c024804d0282 0x55c19980130836 0x28141fb80e305f6))) (q (q (w 0x17142e585df0bc6 0xf5c1f184310422 0x4a440e809b1012 0x12dc00a80a48087) (w 0x143c04c8953002e 0x5640e8431001e 0x26e3fb880502d9 0x10c04d8a0501c5)) (q (w 0x561eb8431002a 0xfdc17981070025 0x4544ed80c9032e 0x4e40e83d70862) (w 0x540ca85df05e9 0xb340b640438026 0x5465180cd0086 0x20741eb84310026)))) (q (q (q (w 0x4e1eb843107f2 0x240200aca1b1201 0xc043ed40438a66 0x220443a887f0137) (w 0x32617d827d014b 0x23dc48a809b1225 0xbec3a480430192 0x2640808c3d07f6)) (q (w 0xc8c419895305ae 0x11e41eb8431002e 0x5e009847708da 0x243429684d51975) (w 0x288c4a4870f0e56 0x14143a587510ea6 0x1634278853f08fe 0x25dc03940438bee))) (q (q (w 0x155c110802b00ca 0xc345ba843506aa 0x2454489804311ee 0xf5c200890710fa) (w 0xae41983950032 0x10e1aa822106d5 0x1961eb830d16ea 0x13f2021c3f50085)) (q (w 0x29448c8c5904f6 0x1945cb88330056 0xf5c1fd82fb0032 0xc3c0b68107002a) (w 0x6242e3804307f6 0xc8c4a984bb05ae 0x6435281e90db2 0x11b423c83d70862))))))) (q (q (q (q (q (q (w 0x4e00b801308ee 0x25743ed80710539 0xed4511870f1072 0x11fc4ac874b0ea2) (w 0x17dc29f85190456 0x9f43cd40158ae6 0x254c1ef8b26802f 0xae218818305ae)) (q (w 0x287a021c1ff03f5 0x15a43cd4065911a 0x196032877702fe 0x213400bc01710dd) (w 0x196460880b00ca 0x15642f684550d6d 0x21ba04dc40b0cae 0x60c00b40a584fa))) (q (q (w 0x32604d88cd1186 0x21bc13e81710f35 0x233406480650fbe 0x258c47a40658136) (w 0x19441c40c9919a 0x6a40c640e38802 0x4a641c84390e8e 0x13cc34a820f0c71)) (q (w 0x1794094884d0a92 0x102c315880b0662 0x38e07188c10872 0x231a094c7051525) (w 0x12943bb80e309ae 0x1f7c50b817f058e 0x9c5ee40e382e2 0x24d445382a31776)))) (q (q (q (w 0xb7432341418ae6 0x145404041578c7a 0x5e40bf82ad0106 0xc4413480390d66) (w 0x842041c1b300d2 0x5762e585d7049e 0x1ba0cac0b717f5 0xb1464c406f836a)) (q (w 0x168434a41eb8592 0x7fe5cb826483f7 0x1b22107c5cb04c9 0x1f22108c4a5058e) (w 0x83c2f742358f6a 0xa762698a188513 0x30cc14485c900b5 0xcda02dc0d905d2))) (q (q (w 0xbc46b888b11b2 0x1944470829d11a6 0x1104457428991ba 0x335446a8289058b) (w 0x322a144ca0311ba 0x237414488df1406 0x237432b82c48513 0x1de43f0832911be)) (q (w 0x2744438817f02e2 0xa7446988dd0512 0x224c1af42899076 0x20ec1fe81ab01fe) (w 0xa2440785e90a7a 0xa763828c5281ff 0x5fc3bc80ff0e86 0x3fe144890b11a6))))) (q (q (q (q (w 0x21fa069c0d318bd 0x1232162c7b7053e 0xe8c00642c98706 0x155c4d18359070a) (w 0xf642e98445061a 0x1fe409d80191152 0x2e4435242d7896a 0xc3448e847711b6)) (q (w 0x4ec0b68061187e 0xb6e22282d708f6 0xb22174c3c11721 0x107c1aa813508ba) (w 0x111408383330916 0x2540f042f580c2 0x1a9c1c180510792 0x155c1a18c6d06b2))) (q (q (w 0xb6c17a8061096a 0x111423d813b02da 0xc3416b80d3187e 0x2b540768870812b) (w 0x3b6031835881a7 0x3209dc1ab0969 0x176216bc3db07b2 0x33c13242db849e)) (q (w 0x3360668b6a85eb 0x26d202ec05d05d1 0x12d2174c9311292 0x25439f430180d6) (w 0x33c36b88468647 0xca618089cb0646 0x30f440280cf02d9 0x6442d88468687)))) (q (q (q (w 0xc8e19183298652 0x14321a4c2430969 0x136449b85791562 0x1634174434d893e) (w 0x12742d4435f893a 0xdd6252856c86d7 0xc9a1cac1e909d9 0x18bc0f285b90d8e)) (q (w 0x2e437241e597be 0x2e61f283e706f2 0x12f432580a10729 0x166c35243278862) (w 0xc9c237816b08fa 0xeac48a43278026 0x2004193827d06f3 0xe5608a86590862))) (q (q (w 0x6d446880b706f1 0xbda1bcc39511c2 0x94c2e483db05e2 0x1d6c40a87bd1372) (w 0x2b0445c80a11386 0x25fc21e8ac30e46 0x19644b5882508f2 0x28608a8bdb0c02)) (q (w 0x282129c1b51215 0x2861ca837904fa 0x1e72178c1830f35 0x94c17880b71432) (w 0x2004193425389a6 0xbc632c81830862 0x94e0c182530f19 0x60c3d642f185e2)))))) (q (q (q (q (q (w 0x2c62050c0a105e2 0xbc60c184b50116 0x2ba4319831f09d1 0x21943b084930f42) (w 0x254c51e847d09da 0x196421888010306 0x27e421b8266864f 0x106c20c88630ba2)) (q (w 0x10c432c84e109ce 0x26413343798816 0x11f40ae843704c6 0x12d4193837909da) (w 0x102c57b87a90a06 0x5dc3c482c705e2 0x200405081e90b1a 0x196412981830862))) (q (q (w 0x138420e415d8a32 0x188c31485c50b9e 0x18a4584840a85e3 0xe5651584b4864f) (w 0xf0c23e83270716 0xcc401587a9147a 0x5dc0ae87a3005e 0x94c0c184311002)) (q (w 0xcc41ca402b8cb2 0x576218838b0786 0x9e41bc8ae90ec1 0xf0c23e84ed0056) (w 0x23da129c6590862 0x1d74386827d09f2 0xb9c0cd82bd0c62 0x99c05480e704c2)))) (q (q (q (w 0x454050865900d6 0x1ae04580130056 0xb1c5cf8aef0c61 0x14f413e897511ee) (w 0x514449806b06ba 0x17442fa86050c32 0x200401580a109a6 0xe2c2c081770ae2)) (q (w 0x574249801902fa 0x13b412984130832 0x19641e1843108fa 0x9e43bd406b8116) (w 0x12d423e802b00d6 0x10c4400885e80d7 0x2d9c17340a98cb2 0x1cc0ec858701cf))) (q (q (w 0x99c18e800f06aa 0x7cc30f8177030a 0xefc19583f30cb2 0x57600984310152) (w 0x11520ecc0091545 0x141c1ad41f384f2 0x6240f9807306aa 0x99c0ae800f07be)) (q (w 0x254c0c2817703b2 0x1ac054832b077e 0xac08a80a10c56 0x9e4205406b8862) (w 0x196419582f100e7 0x28603584310056 0x2a423e80730c51 0xac32c806b0142))))) (q (q (q (q (w 0x1ce13e802a80d7 0x1ac03983ab12d5 0xc3443384b480d7 0x11e432c840b1782) (w 0xac13c806b087a 0x1ae11e84b48057 0xe4c3d440738466 0x2a613c87988143)) (q (w 0x36a0aec2790f51 0x9e43ce40db84f2 0x9ec242815c83b3 0x9ec13c80a082bb) (w 0x2860c1815d01b6 0x22ea06dc02b1159 0x244446e415d816e 0x60c015848502ba))) (q (q (w 0xb34179415d81b6 0x1d3c21480970a1e 0x173c00c815d03a6 0x36c23c87610b8a) (w 0x25e050840b0cb2 0x22ec050c27d0f31 0x36e57b802b0306 0x93c0aec40b04c5)) (q (w 0x7ce0d4826883a7 0x94e29e836f1109 0x22ba133c5810d49 0xac04b81b501b6) (w 0x25e3c588188057 0x63406dc1a90969 0x22ec50189be831b 0x1892166c1070802)))) (q (q (q (w 0x12d2178c623170e 0x17e430941a7834e 0x4e6128813885e7 0x152c1fe81f10b09) (w 0x23440da88e083e3 0xdbe6298776864f 0x21cc437809d10e1 0xe56198837c86f3)) (q (w 0x122218ac3150f61 0x21c21b1c36306da 0xe5c617436d8056 0x179c14481d8872f) (w 0xa2415f41d990e2 0x12d45d088ae857f 0xa2422988f48747 0xe8c25a809b0bce))) (q (q (w 0x26e0ec865706da 0x1de20ecc0a30969 0x28641d1c17f15da 0xa2407f88d50a8a) (w 0x205c205848c8767 0x11c110828108ba 0x41c09381790306 0x18441c4842f01b2)) (q (w 0x60c0ec40478fb2 0x239431f867c877f 0x76c0dd81c5045a 0xb7c16c8169096a) (w 0x83c14a840b075a 0xdc23082691132 0xde47180d50016 0x4bc25981bf1311))))))))) (q (q (q (q (q (q (q (q (w 0x54c490880d0256 0x1a14511894911ca 0x22c43ab874b0662 0x23ac0ff831f0c26) (w 0x31442fb837708ce 0xb8c03b81690102 0xe414a840b055a 0x239c00d800504d2)) (q (w 0x5fc0bc81710fc6 0x354439862b1212 0x6e01b88e301b6 0x190420c83551161) (w 0x2041c382e30bc6 0x226401c82ad05b2 0x6c47780db04d2 0x49c0bf8179006e))) (q (q (w 0x157c18a401b81aa 0x8b42ce84c303b6 0xde31f86410b3e 0x14f401cc1e30969) (w 0x23ac01b88ef164a 0xb64171816918a2 0xa5420583ad05be 0x6cc2e585d104d2)) (q (w 0x2c00d80830c36 0x49425a400b81aa 0xecc22580090016 0x1b5c47140098306) (w 0x5740b48859096a 0x60c39980c7049e 0x69425a400b8012 0x314417188f28037)))) (q (q (q (w 0x60c399800b11d6 0x12d2004c3b30012 0x155425a400b80be 0x238c42684b4806f) (w 0x305c3ae893508fe 0x22c4199841f0926 0x12d203bc1070022 0x73c29d8081838e)) (q (w 0x247c19d84630ba6 0x41c03b88e50bca 0x2caa03bc62b02e2 0x1c10a831d0916) (w 0x12d4092c0610666 0x22c4199841f08ce 0x41c315807702d2 0x2f0a03bc17f02e2))) (q (q (w 0x54e2058723071e 0x73e1c5838506a9 0x1d4c5e38c210d1d 0x1c442db85af0496) (w 0x229c27d87270e16 0x238c47284f10ae6 0xed425a885b0e8e 0x1c008800506aa)) (q (w 0x184500853d06ee 0xfac35588e283b7 0x66c0ed82fb0a16 0x54c0b483cb1186) (w 0x280429e81270156 0x107c263800d00c2 0x178c2118663001e 0x8c4029400d820e))))) (q (q (q (q (w 0xb8c16c863f045a 0x34130800f875a 0x175c574801100c2 0x23bc08385e30846) (w 0x484007400d80ee 0x175c008889d04c2 0x3600688b0801f 0x21cc00683331161)) (q (w 0x261df83b30012 0x22006c5d504c5 0x992004c1830896 0x6ba03bc0c7049e) (w 0x2c9447d4121855a 0x74e06381d2835f 0x36421780470b81 0x287412985e8808f))) (q (q (w 0x76e56484df0e02 0x1d1c20f82470fe9 0x134c05189eb10b6 0x7c444241e38032) (w 0x76c15686b514de 0x78a0edcac90032 0x48413481e38236 0x20bc4c282d9034a)) (q (w 0x5fc0ed80710872 0x78a0ffc4d30146 0x1c421c882f01aa 0xb7c1c8863e83c7) (w 0x7cc44c83ad05c6 0x3134083816d0352 0x20bc03881ff03c6 0x28c00c817f03b6)))) (q (q (q (w 0x12d41d985e309a6 0xe0462641ff8012 0x119c20f41f383e6 0x46c0b689eb024a) (w 0x5c40f9817f01aa 0x102c00c80a30872 0x28c0ed411b83a6 0x46c092c17f09a6)) (q (w 0x21640d741d389a6 0xab415281d1048e 0x216c0f181f3052a 0x5a4092882f00e2) (w 0x12d40ff801903a6 0x2a4a092c0090766 0x129423f81af926e 0x1fb447b81690f02))) (q (q (w 0x216c08d891502fe 0x134c295807102e2 0xcdc45a411b8032 0x22fc459802f03a7) (w 0x140edc8bb116e 0xecc00481250236 0x10ec2ef8cd483c7 0x21f451c882683e7)) (q (w 0x78c0f989150bee 0x78e1d98009024a 0x78c0b489dd1175 0xecc00481250236) (w 0x280c4f584228237 0x228c08388251176 0x40408388a283c7 0x46e08d84b48203)))))) (q (q (q (q (q (w 0x17445cb8c4b0c8d 0x1c2f180830c36 0xb8c320408381aa 0x1ac40cd889903ff) (w 0x15cc30b87510e1e 0x178c06a808311ee 0xb3c2058169052a 0x29c15688251202)) (q (w 0x251c2e781fe8107 0xb3c2f180830202 0x20e0538825055a 0xe8418f88411175) (w 0x24d430b8c9f0112 0xef454986ff0dfa 0x8c40bf8781000a 0x22610c858b045a))) (q (q (w 0x56c4f5804b05a1 0x22431f85cf15d2 0x178c080836505c6 0x102c0b483ad052a) (w 0x209415682cf0f92 0x29c3f685a50926 0xabc26581450fa2 0x12e04184c3054a)) (q (w 0xb4034889d0681 0x1a606a8007024e 0x226431f822d14e9 0x176431b82d08113) (w 0x6cc12e81cd09ea 0xb7c04680890352 0x105408e817f05c6 0x12c00380d500d2)))) (q (q (q (w 0x178c04184cb098e 0x209415682cf075a 0x71425a404b814e 0xb3c1718b4300d3) (w 0xeb4025859d055a 0x20e20c80a7104a 0xb8c01688991739 0xb3c06a8083024e)) (q (w 0xeb4025859d055a 0x2e72016c0a7104a 0xd9448f82e30b9e 0x5143e8802d0202) (w 0xabc26584c30b4a 0x167415682cf054a 0x29c41283ad0096 0xb41718642805b))) (q (q (w 0xb3c1d6804b0b3a 0x280c0538825055a 0x4941d9811b0012 0x12e39a84b4805b) (w 0x16b2041c1251405 0x1694167882b0242 0x1c8c0a98b8b06c6 0x209431581691332)) (q (w 0x2260bc8047014e 0x12d2046c2cd1145 0x23dc17d811d9346 0x1bfc4cf86b907d6) (w 0x14f40cd80ab1526 0x174c00781270f02 0x73c50085cf0796 0x78c030817f13d6))))) (q (q (q (q (w 0x22441285e31176 0x20c479849309a6 0x240168047119a 0x46c05381250b4a) (w 0x261d98107000e 0x1694004818d06c9 0x49408d80a7104a 0x23401688f30766)) (q (w 0x29c016818d11e6 0x261d981250236 0x8f44f8400f90d2 0x2ac007898e805b) (w 0x2332007c009079a 0x1744131404783b2 0x20e42c88c480c3 0x21ac65688590fc9))) (q (q (w 0x20c1e68113131a 0x23ac635887c8107 0x2d3c1734089879a 0x1572046c2cf03ee) (w 0x113c04681b1034a 0xbc36f8a270ca2 0x9340b88089014f 0x18440b800904c6)) (q (w 0x46e13481930306 0x11c1268193014d 0x9a40c18061102e 0x20a053c2630236) (w 0x240c180a30e6a 0x29e0b484b5014e 0x46e461849f0fbd 0x205c046864d014d)))) (q (q (q (w 0x934134819300c2 0x9a400d817104c6 0x21bc07188ac814f 0x322071c009016e) (w 0x29c09180e303b2 0x5a4004806f04d2 0x113c64b88068193 0xbc45a88770fce)) (q (w 0x38e0048817154e 0x240718089008d 0x38e66a84b4808f 0x259c49a847f11c6) (w 0x1f8c25889210eba 0x2402388eb10e6 0x232c3f84047902e 0x11c440812311de))) (q (q (w 0x32405382690012 0x11c0ec8082808f 0x60c02580090192 0x28e43f6404782e2) (w 0x230a025c5f710fa 0x5b2041c4b50146 0x1b5c1f080dd13e2 0x44c29e88850356)) (q (w 0xeb404480090802 0x11c0b882df0032 0x24200818308a2 0x13a051c83707c6) (w 0x1b7c29e84b5116e 0x44a051c0090146 0x7440b88089048e 0xa941568009109a))))))) (q (q (q (q (q (q (w 0x28c25a80190302 0x202a044c183008e 0x3ec53140a399a6 0x230c437811b0fbe) (w 0x102c0b482950012 0x2240c1817103b2 0x1b544684089808e 0x5a414a800903b2)) (q (w 0x23a2041c0830816 0x4544778873129a 0x60c04482950012 0x29e023840b02d2) (w 0x184c63c803f1571 0x31d201fc5f7093a 0x94335849b01ee 0x17ec642857b128a))) (q (q (w 0x299422f899f138a 0x1e1462983bd0dfe 0x29c01f890f1102 0x240028083079a) (w 0x60c2058169052a 0x641d682190112 0x32b43f84025808e 0x5fc012403f9102)) (q (w 0x11e19188f6804b 0x20e0898907009d 0x60422780c5121d 0x3640048083009e) (w 0x31447d404f804a 0x14fc47b8181089e 0x3640048229009e 0x65c25a884d004a)))) (q (q (q (w 0x54468404f822a 0x21344628181089e 0x1940b48115032e 0x3640048401009e) (w 0x21ba00ac4b5004a 0x288c2de81410b62 0x11a439d8739126a 0x14fc278801513ae)) (q (w 0x232403288c502d2 0x12d4426804f138e 0x65c01280d90802 0x274c00ac009022a) (w 0x1bfc629404f804a 0x540c1828280cb 0x1df200ac009009e 0xf9c121899f00ca))) (q (q (w 0x7c40e388e3026e 0x2741e680250156 0x2425a805f0bba 0x29bc42688f0809f) (w 0x5b42a284b5009e 0x9406380d50032 0x3a027c53d002a 0x90c4b48781077a)) (q (w 0x4544268a290ffa 0x354451882501b2 0x544808025018e 0x13c45d804f096a) (w 0x3c04184b4801f 0x253c1b7400f8012 0x213451488c50486 0x231c0518803096a))))) (q (q (q (q (w 0x3c4618015068a 0x274c0c1802501b2 0x31ba007c025001e 0x1fac47888e50aa6) (w 0x21dc3f386450f2e 0x2ac0c0890502e2 0x24200878f02d2 0x3c01788c70bce)) (q (w 0x22d400a802501b2 0x2600a800f005e 0x19440048a490c15 0x3e1e684b50bb6) (w 0x1f0a00ac1710fc9 0x1d8c60b402582f2 0x2a9c3e6404f8de2 0xbc48481790f8a))) (q (q (w 0xc14580405f801e 0x40c4cf89350d8a 0x75c192875d0772 0x17dc1e68a4f15d6) (w 0x20e49480c3093a 0x2ab2044c0c50969 0x17c060829f079a 0x17e00788810012)) (q (w 0x20c0b883cd007d 0xfe0078009000a 0xfc47e82971209 0x3c0178009000a) (w 0x3c1d588ee807f 0x17c01f89fd007e 0x3140ed88b0801f 0x22c1f185e70c56)))) (q (q (q (w 0x3c3748288807f 0x7cc01f84d10bce 0xa2421d8005096a 0x1542007c5e7001e) (w 0x7cc00a403f894a 0x17e57b8872802b 0x1f2c5fc80c1072d 0x18ac2c6817902e2)) (q (w 0x151c01789030012 0x179c037828913ba 0x10ec4ee833d001e 0x179c007806f0512) (w 0x1dbc4ee88bc801f 0x3c2ef89dd119e 0x6ec1088bbc8107 0x1c42e4847b0ffe))) (q (q (w 0x2425a86c10ab2 0x240c45e809511f2 0x289c48b8547005e 0x21fc04186fb088e) (w 0x28e5d084b48117 0xc6a053c8910c41 0x90407340c781ba 0x2d02064c61f0b0e)) (q (w 0xacc15388b90372 0x35c4bb80c90c46 0x4d424080c707f6 0x240b88bcd014e) (w 0x111c0418115032e 0x176c2e485c50cae 0x28c25a808b16d2 0x222041c08b0cae)))))) (q (q (q (q (q (w 0x3c04188ad12c2 0x23444b182448113 0x20c04585e70112 0x25840624083801e) (w 0x285a044ca41115a 0x5c4369408b801e 0x24041808b02f2 0x3144144408b801e)) (q (w 0x12d404485e70116 0x12c44744089801e 0x20c08a8143093a 0x111c2f386ed0512) (w 0x22e04480710ab2 0x22c471866d17c5 0x2542c680830bee 0x156437682890162))) (q (q (w 0x92045c5e70112 0x963ae89351706 0x22c2b988e317c6 0x156405886ed0512) (w 0x20c2f38009012a 0x2b5a045c58d0112 0x2f8c3ae89351706 0x20c045858d0012)) (q (w 0x12940128c168147 0x28c14481f3002a 0x20c2b985e70012 0x15cc0c188e2804b) (w 0x196c45840a38106 0x111c01280a3179a 0x20a012c08b0112 0x2d4420e408b94ba)))) (q (q (q (w 0xa242ef801507ae 0x111c2f3897d093a 0x305c2498a230112 0x17dc012808b1292) (w 0x17c14440158106 0x5425284b1058e 0x22c4a4893f182e 0x20c2fb85e7004a)) (q (w 0x21d404a886c802b 0x5600a84b4804b 0x113202fc5590969 0x2e0c3a589491266) (w 0xbc43b80830012 0x5401789c1002a 0x5601780150eda 0x22fc33382e51741))) (q (q (w 0x111c51380150246 0x3e25a800f0112 0x178c14089eb10d9 0x4540cb8707020e) (w 0x12945498770802b 0x6e401640838fae 0x1bf2016c00903ce 0xec404189951882)) (q (w 0x1b2c20f84b5005a 0x1294436809513d6 0x21f443b88730fae 0x5fc0c180151102) (w 0x4540cb8707020e 0x1aec0b88897001e 0x2200ac8970e0e 0x3c45d408384f6))))) (q (q (q (q (w 0x22e0ef84b48113 0x22600a80830111 0xec44ca81bb0421 0x25447b817f005a) (w 0x60c47581710fda 0xa042f18915083e 0x41c008889713d6 0x20c48084b5001e)) (q (w 0x5400786bb0112 0x10e444b816d0023 0xb62e1816c802b 0x2f7a044c27d0f3d) (w 0xbbc36c40a3850a 0x2c619983d70672 0x522062c1eb0b29 0xbc46b40b5816a))) (q (q (w 0x32630089ba818f 0x1a9206ac19510e1 0x12d206bc4c3098e 0x2404840dd8a56) (w 0x39e017872e8123 0x121a07bc2510279 0x132404941038872 0x41e1d283c68127)) (q (w 0x1d3208dc53f18d1 0x178441841218bc6 0x4de26381ca824b 0x1ba09ec44508f5) (w 0xbc2f5414396da 0x52630087fa828b 0x16b20b4c6f900dd 0x166428241818032)))) (q (q (q (w 0x3f60df80fc831b 0xf720c9c2eb0ce5 0x14fc4864195881e 0x69612084b4832f) (w 0x12d20d4c23f0969 0x1c425a41ab83aa 0x6c60e184b480e3 0x12d20d9c1dd0969)) (q (w 0x4ec28941b983c2 0x10e40388358837f 0x4c622c81308387 0x716017800f0f45) (w 0x71e3b1871f0cb9 0x14420e5c3b71249 0x1e6a0e6c4f30f22 0x28f20e8c7ab016e))) (q (q (w 0x420eac46d08ee 0x30ac0b6400b8016 0x13cc2d083a70e26 0xcc42f286950a92) (w 0xcd404080e88023 0x13cc0d6852e81d3 0x168c53a41d98f22 0x1034019815705ca)) (q (w 0xcac4f58413024e 0xf7c2e785e3082e 0x49e16483548067 0x1e00383d70015) (w 0x2e01c82270115 0x3c475808310e5 0x10241ce84068107 0x26c410f8cd682af)))))))) (q (q (q (q (q (q (q (w 0x13c4293862f12ba 0x2b6c3cf41db8bee 0x77e0cd8a7483bb 0x1140fb801b0071) (w 0x102c31140458362 0x130c133894283c3 0x78e44a8149026a 0x21d20a3c125028d)) (q (w 0xac43641e78056 0x7c6015886e83d7 0x1442022c0450365 0xe20d3c583034e) (w 0x21c20d9c20d0426 0x220f9c86f0226 0x3043df41ff8eca 0x286050886c8423))) (q (q (w 0x261437941ff83fe 0x85614a82ad0c26 0x251200bc009002d 0x16c44aa421984aa) (w 0x1c34278883f004e 0x17a439c8a230e76 0x82617e8208843f 0x2b7c30b85fb043d)) (q (w 0x5aa10fc6b90ae6 0x185a0b5c1ff0306 0x89e17986d10af2 0xc241a781b30b11) (w 0x4ec53681bf0a22 0x267c49a8a9a8463 0x22c028800a847b 0x84442e887e80a3)))) (q (q (q (w 0x5e413d87b710e6 0x1de211fc5430032 0x8fc041817f18a6 0x8a42f487430e0a) (w 0x20aa114c7c70a86 0x1364326892f0926 0x84453e887f0796 0x1cec4cf87b710e6)) (q (w 0x17a413d87430e0a 0x5e421c8229048e 0xe8c041421183fe 0x8a412381130422) (w 0x246c0f942118306 0x8461088b088453 0xe211fc09d1215 0x1dc2120c349103e))) (q (q (w 0x1d0c3828c5304fa 0x4ec12081dd184e 0x84400481ff14da 0x57c24442438bd2) (w 0x54c39182b10242 0x87c3d042458c9a 0x2443c987a30f4a 0x17a439d89350012)) (q (w 0x1cb42dd8ad8843f 0x267c54488750c1e 0x28ec13e8251926a 0x1cec108862b043e) (w 0x84412182450bd2 0x87c2ba891a843f 0x23e210fc2110012 0x288c10a890312ba))))) (q (q (q (q (w 0x17a439d8739126a 0x18416c86430b16 0x43408e809f048e 0x2d7c1c78389063e) (w 0x119435284ed06fa 0x123c0f485cd0b9e 0x5ac0bb812103de 0x194c0be84bd0862)) (q (w 0x240ff85e3043e 0x44c488409f8422 0x2411485750012 0x2c6c04fc09f0422) (w 0x1e7a04fc09f002e 0xc44016410d8106 0x2041988cd10386 0x2804352411d935a))) (q (q (w 0x1c421c8b79026e 0xbda09bc33119a2 0x2d5439883df01a2 0x10c410b8331072a) (w 0x130c07c848882d7 0x18d40a48ac10192 0x32632681250032 0x27c3b281371611)) (q (w 0x3e4037848281f3 0x314c12087708293 0x8f411286ff0336 0x14f40bc89e7058a) (w 0x3e404181f310da 0x9ec58481490c1a 0x3e40c18b0881f3 0x526668816a81f3)))) (q (q (q (w 0xd41c58be104d1 0x1e4409d85110a26 0x13cc0df416b89e6 0x18c180816c8423) (w 0x87e2f08c02842b 0x9a2114c86b03e5 0x144c01a838b0cf2 0x13cc3c8813b0a22)) (q (w 0x3e400480a08487 0x27c0648a3a848b 0x32607c862b0122 0x27fc18b8099031d) (w 0x54c15881250d4a 0x18ac43f877f0c9a 0x244064827d0012 0x27c19880f90c56))) (q (q (w 0xe2c0b040c9848a 0x1444289823112a2 0xcc466884f30276 0x94439d8468824b) (w 0x2aca0b0c86b10ea 0x2ac39d899f126a 0x63e2b9885908d2 0x183409281611232)) (q (w 0x3e400482450192 0x44c45740c9813e 0x27c07c8243110a 0x9f406a41258192) (w 0x18ac2a0809102c3 0x6cc12782148123 0x144c1c58589022e 0x3344279813b0a22)))))) (q (q (q (q (q (w 0x45c48c8228822f 0x494048860d031e 0x32404f80f90012 0x8fc0a480a08123) (w 0x6407c80910012 0x28658d8091813e 0x5a064c49f1525 0xd200bc0a10122)) (q (w 0x32c16540358c9e 0x243c94091855e 0x3e600487a08143 0xce406b80b10839) (w 0x10ac00c83d70bc6 0x27ac58e816c8163 0xfdc27f84730592 0x10ac00c83d7100a))) (q (q (w 0x1e6206bc6a5060e 0x2c45f341258012 0x1eda0c7c01703fe 0x2540bc8a890cee) (w 0x24d413d80170f26 0x63c13f85e90e76 0xb6a0c7c2b503fe 0xd0c4f5860709ea)) (q (w 0x10740c7880501ae 0x10ac41980b100ea 0xf5c2f181ff0026 0x51a058c019002e) (w 0x117a06bc0190c9a 0x51e43f8a89058a 0x35c5f98ac904f6 0x6040bf817903b2)))) (q (q (q (w 0x324c00b842f0162 0x49458481831612 0x35e00b80b117e6 0x2c406b8bf31621) (w 0x78c05340b1802e 0xf5c30084810c9a 0x36409940d78032 0x1e6206cc3d7085e)) (q (w 0x22f2092c7ab0672 0x49a0c0c7b90842 0x49e29289db0832 0x22f41838071002a) (w 0x494217818101ae 0x1a9425e801707ae 0x5605884c70986 0x1c444b812702d9))) (q (q (w 0x1c0bc8765060e 0x1a9425e8017085e 0x183405884c70986 0x206a00ac0151612) (w 0x37c25c89eb0592 0xc1c09984ff07ee 0x1e6421588050672 0xf5c2f1801501b2)) (q (w 0x130c35284bd002e 0x5600c80b1098e 0x2c4400a40d784fe 0x27ac40d816c802b) (w 0xfdc27f80df0592 0x201419c83070266 0x178c06b80150856 0x1a9425e801707ae))))) (q (q (q (q (w 0x6405884c70986 0x102058c881002b 0x11c45d40d7823e 0x1a92023c9010a7e) (w 0x177c07140d9898a 0xdd426a80d6823f 0x163427881b7038e 0x35e29f8949094a)) (q (w 0x47a092c02b10f9 0x177c64b411f8866 0x3dc0b641278866 0x6062d884268267) (w 0x7da0c7c61d0d49 0x641d641b78032 0x78e00c88b883b3 0x213a0fbc0190db1))) (q (q (w 0x6431a41ff8032 0x8c600c83c48453 0xd4a11fc0191129 0x644f542438032) (w 0x23600c808c848b 0x112019c0190065 0x640a440458032 0x52619884908033)) (q (w 0x1c44b813d02d9 0x10e4466800787ae 0xe3443e413d80e2 0x1fb408e89010b1a) (w 0x47637e894902e2 0x25242c6838d01ad 0xbec16389f281af 0xcc466881c310fa)))) (q (q (q (w 0x47447b80d71202 0x267c38689490e56 0x1bfc37e87030e0a 0x129409e890709b6) (w 0x35e39f81710fda 0xef408ec17f0f01 0xc2437b868c848f 0x8fe536823f0d4a)) (q (w 0xd8c49782b31149 0x178c5d1840d130a 0x9bc0b342518c02 0x31ec28082bd0536) (w 0x147c291858b0b1e 0x5fc2118781063e 0x5c43f688a1120e 0x1cfc09e80c10872))) (q (q (w 0x1c2434286890bc6 0x59e37e8a230b62 0x96c035822d03bd 0x261414a81e30cde) (w 0xd541c181590c52 0x40420c830b039e 0x178c39f80710872 0x19940ca41598b4a)) (q (w 0x9240ac81670066 0x13c429f813d0182 0x1c4090823f11ee 0x1cfc09b89010872) (w 0x19d42d283770926 0x124c43e84db0e12 0x24544cc813704a2 0xf8c060824701ae))))))) (w 0x10e447587c9027a 0xce306873f1176 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1918659562391637983241),(1,108505150873358752861700110),(2,67),(3,7969961830873889448072),(4,1253428),(5,1044961568394117254),(6,124807187431476),(7,2039961),(8,76775312972734082760384658),(9,123709488275657),(10,17114521721),(11,17114497145),(12,1148544913673740489),(13,11611185204),(14,13134568226422339477509),(15,1459212463857246217),(18,117108256833590),(20,130868728892618215167950853),(21,16980385847),(22,8523364146484884848772),(23,2040039),(24,108312969576589),(25,76473708684610379738710069),(26,574473397053909695616869638196),(27,16712016101),(28,127555161325704),(30,138555176984700),(31,38388006895676051561898013),(32,32039153918684608174850087),(33,13134550210374361554989),(34,8560127016499953066036),(35,1117019165720248425),(37,9150296699128440094817),(39,1544804499565895774),(40,1044961570743156872),(45,77380439906779605461311540),(46,7969925795479465107591),(47,16712016073),(48,138001326964788),(49,13490004103),(50,27918082065),(51,10268778629),(52,15503581351),(53,1450159),(54,562167574183426718256319061290772257718327),(55,8322211925),(56,13490135177),(57,1071961176664227982),(58,9076798002144061571207),(59,90170222338100),(64,15503515783),(65,15033639008),(66,389300641935207681905832873525591345864708),(68,1008889887535661111),(69,127554490237064),(70,77380661420849018443350188),(72,125904618569780),(73,972895730904850567),(74,125908377215129),(75,4686022490508392906822),(77,139104932773974),(78,123703179010133),(79,140203169316985),(80,3624304664),(81,1720444884026368059),(82,116556353404953),(83,633901773896604304574244364498),(84,109961363775541),(86,15089733919008555704326),(87,15089819494548301324294),(88,118205956694070),(90,37783396443444093938540569),(91,139102516093015),(92,6896281738756362731910394878214169),(95,126458937524254),(98,1720444884831961135),(99,136903559790678),(100,1585320400987086865),(101,86321663098932),(102,8449581680389965193363),(103,117107988783156),(104,574474001738252496559116836999),(105,117658347577367),(106,139102583201846),(108,1004420928229703839),(109,11074052148),(110,16711868617),(111,117108525670452),(112,117107988668468),(113,136905708314840),(115,141303955308646),(116,1071984270166794375),(117,8560262142083443261509),(118,8560262138234951729287),(122,107598235323386771133603861),(123,139100771573907),(124,125351036878872),(126,31435871780660140451487751),(127,1031441972680376372),(128,9150553418602596302968),(129,968387732828315801),(131,1117015317967151224),(132,8191327264457341788307),(133,8523368657784919023751),(134,15033171992),(135,117658348617879),(136,954848893111279751),(137,66527433515093),(139,1135034115059949620),(141,1612345298226176079),(142,136349710483472),(143,136904567431383),(144,1153061707776221399),(145,139649050722388),(146,139104865755256),(147,1121522216397889737),(148,235851754487825),(150,37782732347132897147518996),(152,10404337488229109555218),(153,1139513520733339780),(154,139103053717710),(155,1148544913002537113),(156,9224227824150619857043),(157,15369281588),(160,8458074321772939509301886037884957),(161,4685864854623078293529),(162,9445881521099935301838),(163,76170739053634123114922037),(164,70126220946839223790018693),(169,140204712763444),(171,1540278906820091926),(173,9076770979996205637767),(174,139100167503924),(176,139102583201817),(180,4685927911616743645239),(181,9298199470571846697012),(182,9798992004),(185,8265145769249046364316),(192,487302628465918862921509093492559708610604),(196,9076811512392852299977),(197,193528073035870),(198,38387896246749454301323311),(199,74356907868126720044556438),(200,140204444410069),(201,32039855012066195602448388),(203,108210888704659154067439694),(204,208915598712915),(208,1315079681447600132),(209,1787984030600568836),(210,1450157),(211,1139538264443338925),(212,11879702673),(213,15637815461),(214,15369281669),(215,209463475421201),(216,11745419399),(217,130307698565256),(218,16979255381),(219,12483674284),(220,127555161342088),(223,1044961022799544372),(224,77077322994643010936012920),(225,8560257634635324358809),(226,16710942744),(227,15790984941429569863750),(228,572017632325910590),(229,193520556695583),(230,129757876101284),(232,5608368711287790272536),(233,4665449423243605285837823479038018),(234,8302030245798761136152),(235,4686036001307006582864),(236,12685000756),(237,34897343597550057887119129673395410492580658888748),(238,123155503849568),(239,96768164429861),(240,1153060609606910004),(242,4259929638372505564529667108835480893705797676),(243,139103523577956),(244,123709689569481),(245,16980385992),(246,15054128489496454905887),(247,348491517981192895277232465837911055171740),(248,139103322144852),(249,963886876610854966),(250,9408947487359112798260),(251,981902929958609095),(252,3689691126248151072774),(253,9371986446866886279369),(255,8523395679932774531204),(256,139646433435701),(258,13134550210374361653293),(259,130870204740245898366582796),(260,13134550210374361849933),(263,135800693096500),(264,1044962122512498740),(266,13490077833),(267,1040455223679312073),(268,1531271707766530101),(271,77380661366798129219485894),(272,999917878961578119),(274,4612068857384620294164),(275,119697676230352540327755836),(276,140204712976573),(277,1035944471051493460),(279,131407076245695),(280,8523395679932774604932),(282,9150598488138068492316),(285,1841999188716781584),(286,1878069769794977812),(288,127556839047313),(289,574473397201542205999301558324),(290,968384434159108228),(291,1116976828281266257),(293,15237573608719084118071),(294,12550823988),(295,12013690932),(300,126035128867289459990110229),(303,1860091657988317287),(304,103366039732276),(305,103366039601204),(306,97867541938228),(308,103365100077108),(313,139104932921560),(314,1022571721747150195295640870967),(320,9076770979996407218326),(323,114852565035825549130694684),(324,117658012811350),(325,38388006945228844958466096),(326,136349710483484),(327,519972560685161018099072178292426002579486),(328,140204444549345),(329,70126147123832480853164084),(334,28790497297),(337,1878069771070382148),(338,12685107252),(340,4686036001307275018300),(341,314474552821523216905777111093),(343,12684861492),(344,1148557008502423604),(347,436900846740488214),(348,9298203974172413665476),(349,139102516387892),(351,117655797940277),(358,9150584977884982599800),(362,9076798002144061153427),(363,117112150016204),(372,15237582622516214161430),(374,32040297760945562395926534),(376,9445872513899270996140),(377,208915598630972),(378,959364588171845684),(380,9187469457737461080260),(384,13490004101),(385,9076816019291618295955),(393,1022576860456655824562393112658),(396,74659729681894429093560372),(398,1026937276964839556),(401,1117018615965098104),(403,1144053407936053374),(404,9150616501986083668020),(411,314474552821523216905978691650),(412,1139528917520589001),(415,123151745196057),(417,8449577176790337634356),(420,1450129),(421,140204444491989),(422,4612122915425166286873),(424,623989487689483388551901184148),(431,15237582618668124790806),(432,15053020595190753755202),(433,1008927826794635420),(435,309517654655852341341196681236),(436,1585336894332592145),(437,4686036011203081019479),(438,139103322161238),(440,1117018058624786457),(441,4685936918815528378399),(444,963886876610789430),(445,114860939934234693262360653),(447,15495751454661412421644),(454,14093884489946423025695),(457,139104932864215),(459,4685968444013859741716),(460,13909417055807135875151),(461,13208337187768711651407),(463,2251609936497299083896645445173292),(468,4685968444013389733913),(487,56494340003890612084253989675800248324),(490,1540282755446136851),(500,4686036011203483730014),(502,1531279404347629573),(503,9408884439712303276198),(511,990910679572586548),(514,193520556761167),(517,16980090932),(518,77380661420849021262217422),(520,1540298698364862486),(527,999917878962077846),(530,9408812373322373521543),(534,67405547471320955692974104),(539,103366039478324),(555,124826092322162295106363431),(557,15827855906080488570906),(562,1130525566757953671),(564,25233924197),(569,121510330744989),(570,103365099290645),(575,208915733127269),(577,117655865049141),(578,139104932864213),(583,633901471517561934779009015964),(586,117108995498036),(595,2150128559605231334346751075393563),(604,959348643239198744),(608,4686036000207293308959),(614,1008928926440464542),(618,111234309981779505667915821),(625,9298226492168872698045),(626,76473782489603825087250604),(634,15436906723),(638,6567707491711840985140),(639,972894630654926900),(640,47189743978921096183509524786616369169),(641,1035911485299957784),(644,8560320698774203703348),(647,990910679572701236),(653,8486529178192438960152),(654,623991905946996016830192525476),(660,1531271707766464537),(662,1720444884026351671),(664,207266465685605),(666,1751936540138848260),(668,1148557009912176828),(672,1135024762164027444),(675,138555176222816),(678,68725986926652),(679,4686036001306804920349),(685,1842008532686258180),(688,32946955232168386186657838),(690,563009333559517271),(691,136903761068086),(693,1139533865390080096),(695,1720444882952626235),(702,1878069770868924493),(703,126035202730826948493983789),(708,138554371571884),(715,8523364153085175996551),(722,9408956492909435781240),(723,4612068857383009550348),(728,13208337187768711438383),(729,1657421977034260560),(730,1657421977034227792),(734,208915598254109),(735,108202919607636519708975187),(767,1711436585125765149),(772,70126220946838673564442760),(796,76775866388575340004491462),(797,8781695141206782714022),(807,124807187562548),(815,1715930838569099300),(816,1751958533056086060),(820,1842030525603495980),(824,3579091736498750930966),(827,1711436585125715997),(828,130305819648052),(829,3350797),(831,3136315801445440061448),(832,3547417),(834,3547421),(835,3383583),(840,136350113136668),(841,3350821),(844,14794766178158820032578),(845,841831266974903526344485814276),(846,262470492037476332793191841836),(847,574473699433001609407595872390),(848,8080642276071874658451),(849,15385147559110341443610),(850,14631420108),(852,436896998315253785),(855,3547447),(856,1603340847884836900),(858,66527433597008),(859,9445872512250003554356),(862,208915598770227),(863,3252549),(865,3252551),(869,1035953266741813302),(870,1112516666678870180),(871,1896082519909613618),(872,14610298737421724516418),(874,572025878663061564),(877,4612172460519766794260),(879,17114800360),(887,436899197473169428),(890,15054128489496455077954),(893,138552828133500),(898,3514721),(902,3416421),(903,3449189),(904,3481957),(907,4686036001307274739750),(909,631425893744188017085154000948),(910,125352446558233),(913,140204712886324),(914,463924093772226582),(916,8117535783463565893684),(917,3481969),(918,15385251158945073766452),(920,70125999554385140944257157),(923,4612176960270029594628),(926,3121529),(927,136349643374645),(940,111234310058350045316292653),(946,13422764085),(948,140754200477925),(949,1148541615004549255),(951,136905708183753),(953,9445872513899271258316),(968,15638257893),(970,52782396809239),(971,4686036000206823546911),(979,2535568626940816239302623504072724),(983,16711950537),(985,53332421566486),(999,1148554809748136137),(1001,12617964804669589348377),(1002,138546787024920),(1005,1603350193733673028),(1012,7933050298088102748294),(1017,125359158239381),(1019,1013428127148531847),(1026,968391031362986036),(1032,13208413752811003355174),(1033,572023680109649951),(1035,135802303709236),(1039,13490069641),(1040,13577299093589848596497),(1041,8449622213886123122823),(1043,136349710483486),(1044,1010273924621897149609019056194),(1046,1153060607123234868),(1049,1148536116775346377),(1050,136905774579814),(1054,56825564738566216843952152),(1057,139098758209588),(1058,9445881518900173848699),(1061,1121519467081932896),(1064,1139533865389334624),(1065,13423018037),(1066,135802303840308),(1067,1139547609486663734),(1068,666601472448569396),(1072,103364630306868),(1076,9150274177280133292119),(1085,1044961021926613044),(1095,117110606028852),(1101,13577375661930608123952),(1103,12618144958001673658393),(1107,15385147566807795408932),(1109,1531270607113789465),(1140,6442696728),(1151,117655865049113),(1165,126451958226998),(1166,1031448024424554697),(1171,4685909895568832315412),(1172,4686035998007800537108),(1173,1117003217701371920),(1176,3383639),(1178,3416445),(1181,4612235513113774637133),(1182,574473397570256378651057537109),(1183,1720444885033345086),(1184,1153061708313116883),(1186,186922815889428),(1187,9408839395470833500310),(1188,3383679),(1197,141303955292256),(1202,119305065365528),(1205,1139547059529613432),(1206,140204712886460),(1209,423386199433068564),(1210,136347495694366),(1218,17114325164),(1221,67405584369311056089612424),(1225,9150598491986426708088),(1228,141295700902008),(1229,2941271),(1230,140751984853046),(1231,3416405),(1232,2892117),(1234,138553766912067),(1235,3579060210201847570461),(1239,8523368657784919367830),(1241,3449173),(1243,3579091735399239286804),(1249,140202833731759),(1250,1878069769795043388),(1260,900805697582309397),(1267,702608274738290709),(1274,207266331443277),(1276,9076770979995400183955),(1280,8560262140434176327816),(1285,1026904286045216792),(1286,572025879065829456),(1287,3579051200253008257049),(1288,3514709),(1289,1040457422299799716),(1297,3383655),(1299,17114800344),(1305,15237582613719651172374),(1306,12618144951404268347417),(1308,572024229395357727),(1312,1157562007659987028),(1317,3449175),(1319,38387896242240905932324934),(1320,9445881522749001547998),(1324,1139533859148005463),(1329,4612122919274128310294),(1330,563017030140821564),(1331,4686036001307274756156),(1332,15385147564608570400813),(1333,139646433435673),(1334,15638241481),(1335,126457259958377),(1338,96768164659336),(1341,495453140125614128),(1342,1531270608053510173),(1344,9445881522749001294014),(1346,1932095923027591238),(1347,117653515968537),(1348,125352715067446),(1351,116553870123033),(1352,12618009843415648755743),(1353,193520556818449),(1355,136904768757976),(1356,574473397570256365456716374036),(1359,125357748363373),(1360,15385147574503101579341),(1362,486445940870873136),(1363,572025879065796695),(1364,85765463965721),(1370,1855551773201834004),(1373,13422018576),(1375,193527469056030),(1377,140204712829085),(1378,139104933036264),(1379,1153058409374793830),(1380,109960827248721),(1382,1531271707766267929),(1383,126450682732569),(1389,123153423269913),(1391,208915598884965),(1396,1130522268155822230),(1400,9335169515514951745656),(1401,1153058410315129045),(1403,16711950551),(1408,186922815889476),(1410,38388006841633956014825497),(1415,136904567349449),(1418,15053020599039849799746),(1419,507587455961990950708201242668),(1426,572025880273813564),(1430,1139531116745236676),(1432,1720444883154100286),(1433,4686036011203080994878),(1435,1035945576267300947),(1438,9076843046387410083975),(1444,14093884498193163231319),(1452,13208364209916567396390),(1453,10268442678),(1455,9408852906269715611798),(1459,139650795937950),(1463,711652309847171095),(1468,1148538315999994054),(1469,7932901679850289528979),(1471,572025878663118910),(1477,633902378470284645573112332408),(1478,140204712845471),(1480,65289669037080275546341511),(1481,139648178307125),(1482,633902378470284644474674446456),(1489,1148557009710989502),(1490,23623114829),(1493,10536337424),(1494,8191327264457543114887),(1496,1711437685778587708),(1498,990910129817329812),(1501,208915598368797),(1503,9150553421901131186296),(1505,140204713017532),(1506,8523395679932775022793),(1508,13208337187768912715823),(1519,1720444884026376251),(1521,14093884498193632993367),(1522,4219248806174810695723536633364614),(1525,8560262138234951237713),(1533,139102583947318),(1534,609133602681357536391301628050),(1536,572025878662840351),(1539,119688342092277903713206338),(1540,38386973864499874327928857),(1543,13577366645385034596400),(1547,1720444885033345118),(1548,77379554490089514330611913),(1552,208915598770267),(1555,5608458783281478639640),(1556,193522570108959),(1559,436900846606368788),(1564,572024230268117086),(1569,563017030409396318),(1571,139104932782293),(1572,66527433597022),(1577,23623114769),(1578,25300836446),(1586,138548666663033),(1593,15975623494759893843988),(1604,38387896264764402701156432),(1608,15089778950056423038980),(1609,123153423269941),(1612,6442893342),(1624,1585336894333050960),(1626,8781695141208057897161),(1631,193520556761119),(1634,86321863573528),(1638,8707908163812835532964),(1639,9150287705672744869909),(1640,15638257865),(1644,9371648634557662142485),(1649,136349978918942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722680 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0388439000d 0x4040b683df128d 0x10e4166800b035a 0x14206bca6d00e2) (w 0x136c500870918e6 0x92406b84930b4a 0x1c421c8a6d10fa 0x129a06bc73f048e)) (q (w 0x303c2d781cb043a 0x1a14395870502a2 0x1d5c3a9875505fa 0x4b433b87a7033a) (w 0x35c47b85730a7e 0x245400388cd0182 0x91c0b887ed007e 0xa7c39f88a1120e))) (q (q (w 0x1fb2003c7c91202 0x91c0b88915007e 0x244c003873f026e 0x23ac3e488bb0066) (w 0xce0c1873e800f 0xb1c3f64007800e 0x1cfc0bc8006807f 0x35e2528396800f)) (q (w 0x1dc2080c02f159d 0x19443b4412d82f6 0x214c0078006826f 0x293a003c00701ba) (w 0x28d209ec321095a 0x13e1e684b1009e 0x25c0e385bb1509 0x59e013819282b3)))) (q (q (q (w 0x1c3408c801f0fb5 0x7e38486ff0d02 0x89c01085730345 0x55433b85bd044a) (w 0x1b9c342806f053e 0x2ec1f38a110eaa 0x4cc0db40bb879a 0x472099c0690102)) (q (w 0x21a451986fd06d2 0x5c43f682c711ba 0x55639f811d800e 0x8a45e181b305e1) (w 0x2e8a0c9c60119a2 0x1dcc16c85c9099a 0x29e300896d014e 0x95c0218577040d))) (q (q (w 0x1a1c0b28085029a 0xbec07a4043817a 0xaf454085c907f6 0x1c3428080ab0086) (w 0x136c38486ff0d0a 0x1e041de80a715e2 0x1cfc48388a102fe 0x2b0c3e487ed09a6)) (q (w 0x237408d891312d6 0x13c451185b1000e 0x1bf4549404391ee 0x11c0bf80430f02) (w 0x24544cc81931202 0x2374434832302aa 0x22ec222807102e2 0x1cfc003891312d6))))) (q (q (q (q (w 0x6940db404390fa 0x1c43488dc810b 0x5c439f40a78e7e 0x1e040d78676817b) (w 0x1cfc0bc817f0f92 0x23dc3f68573093e 0x237439f832302e2 0x29b447b40f5800e)) (q (w 0x19dc3c085730482 0x1bfc0cd875518a6 0x29f411e82251422 0x1c46e83cd0182) (w 0x22ec34880f5119a 0x101439b414d8086 0x271437e82f30c2e 0x30c3758931126a))) (q (q (w 0x127c43e8a9112e6 0x5343f6800711ba 0x10c45d80f5119a 0x237407d88268087) (w 0x3d643e80070e7e 0xa7c14640438086 0x1cfc07a811c829b 0x1ab207ac91510fa)) (q (w 0xaf413b87810252 0x29d417381bb02fe 0xbc4106821300e2 0x21f45e183230c02) (w 0x3ec489896b0c9a 0x1cfc07a887d0492 0x237445d8043052a 0x2f43f680a7000e)))) (q (q (q (w 0x1cfc0a68042814f 0xcc4754043814e 0x4bc35140338086 0x166c31d40438952) (w 0x2f60928912814f 0xe428881a50b11 0x3ee19f810c81eb 0x1e4a08ec007057d)) (q (w 0x3c3c34129801e 0xcc00780a8829b 0x3c3d640a990da 0xcc32b899c82ab) (w 0xcc13c887f10ae 0x1bc4b2827282cb 0x1e920bfc03300be 0x3c3d54193801e))) (q (q (w 0x4740b2803302fe 0x3c3d041658152 0x9e436a888082ff 0x12742a74195853e) (w 0x6560ca81c502aa 0x51c43783b70175 0x1402f81370f9e 0x183413c88790bb6)) (q (w 0x29042f940bb832a 0x80c648414792ca 0xef41dc8b150042 0x269c37785a7044a) (w 0x51a010c29f0182 0x1e6a060c05f0ede 0x840604147801e 0x18ac2ed80bb0326)))))) (q (q (q (q (q (w 0x2a40028033032a 0xca010c11d02ca 0x3ec0108aa9029a 0x2ee0038a868043) (w 0x1e62060c2890f39 0x47601980fb801e 0x16344a48275127d 0x2a43d78032829b)) (q (w 0x26c46f40218042 0x2cb402e86a48137 0xbe42e982b880bb 0x2a6221830d06ba) (w 0x1c1454982790259 0x163424e8be30ec6 0x5940108101067e 0x22d2080c0bb0066))) (q (q (w 0xbc41a812d8ede 0x6760b787dc832b 0x127c3eb816f0041 0x7a0d1c2790176) (w 0x1b4419280ad0d7e 0x19c439287b306c2 0x3bc1a688b309ba 0x22dc0ce85db026e)) (q (w 0x68c44183e3117e 0x59405d8101032a 0x2b2200fc0330042 0x8400f80ad82f6) (w 0x4543e78b92803f 0xcbc23940ef80be 0x85405483590d3e 0x17c017830d019a)))) (q (q (q (w 0x3bc00f40a98886 0x7e19f80330202 0x127c019800f1989 0x7c00380c1021a) (w 0x7c08e40cd8042 0x554155812881df 0x7140bf876f0bb6 0x3bc054801f0326)) (q (w 0xcc01081650c1a 0x840be80cd000e 0x2a60078788803f 0x2eaa066c5db026d) (w 0x1aa44cf86ff18a6 0x7c0108a8f0a52 0xf3a05dc33f0176 0xc944cf893508fe))) (q (q (w 0x75c527875d0772 0x4f45f180b30186 0x17dc2c68929093a 0x96437540b3879a) (w 0x127c5b78a9112e6 0x2a42b9853f0f26 0x3c066816f02fe 0x2cc0aa8021038a)) (q (w 0x7c0a38193038a 0x59400280070182 0x5f405d810d0066 0x3e13d80078042) (w 0x7e2c984a10c59 0x3c3c9827f000d 0xce2f288768043 0x1482054c1f1119d))))) (q (q (q (q (w 0x237a020c51f0082 0x1ac04240b386da 0x1e4c01587aa810b 0x2c605888708177) (w 0x30e469801511dd 0x21fa077ca5911d9 0x158441040d581aa 0x2cc46941018d3a)) (q (w 0x47605488c28167 0x334410b81e90c11 0x22bc03788ac8253 0x4f60f588b0826f) (w 0x2cc04e80b70151 0x132406c40a990a2 0x59600b88d081b3 0x8c20bfca6d1999))) (q (q (w 0x4c43741938e62 0x4240b6419590e2 0xc3c0fb84c90126 0x2ed41fd8471026a) (w 0x64a084c3d70856 0x10c466882170662 0x16341f44193897e 0x68e03781d0833b)) (q (w 0x7ec00883df0311 0x1a008c4310bca 0x3c43b41898906 0x324c0c18020835b) (w 0x9ec1bc4183800e 0x70c187802c835f 0xb666883310b2e 0x11a20ddc00f10d9)))) (q (q (q (w 0x9454486770e7a 0x6ec04a81790f6e 0x21fc0038021001e 0x960078007016e) (w 0xb443840958312 0x84012800f0376 0xb610c8612804b 0x22020ddc74b0dba)) (q (w 0x3c0038025002e 0x267c49a802c838f 0x32c42d58be2805b 0x17dc01686ff0eba) (w 0x21bc00381f30df6 0x3c012818317f6 0xb60078871038e 0x10e40828103031d))) (q (q (w 0x5e44f389b68207 0xed408187d7094a 0x70c500835b05f6 0x3344198886f0162) (w 0xcc3b2843900e2 0x94007802d0802 0x8400385190306 0xb613d80d4804b)) (q (w 0x9404a809f0401 0x940d64033800e 0xf3418981ba80e3 0x1c4007886f03e6) (w 0x17dc04a8007093a 0x25400381af0066 0xb60c48007005a 0x840b888130fad))))))) (q (q (q (q (q (q (w 0xb400a800f1102 0x129462a402d800e 0x1c48d802c8067 0x845ad8025001e) (w 0xce40844007801e 0x860038008801f 0xccc076402598ca 0xc341a1842b14da)) (q (w 0x1ac0db402d800e 0x256016879880e3 0xb4436409f8042 0x352016c09f04fa) (w 0x2dc016879d04fa 0x1dba012c021004a 0xdc09d830d0d9a 0xca445d402d800e))) (q (q (w 0x960128007013f 0xb6012802d1179 0x1c20588551589 0xb409d803701db) (w 0x1e72012c007004a 0x1442016c00701fe 0x7a412140ff8c9e 0xc34536891d087a)) (q (w 0x2cf441e4103800e 0xe2c33c80f510aa 0x13cc3c881cd037e 0x241b587a881eb) (w 0x183407a4105800e 0x3d6003813b004a 0x40e3cf81030f31 0x1e7407a850306d6)))) (q (q (q (w 0x9401087a9012a 0x10e1e98042812b 0x1c1465f81750f11 0x1e742f48c270e86) (w 0x140c0818109802a 0x843d487ad01ea 0x93c17a4095812a 0x40e003849481eb)) (q (w 0x1461c2805106ad 0x27a07ac00701e9 0x256003809504fa 0x162204fc0210f25) (w 0x284c10a81b300a2 0x18341868a6d02fe 0x1c09d80f5004a 0x112012c09510da))) (q (q (w 0x17cc42a82e1054a 0x112028c0070be2 0xa4c15281d900d6 0x3d443d816d00a2) (w 0x1c012813b006e 0x5b4033800a804b 0x1c00487ac808b 0x1c004879c80cf)) (q (w 0xa5423a8a98812b 0x309c2818a6509e6 0x943cd87d50bee 0x29b41208767077a) (w 0x22a07ac0070276 0x8540b681b70362 0x93c12681a70a12 0x3d420582610c9e))))) (q (q (q (q (w 0x1e64003813b14da 0x94010801700ce 0x3d400487a881eb 0x6cc07f4009800e) (w 0x1c09d80390416 0x3fe13e800881eb 0x93401c80f500e1 0xabc048826100c6)) (q (w 0x1c60038a6d0276 0x1ad417d82111235 0xef403887b7141e 0x4ec53682410ee2) (w 0x3fc437800910da 0x24f2048c007004a 0x3d600382690c9e 0xa5420586171225))) (q (q (w 0x6fc28b864f0ae2 0x267c49a88ab05f6 0x9043c08c530dfe 0x9446680710f92) (w 0x240038a6d0276 0x2604888bb0122 0x3d201ac03504d1 0xdc07a4091852a)) (q (w 0x51a07ac0070276 0xd207fc009004a 0x4ec01b8007004a 0xf540fc4035800e) (w 0x2a8452583251602 0x1d743af8a4f133e 0x17dc5a4849d1252 0x3043d6806f079a)))) (q (q (q (w 0x13dc2a98b0f0dbe 0x71401080fb0bce 0x1c050800901fe 0x306037809a8143) (w 0x8ac58783a91181 0xbc01280cd11a2 0x299207dc025115a 0x90414a8779077a)) (q (w 0x4ec55385f701ea 0x1c58780c1006e 0x1e144cf806481ff 0x23843e68241159a) (w 0x4ec03886df00cb 0x28407d8b0f006e 0x1f120a3c0070012 0x2cdc14a82af160a))) (q (q (w 0x51c2fb80ff01ea 0xbc0128b0f0182 0x1c00480a101f6 0x5c600382ae828f) (w 0x54434183d10261 0x1eec4ec86990172 0x4542a68a65116e 0x1d444d987570d0a)) (q (w 0x7c24b85f70c26 0x252460b838d0a5a 0x22f42fb86130e96 0x13dc2c6817101da) (w 0x4ec01a829501f6 0x22fa00fc007006e 0x51c45a801f019a 0x2840028009005e)))))) (q (q (q (q (q (w 0xd60738ac6803f 0x33444080ff10d9 0x94437802f10ee 0x982004c009003e) (w 0x1c132401f800e 0x2e600382628143 0x37a073c00704d1 0x1c06740df800e)) (q (w 0x38600380e0819f 0x682076c007049d 0x1c12640fb800e 0x4c6003840a81ff) (w 0x193a0a3c00703b1 0x1c35b4151800e 0x5fe003871a82f3 0x10da0c1c0070e45))) (q (q (w 0x1c3944189800e 0x6860038804831f 0x20b20d3c007102d 0x1c41e41ad800e) (w 0x6ce0038854835f 0x21820ddc00710b1 0x1c18c41c3800e 0x7360038842838f)) (q (w 0xa1a0e7c0070a11 0x1c15d41d1800e 0x766003850e83af 0x223a0f1c00709fd) (w 0x1c00041e9800e 0x7ae00384b88003 0x1f520f8c00709f9 0x1c2a041f3800e)))) (q (q (q (w 0x7e600382b083ef 0xffa0fdc0070e59 0x1c0654201800e 0x50600381408197) (w 0x83a0fac00703e9 0x1c0df420d800e 0x4ee003813a837f 0x5720a9c00702a5)) (q (w 0x1c006415d800e 0x1860038060801b 0x6a06dc00701b5 0x1c02d401b800e) (w 0x1de003807680b7 0x5aa0f0c00703c1 0x1c07c416b800e 0x1e003811681f3))) (q (q (w 0x1dc53688230089 0x18c1ad40458276 0x6cc28e86cc80ef 0x83e0488612822f) (w 0x43205cc1710171 0x2c3c47542118012 0x29b40e780e48427 0x8420e7c02500e2)) (q (w 0x24109821184fa 0x432109c0091162 0x71c071421784fa 0xdc09d802508a6) (w 0x50c14a80f48433 0x23ac10c80710f82 0x234c04188c30422 0x15ac37d85f7021a))))) (q (q (q (q (w 0x20e01282130012 0x3d6041802b03e5 0x15c414a81510a21 0x6ba108c60f0c26) (w 0x2c0df851109c6 0x14843c48bad09de 0x305c13582c70926 0x1d2c5118949127e)) (q (w 0x183409d85030422 0x3d453684310bee 0x20c02287a30b1a 0x6bc09387a8835f) (w 0x23a2022c083008a 0x1ce44a4893f058e 0x29bc01087a30bd2 0x11602280f50012))) (q (q (w 0x114093c0210f51 0x5aa022c083023e 0x3d430680450022 0x9f4041862b004a) (w 0x3d60158912808b 0xb5420f83470d99 0x2c1808215177e 0xb1c24987ed0fee)) (q (w 0x3d4218893f182e 0x47c480813b14da 0x8420d7c0450106 0x17dc0d7875d126a) (w 0x4ec536804501ea 0x3d20d7c083023e 0x3d6041811f008a 0x47c0d780451175)))) (q (q (q (w 0x18340b540458106 0x94022801101ea 0x244a022c0830c56 0x4f445e40f58a8e) (w 0x94010879a827b 0x6be57b890082d7 0x1b340d986550a39 0x112407185f30b8e)) (q (w 0x9445688cd14da 0x171c08b41bf8276 0x38e536813b01c6 0x45e37d80c112d5) (w 0x2372071c44901c5 0x9f446e40c7818e 0x2740b5402d805a 0x50a0b5c02d024e))) (q (q (w 0x1c42fb82350122 0x6fc45d811714da 0x94016816b04fa 0x196c3b440918276) (w 0x5ae0718143838e 0xdc0df81170c1a 0x9409d80910bce 0x50a022c0450106)) (q (w 0x5944664083806e 0x30e06188ea8123 0x27600b809d11dd 0x19e00b827d00cd) (w 0x45e0128045024e 0x1a942e683090a25 0x1c4247812103de 0x94218801914da)))))))) (q (q (q (q (q (q (q (w 0x194c25e85e30276 0x19c48a802b1176 0x114004802d0186 0x51c073402b804a) (w 0xe4005806b0222 0x15445d8a6d000e 0x3cc0be8ccf0cfe 0x6d44758117022a)) (q (w 0x24401583cd013a 0x4ec0228009004a 0x11406688ee800f 0x5aa015c009000e) (w 0xac08f8291064e 0x9409d8007006e 0xae04f8007808a 0x73a016c5f7041d))) (q (q (w 0x39c00f815101da 0x21bc016887f0262 0x29b409d8025000e 0x246c2f4873b126a) (w 0x2c400b81150022 0x21cc08f887d0802 0x94003802b0012 0x44003886c8023)) (q (w 0x4ec07180828023 0xde443e8bfb10e6 0x1c00480250022 0x288c4a481e4800f) (w 0x461608bde8013 0x6842158bad02d9 0x7c049842c803f 0x10ac19c80cf03d6)))) (q (q (q (w 0x36400f4025801e 0x3e0078339019e 0xae06780e102d9 0x2cca016c01b036d) (w 0x1e2425282c71416 0x75c04f81f302de 0x282a01bc0070042 0x1392022c0070042)) (q (w 0x4d2033c0070262 0x6c03383f51316 0x107c57481a70366 0x7a412282150502) (w 0x1ca035c1a10262 0x119426781b7075e 0x19e03386030c0a 0x1c60d2801b14e9))) (q (q (w 0x69c1fa805d030d 0x5b41eb802117fa 0x3c09881e90342 0x6ac11981b680e7) (w 0x1fcc0ae80e701fe 0xe941d7835b06aa 0x3c033813500e6 0x1340388049048a)) (q (w 0x8540d0816d00d6 0x126003813103d2 0x1e2425280451891 0x36c07340458042) (w 0x7ac033c16d009b 0x943cc406b83d2 0x9601081f3008a 0x124c3d1851b0339))))) (q (q (q (q (w 0x7a4035801f0216 0x1a8200fc00707ae 0x7ac0b6835101da 0x146c592404587ae) (w 0x7c02282950216 0x18341eb81a10856 0x28e43c48799000e 0xdc01285f7013e)) (q (w 0x11a200fc0210f36 0x9643a87d70066 0xd42019c00704fa 0x3b40678b7b027e) (w 0x5b4070804c806f 0x13613e801e808b 0x13443f800f10d9 0x19a019c01f0066))) (q (q (w 0xcc052404d8196 0x3a40b64033803e 0x21b42c581e90342 0x30e414a853d0d96) (w 0x1f5c2528c011892 0x19e00385f704fa 0x42c24986cb1891 0x5b2038c007175a)) (q (w 0x6842158071006e 0x9f443683d70c1a 0xcc052806702de 0x37c05c401f803e) (w 0xde0f480448067 0x7e010801f03b9 0x162c0ae85d51969 0x14f428d80ab03e6)))) (q (q (q (w 0x31244938b7f0392 0x1c16384a50042 0x6e2022c0210f32 0x3a4040858b0b6a) (w 0x5d4613406799a2 0x282c01080450f12 0x7e0038021003e 0x7a022c06300cd)) (q (w 0x1c012401f84fa 0x314c0ba8770804b 0x21d423487430e0a 0x7e003801f004a) (w 0x6e400d80db0265 0x62407240258072 0x8407f80f702ba 0x334401240678262))) (q (q (w 0x8400f8088804b 0x25200fc01f10e6 0x7c438801f04fa 0xa8414c8668803f) (w 0x1ce02b811880e3 0x2b7c3c0829d0ea9 0x17dc47b804b02ea 0x7c00388eb1226)) (q (w 0x4c416e82f08097 0x5ec3c04083800e 0x2cc2049c3690113 0xbf41b0816f007e) (w 0x2bc4cf894907ca 0x136461786ff0dfa 0x843d489071142 0x75c43e88f7119a)))))) (q (q (q (q (q (w 0x4c40e6804d0076 0xfe00385fd0b76 0xfc04ec4a519c5 0xfe025801f11d6) (w 0x18c43b187050125 0x23ac049cce3058e 0x23ac01f809d10fa 0x17d451c403f803e)) (q (w 0xce40248b670106 0x21f4475862b0856 0x3022024c8bb0fda 0x124466887d058e) (w 0x1ea447587ed094a 0x22ea024c7c90042 0x9b4039400f801e 0x267c3c083ed0d36))) (q (q (w 0x1bfc2c981750d02 0x302426c83970e12 0x23dc01087a9120e 0x944804073800e) (w 0x24ac3618197004b 0x1bfc5d28c53180e 0x228436e899f1446 0x1c25088f7120e)) (q (w 0x65c02a80248107 0x1bf43408a230232 0x843d488f70e12 0x5d43c04025800e) (w 0x301c361802518a6 0xfb434d82fd01e2 0x241c45080831156 0x21447b80210f52)))) (q (q (q (w 0x1c43e80730942 0x23340338ccf1176 0x23744758049001e 0xfc3e4804b0042) (w 0x1c43a400f803e 0x22dc0e988bc803f 0x14003802f1166 0x374458800f01ba)) (q (w 0x2b41b94025801e 0xbc45a816f0fba 0x8e415e8008807f 0x29ec37e82e7046e) (w 0x19c1de8c53010a 0xe5c3ee8abb0942 0x163401f89d901ae 0x22dc45a886d115a))) (q (q (w 0x195c0988021005e 0x311c562853d027a 0x177c06e80250c1a 0xcdc04d4009801e) (w 0x23542f380c71116 0x24469800711b2 0x68c3d44009801e 0x960fb8912801f)) (q (w 0xe7a01fc0d510f9 0x30e415b82850542 0x1ecc531893b16fe 0x15fa024c5f7093a) (w 0xdec34e828f113e 0x158c5d88c210ade 0x24c44a487050446 0xe6459983e9126a))))) (q (q (q (q (w 0x151439d87390e86 0x183424e89a508d2 0x21f400385730bee 0x19e29f81588097) (w 0x17cc02f805b0f31 0x16e1f185e712ca 0xea2039c1a90371 0x162c1d440838b1a)) (q (w 0x240445d8cd101d2 0x2dc09880370106 0x10040078025007e 0x16a007c0210012) (w 0xd6a01fc1f30cae 0x17c40f831f0316 0xf445e878300ce 0x1c24e8a9311f2))) (q (q (w 0x1dbc6148aba807b 0xf4098865702f2 0x12741af86fd1526 0xf6003803f01e6) (w 0x4c432b81790259 0x1c017803d1206 0x5e43b7886c807b 0x1c43f81310cae)) (q (w 0x3e004800f007a 0x1ea407c85450209 0x1f2201ec0070042 0x241c47b80490126) (w 0x3cc2fb849d04fa 0x14004800f007a 0x12c00f403f800e 0x2401e803f0093)))) (q (q (q (w 0x1dc01b403d801e 0xa5418f83b500be 0x25c64489650f32 0x7142b982a90a7e) (w 0x17dc1f1849d01f2 0x136201fc0070bce 0x1274478835f0dfa 0x8ea025c007005e)) (q (w 0x1d2c1de882903fa 0x6341af8c890516 0x12a02dc2a90a7e 0x3cc2fb849d1886) (w 0x7a01fc021007e 0xfc2fb849d1886 0x3e004800f007a 0x1e6c20081610df5))) (q (q (w 0x2b1200fc02100de 0x195c0bc813700be 0x1bec098801f119a 0x3c004840100de) (w 0x2d240e2401f800e 0x1d2c0dd89490f52 0x1e6c494847f0156 0xf6003802101f2)) (q (w 0x233201fc00706e1 0x12401f816904fa 0x24007801f007a 0x1c55388f0807f) (w 0x232402d88c68093 0x1274079800502d2 0x12602485730bee 0x21dc0048aa7003d))))))) (q (q (q (q (q (q (w 0xf401f802f0092 0x3e004800f003e 0x4c40bc884b0bdd 0x3bc47688eb12b6) (w 0x7e003800f0012 0x3c439800f042d 0x24fc2018456807b 0x25240a682e916b2)) (q (w 0x13c400f85f71446 0xbc472853f0b1a 0x3cc471803d11d6 0x1c004800f021a) (w 0xfe3a5847e807b 0x3c471801f007a 0x7e0078873000e 0x1b201ec5450225))) (q (q (w 0x13c403785f7079a 0xbc472853f0b1a 0x7c461803d11d6 0x1c00788e30012) (w 0x7c461806f007e 0x1c00788e30012 0x3e2004c00f10e6 0x3e003871d000e)) (q (w 0x2f140ff82210fd1 0x134c0548024803f 0x843c440258802 0xfe0108786807b) (w 0x3d2024c0210f49 0x12e2698025024a 0x16e00381e711f1 0x19e330868b01f5)))) (q (q (q (w 0x18e2036c58d1021 0x7c4fc84bb001a 0xcc40948149042a 0x18ac2f28cd10326) (w 0x49a03bc0090862 0x23da041c00915ee 0x602049c00715ee 0x1cac04bc4d50a5a)) (q (w 0xe643868a231292 0x17dc39d87390e82 0x14fc278858d0ae6 0x1cac1cd80968137) (w 0x1d4c51189490e1e 0x11fc506874b0ea2 0x13c42c68af7120e 0x25e00480930a7e))) (q (q (w 0x7e00f84930981 0x64c09481490fda 0x21f4049843119a2 0x782049c00915ee) (w 0x86c2fa889b0ae2 0x1d640088041018a 0x134c2c684f100da 0x4600486590a8a)) (q (w 0x4443b80770279 0x1c3451189490e56 0x17a439d87390e82 0x21fc0bb81310fae) (w 0x21e402d854509a6 0x2401080bb04fa 0x3d41c980bc8023 0x4600484d30022))))) (q (q (q (q (w 0x1242a1809b0bd1 0x76a020c01104fa 0x25245d88c210146 0x27d449a857f1446) (w 0x17dc2f4873b0e72 0x13c42a1858d0ae6 0x14008804110f2 0x52400f4041801e)) (q (w 0x64c6688129007a 0x8400880090862 0x8413e87a30f32 0x1eda00fc00f0082) (w 0x65414a8171016a 0x84008800900ee 0x21dc04f800f0a8a 0x7c4368041003e))) (q (q (w 0x6bc04988ba803f 0x45457b887d012e 0x24008801f0106 0x4447f80948023) (w 0x23743d788ae803f 0x460048011003e 0x179c00880250011 0x1e5c008401f8a62)) (q (w 0x151400f85e8804b 0x121408e401f801e 0x134c03780f5017a 0xf600f80110012) (w 0x106269802512e9 0x9c451185bf0d9d 0xaa438b874b0ea2 0xf202dcbb114ce)))) (q (q (q (w 0x2447b887d0082 0x4200fc007003e 0x14fc2c685f700b6 0x1c459404189e2) (w 0xb9c12f870a80b7 0x6cc0cd81ab0d62 0x16c2b98041052a 0x1ebc32d8a9715e6)) (q (w 0x7c004843f007a 0x23c401280be8083 0x7c017803d0082 0x21b2020c0070012) (w 0x7c00480410f5e 0x5dc01287dc8083 0x243d7800900b6 0x13c64c4025807a))) (q (q (w 0x94437809f10ee 0xf400f802f0082 0x26008800909a6 0x243ce80150f59) (w 0x7e239818e8023 0xfe41a880ed0605 0x7a012c02b02da 0x15f437f401f9066)) (q (w 0x5cc0a2403d974a 0x1804312853906c6 0x6c403940418c92 0x6c06d81b702da) (w 0x6da027c0ff01da 0x22c01c81b10416 0x3fc02780e70016 0x55a005c02f03e2)))))) (q (q (q (q (q (w 0x1ac201cc11b1336 0x15cc3ed811b02ce 0x1eb45358914809f 0x4202dc0090042) (w 0x2401080b104fa 0x8450581088023 0x37c0dd406d800e 0x1a4c01380fa80df)) (q (w 0x1bd415185bd114e 0x1bc13e88790f6e 0x1cec3a189350e0a 0x3c2a284690ae6) (w 0x4405b81f700da 0x14048805b002a 0x41c1aa406d8012 0xdc10a824500ea))) (q (q (w 0xbec14a81e307ee 0xf5c49a82a30c2e 0x15cc0d085e30856 0x23dc02d817f1226) (w 0x56c0ef4073800e 0x94358808500c6 0xf5c27a890103ea 0x6842f1842b003e)) (q (w 0x16c0bf89130ae6 0xaa03bc00711ee 0xcc45bc835101a2 0x7c1eb8cd1135e) (w 0x72c58b40838856 0x16c46108bbb0b7a 0x1c643a987ed0b4a 0x1c4421280750dfe)))) (q (q (q (w 0x1dc01284f100e6 0x20c27a8901008e 0x68448987c90ae6 0x5fc00f842b0bc6) (w 0x241c269805b07ae 0x61a00fc00711ee 0x1fcc540805d05a6 0x2e5401b817907e2)) (q (w 0x4c40fc81530306 0x16c4cc8913035a 0x240038127022a 0x1c34511804e804b) (w 0x334437f86fd1202 0x6c43c081b90192 0x2140db856502f6 0xdc00d834d042a))) (q (q (w 0x40c3f680ed01fe 0x241c0b7803302e2 0x22ec0128573024e 0x1c47b809109a6) (w 0x408c405d8012 0x2a9429a8681046e 0x2c5401d80ab0e12 0x1a4c01b80e70dea)) (q (w 0x3ec03382950d16 0x16f430b80270336 0x24d415188a71776 0x1fb2000c5730aca) (w 0x32fc3c0806782ea 0xee42d9407398a6 0x204176858b0372 0xdc01d806301d2))))) (q (q (q (q (w 0x16ec208829502ae 0x185c29e853f008e 0x4498872b15be 0x1bfc37e8703126a) (w 0x1743e4856500e6 0x237407980250ae6 0x49c43e88bb003e 0x244036890711ee)) (q (w 0x2400384d3000a 0x174400d808c803f 0x9601981710206 0x50201bcadb0219) (w 0x6ea02ec9350b7a 0x1bc471406d8156 0x54561817d03ee 0xda037c00700b6))) (q (q (w 0x12c0594037803e 0xcd45f580448097 0x8040ec816d042a 0xeec1bf404599a2) (w 0x17203ac57900fa 0x9da03bc4f10b62 0x17435e81bd0586 0x15cc03b87210d5e)) (q (w 0x166c4224077926a 0x17840ea84e115be 0x14c1f7808e80fb 0x14e0408335014e) (w 0x8040ec821502da 0x1dc3d18cd100fa 0x1e6421e8049126a 0x306416b407d96de)))) (q (q (q (w 0xbec1bb83f70ed6 0x20e21e87db009e 0x1dac17d894107ed 0x1a742c5837700ea) (w 0x1d4c2de8bbb0202 0x10f404187110e1e 0x116c3aa40838236 0x17e409784a915be)) (q (w 0x20c0b6408587a6 0x20e21e820103b2 0x7c407380ff0059 0x18c19783550fe6) (w 0x7544e1814700d6 0x16c4042808309d6 0x1242a2865309e2 0x1e6421e81850ece))) (q (q (w 0x87a016c0070042 0x754270859b065a 0xb43d18cd1008a 0x43c03e87190e4e) (w 0xfc21e817711d2 0x8400a80050f32 0x4400785450ca6 0x16da016c27d030a)) (q (w 0x13c1dd805d1792 0xfe38680430ae6 0x11427580eb0545 0x15401f887719a2) (w 0x1b4511872b0232 0x1cec39c87410d02 0x17a43ca8c990e8a 0x21b43db8771087a))))))))) (q (q (q (q (q (q (w 0x15140168879013e 0x6140258011001e 0x7c048806f006e 0x3e004805b002a) (w 0x20c2758b911325 0x23dc48382fb010a 0x22ec00988dd087a 0x2439387190122)) (q (w 0x4ac0a74011800e 0xd84150807b0ab6 0x1d42ff80158d3a 0x1c4438786850ea6) (w 0x241c00887db0e2a 0x46c042803b0ae6 0x22ec00988dd0e32 0x2400388f70122))) (q (q (w 0x1f6c17f804e8023 0x1d40cf869c805b 0x81a014c0790052 0x9c34e82a10472) (w 0x1d4c2ff802905fe 0xb438a87110e1e 0x16c4008807900b2 0x13c403b87190236)) (q (w 0x1e042b98907000a 0x194c0bb8b6f030a 0xac03180ab10fa 0x21409381150382) (w 0x22ec4ba801311ba 0x16c0be87c90122 0x23dc00f88eb017a 0x460048007001e)))) (q (q (q (w 0x9e0318cd100a5 0x8dc16180870005 0xe2d881bd0b22 0x9c48080470021) (w 0x5dc0e0810f0056 0x45404888bb0026 0x7c4758127030a 0x3e004800f00b6)) (q (w 0xd8c1208cd1045d 0x57c00d8a51030e 0x2e2c0fc82f10b4a 0x4c430081530306) (w 0x4544cc8913171a 0x3c1f18017024e 0x24003805b0bc6 0x6dc09c804c8023))) (q (q (w 0x32d429b859d0102 0x6c48089850662 0x34073853d0a7e 0x16ec1f380ab03f6) (w 0x267c49a8adf0bea 0x5c400885e311ee 0x16c00783e3002e 0x314c044400d800e)) (q (w 0x5c475800d0dfe 0x3602d800f07c6 0x267c49a819907cd 0x1fc10186b08027) (w 0x1e9c3a880230e1e 0x16c403886170b4e 0x15cc55a8a2309e2 0x2f9418e401b8cf6))))) (q (q (q (q (w 0x36c018808100d2 0x334412081b906ae 0x3c1f183490662 0x14fc00d401f800e) (w 0x58c0f6801f1202 0xed401e88a1120e 0x314c495878109be 0x45466780130dfe)) (q (w 0x23ac008812711ee 0x3c1f180170f92 0x1e04033800700b6 0x333c00986ff18a6) (w 0x45447b8011001a 0x5c09388eb10fa 0x1c007805b07c6 0x16c1f180171176))) (q (q (w 0x2684039400d801e 0x1fb40b78ccf128a 0x23ac00688dd0d52 0xf8c00b8127022a) (w 0x1852006c05b001e 0x28414a819b0cbe 0x2d7c5fe809900c2 0x24042e785d10bea)) (q (w 0x10c42478019081a 0x45425e85e302ee 0x5f40928653024e 0x3405e88f70ae6) (w 0x16c00783e3002e 0x82400a4011800e 0x56278853f0006 0x5417682fd00e9)))) (q (q (q (w 0x12a425787d30bfe 0x1a1449887110eaa 0x26cc02c80570fda 0x1b9c36e86e31422) (w 0x2b3433f897302ee 0x4446e83cd01e6 0x333c43e88a1120e 0x49c0c28781022a)) (q (w 0x23dc2b9817d0f92 0xf8c00b800d017a 0x22ec003805b001e 0x16c00783e3002e) (w 0x7441028616801b 0x28442d887110eaa 0x2ad44a28a230dc6 0x3e2b9853f09e2))) (q (q (w 0x110c10680510055 0x1b7c46881230ede 0x46004800d00be 0x2c37f8c530f09) (w 0x70c055821503f6 0x14fc0a58171001e 0x304470803511f6 0x1b7c44080dd0022)) (q (w 0x1c004800d00be 0x1940cd83668017 0x14fc0aa802119b2 0x15cc47083cd006a) (w 0x30402f86df11f6 0x2400680dd0022 0x1b7c477800b000e 0x2e004800d00be)))))) (q (q (q (q (w 0x7e2007c009117e 0x34513818307e2 0x3fc0124011800e 0x3432885db0066) (w 0x1c00588b2802f 0x1bfc65f8abe8033 0x22f43dd80f30002 0x1e6445888af116e)) (q (w 0x14f4005802110da 0x340c880050dbe 0x6400780170022 0x7e40af80408003) (w 0x3400781310306 0x44564011800e 0x4c37f40018016 0x2aec0b78c5313b2))) (q (q (w 0x22f445980210fba 0x22c400083e30022 0x74200bc0070016 0x2a9437f8a69126a) (w 0x1dd4564800318a6 0x1b7c29e814b02f6 0x22d42788a9f10da 0x22f4459800d005e)) (q (w 0x3c00083e30022 0x1c00588b1002e 0xd84629801a8007 0x4c25184990dfe) (w 0xc4ec87bb0db6 0x22f454f8017007a 0x22c445a88b3116e 0x2c010802f10da)))) (q (q (w 0x1400686df0a7a 0x3c00083e30022 0x12a400a4001800e 0x25cc3428711003a) (w 0x3f401c867f0496 0xf3437386dd0dc6 0x22b44ec87bb159a 0x159c3ba87dd01a6)) (q (w 0xd2c0be84f10ae6 0x14fc513818502ee 0x4f445988b71106 0x22fc3cc88af116a) (w 0x2bdc2698021005e 0x1c00680010f5e 0x12 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h20 h28 h36 h44 h46 h56 h58 h59 h64 h80 h91 h96 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722680 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3991,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1081 21),Z2170,(R u121 Z3132 121)⟩,⟨⟨(R Z297 u69 69),(R Z4064 u91 91),(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R u28 (R Z1415 u20 20) 28) u32 32),Z2372,Z3439⟩,⟨⟨Z542,Z4151,Z542,Z542⟩,Z1732,(R Z2566 u58 58),Z3760⟩,⟨(R u80 Z821 80),(R u101 Z1932 101),Z2796,Z3915⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4008,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1142 21),Z2219,(R Z3205 u122 122)⟩,⟨⟨(R u65 Z443 65),Z4097,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1520,Z2390,Z3534⟩,⟨(R u80 Z602 80),Z1782,(R Z2616 u59 59),Z3792⟩,⟨(R Z904 u20 20),Z1983,(R Z2853 u120 120),Z3932⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4027 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z1219 96),Z2262,Z3260⟩,⟨⟨Z478,Z4114,Z478,Z478⟩,Z1569,Z2416,Z3632⟩,⟨(R Z665 u69 69),Z1814,Z2649,Z3862⟩,⟨(R Z957 u20 20),Z2044,(R u57 Z2928 57),Z3952⟩⟩,⟨⟨⟨Z176,Z4045,Z176,Z176⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2311 101),Z3319⟩,⟨⟨Z505,Z4132,Z505,Z505⟩,(R u96 Z1647 96),(R u80 Z2465 80),Z3710⟩,⟨(R u80 Z713 80),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2710 21) 37),Z3884⟩,⟨(R Z1040 u92 92),(R u121 Z2109 121),(R u121 Z3036 121),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3995,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1103 85),(R (R Z2194 u44 44) u59 59),(R u121 Z3144 121)⟩,⟨⟨Z309,Z4082,Z309,Z309⟩,(R u85 Z1481 85),Z2377,Z3467⟩,⟨⟨Z551,Z4157,Z551,Z551⟩,Z1750,Z2580,Z3764⟩,⟨Z830,(R u101 Z1936 101),(R Z2803 u120 120),Z3919⟩⟩,⟨⟨⟨Z61,Z4014,Z61,Z61⟩,(R u85 Z1159 85),Z2250,(R Z3210 u122 122)⟩,⟨⟨Z455,Z4101,Z455,Z455⟩,Z1532,Z2395,Z3569⟩,⟨Z618,(R Z1788 u36 36),Z2627,Z3828⟩,⟨Z923,(R u101 Z1995 101),(R u56 Z2862 56),Z3937⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4032 u20 20),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u57 Z1239 57),Z2266,Z3291⟩,⟨⟨Z489,Z4118,Z489,Z489⟩,Z1573,Z2426,Z3645⟩,⟨(R Z670 u69 69),Z1851,Z2676,Z3868⟩,⟨Z981,(R Z2061 u120 120),(R u121 Z2937 121),Z3958⟩⟩,⟨⟨⟨Z182,(R Z4051 u91 91),Z182,Z182⟩,(R (R Z1340 u92 92) u122 122),(R u101 Z2322 101),Z3327⟩,⟨⟨Z511,Z4136,Z511,Z511⟩,Z1659,(R u80 Z2474 80),Z3716⟩,⟨(R u80 Z751 80),(R u101 Z1892 101),(R u101 (R u85 Z2736 85) 101),Z3897⟩,⟨(R u85 Z1061 85),(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3999,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1108 85),Z2203,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z352 u69 69),Z4086,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1493 85),Z2381,Z3495⟩,⟨⟨(R Z563 u91 91),Z4161,(R Z563 u91 91),(R Z563 u91 91)⟩,Z1754,(R Z2589 u122 122),Z3780⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1940 101),(R u56 Z2813 56),Z3923⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4018 u20 20) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1171 85),Z2254,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z466,(R Z4105 u36 36),Z466,Z466⟩,(R u96 Z1539 96),Z2401,Z3582⟩,⟨(R Z644 u5 5),Z1799,Z2641,Z3835⟩,⟨Z927,(R u101 Z1999 101),(R (R u56 Z2881 56) u64 64),Z3941⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4037,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1280 121),Z2270,(R u96 Z3297 96)⟩,⟨⟨Z497,Z4123,Z497,Z497⟩,(R u96 Z1588 96),Z2434,Z3665⟩,⟨(R (R Z694 u16 16) u46 46),Z1860,Z2683,Z3876⟩,⟨Z1018,(R u57 Z2074 57),(R u121 Z2941 121),Z3962⟩⟩,⟨⟨⟨Z187,(R Z4055 u91 91),Z187,Z187⟩,Z1352,Z2361,Z3337⟩,⟨⟨Z520,Z4141,Z520,Z520⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2490 57),Z3722⟩,⟨(R u96 (R u80 Z809 80) 96),(R u101 Z1898 101),Z2753,(R Z3902 u91 91)⟩,⟨(R u85 Z1068 85),Z2156,(R (R Z3102 u92 92) u122 122),Z3980⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4003,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1129,Z2214,Z3193⟩,⟨⟨(R u65 Z434 65),Z4090,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1510,Z2386,Z3519⟩,⟨(R (R Z587 u16 16) u44 44),Z1760,Z2594,Z3786⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1960 37),Z2824,(R Z3928 u36 36)⟩⟩,⟨⟨⟨Z87,(R Z4023 u20 20),Z87,Z87⟩,(R u56 Z1198 56),Z2258,Z3255⟩,⟨⟨Z474,(R Z4109 u36 36),Z474,Z474⟩,Z1544,Z2411,Z3598⟩,⟨Z650,Z1809,Z2645,Z3858⟩,⟨Z934,(R u56 Z2025 56),(R u57 Z2923 57),Z3947⟩⟩,⟨⟨⟨Z152,Z4041,Z152,Z152⟩,Z1305,(R u37 Z2294 37),(R u96 Z3306 96)⟩,⟨⟨Z501,Z4127,Z501,Z501⟩,(R u96 (R u80 Z1635 80) 96),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3674⟩,⟨(R u80 Z700 80),Z1868,Z2693,Z3880⟩,⟨Z1034,(R u121 Z2096 121),(R (R u121 Z2945 121) u122 122),Z3967⟩⟩,⟨⟨⟨Z258,(R Z4059 u91 91),Z258,Z258⟩,(R u28 Z1397 28),Z2367,Z3352⟩,⟨⟨Z530,Z4146,Z530,Z530⟩,(R u101 (R u65 Z1704 65) 101),(R Z2562 u58 58),Z3752⟩,⟨(R u96 (R u80 Z815 80) 96),(R u37 Z1906 37),(R u56 Z2767 56),Z3908⟩,⟨Z1076,(R Z2166 u122 122),(R u57 Z3111 57),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3992,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1082 21),Z2181,(R u121 Z3137 121)⟩,⟨⟨(R Z298 u69 69),(R Z4079 u36 36),(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R u28 (R Z1420 u20 20) 28) u32 32),Z2373,Z3446⟩,⟨⟨Z543,Z4152,Z543,Z543⟩,(R Z1734 u36 36),(R Z2567 u58 58),Z3761⟩,⟨(R u96 (R u80 Z822 80) 96),(R u101 Z1933 101),Z2797,Z3916⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4011,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1144 21),Z2220,(R Z3206 u122 122)⟩,⟨⟨(R u65 Z446 65),Z4098,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1521 u32 32),Z2391,Z3539⟩,⟨(R u80 Z604 80),Z1783,(R Z2618 u59 59),Z3823⟩,⟨(R Z906 u20 20),(R u101 Z1985 101),(R Z2855 u120 120),Z3933⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4028 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 Z1225 96),Z2263,Z3261⟩,⟨⟨Z479,Z4115,Z479,Z479⟩,Z1570,Z2420,Z3635⟩,⟨(R Z666 u69 69),Z1817,(R u56 Z2652 56),Z3863⟩,⟨Z968,Z2048,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3953⟩⟩,⟨⟨⟨Z177,Z4047,Z177,Z177⟩,(R (R Z1337 u92 92) u122 122),(R u101 Z2313 101),Z3321⟩,⟨⟨Z506,Z4133,Z506,Z506⟩,(R u96 (R u80 Z1648 80) 96),(R u80 Z2468 80),Z3712⟩,⟨Z724,(R u101 Z1889 101),(R u37 (R u21 Z2716 21) 37),Z3885⟩,⟨(R Z1041 u92 92),Z2117,(R u121 Z3037 121),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3996,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1104 85),(R (R Z2195 u44 44) u59 59),Z3155⟩,⟨⟨Z343,Z4083,Z343,Z343⟩,(R u85 Z1482 85),Z2378,Z3488⟩,⟨⟨Z556,Z4158,Z556,Z556⟩,Z1751,Z2583,Z3775⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1937 101),Z2806,Z3920⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4015,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1166 85),Z2251,Z3211⟩,⟨⟨Z459,Z4102,Z459,Z459⟩,Z1533,Z2398,Z3570⟩,⟨Z619,Z1796,Z2630,Z3829⟩,⟨Z924,(R u101 Z1996 101),(R u56 Z2865 56),Z3938⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4033 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 Z1248 57),Z2267,Z3293⟩,⟨⟨Z491,Z4119,Z491,Z491⟩,(R Z1574 u32 32),Z2427,Z3651⟩,⟨Z671,Z1853,Z2677,Z3873⟩,⟨(R Z983 u91 91),Z2064,(R u121 Z2938 121),Z3959⟩⟩,⟨⟨⟨Z183,(R Z4052 u91 91),Z183,Z183⟩,(R u28 Z1346 28),Z2325,Z3328⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,(R u37 (R u1 Z1666 1) 37),(R u80 Z2476 80),Z3718⟩,⟨(R u80 Z756 80),(R u101 Z1894 101),(R u101 (R u85 Z2742 85) 101),Z3899⟩,⟨(R u85 Z1062 85),(R (R Z2142 u46 46) u58 58),(R Z3099 u122 122),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4000,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1109 85),Z2207,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R u80 Z396 80),Z4087,(R u80 Z396 80),(R u80 Z396 80)⟩,Z1496,Z2382,Z3496⟩,⟨⟨(R Z564 u91 91),Z4165,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1755,(R Z2591 u122 122),Z3782⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1941 101),(R u56 Z2814 56),(R Z3924 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4020 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1180,Z2255,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z469,(R Z4106 u36 36),Z469,Z469⟩,(R u96 Z1541 96),Z2402,Z3583⟩,⟨Z645,Z1800,Z2642,Z3837⟩,⟨Z929,Z2009,(R (R u56 Z2883 56) u64 64),(R Z3943 u20 20)⟩⟩,⟨⟨⟨Z139,(R Z4038 u36 36),Z139,Z139⟩,Z1288,Z2271,(R u96 Z3300 96)⟩,⟨⟨Z498,Z4124,Z498,Z498⟩,(R u96 Z1589 96),Z2435,Z3666⟩,⟨(R (R Z695 u16 16) u46 46),Z1865,Z2687,Z3877⟩,⟨Z1019,(R u57 Z2076 57),(R u121 Z2942 121),(R Z3963 u20 20)⟩⟩,⟨⟨⟨Z188,(R Z4056 u91 91),Z188,Z188⟩,Z1353,Z2362,Z3338⟩,⟨⟨Z522,Z4142,Z522,Z522⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2516 121),Z3724⟩,⟨(R u80 Z810 80),(R u101 Z1901 101),(R u56 Z2764 56),Z3905⟩,⟨(R u85 Z1069 85),Z2158,(R (R Z3104 u92 92) u122 122),(R Z3981 u20 20)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4004,Z35,Z35⟩,(R u21 Z1130 21),Z2215,Z3199⟩,⟨⟨(R u65 Z437 65),Z4092,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1517,Z2387,Z3521⟩,⟨(R u80 Z592 80),Z1761,Z2600,Z3787⟩,⟨Z883,(R u37 Z1961 37),Z2849,Z3929⟩⟩,⟨⟨⟨Z88,(R Z4024 u20 20),Z88,Z88⟩,(R (R Z1203 u20 20) u32 32),Z2259,Z3257⟩,⟨⟨Z475,(R Z4111 u36 36),Z475,Z475⟩,Z1545,Z2413,Z3611⟩,⟨Z651,Z1811,Z2646,Z3859⟩,⟨Z936,(R u56 Z2027 56),(R u57 Z2924 57),(R Z3949 u36 36)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4042,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R Z1313 u58 58),(R Z2299 u46 46),(R u96 Z3309 96)⟩,⟨⟨Z502,Z4128,Z502,Z502⟩,(R u96 Z1641 96),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3680⟩,⟨(R u80 Z701 80),Z1869,(R Z2694 u120 120),Z3881⟩,⟨(R Z1036 u92 92),(R u121 Z2100 121),(R u121 Z3026 121),Z3968⟩⟩,⟨⟨⟨Z261,(R Z4060 u91 91),Z261,Z261⟩,(R u28 Z1398 28),Z2368,Z3380⟩,⟨⟨Z531,Z4147,Z531,Z531⟩,Z1712,(R Z2563 u58 58),Z3756⟩,⟨(R u96 (R u80 Z817 80) 96),(R u37 Z1908 37),(R u56 Z2768 56),Z3909⟩,⟨(R u21 Z1077 21),(R Z2167 u122 122),(R u57 Z3112 57),(R Z3985 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3993 u36 36),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1085 21),(R (R Z2191 u44 44) u59 59),(R u121 Z3138 121)⟩,⟨⟨Z305,(R Z4080 u36 36),Z305,Z305⟩,(R u21 Z1449 21),Z2374,Z3458⟩,⟨⟨Z545,Z4153,Z545,Z545⟩,(R Z1735 u36 36),Z2577,Z3762⟩,⟨(R u96 (R u80 Z823 80) 96),(R u101 Z1934 101),Z2799,Z3917⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4012,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1154,Z2221,(R Z3207 u122 122)⟩,⟨⟨(R u65 Z449 65),Z4099,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1527 96),Z2392,Z3551⟩,⟨(R u80 Z609 80),Z1785,(R Z2619 u59 59),Z3826⟩,⟨Z920,(R u101 Z1986 101),(R Z2856 u120 120),Z3934⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4029 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1231 u120 120),Z2264,Z3262⟩,⟨⟨Z480,Z4116,Z480,Z480⟩,Z1571,Z2421,Z3641⟩,⟨(R Z668 u69 69),Z1846,(R u56 Z2658 56),Z3864⟩,⟨Z969,Z2055,(R u121 Z2935 121),Z3954⟩⟩,⟨⟨⟨Z180,Z4048,Z180,Z180⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2317 101),Z3322⟩,⟨⟨Z507,Z4134,Z507,Z507⟩,(R u96 (R u80 Z1652 80) 96),(R u80 Z2470 80),Z3713⟩,⟨(R Z747 u16 16),(R u101 Z1890 101),(R u37 (R u21 Z2719 21) 37),Z3886⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u121 Z3039 121),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3997,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1106 85),(R Z2196 u59 59),Z3158⟩,⟨⟨(R Z348 u69 69),Z4084,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1487 85),Z2379,Z3489⟩,⟨⟨(R Z559 u91 91),Z4159,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1752,Z2586,Z3776⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1938 101),(R u56 Z2811 56),Z3921⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4016,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1168 85),Z2252,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z462,(R Z4103 u36 36),Z462,Z462⟩,(R u96 Z1537 96),Z2399,Z3578⟩,⟨Z621,Z1797,Z2636,Z3830⟩,⟨Z925,(R u101 Z1997 101),(R u56 Z2871 56),Z3939⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4034 u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1268 121),Z2268,(R u96 Z3294 96)⟩,⟨⟨Z492,Z4121,Z492,Z492⟩,(R u96 Z1582 96),Z2430,Z3661⟩,⟨Z676,Z1856,Z2681,Z3874⟩,⟨(R Z986 u91 91),(R u57 Z2067 57),(R u121 Z2939 121),Z3960⟩⟩,⟨⟨⟨Z184,(R (R Z4053 u36 36) u91 91),Z184,Z184⟩,(R u28 Z1347 28),Z2356,Z3331⟩,⟨⟨Z518,Z4139,Z518,Z518⟩,(R u37 (R u1 Z1672 1) 37),Z2482,Z3719⟩,⟨(R u80 Z804 80),(R u101 Z1895 101),(R u101 (R u85 Z2745 85) 101),(R Z3900 u20 20)⟩,⟨(R u85 Z1065 85),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z3100 u92 92) u122 122),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4001,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1111 85),Z2209,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u80 Z399 80),Z4088,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1500,Z2383,Z3501⟩,⟨⟨Z565,Z4166,Z565,Z565⟩,Z1757,(R Z2592 u122 122),Z3783⟩,⟨(R u85 (R u65 Z868 65) 85),Z1958,(R u56 Z2815 56),Z3926⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4021 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1182,Z2256,(R Z3237 u59 59)⟩,⟨⟨Z472,(R Z4107 u36 36),Z472,Z472⟩,(R u96 Z1542 96),Z2408,Z3586⟩,⟨Z647,Z1801,Z2643,Z3840⟩,⟨Z930,Z2011,(R (R u56 Z2884 56) u64 64),Z3944⟩⟩,⟨⟨⟨Z141,Z4039,Z141,Z141⟩,(R u28 Z1300 28),Z2272,Z3302⟩,⟨⟨Z499,Z4125,Z499,Z499⟩,Z1595,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3668⟩,⟨(R (R Z697 u16 16) u46 46),Z1866,Z2688,Z3878⟩,⟨Z1028,(R u57 Z2080 57),(R u121 Z2943 121),Z3964⟩⟩,⟨⟨⟨Z190,(R Z4057 u91 91),Z190,Z190⟩,Z1358,Z2365,Z3339⟩,⟨⟨Z525,Z4143,Z525,Z525⟩,(R u101 (R u65 Z1698 65) 101),Z2537,Z3735⟩,⟨(R u96 (R u80 Z811 80) 96),(R u101 (R Z1904 u69 69) 101),(R u56 Z2765 56),(R Z3906 u36 36)⟩,⟨(R u85 Z1073 85),Z2161,Z3105,(R Z3982 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4006,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1133 21),Z2217,Z3200⟩,⟨⟨(R u65 Z440 65),Z4093,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1518,Z2388,Z3524⟩,⟨(R u80 Z596 80),Z1763,Z2601,Z3789⟩,⟨Z901,(R u37 Z1969 37),Z2850,Z3930⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4025 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u96 Z1213 96),Z2260,Z3258⟩,⟨⟨Z476,(R Z4112 u36 36),Z476,Z476⟩,Z1553,Z2414,Z3613⟩,⟨Z656,Z1812,Z2647,Z3860⟩,⟨Z954,(R u56 Z2031 56),(R u57 Z2925 57),Z3950⟩⟩,⟨⟨⟨Z174,Z4043,Z174,Z174⟩,Z1319,(R u101 Z2304 101),Z3317⟩,⟨⟨Z503,Z4130,Z503,Z503⟩,(R u96 (R u80 Z1642 80) 96),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3707⟩,⟨Z707,Z1870,(R Z2696 u120 120),Z3882⟩,⟨(R Z1037 u92 92),(R u121 Z2102 121),(R u121 Z3027 121),(R Z3969 u36 36)⟩⟩,⟨⟨⟨Z262,(R Z4062 u91 91),Z262,Z262⟩,(R u28 Z1404 28),Z2369,Z3412⟩,⟨⟨Z532,Z4148,Z532,Z532⟩,Z1729,Z2564,Z3758⟩,⟨(R u96 (R u80 Z819 80) 96),(R u37 Z1911 37),Z2770,Z3910⟩,⟨(R u21 Z1078 21),(R Z2168 u122 122),(R u57 Z3117 57),(R Z3986 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3994 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1102,(R (R Z2193 u44 44) u59 59),(R u121 Z3143 121)⟩,⟨⟨Z308,Z4081,Z308,Z308⟩,(R u21 Z1456 21),Z2375,Z3460⟩,⟨⟨Z547,Z4156,Z547,Z547⟩,Z1749,Z2579,Z3763⟩,⟨(R u80 Z825 80),(R u101 Z1935 101),(R Z2802 u120 120),Z3918⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4013,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1156 85),Z2222,(R Z3209 u122 122)⟩,⟨⟨(R u65 Z450 65),Z4100,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1530 96),Z2394,Z3566⟩,⟨(R Z615 u92 92),(R Z1787 u36 36),Z2626,Z3827⟩,⟨Z922,(R u101 Z1987 101),(R u56 Z2860 56),Z3935⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4031 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1235,Z2265,Z3263⟩,⟨⟨Z488,Z4117,Z488,Z488⟩,Z1572,Z2425,Z3644⟩,⟨(R Z669 u69 69),Z1848,Z2675,Z3866⟩,⟨Z972,(R Z2060 u120 120),(R u121 Z2936 121),Z3955⟩⟩,⟨⟨⟨Z181,Z4049,Z181,Z181⟩,(R Z1339 u122 122),(R u101 Z2320 101),Z3325⟩,⟨⟨Z508,Z4135,Z508,Z508⟩,(R u96 (R Z1654 u92 92) 96),(R u80 Z2471 80),Z3715⟩,⟨(R Z749 u16 16),(R u101 Z1891 101),(R u37 (R u21 Z2720 21) 37),Z3895⟩,⟨(R u85 Z1060 85),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3052,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3998,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1107 85),Z2197,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z350 u69 69),Z4085,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1490 85),Z2380,Z3491⟩,⟨⟨(R Z561 u91 91),Z4160,(R Z561 u91 91),(R Z561 u91 91)⟩,Z1753,(R Z2588 u122 122),Z3778⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1939 101),(R u56 Z2812 56),(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4017 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1170 85),Z2253,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z463,(R Z4104 u36 36),Z463,Z463⟩,(R u96 Z1538 96),Z2400,Z3579⟩,⟨Z622,Z1798,Z2639,Z3833⟩,⟨Z926,(R u101 Z1998 101),(R (R u56 Z2880 56) u64 64),Z3940⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4036,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 Z1271 121),Z2269,Z3296⟩,⟨⟨Z495,Z4122,Z495,Z495⟩,(R u96 Z1583 96),Z2432,Z3663⟩,⟨(R Z692 u16 16),Z1859,Z2682,Z3875⟩,⟨(R Z988 u91 91),(R u57 Z2070 57),(R u121 Z2940 121),Z3961⟩⟩,⟨⟨⟨Z186,(R Z4054 u91 91),Z186,Z186⟩,(R u28 Z1349 28),Z2358,Z3333⟩,⟨⟨Z519,Z4140,Z519,Z519⟩,(R u37 (R u1 Z1677 1) 37),Z2488,Z3721⟩,⟨(R u96 (R u80 Z806 80) 96),(R u101 Z1896 101),(R u101 (R u85 Z2746 85) 101),Z3901⟩,⟨(R u85 Z1066 85),Z2154,(R (R Z3101 u92 92) u122 122),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4002,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1112 85),Z2211,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z402,Z4089,Z402,Z402⟩,Z1507,Z2385,Z3517⟩,⟨⟨(R u28 Z568 28),Z4167,(R u28 Z568 28),(R u28 Z568 28)⟩,Z1758,(R Z2593 u122 122),Z3784⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1959 37),Z2823,Z3927⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4022 u20 20) u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u56 Z1192 56),Z2257,Z3251⟩,⟨⟨Z473,(R Z4108 u36 36),Z473,Z473⟩,Z1543,Z2409,Z3587⟩,⟨Z648,Z1808,Z2644,Z3854⟩,⟨Z932,(R u56 Z2019 56),(R (R u56 Z2885 56) u64 64),(R Z3945 u91 91)⟩⟩,⟨⟨⟨Z146,Z4040,Z146,Z146⟩,(R u28 Z1302 28),Z2276,(R u96 Z3303 96)⟩,⟨⟨Z500,Z4126,Z500,Z500⟩,(R Z1605 u91 91),(R (R (R Z2457 u16 16) u44 44) u46 46),Z3670⟩,⟨(R u80 Z698 80),Z1867,Z2689,Z3879⟩,⟨Z1031,(R u121 Z2093 121),(R u121 Z2944 121),(R Z3965 u91 91)⟩⟩,⟨⟨⟨Z247,(R Z4058 u91 91),Z247,Z247⟩,(R Z1367 u59 59),Z2366,Z3341⟩,⟨⟨Z528,Z4145,Z528,Z528⟩,(R u101 (R u65 Z1703 65) 101),Z2541,Z3739⟩,⟨(R u96 (R u80 Z813 80) 96),Z1905,(R u56 Z2766 56),Z3907⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2164 u122 122),(R u57 Z3106 57),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4007,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1140 21),Z2218,Z3204⟩,⟨⟨(R u65 Z441 65),Z4094,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1519,Z2389,Z3525⟩,⟨(R u80 Z598 80),Z1765,(R Z2615 u59 59),Z3791⟩,⟨Z902,(R u37 Z1970 37),Z2852,Z3931⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4026 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1214,Z2261,Z3259⟩,⟨⟨Z477,(R Z4113 u36 36),Z477,Z477⟩,Z1566,Z2415,Z3620⟩,⟨Z657,Z1813,(R u56 Z2648 56),Z3861⟩,⟨Z956,Z2042,(R u57 Z2926 57),Z3951⟩⟩,⟨⟨⟨Z175,Z4044,Z175,Z175⟩,Z1322,(R u101 Z2310 101),Z3318⟩,⟨⟨Z504,Z4131,Z504,Z504⟩,(R u96 (R u80 Z1646 80) 96),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3708⟩,⟨(R u80 Z710 80),(R u37 Z1873 37),(R Z2698 u120 120),Z3883⟩,⟨(R Z1039 u92 92),(R u121 Z2106 121),(R u121 Z3028 121),Z3970⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4063 u91 91),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u28 Z1410 28),Z2371,Z3433⟩,⟨⟨Z539,Z4149,Z539,Z539⟩,Z1731,(R Z2565 u58 58),Z3759⟩,⟨(R u96 (R u80 Z820 80) 96),(R Z1931 u46 46),Z2771,Z3913⟩,⟨(R u21 Z1080 21),(R Z2169 u122 122),(R u57 Z3118 57),Z3990⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
