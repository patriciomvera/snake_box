import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2720930 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 106114751766697) (lf 13134568226422339960868) (lf 136349911810076)) (node (lf 44531361898505) (lf 139100905906333) (lf 130857723297968) (lf 125356540198966)) (node (lf 118209782210711) (lf 12175328519692063703106) (lf 3375385) (lf 16643981419)) (node (lf 1351717) (lf 118761685827734) (lf 3309933) (lf 1351717))) (node (node (lf 11074183301) (lf 29140480991253) (lf 1071984270166769830) (lf 139648580960286)) (node (lf 46732801122323) (lf 140200551866551) (lf 2072757) (lf 136352327729216)) (node (lf 118757524668552) (lf 14027432133) (lf 3391797) (lf 118757524668552)) (node (lf 127005338443943) (lf 68725718605909) (lf 3359103) (lf 127005338443943))) (node (node (lf 1122313) (lf 8120623157) (lf 1007723) (lf 1376323)) (node (lf 99516071190661) (lf 565315) (lf 14020088513050138345532) (lf 14227767368)) (node (lf 85837127663781805736230924) (lf 1513254010252525584) (lf 3342667) (lf 85837127663781805736230924)) (node (lf 10994736881380318609442) (lf 1826911) (lf 139647641436176) (lf 10994736881380318609442))) (node (node (lf 42333143965709) (lf 68723839311901) (lf 69826438291503) (lf 12080185396)) (node (lf 47832447049751) (lf 47834058006599) (lf 3195139) (lf 125358687682646)) (node (lf 999903581552459918) (lf 1531270608053633044) (lf 3178845) (lf 999903581552459918)) (node (lf 8707709976289488437388) (lf 140202699579599) (lf 136349643374616) (lf 8707709976289488437388)))) (node (node (node (lf 1204359) (lf 12953460909) (lf 61029808365607) (lf 98966650126366)) (node (lf 936845489248256140) (lf 69823350956063) (lf 1007715) (lf 136351656640566)) (node (lf 7896026202252887867526) (lf 1925325) (lf 3375389) (lf 17046683755)) (node (lf 95119098552453) (lf 14564384921) (lf 3482023) (lf 95119098552453))) (node (node (lf 2617434119) (lf 12685058197) (lf 66527500755017) (lf 12885426211)) (node (lf 46732801155093) (lf 140200551833759) (lf 2039929) (lf 14228676692)) (node (lf 50029859676187) (lf 15906611405) (lf 3522871) (lf 50029859676187)) (node (lf 127005875298439) (lf 68725718556701) (lf 85771570872336) (lf 127005875298439))) (node (node (lf 40133852274697) (lf 4362510361) (lf 68726792429645) (lf 14362673238)) (node (lf 7822122132367603810436) (lf 1614019) (lf 8523735135) (lf 876616)) (node (lf 990895282651824268) (lf 14027432081) (lf 3391829) (lf 990895282651824268)) (node (lf 128655344124076) (lf 52232641437727) (lf 11275534360) (lf 128655344124076))) (node (node (lf 112711552868493) (lf 106115557187741) (lf 16040911055) (lf 126455917625396)) (node (lf 100615582834835) (lf 56629748359175) (lf 3326211) (lf 138552827412566)) (node (lf 35736342749213) (lf 1761367) (lf 3514795) (lf 35736342749213)) (node (lf 16040468655) (lf 122060556402896) (lf 11275567132) (lf 16040468655)))) (node (node (node (lf 1089541) (lf 11879653521) (lf 13208364209916567142438) (lf 10603790366)) (node (lf 1812111379) (lf 140200686117051) (lf 679987) (lf 13087801408)) (node (lf 1677910025) (lf 1794243) (lf 3522847) (lf 139654889193596)) (node (lf 125905424130181) (lf 16711884953) (lf 3252619) (lf 125905424130181))) (node (node (lf 10134560903) (lf 105015642742935) (lf 15638257833) (lf 15301640227)) (node (lf 83417800140907063963435012) (lf 532543) (lf 8389615675) (lf 15436636262)) (node (lf 120407194837147) (lf 14027448519) (lf 3375433) (lf 120407194837147)) (node (lf 128104447402121) (lf 14832853149) (lf 100065222246416) (lf 128104447402121))) (node (node (lf 84122371432581) (lf 1405189058732671000) (lf 15906676941) (lf 1925288)) (node (lf 47830433718291) (lf 55530505183301) (lf 17114579134) (lf 17046683720)) (node (lf 86440483642843358226989070) (lf 5704933395) (lf 3539285) (lf 86440483642843358226989070)) (node (lf 12685025453) (lf 14967070879) (lf 10201096216) (lf 12685025453))) (node (node (lf 25840603766799) (lf 106115557138605) (lf 140203773452495) (lf 138550545711156)) (node (lf 118208171548823) (lf 963883583311200390) (lf 3358983) (lf 15772450916)) (node (lf 35736342732825) (lf 1540278906820018198) (lf 3424613) (lf 35736342732825)) (node (lf 12819226767) (lf 14765719760) (lf 13087506460) (lf 12819226767)))) (node (node (node (lf 10000343173) (lf 3959873587) (lf 130857454854342) (lf 126454441230366)) (node (lf 84672462880915) (lf 106115691307167) (lf 2040021) (lf 125357211287616)) (node (lf 119307280490633) (lf 6241787981) (lf 3309863) (lf 119307280490633)) (node (lf 56628540203047) (lf 104576584825608357357961242) (lf 3391869) (lf 56628540203047))) (node (node (lf 11208417415) (lf 12282282134) (lf 16712016041) (lf 17046683683)) (node (lf 99516339626131) (lf 106115624304816) (lf 68727732019293) (lf 16912449603)) (node (lf 1286173) (lf 16040714439) (lf 3162443) (lf 1286173)) (node (lf 1044928033423917192) (lf 14832738461) (lf 117657408552976) (lf 1044928033423917192))) (node (node (lf 756683911430455428) (lf 12685107355) (lf 15906480301) (lf 100067638165556)) (node (lf 47830433718279) (lf 954875284410613892) (lf 8523817025) (lf 15772319828)) (node (lf 87421577519247) (lf 51132995510293) (lf 3473751) (lf 87421577519247)) (node (lf 15906218149) (lf 17114587343) (lf 117657945423896) (lf 15906218149))) (node (node (lf 96217938927759) (lf 139101174472877) (lf 16040927409) (lf 13087719478)) (node (lf 100615985488019) (lf 12101532526851584983048) (lf 3358995) (lf 15772467302)) (node (lf 303139) (lf 122609976533143) (lf 3408231) (lf 303139)) (node (lf 97318524493969) (lf 59930162520101) (lf 125354795368476) (lf 97318524493969))))) (node (node (node (node (lf 1106053) (lf 97318390276241) (lf 1062977070777794724) (lf 138548935098396)) (node (lf 44532435656713) (lf 9298010295745849426076) (lf 130857723101360) (lf 126456051843126)) (node (lf 118209782145159) (lf 1695949) (lf 3408153) (lf 16644923512)) (node (lf 55528894341157) (lf 122060220711062) (lf 3342701) (lf 55528894341157))) (node (node (lf 7231862348606289805445) (lf 4094074917) (lf 1908841) (lf 1376291)) (node (lf 29139004497941) (lf 140200551866527) (lf 1876181) (lf 138551351017536)) (node (lf 1269787) (lf 14832771277) (lf 3424565) (lf 1269787)) (node (lf 100616656707719) (lf 51133398294557) (lf 3383707) (lf 100616656707719))) (node (node (lf 40133315338247) (lf 4362526745) (lf 1941739) (lf 1597608)) (node (lf 117108257235077) (lf 581699) (lf 139104060407996) (lf 14362001480)) (node (lf 846763051944411276) (lf 1712335) (lf 3178833) (lf 846763051944411276)) (node (lf 1433773) (lf 69825364451415) (lf 85772107743256) (lf 1433773))) (node (node (lf 86321394720901) (lf 68723570810909) (lf 69826438094895) (lf 116560312827956)) (node (lf 47832446984199) (lf 56630151028807) (lf 3227907) (lf 126458199326806)) (node (lf 999903581552427150) (lf 12544200348022960848916) (lf 3277149) (lf 999903581552427150)) (node (lf 7449468967) (lf 9371950412022486253726) (lf 138548666662936) (lf 7449468967)))) (node (node (node (lf 1597575) (lf 11879686289) (lf 13208364209916567371846) (lf 100066161770526)) (node (lf 936845489248256136) (lf 69823216672799) (lf 1007699) (lf 138550679928886)) (node (lf 7896026205551489900678) (lf 1695939) (lf 3440925) (lf 17047576702)) (node (lf 125905692598437) (lf 136903762043033) (lf 3359091) (lf 125905692598437))) (node (node (lf 4764917767) (lf 103366241058964) (lf 66527500738633) (lf 589859)) (node (lf 46731190509573) (lf 140200551768223) (lf 991337) (lf 14362001475)) (node (lf 10404369013426366930962) (lf 8707854109071898083468) (lf 3211577) (lf 10404369013426366930962)) (node (lf 1035923583082487942) (lf 12839492372788972978204) (lf 86871082516496) (lf 1035923583082487942))) (node (node (lf 9739988966106397196292) (lf 8120705077) (lf 68726792429613) (lf 15302197348)) (node (lf 7822230220957683957892) (lf 1630403) (lf 14093884496544365527102) (lf 1925192)) (node (lf 1302559) (lf 1712273) (lf 3424597) (lf 1302559)) (node (lf 1417261) (lf 69825364418591) (lf 98966247473176) (lf 1417261))) (node (node (lf 112710479093893) (lf 139101174472891) (lf 16040911023) (lf 12080472116)) (node (lf 118207768879251) (lf 56630687948871) (lf 3350935) (lf 139652339056726)) (node (lf 35736342749209) (lf 52232641372183) (lf 3342691) (lf 35736342749209)) (node (lf 12819226791) (lf 14899970264) (lf 98966515908636) (lf 12819226791)))) (node (node (node (lf 2483101701) (lf 12953460881) (lf 131407277777095) (lf 116558836432926)) (node (lf 82814444134824463330082835) (lf 106115691372719) (lf 1666398938913718322) (lf 12885491776)) (node (lf 10330320810210796666888) (lf 1925339) (lf 3326241) (lf 10330320810210796666888)) (node (lf 99517413499013) (lf 1117012018962530456) (lf 3449251) (lf 99517413499013))) (node (node (lf 11208302727) (lf 104465886920854) (lf 136904835915945) (lf 1925155)) (node (lf 86321931657363) (lf 532513) (lf 8523833435) (lf 1925187)) (node (lf 120407060603027) (lf 14966989007) (lf 3408201) (lf 120407060603027)) (node (lf 97318121808009) (lf 14832804045) (lf 105562780467216) (lf 97318121808009))) (node (node (lf 92919001325701) (lf 1531963) (lf 15906676909) (lf 16644374648)) (node (lf 17044108140551) (lf 55531042054213) (lf 140203706269886) (lf 117661971955796)) (node (lf 86441664234464075638292494) (lf 6107619411) (lf 3359063) (lf 86441664234464075638292494)) (node (lf 15906250925) (lf 14967038159) (lf 13087473688) (lf 15906250925))) (node (node (lf 43432789811215) (lf 106115557138589) (lf 9372022478413690945710) (lf 139650057355316)) (node (lf 100615582834823) (lf 1035941177349128326) (lf 3383707) (lf 136354743648356)) (node (lf 35736342732817) (lf 1540282755446259734) (lf 3457381) (lf 35736342732817)) (node (lf 16040583343) (lf 6913040483) (lf 10469572636) (lf 16040583343)))) (node (node (node (lf 11074084997) (lf 1482805) (lf 130857454854310) (lf 15771877406)) (node (lf 1220629) (lf 140200686117039) (lf 2039989) (lf 126456722931776)) (node (lf 84122707067016) (lf 6241755205) (lf 3162411) (lf 84122707067016)) (node (lf 56628540137479) (lf 14967087323) (lf 3416479) (lf 56628540137479))) (node (node (lf 13355901063) (lf 104465886920854) (lf 893035) (lf 12080971828)) (node (lf 86321931657349) (lf 12953567420) (lf 68727732019261) (lf 16913031292)) (node (lf 51129237069845) (lf 16040845519) (lf 3244363) (lf 51129237069845)) (node (lf 1044931881915957384) (lf 16980353181) (lf 15771762704) (lf 1044931881915957384))) (node (node (lf 756688309476966532) (lf 12819325083) (lf 9298226494919463764140) (lf 105565196386356)) (node (lf 47832447000599) (lf 1026932878448541828) (lf 8389599297) (lf 136353669906516)) (node (lf 105014032031895) (lf 1531274456545771588) (lf 3490135) (lf 105014032031895)) (node (lf 12684992653) (lf 14966972575) (lf 125354526933016) (lf 12684992653))) (node (node (lf 113810124955783) (lf 139101174472861) (lf 15906513073) (lf 12214403126)) (node (lf 118208171532435) (lf 12101532530700077023240) (lf 3522835) (lf 136354877866086)) (node (lf 319523) (lf 122060287959238) (lf 3424615) (lf 319523)) (node (lf 11879702697) (lf 13134568226422340206660) (lf 126454307012636) (lf 11879702697))))) (node (node (node (node (lf 1204357) (lf 11879686313) (lf 1892455) (lf 139648446742556)) (node (lf 792713258540826760) (lf 1564735) (lf 130857454665904) (lf 12214689846)) (node (lf 7895918115861830975622) (lf 1679555) (lf 3522841) (lf 16912449643)) (node (lf 10773132750418740527108) (lf 14564384981) (lf 3285391) (lf 10773132750418740527108))) (node (node (lf 1006706695) (lf 3557072917) (lf 66527500755045) (lf 12080021539)) (node (lf 46731190542357) (lf 105015642808479) (lf 1876149) (lf 139650862661696)) (node (lf 17044376608787) (lf 15906513101) (lf 3522869) (lf 17044376608787)) (node (lf 127005875314855) (lf 68725718556749) (lf 3506559) (lf 127005875314855))) (node (node (lf 40133852209159) (lf 8120705079) (lf 1958123) (lf 1376328)) (node (lf 117110136316053) (lf 680003) (lf 2089087) (lf 15301640264)) (node (lf 990878240020267148) (lf 14027448465) (lf 3342673) (lf 990878240020267148)) (node (lf 1532077) (lf 52232909938719) (lf 86871619387416) (lf 1532077))) (node (node (lf 95118293082253) (lf 68723570745373) (lf 13503516619794991923246) (lf 117659824472116)) (node (lf 84022336846697872777953286) (lf 56630687899719) (lf 3252619) (lf 15772336214)) (node (lf 18144022470681) (lf 1531274456545656852) (lf 3342685) (lf 18144022470681)) (node (lf 11879702695) (lf 14967054545) (lf 139648178307096) (lf 11879702695)))) (node (node (node (lf 1597587) (lf 106114751733905) (lf 13208364209916567371814) (lf 105563719991326)) (node (lf 936845489248239752) (lf 106115691405495) (lf 811091) (lf 139650191573046)) (node (lf 7896026205551422750854) (lf 1794255) (lf 3522845) (lf 138555109113976)) (node (lf 99517145063557) (lf 16711885013) (lf 3391859) (lf 99517145063557))) (node (node (lf 79187223900077411688054791) (lf 1499191) (lf 128108608659625) (lf 14227767331)) (node (lf 46732801187861) (lf 9371806279240076607646) (lf 16712007896) (lf 14362894422)) (node (lf 87421711769747) (lf 5436465223) (lf 3350935) (lf 87421711769747)) (node (lf 1035927981531652230) (lf 14832853205) (lf 11275468816) (lf 1035927981531652230))) (node (node (lf 92918464454791) (lf 8120606745) (lf 13429788191944845393964) (lf 15436415078)) (node (lf 1237015) (lf 1613893) (lf 17114710238) (lf 16643981384)) (node (lf 34636696870935) (lf 5839167571) (lf 3473749) (lf 34636696870935)) (node (lf 7315234853) (lf 14967070935) (lf 100065759117336) (lf 7315234853))) (node (node (lf 112711552966797) (lf 103916399665309) (lf 17114718415) (lf 15772057652)) (node (lf 87421443301511) (lf 127008023109831) (lf 3416479) (lf 126459138850916)) (node (lf 35736342749201) (lf 1540282755446358086) (lf 3375461) (lf 35736342749201)) (node (lf 11745419407) (lf 14899970256) (lf 100066027552796) (lf 11745419407)))) (node (node (node (lf 2483134469) (lf 3691421747) (lf 128108608413863) (lf 117658348077086)) (node (lf 10134659219) (lf 106115691372703) (lf 2072825) (lf 116561118134336)) (node (lf 84122774184073) (lf 1053962173398220994) (lf 3178789) (lf 84122774184073)) (node (lf 1026919682631049348) (lf 6376104027) (lf 3187075) (lf 1026919682631049348))) (node (node (lf 13355786375) (lf 12752183462) (lf 16712016101) (lf 16643981347)) (node (lf 99516071190675) (lf 106115691421873) (lf 2072701) (lf 16643981379)) (node (lf 981886983818403986) (lf 16040730831) (lf 3457353) (lf 981886983818403986)) (node (lf 792726454291169416) (lf 14832803997) (lf 13087408144) (lf 792726454291169416))) (node (node (lf 92919001391241) (lf 4228341787) (lf 16980484301) (lf 16912810108)) (node (lf 30238650343447) (lf 46734143692805) (lf 8523849849) (lf 125358553464916)) (node (lf 86441664369572614550798358) (lf 5839151123) (lf 3408215) (lf 86441664369572614550798358)) (node (lf 12684992677) (lf 17114587351) (lf 10201137176) (lf 12684992677))) (node (node (lf 43433863667727) (lf 139101174472885) (lf 16040960209) (lf 105565330604086)) (node (lf 118207768879239) (lf 57729259986953) (lf 3178761) (lf 138553766936676)) (node (lf 35736342700049) (lf 122610110881991) (lf 3506533) (lf 35736342700049)) (node (lf 16040452239) (lf 106993846205060452603936802) (lf 116558702215196) (lf 16040452239)))) (node (node (node (lf 13221568645) (lf 3557187621) (lf 1071984270166769830) (lf 136350046027806)) (node (lf 29139004465171) (lf 140200686117023) (lf 2072805) (lf 12885778496)) (node (lf 118757524684948) (lf 7315628109) (lf 3244331) (lf 118757524684948)) (node (lf 10846928735012479320070) (lf 122060556427418) (lf 3441021) (lf 10846928735012479320070))) (node (node (lf 13356032135) (lf 4362526773) (lf 909419) (lf 12215189558)) (node (lf 99516339658901) (lf 12953567408) (lf 8389501021) (lf 17046683715)) (node (lf 51129505521685) (lf 16040714383) (lf 3260747) (lf 51129505521685)) (node (lf 1044931881915941000) (lf 139103053652125) (lf 136349106503696) (lf 1044931881915941000))) (node (node (lf 15944059559941) (lf 104466222637210) (lf 1957999) (lf 12080144436)) (node (lf 47832446984211) (lf 1026937276495052932) (lf 3162371) (lf 138552693194836)) (node (lf 999886538786652302) (lf 12544200348022960848916) (lf 3539287) (lf 999886538786652302)) (node (lf 15906349229) (lf 17114587295) (lf 126454038577176) (lf 15906349229))) (node (node (lf 927837190414786694) (lf 103915996946589) (lf 15638077617) (lf 116560447045686)) (node (lf 118209782145171) (lf 12101532530700077006856) (lf 3178773) (lf 138553901154406)) (node (lf 417827) (lf 999917878962077846) (lf 3457383) (lf 417827)) (node (lf 106114751783057) (lf 13134550210374361710628) (lf 10469859356) (lf 106114751783057))))) (node (node (node (node (lf 1597573) (lf 106114751766673) (lf 61029942616163) (lf 11275583518)) (node (lf 936828446616682632) (lf 69823350956087) (lf 129757943038128) (lf 15772074038)) (node (lf 7896026205551489900690) (lf 1794253) (lf 3162395) (lf 16913358972)) (node (lf 99517413531813) (lf 16711885015) (lf 3342703) (lf 99517413531813))) (node (node (lf 2617368583) (lf 11363464594523139899412) (lf 57731273498697) (lf 12214255651)) (node (lf 46730922074117) (lf 140200551833775) (lf 1745077) (lf 14227767363)) (node (lf 32437673631771) (lf 13758931085) (lf 3424567) (lf 32437673631771)) (node (lf 127004935774343) (lf 51132995575837) (lf 83572547584016) (lf 127004935774343))) (node (node (lf 40133852209157) (lf 8120623129) (lf 1941613) (lf 14228455508)) (node (lf 99516339626117) (lf 811075) (lf 8523833455) (lf 15435874376)) (node (lf 990895282651873428) (lf 1712333) (lf 3375445) (lf 990895282651873428)) (node (lf 1532079) (lf 69825364418639) (lf 10200834072) (lf 1532079))) (node (node (lf 112710479126669) (lf 106115557187765) (lf 17114718439) (lf 125356405981236)) (node (lf 87421443301523) (lf 47833655336967) (lf 3293443) (lf 136353804124246)) (node (lf 18144022470673) (lf 990910679573102740) (lf 3318163) (lf 18144022470673)) (node (lf 12819243183) (lf 14832836817) (lf 86871887822876) (lf 12819243183)))) (node (node (node (lf 106662426886276) (lf 12953460905) (lf 13208337187768711561254) (lf 13087522846)) (node (lf 1543675923) (lf 106115691405471) (lf 811059) (lf 12885450816)) (node (lf 1253401) (lf 1925327) (lf 3440927) (lf 139654620758136)) (node (lf 125906229469349) (lf 14564368537) (lf 3424627) (lf 125906229469349))) (node (node (lf 9597689991) (lf 11437260579116744491030) (lf 16712016103) (lf 14362001443)) (node (lf 46732801122309) (lf 1581121) (lf 8523849851) (lf 15302418532)) (node (lf 102815008792731) (lf 7449747535) (lf 3547567) (lf 102815008792731)) (node (lf 92919941079177) (lf 16980353243) (lf 98965710602256) (lf 92919941079177))) (node (node (lf 92919001325703) (lf 8120705049) (lf 16980484325) (lf 1376363)) (node (lf 17044108140563) (lf 46734412161093) (lf 17114710206) (lf 16912449608)) (node (lf 52228882915351) (lf 6107603027) (lf 3490133) (lf 52228882915351)) (node (lf 11879686309) (lf 17114587355) (lf 105563317338136) (lf 11879686309))) (node (node (lf 17043571204103) (lf 139100906021021) (lf 17114718383) (lf 136351522422836)) (node (lf 100615985504407) (lf 1035945575865442498) (lf 3547567) (lf 15301697636)) (node (lf 18143888220177) (lf 1540282755446358038) (lf 3391845) (lf 18143888220177)) (node (lf 16040452263) (lf 14899937488) (lf 105563585773596) (lf 16040452263)))) (node (node (node (lf 9463472261) (lf 3557187603) (lf 131407143297191) (lf 125354929586206)) (node (lf 10403111059) (lf 140200686117047) (lf 2040037) (lf 117660629778496)) (node (lf 119307280507017) (lf 1679437) (lf 3227941) (lf 119307280507017)) (node (lf 1368103) (lf 6241869851) (lf 3219847) (lf 1368103))) (node (node (lf 11208351879) (lf 12752183446) (lf 15638241449) (lf 16912449571)) (node (lf 117108257235091) (lf 106115624304816) (lf 8389615725) (lf 16644595832)) (node (lf 981886983952621714) (lf 14966972615) (lf 3490121) (lf 981886983952621714)) (node (lf 1044931881915957412) (lf 16980353229) (lf 116557896908816) (lf 1044931881915957412))) (node (node (lf 684626317392527492) (lf 12819341499) (lf 16980484269) (lf 17047027838)) (node (lf 47830836387863) (lf 55531042086981) (lf 8523849793) (lf 126458065109076)) (node (lf 86441664369572614550765582) (lf 1744981) (lf 3424599) (lf 86441664369572614550765582)) (node (lf 11611185293) (lf 14967038111) (lf 116558433779736) (lf 11611185293))) (node (node (lf 87420906365063) (lf 106115557073053) (lf 16040960177) (lf 12214362166)) (node (lf 118209782161559) (lf 12101532530700077023300) (lf 3211529) (lf 139653278580836)) (node (lf 10625612834976674545680) (lf 119311441649815) (lf 3359079) (lf 10625612834976674545680)) (node (lf 106114751783081) (lf 1876069) (lf 117658213859356) (lf 106114751783081)))) (node (node (node (lf 13221601413) (lf 3557187605) (lf 127558852591782) (lf 138549069316126)) (node (lf 46731190509587) (lf 105015911309471) (lf 2072789) (lf 15772155968)) (node (lf 118757524684936) (lf 7315496973) (lf 3309867) (lf 118757524684936)) (node (lf 100617059377319) (lf 1810525) (lf 3506557) (lf 100617059377319))) (node (node (lf 7305658333200028598407) (lf 3691421721) (lf 876643) (lf 12886278208)) (node (lf 117108525703317) (lf 12953551024) (lf 8389500989) (lf 17047249022)) (node (lf 85837127663781805736280084) (lf 1712209) (lf 3293515) (lf 85837127663781805736280084)) (node (lf 385069) (lf 9298154428528259072156) (lf 138548129792016) (lf 385069))) (node (node (lf 24740957921293) (lf 1548349) (lf 69826438291535) (lf 13087703092)) (node (lf 47830836371463) (lf 1630279) (lf 3187075) (lf 139652204838996)) (node (lf 999903581552459926) (lf 1531274456545771540) (lf 3359067) (lf 999903581552459926)) (node (lf 15906218125) (lf 140202699612375) (lf 15771828248) (lf 15906218125))) (node (node (lf 927837191354310790) (lf 139100905971869) (lf 130857723298000) (lf 117659958689846)) (node (lf 100615985488007) (lf 745551) (lf 3211543) (lf 139653412798566)) (node (lf 811043) (lf 122060287959190) (lf 3506535) (lf 811043)) (node (lf 12953460911) (lf 13134568224772871192612) (lf 15771861020) (lf 12953460911))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31c0c9827d0455 0x31c0c6822a8327 0x1c561a6836e8e27 0x1c5e148829b0391) (w 0xdea38cc59b0add 0x168c2a9471b87c2 0x166238fc5310e3b 0x7bc11d45998b36)) (q (w 0xa040e482a7099e 0x1f211dc4c304de 0x96409b407d83ea 0xd7a390c1450292) (w 0x168c2d04723869a 0xd3407083708b43 0x19c422786668e4b 0x126c250870c8e4f))) (q (q (w 0xa3c14c81c88e53 0xa661f9840a851f 0x1754395c3910d99 0x154c2d185468e5b) (w 0xd341b6835d0e5f 0x1cc6397836086bb 0x124a399c34d06da 0x148a279c4f30b16)) (q (w 0x16242ac45238b26 0x8da39ac57d0b17 0x166c2a447378552 0x1a9439b86748e73) (w 0x1cf62c9854a8e77 0x39239fc3d706fd 0x8040e440e589fe 0x1d0610782be89ff)))) (q (q (q (w 0x1d0e32380c50c75 0x126c3a2c4950ce1 0x19bc06286da8e8f 0x128424f86628e93) (w 0x147c2b3853e8e97 0x19ba28fc1c10602 0x68c11c474d892a 0x1d4638b82bc8e9f)) (q (w 0xaf23a9c1870455 0x68c01f4755853a 0x1d5e0e781c8807f 0x3a290c59b0a41) (w 0x115426146b78d6e 0x16242a643bd877a 0xff41b087598ae6 0x1d760d284208eb7))) (q (q (w 0xd8a3afc2a10391 0x153a3b0c2270922 0x168c2bb454f8ad2 0x1d9622784808ec7) (w 0xab23b3c39f07e1 0xaf23b4c25703d6 0x814243476b841e 0x183c007476d88ae)) (q (w 0x3cc074800e8c1f 0xafa3b7c6bf0d1a 0x164c2ce477184f6 0x1dd605d81208ee7) (w 0x138a293c5930a4d 0x428e87778b22 0x43bb853a8ef3 0x166c29947778602))))) (q (q (q (q (w 0xa040e4477b8a92 0x13ac274426f84de 0xd6c24683fa8503 0x13a627685490ade) (w 0xaea275c5690ab5 0xb4c34944ed851a 0xd341b6455b8d32 0x12140e9847e8adf)) (q (w 0x12b41ba84cc83a7 0x11fc0e9845a86eb 0x14de2b4853683a7 0xa3a282c4ef0a09) (w 0x15a615f82bd04ee 0x17aa3bec2d306b5 0x1cf42ce477f814a 0x139427180008f03))) (q (q (w 0x139619f847e89c7 0x1204242832508b5 0x1e0e097815e88b7 0x1e1633082d30ccd) (w 0x1e1e34082d30cf5 0x722294c4ef0a51 0x13bc29247898342 0x14963bc81c089df)) (q (w 0xc0228ec51d0381 0x99c0e4453b8a76 0x9f413681c88ef3 0x1e2e34f85ef04db) (w 0x14ca3c6c49b0ce5 0x90c32c478f8e32 0x8fc32d47918492 0x14d23c9c7910cea)))) (q (q (q (w 0x2a43bf47958b12 0x1e5e3bd83608eff 0x23ccc7390a05 0x133a26ec4df09ba) (w 0x1e641af44df852e 0x1e760d2863e8f37 0x182a3cfc1a50cad 0x165428347a181ae)) (q (w 0x82e10580888a0f 0x19d23d1c12d0131 0x168c298479d8f3a 0x2160f680848f4b) (w 0x12b23bcc2710ef1 0xcdc17847a78722 0xf41658375099a 0x1e321bac417082a))) (q (q (w 0xdd42f2868d047e 0xdd43cf84150f4e 0x10562d1856c86eb 0x120220bc0ef046d) (w 0x1fa192c485064a 0x1224265478d83da 0xf2c1b9479f8816 0x123420547a985ca)) (q (w 0x7f43bc47ab86e2 0x17b23d6c2bd0576 0xea439147af814a 0x1c5a3d9c0a50f63) (w 0x1ed615d82bf040e 0x147a3dbc3a906bd 0x44a3dcc1270252 0xc08247998f32)))))) (q (q (q (q (q (w 0x1dec17e4105800a 0x1dce3b985708ef7 0x1ada3ddc3cd06f5 0x73c11547bd81fa) (w 0xf5426847bf857e 0xf2c38747c1852e 0x1c54397835e8f87 0x9d438387788f8b)) (q (w 0x168c2a3835e8f8f 0x1c543bf85530752 0x17ac24c8663069a 0x9a413b81c88f93) (w 0x1f2e1ee84d084d3 0x50c0a483b1026d 0x1e6e3cd8112826f 0x18323e6c55b06c1))) (q (q (w 0x1cd41b8473b8e76 0x35c39d47cf8822 0x162c1b8473b819a 0x166c2bc45358a6a) (w 0xec01e82388b17 0x1f4e0c0822a8fa3 0x147a3eac78f05f1 0xbe2230c45f08c2)) (q (w 0x1c7c17c451f8a6a 0x1c7e0f581aa8a6b 0x1c7a3ebc033023d 0xe0411c82370fa2) (w 0x1f5c0d5471f81ee 0x1f6611c823703d6 0xb94391872f06e1 0xea43b04723869a)))) (q (q (q (w 0x9a23b0c0ad04c6 0x1f6e15e82bf0526 0x7fc0e4826909d9 0xe62276c7db0412) (w 0x1e0426043998252 0x15c23eec3630f03 0x1d641fd45718b26 0x1f7e094813e8eb3)) (q (w 0x4fc2af85a30a11 0xd4e1a981290732 0xaec15f8209051d 0x14262c4857c8733) (w 0x15222afc3a90e45 0x1e141b0457d8b16 0xd0c1f7458b869a 0xd0c1e983ee8fc3))) (q (q (w 0x1f961d883ea8fc7 0xa5c26784790579 0x120c19d84728fcf 0x3cc0d5433b87de) (w 0x1fa611a823703ca 0x1ba438883cb0c3d 0xd6c25e84008fd7 0x15ca2b6c5470ada)) (q (w 0x6408e45738b12 0x10bc2564589823e 0x1fbe0f282bc8fdb 0xa3414982090391) (w 0x8d23f8c2bb057e 0xa340e447f38fde 0x4be097825c8feb 0x8aa3fbc2970469))))) (q (q (q (q (w 0x47a3fcc0190036 0x10542a947fb8712 0xb94169837107fa 0x79c3ab441587e6) (w 0x1ff601a841e8eaf 0x133a15bc2ad056d 0x1c5c15e87ff83d2 0xa0614080009003)) (q (w 0x4fc0a0805f0f71 0xf341be480382ce 0xaf40f9848286fb 0x994401480583fe) (w 0x55403980710f72 0x59c285850f02ae 0x1ce0ff877880e3 0x1fca132c4d50d19))) (q (q (w 0x6a411c47b98526 0xaf414987788353 0x1e40b147f3857e 0x11bc23381aa9007) (w 0x4fa403c4cf046a 0x1554285836d029e 0x15242a5859b0b26 0x1526153875e8a17)) (q (w 0x5522a5c45d099d 0x143c1b0835b0276 0x155c2d185930a8e 0xd34169836f0aa6) (w 0x7be0f7823486df 0x10322a9c2a7099e 0xf541bf440d87e6 0x14001810c8aaf)))) (q (q (q (w 0x1d7e3cb82f8821b 0xa9411981ed02c5 0x1e5e0f2823283db 0x103a404c549046d) (w 0x2036172880b87e6 0xd92407c297046d 0x2408347998f32 0xa3c15e41078216)) (q (w 0x15dc3d282f88217 0x2400180c88aef 0x15ee2c9857a8f4b 0x722408c3c107d5) (w 0x1eda409c27904d6 0x71c14147b7815a 0x1ffc40948158386 0xa4c3cb82bc8fff))) (q (q (w 0x1f161a687c48f2f 0x8ca40bc2e506d9 0x14bc2884819852a 0x20461cf88108a23) (w 0x1a2a40dc0ef0e6d 0x1fc240ec61f01c2 0xafa039c7f300e6 0x1bd23f9c2710412)) (q (w 0x1f240fc6cf05a6 0xdc3c6407d867a 0x11ce2228472806f 0xbca177c2cb05dd) (w 0xb2c17842f38596 0xb6616482d885e3 0xb7216dc2c905b5 0x10ec22642dd8592))))))) (q (q (q (q (q (q (w 0x5ee0bd819c889b 0x11920c2c1790309 0x10fc1fa419d887a 0x1196213880c87eb) (w 0x1cea3c6c0d70f51 0xf141a9473b81b6 0x10f621e846086a7 0x2230c49b0f91)) (q (w 0x138400044e789ce 0xb6278802c8003 0x24a270c4f90125 0x146c0e0409389f6) (w 0x13c629c83008383 0xc0227cc53d0601 0x150418044fb8a7e 0xfd62b583f48603))) (q (q (w 0x124a28dc58d0925 0x168c01644938b1e 0x13862d184e0805b 0x124a28dc59b0a35) (w 0x14bc28644938b26 0x24e29780928a1b 0x13c20e0c5950381 0x165c00044f18b2a)) (q (w 0x145e2c885168003 0x139a27cc58509f1 0x159c27d44e78ace 0x144e296851289f7) (w 0x3a185c30b001d 0xb2c00742c98592 0xc16182800e8597 0x3a188c311001d)))) (q (q (q (w 0x1abc007452d8c86 0x14e6354800e8a5f 0x3a29ec691001d 0x1afc007453f8d76) (w 0x159e356800e8a83 0x3a2b5c679001d 0x174c00745858d62 0x163e32f800e8b1b)) (q (w 0x3a2c8c5b5001d 0x3418a400f8be2 0x1e0038314801b 0xfd2005c00b0629) (w 0xad43ff431582fe 0xfd62308746856b 0x14f220ac4270829 0x1ada230c0f301d2))) (q (q (w 0x1c0c003800b001a 0x3cc07482c88b27 0x3cc07486b68593 0x165e0d2841e8b2b) (w 0x98c3db850b0e45 0xea4172834d015a 0xf3c1ec800a8a17 0x2dc061852c8b37)) (q (w 0x91412586588b47 0x198417286688b6b 0x10c423384808ba7 0x136c12586708be3) (w 0xf241e284fa8c87 0x1bdc16986d0878b 0x1b4421586f689f7 0x185c21586108cbf))))) (q (q (q (q (w 0x136c26c87108cf3 0xf641a183e88d23 0x85c09284e08d53 0x8d4150875689c3) (w 0x69421881bb0372 0x3cc074852c8d5b 0x3cc074858e8d5f 0x1aee23384ce8d63)) (q (w 0x1afe23381a50835 0x204c15a829b0579 0x7f410387f4856b 0xaf23d4c2bf0576) (w 0x204c0fe87c98526 0xad415d47f58f52 0xd441a78776856b 0x1dde0528364869f))) (q (q (w 0x7f610381fd0391 0x81e22e83c10999 0x2e409680fb0131 0x1ffe14a823681f7) (w 0xa76346829d0c15 0xa7414a82970c41 0x2c006853c853b 0x2c2a0480d800e)) (q (w 0x1ef2410c70b000e 0x119c26647bd8206 0x209614b84d09047 0xb5e22482d709d1) (w 0x180a015c02b081d 0xaa274c27504e6 0x119c242402b8052 0x20a61f983fa904f)))) (q (q (q (w 0xc6e18d831d0801 0x4aa18ec4a10e09 0x4ae0a9815704aa 0xfea12ac69f1019) (w 0x133221fc43b087e 0x1524268480d88da 0x82438b84ce9057 0x1c2c0068820905b)) (q (w 0x20be08087369043 0x20c610481ff0391 0x74a419c71907f5 0x11241fd483588da) (w 0xcb420542d185a2 0x5c044432d865e 0x67c11a40178116 0x20de1ef837a865f))) (q (q (w 0x1afa0e6c1cd0309 0xdd420d46bf8862 0xbca1bac4c50832 0xbc2209c4130672) (w 0xde601d833706f2 0x32a41cc4350c95 0x436090811f021a 0x1efa41dc4d50cad)) (q (w 0x19523dfc71704e2 0xa5c15a483d89b6 0x204c41887c8856b 0x18fc41fc7f104d6) (w 0x18ec24a86530496 0x194a420c6510942 0x18ec1208843892a 0x2106420863d0942)))))) (q (q (q (q (q (w 0x191a422c4a10c75 0x10bc3264847893e 0x20f6420883c9093 0x1f62425c49b0c75) (w 0xe44426c6af0fda 0x1934172851e909f 0x192c1a682d30fda 0x126421184970c8e)) (q (w 0x147e1c88041095a 0x1c8c428c7ed0c99 0x30c2f486470752 0x147c090809b0176) (w 0x162406680f70c92 0x212c11e863d109e 0x191441e86530722 0x130228fc8410caa))) (q (q (w 0x122411187151022 0x15cc2cf83fb0802 0x151c2a6854f0e3a 0x88e169834d06c2) (w 0x1226244848d0fb9 0x122c2ba854f06c5 0x122e24484c107f6 0x1c5a246c0f70239)) (q (w 0x15d624082bd08a6 0x108c3d384ab0ca5 0x2046233882c8fbb 0x18f43d382410ca5) (w 0x18ec41687e908f2 0x20c414882bb0ef2 0x147c31f881103fe 0x104c26642918ca2)))) (q (q (q (w 0x43400183d506f6 0x48408f80950196 0x194c1c887a70932 0x9a431e863b0482) (w 0xafc14b829b0ef2 0x19441488755057a 0x1922086c51f0c7e 0x3c4209c5e90abe)) (q (w 0x95c32882ad04d2 0x12f43914479819a 0x14b407a86490446 0x191423c88150176) (w 0x4343ee88410caa 0x147c31f82bf057a 0x47c04a80cd0136 0x104a111c63b0242))) (q (q (w 0x192c11180f70fb6 0x26c066864d0936 0x47c3f684350c8e 0xe443d384990242) (w 0x210432a86450ca2 0x1952111c51f0c7e 0x11e6420841389aa 0x194a2afc10d0cae)) (q (w 0x1492111c55f0446 0xd440c181990336 0x149c2498761045e 0x1c40cdc73d0a46) (w 0xa2c10a85e9062e 0x18ec00880bb000e 0x18f424d852d0c0e 0x3dc07a80f107a6))))) (q (q (q (q (w 0xe7c1cd87230c92 0xfc41f982d30782 0x11f4326864b07de 0x188c3d387ed086a) (w 0x16b4257864f0c82 0x194441882530426 0x33404a809b0c7e 0x124e26a865286a3)) (q (w 0x210432a864506a2 0x88c08686570a3e 0x10f21a8c11f0242 0x102c11382d10306) (w 0xfcc2bd85230ae2 0x1c422484c08307 0xe7c1a981830b3a 0x193432583f105ca))) (q (q (w 0x1e9c3f6843508fa 0x85414583cb0ca6 0x192413181670482 0x3d42f4863d0c0e) (w 0x168c05f86af01da 0xd4432387430186 0x48408f809b019a 0x191432786410c46)) (q (w 0x43432b84af0fba 0x84c2d688410caa 0x1944111883104a6 0x124a0c1c51f0c7e) (w 0x195c0c182238722 0x4364208655021a 0x19520c1c2410c75 0x1302111c8410446)))) (q (q (q (w 0xbf41fc833f0ece 0x13cc3ca859f044e 0x151c2a6854f09de 0x20e416983610aa2) (w 0x105c31e821506a3 0xd3425782bb04be 0x12bc12f835086a7 0x18f410a8399069a)) (q (w 0x1043288353052a 0x194c3d3884b0c8a 0x195408e809b08f2 0x43428f863f1082) (w 0xfcc41c43518446 0xb941b885550a36 0x126c31d821510a2 0x210432a84af0f4e))) (q (q (w 0x334111834d0c8a 0x124c1a880ef0c7a 0x2111c8410caa 0xd8417c80a105ce) (w 0x15542ac87390f2a 0x442c480cd0e2a 0x192c169884d069a 0x126c295863b092e)) (q (w 0x1904311863d04a2 0xe441e58041021e 0x88c30384d50ca6 0x19144208655021a) (w 0xb4c17c42518a3e 0x1934325879505ca 0x1c543f684350ab2 0xe443d3825101c2)))))))) (q (q (q (q (q (q (q (w 0x181c1e584d50ca6 0x210432a86450446 0xbca111c10d0082 0xdfc1c083d3006a) (w 0x1c4129819a84a3 0x201419d80ad1062 0xe7c1dc83290bd2 0x194418b834707e2)) (q (w 0x131432786410c46 0x19341f98215095e 0x1eec00340718516 0x1c4303419b85e6) (w 0x16b43f180f10336 0x3ac296801100a2 0x194412880cd0062 0x191432582d30712))) (q (q (w 0xe24078873e80e3 0x19241c487ec81e3 0x1c431e419b8446 0x210432a819b0e3e) (w 0x18ec24b8389021a 0x192428f863f0936 0x1fb417940718446 0xfbc1bf803b0662)) (q (w 0x1c20cdc38906f6 0x88c324819b0782 0x60e0c1863c80e3 0x210432a80710925) (w 0x88e01987fc80e3 0x15d2038c7dd00e1 0x1934325829108ce 0x1e9c32984290856)))) (q (q (q (w 0x18fc32286510846 0x1de40c142538a3e 0xaf415f82970536 0x194c0c1c2910ca2) (w 0x147c31f84970653 0x18fa19dc0710cae 0x195c0c1c51f0306 0x14d4392435180e2)) (q (w 0x1d5431e82e50c0e 0x1fb414887e70c9a 0xd4432983910f4e 0x191419d864b05a6) (w 0x147c31f810d0082 0x436038865704a6 0x19241ea819b0651 0x18fc0388657021a))) (q (q (w 0x60c41d40718a3e 0x43642086550ca6 0x60e0c084ef044d 0x1c432384990219) (w 0x43607b837e80e3 0xe020cdc0510241 0x2004134425381ee 0x1c5c15d429184ee)) (q (w 0x38438a43298fe6 0x47401881208677 0xd4e38e871486a3 0x1c641b0822507f9) (w 0x7cc0f744178e72 0x11e60cb846483df 0xdca23ec2d30eed 0xe40d5449385ca))))) (q (q (q (q (w 0xdcc39a840a8a3f 0x149628b853a8a47 0x1952293c2d30eb5 0x19443f8452b8942) (w 0x126c32982470c7a 0x195a2afc0710b92 0x1de40f784d509be 0x1954123863d0abe)) (q (w 0x194424d84a10ca6 0x1eaa2afc0710b92 0x1f122bac71d0ec6 0x210a2bdc0d70796) (w 0x17242af863b049a 0x2124240459d80e2 0x49c22e8447087a 0x132c260831f0252))) (q (q (w 0x167c4188141027e 0x151c2a7850d0b42 0xea4131847d0aa2 0x1904311865102ca) (w 0x17a218fc4af0152 0x1264323831f09da 0x195c142824d0ca6 0x72c14a8607052e)) (q (w 0xa4c328828d0392 0x157c31d823f0c7a 0xc7e32280710b92 0x194c18f84970c95) (w 0x17242af863b049a 0x167432a431f80e2 0x1f8c179431f863e 0xdfc1bd8103085e)))) (q (q (q (w 0xf2c3248387095a 0x934329831f0782 0xa5430382970cae 0x157c31d823f0c7a) (w 0xd8218fc0710b92 0x1ee40d5443d8eb2 0x8dc11a8039085e 0x194c11f863d095a)) (q (w 0x17242af863b049a 0xdc22d1c31f00e2 0x1554088c2f90222 0xfcc17284170a66) (w 0x10bc325864d05a6 0xd343228423086a 0x126432383870c92 0x157c31d824d0ca6))) (q (q (w 0x58221ac0710b92 0x96420c860700fa 0x6ac16f83c10796 0xdc438a88310426) (w 0x1c7415d82bd0f72 0x201c1b086570a8e 0x192c066803905a6 0x10d424b8237046a)) (q (w 0x191418f80a90ca2 0x191c1c38649069a 0x194c11f863d0932 0x17242af863b049a) (w 0x1e54088407d80e2 0xd842a3854d0e3a 0x1f42d14111869a 0x194c124884a80fb)))))) (q (q (q (q (q (w 0x172403e863f049e 0x36c1b8407d80e2 0xaec12d875682c3 0x14c3ba41ab857e) (w 0xc7e21c864084b3 0xb0e16282c302c1 0x58a21ac46f09a5 0x1ae22afc4d303ea)) (q (w 0xd2c1f645a38942 0x1906122868e8b5b 0x134a357c06b0e41 0x8aa38fc46d07b2) (w 0x9ec26141ab8356 0x1c9610787708e43 0xe0a39ec20f0ea9 0xd1c1f8473f85e6))) (q (q (w 0xdfc19b83808e87 0x1d861c8811c8eb7 0xbe23b3c0550235 0xc7c25647778f2a) (w 0x1ee618f87a68f57 0xdfa29bc53705f1 0x12b23ddc37b0076 0xc7e18f87dd870e)) (q (w 0xb0416280a906c1 0xdd623383748fcf 0x1ce43f3849b0cb9 0xe3435382c30aaa) (w 0x1aac3d583910ba2 0x6ea161c677063e 0x13c08d431f809e 0x1aae10a851a8d4f)))) (q (q (q (w 0x19da3d5c0f5023d 0x9d43a047e7848e 0x904420865d0ffb 0x1fcc1078750900b) (w 0x1c426a865d0d7a 0x1acc40286b90482 0x19dc3f385d10c82 0x19061ea83e880e3)) (q (w 0x7ec0db81eb0579 0x1d4621c84ac8cef 0x1c603882c30d69 0x100a161c1810379) (w 0x2f40a347e78302 0x201e0d281b8900b 0xaf4408820f0fd1 0x1ae426a86bd052e))) (q (q (w 0x1c603886b3107e 0x1a3a359c2210a35 0x1ad426d807180e2 0x92c03846b98f72) (w 0x168a038c7b90d6a 0x1c6038865d0d72 0x94a2d1c1a50471 0xe443f646b9806a)) (q (w 0x1ee61ea84cc8d7b 0x2623f4c3d91019 0xd0c41a40998266 0xa8c09741338606) (w 0x2d40608538825f 0x13fe0fb84fe8547 0x9bc23581fb0901 0x7ec0dd48118986))))) (q (q (q (q (w 0x119c210482d8342 0x103c0f1817a8843 0x2bc140417b8816 0x96c09a41e38142) (w 0x96e12b81c8826b 0x6601080190369 0x165a09ac13502b9 0xa4415d440f885a)) (q (w 0xd3420a4291852e 0x119439a8372882b 0x7440da437385ca 0x20d6081874e885b) (w 0xff241cc4db0c69 0xd2c045483b85a6 0x1ae635c811e907b 0x20e2420c4390c45))) (q (q (w 0x20e625086370936 0xca43f988010ef1 0x18cc26a86390653 0x126c31a84a10c6e) (w 0x1daa400c8390c52 0x135431c8839852e 0x189c31cc6230c52 0x126431a82410496)) (q (w 0x18b640086250c5a 0x212620d833905e1 0xbc2353c0f30d4d 0x21043d3484b834e) (w 0x210412086349083 0x1e9a426c8010c4a 0x210431a484f8872 0x189412586389083)))) (q (q (q (w 0x210442686271002 0x89c25d83fe8c73 0x153427784f30ae6 0x5f41b085510a8e) (w 0x2004312817f02f2 0x5e4169862a82f3 0x2a41a684970c62 0x18e42e388010c4a)) (q (w 0x93431a41798c5a 0x189431c85c702f2 0x18cc41f41799002 0x92c31482410c4e) (w 0x5e431b88010c4a 0x5e431b84950c6a 0x5f6237881282f3 0xdd20bfc4b30a35))) (q (q (w 0x10e43ee4375885e 0x188c0bc862f07ff 0x12ee029812088df 0x8e419b81a505e5) (w 0x20d407b837f0702 0x189412086230c4e 0x18d40bc862f1002 0xcd4239433788de)) (q (w 0x11ce2408487066b 0x5e43178389066d 0xcde22b84c282f3 0x18940bc824d0b8d) (w 0x5e623786351002 0x1742237c25f057d 0xb1c18a407180e2 0xa8e06282a2858f))))))) (q (q (q (q (q (q (w 0x103218ac4251015 0x10c4416440d884a 0x174613988048b8f 0x4ca04ec09d09c1) (w 0x10c44084133861e 0xb5e1d282d689c3 0xd82311c0950701 0x81c1b646258d66)) (q (w 0x15e42aa82e50816 0x11c41ec84cc840f 0x18a63bd835a8c4f 0x17ba315c34d05a6) (w 0x3441b8462d8776 0xfaa1aac2e506aa 0xb9420543938726 0x206c30f440b87e6))) (q (q (w 0x178c34587110c5f 0x2400180ca8c63 0x18d617283708c67 0x5e426e84fd0161) (w 0x66e060819a8163 0x13f607580b50239 0xe0a31bc38f0241 0xee41f6463987aa)) (q (w 0x76c12d46b3868e 0x5740a2814703e2 0xd14003414582be 0x5e426e415d8692) (w 0x60bc800082bf 0xa0212dc179069d 0x5e4271428182f2 0xd3e0bc84e6868b)))) (q (q (q (w 0x70226ec1790a39 0x5e40f141c182f2 0x78e19f848682f3 0x138e02781a30375) (w 0x139e05980bb0d6d 0x201c02985950471 0x10c43ae451d834a 0x23c04881548ebb)) (q (w 0x200620b85788123 0x20161f9840b05a6 0xc02293c3f30a4d 0x9a415f42818502) (w 0x89c1fc8488900f 0x151c27784f30913 0x12221b1c3630aa2 0x5f42674489891e))) (q (q (w 0x6ec00d81b682fb 0x133e1c483f0891f 0x77e0ef81dd0291 0xfea405c7890839) (w 0x407247d58faa 0x2046167828081cb 0x1c1a416c20f0ca1 0xd4178484189aa)) (q (w 0x213607b8238806b 0x214608f80950241 0x147e11a851f046d 0x1c1a429c0c30c6d) (w 0x30c09048558942 0x216617282f690af 0x1f5a42dc0bb0235 0x136c38340398072))))) (q (q (q (q (w 0x21761c382f08faf 0x47a3aec4450eb9 0x3bc119485f81de 0x1ee622287b890c3) (w 0x1c1c12584a10cd9 0x1c1e416869f09b6 0xe4433682490bbd 0x1c0c416869f0936)) (q (w 0x1c1c38184ad0e0e 0x1f2e15487ca905b 0x1c1c38184390ca1 0x4041c14707905a) (w 0x20b63dc86e48707 0xe2437282e50d95 0x110c222848090c7 0xd3c28c48658e0e))) (q (q (w 0x10e4432417b82f6 0xfec3c782f6869f 0xd3e1a786508a33 0x1c1c22185f10ca1) (w 0x91c3fb86868f1f 0x14c43b18465032e 0x16ec172804905f6 0xcfc3dc834b0dca)) (q (w 0x1be421b86f10d96 0x108c1a787030f1e 0x110c22284830902 0x111426f42fb8e0e) (w 0xbee17d865089bf 0x1c2c2ddc4d510a9 0xbee1a7870305f6 0x1a7c17d824d0cd9)))) (q (q (q (w 0xbee1a787030bbe 0xbf41fe80410585 0xff40e683fa8587 0x1c0c12782fa839b) (w 0x1be217dc5df069e 0xa5415e45df8eba 0xd3c2dd87028ca3 0xe24128811e8b77)) (q (w 0x1c82128c2fb01ee 0x127437846f98776 0x177a390c73305a6 0x177e17d82df10c6) (w 0x186c05683cb0e41 0x110c37c86510bfe 0xe3c36c86cb0e0e 0x19b442085df05f6))) (q (q (w 0x1bc22efc34f0e06 0x1b2c02084370c56 0x1f14066811f0902 0xfac1f7839f067e) (w 0x186c1f180ad0796 0x127c32885ff0db2 0xc4c18784450df2 0xbec26287070886)) (q (w 0x90434385df06d2 0x1c0c336824b0d3e 0x210403e85bb069e 0x942187c34f0e06) (w 0xc3c37280f70b46 0x16ec33682410d0e 0xbec1a7870300fa 0x1c0c25087d684a3)))))) (q (q (q (q (q (w 0x120a187c69f069e 0x1c1c221844507ca 0x18a21f1c445099a 0xea41f88443867e) (w 0x1b641df82d3069a 0x129436584a70de2 0xf8c11481210082 0x12d415f82730bfe)) (q (w 0xc4c184830f10aa 0x94438582fb0e0e 0xd3c12587028453 0xbee114866d0d3e) (w 0x1a1c1a782410e05 0x8a433682fb09be 0x1c2c41682510e16 0x108c432422984a2))) (q (q (w 0x14c42d42298452 0x13e42b183aa84a3 0x18343e586a485f7 0x128434543098cea) (w 0x9cc14b82ba861f 0x17e434086f70627 0x18243e58672869f 0x12842f143bf8cb2)) (q (w 0x1a8a222c5cb07c7 0x127433344df8942 0xb8414044f98ce2 0xa4c0e4456385aa) (w 0x16ee1148237051a 0x2ac1d183a70501 0xcfc17e86928157 0x8e4345428187da)))) (q (q (q (w 0x132a2ffc4db0bbf 0x67617f84b3033a 0x1a0230dc2950575 0x1a8a314c229107e) (w 0x1e1a336c4d909aa 0x8a42a44687893a 0xe941d0853a8a93 0x1a0440786988d3f)) (q (w 0x17e414886988d97 0x2aa36cc2290d02 0xb84169877d087e 0x18a434c443f869a) (w 0x1814276868c8c53 0xb9c2b146e58452 0x1b9435242cf859e 0x1a0441286988ac7))) (q (q (w 0x1c1415a86848de3 0x1be611487090d3a 0x1a8c34582910c05 0x1bda381c2290e22) (w 0x3cc29f46d98db2 0x1c2e25286f48e0f 0x209432d47218ce2 0x2aa3aec6730cb2)) (q (w 0x1efc15d409f813e 0x8a438b40ab8452 0x72611481c88e2f 0xa3a11dc2290475) (w 0x8a42b4428f8452 0x116e114845a8ad3 0x9b2137c22904dd 0x8a43bc426d8452))))) (q (q (q (q (w 0x9a611482688ef3 0x1f6a0e9c22903a5 0x8a41cc478f8452 0x1ce11480728733) (w 0x1fc23abc2290ead 0x8a408547b98452 0x1f5e11488128217 0x1eb23edc2291011)) (q (w 0x8a435647ad8452 0x1e11480068d5b 0x1ed23d4c2290f51 0x8a40fe47b58452) (w 0x2e114800a83fb 0x166a006c2290019 0x8a43df459b8452 0x1fc611488308f7f))) (q (q (w 0x20fa194c2290651 0x8a415a48098452 0x13b611484ec856b 0x6aa409c2291055) (w 0x8a43fa41ab8452 0xa4611482908feb 0x138227fc22909fd 0x8a40ae44e18452)) (q (w 0x516114814482bb 0x202a403c229100d 0x8a43c4480b8452 0x5f6114817c8f13) (w 0x39210cc21909e5 0x16ba047c071011e 0x7a43bc40e58b5a 0x8620f4c0ab057a)))) (q (q (q (w 0x7a426942198962 0x1c2c741e98f7e 0x12c604f83608453 0x134e003800d0ad5) (w 0x19423dfc00d0a7d 0x9cc3a0482b841e 0x24e0928092905b 0x694210c4310841)) (q (w 0x196c12685ce9063 0x19cc12685e4907f 0x90441285cc9083 0x7dc13448558b96) (w 0x934412865890b7 0x90414e4863848e 0x83c3aa82bd0c12 0x1cf639e860890cb))) (q (q (w 0x2196194886500f9 0x1174233840b0d35 0x151c3b184cd10cf 0x21a61a686930efa) (w 0x42a432c3c110ca 0x195c435c20f0fe6 0x2b412086e490db 0x904328868c90df)) (q (w 0x1a944368673041e 0x219643286570c42 0xafc436c2710e2d 0x1c5c15d4871857a) (w 0x21c40fb82010ef2 0xafc13b871690e3 0x21d61078873857a 0x384397c72f0c69))))))))) (q (q (q (q (q (q (q (q (w 0x198432c866906b6 0x17b243bc34d0f0a 0x17c443b80ad0482 0xfdc403871703ba) (w 0xafc14d8297041e 0x17c243cc20f057a 0x1e1443b848b088e 0xd7c2a7859f07ee)) (q (w 0x8741b14877869a 0x122c24484b707fa 0x21dc1208787043b 0xaf415f829704be) (w 0x13bc2b9859f041e 0xd7c2a8854d0a9e 0x12de1fb834d10f2 0x19c412088250d15))) (q (q (w 0xf04194807d096e 0x10c437f44b790ca 0x7cc38e863508b6 0x1a343bc854701c2) (w 0x1d043f9877d057a 0xd34368820f00e6 0x87243bc65707ee 0x83c15f84fb04be)) (q (w 0x153c27785730b3e 0x21bc1af85510a9a 0x195c38888770ce6 0x21941fb834d096e) (w 0x12de3be8692843b 0xf0410e88690d49 0x153e0cf8778843b 0x21c42cfc4a50ded)))) (q (q (q (w 0x8a2432c07d043a 0x1c5a437c00d0016 0x21e615d82bf0402 0x2194420886310a9) (w 0x13c0d648418782 0x21560de81b70be2 0x10dc38b818b08a6 0xa6c14b820f0cce)) (q (w 0x114c21b885490c7 0x114c20148558316 0x1de2432c4370316 0xaf243dc18f0cee) (w 0x21f6438820f10c6 0xa6c38b88550d01 0x90410782bd052e 0x104221485590fa))) (q (q (w 0x21940de8487059a 0xa0c0c5845310fb 0x19cc120868d09da 0xaf4368887b04ae) (w 0x1bdc21b820f057e 0xd34420807d10aa 0x110c3494841843a 0xb340de84870082)) (q (w 0x62c432820508a6 0x196c12086751026 0x1a643528437094a 0xd3410e88410c7e) (w 0x9d443c421d8782 0x210613584fe8887 0x9ac38b84ff0579 0x1f442ac87904f2))))) (q (q (q (q (w 0x1274325487f843a 0xaec14684fe9103 0x13fc3e44883857e 0x220c3e4c26b0fae) (w 0x19cc120868d110b 0x87443f86570ffa 0x130c23a84cc90ff 0x4d40b1447587da)) (q (w 0x87203dc0ed00f6 0x1fa412a41358942 0xcdc0b1c3af076e 0x90433a84d10a92) (w 0x1e740da43378782 0x2014315869b0082 0xfb419f849d0d32 0x1a4c0b1863f069a))) (q (q (w 0x75412084cd08ba 0x13442a4833703a2 0x4d432d82410cea 0x21fc10e86a50782) (w 0x196405485cc826b 0x1c00587be82c7 0x136c122868a843b 0x136c09a4337826a)) (q (w 0xb9441886fc8987 0xc5437e47bf85be 0x3342ff85a3032e 0x1b3a18ac22d06e2) (w 0x1d8c18a85ff8f7e 0x207c1ad85470e3a 0x195409a834d07ee 0x1c2c19b84c30e22)))) (q (q (q (w 0xc5609a86430986 0xff219bc2e706e1 0xaac2af44c387e6 0x157e25083148557) (w 0x1dfc2e180ad0b95 0x1efe12785ca8c87 0x15f420548318496 0xd343c2866106b6)) (q (w 0x13e4233866907ee 0x1334125845d096a 0xf0409a83150abe 0x9be1378474862b) (w 0xc5423ac24b0ce5 0xe4a09ac1350abe 0xf04254836906ae 0xe4e09a8315873e))) (q (q (w 0x1a620f4c1e90c7d 0x9cc0d5455f894a 0x1a8a0d5c0bd0ba2 0x91429584a110e2) (w 0x2f426d81e88ba3 0x7a61d483c10bd2 0x146243fc4db0bdd 0x208c34d82e507e6)) (q (w 0x12f425286990ab6 0x6ac34983ed067e 0xe4c1e084db073e 0x21c443f4519826a) (w 0x4d41d481e90a32 0x174418781e98726 0x136c29e451983d2 0x1e2c2a4832e8ba3)))))) (q (q (q (q (q (w 0x68c29e432f84fa 0x1f6c2a48097046a 0x5240a3822b03ae 0x9b43a941478e26) (w 0x51a0a4c2a70a92 0x10b41154147865e 0x1d3a0ebc18700a6 0x93c351442d81e6)) (q (w 0x14ac22284a110e2 0x1d3e11884d0888b 0x3a42a481d70a7d 0x14da0ebc239046a) (w 0xb9408d857f0082 0x69437e874f08ca 0x1b3c16981d7032e 0x14fa29bc7210d4e))) (q (q (w 0x14dc05a80c1085a 0x7a429584450942 0x196a0f4c3c10a32 0x17ac31d887509b6) (w 0x11160f481350752 0x19c412288550cb5 0x14660f4863b088a 0x4ec06f806f02a1)) (q (w 0x15c4287406f813e 0x1be1ac806f07f6 0x162c04fc739040d 0x198433383f3069a) (w 0x208c33483f300de 0x199c0e5865d089a 0x1be1d38671093a 0x4ee26882a704dd)))) (q (q (q (w 0xf142c0806f01c9 0x4ec2f583a702d2 0xf2426882850a92 0x1114338875d077e) (w 0x7a432e85190cb2 0x1be09a839f0782 0x3962e188750b9d 0x18f42f688750ce9)) (q (w 0x17a4148863e82a3 0x21d440d860c83d3 0xa9c40d85e6854f 0xd02153c15103d2) (w 0x1e5417b82f90086 0x1a4c17383710ab2 0xd341ac817901be 0xdc61d2810f00e2))) (q (q (w 0x204c1e2c8650ab5 0x216434d4445859a 0xd842a688230f2a 0xfb4349833f088a) (w 0x11160a881e9069a 0xa9c1cf887506e2 0x17ba1b8c15103d2 0x13c42a18371104a)) (q (w 0x4d41ca83a50602 0xf24087807100de 0xe4c0a883c1054e 0x209409d85ee854f) (w 0xf040a882a70e06 0xcda153c135073e 0x92c15340df81be 0x441a242a780de))))) (q (q (q (q (w 0x181a04ec461013a 0x1a2a19bc63d0f96 0x18ba1b8c67510aa 0xcdc1b88309056a) (w 0x18f4412863e8613 0x134641286a2866f 0x1a6c1b5809d0b45 0x1e5440280df05ee)) (q (w 0x1f342a3854d0e3a 0xcfc24e86f10ab6 0x13341f6845d0d26 0xcdc1b884d1104a) (w 0xd3418483c90a76 0x1c41ca839f0782 0x1bc0568393021e 0x4d415383a70752))) (q (q (w 0x1a4a04ec06f0496 0x27206fc5f310ea 0x722037c06f0482 0x1a9204ec2a5053e) (w 0xea437242a789b6 0x1bc153806f026a 0xc261208672854f 0x18141cf86a50356)) (q (w 0x91c2f281350752 0x4d626d806f054e 0x19420d5c27b1105 0x128438842a79082) (w 0xdae0378135066f 0xe4e34688850d49 0x1c441c9836b08e9 0x4d60378657026a)))) (q (q (q (w 0xc221c9c7fd0d49 0x1be037813506d6 0x23a09ac80f0e75 0x5f415c408f815e) (w 0x196a0bec297041e 0x1182184c6a30942 0x133212cc11d04b2 0x20e41b8436b8672)) (q (w 0x18fc15a8654872b 0x115c11d43a78c7a 0x2f40a482368793 0x195434586030ce2) (w 0x143e09c815089a3 0xd3e333834f0d31 0x173228cc8750cb5 0x153c3fb45378f5e))) (q (q (w 0x150e14b820f0572 0x20b42ad454f8bde 0x173a2b8c519094a 0x14dc2a780a50a86) (w 0x1f1403e85710c86 0x1c542aa873906b6 0x4d229bc34d00de 0x21c432c4135819a)) (q (w 0x4d42e745438cea 0x4d62a180cd101e 0x15b229bc07d0a6e 0x4e4184832f0fa6) (w 0xd64252834f0626 0xc4e28781390136 0x1f32197c2731105 0xd34189832f094a))))))) (q (q (q (q (q (q (w 0x1f428c807d0a1e 0x17bc1d484de8627 0x19c21a7c871065f 0x190c2f587b110aa) (w 0x1ce4189834f0cb6 0x1f438a85550e3a 0x1f40378537026a 0x172c43885ce826b)) (q (w 0x4d603e8135048e 0x129443884b70d31 0xd3438a85550e72 0xd6a1a7c07d0627) (w 0x156c34983f3013e 0x1a6c1a684a50d96 0xd3c066880f0b46 0x196a1a7c07d0a86))) (q (q (w 0x12de03e85431072 0x51e09c80bd028d 0x51c2f783a90611 0xd3c1cf854310e2) (w 0x156a0a3c07d096e 0x21a434c4309894a 0x21c430683dd094a 0x106a189c31301c2)) (q (w 0x1a6c13681a10862 0xfec0c083f30456 0x157c1a688670ada 0xea425e85ef0612) (w 0x1c7443884df0d26 0x156428485550e32 0x2f419741a18e2a 0xc4c43881a10613)))) (q (q (q (w 0x4b40a241a180de 0xdb421f85ef025b 0x1ce438c871d0f9a 0x156c14085330a62) (w 0x13c29e84a50d32 0xd3408d804100a6 0xc24349810f00e2 0x374071860d07ba)) (q (w 0x21c40d080cd01c2 0x51c03e8313073e 0xd6a06ec06f026a 0x68639c83f70f0a) (w 0xcec15e855510c6 0x17ac1d4873d041e 0x196c42a88750ce2 0x4d40a3807d01ba))) (q (q (w 0xf8a06ec06f069a 0x4d606e84db049e 0x170c05c80c70b19 0x37409a87be828f) (w 0x172c26d83e2826b 0x1294250881e8503 0xc3c25085fe8613 0xd6c2a3871d06da)) (q (w 0x914295834d0612 0xc2603780dd09b6 0x1c542aa81a109f1 0x1df427c41a1869a) (w 0x174a187c661069a 0x151c38e836d0b46 0x33431d834d061e 0xc2412286590342))))) (q (q (q (q (w 0x68603780dd09b6 0x69437e854b0819 0x3cc0eb81970462 0x14ac250868b0e42) (w 0x75e38a85590a12 0x30425087070d15 0x1b3a0ebc1d7016a 0x18c4268872106de)) (q (w 0xacc0eb84a1021e 0x13ac1b641d78562 0x119417283098afe 0x1b3c0cb81a50dfa) (w 0x128434587210bbe 0x75c066852b069a 0x4d403780dd09b6 0x2c20ebc0dd048a))) (q (q (w 0x162c1b98091004e 0x1ab4334866106de 0x1c4358801100a6 0x55c2aa8739021e) (w 0x9e38a855d0a22 0xf242f5836f0cc1 0x13e424e80270fb6 0x16d415882b3077e)) (q (w 0x9e338863b048a 0xd3417082cf0961 0xc2423240918746 0x65c33486610ba6) (w 0x81427c85f10472 0xd3432c87db08ae 0x9c06686710c76 0x136c0d0839f03ae)))) (q (q (q (w 0x91403780dd026a 0x85c049402781ba 0x1edc42a85e28127 0x15542e780e50e72) (w 0x1f41a68715049a 0x37610082bc8163 0x1734072c2970fb6 0x8da09ac24d0b9e)) (q (w 0x35c066873b053a 0x2c4066813482af 0x904013807d00de 0x12742ed40b1804e) (w 0x207c20786fc826b 0x9c12580b08343 0xeec155826e8163 0x1a6c14885fa83af))) (q (q (w 0x1a7c3be86d9081e 0xb9417082e7068a 0x43c038834d05be 0x8c42a587ce842f) (w 0x10dc0c881b9032e 0x1ab434d84150db2 0x21d412c8461022e 0x5440f480df069a)) (q (w 0xbe416683c484b3 0x9be08d87db0082 0x9bc066822504b1 0x15643ca88390bde) (w 0x7a406f821706da 0x26c037834d02a2 0x9c05680af0142 0x85e01382410162)))))) (q (q (q (q (q (w 0x20e412cc5a30d35 0x1f40a880df05ca 0x1c541b68241019a 0xd3410b85470e3a) (w 0x85e01380ad00de 0x9be07486af08c1 0x9bc11d81df0fb5 0x4ec1ec83cf04aa)) (q (w 0xad43e5862d0bde 0x85c12081510e06 0x2c4013809b015a 0x1c0358022842f) (w 0xf641e780530176 0x111429e82cd0322 0x20e41b085ef0f9a 0x1f142aa839f0e72))) (q (q (w 0x33407480f30e2a 0x8e0a881e9069a 0xd843e682cd10c9 0x1e74210406b869a) (w 0xb7c137c2e50d36 0x1ac2a3871d06da 0x7a406f834d10ea 0xa5c06e406b82a2)) (q (w 0x37403585ee81bb 0x5440f480230fb6 0x1c5c0ee85f08047 0x83c17282bd0d06) (w 0x1ae07288790cf6 0x1f4035826f0d25 0x1c74066836d05be 0x1edc1d485470f8a)))) (q (q (q (w 0x9c037834d0046 0x9c12082170162 0x1ae24e87cc8047 0x1c741b682e504b1) (w 0x1a8a058c06b0a8e 0x155439c839500d6 0x37e1d3834d0e2a 0x37435180b10d25)) (q (w 0xdc406f80cd0fb6 0x8c120834d074e 0x8e013806f042e 0x2c61dd81df0475) (w 0x120206ec3dd03ad 0x37e2188467040a 0x1a2a072c00b09a5 0x92c01141518342))) (q (q (w 0xa340e44023804e 0xea443b859e804f 0x20b443586050c42 0x19cc1c987110cae) (w 0x68601186a50cae 0x1c420ebc7b70ac5 0x220c39c81d70f92 0x1c5412085550d1a)) (q (w 0x77e3528657069a 0x195c17285a30dfd 0x155439c81d683d3 0xd3434681e906da) (w 0x77c06686d10482 0x75e011806f0342 0x7a644187970fad 0x1c440f482410d19))))) (q (q (q (q (w 0x6840ef80cd03ae 0x8c32b806f0d4a 0x8c19b84db00df 0x8e011806f08ea) (w 0x18ec01184a10825 0x68626a802280df 0x1a2a0ebc7fd0bc5 0x1bc0d080730ffa)) (q (w 0x1bc0d081d7048e 0x220a0ebc1a109be 0x91c32c81df854e 0x196c2e586710c12) (w 0x8c1e5806f03ae 0x68426f42178342 0x13540d586708477 0x91c32c865b0c86))) (q (q (w 0x124330426f8b96 0x1c542ae85050226 0x5bc0ef860901ae 0x1fd40d585af0bd6) (w 0x196413781a10ce2 0x75c32d85cb048e 0x75e0378023042e 0xda43fe886b0fd5)) (q (w 0x1bc0d08023098a 0x13c076811a842f 0x4b6073812c84df 0xa3a10bc2170475) (w 0x80615d82bf0402 0x9ac147c4ff0215 0x19c2148c20104f2 0x182414882a789aa)))) (q (q (q (w 0x8c1e582170cb6 0xa4c013421780de 0x1bf420a86f4804f 0x6d42e38181031e) (w 0x59c1b7870a8527 0x207414980550b7e 0x42c14281eb0c3e 0x1b3c27f8073057a)) (q (w 0x13a413882670f8e 0x85c0d0874104ea 0x1f520b3c06f03ae 0x59c11d41d7888e) (w 0x6ec21b819482cf 0x10dc240423b836a 0x162a149c6670e4e 0xfdc3be836f027a))) (q (q (w 0xcec2aa87390526 0x1f5c14281f301c2 0xafc15e86590bd6 0x83c40486090ee2) (w 0x198426a86710522 0x85c0b3865b069a 0x2042037c02300de 0x1364037413d85aa)) (q (w 0x2024306406f8046 0x18a437a41678c3e 0x1a6c0ef86fc842f 0x1364158c5a30527) (w 0x23a159c0ef09aa 0x15d41b084110052 0x14cc29887390ec6 0xfb4172833f05ee)))))))) (q (q (q (q (q (q (q (w 0x135426481670566 0x1bc1a6810f09b2 0xe7c01183cb0782 0x23e14886748053) (w 0xace33a82910d15 0xa430584d909aa 0xa601183cb062a 0x1db2158c2e50561)) (q (w 0x206404e866d0862 0xad607781a510c2 0x19b40e484370ed9 0x65c4308819053e) (w 0xa4c2058411042e 0xac417b833f056a 0xf040b380ef03da 0x7b626484d50796))) (q (q (w 0x20fc2e281df0bc5 0x9341e5821b03da 0x15343ca85470ec6 0xd6c26a806f0496) (w 0xa6011834d0052 0x135401482b30c15 0x8c1e5806f0496 0x1b3c0ef86928053)) (q (w 0xf2c037824b02ce 0x7b6011802909aa 0x173a149c09b0235 0xa7e2e285e303be) (w 0x19ea159c24d0b99 0xfb2014c02903da 0xa403e41ed8686 0x2743c181c88053)))) (q (q (q (w 0xb3e26c8022856b 0x77e2ad81df103d 0x219416ac09d046d 0xb3426c81df01de) (w 0xa601180290342 0x6840efc4d902cd 0xa601183cb0052 0x23a184c20f0ad1)) (q (w 0x182c0d0868b09b2 0xa601183cb0052 0xb3c14f824d00dd 0x68401480230796) (w 0x1f403780290566 0x23e29a836c8053 0x9ec30d429f8562 0xa7c36785f30d26))) (q (q (w 0x9ee077811b0082 0x19b42f784e10d35 0x674142876b09b2 0x1004223844d037e) (w 0x161c259851b058e 0xb940bc82fb0b06 0xe7c1a682e705c2 0x87c11280ad0046)) (q (w 0x16942aa871900de 0x54a0cec71509d6 0x12c1cb80830102 0x42b284f70756) (w 0x2b4050807102f2 0x5dc0954001815e 0x15842b285070a26 0x144c0bb40818756))))) (q (q (q (q (w 0xe5c1a081530a8a 0x10c012808105fe 0x67417c82f70002 0x28401184d900e2) (w 0x1574288806f015a 0x638a85590f2a 0xb94207849d0df9 0xc6c17b821705be)) (q (w 0x13640d080010632 0x1c6403782250046 0x1c542ac87950aaa 0x6ac36740018052) (w 0x33400085f30d26 0x2b413d8167021e 0xd34014809b00de 0x601181a109b2))) (q (q (w 0x7a4012c4ed0c05 0xb94047404384b2 0x1b3c0f486928103 0x10402180810107) (w 0x26c05680010236 0x684014806f069a 0x962000c02309b2 0x168c37e404389b2)) (q (w 0xb9402181e9011f 0x10e0668083019a 0x1ccc2a3871d0e2a 0xd3426c800106c2) (w 0x60d080290046 0xb9434184310839 0x2b40f9873305be 0x19ec2f687d703d6)))) (q (q (q (w 0x83c3b882bf057a 0x1bc01184d90cea 0x684000868b0052 0x178c0d585ce8003) (w 0x4ae10d80a90c86 0x168c2ee82e50ba9 0x1c7438a824d019a 0x4ac1b087330a8e)) (q (w 0x1bc011834d09b2 0xacc00081a10052 0x1a6a000c06f0002 0x18a420785fb0356) (w 0x77c07782b08257 0x54409580910126 0xd3416982e705ca 0xb7c26c83590582))) (q (q (w 0x9640480248123 0x24434988090d9d 0x1c542ae85550e72 0x10e26c804309b2) (w 0x1ae26c806b0cd9 0x219415e828d0505 0x9409c87c9041e 0xb4c03582171106)) (q (w 0x1b3a035c4d9059a 0x1ce40358693110a 0x1364021836d0aaa 0x1bc10d8023069a) (w 0x41ac81a10052 0x1ae415861e8087 0xb4c12681350bc5 0x9342ea409180de)))))) (q (q (q (q (q (w 0x68403780430122 0x1c942f940438002 0x2048c6930d9e 0x684021868b0d0e) (w 0x19d4392868a8003 0x23c0f482588087 0x23c1728082811f 0x1c541b680cd0496)) (q (w 0x1bc1a685470e3a 0x19b2041c1a10052 0xb4c10b8025093a 0xd7c05684d90122) (w 0x684011808306b6 0x961a6806f0002 0xb7c34184311015 0x1c7433d836d05ca))) (q (q (w 0x1f5c1af81f30a8e 0xaf4056827904d6 0x10c10785ed057e 0x9434584d90cea) (w 0x8c1a681a10002 0x1952000c02900de 0x136426a863f1012 0x601180010c7a)) (q (w 0x6000824100dd 0x135434e87fd0e09 0x19ac000864f09b2 0x21c434e40238002) (w 0x1c24335864f09b6 0x19ac18e80010046 0xeec09d40238002 0x220c42d878e804b)))) (q (q (q (w 0x10e12580228053 0x1c12037c0b10fb5 0x1e02041c4d51012 0x23e3db83a904c6) (w 0x10ec43a85fd0df2 0x1a7404187090882 0xd3412086850086 0x6000864f0046)) (q (w 0x1ada011c0ef0239 0x1192021c0ff01f2 0x107a041c6350e6a 0x1782048c4331092) (w 0x972049c601014a 0x1adc0e480b1812e 0x9b41158713030e 0x8dc11a819f0346))) (q (q (w 0x126c095c70f0292 0x1f4420f41358002 0x7442a441518122 0x1df20a9c235036a) (w 0xdd4334409f813e 0xc07980c882cf 0x3b435b40c9812a 0x11ac20d417781ce)) (q (w 0x6861d88592833b 0x1e8a097c12f0391 0xf6c2c941ab8172 0x77e1ed81ec837f) (w 0x7b61a6872f0ef9 0x9bc08d80530d6d 0x87e0278540842f 0x966029804f0a7d))))) (q (q (q (q (w 0x97605e826d0455 0x1392137c1970371 0xb9420582f708ba 0x42c0ea82be84f7) (w 0x2440018194853f 0x14d431a42b1839e 0xb1e33086690ba6 0x1054041818104dd)) (q (w 0xac40dd4083869a 0x1d641ad426f8372 0xb3e26b86a08563 0x180405e812b0052) (w 0x16943cf412b8752 0xdb42ac84eb0a12 0xb7e17583c708be 0x4ae000812b0e51))) (q (q (w 0x27e1f9834d013d 0x1bcc35f86fb0d9a 0x426b870f094a 0xbfe03986a085d7) (w 0x4ac394800105d6 0x126c00086890bc2 0xbae16986cc8257 0x1afc37d83f3087a)) (q (w 0x4d404d84a50de6 0xa435084d70e1e 0xd341d484bd0c02 0x135c17f41358002) (w 0x35c39b861c85ff 0x7b4366430f819a 0x129435f86f30df6 0xbfc000870f061e)))) (q (q (q (w 0x1a243948001026a 0x4ae095849b0002 0x81c09ac4bd1065 0xb4c1a683f3013e) (w 0x1064425841a813f 0x1bec23384310c4e 0x1c3c1b486cd013e 0x1294379800109ae)) (q (w 0x111c15842ff8002 0x1d8c16983f304f6 0x1df42a687950a8e 0x10dc43d42b1869a) (w 0x155439c877d0de6 0x18741e580e10e2a 0x21c43a0886b0e1e 0x18041d4834d0d9a))) (q (q (w 0x4ac17f86a1105a 0x4394412b8002 0xee40d0412b8256 0xf3c1ec85928343) (w 0x4d609a855485ff 0x542187c49b0255 0xea41588669034a 0xa424b85eb0cce)) (q (w 0x19bc330843906d2 0x7ac0ce41518002 0x18aa0cec269057a 0x6f42438041067e) (w 0x1824085829f03ba 0x17ac1fa83a90796 0x36c330820f033a 0x1e9c2e581510cb2))))))) (q (q (q (q (q (w 0xc4e000866f0872 0x19a416380410105 0x1e143338661069a 0x20c18982be8107) (w 0x196406d820f0cce 0x10e43d385cb02a2 0x196c24b80010cde 0x20e000866f09ae)) (q (w 0x199c1ba809f0cd1 0x20c3398661092e 0xc3c33880010cde 0x7b409a86348107) (w 0x43a6409f87e6 0x21ba041c30f0106 0x189209ac3af076e 0x18d420a85550e72))) (q (q (w 0x5461f982d3069a 0x146c1b0822107f9 0x149a110c7390e32 0x6e4180818102f2) (w 0xac020832d032e 0x15e417c82f708ca 0x54417282210a66 0xb4c041834d07e6)) (q (w 0x88607785a28057 0x142a096c12d042d 0x694048421782d2 0x3b407385408123) (w 0x69423286fa81cf 0x10cc36340ed832e 0xc3e3e882ca858f 0xc4e00084d70e19)))) (q (q (q (w 0x7b418ac4b907f5 0x1c641f982d302a2 0xc661a686350aaa 0x65c118854b0821) (w 0x1bcc21b81910372 0x18d42ac85090632 0xd3435686fb05ca 0x14c36680cd0002)) (q (w 0x1c3c38680830b2a 0x42f086a10626 0x60429386f2863b 0x68c27181b5086e) (w 0x46c04d80b30d6e 0x1bec10b860104a2 0x1f6c102834d0d5a 0x15dc07641818002))) (q (q (w 0xb6210bc00105a6 0x114c4328487068e 0x6c417282170de6 0x14c2d182390df6) (w 0xd5c10281810082 0x440d861d0fb6 0xc4c387870d0106 0xc7436680010d42)) (q (w 0x20a0c0c0010bc2 0x434486a1047a 0xd0c2c941818302 0x1acc0a283ed0262) (w 0x85e11e8688828b 0x20a189c4d70e1d 0x1a840c0831d8492 0x10dc43e41818002))))) (q (q (q (q (w 0x13bc11383f90de6 0x8542a8854709e6 0x2b43db83a9011e 0xa7c300868903ba) (w 0x97c18486510216 0x1bea197c20f057e 0xcde1b682e50b46 0x151c3e2871d019a)) (q (w 0x180405687b70752 0xd21a0c34d09da 0x171c40584850686 0x132c20486fb0862) (w 0x14a428d85a5045e 0x1c542ae855509d6 0x85407081c303e6 0xf2c1a08689055a))) (q (q (w 0x1c3c257832f0c3a 0x95c000834d06d2 0x83c15e8285057e 0x37c39186fa845f) (w 0x77407080ad0752 0x1c5c30e86890c02 0x8bc3aa883910ea 0x83c00082bf057a)) (q (w 0x1c3404180010d9a 0x17920c0c1810002 0x1a6a117c5cf09ae 0xcbe34786990056) (w 0xd062d180ff0121 0xe941d084d7065e 0x60424b843906d2 0xd0434d432f895e)))) (q (q (q (w 0x10e41b486990562 0x60419784d7092e 0xcbc26b8692865f 0xd0612486a4865f) (w 0x1d441c8822f065e 0x173a117c1810106 0x86c3c9432f89ae 0x213c1978083069f)) (q (w 0x17921acc22f0302 0x86c11783590f26 0x8be0c0884f0106 0x35c1e583530a8d) (w 0xd3426b860d0f9a 0xcbe041832f0152 0x125c19783410bc9 0x8bc0c0884f0106))) (q (q (w 0xac38c8314845f 0xfcc1d283a1040e 0x17542ee82d30562 0xd3424b83750bb6) (w 0x1c40c0884f0872 0xc6434d402b845e 0xc7439d86990d26 0x1314041849706ea)) (w 0xae0158181045e 0xfcc13d84470879 0xe3 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(11,936845489248256133),(12,792726454291046533),(17,972878135497531540),(18,1148557008100057245),(19,106115691372716),(20,106115154387101),(21,623979814474735665897890570325),(22,124824173590529663033212935),(26,117661570228361),(27,113260906135695),(28,118758464233607),(31,59848580340445931772117127),(33,9150409306713055330424),(53,9298028308494352875550),(55,9408978988913447321748),(56,3992279879552103317006474286073428346273300500),(57,12953510069),(61,549711271537546043973914738823),(62,168),(64,257522661479593917990119702536),(65,761165517469425716),(66,6494042135699504857224),(71,37783433354946641343717405),(72,9187518997881305768070),(73,9150287705672744869909),(76,986374640124461203),(78,105015642783903),(79,20771297059784266967696001725559767062),(85,1148524020469506196),(88,855787295843999891),(100,7822243731756700311687),(110,1148557003871985814),(111,1148547662855119017),(114,981897982156128310),(115,9371662145907978174590),(118,7261716711681375559422779744510025),(120,14429708441),(125,968373436358566035),(130,963857191877664901),(131,963870386419859607),(133,106114684649631),(134,999917878961954969),(136,257517825444211009154460098580),(149,9150400305008204243029),(150,41210571109009102999069938900563820664),(151,9408686249990872621213),(153,1148556459015700687),(154,1139532215585505332),(155,56826376422338053885018252),(157,9408979010358152192157),(158,2150158272886700121074969509773318),(162,614085362985820779363846750328),(163,6678405983748827086872),(164,77076068480927015890034836),(168,302088503152122026567689216022),(169,77075994693944123780792456),(171,55313005218724215127220247),(174,119860794368133),(175,1751936540138848260),(176,12617964804669589348377),(177,6715425574331791884309),(179,1148554806257565748),(187,9150301217023463555192),(188,15089819494550180372486),(189,59485062437019034444379789088444694532),(190,1148557006153900201),(191,15385156568508619440178),(192,9298275998772914479189),(193,15975623494759893843988),(194,1315079681447600132),(201,99517413433477),(205,972877035583185029),(206,8560329687830711632029),(208,1117014217448464504),(212,127005875159175),(213,815238954265788563),(223,9150589483137300160632),(224,1751958533056086060),(228,12483674284),(230,881501563393400308432514744324),(233,9298230997419579539660),(235,586815014419263926450411569160),(239,14765645983),(241,129757942775889),(244,1139516820879122582),(246,31133566511758590756855830),(247,16040517807),(254,106115355779217),(256,106115489931423),(259,1030043185543823513301073674313),(261,936843839980814476),(267,1116992771199606837),(268,15237573608719084118071),(270,1135026966690889852),(271,76773025234156882953797758),(272,1040432130579226777),(273,127558852092039),(276,65894058146388948185825332),(285,54408155911284314405404804),(296,761194658957279365),(297,972895730301067417),(298,981897982156210240),(300,9297920205609078169724),(301,262468981064678267941168398340),(302,815247201072816281),(306,1144014369299832886),(308,106115557081245),(310,103915996954781),(311,5050894465311373113922152805220488),(320,684613668176298008),(327,869296994207998111),(328,139101174309023),(329,84122706968597),(332,13208364209916567396422),(334,869299739899117598),(335,106114684592287),(337,815235655193903188),(339,1135006070667681844),(341,1148539962515513494),(344,574435614100210621241642098761),(345,819738703185756213),(346,67102135280663800726134934),(347,628931877564583126819287711902),(353,484616593549198387544603745687694238883908),(355,1121524411662123080),(356,887309742174822532),(357,109411205955716),(359,1116998269227999352),(360,107599010100150317097787465),(362,100616857968790),(363,15385147564608570695757),(364,116561924366468),(365,125358017388676),(366,125358554259588),(367,38387232159450403762200638),(373,1116958685064241221),(375,126458200178887),(376,117661570228358),(377,126457663250566),(381,307041169708493860410606764060),(383,1148554259388268664),(384,15053020595190753755202),(386,112709740839044),(388,106114214781085),(389,113809252466820),(391,109413689081988),(392,120406322233476),(393,1144050653183541313),(396,2535558723118196651330077731495958),(397,13134550210374026240036),(399,8560081976655523029127),(402,130857454641328),(404,17114341557),(406,13208337187768711651407),(410,1144045712428376238),(411,56829527310523996209794495192050057289),(413,12617996332616766644255),(418,1787965337157812228),(423,105565330513945),(424,118757524668551),(425,1860038328989687830),(426,12618036865012607426579),(430,28413151353713249686683668),(433,170161456236156128327495548679529095905300),(437,140202632405191),(441,31133566520765789206003734),(442,17114800359),(444,14966907031),(446,986407080079966358),(449,999917328065290399),(460,12953551007),(478,139101979771037),(506,75261388078547860724064278),(511,16711868585),(523,1032473428562000832011971362869),(534,100616656593031),(538,140202632265903),(545,1148557006153883817),(557,9298230997419579277484),(562,13208332683068834390054),(567,12953452605),(569,9372008966515296960686),(572,13208620914545437368393),(574,102762421323924269040902169),(580,51177813389013529809865595747207389204),(581,63140865368410444705342629295335899156),(582,972895729294188692),(583,1044931881915957381),(585,12618036868861838041110),(605,972870438513442949),(609,13134550211474074664996),(615,120960709165209),(622,1783483730447679532),(624,9335115477817450897565),(627,9150292209824074612856),(629,3514711),(630,12953510045),(631,3547445),(632,14352044320389790793794),(633,1860053722890649650),(637,1144039658134085701),(638,972895729159970963),(639,106115355779241),(642,3547417),(644,3481959),(645,2535556242401824443232662807896093),(646,3547421),(648,3547423),(651,3252517),(654,614088385706306278547459874936),(655,1035932380182200488),(656,3416373),(657,272378244514564324466885181462),(658,10810269458237556883522),(662,92368775725188),(663,1026900988382969956),(668,954843394345042004),(669,14610298737421724516418),(670,864771401797632064),(671,1134987379439861884),(672,1143994578694602878),(676,140200551833772),(681,17114259631),(683,140202229817494),(685,1026926273861558336),(691,963850593599782998),(692,106114684543133),(693,819735405523927094),(695,1540282755446382662),(697,3481957),(701,38386789365533937760411668),(702,2941269),(706,1035908187637710950),(708,118757524684933),(710,684627416702812184),(711,810728206269186100),(712,657604719426961424),(713,1117012568181407864),(714,9150409303414520447096),(715,1044962120432017577),(716,3416445),(717,140202699489415),(718,16980123816),(720,3383679),(721,127005875314838),(726,14899970193),(733,106115154411670),(739,127005338443912),(744,7084207323526202368121),(775,711649014467035166),(785,972895730300788883),(793,954862087519248519),(794,12618036865013211799574),(795,117108257226888),(796,140202162569366),(800,1148538865755807952),(801,810733705034899477),(815,1144039658134380649),(822,138551351042169),(827,1044941228167471268),(828,1026907584580100126),(840,139654889152577),(851,824251650810216583),(852,140202498261199),(853,15385134050509878386741),(854,1148544910854791304),(855,544759511306613043529272934533),(856,6752319063033396625460),(859,1116972980930379896),(860,7969961814377993781383),(861,17114652862),(862,16711999641),(863,140203236188329),(905,846776247090651269),(906,1540282755446382614),(907,140200686117036),(908,3416421),(909,1148536666665377990),(910,3383639),(911,17114456254),(913,31133234447846165530722324),(914,139101174309021),(916,12147720312),(917,119307280253000),(918,119305065267224),(920,1544781406935744532),(923,140200014766230),(924,3416405),(927,8486502191234995634310),(928,12953551017),(929,14765719757),(930,136901278269492),(931,16711122996),(932,9150274193224595308596),(933,16979230772),(936,16711876777),(938,140200685994143),(939,105015844151461),(941,118761685901462),(943,257517220870620737397615394824),(944,136899466543252),(945,3383655),(946,1139541563179573424),(947,761192459732680849),(948,9371806280889343991966),(949,12953567401),(951,9371635123209427206198),(952,139101174366365),(953,3121509),(954,972863841443577989),(955,15680200877151237996552),(956,106115557138606),(957,12581147876616525348872),(958,12544240884268099321929),(959,810733700538114069),(963,1026920776303419446),(964,1040433780048076967),(965,7084401004151520624668),(966,103367843513964111937658905),(968,100067638255641),(970,3481929),(972,227806659411078104409348145160),(973,227806659927586938473215590408),(976,6715326459403781218327),(977,716158662482231443),(978,954848893111279751),(979,16712007833),(980,106115490046097),(981,972895727280783495),(982,106115624247441),(985,12544348967910376710169),(986,140200686092433),(987,12544348966810663952413),(988,12953551031),(989,122060287959175),(990,9150553435095270719608),(992,140202162528439),(993,9372062948129113825311),(994,3468402264857574031380),(997,17114259615),(998,102767107247278954608328724),(1000,13356163207),(1002,267426484283635815526437519368),(1003,139101174472878),(1004,8486475152042495254678),(1005,140200014872726),(1006,16712007895),(1007,703177750965524787600768081940),(1008,14899937487),(1009,14497276111),(1010,122060489293981),(1011,1062977070777794597),(1012,2089167),(1014,16711999704),(1015,106115624198311),(1016,12953534641),(1017,12953493677),(1019,140200686051494),(1020,103366240837765),(1021,118207768871048),(1022,139101174407337),(1023,106115154305174),(1024,888872384004896720123672952885),(1025,8191210148874180280465),(1027,106114684666013),(1028,16980123831),(1029,71939646596761015184359593),(1030,17114579151),(1033,140202632208556),(1034,1135011022027219100),(1035,12618036868861838114889),(1037,140200014766233),(1039,1135032458745126981),(1040,1144034165945630846),(1041,17114652894),(1042,140202632290487),(1043,1148545463832150192),(1044,13134568226422474448964),(1045,106115154387103),(1047,140202162446495),(1048,98966248038465),(1050,118209782292615),(1051,1148538315999994054),(1052,140200686051497),(1053,107598235323386772274618404),(1054,96766755192968),(1057,16979918968),(1058,16979918900),(1059,16979918932),(1062,118209782268057),(1063,16711491737),(1064,118757524660360),(1065,117108257128581),(1066,140204712665257),(1067,972894627769155717),(1070,1121515618052923526),(1071,972878135497531528),(1078,1148524020670898357),(1079,981897982156111924),(1080,140200686035113),(1081,140200685994141),(1082,140200685936797),(1088,16979918948),(1089,106115490046121),(1090,139101174423721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720930,get4 s2720930 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720930 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8be1b08497103d 0xac35182490bc5 0xae0c08083109e 0xe4413dc4330959) (w 0xc760d88238862b 0x694048822304dd 0x1d5a137c4970866 0x213c2ee432f8542)) (q (w 0xe4418e811e8683 0x10e4158431d8f4e 0xc7401485c30752 0x1d4218ec319019a) (w 0x9bc1a043598e5a 0x41b48359063a 0x67415f431d8436 0xea41318362833b))) (q (q (w 0xd6610d86430b86 0x12bc1ac820f0339 0xd6610a82d3069a 0x17341ac83750bc9) (w 0x116a1acc4330f4e 0xc741ac435f83e6 0xb1c25643418682 0xb1e00083410e5a)) (q (w 0x47c04d80410ebd 0x170a1a0c3910ec2 0x10e415883090752 0xd042e680e10b8a) (w 0xb94169831d069a 0xac61638319019a 0xac439687510301 0x60401580830002)))) (q (q (q (w 0x1a0c1ba868c8563 0x78e22381e2858f 0x98c04784890586 0x1e542a884ef0752) (w 0xb4c1b0854d0ae6 0x9bc01485fa8587 0xaf40e1835e8613 0x8fc2f64319900e)) (q (w 0x86c25782c30612 0x10e410780a9069a 0xf0438a42c386d2 0x1bfc184c157104a) (w 0xabc10d822d04de 0xb4c1b085470e3a 0xc761b480a9069a 0xb0c18e823f058d))) (q (q (w 0x10e4107831900e2 0x1e542a3876307ee 0xd3416983610a9a 0xac40c0802b0152) (w 0x7bc19a40718106 0x111c0f7c481090e 0xb0e26284af011e 0x9bc16183090da1)) (q (w 0x151c38e823f0cf6 0xda418c85f30f6e 0x83c157821b069a 0xfdc0c0802b0872) (w 0x1c603880830562 0x60424b884f0bb5 0x1e9c2ed42b180e2 0x10e410782c28613))))) (q (q (q (q (w 0xda413780290bf2 0x1a02161c21b069a 0xac24b82c3047e 0x20c15880710302) (w 0xc6624b86c48587 0x9bc37681570c69 0x151c11f871d0d02 0x1bdc43a85f90f6e)) (q (w 0xabc10d834d06d2 0x20c1618319092e 0xac403881810056 0x60442785e280e3) (w 0x1e34035415780e2 0x1b3c1b4826f0dfa 0xac611f868a855f 0x86c2a3871d055e))) (q (q (w 0x604015834d045e 0x20c0ab80a900e2 0xfcc20b820682af 0x1bd440f84330dfa) (w 0x1b3c1a684970f4e 0x1ac06b8634840f 0xd341b4826f0dfa 0x151c38e82b10d9e)) (q (w 0x86c1a6881f06c2 0x125c10385e30152 0x60401581570e22 0x4b2015c08300e2) (w 0x1c3c1e5861d01de 0x1ae1dd83c10276 0xf2c02986ad0e1d 0x8842d1861d0b2a)))) (q (q (q (w 0x151c38e86350df6 0xd3436682d306c2 0x1804035821680e3 0xac041809b015a) (w 0x164a096c0010bc2 0x178209dc3af076e 0x85c096800100e2 0x1872038c0010106)) (q (w 0x1a8414888550f86 0x3840a2861c825b 0x18041dd806b0d12 0xf04000809b015a) (w 0x3b411c406b819a 0xb4c1b085470ec6 0x1ac066834d0d9a 0x1c410b80010bc2))) (q (q (w 0x40158083025a 0x1c6077829280d7 0xe5c17d82250635 0x1874144816d02aa) (w 0x12c11e868900e2 0xb84020815f09ea 0x1df417b82fd05ce 0x144439c87190f2a)) (q (w 0x1c542ae85550ab2 0x1ad425a834d0e1e 0xcfc05780a100d6 0xfac39682d307da) (w 0x2b4300802b0776 0x12e00085e10106 0xac0258025042d 0x404180ad0c02)))))) (q (q (q (q (q (w 0x168c04086fa804b 0x11dc20e404b8082 0x13842ca8379091e 0x542038c5a30862) (w 0xfcc1728523098e 0x1b3407680710df6 0x1564284823d0d12 0xac1dd870f0e2a)) (q (w 0x404180ad0c02 0x3a435785948103 0x164c10b83bb00de 0x2041ee83d9079e) (w 0x26c0568601004a 0x1ac2f0802b0106 0xbac1b040258002 0x1c542aa87390103))) (q (q (w 0x1ac0128001069a 0x2b43928600804b 0x155439c80810143 0xd3401286a10e2a) (w 0x4035802b0106 0x12e025811a804b 0x15bc180817f0aa9 0x1bec1f982e505be)) (q (w 0x164c18b845509c2 0x5e40ef814507a2 0x38414380e30c3a 0x1c3c0258689042a) (w 0x26c03586b5069a 0x2b4300802b0776 0x9406686cd05a6 0x12e00080830bc2)))) (q (q (q (w 0x1874070806f0d11 0x1a82037c0cd01ba 0x1804037804b0142 0xac041809b015a) (w 0xcda025c0250002 0xb4c1b085470e3a 0x334366806f869a 0x1ac04182170002)) (q (w 0x12e02580250002 0x7a430e80e10d11 0x33402586a10522 0x96000802b004a) (w 0x94025c49d0de5 0x924012c0010056 0x2214015406b8106 0x206000806b0d42))) (q (q (w 0x20404dc23f0d11 0x960008083004a 0xae01284950055 0x194a040c2c10279) (w 0x28624a8001004a 0x2b433b81830ab9 0x180412f87d70e2a 0x18743b882bf01c2)) (q (w 0x194c148812d041e 0x108c4048689042a 0x194a057c0a1092a 0x2bc06ec66f0ffa) (w 0x113c0ca40e3892a 0x11ac0db848f0902 0x9e413587d70f12 0x191410d820f0e82))))) (q (q (q (q (w 0x1a0a076c0a10846 0x3b43268241110a 0x1d0442280ed81c6 0x4b413a8660825b) (w 0x1d0444040ed81da 0xbc209ec42b025b 0x113c19885db063e 0x11ac24284811016)) (q (w 0x9e43c4820f0fae 0xaf20a2c36904d6 0x1f5c227848103e6 0x4f40a286ed041e) (w 0x108c076842b1102 0x1b24050c0e30142 0x10ac24e86ee81c7 0x284380800101c6))) (q (q (w 0x125436640a1892a 0x3b63a0864481c7 0x191412088850cf5 0x3b413a866101c6) (w 0x12543a0865281c7 0x1bcc0f98764827b 0x13fc2118427057a 0x9ac3eb8653004a)) (q (w 0x1c0407180a1027a 0x10a4000413d892a 0x28605080e3027a 0x1254057c701015d) (w 0x4f614a861c81c7 0x37624a80e301b9 0x19ea071c23f0cc1 0x3b413a80e31012)))) (q (q (q (w 0x2bc33740e38142 0x127434040af892a 0x42158881110a 0x38c05080af048e) (w 0x10ac13a812c8143 0x38c05080dd0002 0x10ac24e86988143 0x37622b80de815f)) (q (w 0x1a8400080af0d25 0x96a050c0a1092a 0x9b409740af858a 0xc34004807a81bf) (w 0x38e169836080f7 0x6fa076c2d90805 0x924050412d87a2 0x4be24a866f0bc2))) (q (q (w 0x12c21382210df5 0x210c035812f0d9a 0x51624a87010142 0x514344823d0141) (w 0xd4a0a2c4950cde 0x38c0378547019a 0x210c34486cd069a 0x51430e870f0796)) (q (w 0x28411e804b092a 0x1472037c4950cde 0x1aec2ca848f065e 0x109c37d85a3034a) (w 0x108c24e86f30d9a 0x1ac037823d0d12 0x1c043378843025e 0xad2035c0a1092a))))))) (q (q (q (q (q (q (w 0x1aa037c09d1006 0x34114406b8942 0x4be1ec83cf0b36 0x1c4247847b07d9) (w 0x13842d181a50b2a 0x109c02540718776 0x1b3421180710df6 0x1c0401280a1042e)) (q (w 0x178442180ad0c02 0x19bc24a806b0152 0x192a025c4a1092a 0x12c00086450856) (w 0x3742a4406b893a 0x197c00040718d76 0x9042c740dd8096 0x166c003800d028b))) (q (q (w 0x11fa0a8c3cf01ca 0x1c40a8834708aa 0x37423388230fd2 0x1ac02580010846) (w 0x10ac21286c680d7 0x1b12038c04b0002 0x1ac03886ed0852 0x28426c804b0002)) (q (w 0x1982035c49d0096 0x1aa038c6690852 0xd4405406b8942 0xd60e3846b0b8e) (w 0x2860d285490469 0x21a06ec1fd0111 0x4c6098815902ba 0x10cc048803b0b2d)))) (q (q (q (w 0x123c0ec81948123 0x79c0e44151836e 0x4c6031813082ab 0x1e820abc16f0b5d) (w 0x1dc043415981b6 0x5763a88644810f 0x1e24240844f02a1 0x12436641798862)) (q (w 0x714156417f8b7a 0x36c2e241818386 0x8fc2f2418381c2 0xf3c41141bf8d1a) (w 0x77e035884683b3 0x79e126824f0cb5 0x127c22182410cc5 0x91434a41e980d6))) (q (q (w 0x7a624f806b03d2 0x1ac12087fd0cc5 0x7a436f84d90d2a 0x1a520f4c06b093e) (w 0x19f43a5817d0496 0x5f624f806b03d2 0x1b7c26c88090d29 0x127c0f4867d02fa)) (q (w 0x127c36d81df00d6 0x87a0bec49500d6 0x162408f81df816e 0xb941aa817a83d3) (w 0x106c01e82f082f7 0x1d8c0bd403d8832 0x2140da417b8e3a 0x18c0c6825d03f2))))) (q (q (q (q (w 0xf54411408580aa 0x1eec1b582f283f3 0xe242ab41fd86f6 0xe74006420781ee) (w 0xddc3e882f0843f 0x106c20f823908d2 0x8961e5833a8443 0xe6408582670fe1)) (q (w 0x1aac33742298fe6 0x116c37d818f080e 0x7741a180350cee 0x95c2408485055a) (w 0x9415e82bf0846 0x132c22e8653041e 0x155427586a10b4a 0xa2c1e5822509ae))) (q (q (w 0xda41a687010c3a 0x1c3434484af098a 0x7ac3f740258096 0x63e1d783ea8097) (w 0x7ae12682410b99 0x1922112c7bb05e5 0x19d2117c6e7109e 0x16aa122c24f048e)) (q (w 0x20a212dc17502d6 0xce4241426b85a6 0xbcc1be800c84f3 0x5e431980cb022a) (w 0x1ff41c4849f0476 0x1dc402581c70386 0x16740fb82bd03e6 0xedc1a384ce822b)))) (q (q (q (w 0x51435b4115822a 0x4741a880eb0ad6 0x12541c48809022a 0x12ea08ac59d0ffa) (w 0x7dc02581150032 0x63a00cc59d0712 0x1f5c3a0404b879a 0xe243f1859d0032)) (q (w 0x11c417684188033 0x19fc035867c822b 0xe443a88646828b 0x71e26b86dc82f3) (w 0x1ee440a88390a3d 0x213c3ec4287852e 0x9242eb42898722 0x13b4143428b82f2))) (q (q (w 0x101410d828b0d2a 0x126c3314287892a 0x9a415d4287850e 0xa4624d826e8517) (w 0xda414386d70c8e 0x65c21c81b8850f 0x1a520dcc6d706e6 0x1a52149c20f0492)) (q (w 0x125436e882b09ae 0x5e41b48105055b 0x81421c81ba820b 0x184c1e581b9032a) (w 0x14e40d180ff0062 0xa1c36f86d5020a 0xa44066849b0c8e 0x184a082c64706d2)))))) (q (q (q (q (q (w 0xdcc1e581b9855a 0xab636b8239032e 0x168c15680d70371 0x5e42eb86d5020a) (w 0x41632382870dbe 0x1ffc34a8495038d 0x54424041b981f2 0x10e40cb845d0526)) (q (w 0x35c1e583730a46 0xfcc17281b90c26 0x1b7c0bc85d70daa 0x126c3318647050e) (w 0xda41484105820a 0x1b5c213810482a3 0x41636a864702a2 0xfba0a8c17d0cc9))) (q (q (w 0xb8c17b41798712 0xcc417941b9865a 0x5e61ea8178838f 0xfaa143c3b506cd) (w 0xeb41f542938646 0x14b2157c3cd055b 0xa1a15ac58f10e2 0xf6c03d4287871e)) (q (w 0xaee1e687ba80f7 0x1ba2160c1a30369 0x92c33284a109b6 0x2d406085668587) (w 0x3a40798566858b 0xb8605e811a85bf 0xb9e02780530acd 0x11e023804502f5)))) (q (q (q (w 0x1c3c3a8838d0dbd 0x77c08e417b8cae 0x482073c0e7023e 0x30e07380c30036) (w 0x70c0e281d5056d 0x77e1d9874281cf 0x1f8c0ef82af1041 0x1a4435242b78dbe)) (q (w 0x1b7c1c282b685d7 0x7a60f4811c856f 0x25604a80970285 0x754013876b0cad) (w 0x25c4418656812f 0x25c123868c812f 0x1bac0be82eb02f6 0x1a4204bc17b056e))) (q (q (w 0x5ec15b86eb02fa 0x8601084ba82f7 0x6520f4c76f03d1 0x6cc25380e70946) (w 0x7a411680c30c6e 0x8ea0d9c38f0042 0xe3c010818b041e 0x39e0e780e68477)) (q (w 0xe4062823b0329 0x6cc05b8541009e 0x840f4822d01ce 0x1a9436f838f0186) (w 0x195c04b85e502f6 0x25e1e6837e8043 0x121a061c0bf050d 0x21ba073c451086e))))) (q (q (q (q (w 0x5ee1cd83330646 0x1aba0cac84f0c75 0x1fa0d9c3070772 0x20c33141cf83ea) (w 0x7ce0f981c883d3 0x1f8c09a874310dd 0xd1c43741f58096 0x9ec31d423b8686)) (q (w 0xade1ff863a850f 0x198c04184270cc1 0xbb624b86670932 0xadc33286690c76) (w 0x12140ee81f2856f 0xa9a0f9c257090e 0x1992178c36902a2 0x7a61c3838d03d2))) (q (q (w 0x19a217bc27b056d 0xe1c332837505da 0xd2c0ab42ed85ee 0xaf417a81f30226) (w 0x141438e820102c2 0xf2c2a885470c12 0x17ac3bf83f50f66 0x9bc32c80db033a)) (q (w 0x83c1768673056e 0x19943318423069a 0xbdc1c3838d03d2 0x1d1403e81950b96) (w 0x59a0abc6610cde 0x125c0418667084e 0xdfa0b0c6610c76 0x11ac22d41678202)))) (q (q (q (w 0x9a20cec26904ee 0x7a62b4839903fe 0x73a0ffc225106d 0x433141cf867a) (w 0x8061c4838f0cca 0xd9c19084a305b5 0x5441f381f4844b 0x208c26a867284d3)) (q (w 0x19c40bd807104df 0xeb411d427784d2 0x19c40bd826e856f 0xaec0e3426f84d2) (w 0x19cc1f3823b106e 0x9bc134867109aa 0x415b866284d3 0x9a613b82690cca))) (q (q (w 0x1d140ab84d70cb5 0x198a137c2690cde 0x9bc33983ad02c2 0x58611d82690cde) (w 0x71a13bc3310e35 0x21bc3dd8837050e 0x19cc0b0866504ee 0xc8c0bd83e704de)) (q (w 0x196a0b0c2690cde 0xf84266417b89b2 0x8ec1f441c788da 0x80409a83d5031e) (w 0x12d43a2866f02a2 0xfbc0b083ea826b 0x29c057835a82c3 0x2be07e8238814f)))))))) (q (q (q (q (q (q (q (w 0x63e00280bb0365 0x7e00f832705b1 0x6ce07980e90a71 0x55612b81d102a9) (w 0x33e06780d30689 0x1b9a0e8c4d50dbd 0xe02100c6db00d6 0x8ee41a85a305e6)) (q (w 0x217a053c0a706c9 0x3dc16f42698722 0x5560aa81f284df 0xd20f9c0f30d71) (w 0x12ac00040358386 0x178c05486708003 0xade26a85e2850f 0xaee2f184d50bc9))) (q (q (w 0x15aa153c2a70ce5 0xcaa129c2cb04a6 0x3f439f42cb88b2 0x434b42db8012) (w 0xa2216fc6a10d2a 0x437442898d7a 0xe3c1c482ed8dba 0xab61e882ac85eb)) (q (w 0xbde1f5832307dd 0xbee1a687310c69 0x12a439487a7050d 0x195421c84990dba) (w 0xbec1ff86e8850f 0x1b743678497103e 0x1e9c2f143018932 0xa1c1808654860f)))) (q (q (q (w 0xc061c3827a850f 0x1d1c18080910561 0x38e1a680e28563 0xa1c37e82b1060d) (w 0x1b3a158c6550872 0x8fc2f14307884e 0x1a2c3a384390f4e 0xac414386fd0b46)) (q (w 0xc1c01542878caa 0x36c34585a30dfa 0x1f74374884f0bc6 0x1b7421c8287019a) (w 0x1c1424b84990dea 0xd1c10e402b8caa 0x129c27e82ec81b7 0x1c3210ec2f504b2))) (q (q (w 0x14fa143c02b0002 0x482158c0f501d6 0xe3c3868655043a 0x96210ec0c50056) (w 0xa1c374812109fa 0x1ba41c4821d0dba 0xbb610e86dd050e 0x2d415882590ff5)) (q (w 0xa1c37482ed0182 0x87632a821d0dba 0x224046802f039d 0x77c0978160805f) (w 0x55c3c8865a8113 0x2360ca85cb0952 0x199c14884270cd1 0x20c04684970cc2))))) (q (q (q (q (w 0x18ec1b484990cc6 0x2341ff8664811b 0x194105408d8c76 0x19bc1788672825f) (w 0x40c2d14157811a 0x83c057848f0b1e 0x19bc0bd8431034a 0x19cc0ab8665011a)) (q (w 0x10c40db40af8c76 0x79a0abc1a5040a 0x172c046866f0fee 0x6940ab81890d62) (w 0x2bc05080af0b46 0x4d441840a18c76 0x19cc0a881c700e2 0x28426d84d90ce2))) (q (q (w 0x18ea038c08d0cde 0x19c426a86731072 0x196c046866f1012 0xe3c044407180e2) (w 0xf541c481608113 0x22433180010cca 0x7d2044c08d0cde 0x6b2050c1510712)) (q (w 0x91c33740af8066 0x1c60388659011a 0x172c04480a1054d 0x1c6046866f00e2) (w 0x1922044c3d90fc1 0xb0c34b408d90aa 0xca4038408d811a 0x4d63b5807c8143)))) (q (q (q (w 0x1c40a8c2410cfd 0x1a5c32488711072 0x23604686e909b6 0x1c20abc3cf07d5) (w 0x20240a841618ef2 0x1c43fe864882a3 0x135434b86e902a2 0x23604686eb09b2)) (q (w 0xaba0a8c27500e1 0x12a4395417b870a 0xa1c36e418982ba 0x126c03841958dd2) (w 0x73e40a851e838f 0x6240e3823f0ba9 0xa5c1ba81ce8313 0x125427687b91072))) (q (q (w 0x86c0c486d10cf6 0x2a43e241cf838e 0x10e4148847283cf 0x23c2238645041e) (w 0x5741c386c3069a 0x17cc40a86c1095e 0x13b43dc84990d9e 0x13140c4867b1012)) (q (w 0x5760e3821b039e 0x1b7a0c4c3a90bd9 0x1f9a0e7c6eb0002 0x73a0fac447059a) (w 0x9660ca820b89aa 0x9d62fb80010be9 0x8ca039c07300e1 0x22a018c0330062)))))) (q (q (q (q (q (w 0x8742f142138426 0xa9e26b86748467 0x1b02157c33910b9 0x201c2f64105820a) (w 0xe442e442b1811e 0xc0c1a181d28587 0x125c20c81d390ba 0x1b4a166c7ed085e)) (q (w 0xabc0e94105820a 0xee41d8800683a7 0xe1c148807c855f 0xffc08442918fda) (w 0x14148863d109e 0x8843f640058006 0x10bc1ba8657034a 0x87a084c405058e))) (q (q (w 0xec0e9421f87ce 0x74e1a3821e8077 0x87e01582a70211 0xf04243815b03a5) (w 0x79c22382bd0ad6 0x23c10781a708d2 0x18f420c841f0752 0x1fb40f4803b0bda)) (q (w 0x12bc10f849b00e2 0x514083834d0056 0x42400280cd0cfe 0x125c21784990cfa) (w 0x1af421787dd0b9a 0xe1c048807c800b 0x18fa002c0050fda 0xf2c26b86070ffe)))) (q (q (q (w 0x38c2a385a10996 0x172432586450152 0xa14257845d0c92 0x6a411b8657059a) (w 0xac1c381050b46 0x125c24a87ed06ea 0x1c424c80050512 0x5bc2d840058936)) (q (w 0x6740aa85ed0696 0x4fa01dc2bd057e 0xe742f681230752 0xf9401a80e5100e) (w 0x83c1a1834707ce 0x11ac22382b0806b 0xd2048c485090e 0x83c01d809108de))) (q (q (w 0x38c2a8850d054e 0xac33f84af069a 0x12543f682c707fe 0x101403881630c7a) (w 0x19ec08784970d02 0x10bc24c80050cfa 0x213c31e402b8936 0x16002802b0b9a)) (q (w 0x1c41168391037d 0x195c13d80050936 0x126418a85d68057 0xee3d385d8806b) (w 0x13bc27983f9044d 0x98c04785510a8e 0xd3432185c301c6 0x67415f409180e2))))) (q (q (q (q (w 0x1c418482150122 0xc5424d820f092e 0x10cc24a803502ba 0x65401584af000a) (w 0xec01a8357092a 0x173a015c3750866 0x126c0388315047a 0xae180802b000a)) (q (w 0xae01582c30fd9 0xd63da886d0f59 0xac002823f038d 0xae1ea81fc800b) (w 0x1c201dc27300e1 0x5c02d4035806a 0x14940e640178116 0x22e05e807080b7))) (q (q (w 0x24618683df03fd 0x1c205ec27702f1 0x61c03840e384fa 0x41e0c9807081cb) (w 0x1c2084c26700e1 0x314038412384e2 0x56e1158070818b 0x1c20b1c71300e1)) (q (w 0x86c06540c7818e 0x2e605c80708197 0x1c205ac0b500e1 0x128403840c18182) (w 0x64e2538070830f 0x1c20cec4a500e1 0x86c141418d831a 0x6fe13f8070834f)))) (q (q (q (w 0x1c20e9c72900e1 0x9b403841fd8f16 0x87e3f9807083ff 0x2052110c7f900e1) (w 0x3ec038422b8436 0x99e151807081f7 0x1c2136c4fd00e1 0x2ac038419b8336)) (q (w 0x86e10d86428157 0x1c20a3c14700e1 0x6ac03840df81be 0x9c643880708357) (w 0x1c20a4c14900e1 0x974038412b8256 0x216042807084bb 0x1c2114c22900e1))) (q (q (w 0x874038427385c2 0x8ce1198070843b 0x1b9a038c2c500e1 0xe240484277811a) (w 0x1b9c012870e8123 0x121c1908402804b 0x4940af427b88a2 0x1dcc245427d8a2a)) (q (w 0x94c2c6427f9052 0x996132868a84a7 0x56a141c4d50a81 0xf7c26642858182) (w 0xa4603582868513 0xa8e1d983ad04a9 0x194a13ac2750c01 0x2b43e280cd0b46))))))) (q (q (q (q (q (q (w 0x205c37d82910752 0xd343db85470e3a 0xa9e14884ed0c02 0xf041e588250e1d) (w 0x43448073054e 0xd2403480dc854f 0x1fc11d859300b2 0xe2404b811f0eb6)) (q (w 0x3dc2dd81c50386 0x1a9c32940598296 0x241ab81390196 0x180401486528013) (w 0x1622004c0590012 0x2600480f70712 0x1b9a00bc34b002d 0x2615386890012))) (q (q (w 0xa61ea829302f1 0x1663f1813b07e1 0xbaa034c08d045d 0xe24086407f8cda) (w 0x3760fb807c812f 0x43636684930dcd 0x52e12084950bc1 0x52c00c817d045d)) (q (w 0x164a0a5c23f0482 0x8fc2f04179879a 0x52e0a5818683ef 0x176211dc18d02b5) (w 0x92c140422f845e 0x52411a42818b9e 0xa9e26c85e48527 0xada0c5c18b00f9)))) (q (q (q (w 0xac614b85e51012 0x178215bc4990bc2 0x10dc03e42c389aa 0xac424b85e0858b) (w 0xf2c172835c8563 0x142ee83ff0bb2 0xea4169821b00fa 0x57427681c70b86)) (q (w 0xac416185db0bae 0x171440485e3056e 0x86e14b82950bca 0x1f2158c5a300f9) (w 0x109c13541a5834a 0x19f4000867e84d7 0xb0e1c484ba856f 0x1f2163c43100f9))) (q (q (w 0x6f403e42cd831a 0x8ee11d807c85c3 0x1a406082c300f9 0xbae26a821c8587) (w 0x9b40e386b70032 0x9b415a42ed8712 0xbb42a042b58712 0xad61c4826d056a)) (q (w 0xad2176c0e500f9 0x1f215ac0690586 0xb0e08f804f809e 0xb0a178c74100f9) (w 0x1a415a80f50712 0x66e0cd85bc80d3 0x3d607580f50d6d 0x82a0dac1b500f9))))) (q (q (q (q (w 0x9436d42b586d2 0x64c0348369056a 0x61c10e80ab038e 0x92055c0730452) (w 0x1b6a012c3690002 0xa3c01241d183a2 0x42603481090246 0x54410e819303a1)) (q (w 0x2ac03e81c70212 0x1f2055c07d04e2 0x1cc05541098106 0x19f40a582ea8157) (w 0x314034800100e6 0x2840e741518156 0x2ac062836902a2 0x71c3a4415180d2))) (q (q (w 0x1e9c211810883a3 0x744050870f00d2 0x1f2084c0ab02a2 0x1d4403e41d1909e) (w 0x8a4039802484e3 0x2ac03481d10e92 0x1a608484c502a2 0x1f2055c43900f9)) (q (w 0x7a4305410990ea 0xa3e1c5827082a3 0x39e03e820f01cd 0x78215ac0f70fb5) (w 0xe2405e41e18412 0x8d40cf81fe817b 0x177440d86188413 0xc060e385e085d7)))) (q (q (q (w 0x64c2eb43038002 0x8dc08085d90606 0x25409b42a98552 0x1960e280e300ca) (w 0x163204ac0010bad 0x1940b181c90162 0xa4c11b8209033e 0x2c62e181470292)) (q (w 0x152410180e50581 0x2c40d1804d046a 0x5a40b685a700fa 0x1fea026c2a90b8a) (w 0x20c2fb80b181ee 0x2c430a40e38bea 0x38c0b486130106 0x6f40c9825d0846))) (q (q (w 0x1540e1820301ca 0x184c1d481ec8107 0x64c11986170c22 0xbac30a8187033a) (w 0x1f6c06682b502d2 0x2c6026881b0106 0x21604281c704e9 0xc2c10880371079)) (q (w 0x64c042403780aa 0x8d407480b1006e 0x20c2a482b50fb6 0xde026842d1036) (w 0x3dc118820904e9 0xa1408d81c702a6 0x3040c6819300a6 0x16440b6860e8107)))))) (q (q (q (q (q (w 0x71c0c98274810b 0xe2411b81490163 0x21407480b5023a 0x20e216881b0106) (w 0x20c0b981690b55 0xde026881b006e 0x185430980010c39 0xde01b807c809b)) (q (w 0x6ca041c19b0d6d 0x3cc00782c90186 0x1cdc2f3408581d2 0x30e01b817102d6) (w 0x68c08380b90c1d 0x1cdc11c87db0292 0x5ac061807d046e 0x64c30940c3806e))) (q (q (w 0x18540e3861d0002 0x3961ea85ac81c7 0x1524072871f055d 0x40c30780c700ca) (w 0x1f2c12d80e301fa 0x19601b816b0186 0x1942f381010161 0xdc0b581710186)) (q (w 0x1b41a382ca806f 0xdc35f807c80cb 0x3c0b4860e806f 0x1852036c0c1016a) (w 0x132058c6130002 0xe441c4827502d2 0x1442d5404d871e 0x30e2f3860f02e6)))) (q (q (q (w 0x5b400780510b51 0x48407480c302d2 0x8e2007c11d06a2 0x31403680c90072) (w 0x16da007c04d001e 0xe62dc85bd0002 0x3bc019c0330471 0xfc03e404d801e)) (q (w 0x9d40b9803900ee 0x13408d8269018a 0x1ec0d480f105de 0x1c201fc00f01de) (w 0x99c1c486b70002 0x47c13480c1016a 0x164a026c0ef0236 0xc440e380710002))) (q (q (w 0x99c182830b04a6 0x8b406080b50232 0x1d9c03e406d821e 0xe2413a81730072) (w 0x1b4011838f0722 0x3c077803f009a 0x43538538801f 0x9cc03e82e704a2)) (q (w 0x1e8c0118389071e 0x8e00780ef0116 0xcc35b810705a9 0x1d8413987a30046) (w 0x8e007808b01de 0x184c30a86790255 0x15401c816d0c3a 0xe3c3b08023033a))))) (q (q (q (q (w 0x3c045811d0712 0x5b4041403380fa 0x4042403f8c3a 0x5b4058404d84de) (w 0x13402881930072 0x3a408b81c7007e 0x4e401980f701e6 0x1a42011c023001e)) (q (w 0xc4c019c187006e 0x87401181210722 0xdc00781870116 0x8e41a807c801f) (w 0x5ac0078037054d 0xdc26c86208073 0x13640e740398072 0x8840988142807f))) (q (q (w 0xdc01f404d80c6 0xc3c1c140378326 0x3ec11b809d020e 0xe401b810107ae) (w 0x67c0f28016806f 0xa9411a807901fe 0xe6063804c802f 0x7fc01c81c70085)) (q (w 0x5ac2f04017802e 0xdc00b81c70c3a 0x3c1804017801e 0x71c2de4039806e) (w 0x5c01fc03902ea 0x68c03e4017806e 0xfe01b803e8087 0xc40968067010d)))) (q (q (q (w 0x1dc097809d00de 0x6ac35b40318696 0xc411b809d020e 0xe40b581c70c3a) (w 0x5e01b8017007e 0x71c30081710bc1 0x3e00780170066 0xf0c1e380810221)) (q (w 0x34406b8817053a 0x151c391871d01b2 0x1a142f687b30752 0x2a4143834d05ca) (w 0xbec24b8786802f 0x1a0c00b815101ae 0x1a0200bc0a9000a 0x19f400b8427092e))) (q (q (w 0x1a0c2e6867f028a 0xe441c3867b071a 0xe3c0f54017800a 0x5e00b8689056e) (w 0xe3c0ab82ad0301 0x52c2b54031875a 0x92c29e40339012 0x164a019c53f0066)) (q (w 0x14fc1888033092a 0xa42019c30b060a 0xd2c10940378f66 0xa61c480288073) (w 0x27a01fc50b0521 0xb4c1488427069a 0x146102807c809b 0x1f202ac20d00f9))))))))) (q (q (q (q (q (q (q (q (w 0x7ec03e4063841e 0x14e029807c80cf 0x1f2036c1b100f9 0x6bc03e406f8322) (w 0x1de0db807c80e3 0x61a03cc1bb00f9 0x136c019c53f0066 0x1f612b81a680f7)) (q (w 0x20601980630ba1 0x9042b582970505 0x1ec29e82bd0066 0x1a42e8407b8102) (w 0x1ada040c03300f6 0x1f72040c08103a2 0x1ec35b80838156 0x126412686b6810b))) (q (q (w 0x15aa043c0810b1a 0xa5409a408b847e 0x35c3ff860e813b 0x125c297804d019a) (w 0x2142b380810b1a 0x142c280870a72 0x2042c6808b02ba 0x214124853c810b)) (q (w 0x1ec35b80810b1a 0x9c2040c1c700f7 0x20435b4085871a 0x14f405085408103) (w 0x1ec01984db09aa 0x24c3ef40338102 0x19c0e440818c02 0x1b411c406780a2)))) (q (q (q (w 0xea4169827e80db 0x22e1e98178810f 0x48204fc34701cd 0x2dc08e40b180a6) (w 0x30e0298852816b 0x214408f80f30065 0x2d607480b4818b 0x314064c04f0065)) (q (w 0x5f42f140d18186 0x38e02787aa81b3 0x31205bc0b70065 0x30411d40c590ae) (w 0xfe0b4803e81cb 0x1e60d282c700f1 0xca073c33104f1 0x3ce003800b001a))) (q (q (w 0x61a07dc3b7075e 0x202433e40fd8496 0x952080c6950296 0x1f8c1f88111868e) (w 0x2341c480190096 0x120a08bc0fd02fa 0x9340c3411980ce 0x45c07e812b8b9e)) (q (w 0x20241598186825b 0x45c096814b025f 0x3ec1c487e2822f 0x4ac08b817d011a) (w 0x6409740fb81fa 0x5f404680fb0296 0x190435480da81f7 0xfb206dc3890122))))) (q (q (q (q (w 0x3f607d807f07aa 0x36c08bc24f0bc5 0x36e07d807f09b6 0x24432086a90221) (w 0x40c31c41118712 0x17bc0838033061e 0x40c05c815a8207 0x29a081c5ef03fa)) (q (w 0xa6425e82e905c6 0x1c6416b87631052 0xbf429985310e72 0x11740ce855b0d32) (w 0x9542d982890092 0xcfc1a183470696 0x4442e7824d01fa 0x1a4c351869b0852))) (q (q (w 0x1fc06d86950d3a 0x92c10e40a781f6 0x45c06dc0fb09b6 0x16a07ec0fb09b6) (w 0x50409f80150252 0x6e42618829097e 0x14343b187950ae6 0xd942a885470a9a)) (q (w 0xbdc12a401587e6 0xf541c480910fc2 0x16e07e80fb00fe 0x153400a857305a1) (w 0xfcc052847d02ca 0x2960e18102802b 0x1a3c2ad80150d31 0x2940ce86930d3a)))) (q (q (q (w 0x20bc409860d05da 0x1a8c03f83d5048a 0x1a4c214869501f6 0x1a6c02d85cf049a) (w 0x56053839f01fa 0x540ca84db05bd 0xaa00ac0fb0952 0x5407d807f070a)) (q (w 0x2961c783ea80b7 0x1fc052880d0545 0x29606d80fb002a 0xf641e781df04a9) (w 0x1fc1c780db014a 0x362052c01501f6 0x23405284db049e 0x9340c9405b80b6))) (q (q (w 0x29402d85cf002a 0x3ec03f8823002b 0xf54233803c80b7 0x1fc00a805b07b2) (w 0x5600a82c701f6 0x1ea02ac0550579 0x1e003800d0016 0x1a005c1350029)) (q (w 0x7ac006c0bd0122 0x16c01481ea80b7 0x1fe12082b680b7 0x1fa006c0290019) (w 0x58415c402980b6 0x88402b405b886a 0x56c3d281ad036a 0xbb40918035100e)))))) (q (q (q (q (q (w 0x18c03487170536 0x18c02d8029002a 0xd61ea80150052 0xadc00082470bad) (w 0xa40348035011a 0x2240034001802a 0x77c12b81a70062 0x1a443982bf057a)) (q (w 0x7ac003c063071e 0x607d80150002 0x4005821f0e2d 0xd0c0794001802a) (w 0xb1c0318827064a 0x4005c46703b2 0xe3c1f74001802a 0xc614b81348053))) (q (q (w 0xbd2000c0150002 0xd607d83890416 0x69a02dc0fb04b1 0x95c07981810fca) (w 0xafc3f182f701e2 0x402d80fb006a 0xaea03fc01500c6 0x77c079408981f6)) (q (w 0xd0c1d680f2811b 0xe3c01481df07d6 0x2463f180f28053 0x992052c24d0111) (w 0x2f612080a781f6 0x91c04440d98002 0x29c00a80d900d2 0x188c06540a78002)))) (q (q (q (w 0x1f8c246858905e6 0x16c01a80f703e6 0x29c00a84ed0002 0x342052c001014a) (w 0x178c065c38f016a 0x34607d80a5014e 0x7740ed802f0231 0xaf41468027052a)) (q (w 0x232013c34b0f52 0xbe1c287e302f6 0x1792046c24d01a1 0x135405280a70196) (w 0x2361268001011a 0x234052c073014d 0x25c03f408d802a 0x5541a380f3079a))) (q (q (w 0xb1c03182bf057a 0x402d808d002a 0xbd402d807f8fc6 0x25e000808901f6) (w 0x29e00080cb0179 0x2f615683db01e5 0x404480a7012d 0x16c01a807e812f)) (q (w 0xaf201ac0010112 0xafc06580770ed2 0x77c05e82c700c6 0xd5c010838f0052) (w 0x22404b84d5006a 0x60468001002a 0x100c16c801d05c1 0x2941268000803b))))) (q (q (q (q (w 0x14c03d4001802a 0xbb412e4015809e 0x114c076402181be 0xaf406e828a8053) (w 0x540338078806b 0x8e411a80e90542 0x454079405b834a 0xb1c19284670512)) (q (w 0x2132033c06308ce 0x7c201407b834a 0x7e229818b03c2 0x178203fc02f0db5) (w 0x23604180898492 0x1641f583470115 0xfac1ea831280b3 0x2341c480590e1a))) (q (q (w 0x1fa045c083073e 0xe2402c407f8752 0x2363de87da80b3 0x25e0a588090d11) (w 0x25c386807f0c01 0x26a03fc08b0d42 0x1a842f0807f09da 0x5203fc0830116)) (q (w 0x1fc090811d01d6 0x29606180b68137 0xb0a053c38901c6 0x180405d84e701ea) (w 0x26c05386db0752 0x1fc00c870d0712 0x1fc147808b0d42 0x22e1eb816680ff)))) (q (q (q (w 0x89c1b281f50981 0x124429087390b32 0x26e089879b0a06 0x7c22981d50039) (w 0xb1404d80cd0b76 0x132a00fc063013e 0x33c26e853b08c6 0x53c02e805f00c2)) (q (w 0x5040408127029a 0x14342d08113027e 0x11f42a885470a0a 0xbc36d801f0de6) (w 0x1fc257809d0c3a 0x28c36686b50e02 0x5fc04b870d04c6 0x18c01385bd02de))) (q (q (w 0x7dc34484ed0c02 0x1c3a00fc5e10d42 0x7dc344801f0f82 0x7e2f082490d42) (w 0x1dc170804f0359 0xafc0c0807c80bb 0x6403182bd01e2 0x1a8400f800d0033)) (q (w 0x22c004861c801b 0x17e00f8389045a 0x17c00680670031 0x7c350802f0db6) (w 0x1f8c09d400d8d9a 0x7c1c4801980b2 0x135c015870e80b3 0xe2400680590e1a))))))) (q (q (q (q (q (q (w 0x1ec10b402b803e 0x36006801f0056 0x47c08e80b30029 0x3d400a87748057) (w 0x7c006802b01d6 0xd92006c01f0712 0x20c006401f8ef6 0x1dc05782e0801b)) (q (w 0x5fc0b781128057 0x27434440598b7a 0x209202fc6a103ee 0x1e34086870f0782) (w 0x28c02c85010e3a 0x1a2427680270c02 0x187406b86fb03ee 0x178400686e700be))) (q (q (w 0x17e35080630d9a 0x1dc00d822300ad 0x1a240d28079004e 0x18c02f82c7047e) (w 0x23a00dc6a10bc2 0x22400d4057869a 0xb0c052811c8037 0x17e061838f02ee)) (q (w 0x30c05f822507e1 0x92030c38f076a 0xb1400e40258212 0x89c1fc86f3013e) (w 0x15442a384ef09e6 0xd34056808f0f6e 0x604257805f0db6 0x85400686e70e1e)))) (q (q (q (w 0x180412f870d0d12 0x95c0d381d503ba 0x18c15f8097057a 0x1bca00ec6a10036) (w 0xb141d480e103da 0x1bec02e86db0c3a 0x7400580070eaa 0x180411581a703aa)) (q (w 0x1c34344800d0dce 0xaf412b86cd012e 0x1a8400d8063057e 0x7a401286da800f) (w 0x1b9c350800700c2 0x1a2411e801b001a 0x4d4004813c800f 0x8b400d80cb0db6))) (q (q (w 0xe3c0624009800e 0x52005c01b000e 0x1c1c7800b016a 0x24167400b8036) (w 0x1b9c00586db0522 0x8e200ec6cd001a 0x180408d84e70086 0x1c3c40d861d007e)) (q (w 0x1c15886fb003a 0x1b6c00486a10036 0x3437386cd0016 0xbfc0288812804b) (w 0xb14037818f05c2 0x13401f86f30c02 0x135c387805b0df6 0x33407785950c3a))))) (q (q (q (q (w 0x1a8400d8007004a 0x2c36d82910012 0x9600686e70d9a 0x164a014c27b0051) (w 0xb7409981a100ca 0x180427380990052 0x18740288071007e 0x206c3ed806d0472)) (q (w 0xac437d801d0e1e 0x54027805301d2 0x2c36d8201004a 0x1b9c36680090d42) (w 0x1e00d8007001a 0x1ba2004c1d10bad 0x3e4019400b892a 0x5639b80ff0e6e))) (q (q (w 0x1a00dc04705f1 0x34369801d810a 0x42c0e1802a804b 0x8fc33f4029853e) (w 0x78c00f402b801a 0x98c04383a90092 0x17dc2dc82d3084e 0x125c27680270dc2)) (q (w 0x1a5c0ae80630056 0x3400580050dc6 0x1c05580250152 0x125c082400b8492) (w 0x7c11f867c803f 0x1c0068271071a 0x79c01a8188803f 0x182c0ac83cb002e)))) (q (q (q (w 0xa4405580050052 0x1c11f800d04e2 0x1f5200bc00b00c6 0xfcc16984270092) (w 0x17ec2fc85a905ca 0x9c0f7844700ae 0x12bc00b84ed092e 0xa440558005098a)) (q (w 0x1c0ae80630016 0x8fc3918682802f 0x9605482910752 0x8fc34681090bd9) (w 0x140148159004a 0x109c02481d6804b 0x17040f782e507e6 0xc437f86f709f6))) (q (q (w 0x5c0128497004e 0x2ac002815d00c6 0xd3c00bc00b000e 0x11c3bb4025803e) (w 0x109c2a3854d05ca 0x156c3e6869307e6 0x9411684970d32 0x1400b868f0d36)) (q (w 0x7c054834d000e 0x402005c2490016 0x74004401780d6 0x1a004c00b000e) (w 0xa40c1401d892e 0x86c11b401f845a 0x134066801f0b9a 0x173c031801d0bb6)))))) (q (q (q (q (q (w 0x17740558009045e 0x1c002800d03a2 0x119200fc23d0016 0x173411c81971002) (w 0x13421380cd003e 0x742ed82d307e6 0xd3400281d10bba 0x34005822f0012)) (q (w 0x74400585d5000e 0x1a22002c001000e 0x140ce40078486 0x2e00280728013) (w 0x56a006c0010db5 0x14060401d800a 0x960028184803f 0x61a013c005038d))) (q (q (w 0x140c94029800a 0xc600281be8057 0x7fa01ac00503a5 0x140b0403f800a) (w 0x11e00280a08087 0x972024c00504d9 0x140e6404f800a 0x15e002823280a7)) (q (w 0xea02dc0050171 0x14063403b800a 0x17e002822880bb 0xb32032c00500d1) (w 0x140074067800a 0x1a600282ec801f 0x82035c00501c9 0x1740194005800a)))) (q (q (q (w 0x17604186da8043 0x82036c0010d41 0x135c02b402180b6 0x1be00086f280b7) (w 0x1bca01dc03b05e1 0x1c60048001004e 0x1ce08f85890191 0xc41de804b0121)) (q (w 0x125400c40318712 0xa3c35040198712 0x401a404b80ca 0xa042f0407789ae) (w 0xc601d80570062 0x1a8a02bc24f0069 0xec01880570052 0xc601d806d09ae))) (q (q (w 0x16c00080190bc1 0x402585e08033 0x7c402140198032 0x15402082bf0072) (w 0x154428280590226 0x24c1d486cd08fa 0x18c386802f00ba 0x90c06a86a1012e)) (q (w 0x18040b2810f0d12 0xd2017c61d0062 0xbc0058031859e 0x2e03880190002) (w 0x2c02f80010061 0x1e62005c02704ee 0x1b6c04983a905a6 0x1a00cc601021e))))) (q (q (q (q (w 0x1942f04007849e 0xb7c03280950d42 0xea42bd402f86d2 0x436d861d0126) (w 0xec02f8275005e 0x5c16f819500ca 0x1dc00583690056 0x7c058400b804e)) (q (w 0x5e024807301ea 0x7e0e085150049 0x1c32012c00900dd 0x5a017c0010052) (w 0x42f086e70712 0x1343664017800e 0xf7415580048063 0x13406680e10c3a))) (q (q (w 0x5c0128061001a 0x1b342f086890e1e 0x7a002c00b0002 0x9ac0cc80130896) (w 0x15cc23282f91076 0x15343b182190f2a 0xb4c1d4835b0a8e 0x1804015800d069a)) (q (w 0x1b3421382e5000a 0x5c012802f07e6 0x1c00086890e02 0x1c3c10385e0800b) (w 0x1e0058001000a 0x1c3c03480670119 0xfc00e40138016 0x39c16d40178042)))) (q (q (q (w 0x111c1ea863900a2 0x1f6c3668427010e 0x24c37987bd0066 0x18041308007021e) (w 0x1c340118013002e 0x342a982770052 0x14000870f0056 0x76004800b080a)) (q (w 0xb8c06980450059 0x1374278815f00ea 0x49409385150a2e 0x15cc040813f00a6) (w 0x151c2a684490a1a 0xb4c23e80870aa2 0x65c0e586cd084e 0x1c0400782390fb6))) (q (q (w 0x187437983f30d6a 0x1c0878093105e 0x5c30083a904c2 0xa438680230026) (w 0xac006855304ee 0x4400280010e1e 0x7e004800b003a 0x15cc09f827d00a5)) (q (w 0x15442a680450a1a 0x109c169847d0032 0x4400f80cd0d9a 0x24c13083a9003a) (w 0x43c00980170c02 0x1874014870d000e 0x3c13b882f0046 0x342a983f30d6a)))))))) (q (q (q (q (w 0x1bcc002870f0056 0x1e004800b0002 0x1b34232857d0ef9 0x1a402786010752) (w 0x165411c87db032e 0xd3414885530de6 0x2c387802b001a 0x1d8c23c400f8012)) (q (w 0x1df406685470472 0x18041d486cd009a 0x1784007806b007e 0xd3414885530de6) (w 0x1c3c015800d000e 0x2400580050002 0x187406b8030801f 0x3400786f3002a))) (q (q (w 0x14000870f0056 0x46004800b000e 0x109c17282d30035 0x151c2a687950d9a) (w 0x19c00b8601006e 0x1c00780110006 0xfcc2a9802b001a 0x435a86f30e1e)) (q (w 0x240058005045a 0xc0fc86fa8007 0x2c00086e70e1e 0x119c099803c800b) (w 0xc38786fb058e 0x141b4802b0402 0x9c00580090002 0x2c000870e8007)))) (w 0x402386a0800b 0x1380050006 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h20 h28 h44 h58 h59 h64 h80 h81 h92 h100 h112 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720930 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1219,(R Z2567 u58 58),Z3958⟩,⟨Z360,Z1546,(R (R u120 Z2907 120) u128 128),Z4057⟩,⟨Z557,(R u37 (R Z1888 u5 5) 37),Z3432,Z4156⟩,⟨Z883,(R (R Z2220 u105 105) u123 123),Z3816,Z883⟩⟩,⟨⟨(R u65 Z69 65),Z1296,(R Z2645 u123 123),Z3980⟩,⟨Z469,Z1592,(R u122 (R u121 Z2979 121) 122),Z4076⟩,⟨(R (R Z617 u80 80) u92 92),(R u101 Z1932 101),Z3564,(R (R Z617 u80 80) u92 92)⟩,⟨Z969,Z2335,Z3880,Z969⟩⟩,⟨⟨Z141,(R u28 Z1398 28),(R u37 (R u21 Z2720 21) 37),(R Z4020 u20 20)⟩,⟨Z499,(R u37 (R u1 Z1666 1) 37),(R Z3183 u58 58),(R Z4103 u100 100)⟩,⟨Z697,(R (R Z2035 u48 48) u56 56),Z3670,Z697⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2382,Z3917,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z262,Z1516,Z2824,(R Z4038 u100 100)⟩,⟨Z531,Z1770,Z3319,Z4125⟩,⟨(R Z774 u80 80),(R (R Z2141 u44 44) u58 58),Z3742,(R Z774 u80 80)⟩,⟨Z1128,Z2425,Z3937,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u120 Z1223 120),Z2607,Z3964⟩,⟨(R Z403 u80 80),Z1563,(R u57 Z2923 57),Z4062⟩,⟨Z562,(R u101 Z1892 101),Z3451,Z4160⟩,⟨Z921,(R u112 Z2256 112),Z3830,Z921⟩⟩,⟨⟨(R u1 Z102 1),(R u122 Z1333 122),Z2655,Z3987⟩,⟨Z475,Z1598,Z3052,Z4082⟩,⟨Z622,(R u101 Z1939 101),Z3579,Z622⟩,⟨Z982,Z2348,Z3896,Z982⟩⟩,⟨⟨Z159,(R u28 Z1406 28),Z2770,(R Z4024 u20 20)⟩,⟨Z507,(R u101 (R u65 Z1692 65) 101),(R u64 Z3219 64),(R Z4108 u100 100)⟩,⟨(R Z723 u80 80),(R u112 Z2052 112),Z3708,(R Z723 u80 80)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2400,(R Z3922 u20 20),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z289,Z1529,(R u120 Z2838 120),Z4043⟩,⟨Z541,Z1775,Z3327,Z4131⟩,⟨Z780,Z2170,Z3763,Z780⟩,⟨(R u85 Z1159 85),(R (R u112 Z2482 112) u128 128),(R Z3943 u20 20),(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z1227 120),(R Z2619 u59 59),(R Z3969 u100 100)⟩,⟨(R u1 Z411 1),Z1583,(R u57 Z2928 57),Z4066⟩,⟨(R u28 Z573 28),(R u101 Z1898 101),Z3467,Z4167⟩,⟨Z925,(R u112 Z2268 112),Z3854,Z925⟩⟩,⟨⟨(R u65 Z116 65),Z1384,(R u120 Z2680 120),Z4001⟩,⟨Z480,(R u64 (R u28 Z1613 28) 64),(R u57 Z3112 57),Z4090⟩,⟨Z648,(R u101 Z1985 101),Z3652,Z648⟩,⟨Z1025,(R u112 Z2359 112),Z3902,Z1025⟩⟩,⟨⟨Z178,(R u28 (R Z1419 u20 20) 28),(R u120 Z2791 120),(R Z4029 u20 20)⟩,⟨Z516,Z1724,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4113 u100 100)⟩,⟨Z745,(R u57 Z2074 57),Z3715,Z745⟩,⟨(R u85 Z1104 85),(R u112 Z2412 112),Z3926,(R u85 Z1104 85)⟩⟩,⟨⟨Z308,Z1537,Z2849,Z4048⟩,⟨Z545,(R Z1813 u100 100),Z3340,Z4143⟩,⟨Z789,(R (R Z2194 u44 44) u59 59),Z3778,Z789⟩,⟨(R u85 Z1169 85),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3948,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z1248 57),(R (R Z2641 u113 113) u123 123),Z3974⟩,⟨(R (R Z455 u89 89) u105 105),Z1587,(R u122 (R u121 Z2975 121) 122),Z4071⟩,⟨Z606,(R u37 Z1907 37),Z3505,Z606⟩,⟨Z954,Z2299,Z3874,Z954⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1391 u89 89) u92 92) u123 123),(R u120 Z2691 120),Z4015⟩,⟨Z491,(R (R Z1654 u92 92) u128 128),Z3166,Z4099⟩,⟨Z671,(R u101 Z1996 101),Z3661,Z671⟩,⟨(R Z1039 u92 92),(R u112 Z2370 112),Z3908,(R Z1039 u92 92)⟩⟩,⟨⟨(R Z190 u100 100),(R u85 Z1481 85),(R u120 Z2795 120),Z4034⟩,⟨Z521,(R Z1760 u100 100),(R u64 Z3271 64),Z4119⟩,⟨Z761,Z2135,Z3721,Z761⟩,⟨(R u85 Z1109 85),(R u112 Z2416 112),Z3930,(R u85 Z1109 85)⟩⟩,⟨⟨Z334,Z1541,(R u120 Z2892 120),Z4052⟩,⟨Z550,(R Z1842 u44 44),Z3401,Z4149⟩,⟨(R u21 (R u1 Z836 1) 21),Z2214,Z3786,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1214,Z2548,Z3953,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1220,(R Z2590 u113 113),Z3959⟩,⟨Z371,Z1551,(R (R u120 Z2909 120) u128 128),Z4058⟩,⟨Z558,(R u101 Z1889 101),Z3433,Z4157⟩,⟨Z901,(R (R Z2222 u105 105) u123 123),Z3817,Z901⟩⟩,⟨⟨Z87,(R u28 Z1299 28),Z2647,(R Z3981 u20 20)⟩,⟨Z471,Z1595,(R u122 (R u121 Z2980 121) 122),Z4077⟩,⟨Z618,(R u101 Z1933 101),Z3566,Z618⟩,⟨Z970,Z2336,Z3881,Z970⟩⟩,⟨⟨Z148,(R u28 Z1400 28),(R u101 (R u85 Z2736 85) 101),(R Z4021 u20 20)⟩,⟨Z500,(R u37 (R u1 Z1672 1) 37),(R (R Z3208 u125 125) u128 128),(R Z4104 u100 100)⟩,⟨(R Z718 u80 80),(R u120 (R u112 Z2045 112) 120),Z3689,(R Z718 u80 80)⟩,⟨(R u85 Z1060 85),Z2394,Z3918,(R u85 Z1060 85)⟩⟩,⟨⟨Z284,Z1519,Z2826,Z4039⟩,⟨Z532,Z1771,Z3321,Z4126⟩,⟨(R Z775 u80 80),(R Z2142 u58 58),Z3746,(R Z775 u80 80)⟩,⟨(R u21 Z1142 21),Z2434,Z3938,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u120 Z1224 120),(R Z2615 u59 59),Z3965⟩,⟨(R Z404 u80 80),Z1572,(R u57 Z2924 57),Z4063⟩,⟨Z563,(R u101 Z1894 101),Z3454,Z4161⟩,⟨Z922,Z2259,Z3833,Z922⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1335 u89 89) u92 92),Z2661,(R Z3993 u100 100)⟩,⟨Z477,Z1599,(R u64 (R u28 Z3070 28) 64),Z4083⟩,⟨(R Z643 u5 5),Z1957,Z3582,(R Z643 u5 5)⟩,⟨(R Z985 u81 81),(R Z2353 u48 48),Z3897,(R Z985 u81 81)⟩⟩,⟨⟨(R Z162 u20 20),(R u28 Z1407 28),Z2771,(R Z4026 u20 20)⟩,⟨Z510,(R u101 (R u65 Z1698 65) 101),(R Z3237 u59 59),(R Z4109 u100 100)⟩,⟨Z724,(R u120 (R u112 Z2057 112) 120),Z3710,Z724⟩,⟨Z1076,Z2401,Z3923,Z1076⟩⟩,⟨⟨Z291,Z1530,(R u120 Z2839 120),Z4044⟩,⟨Z542,Z1782,Z3328,Z4132⟩,⟨Z783,Z2188,Z3774,Z783⟩,⟨(R u85 Z1166 85),(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3944,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 Z1228 120),Z2626,Z3970⟩,⟨Z429,Z1584,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4067 u100 100)⟩,⟨(R Z587 u44 44),(R u101 Z1901 101),Z3475,(R Z587 u44 44)⟩,⟨Z926,(R Z2273 u100 100),Z3861,Z926⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1388 u89 89) u92 92),Z2682,Z4006⟩,⟨Z486,(R u64 (R u28 Z1625 28) 64),(R u57 Z3117 57),Z4092⟩,⟨Z651,(R u101 Z1986 101),Z3653,Z651⟩,⟨Z1027,(R u112 Z2366 112),Z3903,Z1027⟩⟩,⟨⟨Z181,Z1447,(R u120 Z2792 120),(R Z4031 u20 20)⟩,⟨Z517,Z1726,(R (R Z3261 u125 125) u128 128),Z4114⟩,⟨Z746,(R u57 Z2076 57),Z3716,Z746⟩,⟨(R u85 Z1106 85),(R u112 Z2413 112),Z3927,(R u85 Z1106 85)⟩⟩,⟨⟨Z309,Z1538,Z2858,Z4049⟩,⟨Z546,(R Z1814 u100 100),Z3341,Z4145⟩,⟨Z791,(R (R Z2195 u44 44) u59 59),Z3780,Z791⟩,⟨(R u85 Z1170 85),(R u57 Z2490 57),(R Z3949 u100 100),(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1288,(R (R Z2642 u113 113) u123 123),Z3976⟩,⟨Z459,Z1588,(R u122 (R u121 Z2976 121) 122),Z4072⟩,⟨(R (R Z612 u80 80) u92 92),(R u37 Z1910 37),Z3517,(R (R Z612 u80 80) u92 92)⟩,⟨Z956,(R u101 Z2304 101),Z3875,Z956⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1393 u89 89) u123 123),(R u37 (R u21 Z2710 21) 37),(R Z4017 u20 20)⟩,⟨Z496,(R (R (R Z1655 u80 80) u92 92) u128 128),Z3167,Z4100⟩,⟨Z678,(R u101 Z1998 101),Z3665,Z678⟩,⟨(R Z1040 u92 92),(R u112 Z2371 112),Z3913,(R Z1040 u92 92)⟩⟩,⟨⟨(R Z191 u100 100),(R u85 Z1487 85),Z2804,Z4035⟩,⟨Z522,(R Z1761 u100 100),(R u64 Z3277 64),Z4121⟩,⟨Z762,(R (R Z2138 u44 44) u58 58),Z3722,Z762⟩,⟨(R u85 Z1110 85),(R u112 Z2417 112),Z3932,(R u85 Z1110 85)⟩⟩,⟨⟨Z344,Z1542,(R u120 Z2901 120),(R Z4053 u100 100)⟩,⟨Z551,(R Z1843 u44 44),Z3410,Z4151⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2217 u105 105) u123 123),Z3787,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u120 Z1215 120),(R Z2562 u58 58),Z3954,(R u120 Z1215 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z1221 120),Z2594,Z3960⟩,⟨(R Z400 u80 80),Z1553,(R (R u120 Z2910 120) u128 128),Z4059⟩,⟨Z560,(R u101 Z1890 101),Z3439,Z4158⟩,⟨(R Z904 u20 20),(R u112 Z2250 112),Z3823,(R Z904 u20 20)⟩⟩,⟨⟨(R u1 Z89 1),(R u28 Z1302 28),Z2649,Z3983⟩,⟨Z472,Z1596,(R u122 (R u121 Z2981 121) 122),Z4078⟩,⟨Z619,(R u101 Z1934 101),Z3570,Z619⟩,⟨Z971,Z2346,Z3885,Z971⟩⟩,⟨⟨Z150,(R u28 Z1401 28),(R u101 (R u85 Z2742 85) 101),(R (R Z4022 u20 20) u100 100)⟩,⟨Z501,(R u37 (R u1 Z1677 1) 37),Z3211,(R Z4106 u100 100)⟩,⟨(R Z719 u80 80),(R u112 Z2046 112),Z3696,(R Z719 u80 80)⟩,⟨(R u85 Z1062 85),Z2395,Z3919,(R u85 Z1062 85)⟩⟩,⟨⟨Z287,Z1520,(R Z2829 u56 56),Z4040⟩,⟨Z533,Z1773,Z3322,Z4128⟩,⟨Z778,(R (R Z2143 u44 44) u58 58),Z3749,Z778⟩,⟨(R u85 Z1156 85),(R u112 Z2466 112),Z3939,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1225,(R Z2616 u59 59),Z3966⟩,⟨(R Z405 u80 80),Z1580,(R u57 Z2926 57),Z4064⟩,⟨Z564,(R u101 Z1895 101),Z3458,Z4165⟩,⟨Z923,(R u112 Z2261 112),Z3835,Z923⟩⟩,⟨⟨Z113,Z1341,Z2677,Z3995⟩,⟨Z478,Z1605,(R (R (R Z3103 u92 92) u123 123) u128 128),Z4084⟩,⟨Z645,(R u37 Z1959 37),Z3613,Z645⟩,⟨(R Z988 u81 81),(R u112 Z2356 112),(R Z3900 u20 20),(R Z988 u81 81)⟩⟩,⟨⟨Z173,(R u28 Z1410 28),(R Z2777 u56 56),(R Z4027 u20 20)⟩,⟨Z512,Z1712,(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4111 u100 100)⟩,⟨Z736,(R u57 Z2067 57),Z3712,Z736⟩,⟨(R u21 Z1083 21),(R u112 Z2409 112),Z3924,(R u21 Z1083 21)⟩⟩,⟨⟨Z293,Z1532,(R u120 Z2840 120),Z4045⟩,⟨Z543,Z1808,Z3331,Z4141⟩,⟨Z785,(R (R Z2191 u44 44) u59 59),Z3775,Z785⟩,⟨(R u85 Z1167 85),(R (R u112 (R Z2485 u80 80) 112) u128 128),Z3945,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u57 Z1239 57),Z2630,Z3971⟩,⟨(R u65 Z434 65),Z1585,(R u122 (R u121 Z2973 121) 122),Z4068⟩,⟨Z593,(R u101 (R Z1904 u69 69) 101),Z3488,Z593⟩,⟨(R Z934 u81 81),(R u37 Z2278 37),Z3866,(R Z934 u81 81)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u120 Z2684 120),Z4011⟩,⟨Z488,Z1634,Z3158,Z4097⟩,⟨(R Z669 u69 69),(R u101 Z1987 101),Z3656,(R Z669 u69 69)⟩,⟨(R Z1036 u92 92),(R u112 Z2368 112),Z3905,(R Z1036 u92 92)⟩⟩,⟨⟨Z184,(R u21 Z1461 21),(R u120 Z2793 120),(R Z4032 u20 20)⟩,⟨Z518,Z1727,(R u64 Z3265 64),Z4116⟩,⟨Z747,(R u57 Z2080 57),Z3718,Z747⟩,⟨(R u85 Z1107 85),(R u112 Z2414 112),(R Z3928 u100 100),(R u85 Z1107 85)⟩⟩,⟨⟨Z320,Z1539,(R u120 Z2888 120),Z4050⟩,⟨Z547,Z1828,Z3351,Z4146⟩,⟨Z794,Z2201,Z3782,Z794⟩,⟨(R u85 Z1171 85),Z2511,Z3950,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u28 Z1290 28),(R Z2643 u113 113),Z3978⟩,⟨Z465,Z1589,(R u122 (R u121 Z2977 121) 122),Z4073⟩,⟨(R (R Z614 u80 80) u92 92),(R u37 Z1913 37),Z3521,(R (R Z614 u80 80) u92 92)⟩,⟨(R Z957 u20 20),(R (R Z2325 u105 105) u125 125),Z3876,(R Z957 u20 20)⟩⟩,⟨⟨(R u65 Z130 65),(R u28 Z1395 28),(R u37 (R u21 Z2716 21) 37),(R Z4018 u20 20)⟩,⟨Z497,(R (R (R Z1657 u80 80) u92 92) u128 128),(R u64 Z3172 64),Z4101⟩,⟨Z684,(R u101 Z2000 101),Z3666,Z684⟩,⟨(R Z1041 u92 92),Z2375,Z3915,(R Z1041 u92 92)⟩⟩,⟨⟨Z258,(R (R Z1496 u89 89) u125 125),Z2806,Z4036⟩,⟨Z528,(R Z1762 u100 100),Z3317,Z4122⟩,⟨(R Z772 u80 80),(R Z2139 u44 44),Z3724,(R Z772 u80 80)⟩,⟨(R u85 Z1111 85),(R u112 Z2418 112),Z3933,(R u85 Z1111 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1543,(R u120 Z2904 120),Z4054⟩,⟨Z554,(R Z1844 u44 44),Z3412,Z4152⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z2218 u105 105),Z3789,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1216,(R Z2565 u58 58),Z3955,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1222,Z2595,(R Z3963 u20 20)⟩,⟨(R Z401 u80 80),Z1560,(R (R u120 Z2911 120) u128 128),Z4060⟩,⟨Z561,(R u101 Z1891 101),Z3441,Z4159⟩,⟨Z920,(R u112 Z2255 112),Z3825,Z920⟩⟩,⟨⟨(R u1 Z100 1),(R Z1313 u58 58),Z2650,Z3985⟩,⟨Z474,Z1597,(R u122 (R u121 Z2982 121) 122),Z4081⟩,⟨Z621,(R u101 Z1938 101),Z3575,Z621⟩,⟨Z972,Z2347,Z3895,Z972⟩⟩,⟨⟨Z156,(R u28 Z1404 28),Z2753,(R Z4023 u20 20)⟩,⟨Z502,(R u37 (R u1 Z1678 1) 37),(R u64 Z3213 64),(R Z4107 u100 100)⟩,⟨(R Z720 u80 80),(R u120 (R u112 Z2051 112) 120),Z3707,(R Z720 u80 80)⟩,⟨(R u85 Z1066 85),Z2399,Z3920,(R u85 Z1066 85)⟩⟩,⟨⟨Z288,Z1527,(R u120 Z2837 120),Z4042⟩,⟨Z539,Z1774,Z3325,Z4130⟩,⟨Z779,(R Z2165 u105 105),Z3756,Z779⟩,⟨(R u85 Z1157 85),(R u112 Z2472 112),Z3940,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u120 Z1226 120),(R Z2618 u59 59),Z3968⟩,⟨(R u1 Z408 1),Z1582,(R u57 Z2927 57),Z4065⟩,⟨Z565,(R u101 Z1896 101),Z3463,Z4166⟩,⟨Z924,(R u112 Z2262 112),Z3837,Z924⟩⟩,⟨⟨(R u65 Z115 65),(R Z1367 u59 59),(R u120 Z2678 120),Z3997⟩,⟨Z479,Z1606,(R u57 Z3106 57),Z4088⟩,⟨Z647,(R u37 Z1961 37),Z3620,Z647⟩,⟨Z1018,(R u112 Z2358 112),Z3901,Z1018⟩⟩,⟨⟨Z175,(R u28 Z1413 28),(R u120 Z2790 120),(R Z4028 u20 20)⟩,⟨Z513,Z1723,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4112 u100 100)⟩,⟨Z737,(R u57 Z2070 57),Z3713,Z737⟩,⟨(R u85 Z1103 85),(R u112 Z2411 112),Z3925,(R u85 Z1103 85)⟩⟩,⟨⟨Z305,Z1536,(R u120 Z2841 120),Z4047⟩,⟨Z544,(R Z1812 u100 100),Z3339,Z4142⟩,⟨Z788,(R (R Z2193 u44 44) u59 59),Z3776,Z788⟩,⟨(R u85 Z1168 85),(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3946,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u57 Z1245 57),Z2639,Z3973⟩,⟨(R u65 Z443 65),Z1586,(R u122 (R u121 Z2974 121) 122),Z4069⟩,⟨Z600,Z1905,Z3491,Z600⟩,⟨Z936,(R u37 Z2285 37),Z3868,Z936⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u120 Z2686 120),Z4013⟩,⟨Z489,(R (R Z1653 u80 80) u92 92),(R u64 Z3160 64),Z4098⟩,⟨(R Z670 u69 69),(R u101 Z1995 101),Z3658,(R Z670 u69 69)⟩,⟨(R Z1037 u92 92),(R u112 Z2369 112),Z3907,(R Z1037 u92 92)⟩⟩,⟨⟨(R Z189 u100 100),(R u85 Z1475 85),(R u120 Z2794 120),(R Z4033 u20 20)⟩,⟨Z519,Z1729,(R u64 Z3268 64),Z4117⟩,⟨Z749,Z2117,Z3719,Z749⟩,⟨(R u85 Z1108 85),(R u112 Z2415 112),Z3929,(R u85 Z1108 85)⟩⟩,⟨⟨Z331,Z1540,(R u120 Z2889 120),Z4051⟩,⟨Z548,(R Z1839 u44 44),Z3352,Z4147⟩,⟨(R Z803 u48 48),Z2205,Z3784,(R Z803 u48 48)⟩,⟨Z1213,Z2541,Z3951,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u28 Z1291 28),(R (R Z2644 u113 113) u123 123),Z3979⟩,⟨Z466,Z1591,(R u122 (R u121 Z2978 121) 122),Z4074⟩,⟨(R (R Z616 u80 80) u92 92),(R u37 Z1915 37),Z3524,(R (R Z616 u80 80) u92 92)⟩,⟨Z967,Z2329,Z3878,Z967⟩⟩,⟨⟨Z139,(R u28 Z1397 28),(R u37 (R u21 Z2719 21) 37),(R Z4019 u20 20)⟩,⟨Z498,(R (R (R Z1658 u80 80) u92 92) u128 128),(R u64 Z3173 64),Z4102⟩,⟨Z694,Z2011,Z3668,Z694⟩,⟨(R u21 Z1044 21),Z2380,Z3916,(R u21 Z1044 21)⟩⟩,⟨⟨Z261,Z1500,Z2823,Z4037⟩,⟨Z530,Z1765,Z3318,Z4123⟩,⟨(R Z773 u80 80),(R (R Z2140 u44 44) u58 58),Z3733,(R Z773 u80 80)⟩,⟨(R u85 Z1112 85),Z2420,Z3935,(R u85 Z1112 85)⟩⟩,⟨⟨(R Z352 u69 69),Z1545,(R (R u120 Z2906 120) u128 128),Z4055⟩,⟨Z555,(R u37 Z1879 37),Z3424,Z4153⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z2219 u105 105) u123 123),Z3791,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u120 Z1217 120),(R Z2566 u58 58),Z3956,(R u120 Z1217 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
