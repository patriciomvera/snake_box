import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2755596 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125354929586206) (lf 57349) (lf 57349)) (lf 10920940892388331913224) (lf 647245) (lf 15906709681)) (node (node (lf 756683911430455428) (lf 15302418532) (lf 756683911430455428) (lf 756683911430455428)) (lf 97318390276241) (lf 6107603027) (lf 8389599329)) (node (lf 14429642899) (lf 68723570810909) (lf 68725987057749) (lf 3506485)) (node (lf 4362346525) (lf 46734143692805) (lf 57731273498665) (lf 3211631))) (node (node (node (lf 4630814725) (lf 16643981347) (lf 4630814725) (lf 4630814725)) (lf 1417261) (lf 6241755205) (lf 2007219)) (node (node (lf 87420906365063) (lf 117661971955796) (lf 87420906365063) (lf 87420906365063)) (lf 1532083) (lf 186923151433796) (lf 3482023)) (node (lf 102815008792731) (lf 139100905906333) (lf 6510338129) (lf 3342663)) (node (lf 123708011454609) (lf 125908377182341) (lf 16712016101) (lf 3416479))) (node (node (node (lf 2617434119) (lf 12080144436) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 7449862223) (lf 16443416757)) (node (node (lf 7674566190327676371080) (lf 126458870415456) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 104465551376534) (lf 118761685926086) (lf 3490073)) (node (lf 103914386186389) (lf 1564859) (lf 1053968771944571074) (lf 3391829)) (node (lf 88255274414894044026257412) (lf 98531217785703672605851654) (lf 2056427) (lf 123154966773776))) (node (node (node (lf 40134925950983) (lf 123158187999296) (lf 40134925950983) (lf 40134925950983)) (lf 16040583343) (lf 14027448521) (lf 68727732019293)) (node (node (lf 99516339626117) (lf 138555109113976) (lf 99516339626117) (lf 99516339626117)) (lf 12819325083) (lf 1117015867454570708) (lf 3424553)) (node (lf 52231030431759) (lf 12953559201) (lf 61029808136231) (lf 3514795)) (node (lf 11745435815) (lf 40136939708425) (lf 1957999) (lf 123155772080156)))) (node (node (node (node (lf 1106053) (lf 138549069316126) (lf 1106053) (lf 1106053)) (lf 11342749833) (lf 1695949) (lf 130857723101360)) (node (node (lf 15944059559941) (lf 16643981379) (lf 15944059559941) (lf 15944059559941)) (lf 11879686289) (lf 14430150867) (lf 211114555015264)) (node (lf 14429642887) (lf 139101174472891) (lf 51132995575837) (lf 3326269)) (node (lf 6509830161) (lf 97926090784102505085681668) (lf 66527500738633) (lf 3359091))) (node (node (node (lf 10000375941) (lf 11274838056) (lf 10000375941) (lf 10000375941)) (lf 3020201997) (lf 7315496973) (lf 1859795)) (node (node (lf 96217938911367) (lf 14227955796) (lf 96217938911367) (lf 96217938911367)) (lf 1387141674136125476) (lf 1098997070630109332) (lf 3178761)) (node (lf 120409073901723) (lf 9298023808193998979228) (lf 12986944728738600452128) (lf 3457353)) (node (lf 319523) (lf 8412670170696942895236) (lf 128108474212521) (lf 3383707))) (node (node (node (lf 11208302727) (lf 117659824472116) (lf 11208302727) (lf 11208302727)) (lf 3288719399) (lf 14027448463) (lf 136905574121688)) (node (node (lf 5570224147) (lf 138553498501216) (lf 5570224147) (lf 5570224147)) (lf 1581225) (lf 118211594469526) (lf 3440925)) (node (lf 6936696433977169445004) (lf 1564831) (lf 59930162274341) (lf 3539285)) (node (lf 125906229502117) (lf 127008023060679) (lf 13429720636300764741676) (lf 15771762704))) (node (node (node (lf 2751602697) (lf 15772155968) (lf 2751602697) (lf 2751602697)) (lf 35737416622121) (lf 123709085556937) (lf 68726792364093)) (node (lf 810733704834072708) (lf 9224227824150620029082) (lf 6376104027) (lf 3195179)) (node (lf 855771900802187414) (lf 565315) (lf 13208364209916567142438) (lf 3375461)) (node (lf 127005338427527) (lf 12101532526851584983048) (lf 16040911023) (lf 136349911810076)))) (node (node (node (node (lf 1597575) (lf 1597475) (lf 1597575) (lf 1597575)) (lf 876591) (lf 1695939) (lf 1007667)) (node (node (lf 95118293082253) (lf 116561655005256) (lf 95118293082253) (lf 95118293082253)) (lf 1466419) (lf 14430134419) (lf 3195139)) (node (lf 18790662152) (lf 106115557138605) (lf 53332690001999) (lf 3440961)) (node (lf 106113677910173) (lf 125907840344261) (lf 15638257893) (lf 3449251))) (node (node (node (lf 13221666949) (lf 117659019165736) (lf 13221666949) (lf 13221666949)) (lf 11879686309) (lf 15906480269) (lf 16712114405)) (node (node (lf 1187857) (lf 123159664394326) (lf 1187857) (lf 1187857)) (lf 169328817643556) (lf 1761367) (lf 3244301)) (node (lf 981886983952621714) (lf 12953575611) (lf 15101264032) (lf 3195211)) (node (lf 29140078370853) (lf 56630151028807) (lf 9150634525732254580904) (lf 9663963152))) (node (node (node (lf 13355835527) (lf 12080472116) (lf 13355835527) (lf 13355835527)) (lf 7449468967) (lf 1712209) (lf 2072827)) (node (node (lf 12013707411) (lf 136354743648356) (lf 12013707411) (lf 12013707411)) (lf 136352328220840) (lf 123709622509769) (lf 3326241)) (node (lf 846763051944411276) (lf 35738221944865) (lf 9003074085041039229124) (lf 3178845)) (node (lf 1026919682631073957) (lf 127007486173319) (lf 15906676909) (lf 10469269532))) (node (node (node (lf 79791760605864921497911300) (lf 13423370312) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26941055115281) (lf 123709085556881) (lf 139105000128700)) (node (lf 1237015) (lf 33539064504349) (lf 6376087579) (lf 3522863)) (node (lf 2214846493) (lf 1614019) (lf 1071984270166999238) (lf 3539301)) (node (lf 26940786663461) (lf 119311039013063) (lf 16040911055) (lf 98966650126366)))) (node (node (node (node (lf 872488965) (lf 15033172003) (lf 872488965) (lf 872488965)) (lf 1532077) (lf 1053962173398220994) (lf 1666398938913718322)) (node (node (lf 112711552835717) (lf 126457259802696) (lf 112711552835717) (lf 112711552835717)) (lf 11289668610479358230546) (lf 1531274456545771588) (lf 3293443)) (node (lf 32437673631771) (lf 139101174472861) (lf 12913153249393756454942) (lf 3178821)) (node (lf 123708011454623) (lf 125907571875973) (lf 16712016103) (lf 3187075))) (node (node (node (lf 1543577607) (lf 11275165736) (lf 1543577607) (lf 1543577607)) (lf 12684992677) (lf 6376005711) (lf 16980549845)) (node (node (lf 82209907429028706310520840) (lf 15772336214) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 1564839) (lf 1540282755446358038) (lf 3277079)) (node (lf 10478164998020239958042) (lf 106115691307167) (lf 1859683) (lf 3342667)) (node (lf 55528088969221) (lf 56629748359175) (lf 1007723) (lf 13087408144))) (node (node (node (lf 1122313) (lf 13087801408) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 53331750363153) (lf 2056379)) (node (node (lf 7748434236364146507923) (lf 138553901154406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228341811) (lf 136904298930389) (lf 3211559)) (node (lf 52231030448159) (lf 12953575613) (lf 9003074083391570215076) (lf 3162463)) (node (lf 56627600613383) (lf 8486466154191170060422) (lf 139104127590605) (lf 13087506460))) (node (node (node (lf 92918464454789) (lf 14362894422) (lf 92918464454789) (lf 92918464454789)) (lf 11879702697) (lf 14027399313) (lf 16779165886)) (node (lf 5838725143) (lf 68723839311925) (lf 53332555817045) (lf 3375413)) (node (lf 4362346527) (lf 1613893) (lf 1071983720075411622) (lf 3539303)) (node (lf 10920688686960707141640) (lf 8560226109437932765320) (lf 16040960209) (lf 109961766567966))))) (node (node (node (node (node (lf 548869) (lf 126454441230366) (lf 548869) (lf 548869)) (lf 11342766245) (lf 745551) (lf 130857723298000)) (node (node (lf 900812294115631238) (lf 15436636262) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879686313) (lf 5704933395) (lf 8389599297)) (node (lf 10671546503) (lf 95509714830349899919622172) (lf 53332555767837) (lf 3522869)) (node (lf 6509830173) (lf 55530236715013) (lf 66527500755017) (lf 3285391))) (node (node (node (lf 10000343173) (lf 16912449571) (lf 10000343173) (lf 10000343173)) (lf 4094042157) (lf 7315497029) (lf 2056419)) (node (node (lf 96216999387271) (lf 123159530176596) (lf 96216999387271) (lf 96216999387271)) (lf 1466515) (lf 119311307530389) (lf 3514795)) (node (lf 120407194837147) (lf 7084401006900703232156) (lf 6510321745) (lf 3375433)) (node (lf 864779649745649808) (lf 8412670172896167502018) (lf 15638241481) (lf 3441021))) (node (node (node (lf 4764917767) (lf 13087703092) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 6375989263) (lf 2039929)) (node (node (lf 7674638256168252850316) (lf 15033262176) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1581237) (lf 118761685926038) (lf 3522841)) (node (lf 103914386186381) (lf 12819325087) (lf 1876069) (lf 3424597)) (node (lf 95119098552453) (lf 118211393167559) (lf 1941613) (lf 125353990062096))) (node (node (node (lf 1140924421) (lf 125357211287616) (lf 1140924421) (lf 1140924421)) (lf 16040452239) (lf 15101206735) (lf 8389501021)) (node (lf 117108525670533) (lf 16845889723) (lf 1117012018962530504) (lf 3457321)) (node (lf 88521357615255) (lf 106115557105825) (lf 13208364209916567371846) (lf 3539297)) (node (lf 127005338443943) (lf 57729259986953) (lf 1648378493627121710) (lf 125354795368476)))) (node (node (node (node (lf 1204357) (lf 11274616867) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 1679555) (lf 130857454665904)) (node (node (lf 9887797121270329483268) (lf 16644595832) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12953460905) (lf 14698586323) (lf 211114555015232)) (node (lf 963857191810515078) (lf 103916399665309) (lf 68725718556701) (lf 3350935)) (node (lf 6510092321) (lf 97926681079912863791333380) (lf 66527500738601) (lf 3252619))) (node (node (node (lf 11074117765) (lf 13087604776) (lf 11074117765) (lf 11074117765)) (lf 7315234853) (lf 15906513101) (lf 1859763)) (node (node (lf 113811198828687) (lf 15772319828) (lf 113811198828687) (lf 113811198828687)) (lf 1387141674136125476) (lf 9002984002601856041108) (lf 3211529)) (node (lf 120409073868947) (lf 1564735) (lf 123709622460577) (lf 3490121)) (node (lf 417827) (lf 8412670172895966150788) (lf 16712016073) (lf 3244417))) (node (node (node (lf 13355786375) (lf 123157382692916) (lf 13355786375) (lf 13355786375)) (lf 7449485359) (lf 16040714439) (lf 2056315)) (node (node (lf 10109185075051814371347) (lf 126459138850916) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 2040001) (lf 123709622509781) (lf 3490077)) (node (lf 720662262378037388) (lf 12819226783) (lf 13134568226422340206660) (lf 3359063)) (node (lf 125905692565637) (lf 118210990497927) (lf 13429788191944845393964) (lf 136349106503696))) (node (node (node (lf 4899086345) (lf 136352327729216) (lf 4899086345) (lf 4899086345)) (lf 26941189333009) (lf 14027432137) (lf 14020088513050138345532)) (node (lf 954862087519248530) (lf 1548349) (lf 8255152219) (lf 3244331)) (node (lf 855771900802154638) (lf 581699) (lf 13208364209366475784230) (lf 3391845)) (node (lf 15503515783) (lf 12101532530700077023240) (lf 1958095) (lf 138548935098396)))) (node (node (node (node (lf 1597587) (lf 13422362659) (lf 1597587) (lf 1597587)) (lf 876603) (lf 1794255) (lf 811091)) (node (node (lf 112710479126669) (lf 117661166649416) (lf 112710479126669) (lf 112710479126669)) (lf 3959857203) (lf 14698569875) (lf 3227907)) (node (lf 153933775552520) (lf 139101174472885) (lf 53332690001951) (lf 3506497)) (node (lf 123705863954589) (lf 112713432342661) (lf 136904835916005) (lf 3473785))) (node (node (node (lf 13221798021) (lf 123156577386536) (lf 13221798021) (lf 13221798021)) (lf 12685025453) (lf 1062963875027648652) (lf 16712114389)) (node (node (lf 44531361882121) (lf 125358687682646) (lf 44531361882121) (lf 44531361882121)) (lf 12685058213) (lf 52232641470535) (lf 3457297)) (node (lf 1286173) (lf 12953575599) (lf 15101198496) (lf 3244363)) (node (lf 55528357437477) (lf 43435608825863) (lf 893035) (lf 92368640737296))) (node (node (node (lf 11208417415) (lf 136351522422836) (lf 11208417415) (lf 11208417415)) (lf 7449600047) (lf 53331750412361) (lf 16980599003)) (node (node (lf 10403111059) (lf 138553766936676) (lf 10403111059) (lf 10403111059)) (lf 1531963) (lf 136904298930391) (lf 3178789)) (node (lf 846764701413179532) (lf 4362575921) (lf 9003074085041039229092) (lf 3277149)) (node (lf 1026919682362613892) (lf 127008023044231) (lf 16980484301) (lf 92369446043676))) (node (node (node (lf 92918464454791) (lf 14227767363) (lf 92918464454791) (lf 92918464454791)) (lf 35737416572945) (lf 14027432081) (lf 139105000063164)) (node (lf 2080563219) (lf 68723570860085) (lf 14698569883) (lf 3178801)) (node (lf 35736342749213) (lf 1630403) (lf 1071984270166999206) (lf 3359079)) (node (lf 22542605918217) (lf 119311039013061) (lf 16040911023) (lf 105563719991326)))) (node (node (node (node (lf 2483101701) (lf 15301640227) (lf 2483101701) (lf 2483101701)) (lf 1925293) (lf 1679437) (lf 2056437)) (node (node (lf 112711552966797) (lf 13422649416) (lf 112711552966797) (lf 112711552966797)) (lf 1482931) (lf 186923151433810) (lf 3326211)) (node (lf 50029859676187) (lf 103915996946589) (lf 1843297) (lf 3227973)) (node (lf 106113677893777) (lf 125908377247941) (lf 15638257865) (lf 3219847))) (node (node (node (lf 2617319431) (lf 136350717116456) (lf 2617319431) (lf 2617319431)) (lf 11611185293) (lf 7449747535) (lf 16980549813)) (node (node (lf 82209907429036952849072136) (lf 136353804124246) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1564823) (lf 1540278906820018198) (lf 3375385)) (node (lf 10478164998020239958028) (lf 12953575599) (lf 6913040483) (lf 3178833)) (node (lf 55528894341157) (lf 56630687948871) (lf 1941739) (lf 109960827043856))) (node (node (node (lf 1140924423) (lf 109964048269376) (lf 1140924423) (lf 1140924423)) (lf 12819226791) (lf 12396644407632502292552) (lf 16846119099)) (node (node (lf 99516339626131) (lf 16643981419) (lf 99516339626131) (lf 99516339626131)) (lf 12819341499) (lf 136903762026697) (lf 3309863)) (node (lf 17044242358287) (lf 12953575601) (lf 9003074085041038983332) (lf 3211615)) (node (lf 10846892702916925472774) (lf 8486466157489704943750) (lf 139104127590573) (lf 109961632350236))) (node (node (node (lf 110510650499205) (lf 15033172035) (lf 110510650499205) (lf 110510650499205)) (lf 106114751783057) (lf 15101206673) (lf 2048190)) (node (lf 5838659591) (lf 68723839311901) (lf 68725718605909) (lf 3391797)) (node (lf 6509830175) (lf 46734412161093) (lf 1908841) (lf 3178861)) (node (lf 10920940892388331929636) (lf 8560262138234951729288) (lf 16040927441) (lf 116558836432926))))) (node (node (node (node (node (lf 155655) (lf 10604077086) (lf 155655) (lf 155655)) (lf 11342766217) (lf 876635) (lf 130857723297968)) (node (node (lf 900812294115631236) (lf 876611) (lf 900812294115631236) (lf 900812294115631236)) (lf 106114751766673) (lf 6107619411) (lf 8389402689)) (node (lf 118208171532423) (lf 106115557187765) (lf 68725987057693) (lf 3178813)) (node (lf 53328528777233) (lf 55531042086981) (lf 66527500754985) (lf 3342703))) (node (node (node (lf 11074084997) (lf 98967321215016) (lf 11074084997) (lf 11074084997)) (lf 7315267629) (lf 5167947789) (lf 2056403)) (node (node (lf 96217938927759) (lf 125358553464916) (lf 96217938927759) (lf 96217938927759)) (lf 12550824083) (lf 1098997070630109380) (lf 3547567)) (node (lf 120407060603027) (lf 9298023808194401697964) (lf 6510321697) (lf 3408201)) (node (lf 1008911880453079196) (lf 7822338331541218279556) (lf 15638241449) (lf 3506557))) (node (node (node (lf 4765048839) (lf 109963242962996) (lf 4765048839) (lf 4765048839)) (lf 8707709976289488437388) (lf 14027448519) (lf 25233924200)) (node (node (lf 7674638256168252850312) (lf 15772418144) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1482921) (lf 972895731106496662) (lf 3244315)) (node (lf 103914654638229) (lf 12819226783) (lf 59930162520133) (lf 3473749)) (node (lf 125905692598437) (lf 127007486189767) (lf 68726792429645) (lf 126453501706256))) (node (node (node (lf 2751537157) (lf 126456722931776) (lf 2751537157) (lf 2751537157)) (lf 8781505959783715618958) (lf 123709085573265) (lf 8389500989)) (node (lf 117110136348821) (lf 12550824091) (lf 1117015867454570696) (lf 3522857)) (node (lf 7010483411371519295630) (lf 869299194305052832) (lf 13208364209916567371814) (lf 3309923)) (node (lf 15503532199) (lf 12101532530700077023300) (lf 1958119) (lf 126454307012636)))) (node (node (node (node (lf 1597573) (lf 12080021539) (lf 1597573) (lf 1597573)) (lf 483373) (lf 1794253) (lf 129757943038128)) (node (node (lf 9887797121271134789636) (lf 16912449603) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879653521) (lf 14295916691) (lf 3162371)) (node (lf 153933775552520) (lf 139100906021045) (lf 105181121531399715726917660) (lf 3375425)) (node (lf 87046201075363972919820304) (lf 97926681115943859833552900) (lf 57731139051561) (lf 3375481))) (node (node (node (lf 13221601413) (lf 109962437656616) (lf 13221601413) (lf 13221601413)) (lf 7315365933) (lf 15906480325) (lf 1126034062429536434)) (node (node (lf 927837190414786694) (lf 136353669906516) (lf 927837190414786694) (lf 927837190414786694)) (lf 169328817643570) (lf 1098995421161226388) (lf 3227913)) (node (lf 837756402579759250) (lf 35738356244511) (lf 15101264080) (lf 3539273)) (node (lf 811043) (lf 1630279) (lf 16712016041) (lf 85771570872336))) (node (node (node (lf 10134610055) (lf 125356405981236) (lf 10134610055) (lf 10134610055)) (lf 4228243495) (lf 13893165199) (lf 8389615675)) (node (node (lf 10134659219) (lf 15301697636) (lf 10134659219) (lf 10134659219)) (lf 2039977) (lf 119311441764553) (lf 3522845)) (node (lf 846764701413228692) (lf 1581121) (lf 13134568226422340206628) (lf 3408215)) (node (lf 125906229436549) (lf 127007083520135) (lf 16980484325) (lf 138548129792016))) (node (node (node (lf 40134926016521) (lf 138551351017536) (lf 40134926016521) (lf 40134926016521)) (lf 35737416622097) (lf 114912724066449) (lf 139105000128748)) (node (lf 954862087049461892) (lf 35738222026805) (lf 6241869851) (lf 3309867)) (node (lf 855771350710796430) (lf 680003) (lf 131407277777095) (lf 3457381)) (node (lf 1035923583082487942) (lf 12101532530700077006856) (lf 1958063) (lf 10603487262)))) (node (node (node (node (lf 106662426886276) (lf 14227767331) (lf 106662426886276) (lf 106662426886276)) (lf 10994736881380318609442) (lf 1925327) (lf 811059)) (node (node (lf 112711552868493) (lf 123158724870216) (lf 112711552868493) (lf 112711552868493)) (lf 3557187603) (lf 8043744303020015894674) (lf 3252619)) (node (lf 18790744072) (lf 106115557073053) (lf 52232909938719) (lf 3522881)) (node (lf 106113677910161) (lf 125908377215173) (lf 128108608659657) (lf 3506553))) (node (node (node (lf 7231862348606289805445) (lf 125355600674856) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686285) (lf 1695823) (lf 16712114357)) (node (node (lf 44533509398541) (lf 126458199326806) (lf 44533509398541) (lf 44533509398541)) (lf 12148056213) (lf 52232641372183) (lf 3522833)) (node (lf 51131384602653) (lf 12953575583) (lf 123709555343520) (lf 3260747)) (node (lf 29139809902597) (lf 56630687899719) (lf 909419) (lf 98965710602256))) (node (node (node (lf 13355901063) (lf 138550545711156) (lf 13355901063) (lf 13355901063)) (lf 91277957943850287122137102) (lf 53331750412305) (lf 16980598971)) (node (node (lf 12013756563) (lf 15435915366) (lf 12013756563) (lf 12013756563)) (lf 4094124083) (lf 136903762043081) (lf 3309861)) (node (lf 1302559) (lf 4362477601) (lf 8707908163813707907236) (lf 3293533)) (node (lf 1368103) (lf 7896134315035445444742) (lf 16980484269) (lf 98966515908636))) (node (node (node (lf 110510650499207) (lf 14228676692) (lf 110510650499207) (lf 110510650499207)) (lf 11215908654132681342992) (lf 15101206729) (lf 139104597409980)) (node (lf 5838659603) (lf 35738221977645) (lf 16846119067) (lf 3277107)) (node (lf 53328528793629) (lf 1728707) (lf 1044962122311188646) (lf 3408231)) (node (lf 26940786647049) (lf 8560262142083443769540) (lf 16040714415) (lf 10603749406)))) (node (node (node (node (lf 4630585349) (lf 15435874339) (lf 4630585349) (lf 4630585349)) (lf 1532079) (lf 5436448837) (lf 2007267)) (node (node (lf 918828891648401540) (lf 136352864600136) (lf 918828891648401540) (lf 918828891648401540)) (lf 12550840499) (lf 186922681647172) (lf 3350935)) (node (lf 10404369013426501148690) (lf 139100905971885) (lf 6510338141) (lf 3342661)) (node (lf 123705863938193) (lf 117111747289221) (lf 15638257833) (lf 3342715))) (node (node (node (lf 4764803079) (lf 138549740404776) (lf 4764803079) (lf 4764803079)) (lf 15906218149) (lf 6375989319) (lf 16443547861)) (node (node (lf 97317584773257) (lf 138552827412566) (lf 97317584773257) (lf 97317584773257)) (lf 1368215) (lf 1540282755446259734) (lf 3408153)) (node (lf 103914654638235) (lf 12953575583) (lf 106993846205060452603936802) (lf 3293521)) (node (lf 55528894275589) (lf 56630687883271) (lf 1958123) (lf 116557896908816))) (node (node (node (lf 2751537159) (lf 116561118134336) (lf 2751537159) (lf 2751537159)) (lf 11745419407) (lf 12396576851988690042896) (lf 2072701)) (node (node (lf 117108525670547) (lf 16644923512) (lf 117108525670547) (lf 117108525670547)) (lf 12685107355) (lf 136904298930377) (lf 3375401)) (node (lf 52228882915351) (lf 12953575585) (lf 1892455) (lf 3318163)) (node (lf 10847144904496058220550) (lf 1646665) (lf 130307497500845) (lf 116558702215196))) (node (node (node (lf 110512261111941) (lf 15033983072) (lf 110512261111941) (lf 110512261111941)) (lf 12953460911) (lf 1728595) (lf 1949886)) (node (lf 10256777031044682629126) (lf 33538661785629) (lf 51133398294557) (lf 3424565)) (node (lf 53328528793617) (lf 55530505183301) (lf 66527500755045) (lf 3309933)) (node (lf 10920940888539839889416) (lf 8560262142083443769480) (lf 16040730801) (lf 117658348077086))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136350046027806) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15637749927) (lf 12175328519692063703106) (lf 1071986469257216176)) (node (node (lf 1155085) (lf 1597547) (lf 1155085) (lf 1155085)) (lf 12953460909) (lf 5839151123) (lf 8120967233)) (node (lf 14429708439) (lf 106115557187741) (lf 68725718556749) (lf 3309885)) (node (lf 4362346513) (lf 55531042021381) (lf 57731273269289) (lf 3482023))) (node (node (node (lf 13221568645) (lf 105564391079976) (lf 13221568645) (lf 13221568645)) (lf 4094009381) (lf 7315628109) (lf 2056371)) (node (node (lf 113810124972175) (lf 126458065109076) (lf 113810124972175) (lf 113810124972175)) (lf 1482805) (lf 972894631594852500) (lf 3383707)) (node (lf 120409073885339) (lf 9298023808194401697948) (lf 6510223393) (lf 3424585)) (node (lf 303139) (lf 8412634141899923931268) (lf 136904835899593) (lf 3539325))) (node (node (node (lf 10134560903) (lf 116560312827956) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 16040730831) (lf 16712114409)) (node (node (lf 7674638256168252833928) (lf 136354475212896) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 2039989) (lf 118761685827734) (lf 3391773)) (node (lf 103914654638221) (lf 1564847) (lf 55531981545509) (lf 3490133)) (node (lf 99517413499013) (lf 113812943986823) (lf 68726792429613) (lf 9664552976))) (node (node (node (lf 4899020805) (lf 12885778496) (lf 4899020805) (lf 4899020805)) (lf 1450033) (lf 14027448465) (lf 8389369917)) (node (lf 117110136283269) (lf 16845856923) (lf 1117015867454554312) (lf 3162411)) (node (lf 720663361889681550) (lf 1597507) (lf 13208337187768711561254) (lf 3342691)) (node (lf 15503581351) (lf 12101424440460528091144) (lf 16040911055) (lf 10469859356)))) (node (node (node (node (lf 1204359) (lf 12885426211) (lf 1204359) (lf 1204359)) (lf 483375) (lf 1925325) (lf 1007699)) (node (node (lf 86321394720901) (lf 16913031292) (lf 86321394720901) (lf 86321394720901)) (lf 12953460881) (lf 14698602707) (lf 3187075)) (node (lf 18790744086) (lf 139100906021021) (lf 53332690034775) (lf 3408193)) (node (lf 88521357631633) (lf 117111747322053) (lf 66527500509225) (lf 3408249))) (node (node (node (lf 11074183301) (lf 116559507521576) (lf 11074183301) (lf 11074183301)) (lf 7315234829) (lf 13758931085) (lf 16980582645)) (node (node (lf 927837191354310790) (lf 138552693194836) (lf 927837191354310790) (lf 927837191354310790)) (lf 169328347856932) (lf 1098997070629994644) (lf 3178765)) (node (lf 981886983818403986) (lf 106115691405471) (lf 123709555343520) (lf 3162443)) (node (lf 1351717) (lf 47834058006599) (lf 15638012073) (lf 86871082516496))) (node (node (node (lf 11208351879) (lf 126455917625396) (lf 11208351879) (lf 11208351879)) (lf 3154436111) (lf 16040714383) (lf 13946297033705294348346)) (node (node (lf 10403094675) (lf 15772450916) (lf 10403094675) (lf 10403094675)) (lf 16711688361) (lf 136903762043093) (lf 3211553)) (node (lf 846764701413228684) (lf 35738356260897) (lf 13134550210374361710628) (lf 3539287)) (node (lf 810742502202318980) (lf 127008023109831) (lf 15906676941) (lf 86871887822876))) (node (node (node (lf 4899282953) (lf 13422362691) (lf 4899282953) (lf 4899282953)) (lf 35737416605737) (lf 15101206733) (lf 1139548161054703804)) (node (lf 954862087519248516) (lf 68723839311931) (lf 6376087635) (lf 3326251)) (node (lf 1318945) (lf 811075) (lf 131407143297191) (lf 3506533)) (node (lf 1384489) (lf 114912455614661) (lf 16040714415) (lf 92369580261406)))) (node (node (node (node (lf 1089541) (lf 14362001443) (lf 1089541) (lf 1089541)) (lf 1433773) (lf 1794243) (lf 679987)) (node (node (lf 112710479093893) (lf 125357748158536) (lf 112710479093893) (lf 112710479093893)) (lf 3959840787) (lf 1744981) (lf 3260675)) (node (lf 17044376608787) (lf 139101174472877) (lf 52232641437727) (lf 3547567)) (node (lf 123705863954577) (lf 117111478853765) (lf 128108608659625) (lf 3539321))) (node (node (node (lf 1105927) (lf 126455112319016) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 5436465223) (lf 16980549861)) (node (node (lf 82209907356971112272592904) (lf 14362173526) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 9002857884217955877012) (lf 1540282755446358086) (lf 3358995)) (node (lf 10478020867438799962124) (lf 1581247) (lf 123709555343520) (lf 3293515)) (node (lf 55528894308389) (lf 47833655336967) (lf 876643) (lf 105562780467216))) (node (node (node (lf 13356032135) (lf 12885450816) (lf 13356032135) (lf 13356032135)) (lf 11879702695) (lf 53331750395977) (lf 2056411)) (node (node (lf 14161240211) (lf 136354877866086) (lf 14161240211) (lf 14161240211)) (lf 8254890043) (lf 123709622493385) (lf 3162407)) (node (lf 52229017165847) (lf 11806208975238779502624) (lf 9003056068993060733092) (lf 3342685)) (node (lf 56628003282983) (lf 8486430125394151096454) (lf 15906480301) (lf 105563585773596))) (node (node (node (lf 110512261111943) (lf 14362001475) (lf 110512261111943) (lf 110512261111943)) (lf 97318524493969) (lf 123709085524113) (lf 2048238)) (node (lf 2080563207) (lf 35738221977629) (lf 137453652033690) (lf 3309875)) (node (lf 2214846481) (lf 1859779) (lf 1071984270166769830) (lf 3457383)) (node (lf 57727112224777) (lf 7969930299079227113608) (lf 16040960233) (lf 13087522846)))) (node (node (node (node (lf 4630618117) (lf 1925155) (lf 4630618117) (lf 4630618117)) (lf 128655344124076) (lf 7315529805) (lf 2007251)) (node (node (lf 918828892453732493) (lf 138551887888456) (lf 918828892453732493) (lf 918828892453732493)) (lf 12148170899) (lf 1531274456545771588) (lf 3416479)) (node (lf 87421711769747) (lf 139100905971869) (lf 53332690051105) (lf 3211591)) (node (lf 123708011454621) (lf 125907840311429) (lf 128108608430249) (lf 3391869))) (node (node (node (lf 4764852231) (lf 105565196386356) (lf 4764852231) (lf 4764852231)) (lf 12684992653) (lf 7449731143) (lf 16443547829)) (node (node (lf 6493974569610265067656) (lf 125359358771296) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819161239) (lf 119311441649815) (lf 3473689)) (node (lf 86322065875085) (lf 12819325087) (lf 15504023779) (lf 3375445)) (node (lf 88253503491431971867082756) (lf 98530627489893313900199942) (lf 1925347) (lf 117657408552976))) (node (node (node (lf 4899020807) (lf 117660629778496) (lf 4899020807) (lf 4899020807)) (lf 16040452263) (lf 123709085573321) (lf 8389615709)) (node (node (lf 117110136283283) (lf 16912449643) (lf 117110136283283) (lf 117110136283283)) (lf 16845873339) (lf 1008925627905638600) (lf 3408169)) (node (lf 52231030431767) (lf 12953559217) (lf 61029808365607) (lf 3408225)) (node (lf 10847144907794593103878) (lf 44535120453701) (lf 9298226494919463764140) (lf 117658213859356))) (node (node (node (lf 110512261177481) (lf 15301640259) (lf 110512261177481) (lf 110512261177481)) (lf 11879702673) (lf 5839167571) (lf 16779165886)) (node (lf 10671546515) (lf 68723570810925) (lf 53332555767885) (lf 3473717)) (node (lf 2214830097) (lf 55531042054213) (lf 57731273498697) (lf 3342701)) (node (lf 10920940892388331929608) (lf 8560262142083443753096) (lf 15906709713) (lf 123155906297886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12da327c5b90c9d 0x144425b48e3876a 0x11fc25c48e58776 0xcc419d821e91cf) (w 0x23a63d0876a8663 0x1aec353874b0979 0x144c476c11311d7 0x19d430d867291df)) (q (w 0x19d63d4874a8ce7 0x1e843cf48f18e46 0x19e412f82c08f3f 0xc3c190821f068e) (w 0x18742ad48f38ce6 0x98c05645558aaa 0x23d631585728ab7 0xe9a47bc6250ced))) (q (q (w 0x129425485cd0062 0x122c31c86530cda 0x23ee33a86ba91f3 0x129a47ec6170971) (w 0x19b2253c4af0c3e 0x23fe31c84af8ca2 0x522480c47f0935 0x131a0a4c11f01b6)) (q (w 0xe5c25549038786 0xbdc156490581ce 0x4ba484c617120f 0x2382485c2a30542) (w 0x2022486c6350c76 0x243e464886d0332 0xcbe1978339043d 0x211a488c53b0ac5)))) (q (q (q (w 0x244e429884509b6 0x21ac42d84db10b9 0x1b1e3d086c6922b 0x1cfa48bc6510ce1) (w 0x21aa3a5c74b0f52 0x246646388070332 0x4ec37e87910d91 0x11d429642a98552)) (q (w 0x247618989169237 0xc4c48fc63b122d 0x1a9c3c486189243 0x1a9e31786488c33) (w 0x19c23c4c6330c91 0x87a491c651063a 0x1e4437e49258696 0x249e19e867a8dfb))) (q (q (w 0xcdc494c5e50cf1 0x15ec2b2492b8ca2 0x24be3d08740925b 0x209c42d85a910c5) (w 0x24ce2e685509263 0x1b243a1c7910e85 0x127e09d849f126b 0x19ba49bc38f0949)) (q (w 0xf2c26349398ca2 0x24f62be88be9277 0xd5c38886fd0561 0x13c42768528927f) (w 0x13c6455833089db 0x129a4a0c5d311fd 0x11d429b4943871e 0x18d43178854928b))))) (q (q (q (q (w 0x25262e68672928f 0x22b2351c6a30d95 0x211a365c62f0c72 0x1cda4a5c63b0c72) (w 0x85420386ed0eba 0x16f42f6821e929b 0x18ec3178852929f 0x254e1e5801492a3)) (q (w 0x255631d83130ce1 0x1bbe10a869d0ddd 0x1e3a4abc61f0989 0x5aa4acc6fb0f42) (w 0x18542a7495b867a 0xc7c31d867092bb 0x257e32a821e863f 0x87a4b0c6390951))) (q (q (w 0x1e8437d49638462 0x222e445801492cb 0x1c024b3c5d30ce5 0xabc4b4c7470ec2) (w 0x1e1c3a2496b893a 0x25b62a7849d0eda 0x87a4b7c651063d 0x1d843a349718682)) (q (w 0x254e1b989528e8f 0x1e3a4b9c5c30ce5 0x1ea43b94975925e 0x13da4bcc76912ef) (w 0x185c24e497b8ca6 0x1bb6376821492fb 0x23cc4bfc6210cd9 0x124c09284f691e7)))) (q (q (q (w 0x1754141860c824b 0x256e0cc895a9303 0x4ea3fbc7f70029 0x1e8436f49838a0a) (w 0x1e4438849858df6 0xe542ab46e18dc2 0x262632d862c930f 0x1c9a4c5c6170559)) (q (w 0x194433b47278f22 0x26363c586928f23 0x87a4c7c0070dd6 0x1cca18ec30d063a) (w 0x26362038007131a 0x1c924c8c78b0e65 0x13da4c9c7410f42 0xc8410f49958246))) (q (q (w 0x6dc2a7430f861e 0x1a6e34e869a932f 0x1cba14fc29f01b1 0x1a7620386af0f32) (w 0x12644ccc6130a95 0x1a7e34f87410ed6 0x7ea3a0c2a10c59 0x194c31641fb836e)) (q (w 0x266e281849a8ed7 0x26760db858d0a9d 0x267e431837f10b5 0x10624d0c5cf0aa1) (w 0x182c30284450bae 0xae433e49a386e6 0x182c11b8602934b 0x26962b789a4934f)))))) (q (q (q (q (q (w 0x19224d4c61b0c91 0x177a4d5c633099e 0x87a4d6c603134e 0x111430549af8cb2) (w 0x23be07c88ee9363 0x1b0a395c7610e55 0x26ce08a86c38d4a 0x1e8a4dac37f0931)) (q (w 0x1a4c00347438e86 0x18c42a846938d2a 0x1e8e35e81148d2b 0xabc4dbc6170935) (w 0x96c12b83649373 0x26f609081689377 0x21324c4c48f1311 0x1b924dfc84506fe))) (q (q (w 0x78c10f46e58d4a 0x270e090814e9383 0x852352c6a50e05 0x1bac10a4703931e) (w 0x263e03783e88dd7 0x87a399c733080d 0xc2c10f4305860a 0x21a43eb830b8636)) (q (w 0x1a8435f8114938b 0x195c4ca46a18e52 0x272602c8114938f 0x154a4e5c6570ced) (w 0x1e8435e49cd8b9a 0x8e40e746fb8df6 0x273e47487248f43 0x1afc394c7870e51)))) (q (q (q (w 0x274e4c9849c93a3 0x2756037806b0f65 0x1f5a4ebc5db0aa5 0x1af24ecc18b0306) (w 0x1a3400349db925e 0xb2c436468d8d1e 0x1b8e3c386e28d1f 0x23ec25d49dd8d7e)) (q (w 0x278619b867893bf 0x26ba4f1c6a5055d 0x276c08749af8b82 0xaba4f3c49b13cb) (w 0x23ba4f4c1a70356 0x194433c48ef82f6 0x27b6165885e93d7 0x27be08a86fb055d))) (q (q (w 0xf9a4f8c0670229 0xe842ab43e786f2 0x27d6037811293e7 0x27de0db858d03f9) (w 0x44a4fcc0910185 0x3e43fc49d193a2 0x27f614480c293f7 0x27da4ffc3a1094d)) (q (w 0x47c06c4a0180de 0xd0c33f4a0381ba 0x281e0f28826940b 0x130a504c7a90db9) (w 0xb943164a0b8912 0xb741924a0d85ce 0x283e32c8a04864b 0xc12508c25d0159))))) (q (q (q (q (w 0x86419443058622 0x12242554311864e 0xabc30a854c864f 0x182c21586048653) (w 0x285603781fe9427 0x12ec50bc6130ac5 0x286e28589009433 0x126a50ec0a50189)) (q (w 0x2440a94a1f8a16 0x288e2f9821e9443 0x13024c9c99307d9 0x12442624a25891e) (w 0x4044454a278202 0x28ae19b867a9453 0x28b603780690f75 0x87a517c0f90ff5))) (q (q (w 0x1272183c307062a 0x23c41f44a31933e 0x28ce29f857291e3 0x12ea51ac1d50ac9) (w 0x11fc1da89010e96 0x28de23485368e97 0x1dba3a1c7430cd5 0x1e1c3bb476f8ec2)) (q (w 0x28e623185348eef 0x22423b9ca090ee5 0x1e1c3b64a098b56 0x28ee05282648edb) (w 0x282a51ec12105d1 0x161444c4a3f8996 0x17343374a418b1e 0x258e12c89629487)))) (q (q (q (w 0x15e4522c6230cf1 0x29262f28676948f 0x292e2d184750c15 0xfb234dc69b000d) (w 0x186c4f04a4d80da 0x293e052816a93c3 0x25c2528c0a10189 0x14ec2b24971868e)) (q (w 0x295616f862c94a7 0x159a38ac7170e29 0x29661da8a578a76 0x1b0252dc9af0cf1) (w 0xe442a8476f8ede 0xc2410f4a5d8b9e 0x14fc2b84309862e 0x298613e830894bf))) (q (q (w 0x19f433d85ed135d 0x101c4c8871a94c7 0x2494531471b8716 0x1562492c5e5141e) (w 0x299633689918c46 0x26bc10f83430cf5 0x227c1bf88d294cf 0x156e227855a94d3)) (q (w 0xf6a508c04f1421 0xdcc1eb43db86e6 0x15061bb854087af 0xe8a1eac37307a9) (w 0xdd424a43a386e2 0xeae1b883aa892b 0xe9a1d2c3710749 0xdc41d443a786e2))))))) (q (q (q (q (q (q (w 0x240e26889028753 0x177a1ecc37307b1 0x16cc2e545bb8b76 0x17262d985c88b97) (w 0x76a0eec1a903b9 0x6a40ef41db8352 0xa660d5829883bf 0xe2a1c6c3690719)) (q (w 0xdac1df438b86d2 0xf061b583c0877f 0x178a0dfc1a7037d 0xda41c445df8b6a) (w 0x14f62db853c8713 0x248a0e0c1a70381 0x134449d45e38c76 0x24ee31e89869247))) (q (q (w 0x27ca4c3c63713ad 0x15fc52c49d78c7a 0x296631b8a6493e7 0x23e210dc21b1345) (w 0x194447948f9882e 0x1a6634c800691e7 0x1a348c691000d 0x1adc06540078d2e)) (q (w 0x1a5e37382148197 0x95210ac6e90429 0x1bd414c42558de2 0xa6637b82988d6f) (w 0x101a373c72f080d 0x1cd420346e98e62 0x1bd639b84068de3 0x14f2203c739080d)))) (q (q (q (w 0x1d9429e46f78ece 0x193e3ce864e8a7b 0x1aca065c7a90195 0x1d8436046b38f0e) (w 0x1b3638b86cc8d83 0x95235ac7170d69 0x1e6436b42558e2e 0x1c5e3cc87588daf)) (q (w 0x1b9a34bc7990d2d 0x1e6c34846e78f32 0x8563cd82148d23 0x1ab2374c79b0dd1) (w 0x1e0c00346ad8f16 0x1bc63c186f0800f 0x1d52397c75d0e79 0x1d7434c47318eba))) (q (q (w 0x1bd63ae86f48d33 0x1b42384c70b0e11 0x104400a46d18e16 0xdd61ba80148823) (w 0x521b8c3710029 0x221c00a470b9022 0xd9e1b380148e6b 0x521b9c3730029)) (q (w 0x102c00a437786ee 0x105e20b80148817 0x5239bc82b0029 0x21c400a47399102) (w 0x1d5643a80148e7b 0x523acc8590029 0x21e400a475d911e 0x1d9644180148ec3))))) (q (q (q (q (w 0x523b3c87d0029 0x1ee400a47839086 0x563ec80148f0f 0x1062009c0130831) (w 0x4420c400d801a 0x10660d686f68023 0x23e229ec1ad0a79 0x185415746f7881a)) (q (w 0xca60db83288f17 0x1e662c7858b112d 0x1e6e14a82930e05 0x1e7615882ad036a) (w 0x3400880131115 0x7942ba47a991ba 0x173c23786028f73 0x204612086708fb3))) (q (q (w 0x2532415c9590559 0x153c2d982250846 0xed442748438a9a 0x17943024859908a) (w 0xedc34948718b3a 0x12e625c84bd090e 0x21d645285891121 0x227a43cc4630a59)) (q (w 0x32a43ec8d30b12 0x15ca065c295022e 0x14fc08bc5e503ca 0x12044c648818b4a) (w 0x1a841f648838906 0x221e4ed84a08d43 0x23e6281888f822a 0x2594497897d0559)))) (q (q (q (w 0x19c411b895e92b3 0x76438142378ce6 0x194433d470383ae 0xa1413d821e92bf) (w 0x268e31284c4850b 0x19da14ec29d1479 0x123c4ca49db8bc2 0x1ae2532c653147b)) (q (w 0x43a07ec0fd000e 0x195433846b981e6 0x1edc0c787d694d7 0x29be1e184c094db) (w 0x3400880130eb1 0x1bc1bf83ec94e3 0x23c03d80c694e7 0x294603a8a5094eb))) (q (q (w 0x44a53bc33d06c9 0xd253cc05d01ee 0x29444454a7b838e 0x19044824a5194ea) (w 0x28a60848a28920b 0x29da53ec34912bd 0x1dec2e54a778322 0x29fe11285b30dce)) (q (w 0x9d613a86970de5 0x130a379c2250b95 0x28ea540c489099a 0x17943c84a3b868a) (w 0x2a1603281149507 0x1d72543c5b70a99 0x7f2544c1090202 0x1a7a545c1a9034e)))))) (q (q (q (q (q (w 0x159a34fc5c5070a 0x29f43f94a8d8086 0x92c1248a52951f 0x15343b687929523) (w 0x215a549c53b0c8a 0x11042b14a958586 0x1060208a8c952f 0x2a3632289b30f2d)) (q (w 0x1e3c3224a9980d2 0x1b043ca86449537 0x44c3618796953b 0x17943054a9f8c8a) (w 0x2a8e29d854a9543 0x27aa552c0690229 0x203a553c5ed068e 0x189c3384aa98586))) (q (q (w 0x1bcc377877e9557 0x109c2a546ef8b66 0x2ab62f2867c884f 0x43a557c641115d) (w 0xf242b84a9d953a 0x102558c5e50b36 0xd244044ab38a76 0x2ade24484ac956b)) (q (w 0x2a1a55cc06f07d5 0x114c1f54a878b66 0x2af601983709577 0xb0255fc06f0229) (w 0x32424d4ac183ce 0x4c00887388193 0x1941004ac3801a 0x166c1fc4ac58372)))) (q (q (q (w 0x2abe31d8aae958f 0x802564c6c1021d 0x2b3608a8acb93ba 0x87a567c5e50aed) (w 0x15c2644ad184fa 0x245c4364ad38582 0x21a45384ad58d02 0x2b5e553831c94e3)) (q (w 0x21a456a868110da 0x1bc54648698d0e 0x1a1c340886c95ab 0x21a6434863b15b3) (w 0x21a2493c9271011 0xdfc44748698586 0x2b762f5879095b7 0x1dde32287770f25))) (q (q (w 0x1e4e07881d50581 0xd9256fc01306e5 0xcf40c88a63050e 0x1bd43be85c895c3) (w 0x2b962f6831c95c7 0x1bb256bcad7123d 0x15ca573c26904de 0x1d82574c5e903ce)) (q (w 0x22e4009800d0022 0x1e4e3c981fc9173 0x21aa528c18f14a1 0x130a575c8690d0a) (w 0x4242624aed9452 0xe3c1fb44c58796 0x2bbe24484c0871f 0x12242644af18796))))) (q (q (q (q (w 0x2bd60ec856695e7 0x25c44f58ae5122d 0x243447088dd0bc6 0x298a434c86915d6) (w 0xb0c43448dd8662 0x9f41988a5a90d3 0xe0c1f4490d850e 0x2bae55f889c95cb)) (q (w 0xd9257bc5d50ce5 0x284a57cc28f032a 0x1794486859b0bca 0x118423587a895f7) (w 0x2bfe32a866e95fb 0x22ba580c685113d 0x1dbc08a4b038d0a 0x21a616388688edf))) (q (q (w 0x29e435c8a850d25 0x2af60088abc94f3 0x19dc582c6230ae5 0x15c2583c5990bca) (w 0x2694584c6770c46 0x2c1e2cc8b070bca 0x1272585c34b14c5 0x1b841ab4b0d925e)) (q (w 0x122426784a88dc3 0x27764ee8112961f 0xa1c5684b1183fe 0x16f42e0867695a3) (w 0x2c4e2f9867c8b83 0x2c5607883ad0991 0x2b7e1e183cb15bd 0x1ec236839307fd)))) (q (q (q (w 0x15062df8540962f 0xff61fe802707e9 0x12aa2dfc3ab07e9 0x16ac3244b1981be) (w 0xf2c08484c69637 0x26bc502821e8797 0x26b2502c28904fe 0x17b433c49ad8bd6)) (q (w 0x9fc05280c2963b 0x17b41a58678963f 0x2816502860a9643 0xdf61be85c50a95) (w 0x158a591c42d074d 0x177a21dc43b086e 0x179430347818f02 0xf240f28ace8c0f))) (q (q (w 0x8ac0df4b258b5e 0x45e2ce8116837f 0x8ae2b889a50ae5 0x15b44d2c44b07ad) (w 0x2c9e06981308adb 0x19b2594c45f0a69 0x2cb631b8b2b8b9a 0x2432307c60f0cd5)) (q (w 0x173c306490d8bca 0x2cc60068736965f 0x15bc0f64b338026 0x22a2b7c05704be) (w 0x160c41b469d8d3a 0x1c641c54b35905a 0x7242a9438b8d1a 0x14fc2a94b378ba2)))))))) (q (q (q (q (q (q (q (w 0x164c29f86949673 0x36e06d87369677 0x8aa59ec37f0941 0x1a6a59fc5930a7e) (w 0x101c25c80f501f6 0x25dc50c44b98e66 0x11d43064a198cea 0x2d0e4cc849c9683)) (q (w 0x14b206dc0e101b5 0x13444a24b4588be 0x13a4277849a928b 0x18c429f862c968f) (w 0x2b2656487009693 0xc42544b4b855a 0x2d3e3198b4d894a 0x23e25a8c5a70c91))) (q (q (w 0x16ac2b648f98306 0x2d56228853296a7 0x12725abc4dd1235 0xab25acc36906da) (w 0x17b433e496992d2 0x19125aec33b16b7 0x14b25afc6750f1a 0x129a5b0c47509a2)) (q (w 0x14ca5b1c0e3072e 0x73415b4b6588f6 0x17c41e2857096cf 0x2da62f5867c878b) (w 0x2dae29a844902d5 0x2a6a521c6371485 0x8f40e74b6d91d2 0x2dc618c867296df)))) (q (q (q (w 0x19c25b9c5f10af1 0xb8433d4b758632 0x174c1fe85be96ef 0x16fe5a0847509a2) (w 0x19b24b0c4cb12c1 0x18bc48b4b798ba6 0x2df63288b2096f7 0xabc5bfc6a50ee1)) (q (w 0x2e0e47d810e9703 0x12ea5c2c4cf0985 0x1be41564b839706 0xb9c5bb4b878c32) (w 0x2dde2bd864885cf 0x19225c4c5e10ac5 0x67c2994b8b8b32 0x2c3e3198b0e971b))) (q (q (w 0x19225c0c1b71701 0x65c29a4b8f8b42 0x130402a84c29723 0x2e5624484cf1727) (w 0x19225cbc5e50ae1 0x64c2984b9989a6 0x2e762f2822a9737 0x8aa59fc5e5167d)) (q (w 0x19b2115c6790c46 0x174c1d34b9f885a 0x16ac3534ba18b9a 0x133431c89369747) (w 0xc041564ba58912 0x2ea623083fe974f 0x2e4a5d5c58f0c89 0x6642984bad8c4a))))) (q (q (q (q (w 0x2ec60cf8530975f 0x2caa5d9c4750a65 0x162c3224b2b8ca2 0x2ede24684a8976b) (w 0x19125dcc5cd15fd 0x195c27b497592ea 0x2ef6237852c9777 0x2e4a5dfcb9306e5)) (q (w 0x24c0634bc1891e 0x2f16230860a9787 0x13025e3c1ef0b61 0x123c2614bc987ae) (w 0x155c5b785509797 0x12ea5e6c61f0c52 0x2f3e1b6836b16be 0x24ca5e8c5d10aa9))) (q (q (w 0x18dc5954bd38c6e 0x2f5612885de9657 0x73a5ebc6390949 0x17442a94bd98476) (w 0x2f761a482c097b7 0xfd41fe842d0755 0x102423189ac8757 0x290c5308604935b)) (q (w 0x4c3aa4a618b9a 0x22ae4558011001a 0xc2c14ec3430539 0xa2413f821f135e) (w 0xa0c4b88a5a8687 0x2f86049814a97bf 0xffc225804b07b5 0x7cc1f44be387ea)))) (q (q (q (w 0x1e225f2c9f3076a 0xcc0e7478989b2 0x154c34a823917cf 0x17344a4866d0c46) (w 0x159c12881da97d3 0x14fc3dc4beb8ac6 0x25ee247897a97db 0x2fbe22f84690021)) (q (w 0x87a5f8c97113d5 0x19c4336824105b6 0x2fd60b8810e97e7 0x2fb23cdc79b0559) (w 0x1a1440c45978b2e 0x1bc1da88ee97db 0x2fe62d5881297ef 0x20625fdc683101d))) (q (q (w 0xdfc2a74bfd8d02 0x20825ffc1ad034e 0x2fec4114c018d06 0x300e23c83fe97f7) (w 0x2a72519c1e71465 0x17b45f84c0581e2 0x85c40f86831046 0xb1c41082c3101e)) (q (w 0x24342f28a4a980f 0x14fc5584a4b9032 0xc1418e8bfa9813 0x301c1638821103e) (w 0x25d64ba849a860b 0x2084341891f1045 0xc165548305058e 0x1c2a554c32b12bd)))))) (q (q (q (q (q (w 0x1c2e00680110026 0x2fe25fdc47b0a6d 0x17944f54bf980de 0x302e21683a4980f) (w 0x2a2e2bd8bf91515 0x206a480c5011201 0x5fc08a4a4b9496 0x30362c2864497f3)) (q (w 0x303e31e83950959 0x6ac18282af1019 0x304e4b28c11834e 0x11d426b819f0a6d) (w 0x2f162f58bc4982b 0x1a044098a4b1039 0x19142c785850b16 0xb24165880b1042))) (q (q (w 0x136c58d4a4b903e 0x20645458788982f 0x2084166880b0d0a 0x2054525880f0d06) (w 0x292e609878f0dbe 0x20744f9897917fd 0x16842cc88131036 0x2a2e2bd81a90b56)) (q (w 0x126a609c4dd0c91 0x1c0430c87470cbe 0x292c23f89e90df2 0xc1440681ad0356) (w 0x1a1c495880e8cbf 0xd1c5ef860a9257 0x292e40f8c070bca 0x192c4118b2d1035)))) (q (q (q (w 0x11d42bd8a4a97bf 0x15f440e892b1032 0x1624409865f1046 0x27a44b2878f0c8a) (w 0x202a495c305101a 0x19145ef892b0b16 0x197c4f489650f1e 0x20340d681ab0c32)) (q (w 0x25ca495c47f060a 0x24ac4104a4b85d6 0x24ac37c89e89257 0x206a495c305101a) (w 0xc3a5efc81317fe 0x1f443f6867116fa 0x1944087899b01f2 0x27a438086c10e8e))) (q (q (w 0x207c165880f0316 0x18bc182880d08fe 0x1fb6495865f1046 0x1bc08a835503f1) (w 0x2a2c32484dd1026 0x1b8c36082cb101e 0x20644f486ff0e02 0x18bc166880b0fda)) (q (w 0x20340d381a91256 0x7e632f8823060a 0xc223f6c9651535 0x2984521892b8bda) (w 0x257a530c81f0ca2 0x245c47f824112e2 0x5aa545c639103e 0x135c29b4b7d868a))))) (q (q (q (q (w 0x2a2c40a4c1988ea 0x7e632f882303f2 0x197e30e86471739 0x19ea545c5991739) (w 0x306e2618b9d8576 0x186c0fc881709a6 0x18bc4118bed0c3e 0x204c0c58abe97db)) (q (w 0x205c26984d51032 0x16ac5ef4abf83f2 0x2afc324857b0b42 0x1bfc380876d0d82) (w 0x27a4166880b17da 0x159a55fc305101a 0x1db40fe854f07c2 0x1be437f89770dc6))) (q (q (w 0xabc0d681a70352 0x166440d8813103a 0x26ac2bd85a10b56 0xc1440681a70356) (w 0x7e440b8abf102a 0x202c2d689aa97bf 0x205c55f881517be 0xb2c4074abf83f2)) (q (w 0x207c3854abf957e 0x20842c48bfe8e17 0x19144104bdf957e 0xcc1d24bed957e) (w 0x204c592880a97ff 0x7e440b85890b16 0x2bda592cabf1042 0x257c1a38971061e)))) (q (q (q (w 0x11bc3064c1d903e 0xf8c4094c1f8ba6 0x20745a0856b0aca 0x24fc13385e50baa) (w 0x203c17b8181022a 0xcac2f08a2b12e2 0x207c0d4895f0cee 0x1b0437c8977035a)) (q (w 0x30743e882af0e02 0x69c182880d0356 0x173443843e38ca2 0x160c2c4881d1036) (w 0xa343228abf1042 0x1ac03787b11016 0x60c08a89650f1e 0x6ac15787010d82))) (q (q (w 0x203460e87d1034e 0x20841f18819060a 0x2c9440d456b957e 0x204c0fc88171812) (w 0x25943c78bed0ad6 0xc1440681ab055e 0x2984407456b834e 0x20742be881b0d0e)) (q (w 0x25943c78bed0ad6 0xc1440681ab055e 0x20841f18819034e 0x12244b043e3957e) (w 0x20843f68c108ad7 0x208c1f1857b157e 0xf8c55f8c0087c7 0x19dc2f283d68f63))))))) (q (q (q (q (q (q (w 0x1c2c32b8a251782 0x251429a8a3908de 0x20723f6c1f9102e 0x17842f28553125a) (w 0x6a41b2867d0472 0x23742e88287035a 0xcdc3d8880f103e 0x206c515861b0c46)) (q (w 0x1bfc4bb876d17be 0x132c40a89e90df2 0x205c4a288130fda 0x20343d8880f03f2) (w 0x20841f18bfd060a 0x25dc49641f9957e 0x11bc2eb86f90c1a 0xc0440e870b0556))) (q (q (w 0x1f442f085e50bd6 0x6a40cf88dd0cfa 0x20340d681a70356 0x19645688657060a) (w 0xf8c0fc83370cf6 0x2ff43d8880f103e 0x69e1f18abf1042 0x10620d4c36f0a79)) (q (w 0x18bc49c41ab86de 0x7e62448b84835b 0x2aca182c57d14ad 0x18dc5dc43e38afa) (w 0x14f60ce8be08833 0x2d12385c57d1525 0x10544d647b189a2 0x1f462c68a72882b)))) (q (q (q (w 0x2fa23f6c4cd15e1 0x24042480b8c62 0x2c07740838106 0x103c57d408581d6) (w 0x3be283869e81d7 0x232a207c5a11015 0x1eca34fc5850b16 0x222a405c0db00ea)) (q (w 0x101a406c83b00ee 0x265a407c4f909fe 0x4c55e48138a76 0x205e5208b34902b) (w 0x20662be8b6d1025 0x206e32289590f1d 0xaba40ec82b0c89 0x1740fe481f837a))) (q (q (w 0x69c1c5482183b2 0xc7e329831e8717 0x153a397c72f0ef9 0x25dc394876d17ca) (w 0x11fc4da873f0e8a 0x10b4339477d8a76 0x20ae22883ea9047 0x21c624380f50975)) (q (w 0x2dfc2a7492d876a 0x11d42714939855e 0x239a49fc5310a66 0x265e087896191f6) (w 0x26b629d83b50ac5 0x18b24f4c8cf1585 0x2fcc5314a398ca2 0x19b43c885ed0482))))) (q (q (q (q (w 0x233e32888cf122e 0x295e23a84d70a59 0x26320edc03b03b5 0x239c25b80f50776) (w 0x1d6c28c498d834e 0xed425d475b8dd2 0x29ce24784c894c3 0x1f3a549cb5f11cd)) (q (w 0x1eb20c2c7af030a 0x5d60c2817502fa 0x5f62bc85bd1445 0x4400680130f0d) (w 0x11bc29941858f92 0x1f262658bd68b7b 0xca2511c45f0a65 0x1e3c3528ab391d2))) (q (q (w 0x2afe3228abd8f2e 0xab2561c7210781 0x18a42564af18526 0x5e40894afb8c3a) (w 0x69c3ce4b2581f2 0x1c0e0d387028f3b 0x1a32421c1a71085 0x69c003468d834e)) (q (w 0x1a460d38690800f 0x1a6a441c1a71105 0x69c349469b834e 0x1a660d386988d27) (w 0x1baa376c1a70dd9 0x69c34b46eb834e 0x8560d382148d2f 0x253207ec1a701f9)))) (q (q (q (w 0x69c573494d834e 0x9d60d3827495cf 0x1bba53cc1a714f1 0x69c25c46ef834e) (w 0x69e0d3879a8973 0x20c23cdc6990dd9 0x54259ac8b3036e 0x2c017802b0262)) (q (w 0x1c434686a896bf 0x3400887668d53 0x101a462c8c50026 0x66c1b24b6d8d36) (w 0x2e1630a856496ff 0x2ee624881010985 0xaba5efc5cd0c19 0x24ac4f54be1836e))) (q (q (w 0x25fe313897e9257 0x5e45f2c0f9132d 0x85c10e832297d3 0x14442878732843b) (w 0x2ff64b8867e97db 0xfda600c37b16d9 0xe5e1cb84a70046 0x26e2604c47f12e9)) (q (w 0x1e5c3c786a5125e 0x304634088c49373 0x80260ec5910ae5 0x5dc0894c21836e) (w 0xd6e1ad867c9847 0x5aa612c1a10a6d 0x1a6c5614c278332 0x154c5f385509587)))))) (q (q (q (q (q (w 0x30a61bf849c97cf 0x12243e44c2b88fe 0x18e42448b4c8f93 0x89c116854c985b) (w 0x53c014814c844f 0xa4c14a8702985f 0x2f265c98bc89863 0x19ea619c37f1025)) (q (w 0x1bc1004c358692 0x30e602b83d6986f 0x294a3bec5870ef9 0x29820fdc1fb0ee6) (w 0x1a6436d4c3b8cea 0xac261fcbeb187b 0x273c1f24c41835e 0x6dc15549cf8a96))) (q (q (w 0x311602883d69887 0x73a623c2eb1039 0x6fc2a54c49805e 0xa4c15541bf8a9e) (w 0x312e38e838c8557 0x3f2626c37f12b1 0x1c0c2b340fd852a 0x6cc1378200989f)) (q (w 0xf8c25a8bea8367 0x3fc5014c518a76 0x442501c48d0546 0xe1c2a74c5381ea) (w 0xef41824c558372 0x1bc1f64c5783b2 0x316e47e82ae98b3 0x317607a80fb0d35)))) (q (q (q (w 0x14cc298847709c5 0x27fe07189fe98bf 0x1592630c61f0985 0x1282126c24d04a6) (w 0x9244a642538702 0x241c30b899a98c7 0x17407d811098cb 0xf402281fe98cf)) (q (w 0xcfc17440458782 0x87c009811f0cb6 0x29405387370616 0x31a62e0829b0142) (w 0x31ae0bc80f91539 0x317434d83bd0975 0x13c12e81ec98db 0x64c5ee834902d6))) (q (q (w 0xe14213849898df 0x12665ee87ce884f 0x1862638cad71191 0x84e2dc82130d6e) (w 0x294c182843f0bbd 0x1e14379870b03e2 0x7c66368a910efe 0x7545d98bdd0ffd)) (q (w 0xd5c2ef816f14a6 0xa6416c82d5041e 0x100c27586190522 0x1a643ab87850a1a) (w 0xa9c4bb867518da 0x1c5c3a8420f8a76 0x2d1c21e850d0a32 0x83c07a88e70976))))) (q (q (q (q (w 0x1e3433a87970e2a 0x126c210836918d6 0x24bc23f849d070e 0x25dc62b86450f1e) (w 0x2a5a107c6450f1a 0x101c16ac98d0776 0x3d462e80070426 0x83c0c084fd153a)) (q (w 0x19d429d8c570d06 0xda4153878d12ee 0x12741c3849b0842 0x19143c7892f08fe) (w 0xb660c9893e841f 0x2d9235bc4970c86 0x1a43e28a53832e 0x1adc3f28181022a))) (q (q (w 0x1b0c10788c11006 0x83e3228c6b0f2e 0xa6c6358c6f0fdd 0x1a4436c8c508d6f) (w 0x2a741f180f5131a 0x1adc3e9818109fa 0x83c41c8833106e 0xda43c689770cea)) (q (w 0x12741c3849b0842 0x19143c7892f08fe 0x10f453f870a841f 0x239c25d81f5168e) (w 0x1b0c0f880f518a6 0x1e344bb86750f2e 0xe1c24d842106d2 0x1e3c497847f093a)))) (q (q (q (w 0xb5439941f18c8a 0x11fc00386930426 0x186216ac9770cea 0x1c2c4218661052e) (w 0x239c25d81f5087a 0x13ec16a80f518a6 0x1b0c29d8c5703e2 0x25dc33a88e90f2e)) (q (w 0x126c21083690f1a 0x24bc23f849d070e 0x7c613486450f1e 0x7d637887530a19) (w 0x24fa107c4b1041d 0x1f144608803032e 0x190c107827303e2 0x31ac15384b1092e))) (q (q (w 0x2d1c3ab850c83e3 0x19d425d84b718ba 0x127421083690f1a 0x1e3c497847f0936) (w 0xfe423a84e0841f 0x2a0c3e6426987f6 0x65c54188088d6f 0x1ade321893f0d6e)) (q (w 0x1f02378c4b1092e 0x1a437884e11806 0xeb41078181022a 0x12c424b864304d2) (w 0xde463587970d86 0x1e3c497847f093a 0x1432378c59b0c8a 0x83c02287538806))))))))) (q (q (q (q (q (q (q (q (w 0x31740c087210eae 0x1bc402c8111022a 0xda43cb86e50d86 0x11fc24d849d0842) (w 0x1574322878f125e 0x12741c3837f0d06 0x19143c7892f08fe 0x12c435b8c70808b)) (q (w 0x9cc63584970b82 0x1160f880450d06 0x4540c0896f0fb5 0x7c632287970d86) (w 0x7c4516847b1721 0x138c2a1868314d2 0x1fe424b86430962 0x12741bf889518d6))) (q (q (w 0x19143c7892f08fe 0x1c5c28c4045808a 0x1a0c28641f1887a 0x108463581f10ea2) (w 0x1a1c23f849d0936 0x19143c7892f168e 0x239c25d8a9d0302 0x19d4343804501e2)) (q (w 0x116322847f0f1a 0x1a0c2e08ad71079 0xd2433e4045808a 0x301a28cc5e503e3) (w 0x16dc10946b78692 0x166c2f28a048427 0x21b2378c5c108ea 0xb0c3eb47178586)))) (q (q (q (w 0x13f427d871712de 0x1e3c49780450936 0x109c16a847f0c8a 0xa9c23f853b18aa) (w 0x1e3c474892f0f1a 0x2a4c07d80f50c8a 0x18ec48e8a8e8e43 0x210e54980f9008a)) (q (w 0x7ac0f386f10159 0x64c1a48bdd02d6 0x219414d850110c2 0x267c3eb87f310da) (w 0x2fbc2ad46f18a86 0x14cc33e812308ee 0x17040cc895b02d2 0x286c16186f0923b))) (q (q (w 0x2b0c21a88430e2e 0x126c24e837f070e 0x12dc3c7892f008a 0x19143c6867508fe) (w 0x3e407d80f501e2 0x77a378c7211526 0x77e0fe82010492 0x218438bc4770a65)) (q (w 0x5bc23f8a310f6e 0x2a74034851f0586 0x2d1c16a80f518a6 0x1142a182a70936) (w 0x315c37887970d86 0x109c62a878d12ee 0x1e3c49788e90a76 0x80216ac47f0c8a))))) (q (q (q (q (w 0x10f4373442780d2 0x2d1c286820f0ea2 0x11fc24d849d0842 0x203a107c78f125e) (w 0x147c2888a9d18ba 0x1e3c497847f0936 0x17408845118c8a 0x2a3a390cc5d0d36)) (q (w 0x141e0480f8a2e 0x3174390871f0976 0x203c002c4070dd2 0x19d43cb86c310ce) (w 0x12742108b470f1a 0x1e3c497847f0936 0xe1c1bf82c30c8a 0x1e3c497847f093a))) (q (q (w 0x1ec53d43c18c8a 0x1d6410f808f01c2 0x974508811f0242 0x5ac0b482c1009e) (w 0x1fcc07883490326 0x10f428b87d70976 0xa6c50d8861086a 0x28c44368511000a)) (q (w 0x19d43cb86c310ce 0x10841bc8b470f1a 0x24bc23f849b093a 0xb0c2e086450f1e) (w 0x12741bf83870782 0x1e3c497854308fe 0x11437882d50c8a 0x209a002c045152a)))) (q (q (q (w 0x1402282d58586 0x7041068298800b 0x1b5427581df0c32 0x1bc1d784b90db2) (w 0xe2c34886990356 0xdac07d80f518ba 0x1162108675096e 0x7f42ca81d50ae9)) (q (w 0xe0400e802110b6 0xeb4432853f008a 0x218c33a847f096e 0x168c5ef41ab90ce) (w 0x7f40ea8bdc8383 0xed41c5801d0042 0xa9c3f9829b0356 0x3d407887970dca))) (q (q (w 0xdac54980f901f6 0x10843c68675096e 0x24bc23f849b093a 0x8020d5c6450f1e) (w 0x740108a8506aa 0xdac1da838b041b 0x1c10980448783 0x12dc1b580fb01ea)) (q (w 0xa6c5ee40458cea 0xf0621083c08dab 0x6ac1e0820d0089 0x1b0c153849b093a) (w 0x1e3c49787970dca 0x1e3433a847f096e 0x2a4c07d80f50c8a 0xed41c541ab800a)))))) (q (q (q (q (q (w 0xdac07d80f5008a 0x1162108675096e 0x101a0d5c2c30355 0xe2c1098ab90872) (w 0x3d41b48c5d000e 0x1b543f94007896a 0x2a1407c80f106aa 0x8410081fd03aa)) (q (w 0x1084003801d0dca 0x1e5c3618c670936 0x1e5439581ab168e 0x127415380050f1a) (w 0x19143c7892f08fe 0x168c1fc420d8586 0x226c46187c708ee 0x1a428f871b119a))) (q (q (w 0x10f402c806f00ca 0x12ec0888a9d075a 0xde41b48421041a 0x11fc24d849d168e) (w 0x24bc3cb86c3000a 0x19143c686750f1e 0x67c3ff41ab8356 0x170456b420d8322)) (q (w 0xf0629788c28427 0x2840b3813f0181 0x4fe3d980db1016 0x24c10f8c6916f9) (w 0x5340a981c90242 0x2d9c39b4167856e 0x79c08f80db0616 0x2f74637816903d6)))) (q (q (q (w 0x18fc3e981930692 0x31ac3f78005106a 0x20cc549829b01e2 0xe2a06dc5c10356) (w 0x36a297c01d07c2 0x14bc08a818b0302 0x2a4c25b80f501f6 0x1e5c3618829000a)) (q (w 0x1274210878d0cea 0x1e3c497847f0936 0x2cc206dc1ab0c8a 0x7ac2388123023e) (w 0x2f7463787b302d2 0xfac29a806b0692 0xf7421a843909c6 0x190c62e838b080e))) (q (q (w 0x20a400284b1092e 0x10843ca872b1072 0x2d1c23f849b093a 0x64c322878f125e) (w 0x3d40788c6b0fde 0xa6c06d84b501f6 0x59a21ac5c10356 0x59e2e0829b0c7e)) (q (w 0x59c1858345149d 0x61c3d98477027e 0xe0400e882d022a 0x20d40788435002e) (w 0x12743cb86c3000a 0x19143c7892f08fe 0x6ac63587ef0326 0xf8438d40178b82))))) (q (q (q (q (w 0x12ec088843d003a 0x147c00e8114827f 0x126c3cb86c30a22 0x1e3c497847f093a) (w 0x29f441e41678c8a 0x20cc00b87d3143e 0x36c5a3813f02ce 0x20a40028c6b0fde)) (q (w 0x19d43cb86c31072 0x126c24e84210f1a 0x19143c7892f08fe 0x2d1c09f40058356) (w 0x126c24e842111ce 0x1416a401788fe 0x19a415840058356 0x6ae55f81b701b7))) (q (q (w 0xb563f88a7d10a9 0x10d60db82f70561 0xac2288c1350561 0x14168451f8cce) (w 0xb4c56846d58c86 0xd9429d86190532 0x100c27583191586 0x1a6423f850d0faa)) (q (w 0x21540cc833506d6 0x1ed214cc5c11096 0x100e0bf82d38e2e 0x2b1a378c199022a) (w 0x16403487b508ee 0x13f44c6884f0de2 0x1fc442589bf0532 0x3e43cb86c310a2)))) (q (q (q (w 0x3ec62e8757075a 0x12dc1b58a9301ea 0x10841bc878d0cea 0x12741bf85430936) (w 0x19143c7892f08fe 0xac411685ca8533 0x1a9414c8abf036e 0xdac62e877f0f2e)) (q (w 0x2a4c3c68675096e 0x11fc24d849d0842 0x8b6322878f125e 0x9ac0ff824f0171) (w 0x13ac30c82930dda 0x1434046818d080a 0x201453e88de849f 0x93c27e84b90533))) (q (q (w 0xebc0d481df0362 0xe2c08a83b507be 0x1b0c11680450a5e 0x3e43cb86b50dca) (w 0x31743ab8699069a 0x1abc34886d90d9e 0x12dc1b580f50d1a 0x2a4c07d878d0cea)) (q (w 0x11fc24d849d0842 0x116322878f125e 0x1f540d4c3351239 0x1fc442589bf045b) (w 0x230a127c5430356 0x12e40b784e30a62 0xe2c08a83dd075e 0x286c27d824f0a5e))))))) (q (q (q (q (q (q (w 0x126c24e8421008a 0x1b0c25884970c86 0x1e3c49787970d4a 0x3e407d80f501e2) (w 0x11fc25b836b1526 0x116322878d0cea 0xd9418c84030fa9 0x212c4228855066a)) (q (w 0x1432127c16f0fe2 0x1c1c34b8731080a 0x4d411183030e0a 0x93c15782b10526) (w 0x211209ac267069a 0x3c43f8884b045a 0x4d450d851f1526 0x840fe82010492))) (q (q (w 0x126c24e84210702 0x1b540228065150a 0x1b0c23f8a9301f2 0x24bc3cb86a50dca) (w 0x11600286450f1e 0x19d44288007027d 0x1862003c36918ce 0x14bc2dc85b7052a)) (q (w 0x4d625d8111002e 0x10e40b783c1080d 0x2ae4271811508a2 0x31741c583dd00de) (w 0x319c25880f5096a 0x125c003813506d2 0xda45a38c670cea 0x11fc24d849d0842)))) (q (q (q (w 0x4d607c82d4800f 0x2a74034816f05a5 0x212c4df81350222 0x1c2a1847f093a) (w 0x1e3c49787950e56 0x19143c687970d86 0x1dfc2e541358c86 0xac414a82270e42)) (q (w 0x2afc0db8545055e 0xda447486a5026a 0x11fc24d849d0842 0x24bc3ca872b000e) (w 0x1e343cb86c30f1e 0x1fc209ac6430c8a 0x4fe07880f90352 0x4fc088806905a5))) (q (q (w 0x1f5442589bf033e 0x1b5409a8a1b0356 0x126c24e80070a86 0x1e5c35286c308fe) (w 0x1cac3c6878f125e 0x190c00286450f2a 0xc545314007808a 0x20fa09fcae1026b)) (q (w 0x24743ea41a986aa 0x6a412783351436 0x55c42587f1108a 0x3c41c08045150a) (w 0x80413386c30222 0x24bc23f849d0042 0x19143cb86e50f1e 0x6a60038065000a))))) (q (q (q (q (w 0x110436c856303bd 0x804124894d042a 0xcd416041ab83fa 0x88c16881ab100a) (w 0xac414886150526 0x8040ea81a9055e 0x8407884b503fa 0x2d1c08881570842)) (q (w 0x194542849b093a 0x11400380030002 0x1a9437286c308fe 0x25dc3c7892f0f2e) (w 0x190c00286450f1a 0x1e19a8c068007 0x2634343884f107e 0x19d425b836b01f6))) (q (q (w 0x3e43f888510f1a 0x215427f84f91526 0x24bc23f849b0a02 0xd92022c6450f1e) (w 0x20fc13383350632 0x840b7818b0402 0x1f540228065150a 0x1274280850310aa)) (q (w 0x1e5c37286c30936 0x191423f878f125e 0x11654980f90fe2 0xa4c11386870605) (w 0x151415782b10e0e 0xe1c55f81b70d32 0x3d447487970d4a 0x12dc1b58a9301f6)))) (q (q (q (w 0x12744cd878d0cea 0x24bc23f849b0a02 0x4520abc6450f1e 0x55c0d4c52f0a4a) (w 0x11424d849d09fe 0x12dc07a80fb06d6 0x1e5c361847f1526 0x1e3433a878f125e)) (q (w 0x29f440240458c8a 0x59c280829882af 0x1142898b590936 0x1e3c497847f0006) (w 0xac2001c0050c8a 0xb02002c2f50376 0x18dc1b282371376 0x2fbc59940458b82))) (q (q (w 0x67c511853308d2 0x195c41e8a1b0fa6 0x20b419b867b12be 0x24bc23f849d06fe) (w 0xc41986450f1e 0x24fa0d5c5c10daa 0x5c07c87ef0332 0x125c41986d50356)) (q (w 0x19d43cb86c30962 0xc41c88290f1a 0x190c322878f125e 0x1a1c00388268357) (w 0x10841c3898d106e 0x1e3433a84f9093a 0x11fc24d8501107a 0x3ec322878f125e)))))) (q (q (q (q (q (w 0x59c54980f90fde 0xc41488390356 0x12dc07a80fb0352 0x10840d581671526) (w 0x20a441c849b093a 0x1b0c49786750006 0x19143cb878f0f1a 0x29f43fc400788fe)) (q (w 0x6a623a83f482cf 0x2cac42641ab8b36 0xebc5b641bb90aa 0x18ac16041df8702) (w 0x8b60f58574842b 0x1baa11bc19d16c9 0xbd4158424984d6 0xbac4a4424f8362))) (q (q (w 0x11431b8aaa8533 0xb4e2f28a5e808b 0x29f440043c18b22 0x10162e08bf08807) (w 0x1cca25ac5c112e1 0xb0228fc50709f6 0x9c41244525896a 0x17342d185548493)) (q (w 0x233459588de84e3 0xaae17982aa8a8b 0xe2a2dcc4010ea5 0x172e24d849d0842) (w 0xb5e27582d70c9d 0x218a275cb2b117d 0x7b2327c86d1656 0x310452c404f809e)))) (q (q (q (w 0x17344a482eb0d9f 0xdec1db81de8dab 0xdee53e87fe83bf 0x257a1dbc02b17b1) (w 0x1bc643186eb866e 0xa5414987030ac9 0x6c417e82b08e0b 0x14fc2f28c1c8e0f)) (q (w 0x1c86375883e8e2f 0x1542398c5f30f21 0xcc2399c53f0b22 0x170410f43318b82) (w 0x1d4e2e088f2843f 0xc3a197c5c1065d 0x1704185430f8b82 0xc1e2e083068617))) (q (q (w 0x258a3e3c5c11249 0x1704184480b8b82 0xc762e0831c8613 0x32407c5c114cd) (w 0x1704142400d8b82 0x462e08010850b 0x2372009c5c10025 0x170456848438b82)) (q (w 0x239e2e08a0491bb 0x2b7a479c5c11219 0x17045f9490d8b82 0xd0e2e08342923b) (w 0x2052492c5c117dd 0x17045fe48158b82 0x258e2e089c092b7 0x237a2e0c5c11255))))) (q (q (q (q (w 0x343c1492b8d02 0x25be39088548f07 0x1d724b8c4b50cf5 0x249400689c18026) (w 0x1e42492c46908be 0x443b24a058be2 0xa511c00d0026 0x188c33b400383de)) (q (w 0x6540c887ac9463 0x24bc50f4a6794da 0x1f840cc87ce94db 0x443c1420d841a) (w 0x7145e847838026 0x12d45314a7b8b4a 0x34009873694ff 0xd2e1a58b5a8e6f))) (q (q (w 0x14ec2a64a95863a 0x19cc2fc8790952f 0x1045f54aab8a66 0x2b1e16280069587) (w 0x270600680111381 0xc12568c2fb0fa5 0x1eb2182c91117aa 0x17342aa47ad830e)) (q (w 0x2b7e187867295af 0x2b8632e8c6b05a9 0x1f8425a830f15ed 0xc3c5554b31868e) (w 0x147628e8c089557 0x2182599c3870939 0x140416a4b5b8d06 0x2d9e5638c090a26)))) (q (q (q (w 0x67c3f88c6b107d 0x12c424b893f0326 0x1f545b3884b0c86 0x2d9e5638c090a16) (w 0x2d9c42a8ae112dd 0xf40384ae1958e 0x4440bb837f070e 0x3e408780170976)) (q (w 0x13a428f875b0d5a 0x11fc24e85070a02 0x158c0f288c08d5b 0xab4148861517ba) (w 0x3c4164886105f2 0x110428b84bb0ffe 0x19d44bb86ad087a 0x1e3436186a5125e))) (q (q (w 0x11fc32287970f1e 0xc419887b15c2 0x87a5b3cc090a02 0x13aa5bec2790506) (w 0x1274464820f070e 0x19143c7892f08fe 0xdec46444eb90f6 0x2f5607c8bf486f7)) (q (w 0x1e5c36184eb06f6 0xdee5b3851d0c8a 0x13a43ad84210939 0x64c0cf87f289d7) (w 0x12c424b851d927e 0x1f5a5b3c37b0c86 0x1a0c0038b670592 0x2e4111830296cf)))))))) (q (q (q (q (q (q (q (w 0x1c24368818d0526 0x1d5c08a82af0562 0x16e400e8021003e 0x13ac24e84390886) (w 0x1b0c35286b5125e 0x191410787970f1e 0x146c5708c0908fe 0x77412a401f86f6)) (q (w 0xd3c17a86d70d2e 0x1d44149856306a2 0xac421e84430882 0x143408a82af0f16) (w 0x74010800103ea 0x127400f820f0842 0x1a94497897716b2 0x1e5c3c7878d0d86))) (q (q (w 0xc23f8b670c8a 0x146c5708c0909d2 0x2ccc107400186f6 0x24bc33a80170d5a) (w 0x1e3c3c68bcf0d86 0x11fc32280f90f2e 0xdec28d8c090006 0x2a3a000c0010a2e)) (q (w 0x146c48786511456 0x29f446c4017927e 0x24fc33e81a30bca 0x9b405883570656) (w 0x4dc11481a70116 0x1a4c35886c5023a 0xac430a80210ac6 0xbdc483818115e2)))) (q (q (q (w 0x3ec07a8017069a 0x1d6c21e84410976 0x19d44bb8b59093a 0x1c5435286cd125e) (w 0x19143cb878f0f1a 0x190c23f84b1092e 0x4cc1bd851b09d2 0x4284850b15c2)) (q (w 0x5c454e401f9812 0x400f80b181f2 0x7e53e87ee8003 0xcfc10f40b9907a) (w 0xb2441f411d868a 0x63600382c5026f 0x167c1c3898d10c9 0x68e42d847f1262))) (q (q (w 0x1fc08a81890f6d 0x216c0d183fb00b2 0xde40ef83ad0592 0x19d45ac849d096e) (w 0x3ec07a86c3125e 0x2a4c3cb878f0f1a 0x302427c84ff0c8a 0x1c000800308fe)) (q (w 0x125c32184b109c2 0x19da0d1c6870a36 0x83e1ed81dd8896 0x17e4114c5ed15bd) (w 0x151c16b861884ab 0x19445bc42d78d36 0xab440f82d685eb 0x5216bc49d055e))))) (q (q (q (q (w 0xc0e00680130022 0x19c21a7c2390ce5 0xdee31d8351863a 0x2b1c07c868305a9) (w 0x6360c680011526 0x10f623a85af0c15 0x13f423f81df0939 0x20cc16488608887)) (q (w 0x172a275c00309d3 0xa4416b450d8042 0x81c2d482c1117e 0x61c3e045b990f6) (w 0xfec02c807f022a 0x1fe24e83790b72 0xdfc4608597117d 0x1a0c03f8895076a))) (q (q (w 0x1ffc1d6834909d6 0x3ec07a849d096e 0x24bc33a80f101f2 0x1e3454986c30d4a) (w 0x19144ba87970f1e 0x11fc258849709c2 0x20cc0c680010c86 0x143203fc1a30006)) (q (w 0x127424d82af05ae 0xb2428e87d68347 0x287c07c84b1092e 0x19143c7892f0c86) (w 0x1c23f80011526 0x3e400b42d780fe 0x190c24b82d70962 0x5e03f80011526)))) (q (q (q (w 0x2f74103820507f1 0x68c44f8291124a 0xb5e24e837916b2 0xed4534859711b1) (w 0x5a409182d707ba 0x1fac40481930692 0xb5e23f849d075a 0x7540f285651005)) (q (w 0x12d420282c10bc2 0x68c2ea86150522 0x100a0d1cb5912ee 0xed41bf88030b2e) (w 0x29f43e787530346 0x1a94078800705ae 0x1a0c02183ad0f2e 0x12743c68675096e))) (q (q (w 0x19143c7892f08fe 0x5c54980f501f2 0x1fe000818d00fe 0x81c0f282691131) (w 0x9b41ab832b0582 0x1435586ed00e2 0x14bc3488699131a 0xac408a802100b2)) (q (w 0x110c0c082910526 0x1fc48382f709fa 0x1274210837901ea 0x190c25884970936) (w 0x1c5407880070006 0x2d643cb86a50d86 0x10c1d6878f125e 0x19143c68675096e)))))) (q (q (q (q (q (w 0x63400b8a9308fe 0x1cc455540018002 0x17941418604800f 0x4439b40178b3a) (w 0x16bc5f1843c80e3 0xe04600407f8516 0x3fc0818766831b 0x9a623185328347)) (q (w 0xb5e08e89bd043d 0x237a1fdc8dd06c9 0x31ac402443d8426 0x434188df14fa) (w 0x142c18087428887 0x110c43344e1943e 0xc00088390592 0x40c07f888a8003))) (q (q (w 0x76e61e81da8007 0x15ca0fac42103e9 0x11c43d444218bd2 0x26bc14e444388ca) (w 0x6745fd429d843e 0x14764d389ae89d7 0x14be0c089e5143d 0x165e3f4818113cd)) (q (w 0x302a2dcc5db043d 0x18662ab85530062 0x213c42c88f114c1 0x48c3d446ab908a) (w 0x1ad6130891c8d5b 0x203a362c72907d5 0x30ec35d46d19616 0x173c1c885548daf)))) (q (q (q (w 0x1c26331854a8ddb 0x416282cd10a5 0x87c4b184208e63 0x1f5428189e68e6f) (w 0x3fc081875c8e87 0x1d4e1bc8b0c8ea3 0x1d5e28384fb1299 0x23822a3c5470939)) (q (w 0xd14160475b8d0a 0x298444088d68f17 0x1aec626867511a2 0x1f2c0c3810f0d7a) (w 0x11fc29787e909d6 0x12c41ee84e305f2 0x175c3064881892e 0x2f743d4820708de))) (q (q (w 0xa0c31386570bd6 0xd24531867b0cfa 0x220407880f9100e 0x81e00088c70e62) (w 0xf4046845b016d 0x1cec00287cb007e 0x1c6c0ce86930d5e 0x12ec49f851f0dce)) (q (w 0x8447e82950a2e 0x19d435982b1055a 0x141c27d896512b2 0x279c35e86bb0d7e) (w 0xb644038179021e 0x12c424b852f0fd2 0x231c17c888908fe 0x13842e18b408043))))) (q (q (q (q (w 0x298c3f4864b0506 0x201c1a482d90cf6 0x22742d7802101f2 0x11fc2588497040e) (w 0x238400088c70e62 0x21ac342800110d6 0x279a010c00111c2 0x183201fc50b02e2)) (q (w 0xb24010408d88d6 0x29244324021859a 0x81e0bc810e816f 0x192222dc9b30e91) (w 0x1744306452f8c62 0x1c6e2898be88d5f 0xeee1de83bb16d9 0x9de1408277043d))) (q (q (w 0x15e2356c6ad02d1 0xc3c48b473b87aa 0x12c424b82d89103 0x7d216cc001118e) (w 0x12745f485150a2e 0x43c4f386bd125e 0xb6440380f902f2 0x8432e847f0266)) (q (w 0x820fac0011112 0x18743dc42d994fa 0x235c1a3891d0b3e 0x12ec1d683bb12be) (w 0x19d4065889d070e 0x13f43288c4d12b2 0x165c35e86bb0a12 0xb6440380f917ea)))) (q (q (q (w 0x11fc0fa87e905ee 0x1cc400088890042 0x7d6210821e8197 0x32c16c871b100d) (w 0x143415840cb8002 0xb664b2892f12b2 0x32c27ecb2b11a1 0x201a010c0210002)) (q (w 0x142628980cb94fa 0x81a286c1af055d 0x247433d420781f2 0x167e18786708b2f) (w 0x18bc398c6511642 0x19dc35a867a8f73 0x23c631786b58ca2 0x243e0db837f12d5))) (q (q (w 0x293214cc2990559 0xd642e0492588b2 0x265a2e0c91706b3 0x2a92498c0f902f6) (w 0x18544b649638312 0x6dc1bf890f12eb 0x26365658110921f 0x24c20c6c3690319)) (q (w 0x1c1c3ce49318a26 0x27963178b749367 0xc3c19085ed0809 0x298e35282b0949b) (w 0x292e1588a4b0651 0x209a2d3c5a71825 0x1bec0884a8f859a 0x2b1e0cc87ee9527))))))) (q (q (q (q (q (q (w 0x155a565c309122d 0xd921ccc399039a 0x11843064adf8612 0x194c46e8391102a) (w 0x273240ac5530aa2 0x188c40a49cd8c6e 0x173431b8a430832 0x11d40e048158b46)) (q (w 0x2d6414a85ca95c3 0xcbe19783fa8b97 0x4c00680110e79 0x2c3653187969617) (w 0x243a590c6fb0561 0x91c4d9490f8b1a 0x106620c88dc9667 0x2da00bc5d5002d))) (q (q (w 0x21ac00086510afa 0x197432786eb11e2 0x166c44e40b78dd6 0x8cc302464f8b32) (w 0x28725b3c5d516b3 0x1374460427f84fe 0x1d1c4cd87e4943b 0xac42f68701061e)) (q (w 0x1dc25b6c2eb080a 0x14ec2a68b7994c6 0x170c2ea8b6d0b02 0x11fc25781b705d6) (w 0x12bc38d8402895f 0x2a5a201c0b70c5e 0x287444c44af8b02 0x170c3b684ae8a9b)))) (q (q (q (w 0x6dc158866d0dfe 0x19442a688cf0e37 0x194438d454d8c5e 0x19242d588971132) (w 0x18bc54184030a9a 0x1fc2201cb7b05d6 0x29343a180f914fa 0x212c05b818b08fe)) (q (w 0x16ac317864909ba 0x100e5bd8403108a 0x153605b834d05a1 0x15322fbc5f70809) (w 0x1b0410344038806 0x183238dc2b10e02 0x154c1f987438462 0x28762d0869517ce))) (q (q (w 0x100e2a6840f0805 0x15365f386231659 0x304a00fc931003d 0x20ca54bc5ab0c5e) (w 0x20ec4168a97003e 0x137c324401f8806 0x17de2ea85f68807 0x2a5e14a8293189d)) (q (w 0x11442e183ad139d 0x182c3028acf139f 0xb6c10f825904b6 0x1794603853916ce) (w 0x243a5b6c5991516 0x2ba410f490f88fe 0x2f3e487801e96f7 0x233e5e7862f119d))))) (q (q (q (q (w 0x3e43558b6d122d 0x18bc1ee865d05aa 0xf744df847f00de 0x7c467884d0b1a) (w 0x154c4118bfe8d57 0x18bc52186230d2a 0x5aa411c5a10b9a 0x103c35548cf823a)) (q (w 0x1b0c10380b88d57 0x127432e80b70e92 0x20d205cc47f06fe 0x7c35580b9081e) (w 0x20ec48784fc8173 0x7e00f80b910a6 0x298a05cc5911671 0x61c566440f85d6))) (q (q (w 0x19542dc46ab80d2 0x243e35e89628b73 0x19ca59cc05d0225 0x16e618786710b72) (w 0x1e2a5b6c1d903fd 0xd3c4c3478b83ce 0x8e42ac434f8bb6 0x17ce2f98a32930f)) (q (w 0x165a5e7c1d703fd 0x18dc48b821d843a 0x13cc24a45978ca2 0x1d0417480d781ae) (w 0x98c39d42e98542 0x30b239dc0ab0152 0x168c3764bd98996 0x204e2c088128ddb)))) (q (q (q (w 0xe622d3c6310b4d 0x166c1e243998c7e 0xdb61b6888297d7 0xe2a112c2250ddd) (w 0x1634619438b86d2 0xa76185829c8ddf 0x77a2dcc6370b71 0xdac1dd41df86d6)) (q (w 0xeee12e873a86d7 0x7ea2dfcae10b7d 0xcf409f41fb8b02 0x1cee3188a1c827f) (w 0x1df2441c57f1359 0x137458d477d86fe 0x11842f7860a935b 0x61c03581148bdf))) (q (q (w 0x2b8613c860c943b 0x32a1b5c36b0acd 0x23c405b850917d2 0x29fa065c8f1118e) (w 0x15ec4c0c4751302 0x32c46d80b70042 0xb02065c8f1003e 0x15fc27e4be98c4e)) (q (w 0x2dc01086b711ae 0x32c44e801f11b6 0x22042cb44fd91e2 0x298446888d70be6) (w 0x1aec49786751852 0x201c07c82070d7a 0x15ec1a6847f09fa 0x236c05b801f0042)))))) (q (q (q (q (q (w 0x13f647880cb113a 0x23442bf811711ad 0x227427e861d0c6e 0x2dc00f80210196) (w 0x24ca00fc8f111b6 0x293c16b40218b46 0x84c00f40cb823a 0x45e0c0810e803f)) (q (w 0xaba08ec12302d1 0x1241fc4213836a 0x13f60c9853285af 0x20da2cbc7991059) (w 0x1a7e34f88350afa 0x1ade41985851181 0x12d46038b2b0d3d 0xd3416880010bc6))) (q (q (w 0x24ce00f8643016e 0x1e642cb85891069 0x15cc30e866e8b2f 0x12d415c85d516ce) (w 0x19be3288c070bca 0x14fc05c823917cd 0x301c00b84b48173 0x2df410d8736802f)) (q (w 0x24f649e88c08e6f 0x7c05b80010d0e 0x260444c40b79506 0x42bd85890afa) (w 0x225a527c933003e 0x293c46585831302 0x7c00089330af6 0x2de59580b71506)))) (q (q (q (w 0x18ec18e8a6b043d 0x16242be88989267 0x225c2c188ca949f 0x341bb4a4f949e) (w 0x19c2535c0110026 0x225230ec6230c3a 0x6dc4f74b678f12 0x23a452549ef80de)) (q (w 0xaba525c1b712ca 0x2fbe14a80f51592 0x69a475c8eb021d 0x2fc600282b1037a) (w 0x14c2559c9651565 0x292c3d14bf382de 0x30062f4860a97fb 0x1aec4b2867518b5))) (q (q (w 0xbc2534c038d7a 0x23fa604c3a113ae 0x204631c86511022 0xb02599cb330611) (w 0x162c5594c0b8522 0x304e053816a9567 0x165629f85951275 0x1afa12cc259043d)) (q (w 0xe0c4ae46c58d8a 0x222a0dec1bd103e 0xe0c49c495d81ba 0x167e31c859e983b) (w 0x23d2616c2730401 0x30da47ac97f0bfe 0x4c1b84c33836e 0x30f61d0839b0022))))) (q (q (q (q (w 0x259a59cc0fb1671 0x2840604c41949a 0x28e05180be8183 0x19cc32a85d5065d) (w 0xe9c5eb432f8ce2 0x26164c282b0874f 0x1c2a627c6390b81 0x5ec54e4c51836e)) (q (w 0x23f41564c5381f2 0x1af435d89650cea 0x243c3e54c5b821e 0x17342c880b8921f) (w 0x300e0db8c028173 0xcbe31c8191065d 0x12da634c0f918b5 0x5ec08744b78c26))) (q (q (w 0x1ac44e4c6b81f2 0x293410e4c718f96 0x18e433886390ca2 0x23f210ecc4f0ca2) (w 0x2f82627c6bb0cea 0x452564c1831592 0x1dcc4fb46c58d8a 0x2c8408a477393e6)) (q (w 0x2dd2639c2f71643 0x27441f54b758c72 0x876163821c93a3 0x31d63228a4b0f1d) (w 0x31d263bc3610a61 0x31242564c798b16 0x12d44af4c498ab2 0x2c92408c81118f7)))) (q (q (q (w 0x31fe44e8c7d80de 0x153e0dc83830a9d 0xcf45b44c818b1a 0x18e45a683a69907) (w 0x321626b8b44874f 0x31ca643c0cd01d1 0xe9a644c181036e 0x19cc33885d30c4a)) (q (w 0x23fa1d3c63918ee 0x16843c445f78bee 0x13c460388a691ff 0x13c62e185d50e16) (w 0x25dc44185e10f21 0x170263bc6450f1a 0x137c35345c18d96 0x10145ac86729917))) (q (q (w 0x12bc2f085c316b3 0x23a445385b11106 0x19143c689770f1e 0x1ad44a581b70b12) (w 0x229441788ad1122 0x194452480b71022 0x323630b8a608b63 0x162400b8c77114d)) (q (w 0x22b42d88811016e 0x2dc40888a51122 0x16c62f18932802f 0x5a499c2c7108d) (w 0x19ca00bcb2b11e2 0xd6442381b709e2 0x2044452882f0586 0x2cac05b85c1016e)))))))))) (q (q (w 0x12bc211838889e3 0x1a343b687191026 0x1941588bef0dfe 0x29343ee8c8900ba) (w 0x2dc408887305d6 0x17060db801707ba 0x20bc16388470ce2 0x2044452865110ba)) (w 0xc77816e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,1116980128896811128),(2,1387164214929825837),(3,1139537714418548893),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(11,16980181079),(15,139096274690133),(16,9335151505515361149124),(31,4612068869477771747350),(32,13208337187768711176199),(34,76473007568710248579727510),(39,1035923583082487951),(56,981897982156013608),(63,4665511347147453021144332090482857),(65,109962438246537),(66,116560313417877),(70,1062977069167222960),(81,53199193144125146398785671),(88,544992735355199517),(91,16979255381),(92,76473561142190686250369192),(96,62870046294216368882516103),(100,1531274456545288211),(101,6346400624718176764049),(107,117661972979867),(109,11363757359288130379812),(117,127007351972033),(119,15385147564608570695757),(126,212945635988693620552458354692),(139,153935990202390),(142,8080529676185585819798),(146,137453651599507),(154,106115624312989),(155,98967388422196),(159,12953313437),(164,56826191963905616159858828),(171,16979419166),(179,139101643276318),(186,711654512695975969),(190,8523413684433733386406),(194,981897982155816976),(198,262470492295739760873408970758),(209,1008893737839919200),(211,6247244621162532862840330510188548),(212,8560302678878136615108),(213,8523409190730717511876),(214,139104932954300),(217,89464348029149190027550728),(221,98964368818228),(222,107605761608481293115760645),(223,7221260807318735326679160785797124),(224,1139536613766406320),(237,163421989308510940700633776132),(238,16778911943),(239,262470492369558262365773406226),(248,1949855),(250,8560329705972452130982),(252,136903627808918),(253,33249260523574189116170278),(259,153937466892319),(262,869283245211238428),(263,1126026365042745478),(265,1387137825644027909),(266,124807321796758),(269,8781695134059420057773),(270,16980582613),(271,12483674284),(274,4575283464424686755886),(275,13134550210374361653293),(276,139104261865629),(277,130857454854334),(278,1044962122311188615),(283,15100780689),(292,14610298719827592028177),(294,13208337187768711503919),(295,1387144422915153961),(297,1531274456545697797),(298,139104261644445),(300,105015844151468),(308,15101190304),(312,1139536613296603300),(314,32038895664264827462058000),(315,102266461036689),(319,7674633752569565028488),(322,106115355779217),(332,1387247788819390514),(334,815247201609703581),(335,7748447747163028619411),(340,227799103071384261606997467148),(341,1387177408666705956),(361,127558852845766),(362,98964368424990),(363,70125372288515545213755527),(364,69288037731723697356598501551661793286),(371,1532059),(372,619043772456578838027178574011),(378,16980541645),(385,981897982155915292),(386,906280312082334367367880622150),(387,106115557081245),(388,139101174472878),(389,103915996954781),(391,139100905914525),(392,1135012671898681500),(398,139100905971886),(399,139102919237789),(402,9298023808193998979227),(403,9002984003701568995476),(404,107605761626497342771732521),(407,9335011874133152882845),(408,12953575596),(417,815248850004713617),(421,1433759),(423,1139538264443338925),(424,1139548161054253230),(428,16980123837),(429,15973490865),(435,80273342496835),(437,487301963811353673864738312059618219671556),(438,32039670540121858879045636),(440,108311694327940),(441,109411205955716),(442,116008275722372),(443,124804368744580),(445,139104999612590),(446,107599010100150317097787465),(452,11953868503918762827780),(453,30225949719762040749342724),(454,11953940565911115702276),(455,65289853509026811628535944),(459,7969952820925856006277),(460,8560320698774204096645),(465,1026937276964864197),(466,954875284611965060),(467,76472970819351584565690561),(468,1026937276696404100),(469,586853704731496090487578239174),(475,98967322140813),(477,69823804974946434722029711),(479,12027664488512367419398),(480,15504023750),(482,1044962122311262409),(485,118761685852295),(490,963883583378350214),(491,1035941177416278150),(492,1035945575462789254),(493,1035945575865442438),(497,13208413748962577801223),(499,12101951365465422479368),(509,869299194305134752),(510,8560262142083443769477),(513,75264635327076909601947848),(514,16980492460),(515,15053020595190753755202),(517,112709740839044),(519,238056951423012),(520,113809252466820),(522,1135034664748851407),(523,120406322233476),(524,1139536612759666865),(528,1044962122311000230),(531,10920940892388331913233),(538,11363649248705133223965),(541,13208337187768711651407),(542,12147720299),(545,9150598490336890331256),(557,22884384776),(586,981902380739747986),(588,6567788573550717419548),(591,227806659927749087301925576716),(595,118761551593620),(599,13134568225872583925796),(602,1564844),(603,1540285504695230534),(604,56826646987983072070380302455825514500),(610,972895731106521223),(624,37783433354946641343717405),(628,123151745286184),(629,123709554925713),(630,12986944727088527310875),(632,139101174300759),(638,123709018071197),(644,9335169459981829005399),(646,169335864074290),(648,11363613213309903577117),(652,1892511),(654,1130534363924660398),(655,119688268305299409180672066),(658,97868078956694),(663,136904768790744),(670,8301958157414907936913),(672,15436906723),(674,8322375780),(675,12544240888116390019109),(678,626471413061307075289234636968),(679,107598235323386771469049861),(682,1062977070777794724),(685,131401304367238),(693,1139534415213011092),(694,1076488417469587590),(695,131404995559591),(714,1040457422299799716),(715,1026930677478531177),(719,1139548158973821085),(723,136904567431369),(728,16980025518),(732,139103590269085),(733,1135037413527748780),(734,15101173920),(735,626467785877943291241995747504),(736,5131917602192288980231062288670752),(740,1639370194458083372),(741,6896266878942124277324317242474500),(751,201218077605934),(753,16980025517),(759,1044948926493753519),(761,127558852845743),(763,16980451541),(771,1062977070912110768),(775,14020088505352483135548),(780,604184865318429938479321612437),(782,16980402364),(807,128108607766600),(815,16712114407),(823,16980443367),(825,16980476092),(826,3383639),(838,1751936540138848260),(839,138555176222784),(840,1769950938648330244),(841,1787965337157812228),(842,9187541525778134745284),(843,1751958533056086060),(844,1823994134176776196),(845,1842008532686258180),(846,2150158270771006118234128973406212),(847,1035953269896061033),(848,3837283095438514454536),(849,3514653),(850,3547445),(851,139104932921560),(852,178283314408939000453610389508),(853,3837215527698396643345),(854,5030547674664027125569636388749432),(855,1044961021591421101),(857,3481873),(858,2072820),(859,8486511172590022500448),(860,153933775626259),(864,3514649),(865,3547417),(866,3837283095438648672264),(867,3416349),(869,139104663568468),(870,3547421),(871,93096623225803162780139573),(872,1409183),(874,1387247788820561973),(875,10367534088020646502422),(880,10957658747848140128288),(881,3481897),(882,3547433),(883,14352044320389790793794),(884,14499618272979467206722),(885,2072769),(886,125907840344228),(887,107598198429891477224464425),(888,139103522553920),(889,1639378441399271473),(890,14942340130748496445506),(891,1139531116745236680),(893,2531609),(894,3449141),(897,2150190453584585897409895756611588),(898,3991983132392807325053001755908692344842821636),(899,1387137825308483613),(900,107599010100150317097918532),(901,544994935452770340),(906,3547457),(907,15504023718),(909,3210026235790146961439),(912,139100301033524),(915,3449161),(916,3481929),(917,3514697),(919,2990417),(920,139104596779165),(921,1099008066954502340),(922,80273342496875),(923,589329584920792354773838282921),(924,1026900988382969956),(925,616565474637103358606333870248),(926,900800198816596040),(928,1126034062429536443),(929,1062977069368320165),(931,3514709),(933,3800443658184346378262),(936,1134994527406293116),(937,229261395533906),(938,954843394345042004),(939,2535563671855448907461402672087084),(940,864771401797632064),(941,1135043453593067585),(942,1134987379439861884),(944,963850593599782998),(946,1035908187637710950),(947,1008886589873487968),(949,9335151503865624019122),(950,3481957),(951,23958126600),(953,255046176679795866753950859272),(955,24093073512),(958,31133566511758590756855849),(960,215511728767022),(961,981897982156111924),(963,657604719426961424),(964,136904768757973),(965,1040429382202810518),(968,2072814),(969,732917933800886104770331467784),(972,1026930674324283433),(973,262463237744553761983627837444),(974,6247244621162532862840330510475270),(975,3416445),(976,851279296895164548),(977,27917549576),(980,1117012568181407864),(982,702640711069343772),(984,123709488226505),(988,139104932323485),(995,15503556767),(996,1139534415213011140),(1000,12101519022650443767849),(1004,1071984270032773325),(1014,118211795820679),(1019,711649014467035166),(1029,105015844151461),(1030,74960817064825511073480744),(1031,11678351519),(1032,2072789),(1033,13134545706772720951337),(1034,1139536613296578748),(1035,1035937876733272169),(1036,4464575992129231691817),(1037,4464580486932766097461),(1038,544992733543440434),(1039,1387164214124494853),(1040,10920940922624901677063),(1041,9335174023512558469308),(1045,12102005421855090458632),(1057,1581228),(1068,8486403092793753395252),(1076,1482849),(1080,188022327394323),(1082,8412670170691841892436),(1084,15101264079),(1086,9298185943824139755625),(1088,139104596902045),(1089,13208364209366677250121),(1091,154487558414404),(1093,1116972980930379896),(1095,414377899525931016),(1109,981901280825409620),(1116,981902380337037398),(1122,1008926177124515936),(1127,774707107509485710),(1134,12953534641),(1137,12618036868861838114889),(1138,12618036870511105556559),(1139,1071984268622946449),(1140,3416421),(1141,423386198426517526),(1142,3468379737510031573000),(1143,436896997308620808),(1144,2072825),(1145,15503728817),(1146,9335124485015967522982),(1147,1949907),(1148,436895897662758920),(1149,2810137),(1150,1540282755446104086),(1151,136904567431381),(1152,1531292599292977237),(1153,1013428127551529110),(1154,7969952822025367494789),(1155,1387144422915194909),(1156,1387154319325175837),(1157,119858781192347),(1158,8043748802220925706372),(1159,15348808041206825885737),(1160,13208364209916567396422),(1161,8006697641899207491636),(1162,8006751685094735937600),(1163,16980541628),(1164,9150310206077084893214),(1165,15101264073),(1166,1139548161054335150),(1167,16980082869),(1168,16980123829),(1169,1013428127148458119),(1170,99135754568056224505733137),(1171,1135044558003863582),(1172,16779108542),(1173,138546586148961),(1174,1540287703248609299),(1175,3416405),(1176,53332153114655),(1177,136903425425460),(1178,2793757),(1179,9002984002601856114889),(1180,31435797993673398306619428),(1181,8560320698775009566884),(1182,8486529217774857560160),(1183,1117016417009041568),(1184,16980287693),(1185,972894631259349140),(1186,123709488177312),(1187,136905640345652),(1188,16980418748),(1189,139104663273524),(1190,262470492037476332793191841836),(1191,16040542380),(1192,139104663568436),(1193,968384434159108228),(1194,139104999710901),(1195,1103500670391599254),(1196,1878047778421571637),(1197,16779165868),(1198,74961259836229473207877752),(1199,2072766),(1200,1265563178176782358),(1201,153938137784337),(1202,3416373),(1203,16980222140),(1204,187470759501874),(1205,3136315825087020679204),(1206,31435797993682746101760036),(1207,98964368523316),(1208,2048172),(1209,16980082797),(1210,31435797935134300738838564),(1211,3383655),(1212,2941285),(1213,139102919516314),(1214,186922681532467),(1215,16980476083),(1216,1139538264174698665),(1217,85838345315539250143535116),(1218,163281503690788),(1219,73753182891143743202107565),(1220,9003029041897000100018),(1221,169330361204789),(1222,3837138962656104988680),(1223,12101532526851584983081),(1224,9261364533069014925476),(1225,12581147876616525348872),(1226,1126020317460029597),(1227,423386199433150486),(1228,13134568226422340083780),(1229,1531277205324840989),(1230,107598124629397786098835497),(1231,8412616123095850721344),(1232,9003056068993060806852),(1233,1130522268155822230),(1234,1076486768202145926),(1235,130857454665901),(1236,138005421293784),(1237,136904768676053),(1238,136905574064329),(1239,16845750444),(1240,1071984268556165296),(1241,6247244621162532862840330309050374),(1242,12544240884268099321929),(1243,186923151433779),(1244,1697907642758242340),(1245,869298093920936096),(1246,7010605009111549714582),(1247,8412616116498780954676),(1248,1135026966690889852),(1249,6936818032816711508108),(1250,7084401004151520624668),(1251,120410617405597),(1252,18791604256),(1253,1949915),(1254,1139538264443338916),(1255,586846752337617685906125824068),(1256,31435023117833409923301384),(1257,180875367694404),(1258,92368641007625),(1259,8560320698775009263749),(1260,105563586043937),(1261,2048111),(1262,163279624388616),(1263,1265559329550417942),(1264,16443621569),(1265,238047824592932),(1266,1139548161389895837),(1267,414377900465455126),(1268,1026940575633997924),(1269,16980492478),(1270,136903559659584),(1271,3726571094802541387808),(1272,153936527097861),(1273,13208332683068834390054),(1274,1261048030589878294),(1275,89464237222577360865640456),(1276,62870636653085369849487502),(1277,900806792731754519),(1278,7674624745369370738828),(1279,1031443076219117701),(1280,10920927395334150496294),(1281,117108659953811),(1282,16980435151),(1283,1040437078246555688),(1284,1121524414547656776),(1285,118761685950614),(1286,1099002567986733211),(1287,15973441695),(1288,113260906021007),(1289,130857454641328),(1290,10920940906132697063462),(1291,13208364209916567248966),(1292,124825649627337670324174870),(1293,1531292598621872157),(1294,153936527368209),(1295,1531292598487629853),(1296,6936754982421794029713),(1297,1035947774888738918),(1298,120411020517574),(1299,118761685827731),(1300,1117010915222388856),(1301,2048193),(1302,109960826789897),(1303,954849988260298775),(1304,1949923),(1305,1071984270167023791),(1306,13208620918393929523298),(1307,1013428677173125280),(1308,1139544861311647922),(1309,8781442908838572581009),(1310,1126020317795573917),(1311,123709488275606),(1312,1035937873579024425),(1313,139105000005820),(1314,15973769406),(1315,1071983718196297894),(1316,2048231),(1317,15385724025360873857065),(1318,16980091037),(1319,1035953272043544681),(1320,5030552625516973389041000359534712),(1321,15100797073),(1322,9003029036947452944562),(1323,15101239497),(1324,1139540463466348708),(1325,130854635815084),(1326,9003056068993060806857),(1327,1071984270167023814),(1328,12618036865013211799574),(1329,238048294379556),(1330,1139531116677685405),(1331,725166955476254736),(1332,9298185943824139460677),(1333,124809201172684),(1334,1878069769795158045),(1335,972895731106570441),(1336,981897982156210240),(1337,120410953269398),(1338,62871559003799854209179781),(1339,869298093987979421),(1340,14647975838707683164191),(1341,125907236135081),(1342,2072735),(1343,172),(1344,118211795820694),(1345,2072807),(1346,153934379614213),(1347,1603340298196131876),(1348,1135025313731870844),(1349,16711999714),(1350,66527433064456),(1351,136902083084328),(1352,13208337187768912715823),(1353,20736819208),(1354,139100905971871),(1355,3991977687542609296293890848427492571015880708),(1356,544992732268199953),(1357,27918278760),(1358,66527433064470),(1359,544992731664138248),(1360,127558852673712),(1361,13134568226422474448964),(1362,153934379614225),(1363,2072751),(1364,2072639),(1365,1139534412461113501),(1366,1892542),(1367,134702322122836),(1368,127008761372873),(1369,15385129552409084207145),(1370,138551283908638),(1371,1098996520874180756),(1372,12101532530700077023273),(1373,99135754568059523376398344),(1374,13909331477518141005865),(1375,4464598511778850578473),(1376,1040435979474034838),(1377,886453928013460644046087454743),(1378,10920940921525859852293),(1379,8301904120267162320926),(1380,30528955852337957107376150),(1381,139104597057710),(1382,3837138962656105070600),(1383,127558852591782),(1384,6198808639032118452264),(1385,7933045812082406244487),(1386,544992734415757344),(1387,1139538264443093156),(1388,138551350992993),(1389,3726656680789190901768),(1390,2072783),(1391,9334921800490532847776),(1392,1062977069368336553),(1393,269902968788186869195566759980),(1394,99135754586070623149162501),(1395,14905446628855839596585),(1396,127558852821167),(1397,10331293683944152965152),(1398,9150557956291043557496),(1399,118761685950662),(1400,169328817692725),(1401,118211795796118),(1402,108202698242201285109817351),(1403,16980082861),(1404,869299194304913553),(1405,124808865546388),(1406,1117012568382709880),(1407,1139544861982556347),(1408,1135017063770292289),(1409,1135023660840157249),(1410,1130534363924848806),(1411,2040039),(1412,130857454854342),(1413,981897982156275784),(1414,207261968801828),(1415,136903627808916),(1416,31433842382079912250097672),(1417,15503704239),(1418,118211593429015),(1419,8560262140434175893637),(1420,73752444949314404689027219),(1421,136905573990601),(1422,16778772655),(1423,7674633752569565028492),(1424,270245117116547080),(1425,1067478469435760772),(1426,1261055728781877256),(1427,981886983952621719),(1428,1013428677307343008),(1429,2072805),(1430,16980590821),(1431,1044961021591658672),(1432,1139533863845625884),(1433,419269916796935911829949825070471412162566),(1434,8412679160296561352741),(1435,9003056068993060610221),(1436,1261055727171272711),(1437,1121526065091354820),(1438,1531279404817883209),(1439,16711999717),(1440,1062977070509400240),(1441,107606942218118060183298116),(1442,123709555335369),(1443,186923352809557),(1444,9224493560170953719986),(1445,270245118056071190),(1446,1098997070630109317),(1447,1121515068766961797),(1448,1121530463003541705),(1449,1121527714492768390),(1450,15100805201),(1451,16711950537),(1452,139104194756840),(1453,1008911878036856928),(1454,1581231),(1455,65893393982529255817584773),(1456,15101255881),(1457,972894630990553221),(1458,15100805265),(1459,9187523500932317577288),(1460,1695934),(1461,68010047279112320812572822),(1462,89464348038147043164749831),(1463,1067452079008948356),(1464,139104060186781),(1465,1040455772629680294),(1466,1139548158973976733),(1467,136905573990505),(1468,196266852524068),(1469,1044962122311090348),(1470,12483698857),(1471,7121298999746992775313),(1472,1607840595865649193),(1473,391858252255854614),(1474,13208364209916566986790),(1475,4501446951832616607794),(1476,13208945174268498165830),(1477,136905574113496),(1478,123709018349725),(1479,136905574097112),(1480,1013428677374107793),(1481,118761685926023),(1482,136903627808903),(1483,127558852821190),(1484,1121530463204942039),(1485,123709554942109),(1486,2048151),(1487,1139548161054449861),(1488,1139541011276013700),(1489,139104932790473),(1490,1139528917520589001),(1491,1387177408264028189),(1492,8560262141533687939208),(1493,206716306792489),(1494,138003206561927),(1495,123709555220639),(1496,123709555220637),(1497,15101141152),(1498,206716307021865),(1499,1098997070629601427),(1500,14497276051),(1501,14698561690),(1502,15101264077),(1503,7969961829224487731332),(1504,120411020517511),(1505,62871706577752443885592712),(1506,127557242003632),(1507,9150634525732254580777),(1508,8486475169637500305608),(1509,120411020517526),(1510,70126147096801536703266948),(1511,89464348038147043567673352),(1512,1044961020786090148),(1513,1139538264443338948),(1514,153937466613789),(1515,1139529467276443844),(1516,1139534415213011077),(1517,9003056068993060544676),(1518,97867676246166),(1519,1139538264443191472),(1520,1387164214124494889),(1521,591805464962424588981524570308),(1522,423386199433150495),(1523,604186074354943536044875022504),(1524,138001461330070),(1525,127008761307337),(1526,119687567288493311217205314),(1527,391842307055550483),(1528,6247244631740855199448113017634822),(1529,15101263905),(1530,153933708501014),(1531,3800466176181677662239),(1532,153933574184968),(1533,123709554950289),(1534,76468395468285329061183496),(1535,954875284611965093),(1536,1044962121103048879),(1537,84930765493616786138275862),(1538,83021248921632),(1539,16980435134),(1540,8560320698775210991749),(1541,104464745938995),(1542,206716307038249),(1543,1031441426750709908),(1544,8265123243004034785401),(1545,7637807818416556523665),(1546,1013427027637182621),(1547,136905573966025),(1548,123709353959584),(1549,137453450748114),(1550,257522057164194996925963206661),(1551,1139538264174731440),(1552,89464348029142593159110664),(1553,1261024939570503688),(1554,1013428677374386321),(1555,8301904132361656909966),(1556,1531279404348096585),(1557,1531279404482338889),(1558,89464347867006408698503176),(1559,846764701413228677),(1560,2150190453584401461496005454520324),(1561,89464348029153588610990121),(1562,2048159),(1563,10920940906132697063460),(1564,1035941177416278183),(1565,15237474523479968129046),(1566,1031444175731146949),(1567,59485062437019034444379781391863300100),(1568,16980222109),(1569,11363649245956354228265),(1570,1035941177416278159),(1571,851246857006260274),(1572,40546241087151246078557398428261122216),(1573,15052993570294320373764),(1574,15385039467770274086965),(1575,1265563178176503830),(1576,4464598511229094764585),(1577,544992736026746911),(1578,107598235323386772274356229),(1579,108203325431501441642864647),(1580,12101532530700077006889),(1581,3468379732013882802198),(1582,1842020080779714564),(1583,9150598488138068525201),(1584,134704671678614),(1585,2150158270771006118241827769647143),(1586,102770058298488782395449373),(1587,153937466695687),(1588,3468379732013882802207),(1589,153938138161183),(1590,1012738319093439253098075930628),(1591,69521536464407450164109462),(1592,1117002668415320073),(1593,2398315440155849367560),(1594,9334597494033328021545),(1595,5132066197616324313209039896633376),(1596,1139477232956645417),(1597,2072748),(1598,10330568534581466963999),(1599,693321382779867170224564674591),(1600,13134536697924534214661),(1601,13893116063),(1602,123709354008777),(1603,810733704968315012),(1604,3726535066004918345736),(1605,76473745614132275872170184),(1606,12618036865012607639574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755596,get4 s2755596 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755596 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b2c63b866f114d 0xf744568a090316 0x21744518687002e 0x2cac40880b709e2) (w 0x22b263bc2c90cdf 0x31dc42e8687059a 0x204405b88a30cde 0x1c2c2e089728cdf)) (q (w 0x6dc53e87fb02f2 0x13c442e86b51296 0x2dc40888a5105e 0x17064d384b489e3) (w 0x229c2cd8c070bca 0x19bc00b847509e2 0x22b2278c811016e 0x5c27886cb135a))) (q (q (w 0x2cac40880b70cde 0x16bc4c0866e89e3 0xcba00bc4f1002e 0x1b4616432f8632) (w 0x170c38544f1835e 0xc4c5f3466f8ce6 0x2cb44a48623062e 0x178444143138b9a)) (q (w 0x26b60db82b09303 0x177a5f3c06518b9 0x158c2b3878503ae 0x121e24384b30d36) (w 0x12ce2da888311a9 0x27cc37482510f01 0xfe2128c4b31106 0x218a259c5a9072a)))) (q (q (q (w 0x21122d4c8650afa 0xb022efc84f0b06 0xdda374c62b0406 0xed44c747818206) (w 0x261e4c38c48931f 0x73a4f9cac7104d 0xde452c4ac78056 0x312624589c6985b)) (q (w 0x31761ff804b07e9 0x2b9263bc1030581 0x24b461f4ae580ce 0x27c43484c3f876a) (w 0x15c1ea46d98db2 0x31da4f8c5710ae6 0x25dc61f4c7783d6 0x13442604c3f8cea))) (q (q (w 0x15c410d821e991f 0x188c32b865915d2 0xcdc2f288f30cf2 0x324619b8aac95d3) (w 0x2a0c46f4c9391aa 0x235464988670d06 0x325616388509927 0x25b25c5c65f1715)) (q (w 0x16341bf89390c2e 0x2cfc4664c97836e 0x133c44d88a9192e 0xb3441c8b8b09aa) (w 0x2cfe45b8c950b6e 0x235459f8c9311b5 0x2e2e3128b9c967f 0xf5a649c633182d))))) (q (q (q (q (w 0x186c2258b990b56 0x1dde3bb8562992b 0x31ec2ed83210359 0x25944978c650fce) (w 0x1bc46681150d7a 0x237c0c585b7192e 0x13545d141ad8d0a 0x237c0d6889b0fcf)) (q (w 0xa445c041ad8d0a 0x15040db8a39150e 0x21441668839119a 0x1a1446f4a39858e) (w 0x26ac2bd85a11472 0x6b445486330912 0xb2c41c885110ce 0x236a0d6c2cd058e))) (q (q (w 0x22dc2ae81ad1256 0x3144466492b967e 0xd6442888391486 0x1a1c43382c30592) (w 0x6b446d892b0ca2 0x2cfc2ae88b70b66 0x24ae0378110835b 0x132444d8a3981e2)) (q (w 0x25dc2b183ad191e 0x19143cb878d0d86 0x236c41c86250b0a 0x16d416582c91456) (w 0x10f41684b818b6e 0x10f643386430d06 0x168444d8c971199 0x187c4548b990b56)))) (q (q (q (w 0x134c2db84c303f2 0x19f464a84c09747 0x42415d8b8b0cf6 0xb1c26988511746) (w 0x10f60f7843d11b6 0x1944261861f1239 0x19c0ed485192be 0x1b0c4bb81150aca)) (q (w 0x1e5c3c680f701e6 0x226c2c18645153a 0x17b415d885109a2 0x55c3c8895f02f2) (w 0xb3446d868311be 0x16d4108843d1072 0x219c2ae88850b6e 0x132c26041579702))) (q (q (w 0x55c46141db8912 0x55e59f88b7035a 0x304a0d6c2cb10cd 0x179c52f4211820e) (w 0x16de30f84c0887b 0x5660ac815f021d 0x126a0afc06f13a1 0x25e454345e79316)) (q (w 0x16d42c081b71222 0x20e6214808a8b6b 0x12de21d8439096d 0x214617b8b0d0c89) (w 0xdfc4da858d0e11 0x22164b48a1e8e13 0x34c16e813d0259 0x11d437b416382c6)))))) (q (q (q (q (q (w 0x19b42ff86a68def 0xf5a4b4c6530c5e 0xaf42b949799726 0x187433985ff0bf2) (w 0x25ec5e48bcb02c6 0x14c42968413091e 0x16241bf86a082c7 0x1efc459889300d6)) (q (w 0x194c596847b02c6 0x14b4228853102de 0x22ea30ec91b016e 0x2dc296816312d2) (w 0x187629684750c3a 0x1bdc350c0171141 0x11d40b1861d0a5a 0x2c541f541638a5a))) (q (q (w 0x1e54361872b0226 0x1ac322861d8f2e 0x14ac23a893f1122 0x5dc321816308a2) (w 0x17544b846f78f7a 0x1bdc299813d0ce6 0x1a82279c4f30ca6 0x1fec11b84f312f6)) (q (w 0x64c532893e89e7 0x2292279c64309e6 0x21d237bc57d165a 0x22842688875965a) (w 0x194c0b184f3002e 0x9dc051841689e7 0x1ac41883a10f7e 0xfb462c88b300b2)))) (q (q (q (w 0x1e54474872b1546 0x22d42c186450f1e 0x12b42288379000e 0x5040a185c30a66) (w 0x13dc2cf82dd027a 0x132c44986710cda 0x5c31c84d70916 0x58c329812509e6)) (q (w 0x12b45968b22800f 0x4b400580cf0147 0x18e433882dd0cda 0xe403380fc819f) (w 0x3f654e8a8d103a 0x162409ecb2d1165 0x20c451c816a8283 0x1b0c3df82c9014a))) (q (q (w 0x191407e879702fe 0x5540cc83390282 0x90410f8323019e 0x224c27b82eb05ba) (w 0x135c24586710cda 0x21dc3ef88490c72 0x1c0b186531142 0x2a5433840cf802e)) (q (w 0x37c05140fd8ca6 0x13dc07e812d0016 0x5c45084d70916 0x2abc338866d061a) (w 0x58c329865d019e 0x2a445f840a3800e 0x25dc08a803906ae 0x2a7438a86c30d4a))))) (q (q (q (q (w 0x19144a587970f1a 0x1e444538261123a 0x2cb44af8a49114a 0x21d443988a91552) (w 0xbdc4a58670819f 0x2d92067c0cf05d6 0x1ac3de80fd8342 0x2244067885d151a)) (q (w 0x11ec3de40cf90ea 0x33c0b7817f0a66 0x28c26884cb0fba 0x1e0b18653000e) (w 0x28e4df8b431099 0x78412e8c2705a1 0xb62067c3450582 0x2a320a0c617052a))) (q (q (w 0x976034814382fe 0x9de0c381790f5d 0x9dc3f981770f6d 0x1bc164882485b3) (w 0x1fc43ea8171151a 0x15c160430d908a 0xce60848ad28647 0xe8c0e88035082e)) (q (w 0xb9404f86710c6e 0x4b410c82e105ba 0x27e2478653081a 0x7461988ac1043d) (w 0x74416ec31715ed 0x4ac06a84c907ae 0x20c04f800f01a6 0x67c04282c90107)))) (q (q (q (w 0x255420981990342 0x132c247865312f6 0x20a04fc16309a2 0x2554042848f0826) (w 0x132c4bd8b650ca6 0x20e164816309a2 0x356052828515bd 0x28442ad88f50581)) (q (w 0x132402883d701aa 0x4a419a810702d6 0xd9206ac48f0826 0x49c46e85d50662) (w 0x354041831916e2 0x14cc0b184d112f6 0x3562c78a8c8107 0x2122041c09f0105))) (q (q (w 0x1b2a04fc847016e 0x2a3200fc8bb003e 0x162c54641278b0a 0x1efc41888b300d2) (w 0x19c431b801f002e 0x68416583610592 0x4ae329808302de 0x18dc33882eb1665)) (q (w 0x1743528a4b1166 0x191454687970f1e 0xb964aa884910ee 0x1efa1a2c58b0279) (w 0x125c172817f18be 0x1c32988bb068a 0x20c40ab82cb1176 0x20c3ef80830592))))))) (q (q (q (q (q (q (w 0x2a6a095c0170256 0xb244188ab3068a 0x27c2e180b71166 0x18dc4f2801f12aa) (w 0x194c5ba83190ce2 0x1a84041812b16e2 0x194c041812b16ea 0x24345138370803f)) (q (w 0x2f641d38ba5098a 0x7c24484cb0f92 0x22cc63c88ba8107 0xb2c04188491062) (w 0x22b463c88a48107 0xb2c041882f108e 0x2b1a041c0170586 0x10cc3398a59062e))) (q (q (w 0x4ae23483910bb2 0x13440958b451155 0x5bc54642e5803e 0x1040e888a6868b) (w 0x185408889b301e2 0xc5c1848c47048e 0x19cc32a87dd05d6 0x1764336897f16e2)) (q (w 0x25dc1a282691156 0x1e5c3c686c30d4a 0x22442c7806f0c8a 0x21cc31b801f05ca) (w 0x22b2020c847105e 0x55c45080410596 0x10604180170586 0x12242658bd915d9)))) (q (q (q (w 0x2ee45df41d19176 0x12242658bd903b6 0x2a340b7826885cb 0x3214449858f00de) (w 0xb9416581d11062 0x188c312898683a3 0x22e42ec866d0ce6 0x10417281d1187a)) (q (w 0x7c16180830c6e 0x2a8a020c2c9002e 0x2e440a408386fe 0x224c45a88b30c6e) (w 0x19145d585850b16 0x2dc41886c10f2a 0x22cc1478bde8173 0x7020e8c57b0b16))) (q (q (w 0x2bfc14241c1851e 0x11dc0e0434586be 0x1a43df806f1126 0x22ec16180b9022a) (w 0x2dc16488310596 0x26e432241c18082 0x70463a88b286c3 0x1efc449847703a2)) (q (w 0x2e408a806900de 0xb2441882cb1176 0x10405b82c31092 0x1a9428889b88173) (w 0x30b44ac41c18f2e 0xd141b282eb0747 0x7040d78b350c6e 0x1efc0b786450f1e))))) (q (q (q (q (w 0x7420e0c0b702fe 0xb2c45d81c108f6 0x5c43df87fd066a 0x20c45b887df02fe) (w 0x2dc16188490592 0x22ca05cc0b90082 0x7462c581c18b9a 0x20c43c78ab30381)) (q (w 0x170c16188490592 0x191402080b70172 0x2dc164883103a2 0x22ea05cc0b90082) (w 0x2dc05c81c18596 0xccc56540b98082 0xcce2688a6e83a3 0x201c468817717f9))) (q (q (w 0x744317863712a2 0xa620e8c33500d2 0xa6652588d112ca 0x12741a2c3790da9) (w 0x259414c83a78c2e 0x214c52588d1125e 0xa6602082cb0586 0x19c42248a1117d1)) (q (w 0x1fa418c853302d6 0x5dc0bf80f1100e 0x1af408a811102de 0x1f2c0e880690532) (w 0x1e4c08842998596 0x6dc52586bd0dbe 0x188431b895111a2 0x1f2c03481d10532)))) (q (q (q (w 0x68429941d18596 0xb2c0e8801f0886 0x84619a821083a3 0xb2c16481d11075) (w 0xa661b1867283a3 0x134429b83ab0b7e 0x235c44e8afd0792 0x15ec46885810b1a)) (q (w 0xd8c31b831286c7 0xdd2189c57b1076 0xccc1e58bb907fa 0xcce268845f0786) (w 0x125c00f831303a1 0x2e416582c90082 0x1f0c108880083a3 0x2a340b7817f02e2))) (q (q (w 0x5c644b806f0fc6 0x21143e8819916a9 0x1e54525872b061a 0x1042cb82c30f1e) (w 0x165c32282c903a2 0x14ca108c2c903a2 0x5bc0bf87c308e2 0x1f8c4f4806f151a)) (q (w 0x165c00f8211112e 0x2662189c2c903a2 0x23a4339849d0b86 0x206c3c782eb125e) (w 0x20b441a837f0c8a 0xc4a1b1c597104a 0x2e41b1821102e2 0xb0c0e885970082)))))) (q (q (q (q (q (w 0x259c4f441718592 0xc640cf801f04d2 0x292c051421182e2 0x84454d892f11d2) (w 0x7442cb804106c6 0x2dc42e182c90586 0x41c59340a382e2 0xcc40768045029a)) (q (w 0x125c00f8013001a 0x67c02082c30172 0x19545b885db0bb2 0x3b631b83190ce2) (w 0x53c0a680290139 0x11142648107164e 0x1954076853308ca 0x19c42ec85db0c4a))) (q (q (w 0x7c18c8b71033e 0x20b2014c6370172 0x1b3a04ec9d5145a 0x206c3cb83790d4a) (w 0xc5c2a6857b0c8a 0x173431b867305d6 0xb2405182c303a2 0x33c18440418082)) (q (w 0x41c0b480451216 0x163c1868199066a 0xa40208825108a 0x74405c82cb003e) (w 0xa616480a30586 0x1ec40388a990309 0x7c161812b0083 0x74401480b90592)))) (q (q (q (w 0x1ed2022c1a102de 0x28e54c87c318ea 0xf2441b853b1585 0x187c5cf40cf875a) (w 0x33c26483f70c4a 0x3cc4bb86990db6 0x16402d806301e2 0x19145468a9d0f1a)) (q (w 0x20a441a89f30f66 0x10423482c30146 0xd340b781a1008a 0xa426882c9003e) (w 0x2ca2020c1d10172 0x1a4611404589a2 0x18e1ba84c080b7 0x44009800d121a))) (q (q (w 0x7c0208a37008a 0x10605c802909a2 0x288c1b8890d0355 0x13440088013001a) (w 0x174c14c8c1e808b 0x161402280a3946e 0x1c2022c57b09a2 0x15ec19980450146)) (q (w 0x13440e882c9003e 0x7e02080b90052 0x20c445d858b1165 0x22e405b88aa8053) (w 0x11623787828083 0x19b2051c1991289 0xf6205cc9a312ae 0xf3c2b840cf897e))))) (q (q (q (q (w 0x68406240ed8be2 0xf0402b87168257 0xe400e836c80af 0x43c08a84a10936) (w 0xec01e856682e3 0x18a01dc3e30226 0x2d4c260406386e6 0x155a0c2c4d30c92)) (q (w 0x1b8410041ab8b26 0x30c20e8c27300da 0x1da40d98c430a9e 0x15fc29d86dd0df2) (w 0xa664ed8a188423 0x121a186c2cd105d 0x29842208617183a 0x19d44bb8a19097a))) (q (q (w 0x6dc3b981d90422 0xbe4166882f00de 0x15fc29d88a910e6 0x229447888af076a) (w 0xc4e165885c83b3 0x13bc12841d983b2 0x19d44bb837d14c2 0x1af435d843911d2)) (q (w 0x1574476811313a2 0xc5e1da857f0a76 0x1dca0ecc1d91265 0x211c166882f00de) (w 0x19ec5f482c703aa 0x3c407c87fb0692 0x2a2a0ecc8a503b2 0x182a199c9290c46)))) (q (q (q (w 0x16642f2847b0512 0xbe40bc81d10f7a 0xcac19b84b510ba 0x14643fd81b70b1a) (w 0xcce00b88af0666 0x24ca1b1c0cd0215 0x229c166882f0666 0x100a0ecc8a503b2)) (q (w 0x12c41ee85990cbe 0x260433c4333914e 0x3c41088be912ee 0x5c457831705f2) (w 0xd24165885d0316 0x23bc3b987fb03aa 0xb1c423830d00de 0x7644518333076a))) (q (q (w 0x76645288a910e6 0x259433a890914c1 0x84608b86bd0d76 0xc3664b86131851) (w 0x1a52199c0171091 0x1684318855716de 0xf263188b508757 0xf921e5c6830eb1)) (q (w 0x120c24d43d98762 0xff61eb84c887cb 0x19ec33e86250bd6 0x103622283d68807) (w 0x2a92220c71d0711 0xcdc33e4443830e 0x152a224c3d70896 0x117e175861312e6)))))))) (q (q (q (q (q (q (q (w 0x1302065c1070195 0x1904252448789a6 0x13be31984a4898b 0x195c32c87370ae1) (w 0x29242f2859d0c46 0x144600b88e089e7 0x241a2a6c47b1849 0x153e497896512fa)) (q (w 0x14ec1268a9106ad 0x1e344bb87970e2a 0x1d603a80c0849b 0x30fa060c3011109) (w 0x8022adc06700be 0xf3c21e420193ba 0x164e0c08c72887b 0x165e0c582f91641))) (q (q (w 0x87a2cfc5a11341 0x112c26345bf8542 0x1bc4ee89f68bb3 0x18861e784c08bb7) (w 0x2c6232ac53b1271 0x1ac546465f8c82 0x1a6618082b08ce3 0x1a3232fc48d0cbd)) (q (w 0xe2438c8697052e 0xe262c78c36852f 0x52e0a5832502a5 0x1952192c41d0719) (w 0x117c24e438d836e 0x117e49788e912b2 0x6ae318853f0355 0x1386308861709c1)))) (q (q (q (w 0x17403784250715 0x45409d84a10192 0x1a8c3a3810f150a 0x3441b944258d82) (w 0x61433e40d1805e 0x18945d684c30576 0x1e0a0c2c64709a6 0xaec2ec8bcb177a)) (q (w 0x134c0c2867b0cee 0x186c30f8c1a830b 0x134c0c285d99732 0x2362eb808c830b) (w 0x191e2e785a50c19 0xf0e48683c30019 0x15e2057c263015d 0x16844d546559462))) (q (q (w 0x1a8603788f88d2f 0x2472367c261043d 0xd1c42a8651128e 0x3a21a3c85512be) (w 0x118c02246d58012 0x2eb42b68486808b 0x18c45c7456d8c4a 0x1b3a36ec4d30db7)) (q (w 0xb6c306860b0482 0x1b8626585308d9f 0x1ed239bc3b907d1 0x1e4e0b781a11532) (w 0xd923d8c33b1639 0xc41d44875860e 0x23b626a8b1a910b 0x53247ac2cb10a5))))) (q (q (q (q (w 0x29ca47cc121060e 0x1a0447a4909875a 0x212c3c985bc9217 0x195c2f587831216) (w 0xcdc515896f0cfa 0x23d44278585069a 0x11ac59747839922 0x9f418484188f27)) (q (w 0x242e2e787328833 0x24365128bc107ad 0x2ba48ec1070991 0x17c34940af889e) (w 0x6440b4444f80ce 0x15c1ea4169820e 0xec40c649338782 0x23dc26043b98772))) (q (q (w 0x3e41a487f09273 0x111c2228938927f 0x251e2678aee888f 0x2e42399c5d10e65) (w 0x25c219447788ee 0x2d8442540978726 0xd1c42986870666 0x2dfa199c7210cba)) (q (w 0x164421e4721851e 0x32e0c780ca887b 0x12ce03b83c70965 0xe5424680dd0959) (w 0x3341b949518c7a 0x251e4a38b9503f2 0x30a36ac00f0da9 0x284061495588e6)))) (q (q (q (w 0xa1418389c28187 0xe8455b427b84f6 0x195c09242858c7a 0x30f42e7843292af) (w 0x2d3c4a38b0e92d3 0x256a4a3c489099e 0x262c4cd494f929e 0x1d7c49787630d4a)) (q (w 0x25dc1f18bf092df 0x1e341268a9d0d4a 0x5bc17586450f2e 0x11bc2e985330ce6) (w 0x1ad445588a51296 0x2b740038b2b0dee 0x1a1c45788a30ca2 0x93643988a90d06))) (q (q (w 0x14ec548803b0f35 0xb421783a48077 0x19dc32c8b7c805b 0x10dc25b43e38c16) (w 0xb6c1198258885f 0x1d6236807484b3 0x4841608a1102c9 0x27408842db8542)) (q (w 0x9462ae8250813b 0x3ce07980f70d25 0xa7a1e6c3cd0459 0x984160429f857a) (w 0xf5221bc1e71466 0x112c236c01314ba 0x3c31f853f0aea 0x4a25bc4930922)))))) (q (q (q (q (q (w 0x10b41d286f797d6 0xba415985570aa6 0x1894005863f0a7e 0x2e2498491091a) (w 0x2c15c84b70ae5 0x404236400b8a7e 0x15d42b982c10896 0x18b4171865b001e)) (q (w 0x18fc29f829b0016 0x154c21686f68567 0x37c15a86190aae 0x283432d82b3053e) (w 0xa6c29f800b0c5a 0x2cdc10f400b8c7e 0x2c31f853f03ce 0x87c15a8bda853f))) (q (q (w 0x18fc14d80cd086e 0xada159c53f0016 0x18fc0e485530482 0xa7c15981f5056b) (w 0x2e14d853f0016 0xadc10f849514a9 0xf5430c85d10826 0x240e683990aa6)) (q (w 0x1a1445841f58c7e 0x7ac0fa8372853f 0x14fc2b985711466 0x7d62f2800b0536) (w 0xc430c83cd06e1 0x14fc0e482b50aae 0xc6005863f0536 0xace2ab89d706e1)))) (q (q (q (w 0x15c40f58373039a 0x2c31f853f0ae6 0x2e5a0fac5e503ea 0x2c15981cd06e6) (w 0x8b2159c63f0a7e 0x26245bd422d87a6 0x7342ab839f001a 0x18fc14d803106e6)) (q (w 0x14fc11682b30016 0x2e0fa82d3079e 0x2a018c48f0ed5 0x19640be400b8b22) (w 0x7360bc87ce82fb 0x7d631e8c3d0aa1 0x8b645680b71175 0x2dca159c3b70865))) (q (q (w 0x231a0f5c1eb07a2 0xe5439942b58d0a 0x2ce434942d38c7a 0x13cc41342e3950a) (w 0x1a342418c2885d3 0xf3602f80670da6 0x33a117c22f1071 0x135c49b40cf80aa)) (q (w 0x10b632b8a2a87a3 0x167a21bc4d909dd 0x168c3c9446d8c62 0x12562c3898e8927) (w 0x5a225bc2590d9d 0x188c0be4169866a 0xe362c0838c82fb 0x1aaa13dc19b04f5))))) (q (q (q (q (w 0xda414b44ef84e6 0x156e037855a852f 0xea2bac9651359 0x160c46c403b8afa) (w 0x15f4469459f913e 0x11d4550461991b2 0x52c11c81528c5b 0xacc376414b876e)) (q (w 0xa1c35742398b9e 0x196e1c8890a8567 0x4400683730781 0x15ec1e286ab8026) (w 0x8e21e2c53f0002 0xf141c8865b0c7e 0x29221e2c4f308ea 0x1384060465b8cae))) (q (q (w 0xf1632d83c489c3 0x1abe41e858511b1 0x1b3e4328585104d 0xa0c36786830d5d) (w 0x19ec25a85d11682 0x15ec05b842d0cae 0x29fa357c3c50002 0x17ac4e0839114f6)) (q (w 0x1abc2bd847507c6 0xf1446c8585107a 0x21921f1c0b70002 0x15ec3418a7f0566) (w 0xf8c1e284750002 0x8c43768070878b 0x269c5a085eb0506 0x15ec53f84750ba2)))) (q (q (q (w 0x41e286af0b0a 0x4164869e878b 0x1a0c2d443e3878a 0x2dc000861907c6) (w 0x162c41e43e3878a 0x162c43146af91a6 0x1a0c55088f3104e 0x2a82357c57b0d5e)) (q (w 0x13cc35746cf91e6 0xf1423a8001016e 0x95c2b943c587c6 0x27a21f1c623135e) (w 0x11bc58586ab0b12 0x179432d89a708c6 0xae433d44f38af6 0x9c32b820b0573))) (q (q (w 0x118c23783a5001a 0x174453d81c50c1a 0x13cc40b8a4f0506 0xf1453f80278af6) (w 0x20ba1d2c4970002 0x27a2279c8a70b0a 0x10ca355c46f08c6 0x1b4e04d86af8bae)) (q (w 0xff6007810107f9 0x21ac42e83a510bd 0x17344c88a428def 0x24c03a47338c6e) (w 0x1dae26c8b9a80eb 0x2c2a3c9c0dd176d 0x5c45a479b96d2 0x2eb41eb84869073))))))) (q (q (q (q (q (q (w 0x10ac234866d0c4a 0x10ae20484d30c5e 0x11a641c84d30a59 0x10ac243c8791445) (w 0x20e4269816308d2 0x58c5de84868857 0x11bc1348a2288d3 0x242e22f86bc890f)) (q (w 0x232c5278a1d06fe 0x194c18f884f165a 0x229c2998899090e 0x11a441c84d10996) (w 0x8dc3e2842b11ae 0xc7c00f8864863f 0x16e42e68ae0863f 0x121e2bd8a4f102e))) (q (q (w 0x14ac243816f0ce1 0x134444c82370f8a 0x10ac46b883908d2 0xc941f4431f863e) (w 0x17ec29643e987d6 0x11a626985d88857 0x2e62243c9790b6d 0x1ac3e645b98b5a)) (q (w 0x19c6166883c8bb3 0x25aa3e2c58d1841 0x2c4241ccc970c2a 0xd1a49bc069030e) (w 0x23ec495494b858e 0x63247dc47f14c2 0x238c55c8b470872 0x24bc33a8729093a)))) (q (q (q (w 0x11fc35e86bb0d7e 0x125221cc3b50b0e 0x31ba495c47f13a6 0x1fac4b8cc350c4e) (w 0x454165886d0302 0x3ec07c88090872 0x236447d80f101ea 0x19c403781ef11be)) (q (w 0x136445784d3117a 0x202423d84fc8873 0x6040bc87cd0fd6 0x13d45af4973830e) (w 0x35c50681931692 0xbac01781510296 0xac40e782910fd6 0xedc11e82af0b26))) (q (q (w 0xde40d58b3b035e 0x1af44b2892f093a 0x1a3c1a68973022a 0x7bc31884390a7e) (w 0x11fc338889f00de 0x252c15384d3117a 0x20e206bc4d9115e 0x35c4698a69036e)) (q (w 0x22f4457847f1296 0x227c33884d309b2 0x1d2430a89e281af 0x52e0db830d192e) (w 0x21540db8bf31599 0x234c2c6806f058e 0x54606b889f0ce2 0x32243e684eb0fd5))))) (q (q (q (q (w 0xb1c0a8885504e6 0x234c338889f00de 0x35c36d80d70d1e 0x25d44b540d796ae) (w 0x144c55a867a82a3 0x35c1d288e08357 0x1614164883c861b 0x232456c8ae911b2)) (q (w 0x2384000857b061a 0x10e656c88c8876f 0xeda24ecb07076d 0x174439d44f5858e) (w 0x6ac338ca7f0c46 0x6ae1db830d1192 0x20241a486710cf5 0x62c0d5899701f2))) (q (q (w 0x192427a82cb10da 0x161c469889f0c62 0x232424e88d90b02 0x15ec41e83b7061a) (w 0x21b416583b68357 0x13d64a583b6893b 0x19ea115c5e50455 0xb5c0f646718cae)) (q (w 0xa2404642d78ade 0xb5c16082a1043e 0x54427783790f9a 0x15be235883d036e) (w 0xe4434a82d70429 0x11ac2b788d30b9e 0x7c42f686711382 0x16ac1a48b690456)))) (q (q (q (w 0x3c407c8809042b 0x232423f818b132e 0x127427a81ab061a 0xe4c219422b876e) (w 0x2342eb8751046a 0x2da44e0821508d6 0x20241a48a7f0ce2 0x11fc2d5822b0a26)) (q (w 0xedc0d5830d1192 0x234a0d5c49d09ea 0x12c426f814b0a5e 0x13d41db830d092e) (w 0x8560d5889f107a 0x19d44bb88e504a1 0x1df43b484f909fe 0x168446c88d30dde))) (q (q (w 0x6ac44f82150b32 0x232423f888d09ea 0x6ae41e83b7061a 0xeda10ac7530d79) (w 0x303a0d5c1ab059a 0x120c0c6422b805e 0xc36250849b0902 0x6aa1dbc4eb0f7d)) (q (w 0x2124423809f0d0a 0x43c5f38114813f 0x90c21885ba893b 0x212c24b809e8863) (w 0x211426a84dd1226 0x27e32188f5107e 0x188c02285c10cf1 0x11654585e50cb6)))))) (q (q (q (q (q (w 0x129a1d7c3af1575 0xde424a44f5873a 0x1162cc80448a5f 0x1ed439686c30885) (w 0x2164228847b1572 0x15be427858707ba 0x286a2ccc4fd0fe1 0x166222dc7d508b6)) (q (w 0x20fc0c3845b0ade 0x2094037864311ea 0x2c9222dc347059a 0x14ca2ccc0f913be) (w 0x1fc422d87b5032e 0x211c23f856f0b32 0x190c47a883f0f12 0x2164166882500de))) (q (q (w 0x24aa22dc04507ba 0xf741668825137e 0x116c2d08045109e 0x10ae215867c8adf) (w 0x14c40b78317127e 0x21342b7884709b2 0x114427845b0b42 0x209403783471082)) (q (w 0x27c48d4045859a 0x19da022c045108a 0x614424409f8c36 0x187c2434045808a) (w 0x212c3428346830b 0x190c47a883f008a 0xd1e361805a808b 0x18a45e680251275)))) (q (q (q (w 0x121e2c78ab888b7 0x27f22b7c1991831 0x2fa433f45998122 0xf3430981be8cff) (w 0x6fe08a8c2900ce 0x1d021e6c59115d1 0x2152347c21f135e 0xcdc41f86831506)) (q (w 0x1cee0228853155a 0x24bc474806f037d 0x1e5c3c78a8d0d86 0x5e442389bf0c8a) (w 0x177c0dd88111656 0x215416a8333108a 0x214c39d88410d06 0xb41224045808a))) (q (q (w 0xb560838a808377 0x159c2f081d50cfd 0x11409b43338ac6 0x12f607c84bc826f) (w 0x20fc09b87831049 0x6040df4045808a 0x6fe03383ec826f 0x177e0358177153d)) (q (w 0x22e2226c44d1889 0x15f409e467f88de 0x138c29b413d8ca2 0x1cee45c846f1282) (w 0x11412a854f0fbd 0x170c336863b0f22 0x1c299837f0106 0x194432182690e76))))) (q (q (q (q (w 0x1e3c4748bb31126 0x1e09e88b30c8a 0x174c33982590c11 0x179450288b908de) (w 0x1c45a8c070cb6 0x1e00f885f1656 0x16f4134842d1171 0x1c45e868310be)) (q (w 0xcc41848af6800f 0x1b9421342558676 0x99c14787970f7e 0x290c1b28645166a) (w 0x16141618359008a 0x301c45a86511062 0x217c45e82c904aa 0x1c45886870d02))) (q (q (w 0xd6433788b4800f 0xcdc1648c07166a 0x2cac4598921008a 0x11d42cd86ce84ab) (w 0x109e1ae80068677 0x49a03fc47500fd 0x5bc164883100d2 0x22c400381a10f7e)) (q (w 0x49e12a88bd0d02 0x109c0938aad1169 0x10142f68350824f 0x1944022863b0bc6) (w 0x217c34188bd04ab 0xdfc4494351824e 0x1e3c59a85af12b2 0x14ac3228851096e)))) (q (q (q (w 0x22d409e8b2b1166 0x1a0c45e80071506 0x49c42f86871162 0x14b2003c35105d6) (w 0x1f7c00381630cfe 0x257c2ea8673061e 0x18e44508add14fe 0x22f434388b10d6a)) (q (w 0x1e093885f0d06 0x1a09ec2a705a1 0x217c34188bd154e 0x60c56a4007824e) (w 0xd4628188ae85a3 0x22ba202c5e1134d 0x2fe2213c8bd0356 0x20c225bcba70df6))) (q (q (w 0x1a62295c82f1356 0x4944a945e3836e 0xf1c1fa46398cae 0x19be1618044878f) (w 0x28ba33fc06917f1 0xcec1ed46cf874a 0x94204847507f2 0x229239dc3930012)) (q (w 0xa41d2882f0b16 0xa62bd873b0dda 0x1e5c18081b714c5 0x19143ee882f114a) (w 0x1cec3764741874a 0xa400387410b46 0x20bc55f88a48053 0x20c455f88b28e77))))))))) (q (q (q (q (q (q (q (q (w 0x1a7a39dc73b078a 0x8e42e1873b0676 0x11d41648029012e 0x7c5b084270726) (w 0x16c3de4029854e 0xe94367882f0ff6 0xa6014866e812f 0x135c1cb80eb07b5)) (q (w 0x2423a84090052 0x2da4006402996c2 0xb2c0148337085a 0x1f7c1d287dc8053) (w 0xe5e2d18b408727 0x2da445c83a51155 0x2f523a8c337085a 0x11dc3cb87f70d86))) (q (q (w 0x1c43b28081181a 0xdc41b9807f07ee 0x4400983030676 0x11d419b842d16d2) (w 0x1c3a884d7182a 0x1344031407f8052 0x289c5e583c28103 0x42181c4d10202)) (q (w 0x13440848bc11206 0xf0c18180808787 0x248a03fc02900fe 0x134426140818212) (w 0x20420581010922 0xc0e26b89428103 0xf0e45a83a5114d 0xfde06683030676)))) (q (q (q (w 0xcec1e184d7071d 0xfdc2058055008e 0xb0c643438f88ea 0x1efa1fbcc150606) (w 0x25c3fe883100b6 0x4ae147812a812f 0x191427983c5024d 0x157404b86c10f2a)) (q (w 0x11c09582c9012f 0x3c423a8103009a 0x49e3a08006809b 0xb0c24980450d3e) (w 0x109c04b828f0a7a 0x334164855d003e 0x13420580ff01a6 0x1361fb80f1071e))) (q (q (w 0x17b430485c30e75 0x49c0cf8365060e 0x11d419b82c3008a 0x1a7c249801f084e) (w 0x7540fd438f8926 0x1bb416088311166 0x73c2f082a10d9e 0xa1c1ad88dd012e)) (q (w 0xf0c1c78267051e 0xb241618045066e 0x49a04bc0eb009a 0x73c376869f05b6) (w 0xe3c147828711ba 0x66416180450676 0x109c1648097066a 0x25e0268409003e))))) (q (q (q (q (w 0xf440f6825f13c1 0x123416480eb0582 0xb0c07486d50546 0x25c60a8303066e) (w 0xa403f8081009a 0x205c5168a9e8053 0x293c058404d905a 0x3e4026828b0c8e)) (q (w 0x5bc0cf81a10fb6 0x11bc449853308de 0x170c55e404d8ff2 0x225c3cc86090c8a) (w 0x24cc2f288f3105a 0x102416180450592 0x14ca026c04d08de 0x11bc026807f8332))) (q (q (w 0x10b43cd404d8052 0xa402683370103 0x25e2168b0a809b 0x1884093c44903b5) (w 0x12242658b93012e 0xa402684cb177a 0xcdc2de8080809b 0x29b2040c029033e)) (q (w 0x303440e878f0c2e 0x29fc55680271132 0x7c44f8301066e 0xb24337882d1122) (w 0xa402680810fb6 0x13613f8308803f 0x64413e88f911b9 0x117439785c88103)))) (q (q (q (w 0x14143ee4097883e 0x5c45841db8a02 0x97e1768af083f7 0x58a13ec5f30d1d) (w 0x35c464427f89a6 0x7660ec88908547 0xb0e2f883cf1271 0x216a176c4710a6d)) (q (w 0xc0e431885d0296 0xc263ed814b0fc5 0x1121c7c14b11a5 0xb1c02243c590d2) (w 0x64c2de800c87a3 0x76445043f7932a 0x1026185815283b3 0x22ba20fc6851229))) (q (q (w 0x324c44b44498296 0x13ce4e387f288bb 0x20ba27ac4f50019 0xdd229ec82d06fe) (w 0x2b4441e45f1801a 0x67417645f3904e 0x2184269885e85db 0x1a3e342883c8c8f)) (q (w 0x227a2f8c0110be1 0x227a34fc42709aa 0x2e9a34fc69f09b6 0x15b433e46cf9526) (w 0x6122b6c4d30cf6 0x61630d85b703ba 0x6aa0eec1810f59 0x2dda2dbc0b71436)))))) (q (q (q (q (q (w 0xd2461a83330c36 0x3c407c89770fde 0x3043a5873f0c2a 0xa8c23f850b1436) (w 0x20dc1da851b016e 0x25c43f7472f960e 0x1cee58380f101f2 0x1d3c36184eb0139)) (q (w 0x1cbc3e9873b0976 0x20dc1da83dd08fe 0x5e4413472f960e 0x43c52982cb0fde) (w 0x1d3c36183dd013a 0xed423f873b0976 0x2e6204ecb07106e 0x61658384d3030a))) (q (q (w 0x14c239dcc610c91 0x2f0a3a0c34d13e6 0x205a3a8c19b051e 0x20f23a9c57b15d2) (w 0xb2c41d86810dd6 0x1df646e8a768ed3 0x12ae30d86250955 0x20aa3c1c0f90bbd)) (q (w 0x2ab441b8533076a 0x1e0c3f789f3067a 0xd3432287950e56 0x20ec41984cb1062) (w 0x1da44ea87b30596 0xb2c41d875301fa 0x1e6641687691066 0x15363b4854d1065)))) (q (q (q (w 0x1d0441887530f05 0x20cc3cc854d0f66 0xb2c41d882d0ed2 0x205c2f2821a8ea7) (w 0x3c414385df0af6 0x28fc24484c11086 0x15343d9842d0ea6 0xb2c41d87990e82)) (q (w 0x153641687691066 0x20b403581771519 0xb2c41d8843004e 0x9e3b488330a9a) (w 0x20cc01380fd0f65 0x16f403840278ed2 0x27cc19e8c830ce2 0x20cc1a680270fde))) (q (q (w 0xe9441740278ed2 0x20ec014802681fb 0x9e3b488330596 0x18543098547055d) (w 0x1e3c49787970d4a 0x2fc025840c8053 0x12e226809113f2 0x137426b80fd1075)) (q (w 0x10362cd862c81fb 0x1122a3c0e50089 0x61431a88310e5e 0x20cc48d882d0c92) (w 0x153639783d0830b 0xeb447b85e11221 0x1dd415d84c70986 0x15b41e882f912b2))))) (q (q (q (q (w 0x20d41bf854d1062 0x20bc0c2857b0b42 0x246c4168b07106e 0xb2c41386851066) (w 0x28fc15d856c830b 0x20bc258852b1926 0x14ae4ac86bc898f 0x23c40c2c1851079)) (q (w 0x131e26984c7092e 0x61641880170309 0x2752215c3490855 0x84418b87d3033a) (w 0x11421587ef01f2 0x16840b78835058e 0x20b40c287890a62 0x2c1c41b88291236))) (q (q (w 0x209c4188017107a 0x65c06341858596 0x164043828908f6 0x4ec1a5880f0f66) (w 0x1b343f78a1d022a 0x1d2c3a480f90d86 0x17cc0c0850b1436 0x20b4417809d0fa6)) (q (w 0x20f40c280fd09b2 0x2c1c41b8831002e 0x21e26382cb104e 0x58c56e8bbd00e1) (w 0x21c41d8683107a 0x9e013882680e3 0x14f422f407180e2 0x2cac1bd8835008a)))) (q (q (q (w 0x19143c78651105e 0x257c13085e5102e 0x1c426584d10f22 0x9a038c0871076) (w 0x1c4418409d8d06 0x20ec04e883d002e 0x1a1c0134071810e 0x20ea013c0711066)) (q (w 0x209c347802711e2 0x20cc013883b0596 0x394204402780e2 0x21e30d899080e3) (w 0x11204ec3490ce1 0x71c02240e58636 0x61615b804481fb 0x3a20a4c1490089))) (q (q (w 0x38402240e9854e 0x37e06f804481c3 0x112073c0e70089 0x18ec02241c78c6a) (w 0xade32080448423 0x112163c63f0089 0xa6c02242c5858a 0x7260e480448537)) (q (w 0x74a0e7c2a7039d 0xa9c18841d3854e 0xc6e4e280448623 0x112185c30b0089) (w 0x247c022431d863a 0xdee48280448697 0x112204c2a71799 0xa9c04243438686))))))) (q (q (q (q (q (q (w 0xa7614e8044810b 0x1121ccc3990089 0xa9c1d5442b8b62 0x117e1538c868757) (w 0x1e82262c4c50089 0x197c02244c7854e 0x2e00580448a7b 0x1b5211cc2a70471)) (q (w 0xa9c22d454d854e 0x1160388044854f 0x1c61c3897d103d 0xac222dc0071175) (w 0x1ac5fc456d8362 0x173431186948b63 0x29aa2efc5a11486 0x1fa22b9c5731426))) (q (q (w 0x81c43545f3833e 0x18d65b1895c8c5b 0x18ee24484cd14dd 0x1f2231fc1930b79) (w 0x295c3398bd91742 0x2de05b81aa8c83 0x12fc1e78bbd14e1 0x19f415f86230af2)) (q (w 0x6ae2f2865b1492 0x179a1c9c3930fd1 0x1ac225fc965125e 0x126a045c08b0d26) (w 0x1a943a387a70c1e 0x168c2a845e78e02 0x1812307c3910b9e 0x19f212cc9eb04b2)))) (q (q (q (w 0x1c0e0465f8662 0x90c01a41c190be 0x182a01ac1cb0ab2 0x3a205ec535017a) (w 0x129c314848d1812 0x168c1ca863d094a 0x1dc5d480108a6b 0x122c20483750c1e)) (q (w 0x12944ff87930c52 0x14d42d183950c7a 0xdd423084b2894b 0xe5424685f10812) (w 0x11841e344b38b46 0xdd426243c78022 0x14d61ca84a50a7a 0xf1e1e3846b18b9))) (q (q (w 0xdee1cc862906f5 0xdec1ca83c70a69 0x13121bdc5a3094a 0xdec2458395094a) (w 0x20cc35b825c86f7 0x270212ec7e10f82 0x11843408ad9085a 0x5c003439988d6)) (q (w 0xdec2668399078f 0x29c427987d68733 0x123424585f0894b 0x1a0c4218860898b) (w 0x7ec464839514f6 0x135c1cc84f3899a 0x5dc3ff453586f6 0x9745468c490a7b))))) (q (q (q (q (w 0x1adc3e0883300d2 0x11e446283f10782 0x135c23584610732 0x13ca12ec53506f6) (w 0x21821ccc37b09ae 0x17ac3418bc506b6 0xfe4225895a86b7 0x183c2f8803507e3)) (q (w 0x122c2518409054e 0x18f43128629091a 0xe6412e85a3072a 0xacc0e7403586f6) (w 0x1a643f08c0f01c6 0x230460687970d4a 0x2184419825d0b46 0x232401a83990d06))) (q (q (w 0x135c0d784cd03f6 0x8ac0e742a786f6 0xd41cc82a705a6 0x174425a8670806b) (w 0xd42d183950aaa 0x12402382c08457 0x17ac4ad404787f2 0x188c2e8822b118a)) (q (w 0xd4376893b0aaa 0xdec26b85a3072a 0x12602a8322806b 0x7ec464866f16b5) (w 0xd41bd84d7099a 0x17440e48554806b 0xa9e2f58a448457 0xf1a159c48b0965)))) (q (q (q (w 0xc8e56c837b099a 0x27021ccc6810069 0x2cac1cc8b690ce2 0x4a44a743998692) (w 0x1e02094c65709ee 0x1bb411c86e9019a 0xe5431e83990c1e 0x3211cc34904ba)) (q (w 0xbc376893b054e 0x128c2d181290472 0x1552094c34906f6 0x168c1ca85d10e86) (w 0x4a6094823984ba 0xfe2023c049008d 0x78403b826500a2 0x87c0e785ed04f2))) (q (q (w 0x11c31582a11276 0x12d412e85a3072a 0x34416040778472 0x73c104820307f2) (w 0x12d412e85a3072a 0x4a403b83630472 0xf6a068c37b099a 0x2c740f641e1854e)) (q (w 0xb040f083f9040a 0x34449d86230c56 0x168c1ca807706c6 0x4a412e837b099a) (w 0xfe203bc239096a 0xbc011893b03c2 0x168c1ca80770012 0x12d412e837b099a)))))) (q (q (q (q (q (w 0x14fc13e402f8472 0x168c31e8239005e 0xfc2017c37b0946 0x131415985d1004a) (w 0x24ec2a8860f0c4a 0x18f40178afb181e 0x9612e85a3072a 0xd4012866f0645)) (q (w 0xe541158842804b 0x125c1ee841f0b46 0x136c01284d7118e 0xf7420f402f86f6) (w 0x136c01288c7092e 0x21aa01ac37b09ae 0xbc28840778cde 0x133426d80251176))) (q (q (w 0x5c45d402f86f6 0x22ec01a851081a3 0xdec26684db004a 0x23f2094c2c9006b) (w 0x644403851301f2 0x259433a82af06ca 0x1f2c4b186bd0d76 0x20ec19b804708f2)) (q (w 0x8c426389511116 0x73c2e885510c56 0x18f41ca85a30252 0x22ec01781af006a) (w 0x9426b88c7099a 0xb020f0c37b09b6 0x7842a6845f03da 0x17442a8862b066e)))) (q (q (q (w 0x73c607821705a6 0xe542d180350812 0x4a6094802f0c7a 0xd409481cb1085) (w 0x19e42fc80468253 0x14942f682d6808f 0x78606683310cf2 0x3a4011820f07f1)) (q (w 0xcc402340238a9a 0x78401180e31116 0x17e419886788047 0x188c2ca84cd0046) (w 0x2bec2aa85d10c56 0xe542d181291276 0x941bd84db005e 0x231c24b83dd083e))) (q (q (w 0x9413888e109ae 0xe54094837b09b6 0x26ca011c0350592 0x30c4157402583ae) (w 0x3f40c2402f83e6 0x54a023c0e5006b 0x26e207ec08f01c2 0x36e3cb86a501b6)) (q (w 0x241a094c4d31219 0x104c0944153874e 0x10740b84129960e 0x8a43c841718942) (w 0x7ce33484a083c3 0x352101c6b1045d 0xb3c01340d580de 0x288a104c14b040b))))) (q (q (q (q (w 0x1102114c7a9160e 0xb1401342398d36 0x20e2bf808284bb 0x76e0ed83510fd5) (w 0x1e3a032c0651641 0xa2c0134271897e 0xa2e340876684fb 0x1f12150c5ad004d)) (q (w 0x26c2153c1b7130a 0xf042f2893311e6 0x52c01342b38b22 0xb4e1438244859f) (w 0xb5e3f5811710d9 0x5ac10b80a103d9 0x2552191c3490196 0x11602280a504ae))) (q (q (w 0x17d403d84e509e9 0x31240478a3b017e 0x394510408f814a 0xb14052804e817f) (w 0x1f3c24c834902d6 0x5e40b7829b03ba 0x8dc13b404f8302 0xa6c0278c6f04af)) (q (w 0x114451404f858a 0x22c435b80930002 0xb1419188c7118a 0x2f7408e83d11826) (w 0x1f843e087ff0692 0x61c0b7829b009e 0x1160c081790316 0xf440708343011d)))) (q (q (q (w 0xa741858034809f 0x445182b7009e 0xaf41e888c70d6e 0x22c40d180e10536) (w 0x1f043ff82c5020e 0x294c3c340358fc2 0x18fc338800c809f 0x40c07f804f16d2)) (q (w 0x60402280350692 0x5bc0c3818b02f2 0x604022803504ae 0x5bc0c3818b02f2) (w 0x77452987ce809f 0x6040228035009e 0x5bc0c3818b02f2 0x1aba022c519006b))) (q (q (w 0x1952027c09b08de 0x1794085805300aa 0xc2a02ac045006a 0xaec0a6808f9626) (w 0x5bc02a80cd01a6 0x6040e64055806a 0x1560228055019b 0x2fc25a808f01f9)) (q (w 0x5e43fb827701c2 0x1540808109019a 0x11601a816f008a 0x1560c581790ffd) (w 0x23e01a85190199 0xd428c8b6504ed 0x3f43b340bf82de 0x62c3e080910292)))))))) (q (q (q (q (q (q (w 0x1e2c14e830b030e 0x2fc02a834918ee 0x1140b7829b011e 0xe943de4035806a) (w 0x201a022c7bf0f96 0x6043f4408f82f2 0x3362d28bd2817f 0x1d72010c6370041)) (q (w 0x1a1c44540d38dd6 0x3fe00b875c81fb 0xdd407e84cf17ad 0x34c3ac87c90ece) (w 0x3fc3b0875d06e2 0x3f62d7802681a7 0x1d6207fc2c9004d 0x292c01386870592))) (q (q (w 0x1d9c2be86450f1e 0x222c5588c8f0eca 0x2c2c01087e70e72 0xdd41b9837106ee) (w 0x102c3ae84170082 0x1ce2010c0d30822 0xd644a482c9059e 0x1d543ae86870eb2)) (q (w 0x1ce2081c02101a6 0x163c2c48027019a 0x52085c37106ee 0x2a740b781811556) (w 0x13243c880f10bda 0x105c020837506e6 0x42c06984110816 0x1d9c37587590042)))) (q (q (q (w 0x43a081c75d0206 0x42e0c5837f1216 0x1d9c08580f10991 0x52c2bf80270b72) (w 0x18bc114837506e6 0x105c02081030f52 0x84208840b0eba 0xeaa020c0d30eaa)) (q (w 0x8243ac40cd819a 0x1ea406687390082 0xdc41bb80210206 0x1d7420b80d30eaa) (w 0x1d2010c4110816 0x240405b4041831e 0x33607184f480eb 0x1d42069c47b0255))) (q (q (w 0x12441fe410388e6 0x4762d98ae28217 0xc12095c33f05b5 0x11ec05e41498afa) (w 0x5361408026817b 0x9a0d1c283004d 0x169401341c38386 0x7762ce8026839b)) (q (w 0x9a104c2cd004d 0x9e40134257851a 0x1e603c802684ef 0x9a039c073004d) (w 0x79401341e383c6 0x7160e2802683cb 0x9a03ec07d004d 0x7bc0f640278416))))) (q (q (q (q (w 0x73e0f781ce83db 0x4f20e9c1ef03a5 0x8412a413d83de 0x19bc3ac40218eba) (w 0x82e340802083df 0x1b0c51c4279918a 0x1cf444586450f2e 0x16841ba83730992)) (q (w 0xa062bd85a3039a 0x222c141c6830041 0x6a626881a8851b 0x1d9214ec73d1822) (w 0x1a143ac42bd8782 0xb2626a83c8858b 0x84162c2050589 0xb3e3428020859b))) (q (q (w 0x2e6416dc6831115 0xb1c01082cf0ece 0x73a167c1ef0502 0x1a542ab8305847a) (w 0xec4631430b8c62 0x7f44dc850709f6 0x1d5455c82ab186e 0x15540fa8451035e)) (q (w 0x88414385d10c1a 0x104420b83670e6a 0x1e5c35286e500de 0x222c60687950e56) (w 0x841bb83710616 0x7f614082cf14fe 0xaae2ab83050aa1 0x222c01081fd0795)))) (q (q (q (w 0xdc414082cf0616 0x7f61b982bd06ee 0x8434082c51115 0x7145e842bd83fa) (w 0xb3e140837114fe 0xa74167858f03f9 0x102c1b9802106e2 0x7f61408411082e)) (q (w 0x8415e85870589 0x105c36e88c50452 0xb2439e840b0822 0x9e20fec1fd1116) (w 0x102c20884170352 0xdc41b9873d01fa 0x8a610587668353 0x1d6434284690ecd))) (q (q (w 0x1cf401082cb0b56 0x9e4322888a84f3 0x1c2a13cc9650f1e 0xb2c445864501b6) (w 0x9e415882f90eb2 0x842c081b70296 0xa062d0830a84f3 0x9e414ec1fd0e71)) (q (w 0x52c558873c84f3 0xa7413c876506ee 0x1ce42c481a884f3 0x9e40fe8645053b) (w 0x20c0f98c4c857b 0x20e474892f06fe 0x36c2a481f31035 0x6a206dc78f125e)))))) (q (q (q (q (q (w 0x23a406d854b06fe 0xa7415e878f0052 0x7f439c82790042 0x1d9c26980628053) (w 0x222c13c8063859a 0x26ac3aa40298052 0xb2c3ac40db8052 0x16ac39e806f0b2e)) (q (w 0xa0439c81b701b6 0x8421b876700c6 0x1d54244837706e2 0x82c44540638052) (w 0x18c14640db80c6 0x2ec422f84aa80c7 0x12241b884c31492 0x1d6401487550996))) (q (q (w 0x6a606d876700c6 0x1d640d48a57024d 0x1d5406d876700c6 0x3a425340298052) (w 0x2e1a031c3711762 0x2b9461887030c9a 0x14ec392874d10e2 0xa9c13783b50ee6)) (q (w 0x1cf439c806f0aea 0x324c2bd85a10542 0x10dc3b2847d0c92 0x1cd41b38b070c66) (w 0x8417c80290ec2 0xb6c1b880630eb2 0x18e01080630eb2 0x36e15881b701fd)))) (q (q (q (w 0xd941338c3304f9 0x1b942c480db05d6 0x156206dc3350d4a 0xa1c15581cf0c02) (w 0x17fc03f40e984fa 0xac40d785570ab2 0x18f4074836505d6 0x1a9419a80db0e72)) (q (w 0x1d640cc837706e2 0x1cf426c888b0506 0x1d9206dc06309ae 0x19142c1833d155a) (w 0xa0c3ac80db0f2e 0x135c39e84d91116 0xacc39c40db80c6 0x19142c185890eca))) (q (q (w 0x16ea074c0290e7a 0x2443058609039a 0x11ec06980c7015e 0x1bc3c3810304fa) (w 0x540b7817700b2 0x1b0c5ea810f0222 0x1fdc07c80e90f2e 0x1974141875901b6)) (q (w 0x1cf401487610042 0x18c26c888b09ae 0x222a031c229002b 0x1a143ac80630596) (w 0x5600a87670042 0x1d8401083a50515 0x18e00a87550052 0x13741ff8be30179))))) (q (q (q (q (w 0x13bc3b3878708ea 0xb2c2d587590d0a 0x52c0db85810e7a 0x8243b282810e72) (w 0x1d54031888b160e 0xdc40108029002a 0x222c1e8801586ee 0xcf455684028053)) (q (w 0x8434181ee80c7 0x1e12010c029002a 0x9440a4848518da 0x19d449683b512ee) (w 0x35c56a88e08053 0x157430c8c52815f 0x12c4213889f0046 0x7940ee8026817b))) (q (q (w 0x35e30b85ca81a7 0x2a343f583e10a9d 0x1f343c7816f033a 0x19143cb86c3143a) (w 0x1d7424884c881b7 0x1ce03980791512 0x1e62328a731381 0xa5402f86d91585)) (q (w 0x6044838a8d0c2a 0x1b0c446886d05ae 0x1e344bb87970d4a 0x10e202fc1330c8a) (w 0x1ac3e680ff046e 0x11c403c40e9951a 0x2440258073018e 0x232408380cb029a)))) (q (q (q (w 0x5bc0bc818b1012 0x109c02f87eb01d2 0x1f341ee855d092e 0x1e5c361886d143a) (w 0x384023404b8c8a 0x127a023c6270c36 0x7400c82a90c2e 0x6b446d40198036)) (q (w 0x68c13b821e8037 0x22ec1da84bc803b 0x38c256405f913a 0x21e2039c489073a) (w 0xe6c2aa407989a6 0x178432f40cb8b9e 0x3861da80f91432 0xa061c27b0185))) (q (q (w 0xac0e740e981c6 0x40e2ac84330476 0x8e2093c46f0b9e 0x4ce2c58389158a) (w 0x4420a4c295055d 0x13a201ec03d0086 0x18e451240438d06 0x3244430414d96c6)) (q (w 0x17f44e541998d06 0x157c2b083328353 0x7ce36d88be83df 0x117a0fec5e112b5) (w 0xe84193420b969a 0x6dc5bc86ee8453 0x8ee1798af08473 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,1116980128896811128),(2,1387164214929825837),(3,14362288214),(5,15504023604),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,80273342496821),(11,2072663),(12,227806659116024778670930468869),(13,8053940288),(14,12483698728),(15,123708011126856),(16,9798992004),(17,15369674953),(18,51177428028172845766521490408034508806),(19,8560081975006121230376),(20,68623849709004500470598734502997540868),(22,116561655931021),(23,51177428028172845508226540979454287876),(24,9335151503865624060082),(26,4362502177),(29,32704221404321027032063902597648055912538197606404),(30,18791063559),(31,4612068869477771747350),(32,7564070381167729320071),(33,1008875044128686120),(34,9150598488138068394000),(35,1130498624762978356),(36,109414159106183),(37,343036529843523212930217212362301741899816),(38,626460531142316860569103245448),(39,1013422629254963357),(42,123155906043937),(43,15504023687),(45,1261030437732663313),(47,846825948168123464490605592607),(49,7933000777734124912774),(50,2213848002167801380869),(56,12545173134338767101957),(57,9002979499001892806789),(58,186923486994517),(59,136347495432244),(60,136904298913999),(62,110510113595432),(63,123709018349727),(64,869292045533159572),(65,126035128844769811512238133),(66,116558702747701),(67,1130533264211607716),(69,188186834870795995242748231684),(70,1044947826982125741),(71,1116979577060073505),(75,32946918298147842523758608),(78,1794207),(79,2007278),(81,1013428127148810399),(87,76170628229058340602585120),(88,544992735355199517),(91,8322211925),(92,9335115469570778382486),(94,623959260964815701985058160671),(95,1116978477548445729),(96,4612068869479248314397),(97,515041392917188862464918388871),(100,1531274456545288211),(101,1044961021927202980),(102,8043753310768690602117),(103,1035947224730230935),(104,139104865665144),(105,1040428281952796712),(106,66525352763424),(107,841829452995819733505047314436),(109,343042013659462413821512085384444569460789),(111,117107988783156),(112,1022596809466668905272376369183),(114,103915459944500),(115,117107988668468),(116,74961259845241071650119800),(117,127007351972033),(118,1044962122311327951),(119,15385147564608570695757),(121,1787965338030366724),(126,15638011944),(127,1581096),(129,4949492320208892321053154258362409),(133,1035946125621264531),(139,153935990202390),(142,32946918338680239438708780),(146,137453651599507),(147,604183958513380255616995860521),(148,1121520016971981000),(149,62266579513100331960680592),(153,3300675002831329316542614590340697375956418566),(154,106115624312989),(155,32522202938429873100096173426273447123889749819421),(158,136352327180329),(159,12953313437),(160,8458012418422933938069032061526022),(161,544992731462770696),(164,169328347742227),(165,454910296507981865),(166,8080646800016091455645),(168,31435797935134300738854948),(169,841892323337252785723164499997),(171,876630),(172,153938003746847),(175,31435023117833410527363094),(177,139103322202328),(179,139101643276318),(180,968380033428332698),(184,841883855432555732500457570336),(186,711654512695975969),(190,1130530513351966886),(194,9002857882567748780084),(198,262470492295739760873408970758),(204,1040454667614494816),(209,11879686184),(211,6247244621162532862840330510188548),(212,14698553521),(213,8523409190180357333056),(214,16710983744),(217,89464348029149190027550728),(221,584371778990724007074964283556),(222,107605761608481293115760645),(223,12101532530700077006853),(224,14362001472),(225,95118829854760),(226,125905692565544),(227,16712114228),(228,125905692565556),(230,15638241320),(231,774709854475821097),(232,2109551357672841624852033526038545),(233,1026911433608568873),(236,9187505487084370067540),(237,1135023664799686749),(238,15638257704),(239,262470492369558262365773406226),(240,16980476061),(241,127005338427432),(242,15503515688),(245,127008761307271),(246,1035923583015108649),(247,108205871293858294746898471),(248,1949855),(249,1121519467013898336),(250,71335183677961896652873934),(252,136903627808918),(253,139103255052384),(254,16778625135),(256,31433842382078812738469896),(257,1783485376896278532),(258,16711688232),(259,153937466892319),(260,2039848),(261,604180029024783581220265173045),(262,869283245211238428),(263,1126026365042745478),(264,16980549684),(265,1387137825644027909),(266,154494604845138),(269,8781695134059420057773),(270,16980582613),(271,12483674284),(274,4575283464424686755886),(275,13134550210374361653293),(276,73752924578173869939130501),(277,1044961020786090036),(278,1139547059529613432),(279,1207024624592855044),(283,15100780689),(284,31133566480225695105982505),(285,169333179768885),(292,14610298719827592028177),(294,954829648368926785),(295,1387144422915153961),(297,1531274456545697797),(298,2072628),(299,11879456808),(300,1139541563448033469),(302,426024),(303,169329153237045),(308,15101190304),(312,1697907642758299701),(314,32038895664264827462058000),(315,11879702568),(318,12953460776),(319,1139547610023682263),(322,1031442526463230085),(331,17613974854745491238302311272268480516),(332,124830814715678308998627350),(333,1466420),(335,1008923972664475713),(336,16712015912),(337,138555176222816),(339,30528070440149266177794056),(345,1040457422366900417),(346,1117015861279785025),(347,16443416628),(348,2048167),(353,127008090284239),(355,16443547700),(360,4464580493530171252765),(361,8707732500884695056524),(362,118211795820703),(364,105563720646689),(366,16980123821),(369,119996218165282677155168274),(370,139103322169557),(371,1532059),(372,127006478434344),(374,1013428677172764817),(378,16980541645),(385,68916594038346598693904425),(387,106115557081245),(388,68916151118271621449981980),(390,102762605791365006472323078),(391,139100905914525),(392,1135012671898484789),(393,136903425425472),(395,2535556246633138598867306583080968),(397,7084401000295847854108),(398,139100905914420),(399,1139537164662710374),(402,11953940565911451246596),(404,107605761626497342771732521),(407,1139527816666407069),(408,12953575596),(412,968389381357715591),(413,127008694149313),(418,1387247788819521589),(419,1950081180720349201),(421,16980082740),(423,1139538264443338925),(428,16980123837),(429,70125962611349146185965664),(432,4464580490782197588004),(437,487301963811353673864738312059618219671556),(438,32039670540121858879045636),(446,107599010100150317097787465),(453,30225949719762040749342724),(454,3800484180133484576809),(455,76170738909512337499529257),(457,9150598488138068492316),(459,1062975421241958576),(465,1032518466029992391832404197429),(466,123703179010133),(468,1026937276696404100),(471,99135754568063921825587208),(475,8302007728347091222544),(476,262474421489152474352848510994),(477,69823804974946434722029711),(479,12027664488512367419398),(480,15504023750),(481,8486515701484524347494),(482,794676),(484,136904567357641),(486,15504023745),(488,2039860),(490,963883583378350214),(491,1035941177416278150),(492,99135754595081671299113028),(493,1035945575865442438),(497,9261337509272361509036),(498,186923151433747),(499,12101951365465422479368),(500,6653432566578965862610439078215684),(507,75566165706616674834423941),(509,869299194305134752),(513,8486470657790193090694),(514,127557308883055),(515,15053020595190753755202),(518,127008694149296),(519,238056951423012),(522,1135034664748851407),(524,139103590424753),(528,1044962122311000230),(530,1062182780246930390111800786973),(531,138552828133500),(533,16979968052),(534,1794241),(535,108211478896886720404004943),(536,138554371768461),(538,11363649248705133223965),(541,13208337187768711651407),(542,127008962699471),(545,153935990300689),(547,118761685917903),(548,76170148613710774886899753),(550,126457260597391),(551,1787969188669833225),(557,16644751446),(558,1121521665835827272),(559,702644564997996597),(566,1121522216464916676),(571,1013428676904345745),(579,12101609091893742321705),(585,125907840344240),(586,12101528030948740333609),(590,15090697708023262289952),(594,63476206507166281402400796),(599,13134568225872583925796),(602,1564844),(603,4611924736697375531016),(604,56826646987983072070380302455825514500),(607,1878051627853119541),(624,4612172453921891459101),(629,123709554925713),(630,12986944727088527310875),(631,468410098126192657),(632,89466598545441380863647761),(638,123709018071197),(644,9335169459981829005399),(646,169335864074290),(648,136347764326487),(652,1892511),(654,1130534363924660398),(655,119688268305299409180672066),(661,1265558229099184181),(663,12101951378110745747497),(670,1008893184392306705),(672,15436906723),(674,8322375780),(675,117108525670452),(682,1062977070777794724),(685,1022569908321504767206524207113),(693,1139534415213011092),(694,1387141674136084521),(695,1013427027637182623),(697,71939646596772011642847398),(698,1878056573977665577),(713,292763115253374984),(716,7674624745370176069774),(719,9298194951023394496617),(723,136904567431369),(724,8486529200182671515712),(728,153936527073297),(730,3948067158065498464297),(731,186922815889437),(734,15101173920),(735,12013912236),(736,130857454665919),(740,1639370194458083372),(748,1134986279256662025),(749,30528070408617471045271574),(751,1139547610291929276),(753,11363757354887399415837),(755,11400650846885726822460),(759,1044948926493753519),(761,9150598476589773553692),(763,16980451541),(771,1062977070912110768),(775,1099004218328064201),(782,933471777132081942896702652424),(784,1040450275608510671),(790,10331293679546106830879),(794,614083549339026091572433305720),(797,118211795869897),(799,123708816744605),(800,1139534415213011132),(803,9187455935386055524416),(807,128108607766600),(813,1892571),(823,1581108),(824,1794238),(825,16980476092),(826,3383639),(831,153934379589649),(838,1751936540138848260),(840,1769950938648330244),(841,1787965337157812228),(843,136904567349461),(844,1387177408263913501),(845,1842008532686258180),(846,2150158270771006118234128973406212),(847,1135044009858662472),(848,3579051196404717658141),(849,3514653),(850,3547445),(851,139104932921560),(852,178283314408939000453610389508),(853,1026944424730042468),(854,5030547674664027125569636388749432),(857,3481873),(858,2072820),(860,153933775626259),(864,3514649),(865,3547417),(866,3837283095438648672264),(867,3416349),(869,139104663568468),(870,3547421),(871,4611924736697375571976),(872,1409183),(873,936861435589664925),(875,10367534088020646502422),(877,16711983320),(878,136904567431383),(880,123709488275616),(881,3481897),(882,3547433),(883,14352044320389790793794),(885,2072769),(886,125907840344228),(888,139103522553920),(889,1639378441399271473),(890,14942340130748496445506),(891,9150598488138068787264),(893,2531609),(894,3449141),(897,2150190453584585897409895756611588),(898,3991983132392807325053001755908692344842821636),(899,1387137825308483613),(900,7221379655909367276171702131302441),(901,544994935452770340),(906,3547457),(907,15504023718),(909,3210026235790146961439),(912,869299194304897169),(915,3449161),(916,3481929),(917,3514697),(920,139104596779165),(921,1139536612960993444),(923,99135754595077822269685767),(925,1121523865061351574),(931,3514709),(939,2535563671855448907461402672087084),(941,1135043453593067585),(949,1121520016568869021),(950,3481957),(951,23958126600),(953,255046176679795866753950859272),(955,4464607518978239905862),(958,869298094659068061),(964,136904768757973),(965,1040429382202810518),(968,2072814),(974,6247244621162532862840330510475270),(975,3416445),(977,27917549576),(980,1117012568181407864),(984,16778797231),(988,139104932323485),(994,89464237222577361335427080),(995,15503556767),(1000,12101519022650443767849),(1004,1071984270032773325),(1011,139104932782281),(1014,118211795820679),(1029,105015844151461),(1030,74960817064825511073480744),(1032,2072789),(1033,13134545706772720951337),(1034,1139536613296578748),(1036,4464575992129231691817),(1037,4464580486932766097461),(1040,10920940922624901677063),(1041,9335174023512558469308),(1057,1581228),(1082,7121298993149788815517),(1084,15101264079),(1086,9298185943824139755625),(1088,139104596902045),(1089,13208364209366677250121),(1090,1026937276696404117),(1091,154487558414404),(1093,1116972980930379896),(1095,414377899525931016),(1122,1008926177124515936),(1127,774707107509485710),(1134,12953534641),(1137,12618036868861838114889),(1138,12618036870511105556559),(1139,1071984268622946449),(1140,3416421),(1141,423386198426517526),(1142,136905573982409),(1143,436896997308620808),(1144,2072825),(1145,15503728817),(1147,1949907),(1149,3800421139085892329494),(1151,136904567431381),(1155,1387144422915194909),(1156,120410952876103),(1159,15348808041206825885737),(1160,13208364209916567396422),(1163,16980541628),(1164,9150310206077084893214),(1166,118211594469535),(1170,99135754568056224505733137),(1171,1135044558003863582),(1172,16779108542),(1173,3800421139085892550697),(1174,1540287703248609299),(1175,3416405),(1176,53332153114655),(1178,2793757),(1179,31434469602905265436540945),(1182,8486529217774857560160),(1184,16980287693),(1185,972894631259349140),(1186,123709488177312),(1187,16711868629),(1188,16980418748),(1190,262470492037476332793191841836),(1195,14698127507),(1196,1878047778421571637),(1199,2072766),(1200,1265563178176782358),(1201,153938137784337),(1202,3416373),(1203,16980222140),(1204,69219046912734741281742988),(1206,31435797993682746101760036),(1207,13023838211936069525533),(1211,3383655),(1213,139102919516314),(1217,85838345315539250143535116),(1222,3837138962656104988680),(1225,12581147876616525348872),(1229,1531277205324840989),(1230,107598124629397786098835497),(1231,8412616123095850721344),(1233,1130522268155822230),(1234,1076486768202145926),(1235,130857454665901),(1236,138005421293784),(1239,16845750444),(1241,6247244621162532862840330309050374),(1243,186923151433779),(1244,1697907642758242340),(1245,869298093920936096),(1246,7010605009111549714582),(1248,1135026966690889852),(1252,18791604256),(1253,1949915),(1254,1139538264443338916),(1255,586846752337617685906125824068),(1256,31435023117833409923301384),(1260,105563586043937),(1263,1265559329550417942),(1267,414377900465455126),(1268,1026940575633997924),(1270,136903559659584),(1271,3726571094802541387808),(1272,71939646596776410226475208),(1274,1261048030589878294),(1277,900806792731754519),(1280,10920927395334150496294),(1281,117108659953811),(1283,1040437078246555688),(1284,1121524414547656776),(1285,118761685950614),(1287,15973441695),(1288,113260906021007),(1289,130857454641328),(1290,10920940906132697063462),(1291,13208364209916567248966),(1292,124825649627337670324174870),(1294,153936527368209),(1295,1531292598487629853),(1300,1117010915222388856),(1301,2048193),(1302,109960826789897),(1306,13208620918393929523298),(1310,1126020317795573917),(1311,123709488275606),(1312,1035937873579024425),(1315,1071983718196297894),(1316,2048231),(1318,16980091037),(1319,1035953272043544681),(1320,5030552625516973389041000359534712),(1321,15100797073),(1323,15101239497),(1325,130854635815084),(1328,12618036865013211799574),(1331,725166955476254736),(1332,9298185943824139460677),(1335,972895731106570441),(1336,981897982156210240),(1337,120410953269398),(1338,62871559003799854209179781),(1340,14647975838707683164191),(1342,2072735),(1343,172),(1344,118211795820694),(1345,2072807),(1346,153934379614213),(1350,66527433064456),(1351,136902083084328),(1352,13208337187768912715823),(1355,3991977687542609296293890848427492571015880708),(1356,544992732268199953),(1358,66527433064470),(1359,544992731664138248),(1360,127558852673712),(1361,13134568226422474448964),(1366,1892542),(1370,138551283908638),(1372,12101532530700077023273),(1380,30528955852337957107376150),(1382,3837138962656105070600),(1383,127558852591782),(1386,544992734415757344),(1387,1139538264443093156),(1388,138551350992993),(1389,3726656680789190901768),(1390,2072783),(1394,12101532542244949114885),(1395,14905446628855839596585),(1396,15571148993),(1397,10331293683944152965152),(1400,169328817692725),(1401,118211795796118),(1402,108202698242201285109817351),(1403,16980082861),(1404,869299194304913553),(1405,124808865546388),(1406,1117012568382709880),(1408,1135017063770292289),(1409,1135023660840157249),(1410,1130534363924848806),(1411,2040039),(1412,130857454854342),(1415,136903627808916),(1416,31433842382079912250097672),(1419,8560262140434175893637),(1421,136905573990601),(1423,7674633752569565028492),(1424,270245117116547080),(1426,1261055728781877256),(1429,2072805),(1430,16980590821),(1432,1139533863845625884),(1436,1261055727171272711),(1438,1531279404817883209),(1440,1062977070509400240),(1445,270245118056071190),(1447,1121515068766961797),(1452,139104194756840),(1454,1581231),(1456,15101255881),(1458,15100805265),(1459,9187523500932317577288),(1460,1695934),(1461,68010047279112320812572822),(1462,89464348038147043164749831),(1464,139104060186781),(1468,196266852524068),(1473,391858252255854614),(1474,13208364209916566986790),(1475,4501446951832616607794),(1476,13208945174268498165830),(1478,123709018349725),(1486,2048151),(1491,1387177408264028189),(1493,206716306792489),(1494,138003206561927),(1495,123709555220639),(1498,206716307021865),(1500,14497276051),(1501,14698561690),(1502,15101264077),(1506,127557242003632),(1507,9150634525732254580777),(1508,8486475169637500305608),(1509,120411020517526),(1511,89464348038147043567673352),(1512,1044961020786090148),(1514,153937466613789),(1518,97867676246166),(1520,1387164214124494889),(1522,423386199433150495),(1524,138001461330070),(1526,119687567288493311217205314),(1527,391842307055550483),(1530,153933708501014),(1531,3800466176181677662239),(1533,123709554950289),(1534,76468395468285329061183496),(1535,954875284611965093),(1536,1044962121103048879),(1537,84930765493616786138275862),(1538,83021248921632),(1539,16980435134),(1541,104464745938995),(1542,206716307038249),(1546,1013427027637182621),(1547,136905573966025),(1551,1139538264174731440),(1557,1531279404482338889),(1559,846764701413228677),(1560,2150190453584401461496005454520324),(1562,2048159),(1564,1035941177416278183),(1565,15237474523479968129046),(1566,1031444175731146949),(1568,16980222109),(1569,11363649245956354228265),(1573,15052993570294320373764),(1574,15385039467770274086965),(1575,1265563178176503830),(1578,107598235323386772274356229),(1579,108203325431501441642864647),(1580,12101532530700077006889),(1581,3468379732013882802198),(1582,8560262142083443753095),(1587,153937466695687),(1588,3468379732013882802207),(1589,153938138161183),(1590,1012738319093439253098075930628),(1592,1117002668415320073),(1595,1040435979473903751),(1598,10330568534581466963999),(1599,693321382779867170224564674591),(1600,13134536697924534214661),(1601,13893116063),(1604,3726535066004918345736),(1605,76473745614132275872170184),(1606,12618036865012607639574),(1608,1892545),(1609,16711852233)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755596 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e1c14a8c3106d5 0x126c2e384fb0cc2 0x25dc3b68747095e 0xe1c37c86ff0e02) (w 0x6dc4b682b1070a 0x2dc23f853b0b02 0xef44ef8c6684a3 0x174c5ac426f81f6)) (q (w 0x66454188c884f3 0xfbc1f984c084f7 0x7142e885550c1a 0x124c462848f1086) (w 0x1a0c1ad886104fa 0x24f42bd8b2b1192 0x23042c188950b0a 0x10b4462428184f6))) (q (q (w 0x24f413e8bc50926 0x15ec00b88c90332 0x66414080068333 0xa040fd419990c2) (w 0x6660cc86831192 0x16140fdc27b1181 0x160c0fd41998332 0x302a0ccc199112a)) (q (w 0x10fc3ab41fb81e2 0x6c42b38565048e 0x1f8407f81d5060e 0xa4430a850b0582) (w 0x2bc415684bf0562 0xcdc17588c310f6 0x22541258a1484f7 0x22fc01e80230f3a)))) (q (q (q (w 0x6dc0d885670aca 0x185416080ff03aa 0x21ec15682b10522 0xcdc64888c11186) (w 0x230413d88a3007b 0x1f82125c2eb1922 0x41c3ff8bf5026a 0x1a944bb824b01e2)) (q (w 0x1e3c3c686c30dca 0x19bc19b86450f2e 0x2a643e041359192 0xc044d9424b8e42) (w 0x2a7407b824b0fc2 0x26ec368816f0ffe 0x21ec0f68217048e 0x19143cb86a51186))) (q (q (w 0x7ec5d340f79922 0x19143cb86a5153a 0x7ec12587e083f7 0xcdc33780ff01ee) (w 0x1f04368853c81ef 0x5bc1b2828f050e 0x3fc19b8a9903f7 0x6dc06b88a2848f)) (q (w 0x2e9c34c8ad5007a 0x24bc35286e50602 0x2a143c689770f1e 0x92e32287970d86) (w 0x1f8439082470f81 0x3dc01b81090496 0xcdc33780ff03f6 0x1df207bc8c9026a))))) (q (q (q (q (w 0x1ffc1068c830256 0x1f040348a9f01f2 0xcdc12587e10e42 0x7ea09ac0ff0cde) (w 0x301409a41fb866e 0x1e5c36181fb1672 0x232209ac64501fe 0x2252021c6eb0086)) (q (w 0x298445f88c50926 0x6dc641809d01e2 0x1a643ff803d0c2e 0xc543f080b1174e) (w 0xbac00088a3050e 0x1a9437286c3026a 0x1e344bb86750f2e 0x210c64888c1181a))) (q (q (w 0x3dc021866f1162 0x60cc86eb1192 0xbd201ec2551191 0x10d445f40438422) (w 0x230460687970d4a 0x257c5248b311656 0x2324430803d0ca2 0x2324598895e807b)) (q (w 0xcac01d83568163 0x29f43ff895f02e6 0x241c14a8293000a 0x22fc05882f700e2) (w 0x204445188c310f6 0x1e5c35286c30e2a 0x1e344bb878f125e 0x232454188c10c8a)))) (q (q (q (w 0x17b4187400590c2 0x54c0e682590fc2 0x24bc00285cd1292 0x19143cb878f0d4a) (w 0x2044451803d10c2 0x1a0c46482551192 0x60cc800110c2 0xc7453885ed1395)) (q (w 0x161ac8add0086 0x1dda01dc2711819 0x27646028a73075a 0x25dc51a82c0807b) (w 0x301406c878d05c2 0xa940ba80850c8a 0x7412b85e10da2 0x124430686030346))) (q (q (w 0x1c6431853b0afa 0x7744e5827914e1 0x82042cadd0bca 0x267c40d407180e2) (w 0xc3c038846b0163 0x218c2be82590bda 0x217402185d310ca 0x2c2038c2eb1282)) (q (w 0x19cc175807101fa 0x25042e9804310ba 0x218c04288650afa 0x4942f0803c80e3) (w 0x14ec0388a711396 0x194404288650afa 0x2cac431802115ba 0x1c62818360807b)))))) (q (q (q (q (q (w 0x10ac3eb885d036e 0x272c2f681251022 0x2cac431858b0ca2 0x6dc2c58070810b) (w 0x1c462087d680e3 0x29c44a0804310ba 0x2b74431803d010a 0x259a01ec0211656)) (q (w 0x1bac01e408586b2 0x2c61ac8672807b 0x25dc07889091221 0x19140bd878d153a) (w 0x178443285a90fe6 0x272c04e8a2b0de2 0x9c432240d98ca2 0x68c12282eb01ef))) (q (q (w 0x174c53f80990386 0x31043eb80710a06 0x218c2d4894110ba 0x21456e80d9001a) (w 0x2cac56e80d9001a 0x1a1c00b8007007a 0xa6c01840858002 0x2141088043001a)) (q (w 0xf45958add0a82 0x43438017000e 0x281c00e85728063 0x31043eb807103ba) (w 0x10c60385e50682 0x2b74431894110ba 0x174c05885e51396 0x17944e5800d010b)))) (q (q (q (w 0x2cac56e803d0062 0x43438017000e 0x272c04280108063 0x3da01ecadd0bca) (w 0xbac52687d70a06 0xf601e85a90ce6 0x2cac01e85d514fd 0xf4002834a807b)) (q (w 0xc4375881110ba 0x1c82002c0010d0e 0x258c3e68031866e 0x30343cb86c3007b) (w 0x26607f808591b2 0x1e5c361803d01fd 0x26456c403d8c8a 0x18242f280998d02))) (q (q (w 0x1cac3ca8bb48163 0x21f453481dd124a 0x179402b860511a6 0x11cc44f87cd0132) (w 0x2c634080b108d6 0x44223846109cd 0x4206cc9cb0c12 0x2c406c85eb085a)) (q (w 0x125c2138ad90c86 0x2c60008681000a 0x442eb833114b5 0x2b6404c85e51396) (w 0x4c41ae814e81b3 0x19f442186590486 0x3c20985eb0cee 0xf4c0be40f7827e))))) (q (q (q (q (w 0x26410b87b103d2 0x109c05880f701b2 0x1a040028ad9092e 0x23cc04240998002) (w 0x1a0456c809904fa 0xc1a042c0050002 0x2b64042809996ba 0xf12042c001000a)) (q (w 0xb42038c8d300e2 0x227c07f80b18b1e 0x10041df40d98fd6 0x1c0c1c5871f0ace) (w 0x12841f286910c26 0x24bc4bb81b51336 0xbc43c7878d1372 0x161401d8c0d05fa))) (q (q (w 0x150c02b88d90cde 0xdc46f888d00e2 0x36407f83dd016e 0x125c04281db0fd6) (w 0x40028ad90d02 0x4bc028816c8077 0x19c4082865915e6 0x2024493833d027e)) (q (w 0x3fc56c4051801e 0x1a341498212810b 0x1bcc548877b044a 0x25dc06cc1490266) (w 0x1e5c3c686e50d4a 0x44606870b0836 0x19bc04e81b71032 0x3de2c28037111a)))) (q (q (q (w 0x149c24e8a851895 0x1cac1da8ab9092a 0x1e5420d81058d86 0x2745d580110f2e) (w 0x8c44f8c830b0a 0x320c0e080f711a6 0x2b64343880900a2 0x21434088af111a)) (q (w 0x16140bd8ad480a3 0x22bc4698023113e 0x1bca07bcc9111b2 0x52434d81330efe) (w 0x1b943528423150a 0x6dc3cb870b0d86 0xf140bd8819181a 0x14407b8037111a))) (q (q (w 0xec0428c9111b2 0x40028ad90d02 0x32041d78028806f 0x1e343ca88e90e56) (w 0x234c322853b0f1e 0xee037858f111a 0x2eac3cb81050f29 0x270420d803b0a86)) (q (w 0x202419b8c830ce2 0x163c64888d917ee 0x2b6434381c1111a 0xee0008681000a) (w 0x206420d80d90e15 0x27433789c1036e 0x2f462b88091906 0x1e5c35286e5111a))))))) (q (q (q (q (q (q (w 0x162c322878d12ee 0x22bc44f802311a6 0x23642cd8ae880a3 0xec44f8051010b) (w 0x1456c86870382 0x270201dc0010d02 0x1462f280eb1396 0x89c5f08a91052d)) (q (w 0x5ec2ba8133150a 0x25dc40488210292 0x1b0c37286a511d2 0x1e3c3c6842305aa) (w 0x303440c870b0f2e 0x237c44683c5036e 0x14ec2c5889f115e 0x18ec02888d911a6))) (q (q (w 0x146457889f0046 0x452031c0631011 0x18a05ec80902f6 0x1b0c05e8155020e) (w 0x23640378c0d0f2e 0x7542ed406387ba 0x1446488062817b 0x1456c86810076)) (q (w 0x210a01bc0370002 0x146306803b8ba2 0x258c3e6828f08f2 0x236460687970d86) (w 0x1e5a031c3cd0b46 0x214606803d081e 0x234c03881b70fd6 0x202201ec66f00c6)))) (q (q (q (w 0x2c40bd87eb027e 0xf444f806f151a 0x161457488d8807b 0x1a0401b803d0af6) (w 0x3fc000800515b2 0x6000800515b2 0x160ee81e30841 0x10ca01bc24d114d)) (q (w 0xde41bf89e90d56 0xbac11f897b1036 0x17540f08673025a 0x29fc53e83410216) (w 0x10ac5958a4f12be 0x194452487910bda 0x1c0008add16c2 0x5e40b3403d802e))) (q (q (w 0xeb426480f1153a 0x19143c689771222 0x1e442f088971132 0x187c01b803d149e) (w 0x29245b08b2b0d6a 0x5c00380010ca2 0x273460f8bfe807b 0xb7c311801d0aa2)) (q (w 0x18dc2e68949165a 0x273c3054063839a 0x9dc2bb85390c0a 0x7740f185e9000a) (w 0x1c6375885c800b 0xbac042caf714fd 0x2cac527899f1036 0x10ac37586511492))))) (q (q (q (q (w 0x257c3c8826116c2 0xf40388017000e 0xcc0e7403d8002 0x1c172803c8067) (w 0x12a01ec001002e 0x2d940b780db015e 0x1e5c3618a1d0f9a 0x1a0c01e80010c8a)) (q (w 0x17440d1860c8097 0x2be53f8071839a 0x123c03581870c39 0x11bc23d89c10f9a) (w 0x2b5405740b188a2 0x2be000853302de 0x28743f582370f99 0x1a0c4468001026e))) (q (q (w 0x24bc3cb86c3007a 0x2b54322878f11d2 0x5bc05788d314d2 0x1a0c44f80010a66) (w 0x118c05840d9807a 0x167c025864501b2 0x1a0c01b88d9113e 0x129201bc03d0002)) (q (w 0x5dc2318a71091e 0x1edc03585b1022a 0x218c057846f08f6 0x1e5c3c786c30106) (w 0xf443680010c8a 0x198c250404b8b06 0x2c649788e91546 0x267c43186450f1e)))) (q (q (q (w 0x160c01e886d015e 0x50c18d40af90b6 0x724115802d048a 0x1c92016c85b00d6) (w 0x267c43183ed0162 0x17e4173821f005a 0x1ac5dd85ed0bf6 0x1edc24789cb0352)) (q (w 0x118c237847b14e2 0x160c02580af08a2 0x217442d886d10ca 0x2d8401e8001006e) (w 0x1a0c37b402d8002 0x4321802d084e 0x21e45e4402d807a 0x12242658a57006f))) (q (q (w 0xc92025c02d0002 0x125424e8a850e3a 0x14cc038816f090e 0x2be2a183b50002) (w 0x114423d85d907d5 0x1b0c3958a7f015e 0x432287970f2a 0xed4446802d092e)) (q (w 0x1a0c46c804b000e 0x7c440440b1807a 0x156c4418b250bc2 0x1e5c3c686c312ee) (w 0x2c446986450a76 0x2364446804b000e 0x227c2cf8683007a 0x1eda058c03d0d06)))))) (q (q (q (q (q (w 0x114423d83eb00d6 0x1b0c3958a7f015e 0x432287970f2a 0xed442b802d092e) (w 0x21942c1804b000e 0xa2057c0b110b6 0xdf457283eb085e 0x19d44bb855b0e56)) (q (w 0x1e3c3c6879511d2 0xa629d8583076a 0x215c05788630c8a 0x216c432886d0b06) (w 0xf402580070162 0x12c52b802c8097 0x1f644e0402d8002 0x26ba025c591087a))) (q (q (w 0x1400e85710436 0x196431185e503ba 0x10cc4428184800b 0x182440582350466) (w 0x27c33e8a7f0bae 0x1422486590c4e 0x234c5248a6910fa 0x22bc21385e50096)) (q (w 0x1a0c016865b113e 0x1601e800108de 0xf3c2bc82bf0991 0x19f431180051382) (w 0x196c2138a4911ee 0x1a0c01e802d0bca 0x111412d851c800b 0xf0438b804b07aa)))) (q (q (q (w 0x292432d859100ae 0x2022025c5e50cfa 0x2a7c07c80578a32 0x1c4f881dd00de) (w 0x14b429984cb02de 0x179432d89c108de 0x29243118005113e 0xf4000802d0d06)) (q (w 0x2c626582c2815f 0x1b0c0378b2500ad 0x2c400386450f2e 0x227c057841503ba) (w 0xb4341804b000a 0x12c43e803d0002 0x1a0c016803d0002 0x269c1f18676800b))) (q (q (w 0x12e23a859b081a 0xb42f28001000a 0x15e2c887d8800b 0x216c299816f01a9) (w 0xb4237800505d2 0x1432d8a710002 0x6ac26440af805a 0x1bdc47b80af079e)) (q (w 0xb432185e50002 0x14643f940d5800a 0x5bc0378a9f01f2 0xf8a06cc58f04d2) (w 0x179455080db934e 0x2c406c800681d7 0xb400082e9015e 0x12c06a800510b6))))) (q (q (q (q (w 0x16000802d0bca 0x21a016c38f115d 0x12e2ee81cb073e 0x21d2057c19f0b79) (w 0x3401040b1833e 0x118c006c0130022 0x11bc2eb86088023 0x35607f80048027)) (q (w 0x2f1c02583390029 0x189c53f85d70c1a 0x11bc515810b0c4a 0x10b419b8b69001a) (w 0x7545f48a2a81b3 0x178450c856901e2 0x25dc45285cf0c12 0xed4439878d0052))) (q (q (w 0x109c1e183a51756 0x35452080d9000e 0x11bc00f803d0c86 0x10b419b8b69001a) (w 0x29fa003c001000a 0x140038029850e 0x186c1cd8126800f 0x2f1c306403d8c46)) (q (w 0x28ac421803d0bae 0x2da4006846f0cde 0x2f1a07bc42d066e 0x35201eca13007a) (w 0x190c337800701ee 0x140148001000a 0x1e0028337155a 0x12e206ac4cb175d)))) (q (q (q (w 0x238c30b84850426 0x18a41fb801481ef 0xeec05580a90c46 0x2c42f481e704ca) (w 0x1200ac3351406 0x1c00083dd003e 0x2eb44d284c08003 0x1633d867d0c4a)) (q (w 0x1e0ce81930f5d 0x7e5b486710019 0x212054c6571479 0x24bc0a94085949a) (w 0x3b4237800c8157 0x196c524862301d6 0x10c4e5800c81d7 0x7410d404395ba))) (q (q (w 0x179450787c71612 0x1c0a00ec65b03ba 0x188400640ed8906 0x36a082c6250cae) (w 0x1794494840d0b36 0x17b418e40db88ea 0xe5a021c9490086 0x15c006410b8ba2)) (q (w 0x3da02bc5e50cb6 0x36207bc06f075e 0x3663378a7f050e 0x14e61c80530991) (w 0x3e0b6800f025d 0x33e22680cf07ae 0x3aa092c0e30509 0x122401b80eb83ba)))))))) (q (q (q (q (q (q (q (w 0x8a201bc4cb14ae 0x4fc06741278c7a 0x195c4218219123a 0x17ac55680051456) (w 0x181a067c3370cfa 0xc64390412d83ba 0x29c2cc88ce825f 0x29e0c7810708ce)) (q (w 0x64418c89bd07f5 0x6bc0e68ad68263 0x256415888d106f2 0x22b2099c965189a) (w 0x2143f485031022 0xa84353413591e2 0x50e22f8a0a826f 0x1ea209ac1350eb5))) (q (q (w 0x29bc0a686351286 0x52624484cd0fda 0x17440e281bb0aa9 0x82409a414d8346) (w 0x6dc5bc8812829f 0x18940298be882a7 0x41c5b4867b0806 0x1cea029cb070692)) (q (w 0x20444704167973a 0x214470416d8d0a 0x5d63f481738d0a 0x2c1c34288f111b1) (w 0x23c4457417d826a 0xcc2a8418f928e 0xce5968623139a 0x63e342818f0269)))) (q (q (q (w 0x133c5878b4f0285 0x173401941438912 0x2f3a019c62f0b42 0xec437a894d15ce) (w 0x97c127852307d6 0x1afc4b286e30e52 0x161c03781150d7a 0x16840c586490d3e)) (q (w 0x223446f88d30c62 0x66627f84f911e2 0x6dc1c6861702a1 0x186c0b341518b02) (w 0x1a7c0b3c5ab11da 0x150c478802d113e 0x5f40c784970332 0x4d60a78685026a))) (q (q (w 0x15ac37081450c81 0x53e18f88c0828b 0x32094cb610251 0x134c03c8129177a) (w 0x251c0bec8a30253 0x52c45f418f826a 0x85c10481998066 0x1f9c44a862f1102)) (q (w 0x3c4295810c833b 0xea400483d71346 0x5bc0a3843306f2 0x19b41758537145a) (w 0x174c4b3846f05da 0x1e413f8137001a 0x1f9c0ce86dd09a6 0x4d4583862f092e))))) (q (q (q (q (w 0x2ee40104009831e 0x29c0068b170082 0x1e62d581071796 0x1b0402a89c907fd) (w 0x1c0403c85ab08f2 0xac41bc88950f82 0x16040a9823909de 0xa8c17c81f3036e)) (q (w 0x7f203ccb071182 0x15542b286230ba2 0xde430a8c310aae 0x25944ac8977055a) (w 0x6c40da86bd0d76 0x1545908115035e 0x22fc31885a100a6 0x22540a5806f0b0e))) (q (q (w 0xa8c17c807909aa 0x2c1c460887b1186 0x4d40c780090412 0x50c0be40098252) (w 0x1684311834e80f3 0x52c2ea88bf0cda 0x18bc3f388950332 0x142c47882a2814f)) (q (w 0x4d403c81290fc2 0x41452440098012 0x21e42968bc908de 0x132c03cca570912) (w 0x231c09bc8ad020b 0x320a1c1350012 0x51e0c9863f04d2 0x2c8435e81af0745)))) (q (q (q (w 0x194c0a3808f022a 0x252459685cd05d6 0x5f6037814b11a2 0x28740c7c2370f95) (w 0x6660a588d08327 0x2446380a9028d 0x13c00f40a9826a 0xd5c1bc832b14fe)) (q (w 0x2cac47082f912b2 0x1af40a5827311a2 0x1f2c50e86c10e26 0x13e5b0889d046e) (w 0x6bc1bc81cd17a1 0x20c590895911a2 0x21453f88e105f2 0x1af402780eb11ae))) (q (q (w 0x22743e58c71143a 0x2a40478b61046e 0x2409a88c70286 0x20e1a6813c809f) (w 0x1af446889650155 0x142c575814b11c2 0x132c26888ad113a 0x1fa405f8135118e)) (q (w 0x32054c009009e 0x2ae5de816310f2 0x238428580791159 0x13c3f480a90156) (w 0x1e60048135118e 0x238428580371159 0x231c02787e90156 0x2a603c8009026a)))))) (q (q (q (q (q (w 0x201c07987ab0d11 0x4543e5806714a6 0x4cc35e8117143a 0x22b444e850b11c2) (w 0x1e405484cb09a2 0x1fa405f82f71112 0x2409a88c7009e 0x13e10584a88013)) (q (w 0x1e6430850110d9 0x2172053c0a71145 0xbfc2b6407980f2 0x204c037876e8153) (w 0xb2c4a380788157 0x2ff203cc00911e2 0x3ae44e806f0b1a 0x1e400486eb10d5))) (q (q (w 0x11cc04980c2822f 0x3fc43540c38322 0x1e409ac0090267 0x189c0248402827b) (w 0x28a451583cd15e6 0x1260a48125066e 0x175c03981d305a5 0x195c2f587a90136)) (q (w 0xcdc515867d0c36 0x21ac42183150092 0x14143f4813d0012 0x45c4708501115a) (w 0x6fa024c079118e 0x142c2f940738702 0x134423a88ad0a6e 0x1e637588e114ae)))) (q (q (q (w 0x23843f4850b026d 0x124004886b0dd6 0x45e09181688137 0x75c13580f31621) (w 0xfac1d8851f129a 0x1ca4054823b00e6 0x2bac35e86bf12ca 0x1ea408b880702ee)) (q (w 0x8dc22884630f96 0x222446d80af171a 0x22b428384fb00de 0x238404d819f0dc2) (w 0x227409a85870dd6 0x124004886b00f2 0x10f402b407391ae 0x22b40a588d100e6))) (q (q (w 0x4d404d819f0dc2 0x244358079113a 0x2602481290092 0x12624184810771) (w 0x15e05d81610a51 0x2e2039c16d10d5 0x11cc09680c5089a 0x2f2c0d287a90ba6)) (q (w 0x16412b8a7d15ba 0x43c08a87cb01e2 0x12fc47086bd0b62 0x1cc45684e70d0a) (w 0x62c00487e905ee 0x227446380ff10d6 0x3fc43588c702e6 0x1b2437e81a680e7))))) (q (q (q (q (w 0xd5c09c822104da 0xbdc0ac815d14fe 0x4ea03cc1150072 0x11540598171126a) (w 0x1ae435480790a52 0xe400c8a7d100e 0x1c3c35e810f022a 0x2044456896f097e)) (q (w 0x2417b868511c2 0x21ac0c5888911b6 0x231c039817507ba 0x2f8200cc0ff10d6) (w 0xe64b2892f136e 0x4c2039c33515f1 0x1f2a03cc335020e 0x1a72018c9630062))) (q (q (w 0x4e409d81b50236 0x259438386c71642 0x1cca04dc1150d7a 0xde417586170a1a) (w 0x1a8425f849b11a2 0x2440888ad0296 0x45435e892f12ca 0x1a32059c18300de)) (q (w 0x1dec08e85670766 0x172408d85871862 0xf34214880711ae 0x19ac4688489019e) (w 0xa540db81b5115a 0x4e409d86110c2a 0xc045d38699097e 0x25dc38380b311c2)))) (q (q (q (w 0x1aec36389650f3e 0x227403781150d7a 0x60c44488db0012 0x12fc23c890e8167) (w 0x173420c82eb0c1a 0x13205cc8150b46 0x1a2a026c073032a 0x1344038a790f56)) (q (w 0x4543e5805908f2 0x234401c86bd12c6 0x197440888ad0172 0x2cc0c188890012) (w 0x231c00c87e910d6 0x43c0788a80809b 0x6dc34c87010d82 0x14205cc02311a2))) (q (q (w 0x32404540518b46 0x1d1c2e385c50276 0x1a6438085e70d46 0xa3c02888d1036e) (w 0x4543e5805d08f2 0x1af4542810f12c6 0xc0405c88ad097e 0x21ac059804d11c2)) (q (w 0x60c00c88890012 0x6404187e9118e 0x56c12480ba809b 0x1a4044810d01e6) (w 0x5ec075405d8232 0x1e44a4880711a2 0x13400c88c70632 0x17ec081407990d6))))))) (q (q (q (q (q (q (w 0x17ac61e81f5001a 0x28ac33e86230cae 0x6442185d1066e 0x199419440838c7a) (w 0x23440db858d1642 0x1af44b288e90106 0x6444e806f022a 0x13409f880702f6)) (q (w 0x21ac03c88e1118e 0xcdc1e6800480f3 0x22b4273814b11a2 0x6444e886b00f2) (w 0x22b45958198800b 0x1434288e11022 0x1600c88c7113a 0xabc0d7803b0aa9))) (q (q (w 0x126c250861706f2 0x168c0048965125e 0x11e414780508077 0xec35e89630f96) (w 0x1af404c80308077 0x22b401d88d10072 0x231c004886b0292 0x5cc002804d0032)) (q (w 0x1b82002c8c7009a 0x30c40ff40198342 0x4ec05a805c8063 0x1acc36086a30272) (w 0xa9c34c86ff0e02 0xe6180806f036e 0xee46883cd01b1 0x67c3e587e90072)))) (q (q (q (w 0x1b8400c880702de 0x222446d800901aa 0x1443586eb11c2 0xea00cc89d0266) (w 0x227400c88ad0296 0x66099886b000a 0x11d453f828700a1 0xe643580050032)) (q (w 0x1f2c26180f100b5 0x251451581a10c4a 0x6dc34c87010d82 0x23843f4803911a2) (w 0x201c26881330dd6 0x1400c886b0146 0xe40cf89448073 0x66002886b0032))) (q (q (w 0xe600282e500c5 0x29fa01bc0370009 0xe41888037029a 0xe600c834d039a) (w 0x235c117857f1545 0x6bc22780d30d62 0xac409d8257052a 0x31c4033806b120e)) (q (w 0x1a94366876d00b2 0xdfc3a48745111e 0xbdc44e8889167a 0xec01b88ac8077) (w 0x1fa405f803911a2 0x18a01bc0190012 0x4140024039828a 0x13635e81928077))))) (q (q (q (q (w 0xbe401d88ad097e 0x14004803911c2 0xe601b889d0032 0x22b41bf88870325) (w 0x640028009028a 0x22b4626804c80a3 0x14447082f90076 0x1401b803911a2)) (q (w 0x1af201bc89d0032 0xe64568aeb097e 0x1fa405f82f7020a 0xdc00c80050012) (w 0x5140be88ac809b 0xdc44e8019000a 0x61c0c74051809a 0xbe401d803900bb))) (q (q (w 0xdc026805111c2 0x2d8400c80050012 0x114c1ec4005800a 0x1b402b83568033) (w 0x2bd201bc27308b2 0xe624d830d0c26 0x126a01dc9930941 0x1aec4978977142e)) (q (w 0x223c08a83df0d7a 0x126c0248ab8809b 0x1af435f892f0e52 0x13401dc06f0076) (w 0x13625f87a28093 0x452028c2f70302 0x2a3a024c06f0092 0x280202bc005040a)))) (q (q (q (w 0x88c35f8c310dc6 0x2b3408a89ef0706 0x1bc0db80ab1642 0x22fc0a588a280c7) (w 0x1ae165800480cf 0x25dc22983df0071 0x1af435d803b125e 0x1fcc0bd888f022a)) (q (w 0x133c323805310ba 0x1bc43384b10db6 0x216c58388650b0e 0x2da415d81f88073) (w 0x1b624484cf1792 0x15c03580390606 0xe60028b070012 0x1f9202bc6dd014d))) (q (q (w 0x1ae465814f1912 0x2362036cb0700d9 0x115c04d40798d0a 0xdc1bc8c590032) (w 0x1ca438987630aaa 0x1b0436181af0d66 0x161c08a8b210d7e 0x21cc3fd87dd00de)) (q (w 0x660c58891114e 0x241c01781f71709 0x109438082b1049e 0x1bc43788990fb6) (w 0x1af43ba8a85022a 0x9642f08019097e 0x208c2e6808505d6 0x150c036818b160e)))))) (q (q (q (q (q (w 0x8240ab80530b42 0x2db418640198962 0x12fc371845306a6 0x1af435f803b125e) (w 0x1bc2c38b03022a 0x55c00c8b0100f2 0x1b40c58b070962 0x23c400240198412)) (q (w 0x2c04342802c805f 0x1b41048019005e 0x6600480050072 0xa8c02a82f90099) (w 0x824037805700a6 0x1b436e88a3112a 0x4a40338894805b 0x1b400c802d0412))) (q (q (w 0x2600280390012 0x1400484d502cd 0x260af80fe800b 0x1400cc5111175) (w 0x62c17b8c5a805b 0x1aec30b8c3a805f 0xd343168b4b006f 0x1445d80f905f2)) (q (w 0xee23184fc8073 0x1bc36780370221 0x1444e88bb01fe 0x23ac2908008806f) (w 0xed40c180ff0b0e 0x2644e80051176 0x1fa2026c46f00fd 0x1344638009027e)))) (q (q (q (w 0x235c641809d0f52 0xcd4556400990d6 0x4aa004c00910d6 0x2374040803b01d2) (w 0x560028015051e 0x259439483450929 0x18c35e86bf11a2 0xcbc3f48183022a)) (q (w 0x22ec43588db1112 0x4cc2c3806f000a 0x3da026c89d11ae 0x259433a872917da) (w 0x1af435d86bf0d26 0x1b1408a81b508ae 0xed418081831642 0x1b12029c58700de))) (q (q (w 0x1f2c02bc4590312 0x3343d4888b0186 0x1fa45018c830ce2 0xcd446d888900a6) (w 0x22ec1da851b09ca 0x22742c3806f000a 0x4cc02688e111ae 0x22ec00480f501f6)) (q (w 0x2342026c00510d6 0x2c840db80538566 0x5c47083010306 0x227403780051176) (w 0x99431583ba802f 0xc1c2f481e70f16 0x1b60c8833506ca 0x64419a89bd11b9))))) (q (q (q (q (w 0x5c3f4806d00ff 0x24078804d01fe 0x2a5a00bc86b000a 0x18540da81b112ee) (w 0x16c425b8b210d76 0xc042c3806f02fe 0x13452987ca809b 0x238446d88890fd2)) (q (w 0x22ec46b83b50dd6 0x1ab2036c89d000a 0x1b401d8081815e 0x1e2c056816a8077) (w 0x1f2c25b829118ee 0x543f4826914a6 0x238407f806f0076 0x5c46389190dd6))) (q (q (w 0xcd4078889d02aa 0x3fa00ac86b0012 0x2394287818d092a 0x1d1433a872911c6) (w 0x21ac46d80750e7e 0x22ec23f80f501f6 0x942b34017800a 0x1d2430a87750d4a)) (q (w 0x142c2db80c1097e 0x9605b847f0602 0x161c01280810fd1 0x231c48c8b6b01fe) (w 0x222446b83b5002e 0x3c444e815511b6 0x22ec004833501f6 0x5427188ad10d6)))) (q (q (q (w 0x52c0294009800a 0x54456800901fe 0x264358005113a 0x260a00ac4fd0fd1) (w 0x1a425782e30406 0x1943b686c10d46 0xc0437f87011642 0x6dc0c18bef0d32)) (q (w 0x22ec444802d002f 0xee09988d7000a 0x1a403f80f10401 0x99c14787cb0312) (w 0x6240348b2080a7 0x19c457e8a510f96 0xcd4029836505d6 0x8c46881b70b02))) (q (q (w 0xec3f48a030322 0x24435802311a2 0x101a01dc13311ae 0x25c214813909da) (w 0x5c180849d0276 0x1b34280818309c2 0x1b0c4b1892f0ebe 0x2dc3a486a50152)) (q (w 0x1d439f867511ca 0xc1c039401788fe 0xc08f8165014a 0x5c3f48a7514a2) (w 0x1f2c23c828f032a 0x1d43a486c312c6 0x235c099803b115a 0x241ee88db1112))))))))) (q (q (q (q (q (q (q (q (w 0x1445d886b066a 0x14e3278ae88077 0x241ee886b0076 0xa3c33f87ca8077) (w 0x1b0c468839700db 0xc043a485c304a2 0x236c44485b709c2 0x22ec23f86eb11c2)) (q (w 0x17bc3d44073800a 0x94446885a30926 0x22241b280b105d6 0x20600288bb11b6) (w 0x48403f8c2f0005 0x52001c8dd06be 0x22b407f847500e6 0x1b45a040158ade))) (q (q (w 0x13843a485c30d86 0x11fc37588e10b6e 0x2c2036c0051176 0x1b43f480031802) (w 0x22b400a88d70c9e 0x246423a80ff0ade 0xf7419a803b118e 0xe43581550012)) (q (w 0x22ec0018c6b100d 0x17c3a786c3000a 0xc403851311ae 0x2342004c0051176) (w 0x179419b8a47017a 0x1bc47783ad0566 0x21ac44e80090266 0xc403817b01f2)))) (q (q (q (w 0x2f52004c0051176 0x144c07c8ac9189e 0x1dc41a387ca802b 0x170c19884af025e) (w 0xc1a01dcb7105ba 0xa3c390860904c6 0x31404884310662 0x11e4147819b018e)) (q (w 0x44c02d80590f96 0x543f4803b1806 0x22b401188d1036e 0x3e443588d717ca) (w 0xc403851302f6 0x4cc00480051176 0x21ac00483dd00a6 0x17b401e87b08013))) (q (q (w 0x10b413480b10f52 0x227447d88ad066e 0x235c01b87e9033e 0x3e409986eb11c2) (w 0x1445d8003100e 0x5600488c710d6 0x1f2c07086bb00b5 0x161c00a828f050e)) (q (w 0x201c07c886b11ae 0x227400288bb0006 0x564358c910266 0x8c4b285e311a1) (w 0x1cc5ea88ad0d7a 0xc40380051176 0x2446386eb11c2 0x4cc46b801510d6))))) (q (q (q (q (w 0x10b401480808007 0x30540cf88ad066e 0x235c09980030fd2 0x544358009118e) (w 0x2446380150676 0x14068400390d6 0x56001875b0013 0xc46386850031)) (q (w 0x293448b4019800a 0x1c444188d08053 0x7c33e846f0bc2 0x7453f834911ae) (w 0x6444e86bb12ee 0x7a00ec0051176 0x31c53f8349012a 0x1640cb847b04ae))) (q (q (w 0x742d881150f96 0x2fc3f48019113a 0x794582401d8006 0x235c2f28a4903ba) (w 0x2fc00e88070072 0x76001802d113a 0xde1a4863f003d 0xab201dc019003a)) (q (w 0x1aec4b28675191a 0xf9a01ec1110d7a 0x17440e2855508a2 0xc5c46881cd00e2) (w 0x2b3a029c889076a 0x7942f2865b0436 0x68c02988d703ba 0x2c9435f872914fe)))) (q (q (q (w 0x22ec00180f9113a 0x31c2029c02d000a 0x201c0478053046e 0xc00c801d0076) (w 0xee2978086803b 0x30d439485d111ae 0x6bc35f8a7f0a32 0x32242c9811511a2)) (q (w 0x1445d87e9017e 0x227400e806f0006 0x154a00cc019006e 0x14fc2c885d1013e) (w 0x6dc46b88d10bca 0x1bc5908039035e 0x201c44e801d14fe 0xc17c8019011e))) (q (q (w 0x295c1164019805a 0x7428488c6803b 0xe600c80051176 0x24bc2db8a571159) (w 0x1445d81150d7a 0x195c15c40538032 0x105411e87a9004e 0x68c0388b41011a)) (q (w 0x9e53f847501fa 0x1b0423b862d100d 0x10d4456870109ae 0x42c46b88d104a2) (w 0x1a43e58289081a 0x29fc0298059004e 0x1445d88db1112 0xc17b8019069a)))))) (q (q (q (q (q (w 0x238434288c700a7 0xc3f480bf0072 0x144c39888068073 0x2dc365801d118e) (w 0x1a1400ec8bb11c2 0xc00280190072 0x1ea44ab880c80b3 0x68c20a808d00fa)) (q (w 0x11d407e802700e2 0x9bc06b402794fe 0x8c1e088ad11ae 0x9c0db81b511a2) (w 0x3e430b84bb075a 0x24bc33a8807055a 0x1af435d803712ca 0xf7445d81151642))) (q (q (w 0xe400e82f90cba 0x231c00180050032 0x1a40c7405f80b2 0x7432e805f004e) (w 0x6401c8059118e 0x174001401d800a 0x7401c8059118e 0x2fc02987e8803b)) (q (w 0x2400a88c70006 0x9e23a84fc8013 0x9c403808f18d1 0x7400c80051176) (w 0xc01682f90012 0xa2001c015118e 0x192004c4970d96 0x23c445e4015836a)))) (q (q (q (w 0x2c1c16588648033 0x13741e488a4803b 0x14102885e804f 0x1e2414f40298006) (w 0x228400c82a10052 0x27b2014c003000a 0x11b2016c003000a 0x2da40068c3d15f6)) (q (w 0xb201cc09d0692 0x1400180190d0a 0xa9c13983b680a7 0xc26c801905f2) (w 0x164c3ef4059800a 0x22cc0db806f00b2 0x22c401687890b42 0x1400188a100a6))) (q (q (w 0x324c44940298052 0x1400188a10052 0x14e10480028053 0x259437180310559) (w 0x5435e86bf0362 0x61c1398a1d09de 0x1f7a018c06f0b0e 0x1af425f850b046e)) (q (w 0x294c3fe8179022a 0x21dc03780310f7e 0x14c58388b5116e 0xa4016829f05f2) (w 0xa600280030032 0xde41fa8c5d041d 0x22cc30d815300b3 0x137423a85a70c92))))) (q (q (q (q (w 0xa7c01488930b56 0x64029802d05f2 0xc5838005116a 0xb647880028053) (w 0x14c202ecc8b115d 0x30f4236405f89b2 0x740014065801a 0x19cc190803280db)) (q (w 0xa019c5cd0006 0x17c45f40718596 0x23a44ce887e80e7 0x12543c487250b42) (w 0xa41b4836f10f6 0x2d9a03ec00300a6 0x1fe22e80230b42 0x1c74373848518d9))) (q (q (w 0x1ca449683e90e32 0x1afc22b84530cea 0x5408a86c50d76 0x161c037818300c6) (w 0x1ee43eb4081876a 0x20e16587f310da 0x14c0368bf70102 0x21b2042c0030052)) (q (w 0x218a044c2cb0bbe 0x12541bc80890596 0x18c08a86bf0e52 0x161c03780290006) (w 0x60c041408980a6 0xc04282eb0112 0xa4029806d17ee 0x2164b4800c8107)))) (q (q (q (w 0xde416086d30b7d 0x218c3b9815303aa 0x11cc0498b1f010a 0xd245b48a67001a) (w 0x1fcc3db87d7013a 0x15c01e80f100e2 0x2fdc1da858700de 0x218a042c02900a6)) (q (w 0x22616587f30072 0xc18980810109 0x216014805300da 0x32c2398599039d) (w 0x1684010800d0142 0x2741a48b6914ce 0x218c3db80e301ba 0xb2c04487f30fae))) (q (q (w 0x1c0a044c0530006 0x3d44b288e9037a 0x9d43e2898d0dbe 0x2240db877303ae) (w 0xed42c3806f00ae 0xa4029806d17ee 0x21418082f305fe 0x6b400183130106)) (q (w 0xb2c42b40578006 0x23fc43140838006 0x2fa2042c2cb10c2 0xd2401b8625009e) (w 0xc26c8633186a 0x5bc5fd82d8809f 0x13c3f980f9062e 0x13643c485f70546))))))) (q (q (q (q (q (q (w 0x1dcc0ea807110c2 0x20c02b801d010a 0x14c014806f0626 0x324c42e401d8006) (w 0xc00e82cb10b6 0xdc26f86da803b 0xb2c3eb87f30606 0x23ec137802501f2)) (q (w 0x1b40d68587076a 0xc00283dd0106 0xa423f849700a6 0x1ec1fc4025803a) (w 0xe4414483db039e 0x3424980410dda 0x141a48b69013a 0xc2d58053160e))) (q (q (w 0x3154382404188f2 0x218c2c0853b17c2 0x1fcc47380410bc2 0x2a43db84791262) (w 0x1a944bb876d12c6 0x1d2439f87450d86 0x14c00b80750fae 0x215c00d801d016e)) (q (w 0xb2c432885b0b56 0xa40018b07004a 0x186c02c8150802f 0x11d42d38b1b10c6) (w 0x16ac00b886109ba 0x94165885b10ca 0x14c5838005003a 0x250403c40178006)))) (q (q (q (w 0xd245b4809d001a 0x6e0018b07002e 0xbc3f2803300f1 0x6c40180f90a26) (w 0x5c02980291196 0x1e200dc003160e 0x6c64487e50012 0x1bc0018b07114e)) (q (w 0x20200dc01700a6 0x5c342854505ee 0x7601480530036 0x1b4a012cb2b0fd5) (w 0x38c36281cf08a2 0x30f400680390196 0x202455a809d16d2 0x1bc2d080250066))) (q (q (w 0x1f8a012c00300a6 0x7401288d30012 0xed43428bf70316 0x14c00b801b0b0e) (w 0x168402e401d8052 0x14342801d03b2 0x146c1ee80170006 0x6cc6188c42803b)) (q (w 0x18a012c6e50d4a 0x5c0c5801d0b6a 0x6c1da80530b0e 0x3c40f7401d8052) (w 0x25dc4fa85630ace 0xd2439687230d86 0xda41b787f5092a 0x161c1da8bf7003a))))) (q (q (q (q (w 0x14c014818b0036 0x1af463e401b802e 0x1f9401b88030aea 0x232c1518c8905f2) (w 0x229c46088ff00d6 0x5c0018029160e 0x7600d805300de 0x2da403286230cf5)) (q (w 0x23fc3ff8349013a 0x1f8c02687c28067 0x20040398037032e 0xa8c01988cd117e) (w 0x14c00e83b5043a 0xce001801b0052 0xbe401980f90079 0x1bc00b821d0546))) (q (q (w 0x6c014801d00a6 0x1343de40338006 0xdc52984270fba 0x741da805314fa) (w 0x228c00288a90052 0x29fa01cc01b0066 0x1aec2288a19080a 0x3e40bc8c7d13a2)) (q (w 0x7642d080390ff6 0x5c00180050066 0x14c2c3806f07ba 0xce014801d076a) (w 0x2fa43bc8b890cf1 0xc5c00a80f1004a 0xed42da853b0b0e 0xbe4037877303aa)))) (q (q (q (w 0x541aa82a6802b 0x344a082a305f2 0x7641a4809d16d2 0xcc1ee80050a86) (w 0x5c037801b003a 0x56001802900a6 0x9cc3d7800717f5 0x2415182f9054e)) (q (w 0x5c3ff87cf09b2 0x1e001805300de 0x5e418b821d0545 0x76400a800701f2) (w 0x1401985431912 0x1bc1ee80170006 0xa400e80530036 0x1c03e8872800f))) (q (q (w 0x142003c01b003a 0x77c5c140158a16 0x1af428a829512b2 0x5e463e8c691696) (w 0x1f9401b880301f2 0xc58388d51182 0x5434282f908fe 0x1bc0038029016e)) (q (w 0x30d200dc053002e 0x2da4006846d0c46 0xc2200ec09d0692 0xc00e8067006e) (w 0x1a1424b83dd00a6 0x7600b8029016e 0x201401882370f5d 0xda400e87ff0f9e)))))) (q (q (q (q (q (w 0x23ec49580f906f2 0xbe434280150036 0xa40378007016e 0x2c02003c01700a6) (w 0x2745b4800d1282 0xc64980170692 0x24580401b800e 0x27ec289802f0fb6)) (q (w 0x1c649801b0ff2 0x2600180170052 0x240168685084d 0x3222004c017000a) (w 0x1dac0cb87db145a 0x1c00b805300be 0x10d200dc0031926 0x1eea00ecbd50df6))) (q (q (w 0x15d435e805b09d6 0x1fe44fd801d0fb6 0x17dc15182f90036 0x324c44a84d90f12) (w 0x5c029802900fe 0x6e0048003000e 0x30d417c871b0ff5 0x1a9c0db861b084e)) (q (w 0x228c26e80270c92 0x2400d8a091122 0xc0298029000a 0x52002c007002e) (w 0xdc3ed8a53145a 0x1a140038053112a 0x1400b8029016e 0x13744d48c348013)))) (q (q (q (w 0x73c0158432802b 0x124c37683910462 0x21ec12888bf0b9e 0x11ac00a88c11186) (w 0x2da400680090b56 0x14c5838349013a 0xa405b868505f2 0x260018005002e)) (q (w 0x81c5a581410d79 0x94400dc179002b 0x21bc3fc89fb04de 0xbe423f88991136) (w 0x6dc465401d816e 0x230440185a70e36 0x3e400a4025960e 0xbe443d80550ffe))) (q (q (w 0x6a00ac0b70d0a 0x169c43f880101f2 0x5605b82f9002a 0x1c6c1b4880504a1) (w 0x9bc00a81b702a2 0x1a14004801d004a 0x1405b847f05f2 0x14c0148b07000e)) (q (w 0xe00080170006 0x1cda002c46f0021 0x1a5c470400780c2 0x39c09340098002) (w 0xc02180088023 0xf4400088e101a2 0xc00840098006 0x40408480208023))))) (q (q (q (q (w 0x462658a3f0022 0xad200ac00304b9 0x2400088bb0022 0x26001800100ee) (w 0x1afc14c87290075 0x161c07c8c7d0d76 0xe6c00f4011876a 0x201c61a8349010e)) (q (w 0x29fc0e485d10022 0x8c44e8009002a 0xc000800b11ae 0x46001866e8013) (w 0xc000800900ed 0xf42004c00307a2 0x2dc00c40178006 0x6e00088ac8033))) (q (q (w 0x61200ec00301c9 0xc2a340238006 0x9e00180de804b 0x71a014c00301cd) (w 0xc15b402b8006 0xbe00182c6805b 0xf12018c0030535 0xc12a40338006)) (q (w 0x2e001800a8073 0xd201dc0030455 0xc02340358006 0xf600088c68007) (w 0x8b2020c2a311c1 0xe4a00cc4270032 0x22ec23f8019007e 0x400b88ac807f)))) (q (q (q (w 0x2382023c0090087 0xad4026c0011656 0x142c024404f8002 0x8dc30487e90bc2) (w 0x99c13987cb08f6 0x1342588157006a 0x13c0238a7f0ba2 0x446b889d0b0e)) (q (w 0x3b2024c0150016 0x199c177849b04a6 0x1b8c3898a1506ae 0x1af435f86c1125e) (w 0x22740248aeb0b0e 0x1342588157006a 0x5400588d71112 0x11c0008a7f0442))) (q (q (w 0x75451482c0808f 0x7c33d8a150096 0x161c35f832b0dc6 0x22740248aeb008e) (w 0xc40278a7f16c2 0x2c46b8035002a 0x6a023c0170002 0x11c22d40498012)) (q (w 0x227436b8c7e8097 0x854103404d81f2 0x1342d18a7f0076 0x116c23f800111ae) (w 0x11c00580090036 0x12a004c017002a 0x1b0c575400b802e 0x188c2db860f0e92)))))))) (q (q (q (w 0xdc00f8c350fd2 0x44038349009e 0xd400a802f0092 0x2600b800b0012) (w 0x4005c01110d5 0x82004c0170012 0x2b6a010c0270052 0x9e3f488ad0a16)) (q (w 0x24da014c9610225 0x231a017c01504e6 0xe4470403b982e 0x43428c93008f) (w 0x2e649800a8093 0x400580490075 0xcc44a400b805a 0x2272005ca570016))) (q (q (w 0x2e00580170002 0x228c00d88f11605 0xb2c58d885d09ba 0x2c00d88910056) (w 0xcc00b88c68017 0x5c435401b8002 0x7b2015c0010022 0x2745ee8a11001e)) (q (w 0x85c10c80370692 0x3e453f880714a6 0x2f1c18b841501e2 0xc403783dd11ae) (w 0x222428d80390082 0x2400a801711a2 0x1f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121),(1,138000320405637),(2,15101280465),(3,99135754595077822269956103),(4,229),(5,688200),(6,14631420108),(7,8486515649799088840736),(8,193),(9,1071980420131061933),(10,40),(11,249),(12,963886876812312661),(13,224),(14,12684992669),(15,1671358),(16,14295408774),(17,1098981675118133396),(18,14295474325),(19,5030562515434990457851926269919240),(20,3468379745756368781320),(21,64),(22,2007253),(23,468410097924751377),(24,179),(25,97),(26,532513),(27,15100797085),(28,253),(30,16644833376),(31,5030594719408646157760054893469718),(32,138546787582048),(33,1736788),(34,9150598488138068394000),(35,16644014200),(45,1261030437732663313),(109,127008694149310),(119,15385147564608570695757),(130,15101255893),(232,2109551357672841624852033526038545),(245,127008761307271),(257,1783485376896278532),(283,15100780689),(369,119996218165282677155168274),(438,32039670540121858879045636),(457,9150598488138068492316),(468,1026937276696404100),(541,13208337187768711651407),(545,153935990300689),(557,16644751446),(602,1564844),(632,89466598545441380863647761),(652,1892511),(736,130857454665919),(813,1892571),(864,3514649),(865,3547417),(870,3547421),(873,936861435589664925),(881,3481897),(900,7221379655909367276171702131302441),(915,3449161),(931,3514709),(1000,12101519022650443767849),(1095,414377899525931016),(1140,3416421),(1147,1949907),(1175,3416405),(1190,262470492037476332793191841836),(1211,3383655),(1267,414377900465455126),(1295,1531292598487629853),(1300,1117010915222388856),(1316,2048231),(1343,172),(1346,153934379614213),(1366,1892542),(1426,1261055728781877256),(1456,15101255881),(1557,1531279404482338889),(1562,2048159),(1599,693321382779867170224564674591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755596 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x8dc01184f10f95 0x16340168025003a 0x76004801511a2 0x9040f580210045) (w 0x4c304800d047a 0x1fa417d835704ce 0xc45248623003a 0x10400b802d006a)) (q (w 0x142f2851b0072 0x2ab419584b50cb6 0x1afc36086e30e26 0x3c28c8807164a) (w 0x5c00081051176 0xd400d800b00de 0x2e0158043002a 0x2a007c0330079))) (q (q (w 0x2d840074013892e 0x17942cd85c08037 0xfa00ec47501b6 0x4c005845b01f2) (w 0x8e00080468043 0x11bc00183a90da5 0x24009801f0cf6 0xdfc333888e803f)) (q (w 0x96005801500de 0x1f44003843b06d9 0x23a407787270e12 0x1c440dc8977125e) (w 0xd5c0e8870d0e1e 0x14ec3e58273004a 0xdfc46d88d7046e 0x234403780270b1a)))) (q (q (q (w 0x5400580230002 0x32003c0090026 0x28a426483cf0da6 0x1447b80030752) (w 0x1c32d85e51492 0x1bc013801f0656 0x21ac011803514fe 0x6c44e800f11a2)) (q (w 0x5400480130002 0xbbc19683568007 0x14540778713129a 0x75c35e86c10a2e) (w 0x9cc017805b0052 0x8dc110804500d2 0x6444488db14fe 0x7446b8581006a))) (q (q (w 0xdc40380f911a2 0x54005845b0002 0x19aa002c0090026 0x2a14221813b0406) (w 0x1b343d2864b05c6 0x1d1c61a80f50d86 0x287c40389e70e92 0xe4c01082fb0a16)) (q (w 0x3c444889d000a 0xc22d847f0032 0x54000886b006a 0x30aa002c0130016) (w 0x201c63f86bd125e 0xf740378027006e 0x116c00c8035000a 0x21ac468800f0006))))) (w 0x5400980090002 0x880170016 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h12 h28 h44 h58 h59 h64 h81 h91 h92 h110 h111 h120 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755596 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3973,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1015 u28 28),(R u37 Z1873 37),(R u120 Z2898 120)⟩,⟨⟨(R Z188 u76 76),Z4088,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1220,(R u57 Z2070 57),(R u64 Z3276 64)⟩,⟨(R u91 Z554 91),Z1519,Z2341,Z3569⟩,⟨(R u12 Z789 12),Z1727,Z2651,Z3820⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4011,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1076,(R u37 Z1910 37),(R u121 Z2934 121)⟩,⟨⟨Z331,Z4114,Z331,Z331⟩,(R u121 (R u91 Z1274 91) 121),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3335⟩,⟨Z647,Z1546,(R u64 Z2443 64),Z3651⟩,⟨Z823,Z1758,(R u120 Z2684 120),Z3875⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4036,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1111 85),(R u37 Z1972 37),(R u121 Z2982 121)⟩,⟨⟨Z401,Z4134,Z401,Z401⟩,(R (R u91 Z1393 91) u123 123),(R (R Z2217 u111 111) u123 123),Z3437⟩,⟨Z703,(R u127 (R u91 Z1592 91) 127),(R Z2537 u81 81),Z3708⟩,⟨Z908,Z1788,(R u101 (R u85 Z2746 85) 101),Z3909⟩⟩,⟨⟨⟨Z151,Z4070,Z151,Z151⟩,(R u85 Z1170 85),(R u120 Z2043 120),Z3166⟩,⟨⟨Z502,Z4165,Z502,Z502⟩,(R u85 Z1487 85),(R Z2272 u76 76),Z3510⟩,⟨Z744,(R u92 Z1644 92),Z2613,Z3763⟩,⟨(R u91 Z967 91),Z1822,Z2806,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3979,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 Z1029 92),(R u101 Z1889 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z258,Z4097,Z258,Z258⟩,(R u120 Z1224 120),(R u121 Z2093 121),(R u64 (R (R Z3285 u56 56) u63 63) 64)⟩,⟨(R u91 Z558 91),Z1530,Z2347,Z3604⟩,⟨(R u12 Z795 12),Z1734,Z2661,Z3833⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4020,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1082 21),(R u37 Z1915 37),(R u121 Z2942 121)⟩,⟨⟨Z343,Z4118,Z343,Z343⟩,(R (R Z1309 u10 10) u28 28),(R Z2166 u110 110),Z3351⟩,⟨Z660,Z1552,(R Z2457 u44 44),Z3656⟩,⟨(R u21 (R u1 Z842 1) 21),Z1762,Z2689,Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4040,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1130 21),(R u101 Z1988 101),(R (R Z3099 u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4139,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u92 (R u91 Z1425 91) 92),(R (R Z2222 u111 111) u123 123),Z3454⟩,⟨Z718,(R u127 (R u91 Z1598 91) 127),Z2560,Z3715⟩,⟨Z927,Z1799,(R Z2776 u56 56),Z3913⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4074,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1187,Z2048,Z3178⟩,⟨(R Z506 u76 76),Z1496,(R u37 Z2278 37),Z3519⟩,⟨(R Z773 u111 111),(R u37 (R u1 Z1666 1) 37),(R Z2619 u59 59),Z3775⟩,⟨Z981,(R Z1842 u44 44),(R u120 Z2839 120),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3990,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1052 21),(R u101 Z1894 101),(R u57 Z2925 57)⟩,⟨⟨Z287,Z4103,Z287,Z287⟩,Z1235,(R u121 Z2106 121),Z3319⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z1537,Z2387,Z3616⟩,⟨Z806,Z1750,(R u120 Z2674 120),Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4024,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1103 85),(R u101 Z1941 101),(R u121 Z2974 121)⟩,⟨⟨Z353,Z4124,Z353,Z353⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2170,Z3375⟩,⟨(R Z670 u69 69),(R u127 Z1583 127),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3663⟩,⟨Z894,Z1771,Z2697,Z3898⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4044,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1142 21),Z2011,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u65 Z440 65),Z4145,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 (R Z1446 u76 76) 92),Z2254,Z3475⟩,⟨(R Z722 u110 110),Z1620,Z2588,Z3742⟩,⟨(R Z931 u81 81),Z1810,(R u120 Z2792 120),Z3941⟩⟩,⟨⟨⟨Z164,Z4080,Z164,Z164⟩,Z1194,Z2052,(R (R Z3207 u110 110) u128 128)⟩,⟨Z512,Z1506,(R u37 Z2291 37),Z3543⟩,⟨(R u12 Z778 12),(R u101 (R u65 Z1692 65) 101),(R Z2641 u123 123),Z3783⟩,⟨Z990,Z1849,(R u127 Z2849 127),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3999,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1062 85),(R u101 (R Z1904 u69 69) 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z292,Z4107,Z292,Z292⟩,(R Z1256 u27 27),(R (R Z2138 u44 44) u58 58),Z3325⟩,⟨Z621,Z1542,(R Z2406 u63 63),Z3632⟩,⟨Z813,Z1754,(R u120 Z2678 120),Z3866⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4028,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1107 85),(R u37 Z1960 37),(R u121 Z2978 121)⟩,⟨⟨Z376,Z4128,Z376,Z376⟩,(R u92 (R u91 Z1372 91) 92),(R (R Z2193 u44 44) u59 59),Z3427⟩,⟨(R Z694 u10 10),Z1587,Z2488,Z3670⟩,⟨Z899,Z1775,(R u37 (R u21 Z2720 21) 37),Z3905⟩⟩,⟨⟨⟨Z141,Z4066,Z141,Z141⟩,(R u85 Z1157 85),Z2029,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z455,Z4152,Z455,Z455⟩,(R u21 Z1458 21),Z2261,Z3500⟩,⟨Z734,(R u92 Z1633 92),Z2592,Z3750⟩,⟨Z946,Z1815,Z2796,Z3948⟩⟩,⟨⟨⟨Z179,Z4084,Z179,Z179⟩,(R u120 Z1215 120),(R u120 Z2056 120),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨(R u12 Z519 12),Z1513,Z2330,Z3563⟩,⟨(R u12 Z783 12),Z1712,(R Z2646 u123 123),Z3792⟩,⟨(R Z1010 u28 28),Z1867,(R u120 Z2888 120),Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3974,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u92 Z1017 92),(R u37 Z1879 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z192 u76 76),Z4090,(R Z192 u76 76),(R Z192 u76 76)⟩,(R u120 Z1221 120),(R u57 Z2074 57),(R u64 Z3277 64)⟩,⟨(R u91 Z555 91),Z1524,Z2342,Z3570⟩,⟨(R u12 Z790 12),Z1728,Z2655,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4013,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1078 21),(R u37 Z1911 37),(R u121 Z2939 121)⟩,⟨⟨Z332,Z4115,Z332,Z332⟩,(R u121 (R u91 Z1277 91) 121),Z2147,Z3337⟩,⟨Z648,Z1547,(R u64 Z2449 64),Z3652⟩,⟨(R Z824 u76 76),Z1759,(R u120 Z2685 120),Z3876⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4037,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1112 85),(R u37 Z1973 37),Z3052⟩,⟨⟨Z403,Z4135,Z403,Z403⟩,(R u92 (R u91 Z1421 91) 92),(R (R Z2219 u111 111) u123 123),Z3439⟩,⟨Z705,(R u127 Z1595 127),Z2541,Z3710⟩,⟨Z921,Z1796,Z2753,Z3910⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4071,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1171 85),(R u120 Z2045 120),(R u64 Z3172 64)⟩,⟨Z503,(R u85 Z1488 85),(R Z2273 u76 76),Z3512⟩,⟨Z751,Z1646,(R Z2615 u59 59),Z3764⟩,⟨Z969,Z1828,(R (R Z2830 u56 56) u63 63),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3981,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1038,(R u101 Z1890 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R Z270 u5 5),Z4098,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u120 Z1226 120),(R u121 Z2096 121),(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩,⟨(R Z560 u76 76),Z1532,Z2348,Z3613⟩,⟨(R u12 Z796 12),Z1735,Z2662,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4021,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1083 21),(R u101 Z1934 101),(R u121 Z2943 121)⟩,⟨⟨Z346,Z4119,Z346,Z346⟩,(R (R Z1310 u28 28) u58 58),Z2167,Z3352⟩,⟨Z663,Z1553,Z2479,Z3658⟩,⟨(R u21 (R u1 Z847 1) 21),Z1763,(R u120 Z2690 120),Z3889⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4041,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1133 21),(R u101 Z1996 101),Z3105⟩,⟨⟨(R Z429 u10 10),Z4141,(R Z429 u10 10),(R Z429 u10 10)⟩,(R u92 (R u91 Z1427 91) 92),Z2250,Z3456⟩,⟨(R Z719 u110 110),(R u127 Z1599 127),(R Z2562 u58 58),Z3716⟩,⟨Z928,Z1800,(R Z2777 u56 56),Z3915⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4076,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1188,(R u120 Z2049 120),(R Z3183 u58 58)⟩,⟨(R Z508 u76 76),Z1500,(R u37 Z2284 37),Z3521⟩,⟨(R Z775 u111 111),(R u37 (R u1 Z1672 1) 37),(R Z2620 u59 59),Z3776⟩,⟨(R u91 Z982 91),(R Z1843 u44 44),(R u127 (R u120 Z2840 120) 127),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3993,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1057 21),(R u101 Z1895 101),(R u57 Z2926 57)⟩,⟨⟨Z288,Z4104,Z288,Z288⟩,(R u57 Z1242 57),(R u121 Z2109 121),Z3321⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z1539,Z2389,Z3618⟩,⟨Z807,Z1751,Z2675,Z3862⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4025,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1104 85),(R Z1957 u110 110),(R u121 Z2975 121)⟩,⟨⟨Z366,Z4125,Z366,Z366⟩,(R u92 Z1325 92),Z2181,Z3395⟩,⟨Z671,(R u91 Z1584 91),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3665⟩,⟨Z896,Z1772,(R u37 (R u21 Z2710 21) 37),Z3900⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4047,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1144 21),Z2016,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z443 65),Z4146,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1447,Z2255,Z3488⟩,⟨(R Z723 u110 110),(R u64 Z1621 64),Z2589,Z3746⟩,⟨(R Z933 u81 81),Z1811,(R u120 Z2793 120),Z3943⟩⟩,⟨⟨⟨Z173,Z4081,Z173,Z173⟩,Z1199,(R u120 Z2053 120),(R (R Z3208 u110 110) u128 128)⟩,⟨(R u12 Z513 12),Z1507,(R u101 Z2320 101),Z3545⟩,⟨Z780,(R u101 (R u65 Z1698 65) 101),(R Z2642 u123 123),Z3784⟩,⟨Z992,Z1855,(R u127 Z2850 127),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4001,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1064 85),Z1905,(R u121 Z2931 121)⟩,⟨⟨Z293,Z4108,Z293,Z293⟩,(R u121 (R u91 Z1265 91) 121),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3327⟩,⟨Z622,Z1543,Z2435,Z3635⟩,⟨Z817,Z1755,(R u120 Z2679 120),Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4031,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1108 85),(R u37 Z1961 37),(R u121 Z2979 121)⟩,⟨⟨Z378,Z4130,Z378,Z378⟩,(R u92 (R u91 Z1373 91) 92),(R (R Z2194 u44 44) u59 59),Z3432⟩,⟨(R Z697 u10 10),(R u127 Z1588 127),(R u57 Z2490 57),Z3689⟩,⟨Z901,Z1782,(R u101 (R u85 Z2736 85) 101),Z3906⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4067,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1166 85),(R Z2032 u56 56),(R u121 Z3150 121)⟩,⟨⟨Z491,Z4156,Z491,Z491⟩,(R u85 Z1475 85),Z2263,Z3505⟩,⟨Z735,(R u92 Z1637 92),Z2593,Z3752⟩,⟨(R Z957 u27 27),Z1817,Z2797,Z3949⟩⟩,⟨⟨⟨Z180,Z4085,Z180,Z180⟩,Z1216,(R u120 Z2057 120),(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128)⟩,⟨(R u12 Z521 12),Z1516,Z2335,Z3564⟩,⟨(R u12 Z784 12),Z1723,Z2647,Z3810⟩,⟨(R Z1011 u28 28),Z1868,(R u120 Z2891 120),Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3975,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u92 Z1023 92),(R u37 Z1885 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R Z193 u76 76),Z4091,(R Z193 u76 76),(R Z193 u76 76)⟩,Z1222,(R u57 Z2076 57),(R u64 Z3280 64)⟩,⟨Z556,Z1527,Z2345,Z3598⟩,⟨Z792,Z1729,Z2656,Z3825⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4017,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1080 21),(R u37 Z1912 37),(R u121 Z2940 121)⟩,⟨⟨Z334,Z4116,Z334,Z334⟩,(R u121 Z1280 121),(R Z2164 u110 110),Z3339⟩,⟨Z651,Z1548,(R u64 Z2451 64),Z3653⟩,⟨(R Z826 u76 76),Z1760,(R u120 Z2686 120),Z3878⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4038,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1128,(R u101 Z1985 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z404,Z4136,Z404,Z404⟩,(R u92 (R u91 Z1422 91) 92),(R Z2220 u123 123),Z3445⟩,⟨Z709,(R u91 Z1596 91),Z2547,Z3712⟩,⟨Z922,Z1797,Z2770,Z3911⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4072,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1180,Z2046,(R u64 Z3173 64)⟩,⟨Z504,(R u85 Z1490 85),(R Z2274 u76 76),Z3515⟩,⟨Z771,(R Z1656 u128 128),(R Z2616 u59 59),Z3773⟩,⟨(R u91 Z971 91),(R Z1839 u44 44),(R u127 (R u120 Z2837 120) 127),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3983,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1046 21),(R u101 Z1891 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R Z272 u5 5),Z4099,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u120 Z1227 120),(R u121 Z2100 121),Z3317⟩,⟨(R (R u12 (R Z586 u10 10) 12) u28 28),Z1533,Z2353,Z3614⟩,⟨Z801,Z1737,Z2663,Z3858⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4022,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1085 21),(R u101 Z1937 101),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R Z349 u69 69),Z4121,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R Z2168 u110 110),Z3353⟩,⟨(R Z665 u69 69),Z1556,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3660⟩,⟨(R u21 (R u1 Z849 1) 21),Z1765,(R u120 Z2691 120),Z3896⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4042,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1140 21),(R u101 Z1997 101),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z434 65),Z4142,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 (R u91 Z1429 91) 92),Z2251,Z3458⟩,⟨(R Z720 u110 110),Z1606,(R Z2563 u58 58),Z3718⟩,⟨Z929,Z1801,(R u120 Z2790 120),Z3916⟩⟩,⟨⟨⟨Z160,Z4077,Z160,Z160⟩,Z1190,Z2050,(R (R Z3205 u110 110) u128 128)⟩,⟨(R Z509 u76 76),Z1501,(R u37 Z2285 37),Z3524⟩,⟨(R Z776 u111 111),(R u37 (R u1 Z1677 1) 37),Z2626,Z3780⟩,⟨(R Z985 u81 81),(R Z1844 u44 44),(R u127 (R u120 Z2841 120) 127),Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3995,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1896 101),(R u57 Z2927 57)⟩,⟨⟨Z289,Z4105,Z289,Z289⟩,(R u57 Z1245 57),Z2112,Z3322⟩,⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),Z1540,Z2395,Z3619⟩,⟨Z811,Z1752,Z2676,Z3863⟩⟩,⟨⟨⟨Z87,Z4026,Z87,Z87⟩,(R u85 Z1105 85),Z1958,(R u121 Z2976 121)⟩,⟨⟨Z369,Z4126,Z369,Z369⟩,(R u92 Z1328 92),Z2188,Z3399⟩,⟨Z687,(R u91 Z1585 91),(R (R Z2486 u111 111) u128 128),Z3666⟩,⟨Z897,Z1773,(R u37 (R u21 Z2716 21) 37),Z3901⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4048,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1154,Z2020,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z449 65),Z4148,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1452 21),Z2257,Z3495⟩,⟨Z724,(R u64 Z1626 64),Z2590,Z3747⟩,⟨Z936,Z1813,(R u120 Z2794 120),Z3944⟩⟩,⟨⟨⟨Z174,Z4082,Z174,Z174⟩,(R Z1206 u56 56),(R u120 Z2054 120),(R (R Z3210 u110 110) u128 128)⟩,⟨(R u12 Z516 12),Z1511,(R u101 Z2322 101),Z3559⟩,⟨Z781,(R u101 (R u65 Z1703 65) 101),(R Z2644 u123 123),Z3786⟩,⟨Z1001,Z1865,(R u127 Z2852 127),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4003,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1066 85),(R u37 Z1906 37),(R u121 Z2932 121)⟩,⟨⟨(R Z296 u69 69),Z4111,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1268 121),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3328⟩,⟨(R Z644 u5 5),Z1544,(R u64 Z2438 64),Z3641⟩,⟨Z818,Z1756,(R u120 Z2680 120),Z3872⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4032,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1109 85),(R u37 Z1969 37),(R u121 Z2980 121)⟩,⟨⟨Z396,Z4131,Z396,Z396⟩,(R u92 (R u91 Z1375 91) 92),(R (R Z2195 u44 44) u59 59),Z3433⟩,⟨Z700,(R u127 Z1589 127),Z2511,Z3694⟩,⟨Z903,Z1785,(R u101 (R u85 Z2742 85) 101),Z3907⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4068,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1167 85),(R Z2034 u56 56),Z3158⟩,⟨⟨Z492,Z4157,Z492,Z492⟩,(R u85 Z1481 85),Z2266,Z3508⟩,⟨Z737,(R u92 Z1638 92),Z2594,Z3756⟩,⟨(R Z960 u27 27),Z1818,Z2798,Z3950⟩⟩,⟨⟨⟨Z183,Z4086,Z183,Z183⟩,(R u120 Z1217 120),Z2064,(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128)⟩,⟨(R Z538 u27 27),Z1517,Z2336,Z3566⟩,⟨Z786,Z1724,Z2649,Z3816⟩,⟨(R Z1013 u28 28),Z1869,(R u120 Z2895 120),Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3978,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u92 Z1024 92),(R u37 (R Z1888 u5 5) 37),(R u120 Z2908 120)⟩,⟨⟨Z247,Z4093,Z247,Z247⟩,(R u120 Z1223 120),(R u57 Z2080 57),(R u64 Z3283 64)⟩,⟨(R u91 Z557 91),Z1529,Z2346,Z3603⟩,⟨(R u12 Z794 12),Z1732,Z2657,Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4019,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1081 21),(R u37 Z1913 37),(R u121 Z2941 121)⟩,⟨⟨Z335,Z4117,Z335,Z335⟩,Z1288,(R Z2165 u110 110),Z3341⟩,⟨Z654,Z1549,(R u64 Z2455 64),Z3654⟩,⟨(R u21 (R u1 Z836 1) 21),Z1761,Z2687,Z3879⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4039,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,(R u101 Z1987 101),(R u92 Z3093 92)⟩,⟨⟨Z405,Z4138,Z405,Z405⟩,(R u92 (R u91 Z1424 91) 92),(R (R Z2221 u111 111) u123 123),Z3452⟩,⟨Z711,(R u127 (R u91 Z1597 91) 127),Z2551,Z3713⟩,⟨Z926,Z1798,Z2771,Z3912⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4073,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1182,(R u120 Z2047 120),(R u64 Z3174 64)⟩,⟨Z505,(R u85 Z1493 85),(R Z2275 u76 76),Z3517⟩,⟨(R Z772 u111 111),Z1659,(R Z2618 u59 59),Z3774⟩,⟨(R u91 Z980 91),(R Z1840 u44 44),(R u120 Z2838 120),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3987,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1050 21),(R u101 Z1892 101),(R u57 Z2924 57)⟩,⟨⟨Z284,Z4100,Z284,Z284⟩,(R u120 Z1228 120),(R u121 Z2102 121),Z3318⟩,⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),Z1536,Z2383,Z3615⟩,⟨Z805,Z1749,Z2667,Z3859⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4023,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1086 21),(R u101 Z1938 101),(R u121 Z2973 121)⟩,⟨⟨(R Z352 u69 69),Z4122,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z2169 u110 110),Z3372⟩,⟨(R Z669 u69 69),Z1582,(R (R Z2483 u110 110) u111 111),Z3661⟩,⟨Z883,Z1770,(R u120 Z2692 120),Z3897⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4043,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1141 21),(R u101 Z2000 101),(R Z3129 u63 63)⟩,⟨⟨(R u65 Z437 65),Z4143,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 Z1438 92),Z2252,Z3470⟩,⟨(R Z721 u110 110),Z1609,(R Z2565 u58 58),Z3724⟩,⟨(R Z930 u81 81),Z1808,(R u120 Z2791 120),Z3940⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4079,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1193,(R u120 Z2051 120),(R Z3206 u128 128)⟩,⟨(R Z511 u76 76),Z1504,(R u37 Z2287 37),Z3525⟩,⟨Z777,(R u37 (R u1 Z1678 1) 37),Z2639,Z3782⟩,⟨Z989,Z1845,(R u120 Z2842 120),Z3963⟩⟩⟩,⟨⟨⟨⟨Z35,Z3997,Z35,Z35⟩,(R u85 Z1060 85),(R u101 Z1898 101),(R u57 Z2928 57)⟩,⟨⟨Z291,Z4106,Z291,Z291⟩,(R u57 Z1254 57),Z2117,Z3323⟩,⟨Z619,Z1541,Z2400,Z3620⟩,⟨Z812,Z1753,Z2677,Z3864⟩⟩,⟨⟨⟨Z88,Z4027,Z88,Z88⟩,(R u85 Z1106 85),(R u37 Z1959 37),(R u121 Z2977 121)⟩,⟨⟨Z375,Z4127,Z375,Z375⟩,Z1339,(R (R Z2191 u44 44) u59 59),Z3401⟩,⟨(R Z692 u10 10),(R u127 (R u91 Z1586 91) 127),(R (R Z2487 u110 110) u128 128),Z3668⟩,⟨Z898,Z1774,(R u37 (R u21 Z2719 21) 37),Z3903⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4065,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1156 85),Z2022,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u65 Z450 65),Z4151,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1456 21),Z2260,Z3498⟩,⟨Z731,(R Z1627 u28 28),Z2591,Z3749⟩,⟨Z943,Z1814,(R u120 Z2795 120),Z3946⟩⟩,⟨⟨⟨Z177,Z4083,Z177,Z177⟩,Z1214,Z2055,(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128)⟩,⟨(R u12 Z517 12),Z1512,(R (R Z2325 u110 110) u111 111),Z3560⟩,⟨(R u12 Z782 12),(R u101 (R u65 Z1704 65) 101),(R Z2645 u123 123),Z3789⟩,⟨Z1005,Z1866,(R u120 Z2886 120),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4006,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1908 37),(R u121 Z2933 121)⟩,⟨⟨(R Z297 u69 69),Z4112,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u121 Z1271 121),(R (R Z2142 u10 10) u58 58),Z3331⟩,⟨Z645,Z1545,Z2439,Z3644⟩,⟨Z819,Z1757,Z2683,Z3874⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4035,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1110 85),(R u37 Z1970 37),(R u121 Z2981 121)⟩,⟨⟨Z400,Z4133,Z400,Z400⟩,(R u91 Z1384 91),Z2205,Z3436⟩,⟨Z702,(R u91 Z1591 91),(R u121 Z2516 121),Z3707⟩,⟨Z904,Z1787,(R u101 (R u85 Z2745 85) 101),Z3908⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4069,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u85 Z1168 85),Z2042,(R u64 Z3161 64)⟩,⟨⟨Z495,Z4158,Z495,Z495⟩,(R u85 Z1482 85),(R Z2271 u76 76),Z3509⟩,⟨Z743,(R u92 Z1643 92),Z2607,Z3759⟩,⟨(R Z962 u27 27),Z1819,Z2804,Z3951⟩⟩,⟨⟨⟨Z186,Z4087,Z186,Z186⟩,(R u120 Z1218 120),(R u57 Z2067 57),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨(R u91 Z550 91),Z1518,Z2340,Z3568⟩,⟨(R u12 Z788 12),Z1726,Z2650,Z3817⟩,⟨(R Z1014 u28 28),Z1870,(R u120 Z2897 120),Z3972⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
