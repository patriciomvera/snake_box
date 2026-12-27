import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2689477 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 13423108168) (lf 548869) (lf 548869)) (lf 16040583343) (lf 1794259) (lf 9445854497302812360888)) (node (node (lf 26939175854089) (lf 15436636262) (lf 26939175854089) (lf 26939175854089)) (lf 106115288703129) (lf 6510338135) (lf 3522833)) (node (lf 990895282853150860) (lf 9445602264933595545776) (lf 136904835915977) (lf 3408201)) (node (lf 783718705347707014) (lf 1925339) (lf 62129856946225) (lf 3391859))) (node (node (node (lf 2483200005) (lf 16912449571) (lf 2483200005) (lf 2483200005)) (lf 106114751783081) (lf 12617996332616565440534) (lf 1711436586065559612)) (node (node (lf 12013707411) (lf 131954818023496) (lf 12013707411) (lf 12013707411)) (lf 12685107379) (lf 1585320401457348688) (lf 3211559)) (node (lf 12953329809) (lf 55530236715013) (lf 9150666052578913616040) (lf 3424599)) (node (lf 128105521160357) (lf 15906480269) (lf 9445818463007429755056) (lf 3473789))) (node (node (node (lf 4764917767) (lf 105565196386356) (lf 4764917767) (lf 4764917767)) (lf 1466419) (lf 1646745) (lf 141304224751841)) (node (node (lf 1237015) (lf 136354475212896) (lf 1237015) (lf 1237015)) (lf 106115557187765) (lf 1603336999258325028) (lf 3178801)) (node (lf 29139809902597) (lf 98531217821735768159698950) (lf 62129722466349) (lf 3195235)) (node (lf 1925293) (lf 16040714383) (lf 2056419) (lf 117657408552976))) (node (node (node (lf 79791760605864921497911300) (lf 117660629778496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 103916265447603) (lf 1567320846287716428) (lf 3227907)) (node (node (lf 117657878806662) (lf 136355548954736) (lf 117657878806662) (lf 117657878806662)) (lf 12886466746) (lf 128108608413863) (lf 3350935)) (node (lf 8412490009117514285188) (lf 15638012103) (lf 7584211047) (lf 3309933)) (node (lf 11611185293) (lf 101553901350691461298487312) (lf 2007221) (lf 126454038577176)))) (node (node (node (node (lf 1335429) (lf 15033720928) (lf 1335429) (lf 1335429)) (lf 62125695688745) (lf 1810629) (lf 8389615675)) (node (node (lf 82209907356971112272592904) (lf 16107044931) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 106115288604825) (lf 794719) (lf 3408153)) (node (lf 1318945) (lf 9445602263833815416992) (lf 132506789388489) (lf 3539273)) (node (lf 26940786663433) (lf 6241787981) (lf 1657386792661942320) (lf 3408249))) (node (node (node (lf 11074084997) (lf 11274838056) (lf 11074084997) (lf 11074084997)) (lf 106114751766697) (lf 2040023) (lf 9445872513900345131228)) (node (node (lf 29138736029715) (lf 125358687682646) (lf 29138736029715) (lf 29138736029715)) (lf 9224227824150620029082) (lf 1585320401323032608) (lf 3408169)) (node (lf 123708011454609) (lf 15369609413) (lf 876643) (lf 3178845)) (node (lf 8560118009301034123428) (lf 7449747535) (lf 811091) (lf 3383707))) (node (node (node (lf 13355901063) (lf 117659824472116) (lf 13355901063) (lf 13355901063)) (lf 483379) (lf 16711950489) (lf 141304224555201)) (node (node (lf 1677910023) (lf 136354743648356) (lf 1677910023) (lf 1677910023)) (lf 139100906021045) (lf 9003074085041039229124) (lf 3391797)) (node (lf 55528894275589) (lf 127008023109831) (lf 110016824881924623630434348) (lf 3391845)) (node (lf 1532067) (lf 62128917192783) (lf 1859763) (lf 138548129792016))) (node (node (node (lf 110512261243017) (lf 15772155968) (lf 110512261243017) (lf 110512261243017)) (lf 9002857885867424759972) (lf 16980386013) (lf 3326211)) (node (lf 18143619768329) (lf 35738221944865) (lf 9076870068535266394278) (lf 3473729)) (node (lf 56628003282983) (lf 13490495625) (lf 7584210991) (lf 3244399)) (node (lf 1433647) (lf 132505178579089) (lf 2039929) (lf 136349643374616)))) (node (node (node (node (lf 1597575) (lf 15436374118) (lf 1597575) (lf 1597575)) (lf 62125695672361) (lf 1098999269451923604) (lf 16980599003)) (node (node (lf 7674638256168252850312) (lf 16912449603) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 864792845361676440) (lf 6376054863) (lf 3522841)) (node (lf 4362346513) (lf 680003) (lf 136905372803273) (lf 3260747)) (node (lf 1333091880732508168) (lf 7315497029) (lf 141303419314385) (lf 3506553))) (node (node (node (lf 13221798021) (lf 123156577386536) (lf 13221798021) (lf 13221798021)) (lf 106114751733905) (lf 15101255833) (lf 9335178535360133824700)) (node (node (lf 12147925139) (lf 131955757547606) (lf 12147925139) (lf 12147925139)) (lf 68723570860085) (lf 15504023779) (lf 3522857)) (node (lf 811043) (lf 47834058006599) (lf 1925347) (lf 3318163)) (node (lf 8560118009301034107016) (lf 7449862223) (lf 2023669) (lf 3506559))) (node (node (node (lf 40133852209159) (lf 12080472116) (lf 40133852209159) (lf 40133852209159)) (lf 12550824083) (lf 8255152219) (lf 141303419248833)) (node (node (lf 47830433718279) (lf 136354877866086) (lf 47830433718279) (lf 47830433718279)) (lf 139101174472885) (lf 9003074083391570215076) (lf 3408183)) (node (lf 99517413531813) (lf 1646665) (lf 139104396091597) (lf 3359079)) (node (lf 4094042157) (lf 62128917192781) (lf 16712114405) (lf 98966247473176))) (node (node (node (lf 11611021453) (lf 13423370312) (lf 11611021453) (lf 11611021453)) (lf 9002857885867424645268) (lf 16980353229) (lf 3457285)) (node (lf 1261025489527685128) (lf 175926222913568) (lf 9076870067985174806694) (lf 3178821)) (node (lf 3154436103) (lf 12175328519692063703106) (lf 110620845065368920025317422) (lf 3342703)) (node (lf 7449468967) (lf 8855446076609906966728) (lf 3080313) (lf 12080021539)))) (node (node (node (node (lf 1089541) (lf 16107044899) (lf 1089541) (lf 1089541)) (lf 62125695639569) (lf 1540282755446358086) (lf 2072701)) (node (node (lf 3422724115) (lf 125357748158536) (lf 3422724115) (lf 3422724115)) (lf 1531963) (lf 1843297) (lf 3178789)) (node (lf 53328528744465) (lf 1728707) (lf 9150666052579048063176) (lf 3178833)) (node (lf 101716705222823) (lf 15906513101) (lf 9445818464107210014896) (lf 3375485))) (node (node (node (lf 4764803079) (lf 15771959336) (lf 4764803079) (lf 4764803079)) (lf 7084346957107568115856) (lf 1843401) (lf 25636585566)) (node (node (lf 12147957909) (lf 126458870415456) (lf 12147957909) (lf 12147957909)) (lf 68723570810925) (lf 59930162274341) (lf 3260715)) (node (lf 1859747) (lf 56629748359175) (lf 62129722662989) (lf 3473761)) (node (lf 10994736881380318609442) (lf 16040730831) (lf 2056439) (lf 10939924496))) (node (node (node (lf 22541666230281) (lf 138550545711156) (lf 22541666230281) (lf 22541666230281)) (lf 1387141674136125476) (lf 1810525) (lf 1157561459784024256)) (node (node (lf 188423) (lf 16643981419) (lf 188423) (lf 188423)) (lf 12685058221) (lf 1612349146651181126) (lf 3522871)) (node (lf 125905424130181) (lf 1477224663142154308) (lf 8855504637150434525356) (lf 3506535)) (node (lf 7315365933) (lf 53331750363153) (lf 2072821) (lf 109961363914776))) (node (node (node (lf 96216999387271) (lf 15033983072) (lf 96216999387271) (lf 96216999387271)) (lf 170427658059798) (lf 1826911) (lf 3383707)) (node (lf 14698111123) (lf 141300197728433) (lf 128108608659625) (lf 3227975)) (node (lf 96218610196615) (lf 1695939) (lf 131407143362735) (lf 3457393)) (node (lf 16040468655) (lf 5839151123) (lf 16712114409) (lf 548899))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362001443) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452239) (lf 1728659) (lf 2056315)) (node (node (lf 26940249612297) (lf 1925187) (lf 26940249612297) (lf 26940249612297)) (lf 136902151184565) (lf 6510338135) (lf 3178773)) (node (lf 6375612439) (lf 9445602264933595545760) (lf 136904835915945) (lf 3424585)) (node (lf 1035923583015338118) (lf 1053962173398220994) (lf 62129856716849) (lf 3539315))) (node (node (node (lf 4630683653) (lf 16912769148) (lf 4630683653) (lf 4630683653)) (lf 132503030849705) (lf 9076798001593970114710) (lf 14020088513050138345532)) (node (node (lf 10403111059) (lf 136352864600136) (lf 10403111059) (lf 10403111059)) (lf 12819325083) (lf 12986944728738600452128) (lf 3309863)) (node (lf 15100813457) (lf 11953832472922519257092) (lf 1925227) (lf 3473751)) (node (lf 128104447385737) (lf 1695823) (lf 1007715) (lf 3506557))) (node (node (node (lf 4765048839) (lf 12080144436) (lf 4765048839) (lf 4765048839)) (lf 434227) (lf 2039961) (lf 141304224751809)) (node (node (lf 1677910035) (lf 138553498501216) (lf 1677910035) (lf 1677910035)) (lf 12953559227) (lf 1603340847750348836) (lf 3211569)) (node (lf 55528894308389) (lf 127007486189767) (lf 68726792429645) (lf 3309923)) (node (lf 1433763) (lf 1712209) (lf 2056403) (lf 15771762704))) (node (node (node (lf 92919001325703) (lf 123158187999296) (lf 92919001325703) (lf 92919001325703)) (lf 103915996995749) (lf 16980353243) (lf 3252619)) (node (node (lf 1253401) (lf 138554572243056) (lf 1253401) (lf 1253401)) (lf 12886466734) (lf 127008828350631) (lf 3375425)) (node (lf 8412526040113556504708) (lf 14027399365) (lf 62129856897103) (lf 3342701)) (node (lf 15906218149) (lf 132505178595529) (lf 16712130791) (lf 10201423896)))) (node (node (node (node (lf 1597573) (lf 15301640227) (lf 1597573) (lf 1597573)) (lf 35737416622097) (lf 1810581) (lf 1007707)) (node (node (lf 82209907429036952849055752) (lf 16107724912) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 136902151184553) (lf 6376087639) (lf 3424537)) (node (lf 2214797329) (lf 1597507) (lf 132506789388457) (lf 3162443)) (node (lf 26940786647049) (lf 7315529805) (lf 1657386792527724592) (lf 3424633))) (node (node (node (lf 11074117765) (lf 13087604776) (lf 11074117765) (lf 11074117765)) (lf 132503030833321) (lf 1761433) (lf 9445872513900345131196)) (node (node (lf 29138736029701) (lf 126458199326806) (lf 29138736029701) (lf 29138736029701)) (lf 1548349) (lf 9445746397716005126304) (lf 3424553)) (node (lf 303139) (lf 15369543813) (lf 1007723) (lf 3277149)) (node (lf 8560081976655523119240) (lf 6375989319) (lf 811059) (lf 3408255))) (node (node (node (lf 13356032135) (lf 123157382692916) (lf 13356032135) (lf 13356032135)) (lf 417811) (lf 16711753881) (lf 141303956250849)) (node (node (lf 204823) (lf 138553766936676) (lf 204823) (lf 204823)) (lf 16980091067) (lf 9003074085041039229092) (lf 3473717)) (node (lf 88253503491431971867082756) (lf 127007486173319) (lf 139104396091621) (lf 3424613)) (node (lf 1925307) (lf 53331750412305) (lf 1728691) (lf 10200834072))) (node (node (node (lf 7379454317793297612932) (lf 131954281152576) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 9002857885867424759956) (lf 1843421) (lf 3350935)) (node (lf 18143619751945) (lf 175926223011888) (lf 8781695141208057757862) (lf 3506497)) (node (lf 2751782919) (lf 15638077641) (lf 7449927759) (lf 3260783)) (node (lf 3288719399) (lf 132506252353737) (lf 3080313) (lf 138548666662936)))) (node (node (node (node (lf 1335443) (lf 876579) (lf 1335443) (lf 1335443)) (lf 62126769446957) (lf 1761367) (lf 16980598971)) (node (node (lf 7674638256168252833928) (lf 16913031292) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1116998273120764056) (lf 778327) (lf 3359007)) (node (lf 6509830161) (lf 811075) (lf 136905372803241) (lf 3293515)) (node (lf 1333091880732491784) (lf 7315628109) (lf 141303419314353) (lf 3539321))) (node (node (node (lf 1105927) (lf 125355600674856) (lf 1105927) (lf 1105927)) (lf 132504104607913) (lf 16711868617) (lf 9445872510601273245884)) (node (node (lf 12147925139) (lf 136353804124246) (lf 12147925139) (lf 12147925139)) (lf 35738221977645) (lf 8634112179769926238370) (lf 3162411)) (node (lf 1351843) (lf 56630151028807) (lf 2056427) (lf 3375457)) (node (lf 368675) (lf 7449731087) (lf 2056437) (lf 3539327))) (node (node (node (lf 22541666164741) (lf 15772057652) (lf 22541666164741) (lf 22541666164741)) (lf 837768498751226002) (lf 6241869851) (lf 1157563659344281824)) (node (node (lf 5838675991) (lf 138553901154406) (lf 5838675991) (lf 5838675991)) (lf 12953559213) (lf 9003074085041038983332) (lf 3424567)) (node (lf 125905692598437) (lf 44535120453701) (lf 139104396091565) (lf 3408231)) (node (lf 7315267629) (lf 53331750395921) (lf 2040053) (lf 105563317338136))) (node (node (node (lf 13758505101) (lf 14362001475) (lf 13758505101) (lf 13758505101)) (lf 3422871575) (lf 1810637) (lf 3482023)) (node (lf 1261025489527668744) (lf 1441187618913386528) (lf 132506789404901) (lf 3227973)) (node (lf 6912598055) (lf 1695949) (lf 132507192058063) (lf 3375473)) (node (lf 11142328842871013425166) (lf 8265082710607389065360) (lf 3080313) (lf 12080930868)))) (node (node (node (node (lf 1409359877) (lf 16107462768) (lf 1409359877) (lf 1409359877)) (lf 91880723694654925561987088) (lf 1540282755446358038) (lf 68726792364093)) (node (node (lf 5570207763) (lf 126457259802696) (lf 5570207763) (lf 5570207763)) (lf 4094124083) (lf 53332690051153) (lf 3227941)) (node (lf 53330676293657) (lf 1859779) (lf 8855486620552901755048) (lf 3244369)) (node (lf 128104984289447) (lf 14832738501) (lf 8892402629997261095088) (lf 3391869))) (node (node (node (lf 1543626759) (lf 131952670539816) (lf 1543626759) (lf 1543626759)) (lf 8855301943827497320616) (lf 2040033) (lf 25636487262)) (node (node (lf 12147925125) (lf 15033262176) (lf 12147925125) (lf 12147925125)) (lf 11658630518499585720364) (lf 1603340847750594628) (lf 3309867)) (node (lf 1351717) (lf 56630687948871) (lf 62129722662957) (lf 3490145)) (node (lf 1433773) (lf 14966972615) (lf 2023651) (lf 9664225296))) (node (node (node (lf 40133852274697) (lf 12885450816) (lf 40133852274697) (lf 40133852274697)) (lf 1387141674136125460) (lf 68725987057755) (lf 3162371)) (node (node (lf 712727) (lf 16644923512) (lf 712727) (lf 712727)) (lf 139100905971885) (lf 1612349146651181094) (lf 3391803)) (node (lf 125906229502117) (lf 1477220814650114056) (lf 9298240007368015970476) (lf 3539303)) (node (lf 11879686309) (lf 62127843385361) (lf 16980549813) (lf 117657945423896))) (node (node (node (lf 113811198713999) (lf 15301640259) (lf 113811198713999) (lf 113811198713999)) (lf 20804059158) (lf 53332690034775) (lf 3178761)) (node (lf 119859250946194) (lf 141300197695665) (lf 136905372803303) (lf 3293511)) (node (lf 127005338443943) (lf 1794255) (lf 1080995317913600174) (lf 3482023)) (node (lf 12819226791) (lf 6107586579) (lf 17249018089) (lf 1335363))))) (node (node (node (node (node (lf 1106053) (lf 14362632278) (lf 1106053) (lf 1106053)) (lf 1450033) (lf 14698602707) (lf 1024123)) (node (node (lf 44533509398537) (lf 1597547) (lf 44533509398537) (lf 44533509398537)) (lf 136901614280873) (lf 6510338127) (lf 3277077)) (node (lf 1288081172622163990) (lf 9445602264933595480224) (lf 128108608430249) (lf 3457353)) (node (lf 1384489) (lf 1679437) (lf 1657386792662171728) (lf 3252619))) (node (node (node (lf 4630814725) (lf 98967321215016) (lf 4630814725) (lf 4630814725)) (lf 106114751783057) (lf 1843415) (lf 1711436585126035516)) (node (node (lf 7748434236364146507923) (lf 138551887888456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824091) (lf 1585320401457348640) (lf 3326247)) (node (lf 15101075617) (lf 11953940561512599404548) (lf 893035) (lf 3490135)) (node (lf 128105521225897) (lf 5436465223) (lf 1007699) (lf 3539325))) (node (node (node (lf 11208302727) (lf 13087703092) (lf 11208302727) (lf 11208302727)) (lf 3959857203) (lf 16711950537) (lf 141304224686305)) (node (node (lf 1677910035) (lf 15772450916) (lf 1677910035) (lf 1677910035)) (lf 139101174472891) (lf 128108474179749) (lf 3260721)) (node (lf 55528088969221) (lf 127008023060679) (lf 68726792429613) (lf 3342691)) (node (lf 1532079) (lf 53331750412361) (lf 2056371) (lf 131951059927056))) (node (node (node (lf 92919001391241) (lf 125357211287616) (lf 92919001391241) (lf 92919001391241)) (lf 103916265447589) (lf 1810651) (lf 3260675)) (node (node (lf 18143619768341) (lf 138555109113976) (lf 18143619768341) (lf 18143619768341)) (lf 12819316910) (lf 131407143297191) (lf 3408193)) (node (lf 1368103) (lf 114912455598217) (lf 62129856897071) (lf 3162479)) (node (lf 15906349229) (lf 132506252353743) (lf 16712130775) (lf 15771828248)))) (node (node (node (node (lf 1204359) (lf 15302156388) (lf 1204359) (lf 1204359)) (lf 62126769446959) (lf 1613973) (lf 1007675)) (node (node (lf 6493974569610265067656) (lf 16643981379) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 136902151184537) (lf 6376087639) (lf 3473689)) (node (lf 4362346521) (lf 565315) (lf 136904835899593) (lf 3195211)) (node (lf 1333091880732508196) (lf 5436448781) (lf 132507057856721) (lf 3449251))) (node (node (node (lf 13221601413) (lf 109962437656616) (lf 13221601413) (lf 13221601413)) (lf 106114751766673) (lf 15101255881) (lf 9445872513900345000124)) (node (node (lf 1243006692703223812) (lf 14362173526) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 35738222026805) (lf 6913040483) (lf 3457321)) (node (lf 319523) (lf 8412634141899923931268) (lf 1941739) (lf 3293533)) (node (lf 8560118005452542083208) (lf 7449731143) (lf 679987) (lf 3441023))) (node (node (node (lf 1122313) (lf 125356405981236) (lf 1122313) (lf 1122313)) (lf 12550840499) (lf 1117015867253129368) (lf 141303956250817)) (node (node (lf 5838675991) (lf 15772467302) (lf 5838675991) (lf 5838675991)) (lf 106115557138605) (lf 8707908163813707907236) (lf 3522869)) (node (lf 88255274378863047984037892) (lf 127008023044231) (lf 132507057823949) (lf 3457381)) (node (lf 1053944579064430754) (lf 53331750395977) (lf 9224480056518695862450) (lf 10939990040))) (node (node (node (lf 1207006484530044932) (lf 136352327729216) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 9002839869819446395028) (lf 139103322218701) (lf 3416479)) (node (lf 1261025489527685140) (lf 175926223011872) (lf 9076843046387410583718) (lf 3522881)) (node (lf 6912548903) (lf 630851) (lf 7449927727) (lf 3285391)) (node (lf 7449485359) (lf 132505178546321) (lf 3080313) (lf 11274616867)))) (node (node (node (node (lf 1597587) (lf 1335403) (lf 1597587) (lf 1597587)) (lf 35737416572945) (lf 52232641470535) (lf 16846119099)) (node (node (lf 1543675923) (lf 117661166649416) (lf 1543675923) (lf 1543675923)) (lf 1116994424494424216) (lf 778319) (lf 3490079)) (node (lf 6510092321) (lf 1614019) (lf 132506789159081) (lf 3342667)) (node (lf 97318121824421) (lf 6241755149) (lf 132506789224625) (lf 3187075))) (node (node (node (lf 1543577607) (lf 126455112319016) (lf 1543577607) (lf 1543577607)) (lf 132503030800529) (lf 14430052505) (lf 210014909087838)) (node (node (lf 12147957909) (lf 138552827412566) (lf 12147957909) (lf 12147957909)) (lf 68723839311925) (lf 1876069) (lf 3195179)) (node (lf 1368227) (lf 56630687899719) (lf 1941613) (lf 3408225)) (node (lf 385059) (lf 100949364644900102929432590) (lf 2007267) (lf 83572547584016))) (node (node (node (lf 40133852209157) (lf 131953475846196) (lf 40133852209157) (lf 40133852209157)) (lf 1482805) (lf 6376087635) (lf 1157563659344150720)) (node (node (lf 188435) (lf 16107044971) (lf 188435) (lf 188435)) (lf 139101174472877) (lf 1892455) (lf 3473719)) (node (lf 99517145063557) (lf 40136939708425) (lf 139104127590605) (lf 3424615)) (node (lf 4094009381) (lf 62127843418129) (lf 16712114357) (lf 10201096216))) (node (node (node (lf 918828891648401540) (lf 14362894422) (lf 918828891648401540) (lf 918828891648401540)) (lf 20804157478) (lf 2072797) (lf 3514795)) (node (lf 6789122479188201341064) (lf 141300197744825) (lf 136904835916005) (lf 3293509)) (node (lf 6912532487) (lf 1679555) (lf 132507192058031) (lf 3408241)) (node (lf 11879702695) (lf 1728595) (lf 3080313) (lf 12885426211)))) (node (node (node (node (lf 2483101701) (lf 16643981347) (lf 2483101701) (lf 2483101701)) (lf 91882494582086001678942224) (lf 1540278906820018198) (lf 1711436586065690716)) (node (node (lf 1812127763) (lf 13422649416) (lf 1812127763) (lf 1812127763)) (lf 8254890043) (lf 53332690051105) (lf 3309861)) (node (lf 53330676293649) (lf 1613893) (lf 9150634525732254580904) (lf 3277139)) (node (lf 101716705222821) (lf 15906480325) (lf 9445818464107209818288) (lf 3416479))) (node (node (node (lf 2617368583) (lf 136350717116456) (lf 2617368583) (lf 2617368583)) (lf 8855234388183685070992) (lf 1843353) (lf 210014909087838)) (node (node (lf 1482901) (lf 15772418144) (lf 1482901) (lf 1482901)) (lf 11658900736126696767532) (lf 1603340847750594596) (lf 3326251)) (node (lf 29140078370853) (lf 98530627489893313900199942) (lf 68727060930637) (lf 3514795)) (node (lf 1417379) (lf 16040714439) (lf 2023635) (lf 13087408144))) (node (node (node (lf 40134926016521) (lf 13087801408) (lf 40134926016521) (lf 40134926016521)) (lf 1387137825643986964) (lf 68725987057741) (lf 3187075)) (node (node (lf 5838659591) (lf 16912449643) (lf 5838659591) (lf 5838659591)) (lf 16980091061) (lf 1612345298024710182) (lf 3178813)) (node (lf 125906229436549) (lf 1477224663142154248) (lf 9298226494919463764140) (lf 3178861)) (node (lf 15906250925) (lf 62128917192721) (lf 2007269) (lf 123155503644696))) (node (node (node (lf 113261375774854) (lf 15302418532) (lf 113261375774854) (lf 113261375774854)) (lf 170427658059798) (lf 6510338139) (lf 3260685)) (node (lf 990895282853200020) (lf 141300197695649) (lf 132506789404873) (lf 3342663)) (node (lf 127004935774343) (lf 1925327) (lf 1076488969238724782) (lf 3539313)) (node (lf 16040452263) (lf 12470404365078690807826) (lf 17249018041) (lf 1597603))))) (node (node (node (node (node (lf 1204357) (lf 15033172003) (lf 1204357) (lf 1204357)) (lf 35737416622121) (lf 1728709) (lf 8389615707)) (node (node (lf 44533509529617) (lf 1925315) (lf 44533509529617) (lf 44533509529617)) (lf 136901614280857) (lf 6510338127) (lf 3375385)) (node (lf 1288081172622131214) (lf 9445602264933327044768) (lf 136905372803301) (lf 3490121)) (node (lf 26940786663461) (lf 5436448837) (lf 1657386792662171696) (lf 3375481))) (node (node (node (lf 78582687194285503361908741) (lf 105564391079976) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 132504104607919) (lf 1761481) (lf 141304224653533)) (node (node (lf 1220629) (lf 123159664394326) (lf 1220629) (lf 1220629)) (lf 16845856923) (lf 1585320401457250336) (lf 3375401)) (node (lf 106113677861009) (lf 15369576645) (lf 909419) (lf 3539287)) (node (lf 6789194545579406164104) (lf 6376005711) (lf 1007667) (lf 3359103))) (node (node (node (lf 13355786375) (lf 109963242962996) (lf 13355786375) (lf 13355786375)) (lf 3557187603) (lf 15101141145) (lf 141304224686273)) (node (node (lf 47830433718291) (lf 131956697071716) (lf 47830433718291) (lf 47830433718291)) (lf 12685107381) (lf 130307497435301) (lf 3375413)) (node (lf 55528894341157) (lf 127007083520135) (lf 110016382146554406048989228) (lf 3375461)) (node (lf 1925295) (lf 62127843434569) (lf 1859795) (lf 136349106503696))) (node (node (node (lf 110512261177481) (lf 126456722931776) (lf 110512261177481) (lf 110512261177481)) (lf 6936804533563976614036) (lf 16980353243) (lf 3293443)) (node (lf 13745439023113) (lf 1581121) (lf 9076870068535266394310) (lf 3440961)) (node (lf 3154452519) (lf 15638012101) (lf 7584211023) (lf 3211631)) (node (lf 15906218125) (lf 132505178595473) (lf 16577781975) (lf 131951596797976)))) (node (node (node (node (lf 1335431) (lf 15435874339) (lf 1335431) (lf 1335431)) (lf 35737416605737) (lf 14832672917) (lf 8255135803)) (node (node (lf 7674638256168252850316) (lf 16644595832) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 136901614182553) (lf 778331) (lf 3490073)) (node (lf 6509830169) (lf 581699) (lf 136904835899561) (lf 3244363)) (node (lf 1333088032240467976) (lf 6241755205) (lf 141303419347121) (lf 3473785))) (node (node (node (lf 11074183301) (lf 117659019165736) (lf 11074183301) (lf 11074183301)) (lf 132504104607917) (lf 16711950551) (lf 9445872513899808129212)) (node (node (lf 1243022085866012676) (lf 15772336214) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 68723839311931) (lf 106993846205060452603936802) (lf 3506473)) (node (lf 417827) (lf 1630279) (lf 1958123) (lf 3342685)) (node (lf 8560118009301034123400) (lf 5302181903) (lf 1666398938913718322) (lf 3473791))) (node (node (node (lf 22541666164743) (lf 126455917625396) (lf 22541666164743) (lf 22541666164743)) (lf 12148170899) (lf 6376104027) (lf 141303956119745)) (node (node (lf 1677910023) (lf 131956831289446) (lf 1677910023) (lf 1677910023)) (lf 12953559221) (lf 9003056068993060733092) (lf 3359031)) (node (lf 88255274414894044026257412) (lf 7896134315035445444742) (lf 132507057823917) (lf 3539301)) (node (lf 3288703013) (lf 62127843418185) (lf 16980582645) (lf 92369177608216))) (node (node (node (lf 9731940485) (lf 13422362691) (lf 9731940485) (lf 9731940485)) (lf 9002857884217955877012) (lf 16980386013) (lf 3449251)) (node (lf 1261021641035644936) (lf 1441187618913386528) (lf 9076870068535266164902) (lf 3547567)) (node (lf 56627600613383) (lf 745551) (lf 7449731119) (lf 3309935)) (node (lf 3154436111) (lf 132506252353681) (lf 3080313) (lf 11275624488)))) (node (node (node (node (lf 873787397950718084) (lf 1925283) (lf 873787397950718084) (lf 873787397950718084)) (lf 62126769446953) (lf 52232641372183) (lf 1135045110511911098)) (node (node (lf 1812111379) (lf 123158724870216) (lf 1812111379) (lf 1812111379)) (lf 1116998273120665752) (lf 123160269373646) (lf 3522847)) (node (lf 35736342700049) (lf 1630403) (lf 136904835670185) (lf 3359055)) (node (lf 101716168335525) (lf 14027432133) (lf 9445818464107210014928) (lf 3219847))) (node (node (node (lf 2617319431) (lf 11275165736) (lf 2617319431) (lf 2617319431)) (lf 132504104607889) (lf 16711868569) (lf 25636585582)) (node (node (lf 1253525) (lf 125359358771296) (lf 1253525) (lf 1253525)) (lf 68723839311917) (lf 55531981545509) (lf 3244331)) (node (lf 1466531) (lf 47833655336967) (lf 68727060930661) (lf 3440993)) (node (lf 483363) (lf 14027448519) (lf 2007219) (lf 9663963152))) (node (node (node (lf 40134925950981) (lf 136351522422836) (lf 40134925950981) (lf 40134925950981)) (lf 33538661720085) (lf 16846119067) (lf 1157563658807279808)) (node (node (lf 5838659603) (lf 16108052592) (lf 5838659603) (lf 5838659603)) (lf 16980123837) (lf 61029808136231) (lf 3506487)) (node (lf 125906229469349) (lf 44535120437257) (lf 139104127590573) (lf 3457383)) (node (lf 7315234853) (lf 62128917192777) (lf 16980549861) (lf 13087473688))) (node (node (node (lf 9961593105863934074886) (lf 15033172035) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 20804157462) (lf 16980353229) (lf 3547567)) (node (lf 1269787) (lf 106115557171377) (lf 128108608659657) (lf 3342661)) (node (lf 88859811084653856798556166) (lf 1925325) (lf 132507191861423) (lf 3441009)) (node (lf 12819243183) (lf 6107619411) (lf 16712130793) (lf 12886237248)))) (node (node (node (node (lf 4630585349) (lf 16644333688) (lf 4630585349) (lf 4630585349)) (lf 91882494649641645491191824) (lf 1540282755446259734) (lf 1711436586065690684)) (node (node (lf 5570224147) (lf 15772221512) (lf 5570224147) (lf 5570224147)) (lf 11585104750433446281242) (lf 53332555735073) (lf 3326245)) (node (lf 12953329817) (lf 55530505183301) (lf 9150666052579047833768) (lf 3359063)) (node (lf 128104984289445) (lf 13758931085) (lf 9445818464106941382832) (lf 3441021))) (node (node (node (lf 2617434119) (lf 138549740404776) (lf 2617434119) (lf 2617434119)) (lf 8855301943827497320592) (lf 2040009) (lf 141304224751857)) (node (node (lf 12147925125) (lf 131956428636256) (lf 12147925125) (lf 12147925125)) (lf 11658900734477227950124) (lf 13134568224772871192612) (lf 3457327)) (node (lf 55528357437477) (lf 98531217785703672605851654) (lf 68727060930605) (lf 3539297)) (node (lf 1532077) (lf 13893165199) (lf 2023603) (lf 109960827043856))) (node (node (node (lf 40134926082057) (lf 109964048269376) (lf 40134926082057) (lf 40134926082057)) (lf 1387141674136010772) (lf 1567305453124927564) (lf 3195139)) (node (node (lf 83573018345606) (lf 16913358972) (lf 83573018345606) (lf 83573018345606)) (lf 16980091053) (lf 1612349146650951718) (lf 3309885)) (node (lf 6641602578041397330052) (lf 1477224663142137864) (lf 1957999) (lf 3195245)) (node (lf 12684992677) (lf 101553310987325458780586000) (lf 16443547829) (lf 125354526933016))) (node (node (node (lf 1187857) (lf 15435874371) (lf 1187857) (lf 1187857)) (lf 106115288703145) (lf 53332690001999) (lf 3293455)) (node (lf 990895282450497676) (lf 7121298999747529801888) (lf 132506789404841) (lf 3375433)) (node (lf 127005338427527) (lf 1794243) (lf 1974385) (lf 3359091)) (node (lf 12819226767) (lf 1761491) (lf 16712016057) (lf 13422362659))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c2473c3350831 0x1e3439b48e988ea 0x23b625288eb8d16 0x99e13385b704e1) (w 0x18e2477c0bb02aa 0x169431c48f18c0a 0x1d263ce874891e7 0x1c7c20f48f58eea)) (q (w 0x23de07886870cf2 0x18ba03ac39f00e9 0x107a317c6330b66 0x1ea438f46338906) (w 0x23ee3d486ce91f3 0x3b413b88fd8d0e 0x122447848ff8486 0x240e3ce879a9203))) (q (q (w 0x241e30e89058e6a 0x242602780530005 0x133626685b509a5 0x5340dc816704e9) (w 0x197433186990d6e 0x134e001865b0cc2 0x242e2df85c909d1 0x9da486c5610c6d)) (q (w 0x1b5c487c6390b4e 0x1c9433786750f5a 0x16b420d49118e42 0x245612182769227) (w 0x1ea43d3491781b6 0x107248dc7991233 0x240c3ba491d81b6 0x18ca48fc5850c3a)))) (q (q (q (w 0x168c31e4633819a 0x17542ed88e49243 0x190c32088629247 0x249e2dc8628924b) (w 0x215c494c43f108d 0x21b421f885e9257 0x110c22088a2925b 0x1fa421f87d8925f)) (q (w 0x1ea43c34931925e 0x17c2499c5ef0f4e 0x1cdc49ac66f0f16 0x248649084d8926f) (w 0x1c3249cc79d0dc9 0x1ea4399493b8f2e 0x129c49fc7a7127b 0x19e43bf85ae9283))) (q (q (w 0x19e43d386388eff 0x1dec39149438dc6 0x23ec36349458eae 0x25262a584c8928f) (w 0x1cea49ec93d0e3d 0x252e375873b8e7a 0x24e4364494d894e 0x25463028634929f)) (q (w 0x10644a9c5a50c69 0x255e4a0863892ab 0x256633687890be1 0x7324adc6050c6d) (w 0x4cc0a88157118a 0x24d649a86e692bb 0x1b8c178495f85e2 0x1b8a4b0c7a70cf2))))) (q (q (q (q (w 0xbc413a896391f6 0x259e11481cc92cb 0x90c12e89590d91 0x25a600e801b12b3) (w 0xc220f7c1ef04e9 0x1b3c13a496b8466 0x25be121825c92db 0x18da4b8c7a90ee5)) (q (w 0x152c31749738b4e 0x16dc2e2862a92eb 0x25e649b84a692ef 0xdc435d87310e25) (w 0x93c135497b8372 0x2cc00b497d8166 0xebc1d9895492ff 0xece168862c875f))) (q (q (w 0x1af24aac2ab0c59 0x1e2235ec1b90cd6 0x10624c0c6c90f3a 0x16ac260498391e6) (w 0xb742ed862c930b 0x262630981cc930f 0xbc24c5c481094d 0x24fc478494d929a)) (q (w 0x263e2b0863a931b 0x1b224c8c1db0399 0x223c00b49938f3a 0x1544317488f903e) (w 0xb74135447788ee 0x18ea4cac0bd0bb2 0xa14300496192c2 0x4cc09a81ac932f)))) (q (q (q (w 0x266e29a862e9333 0x2676373878d0f15 0x1d1c4cfc7a90ea1 0x268e30586389343) (w 0x6e24d2c5a70c71 0x25c43d346bb8d76 0x18da4d3c58912e3 0x19cc3c749a992e2)) (q (w 0x1624339c7790bda 0x26b623789869357 0x6c24d7c55f0c75 0x106a4d8c22902a2) (w 0xb5c18449b391e6 0xd0c44a49b5823e 0x258c17649b78692 0x26ee3c6879e9373))) (q (q (w 0xbb24bfc0bf12fd 0x26f6364866d0dca 0x187a4dfc6050c41 0x26f412c49c18c0a) (w 0x27162ae859a9387 0x271e33c87a71201 0x272633c87a711e1 0xbb24b6c67912d9)) (q (w 0x7d417f49cb8dc6 0x26e413a49cd83f6 0x24e649c879a939f 0x2746364879d0d51) (w 0x274e355878d0dcd 0x17324eac327099d 0x120420c49d78c2a 0xdc449d876693b3)))))) (q (q (q (q (q (w 0x260a4edc5711277 0x19bc33a87ad0e4a 0x120413a86d30dae 0x260e3c687208ceb) (w 0x18e44eec4190f5a 0x120433a85a70b5a 0x277e08a82f08ceb 0x1cdc4f0c78d0e05)) (q (w 0x2796253835d13c7 0x1b4a4f3c1650ce9 0x9d4369c7ad0f1a 0x36c13c49e98c72) (w 0x27b602e87b493d7 0x1adc4f7c7850cc1 0xcbc4f349f18006 0x27ce21487db13cf))) (q (q (w 0x1aaa4fac2db0399 0x27de3bb86ab8f1a 0x27d24fcc4590821 0x27bc38742c98592) (w 0x63a4f7c3710006 0x241c25049f5804a 0x24164828620920f 0x12f24fdc24304b1)) (q (w 0x25b437f49fd8b46 0x28062d5827493ff 0x129a501c24304e9 0xb7c0e64a058912) (w 0x50c26042cb8596 0x19a6335866885bf 0x602335c9c70f31 0x28260258a07826a)))) (q (q (q (w 0x12243d8873b0941 0x1cd42524a0b9202 0x1c92506c4890cda 0x283e36b87258e7a) (w 0x23c2508c1430319 0x181430e4a1388f2 0x285e24489e8942b 0x285a50cc4890c71)) (q (w 0x50c2614a178c0a 0x28761eb84a69437 0x129450fc94b05d9 0x288e1eb84a89443) (w 0x602482c9050949 0x187a512c1f50332 0x1c7c3194a279272 0xd7437f871f8cf2))) (q (q (w 0x28a619783d700be 0x107c507ca0f04f1 0x28ae24080d30486 0x28a44124a2d865e) (w 0x2152495ca2d1256 0x14fc30f4a2d9456 0x28be39e87068a7f 0x6441ae8a318d5e)) (q (w 0x187a519c21707ae 0x19dc3484a358b02 0x28de1218a168d23 0xbc251cc05f06b9) (w 0x17544cb4a3b8236 0x198c3308002932f 0x28fe2e884c8947b 0xc060fd81f50601))))) (q (q (q (q (w 0xc12520c3f30b2d 0x3ca521c1fb03ea 0x17c087848911da 0x28ce02f8a3291db) (w 0x1292522c3c30b3d 0x28343cd4a478912 0x101620289d6941b 0x18724ebc05f06b5)) (q (w 0x19dc3584a498722 0x1b6633b86d88d63 0x93c00b4a4b84ea 0x732526c26b11de) (w 0xf5c1ae4a4f82f6 0x1b32529c05f14a3 0x27c40dc46778cee 0x27c64f184a88d9b))) (q (q (w 0x6e252ac3d706b1 0x1c3c1b846b78d6e 0x295e16081cc8e1f 0x29661358241142d) (w 0xb6616c82c70399 0x1de252dc285149a 0x171413747798ef6 0x1a2252fc98714bb)) (q (w 0x1aa2530c6c90f3a 0xa2c3004a638e92 0x1c12532c5cf0c86 0x90c4ff47058ef6) (w 0x26964d2827493ff 0x1e9e33c86cf0f4e 0x299e08d84a70e66 0x2812534c3d70912)))) (q (q (q (w 0x155c2654a6b821e 0x29be065827a94db 0x29c613d88fd01e1 0x196e32e865b0005) (w 0x197602f89ff14a1 0x1ab24ffc8f90d8d 0x283c20e4a738ef6 0x4d452d818094eb)) (q (w 0x29660b28a5894b7 0xc53bc0cf01e1 0x198633186611212 0x1a2a331c10f01e1) (w 0x2426373868b8f1a 0x289253cc6751091 0x59413d4a25826a 0x29f6240891094f7))) (q (q (w 0x29fe21489e710c1 0x2a0618b843f069d 0x167c4178a331161 0xcbc1db8349136e) (w 0x2a0e2148a80936f 0x13940258165136e 0x29fc4f389f309c2 0x18ba542c1f502f6)) (q (w 0xedc1a74a8788ea 0x2a2618b859f087e 0x104c544832f1459 0x129c38f8732945b) (w 0x218453488948e3f 0x10fc4f981650852 0x2a244584a6993ce 0x66453484291513))))))) (q (q (q (q (q (q (w 0x178c30084e50096 0x28244f385cf09c2 0x28b45444199950a 0x212432e88949413) (w 0x90c13c465d905e 0x2824495865c945b 0xcbc2f48429087e 0x6645328283144a)) (q (w 0x12c0b285e30c02 0x173c4f984e509c2 0x20bc51988948333 0x22ba32ec8611162) (w 0x160c253492b8cea 0x22541eb88b09413 0x2896197867514ce 0x28944208a2b10c1))) (q (q (w 0xcbc2448429087e 0x18fc32189f302ca 0xb245264a258332 0x173c09a817b050a) (w 0xc5c214834e8593 0xd2433a865c9467 0x594197843f1466 0x664025863f0c86)) (q (w 0x299a526c18513e6 0xf5c1a4865d0902 0x20ec21f882d1466 0x12c0b2832f104e) (w 0xb24214892a94cb 0x28944bf8a4d14ca 0xc5c0cc86430c7e 0x12c0b28135065e)))) (q (q (q (w 0xdf452d419993e6 0x5ec214843f069e 0x4d4025897f0baa 0x1eb448042c9862e) (w 0x120420f87210cde 0x20bc069883f065e 0x66416489f30852 0xdec0cc86168cdf)) (q (w 0x1c860258317069e 0x1972495c32b099d 0x24ac2ae859b13ce 0x1c842e68403002e) (w 0xcbc141826104ca 0x139427081650bc6 0x4d42ea89f309c6 0x7140dd81990592))) (q (q (w 0xd3c1db837303ea 0x12c0e3843f062e 0x229451488e284c3 0xb3c32b465d916a) (w 0x24ac390c55d0b36 0x1264136824f002e 0xd3c1db837312fe 0x238e2ea8601062e)) (q (w 0x100c00b815d0e41 0xd3c1db83730b9a 0x98c2ea8601062e 0x7d421f826111c6) (w 0x66424c81bb038e 0x12c27084e509c6 0x1072130c5e3026a 0x185c13042638b5a))))) (q (q (q (q (w 0xd3c1bd81c50332 0x12c0e3843f062e 0x279c4db42618852 0x13840b285fd14fe) (w 0x12c18b834f09ca 0x5744e244e393e6 0x99c12780170cae 0x138c2ea860104d6)) (q (w 0x25fc27284e10bc6 0x12640cc82c9026a 0xdcc13081f50376 0xc5c214834f076e) (w 0x138602581c7087e 0xc043268a590cb9 0x98421484e10506 0x25fc2ea89f3087e))) (q (q (w 0x66418b81350096 0x17c07842618cde 0xb2413081808603 0x3c20c0c04b026a) (w 0x174426542618196 0x138605580f28593 0x9e2271c143031d 0x22d2272c6790d9e)) (q (w 0x6642148a371456 0x666197816513e6 0x24230bc04b1501 0x169c310465d809a) (w 0x19b4364879b04b6 0x185e21486168cdb 0x19be20f893d094d 0x19e612d80a70821)))) (q (q (q (w 0x20ba364c05f09c5 0x66453c46cf8902 0xd240c0832f02ca 0x181431141818c2e) (w 0x60622181808333 0x234048807307e1 0x1dec36a8a02811b 0x1ea435343f18d5a)) (q (w 0x188e03280908c2f 0x285a356c63f0b3d 0xa942e6472182ca 0xb3452b42a5854e) (w 0x188e11a8622859b 0xb0e16182d30399 0xb4e31a89710b0d 0x1e6e178896304f5))) (q (q (w 0x632471c39d0995 0x124c31c493d8d62 0x25fe2d584bc92c7 0x17c0c849b784ba) (w 0x279e4d48586938b 0x27ce19a8493083d 0x18ac2e281db04d1 0x158431a4a2583ba)) (q (w 0x269e4d386349453 0x13b2515c78d0f59 0x28de2f184f50962 0x293625d85a30c39) (w 0x295e02f80590f7d 0x296616888df0599 0x9a252dc31d09a1 0x6fe0df824d02c2)))))) (q (q (q (q (q (w 0x25ea532c3bd0af5 0x1dda534c56b0ada 0x1d542c38a798f1a 0x1e343d6863694ff) (w 0x5b426f8a818eaa 0x136a542c5610c0a 0x12b42b0853714fe 0x2a2624988f094ff)) (q (w 0x1c8c13e85ad0841 0x13743ab877b0daa 0x136213ec335095a 0x15842c34a8b8ac2) (w 0x1d2e3c6874a951b 0x2a3e44f851111ad 0x18aa548c3ef0f81 0x28ac3aa4a938a6a))) (q (q (w 0x269e30289a69457 0x1d423abc77b0ead 0x14dc30f46178c2e 0x2a5619784f08ea3) (w 0x1d3254bc3570985 0x2d4133474d8ef6 0x12602484f09533 0xd7c2c58a790e05)) (q (w 0x18844dd878a8e07 0x2a6e30289bb8bd6 0x107c54ec8f90f0d 0x106a54fc3350bd6) (w 0x23c2550c5eb153a 0x152c3154aa39266 0x2a9e2b084da954b 0x26424d6c6491359)))) (q (q (q (w 0x11c276499183ee 0x9c412689909553 0x17aa138c30904d6 0x1c1e383873d0f22) (w 0x9a24c8ca9d0bd5 0xd7a54ec5b50b92 0x17241364aab863a 0x179c2784aad8b6a)) (q (w 0x19a63348002955f 0x12c427985e709d9 0x2ace25684da9563 0x1e2a55ac7870bd5) (w 0x14dc513478b94f2 0x1bb637786ec94f3 0x137255bc02b0201 0x18c255cc335095a))) (q (q (w 0x2af629a8abb8c06 0x2afe45082190f7d 0x1d52515ca2b0c75 0xb140e647558f1a) (w 0x12c4273478d85aa 0x2b0e2af84f09583 0x18aa34bc6ef0d2d 0x9ac13885c50a5a)) (q (w 0x582138c2d10606 0x1d2562c02b03c2 0x4cc5624075805a 0x94e09b8252958b) (w 0x12ca2bec52f0af9 0xc5c1a744b38636 0xcb618a832c869f 0x15ea0c1c1350305))))) (q (q (q (q (w 0x14b42ac457b8a5e 0x156e296855a8ab3 0x5822aec52d0ab9 0x4cc0af41618266) (w 0x58e099816282bf 0x1522532c52f14c9 0x14942a345498a4a 0x5de09681768a8f)) (q (w 0xc921fec31107f9 0xc3c19e4325861a 0xd061878340867b 0x52a19fc30f067d) (w 0xc34191414b8256 0x15c629385708647 0x532257c529095d 0x4ac0a7414d8256))) (q (q (w 0x26c613f89b0829f 0x29b24eac5dd13a9 0x17744954a6d8bae 0x27ce06689f29257) (w 0x2892563c0db04f5 0x7240df4a2585b6 0xebe24883ae837f 0x134a534c52714d1)) (q (w 0x199c00144d38256 0x197e32f80028ccf 0x9a001c6650005 0x1acc0dc40278ce2) (w 0x19c635a81b88ccb 0x7ca0dcc6b90371 0x1b6c14f41f38d7e 0x1ace3858370853f)))) (q (q (q (w 0xdc235ac70d06e1 0x1c4c1b846b98e22 0xdc638a83708d7f 0xff21dac7170769) (w 0x1d1425743fd8e3a 0x1c2e3a084ae8db7 0x16ba257c743095d 0x1e0c2d7470d8f02)) (q (w 0x1a4e3d486928b5f 0xa7a1dac7a90769 0x1e74386429f8f3a 0x9e3bd80268e1b) (w 0x1a3a0f9c77b03e5 0x1cf434a468f8e7a 0x1a0637786808d2b 0x1992377c7950ec9))) (q (q (w 0x1e5435946658f2a 0x1c463cb875e8d67 0x19c232fc7970cbd 0x1e5c35a46718f2e) (w 0x1c2e3cb870a8d6b 0x1bca34dc7850d35 0x1e1437c46f38f0a 0x1c4e3b6876a8df3)) (q (w 0x1b1233ec76d0cf9 0x1db400146c58eda 0x6e63b681b88007 0x19fa35cc76d0d71) (w 0x1cc437a467f8e62 0x1bee39886fa8deb 0x199a38ac7310e59 0x1cc435f46678e62)))))))) (q (q (q (q (q (q (q (w 0x1a7e370869e8d7f 0x5a352c6e10d49 0xde400b46e1910e 0xc6618c801686f3) (w 0x5a18ac315002d 0xc2c00b4717910a 0xc5e18b80168617 0x5a18dc31b002d)) (q (w 0xdfc00b437586ea 0x1c76415801686ff 0x5a396c87d002d 0x217400b473190e2) (w 0x1d0644980168e7b 0x5a3a1c88b002d 0x220400b474590ea 0x1d963eb80168ebf))) (q (q (w 0x5a3b5c879002d 0x1ef400b476d908a 0x5600a8382802f 0xe0a3bdc7fd0705) (w 0x441c1400b8016 0xe0e40b877a8023 0x12ca370c8170dc1 0x205438b44b38272)) (q (w 0xc2e3fd830a8e2f 0x1b6a18dc1390635 0x4c425746db8262 0x1c2e098870a895f) (w 0x1cb238ec7ef0e39 0x2004398472d901a 0x1cf63fb873c8e63 0x1d0a3a0c8230e81)))) (q (q (q (w 0x20143a247439036 0x1d7e408875e8e8b 0x1daa3b2c7cd0ec9 0x1fcc3b6476b9012) (w 0x5e3dc80168edb 0x26da3bdc5db1449 0x24d417947818286 0x50c4c282588f07)) (q (w 0x91c12286cc8f0b 0x264c3a48784848f 0x4400a888e8f2b 0x9623cbc8db0016) (w 0x1e7c33b874b12fe 0x50c29b861f0f4a 0x1ea606d82768f3b 0x1ee63d986d904ed))) (q (q (w 0x1ef606d82431512 0x1f5e2f6898104b5 0x93c13647fd8486 0x17bc4ce82ec9057) (w 0xfe419b8a3c908b 0x9b242ec41b083e 0x1e2c2c5487182aa 0x162a3c5c3db0bd6)) (q (w 0x1641ee819313ee 0x1d3425e48758432 0x1e7412c85a30d96 0x9da365c5370286) (w 0xc7420848798196 0x1e742d386ca90fb 0x1e7612082768d97 0xbca440c11b1445))))) (q (q (q (q (w 0xbc13448858556 0x6fe0df824d110f 0x514445c6f10645 0x224e25e84bb0d66) (w 0xd7a4bfc3d706bd 0x7744c4498193e2 0x1b320eec62f0c5a 0x5824c4c16902de)) (q (w 0x9a4135802f03c6 0x2676317862d0b8a 0x9aa4dbc2e70cb1 0x7320dfc24d037e) (w 0x28f2116c22d044a 0x5b426d49f1818a 0x268a4fbc4ad0ac2 0xf441b84a2588fa))) (q (q (w 0x17143184ac98792 0x1c4039826f0ab2 0x2b2e2ed8101158a 0x27ba566c16d1565) (w 0x32c48749ef818a 0x24643c986d90912 0x1b322fac5f50f0e 0x63c13a81450492)) (q (w 0x199436e82be8d9b 0x2b4608d895e959f 0x2b4e29285270b0d 0x2b56096812b0319) (w 0x29c072879d04dd 0x14c027866881cb 0x24fe49f84a48f3b 0x9da56bc56706e1)))) (q (q (q (w 0x1af43348249018a 0x51409f816b02ce 0x9da56cc1930322 0x2b760628adb8496) (w 0x1e7656e879d15b1 0x1c3256cca730f1d 0x64c0c88273096e 0x16b413b4adf81e2)) (q (w 0x2b8e309862c95c3 0x104456581e700e9 0x11d405e86310202 0x614572c5c50bb6) (w 0x2b9e1ff81090afe 0x2f40808ac504dd 0x2b9c574c5db08ea 0x2b2a573c109030a))) (q (q (w 0x2b2e3e08475017a 0x614084811915ce 0x2b945744ae78afe 0x2ba6001868495cb) (w 0x84575c0af019e 0x3cc078819315ba 0x2bb635886910db2 0x2b94090842714ad)) (q (w 0x2bb4577c3ff030a 0x17cc3c9857f04aa 0x12f40a2832295e3 0xffc5724af38976) (w 0x1acc394846095eb 0x2bc257cc44f15ef 0x17cc3c986b115aa 0xc41964af195ce)))))) (q (q (q (q (q (w 0x1714213839d04de 0x2f4316862f0822 0x2bee1ff85db08ea 0x2bc42bf84990cb2) (w 0x2bf60b684dc95e3 0x21ba57fc4890c75 0xc3c5298b01884e 0x2c0e2f98791145e)) (q (w 0x2c1605980bf0615 0x2b2a578cb0315e1 0x2c0e2bf818507ba 0xec4227879d06e1) (w 0x129c2c585890726 0x2c1e5698ad50952 0xf7458181210f81 0x1cec36c8ae7160e))) (q (q (w 0x1de43c986b10f22 0x22a443985f30f1e 0x2c0c17888609607 0x17cc3c986ed15ce) (w 0x4245724ae795e2 0x1b64358879c95e3 0x1f1c1ee835e9607 0x2bbc57681210e12)) (q (w 0x2bc4446881d04aa 0xc740c2857f15ca 0x2f421388a30822 0x19641ff84750bb6) (w 0x22cc2bf849915f6 0x12b45454ae795ce 0x4400a873c9517 0x12e42c54aef8016)))) (q (q (q (w 0x17c1eb835f0326 0x2b9e16e8ae68973 0x2af62c28abd0c69 0x63a578c5a704e9) (w 0x4bc095827901d2 0x2bee35886d9025a 0x29da50cc60d1431 0x4bc13a4a77809e)) (q (w 0x202a583c6d9025a 0x2c260958131097a 0x27c2585c3b10b09 0x2bd456549f1819e) (w 0x8642bf81850212 0x29c4fc4acb95ce 0x3cc254831d15eb 0x2c3602f83d706be))) (q (q (w 0x24642448a0915fd 0x17cc3c8873b0f0e 0x282616e8ae71596 0x2b2e168812115c9) (w 0x2b9631c89190d0d 0x2c3e3d986970209 0x1b64588c919121d 0x2b2a589c73f0e66)) (q (w 0x8643e388b307fe 0x15fc573821710da 0x12ea504ca09030a 0x21ec4488acb8a6e) (w 0x2372573c30d0626 0x2376292852b0c3e 0xaea58ac6050ea1 0xaee14e86650dba))))) (q (q (q (q (w 0x181c14e86bd1591 0xa76312861d0952 0x224e2d186071125 0x187458bc49b1545) (w 0x162c1e483d11126 0x22921e8c5370972 0x43c5868893884e 0x1cec51787930d22)) (q (w 0xffc2f085f30f22 0x187429582ba9633 0xb419642bb8c4a 0x2f40808411073e) (w 0x127455146258bc2 0x14dc58482bb093b 0x1d2410b82090422 0x1e244818b1904aa))) (q (q (w 0x14ac30e4b1b8be6 0x1cec502429d853a 0x2afa502c5f30f22 0xffc21386250242) (w 0x2c76213885e957f 0x2c2414e8b171409 0x8241088b190a6e 0x1e24481874915ce)) (q (w 0x17cc3c8873b1636 0x2afc1a88624853b 0x2afe2138898940b 0xa74586c10f161a) (w 0x1cec51787930d22 0x178450485f30f22 0x12e4449429d87fe 0x28bc3c986b11196)))) (q (q (q (w 0x17cc3c787790f22 0x240c3a483d09127 0x1ac43c88a2f0f12 0x1e3c3bc8ad30f26) (w 0x182431043d18be6 0x224c1e88b0c9197 0x1a442f083ff053a 0x1e4439d8a2f0f26)) (q (w 0x17cc3c4874915ce 0x1e4048429d9412 0x7343a2836306d2 0x93412786250822) (w 0x1bc038826f0b96 0xb3c0908101158a 0xaec22c85e1017a 0x82410887c110c2))) (q (q (w 0x9541028219042e 0x200c40288af030a 0x22d41e888a90a6e 0x240c573829d1152) (w 0x28242f987890e92 0xb3c1ff8a0480f3 0xf4639d8a46853b 0x207412a8a0d0575)) (q (w 0x84410488c90a6e 0x240c50a42bb842e 0x282415d88e49127 0xa7215dc10f00f2) (w 0x285214ec4590242 0xa7415d4a058a6e 0x8643e3821710da 0xa7603c88b30afe))))))) (q (q (q (q (q (q (w 0x2394464866b1409 0x1c0a15dca0900f2 0xc74451805f07ae 0xffc05e8411084e) (w 0xa7415d84590bc2 0x232445988e50a6e 0x18da03cca0900f2 0x7b431d429d83da)) (q (w 0x19ae05380f28577 0x63a381c29704cd 0x1a4402780f1007e 0x43c5234a098d62) (w 0x17cc3c8873b141b 0x152438886c295cf 0x74c1c58711843e 0x1acc3ae8548961b))) (q (q (w 0x17cc1e88790962f 0x2c66029818e87a3 0x74c58bc525162d 0x7ac578829c9637) (w 0x2c862b88634963f 0x1b02591c5a3095a 0x130a592c21f0cca 0x1acc38c4b278046)) (q (w 0x2ca60e985488e33 0x9e2595c24904e9 0x1a4436c80f10312 0x2cbe01180f2965b) (w 0x2cc6187830d13ad 0x18da599c5290979 0x16ac26e4b358ae2 0x2ce60f5827a966f)))) (q (q (q (w 0x2cee096812b031d 0x2932465c2af1195 0x2ba526c543070e 0x4ec3814ae995d2) (w 0x2cfe02084dc967b 0x2d060f681eb1565 0x12f43a6c74d0f1d 0x13625a1c4ad0be2)) (q (w 0xc8a5a2c3ab0762 0x2ba437b80f300be 0x14c5974b478cd2 0x3c404a8668965f) (w 0x2d260c5814501e6 0x1e4a59fc03f167d 0x17c40788b4b8d22 0x51401184c0969b))) (q (q (w 0x16ac58684bc969f 0x3c45968b390316 0xc8a5a8c6910db2 0xe2c5944b53870e) (w 0x6d45868b0896ab 0x2d5e25684ba836b 0x2c62593c145164d 0x1d743b1865b1692)) (q (w 0xe3c1c984c29633 0x2224323885a96b3 0x74c3884b5b9122 0x2d7616e87028e23) (w 0x2d7e06780c50cbd 0x51410f80f10d86 0x2d8609581cf0316 0x14a459789ef1659))))) (q (q (q (q (w 0x2c2425e84c30b56 0x1a445048b591636 0x2cb636c827a93df 0x87c3618b5f030e) (w 0x18e25afc1cf028a 0x1c445b1c4bd0b46 0x46457d8b5f16b2 0x246458f87890e92)) (q (w 0x17cc3c986d90f0e 0x1da41d485708e23 0x168c5978a3d0c6a 0x12f42618a09018a) (w 0x6d45b08b511686 0x1e243a48691161a 0x1b643c38919163e 0x2bca0dac5f30f26))) (q (q (w 0x1bdc3b88b551646 0x1a440c38b491632 0x1e243a487930d62 0xe242f987871232) (w 0x1da451289ee8ed3 0x3c459d80cf018a 0x6d402c83d90796 0x122438881b5894e)) (q (w 0x2b9c03c8b5b163e 0x1e4c35886910db2 0x1e1c48c87890e92 0x1c462f987910e76) (w 0x1e424482bb0369 0x1e4c358869115ce 0x1e1c48c87890e92 0x43c2f987910e76)))) (q (q (q (w 0x12ec168899a836b 0xc34189889110b6 0x2b9c22c8711036a 0x6d62f987890e92) (w 0x2cd2388c3931635 0x168c29486b50ece 0x1d245ac84bd1686 0x17cc3c389190f12)) (q (w 0x2ca435e87628ed3 0x149c31a4a098a4a 0xaac1764af38a56 0x3cc053870315f7) (w 0x614071813b0316 0xb9c3c986910dda 0x1c42586c5f30236 0x1e243a48b63144a))) (q (q (w 0x1c462f987871232 0x246438883a90c75 0x129c58685f30f0e 0x2b9c03c84890e23) (w 0x46c2f987910e76 0x183431c4b0d836a 0x12ec50c8a089633 0x1fe4186831306da)) (q (w 0x6d4103820f161a 0x1e243c387491232 0x99a0dac0790be6 0xe4c25d4a09859e) (w 0x3cc0628aea961b 0x1e4c3488aeb81e2 0x2d2c2f94b1b8be2 0x297e2ed8a5e9647)))))) (q (q (q (q (q (w 0x2cfa594c34509cd 0xffc2084b2f895a 0x126c1e58b2096a3 0x1b14036821f0112) (w 0x1a0c34286ef0cfa 0x2ba4057803b165e 0x127407880f3012a 0x11740e7818b028a)) (q (w 0x267c3c986810d22 0x1e1c48c8605053a 0xea431a403b8be6 0x2cca036c485094e) (w 0x74430f40898a4a 0x5b459a40af8a8a 0x1d9c10f8059031e 0x1b435986b50d82))) (q (q (w 0x95401d8089021e 0x1e4c358845b08ba 0xa743c8873b0e92 0x181405787871232) (w 0xee2f987891206 0x62e0c5814515d5 0x62c3b4861b05d9 0x95401d811b00da)) (q (w 0x1e4c34886ed08b6 0x246414e87910e76 0xee2f986050f0e 0x21f20c5cb311601) (w 0x13042f083ff017a 0x2ba210fc12b0262 0xc418a43cb812a 0x19f615782ec893b)))) (q (q (q (w 0x2ba342c3d906bd 0xea057c54513fa 0x1d24517818b043e 0x6d42f987890f22) (w 0xee03c8ae708b2 0x2afa0dac16d031d 0x58210fc0f100be 0x32c10f46c58aa6)) (q (w 0x43c2f987930d22 0x840c7403b8076 0x54008872c843f 0x14c0c946ef8016) (w 0xec4af4769828a 0x3cc01f83ca93fb 0xf2e56a819101e2 0x3b255fc4891545))) (q (q (w 0x2b640c94aeb9646 0x28bc3c84ad98be6 0xb444118a589603 0x2c86090862494b3) (w 0xb3c1ff84270f7e 0xf2c02f8059163a 0x28bc3b482550316 0x1e4c3c886910d62)) (q (w 0x27f422c803b0be2 0x64c0538b3c8317 0x2f420843cb81e6 0x43c0c549fd87fe) (w 0x1276099849c8317 0x38c34886b10795 0x21a457743cb830a 0x43c0c583d095df))))) (q (q (q (q (w 0x2c7630686368317 0x17c4598c7570f1d 0x2bb402f88989667 0x21ec4058255084e) (w 0x151a59ac5f30f26 0x15c23b0c6bf0ec2 0x43c59a47718ee2 0x3c201dc03b0316)) (q (w 0x83c35d418b91d6 0x19f41788b35840e 0x117422d806d0d7e 0x24643c986ed0c0a) (w 0x17cc3c8873b0f0e 0x1e4439d871080db 0x2f45ae47118be6 0x2bda59ecb590276))) (q (q (w 0x1b4388844f090a 0x1b445a8b3d05e2 0x21cc401818501c6 0x1d243c986ed115a) (w 0xf4443085f30f12 0x1b601d88a900f2 0x1d121e8c4751169 0x22bc00a800b0022)) (q (w 0x3cc5938b1a8e23 0x1ec09080909637 0x16444a87c107c6 0x89c58d804d00be) (w 0x184c3088711039a 0x18b429a85510aa6 0x22bc12a84590c5e 0x1a444398803100a)))) (q (q (q (w 0x17cc3c487490f26 0x191c16885db1152 0x1cec55f88b5148e 0x22c403685f30f22) (w 0xee087803b00f2 0x1b625389e306bd 0x1ee46589390cf9 0x232e17889d30321)) (q (w 0x232a49cc6ed05d9 0x1a2c13049d382ce 0xabc4f1c2ed0dce 0x291c59a8b02948f) (w 0x1afc1b8835f0e12 0x116c22e84850936 0x19f459a449b80be 0xf143768aed0d7e))) (q (q (w 0x291e31c806d0f66 0xc74451805f0936 0x178405e8b51084e 0x95422c845d08b6) (w 0x181444688d9103a 0x14c59380269637 0x28f41c3838d028a 0x1cec56e8a770952)) (q (w 0x1e8c36c86910e96 0x18743d2879f0f42 0x83c35b897b0a86 0x150c1b84027840e) (w 0x240c355861d0f3a 0x1b8c37286e711f6 0x121423e802705e2 0x18e2013c07b0c0a))))))))) (q (q (q (q (q (q (q (q (w 0x2c6c013807b927e 0x223446c881d0c0a 0xec43688b31192 0x1bb444283ca871b) (w 0x1d2e4a182ec8797 0xc74348866b16a1 0x19ae253806d0e7e 0x19823cec7b30c71)) (q (w 0x1b64348870f15ba 0x260439f8321063e 0x21e2330c05f0952 0x1ecc4ca86d90482) (w 0x223446c8af7144a 0x19ac1c483c511ca 0x122402f892308b2 0x1e7e0c280e3052e))) (q (q (w 0x83c31c860d159d 0xf2c48c82ed040e 0x129439f87330dda 0x228c02f84890f3e) (w 0x22cc46c881d04aa 0xe3601d838d10da 0xe321e5c90901e5 0xe3601d88b3084e)) (q (w 0x2c423cfca2b1599 0xbc437187a191f6 0x221630b81908f47 0x5b42608a63031d) (w 0x24261ad8341095a 0x18941ec81210f8d 0x17841ff866b059e 0x1292335c8a308b2)))) (q (q (q (w 0x1224335893f931a 0x228c02f838d1166 0x1214330466b8076 0x2b94078466188fa) (w 0x116431686030196 0x9824a1c64700be 0x17c251873f0d22 0x19fc3b785708947)) (q (w 0x59c2d380770c7a 0x29bc13b803d02da 0x1a4c47d8919020e 0xf1406580f10d0e) (w 0x12244a184a307b2 0x19ac472892305a2 0xec47088a300be 0x9ea01ec38d00f2))) (q (q (w 0xeb426e407791f6 0x1e60b684ad159a 0x22ca1c6c55f0c69 0xee01e803b084e) (w 0x13b427381fd0399 0x18b42a985c10c26 0x1b4c480403d8c5e 0x23a31eca6f0947)) (q (w 0x43c01d466b80de 0x19fe309862a8077 0x2b72349c027127d 0x10a401d48fd91fa) (w 0x250e2ba84ee9247 0x12724c0c31d06b5 0x1b643ad49958022 0x289e51382ec94c7))))) (q (q (q (q (w 0x2b96242847d0d7d 0x63a013c49b004d 0x1ac45818a771692 0x81c4e9449b8d22) (w 0x121423e870e93a7 0x1ac459a8ade9623 0x1eac2d682490d22 0x182c51289e90f66)) (q (w 0x2c4453383c50e1e 0xc8418f89f10cce 0x2b7e53880cf018a 0x1b64358820f0d99) (w 0xf341af870915da 0x29c406780c513a6 0x1c244844b1b95be 0x1be44f8849b028a))) (q (q (w 0x11f458d8b1106e2 0x2b7c53880cf090a 0x130409f86cc8937 0x16ac36c86b10e92) (w 0x18e44f487b30f56 0x25940e8897a8d9b 0x169c306860b139e 0x299c1e283cd0d9a)) (q (w 0x3140678adf0936 0x3c224dc9d314e2 0x1b364f88a3d11fa 0x1b643488add168d) (w 0xf144f248fd8f66 0x289431d870f075a 0xc7c3668b1111fa 0x2c7459a46cd8642)))) (q (q (q (w 0x1c2437f8b031232 0x1be42b8834113ae 0x2b9458883710ede 0x27ba3b7c47d090a) (w 0x1c045768749030e 0xf34330835f0e12 0x274c242847d0ede 0x126c0b586cd02da)) (q (w 0x73414c8ace8e13 0x16842cf85530aea 0xbb417881d1040a 0x289457b84a48533) (w 0x1b8c37589190e76 0xf0c1e283cd0532 0x25b4353429980da 0x269247ec18f0edf))) (q (q (w 0x221426e49099232 0x12e2442c4ad02da 0x1ba435589e10ef2 0x12a225cc2f10dce) (w 0x89c0e643d387a6 0x4cc134422f845e 0x48418446e9826e 0x304197842292cb)) (q (w 0x162c576877c92db 0x18143308906934b 0x273e11b83088cc3 0x9da4f2c2370f85) (w 0x12ea4f7c6e311f6 0x12243d04a67870e 0x139c0fe8a06959f 0x5b431e4aed89da)))))) (q (q (q (q (q (w 0x12ce29884b29607 0x258258dc16d1195 0x221c1354b3d8912 0x2d1e0b6818c910f) (w 0x9aa549c2ab1525 0x291a5a4c0bd05b2 0x1174302805f004e 0x9e08d869308b6)) (q (w 0x9c56f816b0d99 0x22b4439880304aa 0x22a444a805f0236 0xa62013c92310c2) (w 0x5b40b588ab0d9a 0x201445787090936 0x15fc45688731006 0x22a402f89d3116a))) (q (q (w 0x9c45a863f0236 0x218444a803b04aa 0x5b424d40279246 0x95401384fb1156) (w 0x22b443988030076 0x22a444a805f0236 0x12e2013c92310c2 0x225401388b1042e)) (q (w 0x248c430811b1152 0x9c21f803a804f 0xa66207826e804f 0x178c207cb031155) (w 0xa0c49185d50c02 0x103a24dc03b004e 0x9c326849b09f6 0x9a2207c03b1246)))) (q (q (q (w 0x16fc31588870d8a 0x4ec47e449b8b72 0x5b413582670482 0x2254455805f0816) (w 0x126c300851109f6 0x103c45a82d1133a 0x248c2ea81850c9a 0x102e01d80270506)) (q (w 0x9ac3e085cb1641 0x269416780bd0432 0x17c1eb866108b2 0x200c2ea8255112a) (w 0x9c14188ad10e6 0x102c45885370076 0xec21f89231152 0x11d44ce440b821e))) (q (q (w 0x102c45a864305a2 0x175449180270506 0x1a12013c1850076 0xeac253403b80b6) (w 0x103e05e826e8817 0x12ea24dcb4105e1 0xcb225cc31f0a86 0x1441a04661873a)) (q (w 0x129a342c35f06b2 0x10c19e4693968a 0x1b360b982748d8b 0x1362384c17504f1) (w 0x1a4c443c3a9074a 0xc341ac886e8d27 0x121c2534923861e 0x267624c8654890f))))) (q (q (q (q (w 0x187a49bc9370949 0x28c07d49a5856a 0x291e39d87908147 0x2b7e08c83d9094d) (w 0x247a581c0b504d5 0xb4a48fc5610c0a 0xb8a169c5610c0a 0x279a170c2e1038a)) (q (w 0x9c2171c5370c0a 0x191431442718bb6 0x2c862a5862893cf 0x2aa25a2c7b10c75) (w 0x23e420d4aa9808a 0x169420d4b558e66 0x2d565aa84a496bb 0x12ea5afc3310cdd))) (q (q (w 0xf5c4bc4b618a6a 0x158c19984d892f3 0x2d96200841096c7 0x153e2a7815b0995) (w 0x18025b3c5e30c01 0x13a25b4c5e309f6 0x2d125b5c4e70302 0x2d1647385610e4a)) (q (w 0x132a4c5c1151315 0x141c3004b6d8962 0x13d42588a3e96df 0x2dba5b9c53516e3) (w 0x12c45b54b6f8c7e 0x18025bac5e309ea 0x18d25bbc5e309ea 0x3443344b798ace)))) (q (q (q (w 0x1c3c1b8885d018e 0xcc41d783b496f7 0xebe48c88f90ace 0x2dba1dac5d30c01) (w 0x249e2e8854b124e 0x1372565c4ad1595 0x25c42c24945928a 0x2dbe2b08a2912e3)) (q (w 0x12f25bec4690c5d 0x11fc5af4b7f895a 0x11ec1fb8b5496bf 0x24cc31b4b5588b6) (w 0x34c20e4b818c0a 0xc4418789911707 0x25ae13f896a970b 0x1e1a5c3c6051121))) (q (q (w 0x2e2e2f78b8991f6 0x2e3e1218b8d84ee 0x17445c8c4b10b99 0x2e5624481049727) (w 0x1b2a5cbc24304b5 0x1d5c26e4b99856a 0x12245874b9b8daa 0x93c24e4b9d9202)) (q (w 0x3b25cfc26704d6 0x2e7c2084ba18236 0xc34187835a973f 0x124c48884209747) (w 0x10860698311061e 0xc445c180d314f9 0x10844394ba5861e 0xbac51a86368843))))))) (q (q (q (q (q (q (w 0x1b943d58799146b 0x90c15a870d0efe 0x1b9630283130622 0x10a421084430fa9) (w 0x1e1c47c891c8843 0xc3c21585ef10e6 0x1dfc55a491d8622 0x108448e888c974f)) (q (w 0x10945c288729753 0x2ea43ea8421111a 0xc341878a54970b 0x1a5c0658b949757) (w 0x43c07b85ef0f26 0x2ea43ea8b8510ee 0x1f5234bc421111a 0x109c22088731706))) (q (q (w 0x28bc5d5886f172b 0xc3c3c3879111f2 0x18c25d4c5ef0622 0xc3c5ca4afb95f6) (w 0x12ec43d4b958622 0xc4c18685350a96 0x24d649a8afa9757 0x21123a6c74d0975)) (q (w 0x1d342f64bad8556 0x1f5648e87d48e9b 0x21ea1a1c34309cd 0x179c594491d8982) (w 0x17bc580835a9653 0x2ec60ca84e8975f 0x18ba5d9c6050efd 0xc3c57e4bb585ae)))) (q (q (q (w 0x9fc1334afd8626 0x1c1c5d14bb782ae 0x10425d1c05f0e0f 0x17644744bb9898e) (w 0x1e4c36c887891d3 0xa5a5ddc2430bde 0x2c14135826f02aa 0x2536244894c977b)) (q (w 0x18b25dfc6770e9d 0x2c4c2524bc188ea 0x9aa5e1c11b0196 0x90c43c4bc58506) (w 0x2f2636c8916978f 0x280a4f7c9ef05d9 0x157c26c4bcb82da 0x4341784bcd90fe))) (q (q (w 0x2f4636c8bc6979f 0x1b5a48ec1571239 0x32c43c81050d2a 0x13411a81aa820b) (w 0x2f562a584ca97a7 0x23d625d88f50b09 0x3c2132c2650995 0x17545e24bd780b6)) (q (w 0x2f6619384c8978b 0x23c233ac16d0ce9 0xa240d74bdb8902 0x137443f4bdd80c6) (w 0x2e362d38b8c97bf 0xc4c1888243174d 0x2c862eb8b20974f 0xbb25f0c5611701))))) (q (q (q (q (w 0x2f961558be3821a 0x21fc4148b3315f9 0x19fa43fc4f30a16 0x12c4267467f8a96) (w 0xece32483b295fb 0x18a2552c5d71549 0xadc29f4b338b86 0x2f9e06989148a7f)) (q (w 0x1b9a0f2c1e50ab5 0x85c2c44be993c2 0x2fb64a0863a97d7 0x133c5f7c40d04d9) (w 0x1ce039809297e3 0x2fce2ea82830c01 0x25d43178b6110f5 0x17bc3c4874908ea))) (q (q (w 0x10844468313061a 0x16841dc859897eb 0x2d6c16b8bf497ef 0x2afc42d857f1122) (w 0x10844468b8510ee 0x9045d68bbc90b7 0x178408d82e701c6 0x22345c2887710b6)) (q (w 0xc445d94b5b8842 0xb744484bb38626 0xb9c0718bbd1766 0x10845ad885b0bc2) (w 0x10842f7888c977b 0x22345d688e897eb 0x21dc42d811b0842 0x2eae5d585c5170a)))) (q (q (q (w 0x1d245d58bb31121 0x2d6c5de8bf50f12 0x2d6e210888d156a 0x2b3c2108ab51119) (w 0xc2c12780a50182 0x21dc34b8b0516b6 0x2472052c3ff170a 0x1a5e09d8313061a)) (q (w 0x20a45d18b9510dd 0x108444686971053 0x2f3234bc7890e92 0x26742d0859d09fe) (w 0x1a7c3b185490c32 0x1eec0eb814b046a 0xec26085350786 0xc3c43d84bb1246))) (q (q (w 0xdb4189830d0002 0x15fc2108b8510ee 0x1d2412a885b05ce 0x6143c88a2f0f12) (w 0x5f45ef400190de 0x1eec11a81ab02ca 0x21fc383803b009a 0xc3c5ca886f0002)) (q (w 0x10844468313061a 0x267c0528b8510ee 0x23e434b8791145e 0x23e4210888d1052) (w 0x2ad4210888d0bde 0x21ca000c421111a 0x2e1443b8001174a 0x152c23a8afa8003)))))) (q (q (q (q (q (w 0x2e1c2ee86ed0c06 0x17bc3c98ba70236 0x210c42d8b8510ee 0x296210888d0002) (w 0x176423a8b611269 0x29443d86051122 0x180c08d8313061a 0x17bc3c48749174e)) (q (w 0x210c42d8b8510ee 0x6210888d0002 0x21dc0008ba91111 0x6210888d170a) (w 0x1f52052c5770b31 0x6210888d0002 0xc3623c83c30955 0x18021b6c5d71291))) (q (q (w 0x258a210c5cf0c7e 0x18142f587871232 0x1c1e27d84208d2f 0x9e2206c40d099d) (w 0x7e42bd47bb9226 0x55c12682688fab 0x216e11089669053 0xb2c2ba82230b31)) (q (w 0x88c0d7486f8c5e 0x179c1a7487b82f6 0xdc243fc4e909d6 0x57a444c393089e) (w 0x28fc0ef88918062 0x25d431485c10996 0x1d3248ec63f0a96 0x3a425349238a6e)))) (q (q (q (w 0x2f4136493586ba 0xb5c323862e92c7 0x4400a876492cf 0x9da567c7e50016) (w 0x23e447d80d31226 0x91e123825a95f7 0x129a582c2b90c41 0x18aa5adc3d90226)) (q (w 0x12044d94b8585ae 0x1c945cac7b3170f 0xbaa5d1c6d70db2 0x9d447d8ba58dc6) (w 0x1e8a5d3c12f025a 0x24cc4794ba9822a 0x124c499c9910836 0x1ffc13e880e9323))) (q (q (w 0x2eae09685170a06 0x137213ec48904f9 0x2eb6098812d066a 0x21c62f080bf10e1) (w 0x2cc62f68b3109b5 0x2d2e2f78b4b01e5 0x3340774bb3809a 0x26460668990977b)) (q (w 0x2a9a5e6c5350979 0x254c20d4aa7933e 0x2f7e09082fe92a7 0x9d25fac05901e5) (w 0x4bc0968b8b9716 0x144440c4bf9903a 0x136c5d685610ffe 0x9e25fdc131025a))))) (q (q (q (q (w 0x4bc09685f11712 0x18aa5ffc0db17fb 0x2072236c46d0ab2 0x200c2248bff97fe) (w 0x32c5fe4c018862 0x9e25fecc010f96 0x10ec40e4c0181a6 0x9f44074bfd97fa)) (q (w 0x2eaa13ec12d0bc6 0x9f613e86010902 0xed42dd85bf17e1 0x9f4405850f02ae) (w 0x201c14285db01a6 0x10a4401427d97fa 0x106a13ec27d1757 0x10fc3ff4a0f941e))) (q (q (w 0x1f2a13ec27d17e3 0x9f613e8c038886 0x1c9420f80d31805 0x120419a8bad0eb2) (w 0x178c401880f17e2 0x23f25f8c6010bca 0x4b421f87ff00be 0xa1c3e5812b025e)) (q (w 0x201c13e87ed17e2 0x203a47ec5db17fa 0x17c3ff850117f6 0x1b545398757031e) (w 0x4bc09680d304f2 0x23f413e87ed0256 0x120c040810697e3 0x42409387b701b6)))) (q (q (q (w 0x2ff440382d10612 0x2eb43ff4081840a 0x206427d8511101e 0x2b5404087f5042e) (w 0x29cc3ab8695031e 0x4ac09686d50dae 0xa1c47e827d0fda 0x4b44f58bf10f96)) (q (w 0x2a9c40c4081825e 0x13d428386a7101e 0x1f2c02f80271676 0x4b421984370ffe) (w 0x1fb45fe88070262 0x20440188fd04fa 0x18fc40c408197f2 0x136c2f98561103a))) (q (q (w 0x1b5447d87570f0e 0x4c4097812d04ea 0x4ae1c88358820f 0x1ecc31d84811755) (w 0x4bc09682750db2 0xafa098cbfd100e 0x1ecc51286bf0dbe 0x4b413a8ba70db2)) (q (w 0x1fe40db81b3025e 0x201c30c82551026 0x2c242c0853917fa 0x20642b386430fea) (w 0x2dd440580810c7e 0x2ff440381310abe 0x4c4583874e8263 0x6ce35c83fc8263)))))))) (q (q (q (q (q (q (q (w 0x41c407813117f1 0x28ac26d40818102 0x4bc0968c00820f 0x181424086348263) (w 0x181424089e8836f 0x10a4401812f025a 0x204410843b100e 0x34c5d181308103)) (q (w 0x2045fc412f8f96 0x4c60bd89428103 0x9fc2ef82c11051 0xafe1de834e84fb) (w 0x157c2c2469589d2 0x1ede155899a8dbf 0x79e1d081e70ab1 0x2f021d0c4810941))) (q (q (w 0x10245b847cb8556 0x201c221812e8fdb 0x170c208412f8876 0x1fe61558a868feb) (w 0x1c32097c12f17fd 0xe2423047ff8c16 0x201e36c8a029007 0x280a097c12f1755)) (q (w 0x15f2405c5ed1712 0x203e2cc85a10772 0x4bc40e812d1015 0x11da040c0810fe2) (w 0xe7c196412d85ae 0x11de18984ae825f 0x1c2a257c3130db5 0x191c09643138626)))) (q (q (q (w 0x1b6e2f089fc825b 0x19fa385c5e316d5 0x178c5c9467f8bae 0x204e31f89268fe3) (w 0x21ea1d9c5db0765 0x1494444481989fe 0x4c627f8130903b 0x2cf2410c5e11691)) (q (w 0x17845cf4829822a 0x416086810490f7 0x2ba444c5d11239 0x12441d740af839e) (w 0x21be27f886e875f 0x13ae27585bb09dd 0x2932277c5071111 0xf1c1d748898712))) (q (q (w 0xf1e0a18958875f 0x2c9216fc4ad05bd 0x23f604082b10572 0x18bc52f85c31771) (w 0x2f416e84750c5a 0x15dc00a8994923b 0x6840ce83630b3e 0xe740b08559065a)) (q (w 0x104413581cd0062 0x184c308813303c6 0x18bc29985c30b8a 0x2f416e898714be) (w 0x1f620cec5d908ea 0x4020d0ca5713da 0x250e317892783ce 0x6324cac16d100d))))) (q (q (q (q (w 0x1dbe0b68b410ede 0x8c59f80950ccd 0x23ec12e84c104f2 0x1aa435389930e92) (w 0x50c25680010486 0xc8a4cdc08102da 0x12f400f83550722 0x63c4ca874f0982)) (q (w 0x137435d86f51336 0x90c3b784ad02da 0x20456685270286 0x183c1fd85ae8edf) (w 0x1c3c379832287f7 0x196c44543238722 0x74c3b7832307f6 0x130425e83550722))) (q (q (w 0x1e400089950e9e 0xe40c68acd0a4e 0x12b40b684dd031e 0x52412e40798102) (w 0x5bc027818e8647 0x1844233898686ab 0x1086289842087f7 0x1eea233c39d0c5d)) (q (w 0x291226ec8fb11f2 0x31c20e45af8abe 0x183e19a80c787f2 0x1eee12e8bbf0981) (w 0xfe431a866915ad 0x222e04085a507ee 0x9d24cdc50f0351 0x280426d49eb8536)))) (q (q (q (w 0xcb24fec1ed13db 0xcd426c44c5898a 0x21f2522c4ad1457 0x23e420c835907ea) (w 0x29363c88a2f0f0e 0x1bba52bc4810835 0xb6c31746ef918a 0x291c25442db8aa6)) (q (w 0x14e425d4aa78bd6 0xbca56ac5a9063e 0x92c13c4a7994f2 0x73c0a74ad781ae) (w 0x2e40aa8a08829f 0x120454f4b078502 0x239445288b511a6 0x282e1ec8a0a953f))) (q (q (w 0x2a9c1eb83d90f89 0x116400b81130f8b 0x21ec398888f00ca 0x110c2208bdd035e) (w 0x1784135824f0b96 0x2c2611082810172 0x1cc444784590f89 0x5e4084812710f6)) (q (w 0x172c2218441139a 0x2e4140826b049e 0xc8433447c58bc2 0xfe456a83710982) (w 0x106c5af85a907ee 0x22cc06d83d70066 0x238444788c9125e 0x1d24000893711b2)))))) (q (q (q (q (q (w 0x129439988f90e6a 0x122019c4890102 0x3d417f80e10402 0xe7431886528093) (w 0xcc22c8411065a 0x68c28c80490212 0x2c1c11087c51612 0x2edc221842b0882)) (q (w 0x172c2e485c50b7e 0x4ec2f0826b049e 0xa0405c82cf04ce 0x116439d83a08067) (w 0xf5c2f584110f22 0x236c45788d7065a 0xcc0e68377113e 0x1ba45db8441160e))) (q (q (w 0x544135824d0b96 0x2e4167828104ce 0xce21584430bc2 0x12646b85370f15) (w 0x25743e1889f11b6 0x884118885b11be 0x99c1848271040a 0x9343748441023e)) (q (w 0x2e4167828104d6 0xce01984430bc2 0x18e2070c11f12d5 0x2f6c46f41a38902) (w 0x1e1c48c80e10c8e 0xb3c46d88af0bd6 0x9c6019842b0886 0x1943118591035d)))) (q (q (q (w 0x16465518a9e8a33 0x24bc3e38a0b11c9 0x1f2408989368c47 0x104422c86231546) (w 0x172c5db8441065a 0x110c2f080b904d6 0x188e14084890c8e 0xcd41ec81130cdd)) (q (w 0x24bc45988d10f8e 0x206407a80c10b22 0x1464311837500c6 0x110417f89cd03fe) (w 0xa04135824f0dd2 0x8cc22185e10172 0x47c21584890c8e 0x9ac12681cd160e))) (q (q (w 0x99c0a8803304e2 0xb3c2f086e90172 0xb3c01980e10502 0x18e24989b28067) (w 0x23e448c80e181b6 0x17ac138c7870227 0x10ac45388c10a33 0x1efa019c4430066)) (q (w 0xf5c1ee889f045a 0x3bc011835e845b 0x107c1988b7b00aa 0x23e43c9869101a6) (w 0x2043c88a2f0f0e 0x2c00a80168b23 0x18c2311c7c30022 0x7c42c4465388de))))) (q (q (q (q (w 0x16945bc478b83d6 0x1f163a487808f7f 0x17c43c987890cee 0x24be22a83fc8f93) (w 0x12f41c8853b12f5 0x18d21c8c0810982 0x254a49bc60b0916 0x106a4e6c0cd0926)) (q (w 0x18da246c0cd091a 0x1bf419f4a0b971a 0x122c248897a953f 0x171c2084b078102) (w 0x43407845c78b6a 0x129259dc0cd1613 0x29a259ec4a70712 0x2044c44a698102))) (q (q (w 0x196e040865a9313 0x197a001c0810005 0x204334465f8102 0x28f60408a3c8cd3) (w 0x1aea333c0810ccd 0x20435e46bb8102 0x1ade04086b68d7b 0x19c2332c0810cc9)) (q (w 0x2040dc46718102 0x2176040885c8373 0x2cd24bdc08112f5 0x2045924b358102) (w 0x2ba60408ae8964b 0x2dea4f8c08113e1 0x2041234b418102 0x91e1e2897a8103)))) (q (q (q (w 0x2d263f4842b1165 0x2d7e21484430fb5 0x1a8c0bb4b499692 0x1ae43954b6b8cce) (w 0x2cf41d486b99006 0x1cec29384a5094e 0x199c35d472b8dd6 0xbb4000872a9007)) (q (w 0x18ec08a88f1144a 0x50c417472b8912 0x15f42cd4b799152 0x1cac49c87b296f7) (w 0x3ec07f472b822a 0x1c017802b01f7 0x18432d867a8057 0x534333869c80c3))) (q (q (w 0x24e61eb85888cf7 0x5400580110ed5 0x19a41b84b93917a 0x9e42d584da973f) (w 0x1e4c3c386d9133e 0xe6e1cd8466974f 0x6a2233c14304b9 0x293a014c1af0052)) (q (w 0x2eae2758a4f826a 0x117e359872908bd 0x96412d80210cf5 0x18d41d385848cf7) (w 0x1de43c389190ace 0x7b42b846b38f1e 0x63435587ac8e53 0x18142b0816d0c6e))))))) (q (q (q (q (q (q (w 0x2a560b28a94975b 0x145038a3309e1 0x71c29781c102c2 0x28ce1be85e30a62) (w 0x10bc56780271725 0xddc2098bb7886e 0x18aa5dcc38106fa 0x2efe29685330bae)) (q (w 0xb960e581c705c9 0x14bc51c8a951389 0x5942744a958a62 0xd7c518819297bb) (w 0x177427b8bd89463 0x2f6a5ecc5310a5a 0x2f6e2f587871232 0x2fc63e1823711ad))) (q (q (w 0x14b429985d90c55 0x2fee023834e97f3 0x2d4c0f886650de1 0x130c2c58587003e) (w 0x1d243bc8a110326 0x1e4c3c4878f0d62 0x1b2c2f982b90562 0x2b62508c1430a6e)) (q (w 0x50c0c94b5380ba 0x14bc0cf8bb097fb 0x12c2734bb18a62 0x14c4297804b89d2) (w 0x8cc024862297ff 0xdf41bb82050462 0x24f43c940498702 0x176c315493d8bda)))) (q (q (q (w 0x236a600c52d0a66 0x5b45c54c038be2 0x50c3774b8b8486 0x301e5fc88de980b) (w 0x2e7a604c5cf0c55 0x2902605c0d701ba 0xdf41bb852f046e 0x5b45374a418a5a)) (q (w 0x303e302890c981b 0x12245c94c119232 0xc9c2ee84c89827 0xb8a193c5310a5a) (w 0x14cc60442e38ac2 0x14342654c098a5a 0x6344e2813b113e 0x30562e885310a5a))) (q (q (w 0x165c1b1843b1481 0x14bc3268507147e 0x28c2520c5310a5a 0x188c102889f00ba) (w 0xddc1c0837d046e 0x132c09d84c9063a 0x14b42cb83c30a62 0x13242cb83630a5e)) (q (w 0x20e4298852d0a5e 0x28c609d8a5a86c7 0x1ac4517819306be 0x14b42f887930f22) (w 0x42c0784a5b8a62 0x30660b68190982f 0x306e2f887930d62 0xd8c284889f00ba))))) (q (q (q (q (w 0x8dc3118839040a 0x236c1bb838106fa 0x1ac45a343639482 0x132c09d85eb0f26) (w 0x14b410283630b26 0x290446d88390a62 0x177446243638bba 0x17a41b3851e9483)) (q (w 0x17ec46d451f89aa 0x4ec26584d10a3e 0x20e4298852d031a 0xe2c38c83de8a3f) (w 0x162449b84810922 0x148c2b08a8d12a6 0x12244d343df9106 0x29040b6851e926f))) (q (q (w 0x20e44628363040a 0x1c44219822c8a3f 0x2e4c2b08589036e 0x236c321864f11be) (w 0x24643c7877d0be6 0x147c3538a730d62 0xddc0e58817040a 0xd8c46b838106fa)) (q (w 0x122431a451f918a 0x1e1c48c85610c0a 0x2efa520c8db0bd6 0x290460ec8df05ae) (w 0xaac22c89be9483 0x18d260fc8df0606 0x15843028589061a 0x240c48c8779183e)))) (q (q (q (w 0x17c43c487870f1e 0x4a418182d711be 0xc3646d8a41117a 0xbdc5df8be111bd) (w 0x8f41728205061a 0xd8c46b81c70382 0xc3646d851f118a 0x269c116850d064d)) (q (w 0x72c40b82050902 0x10cc1168936934f 0x24de0e58817040a 0x290635388fb1795) (w 0xddc4d389370e21 0x1584186838106fa 0x24de462836311ae 0x158426f86171829))) (q (q (w 0x227c19a8a848c2f 0x22f421788af088a 0x235c1868839126e 0x147c60e88c506c6) (w 0x2d4136430d918a 0x235c02e89e486c7 0x10d444f89f71832 0x1e4c3c386b1133e)) (q (w 0xc3441c82050bd6 0x1e4c4ca88528a3f 0x147c56785ed004e 0xe043888839096a) (w 0x147e186837706fa 0x20e402f842d113d 0x269e21887e4926f 0x147c45e8c1b126e)))))) (q (q (q (q (q (w 0xe043888839040a 0x2df228fc37706fa 0x190c60449378a5a 0x2d1c520883893cb) (w 0x20e418682050286 0x235c53f88de93ef 0x2eda542c64d0c86 0xdf41c08711096a)) (q (w 0x27dc4294b4786ee 0x236c1868839168e 0x2964604451f8a3e 0x1a9a4fbc1c711be) (w 0x34c02c819100ee 0x110c3f2407782da 0x8dc3118077168f 0x2a144fb8a7f11ae))) (q (q (w 0xdf41bb820502da 0x147c18688390702 0x1e4c36c8ac680ef 0x2b1e0b68a858bda) (w 0x20e403b88db0a3e 0x147e16b89e480ef 0x6325dbc43f113d 0x214c0a1816d1482)) (q (w 0x20e4186820500ee 0x14b42998b8480ef 0xf744d5430d91be 0x188c10286491726) (w 0xddc1c0837d0462 0x1dc11988d70ac2 0x29042ec830c9483 0x147c46d430d91be)))) (q (q (q (w 0x1622186c8df061a 0x18142b083db1352 0x273445749a9976e 0x22f4223842d159e) (w 0x24643bc858907ba 0x17ac3c3878f11f2 0x15841c0837d06ee 0x8cc46b89a911b6)) (q (w 0xe041be82310c46 0xc34102807706ee 0x227c1ed89aa888f 0x8144d488db088e) (w 0xe041be82310c46 0x235c186856106ee 0x2a5203bc0770466 0x1df43bb86b113c2))) (q (q (w 0x4a445e430d8b16 0x162c155822d0606 0x81430285370ea2 0x240c17281cb102e) (w 0x111e358877d0d52 0x90c0c989d104b1 0x279442982ab0286 0x2e4a354c8df13ee)) (q (w 0x42409488f70902 0x22bc06982cf0606 0x13c4429832f1772 0x6440c981650286) (w 0x17fc2fd86a9088e 0x1bbc41c823d00be 0x13ec27a850311ae 0xddc0e381c1040a))))) (q (q (q (q (w 0x178c298838106fa 0x14bc1728077119a 0x10bc45e423d913e 0x139c5ff870b069e) (w 0x14c41be852f047a 0x8f603b88cd0bc6 0x140438584451179 0x2334298852f047a)) (q (w 0xcbc275423d80ee 0x120406984dc85cb 0x139c0b285e7115e 0x111e298852f09d6) (w 0x20e402d82310f85 0x107a354ca3906ba 0xfe457448f781a6 0x50c4d4cb83177a))) (q (q (w 0x13341a686ef115e 0x4ec012831d10fe 0x64c1ad816502d6 0x8c441c805f138a) (w 0x165c46b83db0f86 0x23e451786a90786 0x1e1c3c886910d62 0x81444f85f10f26)) (q (w 0x14b41c0837d06ee 0x1dc46688830a62 0xcbc11e88db0a5e 0x120421c88bc9357) (w 0x23e44e6c0d3083e 0x2ca445785eb0f0e 0x14bc298832f1356 0x8f446d8077119a)))) (q (w 0x179c54288ae9357 0x26ac27584e702ca 0x14bc03b88cd0a62 0xe04567823d11b6) (w 0x4d5c37706fa 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,1805979735667294212),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,657604719426961424),(19,8412530502476195242009),(20,8560118009301034123397),(21,8117549280517546090629),(25,1008912431551160473),(29,12101501001654058819601),(30,2854839792045954126928880629707672437950742690),(36,581890155665833714218072580169),(37,9076870068535266394247),(48,178283314408939000453610389508),(49,210029672849430),(54,29319919473868721810046984),(57,7674768869354546274440),(58,108313439240333),(59,129205569724519),(60,7261835529744121292993717613133828),(61,549492487162134560),(64,51177427936563469212387987540404125700),(68,195720251220004),(70,4868332964281059952614886513688712),(81,119859250946199),(82,77380144848956864486310063),(87,14021128846212858257453),(99,1540278906014343187),(112,25638387799),(114,767596575768723276226627837973),(125,66498963705999736433688716),(130,423374102456385561),(131,495452590437023782),(137,3383383),(149,12101555048698482335814),(150,139104395829441),(151,1026930679424852100),(152,9076883578782177681577),(165,10773132750418941878276),(166,10773348923201055662084),(167,10773348927599706152964),(175,810742502202318980),(176,1026915284316102788),(177,1026919682631049348),(187,10847144907794660253702),(192,1121523314164293729),(193,126455515504774),(197,1589788262325731336),(204,1711436585126035516),(206,140754468765877),(208,900803498021822473),(209,210014908981335),(217,262470492332655769768214151186),(218,1333122117302255624),(219,1720443784515035223),(220,1806001728584532012),(223,73752887558569537844977832),(238,5192923329947815094563755007525026),(242,1135039063399170237),(243,131957302001805),(247,170427658133519),(249,15680227885003563122702),(271,10920657160112907026437),(278,495234353247934537439352987729),(279,8892384591956164354210),(286,1121525512784977945),(291,17614238560735380151456110419145769004),(297,102266662445202),(304,153933775577096),(305,1540278906014556182),(306,604186074354943536045479108789),(307,846777897163456660),(312,3088471),(318,1031430430090764457),(332,73752629344685452112052388),(334,210014908588079),(335,15385134029617613914138),(338,9076897086833086128283),(349,210013029539887),(351,1076477972109123718),(353,1053948428361777314),(356,9187541525778134745252),(357,1139539361270186146),(358,8633945525140149616802),(361,4612194984565821653040),(364,1053946228801650850),(365,9445872508950931742893),(367,13134545706772720951337),(368,1573055),(369,563012082741321776),(370,1071984270166507591),(384,10330505466592283009046),(389,80273342496835),(390,40878527808605475523448543012102414361),(393,216060880781411),(394,887298196832829572),(395,896305396087570564),(396,950348591616016516),(397,124804368744580),(401,11363649242107861958661),(402,1459221259950268420),(403,129208187396297),(406,1026932878649892996),(414,12027664488512367419398),(415,12027736546106405347334),(416,12027736550504854511622),(417,74357719601440902302261449),(423,963883583378350214),(426,10920936384940078211079),(433,9002839869819446395033),(438,9335137996365948010692),(440,15053020595190753755202),(442,923326993851793540),(444,932334193106534532),(447,986377388634980484),(449,119860593524899),(454,210022760923230),(456,484580867991042345405566264820243863289892),(461,1153060606586691772),(464,1585320401323090000),(471,1860048774350102601),(473,9335178524913699397813),(474,1153058410315186360),(483,544991083806138388),(485,1445673074249859080),(488,121510397182038),(489,12986944727638081798161),(495,520012608080166028725480214244888825479184),(504,19931766822),(509,140754468692149),(510,1801489334743490578),(514,74357940935341591244529842),(517,12986944721041146568736),(518,9003056068993060470933),(519,1098981675319574692),(528,9335174032860353331369),(547,124830261889887226208985113),(559,32040076413534073967444034),(563,11363649242107862130708),(566,42540427933790804778689814218281549996),(571,222108194734179),(579,1585320400517718048),(582,1540281106178916377),(589,108210667235642776568061984),(590,108312969494662),(593,20871880801),(599,224307217989731),(601,15436906723),(604,13134644785966536564809),(610,8597101582637019209860),(614,1062977070777794724),(617,421967749281312230811522458248172875595780),(622,1860038328989302806),(624,10330415389651463372805),(625,10920927384338228887560),(626,227052506890262),(629,1071984270166769830),(631,76473745654667421699965096),(652,991319),(655,139104932946113),(671,14020088513050473668653),(675,13429734148748914294828),(676,13429788193594314162220),(679,73753367372096930460377261),(684,1080994217999302828),(685,1135039063399170220),(686,1135037413527748780),(696,13503521126143398363182),(701,131957436039342),(702,131407076245678),(712,62642019469542079014343465543806763033),(727,9445818460804647608401),(739,124809335308436),(762,8120967193),(775,12618036865012607426579),(779,41376988302073058634133459082376691737),(785,981897982155816976),(786,68916889231292180689494176),(791,1153060608667254972),(793,1540284404713701401),(798,68725986607129),(809,9335178535360133865660),(813,1751936540138848260),(814,7674638256168252850185),(815,1769950938648330244),(816,1067478469435760772),(817,1261061223655587848),(818,1751958533056086060),(819,1823994134176776196),(820,1842008532686258180),(821,7674638256168252850309),(822,15385147558008749203476),(823,29319919505397767626555414),(824,1769972931565568044),(825,3022969),(826,463924093772152873),(827,3547445),(828,762644816792303997827634602034),(829,51177306242105847302383458256748167174),(830,1441220604597854240),(831,9445872508951535780027),(832,3547409),(834,6653437517734143567478510691319833),(837,3449113),(839,3514649),(840,3547417),(841,108211847827261846859669536),(842,4990047236500344315685013342699654),(843,8389599319),(845,3252517),(847,3350821),(850,3350823),(852,812159697284352213369135611929),(853,3449129),(854,76473745654672370307825840),(856,3547433),(857,1697924137312157775),(858,14499618272979467206722),(859,1783483730447679532),(860,307041169708493862060008505410),(861,1819512527466643500),(862,1842030525603495980),(863,14942340130748496445506),(866,12027664488512367419431),(868,89464237222577360865640473),(869,4612194980714644938793),(870,170431214927919),(871,963862685744357416),(873,3137847),(876,3547447),(877,120960709066933),(879,1657456062096048208),(880,129202415255684),(882,563012080325107765),(884,1098981675520925859),(886,3547457),(887,1026940575633997924),(889,3252549),(890,3318085),(892,3252551),(893,3318087),(897,614076294861681134167680811156),(898,3481929),(899,9335174032860353716408),(900,1396172512689307655),(901,9187550532977523703905),(902,1878068121400131634),(903,14610298737421724516418),(904,981902380337037398),(905,3285359),(906,3318109),(907,80273342496875),(908,12433582936723997425730),(910,756685010740740136),(911,29319919505397767626555417),(912,91817610321970),(914,3514711),(916,13503521126143398363185),(917,6510092348),(918,1026900988382969956),(920,900800198816596040),(925,3514721),(926,864771401797632064),(928,1134987379439861884),(929,1080944183911415920),(930,963850593599782998),(932,3416421),(933,549490835948273696),(934,544994935318528068),(936,14020088513050473963580),(938,3449191),(939,3481959),(943,1035908187637710950),(944,2271899778577775274351287710793772),(946,684627416702812184),(948,10920927381589449711621),(949,1008886589873487968),(950,810728206269186100),(951,108202661339683947062591529),(952,15053047628335000698926),(956,3481969),(957,9445872477612233072813),(959,1860053722890649650),(960,107605761626495690282967060),(961,544971293066657824),(962,107605761594952351419375657),(965,1657386790648406055),(966,9335106449725394895010),(970,15385039458423552778281),(971,1117012568181407864),(973,292760366608547862),(974,28992028766),(975,495452590638350377),(976,27716730902),(977,423374102322216982),(979,27716730918),(980,20804460594),(987,1153060607592603709),(988,25703104534),(989,30528992813381748808515604),(990,8389320757),(991,1720437186371412047),(994,126041880375618785197236244),(996,4464598510126361813012),(997,1153060609606975549),(1002,131957436039345),(1003,544968543817842708),(1014,1121526065091354845),(1016,9224493560170953719986),(1018,1130537661654139028),(1020,140754468831293),(1022,66524480446484),(1023,1878054926790836274),(1025,262463237744553761983627837444),(1027,29058572326),(1029,8120606758),(1031,77380144848956866029813934),(1033,9335174030110769250488),(1036,8892371076208741654664),(1038,15053034108739421585474),(1040,8633904988345255444642),(1044,60479649620016),(1045,9002839869818506739859),(1058,66524816048160),(1069,8633945523490613698722),(1070,983027757818548728225922727940),(1079,5192923329041194579903115133526178),(1080,828761849185247365),(1082,34156139337704901708029969),(1084,20804157465),(1085,66498668558093459783843974),(1086,1098999269451530309),(1087,589329584920792348176835461254),(1088,106389641527147772022104089),(1090,3800484181232660586504),(1091,1612345298024800335),(1092,14021128846212858519629),(1093,63472928973486646865283564612406525956),(1095,1116972980930379896),(1096,887308094182588581),(1097,229256563884124),(1125,2398292924906894262280),(1134,208924121587772),(1137,73753035317191154129739940),(1139,12618036868861838114889),(1140,139105000063164),(1141,2892057),(1142,3579082721600297181204),(1143,846777897163497605),(1144,25636610142),(1145,25636356179),(1146,34156213174253781957345348),(1147,1540282755446259737),(1148,3383639),(1149,3383607),(1150,2535578531064154405952809383346192),(1151,238708374114582548),(1152,25636610145),(1153,3416445),(1154,37783433305411993916112928),(1155,37783433354953239219109968),(1156,227069955653670),(1157,1071984270166614182),(1158,210014909112423),(1159,210027525423126),(1160,23019110422),(1161,1540282755446104086),(1162,20804182038),(1163,20804460597),(1164,3383679),(1165,3137917),(1166,1153060609204199605),(1167,4612194984565821636688),(1168,14094924821460748582982),(1169,4612231016111485501508),(1170,1157564209166024768),(1171,72544293960510362747142292),(1172,136901277843508),(1173,1044961022799282309),(1174,105561169920064),(1175,1801492083522560018),(1176,8053653528),(1177,66526762426390),(1178,7140220298471078672558488222375959),(1179,1153060608600187068),(1180,13577312605487772540976),(1181,13540387581146570522690),(1182,544961945942671396),(1183,563003286044246048),(1184,1724931989905735712),(1185,633901773527669423098173849748),(1186,1544791303614152742),(1187,2548021),(1188,76473561187228334476247236),(1189,2892097),(1190,436893148682518560),(1191,2629941),(1192,210015110414430),(1193,14094852763866106617878),(1194,9445872513900344999997),(1195,549492487162036256),(1196,66524010545172),(1197,25636610158),(1198,6863004042621361627236),(1199,66524815949856),(1200,495447640419729440),(1201,1098979476296319140),(1202,9445602263833815416977),(1203,1139543212715376833),(1204,66524010323973),(1205,77380144655277889508679840),(1206,9076798001593969074199),(1207,169328347742228),(1208,1724940787072729168),(1209,25636487219),(1210,9445872508951536042172),(1211,1153060608666992819),(1212,4464621025928227135520),(1213,262470492037476332793191841836),(1214,1098981675520925843),(1215,12101573072442572177416),(1216,1477288984572379144),(1217,3449175),(1218,1603336997244919844),(1219,1153060609606779061),(1220,2150190453584585897409895756611588),(1221,1585320400987488321),(1222,23690453086),(1223,210014305050718),(1224,8120885273),(1225,3416373),(1226,238051180060713),(1227,9445854497302006636713),(1228,1044936279962443912),(1229,75264081708555524902273188),(1230,1157563659343888481),(1231,3383655),(1232,2941285),(1233,25636356187),(1234,14020088513050138124341),(1235,129207717519384),(1236,56830176109916901507060299555066134532),(1237,9445791439208024776856),(1238,1139548159779283125),(1239,25637544030),(1240,8560158544446727987336),(1241,1720563080452825110),(1242,9445872482560236716185),(1243,1157561459784024129),(1244,170978420686880),(1245,563017031751532604),(1246,169878909059104),(1247,208915598639164),(1248,208915598770236),(1249,2398346974700297814048),(1250,10920801280799883444249),(1251,27716984929),(1252,27716984926),(1253,226503757889568),(1254,12618631402836523008025),(1255,77380144655277889709932689),(1257,292759817054060552),(1258,1044961022799585444),(1259,12101392913613734617113),(1260,1540284404713799750),(1261,2271904730338006202848682145497134),(1262,1724930340168548422),(1263,175928370536496),(1264,3449161),(1265,292766963275603976),(1267,76473782561672966145056988),(1268,67076517937190),(1269,170428396429350),(1270,1612459098283761702),(1271,292766964483620886),(1272,1787965337627713540),(1273,1540287703248609305),(1274,10920783262552881692677),(1276,1098993770953867357),(1277,169328817643556),(1278,13209264929288661360678),(1279,2810165),(1280,20804558886),(1281,20804182054),(1282,1711436585461653596),(1283,95668787273862),(1284,869295895300309140),(1285,210014841978902),(1286,193520556802073),(1287,3468379744108309430294),(1288,2535600816102031433779980949389353),(1289,25637412989),(1290,208915598770268),(1291,68725986705446),(1292,25636380731),(1293,13134568224770857803817),(1294,12987016787982039982112),(1295,194068164870176),(1296,3579091739246523285536),(1297,12987016787981905764384),(1298,25636380763),(1299,4612235516959917572128),(1300,1720442135448969310),(1301,13208364209366475923529),(1302,170427859386390),(1303,3514697),(1304,9003074083391569174565),(1305,75264303281182181286019237),(1306,945901049773373143999855468604),(1307,1121523316177813670),(1308,12101424440460527869977),(1309,1441205211434975257),(1310,1787965337157812228),(1311,9187541525778134745284),(1313,9445602263833211363488),(1314,13208364209366677250121),(1315,3088737),(1316,14020088513049064480837),(1317,29058547750),(1318,7647072601812231753838886241509446),(1319,8634116660276118233255),(1320,12101573072442572193800),(1321,99136086609449551411879961),(1322,12101573072442572193860),(1323,1540284404713799702),(1324,869298644079460476),(1325,4949489844324939357503795451207688),(1326,9261364506677514371220),(1327,77380587498732848476881044),(1328,2531609),(1329,2941239),(1330,131957435981998),(1331,13134568224772871299149),(1332,33551491928950896100589612),(1333,193520556703769),(1334,9335097462319832473764),(1335,20804059161),(1336,171154379704025096),(1337,3481897),(1338,3210102802481169088534),(1339,1261030437799796743),(1340,309521886228262374873487507488),(1341,20805115926),(1342,188572754436118),(1343,4612194981816907989030),(1344,24093081710),(1345,136903023714438),(1347,140754468831420),(1348,25636610135),(1349,1612350795918647366),(1350,1657386792527913008),(1351,1121525515468800072),(1352,8892344071105932869648),(1353,9445872513900344090685),(1355,107598382897330015296585737),(1356,846777897163456665),(1357,68727597662268),(1358,1022420481855627428),(1359,15053002574194771812358),(1360,544987237797478422),(1361,8389599326),(1362,9445872513900143747260),(1363,544988887400448032),(1364,9076843046387410083975),(1365,1477288985042165768),(1366,1022418282630906004),(1367,8781690634858913120422),(1368,8892371100950437871782),(1369,1612349146651205670),(1370,3375225),(1371,8117414159882596286597),(1372,13208332683068834390054),(1373,9335151509363249086587),(1374,63478101351935289216685842487411720272),(1375,8389599329),(1376,9076870068535266418886),(1377,9076838540037124833391),(1378,125355601207437),(1379,66527366406185),(1380,123314603042287727034376258),(1381,13134644792563942072388),(1382,1612349146651205673),(1383,981897982155882520),(1384,544988885588246553),(1385,202317723689008),(1386,13134590742770001485897),(1387,170430141087763),(1388,544961945942654984),(1389,20803928083),(1390,20803952659),(1391,12986944728737324933137),(1392,20804427798),(1393,9445872510600199241915),(1394,14942340134597927993410),(1395,66526963793945),(1396,2435204416456364179460),(1397,544953148775776276),(1398,74357498236005667501834374),(1399,981897982156210240),(1400,20804755494),(1401,25636462686),(1402,1098993770953416725),(1403,37480611536681379444654146),(1404,37480611545690227966836802),(1405,227055460081689),(1406,9003056070092773687460),(1407,25636487265),(1408,3088713),(1409,9002857885867424759961),(1410,14020088513049064284205),(1411,262472003526792244406432153644),(1412,1261043631469543432),(1413,13577312604388126752847),(1414,13134536697925876686916),(1415,1724930336477102102),(1416,14610298741271156064322),(1417,23690199062),(1418,1711436585461653564),(1419,307042983687519092713074475052),(1420,25636356155),(1421,3800322039550977507336),(1422,25636487227),(1423,210027525054511),(1424,9445872513900143747292),(1425,2302073),(1426,277330607695589446404865884176),(1427,13134568224769045602309),(1428,8781695141208057897161),(1429,20804231206),(1430,29058449430),(1431,1612345298225651719),(1432,544996034964373542),(1433,9445872510601273245907),(1434,14905446628855839596585),(1435,1612345296145506342),(1436,170427591024662),(1437,1261055728781828104),(1438,1585320401457225760),(1439,1612345298024325127),(1440,465523892125557326400555437718122614956036),(1441,544994935452770340),(1442,4169428083102863474761),(1443,16712032280),(1444,8053768216),(1445,544953148775759880),(1446,544953148775776264),(1447,13134536697922386567173),(1448,1098999269787467924),(1449,4464440855001540362257),(1450,4612122917624860639254),(1451,1603340847884836932),(1452,1603336998922854436),(1453,1585320401457192977),(1454,1540298698834763798),(1455,16710811672),(1456,1603411766250586180),(1457,13208377720165357969481),(1458,1098999270055903380),(1459,9445854496202495418552),(1460,9445854496203099398328),(1461,252559716987521837668862312452),(1462,9003074085041173471396),(1463,4501514520123564343376),(1464,1121526065091354820),(1465,1121523316177797229),(1466,1121527164602982497),(1467,9445854496202428293304),(1468,8412679160296561352741),(1469,596758434119235748101247860910),(1470,1153060608667295932),(1471,1603340847884836900),(1472,8389599342),(1473,1540278906820018201),(1475,1720563080654151702),(1476,3088695),(1477,66527366127657),(1478,8255381526),(1479,8120606742),(1480,75566940623003906559590578),(1481,1008926177124515936),(1482,1945743062022676502),(1483,169328817643540),(1484,4612194980714980483113),(1485,1400676115538296870),(1486,563003281882955798),(1487,262470492037476332790507159556),(1488,10330613566177009647636),(1489,170980568391702),(1490,226503757889584),(1491,1697917539570728982),(1492,436900845263912982),(1493,589330189420618157237992784041),(1494,4612194981813351161892),(1495,544975691784421384),(1496,9076856557183004123301),(1497,617059671550926868),(1498,1153060608667254977),(1499,16712032328),(1501,8120606745),(1502,1261055726097432584),(1504,1153060609606975676),(1505,436900847075991577),(1506,9187347846801680384148),(1507,20804182041),(1508,29058850869),(1509,170431214952489),(1510,1603411766250586148),(1511,175926222913561),(1512,29058572313),(1513,72846340682231216505757705),(1514,76473561187228334476247204),(1515,10330505461644010897425),(1516,129208120287433),(1517,68727597703255),(1518,9076870068535266394151),(1519,7121298999747529801873),(1520,68727597834343),(1521,175926223011865),(1522,175934544551961),(1523,170430141210649),(1524,2695489),(1525,13577312605486631624745),(1526,495449291633590304),(1527,9002898418264071094436),(1528,1058452027183333392),(1529,9445854497302006735029),(1530,10330361346455935025169),(1531,9445818463007429746864),(1532,140754468823228),(1533,963883583378350217),(1534,10920927384338698674184),(1535,1108014716520554631),(1536,1153060608599883957),(1537,25234964715),(1538,68916815426303677304217637),(1539,140753260478588),(1540,1153060609539793084),(1541,262470492369526738817313333252),(1542,170431214854169),(1543,210015110439015),(1544,227057540669543),(1545,1008926177124515935),(1547,1261021641035620360),(1548,1333122117772058632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2689477,get4 s2689477 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2689477 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9b24e8c16514dd 0x16fc2d8826f05ee 0x279636c8be685ef 0x13124fbc5f10f26) (w 0x2ba420882f70032 0x29c4fb846b10a6 0x220c1bb805b177a 0x16f42d887930d22)) (q (w 0x106c1fc84dd0086 0x34c20f8439113e 0x236c2f8878711f2 0x844454019847a) (w 0x296c5de8193079e 0x20e429088d700be 0x643e18231046e 0x106c0218439113e))) (q (q (w 0x148c10284dd083e 0x1e4c35886911106 0x17c43c3891911f2 0x16c4069823d11b6) (w 0x14c44e884f10926 0x23342f887930db2 0x236c4d5852f00ee 0xdf41c08acf047a)) (q (w 0x271441c401986ee 0x13c444f81650336 0x6438885e7085a 0x1e4c3588531040a) (w 0x14bc03b88cd0be2 0x2b3c11e88db1356 0x661bb837d0702 0x1da417bc669153d)))) (q (q (q (w 0x235c37783f90f7e 0x137455080431072 0xd4428284fd09ee 0x11340698481139a) (w 0x274427885e7115e 0x14c410280191726 0x1e4c35886d91106 0x17c43c3891911f2)) (q (w 0x26ac2978077119a 0xe04567823d11b6 0x2fc200cc37706fa 0x72c40b822d07b2) (w 0x26a4457422d913e 0x64c0b58143084a 0x1bbc02d87690322 0x8cc27986231072))) (q (q (w 0xdf41bb8205046e 0x1dc46688830702 0xc742ee84d087b3 0x17c0c9835b0276) (w 0x1f0c11888390a42 0x22f41ec88d707b6 0xd8444f86a9045a 0x14b41028019065e)) (q (w 0x1e4c35886910a62 0x1e44517878711f2 0x8f446d89ab0be2 0xddc1be8381159e) (w 0x3c402d86228033 0xdf41bb81090252 0x17c52d422d8702 0x227c1ed86a887b3))))) (q (q (q (q (w 0xddc11885050c46 0x1dc466838106fa 0x64c518835a898b 0x14b444f852100be) (w 0x99a3b4c8390a62 0x4ec0a18853017a 0xdf41bb83810dde 0x9a42df84f08f7f)) (q (w 0x2fc3708161068e 0x14c429781c10166 0xd8427846e18bc2 0x1784370826b0b7e) (w 0xd8627b85310a5e 0x2844370c8e911bd 0x14cc102836110a6 0xd4441c852d0a46))) (q (q (w 0xddc1c084f70dde 0x1efc49e816506fa 0xbec17c820509ee 0x236c03b88cd11ae) (w 0xdf41c08acf047a 0x642c9883906ee 0x22bc5f3885286c3 0x16fc2f3826909ef)) (q (w 0x17743b4832f09e2 0x17c0b281930276 0xd8444f8521138a 0x14c429782051072) (w 0x1b642c982fb05f2 0x1e4451787930d62 0x6403b88cd0be6 0xe04567823d11b6)))) (q (q (q (w 0x2b7a1b0c37706fa 0x19244578b930902 0x12427888df0bce 0x188c44f86ef065e) (w 0x141427c819b098a 0x28bc39d83610462 0x164c46b85f30f22 0x236c00c85310a5e)) (q (w 0xdf41c08acf047a 0x12603b88cd06ee 0x22bc42980d31459 0x16c42df85e704d2) (w 0x13ac2738165032a 0x235c1ed86a9065e 0x14bc11882330c46 0x12417d82f90a62))) (q (q (w 0x1e4451787930db2 0x1dc46680190be6 0xe04567823d11b6 0x214a0cac37706fa) (w 0x16c413484cb180a 0x59409d84e91216 0x20e402f81910326 0x17cc3c986b1032a)) (q (w 0x14c4296852f040a 0x236c00c82fb05f2 0xdf41c08acf047a 0x12403b88cd06ee) (w 0x6565ff8a068033 0xbe613c85ad1705 0x1e4c3c386d911f2 0x59419780d30bde)))))) (q (q (q (q (q (w 0x2ca445784e909ce 0x22ba17dc52f0a62 0x6444f8b290226 0x233429785310092) (w 0x8f446d8ab500ee 0xe041be8377159e 0x14cc2e786288033 0x110c46d40498a5a)) (q (w 0x300203bc0190bde 0x8f646f81c714b2 0xd8626588910991 0xe06298852d0382) (w 0x1da070c0e1115d 0x6203bc8af04e2 0x8ea00cc0770856 0x71c0e084fd0a0a))) (q (q (w 0xfbc2cb40778032 0x1c2c138c8bd0c96 0xf6e298852d0a5e 0x3820cac19509d1) (w 0x24640ca80e18bce 0x14bc2f7878711f2 0x8ec1ed88db0a62 0x640e381c10472)) (q (w 0x120406d8ba887b7 0x188e06987a2898b 0x107a325c4810236 0x277a354c48114fa) (w 0x1e8e2f987930dda 0x4344af47bf840a 0xaac15a8c069117 0x24f606b8ada9217)))) (q (q (q (w 0x90c0a1890b04b1 0x21a410282ea9217 0x236c2f687930dda 0x70411d83db09f6) (w 0x12aa4d4c1c70032 0x277c45e49ab88d6 0xbc423c81091356 0xaac60088df11e2)) (q (w 0x246448588531352 0x1e4c3c386ed0cee 0x13cc46d88c50bda 0xf6c27d85930b2a) (w 0x71c0e088390476 0xf6e00c8869040a 0x21a22cac481115d 0x300a485c019022a))) (q (q (w 0xaac5fc49a98a06 0x162c29b82ef11be 0x1e4c3c786ed0ef2 0x235c32c83d70bd6) (w 0x13e427f88db118a 0x242c1ed82050a06 0xbbe45e801910d2 0x1c2c4e6c95f11b5)) (q (w 0x22bc213889f05de 0x14c4297890b0902 0x22f400c8869040a 0x242e2ec862885df) (w 0x162c22c853711be 0x1e3c39d87790942 0xf5c32c85eb0f22 0x227c46d88c511ae))))) (q (q (q (q (w 0x1dc28184f909fe 0x64102852d0a66 0x1de17788bd07b6 0xbbe29685331215) (w 0x71c462895d0995 0x72e298852d0396 0x1dc38587a311b5 0x22f410285310a5e)) (q (w 0x242203bc01910d2 0x1e8e3c987870db2 0x1e8c178810304f5 0x64434820502ca) (w 0x24263c986d90dda 0x1b640698ae11705 0x242e3c388f90f26 0x14bc48480e109d1))) (q (q (w 0x1e1c48c88f90a62 0xad437040e18bde 0x1b86155852d0a66 0x1f941a6890b115d) (w 0x23bc05880b5062e 0x214c133832f102e 0x14bc5d884f10dc2 0xaac0d2819b0a62)) (q (w 0x26a43c986ed05d6 0x21a410283db01c2 0x194c46f40b18032 0x16fc1348853056a) (w 0xaac058819f0b62 0x26a43c986ed05d6 0x14b429980e1034a 0x21a403b83db040a)))) (q (q (q (w 0x11141a740b18032 0x140c5ff84e7085e 0x14bc05888db0bc6 0x1dc1ed853106fa) (w 0x221c366897a80ef 0x168c305838b03b2 0x2a342c48b1d0b4e 0x220c2918561121a)) (q (w 0x23ec03b88cd040a 0xf7a058c919133e 0x168c51584d9082e 0x235c2b0890d0c76) (w 0x233410287c3046a 0x24644cf88f900ee 0x191411f807f01c3 0xad446f846f0c5e))) (q (q (w 0x71c0e082eb0556 0x1bb43c382050a5a 0x17bc3c787790f26 0x3820cdc01910d2) (w 0x1bb410282f1023a 0x1e3c3bc87870f26 0x22f400c88690bde 0x177c0e5419b8336)) (q (w 0x105c13d419f918a 0x176c54488de8397 0x17ac3c3891910a6 0xf7e010814a87b7) (w 0x205e0ea81d90979 0x235c11a81110f85 0x21a4102895f0162 0x1e3c3bc87870032))))))) (q (q (q (q (q (q (w 0x21a410282eb0bd6 0x17ac3c986ed0032 0x2c421d88da8163 0xab415986bc91df) (w 0x246447988e69213 0x192c3f2495d91f2 0x22f42148443115e 0x64434820511de)) (q (w 0xbaa058c0b111b6 0x28f458848ef929e 0x46c02f88ca929f 0x26a621488ae9197) (w 0x110c3f282050c96 0x14bc138801910d2 0x2c411d82390a5a 0x9c60e380190382))) (q (q (w 0x23141f084ad110d 0xe1c51e84cd0e36 0x5bc09d8025063a 0x28e40c8819306b6) (w 0x220c296805f0c1e 0x1dc4668335040a 0x5bc21e87e482df 0x23e43c986b1117a)) (q (w 0x1e445178787133e 0x135c5c0416f8bda 0x1094457438786b6 0x5be45e816f0c1f) (w 0x227a38dc5dd0995 0x15fc13888db02de 0x6411c807f0476 0x2c441c81c70382)))) (q (q (q (w 0x5b459b827482df 0x1e1c4cf87930db2 0xcf433486fc93ef 0x741258417075a) (w 0x63413d8637006a 0x23c460c827513ee 0x1ac436c860502da 0x17b43c389190f26)) (q (w 0x191446f816f06a2 0x14b411c83ef0b2e 0x71c0e0823b0a5e 0x20e413888db117a) (w 0x6403b88cd0162 0x25ea058c883040a 0x236a0b7c2af056e 0x6443482710f7e))) (q (q (w 0x11243f240b18162 0x814442805f0473 0xcd428388c51072 0x70411d857f151e) (w 0x233405881c70032 0x19d445e427180ee 0x1dc466833504e2 0x8ec2bf8a8f1072)) (q (w 0x2c40e380190382 0x9c421b88ae84e3 0x1a9c47d8c0c84e3 0x1f9402f816d0322) (w 0x8ec2bf8a8f04e2 0x8140e381c11072 0x2c403b88cd0032 0x10bc41488bc84e3))))) (q (q (q (q (w 0x158400c8869040a 0x2c4138851311ae 0x12237ec077119a 0x14dc46f864108d2) (w 0x1dcc49c8587117a 0x227c1028a2b133e 0x143c46284ad0a2e 0x9c428988d70ac2)) (q (w 0x12603b88cd0162 0x12602486fd115d 0x9a62d885bf04d1 0x277c08689a71179) (w 0x8143c986ed05e2 0x236c2f9801910d2 0x17c0c942718092 0xbac1558b028dfb))) (q (q (w 0x1efe00c8869040a 0x22bc2f980e10f0d 0x8fc03f823b04e2 0x6433981c1038e) (w 0x1efa070c04911b6 0x214c37687e507b6 0x17bc0cd87931216 0x69428a889f066a)) (q (w 0x22bc46d88cd0162 0x38403b82710092 0x1e8c36c81ca8337 0x6960b6879313ee) (w 0x66c0e0cac71071 0x12446d8077119a 0x23320cdc271115e 0x12446d80770382)))) (q (q (q (w 0x1e0a0e0c271115e 0x6443482050222 0x236c0e082350f86 0x2c1c47841cb8092) (w 0x18ac46f82af0972 0x15b40e582ab102e 0x227c46284ad148a 0x14cc2c985150a16)) (q (w 0x2334441852d0a46 0x16dc13888af00ee 0x1e243a481c10336 0x17cc3c38919133e) (w 0x21a402488db0162 0x25ea00cc0e10032 0x14b416440498aca 0x17441c040778a62))) (q (q (w 0x3862f181948163 0x65646f82d71811 0x11bc466870b1179 0xa1c41c88531796) (w 0x66e298852f051e 0x18ec2408433115d 0x288c466889f0ac2 0x166446b85310e16)) (q (w 0x706296852f0032 0x22f20e5c42f115d 0x1cec0e0823b88de 0xbb437186eb1232) (w 0x18a422c8c090556 0x21a42e785330a5a 0x2e920e0c8df032a 0x66c41c88fb042e)))))) (q (q (q (q (q (w 0x66e43482ab051e 0x66c3f2811b0475 0x18a40ca88690382 0x14cc46f85cf1812) (w 0x14bc00c859911ae 0x26843b7419b8a5a 0x3820e0c14316fe 0x38629881c70a5e)) (q (w 0x1b2c15c82b10381 0x233405888c50a6e 0xa2c429883901c2 0x26e45f340b18506) (w 0xa3c3f2811b1352 0x21a41428853056a 0x166446b819b0162 0x706296852f0032))) (q (q (w 0x7040e3c43b1179 0x231409d80768383 0x23340b68a7f175a 0x70441c80e1042e) (w 0x235c0cd80b110d2 0x14b429780190b32 0x107c19a8bb680ef 0x34c0db87ad1306)) (q (w 0x179445785610902 0x1c2c46680e1876a 0x642cc88d70a62 0x65403b852d0a5e) (w 0x6560e384430fca 0x11642f285951441 0x302431486010556 0x1dc29685330b9e)))) (q (q (q (w 0x21a422187e50236 0x38446f4195832a 0x14c438588cd032a 0x14bc00c859911ae) (w 0x110c3f280770a5a 0x386237862880ef 0x2dfa03bc077038d 0x6a4462813b0a6e)) (q (w 0x5b444f8839064e 0x244c13c833502ca 0x1b6400c80d3083e 0x260c3d587490f66) (w 0x237c2b081b70f5a 0x23345a384810c86 0x235c298852f0e16 0x1dc32788bd0c9a))) (q (q (w 0x66e6088798832b 0x235a0cac1951351 0x190c46f864d0162 0x18ea058c19500ee) (w 0x34c53e89130f72 0x23342b081958902 0x235c298852f0e16 0x22f422187e50c7e)) (q (w 0x7064d480770c82 0x19ea138c2b50e55 0x2f2c12d8277012a 0x14fc3a881750486) (w 0x1b6430282b51406 0x1eac48187b30cee 0xcd438f42c9981e 0x166c24088cd0786))))) (q (q (q (q (w 0x22bc44f870b0236 0x10a421f88bd0cae 0x14c4296852f0876 0x2c443480770032) (w 0x1de22187e50382 0x1aa448984d713d1 0x34c0ca848114fa 0x2f451982668163)) (q (w 0x140428184b5059e 0x25943e1419580ee 0x50c36588750556 0x110c3f2819510a6) (w 0x14dc28188390032 0x237c03b84fb11ae 0x65603b85fb0a3e 0xf0c51c89c90dfd))) (q (q (w 0x144c2ce83351072 0x14b429788d7151e 0x70624080770032 0x136c28b81871071) (w 0x1d243aa889f16fe 0xb4c3d587ad07ae 0x14dc2b08a2916de 0x1dc30284810382)) (q (w 0x110c3f289a9095a 0x654466851f11be 0x6560e380770bf6 0x303a0e0c3351515) (w 0x1f920e3c7570f5e 0x1eb44f0844314a6 0x20e419a8561036e 0x227c27a88cd0a1e)))) (q (q (q (w 0x231428388d70a1a 0x147c46f8077032a 0x260c4f941b79352 0x22bc3f28c0f0f5a) (w 0x6dc45e842f0892 0x141c46b851f11be 0x143444f84f5119a 0x65603b8195118a)) (q (w 0x8ec0dbc3d70741 0x116452287590e76 0x173c31489a90ac2 0x140c466852d0a66) (w 0x145c44f850f118a 0x8ee03b851311ae 0x15840e38a451351 0x145c44f823b11be))) (q (q (w 0x143c462851311ae 0x8ee03b8503119a 0x1584169c48917d9 0x654434811507ae) (w 0x235c11d8641117a 0x233428b889f0a26 0x8ee03b88390a06 0x1de425d83530b09)) (q (w 0x303c3d587af0e92 0x237c29b81c71516 0x235c25685610476 0x144c46688c5113e) (w 0x20e4281850f0a2e 0xcd433a823b80ee 0x13ec4668a8f115e 0x2212193c07711ae)))))))) (q (q (q (q (q (q (q (w 0xfbc3e1805d042a 0x22bc19a8327117a 0x2a3c11d819510d2 0x141c46284fb119a) (w 0x235c297859d00ee 0x17621480190a5a 0x17602e85fb00ed 0x8ec2b084810f3d)) (q (w 0x231428088cd00ba 0x10cc45780770a1a 0x146c29b830c864f 0x227c2bf8185096a) (w 0xae0158160861b 0xc9c44f83d71299 0x21a402e823b042e 0x14e44bd4327832a))) (q (q (w 0x45419343818a76 0x188a193c19510d2 0x1740ca8869042e 0x14cc07043a18476) (w 0x17ec19388bd0a5a 0x72a070c0770bf2 0xe8619388bd0742 0xabc15b89d3160d)) (q (w 0xc3430283cf14f2 0x22bc02f80e111be 0x17dc222842f113e 0x85c03b88830a46) (w 0x22f40ca886900ba 0x23141d0823b064e 0xcd40b6861681c3 0x227c0ca8869042e)))) (q (q (q (w 0x233402e823b0a1a 0x72c03b80e109ea 0x1ee202ec327117a 0x23c448880e19226) (w 0x43402e41cb81a6 0x28a202ec19510d2 0x71c545419593ba 0x22f402e82388477)) (q (w 0x1d54515405d864e 0x28a40ca87ad0b52 0x9620cac3350ac2 0x17fc03b42398286) (w 0xb5c5fc405d80ba 0x128422d859080ef 0x148c11e80270902 0xd7c18f873b1106))) (q (q (w 0x17c2f88791145e 0x8f602e88db118a 0x59c15588fd180d 0x90c27182590326) (w 0x148c11e88530286 0x1e4c33b86b100be 0x17446d88690be2 0x13fc41c889f0786)) (q (w 0x1fc45e84f3118a 0xddc2ce837d07e6 0x14bc00c859909fa 0x39211ec8d70a5a) (w 0x17841678101158a 0x109427b40e5814e 0x8b4078846b01ca 0x1a4436c80cb01de))))) (q (q (q (q (w 0x17446d85f10f26 0x8f441c87e500be 0x13cc27e84ff113e 0x14bc2cc88690fca) (w 0x39600c852d11ae 0x237a116c05513e1 0x1e1c48c80771202 0x22f402e88db0bd6)) (q (w 0xdac2cc407790d2 0x64296852f0b3a 0xd7419a860e847b 0x17c43c88a2f061b) (w 0x17446d88cd0786 0x227c1f787c300b6 0x14b4297859d07d6 0x235c07280770032))) (q (q (w 0x2afc46f40778fca 0x236c32888bd0c8e 0x962072c8d700ba 0x3944344327848a) (w 0xdae5958b2481cb 0xe86242856b0c69 0x267203bc0e500ed 0x1dc072c61905ce)) (q (w 0x45c13043b580ba 0x166c1f787c300b6 0xf6e00c852d0a5e 0x15b427bc0af1005) (w 0x148c5c0895f15ba 0x240c3a486d91106 0x1e4c376867d0f12 0x143602e88db0bde)))) (q (q (q (w 0x1a44130805500a2 0x17446d85ef0f26 0x2334462810d04c3 0x1a441ed84ff0a16) (w 0x235c45e85ef0f26 0x257a1edc05d11b6 0xfbc3e18215022e 0x1d7228dc05d11b6)) (q (w 0x151c14e851f8cca 0x187c179839303a6 0x240c30285231536 0x19f43c389190f12) (w 0x236c2f787930dda 0x8c1c3459180ba 0x1c0c09d818f1312 0xaac15a82b710a6))) (q (q (w 0x3cc04a80a70b22 0x220c291867d01e2 0x1ac434886ed05ce 0x17bc3c88a2f0f26) (w 0x17c02e88db00ee 0x43425a87e51072 0x1741a884d50a3a 0x22f441c851b0b36)) (q (w 0x235c00c87e500ee 0x2cd21c3c52d0a5e 0x1384179803f0cce 0x220c29182b509c6) (w 0x17c07980f1012a 0x1041908ae88b23 0x17c4418a3906be 0x2cd44e24593812a)))))) (q (q (q (q (q (w 0xd0427886fb02ca 0x148c29784130bce 0x165619788cd0a62 0x4fe09f820f0325) (w 0x165431c8417115d 0x2ba220bc041074a 0xc8421288af01a2 0x16442c9841713ae)) (q (w 0x19f407880f3012a 0x1a4437686051106 0x1e4451787871232 0x166c46684f3118a) (w 0x14bc46b80190a36 0x1e4c358805f0a5a 0x105e02e88db0bde 0x105a1f0c71907c1))) (q (q (w 0xf6c41c8387021a 0x1dc3f283b5117a 0x166c1f58654870f 0x64296852f0a2a) (w 0x227c02e861905ce 0x39602e80e4876b 0x199c4c48b350321 0x2545a788830a46)) (q (w 0x3c4079813f165e 0x14c28643db895a 0x1bb433e83db009e 0x1e243a48787133e) (w 0x17b43c986910d62 0x233441c805d11b6 0x23143f2810d0fca 0xfac2cd850909fa)))) (q (q (q (w 0x227c1da80e5117a 0x64296852f070e 0x1f0a072c07711ae 0x46c08b88bd07de) (w 0x8f611e889e870f 0x14b4297851b0b39 0xeac38743b58032 0x12a4253845b08ba)) (q (w 0x8c51e83b5117a 0x3c40798041012a 0x8f451c805f06be 0x1e443488a2f0e76) (w 0x220c29185f30f26 0xe1c1e1805d11b6 0x64296852f0b3a 0x227c1c38260847b))) (q (q (w 0x231427f88cd0a2a 0x167411e88390a16 0x14b429780190b32 0x1f9403b80e511ae) (w 0x1744c888da81cb 0x214c37082ec847b 0x142411e802704c3 0x64296852f0b36)) (q (w 0x1bb444f811b1072 0x22f403b85f30f26 0x235c07288df0c8a 0x8f63f2805d11b6) (w 0x164045839515ed 0x1f0c2278485042a 0xf0c1f684a9094e 0x1e44340873b047a))))) (q (q (q (q (w 0x220c29185f30f26 0x22f403b811b1072 0x235c07288df0c8a 0x227c3f2805d11b6) (w 0xd7c1c784a88117 0x2f94318423d879a 0x175c24484a508b2 0x14b429984d50a3a)) (q (w 0x1cec3c986ed06a2 0x236c04585f30f22 0x1f9403b811b00ba 0x39446f8645117a) (w 0xfc271439591ae 0x9c5938853147a 0x12142408b11162e 0x17c441852308fa))) (q (q (w 0xbc21dac8c5012a 0x18e430586bf166a 0xed458c84a7078a 0x233427988c5027e) (w 0x1bb44418523072a 0x24643c487490d62 0x1a4407980f10f0e 0x28bc39d823d0f26)) (q (w 0x20e402f85f30f22 0x46c02e88db0116 0x191445e87e500ee 0xe5646b80e511be) (w 0x129c0208023129d 0x166c1e18a3906be 0x3cc04a823d072a 0x1a44517873b01e2)))) (q (q (q (w 0x17c2f987930f22 0x191445e811b0116 0x220c29685230a5e 0x1f9403b88d70032) (w 0x39446f805d11b6 0x1744e640419072 0x20e41f787c3042a 0x1042ce8077070e)) (q (w 0x235c00c852d0a5e 0x1164177408b8fca 0x17cc3c8873b0952 0xf0c1c3808b117a) (w 0x14b429780410b3a 0x1f9403b88d70032 0x39446f805d11b6 0x120421388ae8083))) (q (q (w 0x14542cd83c3094e 0x64296852f113e 0x236c2f987910e76 0x84260408b80ba) (w 0x2cbc04a8a3d0642 0x12b444180f101e6 0xe1e44189f0842b 0x2a442982dd11d1)) (q (w 0x14451e838715d6 0x14cc588821500aa 0x236c441852d0a46 0x2c34254421580ba) (w 0x18e21c3c3cd063e 0x2bdc252891908a2 0x1a4c1c38215094a 0x237c4418523095a))))))) (q (q (q (q (q (q (w 0x1d243c986910236 0x1cec3c3899f0f12 0x17446d85f30f22 0x142c0cf8260842b) (w 0x197c361419f918a 0x98610e805500a2 0xcbc58f81d106ba 0x1fc17882ed15ba)) (q (w 0x166c1e183f3088e 0x67c10a88cd09fe 0x2464517808b06a2 0x1e1c3c886ed0db2) (w 0xddc29785f30f26 0x64441852d06fa 0x191445e811b030a 0x17446d88d711be))) (q (q (w 0x1f0c02d830c80ff 0x22f2045c3c307de 0x1e44517808b042a 0x227c46688c50be2) (w 0x167428a84ff0a16 0x394020807f0b32 0x14b429788d700ee 0x1f9402e88db0032)) (q (w 0xbc408687e48033 0x236c2f987930dda 0x20e410b804180ba 0xb5c49b40778032) (w 0x95414a407f8c92 0x237c4e487868117 0x22f403b886900fe 0x39602e88db0be6)))) (q (q (q (w 0x2224072844f08bd 0x1d2444185230b16 0x1874359878f0ef2 0x237c30289030a6e) (w 0x1e2403b886900fe 0x236c00c88bd0be6 0x148c22f419f80ba 0x61c50042159106)) (q (w 0x8541c78b591246 0x113c35987490db2 0x181448185370c3a 0x1e24434807f11be) (w 0x6445e85f30f26 0x2e0210ac05d11b6 0x854072430d8b06 0x67e41c8077033e))) (q (q (w 0x2f642ee83d9113d 0x8563f2805d11b6 0x19a423b824b0efd 0x105401086bf06e2) (w 0x179c4578bbd0916 0x1da4197804309e2 0x5940c9813b0996 0x227c4e2805f079e)) (q (w 0x8541d38bd90bba 0x148c29788cd01ca 0x15fc44185310a5a 0x28bc35886910f0e) (w 0x1fc46f86050f22 0x17cc3c9807710d2 0x6402e88db117a 0x67c46287e51072))))) (q (q (q (q (w 0x237c3c38919181e 0x17cc03b886900fe 0x6402e88db117a 0x17455188da81cb) (w 0x29c2358410842b 0x16f42f388af177a 0x4ec0c7816509e2 0xd7c197831d09a2)) (q (w 0x177444f805f1472 0x14b429788cd17b2 0x28bc35886910a62 0x22f42f987930f22) (w 0x23143f2805d11b6 0x237c3c38919181e 0x17cc03b886900fe 0x67c02e88db117a))) (q (q (w 0x39418680191072 0x1dc434807f11be 0x6402e88db117a 0x39602f835e80ef) (w 0x67e35b816b1479 0x23a2186c393154d 0x14cc08d886905ae 0xb5c32c43778a5a)) (q (w 0x129422c82ef0c62 0x12642bf852d0a66 0x642f987910e76 0xddc2ec805d11b6) (w 0x1dc24487e511be 0xbbc244821485df 0x85c175407780ee 0x129c22d8ac8842b)))) (q (q (q (w 0xac430f42ef894a 0x15a435b437d8c12 0x1fe03f8868872b 0x10646f88bd0082) (w 0x1e8c5c6803f02ed 0x2c642b086710d42 0x1e1c48c86390c76 0x1dc0c285230bde)) (q (w 0x834109805d11b6 0x22f4020807f0032 0x1814514404191be 0x236c551804080ff) (w 0x141417d404180ba 0xed610982ea85f7 0x16121e1c3d71269 0x2bda1ecc58903a6))) (q (q (w 0x129c59e83f70792 0x1cec1bb841b094a 0x17cc3c3879111f2 0x10400c88830a46) (w 0x34c02e88db11be 0xf0a1bbc8af0fca 0xbec278889f065e 0x2e340b288cd0bce)) (q (w 0x14bc31c87a3131e 0x1e1c48c80770a62 0x17cc3c8873b145e 0x236c00c80410fca) (w 0x236c551837700ba 0xc7c1ac401980ba 0x1de24980188083 0xbe200cc4890031)))))) (q (q (q (q (q (w 0xbe60698039006e 0x22ba17dc6710d41 0x109445e407780ee 0xbec0bb407780ee) (w 0x6600c807685f7 0x1e4a03bc54512f5 0xf0e2f683779792 0xf26324846f1769)) (q (w 0x236a1edc02d0201 0x136a02ec05d0a32 0xea44bd43eb8b46 0x199436e82bc87db) (w 0xf4e22e83d2857b 0x174457842b0031 0x1760ec858a8033 0xfce1d583ad12a1))) (q (q (w 0x105631886030c69 0x64220bc58511a9 0x53c0c84447842e 0x74415e414f831e) (w 0xacc0a3825e88a3 0xb44324830888ef 0x146e10b8ad28a1b 0x64a10fc01b043d)) (q (w 0xdc2291c01b0042 0x18ec31c83ad0c16 0x90c09e84d28a5b 0x82435b44d38286) (w 0xac419342098422 0x19143238862864f 0x14c62a589668a5f 0x1ea2299c2b305d5)))) (q (q (q (w 0x1bd434e45918db2 0x16562e084c88b27 0xcfa2dbc4f30991 0x12c42db433f82da) (w 0x73600c81cc8b6f 0xb62165c0190595 0x6416642d98032 0xb0e00c82c2859b)) (q (w 0x2a2dec0190f19 0x640ee400b8032 0x4600c801083bb 0xf200ac0190029) (w 0x64410403d8032 0x8be00c822e8bef 0x21ba2fcc01910b5 0x645d546098032))) (q (q (w 0x6600c8a4e8c1f 0x2c00a80110ebd 0x9f4309846c8c2f 0x8843bd85f903ba) (w 0x176c168850d12d6 0x14362d3825888db 0xbaa30ec4f915f9 0x188e12c867b039e)) (q (w 0x197e15682b30d75 0x9b2286c50d0c41 0x1302339c1370266 0xabc422467b895a) (w 0x177c0ab861c8d03 0x88c11581cc8c3b 0x1a860ef862e8d3b 0x1aa6159814704b1))))) (q (q (q (q (w 0x176c374864908d9 0x1b2e2b4863688db 0x1b7631b872905d5 0x1b8632283e50955) (w 0x165237ac29d05d5 0x2c84285854b0bae 0xf8e1f1857c8b2b 0xc12381c38906b1)) (q (w 0x1a542764305845e 0x13a238cc5030d2b 0x8c4bf471f94ca 0x88c01447298036) (w 0x2fec0d747518a26 0x1da62818b668eb3 0x13a20a9c15314d9 0x25145c1476f8aea))) (q (q (w 0x88c0bc81ae8ef7 0x152c28584ca8f1b 0x1e7e16e8a988f33 0x133c265839d0ab5) (w 0x1efe4b982768f73 0x7323e1ca631565 0x9ac133824d02a2 0x136a410c2d90fcb)) (q (w 0x1c622b2c56502e6 0x168c1c848399552 0x214e0f886368723 0x248242dc78b16d5) (w 0x1c8c39287570f62 0xcec248856b0832 0x73400c876e8677 0x34402880ee90d3)))) (q (q (q (w 0x21d62af84ea90df 0x220e2d885bb099d 0x60a442c13b16fd 0x60e0d881ad03ea) (w 0x2dca28fc51f0a8d 0x12a244fc585063a 0xbb21eec11907ba 0x43407643cb8796)) (q (w 0x22f62e88600915f 0x231609981350351 0x21d238cc5e30e31 0xacc0a64875865e) (w 0x1eaa466c25b04ba 0x120446047ff8ffe 0xaf246bc86d0c92 0x29945ba48db83aa))) (q (q (w 0x4c4165803c91bf 0x244e174858a91fb 0x206a457c0cd115d 0x1c2a3ccc1330f32) (w 0x267c03c438d871a 0x5060a084d280f3 0x12aa0eec1f703b9 0x1e20fbc3bb076e)) (q (w 0x12f43a787470d62 0x1e612184ad0286 0x2fd215fc2bf15d9 0x1edc3c044d38232) (w 0x78c015478184be 0xae52f862f0c26 0x283a3dbcac514b9 0xe42490c0dd02d6))))))))) (q (q (q (q (q (q (q (q (w 0x18ec31c85690ace 0x175c5ea43919632 0x1a60348998926b 0x22a49bc71f09d9) (w 0x44398408b830a 0x8ba4a2c0150016 0xe0c0e6467f8cfe 0x184c38585750ae6)) (q (w 0x15442a985c10c22 0x25962a981cc929f 0xd0a4b5c2ab0e55 0x7d42cc43438ae6) (w 0x251e4a38bca83eb 0x132a0fac1fd03e9 0x16ec552836103be 0x18fc2a585d70b72))) (q (q (w 0x140af41df8a0e 0x21d60b2887492e7 0x19d24c1c67713f5 0x13cc5b64991866a) (w 0x26543d9898e9333 0x180c1c6499d8902 0x2dd43f0438d8b82 0xd824d0c55f0ac2)) (q (w 0x3c21b0c6290b82 0x16ac525404f809e 0x2552083c1070f66 0x1a8453649558c06) (w 0x83432f46a18aae 0x26a657d8686934f 0x85c4ef894b1315 0x1262b180489297)))) (q (q (q (w 0x96a2b1c13d04b1 0x2472477c24311de 0x4e43cc491d8bbe 0xd0e27e83428f33) (w 0xbda246c3f70919 0x9fc23642f7861e 0x19ce339882088db 0x253a3f2c6e90fc9)) (q (w 0x14941c0482189f6 0x12629380488703 0x14b24a7c17313f9 0x13fc47e430f861e) (w 0x176c16e897c8a5b 0xd9c3c6855891fb 0x7341ce832d06d2 0x78c0b086e9049a))) (q (q (w 0x1044263887b000a 0x9ac2e286310b96 0x2f413385db08ea 0x24740ce436785ba) (w 0xda62eb8798833b 0xc3a236c2d108d9 0x178c383430f95e6 0x171602f8bbc8ab3)) (q (w 0x41e2b08107131d 0x2592374c3d71295 0x1c1e316862f0c26 0x16c079478d8596) (w 0x156442a4117822e 0x1b4c48b4799909e 0x21ee28489488da7 0xbde2b3856105ed))))) (q (q (q (q (w 0x29d2272c4e50d0d 0x1dee069877b0b56 0x2582015c3fb0055 0xac4c343fb8ad2) (w 0x194a015c2dd08de 0x176c49381010f6e 0xac32282dd08de 0x194e1f5890c8057)) (q (w 0x23e434582f901e1 0x1ede37186e711f6 0x27643d188750c75 0x1e1c48c88f90902) (w 0xb7457181cc923b 0x2fec30749278bb6 0x183e0e285751032 0x16d62e085b50c59))) (q (q (w 0x2526451843b112d 0x50c4c987490f01 0xacc1fd86ba8f03 0x52404043fb855a) (w 0xfea040c47704be 0x264c3e243fb934e 0x20f421d88308f8b 0x152c3f684ee9297)) (q (w 0x259619789808fdb 0x2d2a4c0c4751769 0x269c178498780be 0x774184498b85da) (w 0x11c43cb41dd8606 0x2084316430388c6 0xa2c32187689043 0x12c40ac892a8ed3)))) (q (q (q (w 0xc8c1908984934f 0x2b5438749858292 0x26e620d885d07ee 0x242a4e4c3970659) (w 0x282c2f7855f05ca 0x23ec53d80d31232 0x273655a82e581a6 0x18cc26e887512a5)) (q (w 0x18ce21d886c89bb 0x245238fc71f146d 0x22bc43ac68711f6 0x246426e48af81a6) (w 0x137624080d311f2 0x1a1c4a9c10f01d9 0x18cc281886309ba 0x146406988af10da))) (q (q (w 0x1e7636c879c8c67 0x18b43018be70926 0xb5c23486490bb2 0x274e0898686915f) (w 0x23044ebc0d312a5 0x230424089a9115e 0x17643198769115e 0x137434346338a32)) (q (w 0x10ec420884b1742 0x18cc42b85030ed2 0x18ce28c85d901a6 0x1a3c2e284391145) (w 0x34c48a883d0dae 0x277643a8ba0915f 0x34c43688af1182 0x21d6069887493bf)))))) (q (q (q (q (q (w 0x17144f4c43f112d 0x34c4ee883110ea 0x146431989df0876 0x28dc233886493bb) (w 0x9e45298165065e 0x1a344c988fb0e0a 0x34c2e286890d0e 0x218c435892d0486)) (q (w 0x156421d89dd104e 0x18cc28c829113be 0x230443a895290cb 0x18cc28c80d3115e) (w 0x12642e2894a915f 0x18cc28c89d31292 0x111645784450932 0x18b4301879d17cd))) (q (q (w 0x190c24082d708ea 0x21d42e2492d9062 0x219431985d9125a 0x275a432c445115e) (w 0x21944f484811352 0x1712222c445115e 0x209421f884713a6 0x1464319844510ae)) (q (w 0x68e30181a2888b 0x18ce159821311dd 0xdde2f783770fa1 0x2472432c4450fd2) (w 0x12043c3891911e6 0xc8c4ff89d890eb 0x7c42758b6b065e 0x280c49e80dd02ca)))) (q (q (q (w 0x90c00084d5122a 0x1f2c12d48af8abe 0x1f7c45786d11326 0x23cc31d855f16ea) (w 0x176424082430346 0x68e3698503030a 0xa442ac86e90fcd 0x10fc3ec81a30f9e)) (q (w 0x1f44432843b0fba 0x199a0d1c4450fa6 0xc8c5c380dd01ae 0x1b4436b89930e4a) (w 0x18cc35d87df115e 0x18ec30685691342 0x1f8c000863911e6 0x140c0c284810486))) (q (q (w 0x35c2c887b281af 0x1f9c3e987dd0486 0x1f3c10b84c481af 0x68c31f87e701ae) (w 0x10ec3ee87d10fa6 0xc3a06bc44510ca 0xc7c19084190cd2 0x1f7c36387bb11f2)) (q (w 0x157c0a08b7504ba 0x24f42d1860d1242 0x431c88f30c76 0x37624082430fc6) (w 0x4ec3168409099d 0xe3412d825d0556 0x119c3ef84b109ea 0x23ec06e41418bb2))))) (q (q (q (q (w 0x120412181410d8e 0x1da43e7843b0fba 0x190c21f87d90fa2 0x11142ec886501ae) (w 0x14d4350836081bb 0xf5c0db858508b2 0x2dd43f6855f0fce 0x119c3ef84b109ea)) (q (w 0x1ec433b87790e76 0x1f6406e87b30f5e 0x1da432187cf087e 0x17643e8824301ae) (w 0x1114432843b0fba 0xef4008834e81af 0x6419484ed09d2 0x170c30986110822))) (q (q (w 0x13e425885d90b72 0xc5206ec4690872 0xca41c18011002a 0x46c42241418656) (w 0x250c2ab80dc8347 0x3761e481250c5a 0x13a0dbc12503b9 0x1c94031404f81a2)) (q (w 0x245436c87b30dae 0x8425f406381a6 0x2dac42683810046 0x122c27c85ab0492) (w 0x9dc13d893d0d96 0x1e8417283af066e 0x242c36c87491232 0x17ac3c987890f0e)))) (q (q (q (w 0x34c5c6800109aa 0x21d42f940d1830a 0x77421c884a83bb 0x34606888470a0a) (w 0x148c0eec16b15d1 0x1b64358827b127a 0x20942f782170f26 0x4069885501a2)) (q (w 0xc3e27f89cc81a3 0x17c3b3813f0ce1 0x59c423884d0ae2 0x124427e84f30492) (w 0xb9413b827b1416 0x1b6435889190f42 0x20942f787930f0e 0x2104068857f061e))) (q (q (w 0x1354031885710a2 0x372068c0d301ae 0x37623a82d70c92 0x2f9c48886d91729) (w 0x2304187c48101a6 0x176420980dd0657 0xb5c32481b681bb 0x207c23a832b036f)) (q (w 0xf0c06e82950bb2 0x37606b80d1014e 0x1134330812507b5 0x184420887970686) (w 0x16d431685b90b86 0x11d4096898112ea 0x191c1e185d905ae 0x35c053841301ba))))))) (q (q (q (q (q (q (w 0x146442b40d181a2 0x1454140d181a2 0x1ab42e383b7065a 0x88c3b785510a96) (w 0x6de23781b681bb 0x37214acba31229 0x178c304852d02f6 0x1e342ba843f09f6)) (q (w 0x3762e7863f08ea 0x11d416b88211301 0x2ba2195c63f0b9e 0x106c19b83f90e52) (w 0x1ccc47c88430cde 0xf5c253873713c2 0x212c494810f0902 0xa421a1c0d30876))) (q (q (w 0x212c3f9832b01ba 0x13543cc80a70876 0x34406b834310aa 0x291c440406380c6) (w 0x2ccc20840d18bd6 0x122c1fb841a81af 0x196c34180ac81bb 0x15041ca40ad8002)) (q (w 0x8241e7858b0b12 0x18c1bb42098e1e 0x2b2195c0630fd2 0x36c14a4343812a) (w 0xcac21d87dd0fa2 0x59c501432b80c6 0xdde21e832a86c3 0xddc42583c31181)))) (q (q (q (w 0x1e54053887c86ef 0x1dc21c6c5d90f02 0x110c1bb43958d7a 0x175c4cc43778656) (w 0xf0e1218238875f 0x17c2020c3cd0081 0xa6426843c9974e 0xf6e00386608533)) (q (w 0x106612580970209 0x94a222c7c50d11 0x2862e684110142 0x1ac433b821f08cd) (w 0x50c03c8b7f0e9e 0x2f0203cc16d0486 0x2a92226c5d905ae 0x2a4c11c446f8b82))) (q (q (w 0x28fa03cc24300f2 0x122e2a588130812 0x34c20f89e50e4d 0x18440a044bf866a) (w 0x2c82262cb210b2a 0x15cc20481410c22 0x14b62a58b7516e2 0x29d413c85a91735)) (q (w 0x12044d485c48a83 0x1dec2d685408b23 0x104418e8a1a8a83 0x279a2cac5c30a6a) (w 0x8e42e185ab179a 0x1d2423485d9071a 0x165431642398286 0x29c11c82ab16fa))))) (q (q (q (q (w 0x1d2423485d90f02 0x29142d78a388473 0x8e64c98238871b 0x1656451805f1675) (w 0x13022d6c16d1571 0x1c1a0a2c1450642 0x2940e644c18b7a 0x170430981530d3a)) (q (w 0x27ca052c50b0a96 0x34c2a045af91f2 0x15022e3c16d0a83 0x9922a0c16d066a) (w 0x204c4ba84ef0b82 0x996283854b1642 0x249a304c57d0b39 0x251c03c42db85b6))) (q (q (w 0x2b4228852280f3 0x18ce0ce884a88a3 0x2dfa341c20705e1 0x6743e846ad8a6a) (w 0x1ba60ce88408da7 0x26ca383c0bd0fa1 0x36e06d891101c2 0x2d12070c19d0655)) (q (w 0x36a0cac1950b4a 0x5b41e445a58902 0x36e24980da8793 0x25ea1e4c5610791) (w 0x14c27042118422 0x1c9e28d88d48e4b 0x26e20d3c231034d 0xdc51e47298662)))) (q (q (q (w 0x149429384168ee3 0xd6400f8324882f 0x197c176401f86ba 0x16141c98af68ef7) (w 0x1de43c8873b0952 0xcac3f047998f1e 0xe641cb84c88f77 0xe663238980872f)) (q (w 0x1612249c4930329 0xe2c58b43d587aa 0x22fa3e2cb5706b2 0x16bc3c347cb8926) (w 0x11e447345af8be2 0x1ca6394841e8fdb 0xb6a409c29706cd 0x204a0e4c1c9038a))) (q (q (w 0x7e40d548138c92 0x18fc323886c9043 0x210e0ca886a9083 0x234447088d70329) (w 0x217a426c8411146 0x190c24088671086 0x210e420884d124a 0x228c41e899111a1)) (q (w 0x214628c884d9182 0x22644168079108d 0x110c42840799136 0x1b3c0ca883a90a3) (w 0x21562098831106a 0x20b4423899d1141 0x289242fc89b112e 0x280a3ffc3f70ffe)))))) (q (q (q (q (q (w 0x21960b685ad14c6 0x209243ac5351301 0x213c3e888470a82 0x211e2408194904b) (w 0x20d43e786cf097d 0xc3c3f044bf8826 0x1f72187c4bf1322 0xc3c45c88310a82)) (q (w 0x1e430180b0861f 0xc3c44d88970fb2 0x217a03cc8510bb2 0x1e4426863f061e) (w 0x214441288510a32 0xc3e33286c080f3 0x1fa431f88470fcd 0x10f421d87e8897f))) (q (q (w 0x20f2360c0790a32 0xe32367c5190876 0x13043808753044e 0x232428e886d0472) (w 0x11a428c85d9103e 0x16521c6c645066a 0x23241c682390d12 0x146432286cf0876)) (q (w 0x238211cc6c100f2 0x8e421d85190926 0x10ec468423980f2 0x8e603c85190472) (w 0x146411c843b1145 0x10ec42b423980f2 0x67428c80790472 0x230433a883c80f3)))) (q (q (q (w 0x146403c83350c7e 0x1e44db88428473 0x1f721c6c2390a32 0x215422185c7097e) (w 0xcd403c8239071a 0x192c3f042398a32 0x18fc4678443042e 0x22e441a80791086)) (q (w 0x8e628c823911a2 0x34c0588a7d16b9 0x192c3ec40b18902 0x18fc4508443042e) (w 0x225c41680791086 0x8e628c82391146 0xbac31b82ab1575 0x1dcc3d785870a6a))) (q (q (w 0x1d6c4cf87570dda 0x238410b85610382 0x232441e88d110da 0x190432486451146) (w 0x176411c846900f2 0x169446040798a32 0x110c07041c18a32 0xe36221832a8473)) (q (w 0x8e603c82390381 0x1b8a1c8c9a30721 0xd9a089c2f10226 0x110c03c832b0bfa) (w 0x10ec0e0c1c10472 0x10f407080788473 0x8e440980e18382 0xcae03c832b0382))))) (q (q (q (q (w 0x44c05c81090055 0x2384324886d042e 0x8e441e80e10c8a 0xddc0e0832b0a32) (w 0xae03c81c10932 0xcec534831f0f89 0xcd458c88f30c76 0x25743a386ff032a)) (q (w 0xc7c1908c0a80f3 0x1d54522856b0f8a 0x1d1c35480790f5a 0x6544ae86c70dfe) (w 0x90c24082950ffe 0x12aa03cc4ad066a 0xf5c20b40b98246 0x149c59840e191aa))) (q (q (w 0x15cc56041138a52 0x65631f852c8247 0x21820cfc167033d 0x25b41ae41c18a32) (w 0x1e443488a2f01e2 0x32433442958f26 0xb2a195c3710186 0x4e42e642cb900a)) (q (w 0xb54317433b826e 0x146440242d58aa6 0x138c0f5819286ef 0x305a0c9c14300be) (w 0x159c31d405980b2 0x6c0764417890a 0xabc583401b81e2 0x6c3344493856e)))) (q (q (q (w 0x1b9c47d868b15ba 0x21425344bf8dc6 0x2bec343873301e2 0x1dc4078408581a6) (w 0x1a4456e827b0036 0xdc41e9873f0db2 0x1adc35e808508fe 0xbc415b82af0416)) (q (w 0x2160698b5505da 0x3c41e98037173d 0x2b7413d847f0036 0x23ec57d868b0e76) (w 0x21437186e70dd6 0x242042c0d316aa 0xae42b1420b8252 0x574556892a8a53))) (q (q (w 0x17bc5c48b388a5b 0xdc401455392be 0x9ec00d80f10492 0x2b74348855304ee) (w 0xde2f787930db2 0x133a2b1c4590db5 0xb343f2458789ea 0x15742cd459584fe)) (q (w 0x1696013882e8b37 0x192e09a813909d9 0x19d640285e7068a 0x2312354c5191091) (w 0x141c45e46c18a26 0x1b3e11988c48d8f 0xcf619e86f90d6d 0x2aba37fc5610ebd)))))))) (q (q (q (q (q (q (w 0xd8a380c139026a 0xd8e09981370baa 0x6a40c18065047d 0x4d4099800f037a) (w 0x13d43dc41838386 0x18645cc880d0ba2 0x206c09c8133037a 0x8fe1438362837b)) (q (w 0x70c09a88df146d 0x257415a8ba4850f 0x2024102848100f2 0x1fbc14784490d82) (w 0xd8e40a87fb10ca 0x1cf41b1844b1001 0x8fc3b68437100a 0xd8e0098009001e))) (q (q (w 0x13a42b9844b069d 0x178c27d84ed0893 0x4e409a83631022 0xd8e007881f086e) (w 0x3c2f18449146d 0x112609c8507026a 0x24f45e581750c45 0x1bb436c86771406)) (q (w 0x1814121861f0f4a 0x208c15a84490ebe 0x141c26585350a96 0x4cc1b1880d0ba2) (w 0x201439e87fb0272 0x207c11f876d086e 0xd8e0098009001e 0x202439880790e59)))) (q (q (q (w 0x60c21d85170a1e 0x201426a8815051e 0x1fec39e82c9086e 0x3c40f823f0eda) (w 0xd8c40d80130012 0x1d5c3d9865280f3 0x5b45e586d50db2 0x1db42b080790e3a)) (q (w 0x4c004800f047e 0x1e640f83631036 0x60e19a83d70cdd 0x1a203cc0790f99) (w 0x3c38c828f0a06 0x24da034c139026a 0x70c09c81350a02 0x13d438f428f8bc6))) (q (q (w 0x6f4411828f0472 0x20442f180690e3a 0x8fc3b6836300f2 0x4d440f8437100a) (w 0x1cf43e681c30272 0x1a600780090026 0xcea03cc54b075d 0x1a520dec3ff0bb2)) (q (w 0x8fe09c8135001e 0x117a147c38f0e05 0x10ac1bb433b8726 0x1b6448c87be86c7) (w 0x11261a28700875f 0x112e09c81330e35 0x17ac3c489031381 0x1a628c806888bf))))) (q (q (q (q (w 0x1406443833306b1 0x4c28bc42b0e89 0x9d2337c00f0012 0x1a433740998132) (w 0x152c26840698f9a 0x19be09c81330bae 0x1f32047c07d011d 0xce426f436386c6)) (q (w 0x14244ea44df82ea 0x1d1234ac1390266 0x110c3e646c18852 0x1c0c1b1888e8e07) (w 0xd8e00780130012 0xbc238dc43b1011 0x46c10b8a5317d2 0x13442eb88228e3f))) (q (q (w 0x4e409985350c36 0x186c585897a8e8f 0x20543fd868108ba 0x1de4227811b108a) (w 0x28ec10682130f1e 0x1a42f987930dda 0x8b4079475385ce 0x176c13780a701da)) (q (w 0x1afc387865f0fe6 0x20543fd8133026e 0x8b615582e700d2 0xcbc2af87010dfd) (w 0x1214116828f0f32 0x1d4c41185190e8a 0x1a445178a3b041a 0x1e4c3c8844f0dda)))) (q (q (q (w 0x21142f9897901a2 0x1fec00780090026 0x1a408d83d7102a 0x1c7c38e40d185ce) (w 0x13a42788503065e 0x4d400780090026 0x26bc17380690272 0x263c3af422d8bc6)) (q (w 0x129c3998919045a 0x3c00480130912 0xb9c034811b07ae 0x258a068c0d1103e) (w 0x1d7a116c133026e 0x1b7c27846ff908e 0xf5c09c81350bc6 0x1c062f5888e8dbf))) (q (q (w 0x1c3c40885390dbe 0xcd419887750f12 0x21743a483f7065e 0x4c394841b083e) (w 0x20543fd800f0012 0x29441df865c87ef 0x5c197834f076e 0x162c10282190dbe)) (q (w 0x1c7411c88230a6e 0x3c00480130e32 0xf5c1a88139026a 0x1de438284b50826) (w 0x1e1c2f6881f0e46 0xa2c0d3423991f2 0xd743f78017009a 0xd8c19a85ad0232)))))) (q (q (q (w 0x129c08482390ebe 0x4cc00780090026 0x3443fb83d7026a 0x1ccc39187570e0a) (w 0x23e43c385ed103e 0xac38c881e834f 0x4e409a800f0a32 0x1dd436f42398826)) (q (w 0x248c25d881f0e92 0x204411c88230a6e 0x16a419783350642 0x69c20d841f07ee) (w 0x266a0d3c351096a 0x5c3f782310516 0xcd40c181190b8e 0x15fc143875f06c6))) (q (q (w 0x4cc00780090026 0x203406887f7026a 0x24cc4474183834e 0x3c00980090306) (w 0x69e28c888e8307 0x69c0c180d30e05 0x60e00780090026 0x3c00980090a2e)) (w 0x25fc07482768473 0x1e4451787930db2 0x2878be6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(12,1040433780048076967),(13,1261025489527685125),(15,99143871148963304418385990),(19,8412530502476195242009),(20,8560118009301034123397),(21,1139536063473451095),(25,1008912431551160473),(27,299613528476544790095561170966),(29,12101501001654058819601),(30,348491185552484634634799332257669102141602),(32,12101519029247312207942),(36,279808000370424893023302664236),(37,9076870068535266394247),(39,10330568516987066195975),(44,1261030437330010129),(46,13577312588992682000429),(48,178283314408939000453610389508),(49,9335092931777203462169),(52,12886237208),(54,29319919473868721810046984),(57,7674768869354546274440),(58,108313439240333),(59,20771398479259925572409339057071931438),(60,1139543212379906212),(61,549492487162134560),(63,1720443784716410974),(64,51177428023221085793878941840464576518),(66,2535563673064448460008579655737361),(68,195720251220004),(69,1116994422614433833),(70,4868332964281059952614886513688712),(71,515045322516465976012119834758),(76,170426852614163),(80,5071211541165059928803139462316212),(81,119859250946199),(82,633901773933556344464017268898),(86,108097937136992260),(87,14021128846212858257453),(88,56631359103001),(92,9445746397716005126289),(99,1540278906014343187),(104,734148868178518081),(107,77380587606845630430347412),(109,87),(110,188022595969046),(112,1657456611449118793),(114,12101424440460393652249),(125,66498963705999736433688716),(130,423374102456385561),(131,62129319952422),(137,66527634972710),(139,10330505479785952739345),(145,74357830281905344760897734),(149,12101555048698482335814),(150,139104395829441),(151,1026930679424852100),(152,9076883578782177681577),(159,10920927390935567114248),(160,125908712800453),(162,13134536697924534214661),(165,10773132750418941878276),(166,10773348923201055662084),(167,732948758531360015135107252228),(169,9335097462319832473769),(175,810742502202318980),(176,1026915284316102788),(177,1026919682631049348),(183,2535563670948496279326200072478766),(187,10847144907794660253702),(192,1121523314164293729),(193,6014147528119829585993),(197,1589788262325731336),(201,89464237222577361268318233),(202,9335174030110903541857),(204,1711436585126035516),(205,209465354625127),(206,17181941941),(207,262463237744544753136515039236),(208,900803498021822473),(209,544988885588344857),(210,207264854761513),(211,1116972980930379863),(217,262470492332655769768214151186),(218,1333122117302255624),(219,9335151503314123161762),(220,1806001728584532012),(222,1139548161188749475),(223,73752887558569537844977832),(224,117660630065216),(227,197370726719591),(228,9445872508950931792053),(229,68725785681945),(230,102266259734690),(238,19949194669694073784385540),(239,76473745681695617137934504),(242,1135039063399170237),(243,131957302001805),(247,170427658133519),(249,15680227885003563122702),(250,9445818463007429484711),(251,9445746396615621009568),(260,65804249997893968256935446047940362281),(261,68009752068149049088393352),(264,18777495598732707710884516554229530665),(266,1441214007528095785),(271,1333088032240345093),(278,134152768102563),(279,1085473625552068770),(284,6014327680901218811977),(285,563012082741321798),(286,106397573627091220791820296),(287,9076843046386605293731),(291,17614238560735380151456110419145769004),(297,102266662445202),(304,152458630924802334858062705820768063848457),(305,1540278906014556182),(306,633901773859782885566607753384),(307,846777897163456660),(308,1112492474403037348),(312,68725986828341),(318,1031430430090764457),(323,299615645240463290258975629337),(327,1477231810236194886),(330,62644859323837023775022166175402631176),(332,4949492320208892379590602559733924),(334,210014908588079),(335,15385134029617613914138),(338,9076897086833086128283),(349,210013029539887),(350,37480611406061045989883948),(351,4990064567963310287404148496597126),(353,106115557081250),(356,4612194981814559318069),(357,1139528366153908310),(358,869298644079460514),(361,60479649742880),(362,9445872508950931841197),(364,103915996954786),(365,77380587593326032837787810),(367,13134545706772720951337),(368,1573055),(369,563012082741321776),(370,15238055566999353483289),(375,8276094665860639745236720700375072),(379,34156249905595844747378692),(380,12618969110132251762695),(381,262474118076930293647676858374),(384,10330505466592283009046),(385,1139547059999326328),(386,633898145016045481903791554720),(389,80273342496835),(390,4464603011528778162208),(391,1373656164356964396),(393,216060880781411),(394,887298196832829572),(395,896305396087570564),(396,950348591616016516),(397,124804368744580),(401,11363649242107861958661),(402,1459221259950268420),(403,1387177408666705956),(405,262470492037476332790977060868),(406,1026932878649892996),(413,32947139726638968994381890),(414,2150148367250544283765036835766278),(415,98530332314965985013850118),(416,12027736550504854511622),(417,108099036849946628),(423,963883583378350214),(426,10920936384940078211079),(432,170427859460137),(433,1335320),(435,16980050101),(436,1139536611148849264),(437,6287824307739713380336006716506128),(438,9335137996365948010692),(440,15053020595190753755202),(442,923326993851793540),(443,14362632313),(444,932334193106534532),(446,1711436585125765173),(447,986377388634980484),(448,279807395833728110513388732462),(449,119860593524899),(451,881519697170000552079844253728),(454,1139547610426015831),(456,945893788581417829769985671204),(458,277332120402588641210264829996),(459,9003056068993060839629),(460,139104396083393),(461,1153060606586691772),(464,1720442134777831503),(471,238071984275478),(473,9335178524913699397813),(474,1441214007528095789),(481,1387164214594281513),(483,544991083806138388),(484,544997684231348246),(485,2398346963153747869704),(488,121510397182038),(489,12987070831176427241489),(490,13577312605488510771217),(492,1657386792661942317),(493,1067478469435760787),(494,12987016787981905371153),(495,10773132750418941878293),(496,2271892347914856037619194541916176),(497,8892407130296810021038),(501,1612356293946564646),(502,2251609936497483573855380341899308),(504,19931766822),(505,210015110160455),(509,1000289707808124493122297569312),(510,1801489334743490578),(514,74357940935341591244529842),(517,12986944721041146568736),(518,9003056068993060470933),(519,1098981675319574692),(522,945862663575195233759448121438),(523,210014305001551),(524,423374100778622995),(528,9335174032860353331369),(546,10367556613713418330132),(547,10920981434130827100168),(548,1071983719337238691),(549,129757943210147),(550,140754468946113),(552,3300679087050094179836149075525741054991155206),(559,68727597793340),(563,11363649242107862130708),(566,9335065917328211648672),(567,9445872508951536099516),(571,11363649248705133256724),(579,1585320400517718048),(581,76473745654669071571763384),(582,188022595969049),(585,2535563672459985595237813312790574),(589,108210667235642776568061984),(590,108312969494662),(593,20871880801),(599,224307217989731),(601,15436906723),(604,13134644785966536564809),(607,123624508162546323916242950),(608,633901773675301922483341738146),(610,77380587593330983257620649),(614,1062977070777794724),(617,10330613552982870097937),(622,15238055566997742870553),(623,1612349146650976263),(624,10330415389651463372805),(625,10920927384338228887560),(626,154484739457046),(629,1071984270166769830),(631,76473745654667421699965096),(635,4237626170582651432904893260144566382616428548),(640,108210962383546307593183300),(646,114859316620739711664037924),(651,689131016330182742),(652,991319),(653,1657386792460492841),(655,277331515939669825596911108140),(657,1333091880732368901),(660,11363757328498919055401),(662,8560320675683117465733),(663,1157564208629153856),(664,1139543212245614785),(665,1441187618443624493),(671,14020088513050473668653),(672,463918595274252313),(675,13429734148748914294828),(676,13429788193594314162220),(679,73753367372096930460377261),(681,544971292194111510),(684,1139547611097522360),(685,1135039063399170220),(686,1135037413527748780),(689,118210654806109),(690,1612350795918622767),(696,13503521126143398363182),(701,131957436039342),(702,131407076245678),(707,75264635322576059558822052),(712,3579060203602160328724),(713,2662693),(714,73751596254952032952402068),(717,5111763979158803083382923770331308),(722,68916667739741308687400985),(727,544992185599729689),(730,1153060608063275196),(731,9003096605238333579460),(734,1139516821281816738),(738,10330568534579856220180),(762,8120967193),(763,828761849185288354),(764,869296994543542434),(772,633898146602645627224366383278),(775,40047699464041621140919992578110488745),(779,1035947774888738918),(782,1040457421158785193),(785,435612606965043340591837423420335877931014),(786,68916889231292180689494176),(791,1153060608667254972),(793,1153060607860932660),(798,68725986607129),(805,1108013067185733795),(809,14094924823110485860390),(813,1751936540138848260),(815,14905446628856040955950),(816,1067478469435760772),(817,1261061223655587848),(818,1751958533056086060),(819,1823994134176776196),(820,1842008532686258180),(821,7674638256168252850309),(822,15385147558008749203476),(823,1139543212245418147),(824,1769972931565568044),(825,9002839869819178000532),(826,1044962120633180246),(827,3547445),(828,762644816792303997827634602034),(829,1603338098971279396),(830,1441220604597854240),(831,633901773564567400001813487778),(832,563016478237351968),(833,1441187618040913952),(834,6653437517734143567478510691319833),(837,3449113),(839,3514649),(840,3547417),(841,108211847827261846859669536),(842,132506520723619),(843,8389599319),(845,3252517),(846,1085469776657326242),(847,3350821),(848,77380587552798587014054061),(850,3350823),(852,117659824758836),(853,3449129),(854,1603411766384828452),(856,3547433),(857,1697924137312157775),(858,14499618272979467206722),(859,1783483730447679532),(860,307041169708493862060008505410),(861,1819512527466643500),(862,1842030525603495980),(863,14942340130748496445506),(864,1121476580557750358),(866,12027664488512367419431),(867,9445854497302611009720),(868,89464237222577360865640473),(869,210014909112367),(870,170431214927919),(871,8892375584756775329955),(873,1153060603028733976),(876,3547447),(877,120960709066933),(878,7748786737422262079492633850814524),(880,76473450434700800018735264),(882,563012080325107765),(884,1153060605713186868),(886,3547457),(887,1026940575633997924),(889,3252549),(890,14094753691269427855407),(892,3252551),(893,3318087),(894,10920801280799883427865),(895,569496548808012809452363898953),(896,1693489809132142724),(898,3481929),(899,83572883357720),(900,1396172512689307655),(901,9187550532977523703905),(902,1878068121400131634),(903,14610298737421724516418),(904,981902380337037398),(905,3285359),(906,3318109),(907,80273342496875),(908,616563963369094323334083297414),(909,16711442528),(910,756685010740740136),(912,91817610321970),(914,10330415394599735599109),(915,1657456611448856617),(917,6510092348),(918,1026900988382969956),(920,900800198816596040),(925,3514721),(926,864771401797632064),(928,1134987379439861884),(929,1080944183911415920),(930,963850593599782998),(931,8449491580903452549181),(932,3416421),(933,549490835948273696),(934,544994935318528068),(936,75264524430412744175698053),(938,3449191),(939,3481959),(940,4706048928651060985213798170566822),(943,1035908187637710950),(944,2271899778577775274351287710793772),(946,684627416702812184),(948,9335174031760170688681),(949,1008886589873487968),(950,810728206269186100),(951,74357830281905344559308966),(956,3481969),(957,122113314174702018944679968),(959,1860053722890649650),(960,1032519373351505834276999733268),(961,544971293066657824),(962,107605761594952351419375657),(965,1657386790648406055),(966,77380587606848379209236642),(970,15385039458423552778281),(971,1117012568181407864),(973,292760366608547862),(974,20871856222),(975,1139511872942538905),(976,27716730902),(977,25300811814),(979,27716730918),(980,20804460594),(987,11843201526082977316871),(989,9334863232799689334808),(990,8389320757),(991,210027525554198),(993,1400679964164792358),(996,4464598510126361813012),(997,8855446018328407760969),(1002,131957436039345),(1003,544968543817842708),(1014,12618577305764924899401),(1016,9224493560170953719986),(1018,1130537661654139028),(1020,140754468831293),(1022,66524480446484),(1027,29058572326),(1029,8120606758),(1031,77380144848956866029813934),(1035,1603336999258267693),(1036,8892371076208741654664),(1038,15053034108739421585474),(1040,72241877799447149084442760),(1044,60479649620016),(1045,9002839869818506739859),(1052,41377211416042006888446679762555158665),(1056,1157564208629350464),(1058,66524816048160),(1059,508963389251969097),(1065,210014908571687),(1069,61146779970955291758093282631647019012),(1076,4990069519723467428909853051265186),(1079,10330568534578782437383),(1080,828761849185247365),(1082,140754468479085),(1084,20804157465),(1085,76473561187226685007274180),(1087,589329584920792348176835461254),(1088,106389641527147772022104089),(1089,1112516666678870180),(1090,1603372184301789285),(1092,14021128846212858519629),(1093,66524815949849),(1095,1116972980930379896),(1096,887308094182588581),(1097,229256563884124),(1103,911199133069738041490151178309),(1125,29319144643049885891084313),(1126,6247705145133200958469876819853316),(1133,37480611406061045989883941),(1134,208924121587772),(1137,73753035317191154129739940),(1140,139105000063164),(1141,2892057),(1142,3579082721600297181204),(1144,25636610142),(1146,34156213174253781957345348),(1147,1540282755446259737),(1148,3383639),(1149,3383607),(1150,139100570427539),(1151,238708374114582548),(1152,25636610145),(1153,3416445),(1154,37783433305411993916112928),(1155,37783433354953239219109968),(1156,15089914069593136472110),(1157,207263780880409),(1158,210014909112423),(1159,210027525423126),(1161,111225344855139287015333921),(1162,20804182038),(1163,20804460597),(1164,3383679),(1165,3137917),(1167,4612194984565821636688),(1173,1044961022799282309),(1175,1801492083522560018),(1176,8053653528),(1178,9335137996365948010660),(1179,74357793388417197140197542),(1180,13577312605487772540976),(1181,13540387581146570522690),(1182,20804460563),(1183,563003286044246048),(1184,1724931989905735712),(1186,981897982156275784),(1190,436893148682518560),(1191,1612459097813557295),(1192,210015110414430),(1194,9445872510600198709309),(1195,549492487162036256),(1196,66524010545172),(1197,25636610158),(1199,66524815949856),(1200,495447640419729440),(1202,1477290092405530632),(1203,1139543212715376833),(1204,66524010323973),(1205,12684369985),(1207,169328347742228),(1208,1724940787072729168),(1209,810742502202318983),(1210,9445872508951536042172),(1211,1153060608666992819),(1212,4464621025928227135520),(1213,262470492037476332793191841836),(1214,1098981675520925843),(1215,12101573072442572177416),(1216,140754468831425),(1217,238048294379556),(1218,107605761594955099728412677),(1219,4464440851152645595156),(1220,2150190453584585897409895756611588),(1221,122113314206249757130006560),(1222,23690453086),(1223,210014305050718),(1224,463924093772177449),(1225,3416373),(1226,238051180060713),(1227,9445854497302006636713),(1231,3383655),(1234,14020088513050138124341),(1235,1044962122512277637),(1237,1153045214564843680),(1238,1139548159779283125),(1240,8560158544446727987336),(1242,9445872482560236716185),(1245,563017031751532604),(1246,169878909059104),(1247,208915598639164),(1248,208915598770236),(1249,2398346974700297814048),(1250,10920801280799883444249),(1251,27716984929),(1252,1026935627428962436),(1253,226503757889568),(1255,77380144655277889709932689),(1256,20805115929),(1261,2271904730338006202848682145497134),(1264,3449161),(1265,292766963275603976),(1268,136904230830152),(1269,170428396429350),(1270,1612459098283761702),(1271,292766964483620886),(1272,1787965337627713540),(1274,10920783262552881692677),(1275,207264854622249),(1276,1098993770953867357),(1277,169328817643556),(1281,20804182054),(1282,1711436585461653596),(1283,95668787273862),(1284,869295895300309140),(1286,193520556802073),(1289,25637412989),(1290,208915598770268),(1291,68725986705446),(1292,25636380731),(1294,12987016787982039982112),(1295,194068164870176),(1297,12987016787981905764384),(1298,25636380763),(1299,4612235516959917572128),(1303,3514697),(1306,945901049773373143999855468604),(1307,1121523316177813670),(1309,1441205211434975257),(1310,1787965337157812228),(1311,9187541525778134745284),(1313,9445602263833211363488),(1316,14020088513049064480837),(1318,7647072601812231753838886241509446),(1322,12101573072442572193860),(1323,1540284404713799702),(1328,2531609),(1331,13134568224772871299149),(1332,33551491928950896100589612),(1333,193520556703769),(1334,9335097462319832473764),(1335,20804059161),(1336,171154379704025096),(1337,3481897),(1339,1261030437799796743),(1344,24093081710),(1347,140754468831420),(1352,8892344071105932869648),(1355,107598382897330015296585737),(1357,68727597662268),(1358,1022420481855627428),(1361,8389599326),(1362,9445872513900143747260),(1364,9076843046387410083975),(1365,1477288985042165768),(1366,1022418282630906004),(1368,8892371100950437871782),(1371,8117414159882596286597),(1374,63478101351935289216685842487411720272),(1375,8389599329),(1377,9076838540037124833391),(1380,123314603042287727034376258),(1381,13134644792563942072388),(1382,1612349146651205673),(1383,981897982155882520),(1384,544988885588246553),(1387,170430141087763),(1388,544961945942654984),(1390,20803952659),(1391,12986944728737324933137),(1394,14942340134597927993410),(1395,66526963793945),(1396,2435204416456364179460),(1397,544953148775776276),(1398,74357498236005667501834374),(1399,981897982156210240),(1400,20804755494),(1402,1098993770953416725),(1403,37480611536681379444654146),(1404,37480611545690227966836802),(1407,25636487265),(1408,3088713),(1410,14020088513049064284205),(1412,1261043631469543432),(1415,1724930336477102102),(1416,14610298741271156064322),(1417,23690199062),(1418,1711436585461653564),(1419,307042983687519092713074475052),(1420,25636356155),(1421,3800322039550977507336),(1422,25636487227),(1423,210027525054511),(1424,9445872513900143747292),(1425,2302073),(1426,277330607695589446404865884176),(1429,20804231206),(1430,29058449430),(1434,14905446628855839596585),(1438,1585320401457225760),(1439,1612345298024325127),(1440,465523892125557326400555437718122614956036),(1441,544994935452770340),(1444,8053768216),(1445,544953148775759880),(1446,544953148775776264),(1448,1098999269787467924),(1449,4464440855001540362257),(1451,1603340847884836932),(1452,1603336998922854436),(1453,1585320401457192977),(1455,16710811672),(1456,1603411766250586180),(1457,13208377720165357969481),(1458,1098999270055903380),(1460,9445854496203099398328),(1464,1121526065091354820),(1466,1121527164602982497),(1467,9445854496202428293304),(1468,8412679160296561352741),(1469,596758434119235748101247860910),(1470,1153060608667295932),(1471,1603340847884836900),(1472,8389599342),(1477,66527366127657),(1479,8120606742),(1480,75566940623003906559590578),(1481,1008926177124515936),(1483,169328817643540),(1486,563003281882955798),(1495,544975691784421384),(1497,617059671550926868),(1501,8120606745),(1502,1261055726097432584),(1505,436900847075991577),(1506,9187347846801680384148),(1507,20804182041),(1511,175926222913561),(1512,29058572313),(1513,72846340682231216505757705),(1515,10330505461644010897425),(1517,68727597703255),(1518,9076870068535266394151),(1519,7121298999747529801873),(1520,68727597834343),(1521,175926223011865),(1525,13577312605486631624745),(1526,495449291633590304),(1527,9002898418264071094436),(1529,9445854497302006735029),(1531,9445818463007429746864),(1533,963883583378350217),(1534,10920927384338698674184),(1542,170431214854169),(1543,210015110439015),(1545,1008926177124515935),(1548,1333122117772058632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2689477 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7c4f581870299 0x1bc437b81ed0cca 0x1d1c192858b0b0a 0xa1c18e838f004a) (w 0x20545cb896f03aa 0x19dc36c84b507ae 0x17cc3c787790f26 0x2aac5a841878486)) (q (w 0x103a075c0a701d6 0x3ac0c387f3059e 0x28bc39d84a108b2 0x1d942f989790f22) (w 0x4cc09b85dd0472 0x1d1406887f707ae 0x3c00980090306 0x20c0c2821a830f))) (q (q (w 0x1b0c43f835d0a42 0x19c440883a3075a 0x157c1be804912f6 0x162c2c280af03da) (w 0x1db422e845b0a6e 0x15fc2ec85e11046 0x20543fd8139026a 0x1cb406883d706a2)) (q (w 0x12600780090026 0x7b4041c30f0435 0x14dc158858b0b0a 0x2af42b482bc815f) (w 0x51c05788231632 0xf1c5cb896f0556 0xb3c31240af902a 0x46407580af0fe6)))) (q (q (q (w 0xffc02482390eca 0x1cec3bc84a108b2 0x1d244818919145e 0x1e443c781090cee) (w 0x25e43c987890f0e 0x17a40c3872d0bda 0x3443fb83d706a2 0x4c00481830e8a)) (q (w 0xb5c1cd4049801e 0x346214881e815f 0x4c0c187450092 0x126244800f0012) (w 0x2bfa075c40f0fe5 0x4e62f587871232 0x1b1426c41838ac2 0x157c09c418789b6))) (q (q (w 0x1d140c188110892 0x223c02488010a32 0x4e600780130012 0x60e2f988930f11) (w 0x4e4024843f1001 0x4e6058875e8093 0x1c6a11cc605144d 0xad407542878092)) (q (w 0x3ae09981370556 0xddc02484251011 0x240098287111e 0x181451a4049801e) (w 0x7de0fb834e850f 0x1d7a187c05f0e61 0x1d92190c16509e2 0x2e4a19ac431021a))))) (q (q (q (q (w 0xde41bf8335022a 0x1cc219ac04906ea 0x157c190437d92f2 0xc6c4b087a7131e) (w 0x1b8c48c8049062e 0xc3c078432185e2 0x11e421180c10866 0xbc4373868b0642)) (q (w 0x12418c8317042e 0x108a187c5e5066a 0xe6e23c832181be 0x38c0248319062e) (w 0x140c27343bf8bca 0x18ec4c7855f0ebe 0xf1e02483170636 0xfde2178a1d1725))) (q (q (w 0x1cec1fb84331289 0x1c741df83c70f62 0xde41bf85e5061e 0xc3e19a804906ea) (w 0x32c01b43bf8e02 0x1e4c37682f10426 0xcd41858717077e 0x223a187c30f111e)) (q (w 0x10dc21a8b9306fa 0xc3c56783350862 0x1241bf837906ea 0xdfc2188c12866b) (w 0xcd41bec37506f2 0xde41ba830f159e 0x2072187c04906fe 0xcd656f83dd090a)))) (q (q (q (w 0x17c07289f513e1 0xcd410d83c902da 0x1adc33886bd0d86 0xf5c49c858503a6) (w 0x1cec51787930d62 0x17ac3c787790f22 0x7f42bd421b8ac2 0x61a19ac4ed09ce)) (q (w 0x10bc24b41878df2 0xefe024837f06f2 0xefc211843701bd 0x1242f28319062e) (w 0x179c1be832081bf 0x1e1c48c8c0f0ebe 0x1d0455185eb08f2 0x223c0248319062e))) (q (q (w 0xe6c31c432181be 0xc6418b85b90c06 0x1e1c48c89ad0092 0xc3c57784310be2) (w 0x1241ba837f06f2 0x304c19080df111e 0x1241bf837906ea 0x13c40b287a28643)) (q (w 0x18ec3af855f0bce 0xc6c2f78321131e 0x12406f888f062e 0x1d9410d87308643) (w 0x109421584271726 0x2c74187830b0e2e 0x18dc4cf85a30aca 0x15842f987871232)))))) (q (q (q (q (q (w 0x1241bf837906ea 0x37c44785e70ebe 0x18ec561875e8437 0x3042118479131e) (w 0x90c501827702ca 0x1b6448c83210eda 0xc6c2f687930f0e 0x223c0248319062e)) (q (w 0x1c42060c21b01be 0xdd41bc80c10a32 0x37e447804906fe 0x304388843f034d) (w 0xdd41bc837f128a 0x140c19a421b8092 0xc5c18d857f0bc6 0x86c37f804906f2))) (q (q (w 0xdd41bc80c10e22 0x1bba187c04906fe 0xc8629a853716e2 0xdfc187843b1725) (w 0xc3e024837506f2 0x110c05385910ec9 0xc8448384590822 0x13d401587410c0a)) (q (w 0x12043af85e3066a 0xc5418d857f108e 0x174c1a88319062e 0x304388830f0e3a) (w 0xde421d8b9307ae 0x86c024837f06ea 0x169c4dd40c181be 0x17845b240df8fae)))) (q (q (q (w 0x12c444184ec8437 0x240c286430f89e6 0x117425443219326 0x48a1cdc3cd06fb) (w 0x78c40743bf8692 0x1b1a0edc1bb03b6 0x153426443c78c9a 0x139407843c98a0e)) (q (w 0x6d21eec05102ea 0x74c3c141b580be 0x12c42c343f783b2 0x8cc0d4440f8ba2) (w 0x23ac180441f84fe 0x66c30f4423894e 0xb8c10283090556 0x1f20cdc6050a6e))) (q (q (w 0x2a04566407d8406 0x66e327819a8407 0x80a0c3c1870d6d 0x1d6c36c816d15e2) (w 0x2c43e84203959a 0x21641c6884f0886 0xf5c08d82d2871b 0xe34214884885a7)) (q (w 0x1b643aa89ec871b 0x10de09089ce886b 0xe34224c43b1095 0x125e19c835a871b) (w 0x40e07781031545 0x1eb20cfc249033d 0x10d631b87b3086a 0x12040e544d98c0a))))) (q (q (q (q (w 0x110c42487d10397 0xe3642b838d0852 0x1122240c5d116ed 0x19fa1c6c857071a) (w 0xefa224c2270b7a 0x15342db43bf8bce 0xf0403e44e58282 0x1540288a3c80fb)) (q (w 0x21214ac29509cf 0x1bcc00f40858236 0x143659f8708803f 0x1f42224c6470891) (w 0x13cc1df45218bea 0x18d41d68358877f 0xd021d6c485078a 0xd061ac835f0072))) (q (q (w 0xd6624283c50941 0x26e22a809b0365 0x14820d9c1d50985 0xa5458844558856) (w 0x68c0e882f0852b 0x1e4c376811b006e 0x4645eb44a18be6 0x109422a884a8a43)) (q (w 0x121a22ac42910ae 0x13e40a94487878a 0xedc2cd41538962 0x88c098860f06e6) (w 0x10a438585c90bee 0x178c142843f0a26 0x15362ef854e876f 0x2eba2a7c0c10e85)))) (q (q (q (w 0x12440d458780be 0x20bc22388b08b23 0x166e0e2857a888f 0x16b62ee81410991) (w 0x16041d8844f13b5 0xbac31c863703da 0x1e1c48c87930dda 0x26941c9861911ba)) (q (w 0x240c15a89bf0c0a 0xe4c49d45818f12 0x181454d861f0dba 0x1bb43028621089e) (w 0x24643c489030f26 0x2a8c1d885ed0f0e 0x17843f943b19702 0x2e2075c0eb056a))) (q (q (w 0x17745c840b987de 0x129c22d82468b7b 0x25ea123cb3d094a 0x85c44545c78736) (w 0xbac0e9861e8bef 0xe2c095460f856e 0x1e24481828f142a 0x4ae2f58791145e)) (q (w 0x1642024c04906d1 0x1a542c8428f8cde 0x193e2e7876886d3 0x164232ec4f9134d) (w 0x1784116466f8d9e 0x19c62f0897c845b 0x48a296c0bf0a59 0x17441e4412389e6))))))) (q (q (q (q (q (q (w 0xb2637282c88793 0x1302024c0490149 0x174413240a58c8e 0xe56293839484cb) (w 0x1ae214cc5df0531 0x192c01e43898712 0xf7606783dc807b 0xda044c0890721)) (q (w 0x2c142a34391856e 0x75c4fd44c1942a 0x1e4c33b82b91382 0x2fca2a3c7891206) (w 0x113c310464b8c9a 0x84c01b467f8c0e 0xa6c13b468b85e2 0x441a581228537))) (q (q (w 0x48e2f184b10792 0x2d321a5c56109b1 0xf2602d810b0196 0xe9e1d483a712a1) (w 0x1efa1d4c5470bdd 0x1d6c3ab86d90f5e 0x80e2b0820289b3 0x1a560b685610869)) (q (w 0x55c13e85f90351 0x26c400c427d84fe 0x9f22fcc27f035e 0xd3c576427d8a16) (w 0x1a7e06d88b4869f 0x32c25046b98856 0x11d436d44a18002 0x1b3e256874c8d8b)))) (q (q (q (w 0x11ec1b88ac906f9 0x2702177c2ef08fe 0x240c3a48545102e 0x215c22a86a886fb) (w 0xabc12489ee88ab 0x1cec25f82ee88f7 0x1e6c375817108ff 0x46c069820d1476)) (q (w 0x34c23f86ea82e3 0x11fe06987b6841b 0x23ec47c826304ed 0x28dc4b2840e84c7) (w 0x64437e81650276 0x12fe02f89e10d56 0x1ea2a2c7ed0955 0x1ee30281150912))) (q (q (w 0x1dda1c6c5e90719 0x2dd42af8beb097e 0x2a5a25fc21707ae 0x14ec179858b03aa) (w 0x191c18241d58426 0xc161c6845485e7 0xe421c6c93d0cd1 0xe465f180cb021a)) (q (w 0x115602d810b1699 0xf3c29e89130c3d 0x16240e980828a77 0x43434540838b0a) (w 0x34c596879283a7 0x39c14d86b68b13 0x74a345cadd09ce 0x185415441d38196))))) (q (q (q (q (w 0x11240df822e8553 0x26d411982d10bb6 0x6fe14088050c8e 0x2cf425381d107d9) (w 0x2bfc15d8a251632 0x1bb448c873b05da 0x257c3c987870f22 0xb34182422f822a)) (q (w 0x17643fa844c8577 0xeec278851c87db 0x8041f286e10b3e 0x89c52182f30e22) (w 0x7242a885b90c22 0xecc4ba85b505b6 0x20142348b7d0872 0x2922100c46d05a2))) (q (q (w 0x1bb41c84227871e 0xb0a168c5ef0f26 0x16242f842c3900a 0xe4651e820885e7) (w 0x15321d9cb2300b1 0x1faa1ddc4b109e6 0xf9646186b90bea 0xf961f284250d3d)) (q (w 0xa7e3068249053d 0x108e08784830845 0x239406d84291169 0x1034133444987ca) (w 0x2202206c5e1153a 0x67a236c11b143e 0xb3c182419f8496 0x13c605489888907)))) (q (q (q (w 0x20ba28ec4291129 0x17a4498454d8852 0x128e2518bc68aa3 0xf8e2d083e30b31) (w 0x36c28ec43f0a39 0x7ce58f81f28b13 0x176e0f7856d02e6 0x82a30ac4fd0ce9)) (q (w 0xf6c07d420b846e 0x170c22b82a70822 0x2d4207dc0ff0b66 0x75c12f42a78bba) (w 0x1faa1edc2b91382 0x14d40c144578d72 0x19d628c88a68b87 0x157c1eb889f12fd))) (q (q (w 0x1a7e27a84b10e16 0x1a7a354c6830ef5 0x1eb43d789e10ef2 0x1aae2d389a48d3f) (w 0x262a35cc43b1185 0x21bc04046dd95ca 0x1b7e18e89f88103 0x96a370c2b70d79)) (q (w 0x4544a646ab8d56 0x1b960138304822b 0x108e1eb80cd0845 0x11344c081e701f5) (w 0x22d432182d708ea 0xeda0f3c0a710c2 0x25ac31643b78aea 0x15cc1a484ea8dcf)))))) (q (q (q (q (q (w 0x1bbe15a87848693 0x1bc62f184fb0c95 0x16d4379c17b0edd 0x93c059826e8def) (w 0x1c061418a088dff 0x1c0e0bd82210351 0x1c0618280bd0e01 0x417781710d79)) (q (w 0x11fc10647098236 0x182106c11b0002 0x214176893d0d16 0x6c106800102e2) (w 0x1b6434880f105f2 0x1c2439988f90e7e 0x186069811b08f6 0x1fc2042c1570819))) (q (q (w 0x13a20b8c61304a2 0x83600c81cd1042 0x413b819f04f5 0x9462158860833f) (w 0x1dba17cc0db16bd 0xf43c685b50302 0x13ec2f185cf05ae 0x238c207403d8c9a)) (q (w 0x2d605a83048303 0x11fe10b83d70229 0x13a62548af9094d 0x20fa2dac0db114d) (w 0x50409146138396 0x169445341238ae6 0x22c425f88608c9b 0x2c22345c2f90c9a)))) (q (q (q (w 0x12c40c0471b8196 0x16ac0a2418189ea 0x16d20cfc277033e 0x2fba38ec43b0852) (w 0x18740ab88690542 0x21625883bb010a 0x153a150c5fd0339 0x24dc05f80b302fa)) (q (w 0xb3454e85910b2a 0x229a05fc5910e06 0x1a7c48042cd8852 0x190c21484491162) (w 0xbe4013805f0902 0xc1437882830e3a 0x2aa42fc40278a9a 0x153c0e282210b92))) (q (q (w 0x2f44be8595178a 0x2fc0aa8591059e 0x175414186f10a06 0x36c18280270bc6) (w 0x1c741fa8a56804f 0x67a05fc2f901a6 0x21ac41d88c7027e 0x288c36f897e827f)) (q (w 0x1cfc07080bf027e 0x23e453987050ef2 0x1a34348874911f6 0x34c07886890d0e) (w 0xc142ea8b690902 0x2fe17c871d004e 0x23ec000838d05dd 0x3b40ea806081c3))))) (q (q (q (q (w 0x1bb434887490ef2 0x34c39f87350e72 0xadc4e5406180be 0x11ec030870901c2) (w 0x20dc41d883f1066 0x17c02a8051104e 0x17545b48481017e 0x34c013871d060a)) (q (w 0xc04309406185f2 0x34c38e80bf8d0e 0x1842ff84dd05f2 0x1c7417c80bd033a) (w 0x17ec26e4061860a 0x2fc38e82f900c2 0xc1403085fd06ce 0x18638e82f901a6))) (q (q (w 0x18205fc2a106cd 0x18617c871d021e 0x6ec32b8085076d 0xa144cb8673047e) (w 0x9c2ea85e30a06 0x126420980bf017a 0x18418283510e3a 0x93415282a880c3)) (q (w 0x48c16c81cd0802 0xeec5ba82bf0aea 0x10a440285a50962 0xc142ea82f90bc6) (w 0xbc2042c4fb0e3a 0xd4404240bf853a 0x10a4430408580c2 0x10a434540e1804e)))) (q (q (q (w 0x1c740138499060a 0x21603080850a9a 0x382091c4bf05f1 0xaac4f1406180c2) (w 0x134023831b12fa 0x4c437988190ea2 0xa142f185d502f6 0x18417c811b060a)) (q (w 0x11e38e80850a06 0x19ca030c4e71621 0xa142ea8047017a 0x195a023c085060a) (w 0x23f42a740e185ba 0x6bc5fd8657069a 0x7e42bc802909da 0xa605e867302f6))) (q (q (w 0x2f4070c0e104d5 0x12642ea80290b92 0x265c142802706a2 0x21428185e3060a) (w 0xc12014c71d008e 0x172407080bd817a 0x12642ea80290e16 0x265c14280270e3a)) (q (w 0x21428185e3060a 0x162401382e1008e 0x2c7c0c482fa804f 0xab417880f30566) (w 0x90c08d827505da 0x954031851c8053 0x11e17c80e3004e 0x2160138bc705f1)))))))) (q (q (q (q (q (q (q (w 0x18c070c43b114d 0xbe4071802704aa 0x1e3437b82908263 0x178c27d85590c7e) (w 0x9c12a82f901c6 0xe3c342413f8b9e 0x220420b86fb15ee 0x4fc45883d71316)) (q (w 0xbb451282ab08ea 0x426a88610236 0x18c45688050c32 0xbe4071802704aa) (w 0x11d401e413f808e 0x193c417846703ce 0x1ecc098813f05ce 0x264c382873b0dc6))) (q (q (w 0x1b5436b88fb0db2 0x186412180850da2 0x22a4402804706a2 0x38c013825500c6) (w 0x25cc503403d85f2 0x1204042ca37032e 0x155c31383bd0af2 0x11c45b8840f0e22)) (q (w 0x229c5ba840908c6 0x9c12a80630876 0x4c601e82f901c6 0x9541de85790109) (w 0x19741a74085804e 0x16f2002c4b1000a 0x1c4209fc4010c22 0x94c09f85ad0aaa)))) (q (q (q (w 0x1c64006857b038a 0x214002815f032e 0x18c2f184810d42 0xbe4071802704aa) (w 0x1d62002c4f50962 0x15ec3ea833503fa 0xde42018170810b 0x15e451b81cd02fa)) (q (w 0x54c0ac8085077a 0x190c43084bf105e 0xd442f180050bfa 0x13d42588805008e) (w 0x229c0ca88b116ea 0x954031803d0876 0x4c417c80e3004e 0x1c14072882e800b))) (q (q (w 0x2f1c18a86d502fa 0x15e451b81cd02e2 0xf5c5ba8805077a 0x229c02381951162) (w 0x9c12a80630876 0x29b449582f901c6 0x101c18e84b109ea 0x21601e8005081e)) (q (w 0x94c32182c50c59 0xd3c091800d10c2 0x18c2e785e3105e 0xbe4071802704aa) (w 0x3627a84b106a2 0x166c00c88390419 0x1c44308813f001a 0x140c08a6d010a))))) (q (q (q (q (w 0x2dd40ca88b10262 0x12c427a843b114e 0x173c2f18805007a 0x38c013825500c6) (w 0x10a4023835105f2 0x13845308322800b 0x29aa006c0ab00aa 0xf5c06584891626)) (q (w 0xf65e887b28033 0x1445a84a3004d 0x10a417c843b114e 0xa14182400581b6) (w 0x11e48d8b14804f 0x174c14280b31055 0x18e3e18a0280ab 0xc12042c60d0d6d))) (q (q (w 0x36c2a641238506 0xf601e8afe8263 0x1ce090823700e5 0x1f3a09fc5b30fe9) (w 0x146441741538bea 0x244335806a82e3 0x246244822e80d7 0xebc3c341818be6)) (q (w 0x93c18241898f26 0x181c22d8904832b 0x67e2ee84e4832f 0xbca0d7c64705a9) (w 0xa0418241bb82da 0x89c1e7835e83ab 0x5460a8830483cf 0xc120fcc25504a5)))) (q (q (q (w 0x9ac18241fd84da 0x8be1608304841b 0xc1211fc26f0609 0x2ec182424f84ce) (w 0x2ce05983048177 0xc12129c5d50609 0x177c18242678bc2 0x9b613f830484d7)) (q (w 0xc120aac1550609 0xb1c182424d849a 0x55e0ab830484df 0xc120adc15b0609) (w 0x954149415d82ba 0x57e12a815e84ff 0xc120b1c25502c5 0x265c182428185ba))) (q (q (w 0xa1654e83048507 0xc12148caad0609 0x189418242938db6 0xa9643883048543) (w 0xc12154c25509dd 0x67418240338066 0xafe12a8890833b 0xc12134c2690609)) (q (w 0xd9c18242c18f3e 0x77e12a81de858b 0xc12050c2550141 0x9543dd42998532) (w 0x7260e4830484ab 0xc12163c2db0609 0x158c18242cf8a5a 0x8b6116830485ab)))))) (q (q (q (q (q (w 0xc1216cc41f0609 0x86c18242db8ce2 0xb7636283048437 0xc12177c64b0609) (w 0x103418241bf837e 0xbe637f830485e7 0xc12100c2010609 0x9f418243238776)) (q (w 0xcd6326830484fb 0xd7202ac0550609 0x22a2182c3a707e6 0x123c124839300ee) (w 0x21e4310827d092a 0x18145e389c111e2 0x246416181e903f6 0x1e243c386d91206))) (q (q (w 0xb5c45a85ef0f26 0x49418383090556 0x19444398805115a 0x9b203bc8b10466) (w 0x10f43ed80771776 0x284c4d54077905e 0x7ee458865107de 0x22540fd83c90f81)) (q (w 0x17bc3c389190872 0x22c43288201116a 0x28fa0fdc5e91776 0x141c552854b0b82) (w 0x10ec33188a68403 0x9e436b868f00be 0x22ac065816d0486 0x20bc2c48123000a)))) (q (q (q (w 0x5b421a427d8516 0x1434a88aa8587 0x1b543ab84db0b46 0x22ac0b685611406) (w 0x285c0704307800a 0x22c41e381df116a 0x90c13e8b79060e 0x14455816d030a)) (q (w 0x14741f881b483bf 0x77c00288ab02da 0xc1e25188a683bf 0x1df418f86ed0db9) (w 0xc261eb858511ea 0xe0457b82ad08d9 0x121423e83090a72 0x38408d83d717da))) (q (q (w 0x22b4256806302e6 0x18e164856110e6 0x31431b89550c45 0x5d437686771232) (w 0x202c3c987870312 0x10ec45985f11716 0x175c2b0824310e6 0xb2445a84691152)) (q (w 0x32c0c440e190c2 0x158445981738be2 0x218403180e082eb 0x229c0ba8641114e) (w 0x18e43082c9116a 0x386126826f047d 0x1b820bac291099d 0x240c355426f855e))))) (q (q (q (q (w 0x19fc19d42c99326 0x1e244818a9b08be 0x16fc0fe43098bda 0x36413c431f8b62) (w 0x12541ca433b82d6 0x67417a82e0869b 0xf42170c8b5058a 0xa343ed42f5856a)) (q (w 0x10f4019428d84fa 0x89409382fe8067 0x8965a98894824f 0x89217fc0e31691) (w 0x10f445342198432 0x22d45518489044b 0x4ec10c88b1037e 0x21840ea80b5049e))) (q (q (w 0x229c55f82e08433 0x8643e08127087a 0x9340e6844105fe 0x2014127820d02b6) (w 0x20bc0ea80b50bba 0x218424188610066 0x2d612081fc8067 0x22ca023c047181d)) (q (w 0x7c440541278886 0x10f40c088a682b7 0x49c0198873115a 0x8662fa88a68067) (w 0x20bc0ef8bbb1165 0x1b1c21d833483bf 0x22ca170c8b1051a 0xecc3e041fb83f6)))) (q (q (q (w 0x22cc0fd81290196 0x77c17088b30432 0xbd44304129905e 0x10e4213867483bf) (w 0x5fe0bf876e83f7 0x1104170c5f50fb5 0x7ee06d81fb084e 0x22ca17ac8ad0301)) (q (w 0x7ec21382ff81b6 0x10940b841fb887e 0xcd60f8839482e3 0xd3e23e845b0949) (w 0x186c1ac8a250ec1 0x17cc580803a86b3 0x20c4215815286cf 0x54e28c882f02e2))) (q (q (w 0x20f20b8c3d717d9 0x5c2098c1530262 0x18fc13241538236 0x9960e789fa82e3) (w 0xe3614e81eb07d5 0x24521d7c49d0995 0x18c21d9ca03007e 0xede30185a316c2)) (q (w 0xbfa0d9c1d90365 0xeee21d84251776 0x1fa428c84250fb5 0xeee21e83bb0876) (w 0x185a144c2890261 0xbfa1dec797000a 0x19240ce43c78876 0x1dc45943bb8776))))))) (q (q (q (q (q (q (w 0x1bb40e987da80ef 0x22cc45885eb0f26 0xeec00088ad10c2 0x1914320843d01b6) (w 0x10ec45941d3833a 0xf4621e87da879f 0x1ea41e381d31776 0xf1c2f887930db2)) (q (w 0x23fa0e9c1d30486 0x280a1e3c10f0196 0xfc647d891910a6 0x100639286670d51) (w 0x7e38783e1003d 0x194a1f0c6590da5 0x100e2b0899f1232 0x196a203c4250fb9))) (q (q (w 0x18aa067c0c5019e 0x141c31f84cb0b82 0x3a426c440d8a96 0x1a9c1f582f1088e) (w 0x158420182c30dc6 0x1445588b1042e 0x6142f481270fb6 0x74c39588a681d3)) (q (w 0x100e27884e287d7 0x1a4435880f30e4a 0x18bc29a84bd0e9e 0xfac15582ad0566) (w 0x12b45bc805f08ea 0x144445486e5112a 0x22ac43988ad0a0e 0x229c08d863f000a)))) (q (q (q (w 0x49c3ed818503a6 0x100c07943eb8bd2 0x12f43a786910d62 0x22b402f8a870a6a) (w 0x17a409387db10e6 0x1445584ad0c7e 0x229c08d851d0286 0x17a409387db03a6)) (q (w 0x100e15982ad0556 0x103410081db057d 0x80631f85cf000a 0x1c9434481df0f01) (w 0x80445484030156 0x74c453811b0556 0xb9c0c283eb0fb6 0x8062f481270c7e))) (q (q (w 0x1a4435883550801 0x14d406b42bf8dda 0x1d3c16f8b7f063a 0xaa44548b79057e) (w 0x22b405380a908ea 0x46c00288ab10e6 0x6143ed81d3114e 0x173c2f481270c7e)) (q (w 0x46c4de825e81af 0x49c3ed81d3114e 0x35e06b82010bd2 0x152c0b884090999) (w 0x61406b813b16f2 0x11d40b840d787d6 0x1f6c0c280d70dca 0x74c45385e9024e))))) (q (q (q (q (w 0x5c631f819c81af 0x58c0178031027d 0x77c4ba862d03b6 0x18fc2e780050556) (w 0x35c098851305ce 0x46c4e1402f82e2 0x49c3ed81d3114e 0x5c401782430bd2)) (q (w 0x124262402f8276 0x5e43a240319642 0x16fc34e82a50352 0xa0c02a81c9058e) (w 0x144c31f8805004e 0x173c2dc86e68093 0x11d40e988a70c7e 0x51c042877e80ab))) (q (q (w 0xbb44e189f10dc6 0x284042c3f513de 0x21cc45681c503d2 0x1445584ad0966) (w 0x90c44a88a9001a 0x1f6c08d802f0092 0x74c45385e9024e 0x4c402a843f0cc2)) (q (w 0x18fc2e7862901ae 0xb2c31640a188ea 0x4fe23a863f0b9e 0x1c0fc80850b99) (w 0x4fc0e281e90142 0x12b42598873115a 0x22a400680051156 0x173c02a843f112a)))) (q (q (q (w 0xbc23a80490486 0x1f6c08d80d70262 0x74c45385e9024e 0x1dfc51283fc800f) (w 0x31437180031232 0x1c30189ef05da 0x21cc45484ad001a 0x22ac21f889507ba)) (q (w 0x49c3ed811b000a 0x90c0e988a70bd2 0x4c401784750092 0x2a447f400381ae) (w 0x197c35b866713e2 0xab4159878d03d2 0xc44548003001a 0x90c21f889507ba))) (q (q (w 0x22b401784750092 0x18fc2e7880510e6 0x22ac0e988a70236 0x1f6c06b8131000a) (w 0x4a2001c5e9024e 0x18fc31685b90842 0x17a409387db04fa 0xc43085cf0afe)) (q (w 0x11d4001886105ae 0x5b424481068007 0x1445580031162 0x20142e781b7114e) (w 0x3a2003c131051a 0x4c4003886102da 0x1e00180051156 0x1e00380270589)))))) (q (q (q (q (q (w 0x1f6a006c9710c6d 0x15842f48127007a 0x1445580031162 0xeec453802f800e) (w 0x1c01780628063 0xc42f481270fb6 0x22c400288ab0a3a 0x2c3c31c40038006)) (q (w 0x211405f826e800f 0x4741e9834f06e2 0x24643c986ed0c0a 0x17bc3c8873b0f0e) (w 0xc655f8126805f 0x4160813b0111 0x1e1c48c87890e92 0x75401988a90bd6))) (q (q (w 0x22d40df88b1024e 0x10ac11284890062 0x1260d881308063 0x4c202ac483049d) (w 0x36c018406382ae 0x12441d38a4c8063 0x4c2042c7871232 0xd3431b4089835a)) (q (w 0x14f422e891e8143 0x35e0108342817f 0x22aa074c79d1229 0x14643a24107800a) (w 0x44608887b4823b 0x15b42b584930611 0x246430286371546 0x212094c5ef0f0e)))) (q (q (q (w 0x142c1b640858662 0x55e2eb887a827f 0x1dac3c989950dc9 0x223c209842d0bda) (w 0x1d94098875f0866 0x179c1a28aec82c7 0x153c18d816309fa 0x14241d7815682c7)) (q (w 0x153c0b185d70a96 0x120c14b41578636 0x146421d881e82c7 0x6b618a84250e8a) (w 0x1e0a0d8c2df0dc9 0x8cc3fb811b0ff2 0x6b43b5854f040a 0x14541f141b7862a))) (q (q (w 0x27241b98608837f 0x153c0db81bf065a 0x1d7c36785350386 0x6de396831d062a) (w 0x1d7423e8b190cc9 0xc320dfc549162e 0x126c34981bf0716 0x6dc32387f70236)) (q (w 0xc2c38b80c10a9e 0x24644cf87930dda 0x12b43c8873b0f0e 0x1e243a4867b03ae) (w 0xc743af86cf0bde 0x1dac39683151046 0x1d7c0d88131035a 0x17bc3c48749063a))))) (q (q (q (q (w 0x6de0d6876b0e5a 0x276a057c647015d 0x2b4431b8a25053a 0xeb41c280af0fee) (w 0x6f4398832d0c06 0x6dc26a85e70c2a 0xc2c38b80c10a9e 0x28bc3c38919063a)) (q (w 0x1dac3a285ef0f22 0x2be18a8823035a 0x28bc0988bd306b5 0xcbc3c880170b0e) (w 0x153c27685f306ce 0x4d424e831d0636 0x6de0d6876b062a 0x64c37781d91649))) (q (q (w 0x1e5437e84c3064e 0x50c35886770e92 0x1b941b387930f12 0x6dc27f81310be2) (w 0x153c2f386150e62 0x1d1418e87170182 0x6b43b580af0e5a 0x48404741bd862a)) (q (w 0xdcc1cf83150386 0x65a047c54f046a 0x1b0c35a81978cfe 0x126c0758783043a) (w 0x240c3c986ed0236 0x17ac3c3899f0f12 0x3140108668838b 0xd3c5a68b4b06e2)))) (q (q (q (w 0x3162f587910e76 0x3040e2808f0e79 0x75c18a830b0e2e 0x1d245ab85430cf6) (w 0x267c28089c90f12 0x5c19684ad0f0e 0x28bc18e87310076 0x1cb43af85eb0f22)) (q (w 0x23e09881ad0ed6 0x2dec08c83a30189 0x19c1b2850d002e 0x8cc0d58243009a) (w 0x1274185871705b2 0x1e4c36c81c3026a 0x1d7c2f58787133e 0x153c28a81ad0ed6))) (q (q (w 0xbc0e24067862a 0x19c3fb811b0d26 0x4c429a8543011e 0x19ec0d88b5703ae) (w 0x1e443a4899f0e76 0x12b42f587890f0e 0x30405781bd0ebe 0xc5418e830b0e2e)) (q (w 0x34439681ad0ed6 0xc541b18745062a 0x1f3422181a6805f 0xba033c02f062a) (w 0x1409c408f8a32 0xc54047881f015f 0xbc0d6876b00ce 0x19e058876a805f))))))))) (q (q (q (q (q (q (q (q (w 0x8e2047c28b0cdd 0x174426585350236 0x1fdc07581ad0ed6 0x1d0418a8363011e) (w 0x12740178507126a 0x1b02062c54f0636 0x1d7c06281310a82 0xda4398800506c6)) (q (w 0x1d12062c02f062a 0x13cc0db85e70396 0xc541b487310a9e 0x223c0d6876b005e) (w 0x125c3344119818a 0x8fc05480ab09ce 0x116c15583710e1e 0xe8450a89c108ba))) (q (q (w 0x4dc29a80a70c0a 0x24643c489030bba 0x17ac3c88a2f0f0e 0x1cc41b181190ebe) (w 0xbc062888f06d2 0x127418a81ad0ed6 0x4e638b830b063a 0x8fc06280e302c5)) (q (w 0x177409b849d03fa 0x130209bc02f062a 0x1d8c1b8845b0c0e 0x4dc05480ab0cd2) (w 0x3941998339079a 0x112c28581310b0e 0xd8c08c875f0272 0x1c5c060854f014e)))) (q (q (q (w 0x1e24481831d0616 0x1cc42f58791145e 0x223c0d6876b06d2 0xc5401784b5018a) (w 0x142c07281308233 0x14d41ac844b0716 0x153c33682b9142a 0x12d418587170182)) (q (w 0xc541b487311206 0x6b43b5831d005e 0x39424f89868273 0x3cc24f835e82c7) (w 0x142c11a81ab009a 0x153c09c81630262 0x3144478135093a 0xda4398803b002e))) (q (q (w 0x1dac18e802f062a 0x46c5d94139835a 0x142c11a87f70356 0x58c116813104da) (w 0x3ac0cc4163826a 0xb6426587f70a6a 0x3ae2ee81350a16 0x58c07580bd026d)) (q (w 0x153c01d80170272 0x1cc424e831d0636 0x1dac017831506d2 0x240c062888f035a) (w 0x28bc39d811906c6 0x1e1c3c886911232 0xc542f587930f12 0x1fda01dc0c5111e))))) (q (q (q (q (w 0x208c2a583990302 0xc2c38b854f0076 0x6b43b5802f062a 0x223a017c0c5111e) (w 0x2d4421480a7130e 0x1dac08d85d908ea 0xbc03487f7084a 0xec0ab88008077)) (q (w 0xee098806901c6 0xac062c43f103d 0xbc147874506ee 0x6fa015c7410076) (w 0x17bc3c3891907ee 0x12ec1ab84e88077 0x126c34983870076 0x6ac27f875f095a))) (q (q (w 0x2d2c00b804d046a 0x4cc060854f022e 0x1e4c34886ed026a 0x1e1c4cf87890e92) (w 0x46c2f787910e76 0x1c5c39884250ed6 0xc2c3fb802b084e 0x1d04017828f0e5a)) (q (w 0x11d45a8402b80d2 0xbc01580a70bb2 0x1daa015c0d10e82 0x143af80b103a6) (w 0xac3a28377103e 0x23a015c74100d2 0x17d444740698a26 0x1dac2a7836300d2)))) (q (q (q (w 0x1a63a0802b0776 0x1d7c0358b430189 0x153c1f385730782 0x17fc3e4888e80d7) (w 0xe0c1f3806b0b3e 0x50c29a80a7016e 0x4841f684370c22 0x4b4226819d1302)) (q (w 0x1cb411b847505ae 0x153c323802f051e 0x1114269406b8262 0x14d405380b70eca) (w 0x11d40ce898107da 0x191c017828f0e5a 0x4c41dd876b0a9e 0xfb2035c06b002e))) (q (q (w 0x1a4035408f88ea 0xf1a015c02b0e82 0xbc0ce808f014e 0xeec3b5854f0c8e) (w 0x146428b40698e82 0x2b3c035c443111e 0xdd41bf837900d2 0x110c3cb40698056)) (q (w 0xde421587450a32 0x316015837506fe 0x1e5c1de843b00cd 0xdd41bf83790a32) (w 0x19e06287650056 0x1d143a0802f05b9 0xafc3c940d180ce 0x261c2f8875f0152)))))) (q (q (q (q (q (w 0x134409885b70276 0x1c5c2a7813f0a96 0x3ae017830b0636 0x176405384750821) (w 0x2b941ab84a6822f 0xe1c01d865f0d9e 0x1bb4256849b0d26 0x267c3c487490f26)) (q (w 0x17cc3c8873b0f0e 0x2bac01a81a30052 0x1b6434889191696 0x17cc3c987870dda) (w 0x1c5c06080eb0e5a 0x223c08d85d90616 0x1d14212876b0852 0x45c034873d00ce))) (q (q (w 0xc64062876501a2 0xa601787410056 0x1d1401484271289 0xdd41bf837900ce) (w 0x10bc3b540298056 0x99c17c402b8dca 0xee1f7820a806b 0x1ca033c373033d)) (q (w 0x149428f406987d2 0x316135817480e7 0x26a068c02f05a9 0x7b41c6409b8622) (w 0x45e15a82c881d7 0x4c208cc6050de9 0x8a409841378a26 0x4fe11581308273)))) (q (q (q (w 0x4c20a8c1510261 0x8c409841578442 0x5d6119813082c7 0x4c20cfc50f0261) (w 0x13e409841a38a16 0x6b627f8130834f 0x4c20d8c5050261 0x8d409841b784da)) (q (w 0x6fe1118130837b 0x4c2032c0650261 0x5e4098415582aa 0x5ee0bd813082f3) (w 0x4c20bec17d0261 0x9c098415982b2 0x6a60d48130804f 0x582098c1ab0261))) (q (q (w 0x6140af4161830a 0x6160c2829682bf 0x2f3c5f181d1006d 0x6ae065810d006f) (w 0x2e4a0e1ca6f0ec9 0x24640e184311202 0x17c43c987870db2 0xde41bf837502da)) (q (w 0x141c447875f0052 0x70e2a781a309e6 0x7161358063099d 0xa403dc0d100f5) (w 0x756212876a8393 0x6d43af41c98392 0xc5c0c781651562 0x9ac267813b0a9e))))) (q (q (q (q (w 0x17c0e1802f0636 0x72439e80310eca 0x594558875e83b7 0x1d942a78a6f181a) (w 0x76c35388fb0062 0x72618b81c90e7a 0x2e4a0afc1e302bd 0x57c26441db957e)) (q (w 0x10c43b2415f899e 0x7242ee815e83bf 0x72618d802f0386 0x2afc3b58bc703bd) (w 0x7142f687930db2 0xa418d802f0386 0x10a444741c38392 0x10b40ed41c98386))) (q (q (w 0xdd401481c30e62 0x1cc20e1c37906fe 0x70c44784330392 0x68c2ee84ce8387) (w 0x76e4c187928393 0x77e1908af504bd 0x187c22c85a70cf1 0x4ec26885350332)) (q (w 0x66648185dd03be 0x13da0efc1a30389 0x64c5fe8327007e 0x64e02f81430d92) (w 0x13cc0c789890ebd 0x57c15c82b104ae 0x64c39685dd0332 0x17c4c383010152)))) (q (q (q (w 0xbc2a787170616 0x19dc35883ff0636 0x1c943c489030e92 0xa42f987930d22) (w 0x1ac3b28429111e 0x57c213873082bf 0x64e0fd873082bf 0x1d9438b830b0655)) (q (w 0x102c1ae419980d6 0x95c0cb8199078a 0x1a445a580f1047a 0x28bc3c489030f26) (w 0x64c2f987910e76 0x1d94214888f0052 0x1c3a0f1c14900d6 0x95c2738197090e))) (q (q (w 0x1d9438b830b0152 0x240c0c9802900d6 0x65e3c8873b0f12 0x17cc3c8873b090d) (w 0x7e6214888f0326 0x18403580c30ec9 0x1ac3b287170616 0x129422d819880c3)) (q (w 0x17cc3c8873b00c2 0x1ac3b2802915d6 0x17cc0cb81f900c3 0x524214888f0326) (w 0x186c25e414983c6 0x65e12e825f0b56 0x2a45a885b10529 0x116423c8197014e))))))) (q (q (q (q (q (q (w 0x1c5c18584a9094e 0x1e4c33b83ff005e 0xe6c0a487890e92 0x1d942f987910e76) (w 0x10a4447819300d6 0x66407841e38052 0x66605580a909ce 0xc2c22d81970e1e)) (q (w 0x1e4c33b86910e2e 0xe6c0a487890e92 0x1d942f987910e76 0xa4214888f00d6) (w 0x5260c981e3078a 0x1c3c03581990ec9 0x1820cbc7170616 0x11f40cb8b4b130a))) (q (q (w 0x78c1e28149094a 0x19dc3a4873b0736 0x1e4c3c487910d22 0x10a444780290be6) (w 0x1860c9806b0eca 0x1cb40e481330385 0xbc2a7815f00c2 0x1ac3b2810f0636)) (q (w 0xad406f406183aa 0x464040807281bf 0x97c0eb8393048a 0x19dc08b891904b6) (w 0x1e243c386ed0d22 0xad406f85ef0f26 0xa406087170616 0x1843a2806b0eca)))) (q (q (q (w 0x16740d1855c8103 0x24c03e80710b3e 0x1a40ba83ef0076 0x42c026805f002e) (w 0x1a4407680ef0212 0x194406685ef0f26 0x18642a780810e7a 0x1cc403087450052)) (q (w 0x1d9421d888f0872 0x12e45a0403b80d6 0x106c47b85a90662 0x115400b80b908f2) (w 0x1c5c18580cd091a 0x1ac3b280290a9e 0x1cc439680610e8a 0xec2a786510156))) (q (q (w 0x1e243a4806b0eca 0x223c2f7878711f2 0x1d7a00bc4390876 0x1344187858d0a8a) (w 0xc640998135099e 0x5c2ee841107ea 0x4943c381f711f2 0xbc2a786510bde)) (q (w 0x1cc403087450636 0x29c21d888f0872 0x4a42c040178076 0x240c4df89c10726) (w 0x1cf42f782b50f12 0xa438b830b002e 0x1d1421d888f0932 0x1d9200bc46b00c2))))) (q (q (q (q (w 0x5c3b5806b0396 0x5e03087450052 0xee03580af0ec9 0x223c01d843b0ed5) (w 0x1dac03d873c8077 0xa409b842f05de 0x1d142f280170a9e 0x133a014c88f0076)) (q (w 0x153c0e185070266 0x223c129831b005e 0xbe01d8745002e 0x1d94017802b0051) (w 0x223c01d874500d6 0x2b9c3b24029802e 0x1dac068802900d6 0xa408e8017084a))) (q (q (w 0x148c0ee8190802f 0x99c11f40298002 0xbe2448bc28057 0xee09f81bf0399) (w 0x152030c84112e9 0x840a64055817a 0x1ae15983b480d3 0x1ee1a3817d09d5)) (q (w 0x69c25881591255 0x2060f882fa80fb 0xec2049c7cb1171 0x8c4b740ab850e) (w 0xeac20d4023804a 0x2cac59a40af883a 0x1ce1c980728173 0x26d2060c56d12b5)))) (q (q (q (w 0x122066c1750512 0x5e402281cd02a2 0x37e0ed85f081a3 0x1dba016c02d01f5) (w 0x24d2085c1ad02f6 0x3440d4411788de 0x44005801681a3 0x74402e400b802a)) (q (w 0x406580368023 0x25a44bf4015821a 0x58c5ef40238046 0x8c1eb885a806f) (w 0x28bc3c986770002 0x17bc3c787790f22 0x2ec55b823e80bb 0x4661268404821b))) (q (q (w 0x33c0738699029d 0x148c5de40cf843e 0x90c294405380a6 0x83c15b878281cf) (w 0x16e02d8260823b 0x4c2094c0150fcd 0x5a098c0630346 0x260098009001e)) (q (w 0x52007c1210119 0x2292009c6ed1176 0xa9a046c00105a2 0x4a443541338282) (w 0x191c066412991aa 0x256446d87fc819b 0x28f404a88cc826b 0x14ac2938636827f)))))) (q (q (q (q (q (w 0x1ae03582fa8293 0xa7c486809d00b9 0x24643c4860d055a 0x9dc501803f0f0e) (w 0x90c2f587930db2 0x12bc25b8340807f 0x1a94386825d0df6 0x5dc04f80950d46)) (q (w 0x183458e856100ba 0x24643c986770f12 0x90c3c88a2f0f0e 0x17ac3c787790f16) (w 0x157c5ee87a280bb 0x1e1c48c848915fe 0x27e0008090813b 0x18ea0a8cb1d0579))) (q (q (w 0x14c43e9415994d2 0x54a0afc7eb0fbe 0x201a0a9c4850ace 0x18ec4b087b303d6) (w 0x28f20bbc4850ade 0x15ac5f6417981aa 0x2a0bdc485078a 0x16642e08577072e)) (q (w 0x114c08241938b42 0x16a082c24308fa 0x45403682b30832 0x46c244872b078e) (w 0x129c4848a1e80b7 0x12141e281770e5e 0x16a0bbcaf708c2 0xf3401e811503da)))) (q (q (q (w 0x18640828177071e 0x15fc08d888d11b2 0x16e21587e91146 0x16a082c1ed0729) (w 0xb4c451405b884e 0xd020bbc8d10ac2 0xfec39b86fb13c2 0x46c244872b14d6)) (q (w 0x54c57b838f07ae 0x228c44688d90826 0x1fa4470817709aa 0x54e02d86190856) (w 0x54c23e860b12ad 0x1fa408d88a307ae 0x109c02d88e10856 0x9c4472405b8852))) (q (q (w 0x69c265405b80b6 0x17440cf860082a7 0x16e214805a82ef 0x19e1df80670f2d) (w 0xf1438a8b350229 0x1b208acaf708c2 0x232a0cbc38f079a 0xf20ccc829066a)) (q (w 0xdbc23f8199020a 0xacc1568197022a 0x236413884890e56 0x228c02f811b111a) (w 0x1b201ec05b084e 0x1b608a8389071e 0x45637686910801 0x1c3d980c90186))))) (q (q (q (q (w 0x1b43058453144a 0x46c39582ad02f6 0x16c451848900be 0xf4138888d11b2) (w 0x10ac3f44007884e 0x14ca003c429000e 0x1094460403d841e 0x1e214800700b7)) (q (w 0x1b6590854b0325 0x3a2006c5610019 0x113430184890196 0x1cfa061c00710da) (w 0x228c1eb8a6b17a2 0x2104074c42711c2 0x1e00388c10186 0x68c036c61100d9))) (q (q (w 0x210405281751642 0x1c3f440c38012 0x128c47240078852 0x64e25187e882f7) (w 0x23043f4800702f5 0x25041d040078852 0x1094003417b878a 0x1e2c0f940078856)) (q (w 0x15940c3419783de 0x1fa407488c0830f 0x152c5fb830281d3 0x21040ba80c30346) (w 0x1d2061c5d905ce 0x109c07d832d00de 0x2604061808f035e 0xb5c0538475089a)))) (q (q (q (w 0xf1c09682e71082 0x1be3f488c101d2 0x1d623984650015 0x1bc47281931181) (w 0x21b4003802e80df 0xbe03788c10fd2 0x1fa400388ed1145 0x1be213802f1182)) (q (w 0x2d44226802d0659 0x210416b806112ce 0xb609684750bb2 0x2394244898d1419) (w 0x21b40538007005a 0x43c0c58a0c805b 0x2304213802c80c3 0x1cfc0648114805b))) (q (q (w 0x17c08d8a0d00c2 0x223446c80071146 0x1bc054802d084e 0x3a401788c10fd2) (w 0xb600481cc800f 0x292017c0090575 0x2401d40618012 0x2600480d08077)) (q (w 0x1e2158425000d 0x1a037c0d902f1 0x3ac0c840078852 0x2b2405f40a582d2) (w 0x66a054c47d15ca 0x1c17f40bf824a 0x12c42ee81528187 0x14844758ade8193)))))))) (q (q (q (q (q (q (w 0x7fc1bd800e81a3 0x3d4151802d0146 0x1940b1803700e2 0x4e42ad400f823e) (w 0x1f6a01bc0490996 0xc45a4065824e 0xc21d83068007 0x5ea038c0c3000e)) (q (w 0x1b459040a3890a 0x1c606d807080db 0x30e36385bb0915 0x1c03880db00c9) (w 0x1c60fd87d8800f 0x27206ccbbb000d 0x1f7c2f381a70962 0x17bc06c87e10fba))) (q (q (w 0x8643ed40e9800e 0x1c28c800701d2 0x25c14f82fa81d3 0xe41f880ad0132) (w 0xc744bf8a55076e 0xffc16b84750822 0x14643f587db0bb2 0x1f4c0748147162a)) (q (w 0x3643f387e30fba 0x27ec12d8021014e 0x19dc36c87870486 0x1e2448187490f26) (w 0x1c2f78791145e 0x1f6c2f3809c8043 0x1f7c25881a70a32 0x1c3ee85ef0fc2)))) (q (q (q (w 0x90c0ad81968073 0x1e1c48c87930db2 0x1c2f7878f0ef2 0x116c35986be812f) (w 0x281429b86bb08ba 0x1e2448186050562 0x105c1d9805c8133 0x146415e829b13d6)) (q (w 0x4401c80970132 0x1f9c3f187dd07ae 0x1b64000802101b2 0x1de43c389190f26) (w 0x4600385ef0f1e 0x1aa010c3b305f5 0xfc50180970766 0x1f9c3f187dd07ae))) (q (q (w 0x1b64376801101b2 0x4600385ef0f26 0x1b640ad894f1271 0x1de43c3899f0f26) (w 0xe600385ef0f1e 0x11d416b85d90829 0x2c5429c87eb15ca 0x1f8c00089fb029a)) (q (w 0x2a403f403f8a6a 0x1f4c15e803e80bb 0x28bc01187891206 0x16143c986770f22) (w 0xf6435b869b0d76 0x2c743c7877907ae 0x1c2f787871232 0xe0409f403f8fc6))))) (q (q (q (q (w 0xfc13b8a25082e 0x1aec35e869b00ba 0x161426f8b1d0d6e 0x8c2b0803907b2) (w 0x1f9c3f187dd07ae 0x28bc3bc801101b2 0x1b6433b899f1232 0x1e4c3c387910f1e)) (q (w 0x1c12185ef0002 0x105c03782088023 0x122450c890f144a 0x1b6400080230073) (w 0x1e1c48c87930cee 0x1e3c3bc8791145e 0x1f7400387e30be2 0x4606c87e70022))) (q (q (w 0x8e45a83bb10c1 0x5201fc10301e5 0xeec3f5405d8dda 0x1f6c212801080d7) (w 0x1464003401181b2 0x2ac2008c01100df 0x63c2c38165065e 0x1e42db813b063a)) (q (w 0x1ac402f85d70a96 0x15f203fc5f10f26 0x16841dc847500da 0x17640d1854b0b32) (w 0x25e0d1811680db 0x3643f18135000d 0x5941a4800a8133 0x18413a847108c6)))) (q (q (q (w 0x262005c5d903d2 0x6b43f5800b1432 0x24643c986d90486 0x3643e985ed0f0e) (w 0x246448080070022 0x1f6c00385ed0f0e 0x1f6c20380d90fc2 0x1e43f5409981b2)) (q (w 0x444178409d8276 0xbec0d48b1f037a 0xecc15681650276 0x1ff4501896f04fe) (w 0x1f840d687e30bd2 0x1b6437682e70022 0x1e1c48c87930cee 0x2a600380d90bda))) (q (q (w 0x3642f687e3013d 0x3a63ee80ad800e 0x1f7a054c0a90131 0x11dc12f83db013a) (w 0x1e4c3c486771206 0x17bc15980d90022 0x3643f080990152 0x118c0304099800e)) (q (w 0x12c42a5810b0b5a 0x17642f381ad077e 0x1f8c010827480c3 0x1e4c36c824301b2) (w 0x1ac3ee800b1432 0x1b6412181ad0fd6 0x17b43c389190f26 0x1c00880d90fc2)))))) (q (q (q (q (q (w 0x1c2f68787138e 0x101c06c87db0fa6 0x23a005c0d90fb6 0x51c4fd81b3063a) (w 0x1fac32380610fbe 0x1e242a386770e92 0x4406c85ed0f26 0x1f843e9800b000e)) (q (w 0x26405380d90fb6 0x109404887dc8017 0x1f6c030c7e30002 0x17b4003800b01b2) (w 0x994175400b800e 0x1ef43f5408f8566 0x2e06c800b04aa 0x1354008806d0fbd))) (q (q (w 0x56204cc0d90016 0x202c51284d70082 0x26450c8aff0912 0x1fac32381750002) (w 0x1e1c48c87dd0022 0x2c2f88791145e 0x36400387d300d6 0x26655f80068083)) (q (w 0x10406c87db080e 0x109406c80e88083 0x10406c87db013b 0x1f7c16b80968083) (w 0x191c06c813b028e 0x2d0c3ef40978022 0x4406f81d900da 0x1c06c800b09aa)))) (q (q (q (w 0x1fac32380970082 0x3643e981750082 0xea4003400b8022 0x17b2005c0410016) (w 0x1f6c003800b00c2 0x2e003851901b2 0xf0c09d80790fbd 0x2c06c801101be)) (q (w 0x17b43c98677000e 0x286415e4041800e 0x1e4c36c87e306c2 0x2c2f687871232) (w 0x1f4c03587dd000e 0x3643f5804101b2 0x18421280e880c3 0x1c3f08abf01b2))) (q (q (w 0x18606c840701b2 0x1ae008854b0731 0x1f7c0a1887516fd 0x1d24008864700d6) (w 0x1c00585ed0f12 0x3643f587db00c2 0x18404e87d280c3 0x1c55f80d90fb6)) (q (w 0x18606c87db080e 0x2b640d0808b086d 0x191c02082ab03a2 0x10943ee80ad0fa6) (w 0x1f6c00883510bd2 0x2c030813d000e 0x57a020c0d90fd6 0x191c23a89810d5a))))) (q (w 0x1e243a480110fa6 0x18409e80070bda 0x1043f087eb0016 0x1bb401e401181b2) (w 0x18400385ed0f26 0x18407380110016 0x2c2f687930cee 0x2e0038519000e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,136903559970902),(2,2040039),(3,983093),(4,574460400068223070638363279400),(5,10201145397),(6,549501284194771024),(7,2676394350059050803045022049538111842190204968),(9,15975889240675899154457),(10,1441218408326111257),(11,9798992004),(12,62128917127193),(13,1261025489527685125),(15,3657474676673702198465681123325030137288212496),(16,6287809451250094793243592747188263),(17,1013427572224737344),(19,136901613223976),(20,89462429329061548233211912),(21,846774597487591476),(22,12483674284),(23,106115557081140),(24,12953264180),(25,1031441972680376372),(26,103365100068916),(27,2810226050486519311394213959276384946062688296),(28,63478101493020857168359316355385991172),(29,132503634845736),(31,10330739697752901582856),(35,563012082741321788),(36,8560118009300698333224),(37,9076870068535266394247),(39,10330568516987066195975),(41,89470841220003394889129989),(42,106115221454900),(44,1261030437330010129),(45,136353871233120),(46,1950125166218977305),(49,125905154768936),(50,117655797940248),(51,74962293187207959471120504),(52,10773348923201055662101),(55,712757),(56,10201137176),(57,33853944789828779494457388),(58,1810638),(59,74961702814816608776273960),(61,8781695141206379520040),(62,127008962027560),(63,5132046386646723830422195004579865),(64,274854729018971232707811794950),(65,61146779990770190921103793021832724496),(66,933480542213407213555966140489),(68,8560118003803140194344),(70,76169705878344955687608345),(71,1441321209911746605),(72,13909390025412540121153),(73,8855473106446625464393),(76,8389402677),(77,32040039488516880866050069),(79,1697923587086491713),(80,945823066384058868116385808428),(81,4501469478078365900832),(82,115465624975075979928346632),(85,63478344906698529105013723658759708732),(87,1540278906820091926),(88,56631359103001),(89,10000425012),(90,9002839860471583375411),(92,122112945239820544485171238),(93,10000310324),(94,1220660),(95,616562148762744643301225062501),(96,210015110357039),(97,77380587629366378151846072),(98,70126147029240944149037108),(99,1540278906014343187),(100,1062976521021718568),(102,1139543209829146664),(103,6003840850637946191236890502553621),(104,3579091728798478155793),(107,166646381895917574),(108,434201),(109,87),(110,188022595969046),(111,66524480446500),(112,1098981124422664244),(114,12101424440460393652249),(130,33854018585804027250221100),(131,136903559790678),(133,9076883578784056729640),(134,73752592410659409078820916),(137,66527634972710),(140,74357940935341591244529716),(142,4612230989719447871520),(145,136902151184436),(147,117658012811350),(148,11806997176647999758448),(149,563016479042773062),(151,1026930679424852100),(152,72846230033291969760231464),(153,8449599697538193670292),(154,307045703659815656599488675860),(155,136905372803112),(160,125908712800453),(162,13134536697924534214661),(164,3129451),(165,10773132750418941878276),(167,732948758531360015135107252228),(168,945823670773199696492415533100),(170,90718635196456),(171,106114751782952),(174,125905155432500),(176,1026915284114505769),(183,2535563670948496279326200072478766),(184,139104932995124),(185,8121073689),(186,132504104607784),(187,9445854497301805334568),(190,127004801294376),(191,74357830281905344559308935),(192,544993835538202689),(193,68727597793372),(194,1116998273120534569),(195,487303127007551872439725255637096854929452),(196,25300942870),(202,12013690932),(206,17181941812),(207,136904835899432),(209,132506789388328),(210,207264854761513),(211,128108608659496),(212,8560118009300832780328),(213,11806461201007570853913),(216,128108608430120),(218,10920936402532599889945),(219,106115287646248),(220,1806001728584532012),(221,544992185599467545),(224,117660630065216),(226,8560320698773867495464),(227,197370726719591),(233,16980386006),(239,8892362092100639424552),(242,1135039063399170237),(243,940933566386332928225162371080),(250,9445818463007429484711),(253,201),(254,9002839868169239298100),(257,62129320009769),(262,9002857885867223187508),(264,18777495598732707710884516554229530665),(266,1441214007528095785),(268,1008923972396040217),(269,990912327699300404),(274,117658012614742),(275,1711436586065436741),(279,106115557187636),(285,563012082741321798),(291,479138343962291102634094280808997119688736),(294,12550823988),(295,846777896022474804),(296,105563384627264),(297,16712114228),(305,227054990180374),(307,2007092),(308,1112492474402897972),(309,16443547700),(311,15089999660526313381934),(320,16980090932),(322,1022420481855488052),(323,115466436739913713262796860),(324,106115288473640),(328,1022418281489924148),(329,120960709066804),(332,584376917884796147473044504628),(333,170428396429334),(336,68916889231292180689322036),(353,67077592113193),(354,16980049972),(358,136904230830166),(359,1044961019980455988),(365,103366442246196),(366,139102650925108),(368,963853891261964374),(369,563012082741321776),(370,15238055566999353483289),(375,9187586566722411831348),(377,8560320677882342178868),(378,7895751452434685771841),(379,34156249905595844747378692),(383,16644751480),(386,14094789721716653891592),(393,216060880781411),(399,1112490274037334068),(401,1085494519158644788),(402,1459221259950268420),(413,170427658084359),(414,2150148367250544283765036835766278),(415,98530332314965985013850118),(421,68727060881446),(432,170427859460137),(437,6287824307739713380336006716506128),(446,1878069770869030957),(448,279807395833728110513388732462),(456,4103490941773579476383233033762195393608728580),(458,33854018585804027250196524),(461,12987070831176427577376),(472,309521583959936521408279486524),(473,20804182023),(477,16980385985),(479,1085494519158989007),(484,66525352632337),(485,2398346963153747869704),(487,123709420404822),(488,123709420126232),(490,13577312605488510771217),(492,1657386792661942317),(495,10773132750418941878293),(496,626472622134664593368221646872),(498,16912449657),(505,210015110160455),(515,118207701319704),(524,423374100778622995),(529,4169401057655868694553),(552,3300679087050094179836149075525741054991155206),(555,16912449560),(559,68727597793340),(573,562985691508899862),(577,12953559092),(585,2535563672459985595237813312790574),(592,544993835538194457),(599,224307217989731),(627,14647043593583743614985),(652,991319),(653,1657386792460492841),(654,16710811720),(663,1157564208629153856),(669,7708226811039982178442522074292257),(671,14020088513050473668653),(672,463918595274252313),(680,16710696984),(681,544971292194111510),(696,13503521126143398363182),(713,2662693),(727,544992185599729689),(730,15034138720),(737,130300517490780),(738,10330568534579856220180),(739,3925101313739088702876491449669232917922283552),(749,15681453008141989330991),(762,8120967193),(763,544997681681211417),(775,14020966716627682336813),(791,1153060608667254972),(793,1153060607860932660),(798,68725986607129),(818,1751958533056086060),(826,123159664599136),(827,3547445),(830,1441220604597854240),(832,563016478237351968),(833,1441187618040913952),(839,3514649),(840,3547417),(843,8389599319),(856,3547433),(859,1783483730447679532),(860,138555176222816),(869,210014909112367),(870,170431214927919),(873,1153060603028733976),(876,3547447),(882,8412152194057900466201),(884,1153060605713186868),(886,3547457),(892,3252551),(896,136902151012404),(899,83572883357720),(902,1878068121400131634),(905,3285359),(909,153935990169608),(912,91817610321970),(915,1657456611448856617),(925,3514721),(932,3416421),(933,549490835948273696),(951,74357830281905344559308966),(956,3481969),(959,1860053722890649650),(976,27716730902),(979,27716730918),(1022,66524480446484),(1056,1157564208629350464),(1059,508963389251969097),(1084,20804157465),(1090,1603372184301789285),(1092,14021128846212858519629),(1093,66524815949849),(1095,1116972980930379896),(1140,139105000063164),(1144,25636610142),(1148,3383639),(1149,3383607),(1152,25636610145),(1153,3416445),(1157,207263780880409),(1162,20804182038),(1163,20804460597),(1164,3383679),(1173,1044961022799282309),(1175,1801492083522560018),(1178,9335137996365948010660),(1183,563003286044246048),(1211,1153060608666992819),(1213,262470492037476332793191841836),(1215,12101573072442572177416),(1219,4464440851152645595156),(1224,463924093772177449),(1231,3383655),(1245,563017031751532604),(1250,10920801280799883444249),(1256,20805115929),(1268,136904230830152),(1275,207264854622249),(1281,20804182054),(1292,25636380731),(1298,25636380763),(1303,3514697),(1310,1787965337157812228),(1331,13134568224772871299149),(1335,20804059161),(1336,171154379704025096),(1339,1261030437799796743),(1352,8892344071105932869648),(1361,8389599326),(1362,9445872513900143747260),(1364,9076843046387410083975),(1375,8389599329),(1381,13134644792563942072388),(1387,170430141087763),(1390,20803952659),(1394,14942340134597927993410),(1396,2435204416456364179460),(1407,25636487265),(1416,14610298741271156064322),(1421,3800322039550977507336),(1422,25636487227),(1445,544953148775759880),(1446,544953148775776264),(1451,1603340847884836932),(1452,1603336998922854436),(1453,1585320401457192977),(1455,16710811672),(1457,13208377720165357969481),(1472,8389599342),(1479,8120606742),(1486,563003281882955798),(1502,1261055726097432584),(1517,68727597703255),(1520,68727597834343),(1543,210015110439015),(1548,1333122117772058632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2689477 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1c06f80690ff9 0x25ec1c083d48023 0x18d404d870c807b 0x24643c4803d0c16) (w 0xf63c787790f0e 0x1612020c023114d 0x1e243a4853914ce 0x1a030c78f0ef2)) (q (w 0x8450140698302 0x1a600080688043 0x22b2035c0010301 0x24bc3bf406d8a32) (w 0x229c03b886080f3 0x89c2a18b5680ef 0x25e55f87dc8117 0x54433286990021))) (q (q (w 0x109c3ec4011963a 0x1f6c06c800b0137 0x2e003851901b2 0x2762da81d31169) (w 0x2a6005843d0b69 0x2a4056c42b0015 0x96406b825a8153 0x2bfa06bc00b01c6)) (q (w 0x35c156802103e2 0x23c13a83b30292 0x1bb436c86771232 0x17bc5c787930f0e) (w 0x1c12184d50152 0x23e220800a8043 0x3660038abf0151 0x36c01082510015)))) (q (q (q (w 0x33421588b48043 0x8406c80db0016 0x2d6c00787c081bf 0xb5c08080fd0912) (w 0x126444a88b508ea 0xa2406c80db0152 0x1c2f787910e76 0x84005811f016e)) (q (w 0x23c06f800b0856 0x1bc04c8224801f 0x1a411240218016 0x1bc456800b10c2) (w 0x1845b1803c811f 0x40088135095a 0x1e4c36c85db133e 0x158458e878f0486))) (q (q (w 0x1c2f687871232 0xf5c58e83d90106 0x1b642ed87790ac2 0x90c3c389190f26) (w 0x4600385ed0f1e 0x10400880cd1161 0x2c44a808f05ce 0x22d400788ab115a)) (q (w 0x2c220806f0042 0x114406b400f815a 0x286409a891501aa 0x2c071833b1202) (w 0x1e1c48c86770d62 0x1e4c36c83610486 0x3e003800f0bda 0x28bc3c389190609))))) (q (q (q (q (w 0x24400740118f22 0x3e00385ed0002 0x8605681c1000d 0x2c034843d0ce9) (w 0x8400380ad00da 0x2b4036800e8017 0x245c020400f800e 0x1e4c36c80ad05ce)) (q (w 0x2c00780070bda 0x1b404f400781b2 0xc40e085f3013a 0x2e003842b0a32) (w 0x3e24c86590339 0x86003828111d1 0x10ac00580db024d 0xf600381188017))) (q (q (w 0x42c0ef8141005a 0x179c2588323077e 0xbda030c00704d6 0x159c14d80430722) (w 0x3744858add04f6 0x1bb4069818905d6 0x1de43c388f90db2 0x85c35880530f1e)) (q (w 0x10e2f987930d22 0x5a029c1b700a9 0x79401b82db1552 0x32403e81c5073a) (w 0x9ac2f384b1034e 0xde00381b700c6 0x68c49a85c10041 0x1c03180218a96)))) (q (q (q (w 0x1c2f483e080ab 0x1a628c87db084a 0x1a4037c1b70589 0x1c00583e500aa) (w 0xb9c2f4800e80d3 0x1964319407d800e 0x17a403e8425000e 0x1f61f2805505ce)) (q (w 0x12642f486590dd1 0x20e003806f000e 0x22fc45c856102e5 0x5f45548088811f) (w 0x2ec00b808f034e 0xd41428269049e 0x18c43182d7036e 0x1540418425000e))) (q (q (w 0xd603e806907ca 0x1562f5805d0f25 0xf9402a806f0381 0x1c01a806d00d2) (w 0x156005809a806b 0xb9c02ec1850589 0x225a034c0070bd2 0x1b62fa8427084a)) (q (w 0x191c369405580aa 0x1c3f1806b0fa6 0x25fc02b803880d7 0xb743f18001063a) (w 0x1e4c36c806b0fce 0x1e4451787871232 0x1c2f9878f0ef2 0x2c01a805507ca)))))) (q (q (q (q (q (w 0x17d401cc00b080e 0x18bc2e0829880af 0x14bc16b8aa512ee 0x6d409d806910c6) (w 0x152c2f987930d62 0x109403f88b9000e 0x15401c80570016 0xa2034c3e5006a)) (q (w 0x5cc0778add0b06 0x22fc18e80e50196 0x1b6402f842505ba 0x28bc3c986b10d22) (w 0xf9400385f30f22 0x15c01a80550072 0x1464170803980d2 0x17401a40558016))) (q (q (w 0x15445383bb0bd2 0x2c1f285190072 0x10a44724035800e 0x844704039806a) (w 0x86214800700c6 0x3a02ac0070339 0xe421480210afe 0xe40378007006a)) (q (w 0xd4214805b000e 0xe4005805c801f 0x3e2148007001e 0x1c17388410339) (w 0x228c00c88e08043 0x841dd88c103f6 0xe4007800b0fd2 0xbfc007c429006a)))) (q (q (q (w 0x2c44694021806a 0x3c00186b9000a 0xd6010800b0fd6 0x67c013863f0185) (w 0x211c2a84039800e 0x10ec2da80390fce 0x16d201cc0050fc2 0x1f84038843b1322)) (q (w 0x2c0018039000a 0x2e00780350042 0xd401080270589 0x1c0b84039800e) (w 0x2c421f889a80af 0x16e21d89e9000a 0x142a08423119d 0xe402b805b0126))) (q (q (w 0x3c001800b000a 0x2e01a80210876 0x3e003802702ed 0x863f181810fd1) (w 0x1f6a01ac0010856 0x101a019c0070066 0xcc21587d3006a 0x36c003806300a6)) (q (w 0x10ac17a81268067 0x2afc43640358002 0x22e201ac00b006a 0x10ac1124039884a) (w 0x4ec0154035806a 0x59c13a818d0482 0xaac1578105072a 0x1ac448183b10c1e))))) (q (q (q (q (w 0x1e240d286ed0db2 0x2e042f685270f26 0x15e00386050002 0x101a01ac0db0069) (w 0x16e3ed800b157e 0x2a8c248870700ad 0x1c02d800b0afe 0x124c29d87d880bb)) (q (w 0x15a421c821505e2 0x2e0437689030ef2 0x1e4c3c4878f1546 0x1743f385f1042e) (w 0x1f4c02d8bdb0fba 0x401a87e30fd2 0xce019800b0c0a 0x1c0058031012d))) (q (q (w 0x1c01887db084a 0x165c22c85c2806b 0x157c55184790956 0x1a5c01a405b9702) (w 0x2c01980310fd2 0x5744954033800e 0x17d40194035800e 0x65405981fc80bb)) (q (w 0x4e009886280d3 0xcc035c5ef0f26 0x5d44e881a880df 0x22fc0d1806f036e) (w 0x1e4c36c806300ba 0x17600380330bde 0x229c250805310c1 0xdc009406f915a)))) (q (q (q (w 0x18642fa8be11172 0x15fc00585ef0f26 0xcc02e806300de 0x1c0294013800e) (w 0x9e405380b4806f 0x6a40268165177a 0x9ac0d181750092 0x1c0db80d300c6)) (q (w 0x4e06d801280a7 0x6aa02ec4251129 0x1e4c37680010292 0x17bc037c7871232) (w 0x90405e802a80e3 0x135c095801e80fb 0x29bc1e48495091e 0x1b640008aa302e6))) (q (q (w 0x17bc3c88a2f0f26 0x1c42128076803f 0x1c601980130932 0x98c13d84d71135) (w 0x34c302863705ca 0x1e1c48c87930db2 0x7ec0d180778bde 0x10e4450407f8016)) (q (w 0xcdc040407f80fe 0x183c13d85270492 0x16bc31b827704c6 0x1b6437680d30c0a) (w 0x24643c489030f26 0x2c03f85ef0f0e 0x16bc17288668103 0x1e1c02980810346))))))) (q (q (q (q (q (q (w 0x17bc3c986910db2 0xdc435405380fe 0xcc03880530102 0x14e003801300c6) (w 0x12bc497807d0e19 0xaac157826f0372 0x14fc5f08add0d96 0x18140a4828711e2)) (q (w 0x240c0058063096a 0x1b643768789000e 0x17ac3c389190f26 0x109401b886080e3) (w 0x36c003806300e2 0x4e019801300a6 0x1c82029c0cb0065 0x14457481310496))) (q (q (w 0x3c4076801b009a 0x228c000800b00a6 0xec019811b03f6 0x4c13580bd01c2) (w 0x171a01dc00700c6 0x304512867d0c1e 0x240c48c86eb0e7e 0x1a24343868f0d22)) (q (w 0x28c46c80010076 0x18446886050236 0x7ec019800b1146 0xe6c0b7403b8026) (w 0x1cfc0608a2505da 0x1a3c34889190dd6 0x13630280a30d0e 0xee009803b1181)))) (q (q (q (w 0x4c01d803710d9 0x4c470800700c6 0x23040fd88a30032 0x22cc21280330026) (w 0x1c03440138026 0x4e06d80128077 0x1a0c33e83f30679 0x1bb444e889b13ee)) (q (w 0x17b43c389190f26 0x1a04008839480a7 0x33c0b681671702 0x14c02f8987169a) (w 0x1a443588a77023a 0x1c00085ed0f26 0x19f405088f080a7 0x1bb448c86050d06))) (q (q (w 0x17bc08e87930f0e 0x12d40fd805309aa 0x227404640538016 0x26ec039861e80c3) (w 0xba413a85a70492 0x6d460c81cf040e 0x22aa034c05f02da 0x240c03080690072)) (q (w 0x1e4c3c486d90d62 0xe608d86190bda 0xba41ca81671389 0x18dc008860f055e) (w 0x246430281490156 0x17c37686b11206 0x1843c987890f0e 0x7ec01c84d50bde))))) (q (q (q (q (w 0x2c0008619096a 0x18621288be8073 0x225a01cc03900a5 0x17dc01c405380ba) (w 0xcfa01cc0330026 0xfe456b80c7015e 0x34c00086f9147a 0x1adc0fd889c80bb)) (q (w 0x13c08e805f00ba 0x2d342a9847b0036 0x1e4c34886d901a6 0x2c2f7878711f2) (w 0x1dc279889a809f 0x17600581fb0376 0x17409487270085 0x1bb417380e30002))) (q (q (w 0x17bc3c787790f26 0x11ac042805680bb 0x29c2a088b900af 0x17bc3c986910b8a) (w 0x1a427982e480d3 0x13c08d878704d6 0x1c00585ef00ba 0x1a402b88be80d3)) (q (w 0x29c027811b04d6 0x1e4c348805d0b8a 0x13e003800b0bde 0x1de4027851b0085) (w 0x401c85ef0f1e 0x14a01cc0130066 0x1e2021c1fb0bea 0x15c43b387130626)))) (q (q (q (w 0x18140088b8111e2 0x9cc0b68167009f 0x261c5a68095019e 0x1e4c358805f0002) (w 0x1c2f887871232 0x44c0e7836a80a7 0x5b40da8c19014a 0x1e4c35886d900be)) (q (w 0x17c43c38919133e 0x22e445d801e80af 0x7e021800b096a 0x89c0a785930649) (w 0x15c04380e5004a 0x17c0b681b51832 0x1e2448187930d62 0x18142f88791145e))) (q (q (w 0x10944554025800e 0x14c2fa801f004a 0x7e25a800b0086 0x9cc3c38919009d) (w 0x2d3404a80cf02ce 0x2c00084b5130e 0x17c43c986b100be 0x1c00f84d50086)) (q (w 0xb40bf8016804b 0x4cc07e803d01f2 0x9ac05e848300ea 0x12c427980350646) (w 0xd600385e7077e 0x10e01a842510c5 0x32c02c8a9100b5 0x19442f887930d22)))))) (q (q (q (q (q (w 0x17d40218861114e 0x9408484f30016 0x17d4030401f803e 0x86200fc01f1162) (w 0x1b401988950872 0x149c10840258066 0x2b740148249091e 0x21e44788173007e)) (q (w 0x1b2c34886d90002 0x24643c986b10c0a 0x4400385f10f0e 0x1e24481860503ce) (w 0x17c2f88791145e 0xe400f80250016 0x4606d80330026 0x1cec05c839b15c9))) (q (q (w 0x1a9c35788fb0f4e 0x13453880f3019e 0x17c000816d1636 0xea00fc0070236) (w 0x12c0fa888f098e 0x86c01685750ede 0x19c03a82cf007a 0xefc2f3832309e6)) (q (w 0x195400f88d10962 0x2c30c826b096a 0x230405e88a311b2 0x61400881fb084a) (w 0xcc071801305ce 0x18f44604025800e 0x342014c16d084a 0x4843e380cb0912)))) (q (q (q (w 0x21b401488d1006a 0x228c009800b004a 0x7ec01984251182 0x6445140138022) (w 0x7ec01984251182 0x22cc008801311c2 0x5a008c0db0022 0x1240d482cf008a)) (q (w 0x18c01d81a302ea 0x42009c00704d6 0x149c161401996be 0x4200fc605003e) (w 0x163c00440258852 0x7f400784cb049a 0xf2c053831f0522 0x2b741cd8b1109ce))) (q (q (w 0x1b8c37588fb0e76 0x22b4302874b05da 0xb3c00b811b0016 0x44013803b033e) (w 0x3e003826b00c6 0xa4419481e50995 0x2c30c826b018a 0xaac00780bd000e)) (q (w 0x18c013819f05e6 0x10ec453851d0002 0x1c00c80250022 0x147421d88a7003e) (w 0x2c25a80251156 0x3e00c8011000a 0x10a4013801310c1 0x229a009c0070022))))) (q (q (q (q (w 0x22ac0b6843b0c7a 0x140058013004a 0x4e00780190022 0x8bc01781570011) (w 0x2184167801705e6 0x10a4013819f0076 0x1c008826b00c6 0x5b41a5800a8013)) (q (w 0x4400288ab1162 0x3c0098009004a 0x2afc22b400981b6 0x1f6c01888608017) (w 0x1c241400f800e 0x4e003820c8023 0x93a00cc0070245 0x1c05e401f800e))) (q (q (w 0xa600380ba804b 0x94a016c0070295 0x1c133402f800e 0xd600382928067) (w 0x2ba201cc0070541 0x1c372403b800e 0xfe00382da807b 0x1c02021c00705dd)) (q (w 0x1c1624045800e 0x9e00380268093 0x6da018c0070061 0x1c0aa404b800e) (w 0x13e00383de809b 0x432015c0070055 0x440094007800e 0x15e08388b280a7)))) (q (q (q (w 0x421580210fa5 0x218417a80648043 0x1f72010c0010042 0x8601088a70856) (w 0x106445180510075 0x1c6c00d80ed084e 0x32c24487a10d0e 0x6e000811b0bea)) (q (w 0x22ca028c5f510d9 0x14400d80598bea 0x1ac460401b8042 0x2a00dc0210036) (w 0x7a005c04b0092 0x5e00b8029009a 0x2e00d85f50015 0x7e019802500a5))) (q (q (w 0x1b6402588790482 0xc43ee85ef0f26 0x5e01f80168043 0x2e00d800b0041) (w 0x11d417e84270071 0x441ff804900aa 0x240422b40218012 0x17b43c389190042)) (q (w 0x2c004801b007a 0x51401d80ee8053 0x5ac213889700be 0x21e45378add0b56) (w 0x1a4436c88770196 0x17b43c487490f26 0xc43ee8009116e 0x2e00580290036)))))))) (q (q (q (q (q (w 0x2c0078059114d 0x4ba005c01b05ce 0x109c01a80ff009a 0x3dc22c8025006e) (w 0x12240658b9d127e 0x4401887e9021e 0xf447288c10012 0x2c3f488b31182)) (q (w 0x3e004801b0062 0x3c00580211165 0x3e214800b8036 0x10fc36682471129) (w 0x1b6439d80130482 0x1ec415582af056e 0xbc478874b0f66 0x46c4568873004e))) (q (q (w 0x1f6c02b80030c0a 0x9424485e9024e 0xb3400788610016 0x4dc02140138016) (w 0x6c2df801e8037 0x2c00980271162 0x2214022401b801e 0xf5c2c287750e92)) (q (w 0x6c2b085370a3a 0xc02b88a9114e 0x2c2f48013001e 0xf43ed40138012) (w 0x229c00985e9024e 0x36c004800b001e 0x22a4007c4250017 0xf42009c0db0012)))) (q (q (q (w 0x25ea00dc00b084a 0x1bc00d40218116 0x841ca40278bde 0x7c42d5824906fa) (w 0x21e42938495091e 0x40b98aa314de 0x240c3a487930db2 0x181400985ed0f12)) (q (w 0x9c43040018036 0x40204013801e 0x2c24c801305ce 0x3c1e74001801e) (w 0x606d800b0002 0x582009c5cb0071 0x404003802b03c2 0x1e00480250066))) (q (q (w 0x442358013003d 0x5400d40118012 0x17b43c986ed115a 0xe00780031166) (w 0x7402782e91695 0x2d6434c858b005a 0x240c3bc86651112 0xabc15b897b0e92)) (q (w 0x15a42b387890f1e 0x60c2f6845f089e 0x6c4598aa31702 0xc29b88ad10e6) (w 0x2400788a90002 0x61c1a98aca8027 0x1eac15783a50e92 0x303c023800d0426))))) (q (q (q (w 0x12b411d81c705c6 0x4c00288ab0ac2 0x400186050a6e 0x2400788ad1152) (w 0x80c44580568007 0x6c0008003042e 0xe004800f1152 0x2c001800f0045)) (q (w 0x440d8807a800b 0x36092804b002e 0x1c2e584390071 0x15844558125001a) (w 0x2e0422c82ab0abe 0x2184005818308be 0x3c45485370006 0x1e00480050002))) (q (w 0x445480bf0009 0x1c459801900ae 0x3c005800310c2 0xdb0012) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h27 h28 h44 h52 h58 h59 h63 h64 h78 h91 h106 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u27 (R u15 Z1572 15) 27) 63)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2689477 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3994,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1170 85),(R u121 (R u106 Z2096 106) 121),Z3100⟩,⟨⟨Z359,Z4090,Z359,Z359⟩,Z1432,(R u63 Z2388 63),Z3399⟩,⟨(R u78 Z723 78),Z1654,Z2681,Z3653⟩,⟨(R Z983 u91 91),(R u101 Z1901 101),Z2863,Z3835⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4013,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1213,(R Z2196 u59 59),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4110,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1478 85),(R (R Z2456 u44 44) u64 64),Z3500⟩,⟨(R u78 Z817 78),Z1728,Z2699,Z3719⟩,⟨Z1030,(R u101 Z1941 101),Z2911,Z3877⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4035,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1235,(R u108 (R u106 Z2264 106) 108),Z3302⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,Z1527,(R (R Z2565 u52 52) u58 58),Z3545⟩,⟨Z897,Z1791,Z2769,Z3767⟩,⟨(R u85 Z1064 85),(R u101 Z2000 101),(R u121 Z2939 121),Z3908⟩⟩,⟨⟨⟨Z164,Z4069,Z164,Z164⟩,Z1315,(R (R Z2354 u14 14) u42 42),Z3321⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4162,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,(R (R (R Z1602 u79 79) u91 91) u127 127),Z2630,Z3613⟩,⟨Z932,(R u108 Z1852 108),(R u63 Z2811 63),Z3816⟩,⟨(R u85 Z1108 85),Z2035,(R u121 (R u106 Z2982 106) 121),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4000,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1189,(R u108 (R u106 Z2154 106) 108),(R u57 Z3112 57)⟩,⟨⟨Z375,Z4095,Z375,Z375⟩,Z1437,(R u63 (R u15 Z2392 15) 63),Z3433⟩,⟨Z777,Z1658,Z2685,Z3660⟩,⟨Z995,(R u37 Z1907 37),(R (R Z2884 u52 52) u64 64),Z3859⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4020,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1219,(R u108 (R u106 Z2252 106) 108),Z3205⟩,⟨⟨Z462,Z4125,Z462,Z462⟩,Z1496,(R (R Z2461 u44 44) u64 64),Z3509⟩,⟨Z823,(R u106 Z1755 106),(R u37 (R u21 Z2719 21) 37),Z3742⟩,⟨Z1037,(R u37 Z1961 37),(R u57 Z2926 57),Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4040,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 (R u27 Z1248 27) 57),(R u108 Z2268 108),Z3306⟩,⟨⟨(R u15 Z517 15),Z4145,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1533,Z2588,Z3564⟩,⟨Z903,Z1808,Z2777,Z3776⟩,⟨(R u85 Z1069 85),Z2019,(R u121 Z2943 121),Z3916⟩⟩,⟨⟨⟨Z187,Z4074,Z187,Z187⟩,Z1336,(R u106 Z2367 106),Z3327⟩,⟨Z570,Z1620,Z2642,Z3617⟩,⟨Z943,(R u108 Z1859 108),(R u63 Z2815 63),Z3821⟩,⟨Z1129,Z2053,Z3052,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4004,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1195,(R u106 Z2168 106),(R u121 Z3137 121)⟩,⟨⟨Z404,Z4099,Z404,Z404⟩,(R Z1441 u91 91),(R u63 Z2399 63),Z3439⟩,⟨(R u15 Z785 15),(R u37 (R u1 Z1677 1) 37),Z2690,Z3666⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1911 37),Z2902,Z3863⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4025,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1225,(R u108 Z2256 108),Z3209⟩,⟨⟨(R u78 Z491 78),Z4129,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1507,(R u121 Z2516 121),Z3515⟩,⟨(R u21 (R u1 Z849 1) 21),Z1770,(R u101 (R u85 Z2745 85) 101),Z3756⟩,⟨Z1041,(R u37 Z1972 37),(R u121 Z2930 121),Z3885⟩⟩,⟨⟨⟨Z150,Z4044,Z150,Z150⟩,(R u121 Z1280 121),(R u37 Z2284 37),Z3310⟩,⟨⟨Z521,Z4151,Z521,Z521⟩,Z1539,Z2592,Z3574⟩,⟨Z920,Z1818,Z2793,Z3784⟩,⟨(R u21 Z1078 21),Z2025,(R u121 Z2974 121),Z3923⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4080,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1340,(R u106 Z2372 106),Z3334⟩,⟨(R (R Z590 u28 28) u44 44),(R (R (R Z1631 u28 28) u31 31) u64 64),Z2646,Z3632⟩,⟨(R u27 Z953 27),(R u37 (R Z1888 u5 5) 37),Z2829,Z3825⟩,⟨(R u21 Z1142 21),Z2058,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3983⟩⟩⟩,⟨⟨⟨⟨Z35,Z4009,Z35,Z35⟩,Z1201,(R (R Z2191 u44 44) u59 59),Z3158⟩,⟨⟨(R u1 Z414 1),Z4106,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1447,Z2435,Z3488⟩,⟨Z795,(R u101 (R u65 Z1703 65) 101),Z2694,Z3689⟩,⟨Z1020,(R u101 Z1934 101),Z2907,Z3873⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4029,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1229,(R u108 (R u106 Z2260 106) 108),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨⟨(R u106 Z501 106),Z4134,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1518,Z2560,Z3522⟩,⟨(R u85 (R u65 Z875 65) 85),Z1775,Z2765,Z3761⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),(R u121 Z2935 121),Z3899⟩⟩,⟨⟨⟨Z158,Z4048,Z158,Z158⟩,(R (R Z1310 u28 28) u58 58),Z2329,(R Z3315 u127 127)⟩,⟨⟨(R u27 (R u15 Z529 15) 27),Z4156,(R u27 (R u15 Z529 15) 27),(R u27 (R u15 Z529 15) 27)⟩,(R u78 Z1543 78),(R (R Z2615 u52 52) u59 59),Z3579⟩,⟨Z925,(R (R Z1839 u44 44) u52 52),Z2802,Z3791⟩,⟨(R u21 Z1085 21),Z2029,(R u121 (R u106 Z2978 106) 121),Z3928⟩⟩,⟨⟨⟨Z332,Z4086,Z332,Z332⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2382,Z3341⟩,⟨(R u78 Z651 78),Z1647,Z2677,Z3645⟩,⟨Z968,(R u101 Z1894 101),Z2851,Z3829⟩,⟨(R u85 Z1159 85),(R u57 Z2080 57),(R u108 Z3092 108),Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3997,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1171 85),(R u121 (R u106 Z2100 106) 121),Z3105⟩,⟨⟨Z370,Z4092,Z370,Z370⟩,Z1433,(R u15 Z2389 15),Z3412⟩,⟨(R u15 Z731 15),Z1655,Z2682,Z3654⟩,⟨(R Z988 u91 91),(R u101 (R Z1904 u69 69) 101),Z2869,Z3841⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4014,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1215,Z2222,(R Z3182 u64 64)⟩,⟨⟨(R u65 Z443 65),Z4111,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1487 85),(R Z2457 u44 44),Z3505⟩,⟨(R u78 Z818 78),(R Z1734 u42 42),Z2700,Z3721⟩,⟨Z1031,Z1958,(R u57 Z2923 57),Z3878⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4036,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 (R u27 Z1239 27) 57),(R u108 (R u106 Z2265 106) 108),Z3303⟩,⟨⟨(R u15 Z513 15),Z4139,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u78 Z1529 78),(R (R Z2567 u52 52) u58 58),Z3546⟩,⟨Z898,Z1797,Z2770,Z3773⟩,⟨(R u85 Z1065 85),Z2011,(R u121 Z2940 121),Z3913⟩⟩,⟨⟨⟨Z175,Z4070,Z175,Z175⟩,Z1319,(R u106 Z2361 106),Z3322⟩,⟨⟨Z565,Z4163,Z565,Z565⟩,(R (R (R Z1604 u79 79) u91 91) u127 127),Z2636,Z3614⟩,⟨Z934,(R u108 Z1855 108),Z2812,Z3817⟩,⟨(R u85 Z1109 85),Z2043,(R u121 Z3027 121),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4001,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1190,(R u108 (R u106 Z2156 106) 108),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z379,Z4096,Z379,Z379⟩,Z1438,(R u63 Z2394 63),Z3434⟩,⟨(R u15 Z782 15),Z1659,Z2686,Z3661⟩,⟨Z1001,(R u37 Z1908 37),(R (R Z2885 u52 52) u64 64),Z3860⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4021,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1221,(R u108 (R u106 Z2253 106) 108),Z3206⟩,⟨⟨Z473,Z4126,Z473,Z473⟩,Z1500,Z2485,Z3510⟩,⟨(R u21 (R u1 Z836 1) 21),(R u106 Z1758 106),(R u37 (R u21 Z2720 21) 37),Z3746⟩,⟨Z1038,(R u37 Z1969 37),(R u57 Z2927 57),Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4041,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 (R u27 Z1251 27) 57),(R u108 Z2269 108),Z3307⟩,⟨⟨(R u27 (R u15 Z518 15) 27),Z4146,(R u27 (R u15 Z518 15) 27),(R u27 (R u15 Z518 15) 27)⟩,(R u78 Z1536 78),Z2589,Z3568⟩,⟨Z904,Z1810,Z2790,Z3778⟩,⟨(R u85 Z1073 85),Z2020,(R u121 Z2944 121),Z3920⟩⟩,⟨⟨⟨Z191,Z4075,Z191,Z191⟩,Z1337,(R u106 (R u78 Z2368 78) 106),Z3328⟩,⟨Z576,(R (R (R Z1628 u28 28) u31 31) u64 64),Z2643,Z3618⟩,⟨(R u27 Z944 27),(R u108 Z1861 108),(R u63 Z2823 63),Z3822⟩,⟨(R u21 Z1130 21),Z2054,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4005,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1197,Z2170,(R u121 Z3138 121)⟩,⟨⟨Z405,Z4100,Z405,Z405⟩,(R Z1443 u91 91),(R u63 (R u15 Z2401 15) 63),Z3460⟩,⟨(R u15 Z786 15),(R u37 (R u1 Z1678 1) 37),Z2691,Z3668⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1913 37),Z2903,Z3864⟩⟩,⟨⟨⟨Z88,Z4026,Z88,Z88⟩,Z1226,(R u108 Z2257 108),Z3210⟩,⟨⟨(R u106 Z495 106),Z4130,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1511,Z2537,Z3517⟩,⟨(R u85 (R u65 Z862 65) 85),Z1771,(R u101 (R u85 Z2746 85) 101),Z3758⟩,⟨(R u21 Z1045 21),(R u37 Z1974 37),(R u121 Z2931 121),Z3886⟩⟩,⟨⟨⟨Z155,Z4045,Z155,Z155⟩,(R Z1282 u91 91),(R u37 Z2285 37),(R Z3311 u127 127)⟩,⟨⟨(R u27 Z522 27),Z4152,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u78 Z1540 78),Z2593,Z3575⟩,⟨Z922,Z1819,Z2794,Z3786⟩,⟨(R u21 Z1080 21),Z2026,(R u121 (R u106 Z2975 106) 121),Z3925⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4083,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u27 Z1355 27),(R u106 (R u78 Z2373 78) 106),Z3335⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z1632 u28 28) u64 64),Z2674,Z3635⟩,⟨(R u27 Z954 27),(R u101 Z1889 101),Z2838,Z3826⟩,⟨(R Z1154 u31 31),Z2059,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4010,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1203,(R (R Z2193 u44 44) u59 59),Z3178⟩,⟨⟨(R u1 Z415 1),Z4107,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1452 21),Z2437,Z3491⟩,⟨Z796,(R u101 (R u65 Z1704 65) 101),Z2696,Z3691⟩,⟨Z1022,(R u101 Z1936 101),Z2908,Z3874⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4030,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1230,(R u108 (R u106 Z2261 106) 108),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨(R u78 Z502 78),Z4135,(R u78 Z502 78),(R u78 Z502 78)⟩,(R Z1521 u14 14),(R (R Z2562 u52 52) u58 58),Z3524⟩,⟨Z883,Z1782,Z2766,Z3762⟩,⟨(R u85 Z1060 85),(R u101 Z1995 101),(R u121 Z2936 121),Z3904⟩⟩,⟨⟨⟨Z159,Z4065,Z159,Z159⟩,(R (R Z1311 u28 28) u58 58),Z2332,Z3317⟩,⟨⟨(R u27 (R u15 Z531 15) 27),Z4157,(R u27 (R u15 Z531 15) 27),(R u27 (R u15 Z531 15) 27)⟩,Z1544,(R (R Z2616 u52 52) u59 59),Z3591⟩,⟨Z927,(R (R Z1842 u44 44) u52 52),Z2803,Z3792⟩,⟨(R u85 Z1103 85),Z2030,(R u121 Z2979 121),Z3930⟩⟩,⟨⟨⟨Z336,Z4087,Z336,Z336⟩,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2383,Z3351⟩,⟨(R (R Z670 u69 69) u79 79),Z1650,Z2678,Z3649⟩,⟨Z969,(R u101 Z1895 101),(R Z2856 u127 127),Z3830⟩,⟨(R u85 Z1166 85),(R u57 Z2083 57),(R u108 Z3095 108),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3998,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1182,(R u121 Z2102 121),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z372,Z4093,Z372,Z372⟩,Z1435,(R u63 Z2390 63),Z3417⟩,⟨(R (R u15 Z747 15) u31 31),Z1656,Z2683,Z3656⟩,⟨Z989,Z1905,(R (R Z2880 u52 52) u64 64),Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4017,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1216,(R u108 (R u106 Z2250 106) 108),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z455,Z4112,Z455,Z455⟩,(R u85 Z1490 85),(R (R Z2458 u44 44) u64 64),Z3506⟩,⟨(R u78 Z819 78),(R Z1737 u42 42),(R u37 (R u21 Z2710 21) 37),Z3722⟩,⟨Z1033,(R u37 Z1959 37),(R u57 Z2924 57),Z3879⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4037,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1242 57),(R u108 Z2266 108),Z3304⟩,⟨⟨(R u27 Z515 27),Z4143,(R u27 Z515 27),(R u27 Z515 27)⟩,Z1530,Z2583,Z3548⟩,⟨Z899,Z1799,Z2771,Z3774⟩,⟨(R u85 Z1066 85),Z2016,(R u121 Z2941 121),Z3914⟩⟩,⟨⟨⟨Z184,Z4071,Z184,Z184⟩,Z1325,(R u106 (R u78 Z2362 78) 106),Z3323⟩,⟨⟨Z566,Z4165,Z566,Z566⟩,(R (R (R Z1605 u79 79) u91 91) u127 127),Z2639,Z3615⟩,⟨Z936,Z1857,Z2813,Z3818⟩,⟨(R u85 Z1111 85),Z2045,(R u121 Z3028 121),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4002,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1191,(R u108 (R u106 Z2158 106) 108),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z400,Z4097,Z400,Z400⟩,Z1439,(R u15 Z2395 15),Z3436⟩,⟨(R u15 Z783 15),(R u37 (R u1 Z1666 1) 37),Z2687,Z3663⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1909 37),Z2897,Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4022,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1222,(R u108 Z2254 108),Z3207⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4127,(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,Z1501,(R u57 Z2490 57),Z3512⟩,⟨(R u21 (R u1 Z842 1) 21),Z1761,(R u101 (R u85 Z2736 85) 101),Z3747⟩,⟨Z1039,(R u37 Z1970 37),(R u57 Z2928 57),Z3883⟩⟩,⟨⟨⟨Z141,Z4042,Z141,Z141⟩,(R u121 Z1268 121),(R u108 Z2274 108),Z3308⟩,⟨⟨(R u15 Z519 15),Z4149,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1537,Z2590,Z3570⟩,⟨Z906,Z1811,Z2791,Z3780⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2022,(R u121 Z2945 121),Z3921⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4076,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1338,Z2369,Z3331⟩,⟨(R (R Z588 u28 28) u44 44),(R (R (R Z1629 u28 28) u31 31) u64 64),Z2644,Z3619⟩,⟨(R u27 Z945 27),(R u37 Z1874 37),(R u63 Z2824 63),Z3823⟩,⟨(R u21 Z1133 21),Z2056,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4007,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1199,Z2181,(R u121 Z3150 121)⟩,⟨⟨(R u1 Z408 1),Z4104,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1444 u91 91),(R u63 (R u15 Z2402 15) 63),Z3465⟩,⟨(R u15 Z787 15),(R u101 (R u65 Z1692 65) 101),Z2692,Z3670⟩,⟨Z1016,(R u37 Z1914 37),Z2904,Z3866⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4027,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1227,(R u108 Z2258 108),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u78 Z497 78),Z4131,(R u78 Z497 78),(R u78 Z497 78)⟩,Z1513,Z2541,Z3519⟩,⟨(R u85 (R u65 Z868 65) 85),Z1773,Z2753,Z3759⟩,⟨(R u21 Z1049 21),Z1983,(R u121 Z2932 121),Z3895⟩⟩,⟨⟨⟨Z156,Z4046,Z156,Z156⟩,Z1288,(R u37 Z2287 37),(R Z3313 u127 127)⟩,⟨⟨(R u27 (R u15 Z524 15) 27),Z4154,(R u27 (R u15 Z524 15) 27),(R u27 (R u15 Z524 15) 27)⟩,Z1541,Z2594,Z3577⟩,⟨Z923,Z1822,Z2796,Z3787⟩,⟨(R u21 Z1081 21),Z2027,(R u121 Z2976 121),Z3926⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4084,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R u106 (R u78 Z2374 78) 106),Z3337⟩,⟨Z612,Z1639,Z2675,Z3639⟩,⟨(R u27 Z956 27),(R u101 Z1890 101),Z2839,Z3827⟩,⟨(R u85 Z1156 85),Z2064,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4011,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1205,(R (R Z2194 u44 44) u59 59),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4108,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1456 21),Z2439,Z3495⟩,⟨Z797,Z1712,Z2697,Z3703⟩,⟨Z1026,(R u101 Z1937 101),Z2909,Z3875⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4031,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1231,(R u108 (R u106 Z2262 106) 108),(R u63 (R (R Z3237 u31 31) u59 59) 63)⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4136,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,(R Z1524 u14 14),(R (R Z2563 u52 52) u58 58),Z3525⟩,⟨Z894,Z1787,Z2767,Z3763⟩,⟨(R u85 Z1061 85),(R u101 Z1996 101),(R u121 Z2937 121),Z3905⟩⟩,⟨⟨⟨Z160,Z4066,Z160,Z160⟩,(R (R Z1312 u28 28) u58 58),Z2343,Z3318⟩,⟨⟨(R u27 Z532 27),Z4158,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u78 Z1545 78),(R (R Z2618 u52 52) u59 59),Z3598⟩,⟨Z929,(R (R Z1843 u44 44) u52 52),Z2804,Z3810⟩,⟨(R u85 Z1106 85),Z2031,(R u121 (R u106 Z2980 106) 121),Z3931⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u79 79),Z4088,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R (R (R u27 Z1367 27) u31 31) u59 59),(R u63 Z2385 63),Z3376⟩,⟨(R u78 Z720 78),Z1651,Z2679,Z3651⟩,⟨Z972,(R u101 Z1896 101),(R Z2858 u127 127),Z3832⟩,⟨(R u85 Z1168 85),(R Z2086 u42 42),(R u108 Z3097 108),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3999,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1187,(R u108 (R u106 Z2145 106) 108),(R u57 Z3111 57)⟩,⟨⟨Z373,Z4094,Z373,Z373⟩,Z1436,(R u15 Z2391 15),Z3432⟩,⟨(R (R u15 Z749 15) u31 31),Z1657,Z2684,Z3658⟩,⟨Z990,(R u37 Z1906 37),(R (R Z2881 u52 52) u64 64),Z3858⟩⟩,⟨⟨⟨Z61,Z4019,Z61,Z61⟩,Z1217,(R u108 (R u106 Z2251 106) 108),Z3198⟩,⟨⟨Z459,Z4124,Z459,Z459⟩,(R u85 Z1493 85),(R (R Z2460 u44 44) u64 64),Z3508⟩,⟨Z820,(R u106 Z1752 106),(R u37 (R u21 Z2716 21) 37),Z3724⟩,⟨Z1036,(R u37 Z1960 37),(R u57 Z2925 57),Z3880⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4038,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1245 57),(R u108 Z2267 108),Z3305⟩,⟨⟨Z516,Z4144,Z516,Z516⟩,(R u78 Z1532 78),Z2586,Z3563⟩,⟨Z901,Z1801,Z2776,Z3775⟩,⟨(R u85 Z1068 85),Z2017,(R u121 Z2942 121),Z3915⟩⟩,⟨⟨⟨Z186,Z4072,Z186,Z186⟩,Z1335,(R u78 Z2365 78),Z3325⟩,⟨Z567,Z1606,Z2641,Z3616⟩,⟨(R u27 Z941 27),(R u108 Z1858 108),(R u63 Z2814 63),Z3820⟩,⟨(R u85 Z1112 85),Z2047,(R u121 Z3039 121),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4003,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1193,(R u106 Z2161 106),(R u57 Z3124 57)⟩,⟨⟨Z403,Z4098,Z403,Z403⟩,Z1440,(R u63 (R u15 Z2398 15) 63),Z3437⟩,⟨(R u15 Z784 15),(R u37 (R u1 Z1672 1) 37),Z2688,Z3665⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1910 37),Z2900,Z3862⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4024,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1223,(R u108 Z2255 108),Z3208⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z4128,(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,Z1504,Z2511,Z3514⟩,⟨(R u21 (R u1 Z847 1) 21),Z1765,(R u101 (R u85 Z2742 85) 101),Z3749⟩,⟨Z1040,(R u37 Z1971 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3884⟩⟩,⟨⟨⟨Z149,Z4043,Z149,Z149⟩,(R u121 Z1271 121),(R u37 Z2278 37),Z3309⟩,⟨⟨(R u27 Z520 27),Z4150,(R u27 Z520 27),(R u27 Z520 27)⟩,(R u78 Z1538 78),Z2591,Z3572⟩,⟨Z908,Z1813,Z2792,Z3783⟩,⟨(R u21 Z1077 21),Z2023,(R u121 Z2973 121),Z3922⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4079,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1339,(R u78 Z2371 78),Z3333⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1630 u31 31) u64 64),Z2645,Z3620⟩,⟨Z946,(R u37 Z1879 37),(R u63 Z2826 63),Z3824⟩,⟨(R u21 Z1141 21),Z2057,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3982⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4008,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1200,Z2188,(R Z3155 u127 127)⟩,⟨⟨(R u1 Z411 1),Z4105,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1445 u91 91),(R (R Z2432 u79 79) u127 127),Z3467⟩,⟨Z794,(R u101 (R u65 Z1698 65) 101),Z2693,Z3680⟩,⟨Z1017,(R u101 Z1932 101),Z2906,Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4028,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1228,(R u108 Z2259 108),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z4133,(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,Z1515,Z2551,Z3521⟩,⟨(R u85 (R u65 Z873 65) 85),Z1774,Z2764,Z3760⟩,⟨(R u21 Z1053 21),(R u101 Z1985 101),(R u121 Z2934 121),Z3898⟩⟩,⟨⟨⟨Z157,Z4047,Z157,Z157⟩,Z1305,(R u101 Z2322 101),(R Z3314 u127 127)⟩,⟨⟨(R u27 Z528 27),Z4155,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u78 Z1542 78),Z2613,Z3578⟩,⟨Z924,Z1831,Z2797,Z3789⟩,⟨(R u21 Z1083 21),Z2028,(R u121 Z2977 121),Z3927⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4085,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R u78 Z2375 78),Z3339⟩,⟨Z618,Z1643,Z2676,Z3641⟩,⟨Z959,(R u101 Z1892 101),Z2842,Z3828⟩,⟨(R u85 Z1157 85),(R u57 Z2076 57),(R u108 Z3086 108),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4012,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1206,(R (R Z2195 u44 44) u59 59),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4109,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1470 u31 31),Z2450,Z3496⟩,⟨(R u78 Z815 78),Z1724,Z2698,Z3716⟩,⟨Z1028,(R u101 Z1938 101),Z2910,Z3876⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4032,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1232,(R u108 (R u106 Z2263 106) 108),Z3301⟩,⟨⟨(R u106 Z505 106),Z4137,(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1525 u14 14),(R Z2564 u52 52),Z3540⟩,⟨Z896,Z1788,Z2768,Z3764⟩,⟨(R u85 Z1062 85),(R u101 Z1997 101),(R u121 Z2938 121),Z3906⟩⟩,⟨⟨⟨Z161,Z4067,Z161,Z161⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2351 u14 14) u42 42),Z3319⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z4159,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,(R u78 Z1546 78),(R (R Z2619 u52 52) u59 59),Z3603⟩,⟨Z930,(R (R Z1844 u44 44) u52 52),Z2806,Z3811⟩,⟨(R u85 Z1107 85),Z2033,(R u121 Z2981 121),Z3932⟩⟩,⟨⟨⟨Z353,Z4089,Z353,Z353⟩,Z1431,Z2387,Z3388⟩,⟨(R u78 Z722 78),Z1653,Z2680,Z3652⟩,⟨Z981,(R u101 Z1898 101),Z2859,Z3833⟩,⟨(R u85 Z1169 85),(R u121 (R u106 Z2093 106) 121),(R u108 Z3098 108),Z3993⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
