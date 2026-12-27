import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2700077 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105562780467216) (lf 57349) (lf 57349)) (lf 97318121808009) (lf 745551) (lf 68726792429613)) (node (node (lf 92918464454789) (lf 131953610063926) (lf 92918464454789) (lf 92918464454789)) (lf 35737416572945) (lf 123709085573321) (lf 9445818463007429755056)) (node (lf 47832446984199) (lf 864792845495894168) (lf 6376104027) (lf 3293443)) (node (lf 12953329809) (lf 46734143692805) (lf 53332622934096) (lf 3326271))) (node (node (node (lf 10000343173) (lf 116558433779736) (lf 10000343173) (lf 10000343173)) (lf 1433773) (lf 15906513101) (lf 1135037413527748780)) (node (node (lf 11611021453) (lf 126457259802696) (lf 11611021453) (lf 11611021453)) (lf 132504104607917) (lf 8855446076609906966728) (lf 8389615707)) (node (lf 18143619768329) (lf 8389140533) (lf 68725987057741) (lf 3227927)) (node (lf 10773348923201055662084) (lf 1026937276964839556) (lf 1876069) (lf 3293515))) (node (node (node (lf 10134560903) (lf 1867876) (lf 10134560903) (lf 10134560903)) (lf 15906218125) (lf 6375989263) (lf 132507192058031)) (node (node (lf 7674638256168252850316) (lf 139652339056726) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3557187621) (lf 990910679573102740) (lf 69827176546398)) (node (lf 7969714099905612644488) (lf 11732696719620923932726) (lf 15101305037) (lf 3309861)) (node (lf 56628003282983) (lf 118210990497927) (lf 60480052543526) (lf 3162463))) (node (node (node (lf 40133852209157) (lf 105565196386356) (lf 40133852209157) (lf 40133852209157)) (lf 12819226791) (lf 53331750412305) (lf 62129789829200)) (node (lf 10268876933) (lf 104465954168982) (lf 122060220711062) (lf 141304358904033)) (node (lf 120957017735316) (lf 35738356162593) (lf 12913288357382577635406) (lf 3244337)) (node (lf 127005875364007) (lf 40136872591368) (lf 132506789388489) (lf 3309933)))) (node (node (node (node (lf 1106053) (lf 123154966773776) (lf 1106053) (lf 1106053)) (lf 128105521225897) (lf 1794255) (lf 13429788191944442740780)) (node (node (lf 110512261111941) (lf 116561118134336) (lf 110512261111941) (lf 110512261111941)) (lf 91880723694654925561987088) (lf 123709085573265) (lf 811091)) (node (lf 10256777044238822162438) (lf 483379) (lf 8255168603) (lf 3178761)) (node (lf 123705863905425) (lf 55531042021381) (lf 123710025212121) (lf 3260741))) (node (node (node (lf 13221601413) (lf 126454038577176) (lf 13221601413) (lf 13221601413)) (lf 1417261) (lf 13758931085) (lf 62129856897071)) (node (node (lf 1216014783430647814) (lf 117661971955796) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 132503030800529) (lf 5704933395) (lf 13946306041455445753914)) (node (lf 2147688456) (lf 1423205656265441324) (lf 12839492374438441861196) (lf 3195163)) (node (lf 125905692598437) (lf 43435608825863) (lf 59930162274341) (lf 3260753))) (node (node (node (lf 13355835527) (lf 2080894) (lf 13355835527) (lf 13355835527)) (lf 4228259887) (lf 14966989007) (lf 140203773452463)) (node (node (lf 1812127763) (lf 138553498501216) (lf 1812127763) (lf 1812127763)) (lf 1499191) (lf 47834326425623) (lf 141304358887647)) (node (lf 7969822190145161560200) (lf 106115691405495) (lf 16980353229) (lf 3227943)) (node (lf 30239724199943) (lf 127007486173319) (lf 130857454854342) (lf 3293535))) (node (node (node (lf 40134926016521) (lf 123157382692916) (lf 40134926016521) (lf 40134926016521)) (lf 16040452239) (lf 44535388905489) (lf 62129789599792)) (node (lf 117108257235077) (lf 101717107974313) (lf 123709622509769) (lf 141304224686273)) (node (lf 1318945) (lf 141300197744801) (lf 140202833862871) (lf 3227955)) (node (lf 1035927981531652230) (lf 119311039013063) (lf 1080992019110461608) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 138548129792016) (lf 1089541) (lf 1089541)) (lf 8560081976655523119240) (lf 6241787981) (lf 139104396091597)) (node (node (lf 110512261243017) (lf 126456722931776) (lf 110512261243017) (lf 110512261243017)) (lf 106114751783081) (lf 114912724066449) (lf 2072805)) (node (lf 118207768879239) (lf 4228341787) (lf 14967070875) (lf 3326217)) (node (lf 29140078370853) (lf 117111747322053) (lf 9445746397716005191888) (lf 3211591))) (node (node (node (lf 1105927) (lf 1376296) (lf 1105927) (lf 1105927)) (lf 368677) (lf 1695823) (lf 69826438291503)) (node (node (lf 1187857) (lf 131955623329876) (lf 1187857) (lf 1187857)) (lf 3691421747) (lf 12470404365078758055954) (lf 8389501021)) (node (lf 101715631349911) (lf 69823350956091) (lf 139103322218715) (lf 3178785)) (node (lf 99517413499013) (lf 56630687948871) (lf 59380406452260) (lf 3277139))) (node (node (node (lf 1122313) (lf 109962437656616) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 16040714439) (lf 1144046262788341934)) (node (node (lf 10134659219) (lf 138553766936676) (lf 10134659219) (lf 10134659219)) (lf 34088551858214) (lf 47834259308566) (lf 140754603065566)) (node (lf 12550627475) (lf 140200686117039) (lf 69825498701915) (lf 3162411)) (node (lf 10847144907794660253702) (lf 1035945575462789254) (lf 1071984270166769830) (lf 3195235))) (node (node (node (lf 79791760605864921497911300) (lf 139650057355316) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62125695688745) (lf 62128917192777) (lf 132507192107185)) (node (lf 7822230218758660702340) (lf 101717107875993) (lf 123709622493337) (lf 1157564759124345024)) (node (lf 53330676293649) (lf 1153027620231053472) (lf 1008928926708973774) (lf 3195197)) (node (lf 26940786663433) (lf 8560262142083443769540) (lf 1941613) (lf 3187075)))) (node (node (node (node (lf 4630618117) (lf 98966247473176) (lf 4630618117) (lf 4630618117)) (lf 385069) (lf 7315628109) (lf 139104127590573)) (node (node (lf 1207006484530069517) (lf 116561655005256) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 106114751766697) (lf 132506252353737) (lf 1876149)) (node (lf 819738705199775878) (lf 4362559541) (lf 68725987057755) (lf 3293453)) (node (lf 55528894308389) (lf 125907571875973) (lf 9445746397715736690848) (lf 3162443))) (node (node (node (lf 2617434119) (lf 1638472) (lf 2617434119) (lf 2617434119)) (lf 11879686309) (lf 6375989319) (lf 13503584177088541343790)) (node (node (lf 2951695233922430500872) (lf 125358687682646) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 3691405331) (lf 6174711890) (lf 69827243663455)) (node (lf 101715094446217) (lf 69823216705591) (lf 123709890928845) (lf 3326241)) (node (lf 1026919682631049348) (lf 12027736550504854511622) (lf 61029808365607) (lf 3244381))) (node (node (node (lf 40134925950983) (lf 126455112319016) (lf 40134925950983) (lf 40134925950983)) (lf 11879702695) (lf 1712209) (lf 1974385)) (node (node (lf 99516071190675) (lf 139653412798566) (lf 99516071190675) (lf 99516071190675)) (lf 105015777091735) (lf 122060287959238) (lf 140203706269886)) (node (lf 10805797013) (lf 1144019871287689390) (lf 69825364451415) (lf 3309867)) (node (lf 100616656707719) (lf 44535120453641) (lf 128108608659625) (lf 3178861))) (node (node (node (lf 92919001325703) (lf 117659958689846) (lf 92919001325703) (lf 92919001325703)) (lf 35737416605737) (lf 101553310987325458780586000) (lf 9445818464107210014896)) (node (lf 30238247673863) (lf 106115288604825) (lf 1008925627905638552) (lf 3195139)) (node (lf 1297089473536073744) (lf 46734412161093) (lf 53332690051153) (lf 3326269)) (node (lf 22542538801160) (lf 8560262142083443769480) (lf 68727060930637) (lf 3342715))))) (node (node (node (node (node (lf 155653) (lf 109960827043856) (lf 155653) (lf 155653)) (lf 128104984289445) (lf 181425459019852) (lf 13429788193594314358828)) (node (node (lf 110510650499205) (lf 138550679928886) (lf 110510650499205) (lf 110510650499205)) (lf 62126769446953) (lf 132505178595529) (lf 1007715)) (node (lf 10256632912558071889926) (lf 864792845361676440) (lf 6241869907) (lf 3318163)) (node (lf 15100813457) (lf 55530236715013) (lf 53332622934048) (lf 3350935))) (node (node (node (lf 11074084997) (lf 117657945423896) (lf 11074084997) (lf 11074084997)) (lf 1532077) (lf 14027432077) (lf 1957999)) (node (node (lf 13758505101) (lf 131954818023496) (lf 13758505101) (lf 13758505101)) (lf 132503030833297) (lf 8855378520966094717072) (lf 8389615675)) (node (lf 2147688470) (lf 8389140525) (lf 68725718556749) (lf 3277079)) (node (lf 10773348927599370608644) (lf 1630279) (lf 59930162520133) (lf 3342667))) (node (node (node (lf 11208302727) (lf 1884262) (lf 11208302727) (lf 11208302727)) (lf 1062946280693858444) (lf 7449731087) (lf 140203907735759)) (node (node (lf 7674638256168252850312) (lf 125359358771296) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3557179428) (lf 1761367) (lf 69827176546366)) (node (lf 7969822190145161576596) (lf 11732696719620923932718) (lf 16980386013) (lf 3326245)) (node (lf 30239321546759) (lf 127007083520135) (lf 56631426072614) (lf 3211615))) (node (node (node (lf 40134925950981) (lf 109963242962996) (lf 40134925950981) (lf 40134925950981)) (lf 11745419407) (lf 62127843434513) (lf 62129789829168)) (node (lf 12147957909) (lf 101167352037526) (lf 123709622509781) (lf 141304358904001)) (node (lf 120957017735308) (lf 4362477601) (lf 123710025195735) (lf 3260721)) (node (lf 127005875298439) (lf 43985364631560) (lf 132506789388457) (lf 3342701)))) (node (node (node (node (lf 1204357) (lf 125353990062096) (lf 1204357) (lf 1204357)) (lf 128105521160329) (lf 14631420108) (lf 139104396091621)) (node (node (lf 92919001391241) (lf 117660629778496) (lf 92919001391241) (lf 92919001391241)) (lf 91882494649641645491191848) (lf 132505178595473) (lf 811059)) (node (lf 100615582834835) (lf 483355) (lf 4501428942933745877018) (lf 3211529)) (node (lf 123708011454617) (lf 11953868503918762827780) (lf 123710025212065) (lf 3293509))) (node (node (node (lf 11074183301) (lf 131951596797976) (lf 11074183301) (lf 11074183301)) (lf 3288703013) (lf 15906611405) (lf 69826572574799)) (node (node (lf 96216999387271) (lf 123159530176596) (lf 96216999387271) (lf 96216999387271)) (lf 132504104607889) (lf 6107619411) (lf 2072701)) (node (lf 88520954929301) (lf 1423205655862738988) (lf 12839492372788973043788) (lf 3277083)) (node (lf 99517145063557) (lf 56630687899719) (lf 59380406698052) (lf 3293521))) (node (node (node (lf 11208417415) (lf 98967321215016) (lf 11208417415) (lf 11208417415)) (lf 7449485359) (lf 16040730831) (lf 131407143362735)) (node (node (lf 3422740499) (lf 139653010145376) (lf 3422740499) (lf 3422740499)) (lf 34638307680279) (lf 52232641372183) (lf 141304358887615)) (node (lf 1269787) (lf 140200686117051) (lf 9298167940976811344076) (lf 3260711)) (node (lf 56628540203047) (lf 127008023044231) (lf 130857454854310) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 125356405981236) (lf 40134926082057) (lf 40134926082057)) (lf 1450033) (lf 62128917192781) (lf 62129655382064)) (node (lf 12147925125) (lf 101717107974297) (lf 123709622509721) (lf 141304224555201)) (node (lf 35736342700049) (lf 869299194036617376) (lf 140202833862863) (lf 3309875)) (node (lf 1384489) (lf 114912455614601) (lf 1049465172316979368) (lf 3309935)))) (node (node (node (node (lf 2483101701) (lf 139647641436176) (lf 2483101701) (lf 2483101701)) (lf 8560118005452542083208) (lf 7315529805) (lf 139104396091565)) (node (node (lf 7379454313395251101828) (lf 131954281152576) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132503030849705) (lf 132506252353741) (lf 2072789)) (node (lf 118209782161559) (lf 8254906427) (lf 122060556427418) (lf 3178765)) (node (lf 24741763391493) (lf 125907840344261) (lf 8302034753247350751392) (lf 3227975))) (node (node (node (lf 1543577607) (lf 1474612) (lf 1543577607) (lf 1543577607)) (lf 7315234853) (lf 5436465223) (lf 61029808201775)) (node (node (lf 26940249612297) (lf 138552693194836) (lf 26940249612297) (lf 26940249612297)) (lf 3959857203) (lf 1744981) (lf 68727664902236)) (node (lf 119307280507017) (lf 35738356211759) (lf 15101305051) (lf 3211553)) (node (lf 125906229502117) (lf 56630687883271) (lf 1062977070777794724) (lf 3293523))) (node (node (node (lf 40133315338247) (lf 117659019165736) (lf 40133315338247) (lf 40133315338247)) (lf 4228243471) (lf 13893165199) (lf 1080995317645164718)) (node (node (lf 10403111059) (lf 139653278580836) (lf 10403111059) (lf 10403111059)) (lf 34088551858198) (lf 51682885550102) (lf 140754603065534)) (node (lf 14698111123) (lf 140200551866551) (lf 53332690001999) (lf 3195179)) (node (lf 10847144912192706764806) (lf 1646665) (lf 130857387475110) (lf 3228003))) (node (node (node (lf 84122371432583) (lf 105565330604086) (lf 84122371432583) (lf 84122371432583)) (lf 35737416622097) (lf 53331750363153) (lf 132507192074449)) (node (lf 1237015) (lf 106115288703145) (lf 119311307448473) (lf 1157563658807279808)) (node (lf 1297071879269580816) (lf 9445602264933327044768) (lf 1144037465621479630) (lf 3244349)) (node (lf 26940786647049) (lf 7969930299079227113608) (lf 68727060930661) (lf 3219847)))) (node (node (node (node (lf 4630814725) (lf 100065759117336) (lf 4630814725) (lf 4630814725)) (lf 483373) (lf 3984911095072614285324) (lf 130307497500845)) (node (node (lf 1207006484530044932) (lf 117661166649416) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 97318390276241) (lf 123709085524113) (lf 1745077)) (node (lf 963853893275631750) (lf 8389140539) (lf 68725718605909) (lf 3293455)) (node (lf 55528088969221) (lf 117111747289221) (lf 9445746396616225063072) (lf 3195211))) (node (node (node (lf 4764917767) (lf 1736788) (lf 4764917767) (lf 4764917767)) (lf 15906250925) (lf 7449731143) (lf 13503584176538181550126)) (node (node (lf 2951695242168969052172) (lf 126458199326806) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 3959840787) (lf 5704925252) (lf 69827243663423)) (node (lf 119307280490633) (lf 69823216672815) (lf 139103322218709) (lf 3178789)) (node (lf 1368103) (lf 118211393167559) (lf 56631493189671) (lf 3277149))) (node (node (node (lf 13745036271621) (lf 131952670539816) (lf 13745036271621) (lf 13745036271621)) (lf 12819243183) (lf 53331750412361) (lf 62129856946257)) (node (node (lf 117108257235091) (lf 138554572243056) (lf 117108257235091) (lf 117108257235091)) (lf 101717107859607) (lf 999917878962077846) (lf 141304359002353)) (node (lf 14832378011) (lf 1581121) (lf 69825364418639) (lf 3326251)) (node (lf 127005875314855) (lf 44535120437257) (lf 132506789404873) (lf 3195245))) (node (node (node (lf 110511187370119) (lf 123157516910646) (lf 110511187370119) (lf 110511187370119)) (lf 26941055115281) (lf 101553901283135817486237712) (lf 8892402629997261095088)) (node (lf 47830433718279) (lf 864792845495992488) (lf 977398781112287384) (lf 3227907)) (node (lf 10805780625) (lf 55530505183301) (lf 53332690051105) (lf 3162431)) (node (lf 26391030841352) (lf 8560262142083443753096) (lf 68727060930605) (lf 83572547584016))))) (node (node (node (node (node (lf 155655) (lf 116557896908816) (lf 155655) (lf 155655)) (lf 101716168319113) (lf 1695949) (lf 13429734148748914294828)) (node (node (lf 92919001325701) (lf 139650191573046) (lf 92919001325701) (lf 92919001325701)) (lf 62125695639569) (lf 114912858284177) (lf 1007699)) (node (lf 10256777027746147745798) (lf 1531963) (lf 8255152219) (lf 3326211)) (node (lf 15101075617) (lf 55531042086981) (lf 53332622835744) (lf 3178821))) (node (node (node (lf 13221568645) (lf 123155503644696) (lf 13221568645) (lf 13221568645)) (lf 1532079) (lf 14832738501) (lf 69826572574823)) (node (node (lf 112711552868493) (lf 138551887888456) (lf 112711552868493) (lf 112711552868493)) (lf 106114751733905) (lf 5839167571) (lf 8523833435)) (node (lf 1677901832) (lf 8389042221) (lf 12839366271999406669900) (lf 3293463)) (node (lf 99517413531813) (lf 47834058006599) (lf 59930162520101) (lf 3178833))) (node (node (node (lf 13355786375) (lf 1966192) (lf 13355786375) (lf 13355786375)) (lf 1433647) (lf 4058707078566841466894) (lf 140203907735727)) (node (node (lf 7674638256168252833928) (lf 126458870415456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12416622741) (lf 52232641470535) (lf 69827176415294)) (node (lf 7969822186296669536392) (lf 11732696719620923899950) (lf 14832804045) (lf 3162407)) (node (lf 56628540153895) (lf 127008023109831) (lf 60480052314150) (lf 3244383))) (node (node (node (lf 22541666230281) (lf 116560312827956) (lf 22541666230281) (lf 22541666230281)) (lf 16040452263) (lf 53331750395977) (lf 508967238280806448)) (node (lf 14295441557) (lf 104465886920854) (lf 119311441764553) (lf 141304358772929)) (node (lf 120956615032972) (lf 35738289045536) (lf 140202833862875) (lf 3309873)) (node (lf 819750800968704134) (lf 43985364615176) (lf 128108474212521) (lf 3162479)))) (node (node (node (node (lf 1204359) (lf 126453501706256) (lf 1204359) (lf 1204359)) (lf 6789194545579406164104) (lf 1679437) (lf 132507057823949)) (node (node (lf 110511187435657) (lf 123158187999296) (lf 110511187435657) (lf 110511187435657)) (lf 91882494582086001678942224) (lf 123709085556937) (lf 679987)) (node (lf 118207768879251) (lf 1007675) (lf 14967087323) (lf 3227913)) (node (lf 123708011454609) (lf 11953940561512800755716) (lf 141302345474265) (lf 3342661))) (node (node (node (lf 13221666949) (lf 138548666662936) (lf 13221666949) (lf 13221666949)) (lf 401453) (lf 15906480269) (lf 69826572574767)) (node (node (lf 113809185431687) (lf 125358553464916) (lf 113809185431687) (lf 113809185431687)) (lf 8855301943827497320616) (lf 5839151123) (lf 68727732019293)) (node (lf 101715094462613) (lf 1564735) (lf 12839492374438441812044) (lf 3293467)) (node (lf 125906229469349) (lf 47833655336967) (lf 59380406698020) (lf 3162451))) (node (node (node (lf 13355901063) (lf 100066832859176) (lf 13355901063) (lf 13355901063)) (lf 4228243495) (lf 14027448463) (lf 140203773255855)) (node (node (lf 5570224147) (lf 126459138850916) (lf 5570224147) (lf 5570224147)) (lf 30239992635415) (lf 51682885648454) (lf 141304358756543)) (node (lf 155035032051730) (lf 106115691372719) (lf 1826911) (lf 3309863)) (node (lf 56628540137479) (lf 963883583378350214) (lf 1071984270166769830) (lf 3342687))) (node (node (node (lf 79790579942186610048679940) (lf 131953475846196) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 35737416622121) (lf 53331750395921) (lf 132507192107241)) (node (lf 14295408773) (lf 106115288719529) (lf 119311441666201) (lf 141303419248833)) (node (lf 53328528744465) (lf 1153027620231119024) (lf 140202699612375) (lf 3326259)) (node (lf 26940786663461) (lf 119310502125705) (lf 1080992019110232232) (lf 3342703)))) (node (node (node (node (lf 4630585349) (lf 1245208) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034123400) (lf 6241755205) (lf 132507057627309)) (node (node (lf 7379454317793297612932) (lf 138551351017536) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 106114751783057) (lf 123709085556881) (lf 2072757)) (node (lf 118209782145171) (lf 12819325083) (lf 1810525) (lf 3195149)) (node (lf 55528357437477) (lf 112713432342661) (lf 9445746397716005191840) (lf 3293511))) (node (node (node (lf 2617319431) (lf 1490998) (lf 2617319431) (lf 2617319431)) (lf 368653) (lf 6376005711) (lf 69826438094895)) (node (node (lf 44533509529617) (lf 139652204838996) (lf 44533509529617) (lf 44533509529617)) (lf 3557187603) (lf 51132995625029) (lf 140754468831452)) (node (lf 88520954912905) (lf 69823350956087) (lf 14832853205) (lf 3244321)) (node (lf 810742502202318980) (lf 12027664488512367419398) (lf 1892455) (lf 3342675))) (node (node (node (lf 22541666164743) (lf 123156577386536) (lf 22541666164743) (lf 22541666164743)) (lf 7449600047) (lf 16040845519) (lf 1144046262788145326)) (node (node (lf 84672462880915) (lf 131956831289446) (lf 84672462880915) (lf 84672462880915)) (lf 30239925518358) (lf 122610110881991) (lf 140754602934462)) (node (lf 14698373275) (lf 140200551833775) (lf 69825498701911) (lf 3244331)) (node (lf 10847144912193109417990) (lf 44535120453701) (lf 132506789404901) (lf 3309923))) (node (node (node (lf 92918464454791) (lf 109963377180726) (lf 92918464454791) (lf 92918464454791)) (lf 62126769446959) (lf 62127843385361) (lf 132507057856721)) (node (lf 30238247673875) (lf 106115288703129) (lf 123709622395033) (lf 3162371)) (node (lf 1297089471455625232) (lf 1153027619828400288) (lf 1144036915530088654) (lf 3277117)) (node (lf 26391030841380) (lf 8560226109437932765320) (lf 62129722662989) (lf 3277179)))) (node (node (node (node (lf 306264566675865605) (lf 105563317338136) (lf 306264566675865605) (lf 306264566675865605)) (lf 483375) (lf 14027432133) (lf 139104127393965)) (node (node (lf 9731940485) (lf 123158724870216) (lf 9731940485) (lf 9731940485)) (lf 132503030833321) (lf 132505178546321) (lf 138553767657652)) (node (lf 963870385950048390) (lf 8389091381) (lf 53332555767885) (lf 3162391)) (node (lf 55528894275589) (lf 954875284611965060) (lf 6913040483) (lf 3244363))) (node (node (node (lf 4765048839) (lf 1753174) (lf 4765048839) (lf 4765048839)) (lf 11611185293) (lf 5302181903) (lf 140203907735783)) (node (node (lf 6493974569610265067656) (lf 131955757547606) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11289668611578937106450) (lf 6174711876) (lf 69827243532351)) (node (lf 119307817394313) (lf 11732417495893935570990) (lf 15101305045) (lf 3195173)) (node (lf 30239724216359) (lf 127007486189767) (lf 61029808136231) (lf 3293533))) (node (node (node (lf 40133315338245) (lf 138549740404776) (lf 40133315338245) (lf 40133315338245)) (lf 11879702671) (lf 62127843434569) (lf 62129856946225)) (node (node (lf 12147925139) (lf 139654083887216) (lf 12147925139) (lf 12147925139)) (lf 855785096552431766) (lf 122060287959190) (lf 141304359002337)) (node (lf 14832279693) (lf 4362592305) (lf 12913153249393756520526) (lf 3178801)) (node (lf 127004935774343) (lf 43985364631620) (lf 132506789404841) (lf 3244397))) (node (node (node (lf 110512261111943) (lf 125356540198966) (lf 110512261111943) (lf 110512261111943)) (lf 62125695672361) (lf 101553901350691461298487312) (lf 9445818464107209818288)) (node (lf 47832447000599) (lf 864792845495992472) (lf 1008925627771322520) (lf 3252619)) (node (lf 12953329817) (lf 42336097181701) (lf 53332689952801) (lf 3211583)) (node (lf 26391030824968) (lf 647245) (lf 62129722466349) (lf 1179664))))) (node (node (node (node (node (lf 141838207991812) (lf 117657408552976) (lf 141838207991812) (lf 141838207991812)) (lf 101716705222793) (lf 1794253) (lf 13429788193594314162220)) (node (node (lf 110511187370117) (lf 109964048269376) (lf 110511187370117) (lf 110511187370117)) (lf 62126769446929) (lf 132506252353743) (lf 1007667)) (node (lf 10256777044238889312262) (lf 516155) (lf 6376087635) (lf 3350935)) (node (lf 106113677861009) (lf 46734412128261) (lf 53332488618016) (lf 3227973))) (node (node (node (lf 11074117765) (lf 125354526933016) (lf 11074117765) (lf 11074117765)) (lf 12483674284) (lf 15906480325) (lf 62129856897103)) (node (node (lf 13758472325) (lf 139651399532616) (lf 13758472325) (lf 13758472325)) (lf 132504104607913) (lf 6107603027) (lf 8523833403)) (node (lf 17593863946248) (lf 1423172670513905708) (lf 12839492374438441861204) (lf 3326231)) (node (lf 95119098552453) (lf 56630151028807) (lf 55531981545509) (lf 3211601))) (node (node (node (lf 11208351879) (lf 2064508) (lf 11208351879) (lf 11208351879)) (lf 3288719399) (lf 14027448519) (lf 140203773452495)) (node (node (lf 1204243) (lf 131956428636256) (lf 1204243) (lf 1204243)) (lf 101167217803412) (lf 52232641470487) (lf 69826371108926)) (node (lf 7969822190145161576584) (lf 11732696719070832541742) (lf 16980353237) (lf 3211559)) (node (lf 56627600613383) (lf 118211393151111) (lf 131407143297191) (lf 3277151))) (node (node (node (lf 40133852274697) (lf 117659824472116) (lf 40133852274697) (lf 40133852274697)) (lf 16040583343) (lf 62127843418185) (lf 508967238280806448)) (node (lf 99516071190661) (lf 106115288719541) (lf 119311441764505) (lf 141304224686305)) (node (lf 120957017686156) (lf 106115691389089) (lf 123710025162959) (lf 3326257)) (node (lf 1035923583082487942) (lf 114912455614661) (lf 132506789159081) (lf 3211631)))) (node (node (node (node (lf 9798992004) (lf 131951059927056) (lf 9798992004) (lf 9798992004)) (lf 8560118009301034123428) (lf 5436448837) (lf 132507057823917)) (node (node (lf 110512261177481) (lf 125357211287616) (lf 110512261177481) (lf 110512261177481)) (lf 91882494649641645491191824) (lf 132505178579145) (lf 67076786634802)) (node (lf 100615582834823) (lf 4228341811) (lf 14832853147) (lf 3293449)) (node (lf 1351717) (lf 11953940565911115702276) (lf 141302345441489) (lf 3162439))) (node (node (node (lf 7231862348606289805445) (lf 139648178307096) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315267629) (lf 8707854109071898083468) (lf 69826438291535)) (node (node (lf 113261375774854) (lf 126458065109076) (lf 113261375774854) (lf 113261375774854)) (lf 8855234388183685070992) (lf 6107586579) (lf 8389615709)) (node (lf 119307280507029) (lf 35738356244535) (lf 123709890978005) (lf 3326235)) (node (lf 125905424130181) (lf 56629748359175) (lf 55531914428452) (lf 3227987))) (node (node (node (lf 13356032135) (lf 105564391079976) (lf 13356032135) (lf 13356032135)) (lf 3154436111) (lf 14966972615) (lf 1144046262788341966)) (node (node (lf 369322658980085779) (lf 131956697071716) (lf 369322658980085779) (lf 369322658980085779)) (lf 34638307581975) (lf 51682885648406) (lf 140203773386943)) (node (lf 155037179789339) (lf 140200686117047) (lf 53332690034775) (lf 3326247)) (node (lf 10846928735012546469894) (lf 1035941177416278150) (lf 127558852591782) (lf 3162467))) (node (node (node (lf 79791760533807327459983364) (lf 138550545711156) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 26941189333009) (lf 62127843418129) (lf 132507192107217)) (node (lf 14295670933) (lf 106115288719513) (lf 123709622493385) (lf 1157564759124345056)) (node (lf 53330676293657) (lf 1153027620231119008) (lf 140202699579599) (lf 3178813)) (node (lf 22542605918217) (lf 128106595147913) (lf 1080992018976014504) (lf 3252619)))) (node (node (node (node (lf 2483134469) (lf 92369177608216) (lf 2483134469) (lf 2483134469)) (lf 8560118009301034107016) (lf 7315497029) (lf 139104127590605)) (node (node (lf 1206988890464952324) (lf 139650862661696) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 132504104607919) (lf 132505178579089) (lf 1876181)) (node (lf 118209782145159) (lf 12752216218) (lf 53332555817045) (lf 3244301)) (node (lf 29139809902597) (lf 117111478853765) (lf 9445746397716005126304) (lf 3342663))) (node (node (node (lf 4764803079) (lf 1572928) (lf 4764803079) (lf 4764803079)) (lf 892973) (lf 7449747535) (lf 13503521126143398363182)) (node (node (lf 2951623176328392572936) (lf 123159664394326) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 3959873587) (lf 50583239802948) (lf 2089087)) (node (lf 101715631349909) (lf 69823350956079) (lf 16980353243) (lf 3293473)) (node (lf 1026915284316102788) (lf 12027736546106405347334) (lf 61029808365639) (lf 3178845))) (node (node (node (lf 40133852209159) (lf 125355600674856) (lf 40133852209159) (lf 40133852209159)) (lf 4058562945784431820814) (lf 16040714383) (lf 1144045712428351662)) (node (node (lf 10268876947) (lf 138553901154406) (lf 10268876947) (lf 10268876947)) (lf 34088551759894) (lf 122609976533143) (lf 1153061708313116862)) (node (lf 119859250946194) (lf 864796144299327662) (lf 69825498701903) (lf 3260715)) (node (lf 100617059377319) (lf 40136939708425) (lf 128108608659657) (lf 3342691))) (node (node (node (lf 110510650499207) (lf 116560447045686) (lf 110510650499207) (lf 110510650499207)) (lf 62125695688721) (lf 62128917192721) (lf 9445818464107210014928)) (node (lf 47830433718291) (lf 101716973658265) (lf 1008925627905638600) (lf 3187075)) (node (lf 1297089473536073752) (lf 1613893) (lf 1843297) (lf 3309885)) (node (lf 216195324652584968) (lf 8560262138234951729288) (lf 62129722662957) (lf 3309947)))) (node (node (node (node (lf 9463472261) (lf 109961363914776) (lf 9463472261) (lf 9463472261)) (lf 163831125229612) (lf 14832771277) (lf 1080994217999302828)) (node (node (lf 95117487743109) (lf 125357748158536) (lf 95117487743109) (lf 95117487743109)) (lf 106114751766673) (lf 132506252353681) (lf 8523849851)) (node (lf 1253401) (lf 4362510381) (lf 68725987057749) (lf 3211543)) (node (lf 10773132750418941878276) (lf 1026932878649892996) (lf 194620404039779) (lf 3260747))) (node (node (node (lf 9597689991) (lf 1835104) (lf 9597689991) (lf 9597689991)) (lf 15906218149) (lf 7449862223) (lf 132507192058063)) (node (node (lf 7674566190327676371080) (lf 138552827412566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1482805) (lf 121510330671253) (lf 69826438225983)) (node (lf 6789122479188201341064) (lf 96114251527134608856891438) (lf 139103322218701) (lf 3227941)) (node (lf 25841275035655) (lf 127008023060679) (lf 60480052543558) (lf 3342685))) (node (node (node (lf 22541666164741) (lf 100067638165556) (lf 22541666164741) (lf 22541666164741)) (lf 16040468655) (lf 62128917192783) (lf 62129722499121)) (node (node (lf 14295408787) (lf 139654889193596) (lf 14295408787) (lf 14295408787)) (lf 104465954168998) (lf 118761685827734) (lf 141304359002305)) (node (lf 87971266199692) (lf 4362592289) (lf 12913288357932669026382) (lf 3211569)) (node (lf 100617059360903) (lf 360328107062231048) (lf 128108608430249) (lf 3260781))) (node (node (node (lf 84122371432581) (lf 126456051843126) (lf 84122371432581) (lf 84122371432581)) (lf 62126769446957) (lf 101553901350691461298454544) (lf 9445818464106941382832)) (node (lf 47832446984211) (lf 833265998702641304) (lf 1794139) (lf 3260675)) (node (lf 15100813465) (lf 55531042054213) (lf 53332555735073) (lf 3277119)) (node (lf 97318121824421) (lf 745549) (lf 68726792429645) (lf 100065222246416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1332470c3ab0999 0xb1a471c3b10aa6 0xb1a472c0eb0362 0x1b12473c0eb0356) (w 0x129426748e98d3e 0x23b611e815e91d7 0x23be3598685096d 0x23c61a58351044d)) (q (w 0x1362479c6850d89 0x1a2c16a48f58ade 0xeac26948f78b86 0x10a4212816491f3) (w 0x15402f800691f7 0xcec0de82d091fb 0x1cec3aa81a1043e 0x1bd437d86f70dfa))) (q (q (w 0x189436148ff800e 0x240e34382d29203 0xb4a482c68d099d 0x129425c49078562) (w 0x159c1dd84da9213 0x1d2e3f4874a9217 0x22c4459860b1159 0xbdc17a884e915b)) (q (w 0x243e2ce85be921b 0x1f7a488c7f30f35 0x62c41f47df8fd2 0x245637285949227) (w 0x245e44e84ed116d 0x245c27584f51135 0x246631e86d2922f 0x223a48dc6890b5d)))) (q (q (q (w 0x247642788870bca 0x222248fc5e5104d 0x21ca490c88709e6 0x2132491c84f05e2) (w 0x248e49182ef05f2 0x206c40b82ed1039 0xefc2e749259246 0x24a61df84de924f)) (q (w 0xb0a495c69f0d81 0x1a14360492d8562 0x2072498c4cd125f 0x24ce486881705e6) (w 0x24d644384f51119 0x24de45384f51195 0x24e641c84f5107d 0x1b1249dc69f0d85))) (q (q (w 0x1fcc394493d866a 0x24fe0be88368e53 0x1c7c0824941828e 0x251614c82269287) (w 0x20dc4a3c2f91061 0x252e009892c9293 0x2536129824f05a1 0xdd24a7c3910981)) (q (w 0x12642cd4951854e 0x2556196836492a7 0x1c924abc60b0d69 0x1a4c45647038e06) (w 0xbe442547258d6a 0x2192456c90d10c2 0x1e82486c6950d26 0x87c20187590f96))))) (q (q (q (q (w 0x256e322822692b3 0x24c24aec1d905c5 0xdb221ec43d0886 0xf040074931854e) (w 0x25860d282c692bf 0x1d6e10f87070eb5 0x12ea4b1c1d905b9 0x1a2c2d74965894a)) (q (w 0x1c863f7872092cf 0x212e42582f110bd 0x212c17b82eb1099 0xfdc20e83f89097) (w 0x1c9e383872692d3 0x1ad24b5c239044d 0x25be2a4896d8c22 0xe442a280df0981))) (q (q (w 0x25ce19a836492e3 0x89a4bac5110ae5 0x17cc413497786a6 0x25ee28f882c92f3) (w 0x16ba4bec2a7042d 0x5f4446497f8b3a 0x5fc41f498182fe 0x26162f886b49307)) (q (w 0x16424c3c6a50d89 0x1a3425d49898a7e 0x1d663ac821e9317 0x102a4c6c6250d8d) (w 0x166c227850d084a 0x54c289498f8b32 0xa640d2821682a7 0x5f407181489323)))) (q (q (q (w 0x2656086800e9327 0x266641e89978222 0x266e087810b001d 0x253a4cec17d06e9) (w 0x2340a0499f8a8a 0x268e04e80bc9343 0x5224d2c33505a1 0x24443f349a781c2)) (q (w 0x1fea4d4c6370806 0x1fbc37d49ab80d2 0x26be0038755135b 0x100c00389ad0f39) (w 0x26c63f7879c935b 0xb424d9c5550999 0x28c05f49b58562 0x26e60cc85ae936f))) (q (q (w 0x16aa382c7070e09 0x26ee25b87078d12 0x13324dec19903e9 0x1a7c35949bf894a) (w 0x270e19a89b49383 0xdba4e2c6890975 0xdfc44349c78692 0x17cc44049c9911e)) (q (w 0x11c42c349cb90fa 0x111c30a840a939b 0x19da4e7c67f0cf2 0x18844e8c67f0476) (w 0x3f426949d38cee 0x275e23b858493ab 0x12e24ecc37f096d 0x1bec00349db8d0a)))))) (q (q (q (q (q (w 0x1a3425c49dd8dfa 0x17cc45149df8586 0x1ac1f049e1913e 0x218c1bf886a93c7) (w 0x27963ad87ec90c7 0x21d24f3c0f30245 0x1aca4f4c87d06fe 0x11c41f149eb882e)) (q (w 0x87a4f7c06b13db 0x11cc2c349af935e 0x27ce23883dc93e3 0xb423aac755043d) (w 0x1a1435949f58d16 0x1a0c2d549f78972 0x27ee0b4812893f3 0xf723cec79d0805))) (q (q (w 0xa0c4de49fd86fe 0x28064c582c293ff 0x280e23884771005 0x23f2502c09d02cd) (w 0x1b1237dc6fd0df6 0x1bd400346fd8d0e 0x3cc26946f58dee 0x23f62a685828def)) (q (w 0x2792503c0f9024d 0x1b1412a86370662 0xac416a4a098d82 0x134434682d49417) (w 0x283e2f986b2941b 0x312508c19903f1 0x302509c0a10536 0xa8c0604a158142)))) (q (q (q (w 0x28660358a10942f 0x286e43981db109d 0xd6250ec07f017d 0x24443e14a1f82a2) (w 0x28862b089118806 0x52250ec09d1439 0x3cc2684a238122 0x289e34585ac944b)) (q (w 0x108433c4a298586 0x98c0574a2b8cfe 0x28be03581fa945b 0x1344518c6890b7d) (w 0xdd414f88f09467 0x11d41f14a3586de 0x28e631286c0946f 0x28ee1a4834d044d))) (q (q (w 0x136251ec56709b1 0x45426f4a3f8ac6 0x290e2b486d49483 0x1944014a45869e) (w 0x272425d4a4780d6 0x292e2ce85c09493 0xb8a526c18506e9 0xb1a527c04d009e)) (q (w 0x114432a4a51831e 0x18bc318895894a7 0x295e34485c294ab 0x51a52cc26103cd) (w 0x293c52c4a5b8086 0x44c26f82e305c2 0xa5c4e3822694b3 0x16fa4e3c3750542))))) (q (q (q (q (w 0x12342cd4a5d8d06 0x1662530c53f14bf 0x159c2cc4a63890e 0x14cc2ca4a65890e) (w 0x21c4d34a678ac6 0x29ae1d185d294d3 0xcb44744a6d8c46 0x29c62f985b094df)) (q (w 0x50a539c0f305c5 0xf9253ac1470042 0x9641b94a7788ea 0x29ee0f082de94f3) (w 0x29f62ce83ab0b85 0x89a53fca5709a1 0xd3c16f4a818692 0x2a1627184dc9507))) (q (q (w 0x2a1e0108023058d 0x22ba522c6e51489 0x1342544c8b10c4a 0x96c4b54a8b8756) (w 0x25ae02285ce84b7 0x17b2546c6251255 0x10842cd4a8f8ba6 0x1c1638280069523)) (q (w 0xf92549c56309b5 0x11d43354a9580d2 0xd3453c82de952f 0x2a660f182e294f3) (w 0x171254dc49b0185 0xd544bb4a9d8756 0xb8413082e292ef 0x2a861e183f8953f)))) (q (q (q (w 0xb72551c56909b9 0x1b1c552c1bb065a 0x2aa63128662954f 0x203a555c6230db1) (w 0xb72556c2830502 0x25dc1704aaf84b2 0x2ace2ce85c29563 0x236a55ac34f05c1)) (q (w 0xfe255bc811050a 0x2f255cc4990bb6 0x200a55dc043008e 0x202a55ec8a3050a) (w 0xdca55fc8cf050a 0x224a557c34d155e 0x2ae2560c801050a 0x26c43c343c38786))) (q (q (w 0x2ae61c689b18806 0xdd2561c5f30bf2 0xdfc4684ac58542 0x8f40db4ac7914a) (w 0x11c51641b7804e 0x242e274890a945b 0x264a564c2e71569 0xbcc4c8499385ea)) (q (w 0x28760bd8a1c9323 0x10f2392c6ab0e49 0x1c04003443d8ab6 0x1be637c80068e03) (w 0x87a003c6ff000d 0x1d4c10f46ff8ea2 0x87e3ab821e8ea3 0xaf23a9c7690579))))))) (q (q (q (q (q (q (w 0x1db415e47578ed6 0x1da63cc8402857b 0x100a3b5c79b0805 0x1e84201476d8f3e) (w 0x100e3d184028f33 0x12c23cdc7b30961 0x1ec4258479f8f5e 0x1e8e3da84b08f43)) (q (w 0x167a258c7ad0961 0x1f5c2cf47ad8fa6 0x1ec63e8859e8f5f 0x167a3d9c7d50b3d) (w 0x1fd4354459f8f9e 0x1f3e3fc86a88f6b 0x1dea354c7f70d51 0x1fc438e477b8fe2))) (q (q (w 0x1d163f887448e3b 0x1f023c7c7f10f1d 0x1fc43f247c18fe2 0x1bfe3f886fe8fa3) (w 0x12c23b4c7f10ed1 0x1fc42cf44b18fe2 0x1c563f987148b3f 0x1dc239ec7f30e79)) (q (w 0x1fcc3ed47718fe6 0x1be63f986f88fa7 0x1daa3a8c7f30ea1 0x1fcc3d8476b8fe6) (w 0x1c363f7870c8f63 0x1d2239fc7ef0e7d 0x1fbc3c347498fde 0x1e4e3f787928f0f)))) (q (q (q (w 0x1e7a3a9c7ef0ea5 0x1fbc3d6479f8fde 0x1e263f487888f5b 0x1ea23b1c7e90ec5) (w 0x1fa400347a98fd2 0x87e3f4821e800f 0x1c3a3b6c7e90ed9 0x1f2c38c470f8f96)) (q (w 0x1c6e3e5871a8e33 0x1cda396c7cb0e59 0x1f2c3c547378f96 0x1e563e587948f17) (w 0x1ef23d5c7cb0f55 0x1f2c3e447bd8f96 0x1c063e587008f93 0x1e6a3ccc7cb0f31))) (q (q (w 0x1e0c3c0479b8f96 0x1d0e3c187428f03 0x1d3a397c7830e5d 0x1e0c388474f8f06) (w 0x1de63c187788e23 0x1d9a39cc7830e71 0x1e0c15e47678f06 0x1e0e34582c2857b)) (q (w 0x16c23e5c1991451 0x15ac20547d58332 0xf0e03d83c28faf 0xfea3edc397001d) (w 0x1f962f084990732 0x1f5a3f4c1db0b9d 0x2a9c52547d78aca 0x3a400747ef8c4a))))) (q (q (q (q (w 0x17cc54b47f181b6 0x179c1fc47f3850e 0x105c4ac47f58932 0x16b42d7822f0fef) (w 0x1b5413383568ff3 0xeb44ee4a298da2 0x2a9e26784d3095a 0x2b2e469837f114d)) (q (w 0x3a566c28706c9 0x121c2c84acf821e 0x172a569c56b15a3 0x2a0256ac63d03b6) (w 0xdd41b78295053e 0x2b5e0b789cc9503 0x2b6616381b702cd 0x2b6e2d686830d65))) (q (q (w 0x2b7625484a71359 0x161a56fc47107c9 0x15342704ae188d6 0x7040e389ae95c7) (w 0xa7c14a822695cb 0x2b9e07a89dc852b 0x100a574c551130d 0x1a3a575c45f08d6)) (q (w 0x3740074aed8d76 0x2bc62fa866095df 0x2bce09281f105ad 0x42257ac1c51495) (w 0xd1a57bc0070e46 0x1ffa57cc7510efa 0xb9c41a4afb852a 0x1f843044afd86d6)))) (q (q (q (w 0x105c25e4aff8f32 0x2c0e07a81229603 0x3d4582c2b905a5 0x2c262d1868e960f) (w 0x12da585c1bd0ea9 0x15442c14b0d8a2e 0x7540fa4b0f8a2e 0x8741a24b118b4e)) (q (w 0x6c25e43418682 0x2c4e2d3868e868b 0x2c5641a834f1091 0xb4a58bc15702bd) (w 0x5bc41b4b198d1a 0x2c7610f87749637 0x14745704b1f8656 0x2c860e285c295c3))) (q (q (w 0x19aa591c3bb11e9 0x1a1c1684b258b52 0x2ca60e18704964f 0xdfc1f24b2b85ae) (w 0x20c0624b2d80d6 0x1b7c36a4b2f813a 0x1e04353833c9663 0x102c24280c49667)) (q (w 0xb8259ac09d0106 0x6043fe4b3785ce 0x2cee25a868e9673 0x2b9a59ec43f0cc1) (w 0x2d0616a8b3f81f2 0x66c5a082cb0249 0x1ac0934b4183f2 0x2d1603581289687)))))) (q (q (q (q (q (w 0x16aa5a3c6250cc1 0x147c2c34b498be6 0xc9a5a6c8471697 0xc345a7c6ff0ede) (w 0xd3c3774b518d66 0x2b6a5a9c37506d6 0x27da5aac5f30a3e 0x2d3a5abc51f0be6)) (q (w 0x2102579caf3060e 0x2d6e4238b5996ae 0x7b43aa8b4105a1 0x1a0c35185ad03e6) (w 0x2d6c41d4b418d0e 0x87c3bf4b5d8d2a 0xc1c1a1c34316bf 0x2d8e196837096c3))) (q (q (w 0x2d962148029073d 0x1a3a5aec69b16b9 0x1c043a04b67856e 0x92412586c296d3) (w 0x92412586c696d7 0x2dbe34a884696db 0x2dc636186230cf9 0x1e9a5b9c0650251)) (q (w 0x184c4784b758ed6 0x2de65ba847a96ef 0x181a5bdc37f1071 0x8bc5bec7690fb2) (w 0x91c5938b6a96ff 0x1bfc3ae4b278492 0x13625c1c28f1703 0x8bc3034b85877e)))) (q (q (q (w 0x2e261dd840a970f 0x1b425c5c4e509b9 0x2e3e31e8b8d8db6 0x210a5c8c63d0da1) (w 0x4a25c7c845171e 0x1c143cb4b9380be 0x1be25cbc3b9172b 0xd3c36a4b998706)) (q (w 0x170a5cec6e31737 0x4540074b9f8d16 0x1d9c2014ba1822e 0x2dac11685ff051e) (w 0x1a7c2a885570d66 0x20dc58a8afc9747 0xb5a57ec16f02d2 0x2bcc5d2c249048e))) (q (q (w 0x1d7c123828e95e7 0xe242d486f903f2 0x48407a80f9097a 0x2bf44fb822f15e6) (w 0x9ac15f8ba315e7 0x27725d3c16d02de 0x169409080f9003a 0x1a3c16980990b46)) (q (w 0x1d7c3b083090e2a 0x2d841478b83160e 0x66c0fc401d845e 0x1dd409080f9000e) (w 0x91c1938b0705ae 0x7404cc21d0492 0x17fc51086a10a0e 0x9241684ba9845e))))) (q (q (q (q (w 0x8b43438b4103da 0x12c25a0c6b315b6 0x1a8c00e8b61160e 0x8bc1478b830eba) (w 0x100404c8bab8bfe 0x2bf45a0822f1752 0x5bc0b68ba71746 0x25625a0c26b057e)) (q (w 0x2dac5d18ba78636 0x15442c38435045a 0x2dcc34f86b30bfe 0x2ea63a9868e9747) (w 0x2e8a5d6c59d0d1d 0x276423d4ba396ba 0x1acc2b085ff094e 0x1d9435187c10f56))) (q (q (w 0x10d41478b830eba 0xdfc3d4847a8f83 0x129c19384b70eea 0x1ea62c384351442) (w 0x2ebe2ff83851375 0x8b43e0821d0f51 0x11ea3d4cbaf0b0e 0x12dc3ac837f0f56)) (q (w 0x10d451084a70636 0x8b43d4826d0b0e 0x11ea3d4cb73175e 0x1acc2ff87c1968a) (w 0x2e0c3b286a30f56 0x161c21a822d051e 0x1e9c3b883269763 0xafc094806b08f6)))) (q (q (q (w 0x1aca5d9c587086a 0x2ed62ff840f13f2 0x8b45d8821d1765 0x2ec65a08587176a) (w 0x10d43ac87ab0f81 0x9b418d8587176a 0x1f065a0822d1762 0x20e25d8c5a50d1d)) (q (w 0x3cc2a6883b1716 0x1f040328473024e 0x2d042c38ba30f52 0x1ea65b78b5d057e) (w 0x23a45b683071705 0x9ac15f8af28f83 0x2eaa579c16d02de 0x1d943d5847b0802))) (q (q (w 0x2d06116828f16a2 0x16ba04cc22d0131 0xb440f681c31732 0x1dac5b08689095e) (w 0x1a8c15b845b003a 0x2d445c18b410ebe 0x5bc1168099051e 0x2bcc57e8bb502da)) (q (w 0x16040b7816d0f82 0x2dbc11687a90b06 0x761358b5d057e 0x292a04cc03b0b85) (w 0x16b23d4c24b048e 0xe1456e47c18b3a 0x16fa579c4b9097a 0x2e6621c8b41887e)))))))) (q (q (q (q (q (q (q (w 0x1d8204cc0390131 0xcb41684ba393ba 0x2ece31e867e9757 0x22025dbc59d0b55) (w 0x2ee644188730dd2 0x2eee20a84190b61 0x2ef616f82e7106d 0xcc45dfc6a70d89)) (q (w 0x1b6c36f88929783 0x225c37488dc9787 0x1b8c46f4bc59786 0x2f165e288db112a) (w 0x1b5a5e3c4190b55 0x1a6c4594bc98c7a 0x2f361df85c89797 0x2625e7c63d0bb6))) (q (q (w 0x12741fa4bd18b3a 0x2f5603583e297a7 0x1b022d8c6010b61 0x2f5e2ab8585086e) (w 0x4a25ecc45b07c5 0x1a6c41d4bdb82de 0x2dbc5efc51f17bb 0x281a00ec01d17c3)) (q (w 0x744204be380aa 0x1b6431e86f2803b 0x17c0fe4be58daa 0x13944944be78336) (w 0x2f2e34a8bca97d3 0xdc25f5c63d0ba1 0x1a5444a4bed8dc6 0x2fc614b822697df)))) (q (q (q (w 0x1b125f9c51f16dd 0x153426d4bf5865a 0x4a402a8af297ef 0x26ea5fcc4351726) (w 0x160a5fdc40f0826 0x2fda5fcc58717f2 0x2ff60798bf78746 0x2fe65ee8be117f1)) (q (w 0x2ef444082ab0ffd 0x155c3624bff962a 0x2c545de8afa9803 0xc1c1698c0115fa) (w 0x7d419381bb060a 0x277411b85a90ee6 0x1a3434284a90d66 0x48457984b9097a))) (q (q (w 0x5b40b782bf00aa 0x16a425e4afb97ce 0x7ec0de8b51177b 0x2bf25a8c1fd032a) (w 0x2bf60b6816f17fe 0x2bf434f8bbd0d65 0x7f40fd81bb16a2 0x2dbc0b782bf15f6)) (q (w 0x2d745fc8bdd1636 0x1b0a00ecbe1003a 0x190c3684afb8d4e 0x7600e884095fb) (w 0x2d46207841311dd 0x2d763cc87e10c09 0x1fb431b4bdd846e 0x2f9e2f8868097c3))))) (q (q (q (q (w 0x172a5fcc51f0b05 0x1d625ffc5db0c7a 0xd92601c26d04f2 0x7842e54c05866e) (w 0x7441e46418c82 0x301e1df84e0803b 0x1722604c4fd09b9 0x45c26f4c0b8c7a)) (q (w 0x1b52607c3c1181b 0x2f044ac4c1192ee 0x305625384b69827 0x1b8c60bc8f10da9) (w 0xa8447886d29833 0xe0c1f04c1b8dc6 0x2bd421d85c2983b 0x28aa60fc1c50b3a))) (q (q (w 0x18f460d85db0c7a 0x13945c24c218dc6 0x30961d184da9847 0x160a613c3bf07f1) (w 0x15443cc4c29886a 0x15443ce4c2b8aae 0x14042b04c2d8aae 0x2c362538b0c8ac3)) (q (w 0x19aa617c6230d8d 0x114436c4c318be6 0x11b623685869867 0x16125f8c2a117e1) (w 0xe8c2704c3588e6 0x220a61cc0f3186f 0x17cc4dd4c3b8a3e 0x28d43fe4c3d8a3e)))) (q (q (q (w 0x103c2d54c3f9092 0x310e35086b29883 0xfda622c3bf09b5 0xfc2623c9690742) (w 0xfc2624c3f9004a 0x99c3294c4b8742 0xfca133c6d50da2 0x3cc16b4c4d8082)) (q (w 0x18944214c4f89b6 0xf0408b84da98a3 0x274e32189d298a7 0x161262ac0a302cd) (w 0x315e22d83dd0872 0x2d0262cc7a906c9 0x17fc2d54c5b874e 0x141c3474c5d86f6))) (q (q (w 0x2e665cc858498bf 0x1f82630c03d0769 0x18141c68c638f16 0x30a6614858698cb) (w 0x319e19981cb05a1 0x2cfc634c1cd05a9 0x31ae3ac87550e02 0x31b621b84330b7d)) (q (w 0x1f9c31c4b999732 0x30c00f80c098df 0x31ce2b684d898e3 0x2b5263ac233033d) (w 0xe2425e4ad58bba 0x31e622883ce98ef 0x181263dc0d302ad 0x40a63ec6ff0fb2)))))) (q (q (q (q (q (w 0x30d2003c0070e46 0x12042cc472382da 0x5760ae80be98ff 0x522640c07b001d) (w 0xaba641c08701ce 0xd3c1b742af8476 0xdd415786b4990b 0x321e1bf84bc855f)) (q (w 0x1b0a644c1130285 0x1a7c31285c5154a 0x32363728c849917 0xf82647c63d1835) (w 0x1141e74c9186fe 0x137426f85671927 0x25ae021896a992b 0x137264bc60d0d01))) (q (q (w 0x1b7c6424c998226 0x326e36f86d2990b 0x161264ec6e9138d 0x1fc0a44c9f88e2) (w 0x328e08984de9943 0x161a652c4770cd5 0x113c1e74ca788ee 0xe9c2df4ca989ba)) (q (w 0x23c41b74cab8c4e 0x23f2562cac5195b 0xeac1ee4caf82d2 0x50c02081489963) (w 0x1bd43c2838c9967 0x32de21d83b6996b 0xb740dd8a5711c1 0x23a447c832d01e6)))) (q (q (q (w 0x11c42c04a578756 0x29be537836a9973 0x32ee06b80e1001d 0x32f6070807f027d) (w 0x3a65fc04b03cd 0x18ac3604cc18096 0x33161198b7c9987 0x331e07b80fb0e09)) (q (w 0x33263ce8403154e 0xe9421ec43d0889 0x1cfc3ce44458c56 0x33361bf85ae9997) (w 0x79a667c06714ed 0x12643404cd184b2 0x28de0338a3699a7 0x12ea66ac18d1501))) (q (q (w 0x3ac5774cd78e0e 0x13a424c859899b3 0x140428384b899b7 0x337e07e84d099bb) (w 0x3386311832d1275 0x96a4a8c2f312a1 0x338e1ba836f062a 0x48a672c69f0d1d)) (q (w 0xac43474ce782de 0x1264274859099d3 0x3b41cb84c099d7 0x33be24f859699db) (w 0xef42e44cf18dce 0xbdc0d682c6877b 0x33d61868b6699e7 0x33de2b384810b25))))) (q (q (q (q (w 0x1b5a67cc4870815 0x267267dc6430ad6 0x2440a24cfd854e 0x340632385d299ff) (w 0xb1a671cce3058d 0x312a681c1ad05e6 0x13a43088c4b9892 0x502682ccd30932)) (q (w 0x7e0708167003e 0x341e26e844f09bd 0x1b52684c28106c9 0x1a7c49e4d0b862a) (w 0x343e0c285969a1b 0x344626c804d09b9 0x49a1e3c3c709b5 0x15546864d1380ce))) (q (q (w 0x34560b689d69a1b 0x1652548ca910d69 0x164a68bc6eb0316 0x189449d4d19891a) (w 0x34762b485909a37 0xf1e2b38111078d 0x144a3f2c0870fc9 0x1440a04d1f8ac6)) (q (w 0x348e2b285129a43 0x1742692c08707e5 0xcd416945d1877e 0x19a2694c2b11a4f) (w 0x38c0a14d2b8506 0x34be05180c49a5b 0x120c33f4d31892e 0x34d60c785b29a67)))) (q (q (q (w 0x136269bc1eb0bd5 0x38c0b04d39879e 0x7741094d3b82fa 0x34fe0b88acc9a7b) (w 0x51a6a0c49907f5 0x35160878d4380f6 0x32726a3c6e712ad 0x94431c4d4985de)) (q (w 0x35365fa82dc9a97 0xb8a6a7c34f05b9 0x1146514d5183b6 0x355620385729aa7) (w 0x51a6abc54d0b25 0x356e27a8d598122 0xe826aec74903a9 0x109e1f88c49084e))) (q (q (w 0x1b84202848713a5 0x357e48282d493a7 0x358606c80e7001d 0x25126b1c25f0ca9) (w 0x129426849458522 0xb425f83a09acb 0x10642808402897f 0xce419d89589acf)) (q (w 0x170c12881ce9ad3 0x4842c24d6b8b7e 0x1ff26b7c3e31adb 0x5bc40a4d7182e2) (w 0x35d637486b49ae7 0x35de0cc83210c11 0x102a68fc5311a3d 0x1b4a6bcc481091a))))))) (q (q (q (q (q (q (w 0x24141694d7b92ee 0x14d4205490581fa 0x23427b4d7d8a8a 0x136a6bfc13f0286) (w 0x1fa26c0c11309d6 0x115c32947e98bb2 0xbbc6464d8384d2 0xb5401e84d09b0b)) (q (w 0x10cc1db4d878202 0x362e3cc86a89b13 0x36026c6c11712b9 0x34c08d4d818ad2) (w 0x24bc2674d8f83b2 0x11ec3d587ea925f 0x10443608bd70c6e 0x15540b785850b06))) (q (q (w 0x364e03281f89b23 0xf726cacd53028d 0x15543604d97882e 0x147c4844d998d3e) (w 0x36761ea85809b37 0x367e0878079027d 0x254a699c6431a65 0xbbc1b7495389ea)) (q (w 0x10b4120861e9b43 0x288e27a8a229b47 0x50c09f809109ed 0xe343c487749b4b) (w 0x2440a04da78652 0x1126224859a9b53 0x14aa6d5c6a50d1d 0x11642c24dad8822)))) (q (q (q (w 0x326a6d8c54d1b5f 0x4344944db3869e 0x184c31e8d7a9b6b 0x184424986809b6f) (w 0x36ee27689289b73 0x1662548c53f1521 0x2d920c4c189093e 0x59c6dec4c10d2e)) (q (w 0x370617789c69b7f 0x246225fc425097d 0x13b46da4dc38db6 0x3716374896e9b6b) (w 0x2b4a1e1c4f50785 0x13a467b4ad38dc2 0x1f9627a87e499ef 0x2eba6cfc2f11b3d))) (q (q (w 0xb9c4e34baf8a46 0x2b163718ac49b8f 0x361266ac6eb19a9 0x8c46bb4d8582fa) (w 0x37260c28c8c9aef 0x3412222c55b0889 0x10445fd4d058dce 0x2ed62088bb497f7)) (q (w 0x11125a8c52316a1 0xb4623444588ba 0x664496402d87ee 0x145c28e84029b97) (w 0x373e2ce89b89b9b 0x26ae52389ab103d 0x1ad4523cda302cd 0x191c2b586d09b47))))) (q (q (q (q (w 0x1c143d7868e9ba3 0xeb41d580ff0596 0x374e26684cf11d2 0x7e26eac19d0585) (w 0x1b426ebc1c700aa 0x1b846774dd98dba 0x376e0e282d499df 0x13426eec7ab0fc1)) (q (w 0xeac6efc4ad01ee 0x1c0431687589bc3 0x1a1c15a82b30d82 0x378e2fb85a90586) (w 0x3796183830905a1 0x9244fac9f50b81 0x1e40074de78496 0x37ae1d585be9bd3))) (q (q (w 0x3f40924ded8b3a 0x14c429f840a9bdf 0x15a427581889be3 0x37ce36f86b48313) (w 0x133a6fac6890971 0x6142cd4df781ee 0x1264277853d1bf3 0xec44d64dfb8dda)) (q (w 0x23ac26680f71bfb 0x1dac3e1855e9bff 0x380e2fa85aa9c03 0xb52702c68906f6) (w 0x12da703c0ff0572 0x3692704c52313d6 0x10d41f14e0b85ee 0x68a706c3a5137e)))) (q (q (q (w 0x39c6504e0f8456 0x43406c81429943 0x13c40c581489c23 0x20f42aa88489c27) (w 0x385e2f987c09c2b 0x386623b84731145 0x16bc2d582330c0d 0x11242ca4e1b8d12)) (q (w 0x387628f85808893 0x12e425e838115b9 0x138270fc6b10bf2 0x15042cb4e218ad2) (w 0x141c2c04e238926 0x9443344e258a06 0x1a146614e27848e 0xbb40ed8a829987))) (q (q (w 0x19a41178afe9c53 0x141c3d04e2b8cc2 0xb4401c81049c5b 0x13c26d4e2f85a6) (w 0x11426d4e318096 0xefc51f4e338082 0x1a942ac86c0947f 0x240e48186c29c6b)) (q (w 0x12ea71bc797076d 0x156c4ac4e39870e 0x12242054e3b8ab2 0x10442c14e3d892a) (w 0x14342b84e3f8b0a 0x390622d89588ae3 0x852721c0df001d 0x742722c07903b2)))))) (q (q (q (q (q (w 0x220a723c7010e9a 0x1eea724c82d05e2 0x14342b94e4b8eda 0x393634b88b88a1b) (w 0x226a727c5d71799 0x6644294e5188e2 0x11cc4084e539172 0x105c3034e55914a)) (q (w 0x6642ce8dcf0b5a 0x9c0ab81649caf 0x19ea72cc00b0056 0x1c2211cc23f0472) (w 0x39760388e5b8dea 0x51a5b4cb690341 0x73a72fc17b0116 0x1b1a730c7550e92))) (q (q (w 0x11c43344e638ab6 0x2bcc2828d8a9ccb 0x15543634d8b8d1e 0x102a3dac68f0f6a) (w 0x39a62a48e678a6e 0x1702735c18106e1 0x39b60e282d50d16 0x39be0e5833b1369)) (q (w 0xb0a738c11509b9 0x13ac2cd4e738332 0xbac54f4e758316 0x4447198140953f) (w 0x1da43db85249cef 0xa5404f80bc9cf3 0x18f42514e7b80fe 0xdc273ec447079e)))) (q (q (q (w 0xbd46414e7f8476 0x24ec12889b49d03 0x148c28d8d6912b2 0x1982741c325063a) (w 0x3a1631586c1086a 0x1332743c37f0975 0x2682744c55b074a 0x153c3ce49a189da)) (q (w 0x92c31b4e8b8aa6 0x3a3e4bb86d89d1b 0x1302748c3791359 0x3a4e1cb80e909e6) (w 0xb4a535c1bb14d5 0x12e274ac2b101fa 0x15544744e978a3e 0x3a6e2ea85ca9d33))) (q (q (w 0x37ba74ec19903f9 0x1e4c1db4e9f80d6 0x44c1714ea18f3a 0x3a962dc82d09d47) (w 0x7ea753c1c505a1 0xac47534ea9838a 0x51c06881489d4f 0x329e0b68ca69d57)) (q (w 0x2562756cb7508f1 0x32fc1704eaf8bf6 0x1940fd4cbf85be 0x384e0748e129d63) (w 0x38da759c0e90291 0xe8c37b4e378e0a 0x1a3466f46f785ca 0x3ade07e8eb585aa))))) (q (q (q (q (w 0x1a3a75cc4ad0d1d 0x1af43474ebb8f5a 0x3afe070813e9d7b 0x296a760c0ff099d) (w 0xbbc6444a5b8096 0x43406d81449913 0x3b1608981469d87 0x502763c0d7001d)) (q (w 0x1342764c17b1976 0x14f42cb4ecb800e 0x3b3e37e82d09d9b 0x3b4607e8b1919bd) (w 0x3b4e3a382310ea1 0x16b276ac4cb05ad 0x1d6a76bc231046e 0x373476cc319063e))) (q (q (w 0x3b7604683f89db7 0x3b7e15982b515c9 0x2e7e0e28b9f1349 0x25625cacb950769) (w 0x3b72770c31b0646 0xdfc6e74edd89da 0x250e37c89429dc7 0x65c0fe4ee58572)) (q (w 0x396e72d806e9dcf 0x29fe1d9810114fd 0x1d52774c16f06c9 0x3bb60cf8eeb8e7e) (w 0x3bbe350851b0d65 0x3b3a778c11305b9 0x1ac0fe4ef38a9a 0x2e7c76a8ece9deb)))) (q (q (q (w 0x18e276ac1c5066a 0x13c1e74ef793ca 0x3bee31489589df3 0x17cc77ec1990f81) (w 0xeac6b784d29dff 0x155464f4d6f88e2 0x3c0e19a8d1a9e03 0x35ac782c7010e99)) (q (w 0x3c2628c8a549e0f 0x3c2e26c83a313dd 0x11c4786c5550b01 0x3c4607281429e1f) (w 0x3c4e2fb85f512b1 0xf3a78ac4670cd5 0x18459f4f178092 0x3c6e59f87549e33))) (q (q (w 0x16024eac55513a9 0x147c6434f1d8a32 0x295e2aa8a569e3f 0x1e8a790c0cd0d1d) (w 0xcb457447a38e0a 0x16bc63a85aa9e47 0x155c31786c098eb 0x3c9e2ac89ac9e4b)) (q (w 0xdfc794c51b1829 0x3cb62de81f89e57 0x3cbe0ca827903f9 0x4925bacb7508f9) (w 0xe242d74f3181ee 0xecc5594f338336 0x10542c34f35838e 0x48a79bc46507ca))))))))) (q (q (q (q (q (q (q (q (w 0x15c5d14f39967e 0x2bea5d1c28d00c2 0x330c2664f3b8662 0xc1c49d4f3d8866) (w 0x3d061268eb09e7f 0x1a3a7a1c06b0249 0x148c3594f458572 0x3d2603583e49e8f)) (q (w 0x7ea7a5c49b0b25 0x70c4ee4f4d849a 0x3f44754f4f8eaa 0x1a8428086b29ea3) (w 0x161428c8aea9ea7 0x18b43aa4f558b06 0x3d6617482e09eaf 0x2d227adc22d12b1))) (q (q (w 0x19827aec59d06fe 0x3d863348f5f845e 0x161a7b1c37b07b9 0x9d44ac4f658a3a) (w 0xd475a4f678632 0x53a7b4c0fd006e 0x3dae06783118622 0x19aa7b6c7510e8d)) (q (w 0x10443304f6f8822 0xf727b8c5f90d66 0x19827b9c4350872 0x3db40e84f758be6) (w 0xcdc19887589edb 0x189452e89008663 0x3de65e88d649eef 0x389a7bdc4a51c11)))) (q (q (q (w 0x942604f7d88ea 0x3e0621d84029eff 0x3e0e37585430d69 0x17027c2c0e31c15) (w 0x189451c8f878d06 0x11b6290846c9f13 0x27727c5c2550cd1 0x73453f4f8d8202)) (q (w 0x93412a85c094ff 0x3e4607481449f1f 0x26e267fc4ed19fd 0x26e60cc837f0f06) (w 0x19aa7c9c45907e5 0x13b46ac4f95846e 0x3c460be8f109f2f 0x342248dc37f1235))) (q (q (w 0x13b46d44d0982e2 0x3e660c7892c9b53 0xedc7cdc43b0cd1 0x3ec37c87911b12) (w 0x129447584cd01ee 0x15407d81249f3b 0xdc01e81fa9f3f 0x331c2688fa1876e)) (q (w 0x3e8e3b584030f22 0x3e9621f84350cd1 0x2b327d1ccdd1f46 0x3e8c7ce4fa782d6) (w 0x129425c84bb082a 0x1a3c3168b109f3b 0x1d3c06586a51c6a 0x1e443cb86f90ed6))))) (q (q (q (q (w 0x3e6a588c03b1f42 0x2c462668b111e7a 0x7f279ecea109a1 0x1b7436a4f9b8036) (w 0x1c141d984d09f47 0x140460a4fa9998e 0x1e2c1988e629f57 0x1d5a7d6c38d1572)) (q (w 0x2f1c25b4faf8612 0x10ec31c4fb1870a 0x1f040f68a4b1566 0x1ea43f187ed170e) (w 0x100c2ac8bc09f67 0x7b4525862f0eb2 0x1f8c7d98b870f82 0x9b413c8fa90e02))) (q (q (w 0x14143474b879e6a 0x1efc7d785291f67 0x14a27dacfa90e02 0x337421c8fb79c96) (w 0x3ed407b88eb09a2 0xe2425c8415057e 0x3cd42ce84a50976 0x37fc1d88b409f6b)) (q (w 0x2d062528fa90806 0x7bc4ac86010f81 0x65452a4fb98382 0xaec7dc8a4b03ea) (w 0x38042ce869f0d1e 0x3cc447584d10872 0x129428d8b4101ee 0x10547da8f350b3a)))) (q (q (q (w 0x129425d83890972 0x3ee621d892a9f6b 0x1c27bcc3b31ef1 0x2dfc3e04fbb82d6) (w 0x13440f98cdd0872 0x2e1c07b8f3111d6 0x12ec1c484b9082a 0xaec3474b7f894a)) (q (w 0x10e43e087f90d5a 0x3cc447584d103e6 0x2dfc28d8b4101ee 0x12e420a859d1e6a) (w 0x9b425284bb0712 0x2dfe7da88428ff3 0x2dfc14187f91085 0x33743df852896ff))) (q (q (w 0x105426884cd198e 0x2e1e25284b90976 0xfdc1fa849909f1 0x3ed41d18b869f6b) (w 0xddc08f84c30966 0x3ef62ed84a50976 0x3e847dfc4010a51 0x331c3cb87bf170e)) (q (w 0x10547de8051024a 0x16d425284b90976 0x3ef6357868e9f43 0x3ec2d387011f5e) (w 0x1294798812503fa 0x9340fa4fc18712 0xc8c34785a70eb2 0xd947d783070d5e)))))) (q (q (q (q (q (w 0x134407b81210e02 0x14402a8fb50746 0x12cc2ed8fa11f82 0xddc25c811f0986) (w 0x129425d838906fe 0x3e847ce88449f43 0x12ec1c4837f057e 0xeda7d0c5b5094a)) (q (w 0x1e5c3df85290802 0x14409280fb198e 0x47c26183a31f6a 0x10541bb84b3170e) (w 0x12ec1c4837f0972 0x3f062ed85b5094a 0x1d627e1c3630251 0x134407b87010636))) (q (q (w 0x14402a8fb50746 0x12cc2ed8fc11f86 0xe241bb811f0986 0x9b413c84a50976) (w 0x2dfc7d08283108a 0x12945bd84ba96ff 0x16746c84b7b96fe 0x86476b83470d06)) (q (w 0x2dfe77483070656 0x3a2c2c28d890999 0xdfc20a8b7f0ff2 0x4a403284b90a3e) (w 0x1df4663879713ba 0x3dc38087770df2 0xe240b7812301f6 0x37323fcc4a50976)))) (q (q (q (w 0x1fe41418f9d11c6 0x12e40b78123198e 0x129425d838906fe 0x2dfe21c87688ff3) (w 0x20c415f87f916f5 0x10cc28b879c8ff3 0x16142668e3f0b06 0x2fec2c34b7b894a)) (q (w 0x2dec2a98e8b1b9a 0x5bc07d8cc713ba 0x71470389ac9b23 0xdfc1c48f691d42) (w 0x12ec6f78cdd082a 0x129466f84390972 0x20c47cec0fd11d6 0x146c5b747f98ff2))) (q (q (w 0x3ec45a084a50972 0x3dc252859d1e66 0x3d327d0c8eb01f6 0xc3c3ab4fc196da) (w 0x3f0e59b8834861f 0x211c4958837162a 0xe2471b843b0d2a 0x13343fc84bb06fe)) (q (w 0x3ec07b80f3094a 0x7527d0cfa111d6 0x3f160fc81fd048e 0x14cc7e3c5410815) (w 0x100c39c81789f93 0x48c03284390af6 0x2d0407b8f3109a2 0x3e843fc84b919ba))))) (q (q (q (q (w 0x16747d88f331e6a 0x2dfc3db4b41894a 0x105466e8529170e 0x2dfe25284b90976) (w 0x154c0918cc71b99 0x2e1e25284b90af6 0x331c38280550249 0x134400283b69e63)) (q (w 0x1dac6638f310f22 0x3cc7e14f358806 0x10e42ad84d1162a 0x20dc79a8fc3894a) (w 0x337420a837f0712 0x3cd625284b90976 0x3cd27e5c03d03f1 0x3e743fc8fa11682))) (q (q (w 0xae47b547f99062 0x100c3978705160e 0x337420a83891ed2 0x10e425c84bb1bde) (w 0x3f447584a519be 0x68c10d87569683 0x1d042828fc50d1e 0x1ac1d28cc90e8e)) (q (w 0x32d437c87010f5e 0x3ec07b80fd198e 0x21f210dc415099a 0xd8c0fe4f358d22) (w 0x3dae00a801b1726 0x3e7620a83ab196a 0x20dc7ce8f6b0435 0x133415f84b90976)))) (q (q (q (w 0x23ac07d80f7094a 0x7ec10c81d49ed7 0x3e767e28e0f0346 0x20fa7b5c7f91ed5) (w 0xeac65a4fa18dd6 0x133407d80f70436 0xb9c43d421b882a 0xdc41b588490dca)) (q (w 0x147c4958fcd962a 0x1d3c7e24fcf908e 0x3f3c2de843b0806 0x5a413588470a36) (w 0x6c5c981f903fa 0x105434a821b002a 0x3f415f84b90976 0x129426688eb01f6))) (q (q (w 0x100a7b5c7f91ed6 0x331c65a8bd5086a 0x1a3a7e7c4cb01ee 0xd8c41b4fd18b72) (w 0x2e4c00a801b03fa 0x3e7c20a8fcf1fa7 0x12e43fc84bb19ba 0x24ea7eacf6b094a)) (q (w 0x256418383091fa2 0x5e42af827b0d3e 0x1d3c39c87c71f8a 0x15ec25284030eda) (w 0x156c0fe81f9048e 0x5a434a88471f9a 0xd6c0fe826b0af6 0x5400d8b931faa))))))) (q (q (q (q (q (q (w 0x33743fc80fd1f9e 0x12ec20a8f9f1ed6 0x2ae23e3c4a50972 0x49421c806b00be) (w 0x337420a87c709a2 0x1fe425284b90976 0x61441f47c79ed6 0x3dae13583708ff3)) (q (w 0x3e72354c6a90d1d 0x1be438087470e82 0x100c1bc8e369f9b 0xcd476a82d70386) (w 0x129426884390ab2 0x234c1738dc89fa3 0x7ea7eac87d1186 0x32d2707c1f91c1e))) (q (q (w 0x2ae27ebc01507ae 0x49421c801507ae 0x540944fd989a2 0x12e45c3857b1fb7) (w 0x20c25c3c4a50976 0x33747ec47c78f8e 0x12e425d841511d6 0xa1c3354fdd894a)) (q (w 0xacc76b83289fbf 0xc7c72b4fe190c2 0xc7c57289fe9caf 0x3f8441982b31cae) (w 0x141471b859d0d1e 0x1c043bb85290802 0x20cc35887ca9caf 0x3ec1bf8e571fc3)))) (q (q (q (w 0x1efc25c84bb082a 0x12942668f310fc6 0x1a3a72bc8eb01ee 0x1efc29485050582) (w 0x3f1438087b31e62 0x1be43a38cb50756 0x133407d80f71fae 0x12e410d80fd082a)) (q (w 0x3f8e25288eb0976 0xe947f1851b1991 0x3ec07b8e57196a 0x12ec20a84cd11d6) (w 0xca272bc4a50972 0x3f8e1168b1d963a 0x129425d8fd31cad 0xacc1944e578f8e))) (q (q (w 0x1f2c0cc82c3046e 0x1c043bb835b1066 0x3f4e47580fb01ee 0x9bc0fd824f0171) (w 0x141434782b30eb2 0x644294809b02f2 0xeac1ea87b31f8a 0x86c7eb8cb50252)) (q (w 0x1c041ad80fd1fa6 0x1d1c3998cc70f7e 0x3dc37a87130df2 0x105447580fb099a) (w 0x86e25284b90976 0x3f8465a83a51991 0x12ec20a821b0a36 0x23ac07d80f70972))))) (q (q (q (q (w 0x3f8a10dc4a5099a 0xd6c41982c30566 0x24ac21d8958849f 0x3f4e1d889588e27) (w 0x2c541b582e505fd 0xb0c15983250e26 0x91c127851b1066 0x7e40fe81bb04d6)) (q (w 0x12ec0b484150036 0x86c02f8b930972 0x133407980fd1cae 0x47c3e384a511d6) (w 0x33747cf8fce8437 0x129425c84bb082a 0x9c47d2424f9fba 0x1f8c20186071caf))) (q (q (w 0x3b5c79887010eb2 0x168c16182b50566 0x3e7c41987cb0332 0x12e425d841519ba) (w 0x93c7f0824f094a 0x86c3e384a50972 0x1d5e3808756849f 0x156c34f8f7b0805)) (q (w 0x1f1c4194f318ab2 0x1d1c2df8fc49f9f 0x91c4ac8751087e 0x8b47f0c1f903fa) (w 0x3f3c161868b0566 0x105400d84cb03fa 0x12ec66e8def024a 0x93c000805f0972)))) (q (q (q (w 0x3f1210dc4a50436 0x1d1c6ff84331ada 0x66466386f91b9a 0x3ec07b80fd0712) (w 0x145c25d84cd11d6 0x93e25284b90a3a 0x331c65a83a50805 0x2c726b6c0fb01ee)) (q (w 0x7f4159822d048e 0x35b400d82c303f2 0x93c7eb812902de 0x12ec28b851d0a3e) (w 0x3dc07d88330972 0x93e25288eb099a 0x93a6b6c16f0b0d 0x86e3e3821b170e))) (q (q (w 0x1b1436385051f01 0x331c127c7010662 0x3dc20a8389063e 0x95438947c781f6) (w 0x20c2389c92b11d2 0xdc7dd4f818436 0x331c26881250246 0x33945bf4fbb8e22)) (q (w 0x1c141db82b50b3a 0x1e4c2688125006e 0x156c201879d198e 0xe2466e84b9082a) (w 0x339625284bb06fe 0x95420187810679 0x2c4431b4fcf8876 0xedc3ca87eb1806)))))) (q (q (q (q (q (w 0x1c065868f0b3a 0x1b1471a893d066e 0x1004266803b1782 0x2c445f788609623) (w 0x3e0425285050a36 0xdfc1c4841511d6 0x3f9634a882c9623 0x2f047f283230e25)) (q (w 0x10542668819103a 0x3f9e25284b90976 0x254a7f4c2eb05c1 0x3fa441a4feb8dce) (w 0x10ec731832d066a 0x105407988371f6e 0x398e47584a5099a 0x1e4c0658bad076d))) (q (q (w 0x10ec201879d0e0a 0x2eb601d892b0d3e 0x3f9c5d68e631065 0x12e420a8f811622) (w 0xdfc1c488eb099a 0x2062588c4a50976 0x1c047d748199fca 0x398e2ce868f0196)) (q (w 0x75410e82190655 0x3f14037828103ea 0x1dc43a787110b4e 0x32c3c887970d1e) (w 0xec7318e37076e 0x6541954771899a 0x1a3c15b8c0303ea 0x38dc3bb859d038a)))) (q (q (q (w 0x2fbc3b880ff0e02 0x102a195c4cd0076 0x1b740bf844914c2 0x218c437887109ea) (w 0x146c40c832b10d2 0x129420084ff0a0a 0x168428a88eb1f02 0x2052195c37f0712)) (q (w 0x10547db47719f02 0x398e25d84b917df 0xfc27d7c2eb1561 0x34b27f3c5db0932) (w 0x176c4214fed85d6 0x211427a849907e2 0x2dbc4194fef9072 0x1c140658fbc9fe3))) (q (q (w 0xec2ce83b10806 0x3fb60bf8fec9fe7 0x23727fac93510e6 0x24dc56588d91fce) (w 0x3fde1bf85a106ee 0x2b627fcc17f12a5 0xbac0bf8ffb81c6 0x1b847fc4ffd90ea)) (q (w 0x3ffc7f688809fff 0x34ac7fb8ffd09ea 0x3fd475084330876 0x145407984a51fe6) (w 0x168401d83a3082a 0x3fba7f6c37f0712 0x10cc21d83b11eea 0x3fb407f87050806))))) (q (q (q (q (w 0xec1d1841506ee 0xe2447584a5099a 0x20fc195883306fe 0x12e458887711fe2) (w 0x102a195c4a50976 0xbd47fd4b118aca 0xbd44c08ffa9eeb 0x20544198fed86b6)) (q (w 0x12e428a8f810656 0x1a3a195c4a50b42 0x141471a83b70b6e 0x3fd62948ff38802) (w 0x1e143c3878f0f72 0x105465a838d0196 0x1eba7fbc4cd0076 0x1d247ce4ffb8e86))) (q (q (w 0x3ff63b4879d0e76 0x3ffe30585e10d01 0x1d3c38280ff1f39 0xf5c1d584030e86) (w 0x374c7ce5001874a 0x1a7c55c83d70756 0x374e201874f0e86 0x5400d8f2d1d41)) (q (w 0x24ac21d8dd30702 0xb3470750038a36 0x1d3c7ce50058d1e 0x401e2cf87af0e76) (w 0x32c1eb83ab0d1e 0xec49e80071fee 0x40047fb5009899a 0xec20a90090a0a)))) (q (q (q (w 0x12944758837099a 0x400617582e29fef 0x30bc2e650098376 0x71444885d7185f) (w 0x221c8048873059e 0xe8c0798861111e 0x40260dd84a5099a 0x1d4c0ea8ff31fa5)) (q (w 0x3f4e3a887470eaa 0xcd476a8cb70d8d 0x9e460187951fa6 0x7e412390091782) (w 0xe0400a801b03fa 0xec20a8ff70006 0x400c47584a5099a 0x1294266803b082a))) (q (q (w 0x1a544194cb791d6 0x1a3c2828ffc9dab 0x3f367e680cb200e 0x1ebc3a085052009) (w 0x3fde38181029fa7 0x231446385d717d5 0x2fae461889d1196 0x3ff64308699111d)) (q (w 0x32c3c2859f1f79 0x2ae465a838d0762 0x2e9a801c03b082a 0xc6c3a84ba78a36) (w 0xec47e28747200b 0x7e41238279174e 0x105400a801b03fa 0xf5c1d58fcc974f)))))))) (q (q (q (q (q (q (q (w 0x3ff45d39003074a 0x146c01d8415094a 0x32d400d81f89f9b 0x3ff67eb83ab038a) (w 0x400e1c083a51359 0x20dc6958fef17d5 0x10cc21d81f90376 0x400c65a8ea10036)) (q (w 0x3f3407f8fd71ffa 0xddc65b8ff10a36 0xe8c25c84bb082a 0x23ac25284cd0076) (w 0x2fae7c0832b102a 0x400c38287011fa5 0x3ff47eb84a50702 0x32de20a803b01fe))) (q (q (w 0xeda6a7c2ef1a9d 0x1e4c1c0801b1e5a 0x24ac21d879d1ba6 0x23ac25284cd0076) (w 0x3cb634c8fd49ba7 0x21a44388d8510bd 0x24dc6964f2d9e5a 0x24dc3728374926f)) (q (w 0x173a49bc2f50316 0x24dc44e88c50bae 0x129426683a31fda 0x7e413581bb1066) (w 0x3ff465a801b03fa 0x374c79680ff196e 0xec20a851501e6 0x146c47584a5099a)))) (q (q (q (w 0x24ac79649379fe2 0x3f5c55c80ff0876 0x146c49b801507ae 0x3e0440a8beb1fe2) (w 0xec25c84bb082a 0xcac47584a5099a 0x93e382824e8657 0x256249bc51f1fc9)) (q (w 0x1d525f5c3b10382 0xc343474cb79aba 0x35765f988329a5b 0x2ae439380030205) (w 0x374e28b84151b9a 0x3dd2796c0151f35 0xbbc55a4f7582fa 0x3e6e7ba8832956b))) (q (q (w 0x3f3628a86991ee9 0x129425c8d5d0655 0x3e24552898c8657 0x3f560f185ce9fa7) (w 0x300a7f2ca3b05c1 0x1d1c7e24fed9fee 0x10cc21d86609fdf 0x3ff601d80069fef)) (q (w 0x402647584a5099a 0x1bf2805c26f0ea9 0x6c16181fd06ba 0xc7c20a824f002a) (w 0x1a94201424f8976 0x403636386c50876 0x403e136835d0eb6 0x1b1c352843b1f6d))))) (q (q (q (q (w 0x7540fd50118d8a 0x1d241c683d70756 0xcdc19887550f16 0x403e5e0900f2022) (w 0xb0c0cc8191106e 0x133401d9009056a 0x12ec20a86ab11d6 0x261a809c4a50972)) (q (w 0x32d447f90030672 0x3fc49681990322 0x23ac266803b0562 0x129425c84bb082a) (w 0x3f12809d013130f 0x1d5444987491472 0xacc11682471a8e 0x7e4446888f0d0e))) (q (q (w 0x93c49682c303fa 0xc0cb8389002a 0x12e425d85152026 0x23ac25284cd0076) (w 0x181a809cf810656 0x261a80ac7cb046e 0x233a4c3c92d032e 0x62c348887d1b82)) (q (w 0x1a4442050178dd6 0xb0c80dc1992033 0x75280ed009056a 0x1d4480b87471472) (w 0x1a1c159822d048e 0x5416181fd03f2 0xec80e81970712 0x129425d88eb099a)))) (q (q (q (w 0x35244675017930e 0x18b4363501d90fa 0xf5c1d58fc4a03f 0x7f405d8e5aa043) (w 0x8d611682352047 0x23fa5dfc339177d 0x1dc2812c2b10322 0xcac8098f81202e)) (q (w 0xb0c15a9008a027 0x129425d81990712 0x40960cc9024a02f 0x2252809d013107d) (w 0x23ac266803b201e 0x129425c84bb082a 0x146c18e8712a01f 0x6640c8900f204f))) (q (q (w 0x12ec20a84cd032e 0x1c4a807c4a50972 0x93c44a851b064a 0x403c16182b50566) (w 0x105447584cd0076 0x1c4e25284b90976 0x10542669027108d 0x403e25284b90976)) (q (w 0x3f142de892b0651 0x1d5437f87490ede 0x7f41598247045a 0x65c00a82c303f2) (w 0x12ec47584cd0076 0x6448075027894a 0x409c80482b50586 0xcac4c3871306b6)))))) (q (q (q (q (q (w 0x1e62389cf812026 0x1bf4360830f0876 0x1d247e2430f8d0e 0x7e43aa8beb201f) (w 0x238c4708ab897d7 0x1a9c18386c4a027 0xcc412886c6a053 0xf5c5b6832903f6)) (q (w 0x3a843cc89590ef2 0x147c28e85171b9a 0x3eb46d3502ba052 0x40a4815843b074a) (w 0xec0cb81912026 0x145c25d88eb099a 0x12e428f90170a3a 0x409c8044da7894a))) (q (q (w 0x369c16182b5049e 0x1294266803b0972 0x3e04195898711d6 0x1a444f4424f8e26) (w 0x233c6db86b48e27 0x1c4c34888d3119a 0x7ec1288664930f 0x1754605466584e2)) (q (w 0xec0cb80069817 0x547f681fc9b4f 0x369c16182b31ffa 0x2ad444a4da78076) (w 0x261c46f8883105a 0xacc3aa8665178a 0x141428d868f0c12 0xeac80183d50f66)))) (q (q (q (w 0x3f5c65a87e307a6 0x64438289dd0e02 0x145425281970332 0x1ac41944987882a) (w 0x408465a87cb1dae 0x277437c87730e8e 0xec25c84bb082a 0x1a2c47584a5099a)) (q (w 0xca26dbc2c30566 0x1bfc5f5876f0a36 0x7e40fe822d048e 0xb0c1598db7002a) (w 0x10540798da7130e 0x133401d84b90976 0x211a4c3c8eb094a 0xe941c64db7a032))) (q (q (w 0x1edc3dd87690f12 0x1eca3ddc4150a52 0xe941d58fad8f32 0x1e141d8859e9fdb) (w 0x1a3c7f6838d1572 0x3ff620a87bb0d5e 0x12947fe851b1b6d 0x3fb43cc86a8a013)) (q (w 0x66480446a9874a 0x261c00182b50586 0x129426684b90976 0x261e1278f810656) (w 0x1d52804c2ef0285 0x1e7280bc27d04e2 0x402a810c5230a36 0x150c461427b84f6))))) (q (q (q (q (w 0x91c72d81f8a017 0x9ee4ee875504f6 0xa3a72dc3fd1f7d 0x9ec0fa40b7816e) (w 0x1d3c0ea4fbf95ca 0x409e1d283ab0806 0x105480187b31f65 0x24b425c84bb0332)) (q (w 0x40ae1d584a50562 0x32d2585cb0b03e9 0x40b625c84bb082a 0x1416282830d0f9d) (w 0x24b23e7c543108d 0x40ac816502f832e 0x40bc38084a51b96 0x2a612980a8a057))) (q (q (w 0x2de81181f1016d 0x408e08080ff2055 0xb2c16682570ea9 0xbd4419502b856e) (w 0xb44189868ea063 0x40ce34386b28627 0x23ac26690230655 0x12da4c3c4a5130e)) (q (w 0x34b43544d9d9b3a 0x12947f69003056a 0x145c28e84bb0d53 0xec6ce9035894a) (w 0x40de25288eb099a 0x133481b851f1b39 0x167c3da4d9d894a 0x1e143c4831906be)))) (q (q (q (w 0x10cc21d838d0b0a 0x374c00182b511c6 0x1294266803b1b4e 0x408c28e851711d6) (w 0x367425284cd11d6 0x32d47eb8ee68f13 0x1a3c80987b28f6b 0x6443bc8329061a)) (q (w 0xe34161878d0f16 0x2faa6d3c003056a 0xb0c0fc82b3048e 0x1ed40cb902f045a) (w 0x1e246d38cb51fae 0x23ac25284cd0076 0x12ec28e85171b3a 0x40744134789894a))) (q (q (w 0x1e2425c47b5911e 0x3e041278987094a 0xcac4c384a51d2e 0x36247139014849f) (w 0x9ec3cb87e3137a 0x1c143808fbf0eb2 0xdfc11b82b50566 0xb0c28e851f0712)) (q (w 0x66425c84bb0f96 0x129447584cd0076 0x93e12789871f02 0xcaa3c4c2f5058d) (w 0xeb4354424f849e 0xde41d690028657 0x261e2a18ff88d53 0x7e26cec0371f95))))))) (q (q (q (q (q (q (w 0x367426880390066 0x369e5f784ba9b3b 0x35d250fca1f01a9 0x27743ee4ee78c16) (w 0x2eec1c482b5202a 0x66425c84bb0586 0x12946db81991b3a 0x19ac2bc8fb68fbb)) (q (w 0x337418f841515fe 0xa0c7d284b90976 0x3efe20b866a9777 0x14047db84191edd) (w 0x3efc2014f6f9f4a 0x12945dd4fbf95d6 0x2cc25ddc7dd049e 0x3f2e43e888f069e))) (q (q (w 0x232a7fccae50b81 0x404e41b86df0dd6 0x20bc442818b1b41 0x20dc41f8b151662) (w 0x220c6c288c89b43 0x405646f8895105a 0x153480a90131b41 0x20dc58a8b309b43)) (q (w 0x3684423854d1c2a 0x2eec1278f810986 0x1aa402c83e29b43 0x1eb434782b50e0a) (w 0xe0471586b90c4a 0x345c2cb893908b2 0x100c2a684a5107e 0x244c2ad85590f3a)))) (q (q (q (w 0x345e41b88150aaa 0x105468b8fa1106d 0x129425c84bb0a2a 0x93c2aa8bbb1f02) (w 0x1f7642387dd1b42 0xe246b382b50e09 0x12e425d87cb0586 0x10e47654bbb8332)) (q (w 0xb0c5dd8389056a 0x36740cc84a50976 0x12943ee8bbb8332 0x1bd23eec24f1f02) (w 0x1eec3db84d101fe 0x33a68bc4150a52 0x3fc2684da181fe 0x2ae44ee832b1f43))) (q (q (w 0x345c2a985551d16 0x12e425d8cdd082a 0x12941588d87205e 0x1f746e587dd049e) (w 0x32d48018eca8657 0x17123eec4a5056a 0x1f0c0e0855f14aa 0x1e743b589590f5a)) (q (w 0x17140f783e28abf 0x345e3c687af071a 0x3b2e0f981ef04ad 0x1e142cf81c10b89) (w 0xd0476583e3071a 0x156c68b87810eb6 0x157c21a8441087e 0xc743578ffd0d1e))))) (q (q (q (q (w 0x147c3ee82c30322 0x337425c85230642 0x11f23eec4a50976 0xf8c0fd827104de) (w 0xeb402c87a7037e 0x3b2e55c876b12b2 0x1eca809c2c11b39 0xf8c2e2838d0f16)) (q (w 0x10d421f80330072 0x3ff4765868f09a2 0x644809831d0d5e 0x148c28f87dd1b3a) (w 0x129425d8cdd0972 0x91c5f58fe08fbb 0x7f434582b3064a 0x65c00a82c303f2))) (q (q (w 0x337429187dd0002 0x1f7625284b90976 0x1f725f5c63d1d35 0x2eec195824f1f02) (w 0x1f761278f81094a 0x10d421f87051a2d 0x1a3c268855f01fe 0x64418e86af1ffa)) (q (w 0x24b466e851f0a46 0x361c81784b90976 0x17125ddc4a50562 0x2eec1274d17838a) (w 0x1f746e587dd0656 0x2a2c1eb8f9c8657 0xe3438280cb09a2 0x2eee3c587408fbb)))) (q (q (q (w 0xf8c7078e9b871a 0x10d426880330072 0x1342765c0010872 0xeb402c8e0f0072) (w 0x3b2c3cc8ab90e82 0x2e6c4304ecb8002 0x22027cec87110be 0x3fc27f0c87b0dce)) (q (w 0x1b7c7ce4ffd8656 0x3762438c87110c2 0x3fc58246498c92 0x3af615c8ebd160b) (w 0x7e41db82cd09a1 0x1c1400d8381002a 0x12943d98ebd0d1e 0x540fc4ebd8ab6))) (q (q (w 0x3e7670387050036 0x70c26880371c1d 0x383e39e86f90202 0x1b5a809c2830cd5) (w 0x170c311868b1756 0x102a80ac1c51a2e 0x2cac7e8501d8a62 0xc4a595c335160a)) (q (w 0x8cc0d14313856e 0xb9c17a881a9fa3 0x1a8c5b35023858e 0xd3c53c8cbe96cf) (w 0x32fe3768dc694f3 0x3e743c981c51d79 0x3e76135836a9d7b 0x20cc0f58fcd1029)))))) (q (q (q (q (q (w 0x1e647658ebc9f9b 0xcac2528f312042 0x7ac127855b0ab2 0x242275ec5230d3e) (w 0x20dc195821b1f9a 0x10e47004fcd83d6 0x401438f503789a2 0x3aec3aa50058206)) (q (w 0x40ee18d86af2073 0x5d41b242cd859a 0x7d4034824d207b 0x1ce43c581a3071a) (w 0x1ebc3d9826d0e86 0x1a3c19190072076 0x7c481e50078d5e 0xe341a383e300d2))) (q (q (w 0x87c3c687370efe 0x17140e0875b0eb2 0x134400380cb200e 0x380421c8435087e) (w 0xcac191831b1d96 0x93c66e84bb0436 0x129425c85231b36 0x4012803c1eb1f9a)) (q (w 0x7f4268826d04f2 0xc00d8015174e 0x12e429184bb1d96 0x93c1958fcd19ba) (w 0x2e9e25281eb0436 0x3fb418d83230abd 0x1d3c3c387dd0d1e 0x3cc43ce8ab90e86)))) (q (q (q (w 0x2e9c803855b0d3e 0x337425d832b1d96 0x12e42918d9b049e 0x157e0f58fcd094a) (w 0xc8c3eec3330eb1 0x2d9c0ba8c0306ca 0x383439987b300d2 0x3b2c8168e0f0e02)) (q (w 0x3fc21f8d170656 0x3af4700843909a2 0x148c6cd8cdd0976 0x3f34127821b0972) (w 0x5d62af84a503d6 0x7e413682790599 0x5d400d801503fa 0x10e421f84d11a2e))) (q (q (w 0x337425d8ebd1c02 0x129425c85231b36 0x7ac1278fcd0abe 0x2b6a0bac1eb1ffa) (w 0xc9a166c5f314a2 0x1404700455f9dae 0x294601981fa8f67 0x2b6e128824d1275)) (q (w 0x2e9e34f8b6b03ea 0x20da356c6ad1611 0x38041274b099f86 0x2c244194e0f83d6) (w 0x148c12785011c1e 0x7ac19589090a3e 0x1a3c15d855e9613 0x3cfc3ac4e0f8b3a))))) (q (q (q (q (w 0x7d4142822d1d1a 0x2e9c7e281d500de 0x1344065868f0b4e 0x1a7c0028e0f1d42) (w 0xaf2707c7990fd6 0x36742d3868f0612 0x1c443bc8e0f0e0a 0x156c34f8f310e9e)) (q (w 0x12ec1c4837f1612 0x129448485010a46 0x7ac10d832b049e 0x13d443a42bd82ea) (w 0x38c56c814105d6 0x1c460b48833102a 0x7d4028824d06ca 0x1d3460187591f8a))) (q (q (w 0x1c4405d4b0983d6 0x7ac0fe805100de 0x1d54037900e8177 0x26c05d826d0502) (w 0xc8c584870f0e32 0xdfc1c485a10636 0x2ee7f4883280df 0x243c03785a71f79)) (q (w 0x134441f80f30196 0x10e421a8441087e 0x86c25280050f66 0x7ac5d7824f0656) (w 0xaf448485151b36 0x2ea43aa406f82ea 0x169c136831b0d5e 0xcc6ce8f2f03f6)))) (q (q (q (w 0x10e426880070072 0x12941c4806f1c02 0x5d45d7821b0656 0xaf448485011b36) (w 0x129425d81eb049e 0x1c465d38ee080df 0xaec0658a551e79 0x169c198868f0d86)) (q (w 0x12941bf8711032a 0x2ebc2ad87990d3e 0x7ac127850102ea 0x242425284bb000a) (w 0x1d4a15dc2bd00de 0x36742d3868f0636 0xaec25d838913ba 0x1bc2ad869f0f3a))) (q (q (w 0x93c25289090a02 0xaf40ba8baf0656 0x35a4700406f83d6 0xaec0ca85b08577) (w 0x71421c8ea106fe 0x3fc7038b0509a2 0x1bc5d784a5000a 0x93c280851f02ea)) (q (w 0x9ec81542bd83d6 0x168c30086ad16ce 0x2dc6f245b193ba 0x8d4193809b043a) (w 0x1dcc3b087170cc2 0x13440bb85b113ba 0x10e421a8441087e 0x36744ee87352042)))))))))) (q (q (q (w 0x1bc5d7824f094a 0x7ac10d832b0a3e 0xdfc1c48909057a 0x1dcc2af409b82ea) (w 0xaf40f5832b13ba 0x169c5b383891212 0x129403781750136 0xb5c21c82ba816f)) (q (w 0x2dc08081c309a2 0x2ebc252809b032a 0x140428f817500de 0x12ec0f5824f1212) (w 0x9ec585409b894a 0x367418d832313ba 0x6f41998256816f 0x1d546018441087e))) (q (q (w 0x5de4ee87012042 0x5dc0808b2b206d 0x2dc0ca85a716ce 0x86c252838906fe) (w 0x26c0ba806f175e 0x7ac12785010a3e 0x129425d8909057a 0x26e438886e80df)) (w 0x1be03781eb1ff9 0x323205bc18512a1 0x17585da 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1992356458997280194564),(14,8412530502476195242009),(15,8117540257922913845381),(22,574473094970082794893888102536),(55,5839167529),(76,56631425687559),(77,67102024384000181699788852),(84,1216014784571498502),(91,9445818456957498335401),(93,855784544783220788),(169,122060556427411),(174,66800826099900788803485832),(186,9408852893623184072864),(196,77380661380305078736593041),(219,125355601207437),(271,220455974060076),(284,8892402627796626940069),(301,105015844151461),(307,9445881515601102094542),(330,106115355779217),(343,42540427909024748703872391591845167248),(349,237713202851774116047855476780),(358,55617266090229096805867612),(391,2576098779594782961546606078746642),(392,155037179830299),(393,441397847418920998),(408,1819524072808636460),(416,1432213955031851062),(417,4648867771589467684908),(418,50583239434245),(478,1071984270166843593),(481,8892371098750474723463),(483,8302007728900203028615),(513,224306412503116),(531,586853704731496090487578239174),(542,38387453479846891496267846),(546,572019280922140745),(548,9445746396616225054880),(566,563003284902903825),(600,14351972260597132320786),(607,125359158239381),(642,1837537925522219101),(646,1144037465621504206),(687,11658797172027166244916),(688,12913288357382778961998),(696,1008928926910300366),(719,213861857525859),(744,8781695141207319584934),(800,1085495069048758447),(804,9408979015306290380975),(818,4169450593401734242312),(852,27204041057644087159070738),(890,213856219611140),(891,7342659925882056720471),(892,216055242866692),(893,1787951593732325385),(894,69825297104947),(895,213858904293420),(896,222652312633348),(897,3318039),(898,224851335888900),(899,59380406575172),(902,3252489),(903,3318025),(905,9334953321283770163254),(906,3219725),(909,3318031),(910,3186967),(912,3252503),(913,436900845800595473),(914,9445872497398811230292),(915,3350807),(916,3219739),(918,3318043),(919,3350811),(923,3318049),(924,3350817),(926,3219749),(927,3252517),(929,3350821),(930,3186983),(932,3252519),(933,3285287),(935,3350823),(936,216057927548972),(938,217707194990636),(939,17531416866987303042596868),(940,222105241501740),(941,224854020571180),(945,3285297),(947,3350833),(948,213861052039244),(949,216060075294796),(950,220458121805900),(952,92369177993301),(956,3350845),(957,3187007),(960,3350847),(961,6644211748),(963,3252549),(964,869294244891926676),(965,3318085),(967,3187015),(969,3252551),(970,3318087),(972,222657145061452),(973,14942268070955837972498),(974,217709342736460),(975,14647120165776485146642),(976,14757800630218742456338),(977,27204004159657834113449988),(980,56631627227183),(981,3318097),(982,218259904036963),(983,224307217989731),(984,216060880781411),(986,626466574553583014687113920536),(989,2515266407878315379145049138307076),(990,3318109),(992,59380540940324),(995,1416234809803246058619917554695154723790725143),(996,3318111),(997,59380406329385),(999,15101304956),(1000,3187055),(1001,3219821),(1002,486444289657053225),(1003,140202833862860),(1005,959377234770149510),(1006,14905261980171605827628),(1007,3285357),(1010,8892362091551219982469),(1012,1040457421293019305),(1015,455617248347862551842482069598),(1016,117108257235078),(1017,4612194980715517452305),(1018,72846082639502610793832584),(1019,32946549349750620708782124),(1020,12953329760),(1036,83571205636120),(1061,833250047327371304),(1073,8412616116498780954676),(1110,833250047998459944),(1136,463922444504809545),(1137,463924093772251215),(1138,101167217877125),(1139,101167217844357),(1140,69827377741886),(1141,51682885672982),(1142,779213455983067284),(1143,563009333223923780),(1144,140200686117036),(1145,69825297276990),(1146,1148536666665377990),(1147,463909248217432086),(1148,463922444504735766),(1149,112713163554964),(1150,122602056810528),(1151,21103522817663573781386730943262277636),(1152,572024230469492798),(1153,572017629976780822),(1154,423386197889835033),(1155,34088551882774),(1156,6174728277),(1157,1013428127551529110),(1158,16979230772),(1159,60480052568134),(1160,192970331111500),(1161,106113677860960),(1162,77077323035185857238147232),(1163,977365238222078024),(1164,1153061708514517182),(1165,454910297179234340),(1166,8597047484457519939624),(1167,8597088054792686436376),(1168,8006751703236677795904),(1169,833250047998476328),(1170,833201119059836952),(1171,1044962121573015718),(1172,1040450275608436886),(1173,69827377872990),(1174,3691421732),(1175,572017632124526614),(1176,9445818439365110988969),(1177,833265441161150488),(1178,8006751703237483102272),(1179,6678405955158773768216),(1180,119307280056392),(1181,69827377872958),(1182,572024229194113079),(1183,10805780544),(1184,7969822186296669438016),(1185,3172948079714691497988),(1186,106115355779241),(1187,106115288473640),(1188,101715093749800),(1189,30240126607365),(1190,30239925592079),(1191,8117540287063462060180),(1193,77380144799410671112683673),(1194,105007722922016),(1195,1153060609002873052),(1196,3320765255823988736044),(1197,1148550412171165868),(1198,828762948092739719),(1199,968384434159108228),(1200,828761848849703060),(1201,7010591510957722353799),(1202,5839167556),(1203,55529901023268),(1204,8560262140434176327816),(1205,127558852092039),(1206,1153060609002799309),(1207,140754468872397),(1208,972894631259349139),(1209,571992890495336480),(1210,1144037465621381275),(1211,140200551833772),(1212,8412399913481976782872),(1213,9297843613625530097688),(1214,72846340790327503502999688),(1215,56631627382820),(1216,88520954478656),(1217,10805780576),(1218,140754468700269),(1219,9445872508951267451033),(1220,77380587521269540660576461),(1221,5704810547),(1222,572019281996005438),(1223,77379554463061318557016224),(1224,8560158544446727987336),(1225,972883634532065416),(1226,968358042658717828),(1227,118207768879236),(1228,84122774044758),(1229,100615582834820),(1230,1153027619828400281),(1231,972894631259349140),(1232,64987179116064012466552977),(1233,6493974569610265034885),(1234,571992890495352870),(1235,7969822190145161461893),(1236,33854018585810625662386222),(1237,900803498021822473),(1238,3320765255821304053764),(1239,2140029502323630850052),(1240,178676679950412),(1241,572010484829143110),(1242,34088551882790),(1243,7674768860557446594696),(1244,454910296507981865),(1245,486444291267928132),(1246,454892702644117542),(1247,51682885673030),(1248,69827377856604),(1249,571992890495377446),(1250,6644473924),(1251,9445818439364708327584),(1252,8412616123095850721344),(1253,8855464076159572877366),(1254,508960090381426720),(1255,633898146676441616215547707565),(1256,9445818464106941382829),(1257,77078319244940828349309135),(1258,4685909891719534927897),(1259,508960090515308561),(1260,454914145604223049),(1261,8255144021),(1262,218254266122244),(1263,50583239565348),(1264,8855464086055177527368),(1265,328801260268757017),(1266,201764276387884),(1267,10133700633),(1268,8412616117598292582454),(1269,563017029805252677),(1270,508960089106333704),(1271,4169401049959085973529),(1272,436899746289025041),(1273,508960089106333764),(1274,495452588020785190),(1275,68726725247061),(1276,67627213692996),(1277,10804731912),(1278,454910296977907782),(1279,4169419059958408093734),(1280,46733808017444),(1281,900799097895395409),(1282,990879888885031045),(1283,247715573369208839),(1284,314473646348514927369418973228),(1285,30240126844950),(1286,391851654179504150),(1287,563017031214735452),(1288,454892702174330888),(1289,7674624750318179721352),(1290,7674638263316085088398),(1291,72845455256526777146785932),(1292,3726571094801937383449),(1293,8523260544995784310824),(1294,936832844864536709),(1295,76773873955536453468586131),(1296,4649007398023202455628),(1297,68009493773195773224362132),(1298,83018967040070),(1299,59380406312996),(1300,9445881505702947012790),(1301,9445818464106941358256),(1302,13825794191),(1303,328789163828887577),(1304,60480052420678),(1305,495452589698629654),(1306,9445881489759491326097),(1307,508946894765105169),(1308,572024230469492830),(1309,106115691372716),(1310,1013428677844263110),(1311,8523409192380991725769),(1312,972895730301067411),(1313,1153061707440644286),(1314,1148541614467588279),(1315,8855504633851362410644),(1316,8412616123095850827840),(1317,60480052568102),(1318,1153045212618490032),(1319,109413756493959),(1320,216195324652478471),(1321,1144046262788087982),(1322,38387490413869084560539692),(1323,455617247499303311754627047497),(1324,69521204589656107308613785),(1325,7969822193993922060423),(1326,67627347927110),(1327,77379554481080115515695264),(1328,77380587521266241387438240),(1329,77380144799411771631329440),(1330,77380144799408473029337248),(1331,9445746396066469306528),(1332,7969898764533436194949),(1333,130857386434599),(1334,127004733988935),(1335,58337459990946486665846878),(1336,563012082606833700),(1337,101167352037399),(1338,7969822190145161576581),(1339,508946894630821896),(1340,633902377621486703160067424416),(1341,1040435979876753583),(1342,463926292795432998),(1343,56630687752199),(1344,9445602261634724921489),(1345,1148524020201087142),(1346,1013431976379195542),(1347,101167217582213),(1348,8855473099851636269140),(1349,463918595878494230),(1350,572025879736934494),(1351,72544330876505513857974438),(1352,9445872500154570481824),(1353,8302021240249378193558),(1354,360328106927792145),(1355,508966136420106257),(1356,1040432681274491015),(1357,68009493737162027396350088),(1358,495452589698654246),(1359,824258249356419222),(1360,70126220906302428157116551),(1361,1148541614534877334),(1362,828762946816958503),(1363,14647138180724011745284),(1364,572019282331623472),(1365,140202632265839),(1366,1080943079768596521),(1367,77378373727311667563593878),(1368,1148519072331563158),(1369,56631627399206),(1370,1148524020133732502),(1371,9298239956233342033961),(1372,30226466255621554296102916),(1373,6494006103054195196039),(1374,8855337954475728314409),(1375,8855464055267173736489),(1376,8855301925678172479529),(1377,309519165997544756919897989124),(1378,1148550409084141728),(1379,9298185943824139460677),(1380,1148524020133961878),(1381,9371972920119111884869),(1382,508942496181780497),(1383,824242854582960260),(1384,77380144799411771899838671),(1385,9408924968811891458255),(1386,1148550411634270377),(1387,4169401060404647960601),(1388,68916889114188143675048084),(1389,69827377356839),(1390,3136320334185749331972),(1391,508960089106317320),(1392,508960089911697440),(1393,118210788769887),(1394,31131979875570177766735876),(1395,14646962506250328260612),(1396,69825498669118),(1397,1837530776884428881),(1398,4685972948162437439538),(1399,99515802632324),(1400,508967237811044429),(1401,3726656680789526233092),(1402,495452590638030889),(1403,3173083187703512612868),(1404,4648863265240792809516),(1405,69826370846779),(1406,1153061708514443471),(1407,37480722248671019093557292),(1408,59929558425677),(1409,30238717452307),(1410,47832917008403),(1411,34088551653395),(1414,53332421550148),(1415,572010485097603104),(1416,1148541615004565708),(1417,4501460462632102674469),(1418,106115690905654),(1419,8043618173638918946956),(1420,45633893752854),(1421,105559626096665),(1422,558481542058721324),(1423,558478243121184812),(1424,463924642386993193),(1425,1148536666665377993),(1426,4169419068205819101221),(1427,69822679752751),(1428,15089684372816524361732),(1430,3726625152843020312601),(1431,7674750854956036792453),(1432,1148557008100139198),(1433,123617351082568498106777646),(1434,65893984345899656381866117),(1435,869299193969549462),(1436,12953329680),(1437,4501446957881608413234),(1438,508966137896763471),(1439,1787959290313760772),(1440,454911396824932377),(1441,328785314934104086),(1442,40134926139417),(1443,572019282331623504),(1444,563012082607079492),(1445,563003285440167968),(1446,1134960438116220960),(1447,288262265478955052),(1448,68725181653069),(1449,623994323614019177216954728608),(1450,4612194980717128228900),(1451,563012082607071317),(1452,1026889442101305429),(1453,1135032458007027797),(1454,33853944789827131569438764),(1455,175375997321260),(1456,567488741649006636),(1457,1153027619291398207),(1458,125357748953229),(1459,563003834994483255),(1460,30224768984008543076139012),(1461,69827176046639),(1462,69825296998447),(1463,1482876),(1464,633898146602546530435076145214),(1465,22542136057873),(1466,33853465129440271045066768),(1467,9408979020804653588671),(1468,33853243727977340482420752),(1469,14610258207224705490976),(1470,37480832969667857997201452),(1471,37480242610805455710265348),(1472,167679415926828),(1473,33852284393686771224117264),(1474,1040453574210543817),(1475,436901396496424985),(1476,981902929958609095),(1477,999917329072070806),(1478,1148557009375576286),(1479,1148557008099475558),(1480,1153061708514517214),(1481,22542136057861),(1482,25994783138088232987705348),(1483,30830781591473526803578884),(1484,463924644199129120),(1485,1153061707239137463),(1486,1148550411030372535),(1487,4685936903971114770473),(1488,118209782145156),(1489,18610672678221916912980718385530798089),(1490,30239858483222),(1493,105007051849766),(1494,172884213632027008649969336541412208074756),(1495,68726255427661),(1496,4501496501875354517541),(1497,77380661380308928101482672),(1498,68726255394893),(1499,59380540940356),(1500,9482446177196128600118),(1501,2662693),(1502,490947890895298597),(1503,69825297080375),(1504,69825297129531),(1505,1157565308946219072),(1506,1157494381789184064),(1507,454917444675936324),(1508,9445881516150925017278),(1509,12147720276),(1510,1071984270166909129),(1511,1148550411634532553),(1512,56631627014151),(1513,72846340826363998915141768),(1514,360328107062009881),(1515,572024229395554336),(1516,436892599463755784),(1517,53330676228104),(1518,4132561619851944771660),(1519,99514191716445),(1520,15053047628335000698926),(1521,247720521641435143),(1522,77078319199900433626169534),(1523,9445818460806795624557),(1524,1040449725718405270),(1525,1148550411634647206),(1526,9408924951217691820192),(1527,4575224926977527496773),(1528,132504104681649),(1529,99512312635477),(1530,105011884277854),(1531,972895727079120967),(1532,563003286044188704),(1533,55531042119757),(1534,972895723387936791),(1535,1148550411634417830),(1536,572024229395554366),(1537,1819489987478298665),(1538,571992890025566240),(1539,1040453574143320214),(1540,67708037221178442364682390),(1541,1148550411634647238),(1542,972895730301067399),(1543,972895730502393991),(1544,1153061707239055532),(1545,314465183056012789434441646124),(1546,50583642480708),(1547,1153061707239137452),(1548,1148550411030372524),(1549,1148550412104114353),(1550,454903699236519941),(1551,463926292258414633),(1552,9408924972109419585729),(1553,1040453574143418569),(1554,999917878961684551),(1555,70126220906306276918108296),(1556,53332488609824),(1557,1824027674583752780),(1558,1783495277937418316),(1559,70126220825214540153864254),(1560,563012082606932016),(1561,1148539964663324862),(1562,436900845800652817),(1563,122060220317767),(1564,122060219670551),(1565,9297978721614351212598),(1566,4612194980717128228932),(1567,9445602261633181138960),(1568,486444291670548557),(1569,68726725247067),(1570,8523395679932774949014),(1571,574473094970082794893887996036),(1572,8560262142083443769477),(1573,574473094970082798742581878982),(1574,65289669010057028514799751),(1575,67103352950434537419497510),(1576,126452360945775),(1577,8191327264457543311495),(1578,990904628701986961),(1579,436892599463739424),(1580,3800484178484821090336),(1581,463924644064911433),(1582,563005485335814217),(1583,549493036985049138),(1584,12027664488512367419431),(1585,2990405),(1586,277331515718200808123054522372),(1587,463906499438460975),(1588,463901001544548359),(1589,2089231806845254059076751080964100),(1590,56631426162767),(1591,14462814868921438027822),(1592,7674638256168252850309),(1593,1148538315999994054),(1594,88255311515560969450618884),(1595,55531511914501),(1596,1076486768202145926),(1597,119859250946199),(1598,33853944789819433645621292),(1599,77379554490087314904653984),(1600,905307647540011140),(1601,65289410679069454651039877),(1602,9408978994412817670304),(1603,55531511914569),(1604,65289927228437014676447380),(1605,455617248347862558440222941254),(1607,1148550411634352305),(1608,454910296508121096),(1609,1035941177416278153),(1610,69521536635570077278847113),(1611,77380144830940816776732848),(1612,999917878961954969),(1613,1148557009173881022),(1614,9335137974922451017888),(1615,508960090515644448),(1616,65288783476248604302254213),(1617,972895730301067417),(1618,508966138030718993),(1619,508960090381033489),(1620,69521204589664904475230342),(1621,508963389319012425),(1622,9445881489759491424416),(1623,122606351818844),(1624,463918595744276548),(1625,7969822190145161560199),(1626,30225949719762040749342724),(1627,30829748465705265861550086),(1628,508960090515800137),(1629,10268876934),(1630,6789122479188201316485),(1631,8892344059559316725920),(1632,91819355553924),(1633,572019281391935567),(1634,37480832969667857997201445),(1635,1842020078028251140),(1636,232759931426677612220204130308),(1637,161084493905996),(1638,454917444139032612),(1639,508946894630887441),(1640,1035925232349929606),(1641,77380144848956865694474416),(1642,9335065917328413089937),(1643,59380406591556),(1644,12147925126),(1645,77380144799411771564171424),(1646,6376087637),(1647,391858252256043033),(1648,131404458352765),(1649,77378373727310567045292180),(1650,314467298897634611162333487129),(1651,53330676228118),(1652,549493036112338997),(1653,77380144799411771899830473),(1654,990910679573143685),(1655,77077913344508114605703313),(1656,76473450434700800018350225),(1657,1031423831812808852),(1658,53881573171255),(1659,8302025743298712903840),(1660,1085491219885859020),(1661,9445881516150522241214),(1662,9445818439364708212889),(1663,64987179224159199817810068),(1664,1148544912465641638),(1665,1031430429688012948),(1666,42041724001885539835292774635983650992),(1667,118761685901462),(1668,436884902143926289),(1669,1153061707239088283),(1670,4686035998007800373303),(1671,9445746397716005126337),(1672,122060287959175),(1673,328780366661992465),(1674,508960090515251217),(1675,495452588557656105),(1676,68010268698602297154412704),(1677,572025879736934462),(1678,77380661308244735987212496),(1679,1139534415481462938),(1680,7969714099905612644361),(1681,1148541614803345562),(1682,65289669010057028514816133),(1683,571992890495352854),(1684,571992890495377430),(1685,508967236401635369),(1686,53881573171250),(1687,7674768869354546274440),(1688,8892253978219376681096),(1689,77380661380308926490812592),(1690,1062977070777794597),(1691,1049465172316979241),(1692,69521425955105635424600198),(1693,990898033041555609),(1694,70126220762165797121491079),(1695,508960088569397265),(1696,72846340934460285912645768),(1697,65289410679057909309161607),(1698,65289410679070554162667655),(1699,1139543212245655772),(1700,9335137974922383720601),(1701,13503584177088541343783),(1702,55617339958283929771786334),(1703,9408708772936409096342),(1704,1040432681274646678),(1705,7969961814377993674887),(1706,1144037465621381325),(1707,8302025743848535490655),(1708,65289410679062857581273238),(1709,68009493773195773224362134),(1710,53332555767860),(1711,423386197419933718),(1712,99516071190662),(1713,1144046262788145329),(1714,47834460635158),(1715,1837528577726980174),(1716,38386715538020300621275180),(1717,88859848212345678522023942),(1718,436899746759057433),(1719,34155954870293305093595161),(1720,79171347292193),(1721,83569393803297),(1722,1139543212715376833),(1723,110016271317448632945680421),(1724,123709689569481),(1725,1153061708312797356),(1726,14832804046),(1727,4543789653634645879776375574003857),(1728,9408852905718818726041),(1729,131957436235919),(1730,1148541612991111321),(1731,391858251249369095),(1732,12027736547755672788998),(1733,1405115744344913376794941379945371489070530564),(1734,968375087236718727),(1735,64684283618913795192324247),(1736,2048763556633712892450439201701892),(1737,184668477859242001),(1738,534855083523314630902685024391),(1739,490936345016475718),(1740,572025879535558743),(1741,68725987008597),(1743,6752269527285920596103),(1744,3210102794234831781907),(1745,77380587588826833874059412),(1746,4543789653634645920312620712378516),(1747,37480242601799905723433038),(1748,64987179156600257604927636),(1749,572011034853392434),(1750,12839492372788973043793),(1751,114905475432480),(1752,122609573044256),(1753,1148557009173881015),(1754,1040449724912705683),(1755,1015908),(1756,77380587593332632860598448),(1757,1040449724912705686),(1758,8117540287063126081677),(1759,8117540287063126179988),(1760,9445818439364641030297),(1761,1148557009375518910),(1762,139104395829441),(1763,9445818439364641202336),(1764,1148541612991119543),(1765,55529028624425),(1766,1837521980522930254),(1767,463926291520200745),(1768,1153061707843379407),(1769,136129065544298844013302790117086199996422),(1770,55528894382085),(1771,463893304023654407),(1772,1148557009174143198),(1773,463901001544704022),(1774,2990417),(1775,47833453633555),(1776,463918595274121235),(1777,2576145827059595889961264136372228),(1778,3959873574),(1779,463901001477644326),(1780,761192459464155268),(1781,495452590436966473),(1782,495452590638293065),(1783,47832447000584),(1784,139103322218702),(1785,1148557009039884481),(1786,6644531285),(1787,423386199231766547),(1788,9445746396616225063105),(1789,1085491219550249153),(1790,255042852133805447216663412740),(1791,17115717215089039464917264092310323204),(1792,4649011904371877331020),(1793,508962289807368260),(1794,508962288800735305),(1795,47832447107091),(1796,563017029335531597),(1797,4543789653634535239848178455068820),(1798,391859902127611912),(1800,65289927187903518518485139),(1801,68009936535594184767242373),(1802,139652338819167),(1803,563012082741321764),(1804,1080973868241920017),(1805,110016824881920224040419396),(1806,563003286044188752),(1807,37783101318056913930887174),(1808,1148541614467629206),(1809,9445818456959444689056),(1810,53332421533776),(1811,62127776063527),(1812,1148544911525994665),(1813,307043285955912527111399260236),(1814,14757823148216879308818),(1815,84023517582450822507331602),(1816,999917878961823879),(1817,999917878961578119),(1818,69826371084375),(1819,30830486416546749686530052),(1820,46734747738117),(1821,38386900045993434027507756),(1822,123709689569425),(1823,53332622811168),(1824,240187571441019956135555612716),(1825,117107988676740),(1826,70124486763723117422649479),(1827,30829305680793252013326340),(1828,9297992271997732044824),(1829,191870819483724),(1830,117662039179350),(1831,1071983720276877513),(1832,7896107245602079424593),(1833,8412679160296561352741),(1834,9298059812248247607377),(1835,508958989997170729),(1836,990911777272537221),(1837,1567320846489067599),(1838,21762140573662811898560516),(1839,7969822195092963901585),(1840,17531416839961858464342022),(1841,4575224925327924543566),(1842,508967237542551600),(1843,139103053660364),(1844,16980353230),(1845,1153027620231053457),(1846,495452587550908438),(1847,572013781216305199),(1848,999917878961954963),(1849,55528894382121),(1850,77379554481079565961142425),(1851,67103352950413652806238343),(1852,3542193746401240399948),(1853,477901076598062975933941399685),(1854,631421661064923781390836826246),(1855,9445800424966601416864),(1856,65289410719601851297374341),(1857,38388006877664403509403701),(1858,572024230469533775),(1859,55531042127945),(1860,572004986935435337),(1861,1783478785128718412),(1862,13503521126143398363185),(1863,1148548761762848940),(1864,222854899623056136557652131844),(1865,990909029500002437),(1866,391847256133115929),(1867,68725986992210),(1868,572025878663061566),(1869,10810242428942808555524),(1870,454892702644117512),(1871,391853303446970393),(1872,30830929165428868883472390),(1873,968375087236694169),(1874,4095641109555126394930),(1875,463904850171043881),(1876,463901001410486280),(1877,7969822190145161552008),(1878,29017540449518823783596048),(1879,309519165997544756920166334510),(1880,216195324652494865),(1881,65289853400915678338285701),(1882,3210048751038498021398),(1883,391851654179504153),(1884,549493036447842323),(1885,14647264289761727758386),(1887,6789122479188201242757),(1888,423386199232012307),(1889,65289927318509556509859976),(1890,65289927187904618030112904),(1891,84122639843460),(1892,7969682573058617966726),(1894,9445746397715535364256),(1895,572008833883758630),(1896,391851654649405465),(1897,162181857787941),(1898,2072628),(1899,6778798125),(1900,224854490390574),(1901,29319882602901321105711150),(1902,70125630574459423940616337),(1903,31131795439656287464644612),(1904,4612091385279905538094),(1905,3800484189480675614761),(1906,25993934493259411985842180),(1907,1139543212245614785),(1908,436884902143983641),(1909,161082346160172),(1910,17531343052985563626119172),(1911,68726725238869),(1912,7932955736791659626649),(1913,1004372540053184550),(1914,328789163828871193),(1915,38085295888475773427105836),(1916,1035941177416278183),(1917,279808000370424894123485380652),(1918,486445391383273513),(1919,4612194981816908029993),(1920,4685981954812271992864),(1921,4686036006804967137335),(1922,162179173105668),(1923,255045269358156281734655688708),(1924,2576175538225075449395465706487852),(1925,549710667369576943814858579993),(1926,572010485164728400),(1927,4685981954812607651913),(1928,7969952812678377578646),(1929,34156176249234388490338350),(1930,508966136688746544),(1931,1035941177416278159),(1932,14647043587536429703177),(1933,17531453733450004876681220),(1934,563003286044237904),(1935,563005485268770889),(1936,549493033964593171),(1937,105011884073051),(1938,572024229798355023),(1939,314465485176787228646323568644),(1940,68725584339012),(1941,563005484866117705),(1942,37936372719621),(1944,15053115190025522962517),(1945,454917444138770437),(1946,139100435546166),(1947,436891499951816712),(1948,1787959290783539204),(1949,69826370871355),(1950,2069028635076703945660931598630918),(1952,2324505951910792208401),(1953,40134926082070),(1954,549493036112338963),(1955,563017030879060045),(1956,360328106927792153),(1957,68010268698602296885641361),(1958,283753167957860360),(1959,143617668984422448746939432964),(1960,423386199433338905),(1961,68726725271643),(1962,15053106176229332729888),(1963,14610393325660497461292),(1964,855784546662424726),(1965,3320765255823988760622),(1966,4612194981816908292169),(1967,508967236401504301),(1968,62129789599789),(1969,454907547997511750),(1970,436895898468458528),(1971,279801652587471656091688247340),(1972,391843405828792327),(1973,1153027620230922289),(1974,30829748429675369062522886),(1975,4575301489820795904048),(1976,563017031214809165),(1977,52232104517700),(1978,8412706195644597207193),(1979,572019281995808830),(1980,463926292795531271),(1981,563017029469773901),(1982,508946893221715985),(1983,8117540287059636330629),(1984,92364815900697),(1985,139104060448961),(1986,554661822953434477520529596566),(1987,67627347927078),(1988,572019281996005414),(1989,508950742586228783),(1990,14647106637931078631428),(1991,56631426015279),(1992,65289853400911829846261893),(1993,7969898772232433369169),(1994,62127776071725),(1995,64987179224159200287596694),(1996,11073413173),(1997,8412706195643724668980),(1998,869299194036486193),(1999,47831507476487),(2000,391858252256043027),(2001,1148557008301703358),(2002,62128782958640),(2003,508942496181723153),(2004,123616465476733266517180420),(2005,52232909922372),(2006,3763586205431351590988),(2007,9408663735841026416790),(2008,454917444139106381),(2009,441403896880578610),(2010,4888635183343634662821144357437576),(2011,4575224926977527496780),(2012,572025878461669447),(2013,1012661249297608006050383077380),(2015,123314603001751481291939888),(2016,4685896367724969664520),(2018,88859811120683203371794438),(2019,123709890969806),(2020,15101305038),(2021,77078356079876674463203382),(2023,274849892356520640150032039990),(2024,10773389486384832880644),(2025,55617339886213690410459230),(2026,1044962120432017543),(2027,30225949715258441121996806),(2028,2028476196176672308781893372026902),(2029,37935298846725),(2030,450407797197316118),(2031,508966136890007569),(2032,9482765964655509372982),(2033,558481542058745902),(2034,869295895434592406),(2035,72846304040972138493558980),(2037,76473450434699699231654041),(2038,30226798351064124178899015),(2039,118478493701241618152095750),(2040,1015860),(2041,54168616924539339162553746534389137414),(2042,31791295806298546339615226164111533334713745162246),(2043,62129655373895),(2044,272377942098461808596523040772),(2045,161085299392611),(2047,77380587593330982452273328),(2048,824258248752439446),(2049,1825632291587963895034968969199622),(2052,65289115526649130328965268),(2053,1139536064882180192),(2054,15053115172981817532478),(2056,314474250221092894978391728190),(2057,508966136890007593),(2058,77380661294669605875671081),(2059,1783487578738401321),(2060,2072676),(2061,139091778019365),(2062,1139534415615606988),(2063,572019281391763503),(2064,1783494178157273166),(2065,7121258454154327015448),(2066,2576009637333004807194080471728132),(2067,1825632288867770111421064421892102),(2068,8523595835),(2070,30226281806193013062418436),(2071,30240126869509),(2072,106115288473652),(2073,68726725247027),(2074,171522917990568800625094639678160122585094),(2076,302088200883751101919889047596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2700077,get4 s2700077 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2700077 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x361a0bbc06f1061 0x10d459e421b8562 0x8d62f98f531c02 0x93e1ba82991959) (w 0x5ca029c05307c5 0xcc1f1427b84ee 0x1cd413d8754857b 0xcae179883284f7)) (q (w 0x5f42d8c6df049d 0x2512356c2f90c03 0x1c461ba836f0692 0x1a446ec866f1b45) (w 0x194a38bc5970d6a 0x112c337812f1aa2 0x4be2cb85950d6a 0x89c18b8d8f05bd))) (q (q (w 0x2646b547199562 0x22c2f38bd28ea7 0x1ece1bb87ff13d2 0x21c617582e90ee1) (w 0x1d624a8c5bb03a1 0x1712584c319063e 0x2443fa4b0b849a 0x188c36b47f589ea)) (q (w 0x2cf60bd87fc9657 0x2e9e0b4858708ee 0x337a5d4cbf31211 0x205441a8bd3894a) (w 0x148c2808e010872 0x1ac43314c8d9212 0x323664688469b0f 0x369a6c7c4150975)))) (q (q (q (w 0x129440c8bd30872 0x1aac5d489090a02 0x32365d48c8d106a 0x12946c7cd8f1c01) (w 0x36765d489090a02 0x20e2705ce0b10a9 0x288c09f80511c1a 0x38c705817705ee)) (q (w 0x260c03784c30966 0x367421c8d6501e6 0x20fa646cc8d1752 0x1a6456c4d9d9752) (w 0x3836071817f1c17 0x210a707c8710ee2 0xb8c6a881bb0b8a 0x10e421f8d6501e6))) (q (q (w 0x242429185011c02 0x21c448485151c1e 0x25864b089769acb 0x32346ce8ba91ac9) (w 0x3236473800e9753 0x38c4b08f590216 0x21c4071817f1b3e 0x36760ec90009acb)) (q (w 0x383e04884f50289 0x38025d4cba916dd 0x2424280851f0a46 0x20ca5e9cbd30872) (w 0x1b941274ba99752 0x4bc36e87169d7b 0x1b7436a83551bb2 0x147c41f412f85e2))))) (q (q (q (q (w 0x43c4b147179212 0x2c141888da092c7 0xb0c25d801b13ba 0x1cbc252821b0562) (w 0x2e1e5c388148623 0x2d065a080fd1fb9 0x20da5c3cb87107d 0x248c49f8847190a)) (q (w 0x40647bc8b8e9b43 0xc1c12a83469d97 0xd1e1438acd0cd2 0x5ec42387fd1d96) (w 0xd941148f66959b 0xb7c797c32d12ee 0xc646c54f3f83b6 0xe242ce89dd056a))) (q (q (w 0xc4441a4d8b8976 0x154c6e6851d0f3a 0x3d9e5d489090a02 0x2e3e80c8d8b171d) (w 0x5ec56687fd068e 0x1e042bd8579094a 0xc447b388471b42 0x154c6e6851d0f3a)) (q (w 0x2e1c48485011752 0x2b36037854d0e2e 0x2a2c00780111571 0x35fc6c580f30216) (w 0xd1c79f87fd1086 0xbc425284bb171e 0x211c4188acd1b3e 0x1e7418887171b42)))) (q (q (q (w 0x1e042808ba90a3a 0x15e42bd85531b9a 0x12cc261806f1212 0x367e2a68b871ece) (w 0x210c6bf83b31449 0x3b2c1a38f3f0ffa 0x20c41788acd1b3e 0x15e425284c30966)) (q (w 0x211c6d087810af6 0x14743ce83111ece 0x14045d485531b9a 0x153438b8b871212) (w 0x3cbc5c7434780de 0xbc4007803112c6 0xd1c06b80e11062 0x36842bd84a5108e))) (q (q (w 0x1e74188806f1ece 0x14042a98dcd0a3a 0x153438b8b871212 0x363a1a3c83f1752) (w 0xc443dc47178a02 0x140438b8e5b0f7e 0x61441b4311894a 0x2b360ba8836944b)) (q (w 0x20d43b88347144a 0x2e3e39d81a0970f 0x2e1e5d48321170d 0xacc05c822d0651) (w 0xb0c3bc873902f2 0x6c00c87bf0252 0x10d42208e5b002a 0x12945bf87170976)))))) (q (q (q (q (q (w 0xd1c2bb8ba91212 0x1bfc0e982568033 0xd8c1af831f0e8a 0x10fc3db82b30b7e) (w 0xb0c3c184390882 0x47db85290252 0x2dfc20a80150036 0x2e1c40a84bb0032)) (q (w 0x2424280806f094a 0x661a385771752 0x74e4268ebd10e5 0x74c5668d85109d) (w 0x74e49185771306 0x221a3c1c7e91121 0x74a566c9351ab2 0x74e1a3801900de))) (q (q (w 0x74e0e983211751 0x220a38bcf730e2d 0x165427a84bb0e26 0x12940e988830dba) (w 0x640bf85150a9a 0x20c2389c909068e 0x1c4c0e98847025e 0x5fc28a854d00de)) (q (w 0x6648483470032 0x4be43985b11105 0x224c00d82351969 0xbe4370892d0976) (w 0x24427a81470b2a 0x74e2bb854d07a6 0x24b437a8325171d 0x20e438b837f0702)))) (q (q (q (w 0x134407980ff03a6 0x14540378e010872 0x129410d85770a02 0x2f4c40a817f0a46) (w 0xd1c4848ba90032 0x74e5d4832102ee 0xc4211ac9510d1d 0xd1c2bb890903a6)) (q (w 0x35aa00ccba90032 0x6442441d38b3a 0xbb40c287108033 0x21c417988728623) (w 0xa9c7148652868f 0x326c1b684550522 0x2184437834f0dbe 0x1dc45f9809b10be))) (q (q (w 0x218204dc9090a3e 0xd1e1a3885f05da 0x12ea04dc7710136 0x16c62528cc71fb6) (w 0x16c42c284331b99 0x133440c816f0b63 0x242428f809b11d6 0xdaa04dc019094a)) (q (w 0x1c5e55887138532 0xdb414882990e31 0x207441686df069e 0x36242c247199036) (w 0x546638dff0f2e 0x3ec80181690252 0x3dc25284cd10bf 0x20dc58a871690c3))))) (q (q (q (q (w 0x3cc25d8861025e 0x1294261871911d6 0x147428f85170ee2 0x217a097c0191212) (w 0x1294266892501ee 0x81c0168da28e2f 0xdc434882a70412 0xbb444188750dbe)) (q (w 0x1447c94207962a 0x224238cc1290b0a 0x24742ef83891bfe 0x200242fc887094a) (w 0x144047812902da 0x81c443885f07ee 0xddc35483a30e2e 0x3ec07b84bb099a))) (q (q (w 0x1474097892511d6 0x242428a85170a3e 0x1dc400c806f094a 0x15dc25984c309f2) (w 0xfc46c5891e825f 0xddc1ea881f1d42 0x2dec22c843312ca 0x12cc26184f90b0a)) (q (w 0x129426683a30aee 0x40d2103c51d0a2e 0x35cc103471786fe 0x133401d87711212) (w 0x4bc6cd88eb094a 0x12e204dc0190136 0x133404d816f0b62 0x64252812f11d6)))) (q (q (q (w 0x4be7a888148137 0x1b4204dc0190136 0x5f4642420788a2 0x2494426884f10ba) (w 0x5f438945b1823e 0x1804441834f1562 0x47c49288eb01e6 0x1ad2300c06f0b62)) (q (w 0x2f0c44987138c26 0x161423b880090c3 0x3a48fc16902f6 0x4fc07080d712ba) (w 0x13dc06b814292a3 0x21403c8091001e 0x2ac4430891f12a2 0x130c25988eb01e6))) (q (q (w 0x180444a88730aee 0x242428a851f0b62 0x16c608f806f124a 0x1c142d385050d1d) (w 0x12ec00d902d0a0b 0xac41e98601925a 0x1c5e38b84ba90c3 0x3e144378861114a)) (q (w 0x404356817d099a 0x12cc47580f301fe 0x147c2bb84a50986 0x26c2d881771212) (w 0x129438b45b18032 0xac430046ad8a3e 0x16c62d888368c03 0x12ec1618dd50a09))))))) (q (q (q (q (q (q (w 0x1c5e36d87128a0b 0x211a430cd5d1211 0x275a437c9090a3e 0x5c46d7495182e2) (w 0x2441bb87b307ea 0x21d444086910bce 0x2ac438b88448f67 0x3cc25d87b305e2)) (q (w 0x1ece25284cd0746 0x18024aec32d1369 0x14543d9860181fe 0x23ac01d86ad0a3e) (w 0x242443084a5099a 0x21bc04d80190b62 0x362c43e47b382ee 0x10cc1fa8ea10bca))) (q (q (w 0xe8c2c28b7b08b2 0x129425d8377099a 0x1e746c58dd290df 0xd8c334843b1d42) (w 0x147c28b803b0afe 0x2ac25bfc4bb0a3a 0x1794405817b1426 0x24443782f107ea)) (q (w 0x116425d83770746 0x10cc5bd8ea11b16 0x21be25284cd0b0a 0x13dc40182f11cbd) (w 0x12cc5bf886f10ea 0x145c07985770986 0xec356851d0a3e 0x218425284cd11d6)))) (q (q (q (w 0x5dc04d811f1212 0x642d887b312a2 0xec356851f0c02 0x218425284cd11d6) (w 0x230a04dc0191212 0x25822d8c8690d32 0xb8c0ec88e515de 0x1dc441a8ab105c2)) (q (w 0x20cc00c88eb01e6 0x1ab6350850a8c03 0x180441988711069 0x3e12300c019025e) (w 0x130c25988551306 0x359467989e88f67 0x12ec0718e0d1c1e 0x3cc03784a51096))) (q (q (w 0x400c41c484b8a2a 0x3cc2528e0f0976 0x3fc28d85230076 0x212e0bb80e31096) (w 0x20c2434c26b12a9 0x1bc3d9884b05ee 0x23ac25284cd01e6 0x236a3d9c8331212)) (q (w 0x220a425c6dd0dc2 0x1ecc5b7486f959e 0x20cc00c809b0c02 0x1ece00d902c8c03) (w 0x254646287e91185 0x36924aac09b107d 0x14143d94a139976 0x1ece25d84b90586))))) (q (q (q (q (w 0x20dc41a87f902e9 0x4bc4aa87710136 0x1fa446b41758032 0x17044214b7f958e) (w 0xb9431181bb03b6 0x2e1e34589771af6 0x1d6413a86290cc5 0x3fdc1c48e370e02)) (q (w 0x186411488451082 0x1ecc1598b870c26 0x21023d9c5f10976 0xeac1bf88430fd2) (w 0x211c36e86b50f66 0xec1d180f30ee2 0x145425d84cd0642 0x23ac07b84a50972))) (q (q (w 0x25540ba8815106a 0x6409780190c02 0x20dc17c8ebc825f 0x2554037883102fe) (w 0xbc441a4175825e 0x20e404884f5028e 0x356c45247b381e6 0x220a5c3c11f1c92)) (q (w 0xdfc80c8b7f96fe 0xe8c3d983d30756 0x260c0bb84a50976 0x6447584cd0642) (w 0x129404d8955025e 0x2da204dc60102ea 0x24b4282801b063e 0x12ec04d82b101fe)))) (q (q (q (w 0x133401d83210972 0x1294300817511d6 0x66424801900de 0xd9204dc6290cd1) (w 0x742097c33304ea 0x381c5828175849a 0x18061c083e08a0b 0x3cc23d9c0d3001d)) (q (w 0x385c7504955998e 0x32fc1bf8031108a 0x34c41f8841001e 0x63c0d288351fca) (w 0x340c16388e702c2 0x1a7c7bd855b0ab2 0xc1c2af4b8f8032 0x20d22afc59d1a36))) (q (q (w 0x13440d280f31fca 0x14540bb8b8f058e 0x1fe425284bb0972 0x157c4aa8f3c971f) (w 0xdfc1c48031108a 0x20fc420800f197e 0x37407588350d32 0x156c3cc8777094a)) (q (w 0x1fe42ac869f1ef6 0x12ec40a8b8f0032 0x205206ec861094a 0x37641b80dd1682) (w 0x20ca2afc0d1001d 0x2d0449940dd81ba 0x3741a3883300de 0x3764198b6f02ee)))))) (q (q (q (q (q (w 0xb5435e833b0469 0x16dc750423585a6 0x1b021a3c6a90d1e 0x218625284cd1f9e) (w 0x218407f82cb068d 0x1b0401d843b2052 0x148c28d84bb099a 0x1a7c474890911d6)) (q (w 0x3745b78019094a 0xb2e375831081bb 0x2da06ec0dd1065 0xdfc53888450dda) (w 0x20fc51188411072 0x244c1638d03031e 0x1a3a05bc0190aaa 0x38c05b43479fda))) (q (q (w 0x374456817716de 0x2de419883700de 0xdaa430c17d01b9 0x3cc09f82c70402) (w 0x6447488eb065a 0x1bc45680b710c2 0x38c5b7817701ba 0x2de419883701ba)) (q (w 0x3dba06ec4f51a89 0xe1c31b84b704fe 0x1be43a887ed1e62 0x7443a3874f0ed6) (w 0x16f412882b7007a 0x134448182d305ae 0xe0425d427f894a 0x21861c08e90870f)))) (q (q (q (w 0x1d1c3b58e390df1 0x10ec2de825103a2 0x3fc3638ecf0d4a 0xec0378335127a) (w 0x6447584a5099a 0x12941c48fba915b 0x3cc42ac8fd900de 0x6434f8f7b094a)) (q (w 0x3a1c25284bb016e 0x129440a86991082 0x1a6443e490396de 0x12944aa84bb0712) (w 0x369c48449338032 0x129440d893314e3 0x642ad85590aaa 0x2f440e949339206))) (q (q (w 0x21025c7c8271052 0x25541c48ba98d32 0x12ec798874f171e 0x132c00c806f094a) (w 0x240c0798d510d32 0x29c40bb893310e2 0x156c2ac8555094a 0x1bc13f49038032)) (q (w 0x2c142ad85590aaa 0x205213fc019066a 0x240c05b827f01fa 0x20a43f4882684ff) (w 0x24ce31686c29207 0x20e24aac37f1751 0x255441f8a239446 0x129425d898305ee))))) (q (q (q (q (w 0x9fc0bb80190aaa 0x2e3e6a8884294e3 0x9fe13f80e314e1 0x29c644f8e0f1185) (w 0xd1a5d4c41107c9 0xd1e252869f0a36 0x255625289550975 0x29c617b869914e1)) (q (w 0xe245b7851b1759 0x129426680f314e2 0x3b5c52a4a71882a 0x292a5b7c59d0d8e) (w 0x2dbc19b86bb039e 0x374c065859d0d1e 0x3a8428b84150206 0x2dec21987210e92))) (q (q (w 0x145c6d281690b0a 0x12ec20a8a710aee 0x1bc26184b31212 0x133401d80f31782) (w 0x2dc13f88eb094a 0x5dc17b811f0032 0x35424aac0e312aa 0x21c640d882910e2)) (q (w 0x331c3ab87af1b55 0x3dc1c0837f0d52 0x5dc1d5887112ca 0x133401d80f31782) (w 0x2dc13f88eb094a 0x3ec20bbc9550032 0x32c18748718b3a 0x146c75085b70d1e)))) (q (q (q (w 0x24ac7bd843b1212 0x1294266803b0d3e 0x4042187c01911d6 0x5440a812906be) (w 0x1efc7fa4a71882a 0x2f0438287570f2e 0x1d5e25284cd0076 0x25542528a710999)) (q (w 0xc3c48484150eae 0x2dc13f88eb02ee 0x3eda187c9650032 0x1d5e1d88a390d4a) (w 0x23ac18780f71029 0x1a187c27f12aa 0x29c6252902d1b22 0x29c400a8bdb126d))) (q (q (w 0x2424187893701ee 0xec4aa817712ca 0x9fc47584a5099a 0x2dc13f88ad016e) (w 0x1ed446840b79066 0x9fe1788a2282ef 0xc3e37384870b2d 0x258a3dac6ed138d)) (q (w 0x1b9c44a48ad865a 0x1fa442149378dda 0x25562688a8b0746 0x1ed44228c8b171d) (w 0x20dc4aa80f30996 0x12941bf88410642 0x157a4aac019016e 0x9fc6ad80dd14d2)))))))) (q (q (q (q (q (q (q (w 0x260c4aa88391272 0x3edc00c82f10aaa 0x156c2ac8555082a 0x20fc48489650032) (w 0xd1a13fc0190aaa 0xd1e1bf86a9056a 0x198a13fc27f1069 0x2c2c71d455f8c5a)) (q (w 0x2e3c18e8d1b0c4a 0x211407984cb064a 0x339451287b51fba 0x9fc2aa8815106e) (w 0x6434f83211ef6 0x642aa883f016e 0x2556190883684ff 0x9fe13f82ed016e))) (q (q (w 0x156c2ac855517dd 0x242413f89650032 0x9fe0378831106a 0x1df481483210679) (w 0x1a7c7bd851b0ed6 0x1334495843b04aa 0x129447484b9094a 0x288e13f80b70032)) (q (w 0x76c44882cb11ad 0x2c2e0c5871094e3 0x15dc17887111599 0xc7c15a90388e23) (w 0x1eec19b86a5000e 0xec20a84a52022 0xeac1bf83811782 0x40c15a8ff296df)))) (q (q (q (w 0xec438187950f32 0x356c18f88a10662 0xcb416e898303b6 0x15dc20a901116de) (w 0xec07982f1023e 0x3532081c4a5099a 0x15dc3dd8a710d4a 0x20dc3758b0a8f77)) (q (w 0xbc41e983ab16fe 0x1bac5664b0b8746 0xbc42bb8b870e22 0x22443f7891c8e23) (w 0x1fd46a883f71126 0x62c44389350122 0xe8c0818b0b0e22 0x129447580f3099a))) (q (q (w 0x9fc05b801900de 0x15dc4b283771446 0xd7c094410385e2 0xf5c8088b6f0e23) (w 0x129426684150032 0x1fbe05b827f11d6 0x1f1c07b8fd70e21 0x2054388c03b082a)) (q (w 0x1f1e2bb84152022 0x623face5b076d 0x129426680b70f8e 0x29223e3c27f11d6) (w 0xbb43dd47838f06 0xe041bf83ab0f06 0x13341d180f307a6 0x24dc4e347bb894a))))) (q (q (q (q (w 0xbb416588db144a 0x3fdc71b491d906e 0x1fa444783891bc6 0x6440e80f71122) (w 0x133401d83a3016e 0x1d6a3f4c8eb094a 0x89c31686a70452 0xd3436386c5201a)) (q (w 0xbb416e832d0692 0x24743ab8a710fd2 0x3cc2bb84150032 0x247625284cd11d6) (w 0x28e4201824d1665 0x1fa44c683b11f12 0x13344b284150032 0xcf23f4c27f094a))) (q (q (w 0x247249ac7510efa 0x6447587c70f76 0x40c4b28a2304fe 0x1eee0d082c28207) (w 0x247618f87c7856a 0x1fbc6e680070e86 0x23ac01d80b700de 0x64744837f0702)) (q (w 0x1fbe13f84a5099a 0x5a4524c5851189 0x51a538cc9d1aa2 0x5f40638a751bd2) (w 0x3cc178811f000e 0xeac27b87ef0f06 0x130c25983d30702 0x47c08189651446)))) (q (q (q (w 0x1294266803b0746 0x1b1a003c27f11d6 0x1e6418f833114aa 0x258c5094783882a) (w 0x145c808832d1306 0x258e17884c30966 0x29223c1c3b10f05 0xcb416e835f03b6)) (q (w 0x3a84219843b0d8e 0x10545e089630f06 0x258e01d80f305e2 0x235c46a817d1939) (w 0x284e1788d511122 0x229445186e919f9 0xac7634a49910e 0x11642c281691b4a))) (q (q (w 0x179c10b8e4507ea 0x211404882f1054e 0x3274463402b9f6e 0xac28b88c902fa) (w 0x284c1d88a49106e 0x10541bb84c30966 0xae07983a305e2 0x35c36388ad001d)) (q (w 0x3a846d2843b01c2 0x2244462851702fa 0x3f4c17884b31aa2 0xec00389630056) (w 0x130c47580f3099a 0x9fc05b8019094a 0x40c4b284151446 0x3324481400785e2)))))) (q (q (q (q (q (w 0xe8c1d589510a2e 0xdfc25284cd1d12 0x4042015c4150702 0x1c4620a88250e22) (w 0x1614456c35f0d8d 0x1e0c75084330876 0x2f0438885170f07 0x1294266803b082a)) (q (w 0x10cc538471191d6 0x3a8444888d711aa 0x5b404788009207 0x224c42f87191f6a) (w 0xddc26184b3103a 0x1294266803b0746 0x5a46d7471991d6 0x179c64e860b084e))) (q (q (w 0x182e416882b1aea 0xacc37e8f8f0679 0x37fc00d82c30d16 0xec46e687810c16) (w 0x3cc28a8d511206 0x145c41c87190076 0x129426683a3107e 0xac511871111d6)) (q (w 0x12cc26184f90032 0x259420a80070206 0xbb403780b704fe 0x105403788390e32) (w 0x145c25984c309f2 0x25940158711107e 0x288c0818007016e 0x3e7227cc01904fe)))) (q (q (q (w 0x19a40b4860b865a 0x10cc21d85850d8e 0x1fa41768fd31d42 0x1c4441f851709f2) (w 0xec07984151446 0xac47584a5099a 0x25940818007016e 0x1e41a801904fe)) (q (w 0x145c20a8bc10f05 0x1c484402b8076 0x40e2418656800f 0x2dc19087ef0975) (w 0x13e600384a51f02 0x3dec25d851b068d 0xaba1a3c4a50d3e 0x33543758c9d155e))) (q (q (w 0x248c0c5834710ba 0x2dc00c84f9109e 0x1334079884d0ee2 0x1bc00388eb094a) (w 0x1fd2157c51504fe 0xcc43ab87950f7a 0x5fc7f5831f10b6 0x217425d84152022)) (q (w 0x1dc405b80190642 0x23ac25284cd0076 0x214428a857704fe 0xd1e003806f055e) (w 0x3740a18a751d8d 0xd1c42789230316 0x1dc4157885109ea 0x1c47580f3109a))))) (q (q (q (q (w 0x129425c827f00de 0xabe11881a081bb 0xad43a183478586 0xe041bf86a91b9a) (w 0x13e628b84a51d12 0x1b1c305c60b0cd1 0x3f4c75084330876 0x248c0be8c9d10b6)) (q (w 0x217427c802b109e 0x147c28e851712ca 0x3cc42687710032 0x9fc47584cd0076) (w 0x2dc25280dd10aa 0x129425c806f000e 0x1a3c74387ae800f 0x8d4169874f0d7a))) (q (q (w 0xac425284cb0756 0x37620883dc8057 0x3fc38288610806 0x1bc01584d1070e) (w 0x2dc00384a50436 0xae00c855b0ab2 0x1e5434785bb076d 0xb54169874d0d7a)) (q (w 0x8d62ad84cb046a 0xb0c20a801b1359 0x8d426880ff0976 0x1bc2ac855b0056) (w 0x64252821b0562 0x4032015c007016e 0x1c144ee87550676 0xb0c814801b0462)))) (q (q (q (w 0x23ac07f84bb082a 0x86c158802b137e 0x1c05b8019094a 0x172a003c4a50972) (w 0xe541f9401994a6 0x8dc5a7402b891a 0x2aaa05bc25500df 0x8a44ac421b8a9a)) (q (w 0x9fe0b889f0846b 0x29721c3c41307b9 0x177c69e43b78c4a 0x1aa60c0836a89f3) (w 0xb1a388c9f9141d 0x2dac2af471981c6 0x1dc60a780ce8eaf 0x170227cc07d09f1))) (q (q (w 0x3aba3c0c6290396 0x3aac00747838bf2 0x389c72347e994d2 0x19ac21b86628fdf) (w 0x21363238dd88feb 0x213e30683930b65 0x49242ac2750abd 0x188c2e6485b80ae)) (q (w 0x217e32383cc90bb 0x7a2475ca4f001d 0x9ac334425984b2 0x242622983f29207) (w 0x248e291851b12b1 0x2d824a8c5a70975 0x259616a8963849a 0x124c2cd49bf9d2a))))))) (q (q (q (q (q (q (w 0x27e6247868093e3 0x2b3a213c42719a5 0x37f2509c1471d56 0x7344d74a238766) (w 0x21761d1885c935f 0x19a2524c6830d89 0xc7c0d04a7188ee 0x3bac0d04aaf8586)) (q (w 0x1f7619787dc959b 0x102a567c05b198d 0x2cce2438b0b8926 0xc1c5b7c2311639) (w 0x184c51d836c96f7 0xf8a5bfc2ed054e 0x119c7db4b8788e6 0x2eb676981d0971f))) (q (q (w 0x2a525e1c1972049 0x1a44f64a9588e6 0x1b4c22a86d497a7 0x2dce0b68b7288ab) (w 0xfd25edc9850f95 0x18fc33f4bf38742 0x370c5bb8678990b 0x8525bbcc8f0c7a)) (q (w 0x97c3294c8b928a 0x6600c85ce997f 0x40b266ac4991ffd 0x3f441a4ce5856a) (w 0x33f6157892c99e7 0x144a241c4831909 0x18fc1de4c8582aa 0x21760dd885c877b)))) (q (q (q (w 0x1612681c6530da5 0x5ac0944d3d88c2 0x1c045844d4580ca 0x356602a81269a9b) (w 0x1ad2681c4551a05 0x19a26adc2270c3a 0x9d45844d5d8d7e 0x35fe3138efa9acb)) (q (w 0x152424880a3085d 0x2812217c6170726 0x14440ab4a0581c2 0x362602c81fa9b0b) (w 0x138251fc4e9147d 0x139c64c4d8b8ada 0x35461748d509b1f 0x622427c5e1109d))) (q (q (w 0x1b9c6dc41898dc2 0x366e2738ec29b23 0x33524c3c6e7130d 0x176c1de4cd58dce) (w 0x93e179824e877b 0x2dda3dac1850f69 0xb9c53c4b778dc6 0x2586174896094f3)) (q (w 0x34125bfc6e916fd 0x72c6f34cd599aa 0x141600285049a0b 0x26026cfc3ad204d) (w 0xdc7eb491f923e 0x36960c38e7a9b43 0x26b248fc17d123d 0x12ea4d6c46700c6))))) (q (q (q (q (w 0xe742d94da79572 0x36e619a8e949b57 0x5ac6e9c0670251 0x379e11b86629bc7) (w 0x26b61ee89ad07c1 0x18ea6f4c30b029d 0x65c1614dfd93ca 0x52425f83f29bff)) (q (w 0x3b3c42e86c6897f 0x173a703c5551366 0x34a24d9c9b30746 0xad41614e0d81e6) (w 0x75601a81d49c1f 0x20ea22ac34f08a9 0x38a63498e17800e 0x20ea71bc0f305c1))) (q (q (w 0x9b46024e398d26 0x1b9c36d88ca9c8b 0x35966b283649c93 0x65c7e24e5f8662) (w 0x27407681669cf7 0x3a4634b88409d13 0x2dfe1538b7f0d01 0xcb431186f70b99)) (q (w 0x26cc34288f30d82 0x5bc78046f78aaa 0x37541c189669367 0x19c3fe4967833a) (w 0x16ba750c1291072 0x86458445af802a 0x9cc7744e5f9cbe 0x3abe394814e9d57)))) (q (q (q (w 0x24ba75ec6230ba5 0x3db2497c4d314da 0x9347b48231060e 0x24b474a82d51bde) (w 0x381a536c0fd0562 0x134a703c55511e6 0x3b0e08082d5007a 0x3fba678c18319e1)) (q (w 0x1e141c74ecb8df2 0x356607d8d589d9f 0x14a769c1530815 0x12ac267405388ea) (w 0x3d5a780c5591df7 0x119c33586690bfa 0x3b022fec79d202e 0x6f44da4ec1895a))) (q (q (w 0x1d6c5f04f2f8676 0x150c224840a97c3 0x5c0d04f319522 0x376e1588dda9e7b) (w 0x3d8a79fcdcb1081 0xbcc1b64f5188ca 0x91c5c142f3854e 0x3d8e0338b869eaf)) (q (w 0x209a7b3c5651721 0x210240bc8171dfa 0x3ada77ec8310332 0x233a75bc1c50756) (w 0xcb45954f6997b6 0x2cae07e8ed11466 0x21327bcc6570cf9 0x1534269484d8ad6)))))) (q (q (q (q (q (w 0x1d62595c0fd1656 0x61c6a44f7b8672 0x120e2ed84829f03 0x3e160fe81d503e9) (w 0x20a273fce7f0c3d 0x1a144704817902e 0x78c16f4f939472 0x2d8e1358b629f63)) (q (w 0x14aa7c4c1c51f11 0x17c663452b9c96 0x3ed60b78b449c97 0x3eee36082550c6d) (w 0xfca7dec68511e6 0x327c41c4fc39902 0x3f3622c86609f8b 0x5127e7c6251c69))) (q (q (w 0x1ffa7e9c0e51336 0x1a6c4194fd782f6 0x476069811c8d37 0x31ba07fc0ff1f19) (w 0x37b453e876b04a2 0xf7400a838e94fb 0x12b47d04c6f87c6 0x54036870b0df2)) (q (w 0xeac53f83dd07c6 0x3e363cc8b089bdb 0x16ba595c3ab1655 0xb7a2d7c129033a) (w 0x278a645cc8b0692 0x3da44364fa18756 0x3da676f8e7290db 0x307258ccb191515)))) (q (q (q (w 0xecc2694c1d80c2 0x12b46fb4fd981f6 0xeac6f08f069bef 0x3d2e0c18f4a9e0f) (w 0x3b4451986bf09a5 0x6b44194ed181fa 0x3f6e1a48316835b 0x17242e5804f0799)) (q (w 0x76c17482de9fbb 0x3fae5c0828c9fd3 0x30f261ac1711869 0x44c6dd4fed86fe) (w 0x15a427484d89b77 0x3fce37189189fdf 0x60c2cb4ff5869e 0x3ffe77c82dc9ffb))) (q (q (w 0x1362801c0cd15ed 0x3cc092500589c6 0x1722807c4e1200f 0x1bb468750118c7e) (w 0x409e624800ea04b 0x101424786570471 0x4c0fa42398442 0x3d3e0de8f4ea057)) (q (w 0x133281ac4170c09 0x40de63684350d12 0x99a81cc5f30cc5 0x564017503b8dba) (w 0xfac0078241047e 0x1364688861f07ce 0x56606986b50d22 0xf9e298817f0b29))))) (q (q (q (q (w 0x137281ec0071079 0x101c81e8d1f02b2 0x14c42c884990b2a 0x40fe68883ce82b3) (w 0x201c4118dd31135 0xf3c3208226a083 0x137426c8d110232 0x55435a86130cea)) (q (w 0x54c2c884091a3e 0x1c82046758a62 0x5642ca81690cea 0x14c42c8849f07ce) (w 0x19d6348861e87cf 0x5641f381830945 0x16542c884070812 0x2f20acce390a62))) (q (q (w 0xcc09443e7815e 0x218c66b886aa083 0x21ae0b587fc90c7 0x13c1724cd7906e) (w 0x184c51d8370a087 0x241f3504597e2 0xa540788021069a 0x291c73f861f0142)) (q (w 0x55434890450946 0x101c20481531f06 0x138c2758d1f0d2a 0x1bac2cb815909d2) (w 0x20f40c285630a62 0xeec26c43e79c52 0x187e1bf8bb6880f 0x38e2523cf870d85)))) (q (q (q (w 0x13a42034e7fa07a 0x188c54744078ace 0x39c48134a8f8746 0x13a424083bb18a6) (w 0x6644ef44818ace 0x12ec2f88706a08b 0x41261bf90478d6a 0x2a5a428c85110ae)) (q (w 0x21b4244880b157e 0x1bac2b3830f0b2e 0x172455488cc861f 0xdc426a826b1ac6) (w 0x21b42f78a3b0b2e 0x25bc30e84211522 0x234c44f830f0816 0x3e0c2f8818507ce))) (q (q (w 0x29142a1869510a2 0x1bac71c82cb1cfe 0xc3c5ed8862861f 0x1a5471c86eb10a2) (w 0x3e0c2f882cb0a86 0x159c63f42cb8d22 0x2984205830f89d2 0x13a41f386eb030a)) (q (w 0x102a165ce7f0596 0x158c37584491522 0x1bac0c584eb0b2a 0x2a4c20543e78a86) (w 0x18762b1815889ab 0x298418788518816 0x13a4375885090c7 0x155c31586c690a3))))))))) (q (q (q (q (q (q (q (q (w 0x191c1e285c890db 0xc8c18d87549527 0x3e8e2b48fa298ff 0x48c094803315e5) (w 0x634061504b98ee 0x20e404687fca09b 0x13c5f5504f8292 0x146420150519816)) (q (w 0xcc00a8adca0a7 0x48c09484bd0972 0xd401b85c2a0ab 0x35282bcbd1024e) (w 0x1c43b5059822a 0x1c445505b90f2 0x1d6c3f18608a0bb 0x2bc62358af0a0bf))) (q (q (w 0xdba830cd7f0cc1 0x15644705063830a 0x1a4c45550658956 0x1d42834c00720cf) (w 0x2b74189c7910626 0x8bc0fa506b876a 0x1d42836c1950f82 0x2643f382d5056e)) (q (w 0x41ae003906b0c72 0xb4401b80cb1729 0x34147c78ea905ae 0x13ac2cc4b95838a) (w 0x41c629e8592a0df 0x157206ec41501b9 0x15a46ec49119222 0x41d61419038a0e7)))) (q (q (q (w 0x41de63683a707b9 0x256268cc5411a31 0x36a417d50798872 0x12a425c4da98286) (w 0x41f63bc8328a0f7 0xf3a83fc3cf09c1 0x14e452f5081888e 0x1b942b4906e94bf)) (q (w 0x48c78c8128a0df 0x2e065c082889e33 0x23ba841c33915f5 0x16fa477c3790bf2) (w 0x310a630c5c118c2 0x147c4fb4c438a32 0x6745138dd4a10b 0x421e29e84c0944f))) (q (q (w 0x1372542c5691509 0x14bc2ca50898232 0xd3c36b508b8ac6 0x15a41e7908908a2) (w 0xd409250898dca 0x14544c285aaa11b 0x23be29188eea11f 0x173c2e482650ca9)) (q (w 0x283e34f8a0ea123 0x1f2a849c57309c1 0x76c2f750958be6 0x133284bc5d30b92) (w 0x160284cc4ab1ea6 0x421a84dc4710a9e 0x159c688508789e2 0x427e2b18d10a13b))))) (q (q (q (q (w 0x134248ac18b1229 0x1b740ac50a18d0a 0x3e94315892aa147 0x429e34289d8a14b) (w 0xb9c564804b1505 0x36760878d9c9593 0x31662ce8f8f18b1 0x3c1a48dc91b096d)) (q (w 0x161a783c06100ae 0x42ae23290a98a42 0x2f2808c3c52021 0x604856c0c5089a) (w 0x42c614181f4a15f 0x102a51ec3c51479 0x94477b50b39216 0x3bde2ce85c3121e))) (q (q (w 0x102a4f8c53913e1 0x42d653289f12116 0x241a503c057140d 0x34c0af50b7865a) (w 0x143c0ab50b981a2 0x42f618e8f4ea177 0x161c2c1843508f5 0x43062778592a17f)) (q (w 0xe3a861c96505a5 0xbbc6ca50c5881e 0x2e3e22e8b8e9b2b 0x3f9a863c56309b9) (w 0x3948434fe7877e 0x430629e90c0a10f 0x161a864c6e11765 0x27e2865c51f16a2)))) (q (q (q (w 0x3840a049f98c2a 0x9a613480aea19b 0x2872867c62b1245 0x242604384851212) (w 0x1dac61686a51471 0xd9250ec7910f26 0x7ea868c6c70af6 0x60c2cd50d38502)) (q (w 0x42d627190b4a1ab 0x195e33b82970cad 0x17dc554822b0f81 0x30361e58c0c8bef) (w 0x32fe3698cbf06d9 0x1aca86bc2b71e9d 0xa1475850a7a14e 0xce419d8b4e9d63))) (q (q (w 0x195e32b8680a1b3 0x41aa86dc27d0cd5 0x123c64b4b95972a 0x437681f8c72992f) (w 0x2772134c45704d1 0x219222bc06100ae 0xe7a432c867000e 0x139c26c439f8d2e)) (q (w 0x302c82883cc90cf 0x43863718b90a1bf 0x23d286cc33521b1 0xcd436150e3888e) (w 0x439e3c38c6ea1cb 0x31a21cfc39f0981 0x9942e74c698132 0x193c32a83bf0bae)))))) (q (q (q (q (q (w 0x40ee2b4903a8c9f 0x3552874c0871901 0xaac7354d55880a 0x190c2b78b8c9cd7) (w 0x40462ea9010a1d7 0xee27ddcfbb0d89 0x43b61ee83e5006e 0x155c877c45b0b01)) (q (w 0x1acc05b892aa1e3 0x2de34f88e9060e 0xb8a879c3cb09bd 0x3a47bf50f5822a) (w 0x61c15580c49eff 0x3bb676b8eeca1ef 0x1b0a87cc0ed1c85 0x5bc05b50fb9f1e))) (q (q (w 0x1bb44f850fd8b06 0xcc45b68364a1ff 0x440e1168364a203 0x2f22689c16d1a25) (w 0x256c7474bc98dc6 0x441622b879c92b7 0x3422883c06902e5 0x2e845f45109866a)) (q (w 0x10a41ce510b872e 0x1c1c74344298052 0x40da886c37f0be6 0xfbc64950378866) (w 0x26b21f7cd0709be 0x4a24d6c4ab095a 0x318c8624c939296 0x6c11985a9206a)))) (q (q (q (w 0x40a412a89e498c7 0x156471a88e91f76 0x541c5510f8d3e 0x13343448752a223) (w 0x1f64301475389a6 0xffc29346038dfe 0x432c4ac45278a5a 0x3f561e58fd48a5b)) (q (w 0x48a889d0f5001d 0x43c54c4cd799ae 0x445681e883a9533 0xb92560caad1581) (w 0xc844455117869e 0xf2c4328e17117e 0x1a4400786970d32 0x3c0f1804d1a9e))) (q (q (w 0x1a641818a4e90cb 0x78c88b8865001e 0x16ca181c00f009a 0x55c30d81a911f6) (w 0x3c4172897706a6 0x219418185d90d2e 0x102c0f18699009a 0xf246804303801e)) (q (w 0xdfc4dd43c983c6 0x129c28d86ac8c37 0xfee24783fa8d5b 0x2832037c30700dd) (w 0x2692247c037006a 0x352c48748658d0e 0x127c7fe48fb9566 0x28360c18cee9377))))) (q (q (q (q (w 0x160c2c285191c81 0x5d416a4a4f9c7e 0x119c4884cef85a6 0x417c3304d019f4a) (w 0x3a3459389e49a97 0x27041be838693cb 0x29543ac80dd0e02 0x3a945b3437d8c62)) (q (w 0x15641be84c7056e 0xeac4748b051632 0x12ac1be438794fe 0xce435f8ec111c2) (w 0xdf61d58a7f070e 0x10dc302838307b9 0x365a1c1c799088a 0xe1e06e89c10826))) (q (q (w 0xe0c21b82bd13b9 0x133425584ad12b2 0x38ec3f1892b09a6 0xaf63ac875b0eaa) (w 0x23a41c1c2551255 0x115636f8454895b 0x3692263c5652145 0x5ec5024a7f8446)) (q (w 0x2c662a18cf0940b 0x325a678c18b20dd 0x13a47f34c978bc2 0x365e16588469a9f) (w 0x36526adc5491ab5 0xdfc48d4d95821e 0x2dfe3748b7e9237 0x3c1a6d2c4ed1b51)))) (q (q (q (w 0x42241e84da980d6 0x390606f894e87a3 0x31405f825d015d 0xbde17b883284bb) (w 0x4092752c6e11ecd 0x25dc16f4f078a66 0x3f9e64790c89ecf 0x1a3a687c6e51a1d)) (q (w 0x14944e04fad9f5a 0x1ede3b487b70f06 0x404451f83930815 0x15a426c4d4f9a9e) (w 0x3d962328f649ffb 0x18402b8b030e09 0x194c74750258252 0x41fa112c223044a))) (q (q (w 0x252837c00d022a 0x2222844c00b001a 0x444007505da0ba 0xc2418382d2a147) (w 0x249e2eb8926a193 0x344288bc0e70f11 0x337448851198ad2 0x12242b38592a237)) (q (w 0x3ee621c8fb8a23b 0x447e21b84351255 0x1712890c7790805 0xf82891c24d04aa) (w 0x1362892c3e3218a 0x21c866503fa07e 0xfc42128c4aa19b 0x10964c78d4087e3))))))) (q (q (q (q (q (q (w 0x23da4c7c53d19d9 0x34645c448f7838a 0x31162768c449a83 0x449e557831f1dd5) (w 0x21ba894c31f15fd 0x32cc007486f94d2 0x123e019848ea257 0x3b725d9c6e31765)) (q (w 0x35e4624512d877e 0xe8c627512f947e 0x3644754c4f973e 0x12a4430513181ce) (w 0x44ce25e84b9094e 0x350e08884ed1a85 0x3a89ac023001d 0x3a0489bcd431c22))) (q (q (w 0x2a8a740c4ed05ea 0x353289cc4eb021a 0x2b84486513b9926 0x1d3c3b587ed1d1a) (w 0x3cec60081d10e8e 0x211c58f830d1bca 0x3e489d822d15d2 0x2c1c4b98b2719ce)) (q (w 0x24362da816f066a 0x25643c185210d65 0x24ec18d8c0113ca 0x2c9c2da890d0d3e) (w 0x25cc116833515d2 0x2b72486c84302de 0xdfc25e8e870832 0x3a367998adc93cb)))) (q (q (q (w 0x44ee28d852316e9 0x3a363448c5d1d19 0x3174291868913b1 0x12fe2f084bea27b) (w 0x100c6b487271c5d 0x44fe34684a70952 0x4a2645c1db1915 0x42a2725c1231c96)) (q (w 0x154c2a7840315d6 0x3940a44f559eaa 0x9042168620a153 0x10b62aa84ac8483) (w 0x45062c0821b0cd1 0x13b43f4cd430fd1 0x45161ed81faa287 0x2d2a8a3c99709b9))) (q (q (w 0x3fdc266514982de 0xdec5da83e4a297 0x2f661d28bd8a29b 0x3b221cdc39b0981) (w 0x152a764c3c1011a 0x3bba8a7c4050812 0x45463f184030c0a 0x285a037c06f1381)) (q (w 0x171c36c4a178142 0x92c2e245c789c2 0x448c1b29153848e 0x160420986b2a2ab) (w 0x28c06051578a42 0xb5461c85c2a2b3 0x1bfa8adc68d0d12 0x3374575515d8666))))) (q (q (q (q (w 0x160c2c383230eb6 0x17ec86d515f825e 0x458e0598288a2c3 0x1e0a8b2c60d0cf5) (w 0x154c2c051678aa2 0x45ae61b89fca2d3 0x313e19a81c5189d 0x216a8b6c06107c9)) (q (w 0x1024133485b81f2 0x45c62748d40a2df 0x1984334822f1701 0x2e0656e84ba845f) (w 0x298a78bc4531e2d 0xbd45624a638ad6 0x10e42df42f59066 0x12642ed8fe6a2e7))) (q (q (w 0x45d634c88329fcf 0x2e44205858b12d9 0x27aa2c5cea5109a 0x219436149eb882a) (w 0x211a432c335038a 0x3d463551778d26 0x427c84e840aa2f3 0x422e271908aa13b)) (q (w 0x26228bdc29f06e1 0x27ac4ac49898dce 0x23cc6618d68a2fb 0x38762388e1ca2ff) (w 0xfcc6298083001d 0xefc24d84e91482 0x442e88583f687e7 0x28e28c0d0f3001d)))) (q (q (q (w 0x17cc3ea43b7876e 0x461629c839aa307 0x435a8c3c11121e5 0x15b48b750d78572) (w 0x462e81a84bca313 0x19e28c6ca5517c1 0x24b2081c6810206 0xce407a80f91786)) (q (w 0x19e60e289b51bb6 0xc9447491571ad1 0x341412b518f8d3e 0xcec4a686310396) (w 0x464e6498b3ea323 0x22c28cacb2704ad 0x257a8cbc693000e 0x16528ccc56d02a6))) (q (q (w 0x2dba8cdc1850a7a 0xb5416990c9049a 0x467e20b8c64a33b 0xc465a51a18b52) (w 0x12a420b801b0b52 0x3a5c4fb84bd001e 0x147c06b80e1125a 0x6c2d48c64a347)) (q (w 0x319649689f7097a 0x13b46da83bf1f85 0xb5412689ae9f87 0x5024d7c2b1120e) (w 0x1372640d0cd1902 0x14e44a751a58ada 0x320e6419136929f 0x33fa614cc292095)))))) (q (q (q (q (q (w 0x2962825c0d9021a 0x3e5c53a800f1b6a 0x296608984ed1a86 0x3ae27cbc2e71065) (w 0x38ec4744eb9856a 0x469e2b48c10a26f 0x3122310c42b0c41 0x166a624c5db077e)) (q (w 0x6145338a651f8e 0x49441751a98dda 0x126427491a8a357 0x27e615089f8a353) (w 0x277a8d6c4ef131d 0x22d2729c8a91ca6 0x46c646091af800e 0x21148d491ad2229))) (q (q (w 0x34d61bb8d34a353 0x178466951ad8be2 0x371e6e38832a367 0x21148dacdfb2229) (w 0x29048638b88a36f 0x42ca8dcc4e9022a 0x427e2748117213e 0x46dc84f91b9001d)) (q (w 0x13a4607509fa352 0x2fc430a8f78a167 0x10141a48a3b069a 0x325c6fd869c9ef3) (w 0x2cdc17282cb19a2 0x12642748aa31ef2 0x42cc00781150dda 0x3de417082ed0b6a)))) (q (q (q (w 0x42cc00781151546 0x13a424c86ed0b6a 0xc463768310992f 0x98c8268d931019) (w 0xb940dd81e719a2 0x66455183ef1ef2 0x233485988591052 0x126437685e10bb6)) (q (w 0xb9c41982ef09d2 0x37e2188c3110f6a 0x101424c86570856 0xc444fc91a709d2) (w 0x2e8427489290dda 0x13bc4a74311992e 0x427c18891b487df 0xc4641c88452352))) (q (q (w 0x12f44f584a716b9 0x57c85d81668857 0x253e7968ae48caf 0x24c264bc31d12b1) (w 0x454646493185da 0x32361738d8d166e 0x104c23d8ddd0c09 0x20c434c801c9b27)) (q (w 0xfb42704ddd8aaa 0x28ec73881151322 0x36344738c8d001e 0x179c2a682e71c2a) (w 0x1adc41c88451bba 0x20cc5ef883321fa 0x36d40f34991908e 0x35840078cff17bf))))) (q (q (q (q (w 0x6c60d89116991b 0x13b464683c109bd 0x6c408982e3153e 0x6c617381131fca) (w 0x385434f8bf5166d 0x20cc40a81b10d6e 0x6ac4cd4bf59072 0xa9c2f38091042e)) (q (w 0x145405b4c8d85ce 0x385464686991eea 0x211c40a81b117ea 0x20e4422835b1322) (w 0x3a05bc6b71066 0x2dc41f41b197be 0x323c66840b78622 0x2b24541836d05e6))) (q (q (w 0x2dc424834f0dc6 0x1a5441982e7108a 0x2e2427040b79066 0xbce77e89de85cf) (w 0x2dc28a86911076 0x28ec30986b50d26 0x173a34ac8450dd2 0x40c64581db07d6)) (q (w 0x1a5417685e716fe 0x20e451d8bf10c26 0xd341a488450dd2 0x1f040cc88308207) (w 0x1ad42f888410693 0xfae42286e90a2a 0x2dc1f582f31c71 0x1a4437481031262)))) (q (q (q (w 0x22da1f5c843108a 0x4240924695a0d2 0x1e2c1c591110006 0x181c3ec87e10e3a) (w 0x375c3e084171dae 0xe2e2ce81991b9e 0x6645ed851513bd 0x1a665b9880b0c0f)) (q (w 0x17224c8c17d1a91 0x56c1df86b50ce2 0x3f6c0698fb10236 0x32741b68bf105c2) (w 0x22e20adc5db0dd2 0x1382338c8530f96 0xefc2e782db12ea 0x1ad42f883bd0ce2))) (q (q (w 0x176c34886e91262 0x19c64c8815b1c52 0xef42e782db2125 0x26440ad85db077e) (w 0x151c729415b8a1e 0x3f6c338851502b6 0x38a437489310d22 0x27e473386b482b7)) (q (w 0x2fc411384830c26 0xfac2ed86e902b6 0x20e408180b70622 0x176c320415b908a) (w 0x21041c5884285b7 0x38a440a82f31062 0xbbc05b86ab0592 0x20e414b82db06da)))))))) (q (q (q (q (q (q (q (w 0x211437481031262 0xbce348815b0a2a 0xd261a48bdb10b1 0x230c42b86990e49) (w 0x17c440b8e6b0692 0xbbc16d82f30d6a 0x1a440ad829706da 0x2dc41c83111262)) (q (w 0x40e08188450dd2 0x3c220adcdaf0cf9 0x391458442db8a42 0xd2619088da85e7) (w 0x429a1c5c44b0941 0x30ac72f43eb8be6 0x1c1c4f484ba8907 0xe2a250c87d13d2))) (q (q (w 0x12542cd438b8846 0x151e191875a8847 0x221a320c0691d39 0x19c644788891372) (w 0x460234cc35514f5 0x7441947079742 0x109624c8424803b 0x18fe31f83c50b99)) (q (w 0x33ba392cba11251 0x2d444ac481781e6 0x215e2a190d490a7 0x1c4242cc54f1df5) (w 0x35f41cd47118be6 0xeb4269439b8816 0xc9464b41018202 0x34a407984e09253)))) (q (q (q (w 0xb4c86b82d69263 0x26467e4859492eb 0x44aa53dc3252179 0x264c0718e11150e) (w 0x25ac5504ac982fa 0x2a862a4816692d7 0x2dfe2c285010a55 0x108a5efc0fd1079)) (q (w 0x147c56b44238306 0x2fd6352891097e3 0x322e323856f0da1 0x3c72646ce19101d) (w 0x18ac3c14d8d8a9e 0x37765c98f389b5f 0x6ec7b682450031 0x2cfc4834df98b6a))) (q (q (w 0x38663b48ece9bf7 0x2c42729c4950b2d 0x108e21185950892 0x81e26c8207207d) (w 0x198c01e82471cc1 0x19ac2088d7e8893 0x5fc2cc44118cc6 0x3b3e0e290b09623)) (q (w 0x1ad277dc32f22b9 0x15a413346758cea 0x17e463742679646 0x183c2f54c6f8be6) (w 0x111c1e289cf0cfa 0x273e072899e8bd7 0x34be0c082ab1a5d 0x39062a284e51c81))))) (q (q (q (q (w 0x3e2a77ec2690179 0x1840924ba5974a 0x17462ed85d09e13 0x3c7688f85570b01) (w 0x3dc42ad833b0f6d 0x38d4495893b2106 0x25441614e358d3e 0x19a24a8c68b0d12)) (q (w 0x420279cc62d16da 0x28450a80bd008a 0x2f744e04f759e2e 0x155c2a8851f070e) (w 0x3de6387807097bb 0x2622351c6a31d71 0x378488249898926 0x38e07188329f17))) (q (q (w 0x3ec6204856d21b9 0x59a7edc5190b05 0x3a48c240ef81de 0x377c79340e989e2) (w 0x19a26efc38709a6 0x1dc2793c62d16d6 0x15642628771856a 0x1d6455389dd0e5a)) (q (w 0xf64793831d0eaa 0x15c34f83251bbe 0x35741b24ddf888a 0x3dae0b48f6a9abb) (w 0x3b42389c6e90e25 0x3abc3854ed18756 0x1edc23891609d5f 0x119c1f247b792b2)))) (q (q (q (w 0x32c268503f93d6 0x277489189ad1f5a 0x3dc481c83d907b6 0x2dac4998f270bfa) (w 0x164222869f0c5a 0x1ebc75c44d180c6 0x404c5a7875b0faa 0x3dc4233862521b6)) (q (w 0x17f43db89dd13d6 0x111434f84d10f06 0x1eb2268c06300b2 0xcf434790130be6) (w 0x1c0407f877f0196 0x45843ac8755043e 0x3e4c25684cf07b2 0x12ac2ac84cd11d2))) (q (q (w 0x18c02c869f09a2 0x13468718cf080c7 0x20ca0d2c1a51065 0xb1c41945fd91ca) (w 0x1e0e4738832858f 0x20ca078c2bf01e1 0x36441940eb81d6 0x39e073883281b3)) (q (w 0x20ca34ec2bf0d39 0x6ac41942c5858a 0xba617488328357 0x20ca175c2eb1065) (w 0xafc17f41b38366 0xbf615f82fc85ff 0x6d217dc2bf05f5 0xafc0dc41b5857e)))))) (q (q (q (q (q (w 0x1ede4c988328373 0x20ca3eaca871065 0x2cdc41948e59796 0x264e56c883291cf) (w 0x20ca4d6ccd91065 0x35844194a8799c6 0x2cde69d883295b3 0x20ca5e5ce111065)) (q (w 0x2a7c4194ca19942 0x33667ac8832953f 0x20ca671cfaf1065 0xb344194d3ba002) (w 0x29e653c8832859b 0x20ca6a8cd511065 0x93c4194d61a046 0x382e7058832849f))) (q (q (w 0x20ca4b0c9611065 0x2bbc41947198e32 0x38467f4883295df 0x36923c4c7891065) (w 0x367441942bf857e 0x369689888329b3b 0x20ca740ce811065 0x412c4194c839906)) (q (w 0x2b2656488329eb3 0x3752077c0ef1065 0x2802419c3891316 0x3ec27c9c0150026) (w 0xa140fe4faf89d6 0x254c25f83f89fd3 0x12fe0c584990dda 0x3a1477787571251)))) (q (q (q (w 0x254e5d7869f0be6 0x1b0c474843f1221 0x2cfc09250018d3e 0x412e7968ac2a047) (w 0xf8c0dd8a8f0b65 0xddc0c785f10cd2 0x3fa454b847503f6 0x1964142806914ee)) (q (w 0xf8a547c1eb07a6 0x3c6a535c1fb14d6 0x3c6e15882d51e5e 0x16ca5e1c3391785) (w 0x10763068681083a 0x6444da83391e35 0x3b646b3460d832e 0xc1c5b58f5a8d03))) (q (q (w 0x24ec74286631ea6 0x359e34f8f711256 0x99e36e84e904cd 0x248c4ac83850e21) (w 0x3842388c5f31dde 0x34c6604f1b92c2 0xba466c82df0f06 0x13a4613478392c2)) (q (w 0x35fc0cb8ff8984f 0x35e451f916e9983 0x3d6e2b4859919b6 0x3f0a2a3c31b0a8d) (w 0x3f42692c3bf1a4a 0x3bae2f985fb1dd6 0x3f0e2b285331419 0x390a591c4e51645))))) (q (q (q (q (w 0x17cc6b34e4399da 0x303c4c7800e9fa3 0x39048dc498f89d2 0x313426f498f931e) (w 0xfba720c3c1189b 0x12341c88e411c86 0x2e2426f43ef89d2 0x427408c848da18e)) (q (w 0x242c26a4e4189d2 0x3c08883c109d2 0x13561f78e9301b6 0x263c26a80df1c81) (w 0x1f6c26040df87de 0x13a41f780df213a 0x1374069851281bf 0x101c06f840b0ac6))) (q (q (w 0x37e29e84e907de 0xfbe298853f1711 0x38d226ac28112e5 0x1a2c59047db9b32) (w 0xbdc163498f85a2 0xda436c4e3581ce 0x35a449d43698da2 0x3fa62b686d09c83)) (q (w 0x3fe641a82cb106d 0x20d2826c847107e 0x56420550818596 0x566274830f14c2) (w 0x413619b833b2099 0x393a849d1750039 0x27ac632509d8c9e 0x427e34f851f097a)))) (q (q (q (w 0x2c064fb8b0118c9 0x12a416a8c691285 0x7144c74c658d1a 0x429e1118656931f) (w 0x15a4678841f1229 0x11dc6b88586922b 0x502858c837107e 0x42ce03d84ed0222)) (q (w 0x270a534ca691335 0x1540fe50bd838a 0x1b8c14b836ca1ab 0x435e7939166852f) (w 0x319286dc18f1999 0x9544da50dd8d12 0x9c4334825584a2 0x39467288586a1fb))) (q (q (w 0x412882c0e30291 0x269416b803b0572 0x2f8439081c5131e 0x3a1a888c3350eaa) (w 0x9c404d511795ba 0x33cc5ef88788137 0x33ce0b687fc97bf 0x1332821c04d2085)) (q (w 0x154c31383b11462 0x7bc76f82c2899b 0x430624c90c09463 0x102a67dc6e119f5) (w 0x15447ed4d319a62 0x30ac1c18ae89fb7 0x1f643f08b5d0dfe 0xe0e358860521e2))))))) (q (q (q (q (q (q (w 0x1642302c2550d85 0xf4730512b9af2 0xc1c11b8382a263 0x23a428f89c122ae) (w 0x115c09443838d3e 0x407e19b901ea2bb 0x459e04e80eb02cd 0x46062b484e91709)) (q (w 0x19828c2c43522a1 0x117433051a988e2 0x46de2758c98a36b 0x3d128dcc6b113bd) (w 0x1e448764f458952 0x3c9c7138f86a377 0x11941ee51bd8c4a 0xebc89951bf86f2))) (q (q (w 0x47062ab851f17ba 0x1d44341879118c1 0x3e1a8e1cafb0d86 0x3e928e2cb6b048e) (w 0x28827afc4351ebe 0x161c28b91c78a3a 0x472e0d98c10a393 0x24ea8e6c0312265)) (q (w 0x45427051cf8c62 0x129c1bc8ccaa3a3 0x12e425e801b0342 0x7245a74ccb93be) (w 0x474e07c90c905ae 0x72619d81c91369 0x47564da8039120d 0x41528ebc3790979)))) (q (q (q (w 0x102a82ac4bd081e 0x18e463051d992de 0x46ee3b591ba8c73 0x1ad25c7c471171d) (w 0x43ba8edc5430dba 0x129c5be50ef9ee6 0x8ce11984bb0642 0x400983b91921)) (q (w 0x1dac3a1879118ea 0x1a2466684a70806 0xf942198c9096fb 0x477635884bc98eb) (w 0x15a436e84c72255 0x14fc4b6512b89d2 0x218e274886292db 0x1bac274818514c1))) (q (q (w 0xc3e0c2830e94c3 0x44543758a6110a2 0xf9c88a4a618d26 0x27928efc8150d26) (w 0x25440ce85ab10b6 0x4786420837f125a 0x67425e8bc7222d 0x47825e3c37f12a2)) (q (w 0x38e421891df0d22 0x16aa8efca611072 0x20e4420837f12a2 0x1ad46a385f123c3) (w 0x477c80e8a610dd6 0x351e3498dc51076 0x17c433a861923c1 0x407625e85150d6a))))) (q (q (q (q (w 0x407430bc6171081 0x17c42d58d4714c2 0x1bac25e85150d6a 0x210280ec4bb0d12) (w 0x14c435a86750c32 0x351c8ef86eb0816 0x14fc30b86b48a63 0x4782298c6eb0a62)) (q (w 0x16a480e453f8b42 0x298449685310a7e 0x14c676a86931076 0x14fe19581ab058d) (w 0xdfc4969077178d 0x185e158859d18d2 0xbca302c33b0c09 0x224a30ccb930e02))) (q (q (w 0xcdc71d46758692 0x346c5468f711e76 0x298634f83230c4a 0x2f1e3ce8b7521cd) (w 0x447c317855b0879 0x35066a084da887b 0x1bd280ec4e91e95 0x33ba873c0f501f2)) (q (w 0x439c5058125006a 0x1d1667e873b0e8a 0x3dee19d83251ef5 0x20ea61dcc3b10ed) (w 0x478642391df8a3e 0x1d6217cc2f912f9 0x217c2e7497d863a 0xac43a2485f8b96)))) (q (q (q (w 0x20140038806a3c7 0x375e6eb8618900b 0x479629882cb10f1 0x479e084800300e1) (w 0x30127efc4751fbd 0x3f6c201854716d6 0x151e34f817108da 0x40c4602c1111e21)) (q (w 0x85c4184fdb89ce 0x12dc63a8e8c842f 0x522565cacb11a6 0x20fc0c584eb0faa) (w 0x3a3641e903101ce 0x40c40c58bcb001d 0x20f4746883f09d6 0x6b60d688309d1b))) (q (q (w 0x32ca8f4cea91085 0x62c27591eb81c6 0x20f48188e8d107e 0x47ae81891ea9d1b) (w 0x2d4007807f1025 0x9ac2c1858114de 0x2f2c8f5869b23be 0x1f5400751eba062)) (q (w 0x2f2c8f5854d1c66 0x40c43ea51eba062 0x3c7c8ba88d2a3db 0x18da8f7c8b5114e) (w 0xa3c0e2875d0fa2 0x63c361865903f2 0xdd4163832d0dde 0xd6c11690f106d6)))))) (q (q (q (q (q (w 0x1a7c13586ab0aee 0x47bc8ef8839164e 0x14481880930162 0x47ac27391ed0276) (w 0x2b8c537413b9062 0x45d456547d1a062 0x1f4445a88a70a3e 0x4cc09d8031008a)) (q (w 0x20c402891eb09ce 0x41fa018c17d04d6 0x6ec2e5914f001a 0x7e42f78f9b214e) (w 0x139c09981b3047a 0x23c436686cb031e 0xbd41b582c71592 0xc40be80e3133a))) (q (q (w 0x14435585772062 0x2b22018c26b1062 0x20f401884ed2062 0x38c3c440319d1a) (w 0x20c40fe818f0267 0x3a018c03100a2 0x45d443e413b9b6a 0x21d434d88771e3e)) (q (w 0x21042ff89a88367 0x155c36189c116d6 0x47bc34f8a6f0aa2 0x47c6b0818f03ee) (w 0x36400741f7a062 0x7dc28a8e0a847b 0xa7c3778659047a 0x1a6c04981871502)))) (q (q (q (w 0xcb48ba85b50faa 0xd341a781bb03ce 0x44c17188e71476 0x20c42bb90310366) (w 0x21f20d9c0510d56 0x45d40fbc875190e 0x10c1718c3b10ee 0x40c40d981111fb6)) (q (w 0xd340d841b38d56 0x20d408982e311ce 0xc40d9808700f6 0xc6746883d2062) (w 0x6c64af88fd09b5 0xc441e84ed0f6d 0x6ce78e913e8063 0x20ea11ec1110f65))) (q (q (w 0x45d442042f58d36 0x1e2641c8f1f069b 0x280c64647b385ea 0x21d423888808f6f) (w 0x1edc0c3813f0226 0x20e478f88408fa3 0x3a3401887b291cf 0x8f409f40319fe2)) (q (w 0xdac4a28201062e 0x4cc29f81a511e2 0x80681880e302fa 0x6c211ec7b70b0d) (w 0x3d640b480e70256 0x311a0d8c4ed2062 0xbe48ba81ab12be 0x3d6427680910bce))))) (w 0x2f9a062 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,712789),(12,9372026980913873535142),(14,8412152194057900466201),(15,8117540257922913845381),(21,68010047270111171421732997),(22,574473094970082794893888102536),(24,869287097327599668),(41,508946894765039623),(49,2576175538828948004834630107996169),(55,38388006873149258003284014),(76,56631425687559),(77,508963388110790697),(84,1216014784571498502),(91,869295340913229876),(93,855784544783220788),(108,84122639949876),(110,51132458672198),(111,123709488275657),(113,10268876852),(115,84122639835188),(116,1013427027905290373),(117,10000310324),(119,990909026748432436),(120,7822104116319625445429),(127,1787976884513071108),(128,423386198628032519),(129,9372085506265330876488),(142,963870386218524806),(151,508942495712141344),(153,106113879187508),(157,8523364146484884848772),(169,122060556427411),(172,77380587521269540593410208),(173,633898146676459607517467230240),(174,66800826099900788803485832),(186,10847144917140509089798),(187,564549019522214978939099987992),(196,9408924968811555397777),(210,95119098552372),(213,92919806599220),(214,125905154768936),(216,35727079628945886290621256733825925172),(217,172884213550892417266390405701732030316568),(218,774711505958502453),(219,125355601207437),(220,1026915284114505781),(228,571987392802971655),(233,88859848225856477404135430),(234,10847144912193109417993),(251,8412616117598762475574),(256,9408807857625970712628),(259,77380661330763833635692744),(267,8560118009300698333224),(269,140200484135007),(271,220455974060076),(274,77077876473537964384149687),(279,279807697290302658488111005712),(281,2271899772230103001579348243685413),(282,6382978816356022435886),(284,628946386297930151885490462885),(286,8855337954477406388256),(288,138554371768461),(295,9445881489758484693044),(298,61026586763311),(300,1035927981732978822),(301,105015844151461),(302,62871743399174749788635270),(307,77078356133924276428005577),(308,16040190086),(317,980482665629869768148489871384),(319,436899746289295377),(330,106115355779217),(331,9408924951217691885743),(343,1315106069458231300),(349,237713202851774116047855476780),(350,21104030004183221446174349064369717292),(351,4361215774716056541024262223462453),(354,12416360500),(355,101166076821556),(357,139103321989303),(358,55616048501530842670792756),(365,314474553005990655443782287404),(371,8191336271656999526550),(372,101717107875892),(373,101717107744820),(377,14905541204447678767136),(378,688180),(379,101716168220724),(380,596752086520682395711684419636),(381,864792845495894069),(382,864792845495762997),(383,833265997897203765),(385,5172586446448372684998147017162884),(391,9445746393866841956545),(392,1013416031312281672),(393,98833301684659791205859366),(405,106115288604724),(408,1819524072808636460),(416,1432213955031851062),(417,4648867771589467684908),(418,50583239434245),(419,10773348928149529100292),(420,1135039055009423413),(422,819252),(436,1148548761762930849),(446,314474553005990649944881946668),(449,314474553042870632792386609225),(451,572025877320769606),(453,8855513638850856026253),(461,8043753310768690528389),(463,66498890031623331374071940),(475,572019281996005446),(478,132506654990537),(481,8892371098750474723463),(483,8302007728900203028615),(484,1148544912465518727),(488,42373807876991340385280623517013000326),(499,1139534415212847257),(501,4612194980716792684617),(503,9335065932723656401095),(504,574473095154568256077478568134),(505,571996308418521763055471616145),(509,72846340893921841952358536),(513,224306412503116),(515,123709488226505),(520,279807093676073700546348187692),(526,77380144830940816575168676),(529,77380661308244735986761873),(530,5192893615759762727192692924874888),(531,348489191426497603892315798599155198771376),(532,116561655931021),(533,20771662165442471736186579746395111468),(534,572025878663061551),(535,1139536613565079697),(542,4686036001306335371334),(546,572019280922140745),(548,2292184664664898370058439830601767),(554,1148557007093506231),(555,1787969185918369801),(566,563003284902903825),(576,8560302678328783478967),(577,314470925711986937148620578848),(582,8302007728900002095254),(583,47832446869511),(592,8412616117599836217398),(598,69827377741871),(600,14351972260597132320786),(607,4888617852787141735421440280436872),(611,1148557008301678808),(614,508963389251969103),(616,77077323008161510090875033),(618,4685765758937326682129),(636,8523301086745326813319),(642,10847144930335655264275),(646,1144037465621504206),(659,1567320846489067604),(661,4575211414528975290444),(662,2535541388028047405901083754987552),(664,139103321989175),(671,869287646748254260),(675,4686035998007196393489),(687,572019282331172911),(688,12913288357382778961998),(696,1008928926910300366),(709,77380661434357071432392865),(719,213861857525859),(727,3726683684792017559557),(728,123152013983796),(739,77077544396111991228653718),(744,8892402627247341117606),(757,348489191548167299690793469059296006611112),(763,572019281996062765),(766,101166680678452),(768,382846105198592005),(769,37480832969673354212917292),(770,572024226576769071),(771,9445872431976057053225),(773,58337459918863052963446847),(774,38385424153325907137044505),(779,3800484189480675631157),(780,314456416978594864540265103366),(781,486444291267928137),(782,9445872500154771898583),(783,486445391383535689),(784,1135037413527888044),(796,60818793184685435253243097935101100078),(799,8892375605649576943782),(800,3726571094802407170065),(804,9408979015306290380975),(807,76775645059170552631640265),(811,837757501554442380),(818,4169450593401734242312),(824,68916594038346598693904425),(826,1135039060378517557),(828,4685936895723972141081),(832,32946733884750300487000110),(842,139103255052384),(844,1148544910922014895),(845,1744948),(846,138553767657525),(849,4612127419023585878035),(852,869299194036617361),(854,563001636575420442),(890,213856219611140),(891,70126220757660545743331415),(892,216055242866692),(893,1787951593732325385),(894,69825297104947),(895,213858904293420),(896,222652312633348),(897,3318039),(898,224851335888900),(899,8523368657783106977924),(902,3252489),(903,3318025),(904,309519165702374333741468598316),(905,1139543211641413805),(906,3219725),(907,1148557009375428781),(908,101166076862516),(909,3318031),(910,3186967),(912,3252503),(913,436900845800595473),(914,8523368657784315240580),(915,3350807),(916,3219739),(918,3318043),(919,3350811),(923,3318049),(924,3350817),(926,3219749),(927,3252517),(929,3350821),(930,252569993189088508187565563908),(932,3252519),(933,3285287),(935,3350823),(936,216057927548972),(937,88859848194340626935234600),(938,217707194990636),(939,572024230469533743),(940,222105241501740),(941,224854020571180),(945,3285297),(947,3350833),(948,213861052039244),(949,216060075294796),(950,220458121805900),(952,85232591066091683374612499),(956,3350845),(957,3187007),(960,508963389318815791),(961,9408663729242815758388),(963,3252549),(964,900788651461091380),(965,3318085),(967,3187015),(969,3252551),(970,3318087),(972,222657145061452),(973,14942268070955837972498),(974,217709342736460),(975,14647120165776485146642),(976,14757800630218742456338),(977,27204004159657834113449988),(980,56631627227183),(981,3318097),(982,218259904036963),(983,224307217989731),(984,216060880781411),(986,1085491218207932599),(987,1080973871396167761),(989,88255274419400942658322436),(990,3318109),(992,59380540940324),(995,88255274419397643854831620),(996,3318111),(997,59380406329385),(999,15101304956),(1000,326706799303447465740655227091819147436086),(1001,3219821),(1002,101164264759348),(1003,140202833862860),(1005,38388006967750140556378167),(1006,1819489987813892140),(1007,3285357),(1010,8892362091551219982469),(1012,65289927264466361451225224),(1015,279805279438555332391464910852),(1016,117108257235078),(1017,4612194980715517452305),(1018,62129655373872),(1019,32946549349750620708782124),(1020,12953329760),(1026,117661972430864),(1035,88861619117782906542817286),(1036,83571205636120),(1049,55531041890309),(1061,1157565307067269232),(1062,1148557008704381135),(1063,1085493418036633764),(1064,76472860093845647872565441),(1065,309512213788597724866498904108),(1066,572019282331312175),(1067,9445872500154570506385),(1068,53332421566486),(1069,40135865606151),(1070,1044962114592628775),(1071,77077581330131986209357958),(1072,27203967239142594794635270),(1073,9445872500154503340192),(1074,4685968447310448222249),(1075,999917329072046233),(1076,105015239254048),(1077,79169199546393),(1078,572019281593229374),(1079,41875063365406751041353875809564065846),(1080,463926292661289037),(1110,572017632124346401),(1136,463922444504809545),(1137,463924093772251215),(1138,8322187316),(1139,1026930674592653397),(1140,69827377741886),(1141,896317493198602372),(1142,779213455983067284),(1143,563012081533165641),(1144,140200686117036),(1145,69825297276990),(1146,1148536666665377990),(1147,463909248217456662),(1148,463922444504735766),(1149,110621361578704934185582662),(1151,21103522817663573781386730943262277636),(1152,572024230469492798),(1153,97314363261008),(1154,423386197889835033),(1155,34088551882774),(1156,65289632116567778698338437),(1157,1013428127551529110),(1158,38387158345440414719606809),(1159,60480052568134),(1160,3542202753600629358668),(1161,106113677860960),(1162,77077323008161509956657305),(1163,977365238222078024),(1164,1153061708514517182),(1165,454914145604149284),(1166,88255274473445787185602564),(1167,725163660230246464),(1168,8006751703236677795904),(1169,37782363340203724858834988),(1170,833201119059836952),(1171,1040457422434017446),(1172,4612091385279905439790),(1173,69827377872990),(1174,3691421732),(1175,8523143429417253658646),(1176,67103315980346163873636405),(1177,572024230469156911),(1178,2361467000100808409132),(1179,1157557610485874752),(1180,119307280056392),(1181,69827377872958),(1182,572024229194113079),(1183,10805780544),(1184,7969822186296669438016),(1185,3172948079714691497988),(1187,106115288473640),(1188,101715093749800),(1189,30240126607365),(1190,30239925592079),(1191,255036504203215198506912636946),(1192,55531981676597),(1193,4686036006804833083445),(1194,12885925941),(1195,1153060609002873052),(1196,3320765255823988736044),(1197,9408924967160342044844),(1198,105007051874342),(1199,968384434159108228),(1200,9408699765737355640884),(1201,567488741648990247),(1202,38083524784859270275760150),(1203,55530236583941),(1204,8560262140434176327816),(1205,8560329700476370624647),(1206,1153060609002840269),(1207,140754468872397),(1208,972894631259349139),(1209,571992890495336480),(1210,2287643987311497232388),(1211,140200551833772),(1212,8412399913481976782872),(1213,9297843613625530097688),(1214,1819522972491563052),(1215,56631627382820),(1216,88520954478656),(1217,10805780576),(1218,140754468700269),(1219,1139543211977023641),(1220,9335137992517187469517),(1221,5704810547),(1222,572019281996005438),(1223,463909248687333417),(1224,9445746397715736674464),(1225,68916889114180996312498228),(1226,968358042658717828),(1227,118207768879236),(1228,84122774044758),(1229,100615582834820),(1230,1153027619828400281),(1231,972894631259349140),(1232,64987179116064012466552977),(1233,6493974569610265034885),(1234,571992890495352870),(1235,7969822190145161461893),(1236,33854018585810625662386222),(1237,900803498021822473),(1238,10000318516),(1239,255033179546553311831286497284),(1240,178676679950412),(1241,38387564173822132165812249),(1242,34088551882790),(1243,7674768860557446594696),(1244,454910296507981865),(1245,9445818456959444811921),(1246,454892702644117542),(1247,2555799030971788623985631949955094),(1248,69827377856604),(1249,571992890495377446),(1250,6644473924),(1251,9445818439364708327584),(1252,8412616123095850721344),(1253,8855464076159572877366),(1254,508960090381426720),(1255,972894631259349145),(1256,9445818464106941382829),(1257,77078319244940828349309135),(1258,4685909891719534927897),(1259,508960090515308561),(1260,454914145604223049),(1261,8255144021),(1262,218254266122244),(1263,50583239565348),(1264,8855464086055177527368),(1265,328801260268757017),(1266,32946955209650388519141380),(1267,10133700633),(1268,8412616117598292582454),(1269,68727664648261),(1270,508960089106333704),(1271,4169401049959085973529),(1272,77380144799408472895103136),(1273,508960089106333764),(1274,495452588020785190),(1275,68726725247061),(1276,77380144830927622167339181),(1277,10804731912),(1278,454910296977907782),(1279,4169419059958408093734),(1280,46733808017444),(1282,120956547899525),(1283,328793011515498503),(1284,314473646348514927369418973228),(1285,30240126844950),(1286,9408924968812025708689),(1287,572025879736918108),(1288,454892702174330888),(1289,65288783485255803556921476),(1290,7674638263316085088398),(1291,8892267487368991350926),(1292,3726571094801937383449),(1293,8523260544995784310824),(1294,98834371735454046510235724),(1295,76773873955536453468586131),(1296,4649007398023202455628),(1297,31133160660864922755940356),(1298,15100813376),(1299,59380406329349),(1300,9445881505702947012790),(1301,9445818464106941358256),(1302,13825794191),(1303,328789163828887577),(1304,31131795408129440671145988),(1305,495452589698629654),(1306,9445881489759491326097),(1307,508946894765105169),(1308,572024230469492830),(1309,106115691372716),(1310,1040455223477985487),(1311,1040455223679312073),(1312,972895730301067411),(1313,1153061707440644286),(1314,1148541614467588279),(1315,572017632728301606),(1316,69825632911422),(1317,60480052568102),(1318,1153045212618490032),(1319,309514329740787404001386004512),(1320,216195324652478471),(1321,1144046262788087982),(1322,38387490413869084560539692),(1323,455617247499303311754627047497),(1324,7933005276387560652953),(1325,7969822193993922060423),(1326,67627347927110),(1327,77379554463064067738771616),(1328,4686036006804967317569),(1329,77380661380305078804144288),(1330,77380144799408473029337248),(1331,9445746396066469306528),(1332,65289410679070554162667671),(1333,71939609023160595293478920),(1334,3763527634444456624153),(1335,58337459990946486665846878),(1336,508967237542346769),(1337,101167352037399),(1338,7969822190145161576581),(1339,508946894630821896),(1340,633902377621486702609304911924),(1341,37780961243518592616644612),(1342,2555860939762476901350322098241609),(1343,7121222419309793493125),(1344,9445602261634724921489),(1345,1148524020201087142),(1346,1148541614467752086),(1347,77378373727299021837598772),(1348,8855473099851636269140),(1349,463918595878494230),(1350,572025879736934494),(1351,1031386441974095889),(1352,9445872500154570481824),(1353,1148545463832207567),(1354,436889300593090577),(1355,508966136420106257),(1356,1040432681274515591),(1357,68009493737162027396350088),(1358,495452589698654246),(1359,824254949345116212),(1360,1139523416405213324),(1361,1148541614534877334),(1362,828762946816958503),(1363,14647138180724011745284),(1364,572019282331623472),(1365,140202632265839),(1366,1080943079768596521),(1367,88255274473445787856863236),(1368,1148519072331563158),(1369,56631627399206),(1370,1148524020133732502),(1371,9298239956233342033961),(1372,30226466255621554296102916),(1373,6494006103054195196039),(1374,8855337954475728314409),(1375,8855464055267173736489),(1376,1080969473349263401),(1377,309519165997544756919897989124),(1378,1148550409084141728),(1379,9298185943824139460677),(1382,30225285519868054475153412),(1383,15089828479207433445385),(1384,77380144799411771899838671),(1385,9408924968811891458255),(1386,1148550411634270377),(1387,4169401060404647960601),(1388,84122639843380),(1389,69827377356839),(1390,3136320334185749331972),(1391,508960089106317320),(1392,508960089911697440),(1393,118210788769887),(1394,31131979875570177766735876),(1395,14646962506250328260612),(1396,69825498669118),(1397,1837530776884428881),(1398,4685972948162437439538),(1399,81922609938484),(1400,508967237811183693),(1401,3726656680789526233092),(1402,495452590638030889),(1403,3173083187703512612868),(1404,4648863265240792809516),(1405,69826370846779),(1406,1153061708514443471),(1407,37480722248671019093557292),(1408,309518863138878033458666840108),(1409,30238717452307),(1410,47832917008403),(1411,34088551653395),(1412,222105711321134),(1413,1085491219885859022),(1414,53332421550148),(1415,572010485097603104),(1416,9445746397715736690841),(1417,4501460462632102674469),(1418,106115690905654),(1419,8043618173638918946956),(1420,1139543211977195665),(1421,105559626096665),(1422,558481542058721324),(1423,558478243121184812),(1424,463924642386993193),(1425,1148536116775346377),(1426,4169419068205819101221),(1427,69822679752751),(1428,15089684372816524361732),(1429,77380660758732454326886425),(1430,3726625152843020312601),(1431,7674750854956036792453),(1432,1148557008100139198),(1433,132506252427473),(1434,65893984345899656381866117),(1435,990898031229607988),(1436,12953329680),(1437,4501446957881608413234),(1438,10805780496),(1439,1787959290313760772),(1440,47834460512281),(1441,328785314934104086),(1442,40134926139417),(1443,572019282331623504),(1444,563012082607079492),(1445,563003285440167968),(1446,1134960438116220960),(1447,288262265478955052),(1448,68725181653069),(1449,623994323614019177216954728608),(1450,4612194980717128228900),(1451,563012082607071317),(1452,1026889442101305429),(1453,1135032458007027797),(1454,33853944789827131569438764),(1455,175375997321260),(1456,567488741649006636),(1457,1153027618216861745),(1458,125357748953229),(1459,563003834994483255),(1460,30224768984008543076139012),(1461,69827176046639),(1462,69825296998447),(1463,558481542058721317),(1464,633898146602546530435076145214),(1465,53329065615377),(1466,33853465129440271045066768),(1467,9408979020804318355649),(1468,33853243727977340482420752),(1469,558481542394265637),(1470,138851988951687378464763212895256414945320),(1471,307038449625372706996845379616),(1472,3136297815087563980804),(1473,33852284393686771224117264),(1474,1040453574210543817),(1475,436889300727111688),(1476,981902929958609095),(1477,999917329072070806),(1478,1148557009375576286),(1479,4575301488171192819785),(1480,1153061708514517214),(1481,22542136057861),(1482,6328005190341552690588798599800251839134675065161369608568836),(1483,30830781591473526803578884),(1484,463924644199129120),(1485,1153061707239137463),(1486,1148550411030372535),(1487,4685936903971114770473),(1488,118209782145156),(1489,18610672678221916912980718385530798089),(1490,4169324483266855952406),(1491,725163660230271068),(1492,418877101442629640),(1493,105007051849766),(1494,30829748429673169972142086),(1495,68726255427661),(1496,4501496501875354517541),(1497,77077913376038258994585776),(1498,68726255394893),(1499,59380540940356),(1500,9482446177196128600118),(1501,2662693),(1502,490947890895298597),(1503,69825297080375),(1504,69825297129531),(1505,314455812589526081664652034054),(1506,1157494381789184064),(1507,18611220419660878860834362446597111824),(1508,9408924972110560370878),(1509,65289927187891973176582196),(1510,1071984270166909129),(1511,1148550411634532553),(1512,56631627014151),(1513,4169401049959085973521),(1514,360328107062009881),(1515,572024229395554336),(1516,436896997912944648),(1517,9445872497398072647721),(1518,2576175538527196223835780858585158),(1519,117659958190103),(1520,33854018585804027250196524),(1521,247720521641435143),(1522,77078319199900433626169534),(1523,9445818460806795624557),(1524,1040449725718405270),(1525,1148550411634647206),(1526,9408924951217691820192),(1527,4575224926977527496773),(1528,37783101264013718066831385),(1529,4706083592785844875715963922743428),(1530,38387933104204405648506956),(1531,972895727079120967),(1532,563003286044188704),(1533,55531042119757),(1534,972895723387936791),(1535,1148550411634417830),(1536,572024229395554366),(1537,1819489987478298665),(1538,65289927318514506392608903),(1539,1040453574143320214),(1540,67708037221178442364682390),(1541,1148550411634647238),(1542,1040450275608289415),(1543,972895730502393991),(1544,1153061707239055532),(1545,314465183056012789434441646124),(1546,50583642480708),(1547,1153061707239137452),(1548,1148550411030372524),(1549,1148550412104114353),(1550,454903699236659205),(1551,463926292258414633),(1552,9408924972109419585729),(1553,1040453574143418569),(1554,999917878961684551),(1555,70126220946838673564442760),(1556,3726679202636423757849),(1557,1824027674583752780),(1558,1783495277937418316),(1559,70126220825214540153864254),(1560,563012082606932016),(1561,1148539964663324862),(1562,436900845800923153),(1563,122060220317767),(1564,122060219670551),(1565,9298113876332685008950),(1566,4612194980717128228932),(1567,9445602261633181138960),(1568,486444291670548557),(1569,68726725288027),(1570,8523395679382079217814),(1571,574473094970082794893887996036),(1572,72846304000439192561197189),(1573,574473094970082798742581878982),(1574,65289927296000907242143879),(1575,549710667369639997507639894057),(1576,126452360945775),(1577,8191327264457543311495),(1578,990904628701986961),(1579,436892599463739424),(1580,463926291318824992),(1581,463924644064911433),(1582,563005485335814217),(1583,549493036985049138),(1584,98531513046213137300832328),(1585,4132561611055247695909),(1586,2089330851418863430236513182613508),(1587,463906499438460975),(1588,463924641380319239),(1589,2089231806845254059076751080964100),(1590,56631426162767),(1591,802222928558244474498941788230),(1592,7674638256168252850309),(1593,1148538315999994054),(1594,3726625152293264719880),(1595,55531511914501),(1596,1076486768202145926),(1597,119859250946199),(1598,33853944789819433645621292),(1599,217711691440174),(1600,65289410570967669760229522),(1601,65289927264466361451225140),(1602,122060556427451),(1603,55531511914569),(1604,65289927228437014676447380),(1605,1153061707843297487),(1607,1148550411634352305),(1608,454910296508121096),(1609,247727118711201797),(1610,69521536635570077278847113),(1611,37782252628212985362759724),(1612,999917878961954969),(1613,1148557009173881022),(1614,9335137974922451017888),(1615,508960090515644448),(1616,65288783381669163299807284),(1617,972895730301067417),(1618,508966138030718993),(1619,508960090381033489),(1620,69521204589664904475230342),(1621,508963389319012425),(1622,9445881489759491424416),(1623,122606351818844),(1624,463918595744276548),(1625,7969822190145161560199),(1626,30225949719762040749342724),(1627,30829748465705265861550086),(1628,508960090515800137),(1629,10268876934),(1630,6789122479188201316485),(1631,633902377990588229915770339512),(1632,153824745646608909613974662776849695023122),(1633,572019281391935567),(1634,37480832969667857997201445),(1635,1842020078028251140),(1636,232759931426677612220204130308),(1637,247615816287225004888133304360),(1638,454917444139032612),(1639,508946894630887441),(1640,1035925232349929606),(1641,77380144848956865694474416),(1642,5132046386948807711423298992128176),(1643,105562780147734),(1644,855784545856962612),(1645,77380144799411771564171424),(1646,6376087637),(1647,391858252256043033),(1648,131404458352765),(1649,9408663730891948998708),(1650,247613700556333182251805229060),(1651,53330676228118),(1652,549493036112338997),(1653,77380144799411771899830473),(1654,990910679573143685),(1655,88859811125191751070040070),(1656,9408852905719489896601),(1657,79171347030041),(1658,53881573171255),(1659,8302025743298712903840),(1660,1085491219885859020),(1661,1148550411231813822),(1662,10773348929249242054660),(1663,64987179224159199817810068),(1664,279803466603453438483109584944),(1665,9445881515601101832366),(1666,56628540219439),(1667,118761685901462),(1668,436884902143926289),(1669,1153061707239088283),(1670,4686035998007800373303),(1671,9408852909568586023105),(1672,122060287959175),(1673,436889297707253777),(1674,508960090515251217),(1675,495452588557656105),(1676,8302034751047589240992),(1677,572025879736934462),(1678,77380661308244735987212496),(1679,1139534415481462938),(1680,7969714099905612644361),(1681,1148541614803345562),(1682,69823436044572959950012569),(1683,571992890495352854),(1684,571992890495377430),(1685,508967236401635369),(1686,53881573171250),(1687,8892267504963391987848),(1688,72845824340035836140724360),(1689,77380661380308926490812592),(1690,1062977070776754213),(1691,1049465172316979241),(1692,69521425955105635424600198),(1693,824250001542791220),(1694,436900846203306001),(1695,508960088569397265),(1696,557140121105163047491668803734),(1697,7933005276386017091719),(1698,35736879570961),(1699,9335137992515239993397),(1700,9335137974922383720601),(1701,2515298598550835377058386100469804),(1702,2398315445652467793924),(1703,8892371100951109099721),(1704,1040432130579152948),(1705,7969961814377993674887),(1706,139653010940109),(1707,8302025743848535490655),(1708,391835709717291015),(1709,1153060606586601646),(1710,38387564164811084083363872),(1711,423386197419933718),(1713,1144046262788145329),(1714,14905478154053499658272),(1715,572025879736991852),(1716,38386715538020300621275180),(1717,88859848212345678522023942),(1718,436899746759057433),(1719,34155954870293305093595161),(1720,79171347292193),(1721,83569393803297),(1722,1139543212715376833),(1723,110016271317448632945680421),(1724,123709689569481),(1725,1153061708312797356),(1726,14832804046),(1727,34156250045217882449068076),(1728,9408852905718818726041),(1729,131957436235919),(1730,122608030015634),(1731,563012083211018288),(1732,328789163828887559),(1733,1148538315932745878),(1734,563003285842878544),(1735,999917329071923353),(1736,9335137996365679403184),(1737,277331515718223329419927584784),(1738,65289927228437014676447367),(1739,123708011634812),(1740,572025879535558743),(1741,7933059319581075726472),(1742,824251650810110004),(1743,222855504012178968679329153063),(1744,3689691127350883926025),(1745,77380587588826833874059412),(1746,7342632904283420532788),(1747,247615211824333214722378235908),(1748,31133455808768451700531209),(1749,584377824689800799288105926788),(1750,12839492372788973043793),(1751,314474553079813667132507897902),(1752,122609573044256),(1753,1148557009173881015),(1754,1040449724912705683),(1755,1015908),(1756,4685864843627626668057),(1757,1040449724912951449),(1758,8117540287063126081677),(1759,8117540287063126179988),(1760,9445818439364641030297),(1761,1148557009375518910),(1762,139104395829441),(1763,9445818439364641030196),(1764,1148541612991119543),(1765,55529028624425),(1766,1837521980522930254),(1767,463926291520200745),(1768,1153061707843379407),(1769,40134322102289),(1770,55528894382085),(1771,2576121054958855040454845513539602),(1772,1148557009174143198),(1773,463901001746030614),(1774,1787959291387576345),(1775,21104030014086741649686830087330144260),(1776,463918595274121235),(1777,40136536694801),(1778,3959873574),(1779,62129789337645),(1780,18925436955),(1781,495452590436966473),(1782,255041945181172799619350069264),(1783,47832447000584),(1784,139103322218702),(1785,1148557009039884481),(1786,6644531285),(1787,51682885181459),(1788,5152326320672601464858069680054278),(1789,14646994047942407692292),(1790,38085258954455229361668140),(1791,29140413915141),(1792,4649011904371877331020),(1793,508962289807368260),(1794,508962288800735305),(1795,70126220505421030774784055),(1796,563017029335531597),(1797,8117396147133354246196),(1798,680113367083835445),(1799,3557064723),(1800,1040435979809529908),(1801,68009936535594184767242373),(1802,139652338819167),(1803,1736791),(1804,30226466282644251840389124),(1805,110016824881920224040419396),(1806,4612194978517903646793),(1807,37783101318056913930887174),(1808,1148541614467629206),(1809,9445818456959444689056),(1810,53332421533776),(1811,62127776063527),(1812,2072663),(1813,307043285955912527111399260236),(1814,14757823148216879308818),(1815,84023517582450822507331602),(1816,999917878961823879),(1817,999917878961578119),(1818,761198507247837236),(1819,104465954168855),(1820,2072660),(1821,38386900045993434027507756),(1822,123709689569425),(1823,53332622811168),(1824,314474552969038610054706028588),(1825,8117540287063193198726),(1826,571992889958408224),(1827,30829305680793252013326340),(1828,1157564208629399648),(1829,1842020079102066713),(1830,117662039179350),(1831,1071983720276877513),(1832,64684910555972235048960032),(1833,77379554490089513793355921),(1834,9298059812248247607377),(1835,508958989997170729),(1836,990911777272537221),(1837,1567320846489067599),(1838,21762140573662811898560516),(1839,14905541230836763238432),(1840,17531416839961858464342022),(1841,4575224925327924543566),(1842,508967237542551600),(1843,139103053660364),(1844,16980353230),(1845,1153054008711561361),(1846,495452587550908438),(1847,572013781216305199),(1848,999917878961954963),(1849,55528894382121),(1850,77379554481079565961142425),(1851,67103352950413652806238343),(1852,3542193746401240399948),(1853,727939572700690847966047551493),(1854,631421661064923781390836826246),(1855,2072790),(1856,7933005281333819416628),(1857,38388006877664403509403701),(1858,572024230469533775),(1859,55531042127945),(1860,990909026748473477),(1861,1783478785128718412),(1862,869278847165186100),(1863,1148548761762848940),(1864,1744996),(1865,990909029500002437),(1866,391847256133115929),(1867,68725986992210),(1868,572025878663061566),(1869,10810242428942808555524),(1870,454892702644117512),(1871,391853303446970393),(1872,109960826716185),(1873,968375087236694169),(1874,1148550411634614491),(1875,463904850171043881),(1876,463901001410486280),(1877,3578961118363446878225),(1878,29017540449518823783596048),(1879,145691330953243),(1880,508929300431577105),(1881,65289853400915678338285701),(1882,3210048751038498021398),(1883,3800421132487614603289),(1884,549493036447866899),(1885,14647264289761727758386),(1886,127006881923183),(1887,6789122479188201242757),(1888,51682885427219),(1889,423386197420032007),(1890,65289927187904618030112904),(1891,84122639843460),(1892,65289927264474607318646929),(1893,252556090025577527100190015492),(1894,9445746397715535364256),(1895,4169428067157797052452),(1896,4685936913317500477465),(1897,999920077381402771),(1898,2072628),(1899,6778798125),(1900,224854490390574),(1901,29319882602901321105711150),(1902,70125630574459423940616337),(1903,31131795439656287464644612),(1904,4612091385279905538094),(1905,3800484189480675614761),(1906,25993934493259411985842180),(1907,1139543212245614785),(1908,436884902143983641),(1909,309519165997400627436425879556),(1910,250093508758283898966786744324),(1911,68726725238869),(1912,7932955736791659626649),(1913,1004372540053184550),(1914,328789163828871193),(1915,311994743623349224523654709292),(1916,1035941177416278183),(1917,1751935993403334700),(1918,72239811696543703319511174),(1919,4612194981816908029993),(1920,69825095983126),(1921,4686036006804967137335),(1922,162179173105668),(1923,8892344075504651468993),(1924,40133852315653),(1925,549710667369576943814858579993),(1926,572010485164728400),(1927,4685981954812607651913),(1928,7969952812678377578646),(1929,34156176249234388490338350),(1930,508966136688746544),(1931,126457260597391),(1932,1787969187931750425),(1933,9408879909722450460724),(1935,563005485268770889),(1936,549493033964593171),(1937,105011884073051),(1938,572024229798355023),(1939,572024230469304367),(1940,68725584339012),(1941,563005484866117705),(1942,37936372719621),(1943,571987392802971689),(1944,9445872500154704789664),(1945,454917444138770437),(1946,139100435546166),(1947,436891499951816712),(1948,572019281391910959),(1949,69826370871355),(1950,10773348923201055662093),(1951,125348016988201),(1952,2324505951910792208401),(1953,40134926082070),(1954,549493036313665555),(1955,563017030879060045),(1956,360328106927792153),(1957,8302034753247350694033),(1958,283753167957860360),(1959,17531453724441157293981700),(1960,454916893846347846),(1961,68726725271643),(1962,15053106176229332672544),(1963,33852284393686771089858576),(1964,64987179224159199817785396),(1965,77380661308242536896733344),(1966,4612194981816908292169),(1967,508967237408383021),(1968,62129789599789),(1969,436889300727177233),(1970,436895898267099168),(1971,1148519072331563174),(1972,31133566336094562836340740),(1973,1153027620230012961),(1974,30829748429675369062522886),(1975,4575301489820795904048),(1976,563017031214809165),(1977,52232104517700),(1978,69520614221783755847368849),(1979,572019281995808830),(1980,122406395747280599906304004),(1981,14905541237433698803765),(1982,508946893221715985),(1983,8117540287059971874949),(1984,9335137974922383663249),(1985,139104060448961),(1986,88859811120687052333850660),(1987,67627347927078),(1988,4685981958111276490793),(1989,255042852133814457168388366345),(1990,3320765255824458555438),(1991,56631426015279),(1992,65289853400911829846261893),(1993,46732801024005),(1994,62127776071725),(1995,106115288719412),(1996,11073413173),(1998,869299194036486193),(1999,47831507476487),(2000,3800421132488487018521),(2001,1148557008301646014),(2002,62128782958640),(2003,508942496181723153),(2004,123616465476733266517180420),(2005,52232909922372),(2006,302088200883787143912926838834),(2007,77077507516136843392909465),(2008,9408875425917187055816),(2009,441403896880578610),(2010,436889300391763993),(2011,4575224926977527496780),(2012,69827377619015),(2013,110621398517234025747955790),(2014,110621398472192531379150926),(2015,123314603001751481291939888),(2016,4685896367724969664520),(2017,1148550411231912081),(2018,900782054391398432),(2019,123709890969806),(2020,15101305038),(2021,77078356079876674463203382),(2022,114906549305452),(2023,572019281995980887),(2024,572025879736991845),(2025,65289853400928322722005124),(2026,1044962121572868231),(2027,819743653135564816),(2028,463922444504342535),(2030,8781695141207252517064),(2031,508966136420245521),(2032,9482765964655509372982),(2033,558481542058745902),(2034,869295895434592406),(2035,9408924972110761763009),(2036,1153061708313092311),(2037,33852062992223840661471248),(2038,4612194980717128228937),(2039,1148541614467653830),(2040,1015860),(2041,1148550411634352318),(2042,1148550411634352311),(2043,62129655373895),(2044,139103320932406),(2045,161085299392611),(2046,1148541614534877382),(2047,569514685130579030131716055190),(2048,38388006891177951707627582),(2049,3173213809135472132100),(2050,1013431976379195590),(2051,10133643272),(2052,65289115526649130328965268),(2053,1139536064882180192),(2054,15053115172981817532478),(2055,999917328063995912),(2056,1085494519158989007),(2057,508966136890007593),(2058,77380661294669605875671081),(2059,1783487578738401321),(2060,2072676),(2061,139091778019365),(2062,8302034753247283585169),(2063,572019281391788079),(2064,1783494178157273166),(2065,1787959290313637892),(2066,1842012383460196377),(2067,70125667467947571359662214),(2068,8523595835),(2069,216195324652363781),(2070,30226281806193013062418436),(2071,30240126869509),(2072,106115288473652),(2073,68726725247027),(2074,13429734148748914237484),(2075,56630687965263),(2076,563012083211083824),(2077,77078356133924276428005582),(2078,1753173),(2079,4612235519709502054408),(2080,17593863954439),(2081,109414159147143),(2082,454914145603985449),(2083,9445872497398072909892),(2084,9445872497398072909897),(2085,2535581007851886648687804327264297),(2086,572025328839942191),(2087,65288783381669163500634128),(2088,1148550411634647175),(2089,15053106167432971141196),(2090,3394583760066339667993),(2091,3800484196624749502471),(2092,968374535534575763),(2093,117661972742198),(2094,117661972824128),(2095,37480722248663321169739820),(2096,279807093676060184251115978796),(2097,1153045212618539192),(2098,572013783632502857),(2099,139103254085716),(2100,139103254085719),(2101,772461571086615318675224158595885870416136884858881622020),(2102,463926289976598566),(2103,69521425950597087592112275),(2104,8302034751048126169248),(2105,1148557009174143191),(2106,4612194985665198825513),(2107,463924642991120452),(2108,28715308972093318854197292),(2109,6174711827),(2110,1842040421610897452),(2111,69521425950597087591841926),(2112,139103321989174),(2113,69826370822199),(2114,68726725288021),(2115,123709353918617),(2116,900812294652584073),(2117,9445746396066402181280),(2118,21442154643463),(2119,9445872431976929796164),(2120,9372026980913873797318),(2121,436896446344929305),(2122,563012082606710825),(2123,72544330867513707900485815),(2124,563009333156831302),(2125,4169401060405856100425),(2126,76775645023141755612676297),(2127,2576175538527085489315496675680300),(2128,67625804152854),(2129,968358042658816132),(2130,572025879736737840),(2132,7969952807728964640904),(2133,563003284903239712),(2134,7637744768020833730696),(2135,7637821338010592051336),(2136,8265006115322755514385),(2137,7933005263191407755399),(2138,9445818456958974992544),(2139,105007051874326),(2140,87971064864908),(2141,121508518387858),(2142,4685936901221664596009),(2143,831929559901807477600748306448),(2144,8892344075504248758432),(2145,4648867767190884286486),(2146,11953940565911451246596),(2147,1013430327178879126),(2148,3959873558),(2149,563003285440143392),(2150,7969898751338826875013),(2151,2576175538829833489089161882615852),(2152,38387453493360987906490416),(2153,292756518317727752),(2154,216195324518277127),(2155,21104030036377521703014940302641840186),(2156,571991790983741484),(2157,743149470430699593),(2158,255041643134230372695291396100),(2159,77077913371533560258347208),(2160,1148550411634589889),(2161,1148536666665394383),(2162,572024230267854903),(2163,1751930493294796804),(2164,110511187443849),(2165,1148557009375387855),(2166,98531217821736868141146180),(2167,436899746692014148),(2168,572010485164662857),(2169,1040450275608019079),(2170,968375087236694163),(2171,72845455346594921403482248),(2172,14295408774),(2173,4686022494356817854511),(2174,4169324478868675223593),(2175,72846082639509208333557920),(2176,122106193677446371126640672),(2177,35738289020960),(2178,7969822190145161461812),(2179,87045352525140980528250889),(2180,4685909879623900274705),(2181,4706091021635264702561671072637064),(2182,563012082606973001),(2183,314474553042879636692636647468),(2184,1416249785051858071799064795492179242675150872),(2185,7932928714642998476932),(2186,1753300),(2187,30528513243084474560856068),(2188,1148541614534877319),(2189,3542202751401538994252),(2190,68010194893611054184792209),(2191,69827377635407),(2192,174278633439308),(2193,56629546967087),(2194,97926681115942210632744964),(2195,247607655041705823525350473732),(2196,307042076661112988414421508149),(2197,9408979012007419896009),(2198,70126220901798828529885329),(2199,574474001996506921287833665669),(2200,21460573363691889757585447),(2201,414377900197355526),(2202,90719508308102),(2203,314474552120425323471982411820),(2204,1148541614467260563),(2205,309518863286488021993932832784),(2206,563005484463398985),(2208,77076031272140709898616880),(2209,7933005276386017091720),(2210,2988701340650118127654),(2211,999917878961709188),(2212,4612122914325856264217),(2213,4169450601101000327247),(2214,563005483926495240),(2215,1135030266232471759),(2216,1010196855121254340687550840876),(2217,56629546852399),(2218,463909248888594464),(2219,563017030140936269),(2220,7674768869354546274446),(2221,8191322699277344890918),(2222,1787969186388189202),(2223,2535581004225183008341560004108320),(2224,563012081197359145),(2225,752686888506613150203798364169),(2226,72846562326921515114274992),(2227,990879888683606068),(2228,436899747228942415),(2229,67103315764159089451073609),(2230,360328106927661061),(2231,9445881515601102094555),(2232,68010268689594547875405984),(2233,495452590437032015),(2234,1876020),(2235,1745020),(2236,2089231806845254059076751081005060),(2237,9445602264932588716177),(2238,309521885379608566890307633196),(2239,314470925601283958557255327788),(2240,1148544913673740489),(2241,4612194980715181809705),(2242,8275532637153315603952261388664876),(2243,1040450275608043655),(2244,9445881515601102069975),(2245,110016382146551106977308716),(2246,2576143351783574328584661903982636),(2247,314474552489441285133971152949),(2248,572013781216280623),(2249,14646962521644095184919),(2250,38387453335714109019439118),(2251,139104327958615),(2252,77077138554231571474866308),(2253,9445746397715736731841),(2254,4575080790896046022678),(2255,33853944789817235360546820),(2256,33853944663714794848952324),(2257,378854689120229923381209129013),(2258,1148538315999994006),(2259,9445881507353757933740),(2260,508967238280945737),(2261,1143997876691714056),(2262,1044961014946766885),(2263,139652204838999),(2264,139652339761278),(2265,77380144848955216427032752),(2266,508967238280798281),(2267,1013431976378949785),(2268,563009882509713444),(2269,252566972018359216770139103300),(2270,572019281995890735),(2271,436895898267099206),(2272,2576175538527306917812122180821065),(2273,2576138397605417973879515526840364),(2274,572017632728195119),(2275,311990209856341742286021501006),(2276,311990209856310214339448127520),(2277,77380661326260231793319988),(2278,608036532934787145),(2279,572025879065509935),(2280,999917328065290387),(2281,19345100757825776540393479),(2282,34088551882759),(2283,50583239761993),(2284,1153060609002782926),(2285,140204713017569),(2286,68726792298564),(2287,116556621946973),(2288,138552692973661),(2289,30831297996714905113403396),(2290,1139534415145738326),(2291,46196027622608640038666204618059489286),(2292,1035858154086539272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2700077 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80601882011079 0x210218bcc871081 0x63c41c883b1236 0x1a6c17c91750266) (w 0x478217cc83d0062 0x3a3434d82f91daa 0x5f45438b3685f3 0x15dc81886ef01c6)) (q (w 0x33fa3d9ced50a2a 0x14fe818853f2146 0x8f60b481870479 0x22d44588a891cc9) (w 0x80c00c4317862e 0xc5c148813303fe 0x1ecc13591751072 0x8f41ba41338d36))) (q (q (w 0x1bbc3d981332062 0x14fa099ced50aee 0x4cc7ac8e810362 0xc410082f90f66) (w 0xc6746883d2062 0x1b62099c113153d 0xb3442041b198f2 0x1a6c70b803083ff)) (q (w 0x32cc89a81488063 0x80e34d8e168403 0x8f6372824f14f1 0x2ba03cc0791061) (w 0xa7c53f80c5089a 0x1fe03f81870442 0x61e2a084931ce9 0x3a127c60f0cf9)))) (q (q (q (w 0x20c2148cd9b180a 0x111c33f42138426 0x302c31e90df191e 0x3ad2166c5d50dc6) (w 0x17242e583a30376 0x28aa17cc63d01fa 0x3bc218bc6d310d2 0xc1c57d444785de)) (q (w 0x14fe4b4840a889b 0x39722e4c11319c5 0x48c09480f501f2 0x1ece7228ed88da7) (w 0x1342434c2a10485 0x10fc5f044d189d6 0x1a1c37e90e511fb 0x251682689328dfb))) (q (q (w 0x25a6774841317e9 0x6644de81d503f9 0x29e62fc8b469407 0x20f441c84ed209d) (w 0x20ec42080071e3e 0x38c175869b22ea 0x5c46b98ed5108e 0x12548ac4a8782d2)) (q (w 0x194c3eb86d89593 0x2fc1518489092a 0x11c02180a11576 0x127c4db840a892b) (w 0x42e432b449f99f6 0x38d2329c2230142 0x3644b046578356 0x195c007810b19b2))))) (q (q (q (q (w 0x445206cc8151b3a 0x13c52d8d8109e2 0xbac54f8d3b03ce 0x2a2c252883a809f) (w 0x129641f84f11272 0x5243fe805121a5 0xb7c0dd84a51942 0x20f400785fd12ee)) (q (w 0x3cc089810f0216 0x20fc421804f01c6 0x205406c883105d6 0x2a6a027c169150e) (w 0x28bc0fd883900a2 0x1b5c37088450506 0x15ac564840a81b3 0x98c13280d90aca))) (q (q (w 0x6ec0f38cd106aa 0x3bc41d40d99062 0x20f420580070a82 0x5a42b485650ad6) (w 0x98e43589770142 0x2c5a252c9ad02cd 0x28405f89ad2112 0x195c2298e208caf)) (q (w 0x1224003883d1216 0x150429e840b1076 0xd4c05084a50a66 0x5a406c82e512ee) (w 0x366027886b023e 0x17b41f585b31081 0xa8c41c839d108a 0x30403b825b0476)))) (q (q (q (w 0x57c24480ad02ba 0x14f485d840b1076 0x14543e785330a82 0x2b60508009001a) (w 0x163c0228049017d 0x1c41e8d111b16 0x36140ab8a0d22de 0x2b407781631076)) (q (w 0x344bb83530142 0x127c15680c28093 0x38c46c586d50b1e 0x1254003883d0ad2) (w 0x11c0ef869b1076 0x12417290430086 0x5a41ad886b01b2 0x17f45774043809e))) (q (q (w 0xb8c558896103b2 0x20fc02182e919b2 0x20f2021c04f02de 0x193474740498406) (w 0xab463840ad8ad2 0x57c36c878304d2 0x3f2471e8cfb015a 0x194c4bb91670a66)) (q (w 0x45c00780eb013a 0x21ac0248569022a 0x13c0b78043107e 0x41d2021c35b02d2) (w 0x211471488471d7a 0x10c8ba8841107a 0x46c026804b1062 0x16242c68d0a809f)))))) (q (q (q (q (q (w 0x9c4c9815f044e 0x3c38c85fd0402 0xbac54c80e30d32 0x10c8ba8169009e) (w 0x31ec1118d7a804f 0x38c38c81b702be 0x174a027d17505d6 0x13c08d804b009a)) (q (w 0x9c31e8ea50dc2 0x2642013c04302d2 0x13ec1e486cf0d96 0x69447584f9212e) (w 0x1a6c07589ad01c6 0x384456a896112ee 0x45d40b4802705d2 0x23b416340278086))) (q (q (w 0x1b62027c2d912ee 0x5847e486470ad6 0x9c06880d3009e 0x1b62013c04302d2) (w 0x25dc8b38fc90c8e 0x3c43580eb0ca6 0x15a408a8117102a 0x10c0b480270226)) (q (w 0x13e6b9883e804f 0x9c02740ad8226 0x2f941a990ba81a3 0x453c0db857102be) (w 0x3c6c34d87191326 0xbac0858ed501c6 0x45d40b4835b01a2 0x9e01380ad0086)))) (q (q (q (w 0x186c41e91811071 0x145429e883b000e 0x459c0a8800e815b 0x5840b380a1044e) (w 0x3b5442385f3015a 0x21040f181e1135a 0x20e2056c84522ea 0x186c1d0883d07e6)) (q (w 0x17cc41d800b000e 0x14542a0853d2176 0x3b540af8167108e 0x28416291751082) (w 0xb941a9897704c6 0x21ac42280ad05c6 0x2b60218169004e 0xa8c71085eb0815))) (q (q (w 0x15a48d38bcf1c46 0x1243708ea50c7a 0x9c6a8886b015a 0x13c40a81690086) (w 0x3466b8883e815b 0x28b42a5841f142a 0x96c476914f0a1e 0x38c34d87191c16)) (q (w 0x34ec6a881691daa 0x338c11182eb05c2 0x34e0218027015a 0x50c2c68dd11f91) (w 0xbac6a880e31c16 0x10c01380ad01a6 0x13ac88a402782d2 0xbac0b4814309e2))))) (q (q (q (q (w 0x44c02440ad81c6 0x1c62056c0ad0093 0x5a4073813f0046 0x3a069c04905d6) (w 0x1cc54f82e1143e 0x38c06882eb027e 0x2b41ad802702d2 0x2022024c0d30092)) (q (w 0x2092056c7fb02de 0x1572069c16b02e2 0x27ac5db40d987fe 0x12440a40ef8bfe) (w 0x3cac80e88388237 0x20f447490010a9a 0x21ac1af8baf000e 0x10c488d88e882bb))) (q (q (w 0x14cc2a0840b06be 0x5760038baf02ba 0xd320dbccdd0ab9 0x9c4248d7302ba) (w 0xbd408d8049009e 0x158c2b391d8804f 0x3fc2024cb190dce 0x37c41d4027804e)) (q (w 0x576373896c8237 0x132c0efc0611bbd 0x44cc04c8f4283c3 0x37d41188cab1996) (w 0x4920f1c9df190e 0x1e7489984570132 0x337465584a906f2 0x8066fa84b9097a)))) (q (q (q (w 0x10fc13a837f1a95 0x288418c8fa518ae 0x5bc2c2831f0906 0x206a101c00708e2) (w 0x4754899423b9ada 0x12f46f1913a84b7 0xb163708d1c84c7 0x20c216cc9e50c3d)) (q (w 0x386c25d42f58bce 0x3d9462b87990fc2 0x20521cec37f161a 0x34c05643a18062) (w 0x34e0bd8cbc815b 0x297a076c0ed0735 0x125c697439b89de 0xfae2b78b848793))) (q (q (w 0x24521f9c4e91eb5 0xd4414b445389d6 0x12260c08a80852f 0x320a24ac2eb1b49) (w 0x1b848d3449f89da 0x143e2768d2489f3 0x335203fc00900fd 0x13b4764454b81be)) (q (w 0x15c636e858a8ad7 0x4712211c1830845 0x18b46d745898496 0x163628f913a8b17) (w 0x415a21ec3b10879 0x1004887458f8b3a 0x179e8d180e28ba7 0x20c214cc2991061))))))) (q (q (q (q (q (q (w 0xa74418429b8536 0x69e0d38830853b 0x20c20d2c1a51061 0xa9c41842a5854a) (w 0x178e2f18830854f 0x20c22ecc5d91061 0x177441845e58bca 0x177e2ef88308bbb)) (q (w 0x20c2176c2ed1061 0xaa4418432b8656 0xa4e14988308553 0x20c2104c2091061) (w 0x23c418408b8116 0x2460488830811f 0x20c2042c0851061 0x1d441840818102))) (q (q (w 0x1f603e883080eb 0x20c20d5c1ab1061 0xba441842f185e2 0x82e105883085d3) (w 0x20c20ebc1d71061 0x76c41841dd83ba 0x6a60d4883083b7 0x20c20d7c1af1061)) (q (w 0x81441840898112 0x7660ec8830840b 0x20c217bc2f71061 0x834418420f841e) (w 0x85610a8830841b 0x792108c2111061 0x7ac0f341e583d6 0x6d60f581b483cf)))) (q (q (q (w 0xab2180c1eb0601 0x7ac2f742ad83d6 0x17a60f585e88bd7 0x252049c1eb0125) (w 0x7ac17f409583d6 0x7ae0f582fa85ff 0x85217dc0070fb5 0x76c2e745ed854e)) (q (w 0x13b404883f68bdf 0x17f631890fa87ef 0x193644786971111 0x85a329c1d9001d) (w 0x212209ac135026e 0x251c4ce41378dc6 0x1b8c34cc2a70caf 0x1e0e6158fba8d97))) (q (q (w 0x187a0f2c26103c9 0x47723e7c37f23ba 0x16b23edd1b90b52 0x1f86161868b0d62) (w 0x7f40fc822d1ead 0x15a41e890049063 0xdca1e8c4e301be 0x3a7415348eb85da)) (q (w 0xc9449a48ed84d6 0x24566ac86189217 0x1bf249ccb6b1fd5 0xb4c16b82b704a2) (w 0x310c4e08a208dfb 0x12ac7d487ec92c3 0x37841d58a7d11f6 0x439419186fc91f7))))) (q (q (q (q (w 0x225237ec69f066a 0x3eea4b6c8db1a56 0x5d40c98ef504fa 0x2a9c34283ab1ad2) (w 0x4046af84d3120a 0x1f9c3ce8749099e 0x5d607e8f010ed6 0x64e09280130585)) (q (w 0xaa40ed85dd0421 0xa740d48210899f 0x8c102911289a7 0xbc404291128047) (w 0x17b617685ec840b 0xe32482c68d19c9 0x2e824c8c4bb082a 0x126461349938112))) (q (q (w 0x2b60568128933b 0x84c16f81a71475 0x2f4484649b785da 0x28561788ea293cb) (w 0x1be252dc3a705b1 0x180248ec73d123a 0x439c8ce46019f26 0x29f60ed820c94bf)) (q (w 0x1c02540c9ad058d 0xcac1b64a99a0f6 0x16142ab8dcc9537 0x3c9c4ac4a9f8b0e) (w 0x1a7c29085570af2 0xa741498226954f 0x10ec1b18e648527 0x1c243c783b918ae)))) (q (q (q (w 0x11c41f2803700da 0x1cec00181a080db 0xc7c38186ff020a 0x7341618b090632) (w 0x73615882d105a6 0x50c0a081eb0121 0x24417a83f8853b 0x2b2636d896e9577)) (q (w 0x2a0e0ed82ed1505 0xbb41e6804d05c1 0x46d2565c5ef1476 0xfc0604ad58c4e) (w 0x16ec505403f818a 0x16ee34480fd19be 0x3c52010c0210129 0x1d7429282890bf2))) (q (q (w 0x2563ad86ff0f7e 0x2d3a292c6e51091 0x19ac864822d03be 0x39e42fc8467207e) (w 0xbec316862b0d3e 0x43242c541df9e02 0xbec78081df1382 0x20d442388451072)) (q (w 0x1bb42bb835b0a4a 0x2f7c41e84b30dd6 0x3946df41dfa22a 0x20ec278853d15df) (w 0x62c41e8afb800e 0x40220efc1df102a 0x2147094b1781b6 0x2c5e0858b169633)))))) (q (q (q (q (q (w 0x3c440a480251335 0xbbc0c5908701ca 0xc7415e402589e2 0xeac1928d671ee2) (w 0x211441c869f0c4a 0x314442242bd908e 0xeac8914b379276 0x1bb415e893b1072)) (q (w 0x189441e8b478dd6 0x210c3758525108e 0xaf43188b46969f 0x211c5a788bd11aa) (w 0xaf629286eb0dda 0x1496474831d1269 0x40fa5a3c325095a 0x78634f838703c2))) (q (q (w 0x784192831d1c75 0x20e440a8e29108e 0xaf40ed82de83c3 0xbb40c682a506e6) (w 0x93423a8a2f0ffa 0x24cc7938835065a 0x20dc0f0860516d6 0x130c70a883f0642)) (q (w 0x211c34f88150d6e 0x2520f0c8391c52 0xc74190806b00ce 0x17e48ab903f0d66) (w 0x1a7c19284451252 0xc8449a4095895a 0x2f045a342bd864a 0x2541ff8175057a)))) (q (q (q (w 0x11140f084ad11d2 0x38a440a88471072 0x29cc4974095800e 0x1e4007417583b6) (w 0x2c6458b81e19426 0x255427882f11226 0x38a4423883b107e 0x1adc17881751c2a)) (q (w 0x255442342bd8986 0x44da497ce2905bf 0x1a7c0318935207e 0x94216883e80c7) (w 0x20ec192831d00c6 0x24bc1ad8e29108e 0x463a031c2c9057a 0x20fc2aa8f0f0a32))) (q (q (w 0x20d4190893f15f6 0x111404a8e29108e 0x20e4003809500c6 0x1a4c44c40639086) (w 0x3cc1778aa4857b 0x28cc41b85c5166e 0x211c41c83ab14c2 0x16d404a86591c52)) (q (w 0x20d204ac0630c4a 0x1894714884705f6 0x1d42031c09500c6 0x6bc1074095863a) (w 0x29d46ca8ec6835f 0x44c177817d1912 0x111603c829085f7 0x24be0ec811705b9))))) (q (q (q (q (w 0x298626f8d071ffd 0x51c0a18d531d8d 0x25ac8134a738226 0x393c2eb864f0896) (w 0xe4765464f877e 0x259c09282b51dbe 0x286403581991ce6 0xdc01d812492cf)) (q (w 0x23ae1a788ea92d7 0x4662552cd7d19d9 0x2c8c5528c730a6a 0xc844c081608a6b) (w 0xb841aa81e682c3 0x1ec0078db521ea 0x44c0a280870122 0x5a44d080d086ab))) (q (q (w 0x31cc29f4afb8226 0x54406a453f87d6 0x3cc47b887a81ab 0x23d46838c990746) (w 0x23147d8840b0ade 0x79a0a8c8b7104a 0x189c38848f59c62 0x17cc3e085c1032a)) (q (w 0xcbc19981c50b3a 0x23de0898a608e23 0x1b62530c32d17c9 0x2c84311868b1756) (w 0x842590c1c51a2e 0x2147c84b3784d6 0x2d3e65484de968f 0x2eae2ef83bf2215)))) (q (q (q (w 0xbbc0048d530521 0x244a384448523 0x6d611c81b4888b 0x84c14c89b70371) (w 0x6e62ef81db042a 0x328a10ac2a901a1 0x17841fd423992be 0x2fdc7bb43938726)) (q (w 0x36d432743fb931a 0x7147798c4e936f 0x2fde7598a12976f 0xb1a227c44f1df1) (w 0x137a602c0e70356 0x9840f34c0b808a 0x98608a90f505c2 0x32ea621d0691191))) (q (q (w 0x31460a1814700f2 0x96610b82590425 0x9c481c82511379 0x1fe04f807e98af) (w 0xd0a04fc01b1259 0x1982638c325063a 0x1aca63cd1611bfa 0x31ee15d85f901ba)) (q (w 0x173a641c10b1569 0x473a644c1db0bb2 0x378422b4c8d866e 0x24ac7c79078991f) (w 0x167452a86c3121e 0x12c0f34ca18d3e 0xa9c1508f671fca 0x12e1a7836d052e)))))))) (q (q (q (q (q (q (q (w 0x15b429b8c851451 0x12e176804a83cf 0x362a514cdc5106d 0x1c4a1f4d1a507d2) (w 0x102c2b68c190a6e 0x14de87588371452 0x187c4bf90771989 0x6944784a298b3a)) (q (w 0x1043078bf2990b 0x102c2b68d8b1832 0x19b4006800912be 0xbb449740418cde) (w 0xe045b4466d869e 0x24be7f4840a8cdf 0x2da632190e30cfd 0x2b14321856f06d1))) (q (q (w 0x139c8a343698656 0x2fce7cc820c958b 0x3c520844f1ce1 0x1e4042813d040a) (w 0x8160e289f4827b 0x2b42227c2811d51 0x14c47e549f58ace 0x1a2404c4ad1911e)) (q (w 0x14c416588749947 0x14c416588769953 0x108435a4cbd9112 0x13ac30e85910816) (w 0x10862b48c8b1be2 0x164600480811df9 0x3c60a980f11b45 0x54e89583ef1fdd)))) (q (q (q (w 0x331634889850941 0x49425c8ca32265 0x2b4c5854ca380d6 0xb162758faf058a) (w 0x34e2585c4871621 0x3fba588c5692232 0x33ac2a085331712 0x40dc47d4cd18ad2)) (q (w 0x36a462e8c1d07c6 0x28d247dc59d0756 0x1fc60b4a35831a 0x33c422991470946) (w 0x1fe2b484d109d6 0xdd2251c18d22f5 0x372260ec9470316 0x1f3c43e4cd585da))) (q (q (w 0x388a66cc87710fe 0x3ebc2054ce3830a 0x134c41344d189a2 0x188c1d18045121e) (w 0x3fa46c58e7d0ce6 0x1162b48fc31e0e 0x183c2d9842910d1 0x10a666c85e30352)) (q (w 0x34da229c45309a1 0x121c321867f049e 0x121e0798e20849f 0x71480a82d70746) (w 0x6141b844d18ad2 0x14bc2b2859689a7 0x2ecc5158cf88acb 0x18f475285dd054e))))) (q (q (q (q (w 0x21a62b48b908ce7 0x78266cc6150cf9 0x62c58b82ef1632 0xbb43da41e189e2) (w 0x12ac6ff8cc89633 0x102a470c8e10d1a 0x61c205441d883a 0x61e0c58a6514ce)) (q (w 0x16642ca852f1af1 0xe6e1cd87d709de 0x290c0f48367041d 0x30644fc823f0082) (w 0x34cc6698fe70ad2 0x1264153867f0c8a 0xe2c05e404185ea 0x360c334826b0186))) (q (q (w 0x21400740bd8c46 0x194a03cc079047f 0x21020d3c2e3034e 0x1b3427083a31566) (w 0x1a4450a82e10376 0x210c37982f10226 0x35921b3d115106a 0x3374101438b8e02)) (q (w 0x20e47b28845193e 0x35cc355883b102a 0x1bcc41f84ef906e 0x45c171436786ce) (w 0x3b5208bc2e903b2 0x15821b3c6f306ce 0x161c3e4840b0862 0x11c464f8d651ab6)))) (q (q (q (w 0x462426186b7108a 0x884681832d0446 0x42b4205452f9072 0x356c045829b0142) (w 0x88c110816901a2 0x44c55888370a5e 0xd9c8c4883505e2 0x2d32297d115107e)) (q (w 0x158641c884508e2 0xb7a2cac321108d 0x1a2c557452f8a5e 0x194e2978ed48b33) (w 0x17262e481a50e31 0x1f5e297883505ee 0x1c28f8e511179 0x27e6013883f1076))) (q (q (w 0x211c3eb905d20b6 0x1582297c52f0ca6 0x13bc41b883b1ae6 0x81a277c52f107e) (w 0x211c28f85830a9a 0x20dc76a883b004e 0x23247ae85b08ac3 0x22ac462889d118e)) (q (w 0x13bc76a84fd0ac2 0xd9e1b3852f106a 0xd9c42389f920b9 0xd9e41a84ef1daa) (w 0x3d7c2ce831920bd 0x3e345cc862715aa 0x11c464f85870a02 0x13be1588c671eca)))))) (q (q (q (q (q (w 0x14be41c8843108a 0x26d40e685bd13f9 0x11c41b1835f1cca 0x210c2b0c2b118ce) (w 0x130c29788451072 0x41dc16c452f8d56 0x7342ce837f1066 0x16c61588c6705b3)) (q (w 0x14be41d811f0a5d 0x20da329c22d1f29 0x14be16f83670a5e 0x4c2538b8f07c9) (w 0x27c49684bd0976 0x14be297883e8faf 0x22f444d856109dd 0x47c00383211176))) (q (q (w 0x1a0413f4561a0ba 0x11c46f68c351fbe 0x22c445484cd18ce 0x47c2b08899115e) (w 0x14bc41f905d0562 0x2f4368452f86ce 0x15340b487fd0116 0x9fc2388e1d0b0e)) (q (w 0x1aac37988450a3e 0x14bc41d88391fe2 0x80a297c83f106e 0x327c2c388290a02) (w 0x80e7b2847109de 0x319c18f8ae70ea9 0xc645038c930246 0xac4101882b11aa)))) (q (q (q (w 0xc7c8bc4203809e 0xc64649812309df 0x228440f8c6702de 0xc8410145618562) (w 0x2c1c1c542038ac2 0x80e101883a8717 0x158667e8a5f0e75 0xb0c30b851f0fae)) (q (w 0x221c449881d03c6 0x14bc10188891122 0x449a101c3670562 0xc8418c86170fae) (w 0x227444688c718ce 0xac410188ab118a 0x1a067f8820386ce 0x20524fcc32d0da9))) (q (q (w 0xdfc8a84a5f97e2 0x3d941918435097a 0x5bc8128bf92292 0x1a0428f8a5f1056) (w 0x1a0641c83670a5e 0x2564487c439121d 0x19847b0841920be 0xcbc19986d90c46)) (q (w 0x297e280854d065a 0x2cac51086b115a9 0x239435585210de6 0x2b5c0b78c9f0a02) (w 0x226441088af1162 0x14bc1b386b70d02 0x80e41f88370406 0x6b4154808b042d))))) (q (q (q (q (w 0xd9e43e87ff0bc6 0x21f44f48b0d1451 0x1aac32c887f0d22 0x160c77c8ae28a5f) (w 0x184c35a8515142a 0x1b6c17881131562 0x3d942974681a1d6 0x8ca297c68110ea)) (q (w 0x187c1bf8ccd1732 0x3d9434888b90b3a 0x196429788bb1136 0xd9a119c595000e) (w 0x9fc78f82f70b92 0x5ec509452f8a3e 0x201c27b905b0116 0x301441c827f0a5e))) (q (q (w 0xbdc76a88470a3e 0x8ce00382030466 0x1c5a13fcf1f06cd 0x44c5588ac91cce) (w 0x20f4875883505e2 0x2a1c13f883886cf 0xd9c2ca884705ee 0x80c003823302e2)) (q (w 0x91c0e688cc8467 0xcb44da8365073a 0x30d42a686d50d22 0x1b6c35580070cb2) (w 0x22c0bd8d3084ff 0xe7440581e70552 0x1b6c35582c90cb2 0x1a4408f827f21d6)))) (q (q (q (w 0xe7445c427f9072 0x1c32c827f1136 0x9fe76a86910d56 0xd9e154808b1a61) (w 0x341446681ad0e31 0x45443ad833306ca 0x3c7c41c439d85ee 0x160c18d8435073a)) (q (w 0x147c86583230b0e 0x196413f8595108e 0x34c213fc2330406 0x203402881e70552) (w 0x14742bf8a2907ca 0x1b6c35581690cb2 0x2c34643837f21d6 0x5c4164884106fe))) (q (q (w 0x1c101883d0d22 0xd9a1cec23304fe 0x226c40190eb03ce 0xb24101839d0db6) (w 0x5c40b480070466 0x9fe2ca823384fe 0x9fc1b3c789108d 0x2b2420542338466)) (q (w 0x1c41e90eb1f62 0xe7634888b884ff 0x8cc27e827f0405 0x324c63384ee8407) (w 0x20b446b83190246 0x20b2119c2b10642 0x8ce119816f0642 0x12f213fc2030b29))))))) (q (q (q (q (q (q (w 0x9fc1b344f786ee 0x140c7d942038406 0x80e101883a84ff 0x15340798c25170d) (w 0xd9e3918d1300ce 0x12f2101c203106d 0x277c297d085235a 0x80e101883e8b93)) (q (w 0xbc4089817f028d 0x1e427588830d03 0x1b741034719a272 0x23963488846840f) (w 0x211c2758569040d 0x27a673f8846840f 0x3b12103c203040e 0xc841034a1385e2))) (q (q (w 0x1a0627586809453 0x24b2532c4eb1545 0x4437f873b0342 0x282c483800f049a) (w 0xc7453280f30222 0x1e43408873064a 0x224444991391eba 0x80c1038a2920ba)) (q (w 0x1a062a18cc4840f 0x165a514c8830dba 0x40ec83985430896 0x233a225c5690dba) (w 0x187c40588271f4e 0x112c19685f10306 0x23944238fa323b6 0x165e4218203040e)))) (q (q (q (w 0x201436e85430845 0x13ec41188471bc6 0x81c10180070b2e 0x187c56842078642) (w 0x15a48ed86910be2 0x2d7c19f44239122 0x2b543588df4867f 0x27142e045979956)) (q (w 0x1984123915307aa 0x1ac44918d7f0822 0xc942cb8ccb0a36 0x22547ae88ef063a) (w 0x417444888930846 0x3ff2103c203040e 0x41cc2288577122e 0x1c44d88a52076))) (q (q (w 0x200c0c1844a8847 0x221c211881f1f4e 0x22947d1832d1146 0x221c19080071136) (w 0x3fc4103c203040e 0x39dc11f81488847 0xbdc27580e302fe 0x80c10385692272)) (q (w 0x187e0c187fc8293 0x20168ba910d1199 0x1a241ea86b1096d 0x3e3c8aa86690cc6) (w 0xd7c1ae8af90c52 0xd321eac31b0646 0x436a1a6c8051eba 0x26b446782c70b3a))))) (q (q (q (q (w 0x220408b82e922ea 0x1d521a6c34d11aa 0x12de199835f1e32 0x4bc402d15d0ea9) (w 0x44cc77784109047 0xd8c42d85971c3e 0xc6c25b8b071046 0xd361a688430646)) (q (w 0x2c1c1b28d051009 0x20541a68844900b 0x40f421182070292 0x52641d8839106e) (w 0x1ad2103c569236d 0x1b8487586131be2 0x89c18a8d1e869b 0x5741a686450816))) (q (q (w 0x89e7d1907321d6 0x3ebc1628b0b1f8d 0xb162b486e109d6 0x5241a6c227108d) (w 0x108e19089e90406 0xb140a448239fe2 0x1b8436a42c58406 0x342c1ab49178ad2)) (q (w 0x14cc7f48d230c8a 0x245a1abc5690dc2 0xf3c2434645865a 0x205436886430246) (w 0x9c08b85690dc2 0x108c0a48203106a 0xb1440a4423858a 0x190e57e840a858b)))) (q (q (q (w 0x27a637081691c46 0xd5c4f488051085 0x1b541648569065a 0xc8c18d85690dc2) (w 0x108c1018149058a 0x20ec81e88391046 0x80e1288e608293 0x32b20a4c149106d)) (q (w 0x195c0be82c58532 0x211c0a486df128e 0x3c03c8ebe8847 0x251c3368c830226) (w 0x4502402c83502fa 0x96a411c36b04d6 0x11c4411832d0b2e 0x5f441f88450a3e))) (q (q (w 0x210c4028031128e 0x108e0a484231072 0xd3c36f8455197d 0xbb4402c84708ab) (w 0x36da411c149106a 0x3fc441c86178c2e 0x3872411c8231086 0x21144f4c51f0402)) (q (w 0x210c40a883f1072 0x1b2c211c8230846 0x69c10b48238292 0x12c41a4a659562) (w 0x185c7f84a678dc6 0x185e41c8a671086 0x12e371804b1035 0xd9c1768b39138d)))))) (q (q (q (q (q (w 0x271e371804b106a 0x63c21885e30839 0x3c7c4968ccb1082 0x1b8c7d882a7064a) (w 0x13f430b89c70a3e 0x271e0a484231046 0xda42f181ad0839 0x3ec437182a7104e)) (q (w 0xd9c59c8c3e86d3 0x271c1958f1f06d2 0x13f430b86e30d6e 0x20e40a484231046) (w 0x3e8c4234367907e 0x107635b8b1506d3 0x1ac46878d7f1f99 0x165c66585150a36))) (q (q (w 0x1f3c44088ef064a 0x108e2b48cd5063a 0x10742118cd510fd 0x6141628374883b) (w 0x1074162c32b0dca 0x24b41588560883b 0x158629888468847 0x332a30bc05d14ed)) (q (w 0x72c7ae85971246 0xcb44da88451086 0x1b94192831d0daa 0x15a420e8561058a) (w 0x107641c814906ce 0x134a2b0cb191105 0x1b942b08429069e 0x89c2b48c19054e)))) (q (q (q (w 0x10a60a48367083a 0x3cc0dd80450c85 0x134c1968907136a 0xa9c372882919c6) (w 0x11622985691832 0x442f1860f1b55 0x1f3c6718c6b1082 0x2c1c4da88430396)) (q (w 0x211c18e86d5065a 0xac4022892d031e 0x306411486e50852 0xd9c20e82270ad2) (w 0xb140a440458292 0x52402288388293 0x3992022c83b06ce 0x5261b5826b1556))) (q (q (w 0x89e04f894b15bd 0x146429086b120c1 0x10760be89a686cf 0x11641d80452079) (w 0x32c41f189eb1f15 0x10a61d58471099a 0x1b6c87581e723b1 0x35c070823883cf)) (q (w 0x13b417883550473 0x165e41a8453808a 0x35c070895f09bd 0x4ae276812b0bc7) (w 0x42c423b8a5f0b09 0x3cc4838b3d0f9f 0x5a4276812b028a 0xc84422914302f6))))) (q (q (q (q (w 0x178a095c8371086 0x1ff2096c4ed025a 0x240c2c847cf8f9e 0x97436c84590c46) (w 0x3b7212ec3bb09ae 0x102c59a84850412 0x274550825d18e6 0x82685984ed0122)) (q (w 0xcb410480d10f9d 0xafc0798999120e 0x130c1908847025a 0x165c048812b0592) (w 0x4b641b8845008a 0xc8459e87cf1a7d 0x1372104c84502d2 0x824449891f0a9a))) (q (q (w 0x13b4096813102f6 0x11404885970256 0x2c02096c83f1086 0x24fc14e4131864a) (w 0x147c098420981e6 0x79c2ca889504bb 0x11432c82c907a6 0x4b641f812d0b2e)) (q (w 0x455433484331571 0x10ce57c835d18b2 0x10cc69f8f791ac9 0x41ec25d85171afe) (w 0x3e4c0198af70952 0x48c094831f15c2 0x210c40a88450632 0xa1c5384433809e)))) (q (q (q (w 0xf4c35b843289af 0x4b402288370986 0x184c6084433907e 0x39a420586b50ada) (w 0x165e56486db21d6 0x256a309c81b105a 0x1c5c2b6851302aa 0x2b2487585150816)) (q (w 0x2bdc41a884720f6 0x48c0948f930066 0x13c19084c30c26 0x144e74d8aae82ab) (w 0x4b42198155106d 0x147400d851282ab 0x2bca219c4b90976 0x16746348b991b9a))) (q (q (w 0x2352289c2b1155e 0xc7c3aa8513025e 0x3d459f873b0e0a 0x4a409190e70066) (w 0x20540b78c930632 0xb240f382328a27 0x243c0d041e78a26 0x345439d8dcd087e)) (q (w 0x1b4c8738705194e 0x48c649803301ea 0x8ce49682310252 0x48a0f3c1e7106d) (w 0x79c41f4513a326 0x682096c12d02aa 0x16520aac38d1776 0x12047e4415382a6))))))))) (q (q (q (q (q (q (q (q (w 0x12063708cd083cf 0x4b602281530259 0x20da0a9c4071f91 0x3cc66b412d825a) (w 0x3d2c67b840b218e 0x184e2b484e91a32 0x18e2096c12d1075 0x4b481e46398fda)) (q (w 0xed46b5412d9076 0x3b5235ac59d0b1e 0x3f5a369c847025a 0x21ec61d858708ee) (w 0xd5238bc1690d56 0x127c38b811715b2 0x415238bc4ed05ee 0x2d2c3e7cbf9086a))) (q (q (w 0x21ec61d882382de 0x2a02481c6ab1036 0x160c2a68c11034a 0x20fc01382e90a3e) (w 0x1bcc38b8903022e 0x4b402286d30d56 0x6ac00747178cb2 0xbdc088810d04b2)) (q (w 0x964071814484b3 0x240e04884ed05ee 0x206c11d816f0f9d 0x1aac43d8c3b1206) (w 0xd5424a802c8477 0xba404884ed22ea 0x10d482a8814892b 0x9c28f85870b06)))) (q (q (q (w 0xbd411d8495107e 0x4b402286d3108a 0x25fa11dc8370e2e 0x2e9c24f4495802a) (w 0x457a38bc51f05ee 0x1c5c027851f0636 0x6c3c08eec8e2f 0x20fa3e7c59d1692)) (q (w 0x4b402286d30e2e 0x45d446746d38476 0x10d466e8b5c8e2f 0x160c2c38323210a) (w 0x9640a381692196 0xb2404884ed05ee 0x1c5c17a88150a3e 0x137238bc51f1046))) (q (q (w 0x208e04884ed04b2 0x31fc3ad87930c71 0x208c414859d18b2 0x161c191854d086a) (w 0xc6c00383d30b06 0x211417a86b70a3e 0x9640a346398592 0x13c04884ed05ee)) (q (w 0x211417a863902d2 0x30a212cc7170592 0x147c38b825902de 0x114369883f1fe2) (w 0x380a11dc23b025a 0x8ec41b4259870a 0x99c022423ba07a 0xbdc4c1849e8c73))))) (q (q (q (q (w 0x14cc8b8449f8aee 0x23c7a5818307f2 0x20521fcc4e90936 0x4b411d8045093e) (w 0x146c35884108937 0x1fd4429866a893f 0x13dc2d946d39dde 0x16fc22485c089ef)) (q (w 0x3bbc18d83231afe 0x21f44e58baf0b3a 0x2a02224c65910fe 0xba4738800f0356) (w 0x211c8ba8449022e 0x13da224c4e90ad2 0xc6c24f86d30be2 0x4bc3fe82870646))) (q (q (w 0x17941fc884310d6 0x1f3c3e041ad835a 0xc6c42188410be6 0x126c2248847035a) (w 0x196431c80450ad2 0x4b641b812d0476 0x11409684811089 0x5fc882412d8476)) (q (w 0x20ec096903c835b 0x10744cb8c50825b 0x13b44a3809102fa 0x20f4022812d0477) (w 0x30ec2e443f9800e 0x8ca224c6911106 0x24b2119c81519e6 0x1a44423851f0a5e)))) (q (q (q (w 0x20fc02285e50892 0x102c04790ac8937 0xd2c1a880a11ab6 0xa940c0837111e2) (w 0x1b7c8c482330dbe 0x2112119c3d3108a 0x2d5c413434b96b6 0x8cc1a5449f905a)) (q (w 0x126c41a883f1086 0x40f41fc8045025a 0x20f40c283f28467 0x11411986e5000e) (w 0xa6409a4233825a 0x29641aa8ab1034e 0xbb464184ed0226 0x6ec0d48f66826b))) (q (q (w 0x35fc2f885c10b66 0x1a2425389eb0d66 0xc7419283770d0a 0x69e28f84bd1d2e) (w 0x20120d4c2a50d51 0x20320d3c2ed034e 0x235c28f8ca70352 0xd3c4228815034e)) (q (w 0x4d441f869105da 0x11409682330bca 0x1f6c0d4880a826b 0x201428f9085194e) (w 0x115424f82ed069e 0x1abc59d41a785da 0x2d243e089f70582 0x2324461859d0be6)))))) (q (q (q (q (q (w 0xbb422a81a7118a 0x4b4422813508a6 0x8cc0968a450466 0x69e8ba8135a07a) (w 0x69c76a834b107d 0x4b409a82c5026a 0x38dc09141359076 0x48c5678128834f)) (q (w 0xc741928acc8467 0x251c40a42c5925a 0xa9c32b88148697 0xd5609681350dc6) (w 0x85c107807d03d1 0x7a615382f5052e 0x211a10bc35b0a6d 0x19641e9821704ba))) (q (q (w 0x4d40228835107e 0x2d0482d4217825a 0x85e1aa8217107a 0x244641811314c9) (w 0xa9c17a804b05da 0x4d4022903d0592 0x5a40d3812d042e 0x85c1a782ed06e6)) (q (w 0x4b409a86e3054e 0xc4402083f28097 0x1141e9804b207a 0x4b409a86e30cb2) (w 0x109425f40419076 0x2444a384f50316 0x32140f4404b85ea 0xcac37182a71536)))) (q (q (q (w 0x1041e98659016e 0x106022812d026a 0xdfc7b98b0d1441 0x2b8441c8841193e) (w 0xdfc03689fc808b 0x20e442087d708e2 0x2114022883702e2 0x129c5c7406d92aa)) (q (w 0x2de8b58e87097a 0x20dc096c32111c9 0x69e238916a826b 0x16d435b813500d9) (w 0x20fc02088350986 0x2114027804480db 0x20da022c11f106e 0x4d608f8c93009e))) (q (q (w 0x168426186b70089 0x1042da813523c6 0x40f40368835107e 0x1b60ed8a14808b) (w 0x4d60228041102a 0x383c732818f166d 0x14426b810900e2 0xd220f4cf930066)) (q (w 0x1c2c38f81e90d22 0x48c0198f93123a 0x168426182c90252 0x76c2ec85cb0c46) (w 0x23220f4c16f0082 0x7a634881e90642 0x20e410bce871081 0xb242618af70952))))) (q (q (q (q (w 0x4a409180331f26 0x31d212ec1e902de 0x14a47db87b908ae 0x96425e84a9094e) (w 0x2544190837f1d0e 0x97444e88c71186 0x11409a883703d2 0x1b742104045a07a)) (q (w 0x10440a8595026b 0xc8451441e9808a 0x1f5c34888a484bb 0x168412e91e30642) (w 0x2da14bc8450b6a 0x241c8f180f306fe 0xc8418c84b70fae 0x97441c892d0462))) (q (q (w 0x411a05bc5690b6a 0xdfc42588db0a86 0x2dc45188cf0642 0x11402081e9052e) (w 0x39fc2ca40b7906e 0x1c6205bc0b720ba 0x2e3c33041e9826a 0x102c2f884ff0c36)) (q (w 0xd4c3118d5b23b6 0x3e8c839884d0c92 0x7a4413882d0dba 0x20ac19085690592) (w 0x7a62b491b7103e 0xa6c205859101e1 0x202c6ad81830142 0x37c41a989772092)))) (q (q (q (w 0x3e8c839884d0c92 0x16542b491b70dba 0x10409681e91bc6 0x20dc41c8045016e) (w 0x13ec263859481e3 0x13418182e305e2 0x217c323800d0012 0x76c2ec85cf0b96)) (q (w 0x37c4823400d8082 0xdfc42386dd109a 0x226c00688b90642 0x1c05b80f120ba) (w 0x4ea006c041008a 0xefc2ef83f70732 0x14fa022c92703ba 0xefc2ef809109da))) (q (q (w 0x2b205bc815009b 0x1d52056c051011e 0xccc1af80f18a26 0x2b410981bb136a) (w 0x20d44968231031e 0xbf405b85df0632 0xefc2ef85ef009a 0x40f4020800d106e)) (q (w 0x348c0883c815b 0x3605680070082 0x102c5158215062d 0x211c87586db1fd2) (w 0x3419085dd0c7a 0x25bc49740ad8082 0x1adc44a8bc521d6 0x20da05bc63d0cb2))))))) (q (q (q (q (q (q (w 0x122c7ee40ad815a 0x30d440382a90cfe 0x226c36d86d10a9a 0x18f40038847116e) (w 0x3419080410bba 0x76c5ff412d815a 0x26d40dd8bfe8277 0x370c196813b10f2)) (q (w 0xc840208007108e 0x4174056800d025a 0x1b8443440ad815a 0x34056903d025b) (w 0x2a0c41a400d8082 0x209a056c00d0082 0x4ee40f882b1fda 0x1fba0eec4a9042d))) (q (q (w 0x7740f4c22708e2 0x77619689b523aa 0x15347328f6b193d 0x1b7c64d8b310c46) (w 0x1042da869103ba 0x21140568847001a 0x15340a441dd9072 0x11c42c381691c3a)) (q (w 0x41ec0f441498a3e 0x522109c9b523aa 0x478c109832d0696 0x1042da8fed044e) (w 0x478a0a4c51f001a 0x2112109c2c3068a 0x20e40ee80ad0292 0x2ce41b84149907e)))) (q (q (q (w 0x11dc135832d03bb 0x6ec330866305a2 0x17c45e685cf0c46 0x21141df8e691be6) (w 0x211c36f8c8b0562 0x52400685df015a 0x11244e542158082 0x342ef8a83210a)) (q (w 0x27c3a242178082 0xac4109881484bb 0x84e28f85b50b42 0x421425e85f304b9) (w 0x84c24f82b10a3e 0x16d410a86ab042e 0x1040a4804d108a 0x102a0a4d03d107e))) (q (q (w 0x18f43718fe91526 0x16042a690e08427 0x2ddc22c88470a3e 0xa9c2ee883f1766) (w 0x52600680410292 0x1b94339804d00fd 0x21346f88984842b 0x85e37288830942)) (q (w 0x11743a3881722d5 0x12a47028add0df2 0x2b1c46884bb1baa 0x108a12ec8a50562) (w 0x216c12e85a10fae 0x97641688db114a 0x20ac40f910d104d 0xa6e8868840852f))))) (q (q (q (q (w 0x2052181c839108a 0x18043a24345842a 0x2114270910d0746 0x1b54196890701e6) (w 0x97415883451072 0x19cc2b480ad0a62 0x46042da835b0dca 0x340a4903d042a)) (q (w 0x2b67f8800d8082 0x1f603e8089001d 0x147c17b80e303fd 0x117c4f089608113) (w 0x452456b8bf92196 0x130c044813b02de 0x43bc5be40898a3e 0x233c89e89d906fe))) (q (q (w 0x147c26180891146 0x1bfc13a87f48113 0x3b5c0cf873b0ed2 0x17cc2d3801b1dde) (w 0x209c5d78b55187a 0x117c82a413b8636 0x147c09d816f2292 0x45d4044804d108a)) (q (w 0x13600680410b6a 0x226193873f0ee5 0x224c8ba8b57111d 0x20fc056800d009a) (w 0x3fc45e78788809b 0x20fc020804d001a 0x45d45ac404da07a 0x4ee0068845015a)))) (q (q (q (w 0x18f42ee8a2b0425 0x20fa0a4c2a70dc6 0x10402681490276 0x4604181404da07a) (w 0x3402080ad22ea 0x2b6003883d009a 0x417418b816902c5 0x246412083150dc2)) (q (w 0x274433b82930c42 0x274c20584931456 0x1b840968ed522ea 0x2b431e85dd1d4a) (w 0x2b6026800d0082 0x5a44238ea1052d 0x45d4478829906ea 0x15a48c08ed50daa))) (q (q (w 0x1b9481e8673146a 0x13405680310656 0x3641d8041001a 0x2772020c3ad00a5) (w 0x327a026c7490a0a 0x30c2029d0ab1d16 0x1d0411881a104f6 0x3b04380892d063a)) (q (w 0x241c5d28c70815b 0x71c6c4413b81fe 0x3b646e69132833f 0x11c40cf809b0c4e) (w 0x20e442182831cca 0x7fe006883f108a 0xe540538e59005d 0x43a465d8549044a)))))) (q (q (q (q (q (w 0x314c5c483bb12be 0x13b48d28e7109b6 0x316457f402f8226 0x145c22f8af90822) (w 0x160c2c2831f0632 0x29e14186ab06ca 0x15ac21785e90059 0x2bec6b88a590272)) (q (w 0x102c20680a702d2 0x1adc017854d0ade 0x3441a8113234a 0xb642181ff09da) (w 0x12a47d28cdd1b4d 0x28c457b80a713fe 0x48c570831f00aa 0x20540278b930252))) (q (q (w 0xb414180071086 0x7fc1e9800d0d6e 0x44a2016c83f108a 0x189c017c5170a3a) (w 0x3b8c732866b2282 0x20f2053c28308e2 0xb62ca8007005a 0x20e4753832d014d)) (q (w 0x37f2053c6ab1086 0x20520ffd05f07fa 0x1443aa812b167e 0x3aa41978191032e) (w 0x319c7538ddb1d9e 0xb240f582b11086 0x34141802d06b6 0x4454006802d014e)))) (q (q (q (w 0xb62ca883f108a 0x12f2053c9f91d4d 0x772095c2c31a6a 0x994223881516e6) (w 0x2c546d98d0304be 0x1adc41b88350dbe 0x20da0eec00d005a 0x372c80c4215805a)) (q (w 0x1c41e81dd0483 0xfb406141dd801a 0x9768d283e91b16 0x9745d080831345) (w 0x89436c82951b06 0x1b62112c181069e 0x9761a780bf1b06 0x3c8e883ed1ce1))) (q (q (w 0x97203bc08300ee 0x89420580a30922 0x101417340838302 0x360c74742258812) (w 0x27459780bf053e 0x20c24282251742 0x20e203bc18100ee 0x20e2a688471c3a)) (q (w 0x20d4112c1131569 0x20e44f4881484bb 0x77412e825f908e 0xbec41a425d842a) (w 0x129c660426589da 0x41ec2fd85f90d12 0x421418e8e9713be 0x1ff214acc3b1106))))) (q (q (q (q (w 0x99440a8b7300ee 0x117c5614077801a 0x12f42c08197094e 0x147c84289df1d2e) (w 0xa5403b854d108e 0x340ee825d07a6 0x210c003883d042a 0x456c74b884680ef)) (q (w 0x1ff210ac1c50106 0x160423b85e71342 0x147c0be84dd0a9a 0x8541e984ed108e) (w 0x302210acddb01e6 0x3e4816425d8106 0xac44168dff01ea 0x372c6ed915b1d2e))) (q (q (w 0x32d425e4265838a 0x10346ff80f501f2 0x211c20588150a3e 0xf4c132856f0ada) (w 0x3cc41b821504ba 0x7740168ddb1b96 0x210c03b82b1001a 0x3a5c0cb90dc805b)) (q (w 0x85600381c5125a 0x3e425e85f91969 0x85484281e31bfe 0x147c77f8ddb20f6) (w 0xac401688471176 0x774006800700ee 0x20d2016c83f108a 0x476a03bc569236e)))) (q (q (q (w 0x376431186630be2 0x3414188470ad2 0x7764aa802d106e 0x20d40ee8a450059) (w 0x1b7437282de83bb 0xb42b481dd014e 0x3cc26e402d801a 0x21120f1cddb03bb)) (q (w 0xb681e8843005a 0x210210ac5c705c9 0x996348825d9372 0x26143314295801a) (w 0xb9631186c9052f 0x20e2173c17b18a9 0x3401682651b76 0x20da181c847106a))) (q (q (w 0xf8a112c321044a 0xc5e22e80590752 0x89641a82250605 0xc6487e81ff2025) (w 0x69c2388e65063e 0x89401685b50d6e 0x311441c800d0506 0x28143fe41a7805a)) (q (w 0x188c32384d71cd2 0x265c483832d0db2 0x89401681a701e6 0x7fe0f7892c834f) (w 0xc8441f81a7108d 0x9947278838834f 0x211c4208e6905ca 0x372c2b78283005a)))))))) (q (q (q (q (q (q (w 0x8940d38321001a 0x362c1e5800e834f 0x227a181c40b1da6 0xd1600686911b96) (w 0xd141df84ed09b1 0xa56112802d052a 0x211a1a2c65316c1 0x9c45284295852a)) (q (w 0x26d450583431286 0x147c83d831d1e9e 0x130c35b8295064a 0x89481781a7023e) (w 0xc743aa4295801a 0x20fa1a4d07b13ba 0x9044234295852a 0xd4e112800d0697))) (q (q (w 0x179c50580f31901 0x3d3c2768db5127e 0xc7470e808320f6 0xd4c35583250a3e) (w 0x89481781a7005a 0x20fc14a854d001a 0xcb47748814834f 0x13c64f42258db2)) (q (w 0x399431182250a9a 0x852112c00d0506 0x3ba4091832d01e6 0x85641a8815009e) (w 0x393c12689ff1081 0xc6418f82e515f2 0x102c40a85491dd2 0x8542b7856d1072)))) (q (q (q (w 0xa0c01686b7044a 0x856423800d034e 0x20dc80c86df0c0d 0x8560068215108e) (w 0x13f40418f0b1071 0x2104160812b0bae 0x421484a89df0be2 0x20e28f86ab102a)) (q (w 0x69c006802d042a 0x904006412b907e 0xb404188470256 0x3d3a041c00d034e) (w 0x4ae5178f4301ea 0x3d0c51780f514f5 0x2114041883e834f 0x62c1f9807e8107))) (q (q (w 0xb409a82df0dca 0xa0c14b407f8106 0x29142988216826b 0x44ac34881350ce2) (w 0x21348398df10c46 0x34041802d0dba 0x1b945cd402d908e 0xb41908835106e)) (q (w 0xb209ac0830ad2 0x2cfc80b42158642 0x184a0d3cf43034e 0xc740d3888702a6) (w 0xac440e8a251bfe 0x85e18e81a682a7 0xfcc40a88391bfe 0x8540a986e50ff2))))) (q (q (q (q (w 0x1fc09a82b1005a 0x21140418577001a 0x3fc4016c007107a 0xdc18983b480ff) (w 0x2acc0cd878118ca 0x7140ca859d183e 0x210c4208ecf1d52 0xcb455540378506)) (q (w 0x20e0e282d71cda 0x40b209ac7f508f1 0x15409082d50572 0x7147548a2f00be) (w 0x66e66e8a2082a7 0x8560e2915b1d2d 0x4c112ceeb0da5 0x8147678ea90c52))) (q (q (w 0x20da120c3230506 0x197c82542958062 0x11c428f9085097a 0xb060138834852f) (w 0x160421f85f90335 0x66e28f8d2b2026 0x117c74b84a7052d 0xa5426186b70336)) (q (w 0x205403f800d005a 0xb400684c32126 0xc8c18d822480ff 0x9020cdc283025e) (w 0x66c76742258636 0x1fe03f883e8337 0xa0c112871102a5 0x9061358b5282a7)))) (q (q (q (w 0x1f7436986b11531 0x4bc1b283230636 0xa5e5c98be30506 0x59c2998b8909b1) (w 0x191c18a86d885cb 0x12940af8fc92176 0xc4e04e80090ad2 0x102a073c0e72272)) (q (w 0x1fa18aca3f07d6 0x15a4041407780ee 0xd4e2b484dd01e6 0x20dc112835f0335) (w 0x3403b80311086 0x3c0088ed5108e 0x13ac01680e31cee 0x4603f91390ad2))) (q (q (w 0x1fcc0cdca8f1081 0x20dc41c80e70ffa 0x211c00680310022 0x38c73b800f1daa) (w 0x44e42b484eb005a 0x45d401b401180fe 0x20dc18a83d30986 0x15a400680111a32)) (q (w 0x13ac03b8031023e 0x1fc0bf802d00fe 0x15a48d28d408023 0x1de1e28e20806f) (w 0x39e2748d190629 0x210c41c83d506c9 0x1adc1418835004e 0x1fc2258847005a)))))) (q (q (q (q (q (w 0x8f441b4225801a 0x1fc0168225106a 0xb9404e87fc844b 0x2e844d6812700ca) (w 0x20dc41a8c53004e 0x346401b86e501e6 0x205411284e907e6 0x1fc2b4800d005a)) (q (w 0xa6c42340378022 0xb476a91751072 0xde03f80372302 0x15a441489f909a1) (w 0x2052112c6e5001a 0x1ac754423d8022 0x47a214dc8d7114a 0x3401b828300d6))) (q (q (w 0x456c0a942e5847a 0xa5c17288a1038a 0x15a401682830536 0x1fc225800d006e) (w 0x28ba0a9c837047a 0x20e40e284d116c6 0x54c11286e51086 0x1fc00680370022)) (q (w 0x13a41a9884282a7 0x3403f803702a6 0x3f24729830282a7 0x121a03bc56900ee) (w 0xb1c4d681250796 0xa0c77a818f00d6 0x340a9807f005a 0xb2400883011072)))) (q (q (q (w 0x20dc11e800d006e 0x2a5c5478978844b 0x3ac189429b850a 0xe044c5400b8016) (w 0x1dc079897505a6 0x128c19682290016 0x207c40c829b0ff6 0x17ac42e40eb8dca)) (q (w 0x2a3c5178bd50cd2 0x1da142c28508ea 0xa143fe800b200e 0x3ac41c86e500d6) (w 0x15a411286e5182e 0x54c00680370022 0x15a4073802d00fe 0x4a2005c15300fe))) (q (q (w 0x20540b481831356 0x3403f80110016 0x187c7a08af88023 0x1adc1b2831b0646) (w 0x2b047f88a2502d2 0x8f4005802d0306 0x235a016c00d00fe 0x5a41338891052e)) (q (w 0x4427483530016 0xb4006807f047a 0xefc4f384da805b 0x5a42b4823d005a) (w 0x1fc00884e90016 0x211403f800b030a 0x460ee80828017 0xdfc5968c7504c5))))) (q (q (w 0x248c651402d80d6 0x263c168843b056e 0x9e45a28361040a 0xde0e28a2f04da) (w 0x34aa005c00b2079 0x1ac22e83e30876 0x2e005883a80ef 0x315c2f98ff71251)) (q (w 0x20e235860880ff 0x36346cf40e78cc6 0x1bd2075c4711c4e 0x1e1437f859f0d46) (w 0x7e41388197071e 0x1ac0758a19145e 0xeb41d5847122c2 0x2a7)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,712789),(5,17114726612),(6,17114497064),(8,77077212327697060853112873),(12,9372026980913873535142),(14,8412152194057900466201),(15,8117540257922913845381),(16,7379382258549992243241),(17,64986515060305552884154408),(18,1013427027100229785),(19,100609676443681),(21,68010047270111171421732997),(22,2535578529554177831152627573137433),(23,2515288692008095923066916013875253),(24,12953264180),(27,309516142797475436467270787097),(31,7674638256168252833927),(32,508954591547760647),(33,9408875406115842981921),(34,8523427204579470811176),(36,1139543211977138321),(37,77380144799400225215291432),(38,119989651124386389173518340),(39,123155503390753),(41,119688268336826805729697824),(49,900789752046477365),(54,1040449723704746024),(55,38388006873149258003284014),(58,79723788034088),(59,4169319985165457760281),(60,84122438541352),(62,110510717607976),(63,309519165702396850640966295593),(64,79723788017704),(65,901257829469620001630811988012),(66,84121834528808),(68,1319589879084384300),(69,84122371432488),(71,110510650499112),(72,110511187370024),(73,7379346223155702169641),(74,1769983376590487596),(76,56631425687559),(77,508963388110790697),(79,37936842579973),(83,77380661294669604869021737),(84,1216014784571498502),(86,296333799213776940494601659251879687565625307613413380),(91,77077913371525862199885888),(93,855784544783220788),(94,39881687938962874232937166036769054800),(104,123154966519841),(105,828746454143213701),(106,102814404739219),(108,12913153249393488019533),(110,51132458672198),(111,123709488275657),(113,10268876852),(115,7383104139015163946847759224930348),(116,1013427027905290373),(117,2535581004224998500372825181175847),(118,981903480318443653),(119,563017030543646797),(120,17531453764976303055044633),(127,1787976884513071108),(128,423386198628032519),(129,9372085506265330876488),(139,968374534258720808),(141,123709488177236),(142,963870386218524806),(149,180756777189407977340477317124),(150,1148550411634614487),(151,508942495712141344),(152,37783064348007572443684917),(153,968374536943902772),(154,6815169433920379027678899676250128),(155,141303418986622),(157,65965495183955675489167816702755774468),(158,569517405213601089508321861672),(164,9408924972110090608680),(168,42373807874515460454288265825774542872),(169,11419241665795411452362664965813192125661304922137),(170,247610980104290652114548727812),(172,77380587521269540593410208),(173,633898146676459607517467230240),(174,139104395993293),(176,66496602365111422388273205),(186,69822255308792517060386856),(187,564549019522214978939099987992),(195,77380144799408473029222553),(196,9408924968811555397777),(201,238718269719232517),(205,508961738373537809),(207,463910897015136263),(210,95118829191208),(211,2535580996970373576942185674383364),(212,869299194036363304),(213,90718635196456),(214,8302007711854148780084),(215,70126146975193350708174888),(216,77077507502615598076510342),(217,172884213550892417266390405701732030316568),(218,42207877501359258044382718646785843241),(219,12913153249393488076878),(220,4685801179857093708947682840977448),(228,571987392802971655),(230,17115838899636491119977047892611629080),(233,88859848225856477404135430),(234,10847144912193109417993),(235,100617059360808),(236,100616522227752),(237,127005875298344),(239,9482639881464035418294),(240,8301994206005082398760),(241,67103352950382310147399721),(242,860287595594170409),(243,8560302681627855233207),(244,18777414486423941722101818540110790662),(245,864792845494951977),(251,8412616117598762475574),(255,247727119315296265),(256,34155954861285006193008665),(257,33549831559837081724575750),(258,495452588020785193),(259,1148541614467506329),(260,4381498184319708179920257531944983),(261,128105520898088),(262,6789194543930004275240),(263,8560118009300832780328),(264,8560081975006121230376),(265,77077913376038259464437953),(266,549710361817663070894377328681),(267,309519164669221543879876222980),(269,140200484135007),(271,220455974060076),(275,4169401049958079438853),(279,279807697290302658488111005712),(281,1842020078498029585),(282,6382978816356022435886),(284,7969961824275611721877),(285,968384433756512296),(287,689131016531525672),(288,623994323614019177216954597425),(295,42540468476322859581028254412111716393),(298,61026586763311),(300,508962289807433805),(301,27808430148949908912529461),(302,1026867449184034857),(303,76169706017960394507427925),(304,69521167556555819269013545),(306,1139457439868297257),(308,16040190086),(317,980482665629869768148489871384),(319,53882311630898),(322,594281041702271853163058503697),(328,65289927318514506325500039),(329,132503634845736),(330,10268180532),(332,106114751766568),(334,4381498184319708211448209474748469),(338,106114751537192),(339,132504104607784),(340,132503030603816),(342,8855301943827497320489),(343,1315106069458231300),(349,237713202851774116047855476780),(350,139101643374664),(351,4361215774716056541024262223462453),(352,35737752207393),(354,37782621459499023270739972),(355,101166076821556),(357,139103321989303),(358,77077913371533560258298049),(364,1148605448983076126687264100134271979492671494),(365,314474553005990655443782287404),(367,16913006645),(371,990904628232224913),(372,101717106917416),(373,101717107744820),(374,106115288719400),(376,101717107744808),(377,14905541204447678767136),(378,132506789158952),(379,101715093651496),(380,77077913376038250873282585),(381,972895729965523097),(382,864792845495762997),(383,833265996822650921),(391,9445746393866841956545),(392,1013416031312281672),(395,508950193501446151),(405,106115287646248),(408,1819524072808636460),(415,38083524784860919811653676),(416,1432213955031851062),(417,4648867771589467684908),(418,4649088457317460467758),(419,10773348928149529100292),(420,309512818251381413798393987076),(421,68173412343849),(422,1148550411231879292),(427,631422266118196961304408219830),(435,309519165776215361479648952364),(436,1148541614467563644),(446,314474553005990649944881946668),(449,314474553042870632792386609225),(451,572025877320769606),(453,2292073236158125441925010654543876),(457,8892362086603686486152),(461,9445881507353623863456),(462,139102583029846),(463,66498890031623331374071940),(464,12952436760),(475,572019281996005446),(478,132506654990537),(481,8892371098750474723463),(483,8302007728900203028615),(484,1085480223091335304),(488,5172583969359257645680422563233926),(499,1139534415212847257),(503,9335065932723656401095),(504,574473095154568256077478568134),(509,65289927034751441219412030),(513,224306412503116),(515,123709488226505),(526,7969862735735947329669),(529,307039355249695642458421141508),(531,348489191426497603892315798599155198771376),(532,2535603291981999306071587867402265),(533,20771662165442471736186579746395111468),(534,572025878663061551),(537,16617317551517594937769367498180067365),(542,572025879065714767),(546,65289927318514504312086568),(550,8523726907),(551,3800322043399268081672),(555,1787969185918369801),(566,563003284902903825),(576,1148550411231879369),(577,314470925711986937148620578848),(580,1153027619828457617),(582,8302007728900002095254),(583,47832446869511),(586,463926289372356613),(592,8412616117599836217398),(598,69827377741871),(600,14351972260597132320786),(603,22065294568455230732992537),(614,508963389251969103),(615,72846303851792363083071528),(616,633902377437118297076432035881),(617,1153045212618539184),(618,4685765758937326682129),(631,17115128945972698464917962596919992324),(636,9408924968811555643564),(646,1144037465621504206),(647,8523364150336397279385),(649,1787959292192882713),(658,314474552378625692910005633068),(659,1567320846489067604),(661,4575211414528975290444),(662,2535541388028047405901083754987552),(664,139103321989175),(666,9408825884671951413449),(675,4686035998007196393489),(677,626470506219336878835113705648),(687,572019282331172911),(688,76171218979781193362751528),(690,77380661308244186030014624),(696,9408979020804251197601),(708,69825900978223),(709,38388006967750691788636218),(710,37783064352511172675223568),(711,463926289104052231),(714,16911966261),(715,1148557009375387831),(716,88255274626574772458553348),(719,213861857525859),(727,3726683684792017559557),(728,140210626096566909996003918473421469712390),(733,3800475183379724541977),(744,8892402627247341117606),(745,38388006963242143150956588),(748,128108608659496),(750,132506789404712),(751,128108608430120),(753,7969961824273598431381),(757,1080992018976014377),(758,72846340790326953545629736),(759,1044962120432017448),(763,572019281996062765),(766,572024229798363183),(769,37480832969673354212917292),(770,572024226576769071),(773,58337459918863052963446847),(774,38385424153325907137044505),(779,508946894630821893),(780,314456416978594864540265103366),(782,9445872500154771898583),(799,8892375605649576943782),(800,3726571094802407170065),(801,9445881516150321004748),(802,1148550411231879231),(806,105559827841088),(807,628946084029577262529404018834),(809,7583957037),(811,1153027619291340840),(818,4169450593401734242312),(822,9408807857626910089256),(823,2028451432237287613870988656263174),(824,68916594038346598693904425),(826,1135039060378517557),(828,4685936895723972141081),(832,77380587521257443749961782),(842,139103255052384),(844,1153054008711258152),(845,1744948),(846,138553767657525),(854,563001636575420442),(858,443777057683087131073410541561476171431961),(869,1148550409083887656),(890,213856219611140),(891,70126220757660545743331415),(892,216055242866692),(893,1787951593732325385),(894,38388006963242141405863958),(895,213858904293420),(896,222652312633348),(897,3318039),(898,224851335888900),(899,8523368657783106977924),(902,3252489),(903,3318025),(905,1139543211641413805),(906,3219725),(909,3318031),(910,3186967),(912,3252503),(913,436900845800595473),(914,8523368657784315240580),(915,3350807),(916,3219739),(918,3318043),(919,3350811),(923,3318049),(924,3350817),(926,3219749),(927,3252517),(929,3350821),(932,3252519),(933,3285287),(935,3350823),(936,216057927548972),(937,88859848194340626935234600),(938,217707194990636),(939,572024230469533743),(940,222105241501740),(941,224854020571180),(945,3285297),(947,3350833),(948,213861052039244),(949,216060075294796),(950,220458121805900),(952,85232591066091683374612499),(956,3350845),(957,3187007),(961,8215282099975579702837564225994828),(963,3252549),(965,3318085),(967,3187015),(969,3252551),(970,3318087),(972,222657145061452),(973,14942268070955837972498),(974,217709342736460),(975,14647120165776485146642),(976,14757800630218742456338),(977,27204004159657834113449988),(980,56631627227183),(981,3318097),(982,218259904036963),(983,224307217989731),(984,216060880781411),(985,15090008645184774283296),(986,1085491218207932599),(987,1080973871396167761),(989,88255274419400942658322436),(990,3318109),(992,59380540940324),(995,88255274419397643854831620),(996,3318111),(997,59380406329385),(1000,326706799303447465740655227091819147436086),(1001,3219821),(1002,101164264759348),(1003,37480869755060266966884357),(1007,3285357),(1008,563005485000073252),(1010,8892362091551219982469),(1012,65289927264466361451225224),(1016,117108257235078),(1018,62129655373872),(1019,32946549349750620708782124),(1020,12953329760),(1048,33852284393682372506288136),(1049,55531041890309),(1061,1157565307067269232),(1063,1085493418036633764),(1064,76472860093845647872565441),(1066,572019282331312175),(1067,9445872500154570506385),(1068,53332421566486),(1069,40135865606151),(1072,27203967239142594794635270),(1073,9445872500154503340192),(1074,4685968447310448222249),(1075,999917329072046233),(1076,9445881516150925041879),(1077,79169199546393),(1078,572019281593229374),(1079,41875063365406751041353875809564065846),(1080,463926292661289037),(1110,572017632124346401),(1136,2089320948200522316165638569402393),(1137,463924093772251215),(1138,1876092),(1139,1026930674592653397),(1140,69827377741886),(1141,77380661164109204261437480),(1142,8892199935569643872264),(1143,563012081533165641),(1144,140200686117036),(1145,69825297276990),(1146,69521425955105633276846121),(1147,569517707998534892515566739609),(1148,463922444504735766),(1149,2555893128923655251886275522117657),(1150,33854018585813373099032620),(1151,21103522817663573781386730943262277636),(1152,572024230469492798),(1154,30226281761146573642842116),(1155,34088551882774),(1156,65289632116567778698338437),(1157,37781293329957262518034478),(1158,38387158345440414719606809),(1160,3542202753600629358668),(1161,106113677860960),(1162,314463066513378650913555816466),(1163,1148550411231879358),(1164,1153061708514517182),(1165,454914145604149284),(1168,8006751703236677795904),(1169,37782363340203724858834988),(1170,833201119059836952),(1171,1040457422434017446),(1172,4612091385279905439790),(1173,69827377872990),(1174,3691421732),(1176,67103315980346163873636405),(1177,572024230469156911),(1178,2361467000100808409132),(1179,1157557610485874752),(1180,314473646348316744244521140240),(1181,69827377872958),(1182,572024229194113079),(1183,10805780544),(1184,7969822186296669438016),(1185,3172948079714691497988),(1186,4686031508153813434415),(1187,106115288473640),(1188,101715093749800),(1190,30239925592079),(1191,255036504203215198506912636946),(1192,55531981676597),(1193,4686036006804833083445),(1194,12885925941),(1195,1153060609002873052),(1196,3320765255823988736044),(1198,105007051874342),(1199,968384434159108228),(1201,567488741648990247),(1202,38083524784859270275760150),(1203,30528070413127668145135641),(1204,172883881487289813921330340642348712984601),(1205,4764934151),(1206,76171181937636324149952553),(1208,972894631259349139),(1209,571992890495336480),(1210,2287643987311497232388),(1213,9297843613625530097688),(1214,1819522972491563052),(1216,88520954478656),(1217,10805780576),(1219,1139543211977023641),(1220,9335137992517187469517),(1222,572019281996005438),(1223,463909248687333417),(1224,97926681156481205154676740),(1225,7933005275835657166888),(1226,968358042658717828),(1227,118207768879236),(1229,100615582834820),(1230,72846340961486832418758792),(1231,972894631259349140),(1232,64987179116064012466552977),(1234,571992890495352870),(1236,33854018585810625662386222),(1237,900803498021822473),(1238,10000318516),(1239,255033179546553311831286497284),(1240,178676679950412),(1241,38387564173822132165812249),(1242,34088551882790),(1243,628946084029577262529404018841),(1244,454910296507981865),(1245,9445818456959444811921),(1246,454892702644117542),(1247,2555799030971788623985631949955094),(1248,69827377856604),(1249,571992890495377446),(1250,6644473924),(1252,8412616123095850721344),(1254,508960090381426720),(1255,972894631259349145),(1258,4685909891719534927897),(1259,508960090515308561),(1260,454914145604223049),(1261,8255144021),(1262,218254266122244),(1263,50583239565348),(1264,8855464086055177527368),(1265,328801260268757017),(1266,463926289573814279),(1267,10133700633),(1269,68727664648261),(1270,508960089106333704),(1271,4169401049959085973529),(1272,77380144799408472895103136),(1273,508960089106333764),(1274,77380144799410672119767247),(1275,68726725247061),(1276,140754602934335),(1277,10804731912),(1280,46733808017444),(1281,727939574434689301094127222825),(1283,328793011515498503),(1284,314473646348514927369418973228),(1285,30240126844950),(1286,9408924968812025708689),(1287,572025879736918108),(1288,454892702174330888),(1289,65289927183388373549121576),(1290,968374536339922984),(1291,8892267487368991350926),(1293,8523260544995784310824),(1294,98834371735454046510235724),(1295,76773873955536453468586131),(1296,4649007398023202455628),(1297,31133160660864922755940356),(1298,15100813376),(1299,59380406329349),(1302,13825794191),(1303,328789163828887577),(1305,495452589698629654),(1307,508946894765105169),(1308,572024230469492830),(1309,106115691372716),(1310,1040455223477985487),(1311,1040455223679312073),(1312,972895730301067411),(1313,1153061707440644286),(1315,572017632728301606),(1316,69825632911422),(1317,60480052568102),(1318,1153045212618490032),(1319,309514329740787404001386004512),(1321,1144046262788087982),(1322,38387490413869084560539692),(1323,455617247499303311754627047497),(1325,31133566480225695843794948),(1326,67627347927110),(1328,77078319199900433626169407),(1329,77380661380305078804144288),(1332,65289410679070554162667671),(1333,71939609023160595293478920),(1334,3763527634444456624153),(1335,58337459990946486665846878),(1337,65289927187904618030112900),(1338,7969822190145161576581),(1340,4686036006804967260237),(1341,37780961243518592616644612),(1342,69822255308819459793289256),(1343,7121222419309793493125),(1345,1148544911525994536),(1346,1148541614467752086),(1348,8855473099851636269140),(1349,463918595878494230),(1350,572025879736934494),(1351,1031386441974095889),(1352,9445872500154570481824),(1354,436889300593090577),(1356,1824008432324231172),(1358,495452589698654246),(1359,15053115174631689027616),(1362,972894631326457989),(1363,2576175538829316989266697464004652),(1364,572019282331623472),(1365,140202632265839),(1366,1080943079768596521),(1367,88255274473445787856863236),(1369,56631627399206),(1370,1148524020133732502),(1371,9298239956233342033961),(1372,30226466255621554296102916),(1373,72845750562080487002808360),(1374,8855337954475728314409),(1375,8855464055267173736489),(1378,999917329071677572),(1379,9298185943824139460677),(1381,4706091021030469692809835504304168),(1382,30225285519868054475153412),(1385,9408924968811891458255),(1387,4169401060404647960601),(1389,69827377356839),(1390,3136320334185749331972),(1391,508960089106317320),(1392,508960089911697440),(1393,118210788769887),(1394,31131979875570177766735876),(1396,69825498669118),(1397,1837530776884428881),(1398,4685972948162437439538),(1399,8117540287063126179993),(1400,508967237811183693),(1401,3726656680789526233092),(1402,495452590638030889),(1403,3173083187703512612868),(1404,4648863265240792809516),(1407,37480722248671019093557292),(1409,30238717452307),(1410,47832917008403),(1411,34088551653395),(1412,222105711321134),(1414,53332421550148),(1415,572010485097603104),(1416,77077507516135194125517000),(1417,4501460462632102674469),(1418,106115690905654),(1419,65289853441460719838240915),(1420,1085491218207924264),(1421,105559626096665),(1422,558481542058721324),(1423,558478243121184812),(1424,9408839333338694475817),(1425,1148536116775346377),(1426,4169419068205819101221),(1427,69822679752751),(1428,15089684372816524361732),(1430,3726625152843020312601),(1433,132506252427473),(1436,12953329680),(1438,10805780496),(1439,1787959290313760772),(1441,328785314934104086),(1442,40134926139417),(1443,65289853400911829846237224),(1447,8486475169636828758150),(1448,68725181653069),(1449,623994323614019177216954728608),(1454,33853944789827131569438764),(1456,567488741649006636),(1458,125357748953229),(1459,563003834994483255),(1460,633902378027490730761478856880),(1461,69827176046639),(1462,69825296998447),(1463,558481542058721317),(1464,633898146602546530435076145214),(1465,53329065615377),(1466,33853465129440271045066768),(1468,33853243727977340482420752),(1469,558481542394265637),(1471,307038449625372706996845379616),(1472,3136297815087563980804),(1473,33852284393686771224117264),(1474,1040453574210543817),(1475,436889300727111688),(1476,981902929958609095),(1477,999917329072070806),(1478,1148557009375576286),(1480,1153061708514517214),(1481,22542136057861),(1482,6328005190341552690588798599800251839134675065161369608568836),(1483,30830781591473526803578884),(1484,463924644199129120),(1486,1148550411030372535),(1487,4685936903971114770473),(1488,118209782145156),(1489,18610672678221916912980718385530798089),(1492,418877101442629640),(1493,571993588077164205907767263272),(1494,30829748429673169972142086),(1495,68726255427661),(1496,4501496501875354517541),(1498,68726255394893),(1499,534855081420025466296696496169),(1500,9482446177196128600118),(1502,490947890895298597),(1503,69825297080375),(1504,69825297129531),(1505,314455812589526081664652034054),(1506,1157494381789184064),(1507,18611220419660878860834362446597111824),(1508,9408924972110560370878),(1509,65289927187891973176582196),(1510,1071984270166909129),(1511,1148550411634532553),(1512,56631627014151),(1513,4169401049959085973521),(1514,360328107062009881),(1515,572024229395554336),(1516,436896997912944648),(1517,9445872497398072647721),(1518,2576175538527196223835780858585158),(1519,117659958190103),(1520,33854018585804027250196524),(1522,77078319199900433626169534),(1523,9445818460806795624557),(1524,1040449725718405270),(1525,1148550411634647206),(1526,9408924951217691820192),(1527,4575224926977527496773),(1529,55617081703859196424265768),(1530,38387933104204405648506956),(1531,65289853400928323191906440),(1532,563003286044188704),(1533,55531042119757),(1534,972895723387936791),(1536,572024229395554366),(1537,1819489987478298665),(1538,828746453001601064),(1539,1040453574143320214),(1540,67708037221178442364682390),(1541,972895727079465095),(1542,1040450275608289415),(1543,972895730502393991),(1545,314465183056012789434441646124),(1546,50583642480708),(1548,1148550411030372524),(1549,1148550412104114353),(1550,9445746381770133282856),(1551,463926292258414633),(1552,9408924972109419585729),(1553,1040453574143418569),(1555,70126220946838673564442760),(1557,1824027674583752780),(1558,1783495277937418316),(1559,70126220825214540153864254),(1560,563012082606932016),(1561,1148539964663324862),(1562,436900845800923153),(1563,122060220317767),(1564,122060219670551),(1568,486444291670548557),(1569,123153624596567),(1571,574473094970082794893887996036),(1572,72846304000439192561197189),(1573,574473094970082798742581878982),(1574,65289927296000907242143879),(1575,549710667369639997507639894057),(1576,7969822190145161576488),(1579,4612194980714175127593),(1580,463926291318824992),(1581,463924644064911433),(1582,563005485335814217),(1583,549493036985049138),(1584,98531513046213137300832328),(1585,4132561611055247695909),(1586,2089330851418863430236513182613508),(1587,463906499438460975),(1588,463924641380319239),(1589,2089231806845254059076751080964100),(1590,56631426162767),(1591,802222928558244474498941788230),(1594,3726625152293264719880),(1595,55531511914501),(1596,20937876514619975096159613612529664041),(1597,1393962651480514151335850957160381105482162220),(1598,33853944789819433645621292),(1603,55531511914569),(1604,1040457421293019176),(1606,572025879065534511),(1607,14647178713120658104329),(1608,454910296508121096),(1609,247727118711201797),(1610,69521536635570077278847113),(1611,37782252628212985362759724),(1612,999917878961954969),(1614,9335137974922451017888),(1615,508960090515644448),(1616,314474552710833739215743172652),(1618,508966138030718993),(1620,1139534414206214216),(1621,508963389319012425),(1623,122606351818844),(1625,7969822190145161560199),(1627,30829748465705265861550086),(1628,508960090515800137),(1629,10268876934),(1630,1139534415010627648),(1633,572019281391935567),(1634,77380587498739445613109302),(1635,1842020078028251140),(1637,247615816287225004888133304360),(1639,508946894630887441),(1642,1148541612991111208),(1644,77380144857950869467300013),(1645,77380144799411771564171424),(1646,6376087637),(1647,391858252256043033),(1648,131404458352765),(1651,53330676228118),(1652,549493036112338997),(1653,77380144799411771899830473),(1655,88859811125191751070040070),(1658,53881573171255),(1664,279803466603453438483109584944),(1666,56628540219439),(1667,118761685901462),(1668,436884902143926289),(1670,4686035998007800373303),(1672,122060287959175),(1673,436889297707253777),(1674,508960090515251217),(1675,495452588557656105),(1676,8302034751047589240992),(1677,572025879736934462),(1680,7969714099905612644361),(1683,571992890495352854),(1684,571992890495377430),(1685,508967236401635369),(1686,53881573171250),(1691,1049465172316979241),(1694,436900846203306001),(1697,7933005276386017091719),(1698,35736879570961),(1699,9335137992515239993397),(1700,9335137974922383720601),(1701,2515298598550835377058386100469804),(1702,2398315445652467793924),(1703,8892371100951109099721),(1706,139653010940109),(1707,8302025743848535490655),(1710,38387564164811084083363872),(1711,423386197419933718),(1713,1144046262788145329),(1715,572025879736991852),(1716,38386715538020300621275180),(1717,88859848212345678522023942),(1719,34155954870293305093595161),(1722,1139543212715376833),(1723,110016271317448632945680421),(1724,123709689569481),(1726,14832804046),(1731,563012083211018288),(1732,328789163828887559),(1734,563003285842878544),(1735,999917329071923353),(1736,9335137996365679403184),(1737,277331515718223329419927584784),(1738,65289927228437014676447367),(1739,123708011634812),(1740,572025879535558743),(1743,222855504012178968679329153063),(1744,3689691127350883926025),(1750,12839492372788973043793),(1752,122609573044256),(1754,1040449724912705683),(1756,4685864843627626668057),(1757,1040449724912951449),(1758,8117540287063126081677),(1759,8117540287063126179988),(1760,9445818439364641030297),(1761,1148557009375518910),(1763,9445818439364641030196),(1765,55529028624425),(1766,1837521980522930254),(1767,463926291520200745),(1769,40134322102289),(1770,55528894382085),(1771,2576121054958855040454845513539602),(1773,463901001746030614),(1774,1787959291387576345),(1776,463918595274121235),(1777,40136536694801),(1778,3959873574),(1779,62129789337645),(1780,18925436955),(1781,495452590436966473),(1783,47832447000584),(1784,139103322218702),(1787,51682885181459),(1788,5152326320672601464858069680054278),(1789,14646994047942407692292),(1790,38085258954455229361668140),(1791,29140413915141),(1792,4649011904371877331020),(1794,508962288800735305),(1795,70126220505421030774784055),(1796,563017029335531597),(1798,680113367083835445),(1799,3557064723),(1803,1736791),(1804,30226466282644251840389124),(1806,4612194978517903646793),(1809,9445818456959444689056),(1810,53332421533776),(1811,62127776063527),(1812,2072663),(1813,307043285955912527111399260236),(1814,14757823148216879308818),(1815,84023517582450822507331602),(1817,999917878961578119),(1820,2072660),(1822,123709689569425),(1823,53332622811168),(1824,314474552969038610054706028588),(1825,8117540287063193198726),(1826,571992889958408224),(1827,30829305680793252013326340),(1828,1157564208629399648),(1829,1842020079102066713),(1830,117662039179350),(1831,1071983720276877513),(1834,9298059812248247607377),(1835,508958989997170729),(1837,1567320846489067599),(1838,21762140573662811898560516),(1839,14905541230836763238432),(1840,17531416839961858464342022),(1841,4575224925327924543566),(1842,508967237542551600),(1845,1153054008711561361),(1847,572013781216305199),(1849,55528894382121),(1851,67103352950413652806238343),(1852,3542193746401240399948),(1853,727939572700690847966047551493),(1855,2072790),(1857,38388006877664403509403701),(1858,572024230469533775),(1859,55531042127945),(1860,990909026748473477),(1861,1783478785128718412),(1864,1744996),(1865,990909029500002437),(1866,391847256133115929),(1867,68725986992210),(1868,572025878663061566),(1870,454892702644117512),(1871,391853303446970393),(1875,463904850171043881),(1876,463901001410486280),(1877,3578961118363446878225),(1878,29017540449518823783596048),(1879,145691330953243),(1880,508929300431577105),(1883,3800421132487614603289),(1884,549493036447866899),(1885,14647264289761727758386),(1889,423386197420032007),(1891,84122639843460),(1894,9445746397715535364256),(1896,4685936913317500477465),(1898,2072628),(1899,6778798125),(1900,224854490390574),(1901,29319882602901321105711150),(1904,4612091385279905538094),(1905,3800484189480675614761),(1906,25993934493259411985842180),(1907,1139543212245614785),(1908,436884902143983641),(1911,68726725238869),(1914,328789163828871193),(1915,311994743623349224523654709292),(1917,1751935993403334700),(1919,4612194981816908029993),(1921,4686036006804967137335),(1922,162179173105668),(1924,40133852315653),(1926,572010485164728400),(1928,7969952812678377578646),(1929,34156176249234388490338350),(1931,126457260597391),(1935,563005485268770889),(1936,549493033964593171),(1937,105011884073051),(1938,572024229798355023),(1939,572024230469304367),(1940,68725584339012),(1941,563005484866117705),(1942,37936372719621),(1943,571987392802971689),(1944,9445872500154704789664),(1945,454917444138770437),(1946,139100435546166),(1947,436891499951816712),(1948,572019281391910959),(1949,69826370871355),(1950,10773348923201055662093),(1951,125348016988201),(1953,40134926082070),(1954,549493036313665555),(1955,563017030879060045),(1956,360328106927792153),(1958,283753167957860360),(1959,17531453724441157293981700),(1960,454916893846347846),(1961,68726725271643),(1962,15053106176229332672544),(1968,62129789599789),(1969,436889300727177233),(1970,436895898267099168),(1971,1148519072331563174),(1972,31133566336094562836340740),(1974,30829748429675369062522886),(1975,4575301489820795904048),(1976,563017031214809165),(1978,69520614221783755847368849),(1979,572019281995808830),(1981,14905541237433698803765),(1982,508946893221715985),(1983,8117540287059971874949),(1984,9335137974922383663249),(1985,139104060448961),(1986,88859811120687052333850660),(1987,67627347927078),(1988,4685981958111276490793),(1991,56631426015279),(1993,46732801024005),(1995,106115288719412),(1998,869299194036486193),(1999,47831507476487),(2000,3800421132488487018521),(2002,62128782958640),(2003,508942496181723153),(2005,52232909922372),(2006,302088200883787143912926838834),(2010,436889300391763993),(2012,69827377619015),(2013,110621398517234025747955790),(2014,110621398472192531379150926),(2015,123314603001751481291939888),(2016,4685896367724969664520),(2017,1148550411231912081),(2018,900782054391398432),(2020,15101305038),(2023,572019281995980887),(2024,572025879736991845),(2025,65289853400928322722005124),(2026,1044962121572868231),(2028,463922444504342535),(2032,9482765964655509372982),(2033,558481542058745902),(2034,869295895434592406),(2036,1153061708313092311),(2040,1015860),(2041,1148550411634352318),(2042,1148550411634352311),(2043,62129655373895),(2044,139103320932406),(2045,161085299392611),(2048,38388006891177951707627582),(2049,3173213809135472132100),(2050,1013431976379195590),(2052,65289115526649130328965268),(2053,1139536064882180192),(2054,15053115172981817532478),(2055,999917328063995912),(2056,1085494519158989007),(2057,508966136890007593),(2059,1783487578738401321),(2060,2072676),(2061,139091778019365),(2063,572019281391788079),(2064,1783494178157273166),(2065,1787959290313637892),(2068,8523595835),(2069,216195324652363781),(2071,30240126869509),(2073,68726725247027),(2074,13429734148748914237484),(2075,56630687965263),(2078,1753173),(2079,4612235519709502054408),(2080,17593863954439),(2082,454914145603985449),(2084,9445872497398072909897),(2086,572025328839942191),(2088,1148550411634647175),(2089,15053106167432971141196),(2090,3394583760066339667993),(2092,968374535534575763),(2093,117661972742198),(2094,117661972824128),(2095,37480722248663321169739820),(2097,1153045212618539192),(2098,572013783632502857),(2099,139103254085716),(2101,772461571086615318675224158595885870416136884858881622020),(2102,463926289976598566),(2103,69521425950597087592112275),(2104,8302034751048126169248),(2109,6174711827),(2110,1842040421610897452),(2111,69521425950597087591841926),(2112,139103321989174),(2113,69826370822199),(2114,68726725288021),(2115,123709353918617),(2117,9445746396066402181280),(2118,21442154643463),(2119,9445872431976929796164),(2120,9372026980913873797318),(2122,563012082606710825),(2124,563009333156831302),(2125,4169401060405856100425),(2126,76775645023141755612676297),(2127,2576175538527085489315496675680300),(2128,67625804152854),(2130,572025879736737840),(2132,7969952807728964640904),(2133,563003284903239712),(2134,7637744768020833730696),(2135,7637821338010592051336),(2138,9445818456958974992544),(2139,105007051874326),(2142,4685936901221664596009),(2143,831929559901807477600748306448),(2144,8892344075504248758432),(2145,4648867767190884286486),(2146,11953940565911451246596),(2147,1013430327178879126),(2149,563003285440143392),(2150,7969898751338826875013),(2151,2576175538829833489089161882615852),(2152,38387453493360987906490416),(2154,216195324518277127),(2155,21104030036377521703014940302641840186),(2156,571991790983741484),(2162,572024230267854903),(2163,1751930493294796804),(2165,1148557009375387855),(2166,98531217821736868141146180),(2168,572010485164662857),(2169,1040450275608019079),(2170,968375087236694163),(2171,72845455346594921403482248),(2172,14295408774),(2174,4169324478868675223593),(2175,72846082639509208333557920),(2176,122106193677446371126640672),(2177,35738289020960),(2179,87045352525140980528250889),(2180,4685909879623900274705),(2182,563012082606973001),(2184,1416249785051858071799064795492179242675150872),(2186,1753300),(2187,30528513243084474560856068),(2189,3542202751401538994252),(2190,68010194893611054184792209),(2191,69827377635407),(2192,174278633439308),(2193,56629546967087),(2194,97926681115942210632744964),(2198,70126220901798828529885329),(2199,574474001996506921287833665669),(2200,21460573363691889757585447),(2201,414377900197355526),(2206,563005484463398985),(2210,2988701340650118127654),(2212,4612122914325856264217),(2213,4169450601101000327247),(2214,563005483926495240),(2216,1010196855121254340687550840876),(2219,563017030140936269),(2224,563012081197359145),(2225,752686888506613150203798364169),(2226,72846562326921515114274992),(2228,436899747228942415),(2229,67103315764159089451073609),(2230,360328106927661061),(2233,495452590437032015),(2234,1876020),(2235,1745020),(2238,309521885379608566890307633196),(2239,314470925601283958557255327788),(2241,4612194980715181809705),(2242,8275532637153315603952261388664876),(2243,1040450275608043655),(2245,110016382146551106977308716),(2246,2576143351783574328584661903982636),(2248,572013781216280623),(2250,38387453335714109019439118),(2251,139104327958615),(2253,9445746397715736731841),(2254,4575080790896046022678),(2255,33853944789817235360546820),(2256,33853944663714794848952324),(2260,508967238280945737),(2261,1143997876691714056),(2263,139652204838999),(2264,139652339761278),(2265,77380144848955216427032752),(2268,563009882509713444),(2269,252566972018359216770139103300),(2270,572019281995890735),(2271,436895898267099206),(2272,2576175538527306917812122180821065),(2273,2576138397605417973879515526840364),(2275,311990209856341742286021501006),(2276,311990209856310214339448127520),(2277,77380661326260231793319988),(2278,608036532934787145),(2280,999917328065290387),(2281,19345100757825776540393479),(2282,34088551882759),(2283,50583239761993),(2284,1153060609002782926),(2287,116556621946973),(2289,30831297996714905113403396),(2290,1139534415145738326),(2291,46196027622608640038666204618059489286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2700077 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e418e866518f1 0x3d245ec83ab02a6 0x54e238806b13de 0xe320c1d02b03f5) (w 0xad425d8e730a3a 0x77600184a920f6 0x8960cb8f2d1401 0x20d211ec38d0975)) (q (w 0x20f442382638b2e 0xa5e00382678016 0x98e42382630015 0x5a406889a11071) (w 0xb4e19082968537 0x3bbc00983db2341 0x28840fa81fb161a 0x160c57c8435049a))) (q (q (w 0x9c2c383232196 0x196435b831b106a 0x130c28f800d0016 0x20fc81e829705a6) (w 0xc063448e9685cb 0xc74192833f1f1e 0x21cc018881a8607 0x2e746578dc68627)) (q (w 0x2ea18ac00b0dc6 0x9340ea40bb8226 0x7560cc89bd03fa 0x75484283252315) (w 0x147c00586590606 0x1dfc3a5877d0fa6 0x3435b82e50682 0xc5441b41d5852e)))) (q (q (q (w 0x7541a0c8350607 0x20fc14b851f05ca 0x161421f8d1683ab 0x12ec6e683db07ae) (w 0x12a483d835f03ba 0x3bec3ad89430f0a 0x71401981f50322 0xccc1978ea91bb6)) (q (w 0x370c42341dda05e 0x7741a9c84305cb 0x754196800b001a 0xc7c07841dd8986) (w 0xccc19781dd02de 0x161a0eecff103aa 0xd7c8658583230a 0x147c199832f0eb6))) (q (q (w 0x19640ea81dd0646 0x3ccc83543558016 0x307c2ce8ab320da 0x25621c6c1c515ea) (w 0x160c2c3843519ba 0x147c199832f06be 0x7741aa8323175e 0x7520eed03d03aa)) (q (w 0xcbe7f8800d0696 0xcc4a1806b0261 0x282c0fd907b205e 0xc7483d83251e9e) (w 0x42121a5c51f205e 0x68a1aac51f2316 0xc1c4b181f50112 0x68e79684bc8113))))) (q (q (q (q (w 0xe5628f8bbd2109 0xd2c044896303ea 0x4212044c51f0346 0x1adc2618089046e) (w 0x754006800b0cb2 0x20fc81e832f03ba 0x75619683688113 0xcb400589170111)) (q (w 0x290c41e4089a07a 0x77600586e1000e 0x99c197c3210581 0x99e003808906ca) (w 0x1a244f58da10b85 0x7ec25c84bd0d0a 0x89418e8ae5137a 0x20da1a5c51f20f6))) (q (q (w 0xd2c421426784ce 0xd2e0058bc9001a 0xd2c18ac3151069 0x98c133883f0a3e) (w 0x6648a2919e8697 0x277c25e89f715ca 0x19644218225063a 0x342c0907b0016)) (q (w 0x1b8c48c854d0a3e 0x20fc28f83150016 0x896131834b04ce 0x3b54133cea71085) (w 0x22400588471b86 0x2f944214315801a 0xc54355835b042a 0x8121a5c225001a)))) (q (q (q (w 0x2f9446243699556 0x1aac1ad834b06d2 0x894044800d062a 0x116c5ae90848697) (w 0x52c14d86ad1e3e 0x28c4ba815f01e6 0x147c0d1858101c6 0x13c068832102d2)) (q (w 0x20fc068c40d06ca 0x15342b7856d0816 0x2c32c83150696 0x52e112800d0112) (w 0x2c0068ea706a5 0x41ec7a7415f9fe2 0xa6e28f89b5063a 0x2c44886e30da9))) (q (q (w 0xc545e48be4862b 0x1aac006800b06d2 0x224112814b02be 0x40bc14d883e862b) (w 0x16dc1ec8b948697 0x714102898f086e 0x20da1a9c0071d52 0xd4c1b4c8431fe6)) (q (w 0x1adc28f81a30b02 0x34044800b0cb2 0x15bc205840d0a9a 0x57c18a883f0ada) (w 0x52e04482250296 0x89635b8b15106d 0x218218ac32f06c9 0xc54112432f80b2)))))) (q (q (q (q (q (w 0xc560a5808904c6 0x2e4431182051085 0x2c36d800d171a 0x8142b691d8840b) (w 0x81600586db21d6 0x7965f5905103c9 0x8544218c0711ce 0x81442382c90016)) (q (w 0xd4e0798089001a 0x15bc2b680d10815 0x68c4ba83530a9a 0x196410288470a3e) (w 0x224006814b0016 0x32068c83f062a 0x1adc5e28b9104ce 0x99e7f8800b0cb2))) (q (q (w 0x1c4c46889b91149 0x306c30a867d083e 0x7942e880b711e2 0x3a9c4da81bb1086) (w 0x1adc5e2800d0592 0x102c7f8800b0cb2 0x99c2b7856d0d9e 0x99e0188c08816f)) (q (w 0x301c13389c90979 0x2c10a884303ca 0x22405b851f0592 0x336210ac0f3001a) (w 0x102c4788c1b08b2 0x15b436788370b02 0x8542a686cd0ade 0x147c1a581a312ea)))) (q (q (q (w 0x52c044800b016e 0x20fc0688315001a 0x20d2068c007107a 0x9c423883d040a) (w 0x2241b28323063e 0xa5a0a5c0d1000e 0x147c1a041a3864a 0x52c41f82970346)) (q (w 0x23c441b41a381a2 0x20f405b815e840b 0x8dc35940b7800e 0x8141b4800a82bf) (w 0x57c34382d1038a 0x8a404480b70a3e 0x68c006814b01a2 0xd3400540d1907e))) (q (q (w 0x52e003883d01a2 0x388c48b83570c85 0x1b841b28169004e 0xc842b4835b0016) (w 0x40f404480d10296 0x68e0ee80d08297 0x1adc58a814b106d 0x21a4421414b8346)) (q (w 0x1b8441e814b09a2 0x2c006800701a2 0x3fd441b40898112 0x40cc7048c7c81a3) (w 0x68e01888268297 0x45420eec2d31fe1 0x432c2c390bf08b6 0x1d643ad87ab06c6))))) (q (q (q (q (w 0x20fc102c51f0636 0x19642d0826d04f2 0x22400682810016 0x1f641aa41dd83ba) (w 0x8b400586590dfe 0x170210ac31d0112 0x8a612582470602 0x2034448818117d9)) (q (w 0x2c10a826f0452 0x894006808904d6 0x147c2d08341042b 0x77641f81dd04c6) (w 0x300c3d582c1217d 0xc6c1908baf1e3e 0x9b4140851f040a 0xa5c41f822584f2))) (q (q (w 0x2240058659001a 0x3482282148453 0x147c18142158a3e 0x854125c01d0626) (w 0x98c41f8007001a 0x1c41e81dd0452 0x85679f800c83bb 0x8a60ee88e51fe2)) (q (w 0xa6c12483210685 0x98e116902f063a 0x2ebc78f838d1085 0x8b4140826d040a) (w 0x3400586590112 0xadc0a542678d6e 0xb420a5c6870d1a 0x714682814b16c2)))) (q (q (q (w 0x27620a5c51f045a 0x741c68f3318ca 0x52c2d08baf0b3a 0x99c42181c51a0a) (w 0x196435b851f04c6 0x1c00680890016 0x52e0ee8229107e 0x8b4140826d0409)) (q (w 0x18441b1815a83bb 0x2e347f4854d0816 0x18f413586db21d6 0x52c044800b108e) (w 0xb920adc007107a 0x52c0ad80b7065a 0x2de41f82970016 0x1604205845922c9))) (q (q (w 0x2f920adc54d0ada 0x56c35588351fea 0x18f428f85d52022 0x2c044826b0296) (w 0x56c06881e482b7 0x22405b8225107a 0x52c0038659001a 0x411442040d18016)) (q (w 0x34400680b70a3e 0x3411280d10496 0x1c044800b0cb2 0xd8c85f40d1816e) (w 0x1d645d787ab1e3e 0xa0413681dd0636 0x45d20adc51f045a 0x2dc06886b704c6))))))) (q (q (q (q (q (q (w 0x223a0eec00d0112 0x9245c141a38346 0x7b43468de505a2 0xdfc48d89d9152a) (w 0x2f3c44342058a3e 0x30842ed8212844b 0x8141128031103e 0x20f40ee801d0346)) (q (w 0x344131822d02b6 0x2c32c800d0d6e 0x2dc003814b0112 0x7cc63a4031907e) (w 0xdfc48d8f2b1dc2 0x1d5205bcbaf04da 0x127489640d1a046 0x1a4410a8ed48297))) (q (q (w 0xc840adc847052e 0x93c7e489ba8347 0x224135800d1006 0xc42b4800b0dc2) (w 0x3f0c2a0864283bb 0x15a437087ff1376 0x2845a287fa840b 0x472c02182070486)) (q (w 0x81427c860f0ad2 0x9ac37082810346 0x34018800b0112 0x3414081dc8087) (w 0x46cc02181a38112 0x81427c86e10c1e 0x9ac018800d0502 0x10e420800b0112)))) (q (q (q (w 0xb428a8a0d0ff5 0x15dc0058659016e 0xc40ad80890502 0x12040d1402d801a) (w 0x81427c8207005a 0x22400682810016 0xb602180310ad2 0xb4005812d0061)) (q (w 0x13ac008880c805b 0x15a4006800b0312 0x20a41ae84d08023 0x10c01b88428087) (w 0x440ad800b0dc2 0x2240068281005a 0x2c24088390062 0xc4005812d0062))) (q (q (w 0x2e7441b4011a07a 0x1c41e8569106a 0x4600580310022 0x1b84421864509a1) (w 0x2c41e800d0022 0x20f2006c031000e 0xc4003800b025a 0x6c2006c83b001a)) (q (w 0x4627388671a22 0x32016c0f3216d 0xb426e40318d26 0xc42ca402d8daa) (w 0x1a6c021c837006f 0x13bc6734089801a 0xc6464982b118ce 0x19c5d140b782de))))) (q (q (q (q (w 0x1d4040800e82b7 0x188c1ae8e6480eb 0x15341c5832d0dae 0x2052040c16f193e) (w 0x23da0c4c00d1b1e 0x3f120d1c4e705e2 0x6c6422816f0a9a 0x16520eecaa51741)) (q (w 0xc442342058d26 0x84e34d800c840f 0x251c56280850839 0xc741b3421589ce) (w 0x1e420e800e844b 0x85610a800c8453 0x1b62121c089102a 0x11c41a240bd817a))) (q (q (w 0x2732125ca0b049a 0x19ac090822d044a 0x1e141d18c6f07c6 0x12cc07990e709c2) (w 0x8961138471001a 0x210c112824b120d 0x224121835b0d6e 0x21141038835107e)) (q (w 0xb458a424b9072 0x92c27186e50daa 0x92e044800d0d6e 0x2ce43fe80750179) (w 0x3cc41f84711a26 0xd3c121906f20fe 0x2f6044824b0cda 0xa9403a809d215d)))) (q (q (q (w 0x3c0798d130ffa 0x90c61991d109c2 0x92c044866d069e 0x20e4422883f017a) (w 0x19b4170811507a2 0x34125834f05da 0x84c0448243023e 0x4644b8840a80eb)) (q (w 0x2c8c272823b0a6a 0x13946888b8b001a 0x77403a800d0112 0x1d42728b231716) (w 0x5b46e94075801a 0x20d45308906817b 0x1d427384dd01e6 0x21ca08cc031001a))) (q (q (w 0xc444181dd8642 0x5bc50380808477 0x47540f44081844e 0x20da121cb07136a) (w 0x92e33a86f30102 0x2294127c321110d 0x308c40a823b0496 0xc408c8075001a)) (q (w 0x85610a8119907e 0x1d7c64f916307c5 0x37f43a8843f1fee 0x30c418e866104aa) (w 0xd1211dc4710be6 0x1b6431186690492 0xcb4238835b0d6e 0x20e403a85b50486)))))) (q (q (q (q (q (w 0x211403a800d1846 0x85408c8835102a 0xc8440e4119907e 0x92e34982de842b) (w 0x10c131c6e50da9 0x3cc41a8907065a 0x4660068119150a 0x161a106c0510419)) (q (w 0x2a0c021426796fe 0x1d6109811900ea 0x14d44af89711711 0x46659184e5154a) (w 0x3dd2140c4e509b2 0x20547b187fd1672 0xe8c37182a70cae 0x3cc4fc8906852f))) (q (q (w 0x20d441c829709c2 0xa0403a8c190dc6 0xa5e0068089107e 0x3cc50581bb0b95) (w 0xa6e00684e709ba 0x3403a81490495 0x2cfc5054149852e 0x5260a48212852f)) (q (w 0x1b8c1a782ed06d9 0xde01b8837054e 0x3434d814900ea 0x2c4429e8ad28293) (w 0x52406f84e3025a 0xb203ac00d00ea 0x3427388350de6 0x1ffa016c2070d56)))) (q (q (q (w 0x29fc440887517a6 0x4419688f1120e 0x3c07983a3005a 0x139c68884dd021a) (w 0x344338f1700ea 0x130c1e7840502a2 0x3444433811f00ea 0x219c08c800d09ce)) (q (w 0x30e45904011801a 0xb643d88c51bb6 0x22946ed8c3913dd 0x20b444188d711b6) (w 0x44006802d0d26 0x204448402d80ea 0x77405388d51142 0x2312040c075042a))) (q (q (w 0x1bcc040887b014e 0xb435580750022 0x1ac1d1900e8103 0x21d440d812d93de) (w 0x43f41a241499102 0x20a440f8ea708e2 0x89441c41519056 0x22820eec0751bb6)) (q (w 0x77603a81dd025a 0x3d4682831d18d5 0x7146ed806b03f6 0x37fc0ee88d51146) (w 0x524158832502a2 0x20fc1ad80750d6e 0xa04008802d0102 0x425443e4011801a))))) (q (q (q (q (w 0x7c44f6402d9102 0x211484a889f1cca 0xb4505829b0c46 0x219c1d18693108e) (w 0x1a5c2f584dd01e6 0x44611807509ce 0x4254464402d801a 0x1a5c01688c3118e)) (q (w 0x205403a800d0d26 0x308c41c8075025a 0x20fc4228011001a 0x62409688388023) (w 0xa0442280750022 0x2242008c83f001a 0x241c1968be50b2a 0x1d4349883503c6))) (q (q (w 0x3427384dd01e6 0xf3c69b8b68805b 0x1b8c60c82a11722 0x219c6888697005a) (w 0x4403a800d09ce 0x7946e58826805b 0x1b8c05388291792 0xb440d8321103a)) (q (w 0xb6103801100ea 0x20641b8fb500e9 0x29c421412d849e 0x29e3718075106a) (w 0x2f240f28f3f1069 0xb40968075014e 0x341408011040e 0x363c0408814805b)))) (q (q (q (w 0x2e7441c800d005a 0x34140802d0022 0x220a008c213107e 0x754483402d8d26) (w 0x4454280f3005a 0x466c439402d801a 0x425444083210dc2 0x206271869710fa)) (q (w 0xcb413189550059 0x3cc0168081120e 0x1d40068011150a 0xb60c4800d0d36) (w 0x2f540b4845920e1 0x1d4016806b024e 0xe8c54280f309c6 0x20e4008800d200a))) (q (q (w 0x46006801101be 0xb72016c0e505cd 0xbc408981a303b6 0x3c44076899480eb) (w 0x139c222894709ce 0x442b7856d001a 0x3a42040c043102a 0xc7419283670476)) (q (w 0x11c41ad800d0d6e 0x81c42284710b02 0x442a688350086 0x29e0088569107e) (w 0x19fc1a8820b06e5 0xfc0608269015e 0x442b4883e815f 0x28c05783c881db)))))))) (q (q (q (q (q (q (q (w 0x125c37182a71672 0x3b404087230ffa 0x102c2a68043014e 0x10e008856f0ada) (w 0x2241a780751029 0x1d602183d3001a 0x1d41e981b1106d 0x6040b340818022)) (q (w 0x43e4391880f0146 0x102c2a68c9f1afa 0x34008856f0ada 0x6a43fe40898cda) (w 0xd3c044816d014f 0x1d4021808105da 0xdc0088569107e 0xde006869b0086))) (q (q (w 0x20ac3db85150059 0x3464f85850b06 0x15bc2b6840b0a9a 0x2bba016c3d30022) (w 0xf4c008856f1afa 0x34273802d02d2 0x1fc420402d902a 0x27bc2c085190d2e)) (q (w 0xb4103884508e2 0x102c206854d001a 0xdc008856f0ada 0x36fa016c00d0d36) (w 0x139c2a280e502fa 0x15bc2b6840b001a 0x255440a83d30022 0x10e006869b040e)))) (q (q (q (w 0x151401f802102cd 0x125c15583c90146 0x102c0b48b1b0ffa 0x10c3918b45023e) (w 0x15bc2a6800d005a 0xdc1e980110ada 0xc8434988c88043 0x15a4010883e805b)) (q (w 0x13944e740218022 0x102c0068839102a 0x84008856f0ada 0x10e0108838806f) (w 0x48c079811909bd 0x3402184e5006e 0x390c2488c4c8087 0xe442a28119133e))) (q (q (w 0x5b441c87fd09ca 0x10c2b7856d0816 0x84008800d006e 0x460088569107e) (w 0x86089916b1c55 0x210c41a8ae10c4a 0x13fc42485571076 0x4464f854d08e2)) (q (w 0x3d844ac4037908a 0x2b8431291bd2106 0x21242ab883b1086 0x13fc021cc9f08e2) (w 0xde01b88450022 0x1d623891df0b0d 0x1fe4e0832516b9 0x237478f851f21e2))))) (q (q (q (q (w 0xdc85580751162 0x212201bc4ff0022 0x33a441a40818022 0x38ac3d686b900da) (w 0x1e4c87684b506fe 0x130c41d851d185a 0x2262ab84710b6a 0x11c40408c9f0b0e)) (q (w 0xde01b884509fe 0x205401b80751089 0xf8c1d191d0806f 0x22d2057c05100f2) (w 0x140421884c3238e 0x8441a40ed8022 0x153442180430c4a 0x327c28e851f0a02))) (q (q (w 0x8600884710b0e 0x11c42c380ed0862 0x1d42954043993e 0x10c54491a90832) (w 0x327c2c3850101da 0x327a021c4710862 0x22d423884c32392 0x147c04440758022)) (q (w 0x161c03a883b0a02 0x11c42188043193e 0x162476c4043902a 0x1d618f833106ca) (w 0xdc20580431089 0x445c3e340379072 0x3e4c02b865308ae 0x2a7c0948c2d0e86)))) (q (q (q (w 0x327c2ab847115c2 0x3b6040883b0087 0xabc7074119806e 0x30b488b873f08ae) (w 0x49e02b8f930aae 0x116c096c3db1701 0x15c093c1270b0a 0x3d940a4c1291f26)) (q (w 0xdc04081191162 0x22401040379072 0x147c64f85510aae 0x20440a84710b0e) (w 0x3b4010c8451076 0x22c40a488dc8113 0x103400880210112 0x24e2010c839006e))) (q (q (w 0xd941398aaf0d0e 0xc64584838106fe 0x1d418f90ed0662 0xde7b28b0f0806) (w 0x211c03ac6e90d31 0xdc076c8370113 0x30b4615873f0f26 0x155c7b286590986)) (q (w 0x277a01bc5870a3e 0x466643831f0342 0x5261788113027d 0x4620a8c33504b5) (w 0x30b489980010e7e 0xdc2bc85571eca 0x321c03f80888233 0x46441b85570cb2)))))) (q (q (q (q (q (w 0xdc2bc8f65161e 0xde0408021102a 0xc7c3cc91011825 0x3d94587858508b6) (w 0x4665b7892c8113 0x11c51d8bf31771 0x35c00781a906ea 0x2740508997027e)) (q (w 0x204404590f70186 0x251c153817d00ea 0x116441b80478cb2 0x29242d540758b0a) (w 0x17c4413832d06fe 0x1ba46ba89571cd6 0x1d440e87fb105a 0x116c28a858d0112))) (q (q (w 0xdc2c2858308e6 0x20ec04080210cb2 0x15c09380808043 0x20ec7b2812900c2) (w 0x1fa010c8390042 0xde2a885571e3e 0x265a03ad1cd1975 0x52203fc13f013a)) (q (w 0xbc404580d31d8e 0x16c412a8bac813b 0x270c19a80390d8e 0x2f041588d27125a) (w 0x2740ec8a148187 0x34e3fe88350226 0x34a093c2f105c1 0x5a4261857b0186)))) (q (q (q (w 0x473404e40c382e2 0x5443fe88350226 0x30c878817102d2 0x840408577009e) (w 0x18b411a8a3a809f 0x1a9c422883710da 0x49c19686c50d8e 0x147428b88350226)) (q (w 0x19a204ec0210af6 0x13c04e40c39f3a 0x8c4194409d8102 0x182a069c779125a) (w 0x251c422886d0c56 0x34c6e68169106e 0x15fc28f857b177e 0xcec12a86c681a7))) (q (q (w 0x13c069809c824f 0x3b204ec0210102 0x27604e804f0a3e 0x15f441a80af0291) (w 0x1f42057c1690a9a 0x34e3db88930116 0x20dc1538a6f008d 0x1164239847101a6)) (q (w 0x249403a80af0b02 0x2be04090f102d2 0x35a4059837915bd 0xcec7b08669045e) (w 0x96c35f88450672 0x34e878857d0aa2 0xa944a3807f0189 0x11c43db88930116))))) (q (q (q (q (w 0x5a4069858108b2 0x2048788075015e 0xde43ca90ec80eb 0xdc78f8f7b2382) (w 0x15f412d80ed21e2 0x1fe32c90f10986 0x20dc39b8f7b008d 0x1164239825b02e6)) (q (w 0x43c403a807f0b02 0x8404e80af0102 0x11e41c8815009e 0x13e19686bf0185) (w 0x1c7c25e809f0df1 0x41ec15891d51c5e 0x145c329895880eb 0x1fe79c90290a3a))) (q (q (w 0x40a479c822f0c56 0x321c1188cca8117 0x331204ed0f113be 0x211a057c8831772) (w 0x211405782ed193a 0x15fc2bd851f0116 0x5bc0b688490a2a 0x440108169008e)) (q (w 0x444248b1b013a 0x108a045c0470042 0x4841f2838106fe 0x5bc2bf851f233a) (w 0x19ba04ec92d0562 0x2be83d84bd190e 0x24b442d8231013a 0x20e402380210116)))) (q (q (q (w 0x11e18f8f6c8043 0x1e543d785a721d9 0x1d343a7868f0586 0x18940f481d1019a) (w 0x389c15886a72106 0x86010883a8117 0x420c19c86250485 0x1224177825e813b)) (q (w 0x11c4547896d1022 0x229446b88db0c4a 0x15dc34888830dde 0x30e04080210022) (w 0x1a7c23890d71c39 0x27048788845018b 0x20e4069c51f063a 0x234a061c0810186))) (q (q (w 0x3b645388d91dc6 0x210209fc44d1639 0x26e446641499dc6 0x3da452541498292) (w 0x227c31285f71066 0x3b40a488a31142 0x30e00880210186 0x29aa076c7390805)) (q (w 0x1cc402c81730506 0x38ac3b491330c46 0x161c2c091d70aa2 0x52623885a121e2) (w 0x5c60798f431029 0x404c315802f0291 0x2a3c2d0889512da 0xbbc244402f88e2))))))) (q (q (q (q (q (q (w 0x2a3c408811f005e 0x40a479c8b6e805f 0x136c57b854d1c1e 0x5bc01d83a30702) (w 0x3d0c4f78f49168a 0xbc27e882d02e2 0x1a4437780d31106 0x842bb801108e2)) (q (w 0x211404080c30986 0x20e4010825d1072 0x15ec3d98dcc805f 0xc7c52a40c38aae) (w 0x2f04456851d0a2e 0x67a069c0c30112 0x5262c3913306c6 0x11942be87b30805))) (q (q (w 0xcbc1f141898aa2 0x6240a441a387ba 0x67c8994149a1e2 0x6c63cc8c030353) (w 0x6c457483610351 0x2245e0858108ca 0x52606990f10292 0x33a0d4c1991235)) (q (w 0x1a1c6c48861020e 0x3ef4876895904a2 0x53c18f88ad1f76 0x1c9c3f58c030f22) (w 0x37343cc876b0e5e 0x15fc5e0851d0a2e 0x1dc20a7c0c30112 0x1c0c39689dd020e)))) (q (q (q (w 0x1d541c084b500b2 0x18d41ee83e30eb2 0x53c18f88ad0876 0x30c0448bc10afe) (w 0x30dc0d140c38a2e 0x15342a88189029f 0x64460941898226 0x362402c81bf03fa)) (q (w 0x2f043cc8c032266 0xf6c0c881fc8363 0x2ba45868a0906c2 0x160423281b10d4a) (w 0x41ec87881890112 0x130c01081490186 0x47c040802f0cb2 0x35244084089906a))) (q (q (w 0x64419441499002 0x18bc1d38a5c8313 0x5f40a441b19e4a 0x71c0fc41499002) (w 0x37a4067405980b2 0xebc3828107056a 0x2a541f18381096a 0x1c9c397851700d2)) (q (w 0x3e0441b410788e6 0x37340838149108e 0x47c01784c30a3e 0x2040d88089106a) (w 0x162414741078042 0x44cc0cf80590456 0x68c61584730eca 0x15342a88c37237e))))) (q (q (q (q (w 0xcf202cd07b0362 0x2ba481483af2246 0x1cc43b5877b2266 0x11cc23281730e66) (w 0x41c02c85810b06 0xbc32c80210362 0x20d4089811f0102 0x99442340598112)) (q (w 0x62416141078a3e 0x41e08380208313 0x15442a690f1029d 0xdc4728176829f) (w 0x196449f814f08ca 0x44c08f8081005e 0x6a483d8089106a 0x19ea01bc021020e))) (q (q (w 0x3f543078a1704d2 0xbbc15585d51fca 0x5dc348889511ae 0x116423981690292) (w 0xdc1c185810b06 0x22402c81070352 0x1964010811f0226 0xde41a8081005e)) (q (w 0x20b44138ee71039 0xebc15a886080b3 0x40a45ea8f490312 0x1645a2857f0af6) (w 0x34c0d88dcd0ef2 0x22628b851f0a2a 0x4032061cfb50185 0x6243bc8b6f1f82)))) (q (q (q (w 0xe0457b82b51c1e 0x2f547a4902912d6 0x3d0c5a2857f0af6 0x224061805900d6) (w 0x145428f851d1372 0x3ed440a40598cb2 0x15340b884dc8113 0x2dbc5b581fa8187)) (q (w 0x12e489980390d0a 0x1ac7a189df2052 0x2240618383102a 0x13f402c90f10352) (w 0x842bb8081006e 0x20e401786590986 0x19ac21d8afe805f 0x7bc0f689ed1cca))) (q (q (w 0x24b408c86531bca 0x54201bc47121fa 0xda02cc08121e2 0x6a425e8cdd06f2) (w 0x31201bc4710b02 0x43c401b89c1063a 0x44cc0e18de4806f 0xdc42240898232)) (q (w 0x282a01bc0590102 0x2f741a48a7b0076 0x222061c3250706 0x30c0408f2f21e2) (w 0x3cbc0d4907b205e 0x16401b86590102 0xbe0178021020e 0x3cbc19a91d51a99)))))) (q (q (q (q (q (w 0xbe0178838806f 0x16631682711cc9 0x242a044cb7b0585 0x44c40a40c3863a) (w 0x34e04c8108818b 0x14a2083c0e5105d 0x38341fd414984fe 0x2443f4414f866a)) (q (w 0x18744fa840a82a3 0x20820b8c6e71312 0x9dc334417792f6 0x68e00d838e8313) (w 0xb0a0c0c1811d11 0x358c0d741a38346 0x43d42e583c5001e 0x6a60ed85ef1faa))) (q (q (w 0x6a20d7c38122d9 0xe9c2ae41a98bb2 0x6fe31690ce8363 0x70e1ba82991475) (w 0x61e27586ed030d 0xcec4a68e272329 0xc74192875483ab 0x1a346ff919e83b3)) (q (w 0x276c25c84bd0d66 0x78e274848c83bb 0x18746c88b890a95 0xfc20f2c4e90dce) (w 0xefc89741e987de 0x36e06d807883db 0xe4c42780870369 0x13ac1e341b58bc2)))) (q (q (q (w 0x2c1c18c8c6a83e3 0x16240fd42078562 0x2594583420b8382 0x2bac53c421381ea) (w 0x22aa10ac5511856 0x234a112c8c31372 0x8ae45388b51372 0x172c110864b1595)) (q (w 0x662ec81db0032 0x24d2110c1791c95 0x8be2ac88e9095a 0x8d607e82b1137d) (w 0x1f40dc423b864a 0x17642e5424f85da 0x3ae4635425b83b6 0x97e37684d284bb))) (q (q (w 0x26c2131c05b0e01 0x19ac3348c6f0c4e 0x9a627990a884cb 0xdba139c6531639) (w 0xb8a0e1c6ef0386 0xe6a13bc2f103b6 0x42c03c42818dca 0x12e376804a80f3)) (q (w 0x24a2085c6a50f31 0x11c453c85510aae 0x288a147ca8d1cde 0x3f44ea819310b2) (w 0xa662aa8df70562 0x89c04e833b1599 0xb0c11888450486 0xf4892429b8562))))) (q (q (q (q (w 0x277459f845705aa 0x212201ec7550f0e 0x379214dc83f0536 0xca43a3821d03a2) (w 0x439c07a876f0df2 0xa5a150c231233a 0x18140ec82979eda 0xa8434f82af863a)) (q (w 0x216c1618dd50462 0xb4614d82c18562 0xd1412a82491cc9 0xb4446e84710486) (w 0xa5e14b87548487 0xa6c12182c11195 0xac412a81d48487 0x1464742879883ab))) (q (q (w 0x283c2f987590a42 0x205214dc69f063a 0x47547b642438486 0x270c4b98b2705a3) (w 0xa5a169c16f066a 0xb4c46e8a07025e 0x5bc649831f0632 0x389c2848d00825f)) (q (w 0x3db44a28b27024e 0xb4e8ea831f0632 0xcd46dc89c30642 0x4be09788c71196) (w 0x270c0ea91d5008d 0x20bc23883350632 0x90c097882b104a 0x11c404e8272808f)))) (q (q (q (w 0x2761589191051e 0x4be59f8f371859 0x399204ec09d1089 0x2122121c2551a0a) (w 0x46204ec0b7013a 0x189484182b12322 0x333c10081a284e7 0x5e47b885f30d62)) (q (w 0x9cc34f8a8d1ace 0x1cdc3aa87870a26 0x464431290830eb2 0x8b46f341a38562) (w 0x232434984fc8403 0x8040d18f03029e 0x232c3128ed1116e 0x11c1e9809d118e))) (q (q (w 0x85610a8a8c813b 0x420c2388f611639 0x21b47898aae84e7 0x854139833515d2) (w 0x1d543ac875b0e7e 0x90c7b086612106 0x20bc23882270c4a 0x11c04e882b104a)) (q (w 0xa247df40478562 0x344c144866a813b 0x11c48768af70b52 0x90e37c87910ebe) (w 0x225446b82ed02e9 0x9ce71485551106 0x167c3478e250961 0x1b02147c1a10e76))))))))) (q (q (q (q (q (q (q (q (w 0x22e216ac62b0aae 0x222c45d88790032 0xee43c7873a85bb 0x99c03080dd0342) (w 0x3762388129139a 0xb7e030801b15bd 0x1d840b6809d21d9 0x1d0c39f80dd0f1e)) (q (w 0xa3c0d080050e76 0xf4c16e80210966 0xb7c315862d08e2 0x1d9c3cb409d8586) (w 0x3d4433583b90512 0x10c6e982670bea 0x10e315862d08e2 0x49456f80cd1625))) (q (q (w 0xa2459290ec81bb 0x1e643ce87650f26 0x37409080cf1c0a 0x11c4121804302da) (w 0xb0c16f862b0c5a 0x15c4b583e28087 0x2ba4021809c81bb 0x1a9c18383090616)) (q (w 0x3743298273163a 0x43b2021c62d08e2 0x1e4c5748e9922fa 0x1a7c18e81d9126a) (w 0x194c316862b0086 0x1e3c876404388e2 0x2bfc0d084170e76 0x2bc42d491ba813b)))) (q (q (q (w 0x1a1c16182df013a 0x3ce479385510aae 0x11c43298273163a 0x24d204ec44d2352) (w 0x27434f893b1e4e 0x11c43298043089a 0x63c10681288087 0x10c422409d8586)) (q (w 0xbb40d44043808e 0x105487640198032 0x397c24185570f2a 0x11c456b89b3193e) (w 0x2124021884502de 0xebc02b83e28087 0x2c7449a8d1a8353 0x18948de8f61089a))) (q (q (w 0x120a106c84508e2 0x2b5c64f91a90832 0x834422816f0c4a 0x20fc02380431092) (w 0x4bc64f4043902a 0x2e5a023c06b1686 0x155c02791d5160e 0x13c5df8118809f)) (q (w 0x5a402c847113de 0x211c7148227008e 0x10c11382170086 0x11e02182ff106a) (w 0x20ea027d0291639 0xf4c349812f805e 0x211c714883d041b 0x458402c8524842f))))) (q (q (q (q (w 0x154464b424388e2 0x458481f8fb90486 0x11c16482170d3e 0x164035847113de) (w 0x211442488370086 0x14aa023c0431f6a 0x28e465c807f0d4a 0x105c4f783a708e2)) (q (w 0x1ac56f86252352 0x1544226895880b3 0x46a47b0841700b2 0x11c404d8adf0c4a) (w 0x21244f783a700d6 0x346c183893480b3 0x458404d86790642 0x11c02c884908e2))) (q (q (w 0x10e41f88450086 0x11e1388f4d1265 0x1d44399832102f1 0xc9403fc31d00b3) (w 0x26e035869f008e 0x2a021c0431029 0x10c10bc8470d26 0x445ef81228487)) (q (w 0x8ec41a42738086 0x1adc139816f107a 0x9ce12180430022 0x20da147c0111079) (w 0x10c19088431506 0xf2139c2730486 0x43f411382b10426 0x21e201ec47122c2)))) (q (q (q (w 0x20f201ec03d02a6 0xc7401e82c902a6 0x90c84a8b4502de 0x4400584b30d6e) (w 0x2e42282730086 0xc943aa83431bf5 0x484850403d863a 0x153c647842900a6)) (q (w 0xeac2388d6f07c6 0x44121883d108a 0x3c22005c00b0086 0x20fa021c0030212) (w 0x11745ea400b8016 0xc9463d4153874a 0x23e48508cab0956 0x3f474a85bb19be))) (q (q (w 0x2c40a42138756 0x17e413d866a8017 0x2b4745831d064a 0x4ec39a81730082) (w 0x426a020c471044e 0x8b44be40ad8a32 0x1e641328e190f52 0x478a00ac3e3002a)) (q (w 0x14c444b82438582 0x99412188de84cb 0x119c09642439926 0x4204005412d88ba) (w 0x1a34152809c84e7 0x2b1c6e984bb1022 0x22cc0ed82ed0032 0x20dc13988d71106)))))) (q (q (q (q (q (w 0x45dc00583d30486 0xc6418f84b6813b 0x90e5038c930716 0x1d042cf87bd0291) (w 0x3a1c20a81a10e76 0x383c254907b0976 0x6bc06e8af7056a 0x15c030812c8293)) (q (w 0x48c094831f0292 0x15dc04e82431076 0x99204ed1770016 0x2c4238cbd0fae) (w 0x12842f88f82825b 0xf4c65e86910596 0x2c0968837108e 0xd8c7b788f2825b))) (q (q (w 0x52625d84bd06be 0x2122121c37f2031 0x20ec2bb82430292 0x45dc04e812d108e) (w 0x1a44338409d8016 0x1a4c7fc83d30a62 0x4794445412d8016 0x4b6096809c8293)) (q (w 0x3dbc80f86910455 0xe40959133196e 0x15dc41d8f430632 0x644517807707a6) (w 0x1de1418ef5032e 0x4ae69480f5006d 0x274096869300ed 0xaba03bc8470016)))) (q (q (q (w 0x1a7c1928a071926 0x1ff429c8180813b 0x43cc063840b001e 0x1840798af7218e) (w 0x374c094812300ae 0x41c2096c4e3147a 0x3c9c49584590a9a 0x210a0c0c69f0c5a)) (q (w 0x2554424809d025a 0x27c30b8178825b 0x216c3ac82970e6e 0x1a7c3028325063a) (w 0x4012115c5771092 0x5e42a68a370746 0x1d6449a873711d2 0xc940c0831d0aee))) (q (q (w 0x138c096822b02d2 0xc9414b412d9092 0xc84096418190b6 0x3fec347412d907a) (w 0xad470784a90342 0x4a402b806115ee 0x1a7c192910d0246 0x2c096809d1076)) (q (w 0x64442409d80ee 0x1848f18321106e 0x22d4886812911a6 0x4b41e9809d11b2) (w 0xd2204ec00b00ee 0x3c9c06e8fb91246 0xc9423a8a37035e 0x24aa06ec31d0d3e))))) (q (q (q (q (w 0x2dac31690a52236 0x3740bc8733012a 0x20ec34f832511de 0x2c2bb809d025a) (w 0x8ae03b832100ee 0x3ca40bc845d01d9 0x478c04f8617035e 0xc8444b8019110a)) (q (w 0x22d4477910d11a6 0xf4c04e822b11b2 0x2c03b812d0aee 0x27618e80d08033) (w 0x3a42068c2b11bfe 0x1dc00c80eda12a 0x20ec06e809a825b 0x69a04dc00b0aee))) (q (q (w 0x3aea06ec31d205e 0x408456e86af056a 0xe422e913315ee 0x3bd451781971c4e) (w 0xf4c142805904e2 0xc74192910d11de 0x236445a91ab01ba 0x15dc5a2812d0136)) (q (w 0x6403580770016 0xad45258aae8033 0x1d242898457039e 0x11343aa8b1d0e7e) (w 0x1894094805700c2 0x2fd44c640598402 0x41344a2845d08ce 0x15dc02c8077a37a)))) (q (q (q (w 0x189410040598c4a 0x6402c800a8137 0x37665e88b280b3 0x6c2096c625027d) (w 0xcd48728f770d4a 0x44c42e041a78c4a 0xd7c48041af8b7e 0x1f240d381af0d06)) (q (w 0x69e79d88ad0eb2 0x15dc03b8625025a 0x69a0d8c6250402 0x6c400541a78c4a) (w 0x22fa02cc0590032 0xb2c44241498292 0x16442441b18a62 0x46f41ec912280b3))) (q (q (w 0x4a419081a3126a 0x73e1928d1b063a 0x1c74021c0430341 0xb0c39987310e7a) (w 0x11d434583af02f2 0x24d48de8f8f2246 0x17cc1928d1b0346 0xc740e786251ace)) (q (w 0xc9464681a68347 0x15dc42481a3039e 0x16600c800b00b2 0x68e1d781c70b89) (w 0x26c2bb80770259 0x2aa42338d76825b 0x383c09682831a56 0x1d6c38187e30212))))))) (q (q (q (q (q (q (w 0x49404d844d0eb2 0x18940d1867900d6 0x2c424857700ee 0x24d203bc0590032) (w 0x2d1418e807f02d6 0x19e434f8325008e 0x1dc424806b1a36 0x64005857700b2)) (q (w 0x39ec4ee4019851e 0x38a442340598e92 0x46c434988de80ef 0x18c424407f8986) (w 0x3df4517412d87a6 0x1cd43aa901702f2 0x49407b80590642 0x2d141928e9f1f3e))) (q (q (w 0xc9489189348347 0x620d3c31d1a36 0x71e10b812d825a 0x4b40058cd51069) (w 0x71c4aa801914da 0x1ac18e81a2839f 0x15dc00c81c7039e 0x33543ff41a38016)) (q (w 0x68c1098834839f 0x2c2bb8019038e 0x73c0c682a511d6 0x71c109812d0dca) (w 0xeac51b800b0aee 0x71c4aa80190346 0xc744a78a9c831b 0x4264192865b0cbe)))) (q (q (q (w 0x2f5423388e11c02 0x37840c68fa102a6 0x1adc0e381a30756 0x2c2bb8019025a) (w 0x663428e868017 0x342005c00b1089 0x23f449d412d9e5e 0x24ea0a9c93511d2)) (q (w 0xc9452a89592246 0xeac21e9065070e 0x2c40a418d863a 0x33bc26483e08017) (w 0x404f80130d1e 0x24b415882c50f5a 0xb4a0d1c1d90e92 0x71e15889a5066a))) (q (q (w 0x38bc25383171ad1 0x1eb47a2868f11fe 0x24b418e81d90e42 0x3cbc158869f064a) (w 0x73e817910d11de 0x375446486911185 0x19c09482a102da 0x378c496885b0562)) (q (w 0x2004486880880cf 0x379419d8b1c8403 0x83c0dd89a5136a 0x63c03382010552) (w 0x1774158892d0462 0x231401088ba80cf 0x22ac01088a88403 0xb041ce88be8427))))) (q (q (q (q (w 0xd6c41f83d30042 0x85c17e8066842f 0x2c1e991770402 0x351c4234067906a) (w 0x12f44a8908e8403 0x85e06e89c9111e 0x6ec10782a90ff9 0x1a4410b89a51bc6)) (q (w 0x177415883d30dce 0x85e496818f0402 0x20440dd82a9041d 0x85c44a8de3134a) (w 0x1774158892d031e 0x210c10082fd0402 0x85e033800b22ee 0x331428a869103ed))) (q (q (w 0x220c7f0869310ee 0xf4c0338577042e 0x20f2033c00b0cb2 0x4444241f78102) (w 0x19c0fb421790f2 0x83c7ea802280cf 0x177415382ed0bda 0x8ae41b802383b6)) (q (w 0x383c0c784cf0ff9 0x14402b806115ee 0xb2405e81290246 0x210c115883f02de) (w 0x90e41e80670016 0x1b9c41d90491081 0x18fc6f8869104cb 0x211c00585dd03b6)))) (q (q (q (w 0x19c121884322ee 0x4445d4067907a 0x4445f424391b2 0x1dc033427391be) (w 0x9ee01788ae80cf 0x1a4410686930449 0x992106c83d00ce 0x20ea112c5772016)) (q (w 0x1a4c34882251372 0x211c033800b041a 0x1544720406780ee 0x42ac5eb8fbb0c6e) (w 0x10047de420d8d3e 0x602112c79f1c5a 0x1eb434782250006 0x1f9c18e81d9043e))) (q (q (w 0x181419282b1012a 0xc8416084b30d3e 0x147c42d80ae812b 0xf4c04a8213125a) (w 0x1964033883f064a 0x20f204ac8350016 0x25419088430456 0x4b204ac0670016)) (q (w 0x19c41a806b064a 0x2b6c0fd40af812a 0x54a096c69f16d6 0xc941908181863a) (w 0x602115c06b025a 0x1964035812d064a 0x19c164822a84cb 0x254057800b0cb2)))))) (q (q (q (q (q (w 0xdc47b6895c812b 0x42d2057c31d10b6 0x15dc41b86ed0ff2 0x1bb415380ae8457) (w 0x20dc34f8605064a 0x19c04a8321144a 0x338412f40af8016 0x20d212fc6ed0cfe)) (q (w 0x2c6441b40af815e 0x2bc04a800b050b 0x60204ac0670642 0x4b4192865901a2) (w 0x25403580670016 0x20d204ac0670642 0x34604a80af94da 0x20fc421855502e9))) (q (q (w 0x286c2ee86f68303 0xa3e1648891111a 0x25414782ed0301 0x34414280d10016) (w 0x3a7c13240d18016 0x2c04a806701a2 0x222a04ac0670642 0x7da068c8970022)) (q (w 0x444654181812a 0x2a0c0574265916e 0x2be42188371092 0x172a142c0951091) (w 0x18f417c883503b6 0x2c42185dd050a 0x66441842858302 0x20dc1668840851f)))) (q (q (q (w 0x2d140b6831d051e 0x210c424883f00d6 0x2540c084c307a6 0x2c03382850cb2) (w 0x20dc58a8918851f 0xa3c42188490dc2 0xa1404a800b1d3e 0x19e03383210302)) (q (w 0x2c1c57487a319e9 0x20fc3498020812b 0x6061e98847107a 0xb2c349868101b9) (w 0x1584005893707a6 0x6060c0800b0402 0x5c6271853b02e1 0x32820c0c181106d))) (q (q (w 0x167462e868f095e 0x1a7c78489af058a 0x8061589191064a 0x11942bf8c7d1381) (w 0x48404f8dd507ca 0x1d542898201167e 0xc7419282b12322 0x24ac2db827e850b)) (q (w 0x1e6463e8f531382 0xf841f283a708d2 0x4840bc809f1baa 0x80439b8513167e) (w 0x464418e87590eaa 0xa14090c3250562 0x17fc0d480428403 0xb6c61589c108ca))))) (q (q (q (q (w 0x1c0c39f893b11d2 0xc743ac8755126a 0x34c0924043864a 0x1d643aa870308ae) (w 0x383c161868b0bfa 0xdac176883481a7 0x10c318893b065a 0xa9c34f8b3901a6)) (q (w 0x2f400586590402 0x6040338325063a 0x19640904043907e 0x2ccc5b840d38aee) (w 0x157427f8f530be2 0x24ec47487c90c5e 0x15dc34f89350eb2 0xcb43fc83708243))) (q (q (w 0x15dc09086311276 0xa9c192831d0dda 0x19c005804301a6 0x18bc0db40438302) (w 0x1d6449d88e90f92 0x10c41b40d3926a 0x364456404383ee 0xf841d385bd08fa)) (q (w 0x144c22b809f07ca 0x1d5463587ab0f92 0x8c418c8b09016e 0xcd449689c3160e) (w 0x3666f182b12322 0x16745258aed1dd1 0x1cfc3af8aaf051a 0x4863aa87511cc2)))) (q (q (q (w 0x6062c483371dd1 0xc6415a80cd0241 0x48c06c8de315ee 0x4a40308057063e) (w 0x262090c18102de 0x4240008bd10b32 0x6a639f8457024a 0x296c0dbce39108d)) (q (w 0x1415a8aaf03a6 0x1cfc3a481a90006 0x19c3ac87550e06 0x398c0db41a98086) (w 0x1a0c34286a518b6 0x18c482686c70d86 0x19c00586590242 0x196406c81a90086))) (q (q (w 0x19c02183190016 0x36f206cc043063e 0xc8406c412189c6 0x6da021c1f70086) (w 0x449206cc007031a 0x1d0437a878b00ae 0xe410140578e76 0x1a346f585c31516)) (q (w 0xeac0d082c30d16 0x3c2411889ae8073 0xc746f080fd125a 0x37ac10185c28353) (w 0x6c16183250d16 0xeac000806107c2 0xc9401c4061863a 0x6a447d806100ae)))))))) (q (q (q (q (q (w 0x378400383ab063a 0x3640038659036e 0xe6033800b0086 0x3bd415985891fc5) (w 0x2d140b781971bfe 0x2c742db8d2c8087 0x3340c88057827e 0x10c57b82b51c1e)) (q (w 0x1ac1058679024a 0x10e1d78b4502de 0x24d40fd85bd1275 0x10c18e83251706) (w 0x2f4035820b0cf2 0x3bd2021cb4502de 0x13a030c191045a 0x10c5ea857d0a4a))) (q (q (w 0x19e40308b4502de 0x1572021c06b0416 0x400c02b404f8d4a 0x49458e82b31bfe) (w 0x1ac1058061075e 0x13c36140578cf2 0x1f2451785bd115a 0x15c584835f06c6)) (q (w 0x1ac1058b45074e 0x2d40fd404f8086 0x1a3c39c85b902f2 0x244486285070f1a) (w 0xc348148dff2236 0x4fc58e862f0566 0x82c0218967168a 0x103c03580610cf2)))) (q (q (q (w 0x15e02789e317aa 0x449423e8e5b20f5 0x1ef40cf8f2d13ba 0xd8c3aa878b0f56) (w 0x15c6f183191612 0x13c5ea89e3081e 0x82c0218967168a 0x13e03580610cf2)) (q (w 0x15741ff8c7d1ea5 0x1b1436187c90c5e 0xc7434f8759126a 0x259c021804f0642) (w 0x18403586790416 0x19c005865903ee 0x3b3406e40438072 0x310c0b4816b126e))) (q (q (w 0x100c0c68b751c96 0x1c32c90650aaa 0x103c470854d08b2 0xeac5ea90371f42) (w 0x310c8bb80dc809f 0x1ce4137822080af 0x1f8c77a831d18fa 0x15c84c903518c6)) (q (w 0x18420780070cb2 0x212c76688b280af 0xc8441f8e3900fe 0x15f44b38e0100ae) (w 0x3adc5a2806102d2 0x23842a68459000e 0x2f5481b8fa1081e 0x10c32c804f0756))))) (q (q (q (q (w 0x205400580670072 0x3ee41bd87828017 0x11cc34f8b8707ca 0x10e118892c8073) (w 0x45342ad85550575 0x134247810123aa 0x68c0ce87550ba6 0x1a7c302892d063a)) (q (w 0x15e08a8fe4809f 0xe1c21e837d1c81 0xe2030d0650756 0x1f9c106817300d2) (w 0x3cbc3a887590e66 0x2b6c4de4039863a 0x441a033c69f16d6 0x2f843a88bd90e66))) (q (q (w 0x15546cc831d149e 0x10b44be40b5885a 0x1a41058958817b 0x3661c38bc7063a) (w 0x2f406c831d1941 0x419421e83870f32 0x2f619283ab000e 0x21fc43c8e4f10f9)) (q (w 0x393c40540d990ea 0x4064018807101a 0x63606c825b1081 0x1e6c67a419f8c46) (w 0x1d342bd87b1097a 0x744649809f0e8e 0x2c1c4da91d51c8e 0x68e5df83390aa2)))) (q (q (w 0x68c09f819f1085 0x4d4335419f963a 0xb2c4684135a0be 0x1bac18741a99186) (w 0x220c43d887910a2 0xb2c46241b790ea 0x3640d4825b11ae 0x15742538e2c83a7)) (q (w 0x1d2c3d887c90d1e 0x47540e887470e9a 0x420c21f8b07136a 0x1a9c1598bbf0672) (w 0x403 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(3,712789),(5,10201145397),(6,2089172),(8,2089175),(10,1393950399653648281124696345708320880870334517),(12,67626743799881),(14,8412152194057900466201),(15,8117540257922913845381),(16,7933054824773782511656),(17,8892371093252379959336),(18,1013427027100229785),(19,100609676443681),(21,68010047270111171421732997),(22,1008923420962332725),(23,7933054824773782773813),(24,2089213),(27,38385793097221177853755396),(28,11602063195352400163478336052746600188103409082392),(30,311998671193209754990762205188),(31,7674638256168252833927),(32,1405117107468202776765604948573063637773852696),(33,3691421741),(34,8523427204579470811176),(35,4686022496002326732808),(36,1139543211977138321),(37,8892344063958034096168),(38,119989651124386389173518340),(39,21104030011615395559538546948106977320),(41,119688268336826805729697824),(43,7932969247590541787283),(44,982955220793479184595938246662),(48,38388006922701498959192108),(49,900789752046477365),(51,4686036000204541780009),(54,1040449723704746024),(55,38388006873149258003284014),(58,27808467073957205939494936),(59,1015895),(60,824242854582886440),(62,110510717607976),(63,139646433460311),(64,1761406),(65,901257829469620001630811988012),(66,84121834528808),(68,4575080795294293966894),(69,95043005402821493411954407837911363123871024156958726),(71,110510650499112),(72,110511187370024),(73,7379346223155702169641),(74,172879727406391787289536362656961625374724),(76,56631425687559),(77,69826572509229),(78,309501634506926831462938378244),(79,37936842579973),(83,869299194035503120),(84,1216014784571498502),(86,4612194978517702336585),(87,38084926845500211262193689),(90,1416267479901416025674308940106714096028950552),(91,3800466164085841895449),(93,968378385771470900),(94,314474553042884138092301033513),(97,4611974283441780203566),(98,118209782145048),(104,105561572687936),(105,172884213672596778408614625709326139244588),(106,102814404739219),(108,71937801341335409516937270),(109,959350843269783592),(110,1013426472713093184),(111,123709488275657),(113,10268876852),(115,7383104139015163946847759224930348),(116,1013427027905290373),(117,2535581004224998500372825181175847),(118,959335447690387497),(119,563017030543646797),(120,17531453764976303055044633),(127,1787976884513071108),(128,71936399388785807591014416),(129,9372085506265330876488),(131,1144031413340717080),(133,1824027676328443980),(139,968374534258720808),(140,4575080792545649139758),(141,123709488177236),(142,963870386218524806),(144,68010194889106354575933581),(147,572008833413980207),(149,38385793097221177853812740),(150,572025875307241480),(151,968390481539768373),(152,37783064348007572443684917),(153,968374536943902772),(154,3746693992184511392385640165376952860506685456),(155,141303418986622),(157,65965495183955675489167816702755774468),(158,569517405213601089508321861672),(159,4686031501553454923820),(164,1013427572224737344),(165,72846340961481333920702609),(167,534855081420070523183892455477),(168,65289927264466361451225128),(169,2576175538527269862172944947855404),(170,247610980104290652114548727812),(172,77380587521269540593410208),(173,2271810629665761341916591599796233),(174,139104395993293),(175,68727664771117),(176,66496602365111422388273205),(184,9335137992517187461333),(186,69822255308792517060386856),(187,9298113859840010592280),(192,4685936918814521679897),(193,26391030841349),(195,1085491219684401305),(196,508967236401487889),(198,589329277929509953970140266536),(201,238718269719232517),(205,508961738373537809),(207,11602052031368173833173407119681829638345232547865),(209,172880392081264143843644315525757018636313),(210,95118829191208),(211,314474553079777616893267329077),(212,8412584592953274302560),(213,90718635196456),(214,8302007711854148780084),(215,272377942098461814094416937000),(216,1144053408674095230),(217,172884213550892417266390405701732030316568),(218,42207877496407196061632697702633873449),(219,505137873414404899982923071542),(220,4685801179857093708947682840977448),(223,314474553079813658336079331372),(225,5152356033651138306859818781245480),(227,172884047721936259633470124597180266618920),(228,571987392802971655),(230,17115838899636491119977047892611629080),(231,172884213875435729725602795042844753338392),(233,39548447686694713032235770671746433064),(234,4685981945464275509295),(235,100617059360808),(236,217711691341870),(237,127005875298344),(238,2535578529251798802295830041952297),(239,9482639881464035418294),(240,8301994206005082398760),(241,1013428127350202518),(242,76473450466227646342176944),(243,8560302681627855233207),(244,42041541450294679814041758599604732105),(245,864792845494951977),(246,70126220946839223790018693),(248,1013428127551135879),(251,1032278),(255,247727119315296265),(256,172880392081261667963565744765207220387865),(258,14294720565),(259,2089249140121608737693235998302212),(260,4381498184319708179920257531944983),(261,572013780679335944),(263,8560118009300832780328),(264,8560081975006121230376),(265,67707668218673696745103400),(266,123325376035417760293773409),(267,100064014549046),(269,140200484135007),(271,220455974060076),(274,66469452812068939642549872732802801682),(275,4169401049958079438853),(276,65289115531148881195745320),(277,1085491219684565056),(279,314474552268048816757071593516),(281,1842020078498029585),(282,38084373339590260743831577),(284,7969961824275611721877),(285,38085775395727602035892249),(286,97926681120450758465617924),(287,689131016531525672),(288,623994323614019177216954597425),(289,126452293746774),(293,14295760949),(295,571997214338024133840788168744),(298,61026586763311),(300,508962289807433805),(301,1071983720276615208),(302,1360485669730347099899032106072221965416079364),(303,596757224935062628999986405501),(304,69521167556555819269013545),(305,14941975299592166645766),(306,123153758814294),(307,37480279454750158468251680),(308,7859218300091178885256),(313,138546921832534),(315,1040432129505411112),(317,69521167682665951664021557),(319,53882311630898),(320,9408852904619508506784),(328,65289927318514506325500039),(329,132503634845736),(330,10268180532),(331,16948833462204113462208488191410880516),(332,314467903397401871777993760793),(333,314474553079768624536681300012),(334,4381498184319708211448209474748469),(336,20605102898918718103795200090909491204),(339,132504104607784),(340,132503030603816),(342,8855301943827497320489),(350,139101643374664),(351,4361215774716056541024262223462453),(354,37782621459499023270739972),(355,101166076821556),(357,139103321989303),(360,2068959301668795535373010177687591),(362,572024230469443663),(364,1148605448983076126687264100134271979492671494),(371,990904628232224913),(372,101717106917416),(373,101717107744820),(374,106115288719400),(376,101717107744808),(377,14905541204447678767136),(378,132506789158952),(379,101715093651496),(381,972895729965523097),(382,864792845495762997),(392,1013416031312281672),(405,106115287646248),(415,38083524784860919811653676),(419,10773348928149529100292),(446,314474553005990649944881946668),(458,563005485268770853),(461,9445881507353623863456),(463,66498890031623331374071940),(464,12952436760),(475,572019281996005446),(478,132506654990537),(481,8892371098750474723463),(499,1139534415212847257),(513,224306412503116),(515,123709488226505),(526,7969862735735947329669),(531,348489191426497603892315798599155198771376),(533,20771662165442471736186579746395111468),(534,572025878663061551),(537,16617317551517594937769367498180067365),(542,572025879065714767),(550,8523726907),(551,3800322043399268081672),(566,563003284902903825),(580,1153027619828457617),(586,463926289372356613),(598,69827377741871),(614,508963389251969103),(618,4685765758937326682129),(646,1144037465621504206),(647,8523364150336397279385),(649,1787959292192882713),(659,1567320846489067604),(661,4575211414528975290444),(662,2535541388028047405901083754987552),(664,139103321989175),(675,4686035998007196393489),(687,572019282331172911),(690,77380661308244186030014624),(696,9408979020804251197601),(708,69825900978223),(709,38388006967750691788636218),(711,463926289104052231),(714,16911966261),(727,3726683684792017559557),(733,3800475183379724541977),(748,128108608659496),(750,132506789404712),(751,128108608430120),(753,7969961824273598431381),(758,72846340790326953545629736),(759,1044962120432017448),(766,572024229798363183),(769,37480832969673354212917292),(770,572024226576769071),(774,38385424153325907137044505),(780,314456416978594864540265103366),(782,9445872500154771898583),(800,3726571094802407170065),(806,105559827841088),(807,628946084029577262529404018834),(828,4685936895723972141081),(842,139103255052384),(845,1744948),(846,138553767657525),(854,563001636575420442),(858,443777057683087131073410541561476171431961),(869,1148550409083887656),(890,213856219611140),(892,216055242866692),(893,1787951593732325385),(894,38388006963242141405863958),(895,213858904293420),(896,222652312633348),(897,3318039),(898,224851335888900),(899,8523368657783106977924),(902,3252489),(903,3318025),(906,3219725),(909,3318031),(912,3252503),(914,8523368657784315240580),(915,3350807),(916,3219739),(923,3318049),(924,3350817),(926,3219749),(927,3252517),(932,3252519),(935,3350823),(936,216057927548972),(937,88859848194340626935234600),(938,217707194990636),(939,572024230469533743),(940,222105241501740),(941,224854020571180),(945,3285297),(948,213861052039244),(949,216060075294796),(950,220458121805900),(965,3318085),(969,3252551),(970,3318087),(972,222657145061452),(974,217709342736460),(975,14647120165776485146642),(976,14757800630218742456338),(981,3318097),(982,218259904036963),(983,224307217989731),(985,15090008645184774283296),(986,1085491218207932599),(989,88255274419400942658322436),(990,3318109),(992,59380540940324),(996,3318111),(997,59380406329385),(1001,3219821),(1002,101164264759348),(1007,3285357),(1008,563005485000073252),(1010,8892362091551219982469),(1016,117108257235078),(1018,62129655373872),(1019,32946549349750620708782124),(1020,12953329760),(1048,33852284393682372506288136),(1049,55531041890309),(1066,572019282331312175),(1067,9445872500154570506385),(1073,9445872500154503340192),(1074,4685968447310448222249),(1077,79169199546393),(1078,572019281593229374),(1079,41875063365406751041353875809564065846),(1080,463926292661289037),(1110,572017632124346401),(1137,463924093772251215),(1140,69827377741886),(1142,8892199935569643872264),(1145,69825297276990),(1146,69521425955105633276846121),(1148,463922444504735766),(1150,33854018585813373099032620),(1154,30226281761146573642842116),(1155,34088551882774),(1156,65289632116567778698338437),(1158,38387158345440414719606809),(1160,3542202753600629358668),(1161,106113677860960),(1162,314463066513378650913555816466),(1168,8006751703236677795904),(1169,37782363340203724858834988),(1170,833201119059836952),(1171,1040457422434017446),(1173,69827377872990),(1174,3691421732),(1176,67103315980346163873636405),(1177,572024230469156911),(1178,2361467000100808409132),(1179,1157557610485874752),(1181,69827377872958),(1182,572024229194113079),(1183,10805780544),(1184,7969822186296669438016),(1186,4686031508153813434415),(1187,106115288473640),(1188,101715093749800),(1190,30239925592079),(1192,55531981676597),(1193,4686036006804833083445),(1194,12885925941),(1196,3320765255823988736044),(1199,968384434159108228),(1204,172883881487289813921330340642348712984601),(1205,4764934151),(1209,571992890495336480),(1210,2287643987311497232388),(1216,88520954478656),(1217,10805780576),(1219,1139543211977023641),(1224,97926681156481205154676740),(1225,7933005275835657166888),(1229,100615582834820),(1230,72846340961486832418758792),(1234,571992890495352870),(1236,33854018585810625662386222),(1237,900803498021822473),(1238,10000318516),(1242,34088551882790),(1243,628946084029577262529404018841),(1244,454910296507981865),(1248,69827377856604),(1249,571992890495377446),(1250,6644473924),(1259,508960090515308561),(1260,454914145604223049),(1262,218254266122244),(1263,50583239565348),(1264,8855464086055177527368),(1265,328801260268757017),(1266,463926289573814279),(1267,10133700633),(1269,68727664648261),(1272,77380144799408472895103136),(1273,508960089106333764),(1274,77380144799410672119767247),(1277,10804731912),(1281,727939574434689301094127222825),(1285,30240126844950),(1287,572025879736918108),(1288,454892702174330888),(1289,65289927183388373549121576),(1294,98834371735454046510235724),(1295,76773873955536453468586131),(1299,59380406329349),(1302,13825794191),(1305,495452589698629654),(1309,106115691372716),(1310,1040455223477985487),(1311,1040455223679312073),(1312,972895730301067411),(1315,572017632728301606),(1317,60480052568102),(1318,1153045212618490032),(1319,309514329740787404001386004512),(1321,1144046262788087982),(1323,455617247499303311754627047497),(1329,77380661380305078804144288),(1332,65289410679070554162667671),(1334,3763527634444456624153),(1335,58337459990946486665846878),(1337,65289927187904618030112900),(1338,7969822190145161576581),(1342,69822255308819459793289256),(1345,1148544911525994536),(1350,572025879736934494),(1352,9445872500154570481824),(1354,436889300593090577),(1356,1824008432324231172),(1362,972894631326457989),(1363,2576175538829316989266697464004652),(1366,1080943079768596521),(1367,88255274473445787856863236),(1369,56631627399206),(1370,1148524020133732502),(1371,9298239956233342033961),(1372,30226466255621554296102916),(1373,72845750562080487002808360),(1374,8855337954475728314409),(1375,8855464055267173736489),(1393,118210788769887),(1396,69825498669118),(1397,1837530776884428881),(1400,508967237811183693),(1401,3726656680789526233092),(1403,3173083187703512612868),(1407,37480722248671019093557292),(1409,30238717452307),(1410,47832917008403),(1411,34088551653395),(1412,222105711321134),(1414,53332421550148),(1415,572010485097603104),(1418,106115690905654),(1419,65289853441460719838240915),(1422,558481542058721324),(1423,558478243121184812),(1427,69822679752751),(1428,15089684372816524361732),(1430,3726625152843020312601),(1438,10805780496),(1439,1787959290313760772),(1443,65289853400911829846237224),(1447,8486475169636828758150),(1448,68725181653069),(1449,623994323614019177216954728608),(1458,125357748953229),(1459,563003834994483255),(1461,69827176046639),(1462,69825296998447),(1463,558481542058721317),(1465,53329065615377),(1466,33853465129440271045066768),(1468,33853243727977340482420752),(1474,1040453574210543817),(1475,436889300727111688),(1481,22542136057861),(1484,463924644199129120),(1487,4685936903971114770473),(1492,418877101442629640),(1493,571993588077164205907767263272),(1495,68726255427661),(1496,4501496501875354517541),(1498,68726255394893),(1499,534855081420025466296696496169),(1503,69825297080375),(1504,69825297129531),(1505,314455812589526081664652034054),(1506,1157494381789184064),(1509,65289927187891973176582196),(1510,1071984270166909129),(1513,4169401049959085973521),(1516,436896997912944648),(1517,9445872497398072647721),(1523,9445818460806795624557),(1524,1040449725718405270),(1527,4575224926977527496773),(1531,65289853400928323191906440),(1532,563003286044188704),(1533,55531042119757),(1534,972895723387936791),(1536,572024229395554366),(1538,828746453001601064),(1541,972895727079465095),(1542,1040450275608289415),(1543,972895730502393991),(1546,50583642480708),(1550,9445746381770133282856),(1553,1040453574143418569),(1555,70126220946838673564442760),(1557,1824027674583752780),(1558,1783495277937418316),(1559,70126220825214540153864254),(1560,563012082606932016),(1562,436900845800923153),(1568,486444291670548557),(1571,574473094970082794893887996036),(1572,72846304000439192561197189),(1573,574473094970082798742581878982),(1575,549710667369639997507639894057),(1576,7969822190145161576488),(1579,4612194980714175127593),(1580,463926291318824992),(1583,549493036985049138),(1584,98531513046213137300832328),(1588,463924641380319239),(1590,56631426162767),(1594,3726625152293264719880),(1595,55531511914501),(1596,20937876514619975096159613612529664041),(1604,1040457421293019176),(1608,454910296508121096),(1609,247727118711201797),(1610,69521536635570077278847113),(1612,999917878961954969),(1616,314474552710833739215743172652),(1618,508966138030718993),(1620,1139534414206214216),(1625,7969822190145161560199),(1629,10268876934),(1633,572019281391935567),(1635,1842020078028251140),(1642,1148541612991111208),(1645,77380144799411771564171424),(1646,6376087637),(1653,77380144799411771899830473),(1666,56628540219439),(1667,118761685901462),(1668,436884902143926289),(1670,4686035998007800373303),(1674,508960090515251217),(1675,495452588557656105),(1676,8302034751047589240992),(1677,572025879736934462),(1680,7969714099905612644361),(1684,571992890495377430),(1694,436900846203306001),(1697,7933005276386017091719),(1698,35736879570961),(1699,9335137992515239993397),(1701,2515298598550835377058386100469804),(1703,8892371100951109099721),(1706,139653010940109),(1707,8302025743848535490655),(1710,38387564164811084083363872),(1711,423386197419933718),(1715,572025879736991852),(1717,88859848212345678522023942),(1724,123709689569481),(1726,14832804046),(1731,563012083211018288),(1734,563003285842878544),(1735,999917329071923353),(1737,277331515718223329419927584784),(1738,65289927228437014676447367),(1739,123708011634812),(1740,572025879535558743),(1743,222855504012178968679329153063),(1750,12839492372788973043793),(1752,122609573044256),(1754,1040449724912705683),(1757,1040449724912951449),(1760,9445818439364641030297),(1765,55529028624425),(1766,1837521980522930254),(1767,463926291520200745),(1770,55528894382085),(1771,2576121054958855040454845513539602),(1773,463901001746030614),(1774,1787959291387576345),(1778,3959873574),(1783,47832447000584),(1787,51682885181459),(1788,5152326320672601464858069680054278),(1790,38085258954455229361668140),(1791,29140413915141),(1795,70126220505421030774784055),(1799,3557064723),(1803,1736791),(1810,53332421533776),(1811,62127776063527),(1812,2072663),(1814,14757823148216879308818),(1817,999917878961578119),(1822,123709689569425),(1823,53332622811168),(1826,571992889958408224),(1827,30829305680793252013326340),(1828,1157564208629399648),(1830,117662039179350),(1834,9298059812248247607377),(1835,508958989997170729),(1837,1567320846489067599),(1838,21762140573662811898560516),(1839,14905541230836763238432),(1841,4575224925327924543566),(1845,1153054008711561361),(1847,572013781216305199),(1849,55528894382121),(1851,67103352950413652806238343),(1852,3542193746401240399948),(1855,2072790),(1857,38388006877664403509403701),(1858,572024230469533775),(1864,1744996),(1865,990909029500002437),(1866,391847256133115929),(1867,68725986992210),(1868,572025878663061566),(1870,454892702644117512),(1875,463904850171043881),(1877,3578961118363446878225),(1878,29017540449518823783596048),(1879,145691330953243),(1880,508929300431577105),(1884,549493036447866899),(1885,14647264289761727758386),(1889,423386197420032007),(1898,2072628),(1899,6778798125),(1900,224854490390574),(1901,29319882602901321105711150),(1906,25993934493259411985842180),(1908,436884902143983641),(1911,68726725238869),(1915,311994743623349224523654709292),(1919,4612194981816908029993),(1922,162179173105668),(1926,572010485164728400),(1928,7969952812678377578646),(1935,563005485268770889),(1936,549493033964593171),(1937,105011884073051),(1938,572024229798355023),(1939,572024230469304367),(1941,563005484866117705),(1943,571987392802971689),(1944,9445872500154704789664),(1945,454917444138770437),(1946,139100435546166),(1950,10773348923201055662093),(1951,125348016988201),(1954,549493036313665555),(1955,563017030879060045),(1961,68726725271643),(1962,15053106176229332672544),(1971,1148519072331563174),(1974,30829748429675369062522886),(1976,563017031214809165),(1981,14905541237433698803765),(1983,8117540287059971874949),(1986,88859811120687052333850660),(1987,67627347927078),(1988,4685981958111276490793),(1991,56631426015279),(1993,46732801024005),(1995,106115288719412),(1999,47831507476487),(2002,62128782958640),(2003,508942496181723153),(2005,52232909922372),(2006,302088200883787143912926838834),(2012,69827377619015),(2013,110621398517234025747955790),(2020,15101305038),(2023,572019281995980887),(2024,572025879736991845),(2025,65289853400928322722005124),(2028,463922444504342535),(2048,38388006891177951707627582),(2052,65289115526649130328965268),(2056,1085494519158989007),(2060,2072676),(2061,139091778019365),(2063,572019281391788079),(2068,8523595835),(2071,30240126869509),(2073,68726725247027),(2075,56630687965263),(2080,17593863954439),(2082,454914145603985449),(2086,572025328839942191),(2089,15053106167432971141196),(2090,3394583760066339667993),(2092,968374535534575763),(2093,117661972742198),(2094,117661972824128),(2097,1153045212618539192),(2099,139103254085716),(2109,6174711827),(2110,1842040421610897452),(2113,69826370822199),(2114,68726725288021),(2115,123709353918617),(2117,9445746396066402181280),(2118,21442154643463),(2120,9372026980913873797318),(2122,563012082606710825),(2126,76775645023141755612676297),(2127,2576175538527085489315496675680300),(2130,572025879736737840),(2133,563003284903239712),(2134,7637744768020833730696),(2142,4685936901221664596009),(2144,8892344075504248758432),(2145,4648867767190884286486),(2147,1013430327178879126),(2149,563003285440143392),(2150,7969898751338826875013),(2152,38387453493360987906490416),(2154,216195324518277127),(2156,571991790983741484),(2162,572024230267854903),(2170,968375087236694163),(2175,72846082639509208333557920),(2177,35738289020960),(2180,4685909879623900274705),(2182,563012082606973001),(2184,1416249785051858071799064795492179242675150872),(2186,1753300),(2189,3542202751401538994252),(2190,68010194893611054184792209),(2191,69827377635407),(2192,174278633439308),(2193,56629546967087),(2206,563005484463398985),(2212,4612122914325856264217),(2213,4169450601101000327247),(2219,563017030140936269),(2228,436899747228942415),(2233,495452590437032015),(2234,1876020),(2235,1745020),(2239,314470925601283958557255327788),(2241,4612194980715181809705),(2243,1040450275608043655),(2246,2576143351783574328584661903982636),(2248,572013781216280623),(2251,139104327958615),(2254,4575080790896046022678),(2255,33853944789817235360546820),(2263,139652204838999),(2264,139652339761278),(2268,563009882509713444),(2270,572019281995890735),(2273,2576138397605417973879515526840364),(2281,19345100757825776540393479),(2282,34088551882759),(2289,30831297996714905113403396),(2291,46196027622608640038666204618059489286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2700077 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8040e986230899 0x2bfa0cfc19f163a 0x1a942ab866308d6 0x18140938b2703aa) (w 0x322442042018c5a 0x210c0c68a53106a 0x91435b86590402 0x104c4884201833e)) (q (w 0x2c9c0ea86631f4a 0x4240c942038c5a 0x6dc64481a8841b 0x194432a8a53080a) (w 0x1a94363820303a6 0x18b41008945209a 0x1adc32c819f048a 0x2248ea82a0833f))) (q (q (w 0x6a6158892d1baa 0x6de4da91d51c8d 0x33413389510d1d 0xcc038810908ee) (w 0x74e6ea81230252 0x1406680710249 0x12f4002c68f0f42 0xa2433585a90b4a)) (q (w 0x74c0b6857b0afa 0x1db438687210eba 0xb0c6ea879d0ed2 0x21e42ef8bcc83a7) (w 0xbb453e420190ea 0x80e09480510402 0x106c1c285a70009 0x1d8c38a870f012e)))) (q (q (q (w 0x15ec144875f0eca 0x19ac135820302da 0x2ba40e9846b0bea 0x2244219029031e) (w 0xacc3538dd50586 0x188c0cf81a9163a 0x1609f800b0c56 0x25e32d865d0171)) (q (w 0x48a0e9cbb10585 0xb2c41f4203a082 0x188c42382010443 0x5260a488b68403) (w 0x67c0d482011085 0x22aa002c0050016 0x1409f420181ba 0x62623b8188800b))) (q (q (w 0xca2118c0030211 0x21b457487990eee 0x15f42d74267843a 0x3754343868b0d82) (w 0x4a41018070850b 0xa3e616857d0e1a 0x1b04352907d15d5 0x9243348285051e)) (q (w 0x624578821d04ce 0x308c41c42858c5a 0x16a425d82011086 0x15340a484350cc2) (w 0x17d46208660854b 0xb0c1528910855f 0x1a9436382af033e 0x413434386830d0a))))) (q (q (q (q (w 0x143168285128a 0x632002c00b033e 0x68400081d1136a 0xacc39e874f0586) (w 0x18ec6fe87e70fda 0x1fd20cfc6230486 0x1f4c3b086090512 0x47540e887470e92)) (q (w 0x10fc68a818d136a 0x188c121819f07fa 0xacc158833e833f 0x234a0cfc19f0112) (w 0x76c46088a7124e 0x20c33442859506 0x1d8414480838cc6 0x1d1c3a4816d0fa6))) (q (q (w 0x3e40db81d11926 0x467407a80891bca 0xac40cf8119125a 0x67e1218285042e) (w 0x230445390f5049d 0x93e1768a8303b6 0x168412781a9042d 0x232a0cfc243033e)) (q (w 0x9cc0a480110362 0x389c12380e68363 0x26d4124808281cf 0xca43ba87df01ce) (w 0x90c142821704aa 0x20e0d8819f043a 0x375486180f90541 0x93c10b82b1125a)))) (q (q (q (w 0x1412180830b42 0x3572002c8370016 0x20e14389d708ee 0x48c094820323cd) (w 0x67e0ed883481cf 0x1c3c381808301cd 0x20e0b7890d1cbe 0x87619a82d11385)) (q (w 0x28fc124cd79184d 0x22e444f88c30bbe 0x1e62127c0d904b6 0x19ac293846f0a16) (w 0x1aec34781d312a2 0xad406680c90d7e 0x39c08482871f4e 0x48c31587030e1e))) (q (q (w 0x4a4028824f0406 0x227a064c6231086 0x93c080825b011e 0x67c2e640d981b2) (w 0x20f415e85df077e 0xd7c3624101908e 0x9643cc911b0d4a 0x5ac06c810112a2)) (q (w 0x210c311862b0192 0x74c231810a8193 0x198c3348aaf0bea 0xa1c02d82b5019a) (w 0x1c0c38780e70212 0x1cfc10181290246 0x40661182bc81b3 0x42e423883b1c9a)))))) (q (q (q (q (q (w 0x15741fe84351a95 0x42e2a6810b19ba 0x211c41d81011079 0x1e641b18fa48203) (w 0x4044a8825919ba 0x364456854d0216 0x1efc3e6821d0192 0xc643ad87590eaa)) (q (w 0x3c2041c0831086 0xb444da40c98632 0x32618c80c906be 0x7da06cc0030419) (w 0x25a449940838106 0x407c19b86691f4a 0x3c613a88550c5a 0x2c002808303ee))) (q (q (w 0x6a40d18118800b 0xa840ce88408107 0x24b434880830392 0x8c43a41018562) (w 0x3cc571410b910e 0x22fc8ce8127077e 0x4044968083114a 0x40c41b40838562)) (q (w 0x20c35b8101906a 0x22540118882833f 0x210c041819f117e 0x20e002800b108a) (w 0x20cc4478d471185 0x1a448ce80f90542 0xac43498201125a 0x40c43f419f908e)))) (q (q (q (w 0x21ea0d1c8d71122 0x109a011c88d0046 0x20dc6a782a7126e 0x8c27480df0932) (w 0x68c2ee810b077e 0x1adc0418149033e 0x7dc002800b108a 0x25646158d3c8107)) (q (w 0x279c5f4419f9612 0xfd46d884e08347 0x2bdc06684bb06ee 0x80c0288f9301e6) (w 0x68c41d81290246 0x20f441c83bf0bba 0x5bc48688451086 0x23c43581288347))) (q (q (w 0x28fc6bc8c2700a2 0x228c45e88c70bbe 0x20243738158811f 0xaa44018811100e) (w 0x5ac496818f041e 0x2c9c2a6836502d2 0x6ec18c821d024e 0xb2419a89c305fa)) (q (w 0x20fa093c35b0016 0x290403e415981be 0x20d441f84e9133a 0x23c41c83bf0bba) (w 0x23c2ee8127107a 0x1400581a31086 0x4446e407d8106 0x3aac72e408f917a))))) (q (q (q (q (w 0x3241018b030666 0x3260b78c930252 0xefc06485ef042d 0x90c2ee8011114e) (w 0x32401888c08193 0x218c02889fa8063 0x20fc00888a7133a 0xe6a064c2731c92)) (q (w 0x226c460800d0ae2 0xc441f8e490192 0x90c139808f0bba 0x14005808300fa) (w 0x14742bd917e800b 0x324c58684bb097a 0x193a018d1e3013e 0x1534617407d9482))) (q (q (w 0xcd44e189310376 0x1603b80048107 0x1203bc00b1071 0x2eac41a40058086) (w 0x3cc272812500a2 0x17bc41a40c997d2 0x1dc42183bf0bbe 0x164238e7f000a)) (q (w 0x49e6e586911199 0x4ae1588dff0255 0x2c740798ae3177d 0x3cbc1df892d233a) (w 0x1dc00281270562 0x130c0fb80050256 0x411479a41278086 0xca416a91208257)))) (q (q (q (w 0x96434382b30a2e 0x21044a88e73208a 0x2c081883b0d22 0x68e41a88370022) (w 0x14543488bdb10f9 0x21cc43d812b0dd6 0x4ac11088368257 0x4ae34981a30402)) (q (w 0x38fc2c1823d1b59 0x1a3c35286bd0b0a 0x39cc0f987af1dd2 0x186415a8e0f019a) (w 0x2e4c09181290066 0xbcc3de878b0f66 0x14095800b02de 0xd7c10141a3824e))) (q (q (w 0x398c25488f313ba 0x65c1fe83ff0aba 0x1d245018f85026a 0x1d643aa87ab0f92) (w 0xc646a2828301e2 0x35e4373885681e3 0x1ff442284e9147e 0x351441d80f1107e)) (q (w 0x4ac0d186930986 0x14005884300ee 0x3c1203bc081024e 0x7f47c290d500be) (w 0x3c60c8821904fa 0x1f2c43e8103111d 0x440788691046e 0x2c18f81911c1e))))))) (q (q (q (q (q (q (w 0x211c03b8127000a 0x37ba002c8471cfe 0x1de07e8a0b03fe 0x15540b78df71229) (w 0x464044809481e3 0x31a4496819d0562 0x25615891910b3a 0x2bca081c0110201)) (q (w 0x2efc6008c2d0a3a 0x2248ce8b3f0d4e 0x31a449688330232 0x464480c859d012a) (w 0x2260fb80050562 0x256312809b027d 0x2874891896b0769 0x46f4235845f04ce))) (q (q (w 0x14005809b012a 0x7dc044800b0206 0x1ad2044ce29107a 0xad4557859d1732) (w 0x1d24073810900b6 0x1c3c38187950e7e 0x4a410187590eaa 0x5bc18c831f0246)) (q (w 0x2dc261818101cf 0x40e00280890016 0x3347078c590865 0xcc57b80e7056a) (w 0x22d409181291f26 0x4405b81030d26 0x5bc002800b0986 0x1c44c40b78112)))) (q (q (q (w 0x2dc73f40e79136 0x40e00691b0816f 0x5bc80d8e0f1bad 0x22605b8089000a) (w 0x20405bc6930205 0x32a444e40898112 0x4660ac8103910e 0x1a4437c88331185)) (q (w 0x157417a81e50f86 0x2efc422829319ba 0x3d4312862f060a 0x467409f8b6f01f2) (w 0xac449680432322 0x46410084c30206 0x49e48283468207 0x1e2c54c80cd1321))) (q (q (w 0x49c39d87410dea 0x31b4209911a824f 0x46f42af86c70d06 0x2542c4904d128a) (w 0x130c35b81010c4a 0x25ac4f28ab2812b 0x80408180948257 0x1a4c06e40958232)) (q (w 0x37634a8149000e 0x3e1c4a24095812a 0x26c09f86250382 0x19e435b81010c4a) (w 0x41345234095812a 0x34204dc6310382 0x37426180950362 0x1a9462f893c812b))))) (q (q (q (q (w 0x16e423f841b0806 0x3764e182b10c5e 0x470c363868322e5 0x324a080c33521ca) (w 0x189430180dd02d6 0x375400b85270202 0x1c043d587bd013e 0x475418c8b091db2)) (q (w 0xc7c4969191160e 0x25426182b1066a 0x35ac31783b481bb 0x64c3458103835e) (w 0x1c0c00180010212 0x1d443a387590f2a 0x42342e141198632 0xad4380896b0132))) (q (q (w 0x1cec08c8aaf0d16 0xc7c18c87590dfe 0x1d643ca81028233 0x462081c7510e8e) (w 0x4d604a84c301ba 0xc7c081c12b0205 0x2542618319027f 0x22406e81350b3a)) (q (w 0x1f1206ec00b000a 0x10e4630855d0f26 0x1b1c34186a50b7e 0x4d631883370d86) (w 0x12ec253855d11e5 0x1d6400d862f0f92 0xc7c49682070202 0x52618c8135066a)))) (q (q (q (w 0x52408c859d027d 0x130c09a80dd0632 0x140058089012a 0x80c07b826281bb) (w 0x39fa08cc1230252 0xcc09340dd81ba 0x49e09181291f26 0x4d6833811b0579)) (q (w 0x3ccc0958e0f0e01 0x1d6480c81990b3a 0x26c09a8319063e 0x22406e8e7f012a) (w 0x22d2002c00b000a 0x4445388cb01be 0x1c0fb4095816e 0x2c0448005012a))) (q (q (w 0x196c4e04005908e 0x38b428c8e251256 0x1eb4001868f0f3e 0x87c14d873f0342) (w 0xac4192831d03b2 0x22634f8605125a 0x27459f80351415 0xd60ec831d052e)) (q (w 0xc6ea82251d75 0x87c04487e7006a 0xc9418e81d90ea2 0x22634f86050562) (w 0xc94044829b0061 0x22484f869f0c0a 0xc6002800b064a 0x210c044c0c91079)))))) (q (q (q (q (q (w 0xc600588390062 0x2ba42c58aa71381 0x8c204ac93b11d2 0xa3c10181230e42) (w 0x24ac0c4857d185a 0x24d43168f271ee2 0xc9418e869f012a 0x467c2ab8cc28137)) (q (w 0xe544f5801b1572 0x42148dc84a7097a 0xc441d8e970a3e 0x1434f800b064a) (w 0x2fa44c98baa8037 0x210c41e883509ca 0x23a2018c00b1072 0x29b42aa842d0186))) (q (q (w 0x1419080050036 0x6c05781f70037 0x2be00688b48037 0x6e00283210035) (w 0x375463480710139 0xc9415891910b3a 0x210434b883a816f 0x5b484f80b70193)) (q (w 0x1d643848513042a 0x464437f87550eb6 0x7dc18e83250562 0x40a04dc09b016f) (w 0x1a5c420859d0bfa 0x1a7c05b8325063a 0x2de00580050036 0x42148dc83950855)))) (q (q (q (w 0x26c41d8e970a3e 0x1a7c792800b064a 0x7dc00d80b7000a 0x30a04dc0050642) (w 0xc8447491570532 0x2de34f842d0aaa 0x72c15881930079 0xf605b80fd1416)) (q (w 0x17042c182471b0d 0x1d6c6b586290996 0x4c16183250d16 0x4a4101874f198e) (w 0x37618e8f550246 0x532081c52120a5 0x12ac350850b1bee 0xbb4053412b8a9e))) (q (q (w 0x5b441b8b15106a 0x26c01e80dd016e 0x1612053c0050036 0x35aa06ec553206e) (w 0x161416184cb0d16 0x331c3d2847b0026 0x40c3b4874f0466 0x3ec09485210a32)) (q (w 0xb0a09ac0dd0246 0x16c0098d932066 0x39742368402827f 0x132c77b813f198e) (w 0x4d42c185870a9e 0x4a418e80b701ba 0xf409180f701f6 0x3a440ce87e081bb))))) (q (q (q (q (w 0x1d4209ac1030e0a 0x1a243a385bf0c66 0x4d41d888e30ea6 0x2bc2bd8fd91bee) (w 0xc7401e8007016e 0x125201ec32501ba 0x3abc0674135833a 0x4d472e8071056a)) (q (w 0x153c26584c5024a 0x1ca43d340718766 0x2ed45bc847b0256 0x2dc77b80710b02) (w 0x45a2038c325063a 0x3a442ce807118da 0x1c05b80af007a 0x29c19280dd02da))) (q (q (w 0x6c04d800b000a 0x20ea00dc0050642 0x181401a403d9246 0x1c6192869f006b) (w 0x2c42180891071 0x1a7c64980348113 0xad47904035864a 0x49c7c9895115ee)) (q (w 0xcc01a80891076 0x1434f81230252 0x270201ac00b03ee 0x140c49580a9012e) (w 0x26d43cf8e2d0802 0x1d240e8868f02f2 0x5c3d7871b0e6e 0x87c00180010026)))) (q (q (q (w 0x37543ad87590eaa 0xac4496860500e2 0x22618e83250d3e 0xd40fb84b30062) (w 0x20f2018c0050036 0x20e44218841213a 0x375425e8e830862 0xac4038809f0112)) (q (w 0x22632c81f70d6e 0x199c05c8f3d2371 0x94c66e855d223e 0x18b449981791256) (w 0x1d443e6873516d6 0x1c7c39387210e7a 0x20cc7c981250212 0xc9434f80030002))) (q (q (w 0x19540c64097863a 0x24440618431048a 0x6fc291893b1256 0xc7419286b70a36) (w 0x196442181f712a6 0x12f42fc81548137 0x254c04d89c113be 0xc4044883b012e)) (q (w 0x6c0fb8005064a 0x2282018c0350016 0x24aa044c89b0216 0x447c05c84410886) (w 0xa2c11281311d06 0x1cdc3ae868f02f2 0x4c00b87ed0f5e 0x1d5437f821f0006)))))))) (q (q (q (q (q (q (q (w 0x1c46ea875b0eb2 0x1a7c158892d0c0a 0xe0fb831d064a 0x126441b82a704bd) (w 0x177400180890046 0xc44228843107a 0x6c0fb8005006a 0x8ac44c40038016)) (q (w 0x17147dc83b4802f 0x40c98795059e 0xac48c882c51ef6 0x1c9c06c81a08003) (w 0x1e443cb82c30e7a 0x25ac7c783b50d16 0x40d380c31f72 0x359c2f98d1b064a))) (q (q (w 0x5a000c1f70c4a 0xdc200bc83f0236 0x20fc41b82a70dda 0x144c8008169065a) (w 0x4c43aa851b0a46 0xc7419282b12322 0x4422883d002e 0x1bb40f388728047)) (q (w 0x12642748cdb0b26 0x5a441f883905ea 0x9342a68a4b024e 0x34c318893b1256) (w 0xc9418e80170046 0x7dc0008845107a 0x6c002800b0006 0x3ec07b89dc8003)))) (q (q (q (w 0xa2408c80b3024a 0x1bfc5da875d0cd6 0x1d5c73c87590eaa 0x17cc5078a271d0a) (w 0x32434f831d064a 0xc9418e8a6d045e 0x2a0c43d4003800e 0x5e462888d1196)) (q (w 0x221c4538cd510e9 0x1fe414088488047 0x2bc011c023106e 0x29b40018017000e) (w 0x221c18888748007 0xc61888834802f 0x1c641f8035906e 0x14005800314da))) (q (q (w 0x972001c0010036 0x39bc19283390326 0xac474a80fd0b76 0x64c3dd40898d3e) (w 0x69c7c784cb0d16 0x100c18e873f0eb6 0x359c7b885f30f3a 0x3f3c3128a8d064a)) (q (w 0x22421e869f1a36 0x20fa038c08900e2 0x8ec00380af0046 0x5c44e402380e2) (w 0x4011800280e3 0x600d80050016 0xc4444281850501 0x1419080008007))))) (q (q (q (q (w 0x20e406f883c8003 0xefc03e401b8016 0xd600580348047 0x34c7b88e572235) (w 0xc9434f8625151a 0x8c421407d863a 0x196427486b71082 0xd44a9807d106a)) (q (w 0x20ec190883d0aee 0x8e00280010036 0x24b404e81ef0c19 0x8c8178605006b) (w 0x14000869f064a 0x3374315855c8047 0x1d64474893b0f92 0x3dc488d407d926a))) (q (q (w 0x9c431690a51256 0xc9434f807100fa 0x3cbc01a4071863a 0x1c401ac325205e) (w 0x6c01188990642 0x14000800b0aee 0x20c437d81d88037 0x21040cc80671c1e)) (q (w 0xc8434b883f16e6 0x69c7d64023863a 0x48c1da82b5019a 0x30b42be879313ba) (w 0x1544958f710aa2 0x4b43168f2700be 0xc741928095126a 0x15634f82d5212a)))) (q (q (q (w 0x8e1908023107e 0x1c61928c570535 0x1fda011c0350045 0x3c946e787c115d2) (w 0xc9418e8153126a 0x1f634f819900ce 0x20ec28f832503b9 0xc8402a832100fa)) (q (w 0x2c0008023107e 0x401a801b000a 0x17fc650401b800a 0x1f2c18e8153045e) (w 0x8e1908067064a 0x1a5c43e8311111d 0x162011c0230642 0x1ebc75c870100be))) (q (q (w 0x1d643ad87551a36 0x3e7c190831d0186 0x3ab202ac69f064a 0x3c9c2ad80651ee2) (w 0x15425680470c5a 0xc9418e8321045e 0x15dc01190950d3e 0x400d8e1700ee)) (q (w 0x3a62011c00b000a 0x10b407880350186 0x1400d8023107e 0x8e0fb801b8002) (w 0x2bc11a8003106d 0x20e41908325000e 0x2c002801b0046 0x2bc07680008007)))))) (q (q (q (q (q (w 0x1400d8023000e 0xc8400240038006 0x1ff201ac8370017 0x2c54735883f16e6) (w 0xc9411a80350dc6 0x6c00080051092 0x2c42280030046 0x2e00691ae8007)) (q (w 0x6c00580ed0005 0x205400280010046 0x5cc230918c8003 0x160c2c0892b0d5a) (w 0x1bfc39887591856 0x160ae840a8007 0x1b9c30e854313ea 0x6e18f81008017))) (q (q (w 0x3e246ed8bfd1a2d 0x43c3f283cc8047 0x20fc45e82771336 0x96c644806d08a2) (w 0x1bb460e40358002 0x44aa8047854e 0x1b1c2498d5680ab 0x5fc7e486230816)) (q (w 0x6ec07985cb218e 0x220c19a89c31a52 0x11c348889504e6 0x16600084eb2022) (w 0x37e42e586232105 0xc7c4e191d50376 0xf9c449805f866a 0x164047888111b6)))) (q (q (q (w 0x8a202cc0110002 0x251c628810d0222 0x1774048899c80cf 0x13ac005888280ef) (w 0x3482005c00100da 0x22cc648817f1976 0x102c0ae88a511a2 0xe8c1e283cb218e)) (q (w 0x2c694808301e6 0x1774275832122ee 0x2e040800100ee 0x20dc03bc1870001) (w 0x177c124400b8016 0x2c42240898122 0x542005c843107a 0x447c1ee408f89da))) (q (q (w 0x2c41f40959f72 0x1b603680008017 0x20d2044ca3f0111 0x20f4421806d80da) (w 0x25c0e38838812f 0x2c42183210112 0x20da005c83d0002 0x4275817f00ce)) (q (w 0x20441e800b0113 0x224a005c83f107a 0x1dc422405580aa 0xd402c832100aa) (w 0x210c41e800b0bb2 0x4402f806c806b 0x19c00040558bb2 0x2c02a808880b3))))) (q (q (q (q (w 0x210c41e80350cb2 0x2e41f883d0102 0x2c00382051075 0x2144c08bf6806b) (w 0x47c49282771336 0x156000883f09e2 0x20fc02a804710e5 0x78444940558002)) (q (w 0x441f80551102 0x9dc03c85ec80ab 0x416c82e85dd03b6 0x130c01a80551162) (w 0xd60058001000e 0x12e000804b106d 0x2c192804f110d 0x11c0004035806a))) (q (q (w 0x22540258034808f 0x1a4c41f8205008e 0x2c003883b108a 0x40f08836806b) (w 0x2441344047906a 0x20dc4a480630316 0x8140058001107e 0x2c003883b006a)) (q (w 0xd410280ae806b 0x2025c00b000e 0x12c023404f81ca 0x20fc01a8007015e) (w 0x62c14040558016 0x32cc08e816080bf 0x251c083853d1e22 0x47c03f88970316)))) (q (q (q (w 0x2bc16484f10986 0x19e000883f000e 0x441f805f106d 0x1b65b2816680bf) (w 0x5fc29e908701ca 0x154033805f0002 0x1c01a80af0096 0x220201ac00b107e)) (q (w 0x36c0a3404b80c6 0xd202ac0010286 0x2c003883b0d2e 0x139c26e40359086) (w 0x20f4273805880bf 0x10409d805280c7 0xd4000811f08e2 0xdd2020c035044e))) (q (q (w 0x2029c2a7026e 0x10441c406782fa 0x7dc0be8053108a 0x251c8bb85b5040a) (w 0x430a029c0010496 0xac4164804f0412 0x1de192800109e6 0x486180f31281)) (q (w 0x5f4134407f8562 0x1dc4a3807e810b 0x404884f3064a 0x8143498053108e) (w 0x1de0e1888480a7 0x92c41a8a831091 0x3ee4081405380a6 0x11cc02e8f0d07be))))))) (q (q (q (q (q (q (w 0x408f8a4f02e6 0x10b43ac87370eb6 0x27c2aa8bbf064a 0x248414e888680bb) (w 0x1346af80f300ba 0xc940ec8f6d127e 0x444a804f085a 0x3b0c16486930966)) (q (w 0xd42aa8bbf0562 0xdbc15386ee809b 0x23a40be832d06d6 0x251c2aa86b70aee) (w 0x134423804f8002 0x16d401a8053040a 0x5d4439404d8d26 0x16d401a80530aaa))) (q (q (w 0x47c102804d124a 0x1554537405d8002 0x16d401a805300ff 0xa9c08f8205124a) (w 0x174000817d009a 0x2240ba804a8113 0x16d401a80530aaa 0x47c102804d124a)) (q (w 0x6e441a404b8002 0x249402586970122 0x408f8205009a 0x5d4441404b80ba) (w 0x155402689250096 0xd4000811f0d26 0x12e02982050b6a 0x2026c17d00b1)))) (q (q (q (w 0x92c025817d00c6 0x1c444404b8002 0x20f400691af1a1a 0x14e02585b5006a) (w 0x1a4430280191171 0x381c1098319043a 0x41748d88335063e 0x1774029884701ce)) (q (w 0x16d401a8577001a 0x407c0db40198096 0x465c2aa8b05044e 0x256202cc335006a) (w 0x21b4045851d03aa 0x84c45e807508e2 0x26948ea8ae900b2 0x46c419a831f1a52))) (q (q (w 0x4174029884701ce 0x34000811f0032 0x16d401a85770562 0x94486840198096) (w 0xc64108821d04d6 0x22a44968075031e 0xc7c4d28e070376 0x177c82e91b1066a)) (q (w 0x408f80190122 0x12c00685b5006a 0x66040800d8562 0x177c1df8083106d) (w 0xd4025800d0042 0x4452006c0190b6a 0x107462340198096 0x11404885df077e))))) (q (q (q (q (w 0x251c00c802109da 0x16d401a8001001a 0x36ec41a400d8096 0x12c00680190042) (w 0x3600085b5006a 0x341412a912304ad 0x6615881cb129a 0x228402086cb11a9)) (q (w 0x3400088d711b2 0x1b2c422404186b6 0x486180ff044e 0x21240ec835b0562) (w 0x1041d580190086 0x1a4c42388390d26 0xcb483140198496 0x13c402a80f3120e))) (q (q (w 0x77c00089470316 0xb241258019107e 0x251c0424019907a 0x64048824b0083) (w 0x1e402a40198002 0x210a022c00117ee 0x5fc022404b801a 0x16600c883480a7)) (q (w 0x92c42486cb0001 0x23e410d8a3280bb 0xd3c07988390756 0x18e0008ab50096) (w 0x54855816900ed 0x2b423884cd13e6 0x236445388dd0756 0x12cc006805d00c6)))) (q (q (q (w 0x20fc4a386930032 0x4125805903c2 0x10200ac693108e 0x412580150122) (w 0xc941be4015907a 0x36644488873110e 0x6600a800d0642 0x221c021c04300c1)) (q (w 0x6401a832110e6 0x663498847002a 0x20fc02380431071 0x1a4c00a804f006a) (w 0x1a4c423801906b6 0x24402089548033 0x1a4c42380010032 0xbc452b88388033))) (q (q (w 0x13c402940358002 0xd441f800105e2 0x5600c80150096 0x13cc0228321127d) (w 0x6400a800105e2 0x445441e8693108e 0x20ec76d8074802b 0x47c8c8801b0c5e)) (q (w 0xac401083d30002 0x210c00a83350986 0x7dc41a800d0496 0x6641b80150986) (w 0x433455d80d712bd 0x236c0bf8499057e 0x22c200dc0150002 0x18747984035930e)))))) (q (q (q (q (q (w 0x2322020c8b10dce 0x5400084ed0036 0xd601a88aa8037 0x13ac0bf814f0081) (w 0x2562020c0011156 0x12a47a286a510e2 0x7345848dd50e02 0x16e400d80350632)) (q (w 0x13b4080814f0c5e 0xc7c125811f07a6 0x2c15891911386 0x34a4079833523aa) (w 0x400a84c30032 0x22cc16c88a48037 0x47542618001023e 0x396c7314035802a))) (q (q (w 0x12a47a286a500ea 0x375458487010f7a 0xd402081cd0b3a 0xcd48c891d50036) (w 0x92c000811f0562 0x5426180190016 0x130c0fb8837106a 0x2005c955002a)) (q (w 0x13b40264019857e 0x200dc0150002 0x139c01ac015009a 0x400a801b0042) (w 0xf9c41f401b8016 0x20fa020c001108e 0x401a804389d6 0x2e005801b002a)))) (q (q (q (w 0x13b404882390289 0x2c00dc11305e2 0x3f4a01ac0150002 0x139c02a8b47027a) (w 0x44c178800d0042 0x8600a80010016 0x35417081d706b1 0x3464a4045a1ea)) (q (w 0x54000800b0226 0xd4010883e801b 0x344c18a12808f 0x54000800b008e) (w 0x8402180350042 0x2e00a8001006a 0x7ac00085e30289 0x34a441a400d8016))) (q (q (w 0x3cc0fb8837002b 0x1ff2006c4c3001a 0x24fc00588352212 0x408680d70032) (w 0x21c03d800f011a 0x204a00cc001001a 0x236410b80d1089e 0x1ec0078db50032)) (q (w 0x34028808d010e 0x2c00884c30002 0x42f4444400d907e 0x2c13d802f10ee) (w 0xc8434988d68033 0x6441a800b217a 0x442459e4019906e 0x2cf2010c00b0002))))) (q (q (q (q (w 0x15340108875186a 0x461c3f8805f0286 0x3cc00a40218002 0x2c0f588370042) (w 0x34097800d0032 0x2fba006c4c303ee 0x1ebc25d8e5b04fe 0xdc6e584a920f6)) (q (w 0x3b6445587bf205e 0x3cbc85e8321005a 0x21ec132888d0562 0x4ba00cc00b0986) (w 0x34010c4e709da 0x257a006c0010032 0x14342888e9320b2 0x303c3f88d8f0ae6))) (q (q (w 0x44c68384df0022 0x3941cf40198002 0x440008d550a1a 0x44c6838b4f0012) (w 0x2600c80011b1e 0xe7c260802902c9 0x35542b9850d0a22 0x640048c0d0fe2)) (q (w 0x44c6838d8f0022 0x67a004c00d0002 0x39143fe8e3f063e 0x2c459e40198016) (w 0x21c0a081690032 0x13fc2889059001e 0x341c2a685731782 0x408980111932)))) (q (q (q (w 0x200cc00d181e 0x408980190bc6 0x240978837001a 0x2004c081107e) (w 0x2641f80090042 0x50c079801503ed 0x13ac261800b03d6 0x36000800902fe)) (q (w 0x37c29e812102cd 0x102a00ac00102fe 0x5fc275911d05ce 0x302c04940198002) (w 0x662a1801f0032 0x437881b50d39 0xedc422401f8016 0xe8c00f89871086))) (q (q (w 0x166c2a68a411b6a 0x35e468c8541001e 0x440f1807b219a 0x5fc2758141218e) (w 0x340008113002a 0x642ca40158012 0x44c0a090c70016 0x54000817f09d6)) (q (w 0x360408009001a 0x2c6a18c0f03d5 0x4007817f09d6 0x2ab480d81fc802b) (w 0x102c4238a910dce 0x1440398e330ac6 0x5fc27581eb028e 0x3c190811103e2))))))))) (q (q (q (q (q (q (q (w 0x406b80e10016 0x66a00cc009001a 0x20ec3fe88451372 0x2a4437380e51072) (w 0x13ac08890c70816 0x384007817f03e2 0x7e005800101ae 0x2ac0ab82230559)) (q (w 0x28c05f803f02c6 0x2a44373801f1c7a 0x4e42058541108e 0x5400c8a73218e) (w 0x5fc275800b0642 0x3c088800903e2 0x400680d701c2 0x44426f4009906e))) (q (q (w 0x3600084ed0782 0x211c2c08b510005 0x3c9434886bf1b9a 0x1cac3418d17029a) (w 0x1d6c41d8c690076 0xce40c88bc3043e 0x376c0e28ea703f2 0xd6c000811f0562)) (q (w 0x2c10586590012 0xc06b8d208007 0x3cc866800f018e 0x240be88351bb6) (w 0x434b800b09da 0x5679f800a8007 0x2a001c003106a 0x20d400cc6250046)))) (q (q (q (w 0x42768003108a 0x3442184c303ee 0x6ec2e74003907e 0x176c26f80f31416) (w 0x3600084ed077e 0x4427689b71e7d 0x20d4006800b0002 0x240c380038006)) (q (w 0x64421400d8002 0x4006884509da 0x3626181f7106a 0x13b41e18c49001d) (w 0x28fc6bc80011b6a 0x21048c18846803f 0x21144db850f06ee 0x2c00884ed003e))) (q (q (w 0x35e4004800107ce 0xe001800d147e 0x400484ed05f5 0x3609780038006) (w 0x20fa00ac6970029 0x24000800d030e 0x64422401f802a 0x20fa00cc01f1086)) (q (w 0x6427384eb001a 0x20d426181f70002 0x210484a80388033 0x2c08f88390d2e) (w 0x16d4001800906b6 0x6426181f70002 0x2200fd177064a 0x2112010c01f0082))))) (q (q (q (q (w 0x102c42090ff212a 0x244c41f90c70d2e 0x139c004800b1a0e 0x8e010801f0002) (w 0x425484586ed1089 0x1a5c07488410816 0x20fc007818b147a 0x2c0048023021a)) (q (w 0x42738019230e 0x3400fc021003e 0x860048041001b 0x20fc00481871089) (w 0x20ea006c001001a 0x73c41c401f803e 0xc2618001023e 0x7c00680190b6a))) (q (q (w 0x130c0fb80210016 0x3dfc0a2400d906a 0x355428687f1073e 0x139c6c782911a0e) (w 0x15dc097811305de 0xc00480110002 0x302008c83f001a 0xa7c516840b014a)) (q (w 0x98402b90f5078a 0x24c0078e3d1482 0x431c53a81471b2a 0x2c008818b09d6) (w 0x44c00482ef0006 0x20f4001c001001a 0x2f419280b48013 0x360058001023e)))) (q (q (q (w 0x22008c0151069 0x2a92008c0111c2e 0x5044cd83971212 0x29a48044015811a) (w 0x3940be82ef09e6 0x27c42b2840a8033 0x2200fc6e114c6 0x2c5c437400d801a)) (q (w 0xbbc0be84f32012 0x3941648895114a 0x227c03e88a68043 0x20dc6e080190dc6) (w 0x44228021127e 0x2c34980110592 0x14ac791836a8047 0xdec5ec88ed1e1a))) (q (q (w 0x370454a8069178a 0x234472a82ef00ce 0x444a88db1022 0x2c00480070022) (w 0x9bc6cf402987a6 0x363474e8a11170e 0x2a54239806906f6 0x441648801111e)) (q (w 0x3702016c00b0012 0x21140008011026e 0xa4006893f005a 0x81434980010046) (w 0x221c49080148047 0x229a00ac17b01ca 0xaac00c86e300fe 0x8400a82ef0912)))))) (q (q (q (q (q (w 0x1a4c0038011108a 0xa6000817b0012 0xa8c0b390ad1af9 0xdac0288a3b0142) (w 0x234c0cc831d1062 0x39410282ab0dc6 0x12240bd80b10016 0xbe008800105de)) (q (w 0xa7c0fa81bb1ecd 0xd60cc8b5304d6 0x3401788cf11ba 0xa412582ef22ee) (w 0x1a4c008802302f6 0x1a5c000883f040a 0x2784652400d8016 0x20dc00c8803157a))) (q (q (w 0x1a4c01086590016 0x1f2a011c0010022 0x5400c889f13c2 0x4400080210046) (w 0x2c0048693000e 0xb444a40158cb2 0x204432088d08033 0x7ea010c00b156e)) (q (w 0x2f4c03485f901d6 0xb244058abf194a 0x2c00486590022 0x8c1208c308047) (w 0x6417780670042 0x20fc23886590022 0xd437740198002 0x225446882ef0912)))) (q (q (q (w 0x40bd800b0022 0x1a242a9914a8043 0x3bfc18e85ad18f2 0x66403885f318ae) (w 0x210423880090016 0x196400a80190042 0x8143498697001a 0x14442ba400d907e)) (q (w 0x126486083bd003e 0x373c0b088451122 0xc3268887212a 0x13c42bb800b000e) (w 0xddc29e80e502fe 0x40128895210e 0x1a4c102800d0022 0xf4c03640038012))) (q (q (w 0x421c29e80030d2e 0x4006817f01ca 0x600480071076 0x2eda001c54d189d) (w 0x60c37c4009866a 0x414888871f04f2 0xb5c1d782b70196 0x7145cf8631134a)) (q (w 0x2e19a88650c5e 0x20da006c00122e9 0x476a40118a62 0x66000869a802b) (w 0xe8200fc015108d 0x414a40218002 0x39e44f58ba88047 0xcd400188e8804b))))) (q (q (q (q (w 0x41439387968007 0x16dc15c8099076a 0x2e7c4d282d70c5e 0xcd40e288650016) (w 0x24ec18d858a8017 0xa32014c51f1382 0x4a40e8805b0c4a 0x30ac3a489dd0eca)) (q (w 0x2efc8418de5185a 0x8b428f851d163e 0x155c82a402d8002 0x3e401685830b0e) (w 0x25cc0918b07164e 0x3e5a016c16f066a 0x4163402f8002 0xde0008326806b))) (q (q (w 0x2c7a01cc0010fa9 0x400e403b8002 0xfe0008bca803b 0x4362020c0011359) (w 0x403740438002 0x12e00082ea808f 0x474a026c00101c5 0x417b404f8002)) (q (w 0x14e000832a80a3 0x9a02ac0010355 0x417440278002 0x16e00081a480b3) (w 0x301202ec0010265 0x40d6405f8002 0x18e000811680c3 0x7ea000c0010175)))) (q (q (q (w 0x39ac1b889ab04d6 0x23f2033c6ed030a 0x23a449d831b0646 0x1a9428086c480d3) (w 0x46008884680db 0x166a037c0151129 0x24aa038c5150ff2 0x148c28d89111352)) (q (w 0x1d607a812480e7 0x52a03bc0231029 0x6441d40798bb6 0x17e02f800e80f7) (w 0x20e42a38b3d011d 0x211c34f8f1f1802 0x210440a8051002a 0x276203ec00d066a))) (q (q (w 0x44f428f83230366 0x210c03c8839003e 0x1f4684800b0ffa 0x21144208835066a) (w 0x2e03d800d102a 0x1e67958baf2001 0x7a005c00b107d 0x2c19a8ae90052)) (q (w 0x2e41f883500f6 0x3400e802d1069 0x2c9c0ad81288053 0xcd458389732206) (w 0x2c014883e805b 0x8b401d400b80f6 0x2e00588368053 0x10c616804f13b9))))))) (q (q (q (q (q (q (w 0x31dc34f8baf02be 0xec0218b068077 0x17a01dc69f02be 0x402e804d143e) (w 0x16435b88150226 0x2db4014404f80c6 0xcb41b28bc111d2 0xa601380c505c2)) (q (w 0x5da02fc00d1081 0xa42c1804b002a 0x14b2014c0270966 0x155c00f83230636) (w 0x9c5878e450052 0x2fe400f4029809e 0x3c7c5bc404f804e 0x45248658547141e))) (q (q (w 0x155c00f88410a3e 0x340138b0f009e 0x20fc005807b0052 0x3a005c83d106e) (w 0x14c02d805500ae 0x74010402980c6 0x86010800a803b 0xec0af804311d1)) (q (w 0x210400f869f0a3e 0x84005800d06b6 0x10401a402180f6 0x14c41a80630052) (w 0x8641f800b0042 0xda00ec00d0039 0x2cfc2d1877316ce 0x40044ba85071f56)))) (q (q (q (w 0x1acc0af804311d2 0xa65d7869f18ee 0x2ca200ec01d107d 0x5e40328eb100ea) (w 0x100c3ce87391bba 0xe244e28f32806f 0x8400e800a8077 0x6470b400b907a)) (q (w 0x33aa005c00b003b 0x13a424c82f503d2 0x8600681710dce 0x18473b803f047d) (w 0x13ac028804d02fe 0xcd400588e90a9a 0x20e41968078807f 0x31441d801b05c2))) (q (q (w 0x2c0288577106a 0x7c00c805f007e 0xcc772401b907a 0x7ec0fa89a50026) (w 0x1a437e826d037a 0xe00f83350006 0x1a42a685b511e9 0x174171832d11d2)) (q (w 0x44c0258e450002 0x20d400584eb004e 0x7c00584eb0006 0x8c40a883d0036) (w 0x844234001902a 0x158c00288468007 0xe00580030ace 0x20e4016804910d5))))) (q (q (q (q (w 0x2c0008003108e 0xefc0ae8c4a8007 0x126427480df0bb6 0x211c421800d0016) (w 0x2c00184e90012 0x260b584d4800b 0x2fec5ba806d1829 0x1ac596837f18ea)) (q (w 0x6441d80091072 0x2c2bb8003000a 0xe19a805f0002 0x2c2bb8baf2235) (w 0x17c49d88e9087e 0xe001807b066a 0xd2002c11b0015 0x26020800f00aa))) (q (q (w 0x10400481150089 0x20d403180590d6e 0x2544ac400986b6 0x1e41bf8f2b066e) (w 0xc8c00585771072 0x3603d831b175e 0x2a62004c0030011 0x2ebc2c78ca10a36)) (q (w 0x176c0f68724801f 0x3c421401389d2 0x39145c987590026 0x1441a80270636) (w 0x2400683230016 0x7c001805f0002 0x2600580110007 0x1c41538be71381)))) (q (q (q (w 0x20dc00585770dda 0x2c24c84e905ea 0x1bb40388028801b 0x12642748577106e) (w 0x24002800d0016 0x3602f80030002 0x15dc80083391941 0x3b5c34f80ef0016)) (q (w 0x1cc023400f8b3a 0x3cac19d8095001e 0x15dc41c807906fe 0x2403d805f0016) (w 0x220a004c003001a 0xbc3da400d802a 0xc005806f001a 0xc41b400d8012))) (q (q (w 0x14c3768a4c801f 0x4e007800b054e 0x5600583d30061 0x24ac7dd85bd00cd) (w 0x1f9c03c8911065a 0x3cac04a89e30ed6 0x4c00a801706fe 0x3434f8baf001e)) (q (w 0x47c005857700f6 0x24001805f0002 0x3d1a000c845107a 0x7400040038bfe) (w 0x3a1442a803c8003 0xc8c02f85f3141e 0x1a7c00080190636 0x6444c4009803e)))))) (q (q (q (w 0x2c0048010801b 0x101c205400f906a 0x290438380390056 0x2c2748a3f077e) (w 0x3c6cb88368023 0x17a007c0090016 0x3c00086251fa2 0x2e142b390908027)) (q (w 0x196435b85df077e 0x210c00584e90002 0x1ec8868838802b 0x4c02f8001002a) (w 0x2403b4013801e 0x3bbc01d8036802b 0x2400585770006 0x3c34f85f31d0a))) (q (q (w 0x9f40fe40038002 0x3d4c4748043032a 0x14006806b004a 0x3a1400585770006) (w 0x54507869f0be6 0x4007801300be 0x444214003906a 0xbc03d910d1072)) (q (w 0x17cc6b38625106e 0x4007800900be 0x600e883d0006 0x64057400383ee) (w 0x8003000e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h28 h30 h44 h52 h58 h59 h60 h64 h79 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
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
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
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
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2700077 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3903,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1027,(R u37 Z1879 37),Z2771⟩,⟨⟨Z179,Z4061,Z179,Z179⟩,Z1199,Z2042,Z2911⟩,⟨Z532,(R Z1445 u124 124),(R u37 Z2278 37),Z3325⟩,⟨(R u78 Z817 78),Z1727,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3612⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3929,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1060 85),(R u101 Z1934 101),(R Z2804 u117 117)⟩,⟨⟨(R u78 Z287 78),Z4107,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1223,Z2058,(R u57 Z3111 57)⟩,⟨Z570,(R u30 Z1513 30),Z2343,Z3425⟩,⟨(R Z906 u17 17),(R Z1763 u97 97),Z2541,Z3668⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3973 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1112 85),(R u37 Z1973 37),Z2839⟩,⟨⟨Z403,Z4132,Z403,Z403⟩,(R u30 Z1293 30),(R Z2165 u105 105),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z613,(R Z1576 u15 15),(R u78 Z2370 78),Z3495⟩,⟨Z943,Z1800,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3750⟩⟩,⟨⟨⟨Z156,Z4035,Z156,Z156⟩,(R u85 Z1166 85),Z2020,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u78 Z496 78),(R (R Z1390 u89 89) u123 123),(R (R Z2222 u105 105) u123 123),Z3298⟩,⟨(R (R u78 Z720 78) u94 94),Z1614,(R Z2408 u15 15),Z3547⟩,⟨Z980,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2685,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3909,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1033,(R u101 Z1895 101),(R Z2778 u53 53)⟩,⟨⟨Z183,Z4068,Z183,Z183⟩,Z1203,Z2046,(R u57 Z2926 57)⟩,⟨(R Z538 u15 15),(R u30 (R u21 Z1452 21) 30),(R u37 Z2290 37),Z3351⟩,⟨Z821,Z1732,Z2462,Z3637⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3933,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1076,(R u101 Z1938 101),Z2813⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4114,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1227,(R u57 Z2074 57),(R Z3129 u53 53)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R u30 (R Z1524 u14 14) 30),(R Z2353 u14 14),Z3443⟩,⟨Z922,Z1772,Z2560,Z3692⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3980 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1131 21),(R u101 Z1986 101),Z2850⟩,⟨⟨(R u1 Z417 1),Z4139,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1341,Z2185,Z3245⟩,⟨Z617,Z1580,(R u78 Z2375 78),Z3501⟩,⟨Z953,Z1810,(R (R Z2641 u113 113) u123 123),Z3755⟩⟩,⟨⟨⟨Z160,Z4041,Z160,Z160⟩,(R u85 Z1171 85),Z2024,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z500,Z1422,Z2254,Z3305⟩,⟨Z777,Z1642,Z2414,Z3557⟩,⟨(R Z988 u81 81),Z1849,(R Z2695 u124 124),Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3916,Z35,Z35⟩,Z1038,(R u37 Z1907 37),Z2793⟩,⟨⟨Z187,Z4072,Z187,Z187⟩,Z1213,Z2050,(R u122 (R u121 Z2977 121) 122)⟩,⟨Z547,(R u21 Z1461 21),(R u101 Z2317 101),Z3359⟩,⟨Z894,Z1749,Z2482,Z3644⟩⟩,⟨⟨⟨Z88,(R (R Z3963 u15 15) u79 79),Z88,Z88⟩,(R u30 (R u21 Z1081 21) 30),Z1958,Z2824⟩,⟨⟨Z353,Z4120,Z353,Z353⟩,(R u57 Z1239 57),(R Z2086 u33 33),(R u30 Z3178 30)⟩,⟨Z597,Z1557,Z2358,Z3469⟩,⟨Z926,Z1782,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3703⟩⟩,⟨⟨⟨Z141,Z4022,Z141,Z141⟩,(R u21 Z1142 21),(R u101 Z1996 101),(R Z2854 u117 117)⟩,⟨⟨(R u65 Z434 65),Z4146,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u78 Z650 78),Z1588,Z2385,Z3517⟩,⟨(R Z959 u17 17),(R Z1815 u97 97),(R Z2645 u123 123),Z3767⟩⟩,⟨⟨⟨Z164,Z4049,Z164,Z164⟩,Z1189,Z2028,Z2889⟩,⟨Z509,Z1428,Z2262,(R Z3312 u124 124)⟩,⟨Z797,(R Z1656 u94 94),(R Z2430 u79 79),Z3599⟩,⟨Z995,Z1865,Z2753,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3923,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1044 21),(R u37 Z1913 37),Z2797⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z4103,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,Z1219,Z2054,(R u122 (R u121 Z2981 121) 122)⟩,⟨(R Z559 u79 79),(R u30 Z1501 30),Z2332,Z3378⟩,⟨Z898,Z1754,Z2486,Z3661⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3969 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1103 85),(R u37 Z1969 37),(R Z2830 u53 53)⟩,⟨⟨(R Z376 u136 136),Z4125,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u57 Z1251 57),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3225⟩,⟨Z605,Z1566,Z2366,Z3475⟩,⟨(R Z934 u81 81),(R Z1791 u33 33),Z2607,Z3745⟩⟩,⟨⟨⟨Z151,Z4027,Z151,Z151⟩,(R u85 Z1156 85),Z2011,Z2859⟩,⟨⟨Z488,Z4153,Z488,Z488⟩,Z1373,(R (R Z2217 u105 105) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u78 Z698 78),(R Z1603 u79 79),Z2394,Z3524⟩,⟨Z970,Z1825,Z2677,Z3810⟩⟩,⟨⟨⟨Z175,Z4055,Z175,Z175⟩,Z1193,Z2033,Z2907⟩,⟨Z520,Z1437,(R Z2272 u124 124),Z3319⟩,⟨(R (R Z801 u14 14) u15 15),Z1723,Z2437,Z3604⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1869,Z2767,Z3872⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3906,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1028,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2775 u53 53)⟩,⟨⟨Z180,Z4063,Z180,Z180⟩,Z1200,Z2043,(R u57 Z2923 57)⟩,⟨(R Z533 u15 15),(R Z1446 u124 124),(R u37 Z2281 37),Z3326⟩,⟨(R u78 Z818 78),Z1728,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3613⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3930,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1062 85),(R u101 Z1935 101),Z2806⟩,⟨⟨(R u78 Z288 78),Z4110,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1224,Z2060,(R u57 Z3112 57)⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R u30 Z1515 30),Z2346,Z3427⟩,⟨(R Z908 u17 17),Z1765,Z2547,Z3670⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3974 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1128 u94 94),(R u37 Z1974 37),Z2840⟩,⟨⟨Z404,Z4133,Z404,Z404⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2170,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z614,(R Z1577 u15 15),(R u78 Z2371 78),Z3496⟩,⟨Z944,Z1801,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3752⟩⟩,⟨⟨⟨Z157,Z4038,Z157,Z157⟩,(R u85 Z1167 85),Z2021,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u78 Z497 78),(R (R Z1391 u89 89) u123 123),Z2250,Z3299⟩,⟨(R (R u78 Z721 78) u94 94),(R u30 Z1620 30),Z2409,Z3548⟩,⟨Z982,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2686,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3910,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1035,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2790⟩,⟨⟨Z184,Z4069,Z184,Z184⟩,Z1204,Z2047,(R u57 Z2927 57)⟩,⟨Z541,(R u30 (R u21 Z1455 21) 30),(R Z2299 u173 173),Z3352⟩,⟨Z822,(R Z1734 u33 33),Z2465,Z3639⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3936,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1077 21),(R u101 Z1939 101),Z2814⟩,⟨⟨Z332,Z4115,Z332,Z332⟩,Z1228,(R u57 Z2076 57),Z3158⟩,⟨Z592,(R u30 (R Z1525 u14 14) 30),(R Z2354 u14 14),Z3446⟩,⟨Z923,Z1773,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3694⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4017,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1133 21),(R u101 Z1987 101),Z2851⟩,⟨⟨(R u1 Z420 1),Z4140,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1353,Z2188,Z3246⟩,⟨Z618,Z1583,Z2376,Z3503⟩,⟨Z954,Z1811,(R (R Z2642 u113 113) u123 123),Z3756⟩⟩,⟨⟨⟨Z161,Z4042,Z161,Z161⟩,Z1182,Z2025,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u78 Z502 78),Z1423,Z2256,Z3306⟩,⟨Z794,(R Z1653 u94 94),Z2416,Z3560⟩,⟨Z989,Z1851,(R Z2697 u124 124),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3917,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1039,(R u37 Z1908 37),Z2794⟩,⟨⟨Z190,Z4075,Z190,Z190⟩,Z1215,Z2051,(R u122 (R u121 Z2978 121) 122)⟩,⟨Z548,(R u21 Z1462 21),(R (R Z2325 u105 105) u125 125),Z3372⟩,⟨Z895,Z1750,Z2483,Z3645⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3964 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1083 21),(R u37 Z1959 37),Z2825⟩,⟨⟨Z370,Z4122,Z370,Z370⟩,(R u57 Z1242 57),Z2117,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z600,Z1558,(R u78 Z2359 78),Z3470⟩,⟨Z927,Z1785,(R Z2590 u113 113),Z3704⟩⟩,⟨⟨⟨Z148,Z4024,Z148,Z148⟩,(R u21 Z1143 21),(R u101 Z1997 101),(R Z2855 u117 117)⟩,⟨⟨(R u65 Z443 65),Z4147,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u78 Z651 78),Z1592,Z2387,Z3519⟩,⟨(R Z960 u17 17),Z1818,(R (R Z2646 u113 113) u123 123),Z3769⟩⟩,⟨⟨⟨Z172,Z4050,Z172,Z172⟩,Z1190,Z2029,Z2891⟩,⟨Z512,Z1431,Z2264,(R Z3316 u124 124)⟩,⟨(R (R Z798 u14 14) u15 15),Z1657,(R Z2432 u79 79),Z3601⟩,⟨Z1001,Z1866,Z2764,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3924,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1046 21),(R Z1931 u166 166),Z2798⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4104,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1220,Z2055,(R u122 (R u121 Z2982 121) 122)⟩,⟨(R Z560 u79 79),(R u30 Z1504 30),Z2335,Z3388⟩,⟨Z899,Z1756,Z2487,Z3663⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3970 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1106 85),(R u37 Z1970 37),(R Z2832 u53 53)⟩,⟨⟨(R Z377 u136 136),Z4126,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u57 Z1254 57),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3226⟩,⟨Z606,Z1571,Z2367,Z3488⟩,⟨Z936,Z1796,Z2610,Z3746⟩⟩,⟨⟨⟨Z152,Z4030,Z152,Z152⟩,(R u85 Z1157 85),Z2016,Z2862⟩,⟨⟨Z489,Z4163,Z489,Z489⟩,Z1375,(R Z2218 u105 105),Z3292⟩,⟨(R u78 Z701 78),Z1606,Z2399,Z3525⟩,⟨Z971,Z1831,Z2679,Z3811⟩⟩,⟨⟨⟨Z176,Z4056,Z176,Z176⟩,Z1194,Z2034,Z2908⟩,⟨Z521,(R Z1442 u124 124),(R Z2273 u124 124),Z3321⟩,⟨(R u78 Z814 78),Z1724,Z2439,Z3606⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1870,Z2768,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3907,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1029,(R u101 Z1889 101),(R Z2776 u53 53)⟩,⟨⟨Z181,Z4064,Z181,Z181⟩,Z1201,Z2044,(R u57 Z2924 57)⟩,⟨(R Z534 u15 15),Z1447,(R u37 Z2284 37),Z3327⟩,⟨(R u78 Z819 78),Z1729,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3931,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1066 85),(R u101 Z1936 101),Z2811⟩,⟨⟨Z289,Z4112,Z289,Z289⟩,Z1225,(R u57 Z2067 57),(R u57 Z3117 57)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R u30 Z1518 30),(R Z2351 u14 14),Z3428⟩,⟨Z920,Z1770,Z2548,Z3689⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3977 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1129,(R Z1983 u167 167),Z2841⟩,⟨⟨Z405,Z4134,Z405,Z405⟩,(R u122 Z1330 122),Z2181,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z615,(R Z1578 u15 15),(R u78 Z2373 78),Z3498⟩,⟨Z945,Z1808,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3753⟩⟩,⟨⟨⟨Z158,Z4039,Z158,Z158⟩,(R u85 Z1168 85),Z2022,(R (R Z2882 u52 52) u184 184)⟩,⟨(R u78 Z498 78),(R (R Z1393 u89 89) u123 123),Z2251,Z3300⟩,⟨(R (R u78 Z722 78) u94 94),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2411,Z3550⟩,⟨(R Z983 u81 81),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2689,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3911,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1036,Z1905,Z2791⟩,⟨⟨Z185,Z4070,Z185,Z185⟩,Z1205,Z2048,(R u57 Z2928 57)⟩,⟨Z542,(R u30 (R u21 Z1456 21) 30),(R u101 Z2304 101),Z3353⟩,⟨Z823,(R Z1735 u33 33),Z2473,Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3938,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u30 (R u21 Z1078 21) 30),(R u101 Z1941 101),Z2815⟩,⟨⟨Z333,Z4116,Z333,Z333⟩,Z1230,(R u57 Z2080 57),Z3166⟩,⟨Z594,Z1553,(R Z2355 u14 14),Z3447⟩,⟨Z924,Z1774,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3697⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4018,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1140 21),(R u101 Z1988 101),Z2852⟩,⟨⟨(R u1 Z421 1),Z4141,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1355,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3247⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1584,Z2382,Z3505⟩,⟨Z956,(R Z1813 u97 97),(R Z2643 u113 113),Z3757⟩⟩,⟨⟨⟨Z162,Z4046,Z162,Z162⟩,Z1187,Z2026,Z2886⟩,⟨(R u78 Z503 78),Z1425,Z2258,Z3310⟩,⟨Z795,(R Z1654 u94 94),Z2420,Z3561⟩,⟨Z990,Z1853,(R Z2698 u124 124),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3919 u15 15) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1040,(R u37 Z1910 37),Z2795⟩,⟨⟨Z191,Z4077,Z191,Z191⟩,Z1216,Z2052,(R u122 (R u121 Z2979 121) 122)⟩,⟨Z554,(R u85 Z1487 85),Z2329,Z3373⟩,⟨Z896,Z1751,Z2484,Z3649⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3965 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u30 (R u21 Z1084 21) 30),(R u37 Z1960 37),Z2826⟩,⟨⟨Z373,Z4123,Z373,Z373⟩,(R u57 Z1245 57),Z2122,(R (R Z3208 u94 94) u125 125)⟩,⟨Z602,Z1560,(R u78 Z2362 78),Z3471⟩,⟨(R Z930 u81 81),(R Z1787 u33 33),Z2594,Z3706⟩⟩,⟨⟨⟨Z149,Z4025,Z149,Z149⟩,(R u21 Z1144 21),(R u101 Z1998 101),(R Z2856 u117 117)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4150,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2201,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u78 Z654 78),Z1597,Z2388,Z3521⟩,⟨(R Z962 u17 17),Z1819,Z2674,Z3773⟩⟩,⟨⟨⟨Z173,Z4053,Z173,Z173⟩,Z1191,Z2030,Z2897⟩,⟨Z515,Z1432,Z2267,Z3317⟩,⟨(R (R Z799 u14 14) u15 15),(R Z1658 u94 94),(R Z2434 u79 79),Z3602⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1867,Z2765,Z3870⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u130 130),Z3925,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,(R u21 Z1050 21),(R u101 Z1932 101),Z2799⟩,⟨⟨(R u78 Z284 78),Z4105,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1221,Z2056,(R (R u122 Z2998 122) u124 124)⟩,⟨(R Z564 u79 79),(R u30 Z1507 30),Z2340,Z3422⟩,⟨Z903,(R Z1760 u97 97),(R u57 Z2490 57),Z3665⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3971 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1108 85),(R u37 Z1971 37),Z2837⟩,⟨⟨Z400,Z4129,Z400,Z400⟩,(R Z1256 u17 17),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3227⟩,⟨Z609,(R Z1574 u15 15),(R u78 Z2368 78),Z3489⟩,⟨Z941,Z1797,Z2613,Z3747⟩⟩,⟨⟨⟨Z154,Z4032,Z154,Z154⟩,(R u85 Z1158 85),Z2017,Z2863⟩,⟨⟨(R u78 Z491 78),Z4164,(R u78 Z491 78),(R u78 Z491 78)⟩,(R Z1388 u89 89),(R (R Z2219 u105 105) u123 123),Z3293⟩,⟨(R u78 Z715 78),(R u30 Z1608 30),(R Z2404 u15 15),Z3545⟩,⟨Z972,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2680,Z3813⟩⟩,⟨⟨⟨Z177,Z4057,Z177,Z177⟩,Z1195,Z2035,Z2909⟩,⟨Z522,(R Z1443 u124 124),(R Z2275 u124 124),Z3322⟩,⟨(R u78 Z815 78),Z1725,Z2444,Z3608⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1873 37),Z2769,(R (R Z3897 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3908,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1032,(R u101 Z1891 101),(R Z2777 u53 53)⟩,⟨⟨Z182,Z4067,Z182,Z182⟩,Z1202,Z2045,(R u57 Z2925 57)⟩,⟨(R Z537 u15 15),(R u30 (R u21 Z1449 21) 30),(R u37 Z2287 37),Z3328⟩,⟨Z820,Z1730,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3932,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1937 101),Z2812⟩,⟨⟨(R u78 Z291 78),Z4113,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1226,(R u57 Z2070 57),(R u57 Z3118 57)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u30 (R Z1521 u14 14) 30),(R Z2352 u14 14),Z3430⟩,⟨Z921,Z1771,Z2551,Z3690⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3979 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1130 21),(R u101 Z1985 101),Z2849⟩,⟨⟨Z406,Z4137,Z406,Z406⟩,(R (R Z1335 u89 89) u94 94),Z2183,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z616,(R Z1579 u15 15),(R u78 Z2374 78),Z3500⟩,⟨Z946,Z1809,Z2639,Z3754⟩⟩,⟨⟨⟨Z159,Z4040,Z159,Z159⟩,(R u85 Z1170 85),Z2023,(R (R Z2883 u64 64) u184 184)⟩,⟨Z499,Z1421,Z2253,Z3304⟩,⟨(R (R u78 Z723 78) u94 94),Z1638,Z2413,Z3551⟩,⟨(R Z985 u81 81),Z1845,Z2692,Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3914,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1037,(R u37 Z1906 37),Z2792⟩,⟨⟨Z186,Z4071,Z186,Z186⟩,Z1206,Z2049,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z546,(R u21 Z1458 21),(R u101 Z2311 101),Z3357⟩,⟨Z883,(R Z1737 u33 33),Z2478,Z3642⟩⟩,⟨⟨⟨Z87,Z3939,Z87,Z87⟩,(R u21 Z1080 21),Z1957,Z2823⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4117,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1231,(R u57 Z2083 57),(R u30 Z3168 30)⟩,⟨Z595,Z1554,Z2356,Z3449⟩,⟨Z925,Z1775,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3701⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4019,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1141 21),(R u101 Z1995 101),(R Z2853 u117 117)⟩,⟨⟨(R (R Z429 u10 10) u137 137),Z4144,(R (R Z429 u10 10) u137 137),(R (R Z429 u10 10) u137 137)⟩,Z1358,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3257⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1586,Z2383,Z3506⟩,⟨(R Z957 u17 17),(R Z1814 u97 97),(R (R Z2644 u113 113) u123 123),Z3765⟩⟩,⟨⟨⟨Z163,Z4048,Z163,Z163⟩,Z1188,Z2027,Z2888⟩,⟨(R u78 Z504 78),Z1426,Z2260,(R Z3311 u124 124)⟩,⟨Z796,(R Z1655 u94 94),Z2425,Z3598⟩,⟨Z992,Z1854,(R Z2699 u124 124),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3922,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1041,(R u37 Z1911 37),Z2796⟩,⟨⟨(R (R Z268 u5 5) u14 14),Z4078,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,Z1217,Z2053,(R u122 (R u121 Z2980 121) 122)⟩,⟨Z558,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2330,Z3375⟩,⟨Z897,Z1753,Z2485,Z3651⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3966 u15 15) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u30 (R u21 Z1085 21) 30),(R u37 Z1961 37),(R Z2829 u53 53)⟩,⟨⟨(R Z375 u136 136),Z4124,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u57 Z1248 57),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3211⟩,⟨Z603,Z1562,(R u78 Z2365 78),Z3473⟩,⟨(R Z932 u81 81),(R Z1788 u33 33),Z2606,Z3742⟩⟩,⟨⟨⟨Z150,Z4026,Z150,Z150⟩,(R Z1154 u151 151),(R u101 Z2000 101),(R Z2858 u117 117)⟩,⟨⟨(R u78 Z486 78),Z4152,(R u78 Z486 78),(R u78 Z486 78)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2214,(R Z3261 u125 125)⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1600 u79 79),Z2390,Z3522⟩,⟨Z967,Z1822,Z2676,Z3774⟩⟩,⟨⟨⟨Z174,Z4054,Z174,Z174⟩,Z1192,Z2031,Z2906⟩,⟨Z516,Z1434,(R Z2270 u124 124),Z3318⟩,⟨(R (R Z800 u14 14) u15 15),Z1712,Z2435,Z3603⟩,⟨(R (R Z1012 u52 52) u148 148),Z1868,Z2766,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3928,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1933 101),(R Z2802 u117 117)⟩,⟨⟨Z285,Z4106,Z285,Z285⟩,Z1222,Z2057,(R u57 Z3106 57)⟩,⟨Z565,(R u30 Z1511 30),Z2341,Z3424⟩,⟨(R Z904 u17 17),(R Z1761 u97 97),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3666⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3972 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1109 85),(R u37 Z1972 37),Z2838⟩,⟨⟨Z401,Z4131,Z401,Z401⟩,Z1288,Z2161,Z3231⟩,⟨Z612,Z1575,Z2369,Z3491⟩,⟨Z942,Z1799,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3749⟩⟩,⟨⟨⟨Z155,Z4034,Z155,Z155⟩,(R u85 Z1159 85),Z2019,Z2875⟩,⟨⟨(R u78 Z492 78),Z4167,(R u78 Z492 78),(R u78 Z492 78)⟩,(R (R Z1389 u89 89) u123 123),(R (R Z2220 u105 105) u123 123),Z3294⟩,⟨(R (R u78 Z718 78) u94 94),(R u30 Z1609 30),(R Z2406 u15 15),Z3546⟩,⟨Z979,(R (R Z1840 u44 44) u164 164),Z2683,Z3814⟩⟩,⟨⟨⟨Z178,Z4058,Z178,Z178⟩,Z1197,Z2036,Z2910⟩,⟨Z528,(R Z1444 u124 124),Z2276,Z3323⟩,⟨(R u78 Z816 78),Z1726,Z2450,Z3610⟩,⟨Z1016,(R u37 Z1875 37),Z2770,Z3902⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
