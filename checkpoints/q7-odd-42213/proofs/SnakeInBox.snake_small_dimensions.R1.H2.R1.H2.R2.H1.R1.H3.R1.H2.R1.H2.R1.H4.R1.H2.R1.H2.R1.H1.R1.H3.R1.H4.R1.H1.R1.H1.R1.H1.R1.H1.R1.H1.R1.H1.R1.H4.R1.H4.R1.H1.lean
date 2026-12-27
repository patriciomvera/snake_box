import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2644702 : Store4 := (node (node (node (node (node (lf 57349) (lf 103916265447573) (lf 9076870068535266394278) (lf 57349)) (node (lf 1220629) (lf 1613893) (lf 9224480056518695862450) (lf 1220629)) (node (lf 270365) (lf 181425459019852) (lf 3244337) (lf 270365)) (node (lf 8560118005452542083208) (lf 1108004270019068102) (lf 100066027552796) (lf 8560118005452542083208))) (node (node (lf 11074183301) (lf 1107989974287311014) (lf 128108608659625) (lf 11074183301)) (node (lf 83418980732527781374738436) (lf 125908377182341) (lf 137455329968316) (lf 83418980732527781374738436)) (node (lf 10773348923201055662084) (lf 6375989319) (lf 3162443) (lf 10773348923201055662084)) (node (lf 11879686309) (lf 745557) (lf 117659019165736) (lf 11879686309))) (node (node (lf 22541666164743) (lf 1548349) (lf 7449927759) (lf 22541666164743)) (node (lf 117110136348821) (lf 118211393167559) (lf 3318163) (lf 117110136348821)) (node (lf 56627600613383) (lf 14027448521) (lf 3318163) (lf 56627600613383)) (node (lf 3288719401) (lf 778273) (lf 126457259802696) (lf 3288719401))) (node (node (lf 84122371432581) (lf 4228341815) (lf 811059) (lf 84122371432581)) (node (lf 1677893641) (lf 468418346611163204) (lf 3309861) (lf 1677893641)) (node (lf 1035927981531652230) (lf 14430134419) (lf 100065222246416) (lf 1035927981531652230)) (node (lf 11289668611578937106450) (lf 130307497435301) (lf 11289668611578937106450) (lf 11289668611578937106450)))) (node (node (node (lf 9798992004) (lf 9002857885867424759956) (lf 9076870067985174806694) (lf 9798992004)) (node (lf 29139004465171) (lf 55530236715013) (lf 16443547861) (lf 29139004465171)) (node (lf 270353) (lf 5436448837) (lf 3178813) (lf 270353)) (node (lf 483373) (lf 119311441764505) (lf 126454307012636) (lf 483373))) (node (node (lf 73735) (lf 101717107875993) (lf 15638241481) (lf 73735)) (node (lf 117108257235091) (lf 1630279) (lf 8188182590) (lf 117108257235091)) (node (lf 99517145063557) (lf 14966989007) (lf 3293515) (lf 99517145063557)) (node (lf 15906218149) (lf 630813) (lf 109963242962996) (lf 15906218149))) (node (node (lf 22541666164741) (lf 4094074909) (lf 16040911055) (lf 22541666164741)) (node (lf 5838675987) (lf 127007083520135) (lf 3293449) (lf 5838675987)) (node (lf 10847144907794660253702) (lf 14027399313) (lf 3260781) (lf 10847144907794660253702)) (node (lf 3288670225) (lf 6913040483) (lf 125358687682646) (lf 3288670225))) (node (node (lf 110511187435657) (lf 516143) (lf 2007251) (lf 110511187435657)) (node (lf 828750302635262088) (lf 114912455614661) (lf 3227943) (lf 828750302635262088)) (node (lf 57727112241189) (lf 1098997070630109380) (lf 1245208) (lf 57727112241189)) (node (lf 12550856883) (lf 9003056068993060733092) (lf 12550856883) (lf 12550856883)))) (node (node (node (lf 4630585349) (lf 1499191) (lf 7047274569) (lf 4630585349)) (node (lf 46731190542357) (lf 11953940561512800755716) (lf 16577781943) (lf 46731190542357)) (node (lf 29140078370853) (lf 14027432133) (lf 3178821) (lf 29140078370853)) (node (lf 1532077) (lf 119311374647448) (lf 1638472) (lf 1532077))) (node (node (lf 581639) (lf 101717040758936) (lf 1941613) (lf 581639)) (node (lf 86321931657349) (lf 56630687899719) (lf 3162371) (lf 86321931657349)) (node (lf 125906229436549) (lf 16040845519) (lf 3260753) (lf 125906229436549)) (node (lf 7449485359) (lf 778331) (lf 109963377180726) (lf 7449485359))) (node (node (lf 40133852274697) (lf 103916399665309) (lf 1941737) (lf 40133852274697)) (node (lf 5838921747) (lf 1035945575865442438) (lf 3211543) (lf 5838921747)) (node (lf 127005338443943) (lf 5704933395) (lf 3285391) (lf 127005338443943)) (node (lf 11879686313) (lf 1876069) (lf 11879686313) (lf 11879686313))) (node (node (lf 26940249612297) (lf 4228358193) (lf 2023635) (lf 26940249612297)) (node (lf 972878685320454280) (lf 7969930299079227113608) (lf 3162411) (lf 972878685320454280)) (node (lf 468400752277372936) (lf 1098995421161226388) (lf 109961363914776) (lf 468400752277372936)) (node (lf 33538661834789) (lf 61029942616135) (lf 33538661834789) (lf 33538661834789)))) (node (node (node (lf 10000343173) (lf 855785096552530086) (lf 57731139051561) (lf 10000343173)) (node (lf 29139004465157) (lf 125908377215173) (lf 1007675) (lf 29139004465157)) (node (lf 55528894308389) (lf 1062963875027648652) (lf 3211591) (lf 55528894308389)) (node (lf 4094042157) (lf 745555) (lf 1884262) (lf 4094042157))) (node (node (lf 13355835527) (lf 8254890043) (lf 1941677) (lf 13355835527)) (node (lf 117108257235077) (lf 56630687883271) (lf 3227907) (lf 117108257235077)) (node (lf 1368103) (lf 5436465169) (lf 3195229) (lf 1368103)) (node (lf 12819243183) (lf 6376087639) (lf 126456051843126) (lf 12819243183))) (node (node (lf 92918464454791) (lf 12685058221) (lf 1007715) (lf 92918464454791)) (node (lf 1252047979033067526) (lf 57729796874311) (lf 3326231) (lf 1252047979033067526)) (node (lf 127005338427527) (lf 14430150867) (lf 3187075) (lf 127005338427527)) (node (lf 3959857203) (lf 468429893160960036) (lf 3959857203) (lf 3959857203))) (node (node (lf 172051) (lf 4161241120) (lf 2056371) (lf 172051)) (node (lf 846764701413179532) (lf 8560262142083443753096) (lf 3309867) (lf 846764701413179532)) (node (lf 101716168319113) (lf 6376054855) (lf 126454038577176) (lf 101716168319113)) (node (lf 32988906012692) (lf 495453140528414790) (lf 32988906012692) (lf 32988906012692))))) (node (node (node (node (lf 155653) (lf 103915996881045) (lf 8781695141208057757862) (lf 155653)) (node (lf 15944596496403) (lf 46734412161093) (lf 2007269) (lf 15944596496403)) (node (lf 2214797329) (lf 1695949) (lf 3309873) (lf 2214797329)) (node (lf 8560118009301034123400) (lf 1108007568621101254) (lf 109961632350236) (lf 8560118009301034123400))) (node (node (lf 13221666949) (lf 1107989974220161190) (lf 15638257865) (lf 13221666949)) (node (lf 83418980840616371454885892) (lf 954875284611965060) (lf 8255299647) (lf 83418980840616371454885892)) (node (lf 10773348927599370608644) (lf 7449731143) (lf 3195211) (lf 10773348927599370608644)) (node (lf 12685025453) (lf 745501) (lf 125355600674856) (lf 12685025453))) (node (node (lf 40133852209159) (lf 4094124085) (lf 7449927727) (lf 40133852209159)) (node (lf 117110136283269) (lf 127007486189767) (lf 3326211) (lf 117110136283269)) (node (lf 56628540203047) (lf 14027448465) (lf 3162467) (lf 56628540203047)) (node (lf 3288719377) (lf 663585) (lf 117661971955796) (lf 3288719377))) (node (node (lf 92919001325701) (lf 516155) (lf 679987) (lf 92919001325701)) (node (lf 2214797321) (lf 468414498119122952) (lf 3326245) (lf 2214797321)) (node (lf 1384489) (lf 1744981) (lf 125353990062096) (lf 1384489)) (node (lf 12282405043) (lf 9003074085041039229124) (lf 12282405043) (lf 12282405043)))) (node (node (node (lf 872488965) (lf 9002839869819446395028) (lf 1908841) (lf 872488965)) (node (lf 46732801122323) (lf 55531042086981) (lf 16443547829) (lf 46732801122323)) (node (lf 88521223381137) (lf 663629) (lf 3277117) (lf 88521223381137)) (node (lf 483375) (lf 119311441666201) (lf 1376296) (lf 483375))) (node (node (lf 2617319431) (lf 101716973658265) (lf 15638241449) (lf 2617319431)) (node (lf 99516339626131) (lf 47834058006599) (lf 8188051518) (lf 99516339626131)) (node (lf 125906229469349) (lf 14966972615) (lf 3342667) (lf 125906229469349)) (node (lf 1433647) (lf 1567302153985949724) (lf 116560312827956) (lf 1433647))) (node (node (lf 40133852209157) (lf 4094009373) (lf 16040911023) (lf 40133852209157)) (node (lf 3691192327) (lf 127008023109831) (lf 3326217) (lf 3691192327)) (node (lf 10847144912193109417990) (lf 1728595) (lf 3342701) (lf 10847144912193109417990)) (node (lf 11215841098488869093392) (lf 194620404039779) (lf 126458199326806) (lf 11215841098488869093392))) (node (node (lf 110512261243017) (lf 4228341815) (lf 2007219) (lf 110512261243017)) (node (lf 972865490711117960) (lf 128107668906181) (lf 3260711) (lf 972865490711117960)) (node (lf 26940786647049) (lf 972894631594852500) (lf 92369177608216) (lf 26940786647049)) (node (lf 12282388627) (lf 9003074083391570215076) (lf 12282388627) (lf 12282388627)))) (node (node (node (lf 2483200005) (lf 3691405351) (lf 7047274537) (lf 2483200005)) (node (lf 29138736029701) (lf 11953940565911115702276) (lf 16577650871) (lf 29138736029701)) (node (lf 24741763391493) (lf 15906513101) (lf 3227973) (lf 24741763391493)) (node (lf 12483674284) (lf 119311374549144) (lf 1736788) (lf 12483674284))) (node (node (lf 4765048839) (lf 101716906541208) (lf 200118431744044) (lf 4765048839)) (node (lf 99516339658901) (lf 47833655336967) (lf 3187075) (lf 99516339658901)) (node (lf 810742502202318980) (lf 16040714383) (lf 3293521) (lf 810742502202318980)) (node (lf 7449468967) (lf 6376054863) (lf 116560447045686) (lf 7449468967))) (node (node (lf 40134926082057) (lf 12685107381) (lf 1941713) (lf 40134926082057)) (node (lf 5838921735) (lf 1646665) (lf 3227927) (lf 5838921735)) (node (lf 100616656707719) (lf 6107619411) (lf 3309935) (lf 100616656707719)) (node (lf 11879686289) (lf 57731139018789) (lf 11879686289) (lf 11879686289))) (node (node (lf 7674638247921714299016) (lf 4228358177) (lf 2023603) (lf 7674638247921714299016)) (node (lf 1270064576834265106) (lf 8560226109437932765320) (lf 3195179) (lf 1270064576834265106)) (node (lf 468400752277356552) (lf 1098997070629994644) (lf 116558433779736) (lf 468400752277356552)) (node (lf 29140480991253) (lf 57731273252903) (lf 29140480991253) (lf 29140480991253)))) (node (node (node (lf 13221568645) (lf 9076653869361651925158) (lf 7047028777) (lf 13221568645)) (node (lf 46731190509573) (lf 117111478853765) (lf 2056411) (lf 46731190509573)) (node (lf 55528088969221) (lf 5436465223) (lf 3227975) (lf 55528088969221)) (node (lf 7315267629) (lf 1007707) (lf 98967321215016) (lf 7315267629))) (node (node (lf 13356032135) (lf 4228341811) (lf 15906676941) (lf 13356032135)) (node (lf 117110136316053) (lf 12027664488512367419398) (lf 3252619) (lf 117110136316053)) (node (lf 30239724216359) (lf 5436448841) (lf 3277149) (lf 30239724216359)) (node (lf 12819226791) (lf 6376054863) (lf 116561655005256) (lf 12819226791))) (node (node (lf 110510650499207) (lf 12685058205) (lf 1007699) (lf 110510650499207)) (node (lf 1252047979033018374) (lf 44535120453641) (lf 3326235) (lf 1252047979033018374)) (node (lf 127005875298439) (lf 14698586323) (lf 3219847) (lf 127005875298439)) (node (lf 3557187603) (lf 486445941139210276) (lf 3557187603) (lf 3557187603))) (node (node (lf 417811) (lf 34088887386144) (lf 1859795) (lf 417811)) (node (lf 1318945) (lf 647245) (lf 3326251) (lf 1318945)) (node (lf 6789194545579406164104) (lf 51682885648454) (lf 1277980) (lf 6789194545579406164104)) (node (lf 29140413874196) (lf 495453140528414758) (lf 29140413874196) (lf 29140413874196))))) (node (node (node (node (lf 141838207991812) (lf 6936804533563976614036) (lf 9076843046387410583718) (lf 141838207991812)) (node (lf 29138736029715) (lf 55531042054213) (lf 2007253) (lf 29138736029715)) (node (lf 2214797329) (lf 1794253) (lf 3227955) (lf 2214797329)) (node (lf 8560118009301034107016) (lf 1108007568553951430) (lf 116558702215196) (lf 8560118009301034107016))) (node (node (lf 13221798021) (lf 101717107974313) (lf 15638257833) (lf 13221798021)) (node (lf 86321931657363) (lf 1026932878649892996) (lf 8255168575) (lf 86321931657363)) (node (lf 99517413531813) (lf 7449862223) (lf 3244363) (lf 99517413531813)) (node (lf 12684992677) (lf 696397) (lf 126455112319016) (lf 12684992677))) (node (node (lf 40134925950983) (lf 4094124061) (lf 7449731119) (lf 40134925950983)) (node (lf 7822230220957683957892) (lf 127008023060679) (lf 3350935) (lf 7822230220957683957892)) (node (lf 56628540137479) (lf 14027432137) (lf 3342691) (lf 56628540137479)) (node (lf 3288703017) (lf 6308888608) (lf 125358553464916) (lf 3288703017))) (node (node (lf 110511187370117) (lf 4228309039) (lf 67076786634802) (lf 110511187370117)) (node (lf 17593863929864) (lf 468418346611163144) (lf 3162407) (lf 17593863929864)) (node (lf 26940786663461) (lf 5704818709) (lf 126453501706256) (lf 26940786663461)) (node (lf 12550840499) (lf 9003074085041039229092) (lf 12550840499) (lf 12550840499)))) (node (node (node (lf 1409359877) (lf 9002857884217955877012) (lf 7047274597) (lf 1409359877)) (node (lf 15944596496389) (lf 55531042021381) (lf 16443416757) (lf 15944596496389)) (node (lf 10805805200) (lf 630853) (lf 3309885) (lf 10805805200)) (node (lf 163831125229612) (lf 119311307448473) (lf 1474612) (lf 163831125229612))) (node (node (lf 4764803079) (lf 101717040857256) (lf 128108474212521) (lf 4764803079)) (node (lf 117108525670547) (lf 56630151028807) (lf 7382745150) (lf 117108525670547)) (node (lf 125905424130181) (lf 16040714439) (lf 3211601) (lf 125905424130181)) (node (lf 3288719399) (lf 1826911) (lf 125356405981236) (lf 3288719399))) (node (node (lf 40134925950981) (lf 33538661785629) (lf 16040714415) (lf 40134925950981)) (node (lf 5838675975) (lf 127008023044231) (lf 3178773) (lf 5838675975)) (node (lf 100617059377319) (lf 5839167571) (lf 3211631) (lf 100617059377319)) (node (lf 97318524493969) (lf 15504023779) (lf 126459138850916) (lf 97318524493969))) (node (node (lf 112710479126669) (lf 4228309039) (lf 2056439) (lf 112710479126669)) (node (lf 972878685320454292) (lf 119310502109321) (lf 3309863) (lf 972878685320454292)) (node (lf 468400752277372964) (lf 1098997070630109332) (lf 98966247473176) (lf 468400752277372964)) (node (lf 12550824083) (lf 9003074085041038983332) (lf 12550824083) (lf 12550824083)))) (node (node (node (lf 4630683653) (lf 4228309031) (lf 7047258185) (lf 4630683653)) (node (lf 46730922074117) (lf 117111747322053) (lf 2056315) (lf 46730922074117)) (node (lf 55528357437477) (lf 15906480325) (lf 3293509) (lf 55528357437477)) (node (lf 1417261) (lf 1794139) (lf 1753174) (lf 1417261))) (node (node (lf 11208302727) (lf 4228358203) (lf 1941733) (lf 11208302727)) (node (lf 117108525703317) (lf 56629748359175) (lf 3195139) (lf 117108525703317)) (node (lf 1026915284316102788) (lf 1712209) (lf 3342675) (lf 1026915284316102788)) (node (lf 7449600047) (lf 778327) (lf 117659958689846) (lf 7449600047))) (node (node (lf 79791760533807327459983364) (lf 12685107357) (lf 1941681) (lf 79791760533807327459983364)) (node (lf 1252030384833708038) (lf 57729259987013) (lf 3277079) (lf 1252030384833708038)) (node (lf 127005875314855) (lf 5839151123) (lf 3342703) (lf 127005875314855)) (node (lf 11879653521) (lf 486445941139456068) (lf 11879653521) (lf 11879653521))) (node (node (lf 7674638256168252850312) (lf 4228259873) (lf 2056419) (lf 7674638256168252850312)) (node (lf 33537319477269) (lf 8560262138234951729288) (lf 3244331) (lf 33537319477269)) (node (lf 92919941079177) (lf 1761367) (lf 117657945423896) (lf 92919941079177)) (node (lf 33538661720085) (lf 61029808365639) (lf 33538661720085) (lf 33538661720085)))) (node (node (node (lf 11074117765) (lf 1107989974287311026) (lf 15638257893) (lf 11074117765)) (node (lf 46732801122309) (lf 125907571875973) (lf 2056379) (lf 46732801122309)) (node (lf 55528894341157) (lf 6376005711) (lf 3293511) (lf 55528894341157)) (node (lf 4094009381) (lf 14967070931) (lf 100066832859176) (lf 4094009381))) (node (node (lf 891803995215036551) (lf 12819341499) (lf 15906676909) (lf 891803995215036551)) (node (lf 99516339626117) (lf 12027736546106405347334) (lf 3260675) (lf 99516339626117)) (node (lf 56628003282983) (lf 5436416017) (lf 3293533) (lf 56628003282983)) (node (lf 12819226767) (lf 14967062734) (lf 117661166649416) (lf 12819226767))) (node (node (lf 92919001325703) (lf 12684992669) (lf 1007667) (lf 92919001325703)) (node (lf 1253401) (lf 57729259970569) (lf 3178789) (lf 1253401)) (node (lf 819750800968704134) (lf 14295916691) (lf 85771570872336) (lf 819750800968704134)) (node (lf 3959873587) (lf 130307497681061) (lf 3959873587) (lf 3959873587))) (node (node (lf 679955) (lf 4161142816) (lf 1859763) (lf 679955)) (node (lf 2214830105) (lf 745549) (lf 3178801) (lf 2214830105)) (node (lf 8560118009301034123428) (lf 999917878962176198) (lf 92369446043676) (lf 8560118009301034123428)) (node (lf 32988905898004) (lf 468430992672604198) (lf 32988905898004) (lf 32988905898004))))) (node (node (node (node (lf 1106053) (lf 9002857885867424759972) (lf 9076870068535266164902) (lf 1106053)) (node (lf 46730922074131) (lf 46734143692805) (lf 2007221) (lf 46730922074131)) (node (lf 270361) (lf 14631420108) (lf 3309875) (lf 270361)) (node (lf 385069) (lf 119311441764553) (lf 125354795368476) (lf 385069))) (node (node (lf 1105927) (lf 101717107974297) (lf 128108608430249) (lf 1105927)) (node (lf 99516071190675) (lf 1026937276964839556) (lf 8188182622) (lf 99516071190675)) (node (lf 125905692598437) (lf 14027448519) (lf 3260747) (lf 125905692598437)) (node (lf 11611185293) (lf 696349) (lf 100067638165556) (lf 11611185293))) (node (node (lf 13745036271621) (lf 4094074925) (lf 1648378493358686254) (lf 13745036271621)) (node (lf 3691192339) (lf 118210990497927) (lf 3178761) (lf 3691192339)) (node (lf 10846928735012546469894) (lf 114912724066449) (lf 3178861) (lf 10846928735012546469894)) (node (lf 3288702993) (lf 1859683) (lf 126458065109076) (lf 3288702993))) (node (node (lf 92919001391241) (lf 516151) (lf 2007267) (lf 92919001391241)) (node (lf 119307817394313) (lf 468418346611146760) (lf 3211559) (lf 119307817394313)) (node (lf 22542605918217) (lf 46734747664404) (lf 85772107743256) (lf 22542605918217)) (node (lf 12148170899) (lf 8707908163813707907236) (lf 12148170899) (lf 12148170899)))) (node (node (node (lf 2483101701) (lf 9002857885867424645268) (lf 57731273498697) (lf 2483101701)) (node (lf 29139004497941) (lf 11953868503918762827780) (lf 16577781975) (lf 29139004497941)) (node (lf 1351717) (lf 893005) (lf 3350935) (lf 1351717)) (node (lf 1433773) (lf 119311374647496) (lf 1490998) (lf 1433773))) (node (node (lf 319495) (lf 101717040857240) (lf 15638012073) (lf 319495)) (node (lf 117110136283283) (lf 43435608825863) (lf 67077592039486) (lf 117110136283283)) (node (lf 125906229502117) (lf 13893165199) (lf 3244369) (lf 125906229502117)) (node (lf 4228259887) (lf 6376087639) (lf 126455917625396) (lf 4228259887))) (node (node (lf 22541666230281) (lf 11658617006051033448476) (lf 1958125) (lf 22541666230281)) (node (lf 5838921753) (lf 1035941177416278150) (lf 3277077) (lf 5838921753)) (node (lf 96218610196615) (lf 6107603027) (lf 3244399) (lf 96218610196615)) (node (lf 11879702697) (lf 15436906723) (lf 11879702697) (lf 11879702697))) (node (node (lf 1187857) (lf 12819316910) (lf 2023651) (lf 1187857)) (node (lf 972878684850651272) (lf 8560262142083443769540) (lf 3326247) (lf 972878684850651272)) (node (lf 468396903785332744) (lf 9002984002601856041108) (lf 100065759117336) (lf 468396903785332744)) (node (lf 1482805) (lf 1892455) (lf 1482805) (lf 1482805)))) (node (node (node (lf 4630814725) (lf 34088551858214) (lf 7047258153) (lf 4630814725)) (node (lf 46732801155093) (lf 125907840344261) (lf 1007707) (lf 46732801155093)) (node (lf 29139809902597) (lf 13758931085) (lf 3342661) (lf 29139809902597)) (node (lf 3288703013) (lf 778331) (lf 1867876) (lf 3288703013))) (node (node (lf 13355786375) (lf 4094124083) (lf 15906676909) (lf 13355786375)) (node (lf 99516071190661) (lf 56630687948871) (lf 3219847) (lf 99516071190661)) (node (lf 1026919682631049348) (lf 5436465225) (lf 3178845) (lf 1026919682631049348)) (node (lf 11879702695) (lf 778319) (lf 125356540198966) (lf 11879702695))) (node (node (lf 79791760605864921497911300) (lf 103915996946589) (lf 1071986469257216176) (lf 79791760605864921497911300)) (node (lf 1252047977019752454) (lf 40136939708425) (lf 3293463) (lf 1252047977019752454)) (node (lf 127005875364007) (lf 12470404365078758055954) (lf 3252619) (lf 127005875364007)) (node (lf 3691421747) (lf 486445941139456036) (lf 3691421747) (lf 3691421747))) (node (node (lf 1204243) (lf 4161241136) (lf 2056403) (lf 1204243)) (node (lf 2213753419977885646860) (lf 8560262142083443769480) (lf 3260715) (lf 2213753419977885646860)) (node (lf 101716705222823) (lf 5839151175) (lf 125354526933016) (lf 101716705222823)) (node (lf 32988906012708) (lf 61029808136231) (lf 32988906012708) (lf 32988906012708)))) (node (node (node (lf 13221601413) (lf 1107986675685277862) (lf 128108608659657) (lf 13221601413)) (node (lf 83417800140907063963435012) (lf 125908377247941) (lf 16846119099) (lf 83417800140907063963435012)) (node (lf 55528894275589) (lf 7449747535) (lf 3342663) (lf 55528894275589)) (node (lf 7315365933) (lf 14967070875) (lf 109962437656616) (lf 7315365933))) (node (node (lf 1122313) (lf 12819325083) (lf 1957999) (lf 1122313)) (node (lf 117108525670533) (lf 12027736550504854511622) (lf 3293443) (lf 117108525670533)) (node (lf 56628540153895) (lf 12396576851988690042896) (lf 3342685) (lf 56628540153895)) (node (lf 1450033) (lf 778321) (lf 125357748158536) (lf 1450033))) (node (node (lf 110511187370119) (lf 1564735) (lf 811091) (lf 110511187370119)) (node (lf 2214797333) (lf 57729796874249) (lf 3227941) (lf 2214797333)) (node (lf 1035923583082487942) (lf 14698602707) (lf 1179664) (lf 1035923583082487942)) (node (lf 3691405331) (lf 128108474179749) (lf 3691405331) (lf 3691405331))) (node (node (lf 945853788618653843) (lf 4026925088) (lf 1728691) (lf 945853788618653843)) (node (lf 2214830105) (lf 745551) (lf 3211569) (lf 2214830105)) (node (lf 8560081976655523119240) (lf 1108007568621101266) (lf 98966515908636) (lf 8560081976655523119240)) (node (lf 103916265447589) (lf 9076870068535266394310) (lf 103916265447589) (lf 103916265447589))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdea2e7c2b106f5 0x8822e8c2b70766 0x83a10cc21908e6 0x872102c20508d6) (w 0x116c255420f83c6 0x17c03280088443 0xf9c23383ec8ba7 0x9b409d821687cf)) (q (w 0x137427a8121031a 0x12c425c84b30976 0x11f420043ed800a 0x11a41b5447388e6) (w 0x2dc004436b86e6 0x11c41c14373814e 0x23c0fc437d86fa 0x13aa1c1c4630492))) (q (q (w 0xf241fc44eb8aa2 0x16a41c685aa8bab 0x17662ad85228baf 0xf8a2a4c5510a91) (w 0x10b41f145db886a 0x177e16283808bbb 0xda22f0c45b094d 0xb1c1be45e3852a)) (q (w 0x179e13384aa8bcb 0x64a2f4c4d101a9 0x2ec2c245eb824a 0x2cc2c645858afe) (w 0x17be0eb81fa8bdb 0x16a22f8c45d094d 0x135a2f9c5bb0176 0x150429444c18982)))) (q (q (q (w 0x135e0c6830109f2 0x222fac153043d 0xb1c00445f7815e 0x63426284fa8bf3) (w 0x17ee1ac836c89f7 0x8622fec22106f5 0x54c01e45ff82a6 0xf6623083d8807b)) (q (w 0x16aa269c55709a5 0x16162c280b3016a 0x169a2d5c48506d9 0x1672300c59b0452) (w 0x1806300822b044e 0x180e17a831105ed 0x35426cc4c509b1 0x181e0d081928c0b))) (q (q (w 0x862304c25b0411 0x11fc1b8460b829a 0x12340958299041a 0x183e1a683668c1b) (w 0x87a308c4970955 0xd9a238c47108fe 0x13e40c6461388c6 0x1856249821e89f3)) (q (w 0x18260f184870c11 0x7e22fbc0c30bed 0x2a4004461783ae 0x99c13e46198172) (w 0x187613382168c37 0x2c430fc0a50011 0x127e24f84808c43 0x176618085d90a99))))) (q (q (q (q (w 0x18961348623888e 0xed430e845d0bcd 0x18a62ab84b88c4f 0x5b2315c2590325) (w 0x94c315462d8232 0x1431485248c57 0x9a422346298602 0x18c600b816e8c5f)) (q (w 0x1425a84b70bd1 0x17a60eb81f6896f 0xdea319c5570a49 0x12742404635876a) (w 0x75c10b41ed83da 0x95412e81928c6f 0x130e26284c284ab 0x2ae05e80ab0011))) (q (q (w 0x64a05ec4470951 0x99c31b44c583d2 0x120624d84808c73 0x5de0db817702b9) (w 0x63231dc41902dd 0x12e425d84f589ea 0x12e4002463d800a 0x39225dc4bb0973)) (q (w 0xc44151463f820e 0xc461af849e8547 0x155224fc0250265 0x156c25a464189f6) (w 0x190e22380050a9a 0x19162db82850b61 0x64a323c1e3040d 0x11740fc464982a2)))) (q (q (q (w 0x193623082168c97 0x64a327c5250601 0xf92128c25704a2 0x6941044257886a) (w 0x194e04b81fa8ca3 0x12aa21ec43d07c9 0x12c4002465588ba 0x12ce06584b18966)) (q (w 0x190232bc3a70b01 0x12ac0da844704c6 0x46431d4659894e 0x196e15083e88c77) (w 0xdaa32ec09301c9 0x14c072465f8542 0x198e029863a8cc3 0x12e22d0c3b50b41))) (q (q (w 0x14942ab80c9019a 0x151c21944b98602 0x1d603380748a4b 0xdfa320c641088d) (w 0x72413f466586b2 0x1d60ea80748ccf 0x19a60fd846107ad 0x9ba335c0910b01)) (q (w 0xe020c7c18f0322 0xfaa0c8c49306c2 0xec10f43eb8502 0x110422184d68cdb) (w 0x19c622f83fc8cdf 0x102621f82a90811 0x1702339c0b30409 0x181a33ac41b0826)))))) (q (q (q (q (q (w 0x11f410346078372 0x11f4105467788ce 0x130c002467988ce 0x107424784048987) (w 0x8f4137467b879a 0x122c098820a8cfb 0x83c0dd821e8cff 0x12740c981bb83c6)) (q (w 0xf241fd468188da 0x83c0dd867c8d07 0x1946328820a8cfb 0xac4342c3c907f9) (w 0x1a2624a84a08d0f 0x1a2e0f1867d0411 0x144a346c3cd07fd 0x144e14883010c66))) (q (q (w 0x7600e81a70269 0x196a21ec4830879 0x103c34346338912 0x12fe25f80048cb7) (w 0x1225ac4b50009 0x13c40c64005897a 0x13c6279818c897b 0x7820c6c4f70319)) (q (w 0x141c0f044f38a0a 0x13de290830083c3 0xc02282c5230601 0x14a418045078a4e) (w 0xc0629583008a43 0xf2a1abc53506ad 0x150c1e545238a8a 0x13962ac84e48797)))) (q (q (q (w 0x13da25ec5590979 0x15641e544f78ab2 0x149e2ad85388797 0x13c225ac55b0969) (w 0x156c28244f18ab6 0x137e2ab84de8a0b 0x146a274c55709d1 0x155c279451b8aae)) (q (w 0x14a62a8853089e7 0x632002c5510009 0x1544283418d8aa2 0x13262a084c88a0f) (w 0x147228ac5410a29 0x1504299451d8a82 0x14c62a0853c8a57 0x148225fc541097d))) (q (q (w 0x143c27145218a82 0x136e28784da89c7 0x132a277c50f09dd 0x46433444cb8a1e) (w 0x14ce08c83da8a1f 0xf6608c83d903ed 0x14d620d84170b7d 0x14e60ed81d90c79)) (q (w 0x14f60fe81f9022e 0x1506214829905f1 0x150e0aa84910809 0x16ba2a2c24904fd) (w 0x82a2a8c5a90562 0x121c0f185578252 0x165c20a85908ab3 0x16dc20a85b08ab7))))) (q (q (q (q (w 0x1a1e0a980088cd3 0x81a347c28106e1 0x7407c40218042 0xd441a786288d23) (w 0x1a4e30981f8869f 0x1a5609e81410c79 0x184234bc0c70975 0x128c23246118762)) (q (w 0x1a6e04680e48d33 0x36c34ec00509a9 0x130a350c02f0d3f 0x39404a80870196) (w 0x93c0c6850a8d47 0x20c04686a08d4b 0xa3a350c0e502e2 0x1a9e1ea83d70236))) (q (q (w 0x3041b646a988b2 0x20c25f46ab890e 0x1abe22e82168d5b 0xa9234bc0cb0d2d) (w 0x3e41b88317003e 0xdb200fc48d0182 0x1ac60608317870e 0x5cc1ed8049051d)) (q (w 0x1ad625f84e08d67 0x1ade0d781b10951 0x1ae60d781b10959 0x8c2296c5050a59) (w 0x1aee102820d03c6 0x1af6020802f02dd 0xcfa35fc0910af5 0x13dc292452d8a5a)))) (q (q (q (w 0x1abc35b45258336 0x13f2357c1af035a 0x66c21946c1897a 0x1b1616083068d87) (w 0x5414784c30a2d 0x36c144869c851f 0x39403c86bd07b6 0x13cc27a46c780a6)) (q (w 0x11841fe423b8476 0x1b2e01883fc8d93 0x1b360d881ad0d05 0x1b3e024809501c9) (w 0xfe2368c3c907ad 0x1b2a192c321064a 0x12ec28046cb805e 0x1b4e1e483d48a03))) (q (q (w 0xcfa36ac3370c9d 0xf6a17ec2ff05fa 0xeaa36bc30d061e 0x12ec29d80870106) (w 0xc5a36cc64f0a0e 0xd941ea431786b2 0xc3c29246a78d4e 0xea426780a28a4b)) (q (w 0x98c26b818d074a 0x1e435d824104f2 0x5ac08d80e50102 0x58c0f780dd021e) (w 0x121c0e281c1020e 0x2f236dc3b7072e 0x135c28282630a9a 0x1b5c1eb86d108b2))))))) (q (q (q (q (q (q (w 0xe5c1db85250db6 0x152a05ec1c50382 0x28a36dc6c309f6 0x129a051c3a10746) (w 0xcdc18f86a708b2 0x133c28b80a309ae 0x98c36d818d09f6 0x1e435d824104f2)) (q (w 0x5ac08d80e50102 0x58c0f780dd021e 0xf1418581c50382 0x98c30840a3820e) (w 0x19620c6c6db0a4a 0x6341eb86d108b2 0x116436d83d6831b 0xc7c25684a704c6))) (q (q (w 0xf14051830b031a 0x7040838487017a 0x126425540a3838a 0xa3a0c6c263017b) (w 0xc3c1ea428f86ca 0x149616283fe899f 0xdc2353c3c90d95 0x90413c46dd86b2)) (q (w 0x1b8602982e48dbf 0xedc1e2831f094d 0x12341ac86b08dc7 0x1b9601280088d63) (w 0x5ba051c0a30b2d 0x1aa437146e78026 0x1a84290843300a6 0x151c12783a30752)))) (q (q (q (w 0x12f427c85090a22 0x142613e827f046a 0x1acc0a584ef0a2d 0x1b5c35e86c70da2) (w 0x142408a819f02da 0x1240b9450984fe 0xe1c2ef45478236 0x9a413e46a186b2)) (q (w 0x12fa284c1ef0a12 0x8540b646a9818e 0x99c28446b3822a 0x1b8c282450984fa) (w 0x116435e814b09ce 0x67c0b686d107ae 0xe9411a86a5022a 0x9a40f783a1074e))) (q (q (w 0x28c284827f04fa 0x142c359824e8d7b 0x1af406380cb000a 0x8d42a38509074e) (w 0x28c0f7827f04fa 0xd640608370800b 0x142634886ba8147 0x12285c25f0955)) (q (w 0xedc2554005820e 0x1a4624c84a88a8f 0x111a002c0050b2d 0x105c2cb46b38aaa) (w 0x71427c4005800a 0x55c20046bd8382 0x99413e46c78896 0x124c16383808dd3))))) (q (q (q (q (w 0x1bb612584f88dd7 0x1a7a377c26304d2 0x63426b46f18062 0x1bd624e84a08de7) (w 0x111a144c28905c5 0xaa41be46f78aa6 0xd041a283068df3 0xedc1d885208683)) (q (w 0x1ba60e086e8868b 0xec61db83b10c9d 0x12b237dc3370789 0x77410b46fd887e) (w 0x1c0622e861c8dff 0xe12381c69709e9 0x11ec20247058552 0xb141be4707870a))) (q (q (w 0x180c15382f48e13 0x16c1a482f68c07 0x86010820880b7 0x832385c3610011) (w 0xf1200ec01d08fe 0x1c3619b82e10642 0xaea192c3250789 0x50c10b40338066)) (q (w 0xc6c1fc470f84ca 0xc961928711863e 0x1662389c1c704fd 0xcf41e24715881a) (w 0x34c0a44105820a 0x1c6613382788e2f 0x22168c32f05a1 0x10c41ea432f80be)))) (q (q (q (w 0x1c7623883808e37 0xdfc38fc32b059d 0x167c20885a48e43 0x941ef81348e47) (w 0x12c428882908e4b 0x194632881348e4f 0xf92338c6710b9d 0x1840744729879a)) (q (w 0xd641c040618162 0x1cb621a84a08e57 0x1cbe06480cd0985 0x1b92398c35906d1) (w 0xdc4102820903ce 0x2fc14d836a8e67 0x1cde16183fe8e6b 0xe0239cc48f0a49))) (q (q (w 0x6a4099473b891e 0x177e24785de8e7b 0x12821b7c29906dd 0xcac1c0473f890a) (w 0x72413e474186fe 0x189e09f86268e87 0xdba3a2c24903f1 0x12142f1436f8912)) (q (w 0x121405a836c8bc7 0x1d261ac83890e8f 0x2ec3a5c29906d5 0x79c1b0807e8e9b) (w 0xd741b7474f814e 0x1d46133827686df 0x9e23a9c3610bbd 0xca417847558202)))))) (q (q (q (q (q (w 0x1d323abc37d00be 0xe242fd474d871a 0xa6439845fb8176 0xfa439e83e28e63) (w 0xdba39ec46908f6 0x17c078436f8152 0x1d6e084827e8eb3 0x82a3aec155043d)) (q (w 0x3ba3afc0bb091a 0xef200dc01b0046 0x11f410f4305860a 0x199624986648ec3) (w 0x1d8e0f1848b0415 0x122c09580a70415 0x1d9e03580f08ecb 0x8223b4c4e90295))) (q (q (w 0x4ac3b1476b844a 0xb34385476d844a 0x1c2e247837d06fe 0x81e09581e5040d) (w 0x1dbe0a881cf0305 0x51a350c48f0d41 0x1dc61fc83fd0366 0xf122a1c3cd0a85)) (q (w 0x4242af40e381c6 0x1dd608385688ee7 0x1dde0c982550de9 0x1de6045809d0985) (w 0x1cc229cc53903f1 0x5c25b47318912 0x7e40fe81d703b6 0x10842a1477b86ca)))) (q (q (q (w 0x1df618d82bc8a87 0x30e24680c30aad 0x111c19f852b0aa5 0xf1418584a70dc6) (w 0x10f22abc3b5020e 0x132c02a477f825e 0x14961e685248f03 0x3b4074806b071d)) (q (w 0x1cb6241872c871f 0x18d23c1c30b0755 0x1e16371831b08b6 0x177a3c3c3350789) (w 0xe1c39845df8716 0xdbe1c6836e8e63 0x1d4a2fdc48d0bf5 0x8942ac47538716))) (q (q (w 0x28e24680a28ab3 0x1a0a342c40d0d09 0x10343534789881a 0x1e2e249872a8d4f) (w 0x1dba2fac4930be9 0x122c103476f884a 0x1d961158764840f 0x1c72368c40d0da1)) (q (w 0x1234399471d8926 0x100c23784068e67 0x101e0f387648807 0x1d9617a80230c05) (w 0x1e3620984170b99 0x15962b1840d0ac9 0x1e3e1d083a50601 0x1c8a356c08d0d59))))) (q (q (q (q (w 0x47c0fd47238cea 0x504020816e8f23 0x8d411b82168f27 0x6bc32683fa846f) (w 0x174004464d8362 0xb841a5868e8f2b 0x54c0c0468f86f6 0xadc314479780ba)) (q (w 0x1e6e1bd80c90f33 0x27e25884cd013d 0x48a3cec22b071d 0x19443af479f832e) (w 0x1652328c0bb091a 0x78c3b5475f876a 0x1e8608187128ed7 0x1e8e10b802f01ad))) (q (q (w 0x1e9624b83b9094d 0x119e233847b06e1 0x60a185c30b0789 0x16223d3c05d02a6) (w 0x13b40a447a98e92 0x10342dc47ab897e 0x141c29d47ad8b6e 0x14923d8c7830f5f)) (q (w 0xacc321441f883e 0x14962e786350646 0x71e29681c709ad 0x1ca321c3c50616) (w 0x10e40d384570666 0x69e25884c680e7 0x51a199c6b50241 0x12b221cc4f509d2)))) (q (q (q (w 0x98435e44c78776 0xb8235ac27904fe 0xdfa3d9c3370556 0x1ede1b087b58926) (w 0x6ea3dcc11903f5 0x4c19947bb844e 0xdea199c1f703f2 0x191a1ddc3bb0556)) (q (w 0x1e404f47bd844a 0xecc1d7864e813f 0x1efe0d88446875f 0x19fe05b82270cfd) (w 0xdaa3aec4910eb9 0xa6c05c87c1871a 0x30e11280c28537 0x1f0e327851b0579))) (q (q (w 0xfaa3e2c13f0c6d 0x127c1f143eb821e 0x2a4077449f87ca 0x78c11386508f8f) (w 0x1f2632a82168ca3 0x1f2e273819d09e1 0xf5e0ce819f07ad 0x1f36121824709f5)) (q (w 0x1a417b47cf8f1e 0x1f4e083827c8fa3 0x1f5609f86c90c39 0x19c23e8c38b0fa1) (w 0x69c02a46718562 0x4fc3648216834f 0x1f5e1d687c88d93 0x12da3ecc05302e5)))))))) (q (q (q (q (q (q (q (w 0xde43e447db8116 0x1f7609f82670faa 0x9fa167c03b059d 0x99c25641f583ea) (w 0x1f8608c81f68fbf 0x129a3f1c28506cd 0xdea3f2c3b70882 0x5ca3f3c3530772)) (q (w 0x1a123f4c115038a 0xb9a0a0c1410572 0xc5a342c33b061a 0x10c2804317890a) (w 0x1a42280c1cb0096 0x14c17347eb84c6 0x52427884e68fdb 0x9a413184f88fdf))) (q (q (w 0x17662ec87be8fe3 0x197a3f9c3230601 0x11641fd465f817e 0x1fde05c80ee8feb) (w 0xbc234ec69d0f45 0x4243a147a3866a 0x1fe624183e48e87 0x9fa3fdc09d0975)) (q (w 0xc404f46ef8dde 0x5ca3fec34d06f6 0x3d413b47ff802e 0x1fc426340f584fa) (w 0x200614885130a2a 0x632145c28b099d 0x110427c83010772 0x1b0c36881650d06)))) (q (q (q (w 0x71439784bf0a96 0x19ba0a0c1410382 0xee6341816d022a 0xa3418680c90281) (w 0x155a0a0c34d06ce 0x61c1eb84590792 0x1f4c13f8235049e 0x1df41bd424f820e)) (q (w 0x93c0a083af078a 0x13c1d38285061a 0x1cbc28f84bb01ca 0x33406484bf0a1a) (w 0xd341b3828d020e 0x193a0a0c58b03de 0xdec185831b0742 0x1e3a127c34d078a))) (q (q (w 0x1cbc25d824f0766 0x254267c107019a 0x5060a0850d810e 0x5bc0b981ad0295) (w 0x155e397878e8a97 0x6240f043b38766 0xe6c2a584650246 0xaac25c84e709c2)) (q (w 0x12d425f852300a6 0x324067872f0e4e 0x1b0e186837b019a 0x200e2508495094d) (w 0x1c9c402c1070d9d 0x201436148078562 0xd341bd81ef100e 0xd9c18680cd0192))))) (q (q (q (q (w 0x61c0a546c3869a 0x152c3cf812302e2 0x37c25d824e8247 0x3240a086c3012a) (w 0x10d42db4187819a 0x1b8418e83008d87 0xde4064872f0e4e 0xc741e086ce863b)) (q (w 0x3340c383970282 0x5061a68367061a 0x25404384bb075d 0x5040c383a5019a) (w 0x61e13384a88283 0x12fc27384e10245 0x1e7c0b8431d896a 0x6740b9437982de))) (q (q (w 0x4416b8726872f 0x1b8600880e4875f 0xd341b383b30782 0x5060a0858a8767) (w 0x9f23cfc3f70c59 0x10ca377c6bd0dde 0x7820cfc1fd033e 0x5042c641e1897e)) (q (w 0xc6c071854a8867 0x12d43c784e70f36 0x33c14681190e5e 0xd9c1bd80cd0192) (w 0xd3404b83a50742 0x38c1d7863e81c7 0x163404b8367074a 0xd341bd80c9019a)))) (q (q (q (w 0x10cc04b83b281c7 0x7f2071c14101c6 0x1fca08ec247023a 0x50625584ad0736) (w 0x10ce25f83b38fe2 0x1bda071c0e30b15 0x5b215ec2bd0a3a 0x1af40a5879b822a)) (q (w 0xece0c684ed0766 0x48a3f9c0e30ad1 0x13dc32784dd09d2 0x2cc113860889ef) (w 0x11941098378900b 0x137427781228427 0x100a1e5c3cb0a46 0xe6c27b46fd8dfa))) (q (q (w 0xc7403d83cb08ca 0x13841cd8212863b 0x134c06a42138a46 0x13b426080d48797) (w 0x4fc318872689db 0x18a227bc3af0562 0x48a314c2870556 0x144428b84e509c6)) (q (w 0x12fc10941238522 0xd3414386290986 0xc406884f7075e 0x130c2194213861a) (w 0x114c22882ee8867 0x159c12d84870942 0x9d426342ef874e 0x135c18d8323078a)))))) (q (q (q (q (q (w 0x135a272c18d0382 0x13d2288c2b7027a 0xc8c26382690ed2 0x13940b885110f86) (w 0x5ba318c18d0fd2 0x9ac10a84f9022a 0x1e3c19184c704da 0x18c406884c3097e)) (q (w 0xe841a6837b0062 0x13960e284e48c63 0x132c1eb875b00a9 0xadc1dc878f0a22) (w 0xeca1dcc3a10792 0x9a402a84cb0992 0xc8c1e284c70212 0x13941dc87c30636))) (q (q (w 0xd341bd8031031a 0x13d202ac6310742 0x9b413582150f36 0xc8c1e284c700e2) (w 0x130c25d878f0636 0x18c402a80d1034e 0xc341a6837b0062 0x119202ac285051a)) (q (w 0x38c02a40718472 0x136400180d480ab 0xc8c0d3c78f0a26 0xbbc24a84a70bce) (w 0xaa418682810ae2 0xc721d9c3a10062 0xa1c15582d70426 0xc4186834d0b9e)))) (q (q (q (w 0x5bc10a84c68427 0x1c9c3e180170646 0xc406884f7075e 0xe8418681a6863b) (w 0x48c3c08516834f 0x443ff41238522 0xc6c1e281090246 0xc427281a70ba2)) (q (w 0xc341d08213063a 0x38c02a834d06f6 0x200a02ac34d06ce 0x56c20241238646) (w 0x1254285821c8427 0x34373431d88da 0x26e04d84b68773 0x131e006801302e5))) (q (q (w 0x12da265c4e70a95 0x142e1bd84e58062 0xbfc24b8447095d 0x142e1a6850a895f) (w 0x1446088824703f9 0x7f40b982710ca9 0x145e008801703f6 0x10ca318c09d0fb5)) (q (w 0xd9c288830d0a2e 0x62c13584ae8867 0x1c9c27b83ed0c52 0x130c08c81110aaa) (w 0xc40eb80d10bde 0xd341b3830d06f6 0x12be19184468317 0x67e08c819f0a1d))))) (q (q (q (q (w 0x62e2f781170315 0xfb60eb811107d9 0xa340fd81db0a15 0x13de1a683670232) (w 0x26a1f6c11907d9 0x17442a5409b80f2 0x134426a850509d6 0x4c1d083a501aa)) (q (w 0xc404d87fd001a 0x26e03c834d06f6 0xdec01883a7013d 0xc8c2ec409f869a) (w 0x85409f83a5095a 0x4c263816f0742 0x15404d809f001a 0x1561a6837b01c6))) (q (q (w 0x26e2e885cf0a25 0x27e24c82350955 0x5c43f881b30959 0x148426b82d70d72) (w 0x27c1d283a10f86 0xc8c1558800813f 0x76c0fc809b013e 0xc408b81110a16)) (q (w 0xe941d0836706f6 0x10ca04dc34d09ee 0xc404d81fb03b6 0xc4318834d06f6) (w 0x12ba04dc34d06f6 0x1f1431b84ad0276 0x62c3bc855504ce 0xc407180550136)))) (q (q (q (w 0xf1202ac34d06f6 0x10a41f3409b8636 0x1e425b409f886a 0x8560b382e68317) (w 0x8d61b3830d0e4d 0xa0e14182b30c51 0xb5e017802902dd 0x7f202ac3b500a9)) (q (w 0x12da126c111049a 0x11417142d785ae 0x145427044338566 0x11d41f144af8522) (w 0xf3420e83e289c3 0x1c60ee807089d7 0x13e202ac16300a9 0x20142c7426584ca))) (q (q (w 0x141602a858a89ef 0x1fca285c6cb0ee1 0xbca287c227044a 0x65c13b4517885e) (w 0x13e213bc1f70666 0xf9a2a5c243048e 0x157a2e8c42b086a 0x1cba2ecc57b0216)) (q (w 0x7440c94629812a 0x4ac3de46e7839e 0x4ac2e847278916 0x1cbc37083668eb7) (w 0x1e8a314c34d0c52 0x1b8607283c5007e 0x16742be88050b35 0x1da601886308b37))))))) (q (q (q (q (q (q (w 0x159a335c66b0add 0x5c11a40ab8156 0x1e6e114858e8f03 0x18a608386290f1d) (w 0xc023aec1e30eb9 0xe84185872f0636 0xed406f8095078a 0xf6e21883da8f47)) (q (w 0x1ace0a484ef0d65 0x1f2419183f70366 0xc402a8267095a 0x130a3dec34d06f6) (w 0x1622043c087012a 0x18242c347db8c12 0x1ff63b685968fe7 0x150e2bc85430aed))) (q (q (w 0xace159802905c5 0x1ff62c782850ff9 0x54c31581b902f5 0x4ac393805d0bfe) (w 0x29c11585970012 0x1d6c32247ff816e 0xa0416982850ffe 0x1d6e1a6808106ce)) (q (w 0xc403c86050f1d 0xeec06e83b506f6 0x1ff41b34605869a 0x1d6c282834d0c0a) (w 0xf2c12746058a0a 0xd8c03c838f01f6 0xd341bd803106ea 0x141411580dd076a)))) (q (q (q (w 0x190c1eb827a8797 0xf2425684430cde 0x128c0a3868284f7 0xf24232827b04d2) (w 0xc3406a81a700f6 0x134c27487c30742 0x3ec1e2824f0636 0xd9c18683a1071e)) (q (w 0x1541ba83630796 0xd341bd8031031a 0x141411580dd076a 0x114c28b41478c0a) (w 0xc740de862b0942 0x78c24385ff007a 0x160c2c0800900d6 0x2dc1b38281074e))) (q (q (w 0x51c04080b3014e 0xaa4282822b0c0a 0xf61a683b506f6 0x15bc2bc850f0eb9) (w 0xeec1bd82b10c52 0xf41da8505069a 0x6f61e4828a828f 0x15bc2b3850f0c11)) (q (w 0xd9c04083a70f46 0xf41a683b506f6 0x18aa13dc365049f 0x12da145c25f0c16) (w 0x18fc1d9438f899e 0xc721d9c011051a 0x15c40f182ef0a1e 0xd341bd82a90ade))))) (q (q (q (q (w 0xbbe1b183750722 0xbbc06483b3071d 0x93c140827b0722 0xdd41b1803d028e) (w 0xed41a6837b0062 0xf62c683b50f7a 0xdec31481070135 0x25c3b4409b869a)) (q (w 0xf41a6836706f6 0x4840fd4147876a 0x12dc271824703b6 0xf402a878f0ef6) (w 0xa14143803106ca 0xed41a6837b0776 0x12b2127c0dd028e 0x1dea13dc7f10cde))) (q (q (w 0xc34290827b048e 0xf1213dc031056e 0x12b422e81f904e6 0x1f0c18d8323094e) (w 0xd940c683a104f6 0xc406e82ef861a 0xf41a6837b049e 0x150a127c147076a)) (q (w 0xaa415883a10972 0xa141a6837b0776 0x1dea1c7c30d050e 0xc8c1e284ad04e6) (w 0x26c13d87c30636 0xc4186818d0742 0x51c1c7834d06f6 0x163c1da824f007a)))) (q (q (q (w 0x93e01882ee8137 0x7ec0fc819d0241 0x1e3c0ed84e304f7 0xeec14382850506) (w 0x93c1b283a1069a 0xed41bd80e3028e 0x15404d803d069a 0xf41da87bc807b)) (q (w 0x15635f8568807b 0x26e1a687a306f5 0x1002071c1270879 0x53c0c141478896) (w 0x10ac1f2424f839e 0x96c3394283886a 0x19dc21e819285df 0x6140db862b040e))) (q (q (w 0x18c3ca42078302 0xe3c0958206871f 0x8140f285ea840f 0x946128838f8412) (w 0x81a1d9c1b30951 0x100a103c4070856 0x19b400443cb887e 0xb8c01583fc880f)) (q (w 0x5860db816087fb 0xf2a15cc2b90f31 0x5c1b343cb8552 0x144a21ec1fb046a) (w 0xd9c0018453874a 0x4229443d887a 0xd9c14685568003 0xaa43704453869a)))))) (q (q (q (q (q (w 0x98613082648947 0x7f2132c0470cb9 0x7f225bc6930f02 0x1f2c0a444cf801e) (w 0xfb608b83ec89c7 0x14f2282c24103f9 0xf4c1b3424d849a 0x144e16480088a1f)) (q (w 0xfa228bc15b0011 0x162a29ec29d0262 0x95a2a1c597082e 0x105c2bb42578906) (w 0x8d60ed82348aaf 0x1b1a2f5c0cf0b1d 0x1244250877708ea 0x181622487368bff))) (q (q (w 0x12da314c2670f89 0x6841f244b78192 0x126c25041a1893e 0x19ce09c83ca8c7f) (w 0x11d424e86c70325 0x1a4e20e87288d07 0x152a19cc3390789 0x41b346bf897e)) (q (w 0x17c40fb4001887a 0x17c61f681f6887b 0xc62370c1d909ad 0x10ec14b834700da) (w 0xa5e022817080db 0x107a061c1e30185 0xe243324319891e 0x107e0f1867e868f)))) (q (q (q (w 0xa3a21dc2250eb9 0x8a43cb428f861a 0x19fe1c487c68ccb 0xa0a394c2290f4d) (w 0x122c29e42838906 0x1b1e24886c68a7b 0x1b6a302c4230c09 0x123c383419b8336)) (q (w 0x18c604b86308db7 0x1932103c22b040d 0x74c03941438286 0x74e23c831c80e7) (w 0xa9417682eb049d 0x7940c9836d062a 0x1ccc00381a9026a 0x128423f837107c2))) (q (q (w 0x814243820908f2 0xeba0d4c25b0182 0xd0c039424f805a 0xbae1d3858880e7) (w 0x40e081805101c9 0x1282176c4750941 0x7ea18ac28109c2 0x41c2b34117822e)) (q (w 0xe9c2b3431d8202 0xebe08087188687 0xf862bc80910b11 0x18ac373814d0305) (w 0x1386243876b04a6 0x167a1c7c62b071d 0x150c01e464d8a6a 0x10d409785fe8e0f))))) (q (q (q (q (w 0x1aec01e840b0e0e 0x16922ffc48704b6 0x1cce3c685a3081a 0xf420583150c1d) (w 0x15ac2098578862b 0x10d418a83b50136 0xf412d85ff0e66 0x41c251409b890e)) (q (w 0x161a251c3b50c6a 0xf41d3857d082e 0x7fc34184a08bff 0x12441e686930efe) (w 0x1622399c435090e 0x1ccc1d3857d0826 0x8cc205809b0bfe 0x15aa04dc03d0462))) (q (q (w 0x155e32684a30aae 0xa042ab84350629 0x26c04082010c1e 0x8cc243803d069a) (w 0x26e1b183750722 0x106c39187330b45 0x102c04d82d3082a 0x26e1188233007a)) (q (w 0x18c4100c2730c95 0xc8c1e284a7095a 0xed431a80310636 0xe843e14557869a) (w 0x155c2d1c031074a 0x12b22ffc34d0c6a 0xed431a87c90ce6 0x200c19186588c97)))) (q (q (q (w 0x12541a683b50c6a 0x6560ca81a50942 0xfbc04d8227093e 0x10d424183cd0d26) (w 0x193601e840b0e0e 0xa8a339c4830941 0x5dc22b82a385d2 0x112c0a383ff02b2)) (q (w 0x1cb4236849d0326 0x1934116877f03fe 0xf3434983e3004a 0x120c01e840b06c6) (w 0x16ba012c707086a 0xf439182d30bfe 0x1174318800082b3 0xc41f887a5094e))) (q (q (w 0xd341da86350aae 0x104c3008001807a 0x26c108822702b2 0x1c8c169870707a2) (w 0x1cb20acc03d004a 0x16242f3825b092a 0x5de1da83a70b72 0x104c1f887df0c01)) (q (w 0xd341da863502ee 0x56411681ef007a 0x9604d8707004a 0x1cb204dc2670c95) (w 0x12443bf862b0d06 0x6520acc3cd0d8e 0x10d4241869307de 0x96c09141958e0e))))))))) (q (q (q (q (q (q (q (q (w 0xe9401885810f86 0x18d404d83a70742 0xfbc01e840b076a 0x106c2ce4123869a) (w 0x10d4241809b0246 0xf4205870702b2 0xf340ca849f069a 0x10d4241803d0816)) (q (w 0xfc42d141238e0e 0x8720cac03d0646 0x1cb2174c46f08fa 0xba41f2849f034a) (w 0x168e21a848303a6 0x99c2dc84130b39 0x654256825f0b46 0xb4c38380250816))) (q (q (w 0x48c1da86350e46 0xc520cac34d007a 0x11bc34580810406 0x94205809f07c6) (w 0x1c8c38384350906 0x168e0ca803d0246 0x96c3ed84130af9 0xa04307872d0102)) (q (w 0x1c1c01281d30b46 0xf409183b5074e 0x1f7c2ce4025832a 0x940bb841307e2) (w 0x48c1da8635032a 0x96383803d069a 0xf3434981a5093d 0xd3404d85fe8247)))) (q (q (q (w 0x16ba0bbc03d0816 0xf20cac5ad081a 0x97c25641a58e2a 0x100c23e843f0446) (w 0x124431a82a9080a 0xfbc0bb449f876a 0x169a0bbc03d082a 0x26c2db45a38136)) (q (w 0x102c1a685a302ee 0x55424f4177807a 0xf4205834d02ee 0xfcc31c4177804a) (w 0x173420880010c6a 0x6540d2803d069a 0x18d2000c03d02ee 0x12da0bbc09b09ca))) (q (q (w 0x394120802905ba 0x25c083860f062a 0x120c1e8803d069a 0xd9c16a81a6832b) (w 0x18d42ab80310c62 0xf4401e834d032a 0x7f408785d0832b 0xc541b382410502)) (q (w 0x10d42418025069a 0x69e1f8837a834b 0x12b41f981b30f55 0x65401882670c72) (w 0xf41a683b50c6a 0x22c04e802502c6 0x16340008435034a 0x1dbc05982508003))))) (q (q (q (q (w 0x656243838e8167 0x6962bb840d0af1 0x946000843b0049 0xa0432284a30add) (w 0xdd41c8860f0136 0xf4205834d06c6 0x160403580b285ab 0xd34307809b0c8a)) (q (w 0x8ac1d3803d0816 0x4243802505aa 0x14342b740b384a2 0xf4205834d0136) (w 0x1ac04d866885ab 0xb5411581950ede 0x9401e840b069a 0x65216ac0810002))) (q (q (w 0x2ca18ac06b0ede 0x114a059c25105aa 0x18d41e2824f0636 0x183c06483a501ca) (w 0x93e1da834d020e 0x2014175840d0b0d 0xf41d3824f034a 0x24420687f2849f)) (q (w 0x24604081a507c2 0x244033810d0f39 0x93c040860909c2 0x102c1b18375044a) (w 0xf40598001004a 0x18d41f985988123 0x2443d682670f92 0xf41a680b3076a)))) (q (q (q (w 0x89433e87268123 0x19ac06783428167 0x2cc396825b0c1e 0x174423784750502) (w 0x244103812b0506 0x1702000c001004a 0x1732012c415081a 0x9601285bf0822)) (q (w 0x2460c482430665 0x88425386e30c49 0x6263f486588167 0x14e2127c1db03f5) (w 0x47608e81fd023e 0x14843be839906f5 0x946066811f8a3a 0x16aa141c02b0295))) (q (q (w 0x164a056c0ad06ba 0x5ac0fe42d58002 0xed40e942eb84fe 0xb6c3f384b883a7) (w 0x1af2199c04b066e 0x1fc413e434d8486 0x12fc175854b0382 0x124064858d0a22)) (q (w 0x41c2c580cd01ca 0x6e40c942eb8ad2 0x116c1a980b28373 0x41c1da830b093e) (w 0x18ca059c15507de 0xbaa1c7c3cd025a 0x11cc11140b38166 0x884253825f087e)))))) (q (q (q (q (q (w 0x12441da849f08b6 0xe4612286ec8447 0x163c17584250165 0x109411140b38ad2) (w 0x7640fc42eb82aa 0x2ce06780b28733 0x91c0fe819704fd 0x2ce059856887c3)) (q (w 0xfce1da82210c95 0x12ea229c7170c71 0xcb41834473809a 0x192414f84050802) (w 0x11dc24e849b06e2 0x10841e6848508da 0xa7e14f8306865b 0x9e2202c1550445))) (q (q (w 0x1f9c3c1446d820e 0x1cbc28f853f0efa 0x163a24dc2d3019a 0x9a4292449d85d6) (w 0xd4c24fc7a50c22 0x502251c3370972 0x1cbc10e830b04be 0x11fc1a5863501be)) (q (w 0x2041ba83930b56 0x14ca23fc3b50126 0x10c421a85970a86 0x74c14784a10b16) (w 0x15ec12a8085019a 0xb4c211822302ae 0x1244242808f08fe 0xacc24f86d882af)))) (q (q (q (w 0x106c19b82810696 0xe4c2d8836b06da 0x214049808106ea 0x41c1da830b078a) (w 0x167408383c50936 0xfbc000848502ae 0x12741da8093011e 0x74e1da84a282af)) (q (w 0x127411981570b25 0x132a059c0b30002 0x2cc2c64157896a 0x7d40b940b3819e) (w 0x1a140e983c483eb 0x9560498085076a 0x9fc13c82630d79 0x7dc08884f4851f))) (q (q (w 0x13d427484528567 0x1abc0b281488863 0x28412480f503ee 0x12c425a84cd09ce) (w 0x3d631c826703ae 0x28625884cd0141 0x10120b2c0b30ad1 0xe8c36a4453884e)) (q (w 0x18d223fc30b078a 0x88425681390796 0xf2e13383b50c3a 0x4ee136813b0c6d) (w 0x884256840906f5 0x7dc00980f48813 0x1a4a07ac1d70c2e 0x2a41b6449b8906))))) (q (q (q (q (w 0x12141ad8368893b 0x10d420e8122893f 0x128e09f865a8247 0x1ad225bc38d0bc5) (w 0x70413e44cb8722 0x132e37484ca8383 0x13361d185210ddd 0xd4c24b85cf0cb1)) (q (w 0x1436080857a89cb 0x13361e287850999 0x12d4278804d0fd1 0xeec0d984470a9a) (w 0x34c11084ad0f92 0x634251826701a2 0x14961c8827e8947 0xdb4075835d065d))) (q (q (w 0x14b402384c2865f 0x39406480cd0602 0xf1418583a3011e 0xa6c197435d876a) (w 0xa6c328432f871a 0x6cc19182bc8a67 0x195410b863507ee 0x99c0698221095a)) (q (w 0x7cc36842bd876a 0x47613f811d0336 0x1e820c5c4c70315 0x66e29684d70496) (w 0x1243f441f38f0a 0x159a29fc23b03c2 0x14ce2bf85810a66 0xf1418583a303e5)))) (q (q (q (w 0x7020f9c3b5031a 0x9ac2f841c184d2 0x15360eb80d301a2 0x7dc06980bd07d9) (w 0x2f60eb80d10a9a 0x76c06f801505ad 0xf6408c87e103fa 0xe341b44015817a)) (q (w 0x139419f40bd8532 0x1fc43c2852b0a42 0x72413c83c50616 0x37e1da827f038a) (w 0xb5e199869b0971 0x7cc13486b90fa5 0xf143c282d703e7 0x168416bc3a30616))) (q (q (w 0x3da19fc10106ea 0x2e04680e50016 0xbf207bc33f0ad5 0x14ac25f85cf04ca) (w 0x41c123854b0cb2 0x3243088269092e 0x7407c426586a6 0x1ebc1d5401d803e)) (q (w 0x3e6024869a803f 0x17521ecc0490cb9 0x1e141e243ed856e 0x89c248868a8973) (w 0x13360c684cc89cb 0x162c295c1010616 0x5cc015818a8a9b 0xae08c819f0c5a))))))) (q (q (q (q (q (q (w 0x15340cfc001003d 0x5b427782828aaf 0x111c08a87e90aaa 0x782141c5e70cb2) (w 0x11940b6807b0236 0x5414183c907ee 0xdec018827504e6 0x62200ac2690bce)) (q (w 0x47a08dc5cf05b6 0x37c2a582710f3e 0x6261e28269082e 0x720f0c5330b05) (w 0x13dc0f0401d865e 0xf1408d81890b1a 0x18443d285e7002a 0xdec018818d092e))) (q (q (w 0x162c20b855706a6 0x1962141c54d01ba 0xf5408a84590792 0x45618786d7061a) (w 0xa0e2c584170506 0x128c347802b0b09 0xbec06e84170556 0x163412d801c87ab)) (q (w 0xaf4015858503c2 0x14c42a486bd07aa 0x121400083ab0a76 0xbec06e858b082e) (w 0x12e407d818d05fe 0x18d200ec2830a9a 0x7418d831f0bc2 0xdd43af401d8506)))) (q (q (q (w 0x14aa00ec01d0057 0x7862c583750ebe 0x63400a419f833e 0x561cd84a70956) (w 0xa0e1a98417078a 0x46a18dc01d0ad1 0x1bda08dc37b082e 0x14fc23283c904a2)) (q (w 0x18443d281c10312 0x33c064811b031a 0xc420b839b0636 0x67c141835306f6) (w 0x67c1a980150b16 0x12e400ac58b082e 0x30412d85088237 0x11041f64189890a))) (q (q (w 0x159c0c481650af2 0x5408d80fb020e 0x78400e858b082e 0x5417d8114802b) (w 0x561da858b082e 0x7608083b50999 0x456080824901bd 0x66a00ac0150b2d)) (q (w 0x72413e826304d2 0xed41d183c50a5a 0xed425c411b820e 0x131c0e286588313) (w 0x62433081d30b9e 0xed40648107078a 0x62413280de8337 0x67e1da80cd020e))))) (q (q (q (q (w 0x72612581c504fd 0x74e1da81010615 0x684401843f08ad 0x10d420e83cd0246) (w 0x68631784a68247 0x1f0a141c45b0442 0xa0a17dc37b0062 0x1a3a18dc5210aa6)) (q (w 0x2d4197431f86ee 0xf560878692865f 0x173c158845f0a15 0x1d34214873c87db) (w 0x128e14c829b017a 0x179c09181ef0b35 0xe5c13f44c78b4a 0xb6c2638659038a))) (q (q (w 0xd4c1cd837b0b9e 0x121400083370f62 0xcd418581e1002a 0x7c42324397878a) (w 0x9c41fb83f502da 0x16a409180df0b82 0x18443d2880506f6 0x1ec42d883530736)) (q (w 0x167c2c18189057a 0xf141858335072e 0x78400a84850002 0x121425183750ebe) (w 0x7407b40df802a 0x761da80df0616 0x3de20e815b0805 0xc2c00084b9003d)))) (q (q (q (w 0x15bc07b80088247 0x2b432f8579087e 0x159c2e787a50bce 0x66a07bc3530ae2) (w 0x11dc39f419b8616 0x16a40f0c25b0d56 0x3dc0cd8583033e 0x10d41e283750726)) (q (w 0xd4c1bd82a90736 0x7f42b640f78246 0x204120820301ca 0x11d4233803f0942) (w 0x27c1f182f3021e 0xaa407b82990852 0x10d4091835306f6 0x162c1e28335090a))) (q (q (w 0xed400e80df002a 0xd5402284b0803b 0x14dc1bd82e50022 0x7c1d582ab0f66) (w 0x1dc28b822281bf 0xf8c0bb85810542 0x10741e683770136 0xc7a07bc2b10b12)) (q (w 0x88a091c0b5090a 0x1dc2c786e502b6 0x1a4c0bb809b07c6 0x48c2cc841d079a) (w 0xb9c158804d01ee 0x406f830d05c2 0x740838101090a 0x26e00a84350b16)))))) (q (q (q (q (q (w 0xb6c2c483d502e5 0x1b2c06a40df8562 0x117c1aa82830bce 0x1af406f837b08b6) (w 0x166206fc553031a 0x1af40b9810f0d26 0x121415882db031a 0x11cc1714123886a)) (q (w 0xd541b882810866 0x2d4091837b0696 0x141c32784d501be 0x26c19b833b0a42) (w 0x740838101090a 0x26e00a84350b16 0x13413a811302e5 0x41c07b84ab0cb2))) (q (q (w 0x173c1bd82ff0202 0x20142a8404d86a6 0x5b408786930b72 0x14442aa84ef0296) (w 0x9a413a818b088e 0x12ac25385e70cb2 0x10d40838485009a 0xdec01885cf05fe)) (q (w 0x5404d849706a6 0x1362c8858b003a 0x12dc02f8073060d 0x11ec00481330aba) (w 0xf8c05d80b9016a 0x10a404f874b093e 0x13414c838d06de 0x40400a8485086a)))) (q (q (q (w 0x1f02026c01d0212 0x1343ba40738532 0x16c200ec02b003a 0xaf42f985a909ca) (w 0x13620d8723022a 0x26e00a84850945 0x404d804d0b05 0x742c5841b090a)) (q (w 0x26e20d8590809b 0x13405a80730b16 0x15f2026c01d002a 0x1ce026856b067e) (w 0x37e0e981890235 0x162207bc5710b06 0xf8c1e6857901be 0x104c20580f70532))) (q (q (w 0x1214039831d0836 0x5421a804d003a 0xe4c0f0816480e7 0x4ca06fc3750e46) (w 0x1cfc05f80c104ba 0x27c1f1847508ce 0x10d403980df0532 0x742058015090a)) (q (w 0xbac2cc4015809a 0x6cc218401d8b1e 0x18e41338247095a 0xc6a026c18d01ea) (w 0xeec359407386a6 0x88406981b30b9e 0x58c13387c9095a 0x13b205fc2bd002a))))) (q (q (q (q (w 0x173c1f6802f06aa 0x149c3c140df8ce2 0x173c1f6835309ce 0x8a405a80e881eb) (w 0x1dcc2c7857b00ce 0x193a07bc10101f6 0x116c1a984e90fca 0x72089c5cf07da)) (q (w 0x37400a816301be 0x6bc0e340df817e 0xe8c124854504f2 0x152c38982fc822b) (w 0x135426084f10a52 0xfd432c411b89a2 0x1e403d83e108ca 0x9a4018811b01aa))) (q (q (w 0x125c30887a506f6 0x63408a801f06a6 0xc2c1e284b901ba 0x45605d84e081ab) (w 0x16bc15483c90a15 0x1ac217845305ee 0x16b42d485d70b4e 0x71c292411b82c6)) (q (w 0x46c05d81950356 0xe8c327852109d2 0xf1419a830b0972 0x3540c681630c02) (w 0x5405f80df0002 0x97c30585808237 0x163430881a9032a 0x180408d8585003e)))) (q (q (q (w 0x425c830b01aa 0x37c05f801502c6 0x1644197857a817f 0x2fc06ac0fb0202) (w 0xbe205fc48501be 0xa641c6806b085a 0xf1419a85910237 0x35400a80bf01be)) (q (w 0x16c205fc48501be 0x3562d485f30eda 0x37e07d838d0ecd 0x163205fc02b017d) (w 0x1e6c06f41238352 0x2fc2b440df8b22 0xbca0a5c0cf0267 0x6a20adc42d0532))) (q (q (w 0x52c2c74173844a 0x173c1c180f482ef 0x14b402382b881eb 0xadc04783a301ca) (w 0xe0c19287b08317 0x115a0cac45f06a6 0x11940df811d0d86 0x9a421f83f504fe)) (q (w 0x18443d2826506f6 0xd743d883530736 0x16c40c4818d085e 0x3d406683350616) (w 0x66e0b18001078a 0x16fc215843508ad 0x9fc23281bf023a 0x994134843f07ea)))))))) (q (q (q (q (q (q (q (w 0xcd40c686110f4a 0x1ec41cd8377019a 0xf1418580c90316 0x11920cfc001056e) (w 0x9941e48269023a 0xf142cb818d0c22 0x1d8208ec39b0616 0xf8c0bc817508de)) (q (w 0x10d414c815b07ce 0x12140cf842f023a 0xaa4066819b066a 0x3240c587b106ee) (w 0x540b1814b01ea 0xadc09983c50616 0x40ca837b0002 0x3d609983c50616))) (q (q (w 0x14bc1eb87a105f9 0x47623284f30476 0x39207ac0f50b19 0xc2c1e2833304aa) (w 0x184431787a482b7 0xd742a987b102eb 0x16bc0c4815b04a2 0x41e2830b01ea)) (q (w 0xac05f81650266 0xfd408e85b68057 0x1e94306837b04d2 0x96c1a9839b0c22) (w 0x16c42c087b10182 0x6240c6811303e6 0x32418583c50296 0x540b1802b03de)))) (q (q (q (w 0x11b205fc1330002 0x30611282410516 0x114422a86870305 0x1a0407284a1007e) (w 0x191c04080af024a 0x89406180c10ed6 0x4cc00a80bf090a 0x2be1ba875f0056)) (q (w 0x4cc21d82d70b11 0xac0bb8173015e 0x41c1ba875f002a 0x5942bc402b8266) (w 0xa6428982f4815f 0xe3c1c6806b06de 0x3062068596817f 0x10441f782bd0f59))) (q (q (w 0x46c15e85b08187 0xed400a83c5066a 0x30e01584110186 0x104406182bd0add) (w 0xb4c15e40c38056 0xf2a07ac5b9004a 0x44e015840b03ae 0xc1c004835b0939)) (q (w 0xa6c14a82c90586 0xf1419a82f905ee 0x19a41da838d00d6 0x5424280f50226) (w 0x30c057802b0816 0xf1416c85fc81eb 0x16e41da82bd04ce 0x904196873e8227))))) (q (q (q (q (w 0x75c2f781f70102 0xac20583cd01c6 0x1cc1bd40e3802a 0x6241e2830b05b2) (w 0x43c07185b1076a 0x10d408980bf0d26 0x102c00a848501ea 0x1ce06180af0056)) (q (w 0x16bc057c26707e5 0xac20580730b4e 0xfc431a40738186 0xd7400f83530f4a) (w 0x41da81890616 0x7e015841100e6 0x1cc00f80cf0b4d 0x7c06785b8803f))) (q (q (w 0x7e03980dd0166 0x4ac2b88299013d 0x103400a8597040e 0x33c039c02b0822) (w 0xa642e840b3803e 0x2cc3d685b10256 0xac00a83ef0822 0x2ec18a40b3803e)) (q (w 0x102c05740bf8456 0xac08980af8056 0x2fc33440c38166 0x30c2b785b9040e) (w 0x2cc00f802b002a 0x5d417d401f8bd6 0x33408f85530506 0xed420a83c50616)))) (q (q (q (w 0xe416840b38312 0x1ac1a4807505ee 0x940d28565071a 0x34402640398816) (w 0x42d783b501a6 0xaf2026c01502c6 0x7c083804d0822 0x104406f404d8056)) (q (w 0x1d608385b90ade 0x13403982070af1 0x541ba803900ea 0x42408380fb0056) (w 0x2bc2c7401f803e 0x69c3d2401f803e 0x74409b403986a6 0x2a400487290cca))) (q (q (w 0xe34205829b01de 0xac012822900d6 0x1ac08a8015003e 0x7c20580150452) (w 0x2ca026c02b004a 0x6940838597081a 0x190a026c02b009a 0x9fc35c818d0072)) (q (w 0x7420880d50492 0x761da81010312 0xc2c16c87e70f61 0x1ce1da8189078a) (w 0x844015800101ee 0x742c8801f002a 0x7c02682110002 0x16a200ec02b002a)))))) (q (q (q (q (q (w 0x10f203ac5af0822 0x1fc422b8197087e 0x9e42908335037e 0x6241e2830b04fe) (w 0xed408082490746 0x1ec401c85c08153 0x6241e2830b00e6 0x10442b84039876a)) (q (w 0xe408380738af2 0x403a801d0152 0x13421a802b0816 0x12840408504803b) (w 0xe623a848508ce 0x27c1f1810f0b1a 0x102c242801d0532 0x7602684350056))) (q (q (w 0x18ac373814d02f9 0x894095872704a6 0x102c00a804d003a 0x101200ec01f0056) (w 0x7c00e802b0816 0x133c0724015802a 0x7e05c873c803b 0x242015c04b0511)) (q (w 0x1e4050404d83b2 0x1e636081ca80eb 0x24624c826b0955 0x1fda050c2cf0431) (w 0x104c1fc40a980ca 0x2ce224868c815f 0xda205cc00f02d9 0xf1200fc36b003e)))) (q (q (q (w 0xec0ae40bf8212 0x1b4a01dc40107fe 0x392061c285081e 0x1c1417240cf812e) (w 0x34e00a859281a3 0xc4c18340d58002 0x10a415340df864e 0x3d617880e385ee)) (q (w 0xdf41c0839d0779 0xd840f5807e81ef 0x16d400085b280ff 0x45621a849a8227) (w 0x124c1a3871f0701 0xb8208dc38906b2 0x1a7208ec711055a 0x47e0eb808b013a))) (q (q (w 0x1a42099c08b0ff5 0xcc1fc414b84d6 0xeb43c3403387f6 0x576084866682b7) (w 0xbe2059c2cb0165 0x106c3ec416d8682 0x5d6184829282e7 0x5de25683c104f9)) (q (w 0x2ca0bcc2cd0f15 0x10c25d40b3891e 0x122415241898096 0x6561b5836d0317) (w 0x1ce423b844f0941 0xbd20cdc46908f6 0xc0c182419f8dca 0x2ce20e80b2834b))))) (q (q (q (q (w 0xb820d0c1a10955 0xedc19b84a70646 0x6a6083827e834f 0xb84173802d057d) (w 0x71e166873a8357 0x87a0e9c1070e31 0xdfa0ecc49303d6 0x66413e41e1891e)) (q (w 0x7c61d8847e83d7 0x18f20f9c2670e85 0x67a103c6cd0d4e 0x67e1c58753058a) (w 0x68e11e81a30371 0x3c2f741b982f6 0xb8a110c65d0126 0x84a111c0530836))) (q (q (w 0x1202109c491059a 0x10740ac423b86be 0x4bc12c820c82b3 0x7a4303420d8916) (w 0x2a61c680a8847b 0x94621a84290ff1 0x93a05ec4890179 0x122400f424f810a)) (q (w 0x81e2068206803f 0x16e2060c0c10b31 0xea12ac5b10822 0xee22b8401036e) (w 0x16220dbc4130b31 0x171212cc5830822 0xa8c01d425d8002 0x123c1ff81310256)))) (q (q (q (w 0x10742758693079a 0x542e3403b8916 0x124c2dc41318002 0xb940ba82e284cb) (w 0x9ae1c5870882eb 0xb92138c2c50fa1 0xe2c3ac42758646 0xa260f186148507)) (q (w 0x3f407c86a90995 0xa5602381ca8517 0x12fc35684fd01ca 0x186c3578391097a) (w 0x91412580cb018e 0x1afa122c10703a6 0xa2c122424b8442 0x15543df42458196))) (q (q (w 0x1fac2a3814909de 0x6643528239046e 0x186c35780cb0496 0x41c0e98267018e) (w 0xc3c1a74149848a 0x1224349424b8fc6 0xa8e23584a08517 0xaae20986f90fa9)) (q (w 0x12a2158c32107f1 0xade133813f0e02 0x6820f8c68503e1 0x10743bf42b9892e) (w 0x23434b42bd879a 0x14c07f81f10cc2 0x3fe00a825c811b 0x1b720f8c0350431))))))) (q (q (q (q (q (q (w 0xb542ca425d8912 0xb0e09885ca857f 0x33a07fc0ff0b91 0xa3a067c053020e) (w 0x1632147c1c10a96 0x25c2c94005800a 0x18ec01781568593 0x21404980530832)) (q (w 0x55e08c805301ca 0xb2e22482cb0805 0x7ec168c02f023d 0xb560eb82670c72) (w 0xb460eb82d1042d 0xb5e31c81390db5 0x163216cc35b06d9 0xb043ab40218042))) (q (q (w 0xe3414c801e8583 0x79e0f3858c803f 0x6bc1f086e103f1 0xf8216dc27904fe) (w 0x1632175c0fd011e 0x82c2c64125824a 0x83e107858c8417 0x1632104c2090b19)) (q (w 0x8142c640bb8176 0x3160f780c4840b 0x1632053c0a70b19 0x121c2c640b7816e) (w 0xbee246858c85f3 0x163217ec48b0b19 0x4a42c6422b8456 0x896112858c8253)))) (q (q (q (w 0x1632113c2270b19 0x7942c641e383c6 0x94e129858c83cb 0x1632095c12b0b19) (w 0x7bc119412f825e 0x8be0f7822e8467 0x4da116c1ef0459 0x7fc2c6413783de)) (q (w 0x80e101858c83ff 0x163212dc25b0b19 0x18ac2c642ff8c8e 0x6ee0dd858c8607) (w 0x1632182c6770b19 0x15642c643078cf2 0x28e051858c8613 0x1632186c6bb0b19))) (q (q (w 0x1ac42c6430f8bee 0xc563a6858c8627 0x163218dc74f0b19 0x1d8c2c6431f86e6) (w 0xc9e2fd858c8643 0x1632196c7bb0b19 0x20142c6432f883e 0xcfe345858c8667)) (q (w 0x1632055c0ab0b19 0x1c9c2c643418876 0xbbe177858c8697 0x5921a7c53d0b19) (w 0x5642c6416583de 0x836106858c82b3 0x163201dc03b0b19 0xaf42c642898512))))) (q (q (q (q (w 0x7e0f7801e857b 0x7be14686130f21 0xa361b384630ca5 0x45a007c011001e) (w 0x89c10740118126 0x1d540e487f0822f 0x12107c1010a42 0x91c3f7435382b2)) (q (w 0x5b2026c04d04ee 0x17b4104416d8852 0x6d431b427784b6 0x79c10441b58366) (w 0xc40ef80d68413 0x4fc20986c90c3a 0x99c27a864109a6 0x23620d808c8063))) (q (q (w 0xdbc2e9838d0a81 0x7e214801e86ab 0x10b42ee80df05e9 0x11ec1c682990912) (w 0xd541b785d306b6 0x7e05e8315003e 0x176a01cc10f0071 0x2f621482990912)) (q (w 0x2f41ee82990071 0x176a01cc299013e 0xa64214848908ce 0xf8c10182ec817b) (w 0xa642448435013e 0xe605e80390852 0x2fa016c02d0985 0x90c1cc40bd867a)))) (q (q (q (w 0x37e0cb85e8817f 0xa3201dc1590075 0xf8c1f28281021e 0x25c1684203812e) (w 0x7ae0f58278851b 0x13c422c85190065 0x1fd2019c6910952 0x18da14cc6b7035a)) (q (w 0x1abc1c842d1805e 0x27604e81ee862b 0x125422c871b0941 0xa5e20d829683df) (w 0x9b613683b30c6d 0xd561ec84bf051d 0x162a0dcc1b90435 0x34016435b8696))) (q (q (w 0x12ca006c2e705c2 0x195c2d9402d818e 0xd763c9835485cf 0x15e06d800300ad) (w 0xb020c2c1850b15 0x4ac2c540e381c6 0x14d433d86748257 0x243a9859886db)) (q (w 0xdce3a9800886df 0x79e05381e70415 0x822105c5f90c05 0x1742c54209814e) (w 0x16dc00f85b080bb 0x6060c0858a86ef 0x9fc13181c509f5 0xdee0e087cd04f2)))))) (q (q (q (q (q (w 0x9e417581af0a71 0x924072827f0052 0x4c03a41af811e 0xc0c0a681b88027) (w 0xbe418480210032 0x66094822503c6 0x1662010c3330a19 0x162c209854302b2)) (q (w 0x86010877480eb 0x1e3a0dcc0390b21 0x11343bb4087810e 0x5cc19a81bf08ae) (w 0xa7c39285910fda 0x164c05180390502 0x128424a87e5010e 0x18fc186810f0f26))) (q (q (w 0x2042c582f904b6 0x37406a8595086a 0x88c1e383ea810f 0x1a7c15a86cb0f26) (w 0x20c2c980390b22 0x21c2bd805501f2 0xd4c21a820d0b32 0x78c1088081000a)) (q (w 0x35417c80dd0042 0xbca02ac0750b16 0x18fc03682810d8a 0xe9c2bd836704b6) (w 0xd24214807d0b26 0x164434f855f0072 0xfc0208049009e 0x1421a80e50cc2)))) (q (q (q (w 0x15406a859505f2 0x10601082110b16 0x4941e781ed0325 0xd0418182ff0696) (w 0x6400483610376 0x124c02082250bea 0x78c17c80d50b2a 0x16d400a81128033)) (q (w 0x12612580c28083 0x13e242808106e1 0x18202ac42f0b15 0xe2c16040618216) (w 0x1d617c827680db 0xa62041c29d02d9 0x25400740878362 0x25604b811e801f))) (q (q (w 0x162a051c1d10b15 0x10ac2c540c3824a 0x42e210858a81f3 0x162a089c4250b15) (w 0x7542c5411f884e 0x5b60e7858a824b 0x162a0b9c1cd0b15 0x1ac2c5406780ce)) (q (w 0x18e031858a80d7 0x162a02cc0590b15 0x8a42c541298252 0x736112858a8363) (w 0x162a0a6c14d0b15 0x5442c5414f829e 0x5560aa858a82a3 0x162a093c1270b15))))) (q (q (q (q (w 0x54c2c5412d825a 0x73e115858a82a7 0x162a0bec17d0b15 0x60c2c5417b82f6) (w 0x5fe0bf858a8307 0x4d20afc16302bd 0x58c118413582c6 0x7560b1823283a3)) (q (w 0xfa20b1c1630459 0x7b607c82fd0256 0x5fa03cc6b700f1 0x83609281550226) (w 0x6c403181d90011 0x896231823483b3 0x8a624981b1043d 0x23c124801d035d))) (q (q (w 0x5b40c9401d81fa 0xc090408f8146 0x130425e80d709ba 0x7ec2a58243048e) (w 0x85c146814503f2 0x54c38e400383ae 0xe2c0778621058e 0x15ca051c1b100d6)) (q (w 0x59416140fd802a 0x11f4204412186ea 0x55410c821f04be 0x54c10c41458922) (w 0x1cac3a080a0835f 0x57a050c49306b2 0x18c3fb415f8bca 0x85e390872a83f7)))) (q (q (q (w 0x42c1e6812d0c65 0x62e0c5836a825b 0x6c42ef815508e1 0x60c0f4808e8457) (w 0xaaa047c1b10452 0xcac16742298fae 0x2dc0948204845b 0x85e1ac82168253)) (q (w 0xcfa118c15503b1 0x1862119c2fb044e 0x8d607680f100ba 0x5860c281610301) (w 0x86410f823d0305 0x86609583208307 0x71435e82610dfd 0x60e0c18180843f))) (q (q (w 0x86e10d81a302f9 0xd40c980c30309 0x8b43db423d829e 0x39c0ec80090322) (w 0x51a073c05d00c6 0xea0a3c11302a2 0x4ac1f3403b886a 0x8f40be415181f2)) (q (w 0x49c21b828a8323 0x766053833e824f 0x5ee0a9805902f5 0x8b60e681530511) (w 0xa1404e811d0091 0x75c38780030792 0x49851a 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,712789),(1,17115838899642535749075121038485159960),(2,1026867997530464281),(5,2213753419977885687813),(6,123616502338691271628070930),(7,382835107062423557),(8,238718270792998917),(9,3099219652964190953478),(10,1744983),(12,12281348121),(13,972885833756647557),(14,3557007385),(15,125908377215129),(16,12281348129),(18,126459139653737),(21,3837377671030823395333),(22,213858702794756),(24,2251560415268286054986517982814232),(25,2231322579062868152109113465487404),(28,15369674953),(29,8781690636508180676660),(30,6980034645),(32,14362787894),(36,141574580194053829378533496272954817970182),(38,16949685340738627529944577614423408646),(39,117112082825237),(42,15638011944),(43,5639163528150468754719995211096070),(44,79723788034088),(45,8560262138234951311495),(46,84121834545192),(48,828748653367795845),(49,84121834528808),(51,84122371432488),(53,110511187370024),(54,7933032307332046069895),(56,441397847553171511),(57,1035937875659399192),(58,828760198508388404),(60,4501266789704506081296),(63,968374535534575763),(65,8449590689238487203973),(67,57181517258799),(70,328793012119511065),(71,70125630461850188782829608),(72,6308716599),(74,25995041347460474903633926),(77,13422633001),(79,125907571867812),(80,569517707998593444808683356343),(81,7933005275836059951144),(83,84122639949876),(84,959377233897791621),(85,5608481308422950846488),(86,118761551274131),(87,495452590436827177),(89,127008962699471),(91,84122639835188),(92,3837138962656239099909),(93,117108257234996),(94,6308831249),(95,3959857172),(96,15436906601),(97,95118829191208),(98,7822122130718134927413),(103,382846104058011673),(104,609133602644441471966394261512),(105,712788),(106,87),(111,270246217769164845),(113,2408773159505620448431105152438176864378347652),(115,569517405213601089508321861672),(122,534854177714488233604045406340),(123,1108004270019035334),(124,15638241320),(126,83568722870296),(127,15302574180),(129,40133852299281),(130,51681945657361),(133,128108608659496),(137,15638257704),(138,15504023716),(139,1107989974219956276),(141,69521167687169556727668870),(142,3837386691974577856580),(143,128108608430120),(144,83569729527861),(145,117110337675316),(146,11879456808),(147,1040457422299570216),(148,6936804518167793008680),(149,125905154768936),(150,1040457422299242536),(151,125905692565556),(152,15435874391),(153,1787975784867209222),(154,1026915284114505769),(155,1026915284114505781),(157,30240126918697),(160,1837520330114523198),(161,468430989786751023),(162,8523224524996871905320),(163,1108012517094187048),(164,56078784331801),(165,7382458423),(166,100617059360808),(167,96218475716648),(168,1062975419294580776),(169,100616522227752),(170,127005875298344),(171,252570296084630703747365077017),(172,127008962437172),(173,14966988832),(174,4026867729),(175,569519521424225362647801192489),(176,574473698252265853157117050920),(177,101717039816745),(178,127003794268213),(182,11879702568),(185,97318524297256),(186,802216581217963555740656402436),(187,7382482992),(188,8523368657785120546951),(189,55617340003327623834951720),(190,8560118009300832780328),(191,8560081975006121230376),(192,8560118003803140194344),(193,74357498024312843367677992),(194,8560118009300698333224),(195,8188182583),(196,1787969185918369801),(197,74054676404214763715985540),(198,770107),(199,1564845),(200,574460400068223070638363279400),(202,65289853518033461059944580),(205,8560329699926816137404),(207,574474001627504458328219648134),(208,1648384540672770126),(209,12819341489),(210,1827021),(211,549496334446043204),(212,4026925081),(213,807168341448901064183173947460),(215,855785096552177704),(216,101717107744808),(218,61026586763311),(219,15435898921),(220,15369674824),(221,1107986675685253172),(222,468430992874053709),(224,3154452512),(227,1040450275608510599),(228,24741763350557),(230,101717106917416),(231,101715093651496),(232,101717040627753),(233,4026982425),(234,101715026550825),(236,74357940746170611524591668),(240,1040453574210543826),(241,12282388532),(242,12550823988),(243,9002839860471919697972),(245,4161118240),(246,1031448572635545640),(247,9002857852327152099396),(248,855785096552194183),(249,3691323409),(250,31434026881047496004640776),(253,7969952807728494714920),(255,103916265316404),(256,553977392339886100),(257,604186074354943536038498705433),(258,846777896022474804),(259,31133566358615309953417220),(260,9002857885865545457716),(261,4706083593995028985776418560475268),(262,8523220010955307024424),(263,3320765255824122912797),(265,8560329705974398378119),(266,31435023117832311015792677),(267,74357424381469331946012806),(268,8449437548705657290792),(269,4990047223805073543605530114949160),(271,1819484489316114470),(272,247727118711201797),(273,328801260268757017),(274,247613700187312731283102154756),(275,101717107744820),(276,65289926823046520712273958),(277,8523364146486898270248),(278,968374534258720808),(279,101717040627765),(280,69823399006939383589814312),(281,9076757451601312120884),(282,7969952807728964640808),(283,33539064520742),(285,9076897086833690337458),(290,3691225113),(294,18135842856279375626797062),(295,29139474259987),(296,125909249630372),(297,12685107252),(298,1035937877672665142),(299,127558718603428),(300,1035937875927834652),(301,12684861492),(302,1031442526463623316),(304,222105577119788),(306,1112515566226948150),(309,1040453574143320217),(310,67073900716079),(312,70126220901798828529885329),(314,4095645602710534299656),(317,88255274419400942389723140),(321,7933005276386017091719),(324,968375087236694068),(326,3173222820734921252885),(327,222104905916448),(330,752682354924100121502851080197),(331,328789163828887559),(333,117111478493317),(335,1031444175731146949),(337,137454792704179),(344,4058752127208774164559),(345,119685870012375052243550249),(347,60480052191273),(348,1648373545019596878),(350,127008962355252),(351,1753300),(353,15436791910),(356,116551789518869),(357,1044962121573064870),(360,34088551882759),(362,3173222816886496198680),(363,70126220933327874010046517),(364,1098998720098902164),(365,27203708975711215706963988),(371,116560447635510),(372,124807321944247),(374,134156258140348),(375,828752501926993972),(380,2007092),(382,16443547700),(383,9002857885867558862900),(384,224306412503116),(385,12685000756),(386,1022420481855488052),(387,1022418281489924148),(389,6308864032),(391,117107988676660),(392,74357940935341591244529842),(393,968391031363182644),(394,1819487788253716509),(395,118211795820692),(396,1071983720276877513),(397,968358592548855860),(398,10470228001),(399,84122639843380),(402,468430992672677920),(403,118211795427380),(406,1107986125392388148),(407,1031424930250530868),(409,100615851286580),(412,51682348367889),(415,9076897063741529686068),(417,85772108210200),(418,27179868236),(419,999917329071923353),(422,1819487788119498793),(423,8560320698774203703348),(426,1955539536991798575110),(427,15052948535398095282194),(429,1031427681042202664),(430,257522659966753713071558172690),(438,7933000780483373375529),(439,7933005259341841858662),(441,8523364146484884848772),(443,7859132714651801419830),(444,722988418703555085364703068164),(445,224853684985888),(446,122060287959238),(456,222105442828317),(471,4026982429),(472,26575888460),(476,468396903785209861),(492,238713322386694149),(493,1067410293070004260),(496,29140078297108),(505,1044962112981942327),(510,31435871780652443064893447),(515,74356280539203979342659716),(540,17531416839961858464342022),(566,4161241113),(599,10810242428942808555524),(602,216055242866692),(605,218254266122244),(607,222652312633348),(608,3318039),(609,224851335888900),(610,100617327853740),(612,3318025),(613,1819484488779169821),(619,3320765255823988736044),(620,3350807),(621,3350811),(623,3252517),(625,252558206272996199300352745478),(628,3252519),(629,1099008066954502340),(632,216057927548972),(634,217707194990636),(636,222105241501740),(640,1480737233094692327419541605974025),(646,1277985),(647,3874271165776117669908),(648,29140078370836),(650,3318085),(653,3252551),(654,3318087),(656,222657145061452),(657,224307217989731),(664,3318109),(666,125357748199465),(668,18135842856281024290144260),(677,222105442885678),(685,15302459497),(725,118761551708308),(745,110511187443849),(748,88520953921552),(751,1040449725517078681),(754,999917878962102407),(764,968384434159108228),(770,1108012517094449353),(776,745534),(777,46733808001044),(779,32989040254996),(780,117108257235078),(781,3691380768),(782,3691397158),(783,707149264137011332),(785,4095636601008770613294),(787,56630687752233),(788,56628540252201),(796,3691421734),(807,217709342736460),(809,382835108740366361),(816,328785314934104084),(817,3726571094801937383449),(822,9076694401758298259591),(823,4095641104608263618604),(825,137454793040060),(826,126457259827241),(829,1040457422433992870),(831,7933059319581075726472),(834,57179772624904),(836,134156257820795),(841,1099008066954502308),(842,31131979875570177766735876),(844,499953440211329074),(846,212944427136656475319624056836),(847,387339255975821316),(848,127008023158985),(849,15089819488501457166344),(850,2250764014361342476316),(851,6913040391),(852,1823988087332585476),(855,3691388975),(860,6308634671),(862,222105241526313),(863,2250741493062791380996),(867,1044962122311065775),(869,57181517660167),(871,382828510462550021),(879,12684083232),(881,8187928608),(885,7969961829224622252167),(888,387348604240674820),(889,3468393252709913182252),(890,134156257820859),(893,51682348703776),(894,8560329690577946525758),(897,2140070035821533798404),(901,1040453574210543748),(902,468417796855332896),(903,56628540227631),(917,1108004270019092678),(920,125908511531209),(922,972894630990553221),(927,137454792908988),(928,1108004270019068111),(929,4161085457),(930,29140413816852),(931,972894631594533017),(932,118211795460249),(936,4026982448),(937,1040449724912705683),(938,4161241117),(943,1753183),(946,574473094970082794893888102536),(952,727940178971584252433408524294),(953,1179681),(954,1245217),(956,1842018980395655174),(961,1567302153985990684),(963,14026522656),(964,60480052568102),(967,27381112910),(980,8486470664934535249948),(986,999917878962176183),(988,454892702778335252),(991,1648378493358686257),(998,224854221955118),(999,382848853374050350),(1001,4161142809),(1002,468430990793433129),(1004,3837251556495415607321),(1006,468430991934283817),(1009,454910297112125460),(1010,8188125263),(1015,30829748429675369062522886),(1016,27112497196),(1018,554003234286264358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2644702,get4 s2644702 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2644702 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x22e04583650019 0x9ea04ec3e10e05 0xd9c1d28017095e 0x1a9c15d8770802f) (w 0xe9c2bd423d8792 0x9de0b681848497 0x5540d882310305 0x42e08583cd0426)) (q (w 0x9e2109c50f002d 0x1a7a145c27d069a 0xd9410a42998d96 0x794188421583ee) (w 0x38426e837883cb 0x5c2016c3b9005a 0xa441b340b98172 0x9c61a4827081c3))) (q (q (w 0x41c0eb870f0139 0xa460288500813b 0x2820a1c1430721 0x17e2050c3890362) (w 0x1ac05483810cfe 0x2a61c383590362 0x272155c3270ad1 0x41c11086170486)) (q (w 0x4ac07c817e813b 0x14c0fa86608583 0x12fc130828a83eb 0x7d406581c5018e) (w 0x75c008841b020e 0x7d614f825c8023 0x9e413e80870f99 0x1e212ec3e10fe2)))) (q (q (q (w 0x9f40e1827b08ba 0x90c2a58287050a 0xf8416d81ab0fe2 0xe84180808b04ba) (w 0xd1426f851b074a 0xedc1d283750762 0x3a60d880e880f3 0x9f203cc3bf00f1)) (q (w 0x148437987f10d72 0x68415a83fc8387 0x65c0fb845d08c2 0xf8413f877906ca) (w 0x154c18081c3048e 0xe841e283370a42 0x3e409b41a1874a 0x1e40d0408f811e))) (q (q (w 0x3a203cc5910b26 0x6c403380610c3e 0x6d4271861681d3 0xbc256828d0092) (w 0x63416a863904ce 0x5ec0c7808e805f 0x18407481af02a6 0x163c03381250362)) (q (w 0xdd41e0802f0abe 0x1e43ba810901f6 0x41c03c402f8b22 0x12b2017c593005e) (w 0x1e2024c4a70402 0x42a017c02f0a1a 0x163c2ad8599091e 0x15a401785910822))))) (q (q (q (q (w 0xf4c16e801680c3 0xd4403d824f06ce 0x394014800f0d3e 0x25c1ba802f020e) (w 0xbb412b401780c2 0x102c0128483086a 0x9f41e08048804b 0xfbc3f786af0366)) (q (w 0x6741208243004a 0xa3416a8617021e 0xdd4133863905a2 0x186a012c017005e) (w 0x43c01f8185037e 0x41c329822f01ca 0x102c01280dd012e 0x5c0eb8211005e))) (q (q (w 0x22c28840178b26 0xf041bd878e804b 0x943c7402f876e 0xe941d084410cde) (w 0x117410a87f4804b 0x12b4253804904e6 0x6840c683c3004a 0xa5c06c4025805e)) (q (w 0x144402484d70366 0x148426c808b0d7a 0x6341d283a10f1e 0x18601781a10786) (w 0x13e402284c101b1 0x124191844505ca 0x4cc15940458a22 0xabc22e826904e6)))) (q (q (q (w 0x22c17081a70282 0xf0c030804506ca 0xe9401781a1031a 0xab422c80ae808b) (w 0x112024c7e50882 0x16441ba8017019e 0x188c1e18274808b 0x9425681670342)) (q (w 0x99c31c802f05aa 0x5c1ba80cf0276 0x16441d283a1008a 0xa8a017c593004b) (w 0x10d4101404588f2 0x66a030c3cd083a 0x26434e40678846 0x181203cc1d70112))) (q (q (w 0xe2c2ef80f708f6 0x5c2044c2c5091e 0xeba045c13d010e 0x6c40a2408f8492) (w 0x2be127835c8133 0x41c06680c906a9 0x33616887ee8193 0x33e08283ad01a1)) (q (w 0x360d5800d0a3d 0x14e2068c48f04c9 0x36607280430096 0x33a074c45b0fc5) (w 0x5c2e140cf867a 0x4260a4858e820b 0x93c087820d0abd 0xfc021804b0d3e)))))) (q (q (q (q (q (w 0x42e108810301ca 0xae2092c6f105c5 0x6242a7864f0762 0x1c34006833b024a) (w 0x24c042804f0502 0xd6410881070216 0xb4c00b81090b32 0x6b4026400d8b2a)) (q (w 0x18e430d80c705a2 0x163c08381d704ce 0x158a026c00d082a 0x24087812d041a) (w 0xb3434f8077049e 0xb7c1e283ad070a 0x39401f80430096 0xd642478415020e))) (q (q (w 0x8ea027c1030422 0x49c0fa86c7098a 0x554165848f079a 0x13c040855b090a) (w 0x166420582d3009a 0x182026c595001a 0x41400b85c90906 0x166420a82d3009a)) (q (w 0x492006c121001a 0x13628a80850526 0x19ea027c0250b8d 0x5bc11181390552) (w 0x454275810f0502 0x14c20d8483086a 0x34008858e80c3 0x1a140ab804c8023)))) (q (q (q (w 0x41c147866107b2 0x84420d805306c6 0x4420d82d3005e 0x360908595001a) (w 0x1f4a008c051019d 0x72c1e487890d32 0x10e426f84ff04f6 0x1f4a026c4f509e2)) (q (w 0x132028c08704d2 0x1a7c12181db00fa 0xf8404e810301b2 0x41c072804b0086) (w 0x10e006841100a2 0x24c0e980cb0d7d 0x12e2088051010a 0x49410385150525))) (q (q (w 0xa4413187f10d0a 0x24c04b81a908da 0x12c2088051010a 0xad43538174809b) (w 0x13d428a84bf0312 0x25c02682430a96 0x104402880850126 0x7dc2308298809b)) (q (w 0x13412381a9032e 0x104404280930096 0x12fc15a81748097 0x12c021404d8a2a) (w 0x1c3c3814043801a 0xf4069404b83ae 0xf600680430822 0x10e01e81070cc1))))) (q (q (q (q (w 0x1a5427c86630099 0x24c04b80530822 0x98c236404d810a 0x7143ec40878486) (w 0x22c043804d0222 0x3402180530822 0x1bec290400d807a 0xf61d483a3068a)) (q (w 0xf2006c00d0ad1 0x37c3a840438202 0xa4072404d848e 0x15e072805700a7) (w 0x21e13380cd0c71 0x152c26b83450671 0xbcc0ad83848117 0xd9c120828100ce))) (q (q (w 0x1a7c0ed807d03f2 0x394029803f001e 0x44c3508593012e 0x16540688591058a) (w 0x3408381490b32 0x93c03e8212807f 0xa4007869f03b6 0x164c083809701ca)) (q (w 0x4e41d686fc801f 0x19e133863905ae 0x164201fc121007d 0x5942ca409d801a) (w 0x942dd40cd8586 0xc2c0708782819f 0x119424b84a5078a 0x1ee40b585230fa6)))) (q (q (q (w 0xd540ed824f00fa 0xf6400e80e50052 0xa3c298851506f6 0x1a8400682c9020e) (w 0x3342cc809d007e 0x7e412084a08053 0x120c1018475012e 0x1f601c85c8807f)) (q (w 0x13413c82430095 0x12e083822104ce 0x9ec1e483250479 0x15c06d804703b6) (w 0x130428e84df09d2 0x14c27c84f50992 0x41c05f83e101ca 0x20418b8590808f))) (q (q (w 0x12c1ba8051008e 0x1bac2db4057801a 0x1cd405687310012 0x16441ac857b070e) (w 0x7402b840d013b 0x15e014800d0096 0xdd402882c9008d 0x34014804b00ae)) (q (w 0x12c1ba8057001e 0x1a7a007c00d0052 0x21401c85c90d4e 0x12c02880470126) (w 0x1f2023c0150b7a 0x542de8047081a 0x16f400085ba808f 0x3402382be8097))))))) (q (q (q (q (q (q (w 0x2ba007c00f0052 0x3404e40478826 0x14c112803e80a3 0x16dc04b8429086a) (w 0x9442cb40538b66 0x5ac13e825f05d2 0x464087810701ca 0x14406780530592)) (q (w 0x3400e80470232 0x41c1ec81d50826 0x7600780290c52 0xa0401f80970c25) (w 0x27c21484350b86 0x43c08c80ff0072 0x41c06480470b7a 0x3c014800d003a))) (q (q (w 0x12b422c82b0801b 0x3e13381870066 0x3a006c00d0ad1 0x407e400f809a) (w 0x37403c8744803b 0x99c16881d7001a 0xce11a800c8053 0x163c0d8823101dd)) (q (w 0xe241ac81c70c32 0x10201fc00d0b2a 0xdd400683b50132 0x4c0fc403f807e) (w 0x4e00680dd03ee 0x11e1c4835903c1 0x6cc25683ad0ebe 0xb440098243010e)))) (q (q (q (w 0x34047804d0c3a 0x99c0eb836307de 0x3a42e44013807e 0x43c043811504da) (w 0x41404a82d5017e 0x99c02683f305a2 0x3406e81130096 0x5da01fc01307de)) (q (w 0x5fc04381bf0366 0xb54146810f017e 0x18741f981390b86 0x1ac08f8267009a) (w 0xfbc00680dd007e 0x19a01fc1d70026 0xfc00b811f058a 0x4c15f403f8026))) (q (q (w 0x5c115858e809b 0x34009803f009a 0xfe00a85948027 0x1d242bd404d857e) (w 0x1341ba8029001a 0x1f3c30b40518b1e 0x3c2208593051a 0x75c00b82d30e1e)) (q (w 0x1664026826706ea 0x3e2c7801300a2 0xd6400f87470b0d 0x96200fc04d001a) (w 0x4c00680170e92 0x1c3c0014051809a 0x1441c5801f0b26 0x75c00680dd081a))))) (q (q (q (q (w 0x1341ba808f04ce 0x163c00780130b32 0x2a41d385928007 0x134001800d0926) (w 0x3400180a30af6 0xf7c0bd400f809a 0x9bc152810d02e6 0x7a40d28369016a)) (q (w 0x19b4077818308d6 0x1cac0fd80e702a6 0xcc08d80a1068e 0x4c00b838906b2) (w 0x3400184930362 0x1622001c00f009a 0x3e00185810c52 0x185c0fe811906ed))) (q (q (w 0x3405a800f0492 0x4e04082d30006 0x6941e2833501e9 0x2c42fc837d075a) (w 0x3c407d80ef014a 0x5e0018163001a 0x3c1d3808f0b65 0x58c0778013002e)) (q (w 0x5a007c00d0006 0x1e1c17840138d42 0x3bc00980c50036 0xc0b180f101f6) (w 0xeb416287530d42 0x3e007800d04d6 0xc2c781f30abd 0x3e006800f00d2)))) (q (q (q (w 0xc0e082490499 0x9431485b28027 0x1ea200bc003009e 0xc00686290052) (w 0x5e00b858f06ea 0x340f980290bb1 0x176200dc3750006 0x6c2d880bd007a)) (q (w 0x3b41d680fb051e 0xd640e38619008e 0xc0b18003001a 0x3c017800f002e) (w 0xe241c5802e801f 0x3e006800f002f 0xe7c14d807f0bf1 0x1bac30c8347077a))) (q (q (w 0x341ac87410e56 0x62c16c401b8926 0x4c2bd401f816a 0x7c28681950102) (w 0xd6400681a5077a 0x1d0410b8027000e 0x341a3849306b2 0x18642d540138036)) (q (w 0x341ac801302f2 0xca40714013801e 0xb1c0d280f70037 0x124c003805f0bca) (w 0x91c045401f801a 0x157c0ae830b004b 0x1762013c0030382 0xa60378593074e)))))) (q (q (q (q (q (w 0x19407580fb004e 0xe541cf807f0012 0x1d041d683bd031a 0x7c00684930f6a) (w 0x165a013c00f0026 0x98c0418025037a 0x157c1d0874302ba 0xc0e085930b32)) (q (w 0x2407580fb0052 0x9c1af83610ba6 0x4c007800d003e 0x17c0d2801a803f) (w 0x17e4004837d01ee 0x6e00680a50162 0x7c00d824b0b25 0x3e009800f0926))) (q (q (w 0xbc00780890019 0x3e00680170026 0xdc02f803506d9 0x19a009c003001a) (w 0xe2c33a85b1059a 0xc20d840b001a 0x3dc2478598802f 0xb1c1be82f70652)) (q (w 0x4c00184130816 0xb3405980f68027 0x4c33a8535091e 0x5e00b80138006) (w 0xb1417a829d0b2d 0x104c20b840b0b32 0x106c2c8800f0006 0xdba00dc003001e)))) (q (q (q (w 0xc209800d00ca 0xc20d8591003f 0x6c1b98590804b 0x104c20d80250b32) (w 0x340078003002e 0x6e0db8002802f 0x16ec16a81690c71 0x5c1c4838b0b62)) (q (w 0x106c1ba800d01ba 0x3da00bc003001e 0xb1413582f70652 0x34009801f0036) (w 0xc04d84930816 0x1642009c017001e 0x106c00680130716 0xa9a001c003001e))) (q (q (w 0x694198806d0632 0x1c350870b01ee 0x1e162848f0716 0xafa006c003007d) (w 0x8a2001c00d0006 0x83a006c267027e 0xc193400f8722 0x71405c84b48027)) (q (w 0x1ec06b803109a2 0x110c30e82b503ba 0xadc220813f0faa 0x4c01f40178836) (w 0xc12d873e8027 0x64c00181e48037 0x2cc0a381ed053e 0xbf424783cd057a))))) (q (q (q (q (w 0x50c13e401f8006 0x99c18e8043075e 0x15e423a801b0ace 0x3e400f825700e6) (w 0xe42b8812b086a 0x4c00180150aea 0x8b41878218804b 0x15d4012856f039a)) (q (w 0x9600180150026 0x99c013c31d04f1 0x11d425082410036 0x4ac21a80f904ae) (w 0xa6009800305fa 0xbe00181cd0375 0x5b40a780590581 0x2c09240318006))) (q (q (w 0x193c26d818901e6 0x98c1d483a30602 0x2403b831d08da 0x442b0811d0062) (w 0x16c42dc858104aa 0x12841208303005e 0xf1c14082a10036 0x95c0a8846f08ea)) (q (w 0xbf421a80f9003e 0xe41ac812b002a 0x9400980290006 0x15a2005c0150b2a) (w 0x4fc2c440118026 0x19840468123005a 0x84420d810703a2 0x11b200ac3d10006)))) (q (q (q (w 0x10c0e483910fe2 0x160200dc1070382 0x6400181d10246 0x4403080150036) (w 0xc009800b0372 0xc155400b807e 0x2ec11940118b2a 0x4e2b480030926)) (q (w 0x5f40c081a303e1 0x3e40018153039a 0x90412d8026802b 0x10d412b84750ce6) (w 0x15bc00dc2670006 0xc07c812b039e 0x15cc1d380aa803f 0x5b40c88009014e))) (q (q (w 0xc1c18182530046 0x10d412b8151060a 0xc07c812b0016 0x2403181608047) (w 0x8e00f8022804b 0x1d4c1a780070011 0x9e0018429079a 0x9c1c5800d0b31)) (q (w 0x1a240c3400d8b1e 0x35c26c851e804f 0xfd40ef86cb0576 0x5c3ea861d0882) (w 0x132a00bc13f056e 0x1662014c1010086 0x9a016c675002e 0xec08a843f03fe)))))))) (q (q (q (q (q (q (w 0x2c21a82fd005a 0x1bd40c940278006 0xe8c0e0800e805f 0x3e08080430752) (w 0x8c00680270b1d 0x1a4c33a8016804f 0xc6001843505fa 0xc42e080290b11)) (q (w 0x10d417e869305de 0xc0c01740298006 0x4bc016803b0896 0x2c17e84350052) (w 0x3a006c003001a 0x342c740298092 0x15a42ca8023004e 0x17413b8302801b))) (q (q (w 0x45412b8025060a 0x4ac17e81e701f2 0x4c200fc01f0006 0x99c3ee802387e6) (w 0x942098022804b 0x92011c2670852 0x189c20d8131083a 0xdd400580230096)) (q (w 0x3400f83750082 0x164a006c00d003a 0x37400d401d8016 0x6e00180f90256) (w 0x95c12d84750ce5 0xc07c812b086a 0x3400d800b05ce 0x4fc37187be8037)))) (q (q (q (w 0x1af410f82390296 0x41c133861b04f2 0x32c36786a90aa6 0x3400d8107003a) (w 0xa54351400d8b1e 0xd143c784bb0a06 0x8e404886e30762 0xc0cc83a50d4a)) (q (w 0x31c1d386af0196 0x41c133861b04f2 0x7e00182048037 0x2da011c003014d) (w 0xc17c40258006 0xb600182fc804f 0x96a017c00303c5 0xc17f40318006))) (q (q (w 0xd600183028067 0x1201bc0030d49 0xc18940058006 0xee001831a8073) (w 0xcca01ec003065d 0xc177403f8006 0x11e001833e8083 0xa22024c00302b1)) (q (w 0xc18f404b8006 0x13e0018226809b 0x4aa028c00300e9 0xc0e740538006) (w 0x66001801880af 0x8202cc0030411 0xc0e640218006 0x17e00180c280bb))))) (q (q (q (q (w 0xd6a030c0030659 0xc10c40638006 0x19e001812880cb 0x8b2034c00303b1) (w 0xc08b406d8006 0x15cc00a804c8007 0x19403180530016 0x86a005c00d00ba)) (q (w 0x42ca849301f2 0xbc01a814d0016 0x34031805d00a6 0x2c00c800c8017) (w 0xa0c02d810c8017 0x1a41c58009080e 0xb401e804f007e 0x10a40068493005e))) (q (q (w 0xa42bd40158ad2 0x2c006803f0b22 0x1242cc80150ad2 0x16540068019001a) (w 0x2c000801c8017 0x2e21182708003 0x130a006c0110b25 0xd5c1fb85910056)) (q (w 0x8dc038814b0072 0xf24122857b006e 0x1abc06385990182 0x1f4c13c81990c22) (w 0x41c2cb82670196 0xfbc0a440118002 0x4002858f0022 0x3600685950b26)))) (q (q (q (w 0x10c3aa831504f9 0x4a008c2670202 0x165400685930032 0x19c02c820a801b) (w 0x4035838b00ae 0xc41d7857a8027 0x15400940158482 0x43c1ed80448027)) (q (w 0xa142bd804100a2 0x5400985910022 0x15c2cb8363004e 0x52a009c5690002) (w 0x1c340e080370c46 0x99c13c81eb074a 0xf040f784aa803b 0x99c00a801d004e))) (q (q (w 0x440008597050a 0x157c2cc800b0b22 0x18440098743002e 0x342b4858f04ce) (w 0x1dcc36f801e8023 0x2c02b819f0eca 0xe2c0358007058a 0x165c2ad80c1082e)) (q (w 0x99c000840b0ad2 0x163c008800d06c6 0x1400d858e800f 0x1600680070002) (w 0xe9c35c8199006d 0x97c13e8279031a 0x84249802f043a 0x8fc02f8192800f)))))) (q (q (q (w 0x24011803b003e 0xc030803500ce 0x124c02e806d0ad2 0x2e01f85688013) (w 0x1c1d3804f0acd 0x9ac0af804a800f 0x124c02780610716 0x2c00383ad0686)) (q (w 0xcc0c781348023 0x1840238035004a 0x9c249804f0006 0x3c2b840018002) (w 0x1c1db80010ace 0x6400480110016 0x3542ca8005001a 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  intro h11 h15 h28 h44 h46 h58 h59 h62 h64 h79 h120 h128 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u126 := (R (R (R Z3979 u15 15) u62 62) u79 79)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u32 := (R (R (R Z3966 u15 15) u79 79) u96 96)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u60 := (R (R (R Z3978 u15 15) u79 79) u124 124)
  have u63 := (R (R (R Z3980 u15 15) u79 79) u127 127)
  have good : Claims4 f s2644702 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1326,Z2642,(R u1 Z3 1)⟩,⟨Z459,Z1712,(R u121 Z2945 121),Z459⟩,⟨(R u48 (R u32 Z793 32) 48),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3547,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1039,(R Z2220 u75 75),Z3945,Z1039⟩⟩,⟨⟨(R u65 Z69 65),(R Z1392 u75 75),Z2677,(R u65 Z69 65)⟩,⟨Z481,Z1758,(R u126 (R Z3209 u110 110) 126),Z481⟩,⟨(R Z906 u17 17),(R u37 Z1969 37),Z3661,(R Z906 u17 17)⟩,⟨(R u85 Z1103 85),(R u48 (R u46 Z2330 46) 48),Z4024,(R u85 Z1103 85)⟩⟩,⟨⟨Z149,Z1500,(R u63 Z2823 63),Z149⟩,⟨Z504,Z1796,Z3326,Z504⟩,⟨Z946,(R u120 Z2043 120),Z3756,Z946⟩,⟨(R u32 Z1187 32),(R u48 (R u46 Z2439 46) 48),Z4107,(R u32 Z1187 32)⟩⟩,⟨⟨Z178,(R u32 Z1554 32),(R u57 Z2927 57),Z178⟩,⟨(R u11 Z567 11),(R (R Z1839 u44 44) u164 164),Z3495,(R u11 Z567 11)⟩,⟨(R Z988 u81 81),(R u121 Z2106 121),Z3902,(R Z988 u81 81)⟩,⟨(R Z1256 u17 17),Z2586,(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1337,Z2646,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z465,Z1728,(R u121 Z2980 121),Z465⟩,⟨(R u48 (R u32 Z797 32) 48),(R u37 Z1906 37),Z3598,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u21 Z1046 21),Z2253,Z3954,(R u21 Z1046 21)⟩⟩,⟨⟨(R u11 (R u1 Z90 1) 11),Z1428,(R u120 Z2685 120),(R u11 (R u1 Z90 1) 11)⟩,⟨Z489,Z1765,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z489⟩,⟨Z923,(R u101 Z1986 101),Z3668,Z923⟩,⟨(R u85 Z1109 85),(R u48 (R u46 Z2344 46) 48),Z4038,(R u85 Z1109 85)⟩⟩,⟨⟨Z155,(R u32 Z1512 32),(R u120 Z2838 120),Z155⟩,⟨(R u11 Z516 11),Z1801,Z3357,(R u11 Z516 11)⟩,⟨(R Z959 u17 17),(R u120 Z2056 120),Z3814,(R Z959 u17 17)⟩,⟨(R u32 Z1199 32),(R u57 Z2490 57),Z4125,(R u32 Z1199 32)⟩⟩,⟨⟨Z185,(R u63 (R u32 Z1562 32) 63),(R u121 Z2933 121),Z185⟩,⟨(R Z612 u75 75),Z1845,Z3501,(R Z612 u75 75)⟩,⟨Z993,(R Z2164 u110 110),(R (R Z3919 u15 15) u79 79),Z993⟩,⟨(R u121 Z1274 121),Z2591,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1341,(R u60 Z2655 60),(R u1 Z39 1)⟩,⟨Z472,(R Z1735 u33 33),(R u121 Z3040 121),Z472⟩,⟨Z894,(R u101 Z1932 101),Z3632,Z894⟩,⟨(R u85 Z1062 85),(R (R Z2272 u112 112) u124 124),(R (R Z3969 u15 15) u79 79),(R u85 Z1062 85)⟩⟩,⟨⟨(R u11 (R u1 Z103 1) 11),(R (R Z1445 u96 96) u124 124),Z2753,(R u11 (R u1 Z103 1) 11)⟩,⟨Z496,Z1773,Z3317,Z496⟩,⟨Z929,(R u101 Z1998 101),Z3692,Z929⟩,⟨(R u21 Z1133 21),(R u63 (R u48 Z2385 48) 63),Z4053,(R u21 Z1133 21)⟩⟩,⟨⟨Z159,Z1532,(R u128 (R u120 Z2896 120) 128),Z159⟩,⟨(R u11 Z528 11),(R Z1817 u97 97),Z3424,(R u11 Z528 11)⟩,⟨Z969,(R u57 Z2074 57),Z3823,Z969⟩,⟨(R u120 Z1221 120),Z2541,(R u120 Z1221 120),(R u120 Z1221 120)⟩⟩,⟨⟨Z370,(R u32 Z1608 32),(R u121 Z2937 121),Z370⟩,⟨(R Z616 u75 75),Z1866,Z3517,(R Z616 u75 75)⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z2168 u110 110),Z3928,(R (R Z1014 u28 28) u148 148)⟩,⟨Z1293,Z2600,Z1293,Z1293⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1388 u75 75),Z2663,(R u65 Z63 65)⟩,⟨Z476,Z1752,(R u63 (R u57 Z3118 57) 63),Z476⟩,⟨Z898,(R Z1957 u110 110),Z3644,Z898⟩,⟨(R u21 Z1078 21),(R u46 (R u37 Z2281 37) 46),(R (R Z3974 u15 15) u79 79),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1456 21),(R u126 (R u120 Z2794 120) 126),(R u65 Z127 65)⟩,⟨Z500,Z1785,Z3321,Z500⟩,⟨Z936,(R u48 Z2020 48),Z3743,Z936⟩,⟨(R u85 Z1157 85),(R u63 Z2394 63),Z4058,(R u85 Z1157 85)⟩⟩,⟨⟨Z173,(R u126 Z1544 126),(R u57 Z2923 57),Z173⟩,⟨(R (R u11 Z537 11) u15 15),Z1824,Z3430,(R (R u11 Z537 11) u15 15)⟩,⟨Z981,(R u121 Z2093 121),Z3866,Z981⟩,⟨(R u57 Z1242 57),(R (R Z2565 u58 58) u178 178),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u11 (R u1 Z408 1) 11),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u121 Z2941 121),(R u11 (R u1 Z408 1) 11)⟩,⟨(R Z723 u110 110),Z1870,Z3524,(R Z723 u110 110)⟩,⟨Z1029,(R u11 Z2188 11),Z3933,Z1029⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2615 u59 59) u179 179),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1331,Z2643,(R u1 Z5 1)⟩,⟨Z460,Z1723,(R u126 (R u121 Z2977 121) 126),Z460⟩,⟨(R u32 Z794 32),(R u101 Z1889 101),Z3550,(R u32 Z794 32)⟩,⟨Z1040,(R Z2221 u75 75),Z3949,Z1040⟩⟩,⟨⟨(R u65 Z70 65),(R Z1393 u75 75),(R u120 Z2679 120),(R u65 Z70 65)⟩,⟨Z484,(R Z1760 u97 97),(R u63 Z3226 63),Z484⟩,⟨(R Z908 u17 17),(R u37 Z1970 37),Z3663,(R Z908 u17 17)⟩,⟨(R u85 Z1104 85),(R u48 (R u46 Z2333 46) 48),Z4026,(R u85 Z1104 85)⟩⟩,⟨⟨Z150,(R u32 Z1501 32),(R u63 Z2824 63),Z150⟩,⟨Z505,Z1797,Z3327,Z505⟩,⟨Z954,(R u120 Z2047 120),Z3765,Z954⟩,⟨(R u32 Z1190 32),(R u48 (R u46 Z2450 46) 48),Z4114,(R u32 Z1190 32)⟩⟩,⟨⟨Z181,(R u63 (R u32 Z1557 32) 63),(R u57 Z2928 57),Z181⟩,⟨(R u11 Z570 11),(R (R Z1842 u44 44) u164 164),Z3496,(R u11 Z570 11)⟩,⟨Z989,Z2117,Z3910,Z989⟩,⟨(R u121 Z1265 121),Z2588,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1338,Z2647,(R u1 Z36 1)⟩,⟨Z469,Z1729,(R u121 Z2981 121),Z469⟩,⟨Z814,(R u46 (R u37 Z1907 37) 46),Z3602,Z814⟩,⟨(R u21 Z1050 21),Z2258,(R (R Z3963 u15 15) u79 79),(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1434,(R u120 Z2686 120),(R u1 Z91 1)⟩,⟨Z491,Z1770,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z491⟩,⟨Z924,(R u101 Z1995 101),Z3670,Z924⟩,⟨Z1129,(R (R u46 Z2354 46) u62 62),Z4039,Z1129⟩⟩,⟨⟨Z156,(R u32 Z1514 32),(R u120 Z2839 120),Z156⟩,⟨(R u11 Z520 11),Z1808,Z3359,(R u11 Z520 11)⟩,⟨(R Z962 u17 17),Z2064,Z3817,(R Z962 u17 17)⟩,⟨(R Z1205 u56 56),(R (R (R Z2511 u17 17) u33 33) u53 53),Z4126,(R Z1205 u56 56)⟩⟩,⟨⟨Z187,(R u63 Z1566 63),(R u121 Z2934 121),Z187⟩,⟨(R Z613 u75 75),Z1858,Z3503,(R Z613 u75 75)⟩,⟨Z1001,(R Z2165 u110 110),Z3922,Z1001⟩,⟨(R u121 Z1277 121),Z2592,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u11 Z1355 11),(R u60 Z2656 60),(R u1 Z43 1)⟩,⟨Z473,(R Z1737 u33 33),(R u121 Z3041 121),Z473⟩,⟨Z895,(R u101 Z1934 101),Z3635,Z895⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2274 u112 112) u124 124),(R (R Z3970 u15 15) u79 79),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1446 u96 96) u124 124),(R (R (R Z2777 u53 53) u56 56) u62 62),(R u1 Z104 1)⟩,⟨Z497,Z1774,Z3318,Z497⟩,⟨(R Z930 u81 81),(R u101 Z2000 101),Z3694,(R Z930 u81 81)⟩,⟨(R u21 Z1142 21),(R u48 Z2387 48),Z4054,(R u21 Z1142 21)⟩⟩,⟨⟨Z161,(R u126 Z1533 126),(R u128 (R u120 Z2899 120) 128),Z161⟩,⟨(R u11 Z532 11),Z1818,Z3425,(R u11 Z532 11)⟩,⟨Z970,(R u57 Z2076 57),Z3824,Z970⟩,⟨(R u120 Z1224 120),Z2557,(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩,⟨⟨Z402,(R u32 Z1609 32),(R u121 Z2938 121),Z402⟩,⟨(R (R Z644 u5 5) u15 15),Z1867,Z3519,(R (R Z644 u5 5) u15 15)⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z2169 u110 110),Z3929,(R (R Z1015 u28 28) u148 148)⟩,⟨Z1296,Z2604,Z1296,Z1296⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1389,(R u60 Z2667 60),(R u65 Z65 65)⟩,⟨Z477,Z1753,(R u126 (R u121 Z3137 121) 126),Z477⟩,⟨Z899,(R u37 Z1959 37),Z3645,Z899⟩,⟨(R u21 Z1080 21),(R u46 (R u37 Z2284 37) 46),Z4017,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1458 21),(R u126 Z2796 126),(R u65 Z130 65)⟩,⟨Z501,(R Z1787 u33 33),Z3322,Z501⟩,⟨Z941,(R u48 Z2022 48),Z3746,Z941⟩,⟨(R u85 Z1166 85),(R u63 Z2399 63),Z4103,(R u85 Z1166 85)⟩⟩,⟨⟨Z174,(R u126 Z1545 126),(R u57 Z2924 57),Z174⟩,⟨(R (R u11 Z538 11) u15 15),Z1825,Z3449,(R (R u11 Z538 11) u15 15)⟩,⟨Z982,(R u121 Z2096 121),Z3868,Z982⟩,⟨(R u57 Z1245 57),(R (R Z2567 u58 58) u178 178),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u11 (R u1 Z420 1) 11),(R (R (R u32 Z1630 32) u64 64) u160 160),(R u121 Z2942 121),(R u11 (R u1 Z420 1) 11)⟩,⟨Z777,(R u37 Z1873 37),Z3525,Z777⟩,⟨Z1036,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3940 u15 15) u79 79),Z1036⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2616 u59 59) u179 179),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1335,Z2644,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z462,Z1726,(R u126 (R u121 Z2978 121) 126),Z462⟩,⟨(R u48 Z795 48),(R u101 Z1891 101),Z3557,(R u48 Z795 48)⟩,⟨Z1041,(R Z2222 u75 75),Z3950,Z1041⟩⟩,⟨⟨(R u65 Z71 65),Z1422,(R u120 Z2680 120),(R u65 Z71 65)⟩,⟨Z486,(R Z1761 u97 97),(R u63 Z3227 63),Z486⟩,⟨Z920,(R u37 Z1972 37),Z3665,Z920⟩,⟨(R u85 Z1107 85),(R u48 (R u46 Z2340 46) 48),Z4027,(R u85 Z1107 85)⟩⟩,⟨⟨Z151,(R u32 Z1503 32),(R u63 Z2826 63),Z151⟩,⟨Z510,Z1799,Z3328,Z510⟩,⟨Z956,(R u120 Z2049 120),Z3774,Z956⟩,⟨(R u32 Z1193 32),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z4116,(R u32 Z1193 32)⟩⟩,⟨⟨Z182,(R u32 Z1558 32),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z182⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1843 u44 44) u164 164),Z3498,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z990,(R u46 Z2135 46),Z3911,Z990⟩,⟨(R u121 Z1268 121),Z2589,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1339,(R u60 Z2649 60),(R u1 Z37 1)⟩,⟨Z470,Z1732,(R u121 Z2982 121),Z470⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u46 (R u37 Z1910 37) 46),Z3603,(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2264,(R (R Z3964 u15 15) u79 79),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1442 u96 96) u124 124),Z2689,(R u1 Z92 1)⟩,⟨Z492,Z1771,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z492⟩,⟨Z925,(R u101 Z1996 101),Z3690,Z925⟩,⟨(R u21 Z1130 21),Z2382,Z4042,(R u21 Z1130 21)⟩⟩,⟨⟨Z157,Z1517,(R u120 Z2842 120),Z157⟩,⟨(R u11 Z521 11),Z1811,Z3412,(R u11 Z521 11)⟩,⟨Z967,(R u57 Z2067 57),Z3820,Z967⟩,⟨Z1214,(R u121 Z2516 121),Z4141,Z1214⟩⟩,⟨⟨Z288,(R u63 Z1571 63),(R u121 Z2935 121),Z288⟩,⟨(R Z614 u75 75),Z1859,Z3505,(R Z614 u75 75)⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z2166 u110 110),Z3923,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u121 Z1280 121),Z2593,(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u11 Z1358 11),(R u60 Z2661 60),(R u1 Z44 1)⟩,⟨Z474,Z1749,Z3105,Z474⟩,⟨Z896,(R u101 Z1937 101),Z3639,Z896⟩,⟨Z1076,Z2276,(R (R Z3971 u15 15) u79 79),Z1076⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1449 21),(R u126 (R u120 Z2790 120) 126),(R u65 Z117 65)⟩,⟨Z498,Z1775,Z3319,Z498⟩,⟨(R Z932 u81 81),Z2011,Z3706,(R Z932 u81 81)⟩,⟨(R u21 Z1144 21),(R u63 (R u48 Z2388 48) 63),Z4055,(R u21 Z1144 21)⟩⟩,⟨⟨Z163,(R u126 Z1536 126),(R u128 (R u120 Z2900 120) 128),Z163⟩,⟨(R (R u11 Z533 11) u15 15),Z1821,Z3427,(R (R u11 Z533 11) u15 15)⟩,⟨Z971,(R u57 Z2080 57),Z3825,Z971⟩,⟨(R u120 Z1227 120),(R (R Z2562 u58 58) u178 178),(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩,⟨⟨Z404,(R u32 Z1614 32),(R u121 Z2939 121),Z404⟩,⟨Z683,Z1868,Z3521,Z683⟩,⟨Z1018,Z2170,Z3930,Z1018⟩,⟨Z1305,Z2606,Z1305,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1390 u75 75),(R u120 Z2674 120),(R u65 Z67 65)⟩,⟨Z479,Z1754,(R u126 (R u121 Z3138 121) 126),Z479⟩,⟨Z901,(R u37 Z1960 37),Z3649,Z901⟩,⟨(R u21 Z1081 21),(R u101 Z2313 101),Z4018,(R u21 Z1081 21)⟩⟩,⟨⟨(R Z139 u75 75),(R u85 Z1475 85),(R u126 Z2797 126),(R Z139 u75 75)⟩,⟨Z502,(R Z1788 u33 33),Z3323,Z502⟩,⟨Z943,(R u48 Z2029 48),Z3747,Z943⟩,⟨(R u85 Z1169 85),(R (R (R Z2432 u79 79) u112 112) u127 127),Z4104,(R u85 Z1169 85)⟩⟩,⟨⟨Z175,(R u126 Z1546 126),(R u57 Z2925 57),Z175⟩,⟨Z565,Z1834,Z3488,Z565⟩,⟨(R Z983 u81 81),(R u121 Z2100 121),Z3896,(R Z983 u81 81)⟩,⟨(R u57 Z1248 57),Z2574,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u11 (R u1 Z421 1) 11),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u121 Z2943 121),(R u11 (R u1 Z421 1) 11)⟩,⟨(R u32 Z789 32),(R u37 Z1875 37),Z3545,(R u32 Z789 32)⟩,⟨Z1037,(R Z2218 u75 75),Z3943,Z1037⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2618 u59 59) u179 179),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1336,Z2645,(R u65 Z19 65)⟩,⟨Z463,Z1727,(R u126 (R u121 Z2979 121) 126),Z463⟩,⟨(R u48 (R u32 Z796 32) 48),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3560,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u21 Z1044 21),Z2251,Z3953,(R u21 Z1044 21)⟩⟩,⟨⟨Z88,Z1423,Z2683,Z88⟩,⟨Z488,(R Z1763 u97 97),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z488⟩,⟨Z922,(R u101 Z1985 101),Z3666,Z922⟩,⟨(R u85 Z1108 85),(R u48 (R u46 Z2342 46) 48),Z4034,(R u85 Z1108 85)⟩⟩,⟨⟨Z152,(R u32 Z1511 32),(R (R Z2829 u53 53) u56 56),Z152⟩,⟨(R u11 Z515 11),Z1800,Z3351,(R u11 Z515 11)⟩,⟨(R Z957 u17 17),Z2050,Z3810,(R Z957 u17 17)⟩,⟨(R u32 Z1196 32),Z2488,Z4117,(R u32 Z1196 32)⟩⟩,⟨⟨Z184,(R u63 (R u32 Z1560 32) 63),(R u121 Z2932 121),Z184⟩,⟨Z609,(R (R Z1844 u44 44) u164 164),Z3500,Z609⟩,⟨Z992,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3918,Z992⟩,⟨(R u121 Z1271 121),Z2590,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1340,Z2650,(R u1 Z38 1)⟩,⟨Z471,(R Z1734 u33 33),(R u121 Z3039 121),Z471⟩,⟨Z883,(R u46 (R u37 Z1913 37) 46),Z3613,Z883⟩,⟨(R u85 Z1060 85),(R (R Z2270 u112 112) u124 124),(R (R Z3965 u15 15) u79 79),(R u85 Z1060 85)⟩⟩,⟨⟨(R u11 (R u1 Z102 1) 11),(R (R Z1443 u96 96) u124 124),(R u120 Z2692 120),(R u11 (R u1 Z102 1) 11)⟩,⟨Z495,Z1772,(R (R u63 (R Z3237 u59 59) 63) u191 191),Z495⟩,⟨Z927,(R u101 Z1997 101),Z3691,Z927⟩,⟨(R u21 Z1131 21),(R u48 Z2383 48),Z4043,(R u21 Z1131 21)⟩⟩,⟨⟨Z158,(R Z1525 u62 62),(R u128 (R u120 Z2887 120) 128),Z158⟩,⟨(R u11 Z522 11),(R Z1814 u97 97),Z3417,(R u11 Z522 11)⟩,⟨Z968,(R u57 Z2070 57),Z3821,Z968⟩,⟨(R u120 Z1215 120),(R (R (R Z2537 u81 81) u97 97) u117 117),(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩,⟨⟨Z353,(R (R (R Z1603 u79 79) u96 96) u127 127),(R u121 Z2936 121),Z353⟩,⟨(R Z615 u75 75),Z1865,Z3506,(R Z615 u75 75)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2167,Z3924,(R (R Z1013 u28 28) u148 148)⟩,⟨Z1288,Z2594,Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u60 Z2662 60),(R u1 Z45 1)⟩,⟨Z475,Z1750,(R u63 (R u57 Z3117 57) 63),Z475⟩,⟨Z897,(R u101 Z1938 101),Z3641,Z897⟩,⟨(R u21 Z1077 21),(R u46 (R u37 Z2278 37) 46),(R (R Z3973 u15 15) u79 79),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1452 21),(R u120 Z2792 120),(R u65 Z118 65)⟩,⟨Z499,Z1782,Z3320,Z499⟩,⟨(R Z934 u81 81),(R u48 Z2016 48),Z3742,(R Z934 u81 81)⟩,⟨(R u85 Z1156 85),(R u63 (R u48 Z2390 48) 63),Z4057,(R u85 Z1156 85)⟩⟩,⟨⟨Z164,Z1543,(R u120 Z2908 120),Z164⟩,⟨(R (R u11 Z534 11) u15 15),Z1822,Z3428,(R (R u11 Z534 11) u15 15)⟩,⟨Z980,(R Z2086 u33 33),Z3854,Z980⟩,⟨(R u57 Z1239 57),(R (R Z2563 u58 58) u178 178),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z406,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u121 Z2940 121),Z406⟩,⟨(R Z692 u142 142),Z1869,Z3522,(R Z692 u142 142)⟩,⟨Z1020,(R u11 Z2185 11),Z3932,Z1020⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2613,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1391 u75 75),Z2676,(R u65 Z68 65)⟩,⟨Z480,Z1755,(R u121 Z3150 121),Z480⟩,⟨Z903,(R u37 Z1961 37),Z3651,Z903⟩,⟨(R u21 Z1085 21),(R u101 Z2317 101),Z4022,(R u21 Z1085 21)⟩⟩,⟨⟨Z141,(R u85 Z1487 85),Z2806,Z141⟩,⟨Z503,(R Z1791 u33 33),Z3325,Z503⟩,⟨Z945,(R Z2034 u56 56),Z3749,Z945⟩,⟨Z1182,(R u48 (R u46 Z2437 46) 48),Z4106,Z1182⟩⟩,⟨⟨Z176,Z1553,(R u57 Z2926 57),Z176⟩,⟨(R u11 Z566 11),Z1837,Z3491,(R u11 Z566 11)⟩,⟨(R Z985 u81 81),(R u121 Z2102 121),(R (R Z3897 u15 15) u79 79),(R Z985 u81 81)⟩,⟨(R u57 Z1251 57),Z2583,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R Z455 u75 75),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u121 Z2944 121),(R Z455 u75 75)⟩,⟨(R u48 Z790 48),(R u37 Z1879 37),Z3546,(R u48 Z790 48)⟩,⟨Z1038,(R Z2219 u75 75),Z3944,Z1038⟩,⟨Z1325,Z2641,Z1325,Z1325⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
