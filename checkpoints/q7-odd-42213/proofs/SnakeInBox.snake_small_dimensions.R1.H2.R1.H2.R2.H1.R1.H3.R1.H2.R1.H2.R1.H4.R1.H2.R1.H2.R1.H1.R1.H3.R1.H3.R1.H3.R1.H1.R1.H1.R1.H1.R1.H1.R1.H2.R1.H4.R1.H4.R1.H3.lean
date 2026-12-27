import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s2508504 : Store4 := (node (node (node (node (node (lf 155655) (lf 1728707) (lf 6376054863) (lf 3178821)) (node (lf 114358941221000) (lf 8560262142083443769480) (lf 66528037642313) (lf 1597603)) (node (lf 2214830097) (lf 132506252353743) (lf 1974385) (lf 116561655005256)) (node (lf 3154436111) (lf 123709622509769) (lf 68727664771132) (lf 139654889193596))) (node (node (lf 2483200005) (lf 125908377215173) (lf 53332488618016) (lf 3178845)) (node (lf 29139004465171) (lf 6241787981) (lf 9150666052578913616040) (lf 13423149128)) (node (lf 99517413531813) (lf 5839167571) (lf 67076786634802) (lf 15772319828)) (node (lf 417811) (lf 9224371956933029675162) (lf 2089209) (lf 417811))) (node (node (lf 11208302727) (lf 98530627489893313900199942) (lf 128108474179749) (lf 85771570872336)) (node (lf 117110136348821) (lf 7449747535) (lf 62129722466349) (lf 117659824472116)) (node (lf 783718705347707014) (lf 50583239802948) (lf 16712114389) (lf 15033262176)) (node (lf 507942) (lf 105181121531399715726917660) (lf 3252619) (lf 507942))) (node (node (lf 110510650499205) (lf 44535120453641) (lf 495453140528185382) (lf 98966515908636)) (node (lf 119859250946194) (lf 8781650092566125265038) (lf 69826572574799) (lf 15033172035)) (node (lf 1532067) (lf 6308946002) (lf 8389615675) (lf 136354877866086)) (node (lf 11658617006051033448476) (lf 139103053717661) (lf 3227943) (lf 11658617006051033448476)))) (node (node (node (lf 1335429) (lf 55530505183301) (lf 123710025162959) (lf 3162439)) (node (lf 369322658980069395) (lf 12175328519692063703106) (lf 132506789404873) (lf 15033720928)) (node (lf 303139) (lf 132505178579145) (lf 508967238281003056) (lf 126457259802696)) (node (lf 4058562945784431820814) (lf 1117015867454570696) (lf 69827243532351) (lf 4058562945784431820814))) (node (node (lf 11074084997) (lf 125908377182341) (lf 6913040483) (lf 3178861)) (node (lf 5704491029) (lf 7315628109) (lf 876643) (lf 15302197348)) (node (lf 125905424130181) (lf 5839151123) (lf 2007251) (lf 139652204838996)) (node (lf 1482805) (lf 53332555816989) (lf 16980582625) (lf 1482805))) (node (node (lf 11208417415) (lf 127007486189767) (lf 8707908163813707907236) (lf 9664225296)) (node (lf 14362534034) (lf 7449862223) (lf 110016824881924623630434348) (lf 12080472116)) (node (lf 1044928033423917192) (lf 121510599237829) (lf 16443547861) (lf 138553498501216)) (node (lf 2039977) (lf 123709890977949) (lf 3350935) (lf 2039977))) (node (node (lf 86321394720901) (lf 468418346611163204) (lf 9076843046387410583718) (lf 117658213859356)) (node (lf 990878240020267148) (lf 62128917192783) (lf 69826438094895) (lf 15435874371)) (node (lf 4094042157) (lf 119311441649815) (lf 17114833147) (lf 16108052592)) (node (lf 8523341883) (lf 69825498701915) (lf 3195179) (lf 8523341883)))) (node (node (node (lf 1597575) (lf 55531042086981) (lf 1144037465621479630) (lf 3162443)) (node (lf 10403111059) (lf 1925325) (lf 132506789388457) (lf 1925283)) (node (lf 1368227) (lf 132505178579089) (lf 16175177937) (lf 136352864600136)) (node (lf 62125695688721) (lf 6241869907) (lf 69827176415294) (lf 62125695688721))) (node (node (lf 13221666949) (lf 47834058006599) (lf 59930162520101) (lf 3244399)) (node (lf 46732801187861) (lf 14027432077) (lf 1925347) (lf 16107503728)) (node (lf 8412526040113556504708) (lf 14295916691) (lf 2023635) (lf 14362173526)) (node (lf 32988906012692) (lf 68725987057749) (lf 2072801) (lf 32988906012692))) (node (node (lf 1140924423) (lf 127007083520135) (lf 1892455) (lf 123154966773776)) (node (lf 163848) (lf 14966989007) (lf 132507057823917) (lf 138550545711156)) (node (lf 10994736881380318609442) (lf 8117540287063797563540) (lf 16712130775) (lf 15772450916)) (node (lf 12550824091) (lf 123709890928845) (lf 3326217) (lf 12550824091))) (node (node (lf 113811198713999) (lf 468418346611146760) (lf 62129454243941) (lf 15771861020)) (node (lf 4228128795) (lf 53331750395921) (lf 140203907735783) (lf 16107044931)) (node (lf 7315365933) (lf 8191327264458147414166) (lf 17114816699) (lf 16913358972)) (node (lf 8523341871) (lf 6510338135) (lf 3326251) (lf 8523341871)))) (node (node (node (lf 1089541) (lf 97926681079912863791333380) (lf 53332555735073) (lf 3293515)) (node (lf 1220629) (lf 1794243) (lf 136904835670185) (lf 17046986878)) (node (lf 55528894341157) (lf 132506252353681) (lf 1007667) (lf 123159530176596)) (node (lf 434227) (lf 16846135515) (lf 17114833137) (lf 434227))) (node (node (lf 4764803079) (lf 47833655336967) (lf 486445941139456036) (lf 3252619)) (node (lf 117108525670547) (lf 15906611405) (lf 62129722662989) (lf 12080144436)) (node (lf 6912532487) (lf 1744981) (lf 1859795) (lf 138552827412566)) (node (lf 1098977826827436180) (lf 68725718556749) (lf 3162371) (lf 1098977826827436180))) (node (node (lf 9740205138888510980100) (lf 8486430125394151096454) (lf 61029808136231) (lf 138548129792016)) (node (lf 120407060603027) (lf 13893165199) (lf 1957999) (lf 14227767363)) (node (lf 1925293) (lf 9003002018649834291348) (lf 2039929) (lf 139653278580836)) (node (lf 33538661785629) (lf 123709890863261) (lf 3309861) (lf 33538661785629))) (node (node (lf 936828446616682632) (lf 8560262142083443769540) (lf 66527500755017) (lf 139648446742556)) (node (lf 6509830173) (lf 62128917192721) (lf 9372026984762366017742) (lf 16912449603)) (node (lf 3288719399) (lf 9076798001593970114710) (lf 68727731888189) (lf 138554572243056)) (node (lf 680003) (lf 69825364451415) (lf 3178813) (lf 680003))))) (node (node (node (node (lf 9518817198302440767492) (lf 1859779) (lf 8523604055) (lf 3227973)) (node (lf 1204243) (lf 8560262142083443753096) (lf 132506789404901) (lf 13423108168)) (node (lf 6509830173) (lf 123709085573265) (lf 62129856946257) (lf 117661166649416)) (node (lf 7449468967) (lf 123709622493385) (lf 68726725247036) (lf 7449468967))) (node (node (lf 4630683653) (lf 117111478853765) (lf 15101305041) (lf 3277149)) (node (lf 46732801122323) (lf 7315529805) (lf 1925227) (lf 14228455508)) (node (lf 125905692598437) (lf 6107603027) (lf 2023669) (lf 131955623329876)) (node (lf 12148170899) (lf 1810525) (lf 17114734817) (lf 12148170899))) (node (node (lf 13355786375) (lf 98531217785703672605851654) (lf 130307497435301) (lf 10939924496)) (node (lf 117110136283269) (lf 6375989319) (lf 68726792429645) (lf 123157382692916)) (node (lf 92919941079177) (lf 50583239802900) (lf 16980549861) (lf 15772418144)) (node (lf 1482921) (lf 105181121517887267174711324) (lf 3260675) (lf 1482921))) (node (node (lf 110512261111941) (lf 57729259986953) (lf 9076870068535266394310) (lf 10469531676)) (node (lf 1286173) (lf 1712209) (lf 69826572574767) (lf 15033983072)) (node (lf 1925307) (lf 5839142982) (lf 8523833435) (lf 138553901154406)) (node (lf 11658900734477227884572) (lf 9298167940976811278492) (lf 3309863) (lf 11658900734477227884572)))) (node (node (node (lf 1597573) (lf 55531042054213) (lf 140202833862871) (lf 3211591)) (node (lf 10134659219) (lf 1695949) (lf 132506789404841) (lf 15302156388)) (node (lf 319523) (lf 114912724066449) (lf 508967238012370992) (lf 13422649416)) (node (lf 16040452263) (lf 1117015867454554312) (lf 69826438225983) (lf 16040452263))) (node (node (lf 11074117765) (lf 8412634141899923931268) (lf 15504023779) (lf 3244397)) (node (lf 3556941829) (lf 14027432133) (lf 1007723) (lf 15436415078)) (node (lf 125906229436549) (lf 102157552558725185994768402) (lf 2007219) (lf 123159664394326)) (node (lf 33538661834789) (lf 68725718605909) (lf 2072825) (lf 33538661834789))) (node (node (lf 13355901063) (lf 113812943986823) (lf 9003056068993060733092) (lf 13087408144)) (node (lf 14362534022) (lf 7449731087) (lf 110016824868412175078228012) (lf 15772057652)) (node (lf 385069) (lf 134705007206597) (lf 16443547829) (lf 139653010145376)) (node (lf 4228358203) (lf 139103053766869) (lf 3178761) (lf 4228358203))) (node (node (lf 95118293082253) (lf 360328107062231048) (lf 9076870068535266164902) (lf 123155772080156)) (node (lf 120956816408724) (lf 53331750395977) (lf 110620845065368920025317422) (lf 15436636262)) (node (lf 7315267629) (lf 135804250415255) (lf 16980599003) (lf 16643981419)) (node (lf 516143) (lf 6510338139) (lf 3244331) (lf 516143)))) (node (node (node (lf 1335443) (lf 46734412128261) (lf 1843297) (lf 3195211)) (node (lf 12013723795) (lf 1695939) (lf 136904835899593) (lf 16107462768)) (node (lf 1466531) (lf 132506252353737) (lf 1085498367919587536) (lf 138551887888456)) (node (lf 62125695672337) (lf 8255152219) (lf 69826371108926) (lf 62125695672337))) (node (node (lf 13221798021) (lf 56630151028807) (lf 55531981545509) (lf 3285391)) (node (lf 46732801122309) (lf 14832738501) (lf 2056427) (lf 16644374648)) (node (lf 1368103) (lf 14698602707) (lf 2056419) (lf 15772336214)) (node (lf 29140413874196) (lf 68725987057741) (lf 2040033) (lf 29140413874196))) (node (node (lf 4899020807) (lf 127008023109831) (lf 57731273252903) (lf 126453501706256)) (node (lf 262152) (lf 16040730831) (lf 139104127590605) (lf 139650057355316)) (node (lf 1433773) (lf 9003002018649834406036) (lf 17114783975) (lf 131956697071716)) (node (lf 33539064504349) (lf 139103322218709) (lf 3277077) (lf 33539064504349))) (node (node (lf 113261375774854) (lf 119310502125765) (lf 66527500755045) (lf 131951865233436)) (node (lf 6375858209) (lf 62128917192777) (lf 132507192058063) (lf 16107724912)) (node (lf 11611185293) (lf 9076798002144061571222) (lf 16846119099) (lf 17046683755)) (node (lf 1597507) (lf 69825498701903) (lf 3178801) (lf 1597507)))) (node (node (node (lf 1409359877) (lf 97926681115943859833552900) (lf 53332622934096) (lf 3342667)) (node (lf 1946329107) (lf 1053962173398220994) (lf 9150666052579048063176) (lf 12080971828)) (node (lf 55528894275589) (lf 8855446076609906966728) (lf 811091) (lf 125358553464916)) (node (lf 3959857203) (lf 14832853147) (lf 17114833121) (lf 3959857203))) (node (node (lf 4765048839) (lf 56629748359175) (lf 468429893160960036) (lf 3187075)) (node (lf 117110136283283) (lf 1695823) (lf 62129722662957) (lf 13087703092)) (node (lf 10847144907794593103878) (lf 51132995625029) (lf 1728691) (lf 139652339056726)) (node (lf 4161159206) (lf 68725718556701) (lf 3187075) (lf 4161159206))) (node (node (lf 92918464454791) (lf 8486466157489704943750) (lf 495453140528414790) (lf 139647641436176)) (node (lf 102265051635858) (lf 16040845519) (lf 69826572574823) (lf 14228676692)) (node (lf 1433763) (lf 1761367) (lf 2056315) (lf 15435915366)) (node (lf 68723570810925) (lf 139103322218653) (lf 3326245) (lf 68723570810925))) (node (node (lf 936828446616682632) (lf 7969930299079227113608) (lf 66528037642341) (lf 1376419)) (node (lf 270353) (lf 101553901283135817486237712) (lf 8855513644349823500462) (lf 16913031292)) (node (lf 4228259887) (lf 123709622509781) (lf 68726792364093) (lf 139654083887216)) (node (lf 811075) (lf 6376087639) (lf 3277117) (lf 811075))))) (node (node (node (node (lf 1106053) (lf 1613893) (lf 8523604047) (lf 3293509)) (node (lf 3422724115) (lf 876621) (lf 128108608659657) (lf 14228414548)) (node (lf 53328528777233) (lf 132505178595473) (lf 62129722695761) (lf 123158724870216)) (node (lf 4228243471) (lf 136903762026697) (lf 1139548161054703836) (lf 4228243471))) (node (node (lf 4630814725) (lf 125907571875973) (lf 1013431976714764496) (lf 3342685)) (node (lf 1946329093) (lf 6241755205) (lf 893035) (lf 14362673238)) (node (lf 99517145063557) (lf 5704933395) (lf 2056437) (lf 136353669906516)) (node (lf 12550824083) (lf 53332555817045) (lf 2089201) (lf 12550824083))) (node (node (lf 10134610055) (lf 98531217821735768159698950) (lf 9003074085041039229124) (lf 11275468816)) (node (lf 810733704834072708) (lf 7449731143) (lf 68726792429613) (lf 125356405981236)) (node (lf 11342749833) (lf 46734747664404) (lf 16980549845) (lf 131956428636256)) (node (lf 2039989) (lf 123709890978005) (lf 3293443) (lf 2039989))) (node (node (lf 110512261177481) (lf 44535120437257) (lf 9076870068535266394278) (lf 13087506460)) (node (lf 51131384569883) (lf 53331750412361) (lf 69826438291535) (lf 15301640259)) (node (lf 1053944579064430754) (lf 6308945990) (lf 8523833403) (lf 139653412798566)) (node (lf 516155) (lf 1826911) (lf 3326247) (lf 516155)))) (node (node (node (lf 1204359) (lf 46734143692805) (lf 140202699612375) (lf 3227975)) (node (lf 10403094675) (lf 1679555) (lf 128108608430249) (lf 15436374118)) (node (lf 417827) (lf 132506252353741) (lf 508966138500743216) (lf 15772221512)) (node (lf 16040452239) (lf 1794139) (lf 69827176546398) (lf 16040452239))) (node (node (lf 13221601413) (lf 8412670172895966150788) (lf 8634112179769926238370) (lf 3309933)) (node (lf 5704425477) (lf 14832771277) (lf 1941739) (lf 1376363)) (node (lf 6641602578041397330052) (lf 14430150867) (lf 2056439) (lf 125358687682646)) (node (lf 33538661720085) (lf 68725718605853) (lf 16980517089) (lf 33538661720085))) (node (node (lf 13356032135) (lf 127008023060679) (lf 9003074083391570215076) (lf 109960827043856)) (node (lf 2214764553) (lf 4058707078566841466894) (lf 139104396091621) (lf 131953475846196)) (node (lf 876589) (lf 121510330671253) (lf 16443416757) (lf 126459138850916)) (node (lf 4094124083) (lf 121510733455517) (lf 3227913) (lf 4094124083))) (node (node (lf 112710479126669) (lf 468414498119122952) (lf 9076870067985174806694) (lf 126454307012636)) (node (lf 990878240020267148) (lf 62127843418185) (lf 110621361578709332567638062) (lf 1925187)) (node (lf 4094009381) (lf 135804653068439) (lf 16980598971) (lf 16644923512)) (node (lf 8523341871) (lf 53332690001999) (lf 3260715) (lf 8523341871)))) (node (node (node (lf 1597587) (lf 55531042021381) (lf 53332690051153) (lf 3244363)) (node (lf 12013756563) (lf 1794255) (lf 128108474212521) (lf 16644333688)) (node (lf 1859747) (lf 123709085524113) (lf 1007715) (lf 139651399532616)) (node (lf 1369121227842879504) (lf 6376087635) (lf 1148555360443678942) (lf 1369121227842879504))) (node (node (lf 1105927) (lf 43435608825863) (lf 59930162274341) (lf 3309935)) (node (lf 83418980840616371454885892) (lf 15906480325) (lf 1941613) (lf 16912810108)) (node (lf 3154436103) (lf 14430134419) (lf 2056403) (lf 131955757547606)) (node (lf 32988905898004) (lf 53332555702301) (lf 1974497) (lf 32988905898004))) (node (node (lf 4899020805) (lf 127008023044231) (lf 61029808365607) (lf 9664552976)) (node (lf 2147647496) (lf 14966972615) (lf 8855504637150434525356) (lf 13422362691)) (node (lf 1417379) (lf 9002984002601856041108) (lf 17114783959) (lf 136354743648356)) (node (lf 68723570860085) (lf 123709890928797) (lf 3178789) (lf 68723570860085))) (node (node (lf 1187857) (lf 110514274869385) (lf 66528037642343) (lf 136349911810076)) (node (lf 51681207517210) (lf 53331750363153) (lf 140203773452495) (lf 16643981379)) (node (lf 15906218149) (lf 9076770979996205891734) (lf 9372081034554964132026) (lf 17047576702)) (node (lf 565315) (lf 6510338127) (lf 3211569) (lf 565315)))) (node (node (node (lf 2483101701) (lf 117111747322053) (lf 53332622934048) (lf 3178833)) (node (lf 3556941843) (lf 1679437) (lf 9150666052579048063144) (lf 1376323)) (node (lf 10773132750418740527108) (lf 8855378520966094717072) (lf 811059) (lf 126458065109076)) (node (lf 3557187603) (lf 16846151899) (lf 2089213) (lf 3557187603))) (node (node (lf 9597689991) (lf 56630687948871) (lf 486445941139210276) (lf 3219847)) (node (lf 99516339626117) (lf 5436465223) (lf 68727060930637) (lf 109963242962996)) (node (lf 127005338443943) (lf 51132995624981) (lf 9224480056518695862450) (lf 125359358771296)) (node (lf 507954) (lf 68725718491165) (lf 3195139) (lf 507954))) (node (node (lf 110510650499207) (lf 1646665) (lf 495453140528414758) (lf 10940022812)) (node (lf 119857237680274) (lf 14966972559) (lf 62129856897103) (lf 14362001475)) (node (lf 1532079) (lf 52232641470535) (lf 8523849851) (lf 15772467302)) (node (lf 68723570810909) (lf 139103053717709) (lf 3162407) (lf 68723570810909))) (node (node (lf 114358941237388) (lf 8560226109437932765320) (lf 62129454227529) (lf 12080930868)) (node (lf 794657) (lf 123709085573321) (lf 9372026984762365821102) (lf 17046683715)) (node (lf 7449485359) (lf 119311441764553) (lf 68727664902236) (lf 138555109113976)) (node (lf 1614019) (lf 8523604059) (lf 3309885) (lf 1614019))))) (node (node (node (node (lf 1204357) (lf 46734412161093) (lf 123710025195735) (lf 3342661)) (node (lf 5570207763) (lf 876623) (lf 128108608659625) (lf 14362632278)) (node (lf 6509830161) (lf 123709085556937) (lf 508967238281003088) (lf 125357748158536)) (node (lf 7449600047) (lf 1117015867454570708) (lf 2089087) (lf 7449600047))) (node (node (lf 10000343173) (lf 125908377247941) (lf 1859683) (lf 3318163)) (node (lf 3557007381) (lf 7315497029) (lf 909419) (lf 15033761888)) (node (lf 125906229469349) (lf 6107619411) (lf 2007267) (lf 138552693194836)) (node (lf 837768498751226002) (lf 68725987057755) (lf 2089185) (lf 837768498751226002))) (node (node (lf 13355835527) (lf 118211393167559) (lf 9003074085041039229092) (lf 98965710602256)) (node (lf 10134634630) (lf 5302181903) (lf 110016382146554406048989228) (lf 126455917625396)) (node (lf 15637749925) (lf 50583239688212) (lf 16980549813) (lf 136354475212896)) (node (lf 16711590057) (lf 139103322218715) (lf 3326211) (lf 16711590057))) (node (node (lf 756683911430455428) (lf 57729796874249) (lf 8781695141208057757862) (lf 109961632350236)) (node (lf 121506572230805) (lf 62127843434569) (lf 69826438291503) (lf 15302418532)) (node (lf 3288703013) (lf 122610110881991) (lf 114248139091603012690067514) (lf 16107044971)) (node (lf 8523341883) (lf 53332690034775) (lf 3162411) (lf 8523341883)))) (node (node (node (lf 1335431) (lf 55530236715013) (lf 140202699579599) (lf 3342663)) (node (lf 12013707411) (lf 1794253) (lf 132506789388489) (lf 1335403)) (node (lf 1351843) (lf 123709085556881) (lf 16175194321) (lf 131954818023496)) (node (lf 130853629116558) (lf 6376104027) (lf 69827176546366) (lf 130853629116558))) (node (node (lf 11074183301) (lf 1630279) (lf 1876069) (lf 3211631)) (node (lf 5704687637) (lf 15906513101) (lf 1958123) (lf 1925288)) (node (lf 8412490009117514285188) (lf 14698586323) (lf 2023651) (lf 126458199326806)) (node (lf 32988906012708) (lf 53332555767885) (lf 2072817) (lf 32988906012708))) (node (node (lf 1122313) (lf 118210990497927) (lf 9003074085041038983332) (lf 116557896908816)) (node (lf 262164) (lf 14027448519) (lf 132507057823949) (lf 136351522422836)) (node (lf 876591) (lf 9003002018649834406084) (lf 9298276040562678857908) (lf 15301697636)) (node (lf 8254890043) (lf 139103053766813) (lf 3293449) (lf 8254890043))) (node (node (lf 113809185431687) (lf 468418346611163144) (lf 1908841) (lf 10469859356)) (node (lf 120956816359564) (lf 62128917192781) (lf 110621361574202983892762670) (lf 1597547)) (node (lf 7315234853) (lf 9076798002144061571270) (lf 17114816731) (lf 16912449643)) (node (lf 1040447) (lf 69825498701911) (lf 3309867) (lf 1040447)))) (node (node (node (lf 873787397950718084) (lf 97926090784102505085681668) (lf 53332690051105) (lf 3260747)) (node (lf 7748434236364146507923) (lf 1925327) (lf 132506789159081) (lf 16912769148)) (node (lf 1351717) (lf 132505178546321) (lf 1007699) (lf 117661971955796)) (node (lf 1466419) (lf 14967087323) (lf 17114833145) (lf 1466419))) (node (node (lf 2617319431) (lf 56630687899719) (lf 486445941139456068) (lf 3342703)) (node (lf 99516339626131) (lf 13758931085) (lf 68727060930661) (lf 17047027838)) (node (lf 6912598055) (lf 14698569875) (lf 2056371) (lf 136353804124246)) (node (lf 12148056213) (lf 68725987057693) (lf 1144052860462170336) (lf 12148056213))) (node (node (lf 4899086345) (lf 7896134315035445444742) (lf 56631493189671) (lf 131951059927056)) (node (lf 1269787) (lf 16040714439) (lf 9298240007368015970476) (lf 13423370312)) (node (lf 1532077) (lf 9003002017000365523092) (lf 16577781975) (lf 138553766936676)) (node (lf 68723570860061) (lf 139103322218701) (lf 3227941) (lf 68723570860061))) (node (node (lf 79724123619464) (lf 114912455614601) (lf 62129454243913) (lf 138548935098396)) (node (lf 270365) (lf 62127843385361) (lf 140203773452463) (lf 16644595832)) (node (lf 1433647) (lf 9076798002144061472918) (lf 2072701) (lf 136355548954736)) (node (lf 581699) (lf 8523620447) (lf 3326257) (lf 581699)))) (node (node (node (lf 4630585349) (lf 125907840344261) (lf 53332622835744) (lf 3277139)) (node (lf 5704425491) (lf 5436448837) (lf 9150666052579047833768) (lf 1597608)) (node (lf 10773348923200854310916) (lf 1728595) (lf 679987) (lf 14227955796)) (node (lf 483379) (lf 14967070875) (lf 17114800369) (lf 483379))) (node (node (lf 10134560903) (lf 56630687883271) (lf 125909316706469) (lf 3342715)) (node (lf 117108525670533) (lf 6376005711) (lf 68727060930605) (lf 116560312827956)) (node (lf 127004935774343) (lf 51132995510293) (lf 16712114405) (lf 126458870415456)) (node (lf 409638) (lf 105180088500219139439820828) (lf 3227907) (lf 409638))) (node (node (lf 110512261111943) (lf 40136939708425) (lf 468430992672604198) (lf 11275567132)) (node (lf 119859250954395) (lf 16040714383) (lf 62129856897071) (lf 14362894422)) (node (lf 1925295) (lf 51682885648454) (lf 8389615707) (lf 131956831289446)) (node (lf 68723570745373) (lf 121510330736797) (lf 3211559) (lf 68723570745373))) (node (node (lf 114358941237384) (lf 8560262138234951729288) (lf 66527500738633) (lf 1335363)) (node (lf 6509830161) (lf 132505178595529) (lf 9372022478413690945710) (lf 17047249022)) (node (lf 4228243495) (lf 136903762043093) (lf 68727664902204) (lf 139654620758136)) (node (lf 1630403) (lf 69825364418639) (lf 3350935) (lf 1630403))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd7a2b3c4ab0acd 0x33a3c1c23d07da 0x15742c84785815e 0xd823c4c1ef0f0f) (w 0x145c1a0478b8642 0x145c2c8478d8afa 0x1e46246827c8f1f 0x8b62a5854d0459)) (q (w 0x6c23c9c3f106c9 0xdba3cac199015e 0x6fa3cbc555081e 0x1e223ccc45f0a3a) (w 0x149c227479b87ee 0x175408f44498892 0x113e00185b90b76 0x34a3cec4db0b1d))) (q (q (w 0x14640de479f80ae 0xd823d1c5910f43 0x14a41a847a58a3e 0x6640de435186b2) (w 0x1e9e190834286b3 0x16023d4c55506e5 0x100c1b047ab8aba 0x14c41bb47ad8642)) (q (w 0x1024123837186e2 0x30c111835486ef 0x1b4426686c48a63 0x10a422d47af8d9a) (w 0x16842d587808f63 0x1ed631e86128f67 0x1dfa3dbc4750a15 0x1ece3d9877d0b3a)))) (q (q (q (w 0x11a23dcc51b0875 0x9341ba47bb849a 0x1efe2ae858c8f7b 0xd7c3e0c5170b19) (w 0x1f1610e834e8f87 0x163a3e3c3210689 0x1d440b247c98aba 0x4860878121024e)) (q (w 0x102c3e5c24f06e1 0x1f3e239873c8f9b 0x6ea3e8c1990365 0xd420c0c1850302) (w 0x12d42c24185843a 0x17bc31386188fa7 0x1f0a3eac1510512 0x5a163c2c70596))) (q (q (w 0x17242f842cb849e 0xcb41a945f182a2 0x1f5e28e843a8f87 0xd4a3ecc4db0b25) (w 0x5a3edc3e10a8a 0xd4237bc6950dee 0x1f7610e83df0172 0x8840dc853b06ad)) (q (w 0xb2a3efc54d024e 0x101c3e542cb83fe 0x1f8628f83448f97 0x13fa2f7c5ef02a1) (w 0x3641d047e385ae 0x1e3c1b047e5866e 0x1f9e0cc81b08f1f 0x12dc2c147e983ba))))) (q (q (q (q (w 0x1fb61cc853c8fd7 0xa0a3f7c3df0309 0x112a3f8c2e3009e 0x15cc29e47f38442) (w 0x1fd6179841e8ae7 0x13ac14487b50c5d 0x1fde10282688f6b 0x16fa3fcc1990375)) (q (w 0x5d426b47fb8c72 0x18523fec4450896 0x1fee14480030ff6 0x18523ffc199035d) (w 0x145421c48018c72 0x201610583409007 0x1112403c2050681 0x14740dd480989a6))) (q (q (w 0x1e603680789017 0x10da2e3c5c90b8d 0x20361a085c98a36 0x15f2407c2050889) (w 0x15ac29e48118aba 0x205607e841c9027 0x108240bc20b068d 0x6640df481985e6)) (q (w 0x20762b881649037 0x198240fc3ef06c9 0xb8c21048218152 0x17042df80029047) (w 0x17060e486b68b7f 0x20960d9851f0685 0xd8a413c4b70af9 0xccc2b948298642)))) (q (q (q (w 0x20ae153857c8ae7 0x1f4209ec13d02c9 0x72434d482d815e 0x15c40d2853c905f) (w 0x20c617982688ae3 0x15f22f5c5eb02a1 0x15f2419c3430a2e 0x145421b48358a32)) (q (w 0x185630a8288906f 0xd0441cc5170b01 0x20f605783469077 0x20fe105847d04d1) (w 0x352420c5370371 0x72435a4843809e 0x211e05781b2908b 0x69a410c0af1041))) (q (q (w 0x3f43c24095812a 0xbcc17c864c9093 0x212e02b86448c9b 0xa426c5190b21) (w 0x7022dcc5bb0b72 0x40c20e45bb83de 0x214605787a6909f 0x157441348538762)) (q (w 0x2076259881c90ab 0x33a42bc22f1051 0x147c0df48598132 0x8a4225485b86c6) (w 0x217e05580d490bb 0x2186099822f10b5 0x1602431c06b00f9 0x219e0d888658a32)))))) (q (q (q (q (q (w 0x21a605381dd0361 0x274067486b8332 0x21be114835090db 0x1fc03b82b10635) (w 0x21ce196837290e3 0x21d625f81db0afd 0x21de22582b5088d 0x21e60d9851d0871)) (q (w 0xd8c43dc51b08b5 0x21fe26d858c90fb 0x592440c3bb0685 0x10241b7488389ee) (w 0xccc203836e910b 0x222619a8374910f 0x1f52445c2d709f9 0x1e22446c4e509ce))) (q (q (w 0x145422d488f8806 0x224e25b857e9123 0xd9244ac4b70879 0xdec4394897846e) (w 0x2266201878690e7 0x9c244dc04308d1 0x155c236489d85ee 0x171e2e38002913f)) (q (w 0xdc2450c55308c9 0x155c23448a3880e 0xa02452c42b0906 0x136c28448a784a2) (w 0xbde17b850c9153 0x322455c42908bd 0xd4a064c0cb001a 0x10ac23140cb87a6)))) (q (q (q (w 0xa244008602915b 0x5cc09748018432 0x69a015c10f0056 0x12cc2ba412f8226) (w 0x13fe25784fe834f 0x96a27cc4af09f1 0x12bc27d425b83fe 0x9660ff825889f7)) (q (w 0x95a216c2030859 0x7f4116425783fe 0x8ae0fe822a845b 0x5021bbc38106ed) (w 0x12bc27e41418222 0x135625684d489fb 0x4b226bc4ad09ad 0x43c098412d821e))) (q (q (w 0x15d625787e28263 0x222a04ac1d10129 0x129426541d1895e 0x132625284c88997) (w 0x4ea263c4a5098d 0x7e4195413b8216 0x86e0fa821a8657 0x90210cc1f50431)) (q (w 0x7dc122424183ee 0x90e0fb8242848b 0x13b208ec1090239 0x7d410b44ed894e) (w 0x13be25384ee842f 0x47a275c4a709d5 0xe043e6411f8212 0x1f8e2a487f28f9b))))) (q (q (q (q (w 0xb1a3f9c54910b9 0x129c44642c787fe 0x426084844e90bb 0xa227c5c50005) (w 0x170c00145bd8b7a 0x170e2f381508007 0x5422e2c5e902a1 0x184414441518bda)) (q (w 0x17a630982888bcf 0xa222f6c6170511 0x186c14446118c32 0xcae30f832a8513) (w 0x17722b3c63f0acd 0x18ec30445dd8c76 0x170e31d85c28c13 0x16f22f3c63b0bcd))) (q (q (w 0x18f42e245bd8c7a 0x17a631e85e88b8b 0x175a2e6c6390b99 0x18e42f045d78c72) (w 0x180e31c86028bc3 0xa306c6390c19 0x18cc0a840038c66 0x17b631985ec82a3)) (q (w 0x18122e7c6270b9d 0x189c22746058c4e 0x18463138610889f 0x17922edc5ff0bb5) (w 0x17fc2e845e58bfe 0x17de2ff85f68ba3 0x5a149c293002d 0x7f400b42018402)))) (q (q (q (w 0x17fe377801683fb 0x5a0f9c1f3002d 0x80c00b41ff83fe 0xa3614680168407) (w 0x5a14cc299002d 0x1b9c00b46138d3e 0x186636b80168c2f 0x5a30dc6db002d)) (q (w 0x1bfc00b461f8df6 0x18ce37980168c4f 0x5a31cc6df002d 0x1b8c00b463b8dd6) (w 0x18fe35d80168c7b 0x5a325c64b002d 0x5414d40178cca 0x1996340829a802b))) (q (q (w 0xa6a005c00b0535 0x1a4433240118022 0x10b608a842c8537 0x17fa04ac1130129) (w 0x19fc0f945ff8d1e 0x80e08a820283e7 0x185a309c67b0c25 0x1a0c30c46178d16)) (q (w 0x186e342861a8c33 0x189a30fc6970c3d 0x1a4c31946278d32 0x18e634386388c67) (w 0x18f231dc68d0c75 0x19f431f463d8d12 0x190e321864a8c7f 0x113200bc65d002d))))))) (q (q (q (q (q (q (w 0x1f5c0d7464b896a 0x123c11082828cbb 0x5437b46658626 0x1a063b6800b0022) (w 0xa0234fc1ef06b1 0x16fa35dc313092e 0xd841b283290472 0x1b3426d86c68daf)) (q (w 0x1b3423d86c48db7 0x1d6423d877a8dbf 0x1c5423f87588dc7 0x11ec24087068dcf) (w 0x11cc23d875e8dd7 0x1af423f86c48ddf 0xbde24082f68de7 0x1bee21c85150af9))) (q (q (w 0x1bfe19283230ff5 0x6c2383c2f304e1 0xbbc14447d78fc2 0xfac20e47e185d2) (w 0x222e0f787a28ff7 0x223625284a70a11 0x132e308862d0995 0x1612457c2a7068d)) (q (w 0x6840de48419082 0x22ce1d283409163 0x1fea45ac025068d 0x27c06748b7874a) (w 0x22ee28f81bc9173 0xdba2e9c0030ba5 0x91c3cb48bd86fa 0x22fe1ee87c48f2f)))) (q (q (q (w 0x116a460c09b089d 0x6ea461c42909b6 0x4431348c58a32 0x141a463c7750016) (w 0xbbc21048c9896a 0x23360f485909197 0x10da467c33b0a41 0x1b9437c88d1896e)) (q (w 0x1082469c1f503f6 0x17e40f048d58762 0x12dc1d886fa8bf3 0x23662f385f891af) (w 0xb615b802d0455 0x153406080ef06ae 0x2376255857c91b7 0x30446fc37d06a5))) (q (q (w 0x238e2b0858091c3 0x14c2472c5550b29 0x5f42c745318a9a 0x7d41a048e782f6) (w 0x18a426448e983f2 0x239a475c4a50bce 0x23160bd8179118a 0xbee17d85e70c39)) (q (w 0x18762ab824d06dd 0x8c10b85c70c0d 0xdf41b9460783ea 0x17dc14448ed865a) (w 0x5ec0bc81c091df 0x237625288dc91e3 0x23ce26182111019 0x10e205ac5d30169))))) (q (q (q (q (w 0xb2422d45d38852 0x23de14f821691eb 0x10f247cc429086d 0xf0a47dc2a50552) (w 0x16fc311809f0136 0x1bc247ec6150bda 0x237a47fc6f90b5e 0x129c2c648df865a)) (q (w 0x16bc3bd49018956 0xcfc30349038b3a 0x1de42d28780920b 0xaa421b49039206) (w 0x24261268462920f 0x9f2485c32d06ad 0x5a42bf490d862e 0xcb4470490f898a))) (q (q (w 0x20dc2bf48e18a9a 0x244e01981fc9223 0x243a48ac2f504e1 0x185a487c4c51006) (w 0x245e00580150022 0x1ef248cc29f0681 0x3aa48dc32d06fa 0x43c489491d8132)) (q (w 0xa7c151880c9227 0x12942548436923f 0x248e2b2858e9243 0x24961aa82b307c5) (w 0x1e32493c01503fd 0x131a494c29f0546 0x18e2495c6110c5a 0x1ccc00a800b0022)))) (q (q (q (w 0x24be10e827a925b 0x1612498c3230681 0x83c136456d8ada 0xdf4196861c841f) (w 0x24ce12682808c3b 0xc2434049358912 0xacc115493785fe 0x244a49cc35306aa)) (q (w 0xfa4308493b8022 0xc8c459493d87e6 0x1dd400a88c69167 0xcb41bf8352918f) (w 0x250605480ce927f 0x10824a1c3b10839 0xedc20e42f185e2 0x251e1178378928b))) (q (q (w 0x25261d884b71019 0x252e06080c3002d 0x249e123824f124d 0x1da400a80110c65) (w 0x253e3f08420929b 0x14c24a8c0bb03fd 0x157c2be4953865a 0x252e05d894a92ab)) (q (w 0x7fc08988130535 0x62c0a048138406 0x10b20a0c46908c6 0x2ec1aa442d8962) (w 0x256601f827a92af 0x8024adc55d0f39 0x1b4077495d866a 0xac29d81b892bf)))))) (q (q (q (q (q (w 0x14ee30782448057 0x47248ac0571229 0x14c06949618bb6 0x2596054888092c7) (w 0x1b6247ac23311e9 0x175c08e496791d2 0x9a4029824492d3 0xec120496b84e2)) (q (w 0x864302862c8483 0x4e40df462d898e 0x25be2f7844f12db 0x7dc0fa82690da9) (w 0x25ce1fa841e92e3 0x4724bac40d06dd 0x244070497782de 0x41c17a841e81c3))) (q (q (w 0x25ee26d87be92f3 0x11224bec20b04d9 0x10444d497f896a 0x226e25a84368083) (w 0x2606354847b0d61 0x10824c1c3f10839 0x8cc22d498585f2 0x11e4355423389ba)) (q (w 0x180410c49878d42 0x11d435842198b72 0x1fd24c5c6ab1313 0x1204358498d87ee) (w 0x26462158446931f 0x184a4c9c32d06e9 0x14324cac0c30176 0x13842c6499785e6)))) (q (q (q (w 0x266e36b86149333 0x8c4163c2c70599 0x175c30a42cd89c2 0x23be4778194933b) (w 0x1ada4cfc32d069d 0x8841a749a187ee 0xdec3e149a38706 0x227602b889c8f87)) (q (w 0x269621484710871 0x269e1d383e70839 0x26a620482fd0849 0x26ae1c783950685) (w 0xc6413580570c91 0x19260fa81f705c6 0x26b60fc81f706c5 0x26be372847b11a5))) (q (q (w 0x7d40fc80af0689 0x26ce0e1869c9363 0x1be24dac9b10d72 0x169c2d886fd0aba) (w 0x26e6215853c936f 0x26ee1a7803106a5 0x72434e49bd8a82 0x270604880c6937f)) (q (w 0x33a474c3b111d1 0x271608189c3814e 0x14824e3c9ad0db9 0x157437e49c98332) (w 0x26dc29049cb8b4a 0x33a4dbc1fb03f2 0xdec4e349cd81ee 0x26de0cc89b6939f))))) (q (q (q (q (w 0x274605f822306a1 0xd4a4dbc9b70d71 0x20c24e9c3730a46 0x20c60fa81f70902) (w 0x1b724eac5a50df9 0x20c436a837d06c6 0xd4c4ebc1f903ee 0x7d423d843693b3)) (q (w 0xc4c36a49db83f6 0x1b644d886b893bb 0x276a4efc5450a8e 0x155c48449e1896e) (w 0x5400581f293c7 0x279e2ab837493cb 0x1ef2096c1750259 0x8841aa47bd8aae))) (q (q (w 0x5024f5c6d513d3 0x278437849ed890a 0x40c06749e18b6a 0x27c62d886e113df) (w 0x1ba41be89c10f79 0xcb423f84730daa 0x7744f886f89383 0x16124f9c0a70fce)) (q (w 0x1bc24fac54507c2 0x1be4469855d13aa 0x10dc25a855b13ea 0x7ec29086e503ea) (w 0x27044f9866303f2 0x26b44d886dd0db2 0x1b944d986b90332 0x7e42ad852091a7)))) (q (q (q (w 0x175c08f49c183f6 0x198c05389f08baf 0x23405f81f293ab 0x1b844ec88fe93e3) (w 0xf844f8835306f6 0xcb42a4857713aa 0x26b436e89b10db2 0x275c41889ea93ab)) (q (w 0x152419689cb0de2 0x272c2d386e09397 0x27c4290855d0dfa 0x26b436e81fb03f2) (w 0x272c43486629397 0x26c436c89d50df2 0x26cc35c819911a6 0x192632489dc91a7))) (q (q (w 0x32a4e5c42b0fc5 0x26fc37a40cb8a8a 0xdfc1b948d391a6 0xacc1aa49d58aa2) (w 0x24941a942b386a6 0x27763cd86fc924b 0xdca4f5c4d908b5 0x1352025c36f0096)) (q (w 0xdfc02542b5856a 0x5224f8c551065a 0x133422349f3809e 0x27e6024837493ef) (w 0x27a24fdc2210889 0x151445f49e98a92 0x1bf245fc32d06fa 0x27fe2ce89fd83de)))))))) (q (q (q (q (q (q (q (w 0x27a41cf80e701b9 0x1524110804b069e 0x155436c832d06fa 0x1be42db89af11d2) (w 0x104c006850113fe 0x16944fe40e78dea 0x39e07389fd8de2 0x39c36a883113f9)) (q (w 0x16944ee40e78dea 0x20c437888ff13bb 0xf9407e80f493fb 0x1e6c37e85550096) (w 0x23a436c832d06fa 0x3f41fb80f493ff 0x27fc37c859d0dfa 0x35c07389fd0daa))) (q (q (w 0x1bd44d686dd11a6 0xe7c06e40d7937e 0x3d617f828281cf 0x1b824dac9b50db1) (w 0x1bc24fec0d70b62 0xb8c32489710902 0xc3421246498daa 0x25c605489cc861b)) (q (w 0x148c4d189e10dc9 0xcb4073839b0096 0x25c436c80c901ba 0x1b844fe86f9001a) (w 0x26fc37a88d301ae 0x1f2c4e340e78cc6 0x1b8400680e701ba 0x1e22073c8d301ae)))) (q (q (q (w 0x271e37e87cb87ca 0x1b7412787cd06e2 0x23844db47cd935a 0x1f3406489b507aa) (w 0x1b844fe86f901ce 0x1092064c8d301ae 0x3741cd839f0c92 0xe8c1ea896681bb)) (q (w 0x10942d389c681cf 0x32406e864901ce 0x1b844fe86f9001a 0x26fc37a88d301ae) (w 0x3244e789b48193 0xd42064c0d70dc2 0xcc41a940d78442 0x39e30e86e881bb))) (q (q (w 0xe6e376801113c9 0x112a324c4950d39 0x26cc4db47cd8856 0x6644e0858491a7) (w 0x26de199804a9367 0x2024e0c3a30841 0x140447f49c780da 0x23fe46986e113ba)) (q (w 0x1fc606a87f10841 0xd3c04c83a301fa 0x1524110832d13d2 0x192436c86dd13ae) (w 0x20c436a88e9135a 0x234c37088ff0de2 0xd3a474c9bf0dea 0x275c110832d07c2))))) (q (q (q (q (w 0x1be44ef88310daa 0x1bc44d686dd11d2 0x1bd446986e111fe 0xe8c48e49cf937e) (w 0x273c36c8967068a 0x7d40fc81030cc6 0x32646986e10192 0xd3c04c83a30fe1)) (q (w 0x275c110832d06aa 0x192436e80c9136a 0x277c41886d5135a 0x23fc37888e90df2) (w 0x26fc37a88d30dc2 0x23844f786628193 0xd144d986d90d72 0x20c436a81f90132))) (q (q (w 0x26b436e89db096a 0x234c37089af13be 0x1b9447f86f103ea 0x19264df86f50192) (w 0x26b436e832d13b1 0x1bc406489af13be 0x1bd446986e111fe 0x1ae2470c649137e)) (q (w 0x238436c89b11082 0x277c4ed84b50c92 0x7ec21d8117135e 0x23fc378847b03ea) (w 0x26fc37a80c90dca 0x230c1f280e683f7 0x1e5c08186fd083a 0xf2c1f0839b0cc6)))) (q (q (q (w 0x259c4eb88bf065a 0x26bc36e81fb0746 0x324372847b135a 0x23fc37888310daa) (w 0x1bd446986e103ee 0x88413c40c9937e 0x39e12382ff091e 0x267a0fdc25906dd)) (q (w 0xccc1b9439b8442 0x198e29c84448c93 0x14e4225812d0889 0xc4c141412d8a52) (w 0x1b960c184ec8dab 0x21061e98545069d 0x116a461c0f91289 0x18413d48d388f2))) (q (q (w 0x23863d281be80c3 0x4400580150c35 0x9544ae48e98e42 0x23fe2ab837106e6) (w 0x118a074c06d01d1 0xe3c144491d8aa6 0x155c48d49458552 0x79c0f687d49237)) (q (w 0x15f4152826892cf 0x8ca4cfc4bd05da 0x15b40b2423388ee 0x28c05985c68adb) (w 0x20ee1d8883a935f 0x26c617e83070021 0x26ce23c84810ebd 0x1c8a4dac7a50379)))))) (q (q (q (q (q (w 0x29c057867307c2 0x1da4005894c937f 0x270e07b89c2929b 0x273e1ef83cd1299) (w 0x25d21cdc5490735 0x107a4bac5550666 0xf443e249d781fe 0x175e2eb85ea8f8b)) (q (w 0x13ea4ecc16f0b05 0x6ba27dc18d05be 0xd8a4ecc1db13b2 0x254a4edc1bf0076) (w 0x12dc37d495386fa 0x1f063e0836093bb 0x277e196837d13d1 0x42e086810b037d))) (q (q (w 0x9a2086c42b1211 0x14d41bc4909854e 0xfbc2c645358b2a 0x40406a49e18aba) (w 0x27f626c850693cb 0x27fe2a4822106ad 0x11124c1c0fd1305 0xb8c20f42af855e)) (q (w 0x15240164a0187ca 0xb61a980ef06a2 0xd4a304c6090c01 0x150449f4a038a92) (w 0x275619689d4927f 0x19921cdc37d0735 0x11cc45546658706 0x268e2a489a29157)))) (q (q (q (w 0x2512073c37d01cd 0x11cc2e94945894a 0x26a61c089a88ba7 0x2342265c4a50995) (w 0x59c48748d188f6 0xb361ff82cc921f 0x119e233852f08d5 0x247a235c3b911e5)) (q (w 0xee449448f38542 0xb3617382cc923f 0x24a6359805f0ded 0xa22444c08b1111) (w 0x23021d2c3a5075e 0x24ea052c10b014a 0x42c10c48c1802a 0x8dc19483628433))) (q (q (w 0x4dc0e5896e9277 0x281608581bf037a 0x5f40bd880b08b9 0x202e3a8891682f7) (w 0xd8248bc51b0685 0x179c503c3e7064e 0x10da504c2170c02 0x82628d82090972)) (q (w 0xd4a061c0c312a1 0x9ce061835704e6 0x86414483ab0681 0xd024a8c10b0b8e) (w 0x1cea505c3b91056 0x1c3a506c3f707e2 0x1bae375875308fe 0x1e3a4d2c4b71349))))) (q (q (q (q (w 0x224a3c7c40303de 0x3fc32048039006 0x12bc44140ff81f2 0x1c3a441c55308da) (w 0x132217ac2f905ea 0x146c21d843702de 0xd1c10686fe941f 0x42c2bd84bd0686)) (q (w 0x155420583789423 0x5e40c1850a9427 0x266628b899882f3 0x132a420c37b1081) (w 0x132e283850b02d6 0xdc2195c3950655 0xdc21cac049009a 0x221a50ac03f0086))) (q (q (w 0x18250bc557049a 0x100c3e040618446 0x286e1fd83609433 0x90a50ec7a10b1d) (w 0x2b42e38a1f8c1e 0x22e406980cf0072 0x84c1a24a218216 0x182c2f485bd015a)) (q (w 0x704458803b0486 0xfec1b18a2101e6 0x84e08583210f16 0x42c1fc83ff0fa9) (w 0x149c29c835687f7 0x107c150841c9443 0x2176085885c9447 0xa2dcc10b0b71)))) (q (q (q (w 0x42c2de40038216 0x1bfe08586fe8b7b 0x16fa2e3c10b0b8d 0x42c22745bf8216) (w 0x17be08585ee889f 0x17aa2f8c10b0be1 0x42c2e145eb8216 0x171608585c48b87)) (q (w 0x1b5a0a8c10b02a1 0x42c3ea46d78216 0x241608589048fab 0x2d247ec10b11f9) (w 0x42c30340b58216 0x25be085896e8c0f 0x259a4cdc10b1335 0x42c4d749678216))) (q (q (w 0x42e08585d6935f 0x4ea2ebc0b90c25 0x188a512c44f0bc6 0x272c3974a278bda) (w 0x4324e5c7030e5a 0x113c2f7410d890a 0x28ae0ba85129453 0x172e02c85b90b95)) (q (w 0x18f2516c2f30a15 0x1d0c00a800b0022 0x28c62e38288945f 0x28ce172823104d1) (w 0x28d60df851d08b9 0x28de09b81ed0ff1 0xefa09ec1110279 0x42251cc5e70c42))))))) (q (q (q (q (q (q (w 0x4260d781b10042 0x1f543e481830ff1 0x7541dc83ab12ce 0xafc2834a3b83b6) (w 0x10f251ec4e10b1a 0x9542344a3f835a 0x1852520c557027e 0x219a521c3ed07ce)) (q (w 0x28c2522c3bb0162 0x9c13d4a47840e 0x27ea524c22306a2 0x12c42568549090a) (w 0x292e04c87d093f7 0x90a526c48308c9 0x1112527c6150c1a 0x12c425682210a92))) (q (q (w 0x294e07d80d294a3 0x7ea52ac0af01a1 0x7ee2a889f1065a 0x1dc252bc4bf0fa9) (w 0x12545284a598b3a 0x225c390870d14a3 0x7543f34a5b8f16 0x297e083842094bb)) (q (w 0x118a50fc5c7143d 0x278c399846510c2 0x1482430c4af0962 0x2340ff45898b12) (w 0x48422340318062 0x12b40b1815f0ea2 0x21340dd408d8962 0x57e45d83628243)))) (q (q (q (w 0x26ea0ddc32d1081 0x21061e98545065a 0xd1a45dc0af0fad 0x102c2ca4a61835a) (w 0x232531c4af0966 0x472046c7510a96 0x5c421c4a658042 0x15242234a6782da)) (q (w 0x157c1d5857c94d3 0x27e602689f894d7 0x18de27685f10c6d 0x1f52536c3830d75) (w 0x7243574a6f89be 0x29ce2ae857e94e3 0x3b2504c0251411 0x12e43ea4a7581c2))) (q (q (w 0xbb42864a778976 0x29ee023825894f3 0x25ba53ec20b0689 0x2a060558a7f813a) (w 0x2812541c1c30d5d 0x1dd2542c09d03b6 0x25dc21b4a878f36 0x2a1c3b849778876)) (q (w 0x16d43a185a50b5e 0x2a260cd81ae950f 0x16323b4ca870ed1 0x24c2543c3f309ca) (w 0xd7a498c20b0756 0x2a2e11b832707f2 0x33a46fc54511bd 0x23e43a84a8d91fa))))) (q (q (q (q (w 0x298e2aa8a62951f 0x2a462af838f0af9 0x14f2549c0fd1285 0xd640cb86cb0a9a) (w 0x1c8454ac32d037a 0x155425884b31526 0x15840ea857e952f 0x1dc42d887429533)) (q (w 0x2a760f787749537 0x2d254fc1690fa9 0x8243864aa18036 0x121c24685e90ea2) (w 0x4ec23385df08de 0x12bc43f89990eba 0x1abc3b486ed0946 0x28124ccc5170266))) (q (q (w 0x10e42848169004a 0x1d4425b889311a2 0x1d7423a8a5b08b2 0xca44cc87751106) (w 0x8bc28b851b064e 0x1e94099817f0076 0x564470836506c2 0x12c425181630d22)) (q (w 0x1da454d86af0dda 0x28164da8a710eda 0xeac551c4bf12cd 0x128c3d5857f0772) (w 0xa22552c55d0dda 0x15f42f88323097a 0x2bc51d81db0686 0x128c55281c30d96)))) (q (q (q (w 0x15743b486af0dda 0x2a6a51dc1e703da 0x1d0c53187750f12 0x2182502ca050e66) (w 0x12cc54a4861891a 0x169c3ba4a638962 0x11d44f1875c952b 0x1db425884af08de)) (q (w 0x5ac28349e394e2 0x282421b4aa58a16 0x1bb425185d30852 0x2a72504ca710eda) (w 0x1dd23b8c7710b3a 0x1dc63b887a314b2 0x12dc2be83b31411 0x225c52d823d0ea2))) (q (q (w 0x26643ba88830eba 0x8bc01d8517064e 0xd941b0813302fe 0x5644da878b11c2) (w 0x1abc25881630d22 0x5663b48a050ee2 0x104c28085870b6d 0x1da450287710aee)) (q (w 0x2a3c3ae416394e2 0x12fc430839b11ee 0x1f54386801b0c06 0xe8c1d382e90c2a) (w 0x288c3fa80cf01a6 0x7ac0f2841d083e 0x1554549872101fa 0x1bb425181630eea)))))) (q (q (q (q (q (w 0x1da450287710d5e 0x1dd20b1c1590e66 0x1ccc0b18787152e 0x5663b88a0502b2) (w 0x278c390878b0e65 0x1d743a8870d13f6 0x1db423a847b0902 0x5660ac876914e2)) (q (w 0x58e15082a90a0d 0x10822dbc2390b7d 0xfdc3ba4691875e 0x1dc654d815914b2) (w 0x220e01c803710b5 0x1b2a47bc3f102b1 0x17142ef49999506 0x15f41508506940b))) (q (q (w 0x21d44b34a09897a 0xffc1fc858b1412 0x56437684a30aba 0x2a541ac87690ee2) (w 0x1bb63a187331332 0x1d724ccc2c304d1 0x29664ad8a630aae 0x47a4ccc2bf1331)) (q (w 0x175425b857b116a 0x7b451d85c3147a 0x1dc42ae87690946 0x2816502813a916b) (w 0x76c0ea88b50379 0x1dc43ca882d015e 0x26450148b58332 0x16040d887510746)))) (q (q (q (w 0x280e3b487711126 0x22d654188b50d95 0x1d4403a8a510639 0x142c2f984b7032a) (w 0x7b42c585c30a0e 0x140425182970522 0x1da43b881590d5e 0xf542128a5905c6)) (q (w 0x280c0ea81dd0ce2 0xdec19688750332 0xf942ae88b50e42 0x1d0c3b4877102b2) (w 0x2a5454186cb0dda 0xfdc0ac40758e86 0x23dc03a429180ea 0x1d4472873280eb))) (q (q (w 0x12bc25982910eea 0x203a03ac15907ca 0x2bc43087c70a46 0x278c4fd87330e42) (w 0x1d44046870d0d96 0x11d423d84810eba 0x12c4256807508de 0x29c43b687690d5e)) (q (w 0x2361908a0a80eb 0x21ba0acc5650f39 0x145422e4291817e 0xbc214bc4db10fe) (w 0x61c28542f18766 0x5fc0c3845c863b 0x12b6171827a8947 0x1ee2257c1710a19))))) (q (q (q (q (w 0x2cc2df44b18416 0x19c608b87d08967 0x1abe2e3823f06c5 0x1b2e10889070681) (w 0x1efa1c9c3930a41 0x188c1e046ed858a 0xc4c1c343c18bda 0xa221c3c27f04fa)) (q (w 0x24c4121470d9436 0x90e2e3860f0512 0x33a109c2390425 0x1c861908343082e) (w 0xa242e880fb00b1 0xa9410582151106 0xd1406780d11356 0xc841b182c30686))) (q (q (w 0x1b2c38645d18f16 0x1ab434e84290d5e 0x1e2c19083630586 0x1cce1f886a68d97) (w 0x84c12147438b62 0x1ad419083630586 0x2b404f86cb0e86 0x1e2c34e86ad0ba2)) (q (w 0x1e2c3a186b508d6 0x115622a85208487 0x1432235c5070ecd 0x123c1c346cb82d2) (w 0x7c12f8800870f 0x26ac1b180d10586 0xd0c1a282a50f16 0x1ab434e825f8642)))) (q (q (q (w 0x246421047438486 0x10ac2a989ec8ea3 0x8fc1fc86ab0d6e 0x1a8410c8801006a) (w 0x8bc35486ad0d3a 0xe943a843f98586 0x171c38647518512 0x1ab434e83f90472)) (q (w 0xd8c161809f015a 0x1d0c121878b0642 0x171c357821287f3 0xfe41a0838f0512) (w 0x27c05686ad0d3a 0x1e2c19083630586 0x204435a42138e86 0x5042a985b10d6e))) (q (q (w 0x8fc355842b090a 0x282a1fcc22f006a 0xc8407981bd0a32 0x15840b481e08e1b) (w 0x1ac404685830a1a 0x1c34069804f070e 0x113c2fe85b10d6a 0xa7c15386a107f2)) (q (w 0x1564102833f040e 0x1a740d4835b0672 0xd8c117809f015a 0x90c354878b0642) (w 0x84c3a180a90d4e 0x90e2d886b4811b 0x84c04683410772 0x1e2c1f883210d4e))))))))) (q (q (q (q (q (q (q (q (w 0x84e2bd81b4811b 0x5460f181510bf5 0x2bc356869d0ba1 0x1a7412f808d0d36) (w 0x23434d80af0d5a 0x12241898278811b 0x12ac254852083c7 0xfe6490874e870f)) (q (w 0x122615e82c50a0d 0x18522b2c5651199 0x11222fdc3b90756 0x2a22386c4cd091e) (w 0x16c43a5474383aa 0x29323b4c59d0ebb 0x1db62a9842b09e2 0x1dc621584830889))) (q (q (w 0x1b1c3d786cd0a86 0x1d40b247758d8a 0x1e7603a87fc82cb 0x42005c0750015) (w 0x1d400a401180ea 0x1ebe03a8926802b 0x15b23dcc0751361 0x1d4460456d80ea)) (q (w 0x1d603a813c8f8f 0x141c286817d09dd 0x1a4c3b6868c827b 0x13be088868b0d32) (w 0x17e23b6c00b0c7d 0x7943ea45f98b86 0xc1c17e88c68ffb 0x54008863a901f)))) (q (q (q (w 0x19413d48618016 0x22d6246827890df 0x1d12046c1c30119 0xd0a460c5a70b4a) (w 0x276a466c6d3015e 0x241e4d788f78332 0x1db600a80110ed9 0xfc405785a70d85)) (q (w 0x2336190808d119a 0x134609184d1088d 0x1f523d3c8cd0f4d 0x5430948cd93b2) (w 0xc8448349198016 0x248628c81ae920f 0x4ea3e6c4870f99 0x2bc361492788ae))) (q (q (w 0x26ae49085809263 0x10ea4d7c23906c5 0x2bc36649b18852 0x34c44188fc93b7) (w 0x220c2e349e3815a 0x33c06988b9015a 0x17462e8825e93db 0x70401d85bf015a)) (q (w 0x20a44f680f31162 0x152c09387cc93db 0x17ec4f6828893f7 0xb0c3d3838f0772) (w 0x278c39049ed9052 0xb0c1c78417075e 0x166c36147219052 0x1e9c4f686d10e42))))) (q (q (q (q (w 0x162046c08d0d72 0x3ec10582150072 0x33c12f836301a2 0xc841a285fb0b9a) (w 0x2340d489310802 0x8563d383b10dc2 0xa941c784010781 0x1b8412fc321068a)) (q (w 0x1e9c1f889311386 0x85610a808d0352 0x14822cdc0c913d9 0x16f42b385df124e) (w 0xd1405980a3120e 0xd8c0f581e5054a 0x10041ac83c1037e 0x104c3d3838f0b36))) (q (q (w 0x66419088f7042a 0x47a059c08d0192 0x159c2ea85210866 0x76404485c70b72) (w 0xd1401281d301ca 0x2c41dd87d10362 0x23dc0cc80c90166 0x1e9c1c78321011a)) (q (w 0x1e9c390875c811b 0x2342cd87810dfa 0x4448c408d8f16 0x2ce0bf813a8163) (w 0x232072c08b0c7d 0x834523408d8f5a 0x27c05685c6841b 0xf06271858e842b)))) (q (q (q (w 0x14222b3c16f035d 0x178430a459b89c6 0x1c860b6811e8b9b 0x1b223d3c2a104d1) (w 0x241e04686ad0386 0x12a425583211391 0x9f2046c907011a 0x136c4484907840a)) (q (w 0x133424884469123 0x20de41b88269233 0xd922cdc8e70b35 0x1172493c3ed047a) (w 0x137e26f89e3826e 0x163a4f6c4bd14ad 0x5e45124a038306 0x282e3d6877e82f3))) (q (q (w 0x34a51dc0371449 0x7243674a47809e 0x1122526c08d0386 0x342528c4cf043e) (w 0x13642334a5780a6 0x95e27a825694b3 0x6fa52dc4fb0b29 0xeac3ea4a638266)) (q (w 0x10cc1a24a718772 0x2342d38a0a8867 0x1eb43a54a838b66 0x23454187470b42) (w 0x1eb4429877c8f5b 0x26123d6c08d149a 0x7243d64985820e 0x8fc11e8a308f5b)))))) (q (q (q (q (q (w 0x28a609c8a289507 0x97a52cc22f14b1 0x19d212fc6f501c6 0x15dc428825f1386) (w 0x5b40a8425f815e 0x1eb412f878a90a3 0x1e2a12fc08d149a 0x33a12fc25f07e2)) (q (w 0x8541d247ad81fa 0x8360fa820c9513 0x1dda547c2e911f9 0x112a54ac75508fa) (w 0x11a2112c2250256 0x150c4fb4a978092 0x13de27b846493ef 0x5400580110c31))) (q (q (w 0x2a760e186b09537 0x1c8641687210f29 0x12ac25489c90d91 0xc84255c9ad0ba2) (w 0x19ea554c0af154f 0xfbc4984aab8386 0x2a9e2d88aa70f16 0x1e2c1f781c30d4d)) (q (w 0x1d4c23a874c955b 0x16c45568aa6955f 0x70c55486d2954f 0x2a9e553859d0d6e) (w 0x154c0b2807509ed 0x13de10f880882cb 0x202627884f3118d 0xf3e2b583cf0b09)))) (q (q (q (w 0x264252cc13314b1 0x137453749918906 0x285e1c08a1694df 0x2102086c5570219) (w 0x123c528484186f6 0x2416152890494a3 0x2462104c47d0411 0x152c11249198a86)) (q (w 0x1bfe0fc86fe844b 0x22a250dc3271435 0x7d410c48a988ea 0x7ee1bf81fa8433) (w 0x287a3bac5770ee9 0x15341394a1f83ee 0x7d60fa880084e7 0x27b2400c1f7149d))) (q (q (w 0x129453b49ed894a 0x29de0fb8a82949f 0x5ea537c4a714dd 0x79c491417b826e) (w 0x1bfe37f89509507 0x28424a8c1dd1489 0x92c13e4a11894a 0x2aa60b88508948b)) (q (w 0x9f2556c0a90cbd 0x1aa2558c0d3009e 0x1a82559c6a108fe 0x11cc3b2498f931e) (w 0x11cc3634ab58eb2 0x1f3c39f4ab78d8a 0xfb44418a1e8f9f 0x1a2c239868c9573))))) (q (q (q (q (w 0x1a6427888a09577 0x80a278c111022a 0x228600880150016 0x1b1a377c6ef155d) (w 0x1c22557c6cd08ea 0x6ca55ec70f08ea 0xbc1a8419d833a 0x2b0611487f3157f)) (q (w 0x1f8a561c1870b85 0x1132562c42b090a 0x2b1e2a284d3044e 0x2b260b781670a19) (w 0x2b2e1e583dd0d01 0x1fce21581290fe5 0x7660e981d90bdd 0x1fd2566c2ab0455))) (q (q (w 0x7c21d4acf81fa 0x2b4e1948a2495a3 0x177c19483870b89 0x5b40e5813b144a) (w 0x1f9c0bf801d1106 0x1f441ac81bf01a2 0x1f0256ac0c90332 0x296640f88e114b2)) (q (w 0x1b4a56bc0b90c7d 0x2b5456cc78f0b3a 0x7b45694adb88a2 0x3244da88e106c2) (w 0x29661f78a58936b 0x6fc569c03b06c9 0x2b7e240850695bb 0x7f206bc38301ad)))) (q (q (q (w 0x89c14d8011002a 0x7e41af4ae18452 0x180410d41f783ee 0xa7e14f826c83f3) (w 0x26d2300c0fd0d85 0x1da24dac8e115a6 0x1f9400a47698f1e 0x18bc4a2813c95a7)) (q (w 0x16f42e383611032 0x1c1c51989af019a 0x1f6c1a8831f040a 0x97424082f30712) (w 0x274055809906b6 0x200209ec3e10826 0x288c069803905d2 0x283450d8793083e))) (q (q (w 0x1dcc228835b01fa 0x19e43bd813d0ef6 0x1e3c228877f0dfa 0x4f63b48adb014e) (w 0xd8a3edc3a31305 0x4f24a2c3611572 0xe4547413d8b3a 0x260c069841f1446)) (q (w 0x3f41f887931436 0x4f436c871f0e46 0x2b6c0558aa70aee 0xaf447e413d8ed2) (w 0x107c511803911fb 0x1e4c50d898301a6 0x1dcc37e8a0d01fa 0x15dc2cc89af86b6))))))) (q (q (q (q (q (q (w 0x1da456d80ab0f1e 0x26bc3a5413d827a 0x16a4055878f0aee 0x4f42cb8adb027a) (w 0xd822cbcad9027b 0x198c4f443298652 0x15142668221091e 0xf2c197834e8b33)) (q (w 0x8dc35045a98a8a 0x3f442c466386ca 0x26be19382888ed3 0x19aa519c3f1112d) (w 0xf745174a8f9386 0x26cc55e43dd8796 0x2ae60e186d29367 0x80255ec08b0189))) (q (q (w 0xed42104ad98536 0x213a56dc2eb076b 0xbbc1da484f87ca 0x236c01580ee85df) (w 0xed651383c28057 0x13aa1e1c9010ee5 0x1f82275c58d030e 0xea620f841d0752)) (q (w 0x11ae25284a708d5 0x9bc134801f0435 0x236e299846c8437 0x289e055809d0b8d) (w 0x1074511832711f9 0xf0c1b28361083e 0x34c441801b141a 0x3241ad8577019e)))) (q (q (q (w 0x9f21e1c0fd0b3a 0x2b4247ec4950442 0x1f8a506c85f0236 0x7c21e4ad1892a) (w 0x120438a401f803a 0x12043394ae38ef6 0x70c2cb4ae58cce 0x1d9423c87148b2f)) (q (w 0x1b1c23c86bc95cf 0x2bae1e186a695d3 0x136c50c4aed8b5a 0x2bb4358859d0d6e) (w 0xa0c021827895db 0x2bb657686aa95df 0x1622578c1c30cf9 0x70c361435d86ba))) (q (q (w 0x22a60b388a88b13 0x2bce17f83090015 0xd72107c055041d 0x136c43e87c108ae) (w 0x6640df859d0e96 0x16bc3a283c306b2 0xd761e185890786 0xd7423a85af0e89)) (q (w 0x162c1b2435d8786 0xd720afc15f10fa 0x1b1a1aecaed0b62 0x16743b2869f0386) (w 0x2baa1aec35d15da 0xd762d8835d0b2e 0x1a0a1e1c1b70291 0x25222c4c68b08fe))))) (q (q (q (q (w 0xdba2cbc47d0416 0x11a24a4c40b0702 0x11aa575c24d091a 0x22b2576c76705e6) (w 0x14a41b744f389e6 0x2bd607980ce8a53 0x234e25484a711a5 0x1e7257bc0ab0b7d)) (q (w 0x36a57cc5230a5e 0x45429e4afb82c2 0x4c57d4afd8226 0x2bfe123836e95f7) (w 0xdec42080c50195 0xb5c0c74841865a 0x2c0e10588f89603 0x2bfe204838115fd))) (q (q (w 0x78a582c1f10781 0x253443081fd0f5e 0xe0400880150016 0x24b455388e890c3) (w 0xdbc29c846c91d3 0x148c2944b078aae 0x2c2606383708a53 0x1654169850f0635)) (q (w 0x2c2e24a84488a1f 0x247627a82531239 0x2c3625f84b70211 0x2c3e069801b019d) (w 0x8fe09c823f10b5 0xd3a42dc88d0ecd 0x117a446cae107a2 0x2c4606980370072)))) (q (q (q (w 0x1f0e2a680c10f85 0x2c4e0ff820106dd 0x27b258ac1c90c25 0x141a58bc5610abe) (w 0x4542344b1994de 0x155c1268b1b8222 0x10343b64b1d8d0e 0xd743604b1f881e)) (q (w 0x454088889e9643 0x240098612913f 0x151457e4b23801e 0x121c3094b25865a) (w 0x1e9e15287a6964f 0x227a2b4c5691649 0xe8c2c1489f849a 0x43c5344b2586a2))) (q (q (w 0x10d45924a69822a 0x15542b44b25840a 0x11e43f186828ad3 0x2ca608a810f08de) (w 0xa6a595cad10c25 0x29443194b2d8666 0x11e423a8abb0d06 0x43c00780090026)) (q (w 0xb0c3ea4b2f88a2 0xb6416f85349663 0x28c25942df8aaa 0x14d619283428967) (w 0x2ca455d40a38146 0x123c3f14b2988a2 0x962599c115021e 0x7bc4ad42cf859e)))))) (q (q (q (q (q (w 0x4540878876966b 0x204a43bc44709ae 0x4c2368253165a 0x454088800f0012) (w 0x2326464844c9027 0x19ea596c23106c9 0x2ce634a8b378392 0x454087815510ed)) (q (w 0x8bc3fb844c90ef 0x652269c4d30fef 0x5f459dc5c50bea 0x12dc0ea850d0a0e) (w 0x2cfe1f88686967b 0xa2402b85f70329 0x19fc20b83b301a6 0x3f42104b418d1e))) (q (q (w 0x243c5488b411687 0x141c0be8acf0592 0x12dc179847d0a1a 0x3c00480130c2e) (w 0x252c0dc4b418d2e 0xecc3ea8a990cfa 0x3c089857d076e 0x2d16347867f021e)) (q (w 0x8bc5a3c0c706f1 0x12d4226820504d2 0x15241f28115021e 0x4c0048639065a) (w 0x1b2c5a24b49801e 0x2b3c1798b490afe 0x156c280887708de 0x2431c832d15fa)))) (q (q (q (w 0x2d042a4800f0026 0x2b844644b458d2e 0x45408782bb0592 0xfac5a248c98a92) (w 0xcb457e856f1192 0x4c00486390aaa 0x152443b846f001e 0xbcc5678b410a02)) (q (w 0x14340be85069193 0x2b3c17988c91692 0x1554280887708de 0x3c00980090c72) (w 0x2b3c1f88b410a92 0x2bf414a81a69193 0xcb40b0855103f6 0x7b44f68ade83f7))) (q (q (w 0x7ec37b87c903ce 0x24009863b09b6 0x1a5c12e867f001e 0x1fdc23641fb8d32) (w 0xa5414784fd09ae 0x7ec2ab8afd034e 0xfbc1f98639065a 0x11bc464869907d2)) (q (w 0x14045a0854910ee 0x3c004801302aa 0x56c08a8111021e 0x2b3c1f282f302c2) (w 0x7445938b1a82c3 0x56c28085571026 0x4540878ac70a8a 0x1a641f7863902c2))))) (q (q (q (q (w 0x3c0098009159e 0x17d40e585c4834f 0x65457887e7143a 0x29a4138849f019a) (w 0x12d41538819130a 0x2b7c0bd82a90982 0x14042ac87b70996 0xbcc12e868f0cfe)) (q (w 0xfa421781610aee 0x136c23b8acf07e6 0x2400981a70c76 0x1a520d3c699001e) (w 0x69e0b081a70b56 0x293a0e8c569167d 0x1bdc26f8adf1506 0x18ec21484db0b56))) (q (q (w 0xfcc1f482f30cfe 0x69c30b847d0d32 0x4c567816103a2 0x293a0fdc00f0012) (w 0x163c56f81e703da 0x1fe401b813a8553 0x24f41378af10bc6 0x119414e822f0942)) (q (w 0x138c2c5881308da 0x4442ac82a909b2 0xbcc347867f022a 0x185c23e83f307d2) (w 0x2bf42ad8451034e 0x18e419681fb0aae 0x9740e8869907de 0x4c0048acf0a02)))) (q (q (q (w 0x2ce40b08545001e 0x82400d8a3082c3 0x19fc4028817064a 0x2b3c4cc88b30d1e) (w 0x11f4138883f0072 0x2400986170416 0xbcc0b08685001e 0xebc02a8a8c8037)) (q (w 0x9c401c801b082e 0x165c459883f1332 0x4c30b847d0416 0x1a3c33f800f0012) (w 0x5843428acf05e6 0x11b426988128037 0x136426d868d0aae 0x2cdc37b84810996))) (q (q (w 0x18e42ce869907e6 0xec434b8aa70a86 0x24009838f075e 0x454088810f001e) (w 0x1a1456782f30cfe 0x6e00d842f02c2 0x58610384bd0f19 0x6c0d3c2f31685)) (q (w 0x227c16d861c8037 0x5fc2b18a4e83a3 0x10dc2c687d90aca 0x185c1028429052e) (w 0x10741d1839b069e 0xdf433f83e501fa 0x136c23a82bb065a 0x6c34181d10c76)))))))) (q (q (q (q (q (q (q (w 0x2c2400780090026 0x6c341837d048e 0x18e42b486990a8a 0x3c009800906ba) (w 0xe6c26a858483a3 0x74414d83cb0ad6 0x55428088bf0a8a 0xd7431c801b0d06)) (q (w 0x3c00980090dee 0x2bc0dc867c83a3 0x7ee08781130132 0x116a104c4950c25) (w 0x19f2120c45d0482 0x33c05781fb0a8e 0x7460e8868501fa 0xd820fdcaab0cf9))) (q (q (w 0xdf430186871486 0x146c1a88297842e 0x10e41d183b3040a 0x1a3c33f86fb087a) (w 0x4c004861b0d06 0xecc14b42a9801e 0x224c2c18b250a2e 0x186c15481ad1222)) (q (w 0x12dc0fd80af0156 0x1a0c347867f08f6 0x1bdc0e886970036 0x26400780130012) (w 0xa5e1d3895483f7 0xc7c3c186af0512 0x135c14e82b913fe 0x1a1c31d844d096a)))) (q (q (q (w 0x277c56285490442 0x2bc055809d0c36 0x3c004801302aa 0x1a3c33f8115021e) (w 0x6e20aac0990d2e 0x1a2c0aa867d0a96 0x44c280809903f6 0x74400d8683021e)) (q (w 0x14642bc81b082ab 0x4540878b2a83f7 0x4c004801b0d06 0x8242244115801e) (w 0x1a0c0878347040a 0xec441984b50036 0x55434581150d0a 0x1a5c00780130012))) (q (q (w 0x137c2f7411583a2 0x1f9c214811903aa 0x123431f863b0fa2 0x1642e781490386) (w 0x1a0c3478111021e 0x5540e886970036 0x2437b811508f6 0x13c591800f0026)) (q (w 0x16408380ce80b3 0x55406881550002 0x22ac246868c8003 0x172c01b80390292) (w 0x33c0688107009e 0x1a0c33f8111021e 0x55408a8b230002 0x3c00980090dee))))) (q (q (q (q (w 0x3f406a40018036 0x11ec25b8001003e 0x74434b8155022a 0x3c00480130dee) (w 0x2400986130392 0x102c4394001801e 0x7e1ea80c48037 0x6f40f785a70d31)) (q (w 0x4561ea87c280b3 0x5561e883c50535 0x2aac31f819900b1 0x1a2400780130012) (w 0xeac2c040018002 0x16625f8b170faa 0x7461b78a0104f5 0xd42104c8b7129d))) (q (q (w 0x11a431d42a990b2 0x7fc101846f08ea 0xc5443743ab8002 0x117626d8a1c862b) (w 0x113a0b0c3b902c1 0x13f21dcc09f015a 0x113e23484630316 0x202a24fc3f7145d)) (q (w 0x15341a744a18c96 0x11ec3ce880a8983 0x202a265c50108de 0x134e23d84cb0a96) (w 0x256c31d8557168d 0x7fc30f878707ca 0x16c40f780010402 0xa64149828d093e)))) (q (q (q (w 0x4cc090449f8002 0x18ec26c855708da 0x80c24f87d90b26 0x48600081ef03fe) (w 0x746069804f03a1 0x8040ff81fd06fa 0x3f43fa8a9b0aaa 0x189c2058a2f07ca)) (q (w 0xa3414982990242 0x167430f449f8002 0x3f424f861b1286 0xa4c1f2840b145e) (w 0x189c000828d0532 0x8040ff8b470242 0x48431385550002 0x124c29f879c8243))) (q (q (w 0xe141ae86f68927 0x152424a834f0f3a 0x1eb4517449f8406 0x414c828d0526) (w 0x135e1f687d489ab 0x107c1d381910326 0xbe44c282f10a1a 0xe9c26b4191820e)) (q (w 0x108420f817d0766 0x172a0c9c5070a1a 0x2c4450680d310da 0xb8c3c8863b0852) (w 0x190c03281ff03fa 0x187c25b8a990322 0x484496847b06ba 0xa6454d85ff03e6)))))) (q (q (q (q (q (w 0x184c000828d0526 0x1434487819285e3 0x2a640f985ff05e2 0xd7430f84b708f6) (w 0xa341498121125a 0x24820c9c0010532 0xbc643a81db0232 0x106428e8b3d035d)) (q (w 0xbc425b86fb0872 0x145c20b836089af 0x14fe25b88930b06 0x14fc2b1c1ad09a9) (w 0x2a640c8819309ae 0xd7423d861f096e 0xe141c186f7145e 0x48449681f30bfe))) (q (q (w 0xa3414982991536 0x3ec32141918002 0x40fe81ff062a 0x184c54d84d5019e) (w 0x414c828d0526 0x185c0c883510132 0x8040fe8501093e 0xa6454d8121125a)) (q (w 0x184c000828d0526 0x5c0ee85828327 0x160a24fc3a307aa 0x12dc24f86fb0ac6) (w 0x1bdc30b861f08f6 0xe8c2a085490a8a 0x26426a449f8326 0x8040fe8355003e)))) (q (q (q (w 0x424f81930352 0xd7424a879c803f 0xe140c886f71016 0x80c280849f003e) (w 0x2a6c090892d03fa 0x414682930532 0x4cc40d401f8c26 0x1bdc12f83ab0323)) (q (w 0x1404405849315f2 0x2a6c0fe85ff0406 0x23a4496861b0c26 0xa3414c8121003e) (w 0x132a0c9c0010526 0x80c37b825f0a9e 0x186c49681fd0bfe 0xa3414c812111d2))) (q (q (w 0x10bc0e480010526 0x7c30981a90326 0x11bc24c825e8327 0x48449685ff0326) (w 0xa3414982991536 0x7c30d86130002 0x7c0e3863e803f 0xedc4a583568327)) (q (w 0x17520e3c54d0746 0x4740de85071586 0x234413e802505c6 0x20d40e7816d0a2a) (w 0x12dc37d8583104e 0x7fc280879d0c2e 0x261432180650a9a 0xe0c5178201038e))))) (q (q (q (q (w 0x134c2ff8a4d0c36 0x80c0fe801f0c7e 0x484496835d0c3e 0xa6454d81930dee) (w 0x73e000828d0526 0x4742ea84df0b85 0x160c2b0802514ce 0x1bec41388f90852)) (q (w 0x123430b863b096e 0x28bc0e381cf092a 0x187c54d82010706 0xd742698a4d0c36) (w 0x80c0fe81930dee 0xa341498121125a 0x18fc2ff80010532 0x40406741c7803e))) (q (q (w 0x3041f183150c86 0xd3c1aa80991296 0x293430d854d038e 0x64c37b835d09a6) (w 0x8040ff81fd0406 0xa6454d8121125a 0x18fc000828d0526 0xe141a7401f803e)) (q (w 0x7e00f86128203 0x29f421e81ad1221 0x1f6c1a741938416 0x8040fe8a2f0712) (w 0x1204046861b04ba 0xa341498121125a 0x2c5437b80010532 0x29c43341c7803e)))) (q (q (q (w 0xe8c1ea801703ba 0x15fc08b84a0839f 0x24b212fc1b51126 0xa34149812115aa) (w 0xfea18ac0010532 0x11844ad8a0902fe 0xc5411b84db10fe 0x157443a825f03aa)) (q (w 0xd5c04c85a70c4e 0x7cc2ff8203039e 0x23430d820103fa 0x24b41ae861f0902) (w 0xa6414682930242 0x7c58a86f70002 0x8dc0af41cf838e 0x2c5437b801f0902))) (q (q (w 0xa341498121125a 0x1f5212fc0010532 0xeb40eb81df0b36 0xd5c4a58315877a) (w 0x209c25b88930746 0x97c31d89fb0c2e 0x7cc2ff855d059a 0x23430d820103fa)) (q (w 0x24b41ae861f0902 0xa6414682930242 0x7c58a86f70002 0x8c42e6813a84bf) (w 0x97c2d38626859b 0x71c30981cf0c7e 0xb9c4d788f6838f 0x1364283813b05da))))))) (q (q (q (q (q (q (w 0x17fc101863b08da 0x18fc29181ff03e6 0x152430b84b70a9a 0x7c240808d0c36) (w 0x2c5437b835d0c3e 0xa341498121125a 0x4ee09980010532 0x8dc49d820f12dd)) (q (w 0x17ac2f885e10276 0x6641ac81bf02fe 0x2a6417881f30bfe 0x18fc2a48617096e) (w 0x23430d81c70a9a 0xd7430f801f0902 0xa341498121125a 0x2c5437b80010532))) (q (q (w 0x486204804a803f 0xd8a09dc4070095 0x1e3c3bf41c78a2e 0x9e4157879c839f) (w 0x27b40ef857e841f 0xc54449425f8be2 0x12dc2ae8811147a 0xbc604e85bc855f)) (q (w 0xd0218ac3b10f01 0xecc21043898962 0x94c27943ab85d6 0x124e0198abe875b) (w 0x12664f482210259 0x289224fc3ed06c9 0x7243bf44a1813a 0x29c3e844b18d6e)))) (q (q (q (w 0x22c01f80c68997 0x231c407837704f6 0x1a643e283c50f5e 0x1ada269c37d065a) (w 0x11bc573842b1482 0x1adc094862689ab 0x49c35b44d589aa 0x19e2279c6d309af)) (q (w 0x1b4c060853f93de 0x45c269874b1496 0x2641cd82210a92 0x134e39489df005e) (w 0x45c26b87d10da5 0xb5457044d78132 0xcb447f8375072e 0xb6c1b7454f8aae))) (q (q (w 0x1dea2b0c55708c6 0x27436945638fea 0x1adc30a81270b7e 0x107402982eb07d6) (w 0x33c0698b0f0842 0xe8c38a86fd0ee6 0xcb407e84d306a6 0x15a6394854909ae)) (q (w 0xf5433c84cb09e5 0x15e62a48353022e 0xe8c2b482e50841 0xd4c2bc874b01fa) (w 0x135c19684d30e2a 0x144a2b4c7290a92 0x28c2182c65b060a 0xb94175838d0106))))) (q (q (q (q (w 0x1f1c313805300aa 0x94c12a826d04d2 0x1dcc2ab8379045e 0x15e601982050dfa) (w 0x6643e88a850ffd 0x15435b81270da6 0x1d9408b86fd0ee6 0x185426382968b17)) (q (w 0x2ac0ed85bf0c56 0x13cc3e887ff013a 0x9b417282eb0476 0x1e042c5870704e2) (w 0x10bc08b86fd0ee6 0x89c2bc8765040a 0x1c542b4837b0e96 0x131e394832d09a6))) (q (q (w 0x2b840388b0106f1 0x4cc1e7856d0a5a 0x29c0df867913ea 0xcb434c81990fa2) (w 0x49c09186d30a92 0x110c08b84c70d6e 0x81448a865b0692 0x1c542b4837b0e96)) (q (w 0x158a038c72909a6 0xb6c16880fd0a26 0x15242c2856b15c2 0xdec3a584d30e2a) (w 0xf9439483490886 0xb6c18243cf8ad2 0xedc0758678860b 0x1f1c1cf80fd083a)))) (q (q (q (w 0x1e041f2874b060a 0xc1407e8562860b 0xf9410289150886 0x1c5403883cf0e96) (w 0x89c1bd84d709a6 0x1c62b487290692 0x1d440481a50ae5 0x1d62ab88a508c6)) (q (w 0x1f9406c8537012d 0x1d41b382530f8e 0x1b4c3e880a70cf2 0x135435b81270246) (w 0xd240388ae715c6 0xcb408b843f044e 0x12c426b84d30a92 0x19e2038c7290ad2))) (q (q (w 0x1f4446380a7079a 0x49c03a86d304a6 0x1dc435b8175099e 0x2b9c57184d50856) (w 0x13ca03ac549022e 0x258c2df40d983ba 0x3f421082eb0c2a 0x2ac15d86fd0ee6)) (q (w 0x49c36981b3013a 0x19e41e688c70d6e 0x20d42c1855f01b2 0x12d426687810afa) (w 0x242c1d18715022e 0x1d2c03884d70a92 0x1ca4269856906f6 0x1f4404e8af681b3)))))) (q (q (q (q (q (w 0x60c276863112c6 0xde4117845f08b6 0x3f420e83e511ea 0x45c37e81270da6) (w 0x1adc28083a3065a 0x1dc429784270eca 0x1d438a80d9088a 0x1c426b85491216)) (q (w 0x134c2b4837b0e96 0x116a06cc7290962 0x107426c83e5128e 0x14bc21387650a26) (w 0x19e422287710206 0x3641ef82b9055a 0x242c03a83a3065a 0x1d2c03884d70a92))) (q (q (w 0x12c4269856906f6 0x69c3bd40758e52 0x1c448583a300ea 0x134c38a84d70a92) (w 0x1ca42b4837b0e96 0xdec07e874a80e3 0x1dea03ac7290ad2 0x1c5435b84911032)) (q (w 0x15a41bd874b09a6 0x1c4220890b0746 0x1d426b87290a92 0x5a44cb890280e3) (w 0x7ac4b781db02e2 0xd640cc87ff0396 0x34c0678055013a 0x3f435b81270da6)))) (q (q (q (w 0x45c37e877308f2 0x1d2c25884d30e2a 0x1d6394856906f6 0x121c369819108d1) (w 0x1c41b4836b024e 0x1d43b2842b0ad2 0x1d654b814080e3 0x2a038c0710d6d)) (q (w 0x221206cc3df079a 0x1f1a0bac55704a6 0xf144e9419186ee 0x37a0d2c32d080e) (w 0x25e313809701de 0x25c12a89b10ec9 0x5cc3e3821d0dce 0xdcc09882d502ae))) (q (q (w 0x14ac2a6834b06ea 0x8143ac81170a46 0x25e0d2832d0066 0x25c15981911271) (w 0x25e019832d034a 0x37e3b28ab51361 0x1d6419681170f7a 0x10441b94191840a)) (q (w 0x8ac291828b051e 0xcb404b81911272 0x29d433c40978066 0x1b4c09884cb02ae) (w 0x15341a5828f056e 0xcc08b89390456 0x3b426586788323 0x38608b80e101db))))) (q (q (q (q (w 0x2441cf804b0c4d 0x55c0b980e101da 0x15341a586d30262 0xcb401981170a46) (w 0xe5c30e80de81c3 0x45c06f40ed8eb2 0x50c23340df8eb2 0x123416882db0502)) (q (w 0x1ebc3e380df0c3a 0x874070835301da 0x45c34c80970322 0x25e0198205065a) (w 0x122c03d818d09f9 0x1d94099846d08d2 0x14742138429037e 0x13c02b843b0cb6))) (q (q (w 0xdac1b480fd01a6 0x20c313407b840a 0x258c0bf8255144a 0x6fc0de8379161e) (w 0x1d2c37e841101fa 0x147421487650aae 0x81419681170876 0xadc155807b0066)) (q (w 0x8ac3a5828b051e 0xdf41bd87150dce 0xcc3ac8117012e 0x19c40db86d28067) (w 0x1ca4019807b8132 0xce35b80710962 0x2bac1cb808b1441 0xfc0a188c70c4e)))) (q (w 0x9fc17f83090052 0x246c126861d04f2 0x1b8c55a837d0aae 0x34a04bc46f0dce) (w 0xc4c3a580df820e 0xe184f2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1335409),(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,9408947486809692741782),(15,80273342496881),(21,4949472510447701009447930744250516),(22,66498890031626629909029012),(24,7342691439533838475398),(25,9371914371677306208340),(32,9076843046387410083975),(37,9076798002144061571207),(44,170159961016954809447304348015367813546030),(48,65289853509024612403519621),(56,9371977431967694045268),(58,74357498236005667501834391),(60,7674768858908179153032),(61,139649050910846),(70,66527433515093),(74,12081062043),(75,42207613787939310970045407296706519145),(81,50583239565331),(82,1823994134915096582),(88,119860593524904),(89,1324114369768120326),(90,207993875794555023565875363844),(97,7859209291242790887558),(100,67),(101,9335065929974743187604),(107,8449622216635707891860),(108,995412629462950021),(110,9003002018649833898131),(111,6509699080),(112,42207877501355026656426621098143129608),(114,6641507992001781465140),(115,8892362086054467592393),(116,8117490716677812420753),(122,72846340893922941463986312),(127,85771571437601),(128,75264635273027666491023556),(132,247607957346947703477347958790),(133,32040223829836485148057604),(134,1071983720276877513),(138,1013428127954018461),(142,1315079681447600132),(143,1315106069726666756),(144,74357239914028594649227399),(150,70126147096801536703266948),(151,102266662445202),(152,1026919682631049348),(157,74357239927539943622721671),(158,1139537711398051893),(160,74357498236005667501834374),(168,37480611392548597035008028),(170,1013431426489106595),(172,572019281995743291),(175,572014334193623110),(176,563012081533165641),(177,508967238012477517),(178,631419546256495266526410383522),(186,8523409190731657134287),(188,2292169807571370293487072987627524),(189,57181517258799),(192,3355828239),(194,8117540287063462060180),(201,309517654655852341341196984373),(206,29139474219027),(221,1139534415213011140),(227,8255103046),(231,139654620708951),(232,4990007617582793550699446296911904),(236,14905446626656480772125),(241,72846304040972138493558980),(249,80273342496835),(250,262473514794756239832910438404),(251,6308945987),(252,14315123807345938309124),(253,563017579627978772),(254,887298196832829572),(255,896305396087570564),(256,950348591616016516),(257,124804368744580),(260,1010193228122421060965390368800),(262,262470492295739760873408970758),(263,41875631369449486008200264007363903684),(265,4612176961917619044372),(266,1842018981268070406),(267,11953868503918762827780),(268,30225949719762040749342724),(269,802216581217963559589350285382),(274,8560320698774204096645),(277,1026932878649892996),(278,1103494072113733764),(281,508963389319012425),(287,6912925703),(288,807170154911494033511581073480),(289,15100870780),(290,12027736550504854511622),(299,77077839584549018143350918),(300,1035941177416278150),(301,1035945575865442438),(303,556722723944823243670832252445381093605405),(313,544758000333999643855835906182),(324,15053020595190753755202),(326,923326993851793540),(328,8449599696438547423365),(329,932334193106534532),(331,68726725288027),(332,986377388634980484),(333,119860593524899),(335,3837287601237500936200),(340,990910679573102624),(343,314474553079791146386330239005),(346,1080994217999245484),(355,38387453479846891496267846),(357,7933005284632488460420),(358,144296673057056455053620468518749787709446),(359,1035942826683719814),(367,9408839394920540323983),(375,508960089374457885),(376,14499438108649581494276),(378,1080973868241920017),(379,4464621031974131597329),(381,2271892346101135253292025345753104),(390,8892344075504718643405),(394,9372080965826292457557),(398,4169432579004298559535),(404,6308945939),(405,14757823148216879308818),(424,990910679573102740),(428,507957),(430,16979533911),(440,999917878962077846),(443,1013428127551529110),(451,7181320242),(452,31435797966661147733557284),(457,441403896880578610),(458,999917878961823879),(461,1031445275377049801),(466,123314344747336099095494722),(468,1010193228122421062063626649629),(469,563003284903239712),(470,74357830281905344760963279),(474,2515281262251981731506388558430236),(476,1824004582758588422),(480,572024230469156911),(481,8560104494653659848840),(494,9335061429123894853728),(508,125351507066948),(509,2576128491667288936085707345477676),(534,15436906723),(537,3726688205987186515988),(548,1062977070777794724),(551,628947897750361596845895565510),(554,4501505510174120886311),(558,69826572509246),(563,1071984270166769830),(565,131948576833616),(580,508966138500735047),(585,990910679572848773),(588,4706086069875033720009534223843460),(591,53332153065542),(592,252559717245803276298761584644),(593,468430992672546863),(597,810695767387422740),(598,7969898772232433369169),(599,4169432579004164341805),(600,17046683768),(601,14647097636781151133702),(608,8117540287063797563573),(612,13429788193594314162220),(616,73753367372096930460311721),(623,508963939410526255),(629,906210496653181138927253831743),(630,13503584177088541343790),(631,734156016010969188),(632,1085495069048594558),(635,76473561146694288360972489),(636,1144046262788341966),(637,131957436235919),(638,1144046262788145326),(639,1144045712428351662),(647,631424986976076867163420983496),(660,1103503968993730758),(664,7969952822025367494789),(666,50583239294995),(669,15053002578593220976646),(671,1144000075715584020),(679,38386103597323469354081110995491799172),(688,574474002033400409435856822470),(690,8523595835),(691,490925348289396781),(696,77078097897519442973646995),(698,1144045712428294318),(708,1026930677142986857),(716,76473450452711899523522708),(724,1139531116745236676),(731,119989097659022580941733892),(732,1751936540138848260),(733,1040422),(735,1787965337157812228),(736,17047691390),(737,1751958533056086060),(738,1769972931565568044),(739,1842008532686258180),(740,486445941139333188),(741,21763099804354644795244548),(744,477429394961874964),(745,544994935452770340),(747,7859069666459330330756),(749,3350821),(750,3186983),(754,3350823),(755,14352044320389790793794),(756,14499618272979467206722),(757,1783483730447679532),(758,14794766178158820032578),(759,1819512527466643500),(760,1842030525603495980),(763,3350833),(764,32038784983802034472189980),(765,119688268305299409180672066),(767,80273342496875),(768,123157382332449),(769,3252549),(770,3318085),(771,25390246441303524251942918),(772,2679109),(774,3252551),(776,14942340130748496445506),(777,92368775725188),(778,14610298737421724516418),(779,1026900988382969956),(780,900800198816596040),(781,954843394345042004),(782,1040453574143418569),(783,1134987379439861884),(787,1143994578694602878),(790,277331515718200808123054522372),(793,1080944183911415920),(795,311994743918519647700338982956),(796,963850593599782998),(797,1035908187637710950),(798,1008886589873487968),(799,810728206269186100),(801,657604719426961424),(804,9076798003793396162710),(806,900799097895395409),(814,3837377668281373466660),(817,900812291363815511),(818,8892362091552025682056),(824,11073396756),(832,1117012568181407864),(840,436895898468458528),(847,1040437),(855,123616465476733269268643844),(861,72846082639502610793832584),(869,4169450606598088532013),(874,72846340934460285912645768),(875,14647138180724012105732),(877,8855473082259450224692),(879,8855464075059792781364),(882,13503584177088541343783),(885,1080989268317249641),(886,572025878461669447),(887,1080990369707925609),(889,8412616116501197168692),(891,1116972980930379896),(893,4612172464368527310884),(895,170158797759864815615706548080821821030404),(899,4169432588350818648072),(902,9335137994714801275044),(912,1315106072478261252),(921,123156577378391),(929,68723436593188),(936,8275485590897981956027835883208736),(942,139654956302432),(948,1220705),(950,981897982156111924),(952,9003096605238333579460),(954,76471790025011701868167220),(962,5704687648),(963,69827377741886),(964,8523849822),(965,6308946005),(966,563009333223923780),(967,1040471),(969,6510272582),(970,5704745013),(971,9408812373322977894601),(972,57181517430822),(973,8523849825),(975,4899209233),(976,1007678),(977,8523595838),(978,6308945971),(979,468425493705203782),(980,9408839395470833500310),(981,69827377725500),(982,794644),(983,65894390187793823386845316),(984,495453140528439366),(985,8456732792),(986,2271904730338006202848682145497134),(988,1013429776953188487),(989,74357498236005668642955430),(991,69827377872990),(992,69826371108951),(994,73752777004220180550230217),(996,69827377872958),(997,14966317181),(998,9003051565391419875492),(999,8486529217774857560160),(1000,3557064724),(1001,1139548161054572653),(1002,262470492037476332793191841836),(1003,382843355748802580),(1004,572019281996005438),(1005,14831853655),(1006,7969952819276588228755),(1007,69219120699707186151235732),(1008,123314603042287727034376258),(1009,8560320698775009566884),(1010,9224371956933029240979),(1011,4026966036),(1012,68723033743380),(1013,563012082607030332),(1014,74357940935342691024781490),(1015,7969952819276588228756),(1016,574469467639149514019320365076),(1017,8560329707623531487365),(1018,508960090515644448),(1020,4161183782),(1021,53332488708128),(1022,262470492037476332793527386156),(1023,4026966052),(1024,262474119257666047147497807878),(1025,37783101313563761207377956),(1026,454914145604223049),(1027,108308070047826),(1030,3984965149814021595204),(1032,69827377856604),(1034,6510329948),(1035,454914145604149268),(1036,508960090381426720),(1037,434214),(1038,1148555905367113890),(1039,69825498636358),(1040,98966516178965),(1041,114905475416096),(1042,414377898519330836),(1043,563017031214735452),(1044,5839167558),(1045,563017029805252677),(1046,5704687652),(1047,16711581748),(1048,544997683828957251),(1049,563009333223923732),(1051,37783101313563761207640132),(1052,68725651431484),(1053,563003285440069692),(1054,50583239688245),(1056,76472860093849494552281234),(1057,9194176532),(1058,16913473660),(1059,46732801359908),(1060,6510256181),(1061,92368641007625),(1062,69825297104947),(1063,122602056810525),(1064,37480611392548597034950684),(1065,563003285574426677),(1066,572025879736918108),(1067,13355376725),(1068,1220640),(1069,131948576833584),(1070,314470321470415540720478142508),(1071,29139205685253),(1072,4564081967666118052877509807964262),(1073,936843840786145422),(1074,68725651243059),(1075,563000534983155732),(1076,68723033915421),(1077,8389042205),(1080,72543814246074256494542984),(1081,9076811516241478590614),(1082,563017031214342189),(1084,3984965149811403948052),(1085,495453140528291910),(1086,495453140528324678),(1087,572024230469492830),(1088,562996688168656916),(1089,5838544903),(1091,9076811514592278274246),(1092,9076770979995400183955),(1093,1040478),(1094,4949474987839121394242693149343949),(1095,8523849815),(1096,4686026999605779816518),(1097,563017031214735420),(1098,4612194982366663966756),(1099,56631157776457),(1100,69827377684542),(1101,1067410293070250052),(1102,508963937397014545),(1104,124809201172684),(1105,8302021240249378193558),(1107,70126220906302428157116551),(1108,38387859393796452441759781),(1109,544992186539229222),(1110,9076870068535266418886),(1111,490942942623146004),(1112,507923),(1113,53332421550148),(1114,69823436013043914066395305),(1115,53332421550112),(1116,5704515603),(1117,46733808074805),(1118,74357129229059453252870342),(1119,1139528917520589001),(1120,17113677920),(1121,68725987065885),(1122,8523227183),(1123,1144034165945630846),(1125,508960090381459488),(1126,170158797597617918186886011465999340421166),(1127,4501446957881608413234),(1128,4612231016111485501508),(1129,544994385696727110),(1130,563003285440167968),(1131,37783101295547713162223652),(1132,17614096554156082120650568836170743836),(1133,9261373541367915528358),(1134,8389484636),(1135,9335043411426850447508),(1136,6308945958),(1137,68725651243067),(1138,1148555359906676951),(1139,69827176046639),(1141,307042983687519092713074475052),(1142,9076798001594171465878),(1143,2150158270771006118236879765995536),(1144,401455),(1145,468429892288651341),(1146,3837386691975651647561),(1148,486445941273698372),(1149,468429892825489444),(1150,69218862422772157221511304),(1151,69823657410009289765077124),(1152,8523702366),(1153,8456732784),(1154,3431418694817707868166),(1155,8560226109437932273733),(1156,4021858626415561875526),(1157,9003002018100078477460),(1158,72846340826363998915141768),(1159,563007134804353069),(1160,4612172464368527114300),(1161,108312969494662),(1162,468427692459982865),(1163,54432000286740),(1164,9335137994716478775460),(1165,1040449725718405270),(1166,9408884439714182652111),(1167,68725181653069),(1169,69826370846779),(1170,5111771402567281864138860839272596),(1171,56631359103055),(1172,9150490364358582894712),(1173,2271899778577775274351287710793772),(1175,65289853509026811628535944),(1176,1008905279020638229),(1177,70126220906306276918108296),(1178,72846304000439192561197192),(1179,9150670547930928717944),(1181,56630687899667),(1182,122408425186410819356295234),(1183,1121517267924459668),(1184,5704515613),(1185,563003286044188704),(1186,252569087675446034415440961540),(1188,77078097811945002739769542),(1190,1080983771162443888),(1192,68725181423645),(1193,968391031363379333),(1195,73752444949314404689027219),(1196,65289669010057028514799751),(1197,572025879736934462),(1198,968389929234120836),(1199,990904628500660369),(1200,1842000837849948164),(1201,4899209223),(1202,68725181661213),(1203,314468809833471633322033012780),(1204,1787957642321502212),(1205,807168341448901064183173947460),(1206,6912622599),(1207,2150190453584585924434242635448324),(1208,696349),(1209,53331683303456),(1210,1148538315999994054),(1211,88255422209552704338296836),(1212,53332622778385),(1213,572025879736934494),(1214,3837377677628094857224),(1215,1044961020786016365),(1216,1080989266169765993),(1217,6510313559),(1218,62128917282833),(1219,1035937876733272169),(1220,1080956277666685031),(1221,1080990365681393769),(1222,572019281593180192),(1223,1080973873006977129),(1224,9003096605238333579428),(1225,9076770979996407218326),(1226,959366237707739270),(1229,2150168177918503742550628840783876),(1230,10810269458237556883522),(1231,37783433377475084505653318),(1232,139649251811423),(1233,8449622216635707965641),(1234,563012082741321764),(1235,563003285842878496),(1236,1013430876867518665),(1237,563000534983155748),(1238,712771),(1240,468430992873914404),(1241,1080990367828877417),(1242,572013234078015492),(1243,9076798003793396162695),(1244,75566940623003906559590578),(1245,9003002018649834406021),(1246,9187469459386929922181),(1247,9335133486711153532949),(1248,121502545084448),(1249,434205),(1250,6509994013),(1251,936861432972189832),(1252,67076786634805),(1253,574468863618817452035002777672),(1254,237588),(1255,8855432568010047725680),(1256,8117540287063193264261),(1258,1121518367436087446),(1259,53332622835729),(1260,563000534513369133),(1261,1080962874132307989),(1262,4612194982366664163364),(1263,1031442526463664276),(1264,572025879535558743),(1265,495453140528414767),(1266,15944260919304),(1267,8523368657784919343254),(1268,8449581680390569533588),(1269,1076417492459208774),(1270,309519165997544756919495245870),(1271,6509797396),(1272,1121518367436087431),(1273,1044928033423917065),(1275,9335137996365948010660),(1276,9076770979996205637767),(1277,1040457421158785193),(1278,1076422440597127248),(1279,8449599694789079015572),(1281,572024227046481959),(1282,32040297616812779986280454),(1283,6510305367),(1284,4612235519711716900941),(1285,1144050652847726677),(1287,901257829432703996034072281156),(1288,20771479616321144268780476713712910342),(1289,9408852905719624155286),(1290,999917878961578119),(1291,1040455223679312073),(1292,8523726935),(1293,745559),(1294,8523726910),(1295,30830486416546749686530052),(1296,1022438075987951764),(1297,53332622811168),(1298,30830043577577798159613956),(1299,1842008535035191302),(1300,2150190453584585906418744278794244),(1301,8892402627796626940069),(1302,4169459613798484222000),(1303,1008926177124515936),(1304,262470492037476332790507159556),(1305,56631359103049),(1306,60480119693350),(1307,69825901010991),(1308,2150173130585465956269840052797468),(1309,30830043577577798159638532),(1310,4686022496006420889679),(1311,32644834507263269157642261),(1312,8560329705974398263431),(1313,119687567288493311217205314),(1314,70125372315538792245166215),(1315,1122336),(1316,66498890031625530464845957),(1317,9999654948),(1319,279807395833728110513388732462),(1320,1085493418036633764),(1321,139272),(1322,5704687624),(1323,4899110919),(1324,1044962115666583639),(1325,77078245480486929828659343),(1326,68723436593172),(1327,53332488618001),(1328,3394583752918373408805),(1329,1368114),(1330,1315079681447600149),(1331,468429893160902701),(1332,1062977070777933987),(1333,68726725238869),(1334,72846082625991811911721096),(1335,279808000370424893023302664236),(1336,2535563671855448907461402672087084),(1337,69827377856572),(1339,262474421489161483201370275844),(1340,4169450606597887303728),(1341,1035941177416278159),(1342,454910297112125460),(1343,17614360195764928003663795611616059396),(1344,2150190453584585937947240675246101),(1345,8523726907),(1347,572024229798355023),(1348,262472608211103519599786893318),(1349,572013783632502857),(1351,123155772080181),(1352,68726725271643),(1353,68725987065941),(1354,9150666049822886010953),(1356,68726724976693),(1358,16107610224),(1359,2150158270771006118243477641109550),(1360,207993875794555023565875388422),(1361,21104030014093391959346481739516624959),(1362,508967238012370989),(1363,16979255381),(1364,4169459613796068098093),(1366,92369446412309),(1367,8855473082259047522356),(1368,8560226109437932765216),(1369,1026930677478531177),(1370,9371981942711529709673),(1371,8486529193585601749044),(1372,139649319157812),(1373,1035953269560516713),(1374,810733704968315012),(1376,70126147164368727669645445),(1378,1040457422299799716),(1380,508963937866588197),(1381,9335169515514951745656),(1382,1026935627428962436),(1383,62128917299273),(1384,8449626716386238996644),(1385,75566055071188231870718099),(1386,56080931921940),(1387,64381941429492603098791988),(1388,65894242622850078675615876),(1389,436891499951816733),(1390,51682885386247),(1392,1031444175731146949),(1393,9372026963314640625769),(1394,8855337961076086874140),(1396,8486403092796035375156),(1398,1080922741421121609),(1399,8560262142083443753095),(1401,1085487370991116421),(1402,6375858196),(1405,10940022939),(1407,9076811512392852299977),(1409,3984965150914137202761),(1410,69827176570927),(1411,71939609662750368669941926),(1413,8707894637619649519780),(1414,2535581007851001123897026340339718),(1415,262149),(1416,468430992672292871),(1417,609133602681357510002217107588),(1418,136898996650116),(1419,37783470270965980770877486),(1420,18777536198221792417160497933645725740),(1422,1044962120633180246),(1423,9408843898519966613556),(1424,1139528365549494324),(1426,534854477731978009061391564837),(1428,959356338948612199),(1430,51682885623881),(1431,923327541929648231),(1432,2150170653798176453410861072367660),(1433,1085493418573504675),(1434,69827377897575),(1436,1335416),(1437,3910970979345934680080),(1443,74357129229057803179671686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2508504,get4 s2508504 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2508504 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b60a985751455 0x4c40a1c54d12ad 0x384126827701da 0x19402f865b0c4e) (w 0x125c196804f0052 0x4e4482842081c3 0x50c36981070fa2 0x1d9408b86270106)) (q (w 0x76433c40ed8e96 0xe8c1e686051356 0x49424982170da6 0xa9c0c180ed0032) (w 0x10ec21c845f0f62 0x231c21485a90f02 0xc5c18487650cb6 0x91c126824f05c6))) (q (q (w 0x9fc14186d5045e 0x45c3b9849701c2 0xcc04b8759065a 0x1ca425880710d6e) (w 0x27743c040e184ba 0xd541d1854501db 0x45c0178493024b 0xd52098c77b065a)) (q (w 0x113c31385271112 0x22d413f82d100be 0x155c126861d091a 0x4941a84153865a) (w 0x26943c041258ef6 0xf8429f41738ef6 0x15140dd834f0e96 0x1d94092809902e6)))) (q (q (q (w 0x45c070813102a6 0xcc04b8759065a 0x1ca425880710d6e 0x19e407c842081c3) (w 0x6ec1f0874b05e6 0x1dec07683a30ef6 0xcb408b834f0746 0x49404c887881db)) (q (w 0x15143698781096e 0x45c3bd80ed0a9a 0x60c31b40ed865a 0x1d94214845f0f62) (w 0xaec3b9822f04a6 0xb6c0a38512824b 0x231c092852905a2 0x75433c83df079a))) (q (q (w 0x12d426289ab03ba 0xe8c2a686fb0da6 0x45c03d835106aa 0x1c540768501065a) (w 0x1adc019809701c2 0x1ca425880710eb2 0x151403d835481c3 0xcc19680e10f02)) (q (w 0x15ec3ff407b8e52 0x15342a286d30f02 0x99421083a31216 0x1712070c4390876) (w 0x5fc05985df03ca 0x38428e8429037e 0x1dcc06780d30132 0x1d6404b871512c6))))) (q (q (q (q (w 0xdf41bd874b022e 0x1ca435b803300f6 0x382076c4b100e2 0x33c069851d0132) (w 0x1c5408b80ed037a 0x1ec1bd874b06fa 0x1adc01980970eb2 0x3b639484b100e2)) (q (w 0x6fc512809d1571 0x264070851d0852 0x1bf458780cf01a6 0x45c076814b12c6) (w 0xdec3a5837d0e2a 0xcc04b875900f6 0x1ca425880710d6e 0x1ec1bd874b01fa))) (q (q (w 0x7740da40338e52 0xcc40a14071814e 0x25e079836480f7 0x386441803b01a6) (w 0x7544b780ed944a 0x5fc04e80ab03b6 0xd640df87d10ffe 0x1dcc0e186d30332)) (q (w 0xd743c081170dfa 0x1adc25880330e76 0x49620386488067 0xd4a098c24d03c5) (w 0x2ec1a94143879a 0x10820a3c54d0662 0xf8a0a5c3b1123e 0x2a0a9c28b052a)))) (q (q (q (w 0x1af20b9c7af048e 0x14042408aaf0c3a 0xb44156876c831b 0xf143b64191872e) (w 0xc3c181876c834b 0x6de4c186c2834f 0x15f20ecc0050189 0x7a412f89ed077e)) (q (w 0xa242f6862303e2 0x8ec13641e38aba 0x12dc23888f8844f 0x9de41786ce84cb) (w 0xa060f381ed0bf1 0x1e1a07cc0f90cc1 0x8743b642b387de 0xcb40ba8131142e))) (q (q (w 0x39c3e281a485a3 0xb4455b85490736 0x1db20d2c37b065a 0xd4a168c549111a) (w 0xb441e281250116 0x1a6c52087f30c7e 0x155c21581750a92 0xdec0d28ae90de6)) (q (w 0x14f20d2c46f065a 0x22c0478373073a 0x153c049853c811f 0x23c1a983550732) (w 0x10ac2ab8549065a 0x24e2ab83ac811f 0x2b8416ac4cf0ee1 0x23c049876d060b)))))) (q (q (q (q (q (w 0x1b3452087f30c7e 0x2ba4240842b0d36 0x1524237867d0d7a 0x9340c88278861f) (w 0x27041cd41918c3a 0x1db41e68661020a 0xb8c18b83090c8e 0x352082c39b01ce)) (q (w 0x13c0328647020e 0x277c04c81050506 0x644557869b0442 0x11bc18782210736) (w 0x19406f8646820b 0x191a0c8c935009e 0x644171831713ae 0x2adc34d861d07ca))) (q (q (w 0x41608286f30dbe 0x1af40698267083d 0x19820c8c10506fa 0xe8c1db83570172) (w 0x1b4425a855d0afa 0xc3e2a48775088a 0x6461fb80fd0321 0x1b4a0b2c57102c9)) (q (w 0x18fc26881650322 0x1a6c3668a410fe6 0x12042ab842b0a92 0xdf435e8ae90de6) (w 0x11bc196867d020a 0x5d420382d0820b 0x1b3455786df031a 0x414361837b034a)))) (q (q (q (w 0x26ec0724105865a 0xf14092813b06a6 0x1524196817505a2 0x1c04740e58aae) (w 0x13f40ae812e800f 0xe7458f846d0a7a 0xcb44fc804b04aa 0x1a6a097c28f0aae)) (q (w 0x8a41aa802f0f9a 0x19f4003812f0c7e 0x1e2158549065a 0x1114097c4870d35) (w 0x1db4570834f0572 0x10ac2a4832d000e 0x94c0978560800f 0x1e215832d000e))) (q (q (w 0x4be36683e5159d 0x15bc29e80950741 0x48c225834915c2 0x121c215854902ca) (w 0x1b344c686d28247 0x2474091415d81fa 0x121c2158557065a 0x1b0c33e812f02ba)) (q (w 0x18fc1be86bd06f6 0x10ac0038a410fe6 0x1e8a003c69b090e 0x1b0c091c1ef07ee) (w 0x1b4c0aec37b025f 0x18fc196855702ca 0x120c2688a410fe6 0x19f421580070a92))))) (q (q (q (q (w 0x1b0c570830e831b 0x10bc0c680e5011e 0x1b4c049850108a2 0x18fc196855702ca) (w 0x120c2688a410fe6 0x19f421580070a92 0x14c2df40078d36 0x1b32072c055011f)) (q (w 0x2b420b2c6bd0902 0xfdc20d418d8252 0x1b0c1d188228323 0x69621186c301fa) (w 0x6fc0de85df0165 0xc3e02b8a528573 0x1b6c1a4c1ef0f91 0xdfc196836e8697))) (q (q (w 0x10a446843578aa2 0x7d601181f486cf 0xdae26c810d0db5 0xe761d183f71029) (w 0xe7e1fb80fd083d 0x11a21d6c9070681 0x93421584850316 0x62e27c84fd0aae)) (q (w 0x10721e7c1230da5 0x16741e740f981f2 0xd12208c5b10d86 0x120c0494423941e) (w 0x10fe27585908127 0xb942c682c504d1 0xb9420d42c587e6 0x169427f444187e6)))) (q (q (q (w 0xfac51844438a26 0xf3e2d283ce889f 0x117e1be879f0d79 0x143c0c7c18f1039) (w 0xac4035831b05a6 0xde2158c07f00ee 0x16c1588047008a 0xedc22f86610c8e)) (q (w 0xbcc3fa842107ca 0xcb41be86d10d7a 0x104c2aa867d0822 0x33a023c3cf0d9a) (w 0x1b2435c8209042a 0x104436883b1006a 0xf3c36680470d7e 0x82612a89e6808f))) (q (q (w 0x95602f824b11f9 0x15541f287890da5 0x1044368837506e2 0xac6196837d049e) (w 0x1b0c36d8a6d0d35 0x1b4c0f781230f92 0x104436885550aae 0xf3e158803f049e)) (q (w 0xf9420887890da1 0x1af41be83cf0096 0x694154445f865a 0x874361827b01fa) (w 0x117c3698b1f1292 0xac401f83cf0096 0xcb435e837d049e 0xac605f8ad6834b))))))) (q (q (q (q (q (q (w 0x27c44ea808b03fd 0xf7c07c435786ae 0xf9440a40f98746 0x1db222fc3a3079f) (w 0x117c361840907a2 0x1f2c368445f872e 0xcb422f83530a8a 0x118e0b6843c88bf)) (q (w 0x1f2405281830bdd 0x7bc4b180cf0b76 0x1b2435c89df0d7a 0x3dc19680cb0da2) (w 0x1f54251858e814b 0x1b1421484c310ba 0x157436486b9014a 0x41419680cb0da2))) (q (q (w 0x1b6a052c82f0d9e 0x2941fe87bf0b6a 0x1eac0eb81df1022 0xaec33080cb0da2) (w 0x1db419681750d8e 0x4bc1d183d5078a 0xe840488298814b 0x11c619681730446)) (q (w 0x1af413482e30849 0xdcc025822f08e2 0x148c2928529040a 0x4bc052835306a2) (w 0x1b3c082832d0cfa 0x171a052c45f105e 0x122e1448b0f12c6 0xaac09184250d85)))) (q (q (q (w 0x117e052845f06a2 0xf4436183f701f1 0x296052845f01f3 0x13c02b80810c8d) (w 0xaac15b80f701aa 0x1f2c1b942ab8132 0xd3c1b9c6d10a46 0x3e405282ab0376)) (q (w 0x1f12155c32d025e 0xcb4097841106e6 0xdcc15586bc86e7 0xdce2d8812e8557) (w 0x1f241f2830d0db5 0xe3c0f1430d8f0e 0x1b344bd88270466 0x1b2435c830d0b6a))) (q (q (w 0x104c07c829d0672 0x1b1410486c70852 0xb441b986d10aba 0xa3c196828b025e) (w 0xaac33082b1034a 0x69c03c40f9814a 0x11406780fb0c8e 0xa3c04c82b1007e)) (q (w 0xabc2da86cc80f3 0x1b1408286c90d72 0x1e442086d10cc2 0xa3c196828b05a2) (w 0x1b3c05280f90116 0x1eb43614079905e 0x1e6052809900f2 0xe8207cc00d03b1))))) (q (q (q (q (w 0x1db2018c34f0062 0x2732097c4070812 0x10920d3c0a50132 0x7bc22e41d987aa) (w 0x15c32383190d9a 0x8140ec82e304e2 0x148c2ab834f0d8e 0xf5415881a50096)) (q (w 0x1b0c09781a70cc2 0x41405280790246 0x1e6196882f0d9e 0x1e2047c08f0c29) (w 0x169c369407982ba 0x4be30080a580f2 0x1b4c1db859d0da1 0x11c20aec66100f2))) (q (q (w 0xd4c1a88525043a 0x23b40d2836f0562 0xcb433e825d06fa 0x69e03c86d30aaa) (w 0x34a0ecc9fd0b29 0x20c4b180cf1542 0x242a104c6b9018e 0x822114c5490452)) (q (w 0x1af4071812f0672 0x169436642ab834e 0x39413782f3061b 0x1b2435c82bb0c2a) (w 0x1b0c08280790da6 0xc661178277014a 0xc643b6856f0fc9 0xde40d386bd0106)))) (q (q (q (w 0x1e436985550556 0x12dc0ec4319865a 0x15bc2d286cd05e6 0x167436881050aaa) (w 0x1b0c13b80790da6 0x1b140d386bd014a 0x4720ecc2b10452 0x12dc21c850d02ce)) (q (w 0x22ac0c184ed05e6 0x175431a84290f62 0x94c2f386110d8e 0x1b140ec876d0576) (w 0xc6431f80190452 0xac41558379045e 0x155419686c90d72 0x1b4c2ce86d1020a))) (q (q (w 0x294361827700f2 0x1a6a00cc1a70d7a 0x1b4c0248047808e 0x134023404980f2) (w 0x11e025804906f2 0x4bc2aa832d0032 0x29436180790da6 0x155419680468033)) (q (w 0x23ba023c0790da6 0x15c0be890f0592 0x1fd4137850d0a0e 0x169436682f3096e) (w 0x1e436986c90d72 0x294361812f020a 0x96413b80070d8a 0x1e14586bd045e)))))) (q (q (q (q (q (w 0x1c1bc80e30411 0x69c35e8019008e 0x4bc2aa832d0672 0x1e4369859d0da2) (w 0xd42003c0a50d86 0x6941be821d0562 0x257c32340198d7a 0x33c069809900ae)) (q (w 0xe9c0038b1f0032 0x5742ce86d10766 0x1b4c09780a50d86 0x402003c3a300f2) (w 0xd5c49f40198a82 0x11e196837f137a 0x1852024c2e512e5 0x29f202bc09b01ca))) (q (q (w 0x29610584b70b92 0x2c32080c0ab05e1 0x1f9c050858312da 0x31a050c1dd0332) (w 0x743e8415d866a 0x69e42f817d8156 0x1be20ecc0a70cd1 0xcdc3f6420986ba)) (q (w 0xaae00f86328453 0xaaa178c0010d25 0x230a05bc0b7017a 0x2b84222431987e2) (w 0xcde4c786b2866b 0xd5e352808d0d45 0x3e219ac5490669 0xcbc1aa834f079a)))) (q (q (q (w 0xdfe105880c86e7 0x11761e283d10161 0x1a4a22fc0a713c9 0x1ec2238c0010b46) (w 0x26e2249c8ab0dca 0x155400d44b18a92 0x6f405981be8037 0xee41928a7c8167)) (q (w 0x1542ea85d90b72 0x72c0de44c780a6 0x14544f585948997 0xa8c48444d18ab6) (w 0x13ba269c7a71022 0x13c417840018002 0x135e59982f089ab 0x1fca1eec3d307b9))) (q (q (w 0x30415844eb890e 0x13be2a184f68563 0xb7a278c3830f89 0xccc09d42dd85ba) (w 0x4c61c081308277 0x218216fc47f12f9 0x8c424f44f38536 0xe261058388893f)) (q (w 0x1b5a0cec09d0339 0x30401541f783ee 0xabe23d82ae8057 0x61227bc4731621) (w 0xf042f744f98172 0x70c25544fd8c22 0x3cc06944ab8642 0x287c01d80390382))))) (q (q (q (q (w 0x1e2c1b182c309ff 0x11d419080ad013e 0x974255808d13b6 0x27c27f44ab8386) (w 0x1e2c2e882c3015a 0x1ab44c480c91052 0x12ae12e84ab011a 0xd041a188dd03e9)) (q (w 0xb5610f82d483eb 0x2862255c5b50955 0xc0417044ff89b2 0x1c4c24087788603) (w 0x59440389fa8a1f 0x1bac2ac833712a2 0xaaa293c3bb1366 0x2dc0dc452b8016))) (q (q (w 0x6640b2854b024e 0x1bac2ac8337032e 0x11a4099813f037e 0x143c2938ae510ae) (w 0x1bac4d9842b0aa6 0x156455385a3066e 0x12ac046846f0642 0x2a9c447850e816f)) (q (w 0x16d40468ae3011a 0x1ffa05bc4ab016e 0x4fe0ed8a7302de 0x27b412f83bf1021) (w 0x179c31082890aba 0x285c10f84f284bf 0x140422881310126 0x157c1c78580866f)))) (q (q (q (w 0x149e17586908957 0x1eea265c1cd0995 0x14de2ab842b090a 0x14fe2aa840b0095) (w 0x109206ec0b901b9 0x1bb2181c3030812 0xafc3df42c38586 0xca405a42c18582)) (q (w 0x34c4418b0f019e 0xec41db83f101fa 0x5c425e88d8816b 0x15062c0857d0996) (w 0x11822a7c35d0d69 0x2742230c17f030e 0xf144d1456187aa 0x11643e04563865e))) (q (q (w 0x211405b877c8ad3 0x20a413189448adb 0x23419086af01a6 0x1e2c1f683e70ea2) (w 0x1dbc06780ad013e 0x15b43a483210df2 0x15b43a480fd0efa 0x8320e4c6b50392)) (q (w 0xd1c1a18323064a 0xc8623988f884c7 0x277a1f3c2150a75 0x69635e81a50562) (w 0x1e436988190619 0x24aa158c007025e 0xc3630886350926 0x109c55e802f0899)))))))) (q (q (q (q (q (q (q (w 0x15240d289df0442 0x209c28186c50482 0xa8c30a860d061a 0x16042be8171096a) (w 0x1e41ad86b90d92 0xfac26886bd020a 0x23b41b786c7045e 0xac435e837d0c3a)) (q (w 0xf3c20e8421057e 0x1554082832d000e 0x9dc09780790da6 0x41620886d0800f) (w 0xa7c1374007800e 0x18bc31885e901ca 0xe8c408412f89da 0x12dc14b87e0834b))) (q (q (w 0x4b401487e284ef 0xb9420f40298a72 0x15244c8429787da 0x17ec0b68968853f) (w 0x224c44a80ad147a 0x157405284b710aa 0xac610586b90d92 0x122a186c0e501a5)) (q (w 0x22dc29380491172 0x11365878a76879f 0xecc20d82a30af9 0x1e4c194844c8547) (w 0xf3a226c3f101fa 0x145c0fa43cf81fa 0x6da0faca6b0afa 0x2c8436886b9016a)))) (q (q (q (w 0x1b0c41786cf06b6 0x104454986d0816b 0x1b0436180070d7e 0x9341d641b7816a) (w 0x28d40df86c70a3e 0x1bfc24a80d3006e 0x12dc28185050d8a 0x1af403282e30d72)) (q (w 0x1a6c4c286471032 0xafc067809f015a 0x1b241d881b711aa 0x1afc20886d10296) (w 0x2d436086c3000e 0x9dc5338960813f 0x7d428a847b11ae 0x2b404f857d0b06))) (q (q (w 0x235440c82bf019e 0x6dc35c86c90296 0x1afc20886d10762 0x1b0c05a86c1000e) (w 0x1b0c07e882f0d9e 0x34c0288214813f 0xfac1e7828905f6 0x52c46a82bf019e)) (q (w 0x1afc368809f0c02 0x1ae436480070822 0x6dc05a86c10d86 0x14636985a7000f) (w 0x98a04fc5b5000d 0x58427e40ad94ae 0x75c0ef840507fa 0x1b2435e87ab0f0e))))) (q (q (q (q (w 0x157404f86cd0d72 0x2cea05ac1ef0776 0x52e283850b02d6 0x1b3424382b10d89) (w 0x1b120b5c051013e 0x1a6c158816b115a 0x1364082809f0d9a 0x14403c86bf0aae)) (q (w 0xe540ae837082d7 0x1af41c08b0706de 0x155c26c800702d6 0x5941b586de82bb) (w 0x14404f882f0d9e 0x5ac3e5815c82d7 0x4120aec10500a2 0x5743608051111e))) (q (q (w 0x6de1a4805082bb 0x27c1a5815d020a 0x1b020aec051020a 0x10920fac0511132) (w 0x6961718503034a 0x9b42a0833f01a1 0xff430a88b101ca 0x1afc35e84d3016a)) (q (w 0x1e1c0fa8079049a 0x57411786b90d92 0x1b3402884e10aba 0x1e602881ef013e) (w 0x158c16883310c7d 0x2dc35f838309d6 0x5ac12482510d82 0x1e434d81650dbe)))) (q (q (q (w 0x27c003882f0d9e 0x1e08281b702ba 0x145403cc1ef0b1d 0x1b1c0ae822f08b6) (w 0x1c55780510db6 0x1e41786cf013e 0x5ca028c2d914f5 0x79453f409f8536)) (q (w 0x4160e18006816b 0x420aec2a51055 0x24aa090c13b0242 0x163c16487d50782) (w 0x7ac51d41658f0e 0x6de448887e82d7 0xaaa0e1c1c5000d 0x70a0e2c0bf0172))) (q (q (w 0x45c52541c38d3e 0x85634f877a83eb 0x139c09b817b0311 0x622124c1ed0302) (w 0x6042738137118a 0x237c391418183da 0x62604c80af137e 0xaac12780fd03a1)) (q (w 0x27442aa821d09f2 0xdf41968797139e 0x10343f282ca83a3 0x25344ba82518ade) (w 0x19cc4e789d103a2 0xcb43cb88c110d2 0x9de3bc82f106fa 0x81421a8b0b0ea5)))))) (q (q (q (q (q (w 0x20cc08b84b5068e 0xa963bc83b10fa2 0x9dc39180af1182 0x113213bc59d0332) (w 0xd8428b83270546 0xb460ea88e28563 0x1cd446083f10561 0x8542ce877904ee)) (q (w 0x1d9c387875f0d62 0x28941f88adc84ef 0x5fc56a809d0156 0x1bc41ac8199037e) (w 0x10344a642b188a2 0xa920e8c61d03a2 0x13d40e88723015e 0x4cc358848d08ce))) (q (q (w 0x6644348673037e 0x1cd4387824d0ef2 0x6243d641d18562 0x1c3c0e8813d0e6a) (w 0x62646082770352 0x6f4265817f10a1 0x62410a41d1837e 0x9de46d85948313)) (q (w 0xd1c01284350c59 0x28a2152c7d11066 0x6641ac81bf02fe 0x60454387d48563) (w 0x6161e881848303 0xb660c48a9d000d 0x2502125c24b04f1 0xedc43242fb8206)))) (q (q (q (w 0x287a1a5c86903ba 0x288c15e8039089a 0xfc44d38793083e 0xaf607e8b0f01a6) (w 0xb821b5c49d0505 0x29ca170c2470812 0x204439d439583ba 0x2bc41243ad8e72)) (q (w 0x1cec05b87288777 0x6161c181848823 0x242a1cac4b50729 0x13a43df445b8a92) (w 0x5bc0da446787e6 0xde223dc1db14e6 0x9c149448b82e6 0x12761ae872e8927))) (q (q (w 0x181a273c35d0e55 0x27408442a7854e 0x12dc40141098362 0x2a9c42981c889d3) (w 0x68c05d81b889d7 0x13f625b883689db 0x64a281c23906c9 0x12dc27e80a5067a)) (q (w 0xcbc0a140a588fa 0x244459284e88287 0x1044534193896e 0x1a8410586a2867b) (w 0x107c1c783b489d3 0x14160058ad8876b 0x142e00a80110a55 0x141217ac2f50cad))))) (q (q (q (q (w 0x70c2e045058022 0xcf40a041c38b42 0x149e183850a867b 0xae2295c96706b1) (w 0x33c02981018202 0xae60cc80c901a6 0x15fa0fcc5e703f1 0x1ec229dc1db0ace)) (q (w 0xa8453745678912 0x372150c5090a1a 0x6ac467456d87aa 0x151401883528357) (w 0xf3a2a2c56b0796 0x1a2b5c6ad0d3a 0x2b841a745718d3e 0x7bc3ec457388ba))) (q (q (w 0x15441968afe8aeb 0x1ad41db884e8af3 0x187427d807e8afb 0x1084350864505c6) (w 0x34c0278819130a 0x165435883b70206 0x265449283530732 0x167435a80e30826)) (q (w 0x169419685550096 0xe641a580068733 0x1faa1ccc59d0d6a 0x152400386a903ba) (w 0x169435883990a9a 0x167435a83b70afa 0xc6435243998d6e 0x1adc2ce86b50732)))) (q (q (q (w 0xe6417d86a28733 0x1a9418c854e8733 0x34a18cc1c30d66 0xafc1f580cf00ae) (w 0x1a741db88c30842 0x15e0818adb0d5a 0x1a8402b859d0d69 0xbec351831906fa)) (q (w 0x1ac202bc6b70732 0x271c32242fb8b4a 0x197c17d82e305f2 0xdaa18cc6b700ae) (w 0x8741be839b0c3a 0xec420f86a307ca 0x19144c281070746 0x70c28086b5138e))) (q (q (w 0x13e4025861286d7 0xf94196837d13a2 0x41c1d8841f0d46 0xab41858645130a) (w 0xbec2aa831906d6 0x15c32f859d0d6a 0x3f406943198d6e 0xc6618c804f06d7)) (q (w 0x12458783a71461 0xe6607e881912c6 0xe8c04c895f1095 0x3f440c87ad01a6) (w 0xbec32f83190d42 0x6fa18cc6b700ae 0x172c2a080370a32 0x212445c88b7130a))))))) (q (q (q (q (q (q (w 0x3f458780d30762 0x1a8c19688bc89f3 0x1a74350817309f2 0x2c415d867b0d5a) (w 0x141c22c821a89f7 0x153401589ed085e 0x6fc00381e503d6 0x21404e88b10166)) (q (w 0x18541cc85e50c06 0xe8c1d383b30512 0xf3c40c89630d46 0x13ec12e82f30902) (w 0xaec20780fd019e 0x1554356869d0162 0x197c2ce86b505f6 0x1fa015c1c30d66))) (q (q (w 0x214059845114b6 0xecc14483990bca 0x258c42580490636 0x1ab434e825d1032) (w 0xe3414a85010826 0x34c02780cf0ade 0x2162ce86b501fa 0x23b43f289b7018d)) (q (w 0x13e210dc3cd06fa 0x1a8c4a188d5057e 0x3f404286a10436 0xbec2aa86ad0d3a) (w 0x15bc32f859d0d6a 0x15c18c802b081a 0x198c166402b8d6e 0x15e356869d0d42)))) (q (q (q (w 0xa8c02b825d0579 0x23840de851703d6 0x2b741b08a0706ca 0x1ab41f883290f4a) (w 0xc7202bc59d0d6a 0x15c352408591e2 0xaf2015c6b70056 0x2ac06840578652)) (q (w 0x169c353405580aa 0x1a9a015c6b70056 0xac10dc5b50246 0xafe21a8346857b) (w 0xaa166c9670f0d 0x268c35442fb8246 0x20440ae83a311a2 0x27b412f831f0a36))) (q (q (w 0x138c270856506c2 0x1a7450c84031436 0xce415e86b10d5a 0x1acc17d86a70aba) (w 0x15c20aec02b0386 0x12dc40883a3028e 0xc6601586b10d52 0x15b403d8abd06ed)) (q (w 0x152411089df0ae6 0xaf430983190ac6 0xcb417d86a70706 0x1c435865e8633) (w 0xe0c18c89530ac2 0x1aaa18cc2fb0d4e 0xc6e358802b12b6 0x1ee4058803f125d))))) (q (q (q (q (w 0xc6c50b81751236 0xaf4015824f03de 0xcb417d86a70706 0x57435243198632) (w 0x1a9a0aec2430632 0x5760ae831985f6 0x8141a08a890689 0x104353831f04fa)) (q (w 0x5041bb848b006a 0x19ec356869d00ea 0x934237815d0d46 0xb4c16d842b0aae) (w 0x62c15d82950516 0x1acc4c0898b021a 0xac2c382bd0386 0x146c21988468083))) (q (q (w 0xaa0a0c0af0a3a 0x24c559418b8d3e 0x10c1674093930e 0x144035886300ee) (w 0x17a4317843e859f 0x175a16dc2e5082a 0xfc402b431d817e 0xd060e186b280af)) (q (w 0x1a08ac115000d 0xe8c43340c18182 0x68e0d180068733 0xc12201c3a70839) (w 0x11e40af43058a92 0x6e4003415f846e 0x3160d480c48373 0x1a116c22d000d)))) (q (q (q (w 0x2ec00340bd817a 0x10562a380068177 0x1a219c54d000d 0x49c003443f8a96) (w 0x4ae0958006824f 0x252245c7df000d 0x14c400340958352 0x4b60d4812c89f3)) (q (w 0x1a27dc953000d 0x30c003427384e6 0x14c60d489308187 0x1a2a0c1a91041) (w 0x6a409e4225844a 0x151e0d48abc827b 0x1a0a3c147000d 0x1ec00344c18982))) (q (q (w 0xdce0d4837280f7 0xa207cc1a901f1 0x13b400340298352 0x6a60d4849889db) (w 0x1c92003c3c3000d 0x282c39b43c38386 0x2a605480ac8933 0x152e21484db0481)) (q (w 0x41434f85a70821 0x7a4538454d8d4a 0xf341ef850a8ac3 0x72c4738a9e8acb) (w 0x29cc51e85091522 0x157450487bf0f92 0xff420281e28adb 0x17403086f683c7)))))) (q (q (q (q (q (w 0x18617e852680bb 0x29c43ea821109f9 0x24ca108c4b714d6 0x7408545278702) (w 0x6640df81b3026e 0xcb41be87968ae3 0x274405c828c8ae7 0x292444380608afb)) (q (w 0x1404285458b8702 0x169c3b244f389e6 0x9cc1ac81ef0b1b 0xcb41c08121110e) (w 0x293a2c8ca170d1a 0x21341e08437080a 0x6f428c851d033e 0x7bc3a686ef0ebe))) (q (q (w 0xd3c3b282050b6a 0x1d842c885230aaa 0x285c203868d008e 0xe6c1968381071a) (w 0x16c43b145918192 0xb840f784d90f92 0xd4c045863b008a 0x91c3b28a490a46)) (q (w 0xddc17e817515fe 0xbf619683810ae6 0xe0410e869f0981 0x13ca2c6c58d065a) (w 0x163417ec2fd0b22 0x9ec01f82aa89e7 0x246c126858b0116 0x13c429184f30262)))) (q (q (q (w 0xbf4183821d030a 0x264a098c32d0702 0x31a17ec24f12b2 0xbf40c284f38116) (w 0x87419684f10a46 0x19e22c5c381060e 0x6de0db87810fd2 0x16363be897b0efd)) (q (w 0x11442c686ef036d 0x1dec3c48778836f 0xdd41f2822f036e 0x15f42c5801b10e6) (w 0x22fc098839b05e2 0x61404c84c10032 0xcb4278852305fa 0x661c08307043a))) (q (q (w 0x1a7c3c0886b0cf1 0x189c3e5861e8037 0x61445f89d10172 0xcb4278852305fa) (w 0x168c1c08307043a 0x22fc00d41b78032 0xcb400c85a30982 0x21ca00cc381043a)) (q (w 0x6405c81b7018e 0xcb4278852305fa 0x6141c08307043a 0x6e27988728033) (w 0xdc400980310029 0x26ec2a380c506ee 0xcb41c085230a5a 0x9943be40318032))))) (q (q (q (q (w 0x6de4e68674830b 0x12e42f4860b0a95 0x10141fe8321094a 0xc1e1b3878085fb) (w 0x2cd43ab436785fa 0x16c416c83670eb2 0x1144377825d06b6 0x11c29f81b70192)) (q (w 0x8142da82f10556 0xe0427d84c1028e 0x264098839b065a 0xc400d404787ca) (w 0x6e1f2804701f2 0x31c092809f06e9 0x11e1c08aff0242 0x2bec14d84070741))) (q (q (w 0x14b406381fd06ee 0x228c008409f808e 0x6de127838106ee 0x1d5a14dc575060d) (w 0xb6414d87590f12 0xb64102858d04ba 0x55c15a858504ba 0x26a428540db81b6)) (q (w 0xdb42da80db0742 0x26ec1a7809f036e 0x148c29685510aaa 0xe6c1968381008e) (w 0x6e00d80190262 0x5420380310c91 0x340a3808b06ee 0x3600d80190702)))) (q (q (q (w 0x1dec18387d30641 0x1dfa00dc69f0eb2 0x14b400d80318d3e 0xcb4291834f040a) (w 0x3408a85510aaa 0x6e1c0839b0262 0xdb400d83130849 0x6e00c8381036e)) (q (w 0x6c04fc5b50555 0x3405c838113a2 0xcb400680b9008e 0x101c00a400d8032) (w 0x149457f804715a6 0x6419683530a46 0x5a00dc381001a 0x88c46f861f10d6))) (q (q (w 0x148c090843306a2 0x64196800d06a6 0xe8200bc01b0702 0x5420386490122) (w 0x148c2928aff002e 0xe0400c800d06a6 0x1a7c3c0400d865a 0x13b408b89b0802f)) (q (w 0x21543af4019840a 0x6e3b187650e9a 0x81400c84fd0311 0x6459a87528033) (w 0x7bc17e87d88033 0x643ab80478ef2 0x1dea00cc2050192 0x6406dc759060e))))))))) (q (q (q (q (q (q (q (q (w 0x1dda00cc6ef040a 0x6c00c8755030a 0x277c1aa82050b6a 0x10240ba808b0a52) (w 0x5cc2bc857306ee 0x9741ad8013002a 0xf4c1d1832d0702 0x6600683d1078a)) (q (w 0x2854013805d00cd 0x27a4107827b092a 0x1df442a87550442 0x15cc19687770efe) (w 0x2854249405d8a52 0x8844f4811584f6 0xd3408a4121865a 0x4c61a48756822b))) (q (q (w 0x11c19084b705b1 0x17437780db0262 0x3242b9825d06b6 0xd5410282f10242) (w 0x136400d832d0a52 0x88c155804505c2 0x14bc090811506aa 0x10240ba8aff0a52)) (q (w 0x5cc2bc857306ee 0xe04178850b00c2 0xf141e983a3065a 0x6e00c800d07a2) (w 0x1aec35b83490d69 0x341e980c7007e 0xddc00d85730032 0x31a023c381048e)))) (q (q (q (w 0x11c26c8301008a 0x91c20483770032 0x125c22e40478036 0x2c0ff81fd04f2) (w 0xc4c023801102aa 0xf141e880190036 0x1c5a006c381001a 0x2a9c0e440198f1e)) (q (w 0x20cc45782a48037 0x133c2478444808f 0x49c224405d843e 0x2bcc14140db892a) (w 0x61c3fc4115891e 0x27415341218306 0x211c21c87d11362 0x4c60cc842908e6))) (q (q (w 0xf8a0a3c5a50e69 0x3fc2104155855a 0x133419a41578d4e 0x19020c1c3e31142) (w 0x117c32c418594be 0x19ac22f8650830f 0x13c1a581868313 0x60c1e58189030a)) (q (w 0xab4189831705fe 0x9fc13c804f05c6 0x6161d1848f0442 0xf8c1978a4b13d1) (w 0x96c56282d5022e 0x15241ad835d02a6 0x19e20c3c413030a 0x60a0c4c39d0b4a))))) (q (q (q (q (w 0x123c11088bf0b52 0x40c3f840e781ce 0x277c04c8189036f 0x6261d1848f0442) (w 0x6240ec81b70cd1 0xe8c2478221030e 0x6261e984e6830f 0x2b140dbc11700e1)) (q (w 0x1d24335815304b6 0x16d40c38189030a 0x9c01489e882a7 0x1112013c22100c6) (w 0x1ea4297874b072a 0xcb4110854911da 0x6dc5284029801a 0x151c014839707c6))) (q (q (w 0x1d244ef848f004e 0x54c006866b01ce 0x22c0144063830e 0x1444224402993be) (w 0xa414c802f0313 0x18c1418155072e 0x3407387490cd6 0x135c0c3815313be)) (q (w 0x19d2014c48f0442 0xa43be811700e2 0x24dc16b8512805f 0xbc2d484cd1596) (w 0xa40c2848f0442 0x7740538398805f 0x19d4017870d0efa 0xa60e180290442)))) (q (q (q (w 0x17c02e866507c5 0x27a42cc81a90a72 0xa400280f906e6 0x1624782210a92) (w 0x14e41988ac10189 0x1524002834f06a2 0x42002c48f0442 0x80402e805f01ea)) (q (w 0x37429c832f025a 0x152426b834f0522 0xa6002848f0442 0x4b410082ff04a9) (w 0x88426b83310a0a 0xbfc125402f891e 0x51403340638022 0x9fc13c87e3062e))) (q (q (w 0x27a405c81ff0406 0xf3403184d7005e 0x123c002802907be 0x9c08a40678442) (w 0x1401483cd00ce 0xa4a002c48f0442 0x14e42828063044a 0x3043f789e90286)) (q (w 0x1ec247854909ae 0x60a013c221000a 0x80413c84c10626 0x135c0ff828d0526) (w 0x884002807b091e 0xc245774029804e 0x14e427c406380c6 0x18c0144067844a)))))) (q (q (q (q (q (w 0x123c00280670442 0x9c17181568053 0x2bbc18b83a30ac6 0x135c24780670532) (w 0x88400284c100f6 0x1340038029065e 0x135c03382990086 0xa419789e900f6)) (q (w 0x1e110848f000a 0x35407d80ff0ca1 0x9c003827f009e 0xcbc4f480990ac6) (w 0xa414c8aef062e 0x1403d84d700ce 0xe7a002c221091e 0x1694019400785c6))) (q (q (w 0x123c0c48339000e 0xcbc28240078442 0xf3433540278662 0xa604c80a713fe) (w 0x3440b681d50ae1 0xa456a87e70fa2 0x1d245178741085e 0x9c003872b09ce)) (q (w 0xe0c1be830905fe 0x1a9a031c105000a 0x1e0028383000e 0x19e1e680b913fd) (w 0x522003c063000d 0x17c13e804d0ce2 0x19c4ff80bf0c7a 0x123c0148007079a)))) (q (q (q (w 0xa600283830442 0x146408b897f0afd 0x19ac0ee886900e2 0x1d2424782210052) (w 0x141c1837d09ce 0x17c5224029820a 0x1d24539874a809b 0x1d2433581dd0b4a)) (q (w 0x141c1837d09ce 0x2fc05c829280c7 0x1c02684d700c6 0x1d2a031c221091e) (w 0x27fc1d188110b4a 0x112451784b500c6 0x1d24247822114a2 0x414014837d09ce))) (q (q (w 0x144a031c0050706 0xe8c40884b509fe 0x1c433580b913fe 0x139c3a4872b0e96) (w 0x141c1810506fa 0x1c0268293022e 0x4a426b8221091e 0x1f02026c5a500c6)) (q (w 0x1f240f3813f07f6 0x110c3a584d902ee 0xb5426785a50a26 0x4140268a2f053a) (w 0x1c24785490052 0x1d2439587410dc2 0x141c1837d09ce 0x6340178126800f))))) (q (q (q (q (w 0x14e419787e300ba 0x1a9c2478549000e 0x14f2003c0050706 0x11643da40298346) (w 0x207c48087c10586 0x7b41d983a711c2 0xfbc06482b31022 0x12d428086b5009b)) (q (w 0x302031c007099a 0x9c4ff80990fa2 0x272c3da81170576 0x123c280825d085e) (w 0x141be87310192 0xdf403186a4804f 0x2a640c04063800a 0x15740648199027e))) (q (q (w 0x19e40883a70766 0x14aa038c0c10915 0x9a05fc0c907e6 0x2fc16687bf08ce) (w 0x19a4038813f00ce 0xe8c1db83b3074e 0xdf439887391022 0x12d400380c9000a)) (q (w 0x9e03184cd099e 0x9c25a85010099 0x11643b14063800e 0x2964470881f0f82) (w 0x133401383ef00c6 0x26d2013c007091e 0xfbc470881f0ad2 0x19e2d7873880c7)))) (q (q (q (w 0x19e03380ab00c5 0x18c3978a3712dd 0x21c0cc80c90156 0x4fc3a188dd0a42) (w 0x27fc1d180670aba 0x36c0cc87d10132 0x1dc4003800506fa 0x152422284270a72)) (q (w 0x8840138449022e 0x15a013c15d091e 0x1c35a86ad04ba 0x141be86a506ba) (w 0x19e0a3873a80c7 0x9c002837d0a02 0x2641d18a20804f 0x88407e841d019e))) (q (q (w 0x1c6003802707e2 0x27fa017c32f005d 0x1c3e880990fb6 0x1f8c093802f022e) (w 0x174031818d091e 0x1e013854900e2 0x1cda013c9c50ce9 0x16940e7402f87e2)) (q (w 0xe14003837d0e6e 0x2ec1554005800a 0x1e00289df09f6 0xd7a02eca1b0899) (w 0xfb426e823d10f6 0x1c61f88a2280c7 0x2acc04983050161 0x22c5894087930e))))))) (q (q (q (q (q (q (w 0x4ec20389bb06a6 0x155c2a4845d024a 0x263c5598093010e 0xcb4006867b130e) (w 0x222c35b408786f6 0x12c2ab831a8127 0x197c2d8831d0d6a 0xf9457a80cf01ee)) (q (w 0x16d41bd832d1116 0x197a05dc02b0132 0x1aa40c981dd005a 0xd4c35a84330a92) (w 0xcb422e80bb0196 0x1ac4006808706f6 0x28240f1402d8b6a 0xc6c2ae84db12f6))) (q (q (w 0x104c34e86ad0056 0x32c35a86ab0d62 0x5d42da80870672 0x2ee196837b005a) (w 0xac18d8af512f5 0x16d404c86ab0d62 0xb4196837b02ea 0xc0c32240bb8176)) (q (w 0x6ec1e98205113a 0x1ac401680bb0d6a 0xdec35080870b6a 0x223c2a7402d801a) (w 0xb6015802d0d4a 0xc62043c3df12bd 0xaa016c341005a 0x5a453840bb8b0e)))) (q (q (q (w 0x90a05fc8110a1a 0x16453940c58aba 0x24e05d809280b3 0x1a603480bd01dd) (w 0xe0419b80610679 0x155c242842b142e 0x1d41bc40bd849a 0x155c21583e50666)) (q (w 0x268203ac24d090a 0x10ac27780b1123a 0x1d405e86a7090a 0x282455140758126) (w 0x1f241f483f31022 0xac02086b10aba 0xec434e86ad057a 0x1d435a802d0d46))) (q (q (w 0x43405e84d90d4e 0xd44ae40758126 0xd6c117824506f2 0xaa065c55708a2) (w 0x141a06dc1330b76 0x36c23240dd85ce 0xeea06dc5570856 0xd22073c0af0426)) (q (w 0x36e35a80db09b2 0xbec077c5b10d4d 0x2fa06dc02b01b6 0x1ab44f68a73034a) (w 0x90c01686a30d3a 0x67c099846d06d2 0x6f40e08b0509b2 0x7bc35387a1143a))))) (q (q (q (q (w 0xf941fb83fd080a 0x1ac42ab842b0126 0xac06d846f0906 0x34419f826c817f) (w 0x182c07280690196 0xbdc2f486150c8a 0x12fc0b48a6b1022 0x1a7433d86ad0bf2)) (q (w 0x1a8c2ae83c102c2 0x6840e186b3005a 0x2fc1f280e3033e 0x1f24164819f00b2) (w 0x5842ae83c10126 0x120c358846f0056 0x1a8c03a86a101b6 0x166356869d005a))) (q (q (w 0x147c02c89650cbd 0x6f40cc802d0d46 0x24c1f480ee80b3 0x23fc2d8838a80d3) (w 0x150c0e181b90256 0xd1452b820c8197 0xb2403480cb0132 0x146428f81a10b1e)) (q (w 0xf9433d86ad032e 0x1a8c03a86a10126 0x1ad405f802b005a 0x7bc1ac81bd00b2) (w 0x182c4b540598056 0x1a744f6824280d3 0x1d42b6824280eb 0x136c23b869d0d5a)))) (q (q (q (w 0x24c1fb83fd0d4e 0x24c20280590d56 0x7a40ac86aa80eb 0x136c062858e817f) (w 0x7c41fb86a70d56 0x24c02c80bf00ea 0x81c175826880eb 0x1d410d86b0817f)) (q (w 0x32e2da86b080eb 0x158206dc4050125 0x256c25f80db160a 0xaf435884db0ada) (w 0xb4351869d0d5a 0x36e2ae80590d56 0x17c41fe84050511 0x28244ad81cb03e2))) (q (q (w 0x5c434e86ad09b6 0x3d6408855d0b02 0x36c07a82bd0d61 0x36e02c86ab0126) (w 0x1ac426d80c500f1 0x1ad41fb86a70b5a 0x164355809301b6 0xac03a86a10082)) (q (w 0x24c05b873280b3 0xb435180590d4a 0x7bc0b240598682 0x22041a38323040e) (w 0x15742c081df03ae 0x1a7435688330056 0x197c02c83a3085e 0x2ab401686a30d42)))))) (q (q (q (q (q (w 0x2a203ac02d0d46 0xaec01686a30d5a 0x1ad41eb83c70162 0x1641d186a100ea) (w 0x81c4ce40758cbe 0xd1c012811f0646 0x1e605783bb0686 0x132c0e081350bf1)) (q (w 0x7840e681bc8127 0x2b404983b90bfa 0x1a7435680790502 0x16040b880e3085e) (w 0x1641d188110aba 0xaec01686a30056 0xf641e486b50162 0x1a8402c807507b6))) (q (q (w 0x1d42b586a680eb 0x1d6350802d0d46 0x24e015839d00b1 0xb435180b70681) (w 0x1ac2054c0930d4e 0x1a9405e86ab166a 0x1d404986a70152 0x25c432f4075857a)) (q (w 0x1a8c03a86b507b6 0x24c3538059005a 0x2640dc40598056 0xf6c42a86b480eb) (w 0x24e02c86a90746 0x285c03087cb0849 0x12dc2b684db0d56 0x10404985b10d6a)))) (q (q (q (w 0x164354869d0d5a 0x2ec35b82bd0d62 0x10617d86a70702 0x1ad2034c5e900d1) (w 0x143453982f301de 0x12ec21e816702da 0x1a8423e802d09d2 0x6fa049c0590d52)) (q (w 0x131c1dc82df0076 0x1aa434e811d0bb2 0x8401686a300b2 0x147428d8a7d015e) (w 0x1a8c2748437087a 0x1aa4350847d005a 0x24e020809300b2 0x146c16283e714f9))) (q (q (w 0x1a7421d89b10a2a 0x16435484e906b6 0xb435180410d42 0x7426389768153) (w 0xe40c580a90862 0x1a9c179870704d2 0x24c25b86b50b62 0xb435184e90d3a)) (q (w 0x1aa402086a108fa 0x24e1a0802b00b2 0xa2401081ad12c1 0x13141c488b3068e) (w 0x1eac2208ab30986 0x70c1d886b31022 0x13a434e86ad0d6a 0x1a8c35080590d52))))) (q (q (q (q (w 0xe42dc40a9805a 0x23cc05f85d504e2 0x8419288eb023a 0xe244028171015b) (w 0x2c6459880d0882 0x23ac2ed8a650879 0x161205ec3af074a 0x2fe2ad85151136)) (q (w 0x108a062c17108c5 0xb142f380bd0c52 0x15dc1d183af017e 0x2f620a80c51166) (w 0x15dc05e80b1068d 0x2f653083888163 0x10ec47585150589 0x23ac21b40db887a))) (q (q (w 0xd1428b851b058a 0x2f41d780db035a 0x22cc2bb80c50162 0x145416d896a8163) (w 0x17a458184370c16 0x18aa05ec3af11d6 0x10dc11a84c90966 0xb14172851504d2)) (q (w 0x642062c3af017a 0x203422088eb11e6 0x1f5c32e8119018a 0x22cc1ad869d0d5a) (w 0xb435180590d52 0xd1c0568804818b 0x2b6459880d0882 0xe8c05e80bf0589)))) (q (q (q (w 0x10544598577015a 0xb1416d8068815b 0xdfc28a83af00d3 0x2f64598b03086e) (w 0x1a2056c16f0159 0x26c41c488fb0a2a 0x31405e80ad0876 0x1ab455988b30162)) (q (w 0x1aa4274835b0d3a 0x1a8c350809300b2 0x1adc0548577005a 0x1061a080410176) (w 0x32a034c57b068d 0x10602086a70126 0x1acc1ab82bd1301 0xb402c80410386))) (q (q (w 0x2ab44f780ee8083 0x1ac401582af0d6a 0x197c0e186b3057a 0x1a8c02c86a90082) (w 0xae356869d005a 0x73c39b402d820a 0x1c4444b87368083 0x24e34f872880b3)) (q (w 0xd62054c69f0e75 0x280c3fc40ad83ca 0xffc16340b183da 0xaa05dc2c109ca) (w 0xec441940bd8922 0x295401b80b2817f 0x1c842ea85dd1036 0x1df41d883c2806f)))))))) (q (q (q (q (q (q (w 0x95c23440b38386 0x66401b40c588ca 0x36e01d826c8197 0x28c2077c4970055) (w 0x49c01540f58272 0x3fe32682f481f3 0xd82082c4990e49 0x160c41c8b170802)) (q (w 0x11d4046410d8b02 0x4560e58922811b 0xcb445f854502e5 0x9943b2411d849e) (w 0x47e3c0877b0eb2 0x496206840f0a15 0xaa093c22d088d 0x2f415541298292))) (q (q (w 0x4b62d782aa8257 0x2aea09ac1fd0d2e 0x4ee2378589163a 0x8bc01589f304d9) (w 0x244c102820308d2 0x1f209fc1fd0222 0xadc0fe815b00e6 0x12ac20140738516)) (q (w 0x8ac5668072828b 0x81430c89150c86 0x190a039c09f0c7a 0x524027806501be) (w 0x27c31e81111226 0x1cc0fe82ab092e 0x7f409d80738056 0x37c58a869481bf)))) (q (q (q (w 0x2c3c4cd40df83fa 0x51e07e83f11436 0x135455d859f0d29 0x54e23782ab0d32) (w 0x2c5437b8a591575 0x37c039846f02a6 0x1ce04f863d03fa 0x2c413582c30fa9)) (q (w 0x2a640ed8149009e 0xe9c53982db005a 0x2ca401588110766 0x8140f985ff003e) (w 0x157404f863d0222 0x80c48989f70c3e 0x12d426b86190556 0x11bc03981fd14d2))) (q (q (w 0x10fa058c1fd1672 0x111c06fc347015e 0x186c1d88811096a 0x27c31e82050162) (w 0x1cc23789f70c3e 0x2c615582031226 0xd1c25a80af024d 0x2cbc30d83b10f1a)) (q (w 0x27c31e82051652 0x80c48989f70c3e 0x1cc21780010556 0x2ce40fe846f0162) (w 0x1d41a3400183fa 0x44c1d8883d0762 0x1a5c48c802a80eb 0xec406f80748163))))) (q (q (q (q (w 0x244c102861b026a 0x7f4039809f0c7a 0x155c026863880eb 0xa7c26a813f096a) (w 0x244c00f82ab0906 0x1d426b86190002 0x27c31e807303fa 0x39411385c6803f)) (q (w 0x18540dc809d0156 0x20441d983a70512 0x13604c855d150e 0x1a6406fc5a50555) (w 0x7c31d84b5009a 0x1d42a484d70c32 0x27c31e800100e6 0x7cc10289130226))) (q (q (w 0x29a200fc1fd0bfe 0xaac00f804d817a 0x7e0fe807300ea 0x189c40884b50099) (w 0x7f403a82ab01be 0x1064138404d80e6 0x12440a4804f01aa 0x244c155804d0056)) (q (w 0x1d426b86190222 0x814000807303fa 0x2c400f809f0c7a 0x7f448982030556) (w 0x4b430f400180e6 0x1361898060803f 0x312030c311138d 0x3f403840738aa6)))) (q (q (q (w 0x1d611e80ba80e3 0xaa058c42909ed 0x125401540bb890e 0x356246802a818b) (w 0xaa032c0650055 0x17c015405b80b6 0x17e253812e8057 0x9e206fc3a70ff5)) (q (w 0x112a089c381009a 0x284a07cc43f01f2 0x1a7c07c4127818e 0x4b610180010256) (w 0x26420e83a308b5 0xde430d80cf07ca 0x28bc06383cf01fa 0x40f985ff024e))) (q (q (w 0xa4c14c828d0402 0x4b431381ff0aaa 0x28bc42480f8824f 0x186400281130c36) (w 0xaac0008203024e 0xa4c14c828d03fe 0xb8c55840f98256 0xa640898a2f0842)) (q (w 0xaac077828d0526 0x49e00081ff0c32 0x4ae07780651219 0x186c1be8a4704fd) (w 0x190c08381270762 0x3bc0898a2f0256 0x7c15580010c32 0xa4c14c828d03fe)))))) (q (q (q (w 0x2f42a4844a8227 0x4ae09089e2824f 0xe2441d81ad102d 0x18f2096c20b0762) (w 0x20cc1d8812f8b6a 0x43c22484b5015e 0xaac05e800101f2 0x4ec08940bd803e)) (q (w 0x4d630b835b08fe 0x39c21a80691175 0x6ac5394069815e 0x11c4313855d1022) (w 0x2fc105863d0226 0x5040348439086e 0x185c057801f026a 0x70c37b40bd817a))) (q (q (w 0x291c09440bd817a 0x44c077810f0222 0x1852073c2ab0c32 0x3940a280ef8092) (w 0x17fc0f9809d035a 0x34c06780e7003e 0x14742bd84388223 0x3ba089c1b3036a)) (w 0x44c04e80d301ca 0x17fc0f98421074e 0x39c23f83ab0222 0x3be00f8b150dee))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,108311694327940),(1,1805979735667294212),(2,132506520821961),(3,8449577176790337634356),(5,119860593524869),(6,123709488275657),(8,119860593524871),(10,119860593524883),(11,139654889177141),(12,117661972291668),(13,8322211925),(15,80273342496892),(19,1116978477548707893),(20,75566940623001156504936500),(21,13490004103),(22,52),(23,1117010363385913439),(24,139654620708917),(25,139649050722388),(27,3763586197732286939140),(32,139654621479032),(35,309518863138878033458532548628),(36,53331616145440),(37,9076798002144061571207),(38,123709689569481),(40,126457260597391),(42,4899381253),(43,563008234047856712),(44,9150548940839411572830),(45,9731907719),(46,477438191860375628),(47,171520924371698959144977193805694269505554),(48,1085480220675416200),(49,4169432591650964299855),(50,13490069641),(51,117656200806486),(52,563009883583717429),(56,6510272589),(57,631419546256495281921452195974),(58,572025879065714767),(60,2150183033803364289943297642111020),(61,972894630654926900),(66,508963937866735663),(67,959379431109066897),(70,544997684231725141),(71,2150158270771006149771421127090180),(73,139652204494901),(74,12013756469),(75,47833453944865),(79,123704857116804),(80,37783101291039163651891229),(81,50583239565331),(82,37783101282028116576337973),(84,139652338729013),(86,483381),(88,544992186538917895),(89,1135023662383767645),(90,17614360195766439160938313898084442116),(91,123703179010133),(93,15638257893),(94,7932757550916841414709),(95,563009333559468052),(96,117108525670452),(97,7859209280796557885492),(98,15638241481),(100,67),(101,459422143277867012),(106,15638257865),(107,8449622216635707891860),(108,995412629462950021),(109,3837251567490397437959),(110,4169459615997977288777),(111,68725987041312),(112,47832983986183),(114,1787969188669833225),(115,7932757550916841308192),(116,8117490716677812420753),(118,252566064586048164061541187588),(119,4361079583780465824631360292560928),(122,2150190460838878828989551158116356),(124,8449577148749100138628),(127,1080973871396167761),(128,3763433057752568733702),(130,1144050659156983928),(132,30225580730828577084637190),(133,32040223829836485148057604),(134,37783101241496818971803694),(136,4361079583780465806605415098916896),(137,37782769240639186508480532),(138,69826370838587),(142,626464763231352861892042875042),(143,76776087785532471915823172),(144,7449518127),(145,1040481),(146,1148549861341847756),(147,8892362092101781455012),(148,127554490237064),(149,468430992672464943),(150,37782769240641387679522869),(151,1085447783538786400),(152,36573806527524865042579462),(158,139103723774005),(160,55531981676597),(161,9002997515050206601364),(163,32040113279994026418315330),(165,279807698249713506401535770640),(168,37480611392548597035008028),(170,9298167940976811319452),(175,572023680042459209),(177,508967238012477517),(181,30830043654138991824936964),(185,8043748802220925706402),(188,2292169807571370293487072987627524),(189,57181517258799),(190,3556843525),(199,77078282337908892537995406),(201,534854477731978015660810477628),(206,3557064723),(209,12013690932),(211,3557031941),(220,1098976176620339252),(225,249),(226,1080981019094589574),(227,8255103046),(232,4575269945378930466844),(249,80273342496835),(250,11074183221),(251,1787980734951661572),(252,2150183033198864486649485104529412),(253,563017579627978772),(257,124804368744580),(260,68177841807427),(264,170159960956102633712153737105174216163372),(266,139654083772469),(267,11953868503918762827780),(268,30225949719762040749342724),(276,74357940935342691024519315),(281,508963389319012425),(287,6912925703),(288,807170154911494033511581073480),(292,572014334193319983),(296,5172559208745083154613084496306308),(300,1035941177416278150),(303,1416267480067650652310865052586768851905495086),(305,32039928803546089866297350),(313,544758000333999643854560608308),(315,77078097870500594793889958),(324,15053020595190753755202),(331,436896997912944672),(336,18777536198221792527885992874081648684),(337,563017030140936269),(340,990910679573102624),(341,131951194325124),(344,262474420603587150627922395140),(348,56079992397856),(351,4021845122214286106644),(357,7933005284632488460420),(359,8486403103244885926033),(360,68725651234869),(364,16107044936),(366,1148536116372226191),(375,508960089374457885),(376,1966243),(390,1787969188669947922),(391,598033),(394,9372080965826292457557),(400,544994935452770372),(404,6308945939),(405,14757823148216879308818),(421,68725986730013),(424,990910679573102740),(428,507957),(430,16979533911),(437,794632),(451,7181320242),(457,441403896880578610),(461,1031445275377049801),(468,1010193228122421062063626649629),(469,563003284903239712),(470,9372081014205542269014),(474,168797668231353641805062934865283362586652),(487,477434892520071234),(494,1139532216055480416),(508,125351507066948),(520,9371959417022582866041),(534,15436906723),(537,16443416628),(551,2150175607069564678944537427623940),(554,4501505510174120886311),(557,8449599695888791928980),(560,468430990793498671),(565,131948576833616),(573,572025875709927444),(580,508966138500735047),(590,1139537163924217958),(591,53332153065545),(592,252559717245803276298761584644),(593,468430992672546863),(598,7969898772232433369169),(599,4169432579004164341805),(600,75566940564456010818404530),(608,8117540287063797563444),(613,499771),(616,77078097798383619208437830),(617,4686036001855420047430),(623,508963939410526255),(627,1139533865389334624),(629,53332153114677),(636,7969952822025367101492),(637,968391031362986036),(641,51682885574663),(645,131956026753228),(647,9298239987019668201577),(659,70126220946838673564442760),(664,1008859098793811989),(666,50583239294995),(667,1040457422434017446),(669,563017027187785773),(672,85767611654165),(678,1013427578130604118),(690,1080985420899664029),(691,34156213174255431560503375),(697,1148536116775346377),(731,119989097659022580941733892),(737,1751958533056086060),(739,1842008532686258180),(741,21763099804354644795244548),(745,544994935452770340),(757,1783483730447679532),(759,1819512527466643500),(760,1842030525603495980),(763,3350833),(764,32038784983802034472189980),(767,80273342496875),(771,25390246441303524251942918),(772,2679109),(778,14610298737421724516418),(779,1026900988382969956),(781,954843394345042004),(782,1040453574143418569),(796,963850593599782998),(798,1008886589873487968),(832,1117012568181407864),(847,1040437),(855,123616465476733269268643844),(869,4169450606598088532013),(885,1080989268317249641),(887,1080990369707925609),(891,1116972980930379896),(899,4169432588350818648072),(929,68723436593188),(942,139654956302432),(948,1220705),(962,5704687648),(963,69827377741886),(967,1040471),(969,6510272582),(970,5704745013),(971,9408812373322977894601),(972,57181517430822),(973,8523849825),(979,468425493705203782),(982,794644),(984,495453140528439366),(985,8456732792),(991,69827377872990),(996,69827377872958),(999,8486529217774857560160),(1000,3557064724),(1002,262470492037476332793191841836),(1006,7969952819276588228755),(1008,123314603042287727034376258),(1011,4026966036),(1015,7969952819276588228756),(1018,508960090515644448),(1022,262470492037476332793527386156),(1023,4026966052),(1024,262474119257666047147497807878),(1036,508960090381426720),(1037,434214),(1039,69825498636358),(1046,5704687652),(1048,544997683828957251),(1049,563009333223923732),(1057,9194176532),(1060,6510256181),(1065,563003285574426677),(1068,1220640),(1069,131948576833584),(1070,314470321470415540720478142508),(1076,68723033915421),(1077,8389042205),(1080,72543814246074256494542984),(1082,563017031214342189),(1086,495453140528324678),(1099,56631157776457),(1108,38387859393796452441759781),(1119,1139528917520589001),(1125,508960090381459488),(1126,170158797597617918186886011465999340421166),(1128,4612231016111485501508),(1129,544994385696727110),(1135,9335043411426850447508),(1138,1148555359906676951),(1142,9076798001594171465878),(1146,3837386691975651647561),(1153,8456732784),(1163,54432000286740),(1166,9408884439714182652111),(1170,5111771402567281864138860839272596),(1171,56631359103055),(1172,9150490364358582894712),(1181,56630687899667),(1182,122408425186410819356295234),(1201,4899209223),(1206,6912622599),(1207,2150190453584585924434242635448324),(1208,696349),(1209,53331683303456),(1210,1148538315999994054),(1212,53332622778385),(1217,6510313559),(1231,37783433377475084505653318),(1235,563003285842878496),(1238,712771),(1241,1080990367828877417),(1249,434205),(1250,6509994013),(1252,67076786634805),(1254,237588),(1256,8117540287063193264261),(1260,563000534513369133),(1264,572025879535558743),(1270,309519165997544756919495245870),(1279,8449599694789079015572),(1282,32040297616812779986280454),(1283,6510305367),(1288,20771479616321144268780476713712910342),(1291,1040455223679312073),(1293,745559),(1297,53332622811168),(1298,30830043577577798159613956),(1299,1842008535035191302),(1302,4169459613798484222000),(1303,1008926177124515936),(1304,262470492037476332790507159556),(1305,56631359103049),(1308,2150173130585465956269840052797468),(1311,32644834507263269157642261),(1313,119687567288493311217205314),(1315,1122336),(1322,5704687624),(1323,4899110919),(1326,68723436593172),(1329,1368114),(1331,468429893160902701),(1333,68726725238869),(1335,279808000370424893023302664236),(1336,2535563671855448907461402672087084),(1337,69827377856572),(1339,262474421489161483201370275844),(1340,4169450606597887303728),(1344,2150190453584585937947240675246101),(1345,8523726907),(1349,572013783632502857),(1351,123155772080181),(1354,9150666049822886010953),(1356,68726724976693),(1362,508967238012370989),(1364,4169459613796068098093),(1370,9371981942711529709673),(1380,508963937866588197),(1385,75566055071188231870718099),(1386,56080931921940),(1392,1031444175731146949),(1393,9372026963314640625769),(1394,8855337961076086874140),(1398,1080922741421121609),(1402,6375858196),(1415,262149),(1418,136898996650116),(1420,18777536198221792417160497933645725740),(1430,51682885623881),(1432,2150170653798176453410861072367660),(1443,74357129229057803179671686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2508504 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x4d630a809d0619 0x17fc0f983a70226 0x1bdc23f83ab0222 0x3bc172801f162a) (w 0x7cc09a411181ce 0x10741f580cf0bfe 0xeac07782e50222 0x3e2073c0e7003e)) (q (w 0x39c30b8127021e 0x186c10180010556 0xaac09780fd017a 0x44c186388003) (w 0x12205ec09f0c7a 0xecc02b814701fa 0x7c2ff81f3017a 0x27c31e80010c72))) (q (q (w 0x4f424e4001805a 0x154512401f86b6 0x6ca01dc03b046e 0x7605580d1003a) (w 0x37204fc4330371 0xf403e40bd89ba 0x29cc39d403d8102 0x115c40d407d8e72)) (q (w 0x6206ec51b06c6 0x4142a68411016e 0xb200cc5a70b66 0x65c04f40e79386) (w 0x7ac1ac81bd0182 0x6544f68a78813f 0x7dc2f984010ffa 0x1540ed85eb0b86)))) (q (q (q (w 0x434265802d06b2 0xcc0738679013e 0x286c18787730672 0x65425e8a7881cf) (w 0x170c31285f3077e 0x27401d40ef8be2 0x76c43a81b1038e 0x664056881b01de)) (q (w 0x27c0168a1b061e 0x27e19c841301c6 0xa24118840106c9 0x258c587809b0b8e) (w 0x19e407b89cd077a 0x1dcc50d80e7013e 0x1dec01987810e2a 0x16d42d385b115c6))) (q (q (w 0xce3c783390192 0xef417686cb0bf1 0x27b412f83ad00fa 0xff434f81bd033e) (w 0x1f243c384e109c6 0x1cd439d81ef0902 0xcc39887390e06 0x169c2d885b50826)) (q (w 0x10400c83390192 0x28ba00cc5b30b4e 0x1ec31e403392ea 0x3644e8404189f6) (w 0x1fbc0a18a2e80fb 0x94204dc4330182 0x15cc03e8975079a 0x7742ce8748813f))))) (q (q (q (q (w 0x1f9c04c81928183 0x29c06087e681b3 0x55413d40c18cd6 0x28bc45f821d0982) (w 0x39e2b9832d12ea 0x2494126842d0451 0x30c00383dd0346 0x39c12782730596)) (q (w 0x1554344843309f2 0x304061c573065a 0x9d401940c18e0a 0x1cf2019c573043a) (w 0x102073c3a30736 0xce061802b0066 0x8e01280230fa1 0x392012c99f0ff9))) (q (q (w 0x128c59840419276 0x21742c787b10f7e 0x10e2061c55d0852 0x1c12077c4c50232) (w 0x11d423c8745000a 0x207cc73f0f9e 0x2e0058011002a 0x463b1886b0cd9)) (q (w 0x56384830f0ca5 0x1ba438483cf0e39 0x436576870a820b 0x43e217849b0251) (w 0xe4a088c169095d 0x15ec48b41138722 0x142a05ec233017a 0xf403f806d00de)))) (q (q (q (w 0x9645698b46807b 0xa54147856f0666 0x29ac150406f8aaa 0x295c05e8a1104c6) (w 0x3c000407f8192 0x1e62000c0130012 0xf3a004c23b0272 0x742007c0c9021a)) (q (w 0x1d043ca882d12e2 0x3e0168199001e 0x1c1407e87850059 0x106a007c9b3001e) (w 0x1e448b82e511ea 0xec409689d9015e 0x4e0cc80c9021a 0x98c03f817b14e1))) (q (q (w 0x297452b80bd03b6 0x1d043a285310f2a 0x862009c0c90026 0x1e625e802312da) (w 0x20cc29a834700d2 0x1c1416c83b1015e 0x4e01681990026 0x4c39f875b0209)) (q (w 0x169c2d289b3001e 0x8c0be8706801f 0xeac04e844e8027 0x1eb400487f50092) (w 0x1a623c801301fa 0xe9c1d9857b1631 0x1674034872680ff 0x1c6436c871f0e46)))))) (q (q (q (q (q (w 0x1694007871d0e02 0x2a92007c5a7005a 0x276402340bd89b2 0xba44b940478332) (w 0x2261928088820b 0x49e0df81330251 0x45c0cc800f018a 0x4b642485310fa2)) (q (w 0x14c4096804f01a1 0x1d040e8412d9092 0x84426e8566825f 0x137c09781d5096e) (w 0x1f9c3e8814114ce 0x1d0439f85310e7a 0x97416c80e31092 0x1eb2071c1990dde))) (q (q (w 0x4b40718a8f0a82 0x38e2d380c9001e 0xb2096c0b70a99 0x41407a40e381c6) (w 0x5ec28440f5837e 0x76c2bd896f14de 0x6743a181af0156 0x4d623a81990fa2)) (q (w 0x76c03f8419019d 0x1fe23a87e714ba 0x41e0cc810701e9 0x41c3278065024d) (w 0x45c03f80ab013a 0x1c7c1d383b3026a 0x167439381990db2 0x3c12e82d9018a)))) (q (q (q (w 0x42203fc0e30e3a 0x3160cc89d912da 0x27406281d50561 0x1fc4ec87ad0156) (w 0x1b6438f859d0e4e 0x1c740cc8719085e 0x76c085407f81c6 0x3163f387d114ba)) (q (w 0x41e08981631471 0x1eb203fc5a700fd 0x2d60cc81bd016a 0x25b409881190236) (w 0x1b6438f819909be 0x1c6403f871b0852 0x3c12e82d908ea 0x3e2d380e30e3a))) (q (q (w 0x17607e8a2300b9 0xb203fc10305dd 0x5e2007c5a5001e 0x38e064801305e6) (w 0x32a052c20b0149 0x16743a480a5003a 0x66442487450e0a 0x14da084c00f08a2)) (q (w 0x8c01b410b94c6 0x2bc05f8347096e 0x4ba011c1990762 0x42a01bc1991386) (w 0xcec4e4410b8332 0x50441988d103f6 0xdc085873d096e 0x212429887950fa2))))) (q (q (q (q (w 0x3c084825d05b2 0x6c424872a806f 0x8c39a401b806e 0x2b54395402390a6) (w 0xdc00d80230a62 0x2fa00dc00f08a2 0x169400d4023815e 0x5aa00dc02d0b4e)) (q (w 0x6fc58780d3013a 0x66407e87ad06b2 0x3c084c451006f 0x169c00d87190db2) (w 0x206c0bf80ec801f 0xd6456a80ab013a 0x3e007802c8037 0x2fa076c3b31195))) (q (q (w 0x165205fc3b1057e 0xd6404280b5017a 0x49408e836e817b 0xbc41968555117e) (w 0xac13d410b86fa 0x15940aa82cb0556 0xcb427d84c100f6 0x142c10e837d05e2)) (q (w 0xc19584548057 0x1fd404e8aa50ab6 0x3f43d680b5017a 0xbcc3b7800f0672) (w 0x21409c80130332 0x1d8c17983591036 0x3244d9835b0e92 0x1a2001c5550b3a)))) (q (q (q (w 0xc3c00a86510caa 0x96402188710192 0x274047401580a2 0x37c08280d301da) (w 0x10e02a80fd0f5a 0x1a64d98051821a 0x1ee022803f10e1 0x142c05c809101d1)) (q (w 0x194403d806f018e 0x15940648069061e 0xcb4001801506f2 0x19aa00ac555001e) (w 0xc00a886b00d2 0x3b407a40158192 0x3f400e809d01be 0x1c4c037c1990f5a))) (q (q (w 0x1ee38287090e16 0x562ce80c9002a 0x37c02483ab1461 0x1eb407e8055013a) (w 0x1263bc80098012 0x1d9c3a2875f0e1e 0x3244d9859d002a 0x1a60648068802b)) (q (w 0xb3c047c18f11c9 0x15541bc82dd05ae 0x1ac04740b98002 0xfc01e807705a6) (w 0xf60008295008a 0x134401fc459020d 0xac44ec853b0a2a 0x2e401e80c70106))))))) (q (q (q (q (q (q (w 0x1540f286510266 0x19ac1ac830f037e 0x155403487410e7e 0xaec064832d0672) (w 0x54007886b0332 0x1d7a001c0031366 0xc3b387450092 0xe2ce80c91366)) (q (w 0x1674001807b0e1d 0xe01685a70192 0x271433b856501d5 0x42c063808b0122) (w 0x15cc196837d0096 0x3c2aa800311da 0x31c3ee850a802b 0x3c2b9837d013e))) (q (q (w 0x19bc037403d8002 0x42c00a89c50022 0xf4064825d05b2 0x23b4196837d0096) (w 0x46001800f0aaa 0x77405080d901cd 0x3e439f87490cd6 0x23b4085803d0022)) (q (w 0xcb42aa837d0096 0x974007800d05b2 0xa2008c0c90006 0x1c165856f085a) (w 0x4421984fb0056 0x15cc085804b06de 0x1554001800d06fa 0xe000800f065a)))) (q (q (q (w 0x2b8422d81f50895 0x4cc13b40078176 0x155427a82531036 0xc06481088023) (w 0xa651c88cc802b 0x21c502809914ad 0x157c28588750057 0xb9c1768029071a)) (q (w 0x19442ca84d90296 0xd640f581e5037e 0x11440078339061e 0x19ac0cc87410e8a) (w 0x1874382855510d6 0x44007859d0e92 0xac32840298006 0xc3c1ac81eb037e))) (q (q (w 0x2a64015c1990e82 0x21d4285873d096e 0x14cc2ad856f000e 0x19ac2b280290a4a) (w 0x1c143a4801110d6 0x187422880150e8a 0x3c001859d0192 0xe8404a84b08023)) (q (w 0xcb42aa80070ade 0x1e215800f0a92 0x1c435856515c9 0x10ac48e859d0a1e) (w 0x187400886eb08de 0xe2d3800f0006 0xb2003c3b50841 0x1f740b940038006))))) (q (q (q (q (w 0xdf403e809f0596 0x22008c0010ae6 0xa00ac03711a6 0x13c03040038b4a) (w 0x270c06987790cee 0x3f44bc87f50cb2 0x102c1f2859d0e92 0xc207840d0016)) (q (w 0x291c0404029805a 0x107c32b82e300da 0x2c07e89790fea 0xc1f2840f081a) (w 0x2b940048036807b 0x32412e803d0cde 0x26014819910d2 0xac09484510935))) (q (q (w 0x16c0ed8117085e 0x7143f387d1018a 0x1d0412e85590132 0x7ac02a88690cd6) (w 0x6fc09981bd03ca 0x21c18786510332 0x24335830f0ca2 0x102c007819910d2)) (q (w 0xc207840d0016 0x98400a40098052 0x3f4069841f04ce 0xb42d28008802b) (w 0xc2c008827a8013 0x13c040402980ca 0xd2c333836b00da 0x2c07f859d0e26)))) (q (q (q (w 0xb8c004840f081a 0x169400183e5083e 0x10741d182a88057 0xac10e837d07ca) (w 0xc207840d0016 0xae07e802d001e 0xdf401ec8590fdd 0x2c00780090e0a)) (q (w 0x102c015840f081a 0x29c42140458006 0xdf4022866b0182 0x102c004802b0e0a) (w 0x1942022c00f0006 0x3dc07d866b0052 0x3c022821d06fa 0x1c14207840d0016))) (q (q (w 0xc20580090056 0x2c04d80328017 0x24015870506fa 0x3c001840b081e) (w 0xc3c280928007 0x4540a8400981fa 0xa618a87288017 0xae2bb869f0f65)) (q (w 0x33a019c8490e49 0x34c0298045944e 0xa243a380fd0dea 0x1d1c37a876b07ea) (w 0x1ddc17980fd083e 0xf434040498e8e 0x1c441be8573013e 0x3f41d383b30092)))))) (q (q (q (q (q (w 0xedc33a869f0efe 0xac3be83b10e4a 0xae00081c30e8e 0xaa01ec0450511) (w 0x70c34f877f0b4a 0x1162d380308057 0x1d1a015c1c30056 0x20643884027804e)) (q (w 0x24a425684208093 0x1f4340821d0fba 0xdf43cb8011013e 0xcb43bb802b0092) (w 0x9c01980fd0002 0x634f877f0e8e 0x4634f85a50efd 0x60e180450002))) (q (q (w 0xc4013c59d0ef9 0x39411c826e8057 0x33c144809d144e 0xbcc20b849f1486) (w 0x10ac01a80728067 0xa242378a95144e 0x105c24f8033019e 0x1c443bb876b0dea)) (q (w 0x1d1a019c0010e6e 0x4cc01980358b4e 0xce0cc8761037e 0xcc024c3b30069) (w 0x289c24f82888067 0x1dac37a87e70a06 0x12e00087370e22 0x1bd44e18b2d1471)))) (q (q (q (w 0x12c00087370ed6 0xcc02483390e22 0xd2019c02b0062 0x4018873707e2) (w 0x3f44b18a048093 0x6640df835903d6 0xcc01a81db03aa 0xac38880310ed6)) (q (w 0xbe000802e8067 0xe4400083610e6d 0xd2019c033071e 0xac2bb80330166) (w 0xbc20d402b8062 0x1c443bb874705e6 0xae01885a70056 0xac000804900b1))) (q (q (w 0x200401c80d28057 0x269c1b280fd020a 0x1dac01780fd00e2 0x1cdc3be825d0eee) (w 0x1143a3402f8002 0x1d8409e802b005e 0xf2015c0010e6e 0x1c44d380fd124e)) (q (w 0x9c3b586f501fa 0xd40008737047e 0x70c00880310056 0x745038a768003) (w 0xfbc1948199103e 0x1c5400287588023 0xae0648036804f 0xac017c69f0e95))))) (q (q (q (q (w 0xce502881a8063 0x11e400980c90169 0x5ec51640358002 0xe600084790242) (w 0x11e43ff8ac90069 0xd601c82f30002 0xe401a81110169 0x48c3bd82f30026)) (q (w 0x97423c810d0192 0x5bc45440138002 0x6c4010809d12de 0x32400081990ffe) (w 0xd60b48aa88043 0x4e0188013005d 0xbe0ca85f70c1d 0x38c01d805304dd))) (q (q (w 0x2b5404e81bf010a 0x167439c819906b2 0xbcc41884810006 0x10a018c0130002) (w 0x120412e810d1062 0x51a018c0010062 0x1d9c37883ab052e 0x1de400980030e6a)) (q (w 0x1cd400f80fd0002 0x400980030062 0xe62ce87388063 0x1a021c0010006) (w 0x8dc03189c50f4e 0x2064179883108f2 0x3c19c80430002 0x11e412e810d0026)))) (q (q (q (w 0x1e07e80010062 0x1c39a835d0ef1 0x1e00080130006 0x423c825d00a1) (w 0x1c51987350dba 0x401880130006 0x2b544b18100800f 0x1cac37080318332)) (q (w 0x25a021c0010006 0x27440d817f0076 0x10c022cad506b2 0x4c001872b0dc2) (w 0x92021c0070002 0x128c119832710ea 0xd6406e8363038e 0x9611b80010902))) (q (q (w 0xc39584e70e92 0x43a287410dc2 0x1e00380130086 0x4e00385b1002d) (w 0xca021c5b10e71 0xce3f38a5703b6 0xd44512820501b5 0xcc04c809d019a)) (q (w 0x1540f581e507aa 0x1a7c1ac81bf0cf2 0x3dc00084810332 0x2a406482b906f6) (w 0x29402a80ca8067 0x4c019869f0e52 0x1a7c3b94033800e 0x47a019c0330093)))))))) (q (q (q (q (q (q (w 0xd441a982050a92 0x19e41bd832d07aa 0x26405780a70e52 0x13c08780c48097) (w 0x34408b81eb0266 0x1f441ac81bf00aa 0x114412e85590332 0x1a7c39d804b0002)) (q (w 0x114400380130aee 0x1a009c0490066 0x4e00980338b4e 0x4009801f002d) (w 0x16c40af8780802f 0x40098007002e 0x234c4d68024802f 0x9b200fc001046e))) (q (q (w 0x960fc86150b6e 0xc64d680450061 0x4c00b801f0026 0xc10a40138066) (w 0x7e00980178002 0x28941b280f312c5 0xd6440d817f0076 0x2b5404e80ab0de2)) (q (w 0x7e009801f0e6a 0x5e00980170e69 0x21743ea84610f91 0x1d454584d308f6) (w 0x452e823708f2 0xb444ec80c28067 0x1abc51c80250a3e 0xa2405580a70082)))) (q (q (q (w 0x2a2c26980330c2a 0x24ec11b847900ea 0x169c3bd40258002 0xd7405b8779004a) (w 0x1bc40038413002e 0x400f80130ece 0xc01b874a800f 0xdc39540138002)) (q (w 0x1e02009c0c90026 0x402180030b5e 0x4e003869f0026 0x5e3b280030e5d) (w 0x7e3c080030e71 0x240a009c78f0025 0x4e00380130a02 0x9625389e10e81))) (q (q (w 0xfd41d589630079 0x1dcc00a80fd07d6 0x32428080670006 0x16d43a540158002) (w 0x560338003002a 0x4c00380010a02 0xc3a540138d3e 0xc400940338e56)) (q (w 0x140434f89028027 0x6645404031800e 0xc434f80148077 0x5600080070a02) (w 0xc639880030ee5 0xf636e80030df9 0x17a020c15f0001 0x21f4230832711ea))))) (q (q (q (q (w 0xd6406e8363112e 0x449d823708f2 0x544d685010082 0x6c2003c013000e) (w 0xea2009c19b03a6 0x4c2f885ef127a 0x4e053810300fe 0x237a00ac0430e55)) (q (w 0x19e438a872907c2 0xc3ae40418e76 0xdc021c01f002a 0x1cb201bc69f0002) (w 0xda022c7590006 0x82400d40378192 0x1c5200dc001006e 0x2a01bc0030d3e))) (q (q (w 0x2a0c01080350026 0x2e0cc824909b6 0x4e00080370e05 0x2c4e287690081) (w 0x11d406483390006 0xbe4017400b8002 0x12a4235885b0482 0xa1c0a6814f094e)) (q (w 0x428084750016 0x46409580b48017 0x69c05884290262 0x1a7c55a80fd004e) (w 0x86064800108a2 0x46c10b86090481 0x1d3c2e9832108e6 0xa1c14284a70952)))) (q (q (q (w 0xb640028021094a 0x400180130016 0x24003801b0672 0xe439d40098002) (w 0x41ae80090246 0x2e1ae80148013 0x2c1ad869f0085 0x3e438c400b8002)) (q (w 0x26004800a8027 0x1c543a5800d0e51 0x1dbc02e400b8006 0x2434f801f07e2) (w 0x1d22006c0010036 0x1a7c3c0800d0b4e 0xc38a40098012 0x3c39440038e06))) (q (q (w 0x1f844b685c6801b 0x11d406481991592 0x1416c40158002 0x1ffc08c8015008a) (w 0x4dc01d809d03b6 0x79406f81a7019e 0x66407e81bf037a 0x1e6c00180310192)) (q (w 0x1e41a340158002 0x20b405f80470146 0x1ca401480af0046 0x6643cd8015001e) (w 0x2400380010aee 0xa8c00840158056 0x104c2ae802507de 0x181c4ff83f88023)))))) (q (q (q (q (w 0xca41d1831f0132 0x1c2c1c380cf08a6 0x1e4c1f88983050a 0x206c09c805701fa) (w 0x13ac008800d0332 0x2401580150002 0x169c39d4011800e 0x401980070016)) (q (w 0x196c03285268017 0x33c50b80fb009a 0xce4057800f025a 0x35400880330016) (w 0xe00080070006 0x7407d80890b95 0x33c52a813901e2 0x2c0df81bd015e))) (q (q (w 0xf400880070332 0x1a7c00180170002 0x81451f40038002 0x12dc04c83510326) (w 0x19e41ea80d70eb2 0x2b52005c0990706 0x2a007c9ad0942 0x23400684750b4e)) (q (w 0xca42e5400b8002 0x33c0688af501f6 0xd6c0058018802b 0x71c244803e8017) (w 0xac443a84bf13b2 0x5404e800b0e82 0x3c23a80dd011a 0x6fc00e81eb01c2)))) (q (q (w 0x6644d68359015a 0x2e3c780011386 0xec00280ef0e79 0x16d43a087050026) (w 0x114406e80af001a 0x7ac070800f002a 0xd6405681bf003a 0x2c16c8199135a)) (w 0x400380030f1e 0x1680110012 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h20 h27 h28 h44 h58 h59 h64 h79 h92 h96 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u27 (R u15 (R u12 Z518 12) 15) 27)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u92 Z1639 92) 96) 128)
  have u94 := (R u128 (R u96 (R u92 Z1645 92) 96) 128)
  have u88 := (R u128 (R u96 (R u92 Z1650 92) 96) 128)
  have u80 := (R u128 (R u96 (R u92 Z1651 92) 96) 128)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2508504 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u101 (R u65 Z1703 65) 101),(R u15 Z2400 15),Z3632⟩,⟨(R (R Z405 u80 80) u88 88),Z1869,Z2664,Z3992⟩,⟨(R u12 Z788 12),Z2045,Z2859,Z4103⟩,⟨(R u21 Z1141 21),Z2254,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4167⟩⟩,⟨⟨(R u1 Z43 1),Z1752,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3742⟩,⟨Z465,(R u37 Z1907 37),Z2699,(R Z4022 u20 20)⟩,⟨Z920,(R u57 Z2067 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4119⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2325,(R u128 (R u96 Z3297 96) 128),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u65 Z117 65),Z1787,Z2583,Z3896⟩,⟨Z504,(R u37 Z1961 37),Z2769,Z4040⟩,⟨(R Z983 u91 91),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2975 121),Z4135⟩,⟨(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59) u155 155),Z2353,Z3322,(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z180,Z1825,(R (R Z2619 u59 59) u179 179),Z3944⟩,⟨(R (R Z670 u69 69) u79 79),Z2009,Z2814,Z4085⟩,⟨(R u85 Z1069 85),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),(R u57 Z3112 57),Z4151⟩,⟨(R Z1521 u32 32),Z2374,Z3501,(R Z1521 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1724,Z2413,Z3642⟩,⟨(R (R Z429 u11 11) u137 137),(R u37 (R Z1888 u5 5) 37),Z2679,Z4000⟩,⟨(R u21 (R u1 Z836 1) 21),Z2049,(R (R Z2881 u64 64) u184 184),Z4107⟩,⟨(R Z1154 u151 151),(R Z2274 u76 76),Z3227,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z64 65),Z1758,(R u57 Z2490 57),Z3810⟩,⟨(R u12 Z472 12),(R u37 Z1913 37),(R u37 (R u21 Z2719 21) 37),(R Z4026 u20 20)⟩,⟨Z925,(R u57 Z2080 57),(R u121 Z2933 121),Z4123⟩,⟨Z1288,Z2333,(R u128 Z3302 128),Z1288⟩⟩,⟨⟨(R u65 Z128 65),Z1797,Z2590,Z3904⟩,⟨(R (R (R Z561 u76 76) u79 79) u91 91),(R u37 Z1972 37),Z2777,Z4044⟩,⟨(R Z1038 u88 88),Z2154,(R u121 Z2980 121),Z4139⟩,⟨(R u96 (R u92 Z1438 92) 96),Z2359,Z3328,(R u96 (R u92 Z1438 92) 96)⟩⟩,⟨⟨Z284,(R (R Z1839 u44 44) u164 164),Z2644,Z3951⟩,⟨(R Z719 u80 80),Z2019,Z2826,Z4089⟩,⟨(R u21 Z1078 21),Z2205,(R u121 Z3132 121),Z4155⟩,⟨(R u15 Z1569 15),Z2385,Z3519,(R u15 Z1569 15)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1729,(R Z2432 u79 79),Z3661⟩,⟨(R u65 Z443 65),(R u101 Z1892 101),Z2686,Z4008⟩,⟨(R u85 (R u65 Z868 65) 85),Z2053,(R u128 Z2899 128),Z4111⟩,⟨Z1192,(R u37 Z2281 37),(R (R (R Z3234 u59 59) u64 64) u191 191),Z1192⟩⟩,⟨⟨(R u65 Z70 65),Z1770,Z2548,Z3821⟩,⟨Z478,(R u101 Z1935 101),(R u101 (R u85 Z2745 85) 101),(R Z4030 u20 20)⟩,⟨Z934,(R u121 Z2100 121),(R u121 Z2937 121),Z4127⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2341,(R u128 (R u96 Z3306 96) 128),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u12 Z146 12),Z1801,Z2594,Z3909⟩,⟨(R (R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44) u140 140),(R u101 Z1986 101),Z2792,Z4048⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2165,(R u121 Z3028 121),Z4143⟩,⟨(R u85 Z1490 85),Z2366,Z3359,(R u85 Z1490 85)⟩⟩,⟨⟨Z336,(R (R Z1844 u44 44) u164 164),Z2648,Z3956⟩,⟨(R u15 Z727 15),Z2026,Z2837,Z4095⟩,⟨(R u21 Z1085 21),Z2218,(R u121 Z3144 121),Z4159⟩,⟨(R u15 Z1573 15),(R u15 Z2389 15),Z3525,(R u15 Z1573 15)⟩⟩⟩,⟨⟨⟨Z35,Z1735,Z2450,Z3668⟩,⟨Z459,(R u101 Z1898 101),Z2693,Z4016⟩,⟨Z901,Z2057,(R u57 Z2925 57),Z4115⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u101 Z2310 101),(R u128 Z3292 128),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u1 Z92 1),Z1774,(R (R Z2563 u58 58) u178 178),Z3854⟩,⟨Z492,(R u101 Z1939 101),Z2765,Z4036⟩,⟨(R u27 Z956 27),Z2117,(R u121 Z2942 121),Z4131⟩,⟨(R Z1339 u94 94),Z2346,Z3317,(R Z1339 u94 94)⟩⟩,⟨⟨(R Z164 u20 20),Z1814,Z2613,Z3916⟩,⟨Z651,(R u101 Z1997 101),Z2806,Z4081⟩,⟨(R u85 Z1064 85),Z2169,Z3052,Z4147⟩,⟨Z1517,Z2370,Z3495,Z1517⟩⟩,⟨⟨(R Z401 u80 80),Z1865,Z2655,Z3960⟩,⟨(R u15 Z781 15),Z2031,Z2853,Z4099⟩,⟨(R u21 Z1130 21),Z2222,Z3168,Z4163⟩,⟨(R u37 (R u1 Z1677 1) 37),Z2394,Z3598,(R u37 (R u1 Z1677 1) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 (R u65 Z1704 65) 101),(R u15 Z2401 15),Z3635⟩,⟨Z406,Z1870,Z2674,Z3994⟩,⟨(R u12 Z790 12),Z2046,Z2862,Z4104⟩,⟨(R u21 Z1142 21),Z2260,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z44 1),Z1753,(R u128 Z2475 128),Z3746⟩,⟨Z469,(R u37 Z1908 37),Z2700,(R Z4023 u20 20)⟩,⟨Z922,(R u57 Z2070 57),(R u121 Z2930 121),Z4120⟩,⟨(R u121 Z1271 121),Z2329,(R u128 Z3298 128),(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z118 65),Z1788,Z2586,Z3899⟩,⟨Z505,(R u37 Z1969 37),Z2770,Z4041⟩,⟨Z1018,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2977 121),Z4136⟩,⟨(R u96 (R u92 Z1431 92) 96),Z2354,Z3323,(R u96 (R u92 Z1431 92) 96)⟩⟩,⟨⟨Z183,Z1828,Z2641,Z3947⟩,⟨Z671,Z2011,Z2815,Z4086⟩,⟨(R u85 Z1073 85),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),(R u57 Z3117 57),Z4152⟩,⟨(R Z1524 u32 32),Z2379,Z3505,(R Z1524 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1726,Z2414,Z3644⟩,⟨(R u65 Z434 65),(R u101 Z1889 101),Z2680,Z4002⟩,⟨(R u21 (R u1 Z842 1) 21),Z2050,(R (R Z2884 u64 64) u184 184),Z4108⟩,⟨(R u85 Z1168 85),(R Z2275 u76 76),Z3231,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1761,(R u121 Z2516 121),Z3813⟩,⟨(R u12 Z473 12),(R u101 Z1932 101),(R u37 (R u21 Z2720 21) 37),(R Z4027 u20 20)⟩,⟨Z929,Z2086,(R u121 Z2934 121),Z4124⟩,⟨Z1293,Z2335,(R u128 (R u96 Z3303 96) 128),Z1293⟩⟩,⟨⟨(R u65 Z129 65),Z1798,Z2591,Z3905⟩,⟨(R (R (R Z563 u76 76) u79 79) u91 91),(R u37 Z1974 37),Z2778,Z4045⟩,⟨(R u21 Z1044 21),Z2160,(R u121 Z2981 121),Z4140⟩,⟨(R u21 Z1449 21),Z2361,Z3351,(R u21 Z1449 21)⟩⟩,⟨⟨Z287,(R (R Z1840 u44 44) u164 164),Z2645,Z3952⟩,⟨(R (R Z720 u80 80) u94 94),Z2022,Z2829,Z4090⟩,⟨(R u21 Z1080 21),Z2206,(R u121 Z3137 121),Z4156⟩,⟨(R u27 (R u15 Z1570 15) 27),(R u15 Z2386 15),Z3521,(R u27 (R u15 Z1570 15) 27)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1730,Z2435,Z3663⟩,⟨(R u65 Z446 65),(R u101 Z1894 101),Z2687,Z4010⟩,⟨(R u85 (R u65 Z873 65) 85),Z2054,(R Z2908 u88 88),Z4112⟩,⟨Z1198,(R u37 Z2284 37),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1198⟩⟩,⟨⟨(R u65 Z71 65),Z1771,Z2551,Z3823⟩,⟨Z479,(R u101 Z1936 101),(R u101 (R u85 Z2746 85) 101),(R Z4031 u20 20)⟩,⟨Z936,(R u121 Z2102 121),(R u121 Z2939 121),Z4128⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2343,(R u128 (R u96 Z3309 96) 128),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u12 Z150 12),Z1808,Z2604,Z3911⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44) u140 140),(R u101 Z1987 101),Z2796,Z4049⟩,⟨(R u85 Z1060 85),Z2166,(R u121 Z3036 121),Z4144⟩,⟨Z1506,Z2367,Z3417,Z1506⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1846,Z2649,Z3957⟩,⟨(R u15 Z734 15),Z2028,Z2838,Z4096⟩,⟨(R u85 Z1108 85),Z2219,(R u121 Z3150 121),Z4160⟩,⟨Z1659,Z2390,Z3545,Z1659⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1737,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3670⟩,⟨(R u12 Z460 12),(R u101 (R Z1904 u69 69) 101),Z2694,(R Z4017 u20 20)⟩,⟨Z903,Z2058,(R u57 Z2926 57),Z4116⟩,⟨(R u57 Z1242 57),(R u101 Z2311 101),(R u128 Z3293 128),(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z104 1),Z1775,(R (R Z2565 u58 58) u178 178),Z3866⟩,⟨Z495,Z1958,Z2766,Z4037⟩,⟨(R Z959 u20 20),Z2122,(R u121 Z2944 121),Z4132⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2348,Z3318,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z173,Z1817,(R (R Z2615 u59 59) u179 179),Z3917⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 Z1998 101),Z2811,Z4082⟩,⟨(R u85 Z1065 85),Z2170,Z3105,Z4148⟩,⟨Z1518,Z2371,Z3496,Z1518⟩⟩,⟨⟨(R Z402 u88 88),Z1866,Z2658,(R Z3982 u20 20)⟩,⟨(R u15 (R u12 Z782 12) 15),Z2034,Z2855,Z4100⟩,⟨(R u21 Z1131 21),Z2250,Z3178,Z4164⟩,⟨(R u37 (R u1 Z1678 1) 37),(R u15 Z2395 15),Z3602,(R u37 (R u1 Z1678 1) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1712,(R u15 Z2402 15),Z3639⟩,⟨(R u1 Z414 1),(R u37 Z1876 37),Z2676,Z3996⟩,⟨Z792,Z2047,Z2871,Z4105⟩,⟨(R u21 Z1143 21),Z2263,(R Z3209 u94 94),(R u21 Z1143 21)⟩⟩,⟨⟨(R u1 Z45 1),Z1754,(R Z2483 u80 80),Z3749⟩,⟨(R u12 Z470 12),(R u37 Z1910 37),(R u37 (R u21 Z2710 21) 37),(R Z4024 u20 20)⟩,⟨Z923,(R u57 Z2074 57),(R u121 Z2931 121),Z4121⟩,⟨(R u121 Z1280 121),Z2330,(R u128 (R u96 Z3299 96) 128),(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z125 65),Z1791,Z2588,(R Z3900 u20 20)⟩,⟨(R Z506 u76 76),(R u37 Z1970 37),Z2771,Z4042⟩,⟨(R u92 Z1029 92),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2978 121),Z4137⟩,⟨(R u96 (R u92 Z1433 92) 96),Z2356,Z3325,(R u96 (R u92 Z1433 92) 96)⟩⟩,⟨⟨Z186,Z1831,Z2642,Z3948⟩,⟨Z681,Z2016,Z2823,Z4087⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),(R u57 Z3118 57),Z4153⟩,⟨(R u27 (R u15 Z1565 15) 27),Z2382,Z3506,(R u27 (R u15 Z1565 15) 27)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1727,Z2420,Z3645⟩,⟨(R u65 Z437 65),(R u101 Z1890 101),Z2683,Z4004⟩,⟨(R u21 (R u1 Z847 1) 21),Z2051,(R (R Z2885 u64 64) u184 184),Z4109⟩,⟨(R u85 Z1171 85),Z2276,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z68 65),Z1763,Z2537,Z3816⟩,⟨(R u12 Z474 12),(R u101 Z1933 101),(R u101 (R u85 Z2736 85) 101),(R Z4028 u20 20)⟩,⟨Z930,(R u121 Z2093 121),(R u121 Z2935 121),Z4125⟩,⟨Z1305,Z2339,(R u128 Z3304 128),Z1305⟩⟩,⟨⟨(R u65 Z130 65),Z1799,Z2592,Z3906⟩,⟨(R u12 Z576 12),(R Z1983 u167 167),Z2790,Z4046⟩,⟨(R u21 Z1048 21),Z2161,(R u121 Z2982 121),Z4141⟩,⟨(R u21 Z1452 21),Z2362,Z3353,(R u21 Z1452 21)⟩⟩,⟨⟨Z288,(R (R Z1842 u44 44) u164 164),Z2646,Z3954⟩,⟨(R Z722 u94 94),Z2023,Z2830,Z4092⟩,⟨(R u21 Z1081 21),Z2215,(R u121 Z3138 121),Z4157⟩,⟨(R u27 Z1571 27),Z2387,Z3522,(R u27 Z1571 27)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1732,Z2437,Z3665⟩,⟨(R u65 Z449 65),(R u101 Z1895 101),Z2689,Z4012⟩,⟨(R u85 (R u65 Z875 65) 85),Z2055,(R u57 Z2923 57),Z4113⟩,⟨(R (R Z1203 u20 20) u32 32),(R u37 Z2287 37),(R Z3263 u95 95),(R (R Z1203 u20 20) u32 32)⟩⟩,⟨⟨Z88,Z1772,Z2560,Z3824⟩,⟨Z484,(R u101 Z1937 101),Z2753,(R Z4032 u20 20)⟩,⟨(R u27 Z953 27),(R u121 Z2106 121),(R u121 Z2940 121),Z4129⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2344,(R u128 (R u96 Z3310 96) 128),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u12 Z156 12),Z1811,Z2607,Z3912⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u101 Z1995 101),Z2802,Z4079⟩,⟨(R u85 Z1061 85),Z2167,(R u121 Z3037 121),Z4145⟩,⟨Z1507,Z2368,Z3488,Z1507⟩⟩,⟨⟨Z353,Z1848,Z2652,Z3958⟩,⟨(R (R u15 (R Z747 u11 11) 15) u143 143),Z2029,Z2849,Z4097⟩,⟨(R u85 Z1109 85),Z2220,Z3155,Z4161⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u15 Z2391 15),Z3546,(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1749,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3689⟩,⟨(R u12 Z462 12),Z1905,Z2695,(R Z4020 u20 20)⟩,⟨(R Z904 u20 20),Z2060,(R u57 Z2927 57),Z4117⟩,⟨(R u57 Z1245 57),(R u101 Z2316 101),(R u128 (R u96 Z3294 96) 128),(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z115 65),Z1782,(R (R Z2567 u58 58) u178 178),Z3868⟩,⟨Z502,(R u37 Z1959 37),Z2767,Z4038⟩,⟨Z969,Z2124,(R u121 Z2945 121),Z4133⟩,⟨(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59) u155 155),Z2349,Z3319,(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z174,Z1818,(R (R Z2616 u59 59) u179 179),Z3942⟩,⟨(R (R Z666 u69 69) u79 79),(R u101 Z1999 101),Z2812,Z4083⟩,⟨(R u85 Z1066 85),Z2181,(R u57 Z3106 57),Z4149⟩,⟨Z1519,Z2372,Z3498,Z1519⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z1867,Z2659,Z3984⟩,⟨(R u15 (R u12 Z784 12) 15),Z2042,Z2856,Z4101⟩,⟨(R u21 Z1133 21),Z2251,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4165⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u15 Z2398 15),Z3603,(R u101 (R u65 Z1692 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1723,Z2409,Z3641⟩,⟨(R u1 Z415 1),(R u37 Z1880 37),Z2677,Z3998⟩,⟨(R u12 Z795 12),Z2048,(R (R Z2880 u64 64) u184 184),Z4106⟩,⟨(R u21 Z1144 21),(R Z2272 u76 76),Z3211,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z63 65),Z1755,Z2488,Z3756⟩,⟨(R u12 Z471 12),(R u37 Z1911 37),(R u37 (R u21 Z2716 21) 37),(R Z4025 u20 20)⟩,⟨Z924,(R u57 Z2076 57),(R u121 Z2932 121),Z4122⟩,⟨(R Z1282 u91 91),Z2332,(R u128 (R u96 Z3300 96) 128),(R Z1282 u91 91)⟩⟩,⟨⟨(R u65 Z127 65),Z1796,Z2589,Z3901⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R u37 Z1971 37),Z2776,Z4043⟩,⟨(R u92 Z1030 92),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2979 121),Z4138⟩,⟨(R u92 Z1435 92),Z2358,Z3327,(R u92 Z1435 92)⟩⟩,⟨⟨(R Z188 u76 76),Z1837,Z2643,Z3949⟩,⟨Z704,Z2017,Z2824,Z4088⟩,⟨(R u21 Z1077 21),Z2201,Z3129,Z4154⟩,⟨(R u27 Z1566 27),Z2383,Z3517,(R u27 Z1566 27)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1728,Z2425,Z3651⟩,⟨(R u65 Z440 65),(R u101 Z1891 101),Z2685,Z4007⟩,⟨(R u85 (R u65 Z862 65) 85),Z2052,(R u128 Z2893 128),Z4110⟩,⟨(R (R Z1180 u88 88) u95 95),(R u37 Z2278 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z1180 u88 88) u95 95)⟩⟩,⟨⟨(R u65 Z69 65),Z1765,Z2541,Z3820⟩,⟨(R u12 Z475 12),(R u101 Z1934 101),(R u101 (R u85 Z2742 85) 101),(R Z4029 u20 20)⟩,⟨Z932,(R u121 Z2096 121),(R u121 Z2936 121),Z4126⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2340,(R u128 (R u96 Z3305 96) 128),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z141,Z1800,Z2593,Z3907⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44) u140 140),(R u101 Z1985 101),Z2791,Z4047⟩,⟨(R u21 Z1052 21),Z2164,Z2998,Z4142⟩,⟨(R u21 Z1456 21),Z2365,Z3357,(R u21 Z1456 21)⟩⟩,⟨⟨Z333,(R (R Z1843 u44 44) u164 164),Z2647,Z3955⟩,⟨(R (R Z723 u80 80) u94 94),Z2025,Z2832,Z4093⟩,⟨(R u21 Z1083 21),Z2217,(R u121 Z3143 121),Z4158⟩,⟨(R u27 (R u15 Z1572 15) 27),Z2388,Z3524,(R u27 (R u15 Z1572 15) 27)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1734,Z2439,Z3666⟩,⟨Z455,(R u101 Z1896 101),Z2692,Z4014⟩,⟨Z883,Z2056,(R u57 Z2924 57),Z4114⟩,⟨Z1235,(R u101 Z2304 101),(R u128 Z3291 128),Z1235⟩⟩,⟨⟨(R u1 Z91 1),Z1773,(R (R Z2562 u58 58) u178 178),Z3825⟩,⟨Z491,(R u101 Z1938 101),Z2764,(R Z4033 u20 20)⟩,⟨(R u27 Z954 27),(R u121 Z2109 121),(R u121 Z2941 121),Z4130⟩,⟨(R u92 Z1328 92),Z2345,(R u128 Z3311 128),(R u92 Z1328 92)⟩⟩,⟨⟨(R u12 Z159 12),Z1813,Z2610,Z3914⟩,⟨Z618,(R u101 Z1996 101),Z2803,Z4080⟩,⟨(R u85 Z1062 85),Z2168,(R u121 Z3039 121),Z4146⟩,⟨Z1510,Z2369,Z3491,Z1510⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z1851,Z2653,Z3959⟩,⟨(R u15 (R u12 Z778 12) 15),Z2030,Z2850,Z4098⟩,⟨Z1129,Z2221,Z3158,Z4162⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u15 Z2392 15),Z3551,(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1750,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3703⟩,⟨(R u12 Z463 12),(R u37 Z1906 37),Z2698,(R Z4021 u20 20)⟩,⟨(R Z906 u20 20),Z2064,(R u57 Z2928 57),Z4118⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u101 Z2317 101),(R u128 Z3295 128),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u65 Z116 65),Z1785,Z2577,Z3872⟩,⟨Z503,(R u37 Z1960 37),Z2768,Z4039⟩,⟨Z972,Z2135,(R u121 Z2974 121),Z4134⟩,⟨(R (R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59) u155 155),Z2351,Z3321,(R (R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z177,Z1822,(R (R Z2618 u59 59) u179 179),(R Z3943 u20 20)⟩,⟨(R (R Z668 u69 69) u79 79),(R u101 Z2000 101),Z2813,Z4084⟩,⟨(R u85 Z1068 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3111 57),Z4150⟩,⟨Z1520,Z2373,Z3500,Z1520⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z1868,Z2661,Z3991⟩,⟨(R u15 Z786 15),Z2043,Z2858,Z4102⟩,⟨(R u21 Z1140 21),Z2252,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4166⟩,⟨(R u101 (R u65 Z1698 65) 101),Z2399,Z3613,(R u101 (R u65 Z1698 65) 101)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
