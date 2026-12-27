import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s2696166 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15772057652) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12282355879) (lf 1695939) (lf 141304224768221)) (node (lf 112710479126669) (lf 35737416622121) (lf 1108007568553951430) (lf 3522857)) (node (lf 30238650327059) (lf 12685107355) (lf 13134568226422339960868) (lf 3441009)) (node (lf 86441664234464075638292494) (lf 105015642808479) (lf 1657385143260479536) (lf 100066027552796))) (node (node (node (lf 11074084997) (lf 12885778496) (lf 11074084997) (lf 11074084997)) (lf 1044931881915957412) (lf 15906480325) (lf 210014908956734)) (node (lf 927837190414786694) (lf 864788446912544936) (lf 9224371956933029675162) (lf 3408183)) (node (lf 118208171532435) (lf 68723839311925) (lf 1108016365385072806) (lf 3416479)) (node (lf 18143888220177) (lf 140750441922736) (lf 2056439) (lf 10603749406))) (node (node (node (lf 10134610055) (lf 14362173526) (lf 10134610055) (lf 10134610055)) (lf 3288703013) (lf 16040714439) (lf 3449251)) (node (lf 10403111059) (lf 12550824083) (lf 139103053652125) (lf 3260747)) (node (lf 17044376608787) (lf 106115557138605) (lf 1925227) (lf 92368640737296)) (node (lf 55528357437477) (lf 13758931077) (lf 16443547829) (lf 1597475))) (node (node (lf 10268778631) (lf 8707709976289488437388) (lf 1728595) (lf 3490077)) (node (lf 99516071190675) (lf 1396149973036711958) (lf 17248805085) (lf 3211615)) (node (lf 51131384602653) (lf 35738356211743) (lf 110016824868412175078228012) (lf 98966247473176)) (node (lf 125906229436549) (lf 15638077639) (lf 2056315) (lf 105564391079976)))) (node (node (node (node (lf 1597573) (lf 12214362166) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 1925339) (lf 141304224653501)) (node (lf 918828892453732493) (lf 3288703017) (lf 1108007568553853078) (lf 3260715)) (node (lf 47832446984199) (lf 12550824091) (lf 9003074085041039229124) (lf 3391859)) (node (lf 122606218076311) (lf 1581121) (lf 1007715) (lf 117658213859356))) (node (node (node (lf 13221601413) (lf 14362001475) (lf 13221601413) (lf 13221601413)) (lf 1044931881915941000) (lf 15906480269) (lf 17249050817)) (node (lf 82209907429036952849055752) (lf 864788446778294416) (lf 68725718605853) (lf 3522871)) (node (lf 118209782210711) (lf 33538661785629) (lf 66527500738601) (lf 3539325)) (node (lf 10625473221738958618640) (lf 581699) (lf 2056419) (lf 10604077086))) (node (node (node (lf 13355901063) (lf 15301697636) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 16040714383) (lf 3383707)) (node (lf 7748434236364146507923) (lf 1387141674136125460) (lf 6376087583) (lf 3293521)) (node (lf 102815008792731) (lf 139101174472877) (lf 1007723) (lf 9664225296)) (node (lf 55528894341157) (lf 1630279) (lf 2023639) (lf 14362632278))) (node (node (lf 92919001325701) (lf 7449468967) (lf 14430134419) (lf 3490079)) (node (lf 99516071190661) (lf 105015642742935) (lf 14899970256) (lf 3342691)) (node (lf 103914386186389) (lf 4362592287) (lf 139104127393965) (lf 13087473688)) (node (lf 8412526040113556504708) (lf 15638077577) (lf 1007707) (lf 125355600674856)))) (node (node (node (node (lf 1335443) (lf 12214689846) (lf 1335443) (lf 1335443)) (lf 10920688686960707141640) (lf 7315497029) (lf 9445872513900345131196)) (node (lf 87420906365063) (lf 3288670225) (lf 991257) (lf 3457325)) (node (lf 118207768879251) (lf 35738222026805) (lf 9003074083391570215076) (lf 3424633)) (node (lf 999886538786652302) (lf 11806208975238779502624) (lf 811059) (lf 136349911810076))) (node (node (node (lf 7231862348606289805445) (lf 1925187) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532077) (lf 7449747535) (lf 3187075)) (node (lf 936845489248256136) (lf 3557187603) (lf 68725718491165) (lf 3277117)) (node (lf 1253401) (lf 95507501207548606221221916) (lf 15638241449) (lf 3441023)) (node (lf 417827) (lf 1630403) (lf 1859763) (lf 11274616867))) (node (node (node (lf 22541666164743) (lf 16643981419) (lf 22541666164743) (lf 22541666164743)) (lf 11879686285) (lf 5436448785) (lf 3457297)) (node (lf 3556941843) (lf 846776247694688404) (lf 12913148743045081579550) (lf 3490133)) (node (lf 120407194820755) (lf 139100905971869) (lf 2056427) (lf 15771762704)) (node (lf 95119098552453) (lf 1761479) (lf 25233924200) (lf 1335403))) (node (node (lf 10268844169) (lf 16040468655) (lf 761877) (lf 3309861)) (node (lf 810733704834072708) (lf 1107986125593821334) (lf 1859683) (lf 3457381)) (node (lf 846763051944411276) (lf 4228309023) (lf 909391) (lf 15771828248)) (node (lf 10846892702916925472774) (lf 127556637982856) (lf 1135045110511911098) (lf 138549740404776)))) (node (node (node (node (lf 4630618117) (lf 12885450816) (lf 4630618117) (lf 4630618117)) (lf 10920940892388331913224) (lf 14027432133) (lf 9445872510601273245884)) (node (lf 96217938911367) (lf 106114751766697) (lf 14832853147) (lf 3473717)) (node (lf 100615582834823) (lf 68723570860085) (lf 1108016365787955366) (lf 3187075)) (node (lf 35736342749213) (lf 141300197744817) (lf 2056437) (lf 92369580261406))) (node (node (node (lf 9597689991) (lf 16644595832) (lf 9597689991) (lf 9597689991)) (lf 1925295) (lf 14966989007) (lf 3293443)) (node (lf 82814444134824463330082835) (lf 12550840499) (lf 139103053766813) (lf 3473729)) (node (lf 84122707067016) (lf 139101174472891) (lf 16712016101) (lf 85771570872336)) (node (lf 1466531) (lf 6778626117) (lf 16712114405) (lf 12214255651))) (node (node (node (lf 9739988966106397196292) (lf 138555109113976) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 15906218149) (lf 1712333) (lf 3490073)) (node (lf 29139004465157) (lf 9002857884217955877012) (lf 14967038111) (lf 3490135)) (node (lf 981886983952621714) (lf 1564735) (lf 7315693613) (lf 86871619387416)) (node (lf 125905424130181) (lf 118211393151111) (lf 140754200477940) (lf 16912449571))) (node (node (lf 42333143965709) (lf 12819226767) (lf 1761367) (lf 3375401)) (node (lf 30238247673875) (lf 4094124083) (lf 55531981545509) (lf 3342701)) (node (lf 990895282651824268) (lf 106115691372719) (lf 7449976913) (lf 10469269532)) (node (lf 11745435815) (lf 1695949) (lf 1711436586065559612) (lf 13087703092))))) (node (node (node (node (node (lf 1106053) (lf 136351522422836) (lf 1106053) (lf 1106053)) (lf 11745419399) (lf 1794255) (lf 141304224719085)) (node (lf 112710479093893) (lf 3288719401) (lf 999917328870719638) (lf 3162411)) (node (lf 47832446984211) (lf 16845873339) (lf 130307766132933) (lf 3457393)) (node (lf 86441664369572614550798358) (lf 864796144299327662) (lf 1657385143260282928) (lf 105563585773596))) (node (node (node (lf 13221568645) (lf 15772155968) (lf 13221568645) (lf 13221568645)) (lf 8560081976655523119240) (lf 13758931085) (lf 210014103650366)) (node (lf 927837191354310790) (lf 797232803100295312) (lf 1810525) (lf 3424567)) (node (lf 118209782145171) (lf 35738221912093) (lf 1908841) (lf 3441021)) (node (lf 35736342732825) (lf 140750441906352) (lf 2023651) (lf 13087522846))) (node (node (node (lf 11208351879) (lf 15772336214) (lf 11208351879) (lf 11208351879)) (lf 4094042157) (lf 13893165199) (lf 3482023)) (node (lf 14161207443) (lf 6863008549520194945170) (lf 1135028616763637916) (lf 3293515)) (node (lf 32437673631771) (lf 106115557138589) (lf 893035) (lf 98965710602256)) (node (lf 29139809902597) (lf 15369543813) (lf 2040055) (lf 1335363))) (node (node (lf 11342520455) (lf 1433647) (lf 712787) (lf 3522845)) (node (lf 99516339626131) (lf 1396146124410372118) (lf 17248805073) (lf 3318163)) (node (lf 85837127663781805736280084) (lf 4362592311) (lf 139104127590605) (lf 100065759117336)) (node (lf 6641602578041397330052) (lf 14027382921) (lf 1024123) (lf 11274838056)))) (node (node (node (node (lf 1204359) (lf 13087719478) (lf 1204359) (lf 1204359)) (lf 26940786663461) (lf 1053962173398220994) (lf 141304224522429)) (node (lf 918828892453707908) (lf 4362477613) (lf 9076798001593970114710) (lf 3309867)) (node (lf 84023517438318590189256710) (lf 16845856923) (lf 9003074085041039229092) (lf 3252619)) (node (lf 122606218076303) (lf 35738221944865) (lf 1007699) (lf 125354795368476))) (node (node (node (lf 11074183301) (lf 14362894422) (lf 11074183301) (lf 11074183301)) (lf 10994736881380318609442) (lf 8707854109071898083468) (lf 17249018049)) (node (lf 114908697059465) (lf 1466419) (lf 8389369933) (lf 3391803)) (node (lf 118209782145159) (lf 68723570810925) (lf 8121032745) (lf 3359103)) (node (lf 1335331) (lf 680003) (lf 2056403) (lf 15771877406))) (node (node (node (lf 13356032135) (lf 15772450916) (lf 13356032135) (lf 13356032135)) (lf 90673421238059478307602444) (lf 8781650092566125265038) (lf 3178761)) (node (lf 1220629) (lf 1387137825643986964) (lf 6376054863) (lf 3375445)) (node (lf 120407194837147) (lf 139101174472861) (lf 1941739) (lf 13087408144)) (node (lf 88253503491431971867082756) (lf 47834057990151) (lf 2023607) (lf 15301640227))) (node (node (lf 10268778629) (lf 11879702695) (lf 14698569875) (lf 3293473)) (node (lf 99516339626117) (lf 855784546461073558) (lf 17181688028) (lf 3375461)) (node (lf 121506572230805) (lf 4228341815) (lf 1067481769849749676) (lf 117657945423896)) (node (lf 1368103) (lf 127557309087940) (lf 1007675) (lf 11275165736)))) (node (node (node (node (lf 1597587) (lf 15772074038) (lf 1597587) (lf 1597587)) (lf 10920940892388331929636) (lf 5167947789) (lf 9445872513900345000124)) (node (lf 113809185431687) (lf 4362477585) (lf 189124053745688) (lf 3375413)) (node (lf 87421443301511) (lf 35738222026781) (lf 9003074085041038983332) (lf 3449251)) (node (lf 999903581552459926) (lf 1441187619047604256) (lf 679987) (lf 138548935098396))) (node (node (node (lf 2617319431) (lf 1597547) (lf 2617319431) (lf 2617319431)) (lf 1925293) (lf 7449731143) (lf 3227907)) (node (lf 936845489248239752) (lf 3959873587) (lf 12839492372788972978204) (lf 3375425)) (node (lf 10330320810210796666888) (lf 95509714816837451367415836) (lf 2040041) (lf 3506559)) (node (lf 811043) (lf 1728707) (lf 1728691) (lf 11275624488))) (node (node (node (lf 22541129293829) (lf 16644923512) (lf 22541129293829) (lf 22541129293829)) (lf 15906250925) (lf 1513254010252525584) (lf 3358995)) (node (lf 29139004497941) (lf 1098981675319574692) (lf 14967070935) (lf 3539285)) (node (lf 981871590655615122) (lf 139100905906333) (lf 1941613) (lf 136349106503696)) (node (lf 125905692598437) (lf 14430036103) (lf 141303956283625) (lf 1925283))) (node (node (lf 11342585993) (lf 12819226791) (lf 565269) (lf 3211559)) (node (lf 810733705035423876) (lf 1107989974220062870) (lf 13060772240729089523746) (lf 3506533)) (node (lf 990878240020267148) (lf 4228243487) (lf 909359) (lf 136349643374616)) (node (lf 10846928735012479320070) (lf 127557309087880) (lf 2072701) (lf 100067638165556)))) (node (node (node (node (lf 2483200005) (lf 13087801408) (lf 2483200005) (lf 2483200005)) (lf 92919941079177) (lf 14832771277) (lf 7449862207)) (node (lf 113810124955783) (lf 97318390276241) (lf 14967070875) (lf 3506485)) (node (lf 118207768879239) (lf 68723570860061) (lf 1071984269831225510) (lf 3219847)) (node (lf 18144022437905) (lf 106115624304816) (lf 2007267) (lf 98966650126366))) (node (node (node (lf 10134560903) (lf 16912449603) (lf 10134560903) (lf 10134560903)) (lf 1532067) (lf 16040730831) (lf 3326211)) (node (lf 10134659219) (lf 12148170899) (lf 16980353229) (lf 3522881)) (node (lf 10268885128) (lf 103916399665309) (lf 136904835899561) (lf 86871082516496)) (node (lf 1859747) (lf 5167947781) (lf 16712114357) (lf 12215148598))) (node (node (lf 84122371432583) (lf 12684992653) (lf 14027432081) (lf 3522841)) (node (lf 3557007381) (lf 1098981675319459988) (lf 14966972575) (lf 3211609)) (node (lf 1286173) (lf 35738356244511) (lf 8389501005) (lf 10200834072)) (node (lf 99517413499013) (lf 14430036103) (lf 136905708437736) (lf 16912769148))) (node (node (lf 9887797121270329483268) (lf 16040583343) (lf 6376054807) (lf 3408169)) (node (lf 17044108140551) (lf 4228341787) (lf 13134568226422340206660) (lf 3285391)) (node (lf 1302559) (lf 106115691372703) (lf 7449976881) (lf 10940022812)) (node (lf 100616656707719) (lf 1679555) (lf 14020088513050138345532) (lf 117659824472116))))) (node (node (node (node (node (lf 1204357) (lf 138550545711156) (lf 1204357) (lf 1204357)) (lf 12282290311) (lf 1925327) (lf 141304224719069)) (node (lf 112711552966797) (lf 4362477615) (lf 1108007568553951382) (lf 3195179)) (node (lf 30238650327047) (lf 12819325083) (lf 128108474179749) (lf 3482023)) (node (lf 86441664369572614550765582) (lf 864796144299262110) (lf 1657385142991847472) (lf 10469531676))) (node (node (node (lf 10000375941) (lf 136352327729216) (lf 10000375941) (lf 10000375941)) (lf 1044928033423917192) (lf 15906611405) (lf 17249050873)) (node (lf 1187857) (lf 864788446912544912) (lf 8389369947) (lf 3473719)) (node (lf 100615985488007) (lf 68723839311917) (lf 8121032805) (lf 3473789)) (node (lf 35736342732817) (lf 1597507) (lf 2023635) (lf 117658348077086))) (node (node (node (lf 13355835527) (lf 136353804124246) (lf 13355835527) (lf 13355835527)) (lf 7315267629) (lf 16040845519) (lf 3514795)) (node (lf 12013756563) (lf 1482805) (lf 1826911) (lf 3342667)) (node (lf 50029859676187) (lf 139101174472885) (lf 909419) (lf 100065222246416)) (node (lf 55528894308389) (lf 125907840311429) (lf 16712130775) (lf 1597603))) (node (node (lf 84122371432581) (lf 4228259887) (lf 679955) (lf 3359007)) (node (lf 86321931657349) (lf 1396149973036613654) (lf 17248788689) (lf 3342687)) (node (lf 85837127663781805736230924) (lf 35738356146207) (lf 139104127590573) (lf 105563317338136)) (node (lf 8412490009117514285188) (lf 15637995657) (lf 8389615707) (lf 13087604776)))) (node (node (node (node (lf 1335431) (lf 117659958689846) (lf 1335431) (lf 1335431)) (lf 22542605918217) (lf 1679437) (lf 139104664395965)) (node (lf 17043571204103) (lf 35737416572945) (lf 991319) (lf 3326251)) (node (lf 87421443301523) (lf 9224227824150620029082) (lf 8707908163813707907236) (lf 3375481)) (node (lf 122606218043535) (lf 1441187619047702576) (lf 1007667) (lf 10469859356))) (node (node (node (lf 13221666949) (lf 15301640259) (lf 13221666949) (lf 13221666949)) (lf 1433773) (lf 1695823) (lf 141304157634752)) (node (lf 936828446616682632) (lf 3691421747) (lf 6241755165) (lf 3522875)) (node (lf 6715326495144419672198) (lf 68723570810909) (lf 16712016101) (lf 3383707)) (node (lf 303139) (lf 811075) (lf 2056371) (lf 136350046027806))) (node (node (node (lf 7305658333200028598407) (lf 136354743648356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686309) (lf 1712209) (lf 3293449)) (node (lf 29139004465171) (lf 11363464594523139899412) (lf 6376054815) (lf 3391829)) (node (lf 102814874558611) (lf 103915996946589) (lf 1958123) (lf 117657408552976)) (node (lf 88255274378863047984037892) (lf 14430101703) (lf 16577650871) (lf 15302156388))) (node (node (lf 11342520453) (lf 12819243183) (lf 981902380672499858) (lf 3178789)) (node (lf 702645114753925252) (lf 1107989974220161190) (lf 17181688016) (lf 3391845)) (node (lf 103914386186381) (lf 4228341791) (lf 1135037413930401964) (lf 125354526933016)) (node (lf 30239724216359) (lf 114362498449544) (lf 16980599003) (lf 15771959336)))) (node (node (node (node (lf 873787397950718084) (lf 136351656640566) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920940888539839889416) (lf 7315628109) (lf 9445872513899808129212)) (node (lf 96217938927759) (lf 106114751783081) (lf 1794139) (lf 3391797)) (node (lf 100615985504407) (lf 68723839311931) (lf 15637995687) (lf 3473785)) (node (lf 999903581552427150) (lf 1441187618913386528) (lf 1666398938913718322) (lf 10603487262))) (node (node (node (lf 4764852231) (lf 1925315) (lf 4764852231) (lf 4764852231)) (lf 1433763) (lf 7449862223) (lf 3252619)) (node (lf 1204243) (lf 3691405331) (lf 16980353243) (lf 3408193)) (node (lf 84122707067016) (lf 106115557187765) (lf 16712016041) (lf 3539327)) (node (lf 1351843) (lf 1859779) (lf 9224480056518695862450) (lf 12080021539))) (node (node (node (lf 22541666164741) (lf 16912449643) (lf 22541666164741) (lf 22541666164741)) (lf 12684992677) (lf 1712335) (lf 3277079)) (node (lf 1946361877) (lf 1098981675319574676) (lf 14967070879) (lf 3359063)) (node (lf 981886983952629915) (lf 9298023808194401697964) (lf 8389501029) (lf 138548129792016)) (node (lf 99517145063557) (lf 1630343) (lf 1153058410315284712) (lf 16643981347))) (node (node (lf 11342651529) (lf 11745419407) (lf 6241689621) (lf 3227943)) (node (lf 1237015) (lf 9076653868811560468630) (lf 1876195) (lf 3539301)) (node (lf 990895282651873428) (lf 106115691405495) (lf 16040714415) (lf 138548666662936)) (node (lf 100617059377319) (lf 127557309071496) (lf 1711436586065690716) (lf 105565196386356)))) (node (node (node (node (lf 9463472261) (lf 117660629778496) (lf 9463472261) (lf 9463472261)) (lf 128104984289447) (lf 15906513101) (lf 210014909087838)) (node (lf 113811198828687) (lf 106114751766673) (lf 14698569883) (lf 3522869)) (node (lf 118209782161559) (lf 35738221977645) (lf 1108013066850189478) (lf 3375485)) (node (lf 35736342749209) (lf 140750441922748) (lf 2007251) (lf 100066161770526))) (node (node (node (lf 11208302727) (lf 16913031292) (lf 11208302727) (lf 11208302727)) (lf 1925307) (lf 14027448463) (lf 3350935)) (node (lf 10403094675) (lf 12550856883) (lf 14832738461) (lf 3547567)) (node (lf 10268868744) (lf 139100906021045) (lf 15638241449) (lf 9663963152)) (node (lf 1351717) (lf 6778560517) (lf 16980549861) (lf 12885426211))) (node (node (lf 9731907719) (lf 15906349229) (lf 14027432081) (lf 3391773)) (node (lf 3556941829) (lf 1499191) (lf 122610245099679) (lf 3293529)) (node (lf 51131384569883) (lf 4362592315) (lf 8389500973) (lf 10939990040)) (node (lf 125906229502117) (lf 14027382981) (lf 140754200477928) (lf 98967321215016))) (node (node (lf 86321394720901) (lf 16040452239) (lf 12617996332616565440534) (lf 3424553)) (node (lf 30238650343447) (lf 94905178124558541550665754) (lf 13134568226422340206628) (lf 3375473)) (node (lf 52229017165851) (lf 106115691307167) (lf 7449944113) (lf 92369446043676)) (node (lf 12282306727) (lf 1794253) (lf 14020088513050138345532) (lf 125356405981236))))) (node (node (node (node (node (lf 1335429) (lf 105565330604086) (lf 1335429) (lf 1335429)) (lf 6715398561535624495238) (lf 1794243) (lf 141304224653533)) (node (lf 918828891648401540) (lf 35737416605737) (lf 1108003719927611542) (lf 3244331)) (node (lf 47832447049751) (lf 16845889723) (lf 130307497435301) (lf 3359091)) (node (lf 87421577519247) (lf 860289795624386718) (lf 1657384043480219696) (lf 13087506460))) (node (node (node (lf 11074117765) (lf 138551351017536) (lf 11074117765) (lf 11074117765)) (lf 1044931881915957384) (lf 14832738445) (lf 141304224751809)) (node (lf 44532435656717) (lf 864788446912512144) (lf 6241869853) (lf 3506487)) (node (lf 118208171532423) (lf 68723839311901) (lf 7047258153) (lf 3506557)) (node (lf 35736342700049) (lf 565315) (lf 2023603) (lf 125354929586206))) (node (node (node (lf 11208417415) (lf 138552827412566) (lf 11208417415) (lf 11208417415)) (lf 4094009381) (lf 14966972559) (lf 3547567)) (node (lf 14161240211) (lf 1387141674136125476) (lf 6376087639) (lf 3391821)) (node (lf 87421711769747) (lf 106115557073053) (lf 876643) (lf 105562780467216)) (node (lf 55528088969221) (lf 1026932878448541828) (lf 16712130743) (lf 14362001443))) (node (node (lf 9731907717) (lf 7449485359) (lf 14698602707) (lf 3408159)) (node (lf 99516339658901) (lf 11437260579116744491030) (lf 140752388325584) (lf 3514795)) (node (lf 86322065875085) (lf 4362592303) (lf 130307497500845) (lf 10201096216)) (node (lf 8412526037914533249156) (lf 15637979273) (lf 8389615675) (lf 117659019165736)))) (node (node (node (node (lf 1597575) (lf 125356540198966) (lf 1597575) (lf 1597575)) (lf 57727112241161) (lf 6241787981) (lf 9445872513900345131228)) (node (lf 25840603766799) (lf 4362477609) (lf 712729) (lf 3440941)) (node (lf 100615582834835) (lf 1548349) (lf 9003056068993060733092) (lf 3408249)) (node (lf 855771350710796430) (lf 1441187619047702560) (lf 811091) (lf 15771861020))) (node (node (node (lf 13221798021) (lf 15302418532) (lf 13221798021) (lf 13221798021)) (lf 1417379) (lf 6376005711) (lf 3162371)) (node (lf 936845489248256140) (lf 3959857203) (lf 8389369885) (lf 3178813)) (node (lf 7896026205551422750854) (lf 68723570745373) (lf 1908965) (lf 3408255)) (node (lf 319523) (lf 1614019) (lf 1859795) (lf 138549069316126))) (node (node (node (lf 1122313) (lf 138553766936676) (lf 1122313) (lf 1122313)) (lf 12685025453) (lf 5436465169) (lf 3293453)) (node (lf 1946329107) (lf 1387141674136010772) (lf 6375989279) (lf 3424597)) (node (lf 120407060603027) (lf 139100905971885) (lf 1925347) (lf 125353990062096)) (node (lf 99517413531813) (lf 1695943) (lf 2039929) (lf 1925155))) (node (node (lf 92919001391241) (lf 11879702671) (lf 679957) (lf 3227941)) (node (lf 810733705035423890) (lf 1107989974220161174) (lf 17181671632) (lf 3424613)) (node (lf 121506572181645) (lf 4228309039) (lf 1957999) (lf 10201423896)) (node (lf 30239321546759) (lf 1044949476048404616) (lf 16980598971) (lf 136350717116456)))) (node (node (node (node (lf 1089541) (lf 138550679928886) (lf 1089541) (lf 1089541)) (lf 10920940892388331929608) (lf 100344827939109294114897932) (lf 9335178535360133824700)) (node (lf 113810124972175) (lf 106114751783057) (lf 6376104027) (lf 3424565)) (node (lf 118208171548823) (lf 33539064504349) (lf 1108016365787955398) (lf 3539321)) (node (lf 18144022470673) (lf 141300197744829) (lf 2023669) (lf 10940039198))) (node (node (node (lf 2617434119) (lf 16643981379) (lf 2617434119) (lf 2617434119)) (lf 1532079) (lf 14027448519) (lf 3260675)) (node (lf 1543675923) (lf 12282405043) (lf 14832853149) (lf 3440961)) (node (lf 10268885140) (lf 106115557187741) (lf 1908905) (lf 83572547584016)) (node (lf 1368227) (lf 1613893) (lf 16980582645) (lf 12080930868))) (node (node (node (lf 22541666230281) (lf 16913358972) (lf 22541666230281) (lf 22541666230281)) (lf 11611185293) (lf 14027448465) (lf 3424537)) (node (lf 3556974613) (lf 1098977826827436180) (lf 14967038159) (lf 3424599)) (node (lf 981886983818403986) (lf 9298023808194401632412) (lf 7315693645) (lf 85772107743256)) (node (lf 125906229469349) (lf 14430101703) (lf 1153058410315284712) (lf 16644333688))) (node (node (lf 24740957921293) (lf 16040452263) (lf 1531274456344330260) (lf 3309863)) (node (lf 17044108140563) (lf 4228358203) (lf 1876069) (lf 3309933)) (node (lf 990895282651873420) (lf 106115691405471) (lf 131407344681134) (lf 86871887822876)) (node (lf 96218610196615) (lf 12175328519692063703106) (lf 1711436586065690684) (lf 12080144436)))) (node (node (node (node (lf 10000343173) (lf 125357211287616) (lf 10000343173) (lf 10000343173)) (lf 792726454291169416) (lf 14832738501) (lf 210014909087806)) (node (lf 927828394321764486) (lf 106114751733905) (lf 16846119067) (lf 3359031)) (node (lf 100615985488019) (lf 35738221977629) (lf 1108016365787725990) (lf 3391869)) (node (lf 35736342749201) (lf 1153027620231151792) (lf 2007219) (lf 105563719991326))) (node (node (node (lf 13355786375) (lf 125358687682646) (lf 13355786375) (lf 13355786375)) (lf 1053944579064430754) (lf 14966972615) (lf 3416479)) (node (lf 14161191059) (lf 12282388627) (lf 16980353181) (lf 3195211)) (node (lf 1269787) (lf 139100906021021) (lf 16712016041) (lf 10939924496)) (node (lf 29140078370853) (lf 15369609413) (lf 16980549813) (lf 12886237248))) (node (node (lf 92919001325703) (lf 15906218125) (lf 1712273) (lf 3440925)) (node (lf 86321931657363) (lf 1396149973036711974) (lf 1004422578034032798) (lf 3277149)) (node (lf 33537319477269) (lf 35738356211759) (lf 68726792429613) (lf 92369177608216)) (node (lf 125905692565637) (lf 13356277897) (lf 140754200461544) (lf 100066832859176))) (node (node (lf 95118293082253) (lf 1450033) (lf 122609976533143) (lf 3457321)) (node (lf 47832447000599) (lf 12819341499) (lf 13134550210374361710628) (lf 3408241)) (node (lf 52229017165847) (lf 105015911309471) (lf 1657385143260479568) (lf 98966515908636)) (node (lf 11342766215) (lf 1925325) (lf 1711436585126035516) (lf 12080472116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x216e0cc8361071d 0xbae17585a705e5 0xb46168859f05b5 0x76e07581db069a) (w 0xb42179c2b705dd 0x188242ec0eb03aa 0x21861b8885f8bc6 0xfba431c58b0c41)) (q (w 0x1c8437643ef8a6e 0x219621180868ddb 0x1852433c5c1078d 0xb2230ac6190b32) (w 0x21a6156861981ae 0x1b52435c34305a9 0x1cb434f46d58e5a 0x21be390871e90db))) (q (q (w 0x1436286859b0a25 0x8ac1b781ed05bd 0x18d43368687039a 0x431786330c62) (w 0x169c2d885188a27 0x5e418081588cdb 0x1634170487182e6 0x1a9c43ac62110e7)) (q (w 0x1b6432086450e62 0xab417046418dae 0x1caa43cc10710ef 0x188438e887b8e5a) (w 0x178c266887d8bf2 0x434089801490ff 0x120c2d284889103 0x122626b83cd0907)))) (q (q (q (w 0x220e0d180d50265 0xb22442c86f0dfd 0xaf40ab488781a6 0x16fc42c4889857e) (w 0x18ac413488b8b76 0xdf411f488d8c4a 0x1c8432e488f86ee 0x1cac396870c8cbb)) (q (w 0x14fc2db85de9123 0x1f7440288938c4a 0x1c4c32f48959006 0x1c8435a48978d2e) (w 0x177c2cb85dc9133 0x177e38d86be8bbb 0x1afe32487070b29 0x1a5a383c5c30bb5))) (q (q (w 0x21b434946978e26 0x177244ec2df1137 0x1c84366489f8a7e 0x228e1e8851c9143) (w 0x121a452c8990d29 0x178c30e48a787a2 0x227644e82ca9153 0x1b3a455c5b70bb1)) (q (w 0x11dc32f86cf8e26 0x136424248ad82ca 0x22c62f1861e915f 0x1882459c3d30905) (w 0x22de2f188b586c6 0xe4a45cc72d0d65 0x22ee39586490d66 0x8fa45ec86d0d65))))) (q (q (q (q (w 0xd8c1c948bf8532 0x230e15682ca9183 0x201237ec72d0df9 0x176a462c5bb0b6e) (w 0x163430f48c78b8e 0x191632286609193 0xfdc34586e30d85 0x17142ec46618456)) (q (w 0x16fc2db88029197 0x233e0fd82f0919b 0xb52468c5c70bb1 0x14fc2ed48d38576) (w 0x8ac31e868c91ab 0x2276156889c8d1b 0x235e34a87210e1d 0x13fa46cc2bf05dd))) (q (q (w 0x16fc30948db8b22 0x17bc11f48dd86a2 0xfc420c83f291bf 0x238e126823e91c3) (w 0x52472c7210d29 0x1a6a41cc7d71072 0x1db2473c6d10dce 0x172c28f48e98a4a)) (q (w 0xd4416a48eb83fa 0x23be0fa82ea91db 0x188a45cc8b90e55 0x22941ca48f19176) (w 0x1b4637386d091e7 0x23d60da81b70449 0x1adc47bc7130e21 0xe4c47dc5d111f3)))) (q (q (q (w 0x23fe26988b291fb 0xddc480c253047d 0x1364241437786fa 0x240e2f4862086fb) (w 0x24162d285b305e1 0x63a483c58d0c41 0x1a2c1154909817a 0x1bf637e872a8d17)) (q (w 0x7fc113490b8c3e 0x190c38a490d8a6e 0x2372321c7030ba2 0x53c25048dd897e) (w 0x1634165446b88d6 0x1cac34a890f8c42 0x1ad4488c6490c7e 0x18fc35049138d66))) (q (q (w 0x230c156869505c2 0x1e5c3d18014922b 0x45c08d81110f47 0x20ac44087a4922f) (w 0xbc2440c9170f92 0x6e43dd89198b9a 0x16fc476491b836e 0xd2c1d148ed856e)) (q (w 0x247e34b8722923b 0x17e2490c7130e45 0x23cc1674923923e 0xe3a479c1c5051e) (w 0x18fc35a892586c6 0x249e15682c90d2a 0x17e2494c0710269 0x1c409d492b8bc6)))))) (q (q (q (q (q (w 0x24be2f185f6925b 0xb7c498c86d0e39 0x24ce2f183630bf2 0xb7a49ac4c51169) (w 0x192434f893786c6 0x24ee44c871e9273 0x1c8433d493d871e 0x149c16382130d2a)) (q (w 0x4e249fc1c5051e 0x39409e49418196 0x19f438986b69287 0x1b5e38986d6928b) (w 0x1a8e39887130d45 0x18ca4a3c62105be 0x252600086870e16 0x142428782590ad9))) (q (q (w 0x94c12c82289297 0xd3c11f42598ada 0x19f6389867c929b 0xcf44a647018e02) (w 0x18fc38f85f8867b 0x253e15682c6929b 0x12824a8c2b705ad 0x14224a9c14b0972)) (q (w 0x17bc2da49558ac6 0xab416f49578582 0xcfc1a9823e92b3 0x6441828382867f) (w 0x18f431d495b832a 0xdfc12a823e8c77 0xadc17982d705aa 0x1b6637386d88c7b)))) (q (q (q (w 0x84a469c0e311a5 0x257e293895d838a 0x23b24b0c2bd047d 0x178c2fa496381d6) (w 0x259e1b1895892cb 0x203a4a3c363128d 0x22941c749698aaa 0x24ec2fb496b8592)) (q (w 0x25be2ae85f692db 0x196a4b8c57b0bed 0xd1c447465b8c8e 0x2c24b9c3a30742) (w 0x3543bf49758146 0x25e6367872292ef 0x18ce31a86330001 0xbba31ac1490325))) (q (q (w 0x25860db820112c2 0x1a024bdc2b705a5 0x191c35446818c8e 0x25f60fc823e8d53) (w 0x25fe1cd83590c3d 0x8aa323c6470d39 0x7744bd49499292 0x1a1e343822a9303)) (q (w 0x8fa4c1c58909f5 0xcec11f4985866a 0x24ec2ff433b869a 0x1c0e38287028bff) (w 0x8fa4c3c5ad05b1 0x11a44ab429b8536 0x2626147895e92af 0xb524c5c6ed0cf5))))) (q (q (q (q (w 0x95416a498d8056 0x264606b82ca931f 0xb0a4bbc0d712ed 0x163445a42c3818a) (w 0x1a7c39589371327 0x1f40bc46498c92 0x265e2b2850a932b 0x24ccc0fd05c9)) (q (w 0x2662317c6310c5e 0x1c1433f463186e2 0x6b40d889909333 0x18fc38f892a9337) (w 0x24944cfc6b5133b 0x195e3898656924b 0x1b324d0c36105c9 0xdc443f46cd9132))) (q (q (w 0x18fc38f85f49133 0x12124d2c5551347 0x51c0ba49a7898a 0x26ae2c685f89353) (w 0x1a5438f89ad8592 0x178c2fd463f8c7e 0x1c9c34d89ac8bf7 0x1a7c39686788d2b)) (q (w 0x1c7e1b089588d3f 0x17da393c5550be9 0x1b824d7c55d0656 0xd522efc3f70bbe) (w 0x9d405046e18602 0x26ce03a813c9363 0x19fc2fb87050e49 0xc8449f89890b1a)))) (q (q (q (w 0x16ec2ed467f8aaa 0xd061a08984927f 0x16024c2c25506ad 0x15cc141861d0dfa) (w 0x1d8424787fa8dfb 0x26de44d82c8936b 0x26e61c988bd05c9 0x13a24ddc4d909d1)) (q (w 0x1cb437549bd886e 0x13341b48620937f 0x270e08a82ee9383 0xb2c4e2c59109f9) (w 0x1c4c34e86ef138f 0x1a7639487230d7a 0x14042c884750595 0x1a4c37585f509fa))) (q (q (w 0x155429381c50e3a 0x272e13a80a29393 0x1442485c90b0b01 0x93416949cd8b62) (w 0x273e12986110b5a 0x19824e8c45f07d9 0x1caa4e9c143028a 0x13d428e472b937e)) (q (w 0x232a4dfc5c30a5a 0x275e2dd89d58c56 0x25ea4ecc9210ddd 0x12024c6c2b7131a) (w 0x121a4edc46709a6 0x173409189dd88d2 0x2786091883893bf 0xd024f1c5890be9))))))) (q (q (q (q (q (q (w 0x8fa4f2c34510ae 0xb4a19bc337068e 0xd1e11882b903ca 0x279e024804b05e1) (w 0x14624f4c4410aed 0x14cc2ed49eb89ea 0x27be01e813a93db 0x3a409e802105ad)) (q (w 0x27ce266886093e3 0xe841d18379066d 0x63c26a815693eb 0x12ec22c84ee93ef) (w 0x11dc4bc85fc93f3 0x1bbe38986ee92f3 0x13b2389c5530c21 0x136427649fb898a))) (q (q (w 0x27fe08e891a93fb 0x280626984b709d5 0x2522501c06b1285 0x50c0a0808d011e) (w 0x2360cb8183030a 0x217a047c5550bed 0x13343d7494986b2 0x239c23b4a05908e)) (q (w 0x121c28a82f091cf 0x16243104515823a 0x1bc638286f0940f 0x282609d801f026d) (w 0x14b4505c5b90bb5 0x2612507c5c3141b 0x261616b82d505fe 0xe82508c0e705a1)))) (q (q (q (w 0x8041764a1384d6 0x1c464908710942b 0xc32490c375047d 0x8416841498292) (w 0x15bc28b430d803e 0x238e13688e2942f 0x238a50cc03f0a39 0xe8c16a82db0572)) (q (w 0x17d4442858685b7 0x286e011850e910b 0x28762cd85b105a5 0xe8250fc5c90a41) (w 0x10742774a2184e2 0x18ee31d80009447 0x58c0b2807713a5 0x12bc44c49d3832e))) (q (q (w 0x289e2f18884944b 0x28a618783590739 0x28ae1bc8a1305d9 0x28b608e848d1085) (w 0xe12517c20505e1 0xda443f4a3185fe 0x28d625785f89467 0x28de2e081e105ad)) (q (w 0xbc251cc27705d9 0x28ee15b82f304e6 0xbca51ec5cb1429 0x28ec5184a3f8b96) (w 0xf541f94a3185e6 0x263e4c782d69483 0x290e0028003025d 0x291639986d908f9))))) (q (q (q (q (w 0x28ce19384af1465 0xe4235dc6bd0d75 0x9d40ca4a4786d2 0xbaa524c38105d6) (w 0x9c0bc4a4b84d6 0x293e12682a0949b 0xb5451d863d1461 0x18ac468463d856e)) (q (w 0xe82528c5bb1463 0xb744ff4a53911e 0x295626284ea93ff 0x295e1a48339047d) (w 0xe8250bc3c9142d 0x1482525c3791496 0x1e40544a598ade 0x15542ff83908153))) (q (q (w 0x29762f189c094b7 0x22ee52e83691175 0xb6c2d6854b0c21 0xb6e1a2839d05aa) (w 0x4be15b82bb025d 0x79252fc4cd10bd 0x2192530c02704ae 0x10c4e548658052)) (q (w 0x26c602189b09397 0x17c2530c1b514c1 0xecc23645f18aa2 0xf1e1d783c688db) (w 0x81a433c3af10cd 0x15342bb4207836e 0x15ae2a5856a8aef 0x7922b6c54b0ad9)))) (q (q (q (w 0x6d40f141e5836a 0x79e0da81e683c7 0x25ea0f4c1b503d1 0x16ec4a84a638b76) (w 0xb0e18482c292a3 0x27a2471c1b511c5 0x39c43549e98a9a 0x15862a1856090d7)) (q (w 0x7c20f9c1af03e5 0x6b40e541f1835e 0x13ce2a384f28397 0x24320e6c1ad0399) (w 0x16f44cb490d80c6 0x270e2e389c2932f 0x273a532c5c313d9 0x172c4b049cf869e))) (q (q (w 0x9662a5825892c3 0x14521a3c23b068d 0x6b428945158b92 0x18e631c80008a27) (w 0x2e2000c6370001 0x1a0c11540b98ca6 0x194e342822a8c6f 0x92a115c6890455)) (q (w 0x1a3c12546838d22 0x1a1635582fc8497 0xfda17ec6ad05f9 0x1b0c1fb46898d82) (w 0xfde36283f68d1f 0x13ca20bc6c7082d 0x1c242ca44f38dd2 0x199639686648b2b)))))) (q (q (q (q (q (w 0x1a1205cc72d0171 0x1c8420b46858e42 0x16563908594882f 0x1a0a328c7050ca1) (w 0x1b9c32c46838e0a 0x19a637386688cb3 0xbf2331c6bd0cc5 0x1c6431b42fd8d7a)) (q (w 0x194e38d86528c6f 0x19d2337c70b0cdd 0x1bec00046758e16 0x8ae37d822a8003) (w 0x1932344c6fb0d11 0x1b8c327464d8dc6 0x19ae371866a8c9f 0x1b72348c6e30d91))) (q (q (w 0x1b8c31c46ab8dc6 0x1a3e371868e8c73 0x52356c8350029 0xecc00a44018802) (w 0xebe1d780148767 0x5235ec7c10029 0xe9400a46c19066 0xec61d88014874b)) (q (w 0x521dac3b50029 0x101c00a43fb87f6 0x1b0e3f28014880f 0x52362c82f0029) (w 0x20f400a46c79036 0x1b7641580148d93 0x52371c80b0029 0x1fe400a46e78ed2)))) (q (q (q (w 0x1bee3a580148dd3 0x102a00ac7870029 0x1f1420540138026 0x26004840a8e0b) (w 0x1c12007c00f0815 0x1f4c356440b8fa6 0xb0e0dc82c28d5b 0x1b0235ec1ab0d79)) (q (w 0x1f0c1d246c18fa2 0xed60dd83b4874b 0x13ca382c5bb1319 0x1ecc36144f38366) (w 0x1b163e686c48d87 0x1b22363c7bf0d8d 0x1f2436e46c98fb6 0x1b8e3dd86e28dbb))) (q (q (w 0x1ba2373c75d0dcd 0x1cfc37d46e98f6e 0x563bd80148df7 0xbaa384c5bf139d) (w 0x7144e3470b92c2 0x46408786c68e33 0x1c8647d83948e37 0xb1a396c1c50a01)) (q (w 0x23f239fc1c511b6 0xc843c9474b86d2 0x840f24769863e 0x1cfa3c3c2d7131e) (w 0x20e239fc8e50dda 0x214c004800f0026 0x46408783ae8f77 0xe5431f86b48f83))))) (q (q (q (q (w 0x18fe06d831f095e 0x1f1608c810f1071 0x191c37789c5058d 0x15542fb87290e46) (w 0xb823f2c1c50a4e 0x14723fcc361020e 0x206e0fe880b8b96 0x27cc39a86a905c1)) (q (w 0x20ae08382ad06e2 0x2434112824d03d1 0xb22417c1ff0a6e 0x20ce15685d111ae) (w 0x1c8241ac8f9071d 0x20d42e84721863e 0x1fe241ec369106b 0xa4c47e48d7855a))) (q (q (w 0x23e60ea82d691b7 0x14943fe48fb856e 0xc84193877e91fb 0xac40a080b892c3) (w 0xab44db88788173 0x1ba24dbc361131b 0x14624e3c119021e 0x1c042c349cf83fa)) (q (w 0x1a6437884fc8e03 0x149c3f282c70b12 0x2482533c555038a 0xe8c1ce8297053a) (w 0xe861bc83a0853b 0xa5e14e8a57052e 0xa763f2858d14cd 0xb4a3f2c2ab05c1)))) (q (q (q (w 0xd1c15c89218056 0x1c24136823f068f 0x299e16d83a3073a 0x29a61688a6102f1) (w 0x1bb443789e309f9 0x184c12988de93c7 0x16fc53348df8c2a 0xd1c16a4a67868a)) (q (w 0x16b430b43478572 0x1fc04082d90ad6 0x21d2535c17914c2 0xe5243ac37101fa) (w 0x15142c04a6d851e 0x6b41094a6f8a86 0x119c4a94a71835e 0x3224a9c5ed09ba))) (q (q (w 0x51c15d84690242 0x1bdc2b04a7381c6 0xad417046f78d1e 0xdec17740f981f2) (w 0x29d62e682b70252 0x29de29585271099 0x1ac253cc04f0431 0x792115c3330456)) (q (w 0x13143104333849a 0x29ee24285e10d63 0x2400780130d8d 0x29fe2c682de94fb) (w 0x2ca540c1ef05c5 0x1882541c07d00ce 0x13f43e54a8586da 0xb82543c1ad0366)))))))) (q (q (q (q (q (q (q (w 0x49c4594a8981fa 0x20ec2aa84fa9517 0x2a361d383ad105a 0xcc2547c5e3011d) (w 0x179c2fc43318d5e 0x15544b246af8636 0x2a4e43d88a89523 0x2a5609081271071)) (q (w 0x187a4f0c12b13c1 0x121a133c26504ce 0xf442404a978252 0xadc16a4a998b92) (w 0x151e2a384fc9537 0x852132c26505bd 0x1c5254ec1af035a 0xd144bd4a9f8de2))) (q (q (w 0x151430e4aa18b7e 0x17ac3104aa38a92 0x145a553c35d154b 0x150c2a34aa987a2) (w 0x2aae01783ae8a8f 0x1b12556c20105e9 0x2abe0048013001e 0x2ac60e380550431)) (q (w 0x27961a287db13c9 0xbd2555c1b51555 0x13142414ab38252 0x29f64118a7c956b) (w 0xec255bc5eb0c3d 0xa1c3454ab98026 0x3c36e4abb8502 0x2af642180130012)))) (q (q (q (w 0x25161c98945042d 0x121255fc41f02f1 0x121a560c5cd13c2 0x2b0e2e683d30256) (w 0x2b1626084b90f75 0x1eb2563c5ef0c2d 0x264c1704ac98252 0x1eea4c9c86d10f6)) (q (w 0xf441f94acb8bda 0x17c41818346959b 0x17c649e892a868f 0x19e249ec96d071d) (w 0x6d416949399272 0xd0c168496d8372 0xf341e98ab8959f 0x1acc43682e09573))) (q (q (w 0x15742ff839495a3 0x24ec1ca45ff864a 0x2b561e8848295a7 0xfca56bc2b905b1) (w 0xf1c1f84ad980ba 0xd8c4c94adb91c2 0x145c13b82069327 0x8c1f54add8a3a)) (q (w 0xf1c1f54adf87e6 0x248649082d495c3 0x19c1e0845b07d9 0xf4c095848295c7) (w 0x2b9e23483b295cb 0x1f92574c3c707d9 0x2040bc47e58d52 0x28561c08a1495d7))))) (q (q (q (q (w 0x15da576c6270bb1 0xd841704aef8876 0x740574af181fa 0x3f44d04af38162) (w 0x2bd619085f69343 0x13ba57bc0c102b1 0x13b21f4c5dd07d2 0x2bee26d8af988aa)) (q (w 0x64c0c882790141 0x2bfe20184d515fb 0x23a455c6251155 0x1c409e4b0190de) (w 0x111c02080a29607 0x109c0b7808a888f 0x2b40588251004a 0x15542f1890a82df))) (q (q (w 0x242e52180f0884f 0x4f2582c3d113bd 0xb6a583c06b01d2 0x2c2631482db8b7e) (w 0x4f2585c5c71155 0x172c5174b0d8f0e 0x2c3e3818584945f 0x163e2c4858f12f1)) (q (w 0x22ba4bcc11d026d 0xf450c4b11822e 0x296652c86229433 0x1212589c55309f5) (w 0x14943f44b15823a 0x178c4a6872e962f 0x2c66032813c929b 0x16dc5764b1b81ca)))) (q (q (q (w 0x2c761498a4695db 0x2c7e08e8905090d 0xd2c1ce83770c21 0x1841d9437792e6) (w 0x2c86089813a92e7 0x2c8e09b803b0279 0x175a592c3c90a2d 0x39436145d78b86)) (q (w 0x9ec51c4b2781be 0x2ca610289be9473 0x21f20aec15d0305 0x21f62f184af065a) (w 0xb7a595c34d1301 0x1c32596c1af0362 0xd8c1704b2f90da 0x2cce190829c9663))) (q (q (w 0x13aa59ac62b09d5 0x68c4924b378c4a 0x20ec40c8327095e 0x52c3c288ab166a) (w 0x3044048131025a 0x12642e2849b090a 0xc9c2f84b39893a 0x2cee257819906c2)) (q (w 0x280c3c24b3d8f42 0x2cd440c8b3d167f 0x126424d88ab1076 0x2d060348942967b) (w 0x2ce43b38b111679 0x202424280c1074a 0x2ce62e2849b093a 0xb4416a82bb1555)))))) (q (q (q (q (q (w 0x2d0e1b08392967b 0x2d16266864108f9 0x187a5a3c48f1051 0x1c741c6897192e2) (w 0x165435f86b50e5e 0xeb41d582ad0642 0x1fda5a4c3630bc6 0x206441d8b49160e)) (q (w 0x17645a5cb350c4a 0x2d1c3b384990936 0x1e825a6c8091672 0x54441d87851466) (w 0x17641d2862508d6 0x2064414849f169a 0x126c24c8b39166a 0x1e8406d89b6969b))) (q (q (w 0x127c23581510f0a 0x13aa24fc4990936 0xc8424f83a51696 0x16ec2db87f71076) (w 0x1d9c59a8819169a 0x126424d8809168e 0x291224fcb391052 0xea40838a5d099a)) (q (w 0x170c24f4a458756 0x2cd607483a4893f 0x2f459cc0c1026d 0x123454c88289697) (w 0x127c41b849b093a 0x27364e682d8893f 0x14942e88a9f09f5 0x13a25a6c3ad074e)))) (q (q (q (w 0x15545a64b4f88be 0xc9c25785f0969b 0x2d4e248876696a3 0x13fa5aac3271255) (w 0x75c1684b578a52 0x26f626b89bc96b3 0x245adc08310e1 0x2d7641883a502a6)) (q (w 0x122427484590011 0x13a25afc11709b2 0x2d8e26b8b6188aa 0x2d7c0a980e516b9) (w 0x2d765b18831074a 0x13d45b2c5c91551 0x148c294856f105a 0x1e840cf874b11e2))) (q (q (w 0x1d2426284d9051a 0x1c427483630fc6 0x4c09a845900ea 0x2d8c5ae80bd0182) (w 0xea45a24b5d9062 0x20a21d4c1070756 0x127c5ae8b45891a 0xe925aec8091032)) (q (w 0xb225b3c0130012 0x36c18f88e791ce 0x2da61d383ab055a 0x148c41483cd15bd) (w 0x1bb438785d1091a 0x20ec5aa878496d7 0x122400984bb097a 0x20c4437848d1052))))) (q (q (q (q (w 0x1d409a4b558946 0x174429587e316db 0x2dbc5aa870e96df 0xf0c1f64b558182) (w 0x11541e6882d16df 0x12f441d8009169a 0x4d408b8153097e 0x20c4246882900d6)) (q (w 0x2d565aa8b4d874a 0x26762e8899d0e1d 0x127c40c8b5516b9 0x3a45b487f696ab) (w 0x2f40b583a50f0a 0x20645ae84a316aa 0x10f40ca4b559012 0x20ec314839c96bb))) (q (q (w 0x1fdc15682c9065a 0x3a418083050c8e 0xe940ab87850da6 0x32c05e816b08ee) (w 0x5ae25183a70756 0x1afa5b8c45709d9 0x5ac5a64b738bc6 0x12342448828969b)) (q (w 0x2dde06d82c896eb 0x2d540b58b391699 0x121a0b5c809093e 0x7145ab4b398b92) (w 0x2b725a6c3ad074e 0x2d562e483d109ea 0x2d34376870f0ba1 0x2d5e1a58614969b)))) (q (q (q (w 0x3041d2806b0279 0x17244534b79826e 0x20a45af8152914f 0x2f41d2848d01ca) (w 0x5ac24f883116f2 0x2cd605e8b3482d7 0x2d7e042856704c1 0x2b820b5c16b16a5)) (q (w 0x1b341c74ae195be 0xeac06d831f08ee 0x24843fb46cd874e 0x7409a46cd8d9a) (w 0x225bcc0e502f2 0x2dee27784db083a 0x2cdc26d89f90011 0xc040ac8157097e))) (q (q (w 0x13aa59bc6251062 0x184c2f7815916f6 0x16dc41884bf0c2a 0x1b325bdcb370c4a) (w 0x13b422b8749034a 0x2425184db06c6 0x54c18586130976 0x2cdc5bd878502ae)) (q (w 0x127c40488310c4a 0xe940b588370b6e 0x189446e41539032 0xb0c18481570b5a) (w 0x5ac41b849f02a6 0xc262d08aec82a7 0xe74182815906ee 0x189c2db88310f86))))))) (q (q (q (q (q (q (w 0x20dc0a9849f0696 0x189c1ce430b82d6 0x1b3632386f486ef 0xc041bbc30506ed) (w 0x127c0a9830b02ae 0x24020a9c16b106e 0x1f0c1ce83a304da 0x189c30883771062)) (q (w 0x1894309430b8b6e 0x240625d85b706ef 0x1e843a484db16e1 0x58a3a4c199034a) (w 0xc7c06d82c9112e 0x1d2416a87f7055a 0x128c31284bf0f0a 0x16dc05e80c5027e))) (q (q (w 0x240400985b706ee 0xc2e418830b1032 0x36c35f86930591 0xeb41d582ad063e) (w 0xddc16a87f686ef 0xea43d043778b6e 0x3141bb8785028e 0x13ea062c363017a)) (q (w 0x158c41686210e56 0x4c25d86150aa6 0x175426284d70a46 0x18940628829090a) (w 0x16dc1d683a71062 0x3161b180c1018e 0x178406283091031 0xab454440c58b42)))) (q (q (q (w 0xdde2db88ca8613 0x31418547498c4e 0xc2e29985d6818b 0xe9c1d580db11cd) (w 0x17144578154912f 0x60c334869a91cf 0xd8407e819d10d2 0x51c1a887a10fee)) (q (w 0x4fc24284c511ce 0xc0418780c1018e 0x22ba34dcb470b8a 0x123c41488698b8a) (w 0x1a6c40c834b02aa 0x3141808b4b0ece 0x20240a980c70182 0x3160b58837093e))) (q (q (w 0xe4a0a9c2ad0d7d 0x14cc4704155851a 0x170c49f430187a2 0x148c41d8b490fee) (w 0x1a6e31585dc893f 0x148c34d849f1031 0xaac18782d4893f 0x1bac35d86bf071a)) (q (w 0x1f8c546828f0dea 0x170c50785db0a6a 0x2d243fb85bb166a 0xeac24f85e306c6) (w 0x20dc062883b075a 0x2a3224fc80902d6 0xc8404748e7941e 0x283c49f882d0fee))))) (q (q (q (q (w 0x54c37549018b86 0x16ec2dc8a8d0fee 0xc2c0a9c3ad0756 0x178c34d85230c56) (w 0x202424f88191076 0x127e062816b106e 0x20ec2f1815314c9 0x2cd625184e882a7)) (q (w 0x1c942c385f5089a 0x2a3437686f10dfe 0x2cde41d882d0aaa 0x5ac41b80c502a5) (w 0x17145a341539012 0xc225a3c5bb0bb6 0x148c5a3430986e2 0x20dc24f876702a6))) (q (q (w 0x1a6c40c449f82d6 0x148c24f87f71692 0x5ac41b880902a6 0x22ca062c0c51076) (w 0x18409d41538236 0xf661ec848282d7 0x206224fc5c51155 0x16dc2ed48b39692)) (q (w 0x80c2228576968f 0x3a101c51d0a2e 0x121c241843908ce 0x11c2e283f311c2) (w 0x166c2ed4b4b807a 0x11c101848296f7 0x80e2e283db0a3a 0x2cda5bec5bb14c9)))) (q (q (q (w 0x1bac147887b126a 0x148c29a88e70fc6 0x1fdc2dd85db141e 0x20ec40c85e31692) (w 0x24d62e186250c56 0x166c2dc8a1915b5 0xc29983d50baa 0x31440489350b86)) (q (w 0x2d262f08594926b 0xb225bfc2ad0591 0xdc41704b81863e 0x2e161ea83f09707) (w 0x2a2a511ca230c29 0x46c5a24a8b89b2 0x3145a980610276 0x13a2062c935106e))) (q (q (w 0xefc1f6493588b2 0x6741c74b8788b2 0x2e2e38685d09713 0x38415d84690191) (w 0x23fc0074b8d8222 0x3c5b348ff8912 0x46c1ec4b679062 0x11641f643d989ae)) (q (w 0xf4c5c388fe971f 0x15b25c3c0610236 0x2e345a24b9184be 0x143a5c6c06b074a) (w 0x136c2744b9389ea 0x2e5e08d813a972b 0x2e6e5a98b9980c2 0x2e6c1d280e116a5)))))) (q (q (q (q (q (w 0x2e3c47f4b9b805a 0xe94030811b07a6 0x23fe41880e901c2 0x20a424887671736) (w 0x1845c64b8f891a 0x2d4c5c780c5027a 0x134c26b8b6696a7 0x2e3e1b1838c971b)) (q (w 0x2e6e26d84d516cd 0x1e1444bc32d112d 0x12ec25e883b173b 0xf0c5464b9f8946) (w 0x2b7c035852307da 0x46c08883a516d6 0x12dc5b38b75079a 0x20a441d88970f0a))) (q (q (w 0x128c2488767091a 0x13b25b5c2ad173e 0x2da426b88190c52 0x12fc25a878516ce) (w 0x12344148b9f16d6 0x2d9a5b4c4a3055a 0x2dd625a8b6b88aa 0x12dc5b34ba18836)) (q (w 0x128c44b878508aa 0x2da45d0883b0836 0x1a845c14897855a 0x12142ca87a101ea) (w 0x12842d085e11622 0x3141d683ab08ce 0x2d4c3fb8897055a 0x1d9c24688291012)))) (q (q (q (w 0x2d8c5b34b698922 0x2d4c3fb889716d2 0x2e3424688291012 0xfb25b4c48d1052) (w 0xe941e08ba180d6 0x11fe08d811108fe 0x116424688290276 0x2e8e248876716d2)) (q (w 0xe945d2c469114d 0x2e8c030806b174f 0x1d9c246882908fe 0x13a45b484590922) (w 0x1fdc44b8b6908b2 0x2e7a23fc80916a6 0x225e5be87f7055a 0x148c4804b5389d2))) (q (q (w 0x1cbc376886f11ce 0x131441d85e3116e 0x225c277862b1032 0x225c277862516a6) (w 0x18ac459883a912f 0x225c41b48b38c4a 0x25ba44bc80908fe 0x12bc49248e7864a)) (q (w 0x25be1568b309203 0x12dc5ce40ff81fe 0x177441b4b538946 0x16ec2ec4b6988fe) (w 0x20dc2998b68973b 0x2e6c3d04b6988fe 0x29165c68829148a 0x2cda5cdc25d0ad9))))) (q (q (q (q (w 0x14b429a87e3051e 0x178c522893f0a46 0x22cc3fb85c31076 0x202444b862b1032) (w 0x11fc41b8b690c4a 0x11fc4f68836912f 0x291629985dc9167 0x16842d284a109ca)) (q (w 0x225c23f8837018a 0x1fdc1568b52966f 0x16642ce85bb0942 0x20245b58b371166) (w 0x225c23f8837018a 0x97429c856a9167 0x2dac2f686130c1e 0x16dc44b85d516ea))) (q (q (w 0x20dc459883b0c4a 0x12845b5447f88fe 0x16842d28b75018a 0x225c459883b08fe) (w 0x1e841b883a8818b 0x10e44148b6709aa 0x225c40480c5171a 0x265a062c89708b2)) (q (w 0xc84163424d849a 0x20b42938a8c8753 0x2b745a5851c88ff 0x202629983d10b8a) (w 0x225e3c280e7026d 0x1e1a459c4f51011 0x2040594b3780ea 0x2d4e03084009697)))) (q (q (q (w 0x8925b4c0610269 0x2d4c1f84b6b83fe 0x1f0c55c8b6713be 0x229a5a9c0c51062) (w 0x2e342424b75823a 0x17345a98b8d88ce 0xfd25a9c0c5023a 0x1d2a5a9cb5308b2)) (q (w 0x1845d34b9f833e 0x2d4e062811d16a6 0x2d9a5d1c4670909 0x3142e68459171a) (w 0x1ac1fa83f1086e 0x10de062811d16a6 0x5aa5a9c1fd0449 0x10dc5a2416b8232))) (q (q (w 0x20dc2e38a0a886f 0x10de29780c5086e 0x2d9e30b85530b0d 0x2dd25c6c5cd05e9) (w 0x18f25d3c0c50b3a 0xc9c3fb878501ce 0x1bc4392808f0642 0x148c40c85e3151a)) (q (w 0x2e9c2ec85db0c56 0x20b441887c3023a 0x2c2c41d85c7086e 0x225c3fb4785818a) (w 0x1e841908327022a 0x21ec3928a5d011e 0x178c54686eb0de2 0x176c31585231032))))))))) (q (q (q (q (q (q (q (q (w 0x171c21b882d0bb2 0x20a40628b0b1076 0xfa409d48978f0a 0xe9c1d584770946) (w 0x2a362918a8c87d3 0xfa45d3c0cb026d 0x36c257847687d3 0xe9459f83a70756)) (q (w 0x1b441f48119021e 0x20ec2e98a8d0de6 0x1fdc21b80c51616 0x4ea1d3c8970b76) (w 0xfa608a83ab80ea 0x297423f87a10fc6 0x1c74391887b0dde 0x206419085e3011e))) (q (q (w 0x16ec3fb83a70d36 0x20ec3c28829112e 0x10dc41680c51616 0x10dc292882c874f) (w 0x1f8a23fc3a7106e 0xe9c41b8075169a 0xbba2e9c437105a 0xc7c41e46ef8b66)) (q (w 0x11fc2e9813a8de7 0x20dc5a280c5023a 0x7f4178447f874e 0x47447f8b6c8ba7) (w 0xe9c41b848d1052 0x1e16062847f0fee 0x1e1c3d0c59d114d 0x20a408e88ff0272)))) (q (q (q (w 0xe9c41b8437091a 0x31423f87f7056e 0xb409c43a78f0a 0xf7c09d44378046) (w 0x47421b83a513be 0x4ea21bc3a7018a 0x2c7a23fc0c5023a 0x1e162e6803d007e)) (q (w 0x2d14062843708fe 0x1f8c33f8818886f 0x7ac29981fd0d36 0x16e417887f7105a) (w 0x20ec2e3859f0b76 0x31421b88371616 0x176c1f3813a88ff 0x20dc2e383a708fe))) (q (q (w 0x4f221bc0c5086e 0x10dc3e08023005a 0x8e06283a70f86 0x28321d3c4c509d1) (w 0x38416b44378b8e 0x4e223fc5c103ae 0x19d40f9467f966e 0x1f0e12b81e28ceb)) (q (w 0x120c24283db15cd 0x9c42bb48198b92 0x75c15c82d2905b 0x225e14a88be8573) (w 0x2d1a45fc5cb05d9 0xb41e348ff8b86 0x105424b83f6951b 0x2cde01781e295cf))))) (q (q (q (q (w 0x2b1a59fc4f51035 0x1b9a563c23f067e 0x1dc4004800f0026 0x2d1e1828156968b) (w 0x2d3622a8459001d 0x2b9a5d4c2ff047d 0xb242fb801b0c76 0x27a573c2c70bf2)) (q (w 0x26c41758041022a 0xac00f821e813f 0x26c65a38190803f 0x2cfa5a3c11d0905) (w 0x1a7c5384b3f8a62 0x6bc1478527126e 0x6c41d44bab8362 0x1bc3d843a9835a))) (q (q (w 0x2eb6149828f0e7a 0xd8c43686b30719 0x2ebe0d881af126e 0x1ed45d8c535127d) (w 0x2ebc5d583210f62 0x19439e4bab8b86 0x1e5435e88bb033e 0x47408a810f0f8e)) (q (w 0x283c3e58bab0f72 0x18943ec4bab8076 0x18ac3de8bad1756 0x2e9e0658ba7027a) (w 0x171c2dd86250bb1 0x2eae31587bc8bb3 0x2a1a5d6c3591385 0xa3c2aa8a711316)))) (q (q (q (w 0x14d429687b10f96 0x29443de898b8a46 0x17643ec85c7127e 0x2ebe08e84868bb3) (w 0x11a435e80e90cfd 0x1454102852f0b3a 0xadc08e85cd05e2 0x2ece03086bc8cff)) (q (w 0x19fc5dac48d0f8d 0x1f5233fc5d90faa 0x2ee63ad8bb78922 0x233a33fc5d90cfe) (w 0xa4453848cf8256 0x266438a85d09777 0x2efe29185d0977b 0x2eda5e0c4910eb5))) (q (q (w 0x2f163ad8bc38bb2 0x8a25e3c48d0fa9 0x16740644bc980ea 0x38407486bc9797) (w 0x2f3e4f1870e979b 0x27aa5e8c199071d 0x2c1435e49eb8402 0x2c165e2806b00c2)) (q (w 0x2f3407489e715b5 0x19fc15b811d0272 0x1f545828bc10b9a 0x2e1c5e6467f8bb2) (w 0x2f0c3ad811d0272 0x2ed4582867f0f9e 0x4ea2ecc5d90faa 0x16c151467f8f0a)))))) (q (q (q (q (q (w 0x9b408d813b00be 0xe8c1ce8bcd0e12 0x6ac1a2862905b6 0xa3449c8210960b) (w 0x17c02d87b10e7a 0x6b40d881af009e 0x1f5431288ca9273 0x1ef449c8b969787)) (q (w 0x24e62ec87b9160a 0x1ec42948b550f95 0x2f344d94b558a46 0x24e62ec893916aa) (w 0x2d560d881af126d 0x2d545cbc86d1715 0x1ee458287bd1272 0x24e62df8bc30bb2))) (q (q (w 0x2ed2582c5c31155 0x24e658287d51272 0x2ed625d856b0c21 0x2400780130d79) (w 0x24e649c8bc09787 0x24e649c8b050fa9 0x2aa25e2c1dd132d 0x262c2ed4aa989ea)) (q (w 0x17142dd89390fb2 0x2f4c4ea87bc97a7 0x118c35f49d58b76 0x175a5e9c1b30362) (w 0x2f4c37584fd0a46 0x175e0d981ad0aaa 0x175a5e9c5390d35 0x1f645e987cb0bc6)))) (q (q (q (w 0x27543e385bb1272 0x262c38345d78c56 0x24e43ec85d70f7a 0x118c2ca45d78b76) (w 0x16562f181b30362 0x251a4c5c5d7178d 0x6c40d784c50bc6 0x17643dc89390fb2)) (q (w 0x27562eb8bb8928f 0x262c3e3811715a9 0x1af25dcc94713aa 0x16bc5e68add11f2) (w 0x46c088859d0b66 0x1f1c2e484830902 0x148c4a389d51316 0x2cb4436870d0ba2))) (q (q (w 0x1f545dc879506c2 0xf442ec87b90bae 0x1af22ecc98b0f8e 0x1af247cc11100d2) (w 0x229c08d8111160e 0x2756222800e928f 0x46c030848311c2 0x9dc1a082d5179a)) (q (w 0x1f3c0d585170a3a 0x16742ec87bd0b92 0x251c23385af0b66 0x2f3c2e841ab87a2) (w 0x148c29787cb0aaa 0x175c3ea81ad0356 0x16cc4358779095e 0x251c2ec87bd0b3a))))) (q (q (q (q (w 0x2a1a0d5c9390fb2 0x2f022ecc5d1153e 0x6ae2eb87d50356 0x6ae0d5898b0f8d) (w 0x175e3e58555150d 0xcd62e083350571 0x1a944cc82910421 0x13c03882e30e7a)) (q (w 0x6bc09b813d01ea 0x175a352c1ad0362 0x1742435c7cb0a4a 0xb8c3dc49398a56) (w 0xdec52f8794928f 0x1a6c3de498b86b2 0x32c3524a8796aa 0x1ec437a86470596))) (q (q (w 0x6c429c853f0bae 0x1ed45438523035a 0x1a82352cbc70356 0x1f522cac6a50b2a) (w 0x1a6a352c48d0d36 0x12343ea8a878a7e 0x21ec4c5839c953f 0x175c14e86eb061e)) (q (w 0x1ee431585390f96 0x148c54f87b10b2a 0x1ed424687d50d4a 0x1c7404746a58356) (w 0x6cc0d885e30d7e 0x6ac3da832108c6 0x1f2a352c6a50f7a 0x12343ea86a5086e)))) (q (q (q (w 0x266a2cac5950f72 0x2dcc0d587b50d26 0x1d6c23181b30362 0x97c2b545958b2a) (w 0x1d6a375c4290d4b 0x6c44cd82cb174e 0x262e0d587b5035a 0xc3c3bc84bf0c25)) (q (w 0x6c416582c701b6 0x266e0d587b5035a 0x16543ec8b05178d 0x2a7e21c84ee8b2b) (w 0x27aa596c369071d 0xaf40a449eb8b96 0x165446587c696ab 0x1bc429685d696e7))) (q (q (w 0x1af25d3c5230d32 0x2ca44ef83f10786 0x148c02783d11166 0x262453882110f96) (w 0x1f3c0d78209051e 0x1f1c0d587b5035a 0x84634c89990b2a 0x6bc46389670f71)) (q (w 0x24ba538c1ab0f6a 0x1f64594c5550642 0x29c42dc85b70f96 0x1a4c43681ab0f6a) (w 0x1ec429f86470e52 0x2a1c3de42118422 0x8445d54a718422 0x1f6429385d69757))))))) (q (q (q (q (q (q (w 0x1bc42dc85b70f96 0x29c653887b10d32 0x1f1c2e28bab0ba9 0x2dca5d5ca710b2a) (w 0x2e9c3ec4a7194e2 0x1ef45d58a710c4e 0x189e4c582118422 0x2c141d4c3a90fb1)) (q (w 0x262e10881ab0f6a 0x84c187827f0745 0x1a0429f87b1058e 0x16e43ec85d70dea) (w 0x6c40d788cb15da 0x16543e385c5035a 0x148c10881ab0f6a 0x175e4c587bd0c4e))) (q (q (w 0x16dc1d448cb8d36 0x232c3de86270baa 0x1ed42e282110bae 0x8462ca87c70356) (w 0x6bc2e88b2f0e3d 0x6ac3da82110faa 0x175e034813c8753 0x288c0bc86a50c29)) (q (w 0xc3c3bc84bf0c4f 0xb2c16380cb01b6 0x6ac3da81ad0362 0x1f3c5e148cb8b7a) (w 0x3d408e89469317 0xf0c03583f0928f 0x29c60888ba49447 0x120c470846713a9)))) (q (q (q (w 0x1af408d8a19114e 0xf4428b8a2314e2 0x1f1c3e785c909ea 0x8543d847cf8b2a) (w 0x6b40d7804f00ea 0x6c40d7894693ab 0x262a4a3c5950f8e 0x229c24184670872)) (q (w 0x27541f988e1128e 0x1f1c1e886a90d02 0x1ac5d944398b2a 0x1bd427f83b707e2) (w 0x14941e88a710872 0x6cc0d687cf0f96 0x8443ea85950f8e 0x19b41bc85768873))) (q (q (w 0x2c7c17882eb07ae 0x19b608e85cd03fa 0x2a74165804f1281 0x238638b86810c8e) (w 0x14a44c5c7cf0f95 0x2c42511c2110faa 0x2bb635f879508c2 0x266a377c6ef0909)) (q (w 0xb2c0d9846f1692 0x6ac3da81ad11ca 0x17643ea446f8362 0x10e45e045d98422) (w 0x2eda21cc2110faa 0x2cbe3ad899b8422 0x1cf44e8c3b713a1 0x1ec43e58bbb09fe))))) (q (q (q (q (w 0x14dc29783d113aa 0x16543e381b3035a 0x266437884390a46 0x6c41658b498d32) (w 0x1d6c0d587b5035a 0x16ac3894b739336 0xc3c29788a70bb2 0x6b40d882c71196)) (q (w 0x6ac3da85950f8e 0x10e65a484390a46 0x1a8447288cb08dd 0x1d6a21cc439128e) (w 0x1ed45b9843901ae 0xb2a21cc7d90356 0x1a0432389d51282 0x6c429589390e2e))) (q (q (w 0x1d6c0d587b5035a 0x11be10887d50922 0x1d6c23783ab0f61 0x11be10887d50922) (w 0x21ac2e885230f9d 0x1a8443686ed0e1a 0x12443ad8439128e 0x10e623782110faa)) (q (w 0x11be2ca866d0f8d 0x17663e585550bb1 0x10e2237c46f165d 0x148c2ec466d8c52) (w 0x11bc33687d90a62 0x4f408d88f888df 0x17662ca87c7026e 0x2274349837115d9)))) (q (q (q (w 0x17642e480cb1186 0x1f644cd85e30eb6 0x6b40d881af0c52 0x10e42ca87c70366) (w 0x6ac3da846f0f72 0x148c292898a8367 0x4743ca87b90752 0x1f542ca87c7022e)) (q (w 0x266c3ad83ab0422 0x2a0a0d9c1b30f7a 0x1cf43bc86bd08be 0x15c069812b0246) (w 0x251c171875b0f72 0x1aa42ca87c701ea 0x6c432382cb153a 0x1c5c340821304fe))) (q (q (w 0x8443ea81af0ba2 0x6cc3d881ab0f6a 0x148c51141af835a 0x23821d4c1b30f62) (w 0x1d6c1d485d1035e 0x1ec40d681b11336 0x1ed410887d50366 0x8c3b341ab8356)) (q (w 0x6b61d684f28047 0x2e420c6c18d088d 0x107c54641af8852 0x6ce2e58a148363) (w 0x233a108c5c11655 0x170415c43a98b9a 0x2e606680b88573 0x20ba1d6c5cd163d)))))) (q (q (q (q (q (w 0x150c37b44398006 0xa5e3148296888f 0xaa2237c28b0bfd 0x3ca153c2a7045a) (w 0x147a077c0ef000a 0x11fa079c51b0b46 0x18c21c42a98576 0xfc40168ada8873)) (q (w 0x1fbc039875288ff 0x1fbc031883889e7 0x147e05d89dc8a37 0x13ba2cac6eb02f1) (w 0x9ac14d45d988be 0x75c15c82250452 0x17fe1388aee8537 0x892336c84b155d))) (q (q (w 0x15aa35ec05f03f6 0xc07846eb883a 0x155c27d46f78016 0x1cf60748b188e27) (w 0x1d6e08880e1026d 0x3c00480130df5 0x2a7c27547678ea2 0x1e5625f86168ef3)) (q (w 0x1cb23d8c6ed0e31 0x1bb44f1871908ea 0x24e438b870f0c8e 0x11d60e285290aaa) (w 0xd8c1568ad10719 0x9e412d8ba88e33 0x64c0c8817302ea 0xb7c01b810a84f3)))) (q (q (q (w 0xfc241410b85c2 0x22442e847b58076 0x19823dec8610f73 0x13fc27e84110ab2) (w 0xf444ed44118356 0x17457447c78b92 0x132c33047cb8006 0xe323e7c1ab098e)) (q (w 0xa2c3eac7290d76 0xabc30c47d991ce 0x117422b80088c33 0x2360d5808c905f) (w 0x18ba435c1ab13a5 0x6ac000462f8356 0x18ee0d5863a8003 0x18e2319c1ab0c65))) (q (q (w 0x6ac34546398356 0x1a360d5868c8d17 0x18da343c1ab0d0d 0x6ac32946378356) (w 0x19860d586608ca7 0x8aa448c1ab1575 0x6ac573422b8356 0x22761b48b888357)) (q (w 0x232e06f80e51071 0x1a2a467c52f1551 0x14d446348e18c72 0x23e606b896a918f) (w 0x13d40fe85310a31 0x20fc0e287e69283 0x262e29f8bc8928f 0x19c2317c62f0c95))))) (q (q (q (q (w 0x12120e6c1cd0c72 0x192e23485cd0246 0x1462338c1c50595 0x266e2d885a70a6e) (w 0xbba4bec1b712f9 0x274e2d985a5023a 0xb1c164801b0399 0x7360ef850c8037)) (q (w 0x15c430e842f0afd 0x1c54381870d10f6 0x7fc1ed851c83bf 0x36c4d649d58b92) (w 0x26b643788e5095e 0x2224eec0e9146d 0x22f442d408984be 0x2dda4f1c36105c2))) (q (q (w 0x172c2e94a15863e 0x2af42978b648ba7 0x10141ff854d091a 0x2502511c54f0812) (w 0xcb43c74a8d8b96 0x273e2e589ce953b 0x1eaa54fc0cb1185 0x1842554c37b14be)) (q (w 0x2abe2a585510b7e 0xab455dcb9705c1 0x4ec05d813c95a3 0x226e44d82ca95cf) (w 0x2ba608781190d59 0x862576c48d10a5 0x46c3564b19977a 0x210a58fcae70276)))) (q (q (q (w 0x17145064b2b95da 0x2d263158852965f 0x2d225b9c55d0cc1 0x29144294b498922) (w 0x85a5a4cb490922 0x14dc1514b7780ae 0xffc5a48b449713 0x2aba5a4c409080a)) (q (w 0x279642b823913ca 0x2abe2858b370a11 0x2cde3568ae911b1 0x2e4607080e90d59) (w 0x214c5cbc5330d35 0x2e9e1e88843091a 0x2caa023c04713dd 0x145a4f7c5c30b92))) (q (q (w 0x15344f78b2b8a66 0x25e25d4c54f174e 0x1f2c1e38207005a 0x2e2422f807107da) (w 0x214c2468a231086 0x148428b821d1752 0x8cc5a48ba713de 0x153c1ff82390a9a)) (q (w 0x2d9429b82a0843b 0x1534119848d1086 0xffe10e854f0472 0x217a4f7c1990e95) (w 0xffc4294a238f72 0xc8458086a087ff 0x16ec2f1880112b2 0x204c1b188571096)))))))) (q (q (q (q (q (q (q (w 0x7f44558a0f0bb6 0x153429a851903d6 0x170c10e88230a9e 0x8e411982a107fe) (w 0x1144ad421d843a 0x37c1d840458092 0x1d2a119c13501ca 0x15344e743ff833a)) (q (w 0x241c16f49cf8a9e 0x1c5c38686a910f6 0xda40ce83929603 0x121648284849693) (w 0x13f25c4c1150275 0x1dc227ec2470492 0xc7434647718922 0x940ba4ba78622))) (q (q (w 0x22941c64ba982ee 0xb5c0738356914b 0x167c176435785a6 0x2ece03883f29757) (w 0x1a1a317c62f00b1 0x17d20e5c1cb0cde 0xb4a337c5e5094a 0x12125dbc5970b4e)) (q (w 0x7ac4b344858b9a 0x15344e785191026 0x23c39486a90a9e 0x24fc40083210bc6) (w 0x215c34d88230b86 0xa743f649cf91fe 0x24fc4008321139e 0x208c47f88570b86)))) (q (q (q (w 0x282c42548ff8d36 0x23fe29985c311fe 0x155e2ac85570cc1 0x273e08b8a091031) (w 0x4ec50487850d59 0x2ee60e282c69417 0x14425ddc7d5011d 0xabc1634bbd837a)) (q (w 0x71c1de84fe9783 0x23fc3b88852838f 0x16fc1a887948ee3 0x16125e1c54b0aa2) (w 0x18ca217c42f0ae2 0xe325e3c68703de 0x125c2fa4bc9851e 0x15431945e58bca))) (q (q (w 0x179c18c85f680ab 0x90e1218660979b 0x19ca5e7c28b0719 0x103c2c34bd38ca6) (w 0x17d4207857e97ab 0x1c0c387886f0ab6 0x2f4c0f8457f8e2a 0xd9c1ae868a83e3)) (q (w 0x5ac5c8813697a7 0x23fc5764bd78ee2 0x27c402386ac95db 0x4742da82f108d2) (w 0x154457688430b9a 0xadc3b885bf0a9e 0x215c31489e497b3 0x38449480a093cb))))) (q (q (q (q (w 0x64c2418157008a 0x101408b84d912b6 0xe0c42b8bc30812 0x1dc44f28239047a) (w 0x1bc39e8b1e808b 0x236c14787510fda 0xe4c3b888ff10a6 0x1aec02287ab0332)) (q (w 0x2bb442185d10e2e 0x214c5ec881306c6 0x215c5e1878f11fe 0x273a022c9e51046) (w 0xbcc1c2815789b2 0x2bb442185cd023a 0x1dc411e82390fa6 0x22dc2628ad4880b))) (q (q (w 0x204c57688431046 0x1744386887b080a 0x102602288ff10a6 0x18cc34383250fb1) (w 0x178c418854103de 0x9a417082b50566 0x5c1b180f505ca 0x1dc408d81110d5a)) (q (w 0x15042eb87ec8a83 0x46c0888b910d5a 0x187c38b86a90812 0x208c202881306c6) (w 0x1744386887b0bc6 0x210c47f8853008a 0x2aa2202c77115da 0x2774425440986b2)))) (q (q (q (w 0x2f5c1878ae9011e 0x178c10e84090736 0x282a2a0c2b70ee2 0x1504421811d0eb6) (w 0x21843d545418ee2 0x1ab22ebc4c509b2 0x1dc409d8a090f6a 0x46c58386ac8ea3)) (q (w 0x210c3ad85d70ea2 0x10142a0881315da 0x1c3c386886f10f6 0x214c3b880450ba2) (w 0x37c4d4404591fe 0x2fc5888384880b 0x4dc3c286ad166e 0x8f411c813b1412))) (q (q (w 0x15063b8811d0b9a 0x15342e483d10a41 0x1aa44b381eb0a9e 0x214c41185d10e2e) (w 0x20042a0881311fe 0x15065768843008a 0x1dc406f89ad0f1d 0x13ba3ecc6ad0fa7)) (q (w 0x277c2da860d07c6 0x4dc0788469057e 0x173408e813b1412 0x24741d18aed1086) (w 0x11410e854f0aa2 0x2d5a306c6290ee2 0x214a3f6c629097e 0x11440088ff1066)))))) (q (q (q (q (q (w 0x165c2ce8b109047 0xc3c1cf8611070e 0x36c57688431046 0x183440987ed0f1e) (w 0x8f411c85510c52 0x114400821d0a96 0x11c3ec42398ee2 0x1dc41758a09026e)) (q (w 0x10241cd830f145a 0x1c3443d870f043a 0x200411c88570ba2 0x1dc447f8853008a) (w 0x1f4c06f8a9c843b 0x282409b87850d5a 0x874421811d0276 0x215c2e8870f0ee2))) (q (q (w 0x214c02288010472 0xdc43d5421d91fe 0x1dc407a811705c2 0x13a41f18134847b) (w 0x17e441984a30196 0x1dc424188ff10a6 0x4dc06f8750873f 0x8f41cf832d0f1e)) (q (w 0xab457688430bae 0x21bc43d821d1026 0x1c5c387870d0d52 0x8e442b85e30ba2) (w 0x1dc402288010a82 0x210a022c8ff10a6 0x153c2a68aed16ca 0x1c82022c0450a46)))) (q (q (q (w 0x424319421d851a 0x256410582c68473 0x1aec3548647071a 0x42c00086548417) (w 0x42e2de850a8003 0x1a2a11ec0dd0c65 0xf8e347839f8382 0x236a204c3810325)) (q (w 0x57c1c64541834e 0x1a2436f84b282bf 0x152e2af85f68967 0x153625b84bd14f9) (w 0x17da2a7c0570431 0xd8c30f45518bce 0x71418f82ce8abf 0xc740e482ce8baf))) (q (q (w 0x152e192854a8393 0x1b222f3c34d14d1 0x39c476460d80c2 0x1a2618a85508cab) (w 0x1ab61a286290745 0x147236fc6750d0d 0x6dc11f4721840a 0xbbc178837506f2)) (q (w 0xc741674751808a 0x17ac5424771837e 0x1eae1b58aa48f1f 0x71415681bf0a25) (w 0x17ac17b86208a27 0xa2414186868fa7 0x200618c8bc08fb3 0xd6e1ad83650d0d))))) (q (q (q (q (w 0x204e3d784bf0eed 0x208e259841517a9 0x208a418c0270f85 0xb3a411c42f092e) (w 0x78a421c1bf0652 0x11411f484b8aca 0x214e022888e847f 0xcfa385c0450e15)) (q (w 0x11419d433f808a 0x215e022894a8677 0xcda1a0c0450681 0x1144fa4337808a) (w 0x238e02288e2911f 0x295a47fc04514a5 0x11419e494b808a 0x18f6022863c867b))) (q (q (w 0x299a004c0450011 0x11446f49a9808a 0x3e022800e91bf 0x2ae2009c0450025) (w 0x1145c349cf808a 0xa5e022829693cb 0x225a404c0451011 0x1144594897808a)) (q (w 0x27d60228b4c9167 0xa6a505c045158d 0x114417429b808a 0x9e60228278905f) (w 0xb42022c04512f9 0x24374497d8682 0x294e09282ea945b 0xcc252bc28f0b0d)))) (q (q (q (w 0x25b44d443318c6e 0x1b8a31bc3450b7e 0x1b224d4c0090026 0x27d40048a678026) (w 0xe7a534c45908aa 0x12dc5a2439f8c72 0x4c0078a2c950b 0x2a7607a8136945b)) (q (w 0x2a9600480130d85 0x237c19a85ef1769 0x1ab414a8709112e 0x225a554c5bf068a) (w 0x2ae61d1839d06ea 0xce44a588970741 0x107430743a19572 0x26c4d881948c1f))) (q (q (w 0x14c45c9409b8226 0x240078a669363 0x6c120838c94cf 0xc74345401b858e) (w 0x6d416b4ac78622 0x36c3b04ae98372 0x14024bbc9770eae 0x8442f34aed8aaa)) (q (w 0xe041bf823e8423 0x6040a283f686ff 0x4da0c0c0350796 0x26402643cb81be) (w 0x3c00a41f783ee 0x9e22f3c0090026 0x3ac3734279828e 0x1baa58fc75701c6))))))) (q (q (q (q (q (q (w 0x1d41f883ed0a7a 0x2cde15f85d28dd7 0x26a2552c00f1549 0xdd411f49a9801e) (w 0x174c2d8881a969b 0x7f445f4b578a6e 0x2aa63148aa8970f 0x2e460da8aa10fb5)) (q (w 0x64a529c1fb14a5 0x225c1144b93817a 0x2ed60eb83350a7a 0x214a13cc10d04f1) (w 0x214e1ce83a30532 0xd2419c889711fd 0x2d3219cc62910a6 0x25b4554485386f2))) (q (q (w 0x12fc13c48ff8b7e 0x2d362b9861e84f3 0x2502477c38111dd 0x25062e58b3f13d2) (w 0x18d61bf8635047d 0x160259fc2670719 0x3744704bc18ae6 0x39c4d948e181a2)) (q (w 0x223c14a83369787 0x45409b488f9572 0x1edc4a887d69573 0x47c41c4951836a) (w 0x27a428c4bd5824a 0x1e4406a877297af 0x2f665a089c681ab 0x6be28681af0061)))) (q (q (q (w 0x4640878b0b0d91 0x2f7613d89e897b7 0x2d5c2e9899b05d6 0xf041f6499b83fa) (w 0x1d4431e43c188b2 0x223a3a8c2b7131e 0x1e4456488f8c56 0x3b2456c4ad0772)) (q (w 0x3b605d80030232 0x261616a833d1309 0x1d409d8b070f89 0x2ec25abc48d0ee6) (w 0x2d5e2478b570b8e 0x28cc3bf8bd90275 0x14fc3cd869b0fea 0x26d403a889507d2))) (q (q (w 0x123423c8b571006 0x74c4cb43e98412 0x434089883896af 0x2f6625b87ba9763) (w 0x2f7e22b845d0f75 0x38c0a38bcb05a9 0x2c1c5d84bcb8576 0x1eea5f0c3ab0ee6)) (q (w 0x54457f4be389b6 0x2bfe0988be082a3 0x384074809b1071 0x28461a88a1097c3) (w 0x8fa5f2c565047d 0xa4c52d4be7932e 0x26964d2872e94b7 0x20545f4c5e313e6))))) (q (q (q (q (w 0x1e442578aff0f5a 0x2fae24787731786 0x21b443789ab05cd 0x6641c886b30d6a) (w 0x7ac13f832706c2 0x2ed41128229104a 0x2fac42681d70a7a 0x1e4403a87d7095e)) (q (w 0x2bfc3d681071786 0xb9e40a848f0ee6 0x20e44d5c53716d5 0x1d44d980e101d2) (w 0x2bfe246848f0ee6 0x11f226fc3fd09bd 0xf5423f4b6b8792 0x38441c8bc38a6e))) (q (q (w 0x75427b80751366 0x1234247877315fe 0xa6c4cb82a495ff 0x8a4135833d143a) (w 0x21340eb853d044a 0xb9c42c8aa915fe 0xfa4247877300ea 0x2f9a14dc48d0fae)) (q (w 0x9ac19e82b9143a 0x14f4152c2250452 0x1b8a15cc1d700ea 0x260c39342e7821a) (w 0x142c210856c87d3 0x23d415249838a1e 0x170c46a42a583ae 0xa6c554c5bb11ab)))) (q (q (q (w 0x2bfe1338bc08537 0x26aa464c8c905c1 0xf1c1f749ab80c6 0x9c44168aef07f2) (w 0x7fc48683d501e6 0xefc5cd43ef80c6 0x156c5b9490d8a16 0x2e6e08686e896e7)) (q (w 0x2f9e25b84bd0025 0x1ba25f5c5890821 0x22125f6ca0315ce 0x262c1fa827f089a) (w 0x2b9c078802b005a 0x2fb43bf84af1366 0x1d43fe85550872 0x123440185e30a7e))) (q (q (w 0x200c4da8895141e 0x82424684790536 0x161c21885808537 0x225624787728863) (w 0x2f624dac0e11071 0xd9c59f4bd9897a 0x2fbe1428bc0967f 0x14f40ec83c30a19)) (q (w 0x2fce0a3883897e3 0x6a5fac4590f75 0x2d4a00dc6bb0c8e 0x1d429e87c503b2) (w 0x165c2d1850e97ef 0xb9e08982e697f3 0x19825fdc9e70761 0x20e25fec4ab094a)))))) (q (q (q (q (q (w 0xe0417a4bff857e 0x1a844728a149803 0x12d425d87ba9807 0x2bec25a87ba980b) (w 0x2d4a603c9f909d6 0x13543dd4b538a6e 0x301e60389f915f6 0x24741a5829511bd)) (q (w 0x5760b0815c9813 0x237a289c1c30a25 0x11244ad4c0b84da 0xbc2224c575088a) (w 0x29844c345758176 0x1a96352817692b7 0x5e20a4c149047d 0x143c28480270c0e))) (q (q (w 0x261e1028838804f 0xe741d1824d10a5 0x214c51089ea849b 0x13d412683491296) (w 0x15cc2b88bea849b 0xd263c786230c42 0x16f41e180e5004d 0x1424425850e804f)) (q (w 0x12fc604484b8b7a 0x298603088389443 0x2fae1e181e10a1d 0x3a407083ef1071) (w 0x2c5e2958b1687df 0x89a604c2bd117d 0x23d2606c8f5112e 0x14ac3af48f580ea)))) (q (q (q (w 0x304629587dc981f 0x304e1e181d91361 0x305603a80451819 0x21aa60bc1151495) (w 0x27aa435c16500f2 0x2f5c28e427184e2 0x306e22a87ba9833 0x172c17a82010291)) (q (w 0x12d425d8a7c8293 0x25561df8954983b 0x8625e1c0631785 0xdfc0a44c1f8cfa) (w 0x52c04287ba8293 0x2b16562817502f2 0x243a610c06b14c1 0x2d5411f47338e66))) (q (q (w 0x22e645c890696ab 0x185a611c9b70f59 0x1e9a25cc5ed0972 0x1f0a612c3591386) (w 0xa823e1c17916f2 0x309e05980ad04de 0x151a614c37f0e15 0x2b1a395caa30e56)) (q (w 0x1a7c4ac4c2b8c72 0xd7e1af81ed1312 0x1a7e39f86b50719 0x2d522f7c5ef17c9) (w 0x2d5630b856506fe 0x21e04382310705 0xcfc30985ef0c29 0x17be1008c008707))))) (q (q (q (q (w 0xe0a30ac2ad1429 0xd4c5574383897e 0x19d41ad43538c12 0x204215435b86ca) (w 0x158c1df84c108b6 0x1d4c25f85d886cb 0x116e0cc819f0f22 0x86418e803306b5)) (q (w 0x1a041ca83931312 0x149c0e2828f0d76 0xb1e0df82c686b7 0x5da260c1a311e5) (w 0x2b4153425f84be 0x5dc13080610316 0x1eec56280851196 0x12fc27184db09aa))) (q (q (w 0x2b140b384a0810b 0x116422a82610f76 0x2145a784e9054e 0x1e542ce859f0292) (w 0x52625f81150fae 0x172c1bf8aad1415 0x1f2c04984de82cf 0x232c1ea8205009a)) (q (w 0x26520c5c071026a 0x229416742a781ca 0x2bbc5ca857689bf 0x172c28b851d0402) (w 0xf7c46581348bb3 0x18243e1467587aa 0x19d446585090a1e 0x16f408a85d907aa)))) (q (q (q (w 0x1f2e25f852f09ea 0xf0c09a802b0a1d 0x1354274499580d6 0x20e41df83dd0026) (w 0xf541e789951096 0x13d42de81150bb2 0x1de456545d98a5e 0x184e25f89f90c26)) (q (w 0x219245cc8b912d5 0x4d43e18071132e 0x2a7438c47c382f2 0x17ba432c803102a) (w 0x126c0ac45ef8b96 0x31c24e846c932b 0x239448382c8818f 0xe3435986b510f6))) (q (q (w 0xd8c45282c888db 0x10a4044449d855a 0x10a62e488ce8113 0xb9a467c2b713b9) (w 0x17045f542e7822a 0x18be011862e93bb 0x30520a8c00b02a1 0x16f41c14a9d8a6e)) (q (w 0x26e005809a8707 0x2dca13cc01104f1 0x150c2ab4aad8a86 0x18f6574863c8aaf) (w 0x2f824c2cae91309 0x16f45aa4ac58806 0x208e53788229597 0x234a208c5470821)))))))))) (q (q (q (q (q (w 0x23fa537c5bf06a2 0xcb44d648ff868a 0x26e201809a935b 0x288213cc0df04f1) (w 0x39c56244038c52 0x2b1619f8aca9443 0x2b2e18f835909bd 0x15da5aac4d517c5)) (q (w 0x7dc1f980f3087a 0x7de1ea81ff009a 0x26d221ec06107e5 0x45455c8a0902d6) (w 0x2da45f98174936b 0x39c25f835116f2 0x8dc13689f696e7 0x2b412882a1169e))) (q (q (w 0x20e404880b102de 0x24a422f80e101d2 0x1154004425180e2 0x2d8400449f788b2) (w 0x2ec40c4814b0106 0xd445b9817902ea 0x30a20c4c0e7097e 0x59a2b4c7d70ad2)) (q (w 0x15a40a480850b5a 0x2165aa84bf0fae 0x12e40a5825f0c69 0x8141ea804d0132) (w 0x115441c87bb00c2 0x214274827908b2 0x1e4425f8b7903ce 0xe243eb830f063e)))) (q (q (q (w 0x1620b3c80309ee 0x295c053872d0032 0x194c32685590d06 0xdc0f986730cee) (w 0x1bc4381895f0432 0xd741b386991332 0xa3c23688f3059e 0x52202cc527038a)) (q (w 0x18143018b7903ce 0xc7c0b387910b32 0x214427b8059061e 0x1fbc40180f50712) (w 0x64a02cc773102a 0x22242da40a78296 0x180425a8193018e 0x13d42e585d909c2))) (q (q (w 0x11b40b3c3590b7a 0x7ce3e58791063e 0x1dcc6038059109a 0x1fbc147880301ea) (w 0x23944874059902a 0xe4c1ad86b50e6a 0x97e0e28369051e 0x1d4c22f818b169d)) (q (w 0x2054428825f033e 0xda4236831f0f22 0x13dc3f7828f0f5a 0x1c84465418b8ee6) (w 0x172c42587c30cea 0x97e5bc852f09ea 0x1e4425f818b109a 0xda4236830f063e))))) (q (q (w 0x11e440a80590f5a 0x200c23d80f50ee6 0x2c143f7848f051e 0x184465813680b3) (w 0x127418f813b0f22 0x1dcc401828f00b2 0x3d458287ef091e 0x71c1cf841080b3)) (w 0x35b8a4e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421964425521710937570674693505602948218884),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(13,589385676195812714953657517110199597547526),(15,792726454291046533),(17,548888),(19,5213205735924504865724674061049989),(34,102266125492391),(35,11208433799),(42,119988322751631005075972102),(44,626452067738931565966630510612),(66,1575594755742223415339785723531480554036949983798362292344),(67,505137571515252641315635175556),(68,130302598054029),(70,389300641935207681905832873525591345864708),(71,1711436586065633340),(77,8191286701271551254663),(79,7600914342913118437519),(83,8191340761509711290518),(84,673463562728653939856134774792),(92,124824616379946375282081811),(98,1491011),(99,14363025563),(106,1116978479696379925),(118,824244503850426503),(119,98966516727957),(121,130857454583974),(124,1396149973036507155),(127,11437373174605322559513),(133,9335115478367811158180),(151,7896021713497137275014),(164,192333344229120573631741788261965860554017363822059640),(168,986375739636080784),(169,122060220342407),(170,11806208975237504303121),(171,118208372924569),(174,708130115659372115451963482134),(175,96716463925149483609071637),(179,192333344206793963317765623890680977824854566312542271),(181,12282175623),(183,8154397711225463095432),(192,37271480902796758061489407976490776195775143788551),(196,76473708490924809503580280),(197,185595729935650461105599508105976358635887203253944340),(198,122607224676495),(213,34714098371530974360876913147404806476809793323014),(214,27381235811),(215,623991905946860888497117528197),(216,125359158239381),(217,100617260753055),(227,13134550210374361489413),(228,11363649248705133256724),(229,262460819671553603842240454660),(230,8707908163811694452869),(237,99517413433477),(239,1697924136976580687),(241,810742502202318980),(242,1026915284316102788),(243,1026919682362613892),(244,1026919682631049348),(248,32038674249289998237229062),(249,105736374182206865082883457331649418095234053981386213644917145620),(251,8560050445959499415687),(257,1121523865732440199),(259,819750800968704134),(261,1072075721353374567144484126761),(264,66497672402382233890168980),(270,299612923976687449788758859793),(277,307041168527758110209454997532),(281,60150036978056947540492422),(284,119989097627488584571437060),(286,14647012061239258005510),(287,102266259734690),(289,2150158270771006118243477641109550),(293,126941195826498353548787724),(294,77380587552798584799158434),(296,41209962540161368153238151783972479096),(300,9298226493818341236872),(303,2821381865775723373336814027600245781962080376),(306,11437229051170506792998),(307,210014908588079),(312,1044961019913707695),(316,9335052387836021121171),(331,1139516820879065233),(333,92915712581684),(334,563005482785480745),(338,9335097462316812542088),(339,8117414155484079988869),(340,1031423831812808851),(348,9335083925128846000281),(353,100067639189659),(355,11363464594523139973161),(360,103366241058964),(365,9445872482560035274900),(371,716156463525953590),(373,104465886920854),(377,1107989974220185750),(382,130870721258093759498174490),(384,136903627743368),(388,1396146124611641369),(389,17181909236),(390,103366240837765),(408,262462633392378466706752110620),(409,1026918033095172228),(410,1031430430090764457),(411,869298643609600157),(412,1139516819939541151),(413,851279847053607069),(414,1139514621721690274),(415,1139514621251829917),(416,869298644079460514),(419,76171588000250308236583080),(420,520010609451199340972474382121010521735199),(425,42706581418405011608081986299677180061),(427,5111771392894694557955879068795033),(429,3969676941845516742880370642559456934768033798),(431,3726535067105235427369),(434,1139536613564719249),(443,140754468937943),(446,118210788843670),(447,860288145685758111),(449,9445872502350774812829),(464,9445872482560169549986),(466,80273342496835),(467,14765654111),(468,968374537145360519),(469,11342651542),(470,968382783818088601),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,124804368744580),(480,112713230516357),(483,125358017388676),(485,86321931665555),(492,118211392774279),(497,17614319690372888063741565640026431525),(500,940942028867007175288410570820),(503,614088385595616806905209593976),(507,15053020595190753755202),(509,923326993851793540),(511,4464580475936307404825),(512,932334193106534532),(513,9335151485720326324381),(514,8117414156583860117651),(515,986377388634980484),(516,8191178623676788719766),(517,119860593524899),(520,59152755433121046056936128967443071012),(523,126034501605920164077404172),(531,4612181471567781806128),(532,15973785815),(535,1657381843852976176),(536,1657384043480211504),(539,16711983287),(540,125356406546567),(542,1044949476048052359),(547,307042076661112988414421516332),(548,8818476017921362747542),(557,77380587624796246862209055),(565,9224371956933029240979),(566,28412155116929533650272276),(567,563000535318634528),(570,563016480653221929),(575,1044960471164297352),(577,122060220711062),(578,999917327058518166),(580,14430101654),(590,2398346975800010866708),(591,16980582615),(601,307041169708493860410606764060),(604,9335151509363181977757),(608,250083535194063555421043630100),(623,19647332235247981995261972),(633,1116968032187777040),(638,13134550210374361653293),(646,1062977070777794724),(649,51509734935509093791522631834990166022),(650,8597151127729539006617),(653,9150242661430939549736),(655,1108003719121903763),(672,4464580475937246879761),(675,1603340298196131876),(677,14020088513049668362285),(678,995408780232728640),(679,89464347790445215033270289),(680,1711436585125773371),(683,32946955232168386186657838),(687,1720442135247331383),(688,13429788191944442740780),(692,626472622023898555585712537720),(693,130307430383788),(694,138554371571884),(698,9076622340864584360083),(699,16040706222),(703,13909408048608015351885),(711,37782916805584028181168148),(714,8744783632612264747156),(745,100617260703894),(747,93091014645392451370721300),(748,42041865971322705759950078988363440248),(750,17181909224),(751,12950091770787864870978),(754,1711436585126060123),(755,981897982155915292),(759,824256600089026710),(760,4612100385331395133472),(765,1711436585126035516),(767,16040730801),(774,9297848144166145523836),(775,77380587633871626241188045),(777,77380587624864424838537336),(778,1387144423049437213),(780,1387141674538803225),(787,77380587534779238151594132),(791,885524789128048197636),(792,1396146123605008409),(793,1787965337157812228),(795,9445872501802294223016),(796,1823994134176776196),(797,1842008532686258180),(798,74357940782199410422628500),(799,4611978781543446609949),(800,1544786353395785750),(801,24764162152),(802,3514653),(803,3547445),(804,1860038327513047078),(805,122060220588179),(807,3318029),(808,3481873),(809,1769972931565568044),(810,1139511323186667673),(811,3449113),(812,3514649),(813,3547417),(814,3416349),(816,262470492037476332793191841836),(817,3547421),(818,3383583),(820,3514655),(821,3318049),(822,1026940575633997924),(823,208915598770267),(824,11363649242107862130708),(830,3449129),(831,968374535467483271),(832,3547433),(834,126035017979635242799349786),(835,1783483730447679532),(836,1711436585125814331),(837,1819512527466643500),(838,1842030525603495980),(839,14942340130748496445506),(840,3318097),(842,15790975927630359339028),(843,3449141),(845,16712007873),(846,115154169283443240294711316),(847,2109620683221846660340487771521065),(849,3137847),(850,71637267518368470982172826),(852,3547447),(853,3318105),(854,139101174407344),(855,1711436584052023325),(856,210021687181374),(861,3547457),(862,8560113501852780404871),(863,1860053722890649650),(864,80273342496875),(865,756685010740740136),(866,1026900988382969956),(867,864771401797632064),(868,1134987379439861884),(870,2924853),(871,3449173),(872,3514709),(874,3383639),(875,3449175),(876,3514711),(878,963850593599782998),(879,32038674285319895036256262),(880,9298023808193998979227),(881,819735405523927094),(883,684627416702812184),(884,810728206269186100),(885,8744648511428230455449),(886,3416421),(887,9076798001592627814550),(889,36573843258872979106553885),(891,98966516703367),(893,657604719426961424),(894,4501491999925799870505),(896,1337628469936914480),(897,3481969),(898,1121499673590669445),(899,16712106216),(900,1153060604975915181),(901,104465886970006),(904,3121529),(905,13134550210374361784388),(908,2398346975800010866710),(909,7084373967159050666048),(911,11437274089915827929119),(912,9076843043636752343175),(915,1711436586065633372),(917,481942341512052772),(918,107598382910851808959569961),(921,129366426316487180167708692),(926,99516071157893),(927,126034354072493372836585513),(932,139104932782273),(933,4464580475936307413023),(936,74357940741665912989597844),(941,118209647943827),(947,981897982155816976),(948,1134992872366907445),(952,11363487112520941248532),(956,17181671631),(962,968374535467376775),(963,73752887527039391577047177),(967,210013029621791),(970,9335178535360133562525),(976,16443433110),(977,711649014467035166),(981,210013029621815),(984,1032535084037082625523725967380),(986,122060220211335),(988,25703686248),(989,1117012568181407864),(990,4612231011163213062175),(992,7268841412844082880644),(993,23112581838474135199458658971507564957068246040724),(994,9150409303414520447096),(995,1794263),(999,262472003526792244406432153644),(1001,210013029638203),(1002,1715907196317302832),(1004,1783483730447704105),(1010,1950157049103310870),(1014,139104060186781),(1020,11437373174605322534943),(1024,1387177408666705956),(1028,1121520566459089064),(1029,1044959371652948134),(1033,995382387389218844),(1036,999917325649100932),(1037,1044959371652948137),(1041,911161349451798596258078523420),(1045,562997785868541983),(1046,16040706225),(1047,119860794368133),(1048,98967322140813),(1049,4464580473187998277652),(1050,4464580475937247166496),(1052,1116972980930379896),(1054,4464580475937112719391),(1057,11363433064927097757716),(1061,626467786025566774630070681732),(1065,869299743725289634),(1067,76171329691790631067287748),(1069,11806208974138932191261),(1070,846776247090651269),(1071,210015110283326),(1072,1720443783440949279),(1073,210013029818430),(1074,5030488246287221396502569495789616),(1075,1103494072113733764),(1076,1121514518809403542),(1077,3166850113202627106908418604445470220431294481),(1078,3383607),(1079,3416445),(1080,66498963570875804693971084),(1081,1396183508611162134),(1082,14094708639879320035353),(1083,1396149973036736534),(1084,11437373172956055117855),(1085,3383679),(1086,563001634629001245),(1087,4612100397426023039007),(1088,689133764974657566),(1089,10330469431197724491784),(1090,37783433354957087375491120),(1091,11363464594523139842073),(1093,134702322122872),(1094,141303955292224),(1095,9187347844052095877277),(1096,14905446628855839596585),(1097,16980582569),(1098,136349643374679),(1099,869296994543542434),(1100,4612100397425888780319),(1101,1400648624526098452),(1102,1441187618913247257),(1103,17181909161),(1104,3416405),(1105,1108013066850328742),(1106,1391648023146627120),(1107,14430126230),(1108,210015110414430),(1109,16980582646),(1110,250088673756017736350750113809),(1111,1108003719927292054),(1112,210015110414398),(1113,1121522215726530728),(1114,1720442134173589559),(1115,1720443783441031223),(1116,794785917376331066018887893012),(1117,4612077867332318527519),(1118,2629943),(1119,104465887019174),(1120,1441187618577842208),(1121,1387138925356941332),(1122,136905640345652),(1123,136905573720233),(1124,14094708648675883016214),(1125,9150292209824074612856),(1126,139104663568436),(1127,1031424932129742981),(1128,140754200461495),(1129,1098981675319402643),(1130,16712106153),(1131,11437373174605322559519),(1132,1107989974219931795),(1133,4464580475937246937105),(1134,1153060609606459549),(1135,633901773675207329297907171490),(1136,262463237744585288282276012038),(1137,105015844151461),(1138,3416373),(1139,1711436586065338413),(1140,1026904286045216792),(1141,1071984267952054441),(1142,1139511323186667668),(1143,824254950418931862),(1144,4058707070319363227680),(1145,30527775292244086355132436),(1146,127554691555481),(1147,3449209),(1148,19647332235247982129446937),(1149,9002835366219214913669),(1150,1026919679208005684),(1151,139101174407337),(1152,4611978785392207069213),(1153,210013029883966),(1154,116010759012502),(1155,210013029646387),(1156,7010478902823754031246),(1157,529893349580474744332879044754),(1158,623995532835148849702751412388),(1160,126045754128802428943106068),(1161,11843233067774922489876),(1162,2287643992258964013076),(1163,968358042658701342),(1164,968374537145335958),(1165,118208439959606),(1166,1153060605781213341),(1167,3121461),(1168,1098981675319574661),(1169,1391681012522254396),(1170,4612100385331260874784),(1171,2398346975800010735636),(1172,84122707067025),(1173,208915598639164),(1174,10268885137),(1175,208915598770236),(1176,3121463),(1177,37782326356633689086378022),(1178,14899970253),(1179,1396151622304153638),(1180,25233924137),(1181,3121473),(1182,37783433354935644885319712),(1183,136905708339381),(1184,125906363728041),(1185,86321931550853),(1186,257511175503540295367743766536),(1187,8412679160296561352741),(1188,210019539722334),(1189,1139516821281816738),(1190,210564866080828),(1191,1387141674270367780),(1192,824248351939559476),(1193,1139531116677685405),(1194,9335151507164830122189),(1195,76473634987712128721838227),(1196,1396149973036736550),(1197,621519652608819464237596442765),(1198,89464348029142593159110694),(1199,10920927384338698674214),(1200,810733703222796349),(1201,1139511323186667653),(1202,208915598770268),(1203,1396151622304178214),(1204,1026920778988101686),(1205,19647332235247982129446932),(1206,134153036538019),(1207,1396151622304178198),(1208,115466435861710133235515441),(1209,7785255666367503343748),(1210,515045322516465974912608174214),(1211,98966516727829),(1212,118209782161556),(1213,1098981675453816996),(1214,7121258459652959781012),(1215,14094181770408085110894),(1216,9003042535651304448173),(1217,76171329691790631067025572),(1218,604172774658078561908974387348),(1219,9150409311110766297208),(1220,10920927390936103985190),(1221,1121493075581239449),(1222,26296424243129542303277076),(1223,1098977826827509908),(1224,1387137825643986969),(1225,1860038327513047062),(1226,1004404982089474194),(1227,9335097462319832473764),(1228,3481897),(1229,12282306710),(1230,563016480854868028),(1231,176480005619772),(1232,11437274089914821238809),(1233,1878069772278399068),(1234,1724947384947744860),(1235,1108003719927218271),(1236,981897982156128310),(1237,11342741639),(1238,229256563433501),(1239,1711436586065240109),(1240,1099004216314503332),(1241,11342651540),(1242,9150409318808220278904),(1243,26296534923593984560586772),(1244,19647332212727234408218646),(1245,120960709165215),(1246,120960709157063),(1247,136904567210150),(1248,1720442133703827487),(1249,9187334333253817720985),(1250,13134568226422339821604),(1251,6752319063033396625460),(1252,15200680133767079567401),(1253,113260906135695),(1254,604186074244114431924260602004),(1255,8043748802220791185540),(1256,108861383049285),(1257,968389931113570457),(1258,1044959372793684103),(1259,136903627645109),(1260,3121509),(1261,135254628819142),(1262,1044961022799421573),(1263,118210789040275),(1264,9150553435095270719608),(1265,19647258425752038611853334),(1266,125908511039623),(1267,1107994922022486151),(1268,16040648878),(1269,1071984270032429231),(1270,16712122612),(1271,4464580475936307404829),(1272,1098977826827346053),(1273,1720443782971187231),(1274,14631444615),(1275,14631444613),(1276,17181941965),(1277,17181573215),(1278,140751918465183),(1279,118209782243481),(1280,140752186957981),(1281,10537345157),(1282,1135024764445753439),(1283,210013365452862),(1284,10268885125),(1285,626471413061253001856599474333),(1286,16712122597),(1287,2040037),(1288,1139510222534189209),(1289,1153027620231045287),(1290,1387144422915194909),(1291,1108013066849476679),(1292,1108013066849689735),(1293,73753035317191151377784965),(1294,124807187701924),(1295,1071980970558144678),(1296,614085362506304513738913521784),(1297,563016480854884414),(1298,4612077864584009211933),(1299,4612172464367923232816),(1300,140750440882237),(1301,9445840957362778030255),(1302,981897982156111924),(1303,100617260548231),(1304,136905573802167),(1305,562997786539450397),(1306,1711436586065297437),(1307,1031423832416747653),(1308,1108016912255041711),(1309,1107986125795221654),(1310,104465887019183),(1311,104465887043734),(1312,127557308579975),(1313,963870386419851397),(1314,2097401),(1315,11806208974138462437407),(1316,999899734335545494),(1317,1153027619761283222),(1318,8117414159882394960005),(1319,864788446912512165),(1320,136902151168181),(1321,855784545857036423),(1322,17181671519),(1323,13577290084189959888937),(1324,115461492589203729861558334),(1325,309515538592784015738666221585),(1326,1720443782971269151),(1327,1720443782971244575),(1328,9150274191576469110904),(1329,1121499673590669476),(1330,2040052),(1331,1135026966690889852),(1332,138553096544380),(1333,42041784839208411259169566986148675729),(1334,1441187618913329184),(1335,139100368904339),(1336,14429659283),(1337,968373436358566035),(1338,968380035039142047),(1339,136354743525417),(1340,10921089541962830520356),(1341,115461677146725808306569278),(1342,981897982156210240),(1343,1396183508611162150),(1344,11437229051169969717255),(1345,936845490053587077),(1346,8154388734263583506456),(1347,16711688361),(1348,11437260579116744433689),(1349,14429708423),(1350,130857253134505),(1351,208915598712892),(1352,208915598712924),(1353,227057540644958),(1354,9150553421901131186296),(1355,9076766473646994022559),(1356,14899929298),(1357,1098981675453816980),(1358,869296994207998105),(1359,1387190602537803812),(1360,1139516820879220900),(1361,25636462686),(1362,981897982156013608),(1363,210013029670971),(1364,16711590057),(1365,108312969494662),(1366,37782953658532082238308398),(1367,604186074354943536044875022504),(1368,89464348029139843910148101),(1369,74356870862035935812698271),(1370,118210788769887),(1371,210014103388219),(1372,100615985504404),(1373,4464580474287509880854),(1374,981902380337037398),(1375,7564052382712138465420),(1376,74961592138865116760277112),(1377,118211594346631),(1378,5132068668962635871980456785469597),(1379,14905446628856040955950),(1380,9150553435095270621214),(1381,57728606202045296279789588),(1382,127557778931848),(1383,869294244891959444),(1384,4464580474287509905430),(1385,1715907196182986784),(1386,14899929238),(1387,9002857887516692086932),(1388,1044949476047986823),(1389,1044960471164190852),(1390,74357498213472275128451206),(1391,127557309087877),(1392,1044960471835836614),(1393,112713230590085),(1394,122060220588167),(1395,10268860552),(1396,134152566628500),(1397,8117490733720443977873),(1398,13134644787616005259300),(1399,16040730798),(1400,11437274089915626545177),(1401,936845489248256133),(1402,14020088513050138124341),(1403,981886983952621719),(1404,17181688015),(1405,17181565087),(1406,67102983763327300746215558),(1407,14094969864054427680815),(1408,1697908740726382630),(1409,10268868753),(1410,2072825),(1411,12147957893),(1412,1139516820744847508),(1413,16980582583),(1414,73752887527039391577088148),(1415,1914090321751965744),(1416,1108003719927292057),(1417,13135149190774271000644),(1418,9076798001593969991833),(1419,125355600846953),(1420,4464580466589988847624),(1421,86321931624581),(1422,11806208974137388687377),(1423,6678405983748827086872),(1424,87421443178631),(1425,10268868743),(1426,1108016365787955271),(1427,6198813158030546354216),(1428,1711436584656052277),(1429,1121531563119231174),(1430,1441187618913255455),(1431,16711983319),(1432,1396151622304153622),(1433,563005483121025065),(1434,14899871837),(1435,100616656568467),(1436,118211594469526),(1437,562985691240456221),(1438,9002898420463094104198),(1439,14094753691269427855407),(1440,92919269892229),(1441,11806208971389683367967),(1442,981897982155882520),(1443,999917328065290393),(1444,1441187618107940889),(1445,7674768869354344947848),(1446,210014908694575),(1447,14899970193),(1448,562985691710226461),(1449,100616656683144),(1450,1117015316825890936),(1451,9335097462319832473769),(1452,1031427680908943508),(1453,544759511306613043529272934533),(1454,8191295734861366812822),(1455,69218567184781239748165789),(1457,14765711567),(1458,130857454813399),(1459,7464553207370559846349260204933168),(1460,84122707067015),(1461,12618469214426065682454),(1462,92919001432212),(1463,1031438677165801605),(1464,140752388219025),(1466,118211594346649),(1467,89464347790445215167488017),(1468,8117414155484080029829),(1469,136905708339427),(1470,2039989),(1471,1387141674270367764),(1472,11363487112521276694548),(1473,1396146124410314774),(1474,127556503273607),(1475,104465887019177),(1476,100615985504392),(1477,27649843304),(1478,7932955736241568268438),(1479,1441187618913443888),(1480,869295345544487036),(1481,8191210140077483270291),(1482,120960239394975),(1483,2040001),(1484,14429659271),(1485,54407528636407517608443956),(1486,140754200477877),(1487,4464580475936307404817),(1488,936857587298803845),(1489,1108007568822427798),(1490,14429634707),(1491,15089914069593136472110),(1492,990895282651873413),(1493,1108020211259728038),(1494,9187302805306371940415),(1495,9076766473646994022553),(1496,9150301217023463555192),(1497,1044949476048052369),(1498,8449478080004202184840),(1499,135802303979684),(1500,11363649245956354228265),(1501,37783433323410447493726256),(1502,9003074083391570214949),(1503,25234841721),(1504,1657384043479957551),(1505,125355668185223),(1506,9335097462319832539309),(1507,17613609726801645310645872814238875652),(1508,1441187619047702569),(1509,6936791010669057196179),(1510,1711436585125765173),(1511,1441187619047702573),(1512,11806208975238779363357),(1513,1819512527936544812),(1514,9150409306713055330424),(1515,9076843043636819378342),(1516,1117014217448464504),(1517,9187302791561939550332),(1518,16040648895),(1519,1117012568382251128),(1523,121509860581523),(1524,4612140932573126123551),(1526,6641535015798703177780),(1527,1657384043480096815),(1528,129757741392005),(1530,1117012568382750840),(1531,74961850249144418616664184),(1532,1112516666678870180),(1533,74356280534697629862477956),(1534,309517049787010571166598676524),(1535,9150409317707030757496),(1537,1400655221797306397),(1538,1139547059999326328),(1539,1153060609472061560),(1540,104466155495590),(1541,633901773675207330947912835234),(1542,8560158547195238596744),(1543,756688308402987032),(1544,810740300024455220),(1545,134155787903109),(1547,9445602261084432228505),(1548,1108013066849992870),(1549,1117012568382734456),(1550,1139532215585603648),(1551,15532626910815719817224),(1552,1116976830026424440),(1553,5030428807029013059980451964690452),(1554,616563055088147466593440882718),(1555,62871226944396526168932488),(1557,2150098845719558045365482201071620)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf543dd81511071 0x27740798955079e 0xd6c426852f09ea 0x17a42f582df03d6) (w 0x1bb445a89070b12 0x1acc35a886d10f6 0xe4c2b785710ae6 0x40c08481a511e2)) (q (w 0x20543c8875306c6 0x21444da818904a2 0xe242478773106e 0x1642df847b01ea) (w 0xe7e58287ef051e 0xbc407080e9130d 0x205415b85cb0ea2 0x16fc1cf87ad020e))) (q (q (w 0x1dcc3eb80f500b2 0x27c202ccb05091e 0x16640a4439f856e 0x13a45aa80850ad2) (w 0x522042c4bf022a 0x1eec2f6814b0d4a 0x12fc042845908aa 0x12fc042cb7903ce)) (q (w 0x11b4187831f0f22 0x1fbc27b828f0712 0x5263b981151006 0xc7c3a981a511e5) (w 0x30140ca8791012e 0x2120f3c4e1097e 0x5a40c74085822a 0x13c290813504fa)))) (q (q (q (w 0x266423e82190792 0x1a4c34c85b10daa 0xcfc16785ef0402 0x13dc3eb8085061e) (w 0x1fbc40181c50a4e 0xbd20b4c5cb022a 0xf240f58ae317fe 0x11f44af86f716aa)) (q (w 0x1b544cc8929169e 0x69434986990ea6 0x1e4418f88f3059e 0xe2423185cb02d2) (w 0x301c0f381c5051e 0x200c2478773022a 0x5241ac8b050fde 0x2c1402c848f180e))) (q (q (w 0xa9c3e2818a8293 0x1e440cf84bf0ea6 0x244c187831f0726 0x5243d6836908da) (w 0x123c3b98479102a 0x1fbc40181c5051e 0x1a4c1654149960a 0x1640a482ad1326)) (q (w 0x2c143f78803038a 0x79c56587908293 0x1fbc0e2828f097e 0xc7c042879082d3) (w 0x200c27b8389061e 0x186c5878698810b 0x113404284df059e 0xa3c08a816909d2))))) (q (q (q (q (w 0x1fbc40181c50a4e 0x21626687ad098a 0x2054156889b12dd 0x13343d68c07010a) (w 0x1dcc40181c50292 0x16458287ef091e 0xd42c4835a810b 0x27043c78141028a)) (q (w 0x1bb40c1818508fa 0x1ad433286d510f6 0xe4c2b885730d66 0x664266836911e2) (w 0x19544da87910f5a 0x1dcc41b885108c6 0x1fbc1478059091e 0x274201ac085160a))) (q (q (w 0x5063a9847700e2 0x1d4a0a2c1a502c2 0x39c3d68a6b033e 0x5143c884bf0312) (w 0xe341c983c9061e 0x190435986cb08fa 0x123c3b984631326 0x13dc3f7828f00b2)) (q (w 0x20541b180850b7e 0x105a0a4cb05006a 0x155c1dc807908a2 0xe4c0f686b50f9e) (w 0x1d4c02781a5128a 0x20dc4288251026a 0x1fbc293828f0712 0x1eb426384cb06c6)))) (q (q (q (w 0x1e441898323099a 0xb643f286d280f3 0xfb41db802f08ee 0x6f460f416980d6) (w 0x13c1c682d90d6e 0x20e409a80790576 0x28841e781691762 0x182c2728c050136)) (q (w 0xa3c02c84630946 0x20541b185bf0a4e 0x301c26287ef006a 0x52426687ad0312) (w 0x2c14042848f0ee6 0x7b4159855680f3 0x1c0c17282e114ae 0xe4c35986b910da))) (q (q (w 0x13a43a9844d034a 0x6243c88079169e 0x133426584c70f5a 0x20541b18149098a) (w 0x20dc2938085006a 0xa3c02c848f0ee6 0x7ca01acb050fde 0xa3c3b98c07022a)) (q (w 0x1f1203cc8030fde 0x13d4297825f004e 0x1e4425f8613004f 0xda4236830f063e) (w 0x1dcc23c80790f5a 0x16f43f7828f091e 0x2c144018035109a 0x52c2048ac480f3)))))) (q (q (q (q (q (w 0x116422a87bb0bda 0x2163eb84bf09d2 0x14bc2ec86070a15 0xa3c26f81bd09ea) (w 0x200c18f85bd0fde 0x454042879102ce 0x131426687ad180e 0x123c3b9847900f2)) (q (w 0x1e65828035109a 0x20e40ba80c10f85 0x3cc42580471196 0xf242b784f50a5e) (w 0x216501847d0c46 0x2ec413c8a610275 0x21426284cd0f5a 0x1b6439a84bf1406))) (q (q (w 0xc7c35386a90f22 0xd8c24e896f061e 0x118c4018079102a 0xa3c02c848f0ee6) (w 0x2c1401a884d0fde 0xe4c1e4814480f3 0x1acc365847d071a 0x1e441b189930c82)) (q (w 0x118c4da8189102a 0x516582848f0ee6 0x13d42978b2508f9 0x15bc35986d50b96) (w 0x1e440cc88f10726 0x282a0a4c3690caa 0x265403f8503046e 0x4d41f683f30182)))) (q (q (q (w 0x117c5a7817502f2 0x1d4c25f80e700e2 0xc3c0cc819f0f22 0x11f41c683930792) (w 0x20544c986410d66 0x5143d683690292 0x123c3b987d708c6 0x18e20a2c5bd160a)) (q (w 0x11dc3e7868b0776 0x228417281ef03da 0x2d435986b510da 0x1ac0d288390726) (w 0x118c12881350ea6 0xa3c1c4883710a2 0x26d440a83630fde 0xc4c19184cd0f5a))) (q (q (w 0x7844e641498f22 0x28840a48bb10786 0x128c3038c050136 0x62460384c50b7a) (w 0x123c3b984cd0f5a 0x1f3a04dc30f160a 0x295c0f6820f0152 0x1944381855305ca)) (q (w 0x1acc35c861710da 0x6943dd83930bda 0x1d4c226845908aa 0xc4c04d8b4f09d2) (w 0x20dc428830f0646 0x13142de87ef051e 0x20541b181890f22 0x1dcc26687ad136a))))) (q (q (q (q (w 0x101a04dcb05091e 0xf5412887bb02a2 0x25540798bb1079e 0x13d4297856f13ba) (w 0xb840f5858d0c3e 0x1acc436887b05ca 0x20541b1809b071a 0x13343d689b50312)) (q (w 0x21342de8079028a 0xe2402c828f006a 0x1fbc24787730fae 0x244433c4035960a) (w 0x6c41f640598cf6 0x71402c4079827a 0x19a4472873280b3 0x1a5c125409b8cce))) (q (q (w 0x210c194855900ee 0x23203bc1c50522 0x3d43c880770136 0x14c09e813b1196) (w 0x214402c8219009e 0x7142938291106e 0x11f40c0863880a7 0x22b4346868b002e)) (q (w 0x1f1433286d50172 0x1a4c0cb807701ea 0x252c16787911496 0xdcc1ce830f0696) (w 0x714029835906da 0x1fbc41b885108c6 0x18a460387ad099a 0x1f5c14b875302d6)))) (q (q (q (w 0x123c3b98035104a 0x1f0409d4053960a 0x265c28883e70786 0x238c2b286110b52) (w 0xe8c1ce837510a6 0x16c451540598b7a 0x14bc28740778b46 0xf0c09e802b00ee)) (q (w 0x252c52587c500d6 0x14c42685bd00b2 0x209431487730fae 0x14e582848f006a) (w 0x1e440ae808d0281 0xf2442685bd0c26 0x11f40e281bf0386 0x228433486d90596))) (q (q (w 0xc3c35086a711ca 0xdc4083898d10f2 0x118c0298815055a 0x1fbc3b9883710a2) (w 0x18a460387ad099a 0x2c142478035104a 0x4ec0c684ec80a7 0x237c030845f02de)) (q (w 0x38413688390546 0xb6c5838709073a 0x200c46686ad068a 0xd4412862900a6) (w 0x2c1424787730fae 0xc7c3098790806b 0x22e41c74053861e 0x3c40158b5280ef))))))) (q (q (q (q (q (q (w 0x5ac09e8ae71196 0x285c311408d80ea 0x11f429b85970b36 0x1aa432080530e6a) (w 0xdc4266896f136e 0x26e60387ad020e 0x1fb448e82990ad5 0x2b9c1d58a4301e2)) (q (w 0x205404d8825027a 0x118c23c89f9011a 0x200c3b9803500ea 0x2c142478c0709ee) (w 0x20c60d83f48137 0x5d45d880290296 0x20e03a8b6d02f2 0x14dc0418bc31195))) (q (q (w 0x2b6c5218b6c8153 0x190423e83c908fe 0x11e43d684cd020e 0x2e640a807508c6) (w 0xc7c3c884bf0151 0xa41e340a9861e 0xfd4014c0b30846 0x9fc149875308be)) (q (w 0x1d405c80a9093a 0x20541b1848f0ee6 0x23458280350a6e 0x13dc04d8629104a) (w 0x200c01a848f0ee6 0x2fdc1d5408d960a 0x301c0298c228137 0x2ec40fb88ca80a7)))) (q (q (q (w 0x101a041c0750106 0x3cc3dd81ff08d6 0x17842b7845509c6 0xf244e0862307e6) (w 0x1904354847d0e6a 0x1eb426681070ff2 0x304c27a89550106 0x14f42de80750fae)) (q (w 0x12fc04d881506c6 0x118c187831f0f22 0x26c40a8053055a 0x21342de8773006a) (w 0x2c142478803011a 0x22c12b822280a7 0x3d41e183bf0466 0xfcc059809103d6))) (q (q (w 0x2c44b3896f07ea 0x1a4c3a9886d08be 0xb243d6827f0526 0x1f5c02989b7093a) (w 0x2054156853d00ea 0xd4046884d0136 0x2c14401848f0ee6 0x2b9c48583aa80a7)) (q (w 0x209419c8403027a 0x1f5c23c809b00a6 0x123c3b9803500ea 0x2c14046884d0b7a) (w 0x123c4d9877280a7 0xfbc58280350107 0x1f5c24787730572 0xd4162829b0a46))))) (q (q (q (q (w 0xe4a01ac053160a 0x116c523405382be 0xa4439f88250d6a 0x1d4c53b830f0696) (w 0x301c22f87ad0c4e 0x23625f884d09de 0x1bb443d8a0709fd 0x23c2048c67b0cf2)) (q (w 0x18cc0cf86870ae6 0x262410c80330c5e 0x1a7c188831d0122 0xa3c0e284cd06d2) (w 0x26e5d881368123 0x2443d680a99406 0x234314882514ee 0x3743c8877308e6))) (q (q (w 0x200c06d80d701a2 0x20dc42880350196 0x236582884d0fde 0x16540bc895b0f29) (w 0x32c1a884bf0b7e 0x792048c08d006a 0xadc16b898f073e 0x13ea05cc5bf102a)) (q (w 0x1e3c2c485e90aae 0x15cc43d86ed0c42 0x23c435986b50ae2 0xa3c26683690726) (w 0x18dc412819914ee 0x20dc2398c070f5a 0x1e44046884d0fde 0x50601a8b050122)))) (q (q (q (w 0x17ac2b8857306b5 0x188c08485890bd2 0x21ec1b189930c42 0x7bc0f6835a828b) (w 0xb8417285910566 0x51423d84cb098e 0x1acc35a886d0dda 0xa3c067836300a6)) (q (w 0x50431488250172 0x234048879101aa 0x214401a80cb109a 0x23658287ef106e) (w 0x301a048cb051129 0x14bc4f540b9960a 0x67c43288f10ade 0x1d4c4128369051e))) (q (q (w 0x117c262830f0696 0xe0c27784eb0c26 0x200c06d8791097e 0x1fbc3eb80350196) (w 0x1eb4048808d0b7a 0x1c2a067cb050172 0xadc3e289eb130a 0x1fe42f0881511ba)) (q (w 0x241c4e08bc513ba 0x21b443d84f50a5e 0x23c41c9856f0d66 0xe2422d8369051e) (w 0x20920a0c4cd0b7a 0x1eb406781411612 0xd406580910172 0x23458287ef0fae)))))) (q (q (q (q (q (w 0x14bc1a980268123 0x212013c5bd09ea 0x21e418786410d46 0x9c40a8865020e) (w 0x2a43d684cd06d2 0x35c3c88773097e 0x32c231880301b6 0x2094147808d006a)) (q (w 0x2c1404887ef0c52 0x3cc04e8206804f 0x115422483cf0896 0x2da441c81510026) (w 0x25545d88b551252 0x16f427a852f13ba 0x18f2042c0cb136a 0x141456b409d8b96))) (q (q (w 0x4d41f983ed15ee 0x117c5a780710936 0xe4c1e4819f0ea6 0x264c32086b308fa) (w 0xd4440a8175020e 0x13342de84bf0caa 0x272054c7ad06d2 0x1fe44ee88150f8a)) (q (w 0x21ec48384f50a5e 0x1e4402986b310da 0x1eb426683690152 0x9c2478773010a) (w 0x2443148825051e 0x2c143f7808d0b7a 0x9e01a80cb08c6 0x32c01380831126)))) (q (q (q (w 0x13542754027806a 0x11545ca4035896a 0x21624680268107 0x2e6a046c27b1281) (w 0x3d44b740918226 0x2a647287b0813b 0x1a2a05cc58d1699 0x6dc17840cf8c9e)) (q (w 0x20bc05641418372 0x6520a2c14b030e 0xe8a04bc4db012e 0x8fa0a4c39d1816) (w 0xc3c44e415d84da 0xed41d8881a82bf 0x2360468a8c82cf 0x1a2a0a2c07d0289))) (q (q (w 0x1a2a0b4c3130646 0x1da0c0c3170652 0xe2c5b3418386d2 0xabc1644185861e) (w 0x6265eb89be830f 0x62e18e828b0939 0x2bc20c6c46b0025 0x7b44ac418f855a)) (q (w 0xa4c3a041e786de 0x43c59b41f3851e 0x4260848a8083ef 0x60406680d90c71) (w 0x83e4528bb88303 0x8ce2d285b305d9 0x92e1168231070d 0x139a128c3b70e59))))) (q (q (q (q (w 0x25b43db425788aa 0x9e629783f484bf 0xa92081c1030471 0x106428442398a7a) (w 0xdd460442a5883a 0x149440f42b9981a 0xb6e4fa843c8597 0xc4e1fa803f07d5)) (q (w 0x264a194c31f17a1 0x153a1a5c4cd020e 0xd9c1c643538522 0xe0e210861686b7) (w 0x14721a4c9030691 0x24f21c3c3d10a6e 0x1c442e8438b8642 0x2400986c0873f))) (q (q (w 0x1e1436043bb801e 0x11a408e8a090276 0xf1e408811d114e 0x1dba1f3c49110a1) (w 0x2b7c36043ef8922 0x14cc57283cd0c96 0x100e248885108aa 0x1dba204c59d0901)) (q (w 0x204442083c70806 0x1c1419087fe8807 0x67449e4417861e 0x15242a1841706d2) (w 0x28c4410441990aa 0x167409487a90832 0x17341e884810906 0x106457286c08833)))) (q (q (q (w 0xf1c3b783e70c96 0xeea20cc8111082 0xfba224c4b50976 0xeea1f7c841078e) (w 0xeee2d584670c1e 0x17541dd83e10901 0x214431285b709ce 0x100c20c844907de)) (q (w 0xeee42088110b9a 0xf86248849f10a1 0x26b43f5888f0f19 0x2a8c395872f038a) (w 0xfbe3e88a510ffe 0xe2a201c5bb11a1 0xfba1c5c19d06d2 0x17742dc88490a46))) (q (q (w 0x1ffc1c5882111a2 0x21542a485430806 0xea4360438b87c2 0x1e3415b85bb11a6) (w 0xc3c19384170ffe 0x1aec437889d15ea 0xa3c39a872f0fd6 0x6741b488f10c46)) (q (w 0x15242a1862b1042 0xf8442a838b0a8a 0x1ea43b783e70ede 0xf1c1dd84c509b2) (w 0xbba1c5c8111082 0x7b45e343bb8252 0xf860a18684878f 0x1ca430f857b15e9)))))))) (q (q (q (q (q (q (q (w 0x1274349864710f6 0xf9e2f182ad0592 0xfbe26d8b5d09d1 0xbd2201c1990c7d) (w 0x149c2c04417823a 0x12c10344198aaa 0x17f2025c5190a2e 0x36c25782c9123e)) (q (w 0x9cc5094449865a 0x165c2d1885684e7 0x11ae25a84ea88b7 0x1d62239c4910ec1) (w 0x300c4b7447b8922 0x87223fc815055a 0x33c03d421d834a 0x33e269846a80f7))) (q (q (w 0x2143fd446b8c52 0x137e2cb8baa8937 0x2112013c0271089 0x1386585876b0922) (w 0x932273c0850f91 0x15c42ab883f0a5e 0x1e3c2c285870ae6 0x13bc26287a5089a)) (q (w 0x12d424a84eb006a 0xe843f382911052 0x1f2414b874d0c52 0x1c5443d870308d6) (w 0x1f9c29585d10e1a 0x11ac3e486290742 0xd45858844806b 0xe7201ac08508d6)))) (q (q (q (w 0x2a841a281dd10a6 0x11ae1e68480849b 0x138212bc4d704ad 0x135c23544e1810a) (w 0x252c131886a88d7 0x135c57c44ff861e 0x1d243148c050a07 0x27e43dd450589c2)) (q (w 0x18a401a850504ae 0xeca12bc4e10e92 0x11ac572864b15be 0x135c2e68455079a) (w 0x95e24882568a0b 0x2d12284c62913f1 0x138412b85090a06 0x13fa12bc0350c52))) (q (q (w 0x1e94216819701b6 0x2af43c487fb0e9a 0x252c60b8a4b023a 0x8c01a829700b2) (w 0x95c31489f90262 0x2141c584bf0946 0x27fc3e4442d85ba 0x95c042842d09c3)) (q (w 0x4742e88844885b 0x18a402c894b1496 0x138404282571616 0x214216865f11ee) (w 0x2e44126405984ae 0x16631485f300b2 0x1c5c03c868114f1 0xa4427685d1087e))))) (q (q (q (q (w 0x1fec3a68455128e 0x1e63f38845157a 0x4dc504801301e1 0x1e2216c11d0a06) (w 0x2c2c14b89f9010a 0xd44fc84bf085a 0x95c31480590c6e 0x16431b842d09ce)) (q (w 0x95c31489f9006a 0x14a441f4059897e 0x10b404287e7108a 0x27e458580350c6e) (w 0x16425f82570c52 0x1f9c295884480f3 0x93421642979616 0x1e4042829713fe))) (q (q (w 0x18a44fc803500b2 0x3c202cc4bf04ae 0xe8447f8ae7000e 0x12fc02c80751366) (w 0x2eba02cc2570c52 0x21455e80798b9a 0x4c00483b10766 0x27e402c87790816)) (q (w 0x95c01a862902d6 0x1660428abc806b 0x172424085af0a41 0x95e2d78480849b) (w 0x102214bc4d716e1 0xa5410f43a18b2e 0x15bc126440980ea 0x241c2c284c5085b)))) (q (q (q (w 0xdc43b382e10522 0x3d448b844d08be 0xebc4e7813b07da 0x102c0098009001e) (w 0x19b40e28a2c887f 0x172456e852f0c6e 0x1c43b382910432 0x21ec381843f009e)) (q (w 0x1c3438a86a90d02 0x2a9429585d10e2e 0xed44e782730812 0x4c20580351352) (w 0x27e43dd8009001e 0x18a41bb8503019e 0x273c1038a1e84e7 0x3c0098035076a))) (q (q (w 0x140c4fc840b0012 0x1fb2204c629019e 0x23fc14c80f10dd6 0x252c1d184091366) (w 0x102c1d789cf0aee 0x27e4004800f0026 0xe8e3148503019e 0x23fc14a891d01e1)) (q (w 0xe72078c6291366 0x78c356834511c6 0x8b411b827301e2 0x33c00480130746) (w 0x3c631489f90a06 0x121c3d180f51705 0x136409642739622 0x102624886e68747)))))) (q (q (q (q (q (w 0xe8c243443f81e2 0x1eec2e283a38902 0x3c401a8401087e 0x138631480cf139e) (w 0x3a273c4910ec5 0x33c27084ff8a06 0x140c20544e18c52 0x138427f83b28a23)) (q (w 0x27e431480cf0a22 0x33c00980090c52 0x48c1d740cf8c52 0x225c1c244e18256) (w 0xbac178826d057a 0x1446038874289ff 0x29ea163c32b058d 0x19822a7c5a10b56))) (q (q (w 0x161c109840f048e 0x12c414783308acb 0xa262b282890cc2 0x11a415f81230191) (w 0x169c2d984808663 0xec41d984808acb 0xd8c2f18bba8ad3 0x16ae042880c8ad7)) (q (w 0x15822d6c48d1039 0x28fa2b0c68d0df2 0x14b428745b7822a 0x1766190838c8bab) (w 0x59a2f7c4df11a1 0x7f411286bd00d2 0x2ef416745fd83ee 0x6dc0dd851c8c03)))) (q (q (q (w 0x180e3e485c907a2 0x287a205c4b70815 0xd5a302c1bb036e 0x6d40dc822f0b76) (w 0x14d430143578476 0x2cbc3628b330f66 0x11e400680070022 0x2c143ed83570dd2)) (q (w 0x3400380110d8e 0x16e429689828c0f 0x8bc2f98b330f9a 0xd5a305c1bb036a) (w 0xd5e30387c9010a 0x622307c53511e9 0x2143ed41898a5a 0x1ba430786c30c16))) (q (q (w 0x1f5c30387c906ae 0x1c00886c70eba 0xd8c3714357801a 0x441ac84170c0f) (w 0x105e00680070372 0x187a205c4bd0815 0x1342305c5e30f72 0x6dc20b45df8bbe)) (q (w 0xa3c3218418882f 0x14bc29b86c50d86 0x106600680070022 0x1064307c48d0c05) (w 0x1064291860e8833 0x3400380110d8e 0x1c20b86dc8833 0x1b8a20bc00d0022))))) (q (q (q (q (w 0x474354887b1192 0x120c38b870d01ea 0x105c2bb84450ba2 0x180c2e483d10a46) (w 0x10643ed80850dba 0x4436382350ade 0x181220bc00d000e 0xa3c2b5441987a2)) (q (w 0x106424687c88c07 0xd5e3ae8357082e 0x24d220bc3c91765 0x3740004605897a) (w 0x8f2308c2ad01a2 0x110c0ca423d81a2 0xd142df825e8887 0x2acc3cb425f8f6e))) (q (q (w 0x441b183690dc6 0x6dc00680070372 0xdac55b41b986b2 0x2a7423a86c28c27) (w 0x8ec3ae822f06ae 0x8be008800d000e 0x259211dc52f0c1d 0x622307c70f10de)) (q (w 0x6dc60c41898b86 0x189e2e182350376 0x189a20dc41b09d5 0x124441c46278a66) (w 0xd5c31ac6270c5f 0x1c008800d0712 0x18dc12f87be8c6f 0x3431a425f858a)))) (q (q (q (w 0x15da31bc0070022 0x190e11a841916c6 0x190c26183f90aed 0x97c11a84190f8e) (w 0x1066246883884bf 0x3400880070c4e 0x190c12f86dc8c87 0x97e008800d000e)) (q (w 0x193614981a70729 0xe1a327c3711511 0x6dc29587b30b92 0x1c31388390376) (w 0x2b3a0dbc00d0022 0x6d43ae835701ce 0x2e3a0dac25f0c6e 0x6ee2f1836312e2))) (q (q (w 0x97e15683711575 0x1f6c11d822f0d89 0x6d4374875d01e2 0x189c41c86430dba) (w 0x18d40068011000e 0x8be0068011000e 0x1e5c37181291235 0x1aec190889d0376)) (q (w 0x21ec387886f0e2e 0x6dc36385d10e1a 0x6d437486430dba 0x189c41c822f06ae) (w 0x8ee0068011000e 0x117c0398b6312e9 0x1dec37d87b3097e 0xca446d827f051e))))))) (q (q (q (q (q (q (w 0x5ec0ce83ff06d2 0x174438b86bb046a 0x190c36e81b70d8e 0x8bc1ab81b50dd2) (w 0x4400386271072 0x8d611d87db001a 0x117c3bd84bf1375 0xe3c37d831f0c6b)) (q (w 0x174438b86bb0a82 0x190c36e81b70d8e 0x8bc1ab81b50dd2 0x4400386271072) (w 0x1e5c11d87db001a 0x173437141b5846a 0x1c00883630372 0x68c31a41b9801a))) (q (q (w 0x6e42a081b50df6 0x8ec3ed82350f2e 0x6dc11786c706ae 0x189c41c86430dba) (w 0x1e0088007001a 0x1202006c45f1375 0x7ac29041b58b8a 0x1e8c25f800c836f)) (q (w 0x68c0ce86fb0bce 0xfec2008407034e 0x45c1be41b9800e 0x8d625f8b4e845f) (w 0x1744291845f07d5 0x1eea11dc9930e1a 0x474371823b093e 0x10041d8840701ea)))) (q (q (q (w 0x131400383af07f6 0x179c37d82351672 0x8bc3d18199033e 0xec420381b9168a) (w 0x1c1d983fb0802 0x8d62e484808373 0x1c1bec3b30762 0x1ba40738b028a83)) (q (w 0x22dc39a86a912de 0x121c07a811d0dc6 0x2d142f386fb0b92 0x1e8c0ce8199033e) (w 0x1b242a084c509b2 0x10041d884070372 0x6e600383b307f6 0xfc22a0c5cd0c0d))) (q (q (w 0x156c2fa460780e6 0x23c42b78b2a8c4f 0x1c1d883b5051e 0x1b0c29a81668c6b) (w 0xda40da84c50c6a 0x1c1d983b10f46 0xec454b85c50372 0x59e2e280070766)) (q (w 0x23c4324856f036d 0x1acc00383b1076a 0x15a20dbc3630726 0xa3c0db8635898a) (w 0x1b8c2e281b9000e 0x1c31a463782ce 0x14fc30346358b8a 0x18d40db82930df6))))) (q (q (q (q (w 0x59c37186370d86 0x1c1d883af0b8a 0x4c41d141678372 0x59e0b3862e836f) (w 0xe4c149823b0df5 0xec41d789930d66 0x179a11dc1b9000e 0xc8419386e901ce)) (q (w 0x1bc455813d0d92 0xa4c14786fb0d86 0x264c359838f0726 0x1c1fd8401080e) (w 0x474371823b0f76 0xecc1d8848701ea 0xfec0b38b450372 0x131400384070802))) (q (q (w 0x6e6003837d0b92 0x15041b48881090d 0x101c0b38b450372 0xecc1fd84010762) (w 0x1b8a0b3c479000e 0x11e408e888106e2 0xdc411787a28373 0xec424385cd0dc6)) (q (w 0x6e60dc80070766 0x8ee2e288390812 0x1e8a1bec43f0d91 0x15da1d1c48b09b2) (w 0x102628e851704ee 0x6e437383b3036d 0x6de00383b10476 0xabc3ec805100a9)))) (q (q (q (w 0x19c44ae82150562 0x12941444055838a 0x1554393808f03be 0xdcc21f86c90bc6) (w 0x1ba453a87a306da 0x59c53e83a50d82 0x1a040f583fb080e 0x1c0c387886f0e2e)) (q (w 0x7f436185d10e2a 0x14bc3628523036e 0xec4200823b0812 0x85641c83b5000e) (w 0x191c10a80d700a9 0x20e42e887170d02 0x6e437383a50d82 0x102429786c50a46))) (q (q (w 0x1c1d884010476 0x7f436181eb076a 0x8ec2048533036e 0xed400383b10802) (w 0x29f431585ee80ab 0xd641fd840702ce 0x6e6003840100aa 0x120426288a906f9)) (q (w 0x20e42e8870d10f6 0x59c53e83b30372 0x15bc29183fb080e 0x8ec20480550a42) (w 0xed400383b10802 0x2e5c53e4055836e 0xfec203840102ce 0x149451141b7800e)))))) (q (q (q (q (q (w 0x17041d086c5098a 0x6dc41c80550762 0x215c33641b9800e 0x8d210ac5230a4a) (w 0x6e410a8a23098a 0xecc1d883af076a 0x1c1fd84070802 0x1b240db883900aa)) (q (w 0x8542e0866c8373 0x10fc53e42158a4a 0xfec203840102ce 0x6e40db8839000e) (w 0xed429184088373 0x172400384010762 0x3d454483a2846b 0xab413982e10dce))) (q (q (w 0x288c26284808477 0x8ec37180350d92 0x59c53e83b30762 0x1c1fd84070802) (w 0x1c5c35485c900aa 0x8d42e881b90dd2 0x2b7202ac1b71072 0x14e422d41678a66)) (q (w 0x1b1c599866d141a 0x10041d78407172e 0x6de2f9800707f6 0x100402a848d1579) (w 0x6e6003840707f6 0x8d629c85b910ad 0x101c0dc81b70f75 0x6de00383fb0802)))) (q (q (q (w 0x1b2211dc48f0dcd 0x1540db827380b2 0x1c20383fb0802 0xa2630785d0836f) (w 0x8ee1f880750475 0x1b0c0dc87bb0a7e 0x2af41d883af036e 0xfec200840700aa)) (q (w 0xebc11d41b7800e 0x14fc02a8abd0762 0x1c1fd8401080e 0x21410a829a8477) (w 0xebc1da823b1072 0x10042038055157a 0x6dc374800707f6 0xb742e18166842b))) (q (q (w 0x6e43dd82150762 0x1c1fd8401080e 0xd1c2da4167876a 0x59c37185c7056e) (w 0xed40dc87bb046a 0x100420383b3075e 0x6dc374800707f6 0x15413985f3042a)) (q (w 0x1c1fd8401080e 0x59c2dd841882cf 0xfec2008055157a 0x6dc3748007080e) (w 0xcbc57f866080ab 0x59e25884a90636 0x22a20dbc19f1175 0xe0a0dcc42f0ae2))))) (q (q (q (q (w 0x8562cd85a9083e 0x25940ef8167011d 0x1c3c43785550bc6 0x1c54381870d10f6) (w 0x38407486dc82cf 0x43c08c86dc846b 0x19402d86dc8477 0x17c03486dc84e7)) (q (w 0x17ec49d8a6c8537 0x2b82158c3270346 0x176218dc533079e 0x1114240432f851e) (w 0x11aa1a3c5c90a2e 0x9f42bb437d8b92 0xe0e27a880a84fb 0x30605d80c102e1))) (q (q (w 0x5e21d1c49902b1 0xe520b9c1730dc2 0x2e8a1d2c327034a 0x13d42ea43af89a6) (w 0x116412c43fb8b72 0x9661e18bf107ea 0x11b2203c06b04f1 0x10663c9876901b6)) (q (w 0x220aac19f02a9 0x11220fc9cf079a 0x2d5c1c386e912ae 0x13d460989d50b92) (w 0x148c47e8c110b7a 0xfe421d831a808b 0x1e6a1c3cb2b0812 0x29743f983591386)))) (q (q (q (w 0x10be2f188b50c42 0x10fe4b0894d116d 0xdde40283770935 0xff61fe84bd16b5) (w 0x3940bc801d0279 0x28b4226831a888b 0x128c25e84b7144e 0x15541878961088a)) (q (w 0x1ff4293828f118a 0x29743cd4445941e 0x47408a887b0ff6 0x15ac2fb87f30e3a) (w 0x1ff42aa828f088a 0x111646285e3141e 0xe4422f81a50e85 0x1dfc016836307ea))) (q (q (w 0x45450189b30fe6 0x116e0348a5d0f36 0xe440cc8b410efd 0x4743cd87f306c2) (w 0x1edc22d87fb02ae 0x8a4015813c8723 0xe4222dc06904fe 0x1ca438e86bb10f6)) (q (w 0x116c2f185550bee 0xe445a089608723 0x283c3fe84450fba 0x1c1c462869b0fea) (w 0x39409a43919412 0x20143128376888b 0x25840cc85f086ef 0x12061b485f088b7))))))))) (q (q (q (q (q (q (q (q (w 0x122e2f189a510c1 0x277a1c8c5330721 0x4ec3c286e907ca 0x116a1f2c391138e) (w 0xf9434d87f506d2 0x1fcc3bf84d90f36 0x25844a6842e87cb 0x1a6c2ed87f50b3e)) (q (w 0x1fec3f985c7098a 0x1fd21f2c53307ca 0xf9421f842f972e 0x18ac3fa43e5898a) (w 0x21ec2628a45116a 0x1ff42f187270e3a 0x5ac374443f941e 0x1fcc4e3813701be))) (q (q (w 0xe441f2843f08b7 0x10fe1c8845a87cb 0x10fc22dc4af0efd 0x116c1f2443f87ca) (w 0xc541928bfc88b7 0x109c2b584998ae2 0x12a62938363051e 0x10ba258c57117f9)) (q (w 0x178c29386fd0952 0x13141f2843f0aaa 0x1fdc3ff8a0f0ffa 0x1d421c8bec87cb) (w 0x283c22d83e50fba 0x10be14681b687cb 0x1ba21f2c3e506ed 0x206421fc11b0222)))) (q (q (q (w 0x118c5b5445b8f6e 0x14cc22a859b0812 0x128c27485c314ca 0x1334398848b0dae) (w 0x2443f9879b13e6 0x116c3fd80f5138e 0xf945228625100a 0x24650787fd0722)) (q (w 0x1aec3a181f30749 0x23c394892d0756 0x1ba41e5877f12c2 0x14cc2cd838707aa) (w 0x20142f1809114ca 0x291431587f50c4a 0x170c50787fd0722 0xe4657187428123))) (q (q (w 0x15a21f2c9930d65 0x48640c81270242 0x2352158c4af0561 0x171427b83870b36) (w 0x1ff222dc3d10a66 0x102222dc45b165e 0x171445984f50a0a 0x299228bc3d10a66)) (q (w 0x116c28b83870b36 0x17143db853307a2 0x244247876088b7 0x145e07884728123) (w 0x2dda2a0c2b3078d 0x4a437745698522 0x32616080c88bab 0x2c52160c8610f35))))) (q (q (q (q (w 0x4a40c945db8b9a 0x179e24687fa8327 0x17be22a87c71459 0x17ee2e281171745) (w 0xddc303c4911005 0x11424d460f8be6 0x1162f983771006 0x126a310c56f0851)) (q (w 0x17cc1bb88030a2e 0x8bc3cd45178fea 0x12445cf87610c5f 0x17cc1bb88030936) (w 0xa4c24d8045079a 0x9dc28e46358a2e 0x17241e884f50a5e 0x14445b742778aee))) (q (q (w 0x11542448635087e 0x126c2488761079a 0x10fe2f983771006 0x126c288c2770851) (w 0x1841f6443f887e 0x120c08e84728c6b 0x17cc1bb88030936 0xd8c439855e8c6f)) (q (w 0x21b443d86370fe6 0x2e2c24d848301ea 0x17cc1bb8803008a 0x18de24d83d1098a) (w 0x18ba321c3d10935 0x1c3443d862306d2 0x18dc02286430ba2 0x17cc1bb88030936)))) (q (q (q (w 0x183e30787608c47 0xee41f146238c46 0x155c29b84fb0fba 0x16242f480f30822) (w 0x2c0455388b503d6 0x15bc3fe87ff0fee 0x188c1e885710ae6 0x1bb43f983630936)) (q (w 0x1744386887b0e1e 0xddc401843f008a 0x2b5424d43e38be6 0x932208c3e3098a) (w 0x104407a82e503d6 0x1c5c35483e3098a 0x1143f983630ba2 0x126c31183d10ade))) (q (q (w 0xf8e2f983771006 0xa3c3ee81fd0499 0x4743cd876107fe 0xf442b780450252) (w 0xddc401849b0c46 0x120c26283e30be6 0x104624d83d1098a 0x1e6c5168b9f0721)) (q (w 0x126c022822f0912 0x1542f983771006 0x1f74290828f040a 0x2dd44cd85af08ce) (w 0x17242b7860f14e2 0x126c31183d107c6 0xa2c14781ca8723 0xda41ff8349002e)))))) (q (q (q (q (q (w 0x4ac3cd876100aa 0xe44094811d0246 0x1bb443d8411154e 0xf8c2e8870f0e1a) (w 0x1ffc3fb86230ae6 0x10fc3fe80450936 0x1162f983771006 0x145a0e5c06b12e5)) (q (w 0xf6c59c4045808a 0xafc09182f08517 0x91c28043918b9a 0x9ee13d8576848f) (w 0xf8e00280e507f9 0x57617f824f02b9 0x18ca096c4690259 0x1c82127c0f701f6))) (q (q (w 0xb4a1fec5cb07aa 0x13d40ee850b04ba 0xb4e29785c1056e 0x2a6a1ffc27b0a31) (w 0x30c51f441185fe 0x2fe2e080bf0822 0xc1c54d80bb147d 0x172c05f85b50606)) (q (w 0x2fe2e082b709ea 0x4410082d3047d 0xadc2ba40c3817e 0xb62100c5cb0186) (w 0x17040ee850b04ba 0x77451c823e83bb 0x2fc06185190402 0xadc27a85cb0022)))) (q (q (q (w 0x8144f3880a8023 0x2fe15b84f50b96 0x2fc1d884010811 0x277400884f50b96) (w 0x1c82008c00709ea 0x260205fc5cb07b6 0x30e2e088530682 0x28ba0eec19d0eed)) (q (w 0x4ac51742018232 0x148413d82f484bb 0x38c075805484f7 0x46297801085a7) (w 0x200a181c0850ed5 0x15ec30f43078bce 0x21ec38b86bb071a 0xc842f18af50e1a))) (q (q (w 0x238a200c70f10de 0x174c1758227057a 0x104629b85fd00ea 0x10421d2c28d0749) (w 0x11a4374441183fa 0xe3412285f6887f 0x267c1c64245864a 0x8ea24dc363064e)) (q (w 0x13742fd423b823a 0x13ee2de895489bb 0x30a285c5cd1565 0x150c2b040c386f2) (w 0xd1e1eb83468a2f 0x19fa090c5c90241 0xdec0c945218232 0x150e22c85ee8327))))) (q (q (q (q (w 0x6222b0cae90ea1 0xfe418d418989ea 0xfe60a084fe8637 0x59a12cc06d04b1) (w 0x65c43541678a4a 0xe1e2e18386832f 0xd2227fc0230c21 0x9bc05143498a8e)) (q (w 0x2072051c0b3015a 0x152137c80d171e 0x20122a3c9ab1826 0x5e22bac77501ae) (w 0x5ce418817304aa 0x51c12ac00900a9 0x24e43f341478296 0xecc03c86e28aef))) (q (q (w 0xd440bc40798762 0x16b441243b3897e 0x84e13282128af7 0x143a132c32d110d) (w 0xb82287c52f0786 0x228a17cc2f905ee 0x16b62e484f50a5e 0x106e26c841b13f9)) (q (w 0x13a2254c4a91521 0x2e322e9c45709ae 0x28a416445ef8256 0x1eba2fdc2ad05c2) (w 0x3fc184884709b2 0x4cc027830081ff 0x67407e865901ae 0x3fc3d78a670d4e)))) (q (q (q (w 0x3fe26c84d309ae 0x27b2180c3d10741 0x3fe07f83010b8a 0x222c06589b30ae9) (w 0x2d22180c7f10b9e 0x123c42345758d66 0x7f41ff8b868bfb 0x11ac07f881707ff)) (q (w 0x165c54388270bfa 0x23142cf859d0b36 0x223444f40ff8a7e 0x10e457386c88c1f) (w 0xb243b48b4100ea 0xab404e86a111ca 0x16e446285cf1116 0xf3c1ff44398c1e))) (q (q (w 0x165c21c88171036 0x1dd429f859f0b36 0x3fe3f8830101fe 0xeac3ba43018f42) (w 0x211c07f87f1091e 0x21a43d740ff8602 0xffe24787748603 0x121a07fc0ff14c9)) (q (w 0xa4c460443989c2 0x15bc2af44e1834e 0x2ac050460f8a32 0x1acc0aa87548143) (w 0x21b41878769054e 0x4444b787190d92 0x29a2055c0f50236 0x139414780ab075e))))))) (q (q (q (q (q (q (w 0x3fc522888d0b8a 0x137626e8a688c23 0x4742ed81cb0275 0x1ebc30888170c96) (w 0x291427187db09ba 0x137650486c88397 0x205c2f0816b031a 0x1acc43d834b1382)) (q (w 0x116422f875502aa 0x138c272888d01fe 0x106422a8847148a 0xa3c0e58847099a) (w 0x63607f8a45111a 0xd2c40b8a0317b5 0x117c3aa81550d66 0xa3c2668419031a))) (q (q (w 0x72c42380ff111a 0x51c0ba418d948a 0x1da422a845901ca 0x205c3648719061e) (w 0x3d408a8113021a 0x139407f888d051e 0x5ac26e41cb948a 0x5dc04c808689bb)) (q (w 0x52c053830f0322 0x2da406586f7093a 0x205c0a882c50d92 0x117c0a884dd1412) (w 0xa3c3158a6908b2 0x138c27280ff111a 0x6343d781cb148a 0xfbc02380a0810f)))) (q (q (q (w 0x2e2452482eb032a 0xda440b87af022a 0x1394446835906c6 0x183204cca4509c6) (w 0x4ec09b8a0901c2 0x231453240a186ee 0x21e04c8087014f 0x28141b48a030831)) (q (w 0x45408e8bdb0f5e 0x3fc522888d051e 0x105c3aa4099814e 0x1ebc502815508fa) (w 0x155c396418d908e 0x132c427835f0a4e 0x11f41db83c3098e 0x2b7c03583c907ea))) (q (q (w 0x634089810d0d92 0x20ec42384630a66 0x1c641888363010e 0x1a8437680ff051e) (w 0x21b435986a70db2 0x29c04c881712de 0x44e522888d01ea 0x309c0b8823102b1)) (q (w 0x1d5425b806500fa 0x1b240aa80ab01ca 0x45c08d81110f5e 0xc3c3b486b30226) (w 0xd8c4b7871910da 0x3d40538099102e 0x2234147862b0412 0x26604380ff148a))))) (q (q (q (q (w 0x282404c8ba50d91 0xa2a053c09900c2 0x4ea055c2030b5e 0x1112053c0a70132) (w 0xf54364411380d6 0x44c09a83f301be 0x64606f8174831b 0x2f9c1a584050f5d)) (q (w 0x18410c86c90cf2 0x1da4089818d009e 0x714293820f061e 0x3fc147884f0636) (w 0xd8c1568099010e 0x223405388470a66 0x21e2e18a0d148a 0xbc4053c2bf09b9))) (q (q (w 0xf2c26e418d8b8e 0x1ae4147838d0ed2 0x6340f589891332 0x223421b884f01fe) (w 0x29c177418d948a 0x205c2e3818d06b2 0x2640508099010e 0x3d407e8300810f)) (q (w 0x1eba04cc0870eea 0x131426c89930aea 0xf442d781b50132 0x1dd407f82091012) (w 0x1dd42fe82dd010e 0x26607f828f010e 0xc2c2cd88090bf9 0x21c3ba80ff0412)))) (q (q (q (w 0x26604c888d05ba 0x21e423808707fd 0x16bc56f843907d5 0x1f1c282840914d2) (w 0x171c3ed853307a2 0x21e0438099102e 0x128204cc605083d 0x882050c14b096e)) (q (w 0x29e0eb8335112e 0x3fe043848d10b1 0x52e07480e10d91 0x230a0c6c06b0c19) (w 0x24620c0c94f0302 0x2e644234195856e 0x1d6c0c641b581fe 0x52c07f8847027a))) (q (q (w 0x21c42c414b836a 0x1c2413682a2831b 0xd1431486ad073a 0x15e44d141b591fe) (w 0x1f9c49c860b0e1e 0xe9c24541cb8bc6 0x72c5da883f0362 0x12bc1b8844d0f92)) (q (w 0xfb429181b5108e 0x2204024880d07e6 0x2074226813b02d6 0x1b7403080e70f12) (w 0xae20d8c0e101d2 0x1f542a841b583fa 0x20120e5c31506ba 0xf5456c4203808a)))))) (q (q (q (q (q (w 0xc06262878e8573 0xc2e27484a312c9 0x280c573804900a9 0x12bc24d40498276) (w 0x24422d87fa866b 0xf0c03683f48123 0xa1c569854a8697 0xb0c2da4287864a)) (q (w 0x24430340c7818e 0xf5c26b8b468587 0x13144a482ee86bf 0x28243748819057e) (w 0x4742e587b70a42 0x1c3443d82c30ec2 0x201404888031272 0x24440185e7008a))) (q (q (w 0x1a400f813886ef 0xeb41fc83db0dd2 0x172c3db811d02ae 0xddc3ee81fd03ee) (w 0x24418382c30ec2 0x2442398802803f 0x2a4431087fc8273 0x2d92022c045100a)) (q (w 0x67c46d41f784ae 0x2cd4022425786c2 0x1744387886f0a86 0x23f2022c0911006) (w 0xb0e04888030c42 0x131426c887b0581 0xb0c2e880450e1a 0x200c101801f0fe6)))) (q (q (q (w 0x24440185e70122 0xd2c21f846a808b 0x17244ea85430812 0x23f427a848d0ff6) (w 0x24440185231822 0xc1c11781388583 0xb0430583710f36 0x7c3f980450406)) (q (w 0xc1a00fc0911006 0x15e418540458122 0xf440224091889a 0x110c60e401f803e) (w 0xb6a022c0f1022e 0x2ab424a83d50a5e 0x4e641485710ae6 0x4ec5a7804102dd))) (q (q (w 0x131422681b104e6 0x20fc09c861d0b0a 0xe24414884102ce 0x178c07080e90dba) (w 0x1c0c386887b04fe 0x1c3c43789650e2a 0x39c3c484af0ba2 0x1744387886f0d5e)) (q (w 0x1060738789095e 0x17e409c830f12fd 0x59c437883f12ca 0x12bc41488410e1e) (w 0x21bc35741398bc6 0x1042e8870f0272 0x12bc07080e90dba 0x29a020c0e70f12))))) (q (q (q (q (w 0x14943f3883f03fe 0x29e3e485230a56 0x1b7405387b90081 0x2b2020c0e101d2) (w 0xa8c22b809304e6 0x12d41368abd0116 0x23fc1ce87090976 0xd1431486ad0292)) (q (w 0x1f24020814b0b7e 0x38407486dd01ce 0x1aa434082128083 0xcb45bf408b83da) (w 0xd0400f409381b6 0x12d425d8abc814f 0x5261a2801e8273 0x1a120b7c4910ee9))) (q (q (w 0x6c62f582b306d6 0x7de2e483d103ed 0x1982101c411162d 0x217c30f8435169a) (w 0x9b614580548427 0x1502139c5550e59 0x184590428b856a 0x43608680548547)) (q (w 0x3fc42342c18546 0xb6e34e85f48587 0x20220cdc19b0265 0xc1e2e2853316f6) (w 0x2182050c4d50141 0x152185c3090d46 0xd0653883d10c6a 0xd1619684af1245)))) (q (q (q (w 0xdde2f1834b8126 0x1d6c1cecb9900a9 0x841f643a7960e 0x219c2118abe875b) (w 0xf6e168802f167a 0x28241f7ca7100a9 0x80a1fcc11d1732 0x48c02a4203800e)) (q (w 0x7d426f43ff8256 0x96629e8258880b 0x24ba0dac5370369 0x135c225439f873e) (w 0x12443ab43cd879a 0x1066246876a8823 0x12343c4441f8922 0xf401d82ea8873))) (q (q (w 0x10fe5e6866085d7 0x20fa221c14b0ee9 0x10f41034445891a 0x12c0c489e915de) (w 0x12e29684f50b86 0x6262ec893b15e9 0x2aba21ec3110c31 0xf14004444b8ada)) (q (w 0x116e247881c878b 0x137c40d8bdd0a31 0x14d42e188c70b36 0x123c406447383fa) (w 0x1c1c2cd838707a2 0x126e2398a0f0a6a 0x1d1430d81a514b5 0x9fc226845f0b06)))))))) (q (q (q (q (q (q (w 0x1e044c583f5095e 0x12423e802b005a 0xeac07a82e71366 0x21ec3818a5d0f3a) (w 0x118c38e87250daa 0xf44190880d151e 0x166c1c3801f0792 0x1d8c46a893f00ea)) (q (w 0x2c1440b85550936 0x283c40785350b86 0xb9e2398a87100e 0xf26148870106a5) (w 0x7a16dc5e305b5 0x2e5c4034473927e 0x21407f801f1666 0x1f7c5be8a0f101e))) (q (q (w 0xc1c406449b85ce 0x1df2183c2e70936 0xf2c2f1893d0332 0x2824177807906b2) (w 0x47428a87990156 0xb9c00385c302ae 0x2ae2cf859d060e 0x29743cc81151259)) (q (w 0x1f9c547871d10f6 0xc1c2aa82e70156 0x6245d687988937 0x167c2aa85e3036e) (w 0x1f9a0c4cb3314ca 0x1d040f981890156 0x15541738a650936 0x1d7c18383211666)))) (q (q (q (w 0x1a32055c2e71666 0x2df400f4189864a 0xf2a055c0ab036f 0x1e0c50186c70e36) (w 0x7c14e83fd065a 0x299449f87e10b36 0xc1c2e18533172e 0x1d9224dc0ab05ce)) (q (w 0x2ae055849b172e 0x28bc50483cb00a9 0x4ec3c286c48937 0x100c3c583cb07c6) (w 0x4743d383af0cda 0x100e2e1835f02ae 0x5ac02a810f0935 0x126e532859f1406))) (q (q (w 0x69408a892d0e9d 0x1e2c519863f0f4e 0x1c201883f0936 0x39c5864403851e) (w 0xe340cc8c248937 0x24ac39486bb14da 0x126c3c584af064e 0x100c00f85bb056e)) (q (w 0x1fa45cb881f051e 0xc1c50780ab0eda 0xed41c340ab85ce 0x1f9c1e88adf13be) (w 0x1d0422f82b9091e 0x2ca439486bb0c9a 0xe3659983210a66 0xae456f89df00a9))))) (q (q (q (q (w 0xed6299845f07a2 0xe1a201c48f107e 0x14cc1e888a70b5e 0x4cc07a848f107e) (w 0x15c32686b70cae 0x100c3a7449b834e 0x1fa406b83210936 0x2e5c40f438d871a)) (q (w 0xed422d4403871a 0x19ec1a98b970e8e 0xc1c29381c50152 0x2e5c3f040a981ae) (w 0x100c2aa838d0152 0x2ac50782e7060e 0x2c2c18340a9836e 0x1e22054c0a9010e))) (q (q (w 0xde451e40ab810a 0x9b61ff826c85cf 0xc1e29983d1070d 0x9b402a82051209) (w 0xc441ae820e84db 0xe8c0b8420f855e 0xc7c06984c0871b 0x12f425b80088747)) (q (w 0x60e0ce81828013 0x2bb21dac4bf09dd 0x100e0e286710d9a 0x1554376886f07d1) (w 0x436086813687d3 0x1c740f5887b0c1d 0x126e2f1892b1266 0x163a21fc9af087d)))) (q (q (q (w 0x191c35f82cd09f2 0xcb42fc87290e3a 0x126a250c4af01b6 0x14d42e188d50b36) (w 0x11c419080a9055a 0xd8c1f3449b803e 0xc84054849b096b 0xe1a24dcaa9003e)) (q (w 0x283c29a80750092 0x12843c188d50b36 0x207c15685e30aaa 0x118c49f8a0f003e) (w 0x170c24d881d0eca 0x126e54385350152 0x126e24d8893010d 0xb8416f803709fd))) (q (q (w 0x283c18342df855a 0xc1e24d88d50b36 0x238224dc11b00a9 0x22c08482c71002) (w 0x100c37a86a90c8e 0x155416e80c50e5a 0x2a2084c1c5055a 0xc1c3af828f0ad6)) (q (w 0x181454284e88943 0x113418d88b7098a 0x2a437f872f14ae 0xc1c3af85270aaa) (w 0x1db425083270eae 0x2e5c3b28775141e 0x109c2b984a88637 0xa3c16e80c506c6)))))) (w 0x1db418d886f0a4e 0x1dbc0548775141e 0x2e5c183875f0eca 0x637))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421964425521710937570674693505602948218884),(3,163),(4,121509860581509),(6,120960708763793),(7,119860593524871),(8,15369429173),(9,119860593524883),(10,702641815212294172),(13,589385676195812714953657517110199597547526),(15,1474612),(17,548888),(19,139104865665144),(20,8412652154647756284040),(26,16980123831),(32,64684652607830767927500886),(34,5131999341902399856081456919158848),(35,11208433799),(36,109411944308872),(37,9187509973089260994713),(41,11806208975237974040597),(42,9798992004),(44,1139530566855147724),(59,28412155116929533650141204),(60,64985740238497216365363254),(61,262466260059102798556430442500),(65,14765645983),(66,2072663),(67,16913473660),(68,130302598054029),(69,130870057143776410199203876),(70,125906900672681),(71,1711436586065633340),(72,1711489912580989009),(73,1387177408398270493),(75,932349587141869713),(76,8191336271656663662749),(77,9150301217023262228600),(78,1396198901975277621),(79,7600914342913118437519),(80,1126020317460029597),(81,62871743390167550533894278),(83,869298643609600052),(84,2039862),(85,139102583488540),(92,210010882072623),(95,1044959372793798791),(96,846763051743076492),(97,8449478085502700003490),(98,1491011),(99,619044377583625476289812922523),(100,7748474768760792842387),(103,1139528917050818753),(106,1116978479696379925),(118,824244503850426503),(119,98966516727957),(120,139102650900633),(121,130857454583974),(124,1396149973036507155),(127,16912449623),(129,14647106643980540108804),(132,2535563675180585247745487564873769),(133,9335115478367811158180),(134,716156463324643460),(137,86321931665541),(144,999917325649174660),(150,64987548150027427373047942),(151,7896021713497137275014),(156,1139532216122589270),(160,135252212474006),(162,48060594305461619596001413),(163,7600977380114030616710),(164,139101174472756),(165,138550613057660),(168,986375739636080784),(169,122060220342407),(170,11806208975237504294929),(171,118208372924569),(174,105016045478050),(175,1441255788969713689),(179,113945870729691062910599197),(180,14905446628856040898589),(181,12282175623),(183,138548666663033),(185,623988277804270927761212940436),(192,6247244621162348395399592877989894),(193,28412155107918484628250644),(194,61149619874779626260914824034967330849),(195,1387141674538803220),(196,123617277219031559224901678),(197,292764215905984532),(198,16912449656),(199,11437274089915827871769),(200,8117414155484147163283),(201,8191322748762079879322),(202,968374537346662550),(203,386578382959305066761281567924922548912145),(205,84625951183758698876117000),(213,34714098371530974360876913147404806476809793323014),(214,27381235811),(215,623991905946860888497117528197),(216,1878034033922203674),(217,100617260753055),(218,106115154387080),(219,2039860),(220,14094969865703426482224),(221,115466436739913710041530423),(227,13134550210374361489413),(228,11363649248705133256724),(229,563009331411771440),(230,8707908163811694452869),(237,99517413433477),(238,5829873724570430832665),(239,1697924136976580687),(241,810742502202318980),(242,1026915284316102788),(243,1396146124611772457),(244,1026919682631049348),(248,32038674249289998237229062),(249,92368640942129),(251,130857454780631),(256,100617260572807),(257,8412539540466071183465),(259,819750800968704134),(261,1072075721353374567144484126761),(263,3726535069304258691113),(264,66497672402382233890168980),(265,63473172402019598830568598410757619756),(266,1139535514053419196),(270,36573843258872979710517265),(277,307041168527758110209454997532),(279,118210788843673),(281,116011228913830),(282,7896021699202881994838),(284,1139536611954204808),(285,824242854582845526),(286,1787965339506745350),(287,102266259734690),(289,2150158270771006118243477641109550),(290,114859759342613973703311405),(291,107598382910851808959635501),(293,105015575683230),(294,1071978771534889126),(295,14647012049144898576388),(296,107601666449312979251273769),(298,981897982155833478),(299,4464580475936777166865),(300,138553834414213),(302,118209782366343),(303,4464580470439084810262),(306,11363757328498918924313),(307,210014908588079),(310,968374535266123908),(311,96721961640425071449702448),(312,1044961019913707695),(313,107599010100150315084324905),(315,131407009210574),(316,125908041629832),(317,609134811238165693510555320470),(318,16040706191),(323,37783433323410446352719904),(324,563016481123401820),(325,262463237633895815541051154436),(331,140751918456977),(333,7895967656007152246870),(334,563005482785480745),(337,10671562887),(338,9003056068993060839629),(339,8117414155484079988869),(340,1031423831812808851),(344,4612172442924023521305),(348,127557308653703),(352,87421443301508),(353,16913186940),(355,11363757328498919055401),(357,1026926276277772352),(360,103366241058964),(361,99516339626118),(365,309517654655852345187541221396),(367,767548818549701477223274577941),(371,106115154460847),(373,104465886683271),(377,1107989974220185750),(380,1396149423549374486),(382,130870721258093759498174490),(384,210021686665247),(385,139102583455768),(387,16711491608),(388,1396146124611641369),(389,4612109387032487518233),(390,103366240837765),(393,127557309071495),(397,138555176452120),(404,11806208975238309601309),(407,11806479192865823432745),(408,968374535534575763),(409,1026918033095172228),(410,562985691240595485),(411,869298643609600157),(412,1139516819939541151),(413,851279847053607069),(414,1139514621721690274),(415,1139514621251829917),(416,968388282248536196),(418,1391681012521934877),(419,1044959372794020047),(420,7748761913338707268361479057080351),(421,563017027322028061),(425,10920940888539705581585),(427,12886237208),(429,1441187618913386543),(431,118211393020057),(434,1139536613564719249),(443,68723168157725),(446,14430126287),(447,860288145685758111),(449,1044961020920389798),(451,1121523865866748102),(453,7181353014),(454,547226323740560419559297925260),(456,118209782268051),(462,118207768838276),(463,563016481123401788),(464,134705074331846),(465,3726535066004918345753),(466,11806479192864413949969),(467,14429888665),(468,968374537145360519),(469,11342651542),(470,936857587298902149),(471,135254628819094),(472,896305396087570564),(473,1139510222064353420),(474,140754468602013),(477,9076766462650871070879),(480,112713230516357),(482,1031444175261311109),(483,2150098843603716459575852614696964),(484,32644834412672831897935889),(485,86321931665555),(486,1071974922774503566),(492,118211392774279),(493,7268863941287848607878),(496,1032478867289171909012273487901),(497,923324795566891141),(498,1445707161794961430),(499,37781330218942909888503828),(500,15385147564608570753092),(503,118207768739972),(507,15053020595190753755202),(508,14429905049),(509,136904567193764),(510,127558516924551),(511,118209782145156),(512,1697925783357997109),(513,309516445619203625887727951892),(514,1103486374592766121),(515,1031438677031723141),(516,1108013066850255046),(517,121509860630685),(520,85772108505116),(523,1044949473028087879),(524,117657945710616),(525,140751918440607),(527,14362542201),(531,4612181471567781806128),(532,15973785815),(534,999917328065151087),(535,4612077867331848757265),(536,1657384043480211504),(539,16711983287),(540,117658214146076),(542,1387144423317872665),(543,517249969381982002508687944186045084901422),(545,138550612819992),(546,125358687854692),(547,307042076661112988414421516332),(548,4612235516959112183837),(549,5111771404985539376768787257065640),(557,117660629598233),(565,135254360342735),(566,28412155116929533650272276),(567,563000535318634528),(569,136905708339252),(570,563016480653221929),(573,86871620132894),(575,74960115971417532077940758),(576,4612100385331260686367),(577,122060220711062),(578,999917327058518166),(580,14430101654),(581,4612140933672973295647),(588,309518561423967989364395843630),(589,968358042658816132),(590,2398346975800010866708),(591,16980582615),(600,309518561423967989363925958700),(601,307041169708493860410606764060),(602,4611978785392207241236),(604,9335151509363181977757),(623,134702926586022),(624,1441187618577653777),(627,100065759666230),(633,1116968032187777040),(637,1139538264443338957),(638,13134550210374361653293),(641,17181630671),(642,1044953324942975138),(644,16980222145),(645,7932955736241568268447),(646,1062977070777794724),(647,1099004218327728261),(648,15369691342),(649,51509734935509093791522631834990166022),(651,37480722248663321169739820),(653,9150242661430939549736),(655,1108003719121903763),(656,118209782161543),(675,1099004214502523026),(678,995408780232728640),(679,1720513060794449982),(687,1720442135247331383),(688,9076897063191639670932),(690,122060220711091),(692,10920940888539839799313),(693,4612140917727907209264),(694,138554371571884),(699,1693471118910758998),(701,136353804714048),(703,13909408048608015351885),(714,8744783632612264747156),(725,139102583701558),(726,15369691302),(731,855784546662342809),(745,120960709157009),(746,9076798001592627814559),(747,93091014645392451370721300),(749,999917328870596761),(750,17181909224),(751,262472003637517751443241058334),(754,1711436585126060123),(759,7932955736241568268423),(760,4612100385331395133472),(765,767615921090648287591409041428),(767,16040730801),(768,6247586343998958740120056403238932),(769,4612140917727907209257),(770,14899847325),(773,563016481257619518),(777,210014103363639),(778,1387144423049437213),(784,15369691247),(787,1711436586065559629),(792,1396146123605008409),(793,1787965337157812228),(796,1823994134176776196),(797,1842008532686258180),(798,74357940782199410422628500),(799,4611978781543446609949),(800,1544786353395785750),(802,3514653),(803,3547445),(805,122060220588179),(807,1396146124410314777),(809,1769972931565568044),(811,3449113),(812,3514649),(813,3547417),(814,3416349),(816,262470492037476332793191841836),(817,3547421),(821,3318049),(823,208915598770267),(824,11363649242107862130708),(830,3449129),(832,3547433),(835,1783483730447679532),(836,1711436585125814331),(837,1819512527466643500),(838,1842030525603495980),(839,14942340130748496445506),(840,3318097),(842,15790975927630359339028),(845,16712007873),(852,3547447),(853,3318105),(856,210021687181374),(861,3547457),(863,1860053722890649650),(865,756685010740740136),(871,3449173),(872,3514709),(874,3383639),(878,963850593599782998),(879,32038674285319895036256262),(883,684627416702812184),(886,3416421),(889,36573843258872979106553885),(891,98966516703367),(897,3481969),(905,13134550210374361784388),(908,2398346975800010866710),(911,11437274089915827929119),(915,1711436586065633372),(926,99516071157893),(933,4464580475936307413023),(941,118209647943827),(948,1134992872366907445),(952,11363487112520941248532),(962,968374535467376775),(963,73752887527039391577047177),(967,210013029621791),(970,9335178535360133562525),(977,711649014467035166),(981,210013029621815),(986,122060220211335),(989,1117012568181407864),(990,4612231011163213062175),(994,9150409303414520447096),(995,1794263),(999,262472003526792244406432153644),(1001,210013029638203),(1033,995382387389218844),(1036,999917325649100932),(1041,911161349451798596258078523420),(1045,562997785868541983),(1046,16040706225),(1049,4464580473187998277652),(1050,4464580475937247166496),(1052,1116972980930379896),(1054,4464580475937112719391),(1057,11363433064927097757716),(1061,626467786025566774630070681732),(1065,869299743725289634),(1067,76171329691790631067287748),(1069,11806208974138932191261),(1070,846776247090651269),(1071,210015110283326),(1072,1720443783440949279),(1073,210013029818430),(1078,3383607),(1079,3416445),(1080,66498963570875804693971084),(1082,14094708639879320035353),(1083,1396149973036736534),(1085,3383679),(1086,563001634629001245),(1087,4612100397426023039007),(1088,689133764974657566),(1089,10330469431197724491784),(1090,37783433354957087375491120),(1093,134702322122872),(1096,14905446628855839596585),(1098,136349643374679),(1099,869296994543542434),(1100,4612100397425888780319),(1102,1441187618913247257),(1104,3416405),(1107,14430126230),(1108,210015110414430),(1111,1108003719927292054),(1112,210015110414398),(1114,1720442134173589559),(1115,1720443783441031223),(1117,4612077867332318527519),(1118,2629943),(1119,104465887019174),(1120,1441187618577842208),(1121,1387138925356941332),(1125,9150292209824074612856),(1127,1031424932129742981),(1129,1098981675319402643),(1131,11437373174605322559519),(1132,1107989974219931795),(1133,4464580475937246937105),(1138,3416373),(1139,1711436586065338413),(1140,1026904286045216792),(1141,1071984267952054441),(1142,1139511323186667668),(1143,824254950418931862),(1144,4058707070319363227680),(1145,30527775292244086355132436),(1147,3449209),(1148,19647332235247982129446937),(1149,9002835366219214913669),(1152,4611978785392207069213),(1154,116010759012502),(1155,210013029646387),(1156,7010478902823754031246),(1158,623995532835148849702751412388),(1162,2287643992258964013076),(1167,3121461),(1168,1098981675319574661),(1169,1391681012522254396),(1170,4612100385331260874784),(1171,2398346975800010735636),(1172,84122707067025),(1173,208915598639164),(1174,10268885137),(1176,3121463),(1179,1396151622304153638),(1180,25233924137),(1182,37783433354935644885319712),(1183,136905708339381),(1185,86321931550853),(1186,257511175503540295367743766536),(1191,1387141674270367780),(1192,824248351939559476),(1193,1139531116677685405),(1196,1396149973036736550),(1201,1139511323186667653),(1203,1396151622304178214),(1204,1026920778988101686),(1205,19647332235247982129446932),(1207,1396151622304178198),(1211,98966516727829),(1212,118209782161556),(1213,1098981675453816996),(1214,7121258459652959781012),(1220,10920927390936103985190),(1224,1387137825643986969),(1226,1004404982089474194),(1230,563016480854868028),(1232,11437274089914821238809),(1235,1108003719927218271),(1238,229256563433501),(1240,1099004216314503332),(1241,11342651540),(1244,19647332212727234408218646),(1245,120960709165215),(1246,120960709157063),(1250,13134568226422339821604),(1252,15200680133767079567401),(1253,113260906135695),(1257,968389931113570457),(1259,136903627645109),(1260,3121509),(1261,135254628819142),(1263,118210789040275),(1264,9150553435095270719608),(1265,19647258425752038611853334),(1266,125908511039623),(1271,4464580475936307404829),(1272,1098977826827346053),(1273,1720443782971187231),(1275,14631444613),(1276,17181941965),(1277,17181573215),(1280,140752186957981),(1281,10537345157),(1284,10268885125),(1287,2040037),(1288,1139510222534189209),(1290,1387144422915194909),(1292,1108013066849689735),(1293,73753035317191151377784965),(1294,124807187701924),(1297,563016480854884414),(1298,4612077864584009211933),(1303,100617260548231),(1305,562997786539450397),(1306,1711436586065297437),(1307,1031423832416747653),(1309,1107986125795221654),(1311,104465887043734),(1312,127557308579975),(1313,963870386419851397),(1318,8117414159882394960005),(1319,864788446912512165),(1321,855784545857036423),(1322,17181671519),(1324,115461492589203729861558334),(1326,1720443782971269151),(1327,1720443782971244575),(1329,1121499673590669476),(1330,2040052),(1334,1441187618913329184),(1335,139100368904339),(1336,14429659283),(1337,968373436358566035),(1339,136354743525417),(1343,1396183508611162150),(1345,936845490053587077),(1348,11437260579116744433689),(1349,14429708423),(1351,208915598712892),(1352,208915598712924),(1353,227057540644958),(1354,9150553421901131186296),(1356,14899929298),(1359,1387190602537803812),(1363,210013029670971),(1365,108312969494662),(1366,37782953658532082238308398),(1367,604186074354943536044875022504),(1368,89464348029139843910148101),(1370,118210788769887),(1372,100615985504404),(1376,74961592138865116760277112),(1377,118211594346631),(1379,14905446628856040955950),(1380,9150553435095270621214),(1382,127557778931848),(1384,4464580474287509905430),(1386,14899929238),(1389,1044960471164190852),(1391,127557309087877),(1393,112713230590085),(1394,122060220588167),(1395,10268860552),(1397,8117490733720443977873),(1398,13134644787616005259300),(1401,936845489248256133),(1402,14020088513050138124341),(1405,17181565087),(1406,67102983763327300746215558),(1407,14094969864054427680815),(1410,2072825),(1411,12147957893),(1412,1139516820744847508),(1417,13135149190774271000644),(1419,125355600846953),(1420,4464580466589988847624),(1421,86321931624581),(1422,11806208974137388687377),(1423,6678405983748827086872),(1425,10268868743),(1427,6198813158030546354216),(1430,1441187618913255455),(1432,1396151622304153622),(1437,562985691240456221),(1439,14094753691269427855407),(1441,11806208971389683367967),(1442,981897982155882520),(1444,1441187618107940889),(1445,7674768869354344947848),(1446,210014908694575),(1447,14899970193),(1448,562985691710226461),(1450,1117015316825890936),(1452,1031427680908943508),(1455,69218567184781239748165789),(1457,14765711567),(1458,130857454813399),(1460,84122707067015),(1461,12618469214426065682454),(1466,118211594346649),(1470,2039989),(1471,1387141674270367764),(1472,11363487112521276694548),(1474,127556503273607),(1476,100615985504392),(1479,1441187618913443888),(1481,8191210140077483270291),(1483,2040001),(1484,14429659271),(1486,140754200477877),(1487,4464580475936307404817),(1488,936857587298803845),(1491,15089914069593136472110),(1492,990895282651873413),(1496,9150301217023463555192),(1499,135802303979684),(1503,25234841721),(1504,1657384043479957551),(1508,1441187619047702569),(1509,6936791010669057196179),(1511,1441187619047702573),(1513,1819512527936544812),(1514,9150409306713055330424),(1516,1117014217448464504),(1519,1117012568382251128),(1523,121509860581523),(1524,4612140932573126123551),(1527,1657384043480096815),(1530,1117012568382750840),(1532,1112516666678870180),(1533,74356280534697629862477956),(1534,309517049787010571166598676524),(1538,1139547059999326328),(1543,756688308402987032),(1548,1108013066849992870),(1552,1116976830026424440),(1557,2150098845719558045365482201071620)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x314170828b05c9 0x127c181428b85ba 0x11427542e58636 0x2072022c22f09b2) (w 0x18940228303810a 0x1f3c5b58386808b 0xee434384f10206 0xcac36a86bf077a)) (q (w 0x149c14e89c90212 0x178c16e80c509ee 0x2a4156853308c6 0xfec20381e28207) (w 0x8b42258459077e 0x207c2dc84f50096 0x14cc49f801f0206 0x208405482dd0b86))) (q (q (w 0x55c081c81d0fc2 0xdc43cf8045010e 0x2a41b1836b06de 0x2e5c1ab830706b2) (w 0x2e7400f404585ca 0x82e156820a8213 0x206218dc921003d 0x27409b436b8936)) (q (w 0x178c04787290d52 0x23e19083e70196 0x259c2b881ef0355 0x21b447288b70abe) (w 0x1ad43948735016e 0xcbc10587190d66 0x23c42487e9051e 0x7c156832107ce)))) (q (q (q (w 0xb740628a0f16fa 0x2c1404385e30152 0x23e18382e5008a 0x40a04ec87b1391) (w 0xc642f9853303ee 0x13142b787e1053a 0x27442f861f169a 0xc1c04787e1008a)) (q (w 0x5ca022cb9705ca 0xfec3c181e30056 0x154c21084250892 0x12c1168aaf0896) (w 0xab416285f305ba 0x14b427a85b90152 0xc1c0478045103e 0x6dc2f18b9705ca))) (q (q (w 0xac58288268057 0x2062015cb97011e 0x2902022c36b0222 0xd8c054404b9432) (w 0x245f383b0811f 0x2de4fb8ade813b 0x40e40e83270f11 0x2712007c00f04a9)) (q (w 0x220c170820d0ab2 0x5ce07a89b90516 0x12f45f384b7001d 0x3e009800e8357) (w 0x2ab2009c45d09d1 0xc444b541e38ae2 0x7c41318c18841b 0x149c201422d83d6))))) (q (q (q (q (w 0x98e22d802a84ab 0xc8406b808f07cd 0xac05481b704c6 0x1022015cb05010e) (w 0x29942cd859d068e 0x14cc2e1802b07a2 0x23e22c800e8057 0xf22015cb970055)) (q (w 0xc8425a40a9889a 0x17dc48f8b7e836f 0xb961968a3484c7 0x2bf2183c3b708ed) (w 0x343028083028e 0x248c132400d9516 0x21da132c4af065a 0x2b7c02a432f81ea))) (q (q (w 0x73612981cc868f 0x1f9a129c343003d 0x1fba1a1c7ef091a 0xdae3af802b0922) (w 0x1fba1c3c7c7016d 0x12443af43b18056 0x39e073801e877b 0x249215dc2bb003d)) (q (w 0xd3400f43c98642 0x73e0e7801e869b 0x7a16bc2d7003d 0xbcc00f41db83b6) (w 0xb5616a801e85e7 0x7a16cc2d9003d 0x217400f42d185a2 0x3ae075801e87cf)))) (q (q (q (w 0x7a071c0e3003d 0x3a400f40e181c2 0xfee2dd801e81d3 0x7a201c5bf003d) (w 0x75400f44078b82 0xade15b801e83ab 0x7a0ebc1d7003d 0xb140f441e183c2)) (q (w 0xd56162835483d3 0x7a1a8c351003d 0x222c00f434f869e 0x1096476801e8843) (w 0x7a224c97b003d 0x258c00f444b94c6 0xcee19d801e88b7 0x7a186c30d003d))) (q (q (w 0x18f400f433d867a 0x128651d801e8937 0x7a254c9f1003d 0x287400f44b5946e) (w 0x12ee539801e896f 0x7a097c12f003d 0x2c1c00f44bd8f0e 0x131e5ac801e8983)) (q (w 0x7a154c2a9003d 0x1cf400f44cb8eb6 0x139616286f689bb 0x7a077c2c501dd) (w 0x233c00f44f1976e 0x13fe2b0801e89ef 0x25da28aca3f003d 0x2c7c00f452d858a)))))) (q (q (q (q (q (w 0x14d64be801e8a67 0x7a2a0cbcb003d 0x84400f45439612 0x152e508801e8423) (w 0x212a2a8c8d3003d 0x29bc00f4553858a 0x8e611c801e8aaf 0x7a2b0c5b7003d)) (q (w 0x30c00f457593ae 0xb4e169801e8187 0x7a008c011003d 0x65400f43b38766) (w 0x52e0a5801e832b 0x31a2bcc8fb003d 0xe9c00f40c7858a 0x106020801e858b))) (q (q (w 0x7a1d3c443003d 0xf6c00f4235846a 0x4ec0308234803f 0xa4458c43db826e) (w 0x156c10944438a56 0xb842c382b30aba 0x1c0c26284c90122 0x182c354886f10f6)) (q (w 0x1c3438a82911446 0x1d3429587170e1e 0x1c43f385770bc6 0x150c09e89b30586) (w 0x1f24420804106e2 0x203444080f51052 0x1dac1ed84c10476 0x1d40da40418922)))) (q (q (q (w 0x203439188f70aee 0x12bc196834b0bf2 0xf2c36e40918bc6 0x6d6501816b0476) (w 0x4ec06f80610db9 0x97a109ca03026e 0x2034020825f8a56 0x84c44080f5036a)) (q (w 0x1f9c248876b1406 0x1b7406f89b30697 0xf2e248876b1406 0x6f43868bbf0449) (w 0xdc443b891510da 0xec06580e70696 0x22041e58b23008e 0x6d4406821301ea))) (q (q (w 0xee248876b1406 0x20320dac4e51645 0x8ec44087e704be 0x4dc4d9806b01ea) (w 0x18a42fd4213827a 0xcb43548647108e 0x97e2e888330e2e 0x1f9c41f833904b1)) (q (w 0x290c12f852b0a4a 0x97e07a87c905ba 0x203401a80910585 0x36c05d86dd04be) (w 0x84c01d81b50872 0x246248876b0082 0x16ac4198317078d 0x26b410b8847006a))))) (q (q (q (q (w 0x6fc38b870f0d02 0xa4405a85d10386 0x1d3436e852b0886 0x24b450487e7009e) (w 0x6d404883ab0276 0x20a4420804101b6 0xec21c84910ed6 0x10627a850e8077)) (q (w 0x26c427a852f0aa6 0x19bc57f843e8123 0x21bc2f1855503be 0x1c0c386887b0e1e) (w 0x10d42ef40b58e2a 0x2ee2f1861f10be 0x1c0c386887b0371 0x32c16441b58e2a))) (q (q (w 0xbdc13382428373 0xe7c0ef85810bca 0x1c54381870f10de 0x1c3443d88a90c16) (w 0x84e2f185d10afe 0xec10bc02b1089 0x97e04287a48487 0xfa2047c455011d)) (q (w 0x19bc5fe86610772 0x2682133c55510de 0x9d40584291917a 0x13ba164c33b04d6) (w 0x140c5ec8a0117ea 0x62618a818885ef 0xce61e88ba10681 0x1e61ab80790dcd)))) (q (q (q (w 0xb0a07fc08501fd 0x274c0b74341915e 0x205c2e681290682 0x139a0b7c2c30f5e) (w 0x3fc01d803501e2 0x17342ea434182de 0x1e7c403830309b2 0xdcc1b7816f0682)) (q (w 0x23aa0b7c35906ce 0x9ea181c3d10a6e 0x10e43c8427b8b5e 0xd2e3e281368683) (w 0xb8a1b3c38d02f1 0x2952171c1ef020a 0x13dc11d436f8946 0x4f429c84bc871b))) (q (q (w 0x4242d385dd07f6 0xeae15d82d48213 0xf2e35b88f71271 0x4f21f4c2170726) (w 0x1e24038843581ce 0x10e60cf81990e9a 0x441f483611019 0x40c42343e98872)) (q (w 0xaa414d823901ce 0xfa2081c30f098e 0xe2408187e7051e 0x1e9415182348207) (w 0x2da436e42398206 0xb540f082bb1102 0xc3c203823905a2 0x101c2a341038206))))))) (q (q (q (q (q (q (w 0x85a11cc2a903ae 0x22041b08bc90796 0x130436e429b8006 0x8e43f3880d0536) (w 0x8d416b82bb0206 0x40c203880d0536 0xe3a11ac2390fce 0x78444083610872)) (q (w 0xe344068103046a 0x8e43f382170796 0x90c40e410387b6 0xec40e41038206) (w 0x8d620e856c83c3 0xef211cc52f1709 0x1f9c01587ef01e2 0x906120894e8537))) (q (q (w 0x1b0a154c02b0685 0x279453887c7016e 0xac3f784910ebe 0xaee15483d10a5e) (w 0xfda16fc0d705bd 0x3fa1a1c4c9099e 0xdc43b438d9466 0x12341d8403792b2)) (q (w 0x44450186c2877b 0xdac5cc8b27026e 0xaec58b83b086d7 0x2fbc0ef82668763) (w 0x15542f188e70d12 0x1c54381870f10de 0x162458986168797 0x92412343db8bc2)))) (q (q (q (w 0x9261b582a8848f 0x164c2c583451429 0xaa634a86d108ee 0x9fc0f980710051) (w 0x8bc19c879913de 0xaec3e383d1011e 0x1f9c1d882490efa 0x1fbc248875f077a)) (q (w 0xef414d40298056 0xec42e881670fe2 0x1fac3f182bb0fd2 0xac3f780290fc2) (w 0xea014c2490efa 0x7ce0428217010a 0x33a124c4910f59 0x33e31485090a06))) (q (q (w 0x7ca14dc02b004d 0x134c3dd40cf819e 0x154418d883883e7 0xbcc47785970676) (w 0xaee52982b70fae 0xf9c2bc84050675 0x1f5c15d8bd501d6 0xd162e689da8577)) (q (w 0x2d121b5c9390051 0xffc21183b1875e 0x96413085050a1a 0x1d7444b81d30a7a) (w 0x159c1d841d38b9a 0x9640e9850507fe 0x23dc19b836b0a7a 0x217c43e87310eae))))) (q (q (q (q (w 0x173421b87730eba 0x9641b541d38eea 0x188430f873111ee 0x13143258ae50dce) (w 0x1dcc3ba85e303a6 0x10dc3b98419086e 0xdd41bc83590186 0x30e01a875d10a6)) (q (w 0x174414484ab0169 0x15bc18140b58aaa 0x2d20e9c5e30c3e 0x74a05ac76f0046) (w 0x12bc393871d10f6 0x73c1d485350a66 0x74e15b85e30eba 0x1d5c108825d05a5))) (q (q (w 0xdac14481670946 0x155405a82b703a6 0x1dcc246876b11d2 0x1db43b780230056) (w 0x214c01a87750186 0x2d61ac875d06f2 0x236474808d181d 0x100400883cb0ed9)) (q (w 0x1dbc011808d0ba2 0x23605a876506b2 0x203205ac2ff06a9 0x2143a640c3891a) (w 0x84606d82a883a7 0xa212cc4c50f79 0x132c02a42298452 0xb52130c2430982)))) (q (q (q (w 0xa2154c59b0b62 0x2e6413041d783ae 0x3841d542618486 0xc0e26e875285ff) (w 0xcde088811b1071 0xe6a1aac30d0279 0x101c19981e50496 0x4bc02a82d5021e)) (q (w 0x2c8c09e81370042 0x26cc168826108f2 0x4bc591810c825f 0x8402a410d86aa) (w 0x2052010cb23027a 0xd0424687ad144a 0x94c187826108f2 0x4dc16081490296))) (q (q (w 0x422097c4c1021a 0x4264d9812f0c56 0x29a097c4c10581 0xadc086895105ce) (w 0x426130848d0212 0x80202fc05f0051 0x2284183410d856e 0x27cc426872f0472)) (q (w 0x18415187ad17d2 0x1e44257810d102a 0x3fc231848d1072 0x39c07480cb04c2) (w 0x426015810901c2 0xa2086c5e305c9 0x5bc5a64149844a 0x1fc06083668297)))))) (q (q (q (q (q (w 0x1cea03fc231069a 0x20e2060c1a50332 0x6643ac416f8606 0x7743ab41e58346) (w 0x6643d141dd83ca 0x79607480e1002a 0x1cea100c48d0f49 0x1ddc3d181a500ca)) (q (w 0x540328738844b 0x43c1128199033e 0x5609b8b23027a 0x16c2e380c10681) (w 0x11c09d82f1032a 0xadc00a81e501da 0x1d342468752802b 0x3a4070805480b7))) (q (q (w 0x5600a816b1572 0x30600a80e71571 0x3b600a80e7026d 0x5be3d6819f02dd) (w 0xadc1fd84a900a9 0x896246823a83cb 0x19402d819f0401 0x43c0f2816f044a)) (q (w 0x304076811d0232 0x5600a80e7027a 0x1961fd85c709fd 0xb2413583e70541) (w 0x1b9c033845f1506 0xbb403f81230256 0x10941d3808d05e6 0x67c39b8357056e)))) (q (q (q (w 0xe24246876b0b9a 0x1fe0ce801502f6 0x1dac03f825d0a65 0x5415b819d091a) (w 0x5423d407f82b6 0x5420f407f80fe 0x5c2076c5cd0183 0x48e03e830d028a)) (q (w 0xdfc0ed8bfb0905 0x136425d814105e6 0x1fc07680c10252 0x117c579407f856e) (w 0x4941358055012a 0x12f405640c1823e 0xaec07584b500fa 0x171c0508bd517be))) (q (q (w 0xbb426f82330b42 0xadc1c080950182 0x154075812280fb 0x1c08f81250676) (w 0xac3b9407d80fa 0x1eb40ce8772812b 0x1fc03e802b015b 0x5404a407d802a)) (q (w 0xac3a9409580fe 0x1f4060c095034e 0x1fc060407d80fe 0x293c22f80b08183) (w 0x15401e804303f6 0x112c07180eb0712 0x50417884a10676 0x1f415b85c700ca))))) (q (q (q (q (w 0x150441c40438182 0xe041bf833b03b6 0x1eb451785150fae 0x1f404a819d0086) (w 0x1dca021c2b700fe 0x1042032c7910346 0x1f600a80430346 0x100c19e831b0241)) (q (w 0x1284179808d074e 0x10642e6812909b2 0xe2415b807d06ae 0x1f600a804303ba) (w 0x10c03e802b00c9 0x127c1244015802a 0x10e3d7825f0f5e 0x27203ec4550799))) (q (q (w 0x1c022407f8816 0x2362de8090808b 0x1bca048c19d1685 0x15cc0f140958332) (w 0x3060cf8b1c813b 0x2cfa071c3ff04d9 0xcb410840ed8bc6 0x48e14c8028823f)) (q (w 0xa2092c1d10051 0xa540144141839e 0x5be14f8028828b 0xa20b8c53b0051) (w 0x14c4014417b8a7e 0x68e29b8028833b 0xa2037c06f0051 0x1d4014407380e6)))) (q (q (q (w 0x1a6034802880eb 0xa2031c0630051 0x7d401441a783aa 0x7460fc8028839f) (w 0xa20eac1ff0051 0x76401441dd83fa 0x1b6036802883b3 0xa20f1c21b0051)) (q (w 0x88401441e583f6 0x7e610f802883eb 0xa20fdc2270051 0x82410340298446) (w 0x7fe10482a083fb 0x1472100c08f07d5 0x1d41f8420783ba 0x81e2e582068413))) (q (q (w 0x52445f812510a5 0x8461418bc0824b 0x6ba10dc32116fd 0x7ca0d7c1d90786) (w 0xe405741f389ae 0xe7c42340398166 0x4ec08c8054815f 0xbac02a40b395ce)) (q (w 0x17c02a41198166 0x8860ec81f4843f 0x1484111c0df00a9 0x89608e89791412) (w 0x4ea113c31d179d 0x1e14111406f80de 0x88e08e813b026e 0x9dc21d804b068d)))))))) (q (q (q (q (q (q (q (w 0x1724214852f09ea 0x534064404b87a2 0x1b403180548193 0xf540ea80f280c7) (w 0x8ce1558a14829b 0x4ea0bdc17b08e5 0xaf4092424980ea 0x48c0a281e9047e)) (q (w 0x68c0ee81fb0292 0x2dd40ee8904824b 0x29c40254145823a 0x7a60808c2a8293) (w 0x61a11fc3271201 0x5fc41a41878632 0x7740ce83828497 0xbb40ae81f484bb))) (q (q (w 0x17c034805483eb 0x5060a0844884c3 0x43e08780e10935 0x7960f2812b0329) (w 0x506201834f0281 0x2ca135c08f1375 0x9b603a80b39406 0x1c4a0d7c19d035d)) (q (w 0x13c11442838772 0x1d421a429584fe 0x4be097813a8533 0x576174815d03f1) (w 0xfba0fcc11d0909 0xf440d182090786 0x102104c5ad03aa 0x7a4105404183b2)))) (q (q (q (w 0x1c7c1b081ed10ee 0x7a615686a905c6 0xa7e3c08b1b0e89 0xa8627a852f09f5) (w 0xb6215dc43108a5 0x1afa075c0eb149a 0x60215ac2b508ca 0x1c5c32382ad0116)) (q (w 0xa3c048408b8ba2 0x46650481188123 0x44c29783fd00a9 0x4243b1418189ea) (w 0x47417942bd900e 0xb1e15682c68593 0xb5640f81090ed9 0x1b40ce81d90451))) (q (q (w 0xffc46c80548453 0x15142af838a85cb 0x4a43ac42e98a92 0x82c01b8c2a85d7) (w 0xbce35481e706c6 0xbaa106c2af0419 0x3f44f142eb823a 0x2132181c31f055a)) (q (w 0x23c27443078096 0x115c22e800e8667 0x21e24f80868677 0xcce26c89530665) (w 0x29dc3388823120d 0xf444ef804b060e 0x23943818309102a 0x1ad435c886d10f6))))) (q (q (q (q (w 0x1eb41b48b490d66 0x35c0ad88370666 0x128c14785f30ee6 0x286c01443078056) (w 0x306402a827103b2 0x16f40ce84f5017e 0x1d4a138c1dd0b9a 0x9fc14984f31696)) (q (w 0x134c0f988f1011e 0x10542c14347898a 0x133c38184b3081e 0x2d2447886b9092e) (w 0xd1c5a787530526 0x56c41b88510946 0xcfc10a434d86d2 0x8045b281f303a2))) (q (q (w 0x1f1c0d181f701e6 0x2b41a6856f07a2 0x17cc3b983330f5a 0x1c183802b0946) (w 0x85631682f683a3 0x7461c4802b03a2 0x119c1d785a10141 0x136408b800c860f)) (q (w 0x1314238846c801b 0x128c00687ad06d2 0xcfe015828f03a2 0x8c411b81ff0071) (w 0x5e405e89951196 0xe2419f830f02ee 0x2f7c25181d1001a 0xac0f9808109a6)))) (q (q (q (w 0x7cc1f1833700de 0xac0e884a3001a 0x17a443084b28073 0x1acc2b8887b116a) (w 0x88c40a839311e2 0xe43a9819f0526 0x7cc20683e306d2 0x56c41b8851098a)) (q (w 0x128c0e8800d0f5a 0x3d456a40398056 0xe4c359886d12de 0x2d3c3a9819f0526) (w 0xe400687ad06d2 0x74411288150946 0x60c3d6400d8056 0x34c18f84c509b2))) (q (q (w 0x1e4201cc7910ee6 0xac006806f895e 0x2f625788588103 0x5de25187c704d5) (w 0x285421e80b90cc1 0x60c24b84cf095a 0x21440bb87ad06d2 0x210c359887b106e)) (q (w 0x19453686b511ca 0x1e443b980d3063e 0x216205cc02b001a 0xebc13540818102) (w 0x249c40a85cd0252 0x1dcc0698065063e 0x9c442641778f22 0x16345a686610392)))))) (q (q (q (q (q (w 0x192c25688f9087a 0x125c267887b11ca 0x60c35986b5102a 0x1eb41b4889d0606) (w 0xc7c41b885102ee 0x1e443b980d300ca 0x2e4251800d0072 0x20601580810056)) (q (w 0x2e607a811d08fd 0x664262831f00ed 0x34e26c87ad06d2 0x1a2c0df81dd03f1) (w 0x23943478b4d059e 0x1ad42c684cf10f6 0x25ac03b820d0d66 0x9ac3d683690652))) (q (q (w 0x249c40a883710a2 0x20542e683af063e 0x1d4a03bc31f124e 0x1dc0d284e908be) (w 0x34c25384ad0172 0x343c884a301b6 0x1982006c02b0102 0x1de5bf81870656)) (q (w 0x4941c8806d0a35 0x2162040c00703ba 0x3441280cf00de 0x2a541e1885680df) (w 0x28418385990b52 0x674302826b08ce 0x209406784a30f5a 0x2d3403b40b9801a)))) (q (q (q (w 0x1a8435488e50e6a 0xc2c1848371099e 0x48c11a40778bc6 0x7641e182290a1a) (w 0x2b94274864b00aa 0x2e403b8815033a 0x35c41b88510946 0x33c42c84ab094a)) (q (w 0x1dcc037800d104a 0x15441682208173 0x2fc1c8851907ae 0x173427a81dd040e) (w 0x2ea41878262817f 0xc1c0c98a95102a 0x2d8c302826b028e 0x178c25187ad1516))) (q (q (w 0x2164426855501ae 0x48e0068825019e 0x1dc092c0811029 0x20dc42880b90246) (w 0x1bc25584a501ae 0x209406788590ee6 0x78c5af40b9801a 0xe4442983970732)) (q (w 0xfd4036851b05ca 0x67404783bf0626 0x17340f984d305ee 0x13643d68077102a) (w 0x216406b84a50956 0x20944288837019e 0x20540408007001a 0x2e426c87ad00ee))))) (q (q (q (q (w 0x1bc06b84a50956 0x21643b9883710a2 0x1be0068825019e 0x12c2040c19d017d) (w 0x9dc0fb40b98ae6 0x2fe2518b630a5e 0x2fc091c4d70a21 0x13a40548752817f)) (q (w 0x21642aa84a3169e 0x7140068825019e 0x272405c8a928153 0xc6419580a9098a) (w 0x2fc4268a77053a 0x1dcc41b88510bc6 0x3441280cf10b2 0x982037c02b00de))) (q (q (w 0x1bc09e81370222 0xcdc02f813a8153 0x12bc3c880e51196 0x1bc07888590152) (w 0x2f202fc00d104a 0x34412806f01e2 0x232c4f2884c8153 0x2f6054879100de)) (q (w 0xedc17b84e30671 0x232c05e825502a6 0x17c07888590196 0x1e441128815055a) (w 0x1bc00688250152 0x2fe183826a817b 0x4da0a3c00702ad 0x61a05ec06f017a)))) (q (q (q (w 0xb1c45880b908e2 0x1a8435488e50e6a 0x8c05e80f505c2 0xab402f88510262) (w 0x1eb41b880f110b2 0x1e441128815028e 0x34412806f0152 0x15c40cb400d8056)) (q (w 0x7142aa82da80bf 0x122418387ba80df 0xf440d183868153 0x136430280a9152a) (w 0x1dcc15682650f22 0x189a05ec8590bc6 0x1324350807710de 0x2f43d6830b0612))) (q (q (w 0x35c41b8851001a 0x33c42c85e30ee6 0x12241d7800e80ef 0x20540408124817b) (w 0x6ba03bc82500ee 0x1c053408180da 0x496003833c814f 0xdfa0a9c0071031)) (q (w 0x1c2824157800e 0x486003812082f3 0x57204cc0070131 0x1c0fa415d800e) (w 0x213453b806e800f 0x2a64234804a80df 0x21643b980d700de 0x2b520c3c00d019e))))))) (q (q (q (q (q (q (w 0x66a0c9c4d90252 0x48c0c3419b80ae 0x33c42c800d00de 0x209403b877301ae) (w 0x1dcc1b188f880df 0x1bc3c8831f00ca 0x117c0444077855a 0x76401883f50a1a)) (q (w 0xc60ce806d0786 0xe427d85af1581 0x1bc2e689e1017a 0x1b603b88148073) (w 0x3bc0ce80310071 0x11dc1dc86608063 0x23944508b4d0392 0x133c2c6859310f6))) (q (q (w 0x23e435986b50992 0xda444e8183041a 0x1224602403981ae 0xe43d681770252) (w 0x1dcc41b8851001a 0x1bc3c8831f00ca 0xc60368031109a 0xbec00c841300f5)) (q (w 0x19141c7816302ca 0x1a5414982850d6a 0x11bc31f811f135a 0x6642c831f10a2) (w 0x1eb415585cd0775 0x1204132881506b2 0xc7c2f183c90be2 0x1e44032803110b2)))) (q (q (q (w 0xc6006806f0ee6 0x4cc5a481bd0529 0x239432c86b31322 0x3f435086a710da) (w 0x35c40a82ad031e 0x5e4288406d8ee6 0x1bc0d1806c80f7 0x2261e8838680db)) (q (w 0x47e572864b00aa 0x15bc1e881dd01e5 0x1b40d1811f068e 0xccc3d680ad06d2) (w 0x854018806f097e 0xc6018806f0712 0x58c09f83310095 0x29b440a86b50cba))) (q (q (w 0xc7c077803100ee 0x1dcc06b879100ca 0x2132036c00d00de 0xc43b9806d0746) (w 0x1ea036c06f0f22 0xc2440a80778a5e 0x1eb45a486b310da 0x1b43b984bf0666)) (q (w 0x1ee018806f051e 0x1b403783890429 0x1445a686de81df 0x19c44c482190b1a) (w 0x21ec472867d0612 0x1acc35a86b710da 0xda401c8b49063a 0xccc10787ad015a))))) (q (q (q (q (w 0x1ec4268a77038a 0x3414780ef097e 0x35c037883710a2 0xc603680310ee6) (w 0x180201cc2ad0ce1 0x21344728563078a 0x6941ca88f30d6a 0x4c2ce85af0ea6)) (q (w 0x34c60285db008a 0xd7c007828f063e 0x1734018811d075e 0x106c3d6401381b6) (w 0x4c31680190332 0x3c1c4800d01b6 0xc408e83af06be 0x24c40a40138b9a))) (q (q (w 0x43439483f90c8e 0xc441280f110b2 0x8bc42d87ac8033 0x185447286b507a2) (w 0x1e4400c831f0062 0x2054009814480a3 0x1e44018801900a2 0x33406c80008027)) (q (w 0x37c1304001855a 0x250a00cc13b026e 0x64088833704c2 0x1b6018801300a3) (w 0x1be08281010c65 0x45c26c86050151 0x6c08282e080f7 0xab449587290d52)))) (q (q (q (w 0x2bb200dc32106c2 0x29dc39381c513b2 0x21640a485e3109a 0xedc036800d01e2) (w 0xc43e3808f0672 0xf8c5cc8838801b 0x18b425f8b630f76 0x4c17b807b14e2)) (q (w 0xac00680310f8e 0x194c36d8492801b 0x14b42eb87568027 0x13ac1528b548063) (w 0x123c422406d89de 0x4ca049c00d00f7 0x24c3b940a98342 0x2b601388588127))) (q (q (w 0x5bc0fd40cd801a 0x1d4c0d181dd09e6 0x7740ce851881a7 0x3401340d789ea) (w 0x73411a83f481b3 0x21340ce82290a1a 0x2ec40de83b709f2 0x1d412482cd08ee)) (q (w 0x1c8c32386bf0d9e 0x4343d687290e3a 0x205415685e31132 0x2114231832d0126) (w 0x216425780db001a 0x3be3c88825019e 0x7ea034c0691285 0x68c07983f30bfe)))))) (q (q (q (q (q (w 0x4f446580470092 0x12604980ef00ea 0x34422837701fd 0x3ce3c8881501df) (w 0x6da040c0e50101 0x2ec4082c1370196 0x24c07f80850102 0x211440a804901e6)) (q (w 0x41440a40f3801a 0x24c459841058126 0x213408280f5151e 0x3fc19082ad01e6) (w 0x1240068845102a 0x1aa439a8a5c81e7 0x3fc07987ad11ae 0x2054024800d108a))) (q (q (w 0x10cc0cb80d28093 0x1b5443d847d1152 0x1ca438e83730cc6 0x20dc08684cd10fe) (w 0x12bc06d846310a2 0x3442280ff065a 0x2e243d6826d0f22 0x12403a813b01ea)) (q (w 0xe343d640d38126 0x9b43c880751712 0x3442280930092 0x1e42024c0d3104a) (w 0x33c41240d381de 0x9c31640ef90b2 0x5446108b8881e7 0x24c08a84e9011e)))) (q (q (q (w 0x191402f88a8820b 0x26b41b986950e5e 0xcb443e80db095e 0x214441b80cf10b2) (w 0x17e0068845099a 0x1eb402f838d1049 0x34c40a8105021b 0x1e443a9800d108a)) (q (w 0x27c4848118820b 0x27e08a837b026e 0x136c22c84ef01e6 0x434049800d16aa) (w 0x211408280d3102a 0x34e3c88753001a 0xdec55c8b930231 0x1eb404f84db022a))) (q (q (w 0x1aec1d2882500be 0xddc2fc88150e52 0x9c42c832d0bc6 0x343c880d30946) (w 0x9e3a980930092 0xa8c50188cb0135 0x20ac3d6805f8126 0x344228815019a)) (q (w 0x280c465834a8137 0x24c013809b02d6 0x11dc1db8278804f 0x36c25786950da2) (w 0xcb414e884d08c6 0x1243c880d910b2 0x1c422f800d108a 0x17c024c093004e))))) (q (q (q (q (w 0x20ac059881480bf 0x124066805f0f5a 0x9c038800d108a 0x111c108400d8126) (w 0x36015800c804f 0x7c2024c4c5169d 0x172c06b405f806e 0x157c06788208127)) (q (w 0x15242a2838b10aa 0x27e067881c8137 0xbf2013c0270cc1 0xabc3c7836d02fa) (w 0x1c3443d87170632 0x27c42340b38bc6 0x3360678774813f 0xb7a069c4d3001d))) (q (q (w 0xd8c4b788b50496 0x1c3443d87170d52 0x2e3a06bc00d0ba2 0x86a06cc31d0482) (w 0x35e19085e301ae 0x3ce28b82bb0b0d 0x17e1b1805f12cd 0x1f1c082c08f1599)) (q (w 0x42a08cc1a3021b 0x120a085c19d09ea 0x55c285411f8252 0x4ce248800c8247) (w 0x48205fc129017d 0xc1c04c413d816e 0x173430280bc8133 0xf4409e413f8252)))) (q (q (q (w 0x4f626c81a30f8e 0x2b420b1c1330ed6 0x3d4288837111d2 0x277c453837d0ec6) (w 0x23c566806308d2 0x340d187c707a2 0x4cc3b581630eb2 0x596246800c82c7)) (q (w 0x3423a816382c6 0x1de03b876c82d7 0x1cda0b7c13302d6 0xda40aa83490092) (w 0xc425f80bf0eb2 0x191c35d8023038a 0x21ec38786ed0e2e 0x58c29585d10e1a))) (q (q (w 0x3343b28775001a 0x4cc03b813302de 0x37417987648063 0x5ac01c80cd01a2) (w 0x191c099876f0046 0x58c29585d10e2e 0x11a42354077801a 0x12e2e485110096)) (q (w 0xc43b180770eda 0x4cc00684190266 0xc40a2883e8063 0x7ea03bc00d0a4a) (w 0x9742208075105a 0x24e01881dd0126 0x220203bc52300ee 0x184a00dc1350036))))))))) (q (q (q (q (q (q (q (q (w 0x7ac11685190ade 0x20fc03a810c817f 0x3429285230062 0x344040801a819b) (w 0x6dc3c480cb08e2 0x4c401185f306ee 0x3401881e100ea 0x15f4309805e8037)) (q (w 0x1274436887b050a 0x36c18f86930316 0x89c05f405f8c2a 0x21ec35a8967006e) (w 0xd8c34988e510da 0x15406381908103 0x102400783d50bda 0x11541f940bf8062))) (q (q (w 0x18241da40d1879e 0x5d4046810b07ba 0xab44a781b9037a 0x2ea405f40dd897e) (w 0x102406380dd061e 0x203442084f50102 0x12fc2de800d03c2 0x206150800f0bda)) (q (w 0xf540a6827d0099 0x44c09b80df00aa 0x259c4b781eb01ea 0x2c2026c03100ea) (w 0x74c014845f1396 0x9bc06081bd04fe 0xec03a880d129e 0xc412f800d03c2)))) (q (q (q (w 0x37c0a781748077 0x20b428380288163 0xa60ea814d0472 0x2c4014804100a9) (w 0x1acc01d830f0972 0x134350886d11ca 0x17b404085a50142 0x1e2425f80d1001e)) (q (w 0x211c2de82a100be 0x203403a81e10036 0x149403b85231082 0x8240668031001a) (w 0x2e0200dc031019a 0x4c401180950002 0xdc15686470062 0x174438b86a906c6))) (q (q (w 0x3c44034001801a 0x68c0824029902e 0x2bd40f0403780ea 0xee00685e30aaa) (w 0x1e9408a823305e1 0x174438b8647012a 0x8ea020c031001a 0x1e24018801900d2)) (q (w 0x27c2e581dd0082 0x1744387886f0076 0x13200cc00d107e 0x1d40d1804181a2) (w 0x6440680010f12 0x1aa4437803b013e 0xc42e887170e1e 0x6600d883f001a))))) (q (q (q (q (w 0xc401bc7c7006d 0x78400640198032 0x1360ce80928077 0x1e2401880750081) (w 0x1c5c354819d0002 0x203400d800d0ba2 0x6e01d8019009a 0xc400d82090031)) (q (w 0x1a3200cc00d091a 0x20f41a180b3048a 0xc4098802306d2 0x1aec190800d0bc6) (w 0x288c387886f0e2e 0xc842fc841506d2 0x21bc00685e315ea 0x136404c401b8e1e))) (q (q (w 0x3201dc22f022e 0x73c1c24041812a 0x11a41c880c905de 0xd6a026c5cd057e) (w 0x2e7a02fc0190502 0x25bc14f879d051a 0x15400680190062 0x3d408881170d52)) (q (w 0x174409b8b230e2e 0x1a6018815b001a 0x1de00685cf0c59 0x1840898a7100f1) (w 0x47409a82dd0262 0xc2030c0690062 0xc406f80e5073a 0x6c3c9406180c2)))) (q (q (q (w 0x1aec3b4805f0082 0x1a600685d10e2e 0x1a43bb89ad0f5d 0x21ec174870f00c2) (w 0x3423c85d10e1a 0x70c54f813680d3 0x8c020878103d2 0x1c5c32380310262)) (q (w 0x1e600680190ba2 0x2063bb80010f39 0xda403c832f0f01 0x1c5c35480810082) (w 0x1744386887b05d2 0x4744944079801a 0x941f740818062 0xcec24484e50146))) (q (q (w 0x4742e68031075e 0xda40aa87390102 0x10401887170d76 0x9600680190ba2) (w 0x1ce401280710061 0x1aec020836902aa 0x3400c85d10e2e 0x9623c806100f2)) (q (w 0x24e00c821d0019 0x6f405e83bf0119 0x32c2eb82cf0f4e 0xc7c049873b0102) (w 0x173408e80250eee 0x1c5c323806900f2 0x11e400680190ba2 0xc40a380610062)))))) (q (q (q (q (q (w 0x13143e98512804b 0x32c0a988331186 0x3d408081371412 0xab41b882e305c2) (w 0xc40988023100e 0x1c5c32386a91042 0x942e8870d10f6 0xbd2030c00d0032)) (q (w 0x5d42d98159060a 0xfc01e854d090e 0x17341d7800b07b2 0xc2034c11d026a) (w 0x1dc277407980d6 0x277c244808f00fe 0x4742e683af00aa 0x1a403c80778062))) (q (q (w 0x18408e8135061e 0x1e601280310f3e 0x96c2d980b50bdd 0xf40348871090e) (w 0x17341d7800b007e 0x1e7c030811d026a 0x1e42fc84a30062 0x1c3c43788270bc6)) (q (w 0x2e00680250ba2 0xf6002801d10e1 0x17e4251800b00ee 0x21bc41385e300f2) (w 0xebc00685d10e1e 0x1842e6811d026a 0x2e01280310f3e 0x12fc01e806907dd)))) (q (q (q (w 0x17341d781350016 0xc43cf8061023a 0x4745b4403f804a 0xc43cf806100d3) (w 0x18242154077804a 0x3c04789f907be 0x277c19889bd02da 0xf401f807700aa)) (q (w 0xebc09a800b097e 0x1e7c030811d0b9a 0x182005c031004a 0x394012879f0446) (w 0xc401d80310016 0x17ac18b83e08017 0xb8404581010a26 0x8c156837105c6))) (q (q (w 0x1aa438780310262 0x3400c85d10e2e 0xf603480308077 0xfe018806b07dd) (w 0xc408e8135007a 0x20843cf803b100e 0xf6012800b0f06 0x173405e83d10781)) (q (w 0x1e0c01d8807023a 0xc401288210016 0xf400584e48077 0x1e7c01d83ee8017) (w 0xfc018800b004a 0x51c018400b8016 0x64006852b0016 0x13142d78a588017))))) (q (q (q (q (w 0x7ac07a8ad5114e 0xf442e4895910ee 0x1e9c13987ae804b 0xce41db802506e2) (w 0x1bb438b86a90292 0x1744386887b0e1e 0xc4078800d0032 0x963e3808f0016)) (q (w 0xce4407896904a1 0xe2401280290292 0x1c3c37680310016 0x23c00680190ba2) (w 0xfe4018400b8f8e 0x3400c852b0016 0x112005c031028e 0x113c013402581a6))) (q (q (w 0x17842f4818508a2 0x7a42de82b50352 0x70c2898445035a 0x19ac11e88c30072) (w 0x2e9c56384bf0d0e 0x82c1c980ab0622 0xa3c00082c303de 0x35c06c896706c6)) (q (w 0x4c4011884103c2 0x191c35d870d0062 0x30c0f387150e06 0x2c2e887170d52) (w 0x60b2800d0032 0x1c409a80df0301 0xc3c153823b0062 0xda45cf8bc903a6)))) (q (q (q (w 0x1c5c35d80010062 0x340f0828f0ba2 0x211c05584bf0032 0x54402c40278016) (w 0x45400581810542 0x425f80310106 0x135402c4029814a 0x2c5a783650106)) (q (w 0x97c01481d3097e 0x2c42380ab004e 0xd2402481d2804f 0x4c40118369173e) (w 0x12fc386887b0062 0x71438786ed0156 0x3400585d1051e 0x52c36f40298032))) (q (q (w 0x32c3b886710b1a 0x21ec32382dd026a 0xcc027820f0e1a 0x262414781c50432) (w 0x642e887170d02 0x1114014825f022a 0x210400681e1004e 0xc4000800b108e)) (q (w 0x13542068058804f 0x1c543818b4f01e6 0x2c0e9800d0ba2 0x45404b86910272) (w 0x97c0e9835917a6 0x175c3b88bc900be 0xc7c0208093055e 0xa3c0138a1501b6))))))) (q (q (q (q (q (q (w 0x1c5c35d864703c2 0x6401888470ba2 0x2c4208001001a 0xa3c0da8aac8003) (w 0x3b400d80bb06ba 0x1c5c38686bb10f6 0x26742e884a50956 0x90c40e8321015e)) (q (w 0x6401881310046 0x17cc0058841001a 0x14ac006848d0002 0x1daa000c00d0032) (w 0x82005c0010206 0x36000854b01ce 0x6602e806700a9 0x76a00dc00105ad))) (q (q (w 0x416c40278002 0xc600082d08053 0x3a2019c00101c1 0x420140398002) (w 0xf600084068077 0xd4201fc001056d 0x421040418002 0x166000845a8093)) (q (w 0x29a02ec00108e5 0x4186405f8002 0x1a6000812480c3 0x12da035c0010941) (w 0x425d40778002 0x1fe000822a80f3 0xc6a040c0010981 0x427840838002)))) (q (q (q (w 0x23600084fe8117 0x155a049c0010a65 0x42b040958002 0x2660008574812f) (w 0xeca008c0010021 0x40ca40a18002 0x29600083a68147 0x7a053c0010589)) (q (w 0x4073401f8002 0x2c600082528157 0x1372059c00105a5 0x40eb40b58002) (w 0x2f600081088177 0xaa205fc00105fd 0x40d340c18002 0x560008014818f))) (q (q (w 0x43a064c0010531 0x40a040cb8002 0x346000817a819b 0x792069c001025d) (w 0x416a40d78002 0x36e00082bc81b3 0xb2206ec00101d5 0x5841c940018002)) (q (w 0x2fe206fc363171e 0x1742d1808b121a 0x17605d803d02e2 0xb0402a8033026d) (w 0x92019c2a30102 0x174c05582a715d6 0x1be037828a804b 0x2063c88065047d))))) (q (q (q (q (w 0x22e3d780cf0f3d 0xcca05dc02b0af5 0x124406d40e1897e 0x2a9c0bf82f881cb) (w 0x11844d3886281cf 0x18b417b808081d3 0x2062f981310712 0x2cc402a82ab01b9)) (q (w 0x4d407a81110236 0x6c2075c0ab097e 0x163449b40ed8286 0x21b41b181ed169a) (w 0x29fc0a540f190f6 0x1bc0808687078e 0x2212037c3710516 0x13ac04e844d0946))) (q (q (w 0x22dc26284c909da 0x2761b185e31162 0x12c24684910015 0x1eb403a80d28017) (w 0x2cec1a040d38ee6 0x34c05e80c9104a 0x21407f805d0ee6 0x3ce005804b042e)) (q (w 0x3ca080c29b0585 0x174005804b00f6 0x12c00581010be6 0x11f422f841680bb) (w 0x10bc266805b0c82 0x1b202dc363020e 0x16c3d68afb17b2 0x14bc247803d0ee6)))) (q (q (q (w 0x17cc316834109ea 0x118c14783350712 0x1740058101042e 0x225201ec02b0096) (w 0x2c422857b017a 0x2ea005c03d0096 0x12c00585390d36 0x6641c9400b807a)) (q (w 0xa44048403d86c2 0x12fc316829680b7 0x2f2418780250356 0x1c5c3c087450d76) (w 0x20542e889ef173e 0xac1b4828f0712 0x2d22012c0db0ec6 0xac40a405d851e))) (q (q (w 0x2e005804b0186 0xd6417783691591 0x2e008800a8097 0x1d4a008cb510f21) (w 0x9c0ab406d8ad2 0x4a403c82ef00aa 0x9e06b85cd007e 0x16604a805900a9)) (q (w 0x12e2e6803f0095 0x2cc02a80c70061 0x1ee2e280d080f3 0xa2046c11d0119) (w 0x120c2b281270166 0x3604a800c8053 0x29c409d8a09043d 0x16243584091822e)))))) (q (q (q (q (q (w 0x14a400b81c7008a 0x116175806a802f 0x28c01c804700a9 0x173408e808d0196) (w 0x11e01987a48073 0x1443d68b3b0f21 0x2ac09b40518122 0x4740258011011b)) (q (w 0xe42008c815002a 0x35c041805503ba 0x1a2048c03b007e 0x10c0488123039e) (w 0x4b2021c03f019a 0x28e54c81530f6a 0x2cc4f0804d00a9 0xbc1d6404d81ae))) (q (q (w 0x251413488f0805f 0x93c31c86871122 0x4fa059c36901f6 0x11e405640bb89b2) (w 0x1d6405e879e815b 0x1d5c05e87828187 0x1dbc05e88208197 0x209405e8772819b)) (q (w 0xf4c0d18ada81a3 0x1e4031876b0006 0x29404a80410192 0x9440640038016) (w 0x22d41db83da804b 0x21ec00c84c507da 0x1c3439b84e90dda 0x17445cf808f0e1e)))) (q (q (q (w 0x1db43b983d10f8e 0xa3c012800d0ed6 0x12fc04a800314ee 0x2c052803b0082) (w 0x91c073807e8007 0x3c45e483b70e96 0x117c01b83ed051e 0x1bb443d83d100e2)) (q (w 0x1c3439c86bb0d52 0x174412b87170e1e 0x1e443c0878d0a4a 0xc3c587890eae) (w 0x1402001c00b06d2 0x124a006c1c10ab2 0x4a00cc1690d56 0xedc006801901da))) (q (q (w 0x20fc01b876c8027 0xae402a40198016 0xc3c05a845f017e 0x236c41e81a30e9a) (w 0x1c61b480a7042e 0x1c42928037042d 0x1cc1f940718032 0x1f1c0d18737011e)) (q (w 0x1dcc29288db07a2 0xda400c80710ed6 0xce2038c1990033 0x1dcc3e3808f0026) (w 0x26c2e8884d042e 0x21ec07886ed11ee 0xf435986b50d6e 0x1c453b828f004a))))) (q (q (q (q (w 0x2c052803b0006 0x1e54440854e8007 0x3ac0508595003a 0x204c3bb80410156) (w 0x2c1b187a50076 0x3d407484768027 0xc8c19c828b076e 0x5c04780df00a6)) (q (w 0xdc3e3828f1792 0x1c5c35486bb06c6 0x21ec38786ed1142 0x172429285d10e1a) (w 0x1c34354887b0026 0x1ea429285d10e2e 0x1e943d6879d0eb2 0x2c00180a50f4e))) (q (q (w 0x20a009c0330007 0x4845e48565061e 0x1c5c35d813d07a2 0x1dcc26c85250ba2) (w 0xec009876b0eda 0x2c1b18003014a 0x20340a387628027 0x1342001c0030026)) (q (w 0x13b404e808f092a 0x6243728037051e 0x21bc43d81bb062a 0x1c3c38684c50d76) (w 0x15142b985710e2e 0xd8c30585d11446 0x7617b87908027 0x4c012c52b006d)))) (q (q (q (w 0xe242f9862d003a 0x288c1b7899c8027 0x142012c025003b 0xc9c012884d0c06) (w 0xe242f9862d0026 0x288a009c00b06c6 0x1554292828906de 0xd8c009883f042e)) (q (w 0xc2f9862d0046 0x99a009c00b0712 0x1c3c012c315064a 0x17441cf85730ae2) (w 0x25a4019c5250426 0x2c1c5880f102a 0x77c2b98024807b 0x1744109839f0e1e))) (q (q (w 0x1dbc3b985550a4a 0x8c01e80130eda 0xe00580030bc6 0x1e92009c5730931) (w 0x5403a8b890032 0x1d2c02340198006 0x20fc2928019051e 0xc01d801507f2)) (q (w 0xec01c40198016 0x9400c8216804b 0x11200cc0030712 0x2441878069165a) (w 0x1daa01cc5cd002a 0xbac3ac84d915aa 0x1aec01c828f0e96 0x1dcc29285d10e2e)))))))) (q (q (q (q (q (q (w 0x5400c876b0eda 0x1e2a00cc00b0006 0x15cc2b8870f04ce 0x17441938315064a) (w 0x44101801d0c16 0x474000808d06b2 0x600582dd0b9a 0x2bc14480130425)) (q (w 0x20fc10b85550a4a 0xc16e838b0046 0x460058019014a 0x1db43b985550065) (w 0x18b405280110002 0xc16e838b0032 0xac00580230712 0x1382001c4910003))) (q (q (w 0x28c27984c507ca 0x2dc3d68adb01fa 0xf443e3813d0346 0xc40a80010262) (w 0x38403240118016 0x4c402e88c10f5a 0xa0c1fb4013851e 0x164426784c90c76)) (q (w 0x16c327887503de 0x1e4403281728033 0x1eb426c80e10906 0x195c07c8ab10032) (w 0x21b443d86ed0cfa 0x4c35986b50d6e 0x2134062813107a2 0x29dc147836310a2)))) (q (q (q (w 0x634008800b102a 0x2e2008c0010006 0x22c44738a910d12 0x1acc35a887b10de) (w 0x2052009c5550bc6 0x400880030102 0x2440af80428023 0x1740c987ac8033)) (q (w 0x63400880010032 0x13c0ae40198006 0x3d44f08883018e 0x1e440e7806b05da) (w 0x35c048805900d2 0x9ea00ec5cd007e 0x4ac56182050912 0x372011c5cd007e))) (q (q (w 0x2ad40594033897e 0x15c0cd80f501ee 0xce02080328073 0x3d401c83010905) (w 0x2ac41a9819b0382 0xb400d4039851e 0xfc03383ed1556 0x8c02a8345011e)) (q (w 0xe43a9401b93be 0x15401980d50036 0x5401f81310046 0x12441b82dd0716) (w 0xf444ef867d10f6 0x7453b86b3109a 0x63400c86b70cae 0x2c00880030002))))) (q (q (q (q (w 0x1eb426c811e8033 0x4400183d10032 0x13400280788033 0xc3c1938791004e) (w 0xe2406b804b127a 0x21342aa85e3002a 0x10c45fe40058016 0x21bc3818a9117de)) (q (w 0x1eb402e86b50d72 0x20dc15887910176 0x178c00a828714ee 0x1554002828f0396) (w 0x64001800b109a 0x400882dd0716 0xc42240018056 0x1d92000c0010056))) (q (q (w 0xe05280cf006e 0x1601a80250ec9 0x2c42780cf103d 0x27c24880028023) (w 0x21c00080ef0002 0x1eaa001c001013e 0xa2c03780f5156a 0x23c19c83b7001a)) (q (w 0x1c5c35487c707a2 0x1c3443d870f0dda 0x5c1b885270ba2 0x21ec38786ed06e2) (w 0x4429385d10e1a 0x340a3808a801b 0x31405280cf0eca 0x21ec04d809f0922)))) (q (q (q (w 0xc29385d10e1a 0x407280010022 0x63424f80ee8007 0x404f8003001b) (w 0x124400280a48007 0xe0018001013e 0x16741e0846b001d 0x277c071808300c2)) (q (w 0x173401f87c707a2 0x27c001800c800b 0x12443b640038002 0x84018400d817a) (w 0x1e0c3b280ab14e2 0xe7c0b3830f0922 0x208416585550ba2 0xc0628001103e))) (q (q (w 0x2c00680118016 0x534049801e801b 0x68c3e383d10402 0x84c0b3856f0eae) (w 0xe7c18780bd019a 0x5e29285d10aaa 0x147c26b80c10811 0x46404480630146)) (q (w 0x17240d1813d07a2 0x31424880168033 0xc008800d0002 0x424880d8801b) (w 0x96406140118016 0x1f1c007826b0c0a 0x4065800316c6 0x406680db02ce)))))) (q (q (q (q (w 0x2a44251852b018a 0x24e4387886f0022 0x362488003001a 0x3e000807b01a1) (w 0x2c4268099103d 0x403d8824802f 0x1314257848a8037 0x1eb405880a30f22)) (q (w 0x4f408c80190112 0x26440a80170346 0x3400781310036 0x2092007c0030002) (w 0x71c1e340198056 0x2a3c2c882b309fa 0x21bc3188a8901f2 0x1cd439786a90dda))) (q (q (w 0x1eb4262837110c2 0x149c251826b09d2 0x6e047809910a2 0x240fe827500f9) (w 0x4844dd8a8b049a 0x22a43d6856f09b2 0x23c1e888150916 0x2a4438e887b0f8e)) (q (w 0x22c40f5842c8013 0xa200ec3710c62 0x743d68121005e 0x2c400484c50742) (w 0x23c1e88099102a 0x21ec39486a90f8e 0x1b2004ca910e3a 0x93426181eb15c6)))) (q (q (q (w 0x15bc26c81211376 0x17cc24588a90f5a 0x23c1e880d10a4e 0x21ec39486810f8e) (w 0x7e00b8a910e3a 0x2b8c02780a90ea5 0x26ec1db84c307da 0x3d43d684770242)) (q (w 0x2a64241801d08c2 0x1e4406a801f098a 0x196c43d86cf0012 0x1ca438e87230d52) (w 0xf44047801b1522 0x205405e85f30f8e 0x5c00c809901a2 0x4006800f018a))) (q (q (w 0xc3c00240098006 0x442aa8525073e 0x62001c0090006 0x17c002400d8002) (w 0xfc001800d05ce 0x40f040038012 0x600182170006 0xac4264003891a)) (q (w 0x1dca002c00b0006 0x34a004c0030192 0x11e40048341071a 0x2601580030002) (w 0x26004848f0001 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,86),(1,121),(2,100),(3,609136623999638260204197675048),(4,532520),(5,229),(9,97020909187529508926267454),(10,12281454625),(21,249),(31,1499315),(59,15235252388),(66,2072663),(75,104465886863513),(86,136347764326487),(92,37783027517574217451651116),(98,1491011),(99,11074052136),(100,10537345064),(104,136347495432216),(127,1015895),(209,1908776),(217,100617260753055),(229,563009331411771440),(238,12282290216),(307,69288544843963920460318155008721141804),(416,136353804419100),(531,4612181471567781806128),(693,4612140917727907209264),(1079,3416445),(1090,37783433354957087375491120),(1098,136349643374679),(1115,1720443783441031223),(1117,4612077867332318527519),(1277,17181573215),(1327,1720443782971244575),(1352,208915598712924),(1514,9150409306713055330424),(1548,1108013066849992870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696166 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0x1cbc22689fb116d 0x15c405c8267110a 0x15ac21383250ae6 0x214440a862d06c6) (w 0x178c0428389018a 0x3fc2aa828f0396 0x1400080030a4e 0x342002c02b0012)) (q (w 0xc0008009891e 0x2002c02b000a 0xd02006c003015a 0x123c25787730192) (w 0x297c397886f1522 0x34426800108f2 0xfc0ee82ed06b2 0x2c00280030b96))) (q (q (w 0x31c0038076801f 0x1eb40d98bd51832 0x7740d182f1001e 0x1401f80030b96) (w 0x5414788ba800f 0x1c00680050002 0x3e00180010012 0x20dc42880130725)) (q (w 0x54001800d109a 0x2c003828f000a 0xd6404b8894800f 0x1eb40008005000e) (w 0x40048003001e 0x2b0006 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h42 h44 h56 h58 h59 h63 h64 h80 h92 h100 h106 h112 h115
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u51 := (R u115 Z2594 115)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4045,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u115 Z980 115),(R u101 Z1894 101),Z3187⟩,⟨Z288,Z1187,(R Z2217 u108 108),Z3515⟩,⟨Z524,(R u85 Z1481 85),(R Z2567 u58 58),Z3828⟩,⟨Z746,Z1596,(R (R u56 Z2881 56) u64 64),Z3945⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4073,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1037 u92 92),(R u101 Z1937 101),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨(R Z349 u69 69),(R Z1230 u120 120),Z2325,Z3574⟩,⟨Z551,Z1513,(R u115 Z2646 115),Z3875⟩,⟨Z788,(R (R Z1657 u80 80) u92 92),(R u121 Z2935 121),Z3967⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4127,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1077 21),(R u101 Z1996 101),Z3333⟩,⟨(R u65 Z443 65),(R u121 Z1280 121),Z2375,Z3666⟩,⟨Z619,Z1537,Z2700,Z3900⟩,⟨Z896,(R u100 Z1751 100),(R u121 Z2981 121),Z3990⟩⟩,⟨⟨(R u100 Z176 100),Z1128,Z2064,Z3456⟩,⟨Z488,(R (R Z1364 u28 28) u59 59),(R u112 Z2464 112),Z3752⟩,⟨Z687,Z1559,Z2778,Z3923⟩,⟨Z929,(R u100 Z1850 100),Z3105,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4051,(R u65 Z23 65),(R u65 Z23 65)⟩,Z989,(R u101 Z1901 101),Z3199⟩,⟨(R Z297 u69 69),(R u56 Z1195 56),(R Z2221 u108 108),Z3522⟩,⟨Z532,(R u85 Z1490 85),Z2588,Z3835⟩,⟨Z763,Z1606,(R u57 Z2923 57),Z3951⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4083,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1041 u92 92),(R u101 Z1941 101),(R u112 Z3306 112)⟩,⟨Z379,(R Z1234 u120 120),Z2339,Z3579⟩,⟨Z557,Z1517,Z2662,Z3879⟩,⟨(R Z799 u48 48),(R u37 (R u1 Z1672 1) 37),(R u121 Z2939 121),Z3975⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4142,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1085 21),(R u101 Z2000 101),Z3341⟩,⟨Z455,(R (R Z1311 u28 28) u58 58),(R u63 Z2398 63),Z3694⟩,⟨Z647,Z1541,(R u37 (R u21 Z2720 21) 37),Z3904⟩,⟨Z901,Z1765,(R u121 (R u115 Z3039 115) 121),Z3998⟩⟩,⟨⟨Z181,(R u21 Z1142 21),(R u121 Z2106 121),Z3465⟩,⟨Z499,Z1384,(R u112 (R (R Z2483 u80 80) u108 108) 112),Z3774⟩,⟨Z703,(R u63 Z1563 63),Z2799,Z3927⟩,⟨Z934,(R u100 Z1863 100),(R u63 (R u57 Z3117 57) 63),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4059,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1010 u28 28),(R u37 Z1911 37),Z3206⟩,⟨Z331,(R u56 Z1201 56),(R u44 (R u42 Z2239 42) 44),Z3531⟩,⟨Z542,Z1501,Z2592,Z3860⟩,⟨(R Z772 u80 80),(R Z1630 u64 64),(R u57 Z2927 57),Z3958⟩⟩,⟨⟨⟨Z87,Z4092,Z87,Z87⟩,(R u85 Z1062 85),(R u37 Z1961 37),Z3318⟩,⟨(R Z404 u80 80),(R u57 Z1245 57),Z2349,Z3602⟩,⟨Z565,Z1521,(R u115 Z2677 115),Z3883⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1698 65) 101),(R u121 Z2943 121),Z3981⟩⟩,⟨⟨⟨Z149,Z4156,Z149,Z149⟩,(R u85 Z1105 85),(R u56 Z2027 56),Z3395⟩,⟨(R u42 Z469 42),(R Z1335 u92 92),(R Z2404 u48 48),Z3713⟩,⟨Z657,Z1545,(R u101 (R u85 Z2746 85) 101),Z3913⟩,⟨Z921,(R u115 (R u100 Z1799 100) 115),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4007⟩⟩,⟨⟨(R u100 Z185 100),(R u85 Z1159 85),(R u44 (R u42 Z2130 42) 44),Z3495⟩,⟨(R Z510 u106 106),(R Z1391 u92 92),Z2488,Z3780⟩,⟨(R Z718 u80 80),(R u63 Z1572 63),(R u63 (R u56 Z2814 56) 63),Z3935⟩,⟨(R Z959 u51 51),(R (R u100 Z1868 100) u108 108),(R Z3155 u127 127),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4065,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1015 u28 28),(R u101 Z1932 101),Z3210⟩,⟨Z343,Z1219,(R u101 Z2311 101),Z3568⟩,⟨Z546,Z1507,(R u115 Z2642 115),Z3866⟩,⟨Z780,Z1641,(R u121 Z2931 121),Z3963⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4098,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1068 85),(R u101 Z1986 101),Z3325⟩,⟨Z429,(R u121 Z1268 121),Z2365,Z3617⟩,⟨(R (R Z615 u92 92) u108 108),Z1530,(R u100 Z2687 100),Z3896⟩,⟨(R u85 (R u65 Z873 65) 85),(R u42 Z1729 42),(R u121 Z2974 121),Z3985⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4165,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1109 85),(R u112 (R u100 Z2048 100) 112),Z3437⟩,⟨Z476,Z1339,(R u112 Z2415 112),Z3722⟩,⟨(R Z670 u69 69),Z1553,(R u56 Z2766 56),Z3919⟩,⟨Z925,Z1809,(R (R Z3101 u92 92) u108 108),Z4013⟩⟩,⟨⟨Z262,(R u85 Z1169 85),Z2170,Z3508⟩,⟨Z515,(R u21 Z1452 21),Z2551,Z3817⟩,⟨(R Z723 u80 80),Z1584,(R u56 Z2862 56),Z3941⟩,⟨(R u115 Z969 115),(R u101 Z1889 101),(R (R Z3181 u58 58) u64 64),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4047,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u115 Z981 115),(R u101 Z1895 101),Z3195⟩,⟨Z291,(R u56 Z1189 56),(R Z2218 u108 108),Z3517⟩,⟨Z528,(R u85 Z1482 85),Z2579,Z3829⟩,⟨Z747,(R Z1601 u127 127),(R (R u56 Z2883 56) u64 64),Z3946⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4074,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1038,(R u101 Z1938 101),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R Z352 u69 69),(R Z1231 u120 120),Z2329,Z3575⟩,⟨Z554,Z1514,Z2647,Z3876⟩,⟨Z789,(R (R Z1658 u80 80) u92 92),(R u121 Z2936 121),Z3968⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4128,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1078 21),(R u101 Z1997 101),Z3335⟩,⟨(R u65 Z447 65),Z1282,(R Z2380 u106 106),Z3668⟩,⟨Z621,Z1538,(R u37 (R u21 Z2710 21) 37),Z3901⟩,⟨Z897,(R u100 Z1754 100),(R u121 (R u115 Z3027 115) 121),Z3991⟩⟩,⟨⟨(R u100 Z177 100),Z1129,(R u57 (R u42 Z2067 42) 57),Z3458⟩,⟨Z491,(R (R Z1365 u28 28) u59 59),(R u112 Z2469 112),Z3756⟩,⟨Z694,(R u63 Z1560 63),Z2796,Z3924⟩,⟨Z930,(R u100 Z1851 100),(R u63 (R u57 Z3106 57) 63),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4052,(R u65 Z25 65),(R u65 Z25 65)⟩,Z990,(R u101 (R Z1904 u69 69) 101),Z3200⟩,⟨(R Z298 u69 69),(R u56 Z1197 56),Z2222,Z3524⟩,⟨Z534,(R u85 Z1493 85),Z2589,Z3854⟩,⟨Z765,Z1620,(R u57 Z2924 57),Z3953⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4084,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1957,(R u112 Z3309 112)⟩,⟨Z386,Z1235,(R u42 Z2346 42),Z3591⟩,⟨Z558,Z1518,(R u56 Z2665 56),Z3880⟩,⟨Z830,(R u37 (R u1 Z1677 1) 37),(R u121 Z2940 121),Z3976⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4143,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1102,Z2009,Z3351⟩,⟨Z459,(R (R Z1312 u28 28) u58 58),(R u63 Z2399 63),Z3707⟩,⟨Z648,Z1542,(R u101 (R u85 Z2736 85) 101),Z3905⟩,⟨Z904,Z1783,(R u121 (R u115 Z3040 115) 121),Z4001⟩⟩,⟨⟨(R u100 Z182 100),(R u85 Z1156 85),(R u121 Z2109 121),Z3473⟩,⟨Z502,(R Z1388 u92 92),(R u112 (R (R Z2484 u80 80) u108 108) 112),Z3775⟩,⟨Z704,(R u63 Z1566 63),(R Z2802 u120 120),Z3930⟩,⟨Z936,(R (R u100 Z1865 100) u108 108),(R u63 (R u57 Z3118 57) 63),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4060,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1011 u28 28),(R u37 Z1912 37),Z3207⟩,⟨Z333,(R u56 Z1202 56),(R (R u44 (R Z2248 u36 36) 44) u48 48),Z3563⟩,⟨Z543,Z1503,Z2593,Z3861⟩,⟨(R Z773 u80 80),(R (R Z1631 u28 28) u64 64),(R u57 Z2928 57),Z3959⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4093,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1064 85),(R u37 Z1970 37),Z3321⟩,⟨(R Z405 u80 80),(R u57 Z1248 57),(R Z2353 u48 48),Z3614⟩,⟨(R Z586 u28 28),Z1525,(R u115 (R u100 Z2681 100) 115),Z3885⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1703 65) 101),(R u121 Z2944 121),Z3982⟩⟩,⟨⟨⟨Z153,Z4157,Z153,Z153⟩,(R u85 Z1106 85),(R (R Z2033 u36 36) u48 48),Z3401⟩,⟨Z471,(R Z1336 u92 92),(R u112 Z2409 112),Z3715⟩,⟨(R Z666 u69 69),Z1546,Z2753,Z3915⟩,⟨Z922,(R u100 Z1800 100),Z3089,Z4008⟩⟩,⟨⟨(R u100 Z186 100),(R u85 Z1166 85),(R u44 (R u42 Z2132 42) 44),Z3500⟩,⟨(R Z511 u106 106),(R Z1392 u92 92),(R Z2511 u51 51),Z3782⟩,⟨(R Z719 u80 80),(R u63 Z1573 63),(R u63 (R u56 Z2815 56) 63),Z3937⟩,⟨(R Z962 u51 51),(R (R u100 Z1869 100) u108 108),Z3158,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4066,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1018,(R u101 Z1933 101),(R u63 Z3231 63)⟩,⟨Z344,Z1220,(R u101 Z2317 101),Z3569⟩,⟨Z547,Z1510,(R u115 Z2643 115),Z3868⟩,⟨Z782,(R (R Z1653 u80 80) u92 92),(R u121 Z2932 121),Z3964⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4099,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1069 85),(R u101 Z1987 101),Z3327⟩,⟨(R u65 Z434 65),(R u121 Z1271 121),(R u112 Z2369 112),Z3619⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z1532,Z2688,Z3897⟩,⟨(R u85 (R u65 Z875 65) 85),(R u42 Z1730 42),(R u121 Z2976 121),Z3986⟩⟩,⟨⟨Z172,(R u85 Z1110 85),(R u100 Z2050 100),Z3439⟩,⟨(R u42 Z478 42),(R Z1340 u92 92),(R u112 Z2417 112),Z3726⟩,⟨Z671,Z1556,(R u56 Z2767 56),Z3920⟩,⟨Z926,(R u115 Z1811 115),(R (R Z3102 u92 92) u108 108),Z4014⟩⟩,⟨⟨(R Z270 u5 5),(R u85 Z1170 85),(R u44 Z2177 44),Z3509⟩,⟨Z517,(R u21 Z1461 21),(R Z2562 u58 58),Z3823⟩,⟨Z724,Z1585,(R u56 Z2863 56),Z3942⟩,⟨Z970,(R u101 Z1890 101),(R Z3182 u64 64),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4048,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u115 Z982 115),(R u101 Z1896 101),Z3196⟩,⟨Z293,(R u56 Z1191 56),(R Z2219 u108 108),Z3519⟩,⟨Z529,(R u85 Z1487 85),Z2583,Z3830⟩,⟨Z749,(R Z1603 u127 127),(R (R u56 Z2884 56) u64 64),Z3947⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4076,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1039 u92 92),(R u101 Z1939 101),(R u112 Z3302 112)⟩,⟨Z353,(R Z1232 u120 120),(R u42 Z2335 42),Z3577⟩,⟨Z555,Z1515,(R u56 Z2658 56),Z3877⟩,⟨Z791,Z1659,(R u121 Z2937 121),Z3971⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4130,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1080 21),(R u101 Z1998 101),Z3337⟩,⟨(R u65 Z449 65),Z1288,Z2382,Z3670⟩,⟨Z622,Z1539,(R u37 (R u21 Z2716 21) 37),Z3902⟩,⟨Z898,Z1757,(R u121 Z3028 121),Z3992⟩⟩,⟨⟨Z178,(R u21 Z1131 21),(R u57 (R u42 Z2074 42) 57),Z3460⟩,⟨Z496,(R (R Z1366 u28 28) u59 59),(R u112 Z2475 112),Z3757⟩,⟨Z697,Z1561,Z2797,Z3925⟩,⟨Z932,(R u100 Z1854 100),(R u57 Z3111 57),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4055,(R u65 Z26 65),(R u65 Z26 65)⟩,Z992,Z1905,Z3203⟩,⟨Z305,Z1199,(R u44 (R u42 Z2226 42) 44),Z3525⟩,⟨Z539,Z1496,Z2590,Z3858⟩,⟨Z768,(R (R Z1628 u28 28) u64 64),(R u57 Z2925 57),Z3955⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4087,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1060 85),Z1958,(R (R Z3312 u120 120) u127 127)⟩,⟨(R Z401 u80 80),(R u57 Z1239 57),(R u42 Z2347 42),Z3596⟩,⟨Z559,Z1519,(R u115 Z2675 115),Z3881⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1678 1) 37),(R u121 Z2941 121),Z3978⟩⟩,⟨⟨⟨Z139,Z4145,Z139,Z139⟩,(R u85 Z1103 85),Z2011,Z3357⟩,⟨Z465,(R Z1313 u58 58),(R u63 Z2401 63),Z3708⟩,⟨Z650,Z1543,(R u101 (R u85 Z2742 85) 101),Z3908⟩,⟨Z906,(R u100 Z1796 100),(R u121 Z3041 121),Z4002⟩⟩,⟨⟨(R u100 Z183 100),(R u85 Z1157 85),(R Z2112 u106 106),Z3488⟩,⟨(R Z507 u106 106),(R Z1389 u92 92),(R u112 (R (R Z2486 u80 80) u108 108) 112),Z3776⟩,⟨Z705,(R u63 Z1569 63),(R Z2803 u120 120),Z3932⟩,⟨Z941,(R (R u100 Z1866 100) u108 108),(R u121 Z3137 121),Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4062,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1013 u28 28),(R u37 Z1913 37),Z3208⟩,⟨Z334,Z1213,Z2276,Z3564⟩,⟨Z544,Z1504,(R u115 Z2630 115),Z3862⟩,⟨(R Z775 u80 80),(R (R Z1632 u28 28) u64 64),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3961⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4094,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1065 85),(R u37 Z1972 37),Z3322⟩,⟨Z406,(R u57 Z1251 57),(R u112 Z2358 112),Z3615⟩,⟨(R (R Z613 u80 80) u108 108),Z1527,(R u115 Z2682 115),Z3886⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1704 65) 101),(R u121 Z2945 121),Z3983⟩⟩,⟨⟨⟨Z155,Z4158,Z155,Z155⟩,(R u85 Z1107 85),(R u112 (R u100 Z2042 100) 112),Z3427⟩,⟨(R u42 Z472 42),(R Z1337 u92 92),(R u112 Z2412 112),Z3716⟩,⟨(R Z668 u69 69),Z1548,(R u56 Z2764 56),Z3916⟩,⟨Z923,(R u115 (R u100 Z1801 100) 115),(R Z3099 u108 108),Z4011⟩⟩,⟨⟨(R u100 Z187 100),(R u85 Z1167 85),(R u42 Z2135 42),Z3501⟩,⟨Z512,Z1393,(R u121 (R u115 Z2516 115) 121),Z3783⟩,⟨(R Z720 u80 80),Z1580,(R u115 Z2851 115),Z3938⟩,⟨Z967,(R (R u100 Z1870 100) u108 108),(R (R Z3179 u58 58) u64 64),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4069,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1022,(R u101 Z1934 101),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z346,Z1222,(R u101 Z2320 101),Z3570⟩,⟨Z548,Z1511,(R u115 Z2644 115),Z3873⟩,⟨Z783,(R (R Z1655 u80 80) u92 92),(R u121 Z2933 121),Z3965⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4100,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1073 85),(R u101 Z1988 101),Z3328⟩,⟨(R u65 Z437 65),(R u121 Z1274 121),(R u112 Z2370 112),Z3620⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z1533,(R u100 Z2689 100),Z3898⟩,⟨Z883,(R u42 Z1732 42),(R u121 Z2977 121),Z3987⟩⟩,⟨⟨(R u100 Z174 100),(R u85 Z1111 85),(R u112 Z2052 112),Z3452⟩,⟨(R u42 Z479 42),Z1341,Z2421,Z3730⟩,⟨Z681,(R u63 Z1557 63),(R u56 Z2768 56),Z3921⟩,⟨Z927,(R u100 Z1845 100),(R (R Z3103 u92 92) u108 108),Z4017⟩⟩,⟨⟨Z284,(R u85 Z1171 85),(R Z2196 u59 59),Z3510⟩,⟨Z518,Z1470,(R Z2563 u58 58),Z3826⟩,⟨Z728,Z1587,(R u56 Z2866 56),Z3943⟩,⟨(R u115 Z971 115),(R u101 Z1891 101),(R Z3183 u58 58),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4050,(R u65 Z22 65),(R u65 Z22 65)⟩,Z983,(R u101 Z1898 101),Z3198⟩,⟨(R Z296 u69 69),Z1193,(R Z2220 u108 108),Z3521⟩,⟨Z531,(R u85 Z1488 85),Z2586,Z3833⟩,⟨Z761,(R Z1605 u127 127),(R (R u56 Z2885 56) u64 64),Z3948⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4077,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1040 u92 92),(R u101 Z1940 101),Z3303⟩,⟨Z368,(R Z1233 u120 120),(R u42 Z2336 42),Z3578⟩,⟨Z556,Z1516,(R u56 Z2660 56),Z3878⟩,⟨Z794,(R u37 (R u1 Z1666 1) 37),(R u121 Z2938 121),Z3973⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4131,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1081 21),(R u101 Z1999 101),Z3339⟩,⟨(R u65 Z450 65),(R (R Z1310 u28 28) u58 58),(R u63 Z2394 63),Z3672⟩,⟨Z645,Z1540,(R u37 (R u21 Z2719 21) 37),Z3903⟩,⟨Z899,(R Z1763 u106 106),(R u121 Z3029 121),Z3997⟩⟩,⟨⟨(R u100 Z180 100),(R u21 Z1133 21),(R u121 Z2102 121),Z3462⟩,⟨Z497,(R Z1367 u59 59),(R u112 (R Z2482 u108 108) 112),Z3763⟩,⟨Z702,(R u63 Z1562 63),Z2798,Z3926⟩,⟨Z933,(R u100 Z1860 100),(R u57 Z3112 57),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4057,(R u65 Z27 65),(R u65 Z27 65)⟩,Z999,(R u37 Z1907 37),Z3205⟩,⟨Z308,(R u56 Z1200 56),(R u44 (R u42 Z2227 42) 44),Z3530⟩,⟨Z541,Z1500,Z2591,Z3859⟩,⟨(R Z771 u80 80),(R (R Z1629 u28 28) u64 64),(R u57 Z2926 57),Z3956⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4088,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1061 85),(R u37 Z1960 37),Z3317⟩,⟨(R Z403 u80 80),(R u57 Z1242 57),(R u42 Z2348 42),Z3598⟩,⟨Z564,Z1520,(R u115 (R u100 Z2676 100) 115),Z3882⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1692 65) 101),(R u121 Z2942 121),Z3979⟩⟩,⟨⟨⟨Z141,Z4146,Z141,Z141⟩,(R u85 Z1104 85),(R u56 Z2021 56),Z3378⟩,⟨(R u42 Z466 42),(R (R Z1314 u28 28) u58 58),(R u63 Z2402 63),Z3710⟩,⟨Z651,Z1544,(R u101 (R u85 Z2745 85) 101),Z3910⟩,⟨Z920,(R u115 (R u100 Z1797 100) 115),Z3052,Z4006⟩⟩,⟨⟨Z184,(R u85 Z1158 85),(R u44 (R u42 Z2121 42) 44),Z3491⟩,⟨(R Z508 u106 106),(R Z1390 u92 92),(R u112 (R (R Z2487 u80 80) u108 108) 112),Z3778⟩,⟨Z715,(R u63 Z1571 63),Z2806,Z3934⟩,⟨Z944,(R u100 Z1867 100),(R u121 Z3138 121),Z4031⟩⟩⟩,⟨⟨⟨⟨Z35,Z4063,Z35,Z35⟩,(R Z1014 u28 28),Z1931,Z3209⟩,⟨Z335,Z1216,(R u37 Z2278 37),Z3566⟩,⟨Z545,Z1506,(R u115 Z2641 115),Z3864⟩,⟨Z779,Z1636,(R u121 Z2930 121),Z3962⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4097,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1066 85),(R u101 Z1985 101),Z3323⟩,⟨(R u1 Z408 1),(R u121 Z1265 121),(R u112 Z2359 112),Z3616⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z1529,(R u115 (R u100 Z2683 100) 115),Z3895⟩,⟨(R u85 (R u65 Z868 65) 85),Z1712,(R u121 Z2973 121),Z3984⟩⟩,⟨⟨⟨Z158,Z4159,Z158,Z158⟩,(R u85 Z1108 85),(R u112 Z2046 112),Z3434⟩,⟨(R u42 Z475 42),(R Z1338 u92 92),(R u112 Z2413 112),Z3719⟩,⟨(R Z669 u69 69),Z1550,(R u56 Z2765 56),Z3918⟩,⟨Z924,(R u115 Z1808 115),(R Z3100 u92 92),Z4012⟩⟩,⟨⟨Z261,(R u85 Z1168 85),(R (R u42 Z2142 42) u58 58),Z3505⟩,⟨Z513,(R u21 Z1449 21),Z2541,Z3816⟩,⟨(R Z721 u80 80),Z1582,(R (R Z2856 u120 120) u127 127),Z3940⟩,⟨Z968,(R u37 (R Z1888 u5 5) 37),(R (R Z3180 u58 58) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4071,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1036 u92 92),(R u101 Z1936 101),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨(R Z348 u69 69),Z1225,(R u101 Z2322 101),Z3572⟩,⟨Z550,Z1512,(R u115 Z2645 115),Z3874⟩,⟨Z785,(R Z1656 u80 80),(R u121 Z2934 121),Z3966⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4125,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1995 101),Z3331⟩,⟨(R u65 Z441 65),(R u121 Z1277 121),(R u112 Z2371 112),Z3663⟩,⟨Z618,Z1536,(R u100 Z2693 100),Z3899⟩,⟨Z894,(R u100 Z1750 100),(R u121 Z2979 121),Z3988⟩⟩,⟨⟨Z175,(R u85 Z1112 85),(R u112 (R u100 Z2055 100) 112),Z3454⟩,⟨Z486,(R (R Z1363 u28 28) u59 59),(R Z2434 u127 127),Z3746⟩,⟨Z683,Z1558,Z2771,Z3922⟩,⟨Z928,(R u100 Z1848 100),(R (R Z3104 u92 92) u108 108),Z4018⟩⟩,⟨⟨Z287,Z1182,Z2214,Z3512⟩,⟨Z522,(R u85 Z1475 85),(R Z2565 u58 58),Z3827⟩,⟨Z731,Z1591,(R (R u56 Z2880 56) u64 64),Z3944⟩,⟨(R u115 Z972 115),(R u101 Z1892 101),(R (R Z3184 u58 58) u64 64),Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
