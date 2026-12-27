import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2710599 : Store4 := (node (node (node (node (node (lf 57349) (lf 792726454291169416) (lf 68725718605909) (lf 15302098972)) (node (lf 86321394720901) (lf 32988905898004) (lf 9445746397716005191888) (lf 138550679928886)) (node (lf 117110136283269) (lf 17114325167) (lf 68727664902204) (lf 117110136283269)) (node (lf 14966513807) (lf 6376005711) (lf 3342667) (lf 14966513807))) (node (node (lf 1335443) (lf 4094042157) (lf 121510733455517) (lf 14228414548)) (node (lf 44533509398541) (lf 101717107974297) (lf 1007723) (lf 17046683715)) (node (lf 10268893319) (lf 5704818693) (lf 17249067233) (lf 10268893319)) (node (lf 6509830161) (lf 6510223437) (lf 3260783) (lf 6509830161))) (node (node (lf 13221798021) (lf 7449485359) (lf 53332690001999) (lf 1376323)) (node (lf 29139004465171) (lf 68723570860085) (lf 140203773452463) (lf 15302656096)) (node (lf 119307280507017) (lf 1035941177349128326) (lf 3277077) (lf 119307280507017)) (node (lf 1351843) (lf 50583239802948) (lf 116557896908816) (lf 1351843))) (node (node (lf 13356032135) (lf 11879702697) (lf 17114603743) (lf 123157382692916)) (node (lf 83418980840616371454885892) (lf 139100905906333) (lf 67076786634802) (lf 16913358972)) (node (lf 33537319477269) (lf 1794243) (lf 3195179) (lf 33537319477269)) (node (lf 1324083581831888902) (lf 123709622509781) (lf 123155503644696) (lf 1324083581831888902)))) (node (node (node (lf 286727) (lf 483373) (lf 53332555767837) (lf 139648446742556)) (node (lf 95118293049477) (lf 101167217803412) (lf 9445746397715736690848) (lf 14362001475)) (node (lf 47830433718291) (lf 4161241120) (lf 140754468831452) (lf 47830433718291)) (node (lf 999903581619568782) (lf 7449862223) (lf 3342685) (lf 999903581619568782))) (node (node (lf 1409359877) (lf 7315234853) (lf 123709890928797) (lf 15033720928)) (node (lf 7674638256168252850316) (lf 101717040857240) (lf 1639370194860736556) (lf 15302557780)) (node (lf 118207768879239) (lf 954875284410613892) (lf 3187075) (lf 118207768879239)) (node (lf 15100813469) (lf 123709085573265) (lf 3252619) (lf 15100813469))) (node (node (lf 4764803079) (lf 11879702695) (lf 69825364418639) (lf 15033761888)) (node (lf 29139004497941) (lf 4094009373) (lf 16040960177) (lf 138553498501216)) (node (lf 7969822190145161576596) (lf 5436399625) (lf 3211543) (lf 7969822190145161576596)) (node (lf 1315075282931302404) (lf 121510599237829) (lf 15771762704) (lf 1315075282931302404))) (node (node (lf 1677795335) (lf 11879653521) (lf 17114587351) (lf 15772057652)) (node (lf 99516339626131) (lf 1564735) (lf 1892567) (lf 99516339626131)) (node (lf 3394471143134332141580) (lf 5436448837) (lf 3326251) (lf 3394471143134332141580)) (node (lf 100616656707719) (lf 123159866687700) (lf 138548666662936) (lf 100616656707719)))) (node (node (node (lf 9518817198302440767492) (lf 1433763) (lf 68725718556701) (lf 12080930868)) (node (lf 9731956871) (lf 34638307680279) (lf 15839568036) (lf 1867843)) (node (lf 47832446984211) (lf 565315) (lf 1153060608667254972) (lf 47832446984211)) (node (lf 18143888220177) (lf 14027448463) (lf 3309923) (lf 18143888220177))) (node (node (lf 4630683653) (lf 12684992677) (lf 139103053717709) (lf 1884323)) (node (lf 3422740499) (lf 12819341499) (lf 16980484301) (lf 139652204838996)) (node (lf 14429642887) (lf 5839118407) (lf 3260675) (lf 14429642887)) (node (lf 88521223381137) (lf 15101206673) (lf 3309947) (lf 88521223381137))) (node (node (lf 9597689991) (lf 16040583343) (lf 123710025195735) (lf 1925288)) (node (lf 46732801155093) (lf 68723570810909) (lf 140753462198448) (lf 1925348)) (node (lf 10537361555) (lf 630851) (lf 3178789) (lf 10537361555)) (node (lf 99517145063557) (lf 120960574849172) (lf 10200834072) (lf 99517145063557))) (node (node (lf 84122371432583) (lf 3959873587) (lf 53332690051105) (lf 13087719478)) (node (lf 99516339658901) (lf 8523341879) (lf 8389615707) (lf 99516339658901)) (node (lf 8117288054694580748428) (lf 7315628109) (lf 3277119) (lf 8117288054694580748428)) (node (lf 127005338427527) (lf 8255152219) (lf 11275567132) (lf 127005338427527)))) (node (node (node (lf 1597573) (lf 1925307) (lf 123709890978005) (lf 1597475)) (node (lf 13892706439) (lf 34088551759894) (lf 1925227) (lf 876611)) (node (lf 10256777044238822162438) (lf 1614019) (lf 69827176415294) (lf 10256777044238822162438)) (node (lf 6509830173) (lf 16040714383) (lf 3309933) (lf 6509830173))) (node (node (lf 13221568645) (lf 15906349229) (lf 9298167940976811278492) (lf 17046683683)) (node (lf 1220629) (lf 1548349) (lf 16040911023) (lf 14362173526)) (node (lf 17593863946260) (lf 127007486173319) (lf 3178765) (lf 17593863946260)) (node (lf 303139) (lf 6107619411) (lf 11275468816) (lf 303139))) (node (node (lf 11208351879) (lf 3288719377) (lf 140202833862871) (lf 12080144436)) (node (lf 46732801122309) (lf 139100906021021) (lf 140753327751344) (lf 1925350)) (node (lf 14698111123) (lf 1695949) (lf 3227943) (lf 14698111123)) (node (lf 125906229436549) (lf 51682885648406) (lf 100065759117336) (lf 125906229436549))) (node (node (lf 92918464454789) (lf 33538661720085) (lf 53332488618016) (lf 15302311990)) (node (lf 117110136316053) (lf 11732696719070832541742) (lf 114248139091603012690067514) (lf 117110136316053)) (node (lf 10805797015) (lf 13758931085) (lf 3195211) (lf 10805797015)) (node (lf 92919941079177) (lf 1810525) (lf 13087506460) (lf 92919941079177))))) (node (node (node (node (lf 286725) (lf 828755251310133384) (lf 68725718605853) (lf 15436316700)) (node (lf 112709673787525) (lf 103916265447589) (lf 8302034753247350751392) (lf 139650191573046)) (node (lf 6641530511650192507012) (lf 1144019321196298414) (lf 68727664771132) (lf 6641530511650192507012)) (node (lf 855771900466610318) (lf 7449747535) (lf 3178845) (lf 855771900466610318))) (node (node (lf 1597587) (lf 3288702989) (lf 139103053766813) (lf 14362001443)) (node (lf 114908697059465) (lf 101717107875993) (lf 1941739) (lf 17047249022)) (node (lf 12282175639) (lf 125908377247941) (lf 17249050849) (lf 12282175639)) (node (lf 10625756950164750401552) (lf 53331750395921) (lf 3285391) (lf 10625756950164750401552))) (node (node (lf 1105927) (lf 4228243495) (lf 69825498701911) (lf 1597608)) (node (lf 46731190509587) (lf 4094074925) (lf 9372022478413690945710) (lf 15436873824)) (node (lf 119307817394313) (lf 581701) (lf 3293461) (lf 119307817394313)) (node (lf 1368227) (lf 50583239802900) (lf 117657408552976) (lf 1368227))) (node (node (lf 7305658333200028598407) (lf 11879702673) (lf 14967070935) (lf 15302295604)) (node (lf 86321931657363) (lf 851282596235411612) (lf 2089191) (lf 17046683755)) (node (lf 51129505521685) (lf 1925339) (lf 3244331) (lf 51129505521685)) (node (lf 100617059377319) (lf 119311441764505) (lf 15302066200) (lf 100617059377319)))) (node (node (node (lf 548871) (lf 876603) (lf 68725987057741) (lf 1376291)) (node (lf 112710479093893) (lf 103366241058964) (lf 9445746396616225063072) (lf 14362894422)) (node (lf 30238247673863) (lf 4161142816) (lf 140754468831420) (lf 30238247673863)) (node (lf 999903581619536014) (lf 14027448519) (lf 3211615) (lf 999903581619536014))) (node (node (lf 2483101701) (lf 7315365933) (lf 139103322218701) (lf 1867811)) (node (lf 7674638256168252850312) (lf 4228358203) (lf 16980484325) (lf 15436775508)) (node (lf 12282159251) (lf 1026932878448541828) (lf 3195139) (lf 12282159251)) (node (lf 10805780625) (lf 14027448465) (lf 3187075) (lf 10805780625))) (node (node (lf 2617434119) (lf 12819243183) (lf 12913153249393756520526) (lf 1867944)) (node (lf 46731190542357) (lf 8389107757) (lf 17248919761) (lf 139653010145376)) (node (lf 7969822190145161576584) (lf 581641) (lf 3227927) (lf 7969822190145161576584)) (node (lf 99517413531813) (lf 120960776315076) (lf 138548129792016) (lf 99517413531813))) (node (node (lf 13745036271621) (lf 3691421747) (lf 17114587343) (lf 138550545711156)) (node (lf 117108525670547) (lf 4228341815) (lf 1892535) (lf 117108525670547)) (node (lf 103914654638235) (lf 6241787981) (lf 3178801) (lf 103914654638235)) (node (lf 127005875314855) (lf 119311374647448) (lf 139648178307096) (lf 127005875314855)))) (node (node (node (lf 1106053) (lf 1532079) (lf 68725718491165) (lf 12214255651)) (node (lf 11745239183) (lf 34088551858214) (lf 15369535652) (lf 1867971)) (node (lf 47832446984199) (lf 581699) (lf 2089087) (lf 47832446984199)) (node (lf 2214830105) (lf 14966972615) (lf 3342691) (lf 2214830105))) (node (node (lf 4630814725) (lf 11611185293) (lf 121510330736797) (lf 1925283)) (node (lf 10134659219) (lf 12685107355) (lf 16980484269) (lf 123159664394326)) (node (lf 14429905047) (lf 5839052807) (lf 3293443) (lf 14429905047)) (node (lf 123705863938201) (lf 5839167571) (lf 3342715) (lf 123705863938201))) (node (node (lf 10134560903) (lf 16040452239) (lf 140202833862875) (lf 16912810108)) (node (lf 29139004465157) (lf 95509714816837451367415836) (lf 130857723101360) (lf 16913301628)) (node (lf 12550643867) (lf 647235) (lf 3227941) (lf 12550643867)) (node (lf 125906229469349) (lf 990910679573102740) (lf 10939990040) (lf 125906229469349))) (node (node (lf 92918464454791) (lf 3691405331) (lf 53332622934096) (lf 116560447045686)) (node (lf 117108525703317) (lf 8523341871) (lf 8389615675) (lf 117108525703317)) (node (lf 8117414157133615939732) (lf 14832771277) (lf 3326271) (lf 8117414157133615939732)) (node (lf 8486322024707295297670) (lf 14832853147) (lf 98966515908636) (lf 8486322024707295297670)))) (node (node (node (lf 1204359) (lf 1053944579064430754) (lf 139103322218715) (lf 1335363)) (node (lf 13892968591) (lf 12416639143) (lf 893035) (lf 1925187)) (node (lf 10268893331) (lf 1630403) (lf 69826371108926) (lf 10268893331)) (node (lf 2214797329) (lf 1712209) (lf 3342701) (lf 2214797329))) (node (node (lf 11074117765) (lf 1433647) (lf 1826911) (lf 17046986878)) (node (lf 15944596496403) (lf 4094124085) (lf 17114718415) (lf 15772336214)) (node (lf 13745371906056) (lf 127008023044231) (lf 3293453) (lf 13745371906056)) (node (lf 319523) (lf 5839151123) (lf 98965710602256) (lf 319523))) (node (node (lf 13355835527) (lf 3288702993) (lf 15101321431) (lf 13087703092)) (node (lf 83417800140907063963435012) (lf 103915996946589) (lf 1007699) (lf 16913318012)) (node (lf 14698373275) (lf 1794253) (lf 3309863) (lf 14698373275)) (node (lf 6641602578041397330052) (lf 47834259308566) (lf 10201096216) (lf 6641602578041397330052))) (node (node (lf 92919001325701) (lf 32988906012708) (lf 123709890961569) (lf 15436529718)) (node (lf 99516339626117) (lf 12819325111) (lf 2072701) (lf 99516339626117)) (node (lf 10805797007) (lf 8707854109071898083468) (lf 3244363) (lf 10805797007)) (node (lf 101716705222823) (lf 53332555817045) (lf 116558702215196) (lf 101716705222823))))) (node (node (node (node (lf 548869) (lf 828759099802173576) (lf 53332555767885) (lf 15771861020)) (node (lf 95118293082253) (lf 103366442524836) (lf 9445746397716005191840) (lf 14227767363)) (node (lf 1237015) (lf 4228358177) (lf 68726725247036) (lf 1237015)) (node (lf 999887088542466190) (lf 6375989319) (lf 3277149) (lf 999887088542466190))) (node (node (lf 873787397950718084) (lf 7315267629) (lf 123709890928845) (lf 14362632278)) (node (lf 6493974569610265067656) (lf 101716973658265) (lf 1958123) (lf 117661971955796)) (node (lf 14429659287) (lf 117111747289221) (lf 141304291885280) (lf 14429659287)) (node (lf 10805813401) (lf 6510223377) (lf 3309935) (lf 10805813401))) (node (node (lf 1543577607) (lf 7449468967) (lf 69825498701903) (lf 14228455508)) (node (lf 46732801122323) (lf 4094074909) (lf 17248936173) (lf 15033262176)) (node (lf 6789122479188201341064) (lf 4765294601) (lf 3326229) (lf 6789122479188201341064)) (node (lf 1351717) (lf 46734747664404) (lf 15302000656) (lf 1351717))) (node (node (lf 1122313) (lf 11879686313) (lf 17114587355) (lf 15436513332)) (node (lf 99516071190675) (lf 1135011022429913260) (lf 2089175) (lf 17047576702)) (node (lf 51131384569877) (lf 1053962173398220994) (lf 3260715) (lf 51131384569877)) (node (lf 96218610196615) (lf 123709622509721) (lf 15436283928) (lf 96218610196615)))) (node (node (node (lf 286739) (lf 10994736881380318609442) (lf 68725987057693) (lf 1376419)) (node (lf 918828891648401540) (lf 846777897163456660) (lf 1594332548849745954) (lf 15033172035)) (node (lf 47830433718279) (lf 4026925088) (lf 140754468700348) (lf 47830433718279)) (node (lf 999903581216882830) (lf 14966989007) (lf 3293535) (lf 999903581216882830))) (node (node (lf 4630585349) (lf 11879686309) (lf 123709890863261) (lf 1867939)) (node (lf 7674638256168252833928) (lf 4094124083) (lf 15906676941) (lf 14227955796)) (node (lf 14429642899) (lf 1026937276495052932) (lf 3227907) (lf 14429642899)) (node (lf 15100813465) (lf 15101206733) (lf 3219847) (lf 15100813465))) (node (node (lf 4764917767) (lf 12819226791) (lf 12913288357932669026382) (lf 1884328)) (node (lf 29138736029701) (lf 8389107741) (lf 15906513073) (lf 1884388)) (node (lf 7969822190145161560200) (lf 663621) (lf 3277079) (lf 7969822190145161560200)) (node (lf 95119098552453) (lf 120960776315028) (lf 139647641436176) (lf 95119098552453))) (node (node (lf 1677795333) (lf 3959857203) (lf 9371954918371161194702) (lf 139650057355316)) (node (lf 117110136283283) (lf 8523341883) (lf 1761463) (lf 117110136283283)) (node (lf 121506572230805) (lf 7315529805) (lf 3211569) (lf 121506572230805)) (node (lf 127004935774343) (lf 123159866687640) (lf 10469269532) (lf 127004935774343)))) (node (node (node (lf 1204357) (lf 1925295) (lf 105180088500219139439820828) (lf 12215148598)) (node (lf 13892722831) (lf 34088551858198) (lf 129757741613220) (lf 1884227)) (node (lf 10256632912558071889926) (lf 680003) (lf 69827176546398) (lf 10256632912558071889926)) (node (lf 53328528777241) (lf 13893165199) (lf 3178861) (lf 53328528777241))) (node (node (lf 9463472261) (lf 15906218149) (lf 139103053717661) (lf 16912449571)) (node (lf 10403094675) (lf 12819325083) (lf 1957999) (lf 15302574166)) (node (lf 1253401) (lf 127008023109831) (lf 3326211) (lf 1253401)) (node (lf 123705863905425) (lf 6107603027) (lf 85771570872336) (lf 123705863905425))) (node (node (lf 11208302727) (lf 8781505959783715618958) (lf 15101321435) (lf 17047027838)) (node (lf 46731190509573) (lf 103916399665309) (lf 1153052362329948336) (lf 17047519358)) (node (lf 14698127515) (lf 745539) (lf 3309861) (lf 14698127515)) (node (lf 125905424130181) (lf 1761367) (lf 11275534360) (lf 125905424130181))) (node (node (lf 92919001325703) (lf 1482805) (lf 53332622934048) (lf 117659958689846)) (node (lf 99516071190661) (lf 69823216705591) (lf 8523833435) (lf 99516071190661)) (node (lf 8117414157133615939724) (lf 14832738501) (lf 3350935) (lf 8117414157133615939724)) (node (lf 97318121824421) (lf 14967070875) (lf 100066027552796) (lf 97318121824421)))) (node (node (node (lf 1335431) (lf 1417261) (lf 123709890977949) (lf 1597603)) (node (lf 927837190414786694) (lf 855785096552431766) (lf 909419) (lf 16912449603)) (node (lf 100615582834835) (lf 1613893) (lf 1153061708313116862) (lf 100615582834835)) (node (lf 53328528744465) (lf 6510223439) (lf 3211631) (lf 53328528744465))) (node (node (lf 13221601413) (lf 3288719399) (lf 53332690034775) (lf 12080971828)) (node (lf 29138736029715) (lf 4094124061) (lf 17114718383) (lf 138552827412566)) (node (lf 17593863946248) (lf 1035945575865442498) (lf 3178773) (lf 17593863946248)) (node (lf 417827) (lf 1744981) (lf 100065222246416) (lf 417827))) (node (node (lf 11208417415) (lf 1369121227842879504) (lf 140202833862863) (lf 116560312827956)) (node (lf 83418980732527781374738436) (lf 139100905971885) (lf 1007667) (lf 17047535742)) (node (lf 981886983818403986) (lf 1794255) (lf 3326247) (lf 981886983818403986)) (node (lf 8412526040113556504708) (lf 51682885550102) (lf 116558433779736) (lf 8412526040113556504708))) (node (node (lf 92919001391241) (lf 32988906012692) (lf 123709890896033) (lf 12214689846)) (node (lf 117108525670533) (lf 17114325179) (lf 68727731888189) (lf 117108525670533)) (node (lf 12819112091) (lf 1695823) (lf 3260747) (lf 12819112091)) (node (lf 101716168319113) (lf 68725987057755) (lf 117658213859356) (lf 101716168319113))))) (node (node (node (node (lf 155655) (lf 828759099802157192) (lf 68725987057749) (lf 138548935098396)) (node (lf 112710479126669) (lf 103366442524820) (lf 9445746397716005126304) (lf 14228676692)) (node (lf 30238247673875) (lf 4161241136) (lf 139104127525053) (lf 30238247673875)) (node (lf 999903581619568790) (lf 7449731143) (lf 3293533) (lf 999903581619568790))) (node (node (lf 1089541) (lf 4094009381) (lf 139103322218709) (lf 15033172003)) (node (lf 7674566190327676371080) (lf 101717040857256) (lf 1941613) (lf 123159530176596)) (node (lf 100615582834823) (lf 125908377182341) (lf 3162371) (lf 100615582834823)) (node (lf 10805813393) (lf 15101206735) (lf 3342703) (lf 10805813393))) (node (node (lf 2617319431) (lf 7449600047) (lf 69825364451415) (lf 14362673238)) (node (lf 15944596496389) (lf 8389107765) (lf 16040960209) (lf 15772418144)) (node (lf 7969714099905612644488) (lf 663623) (lf 3162391) (lf 7969714099905612644488)) (node (lf 29140078338053) (lf 50583239688212) (lf 15436218384) (lf 29140078338053))) (node (node (lf 13745036271623) (lf 11879686289) (lf 14967038159) (lf 12080472116)) (node (lf 117108257235091) (lf 1135011022429847708) (lf 2089143) (lf 139654889193596)) (node (lf 3394345040695296950284) (lf 1679437) (lf 3309867) (lf 3394345040695296950284)) (node (lf 127005338443943) (lf 123709622493337) (lf 10201423896) (lf 127005338443943)))) (node (node (node (lf 548883) (lf 1433773) (lf 68725718556749) (lf 12080021539)) (node (lf 918828892453707908) (lf 1499191) (lf 15839568068) (lf 15033983072)) (node (lf 47832447000599) (lf 1597507) (lf 139104060407996) (lf 47832447000599)) (node (lf 1318945) (lf 16040730831) (lf 3318163) (lf 1318945))) (node (node (lf 2483200005) (lf 12685025453) (lf 139103322218653) (lf 1884195)) (node (lf 1543675923) (lf 8254890043) (lf 15906676909) (lf 138552693194836)) (node (lf 12282159239) (lf 1630279) (lf 3252619) (lf 12282159239)) (node (lf 15100813457) (lf 14027432081) (lf 3277179) (lf 15100813457))) (node (node (lf 4765048839) (lf 12819226767) (lf 12913288357382577635406) (lf 1376363)) (node (lf 46730922074117) (lf 68723570810925) (lf 140753462198480) (lf 1867883)) (node (lf 1269787) (lf 43985163288584) (lf 3326241) (lf 1269787)) (node (lf 125905692598437) (lf 118761551593620) (lf 85772107743256) (lf 125905692598437))) (node (node (lf 1677860873) (lf 3557187603) (lf 1843297) (lf 12214362166)) (node (lf 86321931657349) (lf 4228309039) (lf 8523849851) (lf 86321931657349)) (node (lf 121508719763613) (lf 7315497029) (lf 3277117) (lf 121508719763613)) (node (lf 100617059360903) (lf 6376104027) (lf 10940022812) (lf 100617059360903)))) (node (node (node (lf 1335429) (lf 1532067) (lf 105181121517887267174711324) (lf 548899)) (node (lf 11745222791) (lf 30239925518358) (lf 130857387475110) (lf 1884355)) (node (lf 10256777027746147745798) (lf 811075) (lf 69827176546366) (lf 10256777027746147745798)) (node (lf 2214830097) (lf 14966972559) (lf 3244397) (lf 2214830097))) (node (node (lf 11074084997) (lf 12684992653) (lf 139103053652125) (lf 16912769148)) (node (lf 84672462880915) (lf 104466222637210) (lf 1648378493627121710) (lf 15436791894)) (node (lf 18143619768341) (lf 118211393151111) (lf 3350935) (lf 18143619768341)) (node (lf 1335331) (lf 5704933395) (lf 9663963152) (lf 1335331))) (node (node (lf 13355786375) (lf 1450033) (lf 123710025162959) (lf 100067638165556)) (node (lf 46732801187861) (lf 139100906021045) (lf 140753461969072) (lf 1884267)) (node (lf 12550627475) (lf 12175328519692063703106) (lf 3211559) (lf 12550627475)) (node (lf 125906229502117) (lf 51682885648454) (lf 98966247473176) (lf 125906229502117))) (node (node (lf 84122371432581) (lf 33538661834773) (lf 53332622835744) (lf 123157516910646)) (node (lf 117108257235077) (lf 69823216672815) (lf 8523833403) (lf 117108257235077)) (node (lf 8117414157133615890572) (lf 15906480325) (lf 3162443) (lf 8117414157133615890572)) (node (lf 101716168335525) (lf 122060556427418) (lf 10469531676) (lf 101716168335525)))) (node (node (node (lf 1597575) (lf 3288703013) (lf 139103053766869) (lf 14227767331)) (node (lf 1187857) (lf 101717107974313) (lf 876643) (lf 16913031292)) (node (lf 118207768879251) (lf 5704884293) (lf 17249067261) (lf 118207768879251)) (node (lf 6509830169) (lf 53331750412305) (lf 3244399) (lf 6509830169))) (node (node (lf 13221666949) (lf 4228259887) (lf 69825498701915) (lf 12215189558)) (node (lf 46730922074131) (lf 8389107771) (lf 16040714415) (lf 139652339056726)) (node (lf 17593863929864) (lf 963883583311200390) (lf 3227925) (lf 17593863929864)) (node (lf 811043) (lf 51132995510293) (lf 9664225296) (lf 811043))) (node (node (lf 13355901063) (lf 97318524493969) (lf 15101321423) (lf 117659824472116)) (node (lf 83418980840614172431630340) (lf 139100905971869) (lf 679987) (lf 16912449643)) (node (lf 1286173) (lf 1925327) (lf 3162411) (lf 1286173)) (node (lf 1368103) (lf 999917878962077846) (lf 117657945423896) (lf 1368103))) (node (node (lf 9887797121270329483268) (lf 29140413874196) (lf 141302345474209) (lf 15772074038)) (node (lf 117110136348821) (lf 12819292335) (lf 68727664902236) (lf 117110136348821)) (node (lf 10403111055) (lf 5436465223) (lf 3293515) (lf 10403111055)) (node (lf 828759099802173604) (lf 53332555816989) (lf 123155772080156) (lf 828759099802173604))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa3227cc4a109f1 0x146207dc0fb03a2 0xecc1ec46e989de 0x13fc26d83c08dd7) (w 0x1bbe26d85188ddb 0x9f2378c3790119 0x272379c26b01a2 0x43c09c425384a6)) (q (w 0x12ac01f832a8deb 0x1bde28483cb079a 0x146437cc4dd0529 0x1bf626f83d88df7) (w 0xf0a37fc26b0529 0x48401247018766 0x3e41e647038236 0x1c1e2d685788e0b))) (q (q (w 0x1c2632283e70c91 0x123a385c5ad0ac1 0x1b4410d470d8956 0x1c3e0e081cb03a6) (w 0x452388c2f10a31 0x6940c147138a92 0x17cc07c85fa8e2b 0x1c660d281848e2f)) (q (w 0xbe238dc26b04fd 0x1c7626e826d0a2a 0x1ac238fc4ab0a21 0x15fa390c66d01f2) (w 0x8341ab85670b1e 0x83429b85688e47 0x1c9637783d68ad3 0x18a393c1e90539)))) (q (q (q (w 0xb7c286406383d2 0x152e2d4854a8e53 0x1c5c07880f30cb9 0x1cae21a83cc8e2f) (w 0x1cb631e82a30cad 0x1cb415282a10c7d 0x10dc25885108e5b 0x1cc616f82868e5f)) (q (w 0xf12399c4070bd1 0x11840c547358766 0x1ce622d83de8e6f 0x120239dc4f50a31) (w 0x137c1e2473d8856 0x159e2b3820c8e7f 0x1d060d684610911 0x6123a1c42f0e51))) (q (q (w 0x1bbc1ec474582aa 0x189434587028e8f 0x4740124703824a 0x4763518683024e) (w 0x140a3a4c40d0a05 0xbc4149474b89de 0x11b61fa846c8e9b 0xe4e0c581830726)) (q (w 0x14f43a7c5ab0abd 0x14e23a8c0dd041a 0x14e603f820d0e9e 0x16723a7c4df04f9) (w 0x167625b83570e0e 0x442b185a90a59 0xb5c16e821a8ea7 0x1d5e135827a8eab))))) (q (q (q (q (w 0xf5a3acc2b90a01 0x108c1fb475b8886 0xbc4185442382aa 0x1d7e13582928ebb) (w 0xb6616c82e10435 0xad418142e182ee 0x14d23b0c18b030a 0x13bc27f45358a6e)) (q (w 0x1d8e178875e8a6f 0x1d9620480d70785 0x9f23b3c19f08e9 0xecc1eb4769858e) (w 0x16fc0d385f68ed7 0x1dbe1cd84788edb 0x14b6297852d0021 0x13fa297c153030d))) (q (q (w 0x79c10d436f86de 0x1dce068871a8ee3 0x11e23a9c7530419 0xc742494775874a) (w 0x137413e4777838a 0x158e2b1820c8ef3 0x1dee1e184db09fd 0x86a2bdc57b06ad)) (q (w 0x140a16dc2db05aa 0xfda3bec3c109b6 0x12423bfc46502aa 0x8c414347818956) (w 0x1e16068827e8f07 0x5da3c3c2b90509 0x54c15b47898102 0x1e2e18e83c4856f)))) (q (q (q (w 0x1e363a684dd0a31 0x149e29485270021 0x11d2294c4090785 0x65423a478f8812) (w 0x6e40de87848f23 0xcfe18d833e8f0b 0xa5a3c9c06d027d 0xfe41e6479584d6)) (q (w 0x137c14b47978172 0x1e6e19384928f33 0x14023cec4df07b5 0x33409f479f858e) (w 0x834385858a8f43 0x1e8e0a881728e17 0x2a23d2c0850151 0x110c32a47a784ce))) (q (q (w 0x54405b47a98c8e 0x29a3d6c0eb0f57 0x1f405547af80ee 0xb4406b827c8f63) (w 0xd5c383858a8f67 0x1ebe04087ae8e0f 0xb9a3dac2b305c9 0x9a43d847b78462)) (q (w 0x1ee627787108f63 0x12423ddc4910da9 0xc323dec49306ee 0x140a3dfc2cd0326) (w 0x1f0e16887c18822 0x2aa3e2c4110e01 0x10441e147c78126 0x1f2e04281768f93)))))) (q (q (q (q (q (w 0x12223e6c45b0911 0x1eda3e7c3a708ae 0x1ede14482870562 0x142a3e8c15302e5) (w 0x25c0c547d38956 0x1f5607c83ce812f 0x2aa29ac5350021 0x76414447d78122)) (q (w 0x1e0e3c182888fb3 0x17d23e4c0d70f91 0x94a3edc681059a 0xf437842538732) (w 0x130e25284c28733 0xd0219ec31b0679 0xc64194431b8636 0xcae18c832a8653))) (q (q (w 0x7ca196c3190659 0x7040ed41f38386 0x7760e081dc83b7 0x12a21a0c3e30fa9) (w 0x6ec0f044a98936 0x12de24e84b683c3 0x722246c49f0919 0x18ec08e41c98372)) (q (w 0x1bc60d887ae823b 0x1c721b0c3610ded 0x14cc00846f784d6 0x14ae29580108a67) (w 0x832008c5310021 0x158410645318abe 0x8362b2820c8abf 0xd5a2b0c57706ad)))) (q (q (q (w 0x15f41ab45658af2 0x15e62bf83568aef 0x12321abc58106ad 0x1644246457d8b26) (w 0x15fe2d784f8891b 0x13e22c0c5b309f1 0x16ac2a344f98b62 0x14c62d585308a8f)) (q (w 0x14aa2b0c5ab0ac1 0x16b42af452b8b5a 0x15962d685648abf 0x154a29fc5a90a7d) (w 0x16a42ac45538b52 0x16462d185a08ab3 0x832008c5a30021 0x168c2bb420d8b46))) (q (q (w 0x14ee2c7853a8aef 0x161a2a1c58f0a85 0x163c2c645878b1e 0x14ce2c785328b1b) (w 0x15ca2bcc58f0af1 0x15d42ae45738aea 0x15162ba85448abb 0x922a7c5750a9d)) (q (w 0x186401243198632 0xc3e18780248aeb 0x922c7c6430049 0x1a1c01245938d26) (w 0x168e34f80248b43 0x922d4c6a30049 0x19c401245ab8d16 0x16be34b80248b5b))))) (q (q (q (q (w 0x922d8c68f0049 0x17e401245b38cb6 0x8e0118364804b 0xd922fcc61d06c9) (w 0x7c1b240198032 0xd9631985f8803f 0xc3a0dbc1b70ae9 0x6fc2be430f8c36)) (q (w 0x12360df848c8aeb 0x164a2bec60d0b1d 0x18842d0458f8c5a 0x168631b85a28b27) (w 0x16aa2d1c63b0b51 0x18542d645a98c4a 0x16b631885ae8b57 0x16ca2d7c6290b61))) (q (q (w 0x17bc01245b18c22 0xd6e1ad8360804b 0xd8616282c70c0d 0x16ce137826d0ea5) (w 0xa222fcc4ab0a11 0x117400f461983a6 0xccc296461d88a6 0x18861ec83dd0776)) (q (w 0x17ca319c1d10511 0x1202321c2c7059a 0x19c622e865b874e 0x9f2343c4f70e21) (w 0x1de4281468b8e7e 0x1a4e083852c8d1f 0x46234bc43f0e75 0x108a08cc0110a9a)))) (q (q (q (w 0x4b405b442388c6 0xa52074c0e902a2 0x118e083812d84e6 0x1a7e1fd843f08e9) (w 0x15ba351c4df0529 0x1502169c2d3041a 0xde4047456f8022 0x10d407f83cc8e3b)) (q (w 0x1cfe08083cc8e77 0xa4a3a9c0bb0a65 0x7c2d147af89ba 0x1a4a3eac6e50032) (w 0x101c23c46938216 0x128428086de8fbb 0x128427f47df8936 0x1f8e13884e08fc3))) (q (q (w 0x145a3f2c4f30a05 0xf023f3c23f0482 0x146a3f4c3150622 0x4fa3f5c23f0482) (w 0x1ebc3f347ed8172 0x15aa3d7c23f047a 0x8f414c47ef8a62 0x126c3f047f1847e)) (q (w 0x1fce11085048fc3 0x3823f2c2bf0fc9 0x127428a456f8ade 0x13dc28c47f58942) (w 0xe0c28a47f785da 0xc221c1c44508ee 0x10418c47f985da 0x8c00f858e8ff7))))))) (q (q (q (q (q (q (w 0x8943f947fd8032 0x1fee0e087fa8fe7 0x145a222c4450a31 0x12cc28547ff89ee) (w 0x2541d580a89003 0x16d421a85ca9007 0x201628f850c8b97 0x1bb61b4836d0dd9)) (q (w 0x16662bc85990951 0x1362403c5a7096d 0xafc3fc4809894e 0x202e179830a8ff3) (w 0x8c00c801f0b51 0x15c417c480d8d76 0x15c617486ee85f3 0xf341e783750655))) (q (q (w 0x5600a80ed101f 0xeac21c81a7014d 0x200221cc35d012a 0xcaa400c21b0eaa) (w 0x8c3ea48118032 0x11a435047d58dca 0x205620384749027 0x11d21d1c3a308f1)) (q (w 0x101c3404817881a 0x3fc08080249033 0xbc437d481b81da 0x207627785148df7) (w 0x207e25884310a11 0x208613180930151 0x208e07f82db050d 0x19e2412c0910149)))) (q (q (q (w 0x4f2413c64b053e 0x1fa434248298692 0x1fbe3f7825c9057 0xc32416c1f30401) (w 0x1654254482f84b6 0x20ce1d284769063 0x23a41ac11303c1 0xd605480ab006a)) (q (w 0x272047c1990f1d 0x20de0c38185049e 0x20e608d81210af9 0x14d20f7c1ef0539) (w 0xd5c3108109021a 0xf841e6483b8af6 0xb2c3f9830c907b 0x21062778516907f))) (q (q (w 0x16fa421c10f07b5 0xe6c1d8834f00de 0x210a422c3110626 0xf12423c3150626) (w 0x2126188831501a2 0x1a82425c26b04f9 0x13bc270484d85e2 0x21460aa85f6909f)) (q (w 0x4e2429c4070fd1 0x10241e34855833e 0x2d418748578196 0x23e221808e90b3) (w 0x147242dc4110fd1 0x3dc42c485d897a 0xf8c3ad868890b3 0xc541898859079a))))) (q (q (q (q (w 0x21861f3870490bf 0xf2c05a803f0205 0x1a22081c3f3079a 0x40a431c3e1108e) (w 0x8342bf410382aa 0xbbc17882eb043e 0x664184827b061a 0xd5434c8617058a)) (q (w 0x2134184457f84d6 0x143c28482b90a3e 0x21962558690909b 0x2132433c19910a1) (w 0xfcc433886990ca 0x138c34a486b8d3a 0x2196432850890db 0x1a34437c3f30a46))) (q (q (w 0xf32435c69d10d6 0x21ce1f9887190b2 0x121a43ac19710a1 0x21ac33748778762) (w 0x1a1442d885090d7 0x218c39f810290a3 0xfcc2ed885b0d0a 0x5542fb886b0cde)) (q (w 0x21ca081c159061e 0x216c342415987ce 0x5542fb810302b2 0x28429c410390d6) (w 0x20fc184830d05de 0xb3423c81690fca 0x219c0aa85f7081a 0x185c43581030d1a)))) (q (q (q (w 0x19bc1a880050d32 0x21b435040a1829e 0xb820acc2f10207 0x1a6c30d80810126) (w 0x14e6218886885c3 0x10d416f8789061d 0x6842fb85bf02a2 0x26c0c548638332)) (q (w 0x22c10d80190602 0xae418781770112 0xc240a981a502a2 0x1a8421d81050bee) (w 0xf6c1fc840908e2 0x2e4415875b0ed6 0x186c18986850e6a 0x56418883150d36))) (q (q (w 0x190415282868117 0x17dc16286590ed7 0xc2415c8869086a 0x74c146486790b2) (w 0xc4c3ad4869854a 0x219c045486b862a 0x97c16c486782b2 0x5140528177054e)) (q (w 0x41403b82e10102 0x54421a86ff061e 0x218c2fb85bf0cb2 0x219c0c781990342) (w 0x21640ac869b0c36 0x218e33780a10116 0x11c43f9823d0ea1 0xc1c13e84f30332)))))) (q (q (q (q (q (w 0xb1c3af84e10612 0x1a6430b831504d6 0x1d4618b800f000a 0x1dc0a282a50c81) (w 0x17dc2df8151061e 0x21640c781990342 0x190415280fa8fe7 0xb342fb8151061e)) (q (w 0x19643f983090572 0xf6c1eb81050ea2 0x22c1de88630d3a 0x28418a831302b2) (w 0x158a045c66f026a 0x1bfc15d81170a96 0x3c00586990c2e 0x102442f868481f7))) (q (q (w 0x21643b5415987f2 0x185c16981591056 0x3ec32c82b90d32 0xc2418582210f5e) (w 0xabc3f14159826a 0xa2a2a5c317062a 0x17dc1a080e90ff6 0xb3432c86850e2e)) (q (w 0x1ebc0ac80fb10a6 0x88415c8689026a 0x3a6184854b0616 0x3a40acc4e50d41) (w 0x98c05240e98d12 0xfe40bb82e105b2 0x1a14429869d1056 0x20403b814707c6)))) (q (q (q (w 0x16fc0a8830f01de 0x63c0cc81a10bee 0x1de092869b0c36 0x1dc07482f102b1) (w 0x138203bc6890d1a 0xc5c18a80e984d6 0x1a34045807685c3 0xf9443840778cde)) (q (w 0x1941cd834e8117 0x49422d81470906 0xf941888313035a 0x1dae05c83c48c37) (w 0x1a1418883150c36 0xc4c1ed408b8116 0x1941a7461b862a 0xc4c39a80b9028e))) (q (q (w 0xe40a347e38622 0x1f8c342885907a6 0x19023f1c4830736 0x9ac42747f380f6) (w 0x148432c869d0d42 0xc5432082a50a46 0x2166337884f862e 0x121c1d683a70031)) (q (w 0x1a6c3f9814510b2 0x1a1439a80b90876 0xf5c21d87e307ce 0x41418883150626) (w 0x22c34481ad0c36 0x13e23f1c0a100ee 0xa4422684e10b1a 0x58c18482f105d6))))) (q (q (q (q (w 0x1cd4415885b02ca 0xc5c188831506a6 0x5961eb868506aa 0x13e623783150626) (w 0x17dc27c83e70799 0x1f8c18780b502a2 0x1dc04586890c36 0xf9c415408b8cde)) (q (w 0x117428e40b587f2 0x6418744f98976 0x1f8e1d3858d8046 0x1d0242cc69b06e6) (w 0xb343a547418a42 0x109c214869d0bee 0x21643a086a107f2 0x28403b808b016a))) (q (q (w 0x35c162827c80ef 0x1a141fc87e88143 0x1de04580770e83 0x1472045c3ad0fc5) (w 0x143a3f1c4bb08d6 0x13a434a4859886a 0x176c42fc8470d12 0x1de337807710c7)) (q (w 0x1ebc2a5822105a5 0xbc4433c30b0612 0x1f40a248718d42 0xdd41e748738356) (w 0x1dd42df4879879a 0x21ee13480ac8eeb 0x17da43ec257040d 0x1a6c045487f859a)))) (q (q (q (w 0x22063dc86a08117 0x145a441c43b08c2 0xe9c00f488585e2 0xcdc1ef4887875a) (w 0x10ac00f81311113 0x223617882949117 0x1bc09e488f84d6 0x9f405c83ce9123)) (q (w 0x21b443586a0879f 0x113c111870a90db 0xb34186847502d2 0x1db428f869d081a) (w 0x204c09880910316 0xbac17882ef0d42 0x1a6430b835305d2 0x16fc0cf868906aa))) (q (q (w 0x88413887ee82d3 0xc2c18482950fe2 0x185c09e806f02d2 0x21b403b814f0d32) (w 0x5a62ed819f0cde 0x21c4429851f0d39 0x185c429884910ae 0x19bc0cf83110d32)) (q (w 0xf2424742238bb6 0x10c400f833707be 0x1a6c255884d07e6 0x67c1118685020a) (w 0x5a423785130a4a 0x19bc43686890bb6 0x1a520b4c69100ee 0x5a40ac42238676)))))))) (q (q (q (q (q (q (q (w 0x21320b4c86d0d12 0x1a143c785f7086e 0x7c29284b10a72 0x10ec1fa846708d2) (w 0x1a6c2ed819f02d2 0x1a24237866f00ee 0x3ec169416990da 0x1ebc2a582210812)) (q (w 0x185c18583090fd2 0x3ee17881350d32 0x1fa1aac0f30e55 0xfe423c8167074a) (w 0xb1432c80df0e0a 0x8342b385410a76 0xc243d7854b0442 0x1434c86170616))) (q (q (w 0x4d40a78351001e 0x17dc34283e305e2 0x3ec34283e306aa 0xd52002c4fb0d12) (w 0x91425b407f87c6 0x13742a682930b22 0x1bec28c851b022e 0x1fc34287e908e2)) (q (w 0x149400281990bee 0x3c005835305e2 0x1a84344813508de 0xc543b58146801f) (w 0x139400740df8622 0x19bc436868902d2 0x21e41f9801e801f 0xf7c07c8705066e)))) (q (q (q (w 0x1ee4170843b0cb2 0xf8c094869b09de 0x1fc0cc85f681f7 0xf5407d869d000a) (w 0xfe4432400582b2 0x1a14429869d0fd2 0x3c3378077000a 0x144368688800b)) (q (w 0x10ec3dc8812800b 0x19bc0028862801f 0x19643a08728800b 0x176a07dc6851092) (w 0x8e41718861108e 0x109c28685090566 0x14346866f0a46 0xc4c0b2861a829f))) (q (q (w 0x19bc0a785f7062a 0x10bc432414f800a 0x148c002868d029e 0x62a0a7c0050d1a) (w 0x7c09882b50132 0x222c23d842b02ba 0x4c600d845b07e6 0xacc0acc5230a19)) (q (w 0x1a6c098801b02ba 0x176c07d813190de 0x14346814f0d12 0x1a241f0852300ee) (w 0x3ee002868d029e 0xbc434c861710cd 0x59e291868c82cb 0x10bc242816b0a19))))) (q (q (q (q (w 0x1a2409880fb02ce 0x1dc002868d029e 0x1a24002868d08b6 0x88c1ef40fb829e) (w 0x3ec1f2812908b6 0x1a3403b814f0d12 0x21d418440fb800a 0x120c16683b10b7e)) (q (w 0xbc40aa81ad0bee 0x4c61f983f50d3a 0xfcc0d685210909 0x4c609886a107ea) (w 0x1a7409883e710a1 0x53e0c983088263 0xbc40aa85f7059a 0x211c34484e50d42))) (q (q (w 0x4c634e81310bb6 0x4a40b3c61b0d11 0x190c4254169820a 0x1a1407c80f30cb2) (w 0x37e0a380df0172 0x37c0b5c0750c81 0x176c0d680df82d2 0x221c243422390be)) (q (w 0x6b40a2869b109e 0x1cd405c80b502d2 0x10ec1f386850622 0xf94344831307ae) (w 0x4c442f85db0446 0x19bc03b80fb0d3a 0x5ac18a80050d1a 0x19bc03b885f0bb6)))) (q (q (q (w 0xfe4214882a800b 0x3ee42f866e80ef 0x213c17086190cb1 0x1a7435080b909de) (w 0xc4429185210e6a 0x1862098c6410d22 0x12441bb832901ea 0x1a820b4c1d30926)) (q (w 0x1a5417084ef09c6 0x17e434e866f02d7 0x1a140988691016a 0x176c1f2868907ce) (w 0x5a205ac66f01f6 0x2d432c8131854a 0x176c348864107ce 0x216c2fb40b581f6))) (q (q (w 0x1fb41e641698352 0x63c0d785bf00de 0x12ac34e81690d0a 0x176c32081d30922) (w 0x1a720b4c0b5035a 0x10ec29185211102 0x22a111c4830916 0x2114111408b803e)) (q (w 0xb8e29185f88567 0xeb41d384550115 0xcde34d848b090a 0x123c0ec87050651) (w 0x88c1d684cb0922 0x5a415985db066e 0x17da0b4c0b50cde 0xc541e280cb0352)))))) (q (q (q (q (q (w 0x39405b41d98622 0x764342411f823e 0x5a60b4869083b3 0x6b42ed842703b1) (w 0x95c40441d982d2 0x17dc166830d0a0a 0xfe40ec869d00ee 0x5a423f847d031e)) (q (w 0xace00f858c83b3 0x22e1d3869b0115 0xcde1fc84191055 0x21fa1a8c3730115) (w 0x1a84277850300ee 0xfe429185210d3a 0x1a24007869c80ef 0xc4c41583d7084e))) (q (q (w 0x122421d83f9062a 0x19bc19b835100ee 0x3e0ec8169016a 0x222203bc69b0565) (w 0x64c09c41298252 0x76622f848282d3 0x59a159c45107ed 0x1daa0b3c105024a)) (q (w 0xcde3428311062a 0xd4e1d6842d0445 0x12ac24288830d39 0x1a440a68495109e) (w 0xe64046803b0fe6 0x88c0b982370762 0x17dc0d9817106a6 0x20ac1e283f901ae)))) (q (q (q (w 0xc4418a88490bb6 0xcdc3428659000a 0xcde33780b5001e 0x1a221aac2f1060d) (w 0x10ec22883c987ae 0x1418a831307ee 0xd4c21482230116 0xcdc33780b50352)) (q (w 0x88e22983f68117 0xd4e1c6838f0a39 0xc4c21d845b0791 0x28c41b438f862a) (w 0x6140a380510722 0x6b41c7848302ce 0x9f405c80c90bb6 0x9ac05a8005058a))) (q (q (w 0x3c32c808b0bee 0x148424440a38cde 0x11742ed81ad06a2 0x13bc13e86a10192) (w 0x109434e807705a2 0xb8405184270832 0x2d419b808b0bee 0x3c32c866f04d6)) (q (w 0x1de087888e801f 0x9ea045c2c70a09 0x185c3f740a3858e 0x71424a40b58d32) (w 0x1a342bf82e082cf 0x196433784fb001e 0x12ac320849103a6 0x66418443378d22))))) (q (q (q (q (w 0x10d419b85f686a3 0xe3e1748750866f 0xc4c1eb84e50d11 0xe3c3464391862a) (w 0xe3e07d866f001e 0x1dd21e4c3a50b7d 0xe3c0c3818f0356 0x1394344861b020a)) (q (w 0x1a3400283910876 0xfe407d85db001e 0xb8427786a1077a 0xe3e19b869d0cde) (w 0x19bc19380df061d 0xd04002811f07c6 0x51a06fc0fb0bb6 0x47e07d85db024a))) (q (q (w 0x37c08f80390655 0x176c07c834110f2 0x6ac2ed40df81f6 0x63c23c83c901f6) (w 0x37e007868d01be 0x3c346875b0205 0x1a24081c3150626 0x47a06fc0df023f)) (q (w 0xe3c32c80df07c6 0x1a741fc80fb0bb6 0xf0434240df866e 0xc4418a83f901be) (w 0x47e0f6820281bf 0x3e434882a50c31 0x3c34688530d0a 0x190434e80fb0bb6)))) (q (q (q (w 0xc3c0b58658861f 0x14220b5c69d0cde 0x5ac06f830f8a3e 0x2d610f80b4866f) (w 0x20aa0b2c1650d41 0x3c34683bd0812 0x3e41f183cc8683 0x20140c78164871f)) (q (w 0x17dc05c82df02e6 0xe3c3428341078a 0x14188831504ea 0x13ec06f80fb0bb6) (w 0x19bc0b581030d12 0xc1c11e80b4800b 0x213417887630342 0x143c27b82b904f6))) (q (q (w 0x9ac19b82e10d42 0x3c34680050cb2 0x1a4425580df0cde 0x3e275800582d6) (w 0x1a5205ac4ab061d 0x18418d400f801e 0x37e21383ca80c3 0x143a07dc1ad0291)) (q (w 0x394144410387f2 0x6cc0a2416583a6 0xb8611981da82d7 0xa1a187c4af0921) (w 0xa7c30c4337853e 0xe3e16383088683 0xada1c8c6fd052d 0x86c16d82b785fa))))))) (q (q (q (q (q (q (w 0x164a1e4c26704c6 0x13421f1c0e501ea 0x144416c84b904c2 0x79c130820487e7) (w 0x10de1d983da87eb 0x125c227c4e9067d 0xdc41f7835688d3 0x76e02081da88f7)) (q (w 0x11f6248848f0462 0x14d223fc2d90a1d 0x1df2265c0c501b2 0x3b405b44f7880e) (w 0xace20d82b28a73 0x86a15ac2b502b9 0x14d423d453b8562 0x140c13e8501005e))) (q (q (w 0x16cc13e447b84f6 0xad615a81848a83 0x152e27782d10e91 0x5222bfc2cf0a05) (w 0x154c0e443e987d2 0x8a4282458d8ac6 0xf6a2c8c2cf04f6 0x16ce0898297009e)) (q (w 0x16fe0dc81bd0145 0x18ba2edc1010c65 0xbfc14e45f789d6 0x2aa30dc1e30c2f) (w 0x1e02319c3b1036a 0x182c315866f83a6 0x1a6608782968d0b 0x1c2e0de81bb0e99)))) (q (q (q (w 0x1a621bbc3770651 0x145234cc1bd0376 0x11e23a0c4ef0886 0x16dc2f683a5081a) (w 0x1d260a28873034a 0x187c380c4070e01 0x1a1431a80b901f2 0x6dc3d585ec8ea3)) (q (w 0x11e403d8075081a 0x16dc0d083a50e92 0xa5c08282a510e6 0x17dc30986850c6a) (w 0x1d4430581bd0376 0x17dc30986990ba2 0x187c3e285ec8b6f 0x18d405c80f901e2))) (q (q (w 0x1d40db46858d0a 0x6de152814500f6 0xa940db81650c55 0xa5c08281ad0c16) (w 0x17dc30981bd0376 0x6de34285b70c4e 0x184c0db86990ba1 0x139431141b78bee)) (q (w 0x184c3858639036e 0xe2c23441b78bee 0x1d40a245b7892e 0x16fc3074685824e) (w 0x1e1430745bf836e 0x17e4315470b836e 0x35c2f6462b8a46 0x183c1fc842f0786))))) (q (q (q (q (w 0x16fc31a862b036e 0x4141f4462b8766 0x6ec2fb8613052e 0x1d261de83d5037a) (w 0x18be31c84e30c5d 0x182c15186130ec6 0x1c2c2e881bb0e92 0x182e0db860f0c56)) (q (w 0x183c0dc81bd04fd 0x182c05c8749836e 0x189c3b285ed034a 0xecc38585d10c56) (w 0x17b22e8c1b70c1e 0xae4162850d086a 0x6e413d81b70c1e 0x174430f85bf0c6a))) (q (q (w 0x17b60de81b70c1e 0x1f1a05bc157016d 0x147c31c460b84be 0x18d40dd85ed0ec6) (w 0x187e0db860f0b7e 0x18d2315c38d0915 0x1c2e2f685bf0a46 0xee43a8c4f509c1)) (q (w 0x1d1a0dfc1bf037a 0x11dc08ac305022a 0x1d1e221800d0012 0x11d220bc36b082d) (w 0x6fc3a38417022a 0x162428f86390886 0x37429e85450a8e 0x189c3a4827b058a)))) (q (q (q (w 0x6f430f85ed0e16 0x6e400680090006 0x183c2e885bf0c6a 0x110c3b34003836e) (w 0x1a642fb86128013 0x136c3ad40038006 0x184a006c38306fe 0x104194411589da)) (q (w 0x12c41d684d88083 0x6ec3a68114836f 0x18bc0018623037a 0x45618b848c8007) (w 0xf8a0dcc3170ae9 0x148433841bb81f2 0x5961528164837b 0xd6a0dfc2a30d09))) (q (q (w 0xd6421c4317883e 0xf8e20786ec86b7 0xfee1fd840506ad 0x101600180c70ea5) (w 0xa4429a81b909c1 0xf6437483330222 0xc147800507ae 0xecc1e083b30642)) (q (w 0x10e629088768523 0x140a020c3750081 0xab4149448d89ba 0x43c09d42ab8556) (w 0x151e36887fc855b 0xb7625982dd0a21 0x80a259c10907b1 0x1132288c07503d2)))))) (q (q (q (q (q (w 0x1a8437185650b16 0x4441398296889b 0x103c1b783c08acb 0x149c29e80da86df) (w 0xa941f445758006 0x1626315848487d3 0x121a2c5c42f0a1d 0x140a2dfc3ad085a)) (q (w 0x66c41745d18596 0x93c11b853a8bdb 0x61c38c817102e6 0xa4c0258116849f) (w 0x186400a4117852a 0x111c28a401581da 0x1be428b453b89ea 0x183e1fc83c28bef))) (q (q (w 0xc22384490e45 0x11dc1b584748c27 0x149e001852686d7 0x14aa008c0030021) (w 0xc29a452b8006 0x14b6001852c8a6b 0x159a299c0030a65 0xc2b445678006)) (q (w 0x158e00185628ad3 0x157a298c0030a61 0xc106455f8006 0x187e0018620841b) (w 0x1c8a08cc0030231 0xc16946218006 0x15be001856e85a7 0x20ea311c0030d25)))) (q (q (q (w 0xc2a046278006 0x11ee001847a8a83 0x1632265c0030995 0xb1c3a540038006) (w 0x14cc2ad81e08b1b 0x105c2bb85848ab7 0x15de2998566882f 0xccc25b852d0b3d)) (q (w 0x15522c2c75b070e 0xd5a2cfc1c90a66 0x66440b462b8a6a 0x81401b81fe8c5f) (w 0x18e60e187708c6b 0x160c20a4671892e 0xc6c1ef45838ac2 0xbc2cf468589d2))) (q (q (w 0xf5a2cfc27b04fa 0x1c4a349c4490662 0x83417c46998a56 0xbe614f8284841b) (w 0x15ea2bac0af0ae9 0x12da376c441087a 0xa843ec46f98482 0xc7c315470b81ea)) (q (w 0x176e14f85da8e27 0x1c66135810f0529 0xa42391c057067d 0x532148c4ef0886) (w 0x532059c14b0166 0xcbc24b474781ee 0xa5c26f88428e93 0x12440ed848e8ea7))))) (q (q (q (q (w 0x1d96077814483b7 0x1d823b5c11107b1 0x16c3b0476d831e 0x69c0ae476180be) (w 0x17c02d8761031a 0x86418183630036 0x67c3ae405f842a 0x17e02f8468831b)) (q (w 0x1aea1b1c3810c55 0x1dc6221862b89d2 0x1dc43bac4e30dc9 0x1c3c24847718d8e) (w 0x128c10c82150da2 0xd7c02f84968433 0xbc418581a10b92 0x129437284eb0cfe))) (q (q (w 0x1e3202fc6c704ae 0x1b94178805f03be 0x138c275867f0ee2 0x1b943c3835480bf) (w 0x95c0fd81f509c6 0x1a8c42141f58ca2 0x1d8423441fb821e 0x1b94178830b031e)) (q (w 0x12940fa849709c6 0xa3c12b835f042a 0x1b842c5860483eb 0xc1c15c82c7058a) (w 0x1dd210ac2570946 0x854334458b85e2 0x17e2c5805f03ea 0x17e02f84eb0cfd)))) (q (q (q (w 0x138c37282f10e49 0xcec35d84eb0cfe 0x7d6197805f0876 0x113a10ac2f10f19) (w 0x125a0fac35f03ea 0x854372433b894a 0x19fc19d81df09c6 0x7d402f843b09d6)) (q (w 0x7d6091829c80bf 0x112423d42158546 0xd7e0cf830a8677 0x113e278840109fd) (w 0x169a2c5c0c50d31 0x17c36c45c98ad2 0x1816277850080bf 0x4e2351c3b30781))) (q (q (w 0x86432846d1820e 0x194629885948433 0x15b2387c12b0f59 0x97403680690a56) (w 0x42408685348ee3 0x1e1618e87348213 0x1e421c7c19f071d 0x11c3a94787881a)) (q (w 0x155a3a9c10f0092 0x159a3c8c1e10abe 0xdba3d6c2f305da 0x77c14c436f8766) (w 0x12c088833a8f8f 0xb1c3b182950dd2 0x134429186e109de 0x128c24c84a505e2))))))))) (q (q (q (q (q (q (q (q (w 0x9ac363805f0d36 0x19a436c84eb0cfe 0x1dd436c862b0432 0x3c41f4405f8db2) (w 0xb0c0e3827a8677 0x7842ab855f0a56 0x444089851b048a 0x9ac37d876305e2)) (q (w 0x110c3fb869b0932 0x14fc06e405f80be 0x1ec3b241c78ac6 0x102c1d0847887d3) (w 0xe8e20583a28743 0x158a24cc1130a59 0x442a644a385d6 0x17c3724011822e))) (q (q (w 0x19fc10c866909c6 0x13a435d86d909d6 0x584183405f8db2 0x148c3a141618616) (w 0xe1e1c3881c8433 0x10e2252c44907ae 0x13c4281443988c2 0x13cc280453f8802)) (q (w 0xf6c1a2813a8a9b 0x1b7209dc3b3078a 0x1e7a315c4eb09ce 0x1cc2334c49b0942) (w 0x153233fc0f10542 0x127c270469b857e 0x3642c546bb8942 0x13d41ab458b801e)))) (q (q (q (w 0x1a6600786988d8f 0x15e408a46d9809a 0x1f7c16386de8dc3 0x103c200857a8dcb) (w 0x1d9621786008e87 0x2bc34c47758d82 0xfc415785808d33 0xb8601d82e087e3)) (q (w 0x4b22c0c5230ced 0x17c10d412d8222 0xb6602f82d88437 0x1d5216dc05f05b5) (w 0x17c00c475580be 0x7e02f801e8033 0x1872011c05f0045 0x17c400461d80be))) (q (q (w 0x1fb602f88108fd3 0xfca3f7c05f1045 0x17c1e443f380be 0x11fe02f847e8793) (w 0x19c2127c05f049d 0x17c31c467180be 0x18ec271863080bf 0x1fce00c85b08c73)) (q (w 0x159a3fec12f0539 0x7c2d6480185de 0x16ca404c0190046 0x204e265881184d6) (w 0x1fca40bc1d30925 0xa22411c023003e 0x12bc24a482b8382 0x8c2be483b839e))))) (q (q (q (q (w 0xc0442e48458032 0x86a424c755108f 0xad40c5484d8602 0x204a04cc1210132) (w 0x137413d42b58766 0x213e2b481b89027 0x9ec2cf821f060d 0xaec161856690a3)) (q (w 0x216e16685f090a7 0x16d242ec8130a05 0x12ac24a485f8336 0x44c19983da90c7) (w 0x6d41d8887a90cb 0x21b60d4848690cf 0x21be01080170b55 0x54410d80890b55))) (q (q (w 0x21bc0bb817302a6 0x6940d685fe90df 0x6940d585b490e3 0x21d60d285f08b6b) (w 0x201628f88491009 0x5fc16c825f0149 0x296040817102ee 0x1c9a033c0670279)) (q (w 0x99410d417f824e 0x43c09d472784c2 0x185416c886e9093 0x2140a9821a90df) (w 0x21de16c817702e6 0xbe22a8c5510391 0xbec10d42f983a6 0x12f426a42fb85fe)))) (q (q (q (w 0xdcc16b87550e4e 0x12c625885090a16 0x9219dc1a50675 0x21e600c8023003e) (w 0x12c4402846508d6 0x93a258c5ef0a3e 0x5442d8487b82a2 0x514127807b00ea)) (q (w 0x3442c5487f8c22 0x22063a183c08b17 0x782422c01f1089 0x159409682438486) (w 0x4241bf83568acb 0x33c23b869f06d6 0x1a7e1898443026e 0x5123fec1e90ff9))) (q (q (w 0x21ea441c0750242 0xc84389487b8236 0x2fc06785348e27 0x22261888712910f) (w 0x85243dc02110f5 0x6e43a8421585f6 0x79c0f6886e8ea3 0x35c438814490df)) (q (w 0x8a413d488b8172 0x22561d384869127 0x20ec10d48978a46 0x226e3f383069133) (w 0x1d4244ec2270391 0x1c4e19087130a6a 0xf5a07dc12301f5 0x1a7e1d986eb0d3e)))))) (q (q (q (q (q (w 0x1d4627782cd0f81 0x1ede14387550f6d 0x86a44fc1a5037d 0x20a423c42b7856e) (w 0x20a6087819f1086 0x1352450c45f112d 0x1d542838261097e 0x228e22186ea8a0f)) (q (w 0xa42452c11b0b55 0xb6c15b4291880e 0x229e03a85a2856f 0xa32454c3770921) (w 0x1b0a455c0f105b6 0xdda456c603011e 0xfe2498491007e 0x8ec10d43778512))) (q (q (w 0x22c617986e8915f 0x228a459c32f1085 0x46c2d848b5821e 0x22e61228516916f) (w 0xdda283c3a70a0d 0x93428e48bb83a6 0x1d5439384bd040a 0x936152828705ae)) (q (w 0x22f620d842b1045 0x125a44dc2f31135 0x9c2c748bf896a 0x48445248c18a5a) (w 0x48408d85a2914b 0x2316032888a9187 0x12a2124c24903e5 0xbf429746518ca2)))) (q (q (q (w 0x231e1d387228a5f 0x5c2464c3ad0915 0x156437648cb82aa 0x22fe19788be919b) (w 0x222a467c31d091d 0x2002445c2a30246 0x3bc052480185d6 0x29603e8615114a)) (q (w 0x1e0216cc2d90a19 0x41446248d18382 0x234e02d833e918b 0x77246ac2330151) (w 0x2e43c548d78956 0x1dcc44e86f28f17 0x1dce07486668de7 0xc2244ec3f90bf1))) (q (q (w 0x64c2ff48d985e2 0x23760ef88be91b7 0x62a426c2fd1099 0x119442248df85f6) (w 0x1bde37b827a91c3 0x1882232c4651011 0x3bc3c448e384da 0x1c7601e871c81df)) (q (w 0x5fa1f8c4fd07e1 0x48c452417f8546 0x1446151851089fb 0x10e20dbc523036d) (w 0x1f44334439835e 0x15d600785748f13 0x262246c4110919 0x694127401b8036))))) (q (q (q (q (w 0x93e41587b68133 0x141a003c0070ac9 0x7ac43745078a46 0x2960d380a48acb) (w 0x1c4a3dbc1a510fd 0x3fc14347138622 0xd7400d486785be 0x38e071887a8037)) (q (w 0x210a052c1230149 0x1bc09f486f8696 0x213428e487b8336 0x6640cf85ce8a3b) (w 0x174c06585ee90ff 0xea61d48486914b 0x239632b80d70be9 0x1994473c0d70c05))) (q (q (w 0x187401187f291d3 0x180a30ec45d08a6 0x8123f9c5e50196 0xb5c3aa872703c6) (w 0x1d5414348eb866e 0x23be2ad876291db 0x40e1d981030785 0x146a3bcc3050ef1)) (q (w 0x110c3ad878d11ba 0x1cd43bb82808f1b 0x1e323bbc0d7058a 0x22741e0478d85e2) (w 0x2376255848f063a 0xecc46e851f0ca9 0x1e3431f48f18c96 0x23c432483b309d6)))) (q (q (q (w 0x12ac23e48f18c9a 0x23c429188dc88fb 0x1b5246ec3b30c96 0x23ce36688f189c6) (w 0x23d632b878d0cc1 0xecc360878d0cf1 0x26247bc8f309d6 0x11540aa83c50172)) (q (w 0x22842a386930e26 0x1dd430081ad0e5e 0x41405085e30572 0x204438c812d10a2) (w 0x19e4178888f04d6 0x1b3c316866309d6 0x11bc47983b30d22 0x1c6636688f70a46))) (q (q (w 0x9ec0dc83f101d1 0x1a0c13582b50782 0xecc350873509d6 0x1d6c36c83d887e3) (w 0x23ba36cc4430f1a 0x19dc23f88110476 0xf041fc86d90bfe 0x13ac06280d901a2)) (q (w 0xfc439a8777001e 0xc7424881c50766 0x234427184ab091e 0x19b427588f487e3) (w 0x1c641d984e307e2 0x12ac21783f287e3 0xca223fc52311a2 0x7541f882e30856))))))) (q (q (q (q (q (q (w 0x23741de8491091e 0x1b721f8c7190956 0xecc1e083f9016a 0x12ac46783f10e32) (w 0x71413d46d98e32 0x1cbe13582b90f02 0xc3412b876f09b1 0x162c1a183c48edf)) (q (w 0x110c3ad83d9009a 0x714431458b8766 0xf1415c831d0502 0x40e25583b30206) (w 0x1d8c28d82450ab5 0x162c37d804d05e2 0x3c1d984430eb6 0x40c06280d90d86))) (q (q (w 0xf1636c83f10e32 0xf161e283f10cc9 0x1b66474842f05c5 0xbc4135881110a1) (w 0x1c6436c81028df7 0xfc433283c507e2 0xf1627386d48207 0xfe420487290961)) (q (w 0xecc41443f18a3e 0x171403e824c8963 0x11e423981a10876 0x98425e84d70736) (w 0x178c152882b11da 0xfc41e180b90962 0x1b5428f86c30cf2 0x23741d983c511e2)))) (q (q (q (w 0xd143ad424d8206 0xecc0cf8735027e 0x178c33f88ac868b 0x1fca1e2c6c3068a) (w 0xa2447581f9042a 0x2e4398882b0f06 0x40c46e829f078a 0x180a0fcc8f7049a)) (q (w 0x178c082808f0676 0x7e433c88b51146 0xf5412688f70d86 0x19bc08188dd077a) (w 0x1432047c10311ba 0x13ac36641f98eaa 0x19c44598678842b 0x1852126c2130972))) (q (q (w 0x237412681f91092 0xf0c1fc82dd042a 0x23c29181030766 0x32c3b2433b8bc6) (w 0x86610c88a4878b 0xf1416e824d03f1 0x85446e85230766 0x40c047833b0432)) (q (w 0x19c210ac6cd0bc6 0x84c25c83f50e46 0x19c446384d68433 0x84c13084b907ea) (w 0x183c16e81f9049b 0x23c29183b307aa 0x85408182a50c5a 0x83c126433b91ba))))) (q (q (q (q (w 0x1b3419d80b911da 0xf5410a82a50c5a 0x23c291810311ba 0x23e46e81030cde) (w 0x40e10482bb0b3d 0xf6210ac121116d 0x12e426b424d821a 0xf1627186b08677)) (q (w 0xd2431383b90eb5 0x164a1a4c06d073a 0x5c00e85ef086a 0x13ac31f43f18042) (w 0x171621d818687eb 0x17622f7c4e30bd5 0x2540c5460f89d6 0x62c1c680aa8ce3))) (q (q (w 0x8d40ee438d812a 0x86a0eec1ff0c6a 0x22445742358496 0x5cc0bb885302a6) (w 0x22601380fd0a66 0x18d620f843110f1 0x19fe213842f0bf5 0xb2615e82c90acd)) (q (w 0x19cc21382e30cf1 0xdac1a446d9811e 0x19f4002844308ee 0x1a0a1a4c19f027e) (w 0x19dc1a4871989c6 0xd2630784eb0db2 0x7ea36cc26d04f9 0x43c2fb84b50e92)))) (q (q (q (w 0xbc42fbc10f0f8e 0x4e4182884a8e53 0xc16087826b052a 0xc14398c4e30cd9) (w 0x1e8a182c3490e52 0x138c365474981d6 0xa0410f830c8ecb 0xae40ac47778586)) (q (w 0x177416285cf086a 0x1bbc3c64159811e 0x1e8e178878d8886 0x14343d1851f0bd5) (w 0xb142e784350bc2 0x56404785dd0572 0xc142eb83491096 0xa5c02783dc82b3))) (q (q (w 0x20d43b1404f8226 0xb642fa4305911e 0xd260e181eb03ce 0xc623e3c4eb0cf1) (w 0xc8c1b2801f0046 0x1fb41e847f3864e 0x20a627586728fdb 0x12ac0eec26103b9)) (q (w 0x10d41f982d90692 0x13ac30a85f50552 0x20a41fa81590192 0xc541eb4349811e) (w 0x1a409e43138626 0xd242758580862b 0x16061f6872a8693 0x14ec34b82f30b09)))))) (q (q (q (q (q (w 0xdac1ce86270772 0xc4c3fa819f08ee 0xd2405e80cd0886 0x13ac32b434982b2) (w 0x43418a43498692 0xfcc0f381dc862b 0x776291847f05b2 0x224216cc7290691)) (q (w 0x138c30443498336 0xaa40ee865487e7 0xfcc21a863b09d6 0x138c16c81590192) (w 0x23c1e282d90eca 0xc0412a41dd85b2 0x13040f3825f0126 0x18221f9c1a710ee))) (q (q (w 0x77423780c90b02 0x138c1ea81590172 0xb6404783c505b2 0x77416c873083bb) (w 0xb661dc83d883bb 0x156418243c5888e 0xb8c2f143058ac6 0x77404785dd084e)) (q (w 0x5843d781e088ff 0x14ac29e855701ba 0x1d8c178800f0a4e 0x77423f85e082c3) (w 0x149c29e80dc88ff 0xeec3b544c1801e 0x14f60d388768a77 0x177405c872b0b9d)))) (q (q (q (w 0x160406981608b03 0x11bc04783d507da 0x9ac221804f0a76 0x56423f84eb0bb2) (w 0x34e0ee85d70bd6 0x130434c83bb07b1 0x77c45f875a82b3 0x110c3a686ef0a36)) (q (w 0x10d41f943d985e2 0x34e27180d288ff 0x17fa053c091014d 0x2e4079884b058a) (w 0x161616288708b03 0x8c1b2831901bd 0xc5c1d6801f0032 0xf9c213848b0b12))) (q (q (w 0x37e06981ad0a46 0x235a18bc569100d 0x1d410088590466 0x54c2d786490e4e) (w 0x5cc3a481770112 0xae416285ff086a 0x160431486c5001e 0x44c178812d01a6)) (q (w 0x19dc3b181df111e 0xbc0b0408989d6 0x586135884b04f6 0x44c0b085850111) (w 0x23c178888f025a 0x13ac33b80d3026a 0x1982044c0df0d96 0x1aa2044c08901be))))) (q (q (q (q (w 0xae4162867f0e3e 0x44c0b08523011e 0x19cc178888f025a 0x1974069813509d6) (w 0x23c04486b10d4e 0x8ce1d285c681bf 0xe340c1846d0315 0xbf43f143658126)) (q (w 0x6460c8889085fb 0x21821c6c4e30d99 0x11ac232446d884e 0x1fa417e880888cb) (w 0x11944028847083e 0xbf640f86310cca 0x119610782630069 0xd605482370069))) (q (q (w 0x12ac285827508f9 0x12ac3f9848e8b03 0x12ec31d87548b0b 0xd4c32a4589897e) (w 0x134426787550496 0x11f42c285890c1a 0x142c2fc841f0956 0x110c23a424b8956)) (q (w 0xeac131803486a7 0x18d42e587550136 0x6640d085f307e2 0x23c27d8353031e) (w 0x1f4c218843507f2 0x192c2fc85810496 0x92e131821a806b 0x130201ac0350c91)))) (q (q (q (w 0x3e41e843538a76 0x7c1d580aa87e3 0x5542be808700e2 0x5cc07781770e92) (w 0x3423b40ef81e6 0x107e0498464801b 0x321cec39d08ed 0x91c25b400d8886)) (q (w 0x136c37782478a2a 0x11d2218c5790b4a 0x18fa1ffc43d07fe 0x143c15c84eb11b2) (w 0x193423a83f90956 0xd428f86550c96 0x11962f8819908de 0x105c1a383b907ad))) (q (q (w 0x3423a847706d6 0x3c04784fb082f 0x3ba23ec6550c9e 0x24c13181db05be) (w 0x6842dc853d041e 0x147c306887508fa 0x3cc0af846f006a 0x192c2558465086a)) (q (w 0xfb439d80d281df 0x11bc23283d50c9a 0x147c3d440ef81de 0x11bc01a83d501de) (w 0x18242718602806b 0x146c122830481df 0x5843b182f10586 0x10c20b0c7f50fee)))))))) (q (q (q (q (q (q (q (w 0x29443941db8772 0x182c04a84c284c7 0x134c0d5807d0f62 0x1a0c27586dc85bf) (w 0x98e13185c6860b 0x125c12f825106c9 0x11fc03e853d014a 0x185433d85bd0aca)) (q (w 0x44424c425181e6 0x17d407988768223 0x6ae30a85bd0356 0x97e43280470f31) (w 0x1dba1f6c0d30bc9 0x2d43e983f90572 0x138c366851f0956 0x9ac1ec86d48863))) (q (q (w 0x119621886cd0cf2 0xbc423b83470e49 0x11f633d86dd0886 0xae416288590c11) (w 0x11fe13583d904f6 0xdac1a381db07ad 0x1a0c221800d08ee 0x12440e2847f0cfa)) (q (w 0x1423284ab08fa 0x1e8c33241db8862 0x10c40ed86570cda 0x138c28f82fc83b7) (w 0x1e8c36a42fd84ea 0xd417e847d0cde 0x19bc33c42fd83b6 0x76e0ed803505fa)))) (q (q (q (w 0x110c027853b02c1 0x10d413580b50dba 0x66404786030cca 0x19bc0ed819f0d9a) (w 0x2d601a86cd0cf6 0x198c13583d911e1 0x11fc3d1866c82c3 0x138c2558491038a)) (q (w 0x1bbc3ad416182c2 0x94422182e9065e 0xfcc0d5830506ca 0x3cc052807d04d2) (w 0x18542fa85bd086a 0x11bc1ea80d302c2 0x6840cc818f006a 0x1802052c0b503b6))) (q (q (w 0x58633782a510ce 0x138c2f587a30bb1 0x66405a80a502c2 0x2960ed8035033e) (w 0x2d60fc82610675 0x11dc1cd82df0465 0x1994162830d04ae 0x58636e81990886)) (q (w 0x98a0d5c443082d 0x10d407981ab0342 0x23c27d86d70c06 0x29401a82a3051e) (w 0x1b742558161001e 0xd405286cd09ce 0x87c25a86f682c3 0x1fac3d6857309a6))))) (q (q (q (q (w 0xd5c2bc839b04ae 0x11dc1b5830d0612 0x66416283ff001a 0x76e22187f510d6) (w 0x110c3fa886b0355 0x8ce0cf85e48357 0x139c36e81db0356 0x23c27d866502c2)) (q (w 0x58636684ab014a 0x1d5439381e303fd 0xa7c0e982f905ae 0xd436688d102c2) (w 0xd605284eb014a 0x17aa052c4050591 0x39c45341618e42 0x76e1dd84b28357))) (q (q (w 0x472128c42705c5 0x6d40a6814b01ee 0x1a0c15183e700fa 0x40e1368102836b) (w 0xd436182510d99 0xb2601a86c084c7 0x98c01a838d01bd 0x10143c9853285af)) (q (w 0x85c10981f885bf 0x1c8c14182008427 0x12e41d384970432 0x2d60fc80b50e4e) (w 0x17c286846d0ba6 0x148c21382dd0426 0x84c02f80b483f3 0x185202fc52305ba)))) (q (q (q (w 0x17c28640b589d6 0xf540fc82d680bf 0x7e632582c904c6 0x4d40ee862d00bd) (w 0xf54291864b03f2 0x17e164842704c6 0x19220eec0af0981 0x138c04441f9806a)) (q (w 0x7e43378263006a 0xb8c02f403580be 0x1bd201ac035084e 0x14c42b5405f8326) (w 0xbc431f408984ba 0x4043ec41f98caa 0x1ae4276867c8427 0x98e3a783c28433))) (q (q (w 0x1302141c4a70f3d 0x14b42bd87430806 0x106424142c9801e 0x14404e42d788aa) (w 0x5040c38715072e 0xd417186a880a3 0x86a04ec41b011e 0x18418d8255003a)) (q (w 0x1ad41ae83df09d2 0x5ec17184cd098e 0x2740ad817902fa 0x143411c8481090a) (w 0x1ad2030c41b0a12 0x27403082b305c6 0x23c32f40618836 0x23c2c9409d8cba)))))) (q (q (q (q (q (w 0x7c18d4179806a 0x1144030417b8716 0x5f6210877e80c3 0xace40e88bf07ad) (w 0xa609e80290271 0xb9a0acc35302b1 0x46c29c815102ae 0xb7607f883c82af)) (q (w 0x15da17ec7f10615 0xa409e8271008e 0x118c17e82950532 0x19d40478672808f) (w 0x13741418494860b 0xb1c140827d038a 0x23c01a86a68507 0xcee27186e68637))) (q (q (w 0x27632f80350139 0x18dc0e087810c59 0xd4e2748630868f 0x5741f384290905) (w 0x125c1ae83950312 0x18a40d684690b6e 0x1ba43c684b50876 0x7410b81c31082)) (q (w 0x124c316415d8042 0x57423483590652 0xc0c1788841096a 0x138c275863b0b56) (w 0x7041a383530c4a 0x18c410b82110386 0x576010801d002e 0x112a0c4c3710b05)))) (q (q (q (w 0x70424841c38e0e 0x5760ae85d28423 0x4210bc51f0fa5 0x4613580c501b2) (w 0x612181c3b70785 0x6161ef8837072a 0xa221a3c1c10f79 0xd4e0e0801d1036)) (q (w 0xd66308881b0515 0xf4a1aec2f50ffd 0xdcc24243658852 0xb1c166835886e7) (w 0x7060e0801d0572 0x93216ec42905b9 0x105429983b9088e 0x33406880c9017a))) (q (q (w 0x49439c424d8b0e 0xfe4281435987ca 0x2fc06785328717 0xe5e1f083ca871b) (w 0x102c1fe84410c41 0xd961f383648797 0x6e22f81ad0035 0x16a21e9c4db07b5)) (q (w 0x5aa1ecc0e501ea 0x1ec2d4416b81e2 0x1f2437343df80ea 0xf2a1f9c08f0766) (w 0x11e423b823f05d6 0x14ea1e5c30d0612 0x1b9a1ffc007119a 0xc9c1e84405880e))))) (q (q (q (q (w 0x105e256848e882b 0x230c0a581ab0291 0x3dc01b814c8357 0xa020d5c1ad0356) (w 0x10c6163885d0f2e 0x62225c4e90db9 0x2322232c4330842 0x8941864469884a)) (q (w 0xcc4226446d8456 0x28a1edc3db07de 0x74c36a444d84d6 0x1b9c226866d08fb) (w 0x112c35f86b1006a 0x126632a847f838a 0xab40c9800701c1 0x90c0008753027a))) (q (q (w 0x20042af85430aae 0xa5417782eb052e 0x19c12e4001821e 0x157c299856d021a) (w 0xc34184823f0ace 0x4dc1ed86fc80cf 0x832070c4df033e 0x11b41868309047e)) (q (w 0xa0442e837101c2 0x74c33682c704da 0x71437186d50caa 0x1afc35880350dce) (w 0x1952070c4990896 0x19b430480ff066e 0x14043cf82b9059a 0xd437384dd01c2)))) (q (q (q (w 0x1a0c22586bf0d62 0x11f432a40e18932 0x71407080a30cda 0x1afc35880350dce) (w 0x55c2d140e18896 0x5840e581d1066e 0x112c35f80350cda 0x55e07085eb0d62)) (q (w 0x1374106846d0a01 0x1b8c0ab80a304da 0x5fc186823f038a 0x1b9c18482e90d06) (w 0x1ac422586bf006a 0x1b9c16680e10bd6 0x112c35f86b1006a 0x1b2c1f381aa82af))) (q (q (w 0x55e23f815682c3 0xab61bf838107ad 0x195219bc44d0cd9 0x1f432a415782ae) (w 0x54218866c86ff 0xfe421d80e2802b 0x1b2c1d2847908ee 0x168c00a83e70286)) (q (w 0x173432a81fd00ea 0x1b9c0e2803706fe 0x38a00ac6bf006a 0xfe421d80e3834a) (w 0x50e1d2847908ee 0x51c336844d0239 0xf9c21481b30e0a 0xd437381430d96))))))) (q (q (q (q (q (q (w 0x540e280f30d7e 0xcde15283368287 0x69444f88830d06 0x1b9c0e281430b46) (w 0x50e07986bf006a 0x96c12c81c70501 0x28c186826d04de 0x9c0e8866d058e)) (q (w 0x1b9c0e286e30286 0x1afc01a80e10bd6 0x55c30486b10896 0x71e0ea86d48287) (w 0x1a0c08e82a30289 0xa944618144823b 0xd4373844d0cda 0x6c40e3811d823a))) (q (q (w 0x1afc0e281430b9a 0x55c304801501e6 0x1ac422580e10bd6 0xcdc0d540158caa) (w 0x173436583e7036a 0x71430481970332 0x4720a1c0350dce 0x50c079818f038a)) (q (w 0x5c43da817682af 0xec0e881cd0357 0x3cc0c7803502ae 0xec1ad41578286) (w 0x1f540d0811d0b9a 0x10a421984210d96 0x63c01a81c502ae 0x58201dc14301e6)))) (q (q (q (w 0x7f403e85cd0342 0x1ac400a86550076 0x3842f5844b0d7e 0xee44e83c2802b) (w 0xd92070c4210799 0x3b41e6411d81e6 0x55e16688d88287 0xf320b0c45b0d09)) (q (w 0xf8c23c41b18852 0xebc41041b5880e 0x232441141c7810e 0x73603087cf117a) (w 0x7f61d383ad1045 0x199212dc3af1045 0x1fcc20b426d89d2 0x1b4034852c866f))) (q (q (w 0xd96136809c86b7 0x1bac018804d0ae9 0x138c332404d87ae 0x1d2a1d2c66d06ff) (w 0x138c20e866d0c86 0xd9433583f903fa 0x110c23943658cca 0xfe41cd837f0cda)) (q (w 0x9b432f83650cc2 0xdfe07385b086cb 0x14621edc0951045 0xd942424247848e) (w 0x109441143658912 0x114422b882287c7 0x108621088ca882f 0x11a218c19d1121))))) (q (q (q (q (w 0x10641f144518442 0xf41bc832887c7 0xac41178234807b 0x334015871a846b) (w 0x20c1bd42b18f42 0xb342fd4379864a 0x124411c828a86f7 0x23c32341d783ae)) (q (w 0x12343d944778c8a 0x153c20881a288fb 0x18841ab846d0ba2 0xfbc2ce447f801e) (w 0x146428b82410712 0xdc427d87df060e 0xb1c3a584ef0f3e 0x106421288448483))) (q (q (w 0x8fc1b686208833 0x1f9418683090a0a 0x1043c04425907e 0xa5a020c4ab091e) (w 0xd62121c2950486 0x1ebc2e44335866a 0x894280448d8df2 0x11f224cc2cb060e)) (q (w 0x127418b447d85a2 0xc4e189861e862f 0x4217ec2ef05f9 0x1f842124011801e) (w 0x1afc1aa8674884b 0x74c28885ac8967 0x199436681650e16 0x22ec33c44b789d6)))) (q (q (q (w 0x19f225bc4b70cae 0x127e250849f0ee6 0x12e62f480d10cd5 0x59a141c7850505) (w 0xefc045885d094e 0x5da045c2c7063a 0x59e17081ab0462 0x21b2118c3990355)) (q (w 0x2202170c41d08aa 0x1e2c24a43998a5a 0x18121a0c1d30682 0xd0415c83bf894e) (w 0xb2c2f6434185f2 0x81c14d81f288ab 0xca400980390402 0x20ec0e784d9075a))) (q (q (w 0x19343668265095e 0x7ce290820f09c6 0x5dc0d980a30bd1 0x1472107c0b901a2) (w 0x118429085130c72 0x1c6a14dc3bd03e6 0x56c111841d11ce 0x19340e281d30cca)) (q (w 0x86c273867b0d9a 0xa6c25d8809097a 0x18e41de81f309c6 0x4c416415b8a26) (w 0x124419480390992 0x1934273815b0926 0x12f41de84e30d9a 0x6b41f540398536)))))) (q (q (q (q (q (w 0xeb41ea84870902 0xef423080390a42 0x199406b871a82b7 0x180c24a81c503a6) (w 0x12b40ad842d06ea 0x1934366867b0072 0x1d1201cc4e709c6 0x16e19f801f00b6)) (q (w 0x56e35d86e109c1 0x7ce40b81d31151 0xd5c44484cb0e69 0x129422384eb093e) (w 0x13741d982b306de 0x1a02111c00f04de 0x23c111826f89d6 0x4c0f981ed0086))) (q (q (w 0x13ac3414223877a 0xacc22385788537 0x45627081150d26 0x1a0433e84ef06de) (w 0xa6c11184eb000a 0x88e0f683b3011e 0x13bc1b7849f0229 0x1cd208ac0050766)) (q (w 0x157415a80070e26 0x1a4c147800504d6 0xec43eb42b58766 0x181c0d5808d04d2) (w 0x35c1fc81ad00ea 0xf0441d80b90972 0xd9c18f83290e6a 0x6e407484f506ae)))) (q (q (q (w 0xecc1de8693056a 0xa3c00280430026 0x7b408a808f0dbe 0x9ac1de801303e6) (w 0x23601c8223051e 0x45604782830dcd 0x1c9c1eb81530b89 0xb2417482010662)) (q (w 0x1df442881c5081e 0x414163844d0116 0x14ac03a85570486 0x36406285eb0352) (w 0xfcc304811501a2 0x1404686e70dc6 0x23c111828f04d6 0x10c00e80390766))) (q (q (w 0xce402d408d83da 0x1c9c2698497095a 0x5540a984b503fa 0x175c0908099110a) (w 0x221c1fc85f30352 0x1cd41e080b901aa 0x195c13985351112 0x111c0ad835709d6)) (q (w 0xdbc15986930876 0x19b4335865909de 0x7b40f9808d0cce 0xecc04783bd07aa) (w 0x10c009801d0072 0xc2c0c787608027 0xc5c24684970476 0x221424c84b5093a))))) (q (q (q (w 0x9c4277828f05e2 0xdbc21d844702b6 0xecc27782b3094a 0x23c329828f000a) (w 0xc2a02dc0130072 0x1274138848d0eda 0x221424c874d0876 0x1640f882f10f72)) (q (w 0xe402d81df00ba 0xa3c1d984a509de 0x16604780130ca6 0xfd202dc64f1111) (w 0x4c32a801300b2 0xa9444140138072 0x2e430085e30352 0x14b439a80d5019e))) (q (q (w 0xad413986631112 0xd5c0ad84eb0cf2 0x10c36786910af6 0x111c25284ef06de) (w 0x23c36983b30566 0xe436a864b03da 0xfe407140138026 0x163c02ec3c100b3)) (w 0x2bc22383e91112 0xecc21b83d7020a 0x8d8d9e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,262469585564377967416532369433),(1,3910970977696532963332),(2,1491011),(3,161634048204819),(4,572010485164728345),(6,572010484829118496),(7,67),(8,212951378718396210410770571270),(9,1040455218041118805),(10,139649050722388),(12,119860593524869),(13,1013423726082072711),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(20,17593863946245),(26,16980287575),(28,140202832748629),(29,9445872502344801468436),(30,14228693133),(31,125908309803157),(32,139103590654164),(35,262463237892168246970890264598),(38,1906761930002791919634795867602965),(39,423386197420032007),(40,4401753353801517744990785513848969),(44,999885439207891037),(45,50778205220596546967584774),(46,67101175955382626792652868),(47,391843406097358868),(48,9445872500154771898583),(49,59848580340445931772117127),(51,17614035677211874224287231211657641988),(59,572004985123282969),(63,1139528917520195737),(68,3910970979345934680080),(69,8449171782446271078421),(70,1397802070200949678653570621750114449889161593586295414790),(71,16979255381),(75,8191210148874247389319),(78,139102583685172),(80,46732801359901),(81,68723033915428),(82,262463237855234218180017823750),(83,7674566190327542120583),(89,7969822190145161552008),(90,15503482934),(91,102814404739219),(105,1139537711398584407),(111,9372085527155850346583),(112,986407079945412756),(113,999920074092650643),(116,549493036112338997),(119,10470015004),(125,8302007711856162185364),(129,297270014556389382),(132,15089828501747556081668),(136,14647106643980540108804),(139,84023517582450822507331602),(140,25994340335139282386731012),(142,1013427027301343385),(143,8523224517304988532871),(148,8191327264457945718919),(150,47832917008403),(152,1031440875048476825),(157,391859898503315476),(161,990910679572979859),(167,34088887230489),(171,572025875844038685),(172,232759024621407228233905127428),(173,36875558281517513046507570),(174,1335320),(176,8302007728900135895174),(178,1031423831812808851),(179,623988277361495025147052269716),(180,15944596504596),(181,68008866570379870677942408),(188,1139490979067232343),(189,1035947775090065607),(190,140202431127709),(191,855784545856987271),(194,549710667369788644338594611334),(196,2211045119104011747347490360803356),(198,572010482681380889),(200,15944596504593),(213,623988277361513036796581281932),(216,1013428677709635732),(218,563003285440143392),(219,139103322087600),(221,815235655193903188),(222,1148541614803321039),(223,6752269527285920596103),(224,117108928127037),(225,262472306053458114634320543810),(227,923334141617086609),(228,160531650748420),(230,633901772974213054942042914868),(235,125906229502100),(236,8302025743848535875744),(237,51682885181459),(238,25388475337674377253666820),(240,161631296610310),(247,7010591510958125006983),(249,1031440875048476804),(250,855785096552431769),(252,139650191917119),(253,391851654649405465),(254,1013429776953016372),(262,38085074311363111413989420),(263,343042014856283047643649711166492617506837),(264,15839568035),(265,1031441425005715589),(266,810732055700734004),(267,140204712960188),(268,7181353014),(269,102266259734690),(280,5111711973283744732749792606847120),(281,126454038536225),(282,105016045478050),(288,572025876582481973),(289,1324088530372313094),(291,1648387290794016846),(292,1035927981732978822),(293,837766849014022289),(294,67294743390343628106073905321132367893),(295,7047484998005965422740),(296,139103590686933),(297,131401304367238),(301,8043721781721263382580),(303,391843405627465735),(305,414377898989232148),(310,14429880372),(311,138553968263222),(321,8449171783546856448020),(328,4686035998007800537143),(333,139653479907382),(341,33539064520742),(342,47834259398735),(344,247727118711201797),(345,69821590973803184872153170),(346,1012673339441315432870722314246),(347,9408654724793481052317),(356,20771337599837721755763337266649415684),(361,307041168527758110209454997532),(363,8302021240249244057760),(364,51683154124822),(365,851279847053607069),(366,1013428127954018461),(367,122406174350330066272141318),(368,1153045214363517085),(369,139103590686940),(380,1031427681043259561),(381,105015642783906),(382,30239724142614),(385,50583239294995),(386,1139528367697477686),(391,15369347236),(393,1787980734951243780),(394,47830903496711),(395,499942443484299308),(396,887298196832829572),(397,139103254085719),(404,116561924366468),(405,125358017388676),(406,125358554259588),(410,1040455223410811033),(411,1031444175731146957),(413,138553968279676),(414,126458200178887),(416,567031853027434068035802669138),(418,4685909891720541315092),(419,15369609379),(420,1677901841),(424,53330475188253),(425,959367887847710748),(426,69823015346224),(427,15053020595190753755202),(428,123709488152729),(429,1787965337627672585),(430,69826370822199),(431,53330475089945),(432,138548934582325),(433,2150170653798360943369593620054020),(434,77379554490087313092378676),(437,53332622811168),(439,563017029469773901),(441,77379554490087315038904480),(443,1031440875249901732),(444,71334740884036637108084869),(445,954848891298807869),(447,64381941411478204589310004),(449,572024229395554336),(451,572025878461669447),(453,121504424476732),(454,14942245541958624911366),(455,563003283896442905),(456,423386197419933718),(457,628941247698974383220416757902),(459,1013430876867567812),(460,20771337580031890127002026914892267524),(462,53332622827552),(464,68725986926624),(465,563003284902903825),(466,12080627764),(468,77379554490089513927573649),(479,130300651741244),(482,69825095983126),(484,9408654726442077364369),(485,20771337609743962300903637598471553056),(487,7969952814319322701874),(489,67625804152854),(492,7896021699202881994838),(493,8043699249427126542388),(495,7895967656007152246870),(497,8302030245798761365556),(500,55616823422432118175875205),(502,1139509671972495384),(504,990909029164687513),(506,15503523894),(509,123314344747336099095494722),(511,32040113279992926235451411),(514,9372080965826292457557),(522,1031445275242299525),(523,8302039254097393516596),(524,1013431426489106600),(527,7674764365205163180177),(528,8080633258976881049740),(529,139102919516317),(530,309512818435974972918718758944),(536,53327991848977),(539,47834460635158),(540,140202833838225),(546,572024229395554366),(549,17047412862),(550,68723168157732),(551,68726725238869),(552,2150098844812863689663359781904406),(554,68722496839697),(561,34088551653395),(562,995412629462950021),(564,9445746394417000456352),(566,7315234848),(571,139102583947432),(573,170161456337575601869779096912309474443270),(574,68725181423645),(575,11419342035485515612285418489941327265160715501584),(588,68727664525357),(591,100067638599762),(593,14610298722576773791788),(594,572025877991931983),(596,200118431744044),(600,3579082729299831611417),(601,9371909859826039488560),(603,7822248242503286702132),(613,15089819494550180372486),(635,563003285440069692),(636,1153061707440578750),(638,84122774044726),(643,626465670110148971608518500514),(659,1751936540138848260),(660,436895898602283028),(661,1769950938648330244),(662,1787965337157812228),(663,9408839379524223475862),(664,1751958533056086060),(665,1823994134176776196),(666,1842008532686258180),(667,69827377856604),(670,76472675441733133644497041),(671,68725584339004),(672,2150098844208105591415719610859524),(673,3318037),(674,3350805),(675,125358956986572),(677,572025878662783005),(678,68726724984891),(679,3350817),(680,213308208881668),(681,3252517),(684,3252519),(685,2435177404754204606468),(686,3350823),(688,14352044320389790793794),(689,1783483730447679532),(692,1842030525603495980),(695,207993875794555023565875363844),(696,105011884048467),(700,14942340130748496445506),(701,14610298737421724516418),(702,92368775725188),(703,563017029805056045),(705,2150173130585465956269840052797468),(709,4685909891720541552693),(710,69827377725493),(711,125354124558468),(712,563000534513369133),(713,954843394345042004),(716,32947139699609123953328172),(718,33551602609416438540681262),(719,19949489871648497523113990),(720,1134987379439861884),(724,963850593599782998),(725,819735405523927094),(726,126453636186244),(727,1008886589873487968),(728,810728206269186100),(729,391858251249369095),(730,88520953921552),(735,9445746397714998100125),(749,959367338091946117),(759,127003794587672),(763,8522967767039405907993),(764,140754468774108),(770,69827377856572),(775,127003793997848),(777,2576128491667288936085707345477676),(779,828762948495523990),(780,1031425481885687956),(781,828762948495548566),(782,9408852910117267865652),(784,262470492037476332793191841836),(785,14647012062339038109700),(789,1499262),(791,68725987065885),(793,8301827550826086908040),(796,1335422),(801,98966516506685),(808,4021867631414518071340),(813,9445746397716005191887),(820,8389484597),(824,8191286718314249896081),(835,69825297080375),(837,382843355748802580),(839,563000534983155732),(841,69824827506767),(845,8389492795),(847,314468810091798113996593373205),(849,50583374045252),(861,7181320242),(867,123315119627687931564097602),(872,247715573369307155),(876,32989308690452),(882,16912310325),(884,69827377741886),(886,119687567288493311217205314),(888,7674552683927042113669),(889,10773281375254831374340),(893,314463067140626506661740584978),(895,34088551882774),(896,563003285574426644),(897,84122774044758),(900,977373488384573524),(902,16980418756),(903,117110270566547),(904,69827176415287),(907,689132662241525788),(908,127005807853622),(909,30240126828564),(910,108313439338637),(915,102266461036706),(916,1040401338749870105),(918,101715093667892),(919,1139536612490141749),(920,127005673635892),(921,9297843613625530097688),(922,47834460618772),(923,9408852891972372971662),(926,77380587521269540660576461),(927,990910679572979845),(928,572025879535558743),(929,119688268305299409180672066),(931,65289853400915678338285701),(933,69827377725500),(934,69822679760934),(936,69827377668125),(938,1139514621721690274),(939,32989040255012),(940,103912238432364),(941,572010484829143110),(942,69822679744544),(943,34088551882790),(945,69822679785510),(947,53332622934041),(948,68723033915412),(952,163422896224259102404061036553),(954,1139536064882147356),(955,29140078297108),(956,553977392339886100),(957,563009333223923732),(960,16980418724),(961,101167217877140),(963,563003286043729945),(964,1013402835159752844),(966,8522967772538641825847),(967,436900846605959197),(968,3910970977696532979718),(970,30240126844950),(971,118761550749717),(973,125908376912005),(974,47833453846550),(975,68727664902197),(976,238708374114467845),(977,1040401339421220919),(978,62870636653085369849487502),(979,7674624745369370738828),(980,1144031964371361887),(981,86321730322579),(982,1819524075560099884),(983,69822679752751),(984,7674606730971398152334),(987,36890539468760561195183159971834658868),(988,69827377741879),(989,139653815763070),(991,68722698199065),(992,563017029335351325),(993,563017029335293981),(994,562997787881611284),(995,15504015414),(997,66497856833787026402869393),(998,9445746394417134698656),(1000,8117414171977224265876),(1001,140754468774076),(1005,1135007172124975158),(1006,563003285440167968),(1007,16912310332),(1010,8389361723),(1011,69827176046639),(1014,68916889267328125742186644),(1015,7859141737249185743005),(1020,69827377455136),(1021,108312969494662),(1022,855785096552456327),(1024,1819512527802261548),(1025,932341890627543180),(1029,69822209974304),(1030,981902380337037398),(1031,1026939476591673476),(1032,391858251249393671),(1033,67623992074276),(1034,563003286044188704),(1035,125907236200617),(1036,9297978721614351212598),(1037,959366236432547868),(1040,936844940499099788),(1041,981897982156111924),(1042,6493974569610130817159),(1043,125356742189110),(1044,127007820775478),(1047,32988368994321),(1048,213312571277356),(1049,53332622442513),(1052,92369245626500),(1055,68725651120160),(1056,69827377872958),(1057,391858252256043033),(1058,119860593524904),(1060,391859900516605972),(1061,32989040254996),(1062,140200551743650),(1063,477435990219538476),(1064,19949563690151639423008774),(1066,53327991848980),(1067,436895897662758937),(1069,92369446740029),(1071,702640708921819161),(1074,47834259185671),(1076,8449455562006065258644),(1077,69825498636355),(1079,391858251249164297),(1080,88520954478620),(1081,6789163011584847675537),(1082,92369782513692),(1085,1677885457),(1086,828755251175686193),(1087,85772108308513),(1089,6789163015433339699335),(1090,69827176546359),(1091,15089819494548301324294),(1092,32039855016569794759639046),(1093,453137137139644127582418804757),(1094,69822679760918),(1095,69822679785494),(1097,490925348289396781),(1098,9445746397716005118112),(1099,9335065933273747808416),(1100,8449491593552198967458),(1101,69827176136751),(1103,6752269525636653154439),(1109,55617266207344130883035289),(1112,69827377741871),(1114,4685909891720541560857),(1116,572024227046481959),(1120,119994299969648774449610758),(1122,455608179411777897987972440073),(1129,117661570228367),(1130,62870636653088118829883534),(1132,69823015346208),(1133,1008892084880678937),(1135,67102135271651103980306574),(1136,1148540514352070824),(1137,2150158270771006118239079124811820),(1138,6715425576530815139861),(1144,15504015486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2710599,get4 s2710599 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2710599 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0c09680e31181 0x12dc1e082f107f2 0x198c152808d0686 0x1b54252864b077a) (w 0xecc04786d30072 0x12a2046c6910d9e 0xb242cd85370afe 0x13bc06c80c50996)) (q (w 0x149c11588308133 0x35406185370a06 0x19e2057c4ef0822 0x192c15987b903d6) (w 0x21c421d808c8187 0x26405786010186 0x13bc1b7801308de 0x1b4c01c86d5094a))) (q (q (w 0x1a4436783b3011e 0x2c4444408d8bc6 0xd0c200843702b6 0xdbc1d987350786) (w 0xd5c22382468163 0x221c04640c38b4e 0x1b3c34880c30162 0x13bc1b783b3094a)) (q (w 0xe436a808f0da6 0x23443287c6811b 0x1c9c269408d8766 0xe6c04f825302a6) (w 0xd3c0d1818b030e 0x129c254846d05d2 0x1f0c141808b11ca 0x1cb4152879f0482)))) (q (q (q (w 0x176421d8437020a 0x15842ca80c30a9e 0x111c277836f0cfa 0x3561d984a507ae) (w 0x239413b838b01c5 0x1ec2d581f30cae 0x4561de80b9028a 0xfe41f480e30b55)) (q (w 0x4543e283c30bea 0x2d42ec81ad01aa 0x414009846f09d6 0x111c0ad843b086e) (w 0x13bc1b784a507ae 0xa6c1fa83b3011a 0xccc4328437008a 0x2e00580390766))) (q (q (w 0x2c0868333086d 0x2d6275867c8017 0x13bc39a83110161 0x30a058c3b3094a) (w 0x2c42758005110e 0xdbc1d984a5016a 0x356005872909de 0xd0c06780bf0731)) (q (w 0x1a0c42188490662 0x35437186a109d6 0x2fe00580390766 0xab412188c5069d) (w 0x14ac3a185570662 0x36406283c10a5a 0x19b413582830116 0x1b8c1d983bd0262))))) (q (q (q (q (w 0xf424940cf8caa 0x8741fc88710356 0x3140e2859f0782 0xb1c04586090172) (w 0x11f41358283089a 0x1a0c06782a50cda 0x11bc2f5865509d6 0x2fc007800b0766)) (q (w 0xef40478039011a 0x10ec02e85b0819f 0x36c3dc80270062 0x15742a285f3000e) (w 0x2c406180af0132 0x129400782a5093e 0xa3c277836f0766 0xf041fc87b680bb))) (q (q (w 0x9c018843b042a 0x17cc00380db0f72 0x2bc04c855d0a8a 0x127c05880c30172) (w 0x3c1de805d0262 0x13bc1b783b3094a 0x9c0f9405d851e 0x90409685d70a6a)) (q (w 0x1742f382f10186 0xecc252800f077a 0x15f202ec4ef06de 0x16c01383c100b2) (w 0x10ec22385f101b6 0x2bc04c8545025a 0x2c406182f10f72 0x3c02e85d50c9e)))) (q (q (q (w 0x13bc1b783b3094a 0x1764098865680b3 0x2c404c83f509d6 0x3c1de8059016a) (w 0x13bc1b783b3094a 0x2fc0058013019e 0x1b1c061400b811a 0xf40a988988027)) (q (w 0x9e411d820f02e6 0x1d8c37d81e10572 0xfe405c826b035a 0x155c06b86070782) (w 0x1cd406280d90a56 0x219415a8013063e 0x1a4c36f84eb0d02 0x4c433586e70766))) (q (q (w 0xe404686370ca6 0x23c005869d077a 0xf439485e8807b 0x13ac34080390dce) (w 0x16b2005c08f0016 0xa940b281b31106 0x199401386030bca 0x14d405c80af110e)) (q (w 0x219400380b1056a 0x4c2ae86cd0c9a 0x1b5c277836f0d2a 0x23c36d83b3094a) (w 0x4e01c800b0dba 0x1ec02881510b59 0x186c44f80fb013e 0xbb423f888b0246)))))) (q (q (q (q (q (w 0x2e429f82e905e6 0xa0c16382410f3e 0x11bc2f281a90546 0x1b5c25284ef06de) (w 0x199423e86030d2a 0x1934009867b0682 0x23c36d83b30d9a 0x9e00580390dba)) (q (w 0x34409d810d0161 0x19ec1a08665004e 0x19341d986d70026 0x1b7404786db0d9a) (w 0x1d5a005c0390016 0x4e16786050452 0x140a013c4ed0b55 0x151a01cc4f107de))) (q (q (w 0x1aa201ec3ad074e 0x42c4434051811e 0x1b4202cc13f027a 0x1b40348535110e) (w 0xe9c241405b80b2 0x1b607583cc80bb 0x23622d83730f99 0x6b40a5805702c1)) (q (w 0x15e092835907ca 0x26604780350d55 0x27e21782e30d99 0xc32057c385070d) (w 0xd432240b1858e 0x138c36d40b58ca6 0x55420e83f6817f 0x82417580468187)))) (q (q (q (w 0x13ac36d40cf8416 0x1a043d186da81ab 0x2c36486e701aa 0x186436940d9817e) (w 0x97a06dc653054a 0x3e406d4115808a 0x36c09886d281b7 0x110c45840db8ca6)) (q (w 0x11a430e83648263 0x67c3ee413b8a42 0x58622187b882ab 0xa520b9c2bf0611) (w 0x99c12541878f3a 0x6ae20386a28347 0x113a0d9c2f106a1 0x6e62cd83570952))) (q (q (w 0x1e9a0f0c46d0c09 0x68441941ed810a 0x7ce275866483e3 0xb34104c42508f1) (w 0xdb427f420b881a 0x14c2107c40b08e6 0x584335421585de 0x8ae1d5825a8447)) (q (w 0x88a121c3fd0b39 0x195c136865f013a 0x14d2111c66103e6 0x88c1d2424787fe) (w 0x2ac04383da8447 0x694134807d015a 0x9b432f40ab8456 0x88c1f3813a815b))))) (q (q (q (q (w 0x11641f283648277 0x4ec32e800b0cbe 0x88c0d682230a42 0x8ae0d682228277) (w 0x19b40f988d90cad 0x51a125c6430276 0x208c0c0808306fe 0xf9c1f182d70906)) (q (w 0x20e04a80910446 0x1ec404187c10cb9 0x16ec1d8878900fa 0x13bc321824b032e) (w 0x17cc09d866d0446 0x148c1f281cc8107 0x51a04ec223013a 0x5440b685b100f6))) (q (q (w 0x4a409280ab030a 0x10b420b841d1046 0x27433580830446 0x120c06181fc8157) (w 0x20c055822308b6 0x6c2055c09d0cd6 0x197c005865d0e2e 0x20c0af82230156)) (q (w 0x20e115809d0cd6 0xf9432e800b0cbd 0x18f204ec22307ce 0x2b2041c09d0106) (w 0x7cc32b82f10bee 0x1cc433280830bae 0x117444a40838cca 0x106c215880c813b)))) (q (q (q (w 0x2b6291873c8157 0x51c0a4807d054d 0x4b417784a28187 0x15542a9854301ba) (w 0x56206ec02f0392 0xd4028404f809e 0x4960cf830c80a3 0x1662094c19f0611)) (q (w 0x4ee37485170712 0x1aba0acc28b0105 0xf0a0b6c6bd01b2 0x42c1b14181880e) (w 0xedc1da802d06d2 0x1e3c09c8479027e 0x1024065852910ae 0x2c358402d832a))) (q (q (w 0x2c2fd41858d7e 0x14c14e41958bfa 0x2c35541b180aa 0x8a414041cd8d6e) (w 0x7f6167860503e7 0x1ada111c0db0bd1 0xc6c35940998132 0x14602886b48457)) (q (w 0x1c02020c0410bf1 0x13743cf424b81a2 0x96e04786b284a7 0x9f212fc2cb0ad1) (w 0x9ac3b4426784a6 0x82e01c820a84db 0x5ca13bc43d05b1 0x13a42ef417385d6))))))) (q (q (q (q (q (q (w 0x46025801084f3 0xbc4447876304fe 0x44149427f84d6 0x1a9a008c26b052a) (w 0xae427b425b84b6 0xa2e42d86528507 0x15ba0e1c3890385 0x1426f827310ca)) (q (w 0x137c4374293851e 0x41e0838854852b 0x140214dc35b0279 0x9f214ec2cf1126) (w 0x9ac0ab874b02c6 0x10a40364157859a 0x58e0c9885e80db 0x167a10ac2eb0429))) (q (q (w 0x212c26d80c10b66 0x9ac16885910a06 0x4f408a82468183 0x2382123c10f0052) (w 0x11ac33842a788d6 0x122c22e8418855b 0x114c24242b38912 0xacc1d38419108a)) (q (w 0x31c31142b388d2 0xad6274864c818f 0x1fb20f0c1e10f59 0xf4420a83250842) (w 0xb260d384650102 0x184a165c3d30a01 0x160c0cb87f908da 0x20a168c3710892)))) (q (q (q (w 0x3fc04142d985ba 0xace0d682b281ff 0x2b216ec8031089 0x11041ce40ad875a) (w 0x22e04584f68623 0x1a3a078c0f10105 0x238c13e431b858e 0xc24186823f0eee)) (q (w 0xcc61fe8474863f 0x15f219cc4e70c7d 0x8e43d283790122 0x5440a982e5045e) (w 0x18340b881770a7a 0x8d40c14151810e 0x14c0d1815302ea 0x15f404880a70152))) (q (q (w 0x20840a880fd01d6 0x1ab2029c0870c1a 0x1dda053c6df006a 0x204a075c1930192) (w 0x11b4186879f043e 0x72c04141518586 0x5c6142808282a7 0x20a0bac2890105)) (q (w 0x3e40414177850e 0x60e146808281f3 0x20a072c0e50105 0x3d404140ed81da) (w 0x406080808281eb 0x20a0e5c2a50105 0xa7c04141d183a2 0xa1615080828473))))) (q (q (q (q (w 0x20a143c2d50105 0x9d415441d383a6 0xa3616d80828513 0x20a14fc7830105) (w 0x186404142a18eaa 0xaa63f78082854b 0x20a16ac81b0105 0x21a404142db904e)) (q (w 0xcfe39f808285cb 0x20a0ddc1bb0105 0xf24041416582ca 0xd0e2ed80828683) (w 0x20a1a7c8170105 0x93c04142b7856e 0xbe617c8082849f 0x20a1a8c8ab0105))) (q (q (w 0x141c041435b86ee 0x37e13a80de86c7 0x20a1b2c27507d9 0x9d4069435386a6) (w 0x5ae0b5808281a7 0x20a0a1c1430105 0x9d40b3436787e2 0x8c613a823082cf)) (q (w 0x20a0ebc1d70105 0x36c04142138426 0x88e111808281b7 0x30a041c3d90105) (w 0x9d402940c384ea 0x145c0e186e880a7 0x103406041c389de 0xada060c28f000a)))) (q (q (q (w 0x56213ac28d0f96 0xafc12f4287850e 0xa360d485be84bf 0xafe35287290d55) (w 0x3621b4c6ab09d2 0xb0c3c840d9811e 0x12a21b6c10310a2 0xb1c281879f06e2)) (q (w 0xdd61c1862086e7 0x15421bbc4070b19 0xb1c0454379842a 0xd3a045c4070636) (w 0x47c35b431b864e 0x5941ef831b0b52 0xb9208fc64703a6 0xae432381d3007e))) (q (q (w 0x1cdc259411f823e 0x170c359817f0122 0x63c0cb819905d2 0x1c0c43e830d060e) (w 0x3c407a80830bfa 0x5941ef81d3023e 0x47e32381d302ea 0xb1c1b084290d91)) (q (w 0x11d4220820a82cb 0x191c324828b0be2 0x17c40cc86410ca6 0x57c329840d0c92) (w 0x36405a417f88de 0x13ac394863e816b 0xc22172c64d0417 0x10e42dc41e183c2)))))) (q (q (q (q (q (w 0x200419c430788aa 0x148427c8419060e 0xba416f81e10caa 0x64c1668309062a) (w 0x19240ed86410c9e 0x193216fc0b50f0e 0x1ba40fc830789d6 0xaca0fcc0b50a26)) (q (w 0x1c240fc86550a42 0xb7c2ea862f0c92 0x7e62f883bd016a 0x10a422f81a900b9) (w 0x104c201857880bb 0x193c0c7850303c2 0x76405a84ef0c82 0xe9c0de86550516))) (q (q (w 0xdf415a8647006a 0x19520dec05d0be2 0xa2c3a581d989c6 0x1740de83f90c9a) (w 0xad43238035016a 0x211419b864a80bb 0x21ec2ea41bd80ba 0x3842dc80b901e6)) (q (w 0x6a40de82d70762 0xec416885b881c3 0x6b424186051136 0x111c17285030baa) (w 0x38414581f90876 0xef4320864f09de 0x191c05a803508de 0x17602e8419056a)))) (q (q (q (w 0x17432a84e30c99 0xf9c10585d480bb 0x17432682b50c8e 0x2202ec64d03b2) (w 0x190432780af0486 0x110c10781310e82 0x2d4277805d0c92 0x67c006859c8013)) (q (w 0x4c43a086410c9e 0x2d42778443041e 0x1924004875b0772 0x67c188400980ba) (w 0xce2006c05d0c92 0x12429a40af821e 0x2bc1ee8029027a 0x11d41b583fd06ae))) (q (q (w 0x2d4320864f03b6 0x1924004819f0caa 0x1952024c00d00ba 0x38631f800909ce) (w 0x33c3ca81510f21 0x91c1ab40cf85fa 0x9cc000883f0816 0x1a407080cf0ade)) (q (w 0x193c09c8029027a 0x5fc05a83bd0c82 0x340cf803507aa 0x1743248049087a) (w 0x60048655015e 0xb72004c3070c7d 0xd0413a80850866 0x3630682b702fa))))) (q (q (q (q (w 0x12602e81f10c91 0x41415681c71089 0x24c12a81df0722 0xd040068301097a) (w 0x1242dc817d0c1a 0xf540bf85f110ea 0xd400085d501f2 0x2405a81610caa)) (q (w 0xd9a024c05d0c92 0x20e404b4085864a 0x10cc07180850afa 0x20440140858876) (w 0x97c41740818682 0xe8c0b983570ad2 0x20e404085b90342 0x214422809b0316))) (q (q (w 0x1834327823b0602 0x110421d817d0c82 0x96412f4081887a 0xd5c40083090616) (w 0x16e40d083a30af2 0x20415b800d043a 0x21d40248441087a 0x5840bf86550be2)) (q (w 0x183432780f90012 0x2d401a83d50c82 0x42ea805d0c92 0x15e408882768013) (w 0x2004017839f0ac6 0x113442583cb05d6 0xc24058823f0746 0x1662006c2c70342)))) (q (q (q (w 0x1f942a683fd0622 0xc2411f800d041a 0x6841d181510162 0x17432486410c9e) (w 0x2d40048513058e 0x10cc1d78052801b 0x21340d187a48093 0x1bc441c82ad0a5e)) (q (w 0x211415380950756 0x183400685b90092 0x42ea81a50012 0x192a006c5f102fa) (w 0xfe425381670922 0x13bc163874b0f3e 0xd40d2800d0caa 0x17c40798009016a))) (q (q (w 0xd40bf80010baa 0x602e864907aa 0xff411287f906e9 0x67c44d830d0816) (w 0x13bc163874b0f3e 0x3621f83308013 0x600082b50c8d 0x432284070ecd)) (q (w 0x2c27486468093 0x1d5a029c0010c8a 0x1340c0405d843e 0x5fc024808b0356) (w 0x3641d9800b0c92 0x4322864708ee 0x16c1c081b88003 0x3440084049907e)))))))) (q (q (q (q (q (q (q (w 0x28426f803a8023 0x14c326403b81ae 0x1d7c02586fe809b 0x138c3d480008097) (w 0x1934026864909d2 0x13605c81588003 0xea2000c0010c95 0x12c3c8405388be)) (q (w 0x106291804080b7 0x1d7a040c051006a 0x362042c2f71172 0x3f416440978522) (w 0x28627585e48137 0x2057c7970a05 0x101c3bd40b185f2 0x33e1788240816b))) (q (q (w 0x1afa070c8190ce5 0x19d2071c6b1011e 0x41633b86730016 0x135401d84bf0541) (w 0x17f41d3830d04ae 0x12ac312842f0156 0x1a942fc82b90a46 0x98a01dc2510a46)) (q (w 0x170c20f82a101ae 0x2ac2fe83a7032e 0xb8c1fc842f0856 0x189401d82510d4a) (w 0x98c1b1403b8572 0x6b42ef80cb0c8e 0x2ac1fc82b90c4a 0x109c352816f0bfa)))) (q (q (q (w 0xee29185f90076 0xee01d85230fa5 0x1f9c40540ab8d6a 0x15e41ab81e104be) (w 0x13bc0d083a3001a 0x32e1038000801b 0x35e00082a50d81 0x5d2088c1d30001)) (q (w 0x25c33c413181ca 0x204bc6c10daa 0x2bc425407580ea 0x59e1018000815f) (w 0xc24075823f0a81 0x4fc09c830d008a 0x772022c0c9058a 0x236c2f040eb805e))) (q (q (w 0x2c2e0413990fe 0x6540cb816f8b86 0x6c417f824f01f2 0xa1400d805700e2) (w 0x244031864c80e3 0x3e40ca819702de 0x15c19e8071028a 0xa140c7801b09d6)) (q (w 0x2c041401b8246 0x3d407281bb004e 0x21cc0004027851e 0xf940ca819702de) (w 0x6c01380fb07ce 0x164a00dc2850246 0xf7c1f4800b037e 0xf9c0b5818f060e))))) (q (q (q (q (w 0x1eac14280fb07ca 0x6e00d812301e2 0x9e0d8829f05f5 0x3d40a2803702e9) (w 0xde0918285031e 0x51401387ab0b5d 0x4d40ae828501e2 0x6c14280d6804f)) (q (w 0x96c3a880da80af 0x3e427680638d4e 0x1b2c01385ff00ae 0x48c00d84e7031e) (w 0x13ac301401b806e 0x1932013c19901e2 0x5140d085c700fa 0xa1409184eb031e))) (q (q (w 0x7ba00dc01b004e 0x5d417f87fb025e 0xd4c154870f07a2 0x9e0af842901fe) (w 0x13b401384eb0399 0xde27586c2804f 0x6c01380a1033e 0x5c411688d4804f)) (q (w 0x15e048801d05f6 0x15c11782370151 0x63c0b180910762 0x9c00e82fb0272) (w 0x15e00d80a10036 0x15e02b87fd0001 0x4ac0ca83430049 0x2dc17340718266)))) (q (q (q (w 0xd0c14f8177004a 0x1c4276819505aa 0x6c09c84fb0002 0x96013819300ae) (w 0x13b42fe80350329 0x9c09c80250c0e 0x6c05081930036 0x9611c80008037)) (q (w 0xd4182401b8036 0x13a42d640278cea 0xcac191858e80af 0x7041df821080e3) (w 0x16a418c81790b42 0xc6431c807100ae 0x15c1a3832880af 0x15e02b832d0632))) (q (q (w 0x13dc1e382b90099 0x1c342c7404d880e 0x29a038c5a100ae 0x148404e408381b2) (w 0x28612580d8813b 0x362029c1af00a5 0x126c32840a786de 0x2de17881288153)) (q (w 0x1a7a06bc2c704cd 0x13bc44d40db8886 0x3d6132800081cb 0x2094c1530001) (w 0x984000412b84d2 0x1f603e80008273 0x203dc07b0001 0x1cc000407980f2)))))) (q (q (q (q (q (w 0x54e0e8800080e7 0x20aec2a30001 0x794000416383c6 0x5be0f3800082d7) (w 0x20b8c1eb0001 0x7540004173839e 0x5e60fb800082ef 0x20bfc1e90001)) (q (w 0x7fc00041818396 0x65610280008317 0x4ea000c2010001 0x444249413b8936) (w 0x129c12980a28347 0x68e0d1858e8147 0x124c24781c50145 0x1c62c7807100ae))) (q (q (w 0x15e03880570345 0x822044c7e70111 0xe623c83810072 0x28e09581710001) (w 0x11409f802b0501 0xae0c980c9058a 0x11607a81390435 0x2cc0a5812700ad)) (q (w 0xf5406980988167 0x34e03a80568193 0x3d6090811b00ad 0x1e42093c1770f35) (w 0x1d1c059414b848a 0x5de08881748167 0x18e07880630bfd 0x68e065824902cd)))) (q (q (q (w 0xbd4160812d08f5 0x6ae13584ef0d0e 0xdc33b868d019d 0x6e61ea822b0d92) (w 0x5de07c818102ed 0x1f420dcc6a70372 0xb341fc85ff10e2 0x39427f821b0572)) (q (w 0x15a40eb813b0476 0x111c0ad835704e2 0xbc4388849900c6 0xef436286290d1a) (w 0xecc25284ef014e 0x1b2401b86770372 0x213a031c3d50456 0x21440880e90356))) (q (q (w 0xecc25280630026 0x13bc362868d0372 0x8ac36480370cee 0x2142009c6c107aa) (w 0xbbc135804b025a 0xcc018871a80c7 0xce16086d88063 0x21636584e30d85)) (q (w 0x1cc41240138026 0x86c09480ca814f 0x15a02ac16b00aa 0x6600c801f0046) (w 0x196a00fc42b0836 0x4443c0402388ae 0x4a6088849481d3 0xc3a02ac0550315))))) (q (q (q (q (w 0x1ec038413b82e6 0x4c359407180ea 0x4ac03e80ca80eb 0x7242a9859682b7) (w 0x5ce273867a82d7 0x124c0c1831d0505 0xc7409441838222 0x1cbc10b4129894e)) (q (w 0x139408f41ab8d9a 0x1b3404781ab0302 0x2d409483c68357 0x22c0c081830172) (w 0x1b340d586db080e 0x139435b40b582e6 0x1b3404580d90253 0x11e41a6804c82e7))) (q (q (w 0x26436d8233080e 0x1b340b9811109ca 0x1ec02b404d816a 0xa1c09c80550196) (w 0x60409880f106a2 0x13435540558222 0x27c301404d8d86 0x2d60c0811e813f)) (q (w 0x15a065c16b06e5 0x5e0108017003a 0x7602684e50399 0x8601980a901ad) (w 0x13c0a884710b21 0x1134017826b01ba 0x129c248403384da 0x13e03a85e0809b)))) (q (q (q (w 0x65206ec4e30039 0x14b208fc13902de 0xca003c559000e 0x31418140338182) (w 0x14cc1c681068183 0x1dc2062c28f000a 0x103401c410780de 0x29a01cc2cd0c5e)) (q (w 0x26c00c8057010e 0x60888000810f 0xe2043c1a7010d 0x3f420a40398332) (w 0x3de07b80568137 0x363fc800d0111 0x128424e88850431 0xf1c018852a8113))) (q (q (w 0x12c08b80110a92 0xc6060826b001e 0x30628a87790a35 0x19ea07ec4e50895) (w 0x180a08bc4ed09d2 0x11c4060413189d2 0x1e443d782450616 0x9fc42582270576)) (q (w 0x1d8c02580310022 0xf5407e808905e2 0x15543794011822e 0x2154158810b018a) (w 0x45c00880d1033e 0x4427486aa8023 0x7b423388de8023 0x69c09983ab012a))))))) (q (q (q (q (q (q (w 0x1c3c0958087002e 0x21e19080ca8063 0x6204ac4e50d95 0x116c0d4828d112e) (w 0x1cc02b40c18a46 0x1484146801880e7 0x6204ec1a9013a 0x148c05680610046)) (q (w 0x1ccc2ee402388b6 0x31620286b0815b 0x86a018c4230061 0x5c15440cb802e) (w 0x4ce00b853c81fb 0x15209cc0170469 0x5c0224055802e 0xf842138022802f))) (q (q (w 0x11607380708047 0xd643e6808d02f5 0xb140d9408d835a 0x11c414d86ec82d7) (w 0x10a40be809c82e7 0x1d2c0c48500813b 0x8a4043417b89de 0xb1c06b868b0502)) (q (w 0xe4c1ca88d2810f 0x60e038814482fb 0x24604880e701ed 0x48c0d2870f0305) (w 0xf5a073c0f302ba 0x3de197817d0ae2 0x30a091c4350265 0x4ac03e86330122)))) (q (q (q (w 0x2ca048c1ad07ce 0x5740d680fb008a 0x4bc02b404587ce 0x1ce03c80728167) (w 0xcc203cc3370031 0x26436d40fb887a 0x181c01a85fc8133 0x61401a86e6825f)) (q (w 0x124433c413387aa 0x60e43d85c682fb 0x1ada043c0d1010d 0x1a92068c6c30022) (w 0x4fa0c4c6a70022 0x62a0cac06f033a 0x108c060412b8256 0x4a609486dc8183))) (q (q (w 0x66633a84e50d05 0x4fc2e680650145 0x8f41b64195832a 0x1d8c3ae84630096) (w 0x4620cec26b05e2 0x33405e84310086 0x1c3c0c185c700ae 0x26c0ce867b0062)) (q (w 0x67c0158603086a 0x1a5436686c301a2 0xac04f40318d6e 0xc636d86950062) (w 0x10e44781370339 0x1c6a04dc4e90061 0x19d2021c6890086 0x714021809f89d6))))) (q (q (q (q (w 0x26c35e86b50f02 0x8c05540318062 0x1b5400a87808047 0x139435e404389c6) (w 0x44365409b8dce 0x10c1de80dd01c6 0x10436a40438136 0x26c055802309ca)) (q (w 0xc2011c1290086 0x9ba011c0230112 0x3241ea809900ee 0xcec04c40318046) (w 0x8c064803107aa 0x14c17080788047 0x8a018c3b10852 0x45c33a4041819e))) (q (q (w 0x21a020c0050082 0x7f4054404389de 0x13bc3cf837101ca 0x1ada029c2c70e96) (w 0x10403cc4ed09d6 0x1400486768083 0x2401b40878cd2 0x2603b80870cd2)) (q (w 0x26004886b0d19 0x137c1e2869302f5 0x1eb40a8829d026e 0xac1768053049a) (w 0x1d2c1b886690482 0x3c277879f058e 0x104021800908de 0x19a41bc40098046)))) (q (q (q (w 0x49410f838f0562 0xde0cf82c7089a 0x1afa020c0950d65 0x4a4021c4e309d2) (w 0xc4a03bc00900a7 0x33405e810902e6 0x21e1ab82090af6 0x3ec18883a1063e)) (q (w 0xb1c34a86c3033e 0x21c0ca40958cd2 0x5418883a10d06 0x2840cf803701f6) (w 0x19a416386a10d96 0x8c04a84e3012a 0x180a01bc0770012 0x7340158461013a))) (q (q (w 0x1732043c6dd0d2a 0xa241a481df0256 0x24147810f0f2a 0x1cc051409580ee) (w 0x434081806680e7 0xd2422a87a1017a 0x1734037887b0336 0x254341870f00e6)) (q (w 0x61400a802b0c12 0x21c00582c70d42 0xf540118669006e 0x21c271800900ee) (w 0x19a41ea8009006e 0x1a02004c02300ee 0x7cc1334023804e 0x9e42f24027859e)))))) (q (q (q (q (q (w 0x1741aa402b8012 0x33c30740378586 0xd942f485e5001e 0x17942f7802b0012) (w 0x16c3b140098012 0x13942fe402b85e2 0x374358405b8c12 0x19e230809c80bb)) (q (w 0x1af2010c0270041 0x33a013c0750156 0x1b5433c806f801e 0x63c185407389ca) (w 0x1de0db848b04ae 0xcd400f8019075a 0x1b4c291806105e2 0x19e400483e500e6))) (q (q (w 0x1ad427286d500f2 0x124200cc6cd0d82 0xb1c13d81c5077e 0x138c35f407384d6) (w 0x2433a802700e6 0x6627480790032 0x1b6c29180610119 0x1adc33d83e500de)) (q (w 0x2400c86c30252 0x5c40fa401980f2 0x90433a82e902ba 0x1adc004800f019e) (w 0x240228678804f 0x1ce00c80090026 0xf5403984eb0209 0x1bc36940738032)))) (q (q (q (w 0x1e60398019006a 0x1be03780df02d9 0x1e4289801907aa 0xf32039c8f100e6) (w 0x1e7c1b880210172 0x1d2c12083f905e6 0x3c01184ef058e 0x8600483e707aa)) (q (w 0x59408e80f30461 0x12c096885106c2 0xbc40d680f50122 0x4ec275802104d6) (w 0x6401a8013001e 0x8603981270012 0x129c06b87970a09 0x4cc00a82c70922))) (q (q (w 0x241f3800b09c6 0x6403980130042 0x1bc35840158012 0x2c00a882901ba) (w 0x641ea80090026 0x4c02281cc802b 0x2400c83d5002a 0x11600a86cc8043)) (q (w 0x13cc0cb883f0005 0xf34057860307f2 0x30c03885c700da 0xc9c0d680f5028e) (w 0x9b41e7802f0172 0x19ec135844d00c6 0x3c16380450042 0x7341f380990dae))))) (q (q (q (q (w 0x6400983d5002a 0x45c04f40038012 0x862758718802b 0x51424b81790921) (w 0x1f407b84a701e6 0x16d430285f5096a 0xb1c2a587410b7a 0x13ac01184fd03e2)) (q (w 0x49c01085130886 0xc1ea846f0012 0xca00ac7c7002a 0xcec010c009026a) (w 0xc3728015077a 0x84001402f806a 0xbe01780428043 0x4d413d80eb04f9))) (q (q (w 0x3cc09140338012 0x1af4004812f0b86 0x8f418581a109d2 0xcc15d802b0476) (w 0xdc3a6804b0112 0xef400186ff02d6 0xbc00a82f104d6 0xbc178800f0482)) (q (w 0xbc178878d002a 0xca00ac0150006 0x25a015c26b0226 0x11bc0b086b10116) (w 0x1afa017c28f01ba 0xc06e802f004e 0x1e0435a4027802a 0x1e340c4827f038a)))) (q (q (q (w 0x9c0b680e305e2 0x11bc06e8009026a 0x5400880150006 0x22c36a40278006) (w 0x1ac4071816d005f 0xddc339403381ba 0x5401384eb006f 0xc00a80330006)) (q (w 0xcc27580228067 0xc00a8011004e 0xd43728020802b 0xd400a86db077a) (w 0x180a010c0150252 0x19ec001803901ce 0x9e00a8009001e 0xd400a86db0042))) (q (q (w 0x19ea010c0150252 0xc010801502c2 0x8601a80150db6 0x1b6c010828f004d) (w 0x5435b8015006a 0x9e0b080368043 0x223c0ab82c70055 0x9c03a81050016)) (q (w 0x8400e86dd0012 0x9e00a8099002a 0x3e00780cf0cf5 0x61406c802f00e9) (w 0x54010801d0d62 0x162c355401d8012 0x9c1478021002a 0x1ada001c003003a))))))))) (q (q (q (q (q (q (w 0x42001c003002a 0x5ac36d860300fe 0x6400180150012 0x5433d800307aa) (w 0x2400a800e8013 0x103c20081c28013 0x5400486dc801f 0xc276800309ca)) (q (w 0x5d2004c0e90007 0xc0bb40118302 0x6627486da802b 0x114405b401d8d7a) (w 0x67c087818d05e2 0x8e06a80228043 0x262013c0bf0dcd 0x7417883d50bee))) (q (q (w 0x8c01380150bd2 0x76004801d07aa 0x13a42f280f90021 0x2d42ef40118222) (w 0x4600180110006 0x8ec07f82870195 0x1a6c16683170b9e 0x124409d84a70c0a)) (q (w 0x210424c86e90892 0xbc400e811109de 0x4600880150006 0x442f584e30bc9) (w 0x3b40ba4011802a 0x8e27486c2802b 0x1264222800d06bd 0xa3c00282f1033e)))) (q (q (q (w 0x13a436b800d89de 0x1aca013c023003a 0x7401386b9001a 0x1b0a013c0530022) (w 0xae00e81610e52 0x1c1dd86bb0af5 0xa403482930ade 0x21541d08311027a)) (q (w 0xa3c002819f0072 0x1e001810f04ee 0x4401383bd003a 0x9c008802b010a) (w 0xb6403386be804f 0xc5a015c00300b6 0x129c065869b0476 0x3fc14384910276))) (q (q (w 0xbe0018111003a 0xe2401781310bf9 0xbc43dc88850932 0xae00e802b09de) (w 0x1c740d780a700ad 0xe5c2e68143067e 0xbe00184e507c2 0xbc35f84390b85)) (q (w 0x87422a883f07f2 0x644063887a805f 0x8542b1856b04ba 0x8fc17882eb005e) (w 0x1efc3ef814f04ae 0xac0af82cd0326 0x74147800509f6 0x52a015c011004e))))) (q (q (q (q (w 0xa6424e82710666 0x221444681870932 0xbe08784ef05e2 0x95419782e903f5) (w 0x32c0b78093092e 0x1b7401884af098a 0x19c00b85cd0f76 0xc08880ff050e)) (q (w 0xd2c23682ca802f 0x2ec09e82fd020e 0x17c16681930f7e 0xa3c002801701de) (w 0x74017810f0692 0x4601380110056 0x2a200ac0030029 0x56200bc41308da))) (q (q (w 0x5f425386050572 0xc08880ff003a 0x129c34186050fb6 0x44433d817d09c6) (w 0xc00e801109f6 0x59c09c81b08023 0xc0bf80250316 0x2c400a821300ae)) (q (w 0x440018111004a 0x5602685368023 0x17ac3c08223015a 0x444008818101ba) (w 0x1ec0d1401d8006 0x441ad402780ae 0x74015c0030222 0x3741b486b0803b)))) (q (q (q (w 0x1641fd40318022 0x41cd806508f2 0xe0c25a81df09ae 0xb4c157835d0556) (w 0x884016800d0a4a 0xc243c082570f5e 0x11bc178875d0112 0xc4088819f01ba)) (q (w 0x122000c0030022 0x3140aa8815036a 0x437180090dce 0x67c00880dd0062) (w 0x4400480e08003 0x540048680801b 0x140008199001a 0x60018111003a))) (q (q (w 0x37435886ad0041 0x12c445a80c4801b 0x3606e800d011e 0x19f434180db0689) (w 0x374002800d0ce6 0x600e80110002 0xc240cb815b0b81 0x15411185fb06f6)) (q (w 0x177408881810012 0x17417880030022 0xc0ba400d8022 0xb60018158803b) (w 0x3f2018c0030201 0xc16d40338006 0x10e001835a806f 0x3c2022c0030445)))))) (q (q (q (q (q (w 0xc07c40498006 0x13600181108097 0x54a029c0030301 0xc00d40558006) (w 0xe00180248037 0x13402980110085 0x1b0c274804e804b 0x2c13c40438002)) (q (w 0x10c00680250bca 0x8e0008022801b 0x1b0c01187290d65 0x4400680dd0d96) (w 0x2400c40238002 0x127400780148033 0x1400883691082 0xb2000c2f10002))) (q (q (w 0x124401f84a70eb2 0x13a4094400f8022 0x3402680190002 0x20401d401587aa) (w 0x2c02680008033 0x61400c816d057e 0x34011801101ba 0x13bc0074001802a)) (q (w 0x402680090d02 0x2406e86828013 0x102000c0110002 0xaa004c5e10026) (w 0x1b32000c0010006 0x4fa006c00109d2 0x15ac052825d00d6 0x158c298810b0c46)))) (q (q (q (w 0x22411082bd008e 0xbc43ae83090f5e 0x400686b4801f 0xc402a801c801b) (w 0x51403d80d28023 0x343d186aa8027 0x3406c8045006a 0x6608f8032802b)) (q (w 0x5600681610029 0xa3c00280830041 0x56006801502c2 0x5400087c70d99) (w 0xc0b18616802b 0x402886d28007 0x400a86c0803b 0x1dd40608600802b))) (q (q (w 0x1da010c00108de 0x18400f8547007a 0x429183e5066a 0x840c9800e803f) (w 0xbc4366801f0bc6 0x435a8691002a 0x436986b5022e 0x3c1ea801c801f)) (q (w 0x53403d80f4801f 0x14c0d6801d8292 0x178c025801507ce 0x5400586a90002) (w 0x340178001001a 0x5c302401f801e 0x6c3fc82cd0e96 0x4007801f0cf2))))) (q (q (q (w 0x1c3c0598002802f 0x5a001c0110066 0x3e00782cd01ca 0x433c80370005) (w 0x1aa400f800f0c02 0x400680150016 0xf9c025801c8007 0x4a005c053035a)) (q (w 0x3e0d280490f56 0x4600080030da9 0x48408d8055004d 0x4e029800f01ea) (w 0x1ec4078141001d 0x37402580530032 0x180400880130002 0x3e00085e30002))) (q (q (w 0x242f1800b01b9 0x11400780050072 0x4406e800d006a 0x1b0a004c0030002) (w 0x264301800700ce 0x138c06e83bd09ca 0x1e004800d0022 0x4542ad8295052d)) (q (w 0x4f417e80290176 0x43c003819302d2 0x19e4004800d000a 0xc31540018002) (w 0x2 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h36 h44 h52 h58 h59 h60 h64 h79 h100 h120 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u52 (R u36 Z2655 36) 52) 60)
  have u50 := (R u60 (R u52 (R u36 Z2661 36) 52) 60)
  have u56 := (R u60 (R u52 (R u36 Z2664 36) 52) 60)
  have u20 := (R u60 (R u52 (R u36 Z2667 36) 52) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2710599 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1038 u116 116),Z2335,(R Z3953 u50 50)⟩,⟨Z284,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2482,Z4063⟩,⟨Z505,(R u79 Z1599 79),(R (R (R Z3180 u58 58) u64 64) u190 190),Z505⟩,⟨(R u79 Z768 79),(R u37 Z1960 37),Z3670,(R u79 Z768 79)⟩⟩,⟨⟨(R u65 Z31 65),(R u21 Z1078 21),Z2362,Z3996⟩,⟨Z369,Z1423,(R u37 (R u21 Z2720 21) 37),Z4101⟩,⟨(R u79 Z543 79),(R u36 Z1727 36),(R u120 Z3298 120),(R u79 Z543 79)⟩,⟨(R u32 Z797 32),(R u36 Z2022 36),Z3822,(R u32 Z797 32)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1133 21),Z2387,(R Z4020 u20 20)⟩,⟨Z465,Z1507,Z2850,(R Z4133 u50 50)⟩,⟨Z600,(R Z1814 u100 100),Z3417,Z600⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3907,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1215 120),(R u79 Z2418 79),Z4041⟩,⟨Z484,Z1546,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4159⟩,⟨Z683,(R u101 Z1898 101),Z3519,Z683⟩,⟨(R (R Z959 u20 20) u51 51),Z2250,Z3931,(R (R Z959 u20 20) u51 51)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u21 Z1046 21),Z2342,Z3960⟩,⟨Z290,(R (R Z1338 u89 89) u122 122),Z2486,Z4083⟩,⟨Z516,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R Z3205 u122 122) u125 125),Z516⟩,⟨(R u79 Z774 79),(R u37 Z1972 37),Z3749,(R u79 Z774 79)⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1083 21),Z2368,Z4000⟩,⟨Z403,(R (R Z1443 u96 96) u124 124),(R (R Z2776 u50 50) u56 56),(R Z4116 u50 50)⟩,⟨Z547,(R Z1760 u100 100),Z3318,Z547⟩,⟨(R u79 Z807 79),Z2046,Z3854,(R u79 Z807 79)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1156 85),Z2399,(R Z4025 u20 20)⟩,⟨Z471,(R u32 Z1514 32),(R u120 Z2889 120),Z4139⟩,⟨Z614,(R u36 Z1825 36),Z3424,Z614⟩,⟨(R (R Z906 u20 20) u50 50),Z2154,Z3913,(R (R Z906 u20 20) u50 50)⟩⟩,⟨⟨(R u36 Z150 36),(R u120 Z1227 120),(R u79 Z2427 79),Z4045⟩,⟨Z491,Z1553,(R u123 (R u121 Z3039 121) 123),Z491⟩,⟨(R Z695 u142 142),(R u37 Z1906 37),Z3525,(R Z695 u142 142)⟩,⟨Z970,(R (R Z2270 u100 100) u124 124),Z3938,Z970⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1065 85),Z2348,Z3984⟩,⟨(R u79 Z331 79),Z1353,(R (R (R Z2589 u113 113) u116 116) u122 122),(R Z4087 u50 50)⟩,⟨Z528,(R u37 (R u1 Z1666 1) 37),(R Z3210 u122 122),Z528⟩,⟨Z788,(R u101 Z1988 101),Z3773,Z788⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1107 85),Z2372,(R Z4004 u51 51)⟩,⟨(R u1 Z420 1),(R u85 Z1475 85),(R u120 Z2793 120),Z4123⟩,⟨(R u79 Z556 79),(R u36 Z1770 36),Z3323,(R u79 Z556 79)⟩,⟨Z814,(R u120 Z2057 120),Z3871,Z814⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1170 85),Z2409,(R Z4029 u20 20)⟩,⟨Z475,Z1519,(R u120 (R Z2907 u116 116) 120),(R Z4143 u50 50)⟩,⟨(R u79 Z645 79),(R u37 Z1874 37),Z3488,(R u79 Z645 79)⟩,⟨Z923,(R (R Z2168 u105 105) u122 122),Z3920,Z923⟩⟩,⟨⟨Z172,(R u57 Z1248 57),Z2439,Z4052⟩,⟨Z497,(R u32 Z1560 32),(R u57 Z3111 57),Z497⟩,⟨Z719,(R u37 Z1913 37),Z3610,Z719⟩,⟨Z981,(R u37 Z2284 37),(R Z3943 u20 20),Z981⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1073 85),Z2356,Z3990⟩,⟨(R u79 Z344 79),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2700,Z4091⟩,⟨(R Z538 u15 15),(R u101 (R u65 Z1692 65) 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z538 u15 15)⟩,⟨(R u32 Z793 32),(R u101 Z2000 101),Z3816,(R u32 Z793 32)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1111 85),Z2379,Z4015⟩,⟨Z459,Z1500,(R u120 Z2839 120),Z4127⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1810,Z3372,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u57 Z2076 57),(R Z3900 u20 20),(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1190 32),Z2414,Z4036⟩,⟨Z479,Z1536,(R u120 (R Z2911 u116 116) 120),(R Z4149 u51 51)⟩,⟨(R u79 Z657 79),(R u101 Z1889 101),Z3501,(R u79 Z657 79)⟩,⟨Z929,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3924,Z929⟩⟩,⟨⟨Z179,Z1305,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4057 u50 50)⟩,⟨Z501,(R Z1579 u15 15),Z3129,Z501⟩,⟨(R u79 Z751 79),(R u101 Z1938 101),Z3663,(R u79 Z751 79)⟩,⟨Z1018,Z2329,Z3948,Z1018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z1039 u116 116),Z2339,(R Z3954 u51 51)⟩,⟨Z286,Z1325,Z2483,Z4064⟩,⟨Z506,(R Z1601 u96 96),(R (R (R Z3181 u58 58) u64 64) u190 190),Z506⟩,⟨(R u79 Z771 79),(R u37 Z1961 37),Z3742,(R u79 Z771 79)⟩⟩,⟨⟨(R u65 Z32 65),(R u21 Z1079 21),Z2365,Z3997⟩,⟨Z386,Z1428,(R u101 (R u85 Z2736 85) 101),Z4102⟩,⟨(R u79 Z544 79),Z1755,(R u120 Z3304 120),(R u79 Z544 79)⟩,⟨(R Z799 u15 15),Z2026,Z3823,(R Z799 u15 15)⟩⟩,⟨⟨Z88,(R u21 Z1140 21),Z2388,(R Z4021 u20 20)⟩,⟨Z466,(R u32 Z1511 32),Z2858,(R Z4134 u51 51)⟩,⟨Z609,(R u52 (R u36 Z1821 36) 52),Z3418,Z609⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3908,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨Z139,(R u120 Z1218 120),(R u79 Z2421 79),(R Z4042 u50 50)⟩,⟨Z486,(R Z1547 u96 96),(R u123 (R u121 Z3036 121) 123),Z4160⟩,⟨Z684,(R u101 Z1901 101),Z3521,Z684⟩,⟨Z967,Z2253,(R Z3932 u50 50),Z967⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u21 Z1057 21),Z2343,(R Z3981 u20 20)⟩,⟨Z291,(R (R Z1339 u89 89) u122 122),Z2487,Z4084⟩,⟨Z520,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R Z3206 u122 122) u125 125),Z520⟩,⟨(R u79 Z775 79),(R u101 Z1985 101),Z3752,(R u79 Z775 79)⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1085 21),Z2369,(R Z4001 u50 50)⟩,⟨Z404,(R u21 Z1449 21),(R u120 Z2790 120),(R Z4117 u51 51)⟩,⟨(R u79 Z550 79),(R Z1761 u100 100),Z3319,(R u79 Z550 79)⟩,⟨(R u79 Z808 79),(R u120 Z2047 120),Z3866,(R u79 Z808 79)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1157 85),(R Z2404 u15 15),(R (R Z4026 u20 20) u50 50)⟩,⟨Z472,(R u32 Z1515 32),(R u120 Z2899 120),Z4140⟩,⟨Z616,(R u52 (R u36 Z1828 36) 52),Z3425,Z616⟩,⟨Z920,(R (R Z2164 u105 105) u122 122),Z3916,Z920⟩⟩,⟨⟨Z152,(R u57 Z1239 57),(R u79 Z2428 79),Z4048⟩,⟨Z492,(R u32 Z1554 32),(R u123 (R u121 Z3040 121) 123),Z492⟩,⟨Z700,(R u37 Z1907 37),Z3545,Z700⟩,⟨Z971,(R (R Z2273 u100 100) u124 124),Z3939,Z971⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1066 85),Z2349,Z3985⟩,⟨(R u79 Z334 79),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2591 u113 113) u116 116) u122 122),(R Z4088 u50 50)⟩,⟨Z532,(R u37 (R u1 Z1672 1) 37),Z3211,Z532⟩,⟨(R u32 Z789 32),(R u101 Z1995 101),Z3774,(R u32 Z789 32)⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1108 85),Z2373,Z4008⟩,⟨(R u65 Z434 65),(R u85 Z1481 85),(R u120 Z2794 120),Z4124⟩,⟨(R u79 Z557 79),(R u36 Z1774 36),Z3325,(R u79 Z557 79)⟩,⟨Z816,(R u57 Z2067 57),Z3872,Z816⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1171 85),Z2411,(R Z4032 u20 20)⟩,⟨Z476,Z1525,(R u120 (R Z2908 u116 116) 120),(R Z4146 u50 50)⟩,⟨(R u79 Z647 79),(R u37 Z1878 37),Z3491,(R u79 Z647 79)⟩,⟨Z924,(R Z2169 u122 122),Z3921,Z924⟩⟩,⟨⟨Z173,(R u57 Z1251 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4054⟩,⟨Z498,(R u32 Z1562 32),(R u57 Z3112 57),Z498⟩,⟨Z720,(R u101 Z1933 101),Z3612,Z720⟩,⟨Z988,(R u101 Z2311 101),Z3944,Z988⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 (R Z1075 u69 69) 85),Z2358,Z3991⟩,⟨(R u79 Z346 79),(R u123 Z1376 123),(R u37 (R u21 Z2710 21) 37),Z4092⟩,⟨(R u79 Z539 79),(R u101 (R u65 Z1698 65) 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u79 Z539 79)⟩,⟨(R u32 Z794 32),Z2011,Z3817,(R u32 Z794 32)⟩⟩,⟨⟨(R u65 Z67 65),Z1129,Z2382,Z4016⟩,⟨Z460,(R u32 Z1501 32),(R u120 Z2840 120),Z4128⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1811,Z3378,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u57 Z2080 57),Z3901,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1196 32),(R u79 Z2415 79),Z4037⟩,⟨Z480,Z1543,(R u57 Z2924 57),(R Z4152 u51 51)⟩,⟨(R u79 Z660 79),(R u101 Z1891 101),Z3505,(R u79 Z660 79)⟩,⟨Z930,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3926,Z930⟩⟩,⟨⟨Z181,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2474,(R Z4058 u51 51)⟩,⟨Z502,(R u79 Z1591 79),Z3158,Z502⟩,⟨(R u79 Z752 79),Z1957,Z3665,(R u79 Z752 79)⟩,⟨Z1020,Z2330,Z3950,Z1020⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z1040 u116 116),Z2340,Z3956⟩,⟨Z287,(R (R Z1336 u89 89) u122 122),Z2484,Z4081⟩,⟨Z512,(R u32 Z1609 32),(R (R (R Z3184 u58 58) u64 64) u190 190),Z512⟩,⟨(R u79 Z772 79),(R u37 Z1969 37),Z3746,(R u79 Z772 79)⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1080 21),Z2366,Z3998⟩,⟨Z400,Z1434,(R u101 (R u85 Z2742 85) 101),Z4114⟩,⟨(R u79 Z545 79),Z1756,(R (R Z3313 u96 96) u124 124),(R u79 Z545 79)⟩,⟨(R u79 Z804 79),(R u36 Z2029 36),Z3824,(R u79 Z804 79)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1142 21),Z2390,(R Z4023 u20 20)⟩,⟨Z469,(R u32 Z1512 32),(R u120 Z2887 120),Z4135⟩,⟨Z612,(R u36 Z1822 36),Z3420,Z612⟩,⟨Z883,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3910 u50 50),Z883⟩⟩,⟨⟨Z141,(R u120 Z1221 120),(R u79 Z2424 79),(R Z4043 u51 51)⟩,⟨Z488,(R Z1548 u96 96),(R u123 (R u121 Z3037 121) 123),Z4161⟩,⟨Z690,(R u101 (R Z1904 u69 69) 101),Z3522,Z690⟩,⟨Z968,Z2256,(R Z3933 u51 51),Z968⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u21 (R Z1059 u5 5) 21),Z2345,(R Z3982 u20 20)⟩,⟨(R Z296 u69 69),(R Z1340 u122 122),(R (R Z2511 u50 50) u51 51),Z4085⟩,⟨Z521,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R Z3207 u122 122) u125 125),Z521⟩,⟨(R u79 Z776 79),(R u101 Z1986 101),Z3755,(R u79 Z776 79)⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1103 85),Z2370,(R Z4002 u50 50)⟩,⟨Z405,(R u21 Z1452 21),(R u120 Z2791 120),Z4118⟩,⟨(R u79 Z551 79),(R Z1762 u100 100),Z3321,(R u79 Z551 79)⟩,⟨(R u79 Z810 79),(R u120 Z2051 120),Z3868,(R u79 Z810 79)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1166 85),(R Z2406 u15 15),(R (R Z4027 u20 20) u51 51)⟩,⟨Z473,(R u32 Z1516 32),(R u120 Z2901 120),(R (R Z4141 u50 50) u51 51)⟩,⟨Z617,(R u52 (R u36 Z1830 36) 52),Z3427,Z617⟩,⟨Z921,(R (R Z2166 u105 105) u122 122),Z3917,Z921⟩⟩,⟨⟨(R u36 Z156 36),(R u57 Z1242 57),Z2429,Z4049⟩,⟨Z495,(R u32 Z1557 32),(R u123 (R u121 Z3041 121) 123),Z495⟩,⟨Z704,(R u37 Z1908 37),Z3546,Z704⟩,⟨Z972,(R (R Z2274 u100 100) u124 124),Z3941,Z972⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1068 85),Z2351,Z3986⟩,⟨(R u79 Z335 79),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2593 u116 116) u122 122),(R Z4089 u51 51)⟩,⟨(R Z533 u15 15),(R u37 (R u1 Z1677 1) 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z533 u15 15)⟩,⟨Z790,(R u101 Z1997 101),Z3810,Z790⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1109 85),Z2374,Z4013⟩,⟨(R u65 Z437 65),(R u85 Z1487 85),Z2806,(R Z4125 u50 50)⟩,⟨Z565,Z1808,Z3327,Z565⟩,⟨Z821,(R u57 Z2070 57),Z3896,Z821⟩⟩,⟨⟨(R u65 Z117 65),Z1180,(R u79 Z2412 79),(R Z4033 u20 20)⟩,⟨Z477,Z1532,(R u120 Z2909 120),(R Z4147 u50 50)⟩,⟨(R u79 Z648 79),(R u37 Z1882 37),Z3495,(R u79 Z648 79)⟩,⟨Z925,Z2170,(R Z3922 u20 20),Z925⟩⟩,⟨⟨Z175,Z1288,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4055⟩,⟨Z499,Z1566,(R u57 Z3117 57),Z499⟩,⟨Z721,(R u101 Z1936 101),Z3613,Z721⟩,⟨Z1016,(R u101 Z2317 101),Z3945,Z1016⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1076,Z2359,Z3992⟩,⟨(R Z349 u69 69),(R Z1388 u89 89),(R u37 (R u21 Z2716 21) 37),Z4099⟩,⟨Z541,Z1712,(R Z3261 u125 125),Z541⟩,⟨Z795,(R u36 Z2016 36),Z3820,Z795⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1130 21),Z2383,(R Z4017 u20 20)⟩,⟨Z462,(R u32 Z1503 32),(R u120 Z2841 120),Z4131⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1812 u100 100),Z3412,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2117,Z3902,(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1205 u20 20) u56 56),Z2416,Z4039⟩,⟨Z481,Z1544,(R u57 Z2925 57),(R Z4153 u51 51)⟩,⟨(R Z669 u69 69),(R u101 Z1895 101),Z3506,(R Z669 u69 69)⟩,⟨Z934,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3929,Z934⟩⟩,⟨⟨Z184,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2476,Z4059⟩,⟨Z503,(R u79 Z1595 79),Z3168,Z503⟩,⟨(R u79 Z753 79),Z1958,Z3666,(R u79 Z753 79)⟩,⟨Z1029,Z2332,Z3951,Z1029⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1041 u116 116),Z2341,Z3959⟩,⟨Z288,(R (R Z1337 u89 89) u122 122),Z2485,Z4082⟩,⟨Z515,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z3204,Z515⟩,⟨(R u79 Z773 79),(R u37 Z1970 37),Z3747,(R u79 Z773 79)⟩⟩,⟨⟨Z35,(R u21 Z1081 21),Z2367,Z3999⟩,⟨Z401,(R (R Z1442 u96 96) u124 124),Z2753,Z4115⟩,⟨Z546,Z1758,Z3317,Z546⟩,⟨(R u79 Z805 79),(R u120 Z2045 120),Z3825,(R u79 Z805 79)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1144 21),Z2394,(R Z4024 u20 20)⟩,⟨Z470,(R u32 Z1513 32),(R u120 Z2888 120),Z4136⟩,⟨Z613,(R u52 (R u36 Z1824 36) 52),Z3422,Z613⟩,⟨Z900,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3911 u51 51),Z900⟩⟩,⟨⟨Z146,(R u120 Z1224 120),(R u79 Z2426 79),Z4044⟩,⟨Z489,(R Z1550 u96 96),(R u123 (R u121 Z3038 121) 123),Z4167⟩,⟨(R Z693 u142 142),Z1905,Z3524,(R Z693 u142 142)⟩,⟨Z969,Z2262,Z3934,Z969⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u85 Z1060 85),Z2346,Z3983⟩,⟨(R Z298 u69 69),Z1341,(R (R (R Z2588 u113 113) u116 116) u122 122),Z4086⟩,⟨Z522,Z1659,(R (R Z3209 u122 122) u125 125),Z522⟩,⟨Z777,(R u101 Z1987 101),Z3756,Z777⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1104 85),Z2371,(R Z4003 u51 51)⟩,⟨(R u1 Z408 1),(R u21 Z1456 21),(R u120 Z2792 120),Z4122⟩,⟨(R u79 Z555 79),Z1765,Z3322,(R u79 Z555 79)⟩,⟨(R u79 Z812 79),(R u120 Z2053 120),Z3870,(R u79 Z812 79)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1169 85),(R Z2408 u15 15),(R Z4028 u20 20)⟩,⟨Z474,Z1518,(R u120 (R Z2906 u116 116) 120),(R Z4142 u50 50)⟩,⟨Z618,(R (R (R u36 Z1840 36) u44 44) u164 164),Z3475,Z618⟩,⟨Z922,(R (R Z2167 u105 105) u122 122),Z3918,Z922⟩⟩,⟨⟨(R u36 Z159 36),(R u57 Z1245 57),Z2435,Z4051⟩,⟨Z496,(R u32 Z1558 32),(R u57 Z3106 57),Z496⟩,⟨Z713,(R u37 Z1911 37),Z3602,Z713⟩,⟨Z979,(R u37 Z2278 37),Z3942,Z979⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1069 85),Z2354,Z3989⟩,⟨(R u79 Z343 79),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2643 u113 113) u116 116),(R Z4090 u51 51)⟩,⟨(R Z534 u15 15),(R u37 (R u1 Z1678 1) 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z534 u15 15)⟩,⟨(R u32 Z791 32),(R u101 Z1999 101),Z3813,(R u32 Z791 32)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1110 85),Z2375,Z4014⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1496 u89 89) u125 125),(R (R Z2829 u51 51) u56 56),(R Z4126 u51 51)⟩,⟨Z566,Z1809,Z3328,Z566⟩,⟨Z830,(R u57 Z2074 57),Z3898,Z830⟩⟩,⟨⟨(R u65 Z118 65),Z1182,Z2413,Z4034⟩,⟨Z478,Z1533,(R u120 (R Z2910 u116 116) 120),(R Z4148 u51 51)⟩,⟨(R u79 Z656 79),(R u37 (R Z1888 u5 5) 37),Z3500,(R u79 Z656 79)⟩,⟨Z927,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3923,Z927⟩⟩,⟨⟨Z178,Z1294,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4056⟩,⟨Z500,Z1571,(R u57 Z3118 57),Z500⟩,⟨Z723,(R u101 Z1937 101),Z3661,Z723⟩,⟨Z1017,(R (R Z2325 u105 105) u125 125),Z3947,Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1077 21),Z2361,Z3995⟩,⟨Z353,Z1422,(R u37 (R u21 Z2719 21) 37),Z4100⟩,⟨Z542,(R u36 Z1723 36),(R u120 Z3292 120),Z542⟩,⟨(R u32 Z796 32),Z2020,Z3821,(R u32 Z796 32)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1131 21),Z2385,(R Z4018 u20 20)⟩,⟨Z463,(R u32 Z1504 32),(R u120 Z2842 120),Z4132⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1813 u100 100),Z3415,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2135,Z3904,(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1214,(R u79 Z2417 79),Z4040⟩,⟨Z483,Z1545,(R u57 Z2928 57),Z4158⟩,⟨Z671,(R u101 Z1896 101),Z3517,Z671⟩,⟨Z936,(R Z2218 u105 105),Z3930,Z936⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2477,Z4060⟩,⟨Z504,(R u79 Z1596 79),(R (R (R Z3179 u58 58) u64 64) u190 190),Z504⟩,⟨(R u79 Z761 79),(R u37 Z1959 37),Z3668,(R u79 Z761 79)⟩,⟨(R Z1037 u116 116),Z2333,Z3952,(R Z1037 u116 116)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
