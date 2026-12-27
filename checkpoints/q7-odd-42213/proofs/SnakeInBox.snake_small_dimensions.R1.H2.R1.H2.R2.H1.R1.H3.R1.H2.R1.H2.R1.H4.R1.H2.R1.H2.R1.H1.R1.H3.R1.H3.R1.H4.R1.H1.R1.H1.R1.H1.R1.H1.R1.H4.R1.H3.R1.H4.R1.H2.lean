import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s2726678 : Store4 := (node (node (node (node (node (lf 155655) (lf 97318524493969) (lf 68725987057741) (lf 286744)) (node (lf 10403111059) (lf 101717040857256) (lf 1007723) (lf 11275165736)) (node (lf 8191210140077751713934) (lf 106115691372719) (lf 1859763) (lf 138553766936676)) (node (lf 1384489) (lf 1794243) (lf 3178773) (lf 1384489))) (node (node (lf 11074183301) (lf 3959857203) (lf 69825498701911) (lf 10469269532)) (node (lf 12147990677) (lf 35738221977645) (lf 139104127590573) (lf 12214362166)) (node (lf 6510092313) (lf 141300197695665) (lf 8523833435) (lf 6510092313)) (node (lf 828759099802157192) (lf 6376005711) (lf 3178813) (lf 828759099802157192))) (node (node (lf 13356032135) (lf 101716973625493) (lf 1859683) (lf 100066161770526)) (node (lf 100615985488019) (lf 106115557138605) (lf 140203773255855) (lf 15772155968)) (node (lf 125905692598437) (lf 15369609413) (lf 9445872513900345131196) (lf 125905692598437)) (node (lf 7315234853) (lf 1513254010252525584) (lf 3277149) (lf 7315234853))) (node (node (lf 918828892453707908) (lf 105015777091735) (lf 6912794663) (lf 704547)) (node (lf 103914386137229) (lf 35738356211759) (lf 1007667) (lf 17047249022)) (node (lf 56628540203047) (lf 13356277897) (lf 9445881518900173848766) (lf 56628540203047)) (node (lf 4228243495) (lf 1098999269451923604) (lf 86871082516496) (lf 4228243495)))) (node (node (node (lf 1597573) (lf 11879702673) (lf 16980353243) (lf 12885426200)) (node (lf 1220629) (lf 4228358203) (lf 2056427) (lf 100067638165556)) (node (lf 4362330137) (lf 140200686117039) (lf 2072821) (lf 139653412798566)) (node (lf 97318121824421) (lf 7315529805) (lf 3309861) (lf 97318121824421))) (node (node (lf 2617319431) (lf 12550840499) (lf 69825364451415) (lf 105563585773596)) (node (lf 47830433718291) (lf 68723839311901) (lf 69826438291535) (lf 125356540198966)) (node (lf 319523) (lf 1153027620231151792) (lf 16980598971) (lf 319523)) (node (lf 385059) (lf 7449862223) (lf 3309887) (lf 385059))) (node (node (lf 22541666164741) (lf 9002857885867424759972) (lf 7315693605) (lf 10603905054)) (node (lf 1677910025) (lf 139101174472877) (lf 16040960177) (lf 1597526)) (node (lf 99517413499013) (lf 15369609413) (lf 9445872510601273245884) (lf 99517413499013)) (node (lf 11879686285) (lf 1712333) (lf 3178861) (lf 11879686285))) (node (node (lf 113811198828687) (lf 135801968320663) (lf 1108016365720846534) (lf 1925155)) (node (lf 990895282651873420) (lf 69823350956063) (lf 2056437) (lf 876630)) (node (lf 100617059377319) (lf 1712325) (lf 17249067201) (lf 100617059377319)) (node (lf 7449600047) (lf 51682885550102) (lf 105562780467216) (lf 7449600047)))) (node (node (node (lf 106662426886276) (lf 12953460909) (lf 14832738461) (lf 786456)) (node (lf 29138736029701) (lf 16845873339) (lf 13429720636300764741676) (lf 12080300084)) (node (lf 6510092319) (lf 140200551866527) (lf 2007221) (lf 139654889193596)) (node (lf 101716705222821) (lf 14832738501) (lf 3162411) (lf 101716705222821))) (node (node (lf 4764917767) (lf 12550824083) (lf 140202699514015) (lf 125354795368476)) (node (lf 47830433718279) (lf 95507501207548606221221916) (lf 17114718439) (lf 139650191573046)) (node (lf 29140078370853) (lf 581699) (lf 9372081034554964132026) (lf 29140078370853)) (node (lf 1532077) (lf 14027448463) (lf 3342663) (lf 1532077))) (node (node (lf 9731907717) (lf 9002857885867424645268) (lf 1099008066820260004) (lf 10604077086)) (node (lf 102815008792731) (lf 139100905971869) (lf 15906513073) (lf 15302418532)) (node (lf 810742502202318980) (lf 56630687883271) (lf 69827176546366) (lf 810742502202318980)) (node (lf 15906218149) (lf 1728595) (lf 3244399) (lf 15906218149))) (node (node (lf 936845489248256140) (lf 9076626847213796245654) (lf 1108016365720617126) (lf 100066832859176)) (node (lf 87421577519247) (lf 69823216672815) (lf 2056439) (lf 15301640288)) (node (lf 127005875314855) (lf 745549) (lf 3187075) (lf 127005875314855)) (node (lf 16040468655) (lf 4501428942933745877018) (lf 125353990062096) (lf 16040468655)))) (node (node (node (lf 9463472261) (lf 11879653521) (lf 1826911) (lf 1925144)) (node (lf 10537312403) (lf 9224227824150620029082) (lf 16980484301) (lf 12080472116)) (node (lf 6509797393) (lf 140200551768223) (lf 2056315) (lf 6509797393)) (node (lf 828759099802173604) (lf 15906480269) (lf 3309867) (lf 828759099802173604))) (node (node (lf 13355786375) (lf 29140413874196) (lf 139652943691934) (lf 139648446742556)) (node (lf 30238650327047) (lf 139101174472891) (lf 17114718383) (lf 12885688384)) (node (lf 55528894275589) (lf 1630403) (lf 68727664771132) (lf 55528894275589)) (node (lf 3288703013) (lf 16040845519) (lf 3293515) (lf 3288703013))) (node (node (lf 86321394720901) (lf 34088551858198) (lf 1099008066820014244) (lf 12080021539)) (node (lf 6241624093) (lf 9298023808193998979228) (lf 1153052362329948336) (lf 1597547)) (node (lf 1368103) (lf 15503777927) (lf 9445881521099734106334) (lf 1368103)) (node (lf 1433647) (lf 1728659) (lf 3187075) (lf 1433647))) (node (node (lf 5570207763) (lf 101717107974313) (lf 827433) (lf 11274993704)) (node (lf 999886538786652302) (lf 96114251527134608856825886) (lf 2056419) (lf 16912449632)) (node (lf 127005875298439) (lf 1925325) (lf 3293443) (lf 127005875298439)) (node (lf 8781505959783715618958) (lf 14967070875) (lf 138548129792016) (lf 8781505959783715618958))))) (node (node (node (node (lf 9518817198302440767492) (lf 11879702697) (lf 68725987057693) (lf 11274616856)) (node (lf 12013723795) (lf 105565532897448) (lf 1941739) (lf 15771959336)) (node (lf 2080612377) (lf 106115691372703) (lf 1728691) (lf 139653278580836)) (node (lf 26940786663461) (lf 1925339) (lf 3211543) (lf 26940786663461))) (node (node (lf 13221798021) (lf 3557187603) (lf 53332690001951) (lf 92369446043676)) (node (lf 12147925125) (lf 35738221977629) (lf 139104127393965) (lf 13087719478)) (node (lf 6510092305) (lf 869299194305118384) (lf 8523833403) (lf 6510092305)) (node (lf 385069) (lf 7449747535) (lf 3162431) (lf 385069))) (node (node (lf 7305658333200028598407) (lf 103915996881045) (lf 15504023779) (lf 105563719991326)) (node (lf 100615985488007) (lf 106115557138589) (lf 9372022478413690945710) (lf 138551351017536)) (node (lf 99517145063557) (lf 1876165) (lf 9445872513900345000124) (lf 99517145063557)) (node (lf 7315365933) (lf 1712335) (lf 3293533) (lf 7315365933))) (node (node (lf 87420906365063) (lf 101717107859607) (lf 61029808136231) (lf 786467)) (node (lf 846763051944411276) (lf 35738356211743) (lf 679987) (lf 786518)) (node (lf 56628540137479) (lf 1712327) (lf 9408965512754617893054) (lf 56628540137479)) (node (lf 3154436111) (lf 51682885648454) (lf 92368640737296) (lf 3154436111)))) (node (node (node (lf 1204359) (lf 106114751766697) (lf 14832853149) (lf 548888)) (node (lf 29138736029715) (lf 12819341499) (lf 1941613) (lf 105565196386356)) (node (lf 6509813785) (lf 140200686117023) (lf 16980549813) (lf 16912449643)) (node (lf 101716168335525) (lf 7315628109) (lf 3211559) (lf 101716168335525))) (node (node (lf 4764803079) (lf 12148170899) (lf 69825364418639) (lf 13087506460)) (node (lf 30238650343447) (lf 68723570810925) (lf 69826438291503) (lf 126456051843126)) (node (lf 417827) (lf 1153027620231119024) (lf 17114816731) (lf 417827)) (node (lf 483363) (lf 14027448519) (lf 3326271) (lf 483363))) (node (node (lf 22541666230281) (lf 9002857885867424759956) (lf 130307497681061) (lf 10603986974)) (node (lf 13745371906056) (lf 139101174472861) (lf 17248936113) (lf 786499)) (node (lf 125906229502117) (lf 15369543813) (lf 2089087) (lf 125906229502117)) (node (lf 15906250925) (lf 14027432081) (lf 3195245) (lf 15906250925))) (node (node (lf 2951695233922430500872) (lf 7010591510958326464662) (lf 1108016365720846502) (lf 16912449571)) (node (lf 990895282651824268) (lf 69823216705591) (lf 2007267) (lf 1925206)) (node (lf 96218610196615) (lf 1613961) (lf 17249050817) (lf 96218610196615)) (node (lf 4058562945784431820814) (lf 1794139) (lf 13087408144) (lf 4058562945784431820814)))) (node (node (node (lf 1089541) (lf 11879686289) (lf 16980353181) (lf 15301640216)) (node (lf 29139004465157) (lf 16845889723) (lf 16980484325) (lf 12080382004)) (node (lf 1946361873) (lf 105015642808479) (lf 17114783975) (lf 1946361873)) (node (lf 97318121808009) (lf 15906480325) (lf 3195179) (lf 97318121808009))) (node (node (lf 4765048839) (lf 1482805) (lf 139652943790286) (lf 126454307012636)) (node (lf 47832447000599) (lf 95509714830349899919622172) (lf 16040911055) (lf 12885450816)) (node (lf 29139809902597) (lf 680003) (lf 2072701) (lf 29139809902597)) (node (lf 1925293) (lf 14966972615) (lf 3162443) (lf 1925293))) (node (node (lf 11342520453) (lf 1499191) (lf 1062975421309026468) (lf 138549069316126)) (node (lf 120407194837147) (lf 139100905906333) (lf 140753462198480) (lf 15435874371)) (node (lf 1026919682631073957) (lf 12027736546106338197510) (lf 69827176415294) (lf 1026919682631073957)) (node (lf 12684992653) (lf 6107619411) (lf 3285391) (lf 12684992653))) (node (node (lf 936845489248256136) (lf 9076653869361651826838) (lf 9076870067985174806694) (lf 105564391079976)) (node (lf 105014032031887) (lf 69823216672799) (lf 2023651) (lf 15435874400)) (node (lf 127004935774343) (lf 745551) (lf 3195139) (lf 127004935774343)) (node (lf 12819226791) (lf 14967087323) (lf 126453501706256) (lf 12819226791)))) (node (node (node (lf 10000343173) (lf 12953460881) (lf 53332690034775) (lf 16912449560)) (node (lf 12147925139) (lf 1548349) (lf 16980484269) (lf 138550545711156)) (node (lf 6510092317) (lf 9371810785588751483038) (lf 8523849851) (lf 6510092317)) (node (lf 792726454291169416) (lf 8707854109071898083468) (lf 3326251) (lf 792726454291169416))) (node (node (lf 13355835527) (lf 32988905898004) (lf 6510338141) (lf 10603487262)) (node (lf 47832447049751) (lf 103916399665309) (lf 16040714415) (lf 125357211287616)) (node (lf 88255274378863047984037892) (lf 1728707) (lf 68726725247036) (lf 88255274378863047984037892)) (node (lf 4094042157) (lf 14966972559) (lf 3342667) (lf 4094042157))) (node (node (lf 95118293082253) (lf 30239925518358) (lf 1892455) (lf 12214255651)) (node (lf 86322065875085) (lf 1564735) (lf 140753461969072) (lf 16912449603)) (node (lf 30239724216359) (lf 1035941177349128326) (lf 9445881521099734106302) (lf 30239724216359)) (node (lf 3288719399) (lf 1810643) (lf 3219847) (lf 3288719399))) (node (node (lf 10134659219) (lf 106115288719529) (lf 893035) (lf 11275075624)) (node (lf 999903581552459926) (lf 106115691405495) (lf 2056403) (lf 17046683744)) (node (lf 819750800968704134) (lf 1695939) (lf 3326211) (lf 819750800968704134)) (node (lf 11215908654132681343016) (lf 9224371956933029675162) (lf 139647641436176) (lf 11215908654132681343016))))) (node (node (node (node (lf 1106053) (lf 106114751783057) (lf 68725718491165) (lf 12080021528)) (node (lf 14161207443) (lf 105565532881064) (lf 1958123) (lf 138549740404776)) (node (lf 6509813789) (lf 140200686117047) (lf 9224480056518695862450) (lf 15435915366)) (node (lf 22542605918217) (lf 1053962173398220994) (lf 3326241) (lf 22542605918217))) (node (node (lf 7231862348606289805445) (lf 3959873587) (lf 69825498701903) (lf 98966515908636)) (node (lf 1237015) (lf 68723839311925) (lf 9298226494919463764140) (lf 12214517814)) (node (lf 10625756967207314882576) (lf 9445602264933595545776) (lf 17114833147) (lf 10625756967207314882576)) (node (lf 368675) (lf 6375989319) (lf 3211583) (lf 368675))) (node (node (lf 1122313) (lf 134702322458773) (lf 1053968771944571074) (lf 10603749406)) (node (lf 86871553228934) (lf 139101174472885) (lf 17248936173) (lf 139650862661696)) (node (lf 125906229469349) (lf 1613957) (lf 9445872513899808129212) (lf 125906229469349)) (node (lf 11879686309) (lf 14027448465) (lf 3342685) (lf 11879686309))) (node (node (lf 96217938927759) (lf 100617327796375) (lf 495452590436827174) (lf 15301640227)) (node (lf 990878240020267148) (lf 69823350956087) (lf 67076786634802) (lf 15301640278)) (node (lf 88859811084653856798556166) (lf 14027382921) (lf 17249067261) (lf 88859811084653856798556166)) (node (lf 7449468967) (lf 51682885648406) (lf 98965710602256) (lf 7449468967)))) (node (node (node (lf 1597575) (lf 11879686313) (lf 139103053766813) (lf 1597464)) (node (lf 29139004465171) (lf 12685107379) (lf 68726792429645) (lf 12080144436)) (node (lf 4362330129) (lf 105015911309471) (lf 2007269) (lf 17046683755)) (node (lf 92919941079177) (lf 14832771277) (lf 3260711) (lf 92919941079177))) (node (node (lf 2617368583) (lf 12550856883) (lf 69825364418591) (lf 10469687324)) (node (lf 47830836387863) (lf 68723570810909) (lf 69826438094895) (lf 12214689846)) (node (lf 811043) (lf 1153027620096901296) (lf 17114816699) (lf 811043)) (node (lf 10994736881380318609442) (lf 14966989007) (lf 3350935) (lf 10994736881380318609442))) (node (node (lf 9731907719) (lf 9002839869819446395028) (lf 130307497435301) (lf 125354929586206)) (node (lf 1269787) (lf 103915996946589) (lf 17248919761) (lf 1597536)) (node (lf 125905692565637) (lf 1630279) (lf 69826438225983) (lf 125905692565637)) (node (lf 12684992677) (lf 14027432081) (lf 3309933) (lf 12684992677))) (node (node (lf 792713258540826760) (lf 9076653869361651925158) (lf 1071983720075411622) (lf 17046683683)) (node (lf 1302559) (lf 69823216705567) (lf 2007251) (lf 16912449622)) (node (lf 127005338443943) (lf 1712265) (lf 141304291885248) (lf 127005338443943)) (node (lf 11879702695) (lf 6376104027) (lf 9664380944) (lf 11879702695)))) (node (node (node (lf 2483101701) (lf 106114751733905) (lf 139103053652125) (lf 15435874328)) (node (lf 10182728842672787832836) (lf 12550824091) (lf 15906676941) (lf 125356405981236)) (node (lf 4362313753) (lf 140200551833775) (lf 17114783927) (lf 4362313753)) (node (lf 101716168319113) (lf 15906611405) (lf 3244331) (lf 101716168319113))) (node (node (lf 10134560903) (lf 32988906012708) (lf 122610177917086) (lf 10469859356)) (node (lf 30238650327059) (lf 106115557187765) (lf 16040911023) (lf 13087801408)) (node (lf 55528894308389) (lf 811075) (lf 68727664902236) (lf 55528894308389)) (node (lf 128655344124076) (lf 16040714439) (lf 3195211) (lf 128655344124076))) (node (node (lf 11342585993) (lf 34638307680279) (lf 1099004218327990436) (lf 139648580960286)) (node (lf 120409073901723) (lf 9298023808194401697948) (lf 140753462198448) (lf 15436636262)) (node (lf 1026915284316102788) (lf 15503843527) (lf 69826371108926) (lf 1026915284316102788)) (node (lf 15906349229) (lf 5839151123) (lf 3342703) (lf 15906349229))) (node (node (lf 936845489248239752) (lf 9076653868811560468630) (lf 843877) (lf 11274838056)) (node (lf 122606218043535) (lf 69823216607263) (lf 2023635) (lf 876640)) (node (lf 127005875364007) (lf 12175328519692063703106) (lf 3227907) (lf 127005875364007)) (node (lf 16040452263) (lf 16846135515) (lf 9664552976) (lf 16040452263)))) (node (node (node (lf 11074084997) (lf 1466419) (lf 69825498701915) (lf 17046683672)) (node (lf 99516339626117) (lf 35738222026805) (lf 15906480301) (lf 139650057355316)) (node (lf 4362280977) (lf 1581121) (lf 8389615707) (lf 4362280977)) (node (lf 828755251310133384) (lf 1695823) (lf 3211569) (lf 828755251310133384))) (node (node (lf 11208417415) (lf 99517816152213) (lf 6510338129) (lf 92369580261406)) (node (lf 47832446984199) (lf 139100906021045) (lf 140203773452495) (lf 126456722931776)) (node (lf 99517413531813) (lf 1859779) (lf 139104127525053) (lf 99517413531813)) (node (lf 7315267629) (lf 8781650092566125265038) (lf 3211601) (lf 7315267629))) (node (node (lf 112710479126669) (lf 34088551759894) (lf 7449927751) (lf 12885426211)) (node (lf 103914386186381) (lf 35738356244535) (lf 140753327751344) (lf 16913031292)) (node (lf 30239321546759) (lf 14027382981) (lf 9445881521099733975230) (lf 30239321546759)) (node (lf 4228259887) (lf 1728661) (lf 9663873040) (lf 4228259887))) (node (node (lf 10403094675) (lf 106115288703145) (lf 909419) (lf 125355600674856)) (node (lf 999903581552459918) (lf 106115691405471) (lf 2056371) (lf 126459138850916)) (node (lf 1035923583082487942) (lf 1794255) (lf 3350935) (lf 1035923583082487942)) (node (lf 11215908654132681342992) (lf 1810525) (lf 10469212184) (lf 11215908654132681342992))))) (node (node (node (node (lf 1204357) (lf 12953460911) (lf 12839366271999406604316) (lf 12214255640)) (node (lf 7748434236364146507923) (lf 1531963) (lf 1925347) (lf 139649252048936)) (node (lf 2080579601) (lf 106115691307167) (lf 16980549861) (lf 138553901154406)) (node (lf 216195324652584968) (lf 1679437) (lf 3227941) (lf 216195324652584968))) (node (node (lf 1105927) (lf 12282405043) (lf 69825498701855) (lf 100066027552796)) (node (lf 30238247673875) (lf 68723839311917) (lf 1957999) (lf 12214599734)) (node (lf 303139) (lf 1153027620231151800) (lf 16980599003) (lf 303139)) (node (lf 483373) (lf 7449731143) (lf 3277119) (lf 483373))) (node (node (lf 22541666164743) (lf 6936804533563976614036) (lf 1876069) (lf 13087522846)) (node (lf 1677910037) (lf 106115557073053) (lf 16040960209) (lf 704579)) (node (lf 125905424130181) (lf 15369543813) (lf 9335178535360133824700) (lf 125905424130181)) (node (lf 12685025453) (lf 14027448465) (lf 3318163) (lf 12685025453))) (node (node (lf 113810124972175) (lf 105015642742935) (lf 131407143297191) (lf 15435874339)) (node (lf 990895282651873428) (lf 69823350956079) (lf 2023669) (lf 15435874390)) (node (lf 88859811120685952352403462) (lf 1630345) (lf 141304359002305) (lf 88859811120685952352403462)) (node (lf 4228243471) (lf 47834259308566) (lf 100065222246416) (lf 4228243471)))) (node (node (node (lf 1597587) (lf 106114751766673) (lf 16980353229) (lf 704536)) (node (lf 29139004497941) (lf 12685107355) (lf 68726792429613) (lf 13087703092)) (node (lf 6509813777) (lf 140200551866551) (lf 16443547829) (lf 17047576702)) (node (lf 101716168335497) (lf 15906513101) (lf 3309863) (lf 101716168335497))) (node (node (lf 2617434119) (lf 12282388627) (lf 140202699612319) (lf 10469769244)) (node (lf 30238247673863) (lf 68723570745373) (lf 13503516619794991923246) (lf 138550679928886)) (node (lf 1351717) (lf 1597507) (lf 16846119099) (lf 1351717)) (node (lf 1433773) (lf 16040730831) (lf 3227975) (lf 1433773))) (node (node (lf 11342520455) (lf 9002857884217955877012) (lf 1099008066820260036) (lf 126454441230366)) (node (lf 87421711769747) (lf 139100905971885) (lf 17248919729) (lf 15301640259)) (node (lf 125906229436549) (lf 56630687948871) (lf 69827176546398) (lf 125906229436549)) (node (lf 11611185293) (lf 1712273) (lf 3211631) (lf 11611185293))) (node (node (lf 936828446616682632) (lf 9076653869361651925142) (lf 1108012517094375590) (lf 98967321215016)) (node (lf 6375858207) (lf 34638307647519) (lf 2007219) (lf 17046683734)) (node (lf 100616656707719) (lf 114362498449544) (lf 3162371) (lf 100616656707719)) (node (lf 12819243183) (lf 6241869907) (lf 9664462864) (lf 12819243183)))) (node (node (node (lf 2483200005) (lf 12953460905) (lf 1135028616763637916) (lf 876568)) (node (lf 99516339626131) (lf 16845856923) (lf 15906676909) (lf 126455917625396)) (node (lf 6509797401) (lf 140200551833759) (lf 16577781943) (lf 6509797401)) (node (lf 6789194545579406164104) (lf 14832738445) (lf 3260715) (lf 6789194545579406164104))) (node (node (lf 11208302727) (lf 32988906012692) (lf 139652943790238) (lf 138548935098396)) (node (lf 47832446984211) (lf 106115557187741) (lf 17114718415) (lf 12885606464)) (node (lf 55528894341157) (lf 1614019) (lf 68727664902204) (lf 55528894341157)) (node (lf 1417261) (lf 13893165199) (lf 3244363) (lf 1417261))) (node (node (lf 9887797121271134789636) (lf 34088551858214) (lf 9003074083391570215076) (lf 11274616867)) (node (lf 981886983952621714) (lf 9298023808194401632412) (lf 130857723101360) (lf 1925187)) (node (lf 1026919682631049348) (lf 13893165191) (lf 141304358887615) (lf 1026919682631049348)) (node (lf 15906218125) (lf 1794259) (lf 3252619) (lf 15906218125))) (node (node (lf 1543675923) (lf 106115288719541) (lf 843817) (lf 13087604776)) (node (lf 855771350710796430) (lf 96111964126363120197550110) (lf 2023603) (lf 1925216)) (node (lf 127005338427527) (lf 1695949) (lf 3252619) (lf 127005338427527)) (node (lf 16040583343) (lf 14832853147) (lf 15771762704) (lf 16040583343)))) (node (node (node (lf 11074117765) (lf 3691421747) (lf 53332690001999) (lf 86871887822876)) (node (lf 10537312389) (lf 68723570860085) (lf 139104127590605) (lf 105565330604086)) (node (lf 6509764625) (lf 35738289143856) (lf 8389615675) (lf 6509764625)) (node (lf 828759099802173576) (lf 5436465223) (lf 3260721) (lf 828759099802173576))) (node (node (lf 13355901063) (lf 103916265447573) (lf 53332622934096) (lf 98966650126366)) (node (lf 84022336846697872777953286) (lf 139100906021021) (lf 140203773452463) (lf 12885778496)) (node (lf 95119098552453) (lf 1679557) (lf 9445872513900345131228) (lf 95119098552453)) (node (lf 4094009381) (lf 1712209) (lf 3178845) (lf 4094009381))) (node (node (lf 918828891648401540) (lf 101717107957927) (lf 7449927719) (lf 1597475)) (node (lf 121506572230797) (lf 69823350956091) (lf 1007699) (lf 17046683715)) (node (lf 56628540153895) (lf 1630405) (lf 9445881521099197104318) (lf 56628540153895)) (node (lf 7449485359) (lf 1810581) (lf 85771570872336) (lf 7449485359))) (node (node (lf 12013707411) (lf 105565532897460) (lf 876643) (lf 126455112319016)) (node (lf 999903581552427150) (lf 140200686117051) (lf 1859795) (lf 15772450916)) (node (lf 1035927981531652230) (lf 1925327) (lf 3260685) (lf 1035927981531652230)) (node (lf 106114751783081) (lf 68725987057755) (lf 10603446296) (lf 106114751783081))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9ae13584f704e5 0x91e12384ef04a1 0x52604e8149059a 0x91a139c22704dd) (w 0x154a389c09d0286 0x1c5e17987158a36 0x1c660e681cf01c5 0xbfe17f83090369)) (q (w 0x1512184c4df0aa5 0xfa22a2c54909d2 0x109c38b45498846 0x114c27584588e2f) (w 0x13dc280846a88a7 0x3ac14780d688b3 0x138412c40d781ca 0x1c6e27183e4851f))) (q (q (w 0x2ec38ec21f04b1 0x1424292853e8e3f 0x1c8e04782368e43 0x16322a4c0ad0a91) (w 0x124c34a458d8ba6 0xc1c0da47258d36 0x159c2a142fd85fa 0x124c39047278a4a)) (q (w 0x1b0c36286bb0e53 0x1a14394867c8e57 0x176c2da47298d0e 0x1cbe29285428e5b) (w 0x1cc628882c50e4d 0x1cce0b8831704d5 0x1cd628a831704dd 0x1cde1a18493089d)))) (q (q (q (w 0x181c301827b0c11 0x1cee26f854e8e73 0x1cf6301827d0c11 0x154a39fc5250a81) (w 0x11d4378474185ca 0x2fe2c180be8e87 0x95a2c1c20b0369 0xcb20f1c1e703c6)) (q (w 0x87c11c41e7842e 0x1d1e24985448e8b 0xdd42cc85c70b71 0x12e40da4749835a) (w 0xb243a6c4850e97 0x8ac125474f8572 0x423a9c09b0ea3 0x85c19247558136))) (q (q (w 0x1d6609e82468eaf 0x166a3adc4b909a9 0x9aa2cdc1ad0afa 0x150a3aec30302de) (w 0x6d23afc2d10a16 0x7140da47618a52 0x5c428b84708ec7 0x1d9e0b4826a8ecb)) (q (w 0xf82187c30f0369 0x5141a1824f0a06 0x85c0d047698a22 0x14842a9476b828a) (w 0x1dbe24984d48edb 0x67a2ccc5990359 0xed4261477182e6 0x82c09e81a08ee7))))) (q (q (q (q (w 0x1dde10b832a8eeb 0x423bcc30907c9 0x85c0cf46478c8e 0x1d5605187548ef7) (w 0x11523bec4030a71 0x138c11b477f8686 0x1e0e08885fe8f03 0x12bc1ba872d0b9d)) (q (w 0x1e1629285588e5b 0xc2ca85d70ae9 0xaf416781b48f0f 0x1e2e10f82348f13) (w 0x113a3c6c42107c5 0x87c12b449f893e 0xafc16981b48f1f 0x15ee2be857a857f))) (q (q (w 0x14122bec22b010d 0x25c3a84791845a 0x1d4611681b4812f 0xca23c9c51b0a71) (w 0x12741c247958536 0xce426d84d50756 0x127629681b48757 0xbf23cbc1210d89)) (q (w 0x1e66196832b058e 0x15d62bb85750005 0x135426d838f0949 0x1e6e14d85388aef) (w 0x9ba3cec59b0ba9 0x9223a8c1750ea2 0xa4c282479f844e 0x5d40da8751045a)))) (q (q (q (w 0x1e860b681b48527 0x6b23d1c2db0aa1 0x122c29a47878f0e 0x16562ca81ac8f4b) (w 0x6d22dbc5b706e9 0xaec0da47a7856a 0x34c1fd42cd859a 0x1eae295842f0f53)) (q (w 0x11423d6c1cd0495 0x2ac12e47af8942 0x48408b86288f63 0x1ed627085528f67) (w 0x15be2b8856f0005 0x12722b8c0a507d1 0x10bc2b1449d8912 0xa623dcc52b0f6f))) (q (q (w 0x14942ad47bb845a 0x12bc16f879c8f7b 0x1e762a7855303d2 0x19ca3dfc21f04b5) (w 0xd2c22a47c18242 0x1f1627183e68f87 0x14e23e3c0cf01cd 0x1f2e11b87c989c2)) (q (w 0x1f3633c84210d0d 0x1f3e1ec822f0a09 0x1f4604c80cf010d 0x158a3e9c3d9045e) (w 0x5c433947d58622 0x48436147d78d3e 0x1f6e06980e68fb3 0x1e3a3eec07d01f1)))))) (q (q (q (q (q (w 0xa5428247df85c6 0x14b43ea4295852e 0x1f5626f83e2852f 0xb623d3c2c10f4d) (w 0x135216ac2d50362 0xbfa16cc4db071e 0xe3e193832d041e 0xc6a3f0c06500e5)) (q (w 0x31218dc1af0362 0x6d2003c007000a 0x9223f1c2b7058e 0x1f960d8822902aa) (w 0x1f9e25484ab0e91 0x11aa3aac3390ea9 0x81c19547e98886 0xcb410882fc8fd7))) (q (q (w 0xd3423947ed864e 0xcb410782fc8fdf 0x1940fc47f1864e 0x1fd60ba826c8fe7) (w 0x9b23fbc0d10531 0x92a3fcc515060a 0x91a3fdc51100f6 0x11a23fec01b003a)) (q (w 0x34407347ff894e 0x200e24985409003 0x11ba3b1c1ef0ec5 0x8a43b140398072) (w 0x946196824b04a2 0x201627585010499 0x1ca2bdc57b0005 0xc54187480780c6)))) (q (q (q (w 0x143c0a7824c861f 0x9cc0f982709013 0x145c3fa480b844e 0x203e28b8272901b) (w 0x9ca3d6c7ad0499 0x156a408c3050a2a 0xd042274813893a 0xae40da4815892a)) (q (w 0xd343ff48178592 0x206e27e855a9033 0x127240ec51b0aa1 0x207e2b0855d0972) (w 0x208616082110659 0x115e29f84f908ad 0x12740da83110ab9 0x13f424185409047))) (q (q (w 0xb14193824b04a2 0x157c278856084a3 0x158621687148abf 0x209600f81cf02a9) (w 0x130a298c4890a61 0xce41ad44c3890a 0x111619e844486b7 0x1dca252c4830949)) (q (w 0x9dc4084773890a 0x124623d84909023 0x5920b3c12902cd 0xcc41a941658252) (w 0x12be23e84ae86a7 0x1d7209dc1270275 0x13c3b8475d8186 0x1dd613e87748ee3))))) (q (q (q (q (w 0x1eba3bfc50d0efd 0x14343e147af8a0e 0x115e28384568f87 0xeaa3a8c5170ea1) (w 0x11f43f341b38366 0xa4e28b82928757 0xa2bcc5790005 0x16440d640038ae6)) (q (w 0x16462c981ac8ae7 0xdd20d6c5970359 0x16d41ba45938b66 0x16ce2dc83748b2f) (w 0x168a1bac5bb06e9 0x17642b945a38bb2 0x164e2ec85928ae7 0xa2dac5db0b95))) (q (q (w 0x176c2c840038bb6 0x165e2ed85968b23 0x16ba2c3c5d70b0d 0x174c2bf45af8bae) (w 0x167e2e9859e8aff 0x170a0d6c5d30359 0x171c2bc45b98b8e 0x16ce2e385b28af3)) (q (w 0x16122d5c5ad0b55 0xdec00845858b5a 0xcee19d801086f7 0x4219bc3370021) (w 0x1b6400845ad8cbe 0xcbe19780108b77 0x4219cc3390021 0xe04008433d867a)))) (q (q (q (w 0x170e33b80108703 0x422e3c6d10021 0x1b7400845cb8d6a 0x175e37080108ba7) (w 0x422ecc6c90021 0x1b5400845db8d46 0x183630680108cbf 0x4233bc6cd0021)) (q (w 0x17ac008468f8d1e 0x4631580108bd7 0xe12007c00f0709 0x341c240098012) (w 0xe1613d875c801b 0x18da315c75104d5 0x1e1a351c2a3054a 0x8dc09982230442))) (q (q (w 0x740aa46b58476 0x962364c24d0f5a 0x11ba366c2e30176 0x1b560b886d18a2e) (w 0x55a36cc1d50a85 0x5cc3b8819d038a 0x1b86179871e8dbb 0x14b43d682d70495)) (q (w 0x8ac12642d789fa 0x50c1264751828a 0xb5e27482d68ebb 0x11aa3c3c4b108b1) (w 0x145422184b102e2 0x209e180832a8fcf 0x8a4414c0210491 0x72c3b047e58fca))))))) (q (q (q (q (q (q (w 0x15723b0c5450a86 0x1f94125482b8a4a 0x8140da47e58452 0x29c2ba420f841e) (w 0x1db620e876c905b 0x1902417c2290fed 0x1952418c6b10616 0x20c64188303060a)) (q (w 0x962419c2770f3d 0x3c2e5483589c6 0x95a41bc009001a 0x57412d483989c2) (w 0x2400685d69077 0x14403a483d8e1e 0x159c415483f80b2 0x201e02688069083))) (q (q (w 0xc8a421c30b0651 0xf1403a484584ee 0xf1602c80510012 0x2112423c27704dd) (w 0x2bc41648458606 0x20b60558258815f 0x11ec24085370e15 0xac62d082b09093)) (q (w 0xa2417c81ad0b4d 0x212e2408534835b 0x1542426c51f0a71 0x1cfa427c1dd03be) (w 0x89c14148518ace 0x213a141c247049e 0x76e0ee81db1072 0x92a0eec5691085)))) (q (q (q (w 0x1fca41cc22704ee 0xc5c41547f38626 0x212e23d884a90a7 0x1e7a42ac4b109b5) (w 0x215e13b850b058a 0xdc61b983710781 0x1a7a1b9c3050649 0xbf21e0c6af0ad6)) (q (w 0x13f42a148598936 0x11f42a7485b849e 0x15ac362485d8902 0x15a4388485f8aca) (w 0x216a430c85f0d86 0x89c423485b8a16 0x218e0118336908f 0x24007800d0b8d))) (q (q (w 0x219e258856290cb 0x174a0c2c18504b5 0xb6c2a948698146 0x20de360883690d7) (w 0x1542436c21b0bf5 0x2ac12d486f8a46 0x21ce209861e90e3 0x142c167849b0e7d)) (q (w 0x19c1e38070859f 0x1e8e25387a290eb 0x21de2ef84130bf1 0x1cbe28585650e5d) (w 0xc2c40f82110651 0x173424848798ad2 0x175425745cd8b66 0x21f617f855a90f7))))) (q (q (q (q (w 0x2166194885909b9 0x11aa43fc4b108d5 0x1762440c4b502ea 0x1bac0078009001a) (w 0x220e23c86e48dd7 0x207a442c4f90ac5 0x204a443c56905fe 0x15a4108820705fe)) (q (w 0xb0c05088389027 0x86c19448398a22 0x86c1e788589113 0x12c416c48598ad6) (w 0x222e2b484b11026 0x1502446c4a70a9d 0xa443f244c98992 0x19c1e3806e8fcb))) (q (q (w 0x22462948540911f 0x154a449c4b508e1 0x126c2a048958a32 0x218a44bc1b50f12) (w 0x3c41e4899801a 0x81c0da470f8e1e 0xb3c17f483d8422 0x2840518010859f)) (q (w 0x93c41280e29137 0x226e04d889a904b 0x92a222c4870889 0xfd429848299052) (w 0x227628d854e8a63 0x1c8244fc4b90ab5 0x1c2450c499081e 0x156a451c20900ca)))) (q (q (q (w 0x1fd2452c4b90632 0xb3412547f58626 0xb8c12c48a78142 0x58c12d48a98156) (w 0x16642ca8579015e 0x18c02c85ca9157 0x19fa456c07300ea 0x12c426b48af88ea)) (q (w 0x22ce0b4826c9163 0xf8245ac2a50a6d 0x6403048b7889a 0xd6a00cc07100e6) (w 0x142c12840618766 0x22e628a87bc84a3 0x14fa45dc41907c5 0x12c440948bd8926))) (q (q (w 0x122c22948138a26 0xe601b8038917f 0x5f2460c49509b9 0x119e02081f508ce) (w 0xc9a461c5670f79 0x1152462c82105fe 0xf5c1f048c7900a 0x232e22184509193)) (q (w 0x1c9a466c03d02f9 0x1d8a467c2cb0826 0x7b40be476385f6 0x1d8e3b1879e91a3) (w 0xcc4469c0b307cd 0x9f40f348d58666 0x235e221850483cf 0x91c125822b10c5)))))) (q (q (q (q (q (w 0x12e42af486387c2 0x1b1c469860a91b3 0x219a46dc3330662 0xd5423448678a26) (w 0x237e28984bd11bb 0x1562470c5650a85 0x1e32471c5130962 0x1d42472c3330662)) (q (w 0x7440a847518a1e 0x23a6165854491cf 0x1a82475c2cb0a85 0x10c42af46a191b6) (w 0x104c2a348db896e 0x143445e48ed8a12 0x23be45f853a917b 0x1b2a478c4430efd))) (q (q (w 0x87c41648f38242 0x1d0628d874091eb 0x113a47ac2f311e9 0x86426d48f78686) (w 0x1d06210874091f3 0x113a47dc21f046d 0xbf419148fd89e6 0x2406284872691ff)) (q (w 0x2242481c21709b9 0x110c22a48918926 0x200e2838802920b 0x233a483c2e5063d) (w 0xebc2af48cf8a12 0xb9412c4909875a 0x2436059890b843e 0x1d2487c2a50469)))) (q (q (q (w 0x136a488c3cd00ba 0x245625d89138786 0x113a48bc3af09a9 0x246e1a189198886) (w 0x113a48ec90909b1 0x13b427f845511ce 0x239e0b8819c89db 0x149424985650a7d)) (q (w 0x5c4138491f8a0e 0x89c287824c9243 0x73e0e781509247 0x9d4253815908c9) (w 0xcc427c85010ac6 0xcd63508515066a 0x9d2232c49708a1 0x92a492c515062e))) (q (q (w 0x23cc305492784f2 0x9e40a2892291e7 0x113c0e888869247 0xd0c28686d70efe) (w 0x1b4a36bc6a10a2a 0x20c436b8443066a 0x152405284190dbe 0x1b2c1f383e30f1a)) (q (w 0x94c19983310d8e 0x23cc359860b0d42 0x1b7c3998644866b 0x1e342a486d3014a) (w 0x1b1c365847507ce 0x1b3c23c867504f6 0xcc447986b3066a 0xcd630586a10666))))) (q (q (q (q (w 0x96a322c0530339 0xc4441746b38e36 0x51411482488d9f 0x160e0ff85828da7) (w 0x1b5e0b68203033d 0x11a2399c51704d9 0xfb41ba482f8a26 0x145c3c848f38716)) (q (w 0x12c428984708f23 0xbac17887489253 0x24b601181509257 0x1e0a497c4430da9) (w 0x3c30647838242 0x24c630c8009001a 0x22e23eec07b0fb9 0x1c6c12c48b9861e))) (q (q (w 0xa2c0da49338166 0x24d62a1853f03aa 0x146c3bec2ad0ef9 0x2f441d813a926f) (w 0x16642ca85790b0e 0x8d40e0853a9077 0xcc1f349398556 0x1de249dc0bd04b6)) (q (w 0x243a49ec2e50842 0x1de249fc1270256 0x22ca174c42d05d2 0x28c3ae48b38602) (w 0x5bc2d649418a22 0x25164a085ac9287 0x89c138816f0136 0x6c0ce494784f2)))) (q (q (q (w 0xba433649498286 0x4f43b1830f0cba 0x67c31d82450486 0xd40618661033a) (w 0x19a413389490b5a 0x91603d80a504f2 0x914136803d1289 0x9e4113894700f6)) (q (w 0x1d8e23a8664848b 0xd40ce8947828a 0x1ec13489490b5a 0x91428b866704f2) (w 0x145c4a3866684d3 0xc043b34949848a 0x19a44a482490f4e 0x9142738279044e))) (q (q (w 0x454310494984d2 0x19743008669059a 0x91427382491292 0x6624a4c279044e) (w 0x25240b4826b03de 0xba2134c26904f2 0x251c13442e9815a 0x91612285170cce)) (q (w 0x18843c984030cc5 0x19a43c482cd0cd6 0x30c2d642698536 0x5a4189826b0182) (w 0x92c126814304d2 0x91413c82270a22 0x304061894484d3 0x89c134866d0e6a)))))))) (q (q (q (q (q (q (q (w 0x42431d426984f2 0x2502134c60104d2 0x250a39ac279044e 0xa64139826d0102) (w 0x50c09e81b505f6 0x92c12384e709d2 0x9e411386690f4e 0x9ce134865d048a)) (q (w 0x5a439987630ccd 0x9a432e82730602 0x89c13c82451246 0x9a60ba87e8848b) (w 0x9ce12284770cad 0x11e433284b504d1 0x195c13986670a2e 0x16bc2e84273848a))) (q (q (w 0x1d8e39b866a8ba3 0x1e9622783fd0f49 0x146c2a784210cc5 0x1fa625384b10cda) (w 0x16b40da852f001d 0x113c0a7814b092a 0x9cc33483430efe 0xd5423581790a1e)) (q (w 0x11e4332844308d2 0x195c23b86670a2e 0x108c31d4273848a 0x19b42b183170cc6) (w 0x13941f1851b0832 0xd34139850507a2 0x4b409587e908d2 0x11dc33384430a2e)))) (q (q (q (w 0x11e4332850f0cc2 0x1d8c11382450cae 0x11e433284430a1e 0x91432b84770cce) (w 0x9ce39d83e4848b 0x24006800f0b59 0x1cee059825a8b5b 0x1ef23b1c14b0f5d)) (q (w 0x6623d7c4b10a26 0x4a439d47e9827a 0x10842a749438256 0x124429b49458a36) (w 0x196c4a18600928f 0x144c2ae4245848a 0x91612286609293 0x1b4a449c16d1125))) (q (q (w 0x1b4e13e850f056a 0x20843d382ff0fd5 0xc143bb47eb918a 0x91449f86588eef) (w 0x104420585ac9043 0x31c1f445ad8cd2 0x1b541b3877a918b 0x11e4333865702e2)) (q (w 0x13ac286866508ea 0xdac3bd493f87c2 0x11e4333865702e2 0x24fc1a1866508ea) (w 0xd542598470927f 0x11e4333865702e2 0x2514336494b88ea 0x137426b8569094e))))) (q (q (q (q (w 0x199c23b8657042e 0x14341a1844f0886 0x14d4245894b0cca 0xff42d686630786) (w 0x4b427283d1127e 0x188404488210cba 0x49c0958239011e 0x16b630082450cb2)) (q (w 0x252e286834307c1 0x199449f83430f49 0x13cc28b866708ea 0x8e404485ad09ce) (w 0x196427283d1024e 0x1974095812d048a 0x110c3d245ad9042 0x199428683431296))) (q (q (w 0x22423b84790cce 0x16b413d82390cae 0x196427283d1024e 0x1974095812d048a) (w 0x1cec32d412d9042 0x4ac0948601025a 0x774085863a8253 0x198c30082350536)) (q (w 0x1964093812b042e 0x197428d866d048a 0x12dc489412d9042 0x5cc1ac846e8b5b) (w 0x125c2b4887c8c77 0x14341a18443089e 0x199c33285130962 0x208432e847708f2)))) (q (q (q (w 0x1464334812d0cae 0x682096c51b0cda 0x4b40944657827e 0x49c09582388253) (w 0x205a096c2450cb2 0x8043f0465b8972 0x180409086628cbb 0x168c17b83088ccb)) (q (w 0x42c06385a107ca 0x23c4a182350566 0x19943318421025a 0x6a40d281270256) (w 0x91432c81290356 0x145c13440c78c02 0x69611687f6825b 0xa6c310841311c1))) (q (q (w 0x149411c8235011e 0x4ac30080c70cda 0x4a43358509024e 0x31e33082450cb2) (w 0x772093c5650f5d 0x145c3fa41298436 0x6a646a860a8257 0x23ca0d5c5071121)) (q (w 0x149416b424588f6 0xace430872a84d3 0x222a16bc0050db9 0x144445345a18a26) (w 0x18062b487ea8b47 0x218a167c569059d 0x142c44b46218a22 0x10dc1be84388cb3)))))) (q (q (q (q (q (w 0x11b42798470886f 0xb5e02782d68873 0x1bf2236c3790b41 0x1d12238c47708f2) (w 0x4f442b45a1826a 0x216c27d88b68cc3 0xb4420985430a8a 0x3c44c46638142)) (q (w 0xda426d84bb0ccb 0x8c1c981550322 0x7441f0824b036a 0x13ec27e85290a4e) (w 0x1d7c42d85450912 0x142420980a105a2 0x199e09c82388913 0x214a1c9c3930a89))) (q (q (w 0x2cc06546698a2a 0x14942b389488cd7 0x1b7637f88648cdb 0xf9237fc5150a09) (w 0x11e4343472b8152 0x1d7e0b5819e8e77 0x1e963aa835f07c1 0x1ebe21384230ddd)) (q (w 0x1ebc32484210ca9 0x10b417987788f5f 0x46430f47eb8176 0x43c2ef47f58bc2) (w 0x17aa3fac7f5020a 0x17dc0068009001e 0x214e11389269043 0x215e29084290a9d)))) (q (q (q (w 0x216e056842d04e5 0xd4a431c28f0aa1 0x10ac3a445b18b62 0xf82432c0c70852) (w 0x1e7243ec4eb09fe 0x31c1d5479d818e 0x1ad606386b48757 0xa2b7c0c70add)) (q (w 0x31c2bd4003818e 0x15d606385748af7 0x16622bcc0c70af1 0x31c2cd4599818e) (w 0x165606385948b37 0x16422b9c0c70ae5 0x31c3a44591818e 0x6b606381ac8e93))) (q (q (w 0x22aa057c0c7015d 0x31c495488b818e 0x31e063883a9123 0x163e2bc858f02c9) (w 0x20ee35484750d55 0x225e37288f10dcd 0x135a44cc5790b31 0x1622453c1d1038a)) (q (w 0x15522c4c13b0af2 0x3433b48ab8842 0x22de37b800f0012 0x24c246ac57b06e9) (w 0x17fa206c415081a 0xc1418586070e3e 0x4142ff441585b6 0x584178878e8e3f))))) (q (q (q (q (w 0xe461c8839291c3 0x6621c9c65b1185 0x101a32dc19f003a 0x16222dfc5930b7e) (w 0x162611a8237002e 0x2fa479c14d08a5 0x9e43cf40bf8006 0x249e18785629227)) (q (w 0xf82490c5171241 0x962495c5110146 0xf9249fc21f0166 0x1a0a4a1c42d015a) (w 0x23da341c479042e 0x121e24384830a1a 0x10e247bc7af0e29 0x16bc1a94949869a))) (q (q (w 0x57c3d845af8b6e 0x9b4466826e8f63 0x211c466826c929b 0x144c2ad48cd844e) (w 0x254605986b2929f 0x16c24a9c0b307d1 0x146c29a45b18af6 0x9d41a6857092ab)) (q (w 0x255e28b84730ae3 0xe0c24386830db9 0x234a1bcc37906fe 0x113a1bfc25b09c6) (w 0xf921c1c451125a 0x144c46140b7816e 0x1b040908618890f 0x95a1bcc6f706f2)))) (q (q (q (w 0x20d446946838f6a 0x89c13646c18166 0x230e277826c906b 0x114a2c3c5870b29) (w 0x146c29b41898312 0xb94210855291a7 0xeae1ff83aa92b3 0x10fa4adc12f0475)) (q (w 0x4d411a495d8842 0x2586010815092bf 0x17de1e7811f0bed 0x135a4a9c42112a5) (w 0x120c24283790bee 0x120e13b88cc86f3 0x8d21bcc3790ded 0x12a42a744858442))) (q (q (w 0xde430c44a9884a 0x8bc06087d086f3 0x5742ba45f787b2 0x2c42bd46198b2a) (w 0xa7c29b40a98152 0xa41bf451f8a3e 0x162a37bc0b30056 0x16623e8c1650b22)) (q (w 0x114a466c2e705be 0x56412e436186c2 0x2ec38d86cc92c7 0x160404a49658846) (w 0x60c11a456f8ade 0x66a0c1c31f0f1e 0x2c4065496782ae 0x6fc2cc4047808e))))))) (q (q (q (q (q (q (w 0x15ec1a883e692d3 0xe9c44e40a98152 0x10ae21583e312d7 0x1cc1db806306b5) (w 0xc5c093496d86de 0x25c6247853692df 0x19b24b9c5a505f1 0x134456466d8616)) (q (w 0x118c12e48ad8b96 0x145c28a870892eb 0xb1c40f497784e2 0xa9c4b8487990f2) (w 0x25e60bc846e92e3 0x13c428c886b04dd 0xbec18081b492f7 0x13924bec37904de))) (q (q (w 0xdd223fc48108fe 0x18c021497f8a42 0x148c14485528087 0x12c4221882e9303) (w 0x260e28a8274905f 0x261631382cb0d3d 0x114a187c379061d 0xa7c24249878926)) (q (w 0x26261658328890b 0x115a4c5c4e10a69 0x124c3a3829b12b6 0x1e14145874a92b7) (w 0x113c0e684f3103e 0x200c2498507130e 0x1ae23a5c3790a4a 0x7c0e7498d8ad6)))) (q (q (q (w 0x14541828840803f 0x2106258894e839f 0x21fe289844310fd 0x263e28a83050ab9) (w 0x1a5a4c8c4f9089d 0x264e34a869d10fe 0x1a5c39285071231 0xde417f47258d2a)) (q (w 0x6d61bc81b485ff 0x18aa17ec37905f9 0xde4149462b86f2 0x1e661bc87988527) (w 0xafa2bbc3790aed 0xde416642bf86f2 0x1e9e1bc87a6859b 0x1fb23f1c3790fc5))) (q (q (w 0xde43f847ed86f2 0x205e1bc88168fe3 0x208a3c4c3790f11 0xde4004482386f2) (w 0xe3e1bc838e8013 0x83a3b0c3790ec1 0xde4006420f86f2 0x3e1bc800e801b)) (q (w 0x196242cc37910b1 0xde41e2465986f2 0x221e1bc8886878b 0x20f22d1c3790b45) (w 0xde4300483d86f2 0xb3e1bc82ce8c03 0x24d2409c3791025 0xde445c493586f2))))) (q (q (q (q (w 0x160e1bc85829173 0x199247fc37911fd 0xde4493466586f2 0x1e861bc87a0924f) (w 0x1a5a1bcc3790725 0x18fc345869d0cda 0x19b6425870a8727 0xac24cac0090d1d)) (q (w 0x3c2ed42b18ae6 0x12d43f949978012 0x26660ba82090fe7 0x197a4cdc00f0ba5) (w 0x2676004800f001a 0x24ea4cfc34d07cd 0xb0417f49a1843e 0xc9a4d1c32b065a))) (q (q (w 0x7fc10587a705fe 0x143c46349a39346 0x5a43d348c7828a 0x77425c87e2934b) (w 0xc2c2b482170abe 0x3c0068994934f 0x26a60a08464932b 0x26ae0a0849708a5)) (q (w 0x26b617e85830645 0x170a167c2cf0ead 0xb3a4d7c009001e 0x79a167c2c50ace) (w 0xbec2c141e7858a 0x209a4d8c32d064e 0x26c415c88170b06 0x26c64528822904f)))) (q (q (q (w 0x1e2446cc31911b1 0x26d618c81b49367 0x13f4114874d0ac5 0x26e6152853a936f) (w 0x266a4ddc4e10469 0x16624cdc009001a 0x14e214ec29d0542 0x15943a549bb9376)) (q (w 0x15944d9872e8e97 0x26ce10c819e8e5f 0x241628781451209 0x1b2086c10d0bb9) (w 0x3ac07882bf0402 0x1b2078c05901ca 0x8340da49bd80ca 0x27060cd89bf8406))) (q (q (w 0x16c4e1c0d10369 0x271615f80eb01ce 0x244e28781451225 0xc36189830d0369) (w 0x1562277c4ef0fed 0x271e1ad83b3076a 0x20ac3de83b90869 0x10bc21888369393)) (q (w 0x3c00680109397 0x4dc11a40118012 0x83426a49cd8542 0x344d749cf8962) (w 0x265e0068996935f 0x24824e8c2fb0369 0x20040da4921844e 0x7840b24801857e)))))) (q (q (q (q (q (w 0x27560b8873293a7 0x39c4d6c0d11359 0xe5c10a805e81cf 0xbf407380e30646) (w 0x13c3bd40e7935a 0x26b60b7877a872f 0x19da4e8c30113a1 0x1d9a4ebc0c10186)) (q (w 0x7bc0cb43138626 0x70411a49d98f12 0x213e427831e93b7 0x22f424985071321) (w 0x196c0ab81989323 0x277e41e832893bb 0x1e9a4f0c1c30561 0x90c4ec49e39166))) (q (q (w 0x27964e8876693b3 0x26ca4f1c22713c5 0x1d6407349b380aa 0x11aa073c2c30e26) (w 0x12743674713896a 0x80c3af46cf836a 0x1d7e25d84d88eb3 0x224e36b83671125)) (q (w 0x91c114813d0369 0x33c07e49e78496 0x27ae08f85fa93d3 0x1542247c48f10c9) (w 0x13042b149ed83ca 0x12541a084528983 0xb1c25c857693df 0xb9c42742c78fc6)))) (q (q (q (w 0x213e253843885cf 0x27c60a3834708a5 0x27ce27384f308a9 0x27d606080c30ba5) (w 0x96c4fbc1e10359 0xd3c46a49f9927e 0x58c44c48d586a2 0x213e1a6884e9133)) (q (w 0x4ea4fdc06700e5 0xc643de413b8b0e 0x6d22c3c513097e 0x9d4280822d0e26) (w 0x209a4fec517061a 0x1544b6482784f6 0x10bc218899692db 0x280615f854293ff))) (q (q (w 0x103424d84311045 0x229415f85430a82 0x7bc3b0440d8a4a 0x156c1dc882a9047) (w 0xa6c11d482b8a4a 0x281625984389407 0x1972503c49b05fd 0x126c187465d80aa)) (q (w 0x126c17e4a09824e 0x15062a083251417 0x28360938a070e7d 0x10e2507c4b309b5) (w 0x281c26a4a1183da 0x281e40984b1024e 0xd1e1a3814f08a9 0x135429384b30cc9))))) (q (q (q (q (w 0x24b416482111006 0x124c228844f0682 0x11e430985070886 0xf0c26e4a138c06) (w 0x149c41e83410cca 0x1bc2332c451089e 0x285e33d8a1588f2 0x200c0d584f90cc9)) (q (w 0x1c0a332c4930a0e 0x12fc2434a198e76 0x286e25f846a890f 0xae440b883d0eb5) (w 0x149423884931006 0x287623c86128eb7 0x1a5450fc4790cdd 0x288e23c87029443))) (q (q (w 0x281e50386870cca 0x2896384875b0cfd 0x4aa513c6650c99 0xbfc2434a29843a) (w 0x2742243c8170592 0x199435446618cc2 0x277e17e89de9457 0x28aa516c6650e05)) (q (w 0x5a44ee4a2b904e 0x20f24eec6a904f6 0x12cc41b4a2f8356 0xe4440184d50a4e) (w 0xe0c22781cd038a 0x141c249844308a2 0x11e423b86bb0d7a 0xd5450243918302)))) (q (q (q (w 0x273e24d89ce940b 0x144c0da87a11435 0x127e1a0849e9437 0x1372507c3c3141d) (w 0xf0c2694a318932 0x6d441b84b51467 0x124c40181ab0a4e 0x13541ae8a108357)) (q (w 0x6ac3c484b509a6 0x110c3b1844f0682 0x124c28584770d7a 0x12c4259870e8357) (w 0x1d8e24d81b486bb 0x13e429488810a8a 0x8243f04a118a86 0x1f8625988dc8413))) (q (q (w 0x18ba0d2c1a50369 0x56442748dd822a 0x26d618889b4909f 0x13e429488810369) (w 0x28de25f88b8946b 0xa7251cc30d0c55 0xc340d2429d8af2 0x26ba0d2c5470942)) (q (w 0x13e41c144a1885e 0x10bc4ce4a3b8a7e 0x12fe25f812c947b 0x248251fc1310469) (w 0x143c331492184f2 0xb3e13e82ce8cc7 0x22021a3c50f068d 0x145449348818a2e))))))))) (q (q (q (q (q (q (q (q (w 0x2fe30580be924f 0x16c2392c5330e49 0x9f44f145b18662 0x1dae13e876a93c7) (w 0x268a367c2cd0d9d 0x15a43bb49a384fa 0x1e9628887a48eef 0x26da2d7c3310b5d)) (q (w 0x9f407349b789ee 0xcc619888d481cf 0x21e246ac4fd12f5 0x8fc4ec48798616) (w 0x10362b2840c847f 0xe424bdc1af13b9 0x15a416341ab8356 0x69628381a4858f))) (q (q (w 0x1d62283c85d0f39 0x55411481b506d6 0x1134310800503a2 0x13f42a3850307c2) (w 0x91c28584130496 0x12220e8c2d10142 0x9ec3bb42d18cc6 0x12262b48878889b)) (q (w 0xb1a310c1ff12f5 0xafc0d242c78596 0x198e1888658834b 0x150c2a285290ec5) (w 0xdba3bbc2bf0ec7 0x13f413a479d86ae 0x13e42a3487989e2 0x17462e884ae92f7)))) (q (q (q (w 0x14942c38663024d 0x15e44b449d98aca 0x277606a829892d3 0x17f2099c1330471) (w 0xdba520c11b0242 0xc642604a43806e 0xf3c32e44c18862 0x26fc0b4819e8cbb)) (q (w 0x142c42982bd0f12 0x29163c489e690a7 0x291e31e84790c99 0x19f623888af0cf9) (w 0x19ec457c4770de5 0x180c23b86149493 0x293650e86029497 0x293e34384770e11))) (q (q (w 0x1e34341884f0aa9 0x11e435446838842 0x294e172868294a3 0x2956279850104dd) (w 0x110c46581cd0705 0x49c4e7830e8707 0x11d438449cf8aca 0x11d434b4a578e06)) (q (w 0x1d0c3794a598d2a 0x9d416d855494b7 0x11bc21c8501094e 0x1e341f2834d014a) (w 0x2fa52ec4210a2e 0x294c3c683e50062 0x11741f140bf8842 0x298606185d694bf))))) (q (q (q (q (w 0x1852285c50b1489 0x18c2522c61308ea 0x2419e4a6388ea 0x150a532c00d001e) (w 0x286a275c4f909d6 0x1ccc533c501045a 0x2842534c171061e 0x16ba535c5170826)) (q (w 0x26643bb4a6d874e 0x192c2f7862f0826 0x29be05883e49333 0x1cde22185090e6d) (w 0x26ba538c5030255 0x10a539c409081e 0xd640618043809a 0xc144154a7582f2))) (q (q (w 0x1084211839294ef 0x73c30e43938832 0x23a20e7c4190842 0x121c39348e98826) (w 0x205c25a84da94f3 0x262253dc8590436 0x1d824c4c3030436 0x284253ec329040a)) (q (w 0x108446a4a7f8a2e 0x149436c872091ab 0xf3c53d46d98a12 0x121c48047218bf6) (w 0x4841c849018caa 0x205c0ba87f294f7 0x21dc10d83291503 0x21cc43bc3030a66)))) (q (q (q (w 0x1ddc10383289507 0x86c5404a858596 0xc0c54285df14fa 0xb6c44a4a818a12) (w 0x10841658a7d0a86 0x24042f0861f0a12 0x42c53d8a831502 0x188a44ac117023e)) (q (w 0x19cc31e85e31312 0x47c0858121112a 0x26143f84895822e 0x1a7c14086410bce) (w 0x42c08f8117112a 0x126c47647f18242 0x18ac13782d309fa 0x151a44ac2850a2e))) (q (q (w 0x240651c82bf0936 0x6bc18b86c511aa 0x104c1428a39112a 0x29c41f048d58a12) (w 0x27c0758345057e 0x3042e5898980b2 0x104c28488d50186 0xa143d985e90c86)) (q (w 0x235608f810b0242 0x10e0bc83590085 0x2352538c21d04e9 0x25a246ac7f10ad6) (w 0x19ca4b4c289002a 0x23541e04a7b8ad6 0x1fc629987f10242 0x3ac04f80430c19)))))) (q (q (q (q (q (w 0x16c20982d30fa6 0x48c51c85fd0bba 0x235630487830236 0xa6c15f8a29046d) (w 0x104c02c809f01d6 0x3042fe85dd0c1a 0x1e0c08d81230186 0x1814304828511aa)) (q (w 0x27440ba8a7091ab 0xa6c1648817046e 0xc0c4444a298a2e 0x4642ff85dd14e3) (w 0x29fc20985fd020a 0x2a065148a7d8a12 0x2a0e204840f1261 0x15ac5404a8794ee))) (q (q (w 0x181c46a8605014a 0x1ffc1394a818fe2 0x110c53e85670c3a 0x8dc09a829b0c26) (w 0xfa438d834d0472 0x145c46a81cf1502 0x1fc430286030c0e 0x1fc62b286fa839f)) (q (w 0x47408a85091331 0x13e401c47ff8722 0x2404109867700da 0x3ac074809f01e6) (w 0x1f4c02d82d3035e 0x18bc51c8413112a 0x145c142864b0bde 0x47401cc1150a12)))) (q (q (q (w 0x2b40e787ff131a 0x104c4c440e9814a 0x192c2f7862f13ae 0x12c01c40f38a12) (w 0x16404f80ea8073 0xf9c1d285b08427 0x1ffe27182230e36 0x42408a80f30071)) (q (w 0x12c14281cf0d72 0x73c33d80e90196 0x19da01cc1cf0d4e 0x29c2074c7d30426) (w 0x1ca3e9c5ef0ad6 0x225603380ff075a 0x192c3498a290fa5 0x1d840ba88788fa7))) (q (q (w 0x104c2b583290a86 0xc0c3e981130c5e 0x2940568a290c96 0x73c34980390a12) (w 0x4d447886f08073 0x1243ff8239025e 0xe4023845b0196 0xe60e7867b0d26)) (q (w 0x12619388230659 0xe60e780390d4d 0xe601c81cf0c21 0x6d20e7c4130f65) (w 0x48434f41ef83de 0x102420780108ec3 0x104c090862e8fa7 0x1a4a411ca110fff))))) (q (q (q (q (w 0x45441148d58242 0x73c50848238a2e 0x73e28b88230d72 0x484411c11d1331) (w 0x1e0452e4901822a 0x1e0634586b90d8a 0xa6c3c081091201 0x73e0b889cf039e)) (q (w 0x146443c87a308d5 0x27f424d854709f2 0x3c42f747818a2e 0x32c04f811d008a) (w 0x18bc3c080a513ae 0x48432581710ffe 0x45409087f10212 0xafc10c87f281e3))) (q (q (w 0x474325862f0bde 0x42408a80f10242 0x51c3e140f182e2 0x73a3f9c4430f47) (w 0x15c2078c03901e2 0xb6c253843908b2 0x297426f83090a9e 0x217c22cc5170842)) (q (w 0x73c07886b902e2 0x1b52078c5090072 0x239a0e7c33d0672 0x73c130830d027e) (w 0x18fa130c0c30182 0x14841f845718212 0x209a1f8c42907a6 0xe407885218ad6)))) (q (q (q (w 0x217e09086a681e3 0x25a243cc0f10d3e 0xac11b823903d2 0x1c6c13983d50612) (w 0x1ac421083e507d2 0x32c08b8627119e 0x2a12015c6ad0d42 0x15ac20988e91416)) (q (w 0x190428481170c4e 0x21e4353802b015a 0x1872015c0f10d12 0x5c422c40f1939e) (w 0x88611082368d5b 0x184430386ad01e1 0x1cca015c02b0072 0x129c16d84730a02))) (q (q (w 0xfa41398309069a 0xf8a01cc51707ca 0x155418484a70fde 0x129c4a486c081e3) (w 0x2cc4b180b310c6 0x1fbe46a868a88e7 0x1a2c43cc2e508e5 0x564022819c9203)) (q (w 0x1d14097825b0cd6 0x9fc3f780b3043e 0x163a4a4c02b04a6 0x45c349496387aa) (w 0x25a634e88cf0c4a 0x162c1ea847f0b21 0x6fc14481650b1e 0x23ec0f080150dee))))))) (q (q (q (q (q (q (w 0x1d1449f825b0cd6 0x2cc12986a1043e 0x11fe427827282cb 0xe4c37bc9530d66) (w 0x213e059845b0d26 0x2643474989863a 0x5944c489489333 0x25a422d802b0302)) (q (w 0x116c0c0894902ca 0x6140b249498056 0x616059821f0e8a 0x213e22d866b109e) (w 0x1a742b38487071d 0x179446a868b109e 0x19ac0c2866f0096 0x94c22d89490502))) (q (q (w 0x2643e341858056 0xf941788962871f 0x94c35089330d66 0x2cc37b47c78166) (w 0x270c07e46f78842 0xebe1d783ad03f2 0x1872243c4871419 0x213e28c852512b2)) (q (w 0xb94210830914a5 0x23542b2861c91ab 0x104c308884f0a86 0xa6c30482a30bfa) (w 0x181401588fb0a12 0x128c498484f830a 0x11a423583550f42 0x14a4293854f094e)))) (q (q (q (w 0x151427584f10a32 0x1544fd44a38a86 0x4641df85dd042a 0x103c21f85fd1262) (w 0x128c1fe84130812 0x128e30884210a12 0x16844a4c8f10c25 0x1b842ff84a30c06)) (q (w 0xa6c3a2812f109e 0xac0c2860511f6 0x29e44158a828057 0x1874289882b882a) (w 0x181442785090056 0xc24341402b830a 0xcc1f441858842 0x256605e825b0d07))) (q (q (w 0xae427856b0055 0x2802427c11b0bf9 0x1b524b1c5090826 0x21f236ac3d1133e) (w 0x22344ab496986be 0x21ac27c84fd0a32 0x3c19b486b8a32 0xd261a58349001a)) (q (w 0x208a1a5c1750eed 0x23c35386b905d2 0x11623bbc5090056 0x1ecc20987610696) (w 0x27f23bbc7770a12 0x1e060b8878105a6 0xd141f0887d0da9 0x14243c080a513ae))))) (q (q (q (q (w 0xb4c07446d58826 0x17bc0798a390086 0x474325862f0826 0xba432586d5050a) (w 0x2244c686a70c5e 0x10e3bb802b011e 0x84c40081c91159 0x17a41e780eb071e)) (q (w 0x3a608f82bf0826 0x3a4079c10b0c85 0x11640ba87b30242 0xac02187610112) (w 0xa0420980488087 0x1a9a074c627130a 0xb2c53541c9904e 0x23c02185090c5e))) (q (q (w 0x23c0e480e90056 0x1424021831d0056 0x129c1af846881d3 0x13ec28c83e10a9e) (w 0x104c275854309e2 0x11640ba88168393 0x21da1afc50914fe 0xd7c085861f023e)) (q (w 0xb2c0e4435f8c4e 0x1424074842106be 0x10c015808f0112 0x1fbc021c0430ad6) (w 0x150c1a5886a81d3 0x45c31282cb0826 0xc742b586930726 0x10c284868901d2)))) (q (q (q (w 0x1bdc35c404388b6 0x24f2074c0b31216 0x3a448041c98166 0xd1433b40e98086) (w 0x104c28483e1071e 0x254c317864b0596 0x9c4d0803307a2 0x94c35081810b1e)) (q (w 0x87c059825b0dc2 0x31a1afc93f05e2 0x18d431181350262 0x1a8414d82cb046a) (w 0xbac193821f04a6 0xa0449f82db05e2 0x94c044845b06be 0x22c048808f0086))) (q (q (w 0x31e074856b0056 0x2cc35986830f8d 0x31c37b869281d3 0x161c4b140438086) (w 0x28dc4b140c78a4a 0x4c629284130db2 0x192c35c821f1151 0x4c406388cf0d4e)) (q (w 0xac047862f0df6 0x163a1afc0430fe2 0xd7a1c9c9a103c2 0x161e021896f0f2e) (w 0x161c2b588311509 0x3b44b786390826 0x1424015808f0086 0x42c32a458784a6)))))) (q (q (q (q (q (w 0x4c4085861e8c6b 0x10c2c386350aca 0x4c61af802b011e 0x47c36288610e41) (w 0xd7c02185330242 0x24fc06386268b0f 0x161c2b2812705b6 0x161e098802b011e)) (q (w 0x24fc341c10b0c81 0x161c31a812705b6 0x4c61af80430262 0x10bc218840f1329) (w 0x49c47188a5126a 0x142428985250aca 0x10e09880430d3a 0x10c31f810b0d25))) (q (q (w 0xf4c1f240438262 0xd7e305856e8263 0x25222b7c0430c21 0x2da2c3c12f026a) (w 0x48c2ee40b787aa 0xd2c2b58609138a 0x11640ba85090826 0x2fc27182348697)) (q (w 0x15ac50940bf8546 0x24c04680be8c6b 0x224076834b0bfa 0x1e0c35686030b0e) (w 0xac35686350c12 0x2702015c0430c0a 0x4bc26d843906ca 0x205c11a87a1096a)))) (q (q (q (w 0x128c14d82c90572 0xc9a05fc56b042e 0xa042c382350536 0x18242b580bf0c06) (w 0x17fc0c282db05ca 0xac303821f0dc2 0x10c302861d0ade 0xbc40ad878e8057)) (q (w 0x159c5438a78817f 0x1e0a0c2c5130a12 0xac0c2860912de 0x20aa0c2c0430c22) (w 0xd2e28985090ace 0x1b342ff840d109d 0x181c10f834b0c12 0x14243028611030a))) (q (q (w 0x61601585130086 0xd2e2fe811b0c11 0x1ba1b2c4790d75 0x166c43d440d80c6) (w 0x159e4e8862a8947 0x1514294849b13bd 0xa8c4af45298a86 0x15be0af86b28a8b)) (q (w 0x124c3e984b709a9 0x233c08b8a63123e 0x4143194587842e 0x161c311462b8c9e) (w 0x1d6c467862b022e 0x1acc23083e88b0f 0x18d623b86228c57 0x157a36ac2170331))))) (q (q (q (q (w 0x29cc21787270e9e 0x236c4508509135e 0x102436e46d98616 0x149428487271006) (w 0x1dbc31046e19142 0x11d451588170972 0x29ca310c233042e 0x19c4394851514ee)) (q (w 0x14cc310847708ea 0x247421a46218a96 0x10d62af84090a7a 0xe0a29ec4770ce1) (w 0x104c29443838926 0x140c13645298a12 0x11d4516450389ea 0x15be05d856e8e43))) (q (q (w 0xb2c394c1170c71 0x1d3c29487288e9f 0x188435547298c3a 0xda41f0808911f6) (w 0x10d445c84db09ea 0x205c17f84b906f2 0xde6164829b0a12 0x45c4984621842e)) (q (w 0x102410b85ad0e9f 0x14243108727081e 0x233c2c385fc8c43 0x20f41bc45878c42) (w 0xa0419343798572 0x126c17f89c90a2a 0xde439388510812 0x121c2c382330a12)))) (q (q (q (w 0x1d3c00843798a12 0x236c40b88d9085e 0x1d3c3e940118616 0x4439384090b0f) (w 0x236c45088cf0a12 0xda426d40118616 0x10d448f8a5886d3 0xbfc41e81b50972)) (q (w 0x121c16282c90572 0x121c52c44358a12 0x142421a85251006 0x1884167867c8c43) (w 0x10d42928803090e 0x9f419242cf8a12 0xb143904435842e 0xb4408286388c43))) (q (q (w 0x41431447218d3a 0x1d3e321868b05a2 0x23623adc4750d75 0xae44ca81b5085e) (w 0xc2c46d82c50592 0x102423a899c8edf 0x236c3b787270dc2 0xc2c28488a1090e)) (q (w 0x9f409e8248890f 0x1886310869c8dc3 0x150417e84fd0dc1 0xb1410b827d086a) (w 0x1024207835c89fb 0x124c3a38a2f09aa 0x1884384873b0e06 0x121c34e84fd058a)))))))) (q (q (q (q (q (q (q (w 0xc4446d435d8a12 0xf82188c659106e 0x71c26c436986d2 0x17fa24dc3ad0936) (w 0x24d22a0c0bb0166 0x1e3218cc5250632 0x104c475462189c6 0x149c1a446598a12)) (q (w 0x2922393c8bd1322 0x2244ad473b8706 0x1d7a3b7c50907c2 0xae615c8817107a) (w 0x145445c849b0f09 0x1064499449b896e 0x10c446c475f85b6 0x1d8e40b87628eef))) (q (q (w 0xdac0fa834512cd 0x7d60d783e106d2 0x1a40fc816d14b5 0x12ec081864b05fa) (w 0x14fc3178499116e 0x7d427d83d70cb2 0x14243b181af042e 0x19742f741f58c22)) (q (w 0x1d8c081864b0226 0x5ac3898a5a86d3 0x26427584f10cee 0x18bc1658659013e) (w 0x1d8c30881f506d2 0x296a0f3c1e70a12 0xc2c46d41f5941e 0x102420788b686d3)))) (q (q (q (w 0x205a24cc72706d7 0x9ec1b944eb82d2 0x14fe175859886e7 0x1b72243c487059d) (w 0x18ca32cc431085e 0xa6c15185430826 0x19fe284867f12be 0xa6c15188730a85)) (q (w 0x150e284863d12be 0xc643e98545135d 0x150c0638431085e 0x142433f88e3024e) (w 0x238a18cc8a10a4a 0xc6437e864d0cb2 0x2284292821f0d9a 0x150e2188a3c8633))) (q (q (w 0x14a22a2c42f0e5d 0x1c8432a45298596 0x45c30a435d86ba 0x45c31346598c66) (w 0x1b641bc82ce8cff 0x19f2167c6730d0e 0xb3c015c54b0056 0x1b3608b8602859f)) (q (w 0xb3e16782d10c46 0xb3a008c01106f1 0x272c39742cf88f2 0x228411987310e9e) (w 0x272c46c831086f3 0x14941bc874f0812 0xc4611984871142 0x45c32685290c61))))) (q (q (q (q (w 0xde635d86130216 0x121e17980bb0ef1 0xb3e50b82cf06f1 0xc6650c84750631) (w 0x12821bcc1110c79 0xde418b866911b6 0x11e434386711142 0xc66167831906f3)) (q (w 0x149446d87770cc5 0x26bc53985448cc7 0x19bc31e88a10cc6 0xde44b284790d0e) (w 0xd4a18cc2cf0632 0x118c0f283a70ba2 0x15543da82570f1a 0x24f417280bd0612))) (q (q (w 0x8cc01540bd8842 0xb4408d86228057 0xc6401584790cde 0x484309402b859e) (w 0x285c167802b04af 0xb241628a3a8057 0x124c28482c98e8e 0x86c1e384dc859f)) (q (w 0xb3c53981190bc6 0x124c33988e90c46 0xd7436242cf8056 0x281a168c2330622) (w 0xe4423b8a250706 0x161a168c50905a2 0x103c20484130572 0x129c51784d88573)))) (q (q (q (w 0xae440185190a9e 0x6215cc4210926 0x182200cc07103a6 0x104c15c81d38f66) (w 0xb2624982c88573 0x108421f83bf0571 0xb440d582c907fa 0x6ae0158509059e)) (q (w 0x22f427d83430edd 0x115c12183e08573 0x19bc164c3430a12 0x1d1c45e84fb0926) (w 0x11dc34b42cf8572 0xae43a385090706 0x1d1c27d82c9059e 0x18e215cc493117a))) (q (q (w 0x104c52042cf8236 0xcf422742b98572 0xd240068009001e 0x6aa168c4930a12) (w 0x1cea0d5c02b0572 0xac0d585090466 0xae416486928573 0xac24988bd09f6)) (q (w 0x12ec51942b98356 0xae41b5873b0f12 0x6ac01584930a12 0x29242598a328573) (w 0x6ac15c874706d6 0x1772015c02b0926 0x113a08cc5fd0232 0x5e439941ab8916)))))) (q (q (q (q (q (w 0xb2653d802a8573 0xb2418cc1210c05 0x20fc40385c28693 0xac2b5836486a7) (w 0x2174386435d8692 0xd2623c834886f3 0x95e1a4825706b9 0xd262a781e9095d)) (q (w 0xf8c1f280310b5d 0x124c48d86bc8063 0xb2423b85090ad6 0xae52082570056) (w 0x27c05082d302a1 0x113c27c887d11da 0xac2098343130e 0xae12b85090926))) (q (q (w 0x8f6282823d1295 0x1952008c56b0021 0x5c1af4257820a 0xb4e2b589028593) (w 0x13f21aec2dd0b21 0x205c42c43838ad6 0x15ac29481190cba 0x1b1443087288723)) (q (w 0x16c40488164881f 0x115e01983a708c6 0x115c139840f0ca9 0x2dc01581810a66) (w 0x39a207c0b307d2 0x18e434e80e78142 0xdba22bc6550d8a 0x9e40e844af8686)))) (q (q (q (w 0x19842b584348967 0x30453044d9858a 0x103e20786b289fb 0x2f630380bd0c39) (w 0x261a188c5650621 0x289a2a2c1450686 0xe0c2b58421090e 0x151435d8703058a)) (q (w 0x19922a2c02b0a12 0x1a7c41d83c1058a 0x116c29983110a8a 0x121c327454588ea) (w 0x1af438483830842 0x161e3ad86bc8aab 0x108424380b3081d 0x161c0088a57148a))) (q (q (w 0xf3c3fa401194b2 0xe442b582d311d2 0xac00884930c12 0x23a41e785de881f) (w 0x25b2243c56b05a6 0x190c2f48219079e 0x42c08f8343090e 0x44249840f022e)) (q (w 0x15142aa40118056 0xac28480110622 0x181c474867e8023 0x1a7c1e0883b0926) (w 0x17f2008c5330022 0x74430483910e3e 0xac0c281810e7a 0xe0c32041d18022))))) (q (q (q (q (w 0xc4422b86f70d3e 0x10c08b810b0466 0xac284801103a2 0x2f4209891e8023) (w 0x484522811b0bfa 0x2f60c280438022 0x276430e88d50c0d 0x48402180bd0f06)) (q (w 0x14842c340118022 0x1992021c0110056 0x15ac4e8826d09d6 0x297c42b40bd84f6) (w 0x19740d241d187a6 0x1ecc32185e90826 0x2f4304810b023e 0x113c27984f90a02))) (q (q (w 0x10c24983431356 0x10e008802b0a12 0x61425984d903a5 0x10e01580110086) (w 0x291205ec0090675 0xcf20d2c0430242 0x102424d800f001a 0x159448f873f1142)) (q (w 0x9d20e9c4930a12 0x14042798a550316 0xe0e090861c8623 0x21f42a380891405) (w 0x17f21c8c4f90a12 0xf061c884130ffe 0xc44207c0c30679 0x18fc43e830d0132)))) (q (q (q (w 0x181431282e90826 0x74c08d83830782 0x26ac4c3844f025e 0x44284834313e2) (w 0xac0d284930086 0x26fc0b4819883a7 0x51448982bd0f12 0xac0d281d304f2)) (q (w 0x74e0c281a58022 0x8fc51a84cb0991 0xc6c21c819f10a6 0x73c061803f006a) (w 0x1ccc49089cf0a2e 0x8fe0b88279044e 0x8fc04d88930a15 0x1cd413c85170a12))) (q (q (w 0x10c18e81d3047f 0x460158011034a 0xf5c3d5402b9492 0x6960088a5a8087) (w 0x220e9c0a30c19 0xfa215ec3c30792 0x1caa18dc0b106a2 0x44308438387aa)) (q (w 0xb4c48b84988783 0x1ae4249898d042e 0x18bc2098390890f 0x4bc0a28693022a) (w 0x121c1a1844f130e 0xf0400885090926 0x3f2015c02b034a 0xdaa0d2c3b3076e))))))) (q (q (q (q (q (q (w 0x263410b81e703ea 0x79e0088a170d72 0x1494093875f11c5 0x1a9c43c86fb0fe2) (w 0x6140f3831d047e 0xac0088a170c22 0x13fc27a863a8023 0x9e428b8834824f)) (q (w 0x1dc1af41e782e2 0x4439b802a83eb 0x8fe46e86108023 0xd7e29182eb0aa5) (w 0x220423481b30369 0x253c27c852b0a5a 0xc142b484b11026 0xdae05188088367))) (q (q (w 0x1afa1e0c0530cad 0x1862243c699116a 0x122c45a449982b6 0x12ce27484ee8937) (w 0x11ac234804102f5 0x13c427b87f68993 0x136600886b68997 0x1782275c27b0ecd)) (q (w 0x17a2277c11d0212 0x13be2778643020e 0x230a27bc04104e9 0x11dc373450b89ce) (w 0x220c33c45218cf2 0xaa415781ac8a47 0x10e20580428553 0xabe417804110fd)))) (q (q (q (w 0x1f0a292c2ab147d 0x3122a2c14f100a 0x126c22940c580f6 0x8ec11b812f09c2) (w 0x1e9c4f3449b854a 0x44348454784fa 0x16be1c585be8aab 0x21ba2d8c2e510c5)) (q (w 0x10a453745bf85d6 0x22c203857907a6 0x16e62dc8091011e 0xf822e8c3fd0a71) (w 0x14441fe84031136 0x186611386fe8bc3 0x232231dc4df07cd 0xf43fc46578a22))) (q (q (w 0x198611382771022 0x1032001c08b0005 0x1434465440d809a 0x42c08b84568cc7) (w 0x22c2c744578242 0x1afe08586fa8cd3 0x1b66208840b0011 0x1bf63a9816f0bad)) (q (w 0x4f44e881e714ad 0x1d4c2eb46ff828a 0x274444082b90f4e 0x293c0a5814f0886) (w 0x89c13b86ff1432 0x1afc32a42b98a22 0x9ec3bd46ff89fa 0x8b429789dc8e3f))))) (q (q (q (q (w 0x1f8424a81b50e1e 0x110c28b89191102 0x5340038a4f13a2 0x143437f8023028e) (w 0x13f40838654800f 0x85c4d9865b0bf6 0x286452b827b02e2 0x20c2eb4007800e)) (q (w 0x24bc4e8803f13aa 0x38a041c14104f6 0x8ea040c07b0102 0x14da0a6c08f055a) (w 0x1c22122c9bb048a 0x91444082230152 0x21f43f183e7074a 0x18e427084e30e36))) (q (q (w 0x26ec0a6823507fa 0x1b7c00980230042 0x1bbc0088711025e 0x1c14d869d014a) (w 0xe9412240238572 0x1c6c04883e70152 0x8ec27084e30446 0x5440418709046a)) (q (w 0xa6c0e6802302ae 0x29415c869d000e 0x44388812f0dbe 0x42c41840078dde) (w 0x94c10b86fb0646 0x27943f1402384f6 0x18e413d8023039a 0x44388869d029a)))) (q (q (q (w 0x14da011c12f0dde 0x224286887d0356 0x54c49683fd09c2 0x7344dd82350476) (w 0x44388869d0536 0x1bc4f54083825e 0x6d403480ff075a 0x1c3c085865501a2)) (q (w 0x3ac1fb84110df6 0x54400e802101c6 0x27aa037c01f13a2 0x1c3c085865510ea) (w 0x3ac1fb84110df6 0x1c440a686390e32 0x2a60e2812f0022 0x10ca0a9c11f0df5))) (q (q (w 0x3dc03883f9075a 0x1954418806301fe 0x1c6c3d786fa8357 0x17ec0d580ed015a) (w 0x26411c85d702a6 0x71405480890042 0x8c00f808300de 0x4bc34e814d0c72)) (q (w 0x94c37780110e22 0x20e408186388047 0x20c44078a4e80df 0x1bc011827704a6) (w 0x1e9c37e406f8046 0x50c4e8876704d6 0x144413b806f027a 0x295a003c0070046)))))) (q (q (q (q (q (w 0x175c1cb814502e6 0x50c13e85110ea6 0x12d41b384388047 0x295c3d086d700df) (w 0x9f401187a7056a 0x1522011c145027a 0x163c15581ad0066 0x24fc12d878b03c2)) (q (w 0x1c343a286fb0116 0x87c059831d0dbe 0x244155829f1116 0x1d143c581e10116) (w 0x1b7c386893f04b6 0x60405980110e22 0x20e34e812f043e 0x20a054c0ef07d1))) (q (q (w 0x1c35886ef0046 0x24414f84988047 0x1d143c585250116 0x1a74041c21f04b6) (w 0x1c4409786df0e1a 0x54e34380b30022 0x6ae1ac804d06dd 0xd340ac84c50871)) (q (w 0x18ec14d825b0652 0x14d429d898b05fa 0xf6435f85e10caa 0x21b41e781ab0bae) (w 0x122c37d811f0bf6 0x53c2218343089e 0x1c445278a190296 0x54c28880b30022)))) (q (q (q (w 0x6ae1e781aa82a7 0x1c358802302a5 0x87c48740078dde 0x54e09086fa8047) (w 0x1e30e80070d8a 0xce20d6c27d0da9 0x105a03fc02100fe 0x28c2111c37706fa)) (q (w 0x11dc3374245879a 0xae625a8576856b 0x1f8a1bec3cd1329 0xe5e3cc87ed040e) (w 0xf8a1e6c4210e29 0x23021f3c89d1032 0x34407143f98792 0x126624a89188867))) (q (q (w 0x5441fe802107c1 0x1a6c245849712aa 0x111c392891908aa 0x12d6221845b0a1a) (w 0x238a292c515110d 0xb942a845498ad2 0x178624b89188aef 0xbcc055828f0aa5)) (q (w 0x81403280188157 0x2ae21380aa8033 0x154a147c3cf11f1 0x159445042f38692) (w 0x13742b484c28693 0xd5c257465b89ae 0x26044a346bf809e 0x266236ac51b034e))))) (q (q (q (q (w 0xa9c17b46df813e 0x22740f489810e92 0x16cc2d4851b0aa6 0x1bf620587a8854f) (w 0x1f8a37fc7e30645 0x174075870f9146 0x15ac12240eb8dbe 0x91610d84030d36)) (q (w 0x174075806300e1 0xff410d82450c4a 0x1b7e3a68926848b 0x7ba001c0910005) (w 0x10320f7c28b038e 0x23c316428b8796 0x103634883cb8c1e 0x25e238cc0110db5))) (q (q (w 0x266a390c51706b2 0xf841ca83f50fc2 0xf6404d87cf089e 0x174c28785170686) (w 0xe562218721068e 0x89c12582630af9 0x4b40fb827484c7 0x3a096c51702ea)) (q (w 0x1b4423583b5102a 0x89c1ec85050a5e 0x7de28785170886 0xa440fb809b04c5) (w 0x145c1ec8505052a 0x7de28782270886 0x11440ea809b049d 0x110c0ba81b50296)))) (q (q (q (w 0x5d60fb850f044e 0x9c40da824108c9 0x143c113807b025a 0x145c221817503ee) (w 0x11440ea824e8483 0x3a0eac50f0296 0x1e92131c49f0a4e 0x21428282630a62)) (q (w 0x7540da84bf025a 0x1b4423583b50482 0x145c00581f702ea 0x2e28782270886) (w 0x53c22a87c3066d 0x11ac23481790672 0x145c005850f0886 0xe544a28676825b))) (q (q (w 0x1c2ec844f0926 0x1c841a3834311e2 0x110c09684a70962 0x92005c00b0a1e) (w 0x52c419412d813a 0x53e28789d10f4e 0x1cb20bac01f0735 0x15440ef83a907da)) (q (w 0x14cc424831f0aa6 0x1e4c28d88b50716 0x26c0e94179854a 0x14341a185e083a7) (w 0x77e23c863083ab 0x14e40fbc28913c1 0xf940f084df0a6a 0x906059893312a2)))))))))) (q (q (q (q (q (w 0x98e27c852d1435 0x193a14ac50d11ad 0x274c12d431f8016 0x9ec459439584b2) (w 0x1c540f4889c8737 0xfb606880fc87c3 0xaa1b4c56906d1 0x14443a9402b88b6)) (q (w 0x119618084ea88a3 0x151224fc2c10dc1 0x13a43f244eb8146 0x149e1eb86fc89d3) (w 0x19920a7c301029d 0x15ac29443018ad6 0x6ce28a81b28a53 0x128a0fbc47b03ed))) (q (q (w 0xec41d744a388fa 0x8f6287823c875f 0x1932153c85d054d 0x1c021d8c64f08ea) (w 0x1fa2296c70708ea 0x79c17d89d10b06 0xa6c46942fb82e2 0x12540ba89ee8a63)) (q (w 0x11ee23d848682eb 0x1262243c48b1231 0x11dc38343418682 0x18f423b864e8933) (w 0x15f6187881e8a8b 0x24c20e8c42903a1 0x15f22f0c61d0b5a 0x11e4342457d8a2a)))) (q (q (q (w 0x10a417946658e02 0x10a64bf85d506ea 0xaac46981c10f15 0x9dc4e8826c8da3) (w 0x1bf615687228dc3 0x25aa145c05d0515 0xe8444e43a5874a 0x26a40da43a38746)) (q (w 0x1c8e52a87670e43 0x1c86280822d0e41 0x1c8e137822d0e45 0x1a12015c02b0c6d) (w 0x9e43ae47258022 0x160c0cc4727844e 0x1ca613e81450da6 0x9ca395c11f0bf1))) (q (q (w 0x51c0d0472f88c6 0x14ac217855c8e63 0x119c521817c8abb 0x1cde2b4885488cf) (w 0x1be441786f70e21 0x2c1b386af0dda 0x754478805102a2 0x1a1423b87070cca)) (q (w 0x1cf608b86368e77 0x1d5432b87478816 0x1d1c4a5474d8686 0xf5c3a681510042) (w 0x1be41b783551336 0x7541a081ab0e76 0x199428688f10686 0x1a141e784770e0e))))) (q (q (w 0x1be430d872b0c36 0x1996205894a8357 0x1cee4a587a512c1 0x75e0eb83990949) (w 0x1c821ccc42107c1 0x1f1412c44a58a1a 0x191609f86448e43 0x146c4aa81f70a71)) (q (w 0x59c0c3866e83ef 0x9c1c2858d0192 0x6ec0df85a707d2 0xac417b83a50d1e) (w 0xa6c14482a70426 0x1a2c129868d0d32 0x189431f85f70e2a 0x4f)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438108649850052614),(3,17047003262),(4,119860593524869),(5,127008962437301),(6,119860593524871),(7,119860593524883),(8,2072663),(12,515044718680813029445344657553),(15,98967322140813),(17,562985691240636452),(19,741473824220055480944395605006771735934043583234953700225529415958553),(21,702629718503645212),(24,262474119405294048980687765580),(28,571983915489803958286568579094),(33,140202430685341),(35,391835709247488007),(36,77380587606836832525320376),(48,126458804101254),(55,127005338419337),(63,896314743211597958),(64,846763051743076492),(65,2535563663694092707814497113546774),(75,9002857885867424587923),(84,391851654716317718),(85,572010482681241625),(87,14647012062339038109700),(91,51682885427219),(94,8043730788922128744582),(95,571987392802971689),(98,86871553253510),(99,9445881522747994267805),(107,66498963570875804693971084),(115,869294245227520157),(116,314467601055266492132563820548),(117,36557989132896499471649218949882626100),(120,609136323133165828765366542398),(121,864777996383813657),(134,79169199530008),(140,85771571437592),(147,127007754363015),(148,1148524020469325969),(149,8523224525002509770911),(150,59244043621148172366184581),(152,51683154124822),(153,238718270792957957),(157,262473513614020486333089488900),(164,828761848849604741),(166,562979092895604761),(167,1031430430359216309),(169,139646432976921),(178,30830818381368988665061396),(179,10847144912193109417990),(186,69219120677191388044361896),(188,38388006918186353922916405),(193,19647332235249081842548777),(194,139103724535895),(196,8707894634869595381927),(210,932354537024643226),(212,5839020087),(213,16912810108),(214,869294245227577508),(217,140203236270263),(218,12483674284),(228,4685909891719199383577),(231,8523220013704153186436),(232,69825901322327),(233,99515802632216),(234,15504023725),(235,138554371768461),(237,69822679752751),(238,1148524020469465247),(239,125354794885148),(241,30239925592079),(243,1040435979809628329),(247,12819341489),(250,1033125767164584837124),(251,314474552304838721562902642716),(260,936844940431990920),(263,106115355779217),(272,32989308690452),(273,138553297854620),(286,619044377030223157378940313765),(287,10469769281),(288,20771337602317833480711281319243644953),(290,4219248811312966794518191881822260),(291,846777897163456660),(296,9445872482560236757140),(299,1144001175227211805),(304,69822513563232643100893320),(305,1148555909192319145),(308,77078282130749907755303060),(309,855785096552431766),(313,572017632124526614),(321,73751559392992931148497044),(325,923325345322639495),(327,140753461649553),(329,4949479939901214698630587385962646),(330,9224480049372071608498),(331,9408947493956987871391),(334,2150098845719558045365482201071620),(339,21104029967045927035778136684175474718),(340,311998672742772290377430056989),(343,140203236565127),(345,8117432152838212714560),(346,98967321632820),(348,77380550654806286855954604),(350,14631444613),(351,139100905914525),(355,9408866404422468894877),(356,1365185175439622160390),(358,103915996954781),(359,1144000075715584065),(360,1139536614437535948),(361,1139540462057037993),(362,1135012671898681500),(363,8523422683936004055175),(364,140753461944496),(371,572024227247915055),(372,572004985794191385),(377,13503588686185123004494),(381,8523265057949247512745),(382,106115691282591),(383,140200686117036),(384,139103590424764),(388,69825297276990),(390,105015642783903),(391,140200551833772),(392,8375677594009993519254),(393,6789226074075533926550),(396,92365486825512),(397,463922444504342535),(399,8449433044007189790750),(407,80273342496835),(408,262474421489161483201370275844),(410,67),(411,108311694327940),(412,109411205955716),(413,116008275722372),(414,124804368744580),(416,134155922612429),(419,125909249466501),(420,17114833101),(421,105563586043928),(425,515036255277603405470345863208),(429,126457663250566),(430,118780872779649556926545964),(431,69825297080375),(432,1062975419496824969),(434,125357210992681),(436,140201625657503),(437,1031425481885761669),(440,184724061036560),(441,77380661164111953510400169),(442,15053020595190753755202),(444,17046528094),(445,113809252466820),(446,8043721781721263382580),(447,3210048751038498021398),(448,120406322233476),(449,51682885181459),(450,869295344739147911),(455,990895282786115731),(456,76473265976266161054457892),(457,138849662721518068680408353185193921757188),(458,88859811125191751070040070),(459,1153027619828261021),(460,572025878663061551),(461,9076667379610442653865),(465,69827377635407),(466,69827377619015),(469,21104030009139818081447655068085469228),(471,517521505343009488080813154461),(472,126459139309598),(480,828759100070633605),(482,8043699247228908609669),(485,85767678763029),(486,572025878663061566),(496,69827377741871),(499,609136323132990187280387465298),(502,8191210155471250104462),(504,572007736318550042),(508,140752857964720),(518,98966516187157),(519,8375646055617254277252),(522,9408708777329153187864),(532,1010197459362812227416389943362),(533,572025877991931983),(537,6936818032266821402764),(538,9445602264933595521193),(539,17047478430),(540,130857387475110),(546,15436906723),(550,140200686051497),(552,103366442524819),(553,129757741613220),(555,9371707167057220370457),(556,8523220012053610373207),(562,869295345141883030),(563,72241804161104485893341351),(566,140203236368577),(568,15436906537),(569,8522967767039405907993),(573,864790092891242603),(575,69820151979125755559075862),(577,609136019684333933426464112808),(578,68723436593188),(579,1099005318040944749),(580,9408947485158948462749),(583,172884213794315999365151217887529065201710),(584,1639370194458083372),(588,138553901154345),(589,8449491560009778503700),(590,140204578291884),(591,9002880402216092803241),(592,77077249176143169047486504),(593,4095636594410358423596),(594,1031424931995697321),(596,572024229798355023),(599,125908041646216),(601,9039760383413524357277),(602,571997516901533939975945445428),(607,1148544913941913775),(608,9408965512752537133215),(609,1144045712428351662),(612,74357719596934550942761128),(613,9113547359708362563741),(620,16980115520),(628,9261292448533922095272),(629,125906430894213),(630,8449559153044570308740),(631,105563720646681),(635,74356280566225577106915463),(638,9371770235597569949822),(641,950363987329343654),(643,38387896237737305700835372),(645,1103486374659940518),(655,68726724976693),(656,15436415062),(657,15302197334),(658,1148539963723669676),(659,1126021967331451037),(660,139101174227101),(662,138553902006396),(664,103912372674668),(670,100066833260598),(671,122106193731488467680346156),(672,86867257516055),(673,9408875428115404546150),(674,126455112777758),(675,9002880402215824334996),(676,1148555359436914881),(682,16980017204),(686,9445881518898898518175),(687,1153061708313116862),(688,572025877991768095),(691,8523265057949247438998),(695,3800452665381587591199),(696,810734798707785753),(697,1751958533056086060),(698,1787965337157812228),(699,572024230267854903),(700,1823994134176776196),(701,1842008532686258180),(702,1153061707239055532),(703,3285261),(705,106115355779241),(706,3350817),(707,126459139588160),(708,2028404386586195586886435954900998),(710,3285287),(711,252559716987521837668862312452),(712,1769972931565568044),(713,14352044320389790793794),(714,1783483730447679532),(715,14499618272979467206722),(716,1819512527466643500),(717,1842030525603495980),(719,3285297),(720,454893802491289620),(721,828761849185288349),(725,3350847),(726,140754602811568),(727,269902968640626434001976442908),(728,572017630178107414),(729,14942340130748496445506),(730,3219821),(731,14610298737421724516418),(732,67294743390343628106073905321132367893),(733,80273342496875),(735,69826370822199),(737,756685010740740136),(739,1026900988382969956),(741,864771401797632064),(742,269902968788186869195566759980),(744,121504424476732),(745,1134987379439861884),(747,1143994578694602878),(748,80273342496854),(749,819735405523927094),(752,9445714862620055420952),(757,657604719426961424),(763,100615985537171),(768,140200686059701),(774,80273342496792),(780,77078245471472032650027189),(784,572010484829044787),(789,463922444504588310),(794,92369446559772),(797,67625804152854),(802,828757450534731909),(803,711649014467035166),(811,990912327699570836),(812,126454307012705),(813,71335109796399012845584558),(814,96218610131089),(815,1035908187637710950),(816,1148524020133961863),(817,129757876101284),(818,1031444725285232788),(819,454892702778163205),(820,16948995716527066676862577939511820292),(821,391843405828882440),(822,16912310364),(827,80273342496864),(830,15436906664),(831,819740900598399001),(833,819742000110026777),(839,810728206269186100),(848,1491011),(849,1134992872366907445),(854,8523220013702877814871),(857,423386197419933718),(858,2150098844208105591415721020260358),(863,1031438677770051719),(864,391851654649405465),(868,604183654732200676539210301577),(870,92365486620701),(871,9408654724793481027741),(872,572025875844210733),(873,1031430430090764457),(874,110016935620930912435929147),(875,1040432680737775752),(876,121509860581509),(878,1026940575633997924),(879,9408965499556988379308),(880,74356059173770395689255078),(885,119860593524822),(891,8522967772538641768473),(894,562979093835128857),(895,7121298997547969659037),(903,62871263914440920256356492),(905,1108012517094187174),(906,69827377741886),(907,572025878662799391),(908,8322211907),(909,51682885394454),(910,34088551882774),(911,869295344739205256),(912,391851654649405462),(913,609140252252868158485553291414),(914,92367298945064),(915,9002835366219214913669),(916,1031430429688012966),(917,1134986279256858649),(918,274854729019115366590001463342),(919,38387195225429858958237718),(920,8449437544858776567941),(921,8523251547150365376678),(922,100617462030469),(923,1148544912532709552),(924,833201119059836952),(925,567043036661311792361541771398),(926,1134992876326625305),(927,9445881522748867313852),(928,4686035998007800373303),(929,15301664864),(930,30240126828564),(932,262470492037476332793191841836),(933,1148557008570138820),(936,8449437547607555735699),(939,9445602264933595545769),(940,828758550046113927),(941,125357211312192),(944,864791190523265049),(946,1071983718196240553),(948,8449599681043237249172),(949,1031430429688012936),(950,69825498669118),(952,1040432680804884615),(953,1144045712428294318),(954,869294245496037512),(957,869295894495019144),(958,563017030140600349),(959,15369781412),(961,10603995201),(963,140203236155558),(965,32989040255012),(966,572010484829143110),(967,34088551882790),(968,75566866777478066511241399),(969,69827377725500),(970,1153027620231053373),(972,9445602261634255151261),(973,103912238432348),(974,936862535100989575),(975,9002857885867559002276),(977,125909249368197),(978,990907380098572422),(979,106115557138606),(981,9408830389920510238877),(982,9002839869819446468756),(983,139648580722783),(984,3800308532600386084889),(985,105563586043929),(986,69825297104947),(987,77078245480485829578571935),(988,9408947493956786569375),(989,9224227824150620070042),(990,9445881522749001547966),(991,30240126844950),(992,864783493941755929),(993,125909249327237),(996,68725651243059),(997,563000534983155732),(998,1144006670839177256),(999,9224480056518695641235),(1000,262474118076930293647676858374),(1002,67626274054214),(1003,8523260544995784310824),(1004,1135012667535925273),(1005,8117553784115361456276),(1006,999886538451083406),(1007,292764215905927199),(1008,135255434215631),(1009,106115557081245),(1011,1148544913941913769),(1013,69824827285535),(1017,127008962322565),(1018,86871888756833),(1019,75564874335441879278280861),(1020,9408708773487305965734),(1021,6936804533563976507539),(1022,846777897163235461),(1027,936845490187804807),(1028,8449437547608159715461),(1029,9076626847213997645974),(1030,8523251547150365376687),(1033,140203236270257),(1034,134155788370125),(1035,139101174472878),(1037,9445881518900173586611),(1038,69827377872958),(1040,981897982155816976),(1042,4949472500775113761823840569344148),(1043,1153060605781270697),(1044,9002857885867424759941),(1046,279253416822431769),(1047,140203236565190),(1049,9002880406064719110308),(1051,981897982156210240),(1052,106115154485405),(1054,12953534641),(1055,936845490053587077),(1056,1153061709118496958),(1057,9445881489759759892639),(1058,7121289989799294664863),(1059,9076667383459068944534),(1061,8389484636),(1062,68725651243067),(1069,572017631654305817),(1070,8523702366),(1071,100059920646169),(1074,2576128491667288936085707345477676),(1075,1148555359436914878),(1076,9297974246605583335548),(1078,1144020420103487504),(1080,247725469846462489),(1086,124809335308436),(1087,140203236565158),(1089,15301525545),(1090,9408947493957323702462),(1091,1148553159809441964),(1092,1153027620231151761),(1093,144296838723706290810476723457673614475268),(1095,932332543772033160),(1096,2576128490155799620174094440783916),(1098,62568921720526025079791752),(1099,90166799401046),(1100,17614360195764928077432756408097587204),(1102,69827377872990),(1103,9445881521099733713071),(1107,130855843766437),(1109,572017632325853246),(1111,15435825193),(1112,1148547662855405744),(1114,563017030878896181),(1115,119860593524832),(1117,122601385640006),(1119,125907236061293),(1122,423386198426460181),(1123,8449491592453157101716),(1126,14905541226988472623148),(1127,140204712665245),(1128,1035925232349929606),(1129,69827377856572),(1132,1153061707238989983),(1135,140203236540623),(1136,572013781216305199),(1138,69825498636355),(1139,8523224525001905701000),(1143,8449491581454282096700),(1144,15504023716),(1145,1062975419295572101),(1146,571987392802840601),(1147,9371657628012954525758),(1149,32989040254996),(1150,1112523264218669252),(1151,7121289990348714901663),(1154,1040457421158785193),(1155,571992890830938160),(1156,1153061706366836926),(1157,571992890495377430),(1158,4685864843627626668057),(1159,562985691106394148),(1160,923334691171475592),(1161,1031427681043259561),(1162,140751381332143),(1164,1099008066954502340),(1167,140204712960220),(1168,1040432131384615062),(1169,1031424932129874068),(1170,9408663734191356371094),(1171,9408965508355497320620),(1172,140203236311206),(1173,990907379897245829),(1175,1040457421293019305),(1176,119860593524760),(1179,572025878662783005),(1180,563000534513369133),(1181,391858251249369095),(1183,391847256133115929),(1184,828761849185247365),(1185,572004986935042073),(1186,572025879535558743),(1189,125908847050900),(1190,609136019573626447386241253544),(1192,423386197419933721),(1193,4685909891719534927897),(1194,69827377856604),(1196,423386197420032007),(1198,572010485164728400),(1202,436896996973273119),(1204,124809335333012),(1206,69520909356178136049639569),(1208,563017030409134125),(1209,118479379190005248588890142),(1210,4095641094161963606038),(1211,55617340012335922936791142),(1213,9335151509363719110844),(1214,74356059178275094828253334),(1216,69825297096763),(1217,9408695262138332397718),(1219,139103590449316),(1221,68726725247027),(1223,9445881521098123124919),(1225,6641575533349660557364),(1226,981897982156111924),(1227,981897982156128310),(1229,1135026966690889852),(1233,1153061705292882089),(1234,7121294493398921978023),(1235,9408839382823362355357),(1237,125907236135081),(1238,7121271975399979548807),(1239,981897982156013608),(1240,77380661420849020724936863),(1241,101166412513425),(1242,140200551743647),(1243,9408839381174900383916),(1244,563009333223759925),(1245,563000534983155748),(1246,6494042131301458346120),(1247,12483698857),(1248,837762450564874376),(1251,77380661420849021262028934),(1254,454899300049502253),(1256,106115691372716),(1259,824246153117728864),(1260,1148557008704020639),(1261,490925348289396781),(1265,9076667382909313130665),(1268,8191210140077953015950),(1270,572024227046481959),(1271,15369609380),(1273,135805055565988),(1274,9297983259302731743356),(1275,311992928795602618697113722910),(1276,1405091241687656415246162025162602923925118998),(1277,7674777876553733906568),(1278,8523220015354763010198),(1279,9408843892471176093750),(1282,15503843494),(1284,1148557009107083447),(1290,15301607465),(1291,15302197344),(1294,15301156888),(1295,98967321616436),(1296,125356406538292),(1297,139653278580777),(1312,10469777473),(1314,15436906520),(1315,125355601149982),(1316,15436415072),(1317,15436415000),(1318,15302197272),(1319,139653413142654),(1320,125356539822121),(1322,1022421581367271574),(1325,15436906592),(1329,125354795393052),(1330,124809201172684),(1331,9408879909723121746089),(1332,9408879910273145995433),(1334,33551602663466231138934790),(1338,1040432129908023431)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2726678,get4 s2726678 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2726678 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7040de8167030d 0x16942d385910b1a 0x198c510416785ee 0x61e3378187025e) (w 0x16742da84790921 0x61c0ac84588377 0x59c0d381bb03fa 0xe941f480b10192)) (q (w 0x100401388d30916 0x1c540fb83fd07fe 0x45c08f85e50732 0x484085845b0842) (w 0x61434d869904a6 0x100439686ad0cde 0xe6438a81f707fe 0x10840908117128a))) (q (q (w 0x1a6c22d868d0d32 0x1a44349869d030a 0x1e1c4bb40278c0a 0x5c4013854b08b6) (w 0x239c0e583608193 0x24bc53481410332 0x424345416782e2 0x3043fc81878c7e)) (q (w 0x19143478605045e 0x3240b382d714d2 0x15c2064c171004e 0x9ec34586050182) (w 0x24940c341678192 0x5c4013822f02ce 0x326064860504f6 0x5c401383591251)))) (q (q (q (w 0x4fc02989c082cf 0x6c406481670d1e 0xfa434840c982e2 0x249c3b28419069a) (w 0x299c4c180a504c6 0x9c064830f02e2 0x158a064c0270962 0x59e27d83d11176)) (q (w 0x1e42064c0c9143d 0x14340c3c1b5093a 0x12c41a6816703aa 0x9c28b882f097e) (w 0x1a4406486950886 0x18fc08886928193 0x32418283170d16 0x4843024027804e))) (q (q (w 0xe2429a40c98d26 0x18120d3c401087e 0x15425741b18216 0xf3c40341bb879e) (w 0xe1415a41bd8436 0x9c34b80130d1e 0x18942fb80c90d16 0x72e2aa869b0806)) (q (w 0x1794075c28b01d5 0x10c4ca811f0792 0xe7426f84a90d3a 0x15ec198837507c6) (w 0x1a6418d83830396 0x1a2c01386970d1a 0xffc20083fd0192 0x6c431f86050c4a))))) (q (q (q (q (w 0x72e2aa869b0806 0x108434e85150911 0x100c31281cb0832 0x6c431f80c90d16) (w 0x7720e5c5550d36 0x263c10885190f36 0x1a7428a8569110e 0x32434584190842)) (q (w 0x155434d81b10c7e 0x74415341f78396 0xe8c28d81a70a72 0x9c34b82530d1a) (w 0x10fc2aa869b0362 0x179420880ea804f 0x181408b811f0c4a 0x15a41b4855d132a))) (q (q (w 0xefc013869d0a2a 0xc0c0e581f7087e 0x32434581b10c7e 0x129413740278d22) (w 0x14c39840c988ca 0x9e013869281d7 0x15ca0d8c0ad07d1 0x56449441cb85c2)) (q (w 0x15bc359834d0d2e 0x1a2405d842307d2 0x10bc43341d1804e 0x265431f81f30a56) (w 0x264c46f81d102f6 0x110c23c80270d3a 0x1428683410d22 0x1a5c0ea88f102a2)))) (q (q (q (w 0x1a4c510866f08ee 0x13d41e883e682f7 0x1a440bd84b50842 0x288434b83430886) (w 0x19bc2aa869b08ee 0x1bdc302417b8d26 0x1a4c34880270d12 0x1814059862a83a3)) (q (w 0x1a4421081d10d2e 0x74601386890d26 0x18920fbc3c706f9 0x9020fec68b134e) (w 0x1a6421e8121022e 0x9c34486930c0a 0x7f2013c5550d36 0x10fc20c8121022e))) (q (q (w 0x5ec085863f004e 0x1a4c30281d10d3a 0x7dc1228994804f 0x47c34585e506d2) (w 0x10c30286930242 0x189431f81d10d3a 0x181401384030216 0x1a4434985550d36)) (q (w 0x68401b817e804f 0x5ee10681410332 0xb6c185882d0c91 0x12c422184c883a3) (w 0x1e9c01341f78a26 0x84e369802683fb 0x1f8c013840d11f5 0x1d42120c29b0f4e)))))) (q (q (q (q (q (w 0x68401b85d30136 0x1b4c2c184eb0e52 0x91613e8011028a 0x1e9c2a3845110d1) (w 0x1ba131c27d0a22 0x1dc413186d702da 0x91413e852d042e 0xf7c024406f8022)) (q (w 0x126162851104a2 0x171c1eb828d010d 0x19403186dd036a 0x6d2043c0f700ce) (w 0x19436e85270522 0x17402d806701ea 0x17dc06185c681eb 0x7e40ac8950848b))) (q (q (w 0x1aec3f182b7041e 0x10c38142518392 0x129c1dc89450dba 0x10c21886dc84c7) (w 0x1c04131825084df 0x9bc38184190022 0x3f412286a90c26 0x164070808701ea)) (q (w 0x1b9402e80dd00b6 0x48437840878de2 0xbf430986bb01bb 0x21e02d808701c3) (w 0x1f6a07ac0dd0c25 0x209414042518816 0x86c039832300aa 0x1ca118c5c70462)))) (q (q (q (w 0x91411880350436 0x34606884b301ee 0x17dc35489510c25 0x7e40ac80370b8e) (w 0x3440da820f00e6 0x10641dc83ad0dca 0x94436e806700b2 0x1aec17e805d010e)) (q (w 0x1ca068c05b01ea 0x171c01a803d075e 0x3f407f820f019e 0x1aec17e80d107da) (w 0x94436e806701ea 0x21c02c805d00b6 0xc8c0cd828081a3 0xd402d8157010e))) (q (q (w 0x1aa448586bb007a 0x9c1378703048a 0x3f407b80a50142 0x16404c85c700c6) (w 0x86c02e80d101b6 0x1c0c354890b0d76 0x3dc13780a5048a 0x9c06d805d01fa)) (q (w 0x2642e380630142 0x16c070805901a2 0x104402186dc80b7 0xff438087930e06) (w 0x38c072829b057e 0x16c03380650132 0xeb436e4063819e 0x7bc1f98071071a))))) (q (q (q (q (w 0x3e404c80e301ca 0x18e067805b00c6 0x1aea043c3070fc5 0x184c37880870242) (w 0x18e02d80630102 0x3941f9838d0db9 0x3dc038807b075a 0x1f8c032820501fa)) (q (w 0x33c02d80f50d76 0x264071406380c6 0x16e02d80cf00c6 0xc2031c269004d) (w 0x254a018c4210856 0x7cc0bf407188c6 0x5840ed81ea810f 0x34617881e30956))) (q (q (w 0x24417c829f11f5 0x16cc198810b0b52 0x137c1e9834f034e 0x24fc1f2838307d2) (w 0x87c059825b02c2 0x96c0f0889881b7 0x1d22070c21f0e3a 0x1ca2068c0d10952)) (q (w 0x1cd401340e5934a 0xab420187c881eb 0xeec07b40f98dfa 0x109c38a40f781f6) (w 0x3fe13d875681fb 0x5fe21284ad1139 0x234c0e0c1c10475 0xa6c19141db8556)))) (q (q (q (w 0x18020f1c51b0a72 0x39448941eb84ee 0x816161884481cb 0xec2107ca630c65) (w 0xbec072820f040a 0x42c0138277042e 0x291c23b831e841f 0x120a118c0270c7a)) (q (w 0x814103883d0996 0x18ca122c3030586 0x9c00582450c6a 0x42c118867d048b) (w 0x20f427487f684c7 0xc0c1138277040a 0x8140ef8622840b 0x914131812b0f4e))) (q (q (w 0x45c085820f0462 0x4ae013822704ee 0x26b20efc6d505ed 0x1bc0d54205809e) (w 0xbec522406f8dda 0x292a107c277149a 0x83c013800b01ca 0x11dc2f9420f804e)) (q (w 0x4ae095820e8463 0x278c0aa85d11295 0x1ec228824d0536 0xf413b8677010a) (w 0x285a042c2270dc2 0x1444042894106d6 0x216113851b04ee 0x13c123807b0ced))))))) (q (q (q (q (q (q (w 0x8443ba813d0782 0x9dc3fd41558582 0x53c50b420f844e 0x9dc33b803d04da) (w 0x14444144211844e 0x5541078211048b 0x89c13b80850582 0x5561fe894a810b)) (q (w 0x9c52480e514b5 0x21601380850a2e 0x1e9c2b384651491 0x2922072c2770582) (w 0x145c2288677040a 0x144424f420584ee 0x285c113827712fa 0x3941028847029e))) (q (q (w 0x1be404280e5048a 0x9c11382770256 0x10d440988d0810b 0x180437d40e5864a) (w 0x7ac527412b84ee 0x1e9c4e8880d02d2 0x53e160822704ee 0x13f452781430359)) (q (w 0x95c11382770ff2 0x1e9c4e8880d04d6 0xb040a787f90c72 0x4ac11382770586) (w 0x144400388328257 0x3943fc414f8256 0x53c18285690cc2 0x89c13b80850256)))) (q (q (q (w 0x15ac0244085804e 0x2160138277010a 0x1b8c307810b0c91 0x4ae181801101cb) (w 0x43c194821b0bb9 0x4ac07f867c829f 0x1b9a0d6c3010ad6 0x4437141eb8022)) (q (w 0x3fc1808522840b 0x6b411981850ad6 0x148a07fc12b010a 0x21433e8233030a) (w 0x17b4089862c8257 0x13741e780110c1e 0xb2c2b5812b0926 0x209c07f8817040e))) (q (q (w 0x10041d540ff8ad6 0x16442d282f68257 0x83e090861a835b 0x662108c4bf030d) (w 0x175a0e3c1c7039a 0x4c2028c051009a 0x1eac32141318836 0x95e15288fa848b)) (q (w 0x18b20c1c21f0305 0x28401342638826 0x2f600680bc8143 0x9a608b85290c59) (w 0x14da137c0af0e39 0x130a13bc2ab13b6 0x47c2f4828f0cba 0x72e16e81ca8517))))) (q (q (q (q (w 0x16da146c2c3004d 0x24ec2ba8589091a 0x137c28e808d0126 0x24e429c88fb0a76) (w 0x1f52046c21f055a 0xab40468539073e 0xa46085863c8127 0x180a158c93913ed)) (q (w 0xb0c14042b58216 0xe5c41e81dd0587 0x94c14382c58ad2 0x16341a78394850f) (w 0xbe42d285a70b2e 0x78426f81a7050e 0x1acc38d83e50066 0x1a0433a813107d2))) (q (q (w 0x19e415a863d063a 0x1b3431188cf0d0a 0x2cc30142878d0e 0x1c6c14382588597) (w 0x132a143c6790596 0xc2c1628489056e 0x106415a863d04a6 0xa1c36686230d0e)) (q (w 0xade41e81dc850f 0x19f2162c0110cf1 0xf24236833f02ea 0x20e41b48043135e) (w 0xb1434284030c46 0x180c148867107fa 0xb1621884a08523 0x178c444805d0e1d)))) (q (q (q (w 0x26bc21f811f077e 0x15a424483690832 0x180c085863d0086 0xc1414886cd0c46) (w 0x1a1c14386710a2a 0xca4161832a80bb 0x17602e867a850f 0x86c03389e906a5)) (q (w 0x18f4311811f0bc6 0x1c5416d810b022e 0x180c33c87cd0e4a 0xf0c02e867b0a96) (w 0x4c422e872c8523 0x33c1a942c387d2 0x2942f180f70436 0xb0c16d8623023e))) (q (q (w 0xe640d38715022e 0x19d4392851b128a 0x10641e1839d0d02 0x19e4148854b086e) (w 0x33e301867b00ba 0x19ea07bc7250cf1 0x26043a44291856a 0x19e43e68399034e)) (q (w 0x70c2a586810cea 0x17428d85350a72 0x1c5444882a6856b 0xad615a867a8587) (w 0xdc4165c11f0c05 0x26040f485910b7a 0x10743b6889d087e 0x14d429c81c30d02)))))) (q (q (q (q (q (w 0x70e02e851b0cf6 0xad41d18425087d 0x70e02e867b0386 0x47c2f1821b06a5) (w 0x18f433d83c90c06 0x6f42f141e98522 0x27c30185c3023e 0xe3c0f489af04a2)) (q (w 0xa4431e80cf0cf6 0xf3c16585e2819f 0x14dc103848b09ae 0x129c067829b0fc6) (w 0x17428d8425113a 0x70c201862307fa 0x25440ef40cf8cf6 0xe64179845f08ea))) (q (q (w 0x19e43e68715128a 0x17428d854b063a 0x16942e785c90c06 0x100406785970b26) (w 0x1a0433a81c307fe 0x17607b82910cf6 0x33e02e83190ce5 0x1c2a07bc22b004d)) (q (w 0x4f401341c38022 0x77e1248026827b 0x9a0f4c24d004d 0x92c01341498292) (w 0x92616080268457 0x9a125c24f004d 0x14440134247848e 0x27604e8026849b)))) (q (q (q (w 0x9a04dc09b004d 0x143c01340a38146 0x9f613e8026849f 0x9a0a1c143004d) (w 0x89c013427984f2 0x8a61148026844f 0x9a148c2bb004d 0x52c0134145828a)) (q (w 0xa1611982848297 0x9fa140c2330501 0x8cc0a8427f8466 0x55e119815682a3) (w 0x9a15ac23305a9 0x1da401342438486 0xb063cf80268577 0x9a165c2cd004d))) (q (q (w 0x1eb401342cd8ffa 0xb5e405802685ab 0x9a16ec809004d 0xa0c01342f98d92) (w 0xbee2d180268507 0x13b2180c601004d 0x248c01343078466 0xc6e3d280268633)) (q (w 0x9a18fc92b004d 0x278c0134331936e 0xd3e3b58026867f 0x9a1a9c921004d) (w 0x231c0134361920a 0xdc6367802686d7 0x9a1bac913004d 0x25c013437d9346))))) (q (q (q (q (w 0xe0e4ec8026812f 0x9a1a3c347004d 0x8f401341e783ce 0x6161198184847b) (w 0x9a1c4c619004d 0x8cc00f438d88a2 0xe7e3308026803f 0x9a1d5c657004d)) (q (w 0x8cc23d400b8016 0x5d61198174875b 0x9a096c12d004d 0x1b8401341d383a6) (w 0xebe39380268467 0x9a073c0e7004d 0x1bc01340498092 0xf64093833a804f))) (q (q (w 0x49e0fb86e680df 0x4ca1d8c0af0195 0x100c04641338122 0x107c049843e811b) (w 0x100c29c8481011a 0x23615682530d42 0x92a049c29b0495 0x7f2148c2290522)) (q (w 0x5409d40198032 0x87c12d823902c2 0x1acc23f83e88277 0x2cc239854d0777) (w 0x73c0e382cc8783 0x304061830d04c2 0x5c413c835303ce 0x10041ff85cc8187)))) (q (q (q (w 0x146c29c85370952 0x57405c825a838f 0x85c2b483728173 0xc8c18180e4839f) (w 0x98c37641e78536 0x19e2130c2a50546 0x514229426388ee 0x1ef40f784d48547)) (q (w 0x11dc0938522859b 0x81e10381278cf2 0xd4e25884750dcd 0x15a40e882410651) (w 0x906352821f0c1e 0x9f4109817b0369 0x12e41a986e50482 0x5ee35b82170962))) (q (q (w 0x17b2109c56906f9 0xa3e1478241823e 0x1bac085842f0c91 0x157c26d82d91212) (w 0x1b8c109821f03a2 0x1adc2b4821702f6 0x136a0bdc60f0d4a 0xf3c12041d18ad2)) (q (w 0x81c0e8860f0dc6 0x81c25c8126840f 0x18b2093c6b702f6 0x205c3f186ed01f2) (w 0x1adc0d9852082f7 0x206c1cd41b3824e 0x73c19f817b0972 0xc1428a86e30366)))))))) (q (q (q (q (q (q (q (w 0x183c35b8569024e 0x5ee08b862c824f 0x14da0d9c2610d6d 0x100c3e541cf89c2) (w 0xb4420b4207855a 0x1bb407c860e8427 0x3e408c42618c5a 0x17f408f85de85a3)) (q (w 0xddc1a0835a85b3 0xcec1e186be8653 0xd0c1ec80bd060e 0xcfe29e86aa860f) (w 0x1872118c11f0461 0x43c2ff804312ba 0x183c49881190bba 0x28433243538462))) (q (q (w 0x24c408c83d706e7 0xd4e1a980ce86ef 0x177c41080a10755 0xd0c1bb8117023e) (w 0x76c16181c686ef 0x10c30e851b0952 0x43c4a585ff0112 0x177420083ff07ae)) (q (w 0x185c49886150232 0xcd41bb82310c36 0xff422380cf0876 0xf3c1e483c306a6) (w 0x98c0f5410f877e 0x43e08781c78022 0x252c1bb802102a1 0x11a427a895507fa)))) (q (q (q (w 0x122c24984c70356 0x20bc48c81d5000e 0x1434087844311e2 0xf0c1e483cf0686) (w 0x1d143eb410f86c6 0xa6c4a5832d0112 0x255446988b507fa 0x8c6478812f0a36)) (q (w 0x1bb430d86f70d5d 0x1bc21c818b0462 0x124c26884c7099a 0x24bc3f980070916) (w 0xd84478882f1232 0x6041b183430a1a 0xa2c277406f821e 0xf3c19686090463))) (q (q (w 0x1334268854b0786 0x234c14d851b116a 0x10ac16142638916 0xa2e2a5828f06f2) (w 0x1084352827b0d6d 0x8e408584e30516 0x2243a282630e72 0x10041ff82ab1296)) (q (w 0x255446988b507fa 0x4bc19a806f0302 0x122c28d810f028a 0x4aa131c4cd098e) (w 0x47c04485f303b6 0x25744a283fd10fa 0x76a145c4850482 0x102c095887d0112))))) (q (q (q (q (w 0x18542fe895d128a 0x24dc242828b0c1e 0x1434131844f14ca 0xf0c1e483cf077e) (w 0x4bc19a806f0686 0x1e2a131c10f028a 0x1ce42b482ff0f2a 0xa2e2ee81230c12)) (q (w 0x157c44384c711f9 0x36c2f3432d8ad2 0x106408f85f50be6 0x26ac17f827b065a) (w 0x18a402180f2865b 0x1434093832d106e 0x26ec044815481e7 0xcb6152849b02ab))) (q (q (w 0x644145814d01e6 0x6041e183c9079e 0xcd403783431356 0x1c0878145025e) (w 0xd0c19640f384c6 0x5560aa823a8517 0x91641b82450c51 0xcb62b482ff0ead)) (q (w 0x18a4205810b0489 0x55414d832d106e 0xf0c1e480f90516 0x51409783431356) (w 0x3cc1318007021e 0x1d64252826c865b 0x1c8c03d8381007a 0x1d143038515061e)))) (q (q (q (w 0x102c08c403d8112 0xcb4498803d1296 0xf241e7850d01e6 0xd0c4d5836d0786) (w 0x43c0a38145025e 0xdda01ec263000e 0xc3c17f83f304fe 0x1872079c55b0ab2)) (q (w 0xddc1fe895508ae 0x102c16882d884c7 0x17ec08f861c84ff 0x47c2f342d192aa) (w 0xa3e147895105b3 0x146c0ed821f01a1 0xa3c30a861d0c0e 0xa3e200843b06f2))) (q (q (w 0x94c13d82310e71 0x224168849b051e 0x98c28f827f1296 0x66c0d0815901e6) (w 0x134426384cd07d6 0x114c27c8a650916 0xcd401e89f30efe 0xdb41e183c9079e)) (q (w 0xd0c08789ab0302 0x1cac30d403d80de 0x104c204821280df 0x44120860e81e7) (w 0xf3c01e810f80de 0xf641eb80bc807b 0x1d140b786a68427 0x684075812f0cee)))))) (q (q (q (q (q (w 0x126c35c82170ef6 0x252c205862e8463 0x9063088089011e 0x19ac0df829f0275) (w 0x2cc0b288fb0e8a 0x8c435c827b0d4e 0xd0c22382410936 0x22dc30886f506da)) (q (w 0x1b8c10286f90302 0xf241e18213007a 0xd3c08e86b884c7 0x17bc308836d04c6) (w 0xf0c109803d079e 0xdcc31742638792 0x17bc45b811304ff 0x84c01e8611079e))) (q (q (w 0x6b2147c3c90786 0x76c1f086b5053e 0x3ec37d84190e2a 0x192c181804301a6) (w 0x41c35c86a7014a 0x126c33580cb0c5e 0xa3c1208113008e 0x1b2c1a1867b0096)) (q (w 0x17bc45b86110dea 0x81437c86e3079e 0xf241e18213007a 0x102c04c894a808f) (w 0x12c089862e8097 0x184445b804704c6 0xf0c109803d0bde 0x1d1201ec3cf0792)))) (q (q (q (w 0x9ec0cd86a7025e 0x13c1b782310082 0x12c4a5809f0cee 0x1ae410b803d0816) (w 0x81437c82410936 0x22fc29b40418686 0x1bf40a684e1025e 0xd0c020862f055a)) (q (w 0x10610286f90c22 0x13c1a781150d71 0x252c18f809b0cee 0x14ea023c6110686) (w 0x11c1fe83df0126 0x122c10286f90a1a 0x1dfc28083430546 0x10413f8041028a))) (q (q (w 0x15b4260864a8083 0x6d435c89150212 0xdac148827d137e 0x814308850d0142) (w 0x13e41a189f31356 0x1e72023c1450efe 0x34e1bd8093809e 0x88c4a5831f0136)) (q (w 0x5144f788b7008e 0x104102803d0686 0x1be446986fa808f 0x3ec2b485ac81f7) (w 0xab408a86b9042e 0x81437c86110c5e 0x27c04c837a81f7 0xd0c01e809301f6))))) (q (q (q (q (w 0x1ae410b81d081f7 0x1bec25b89b9020f 0x3ec4a583fd12aa 0x27bc22988b70916) (w 0x81437c803d0686 0x41a07dc0470082 0x1be401e84b70516 0x3ec0978047040a)) (q (w 0xb6c3fb864a820f 0x12ec40e885b036a 0x135c27c8501094e 0xff44aa848b089e) (w 0x18bc10b80991296 0xa2c0a6829b0d72 0x1b8c28686fb02aa 0x11c4d582050df2))) (q (q (w 0x24c1bd812f0c22 0x3ec0a38343007a 0x15a41fc4107820e 0x21941394113842e) (w 0x1a9c17580b30da2 0x129c0ec839b103a 0x44c26b865b0df6 0x140414586b9042e)) (q (w 0x20541a0849509e6 0x4bc08388b7070e 0x1434020804701f6 0x184437a86cb007a) (w 0x10610286f90dc6 0x20543d183070289 0x10427f83d70efe 0x1f8452440418a1a)))) (q (q (q (w 0xf641eb8815017a 0x10428684f509fe 0x2f61aa88ae808f 0x125c0a8801d06de) (w 0x10433d803d0686 0x41e190826c81f7 0x143407d89191491 0x22ba07dc0410686)) (q (w 0x10433d850d0682 0x5560208a48829b 0xfd44aa85490df5 0x844a583fd07e6) (w 0x24640ea848b02a2 0x3ec0a688b702aa 0x1434097828b0d72 0x10410286f90686))) (q (q (w 0x10644434047808e 0x157426287b681f7 0x11c47888ae829b 0x9d2023c0410cf6) (w 0xde1b78037006a 0xef414b80690369 0x22da034c4b70862 0x55627c852b102a)) (q (w 0x292201fc03f09ed 0x11c02081d18016 0x1ec4077856e8463 0x20bc03486f30c96) (w 0x10433d803d017a 0x184437182310d4e 0xce407b8504817b 0xabc41783470426))))))) (q (q (q (q (q (q (w 0x55452484430682 0x11c020850d017a 0x125c0a58452817b 0x2f42898a488297) (w 0xd0c023814b0082 0x28406c862e817b 0x255429b83fd1296 0x13cc27a844f0916)) (q (w 0x146c02383430a1a 0x81437c80bd0df6 0x19dc0bb871281b3 0x252c297809b036a) (w 0x84c4aa83fd047a 0x1f841a3848b116e 0x110c47883411232 0x2f437d80d91492))) (q (q (w 0x1be402080470296 0x1061a1850d040a 0x9cc1d284630e59 0xffc4a8895310ba) (w 0xf344aa82f10802 0x2cc21082530d42 0x124c24581ab008f 0x22411c80a0817b)) (q (w 0x4bc12a83d11296 0x11dc47883bb0062 0xffc2fe87151496 0x25541fe84030802) (w 0x2f430d86170c06 0x124c24580410842 0x2243a280a08063 0x4bc1ce82131296)))) (q (q (q (w 0x1a8422388970e5a 0x11dc05ec6e904a6 0x10ec44e871505e2 0x100c20083ff0c5a) (w 0x1bb433c895507fa 0x125424580410062 0x147c06840318926 0x94c350821f0da2)) (q (w 0x25541ff84010a36 0x36605082ba81a3 0xb0c44e817f0179 0x36436880d10876) (w 0xffc31688d30536 0x25541fe84030802 0x1ba430786ed0156 0x122c02082530d42))) (q (q (w 0x2f60188493092a 0x654306835906dd 0xc8c1c788f10fe6 0x234c068829b0c2a) (w 0x17f410b80e705fa 0x100c30b85ff0c12 0x1fac4aa804707fa 0x125c245803d0686)) (q (w 0x10405e87410062 0x9cc23187068063 0x2cc37b895112a6 0x2f421080310c36) (w 0x3a2018c0410926 0x2cc4a889530e5e 0xb4c0d940478842 0x24402340bd8dda))))) (q (q (q (q (w 0x2f4008861b01a3 0x238444540d98302 0x1a8404880470dce 0xb0a073c21f04a6) (w 0x10841e984a9034e 0x1e4073860f0c2a 0x121438b884b09ca 0xff406c851b0da2)) (q (w 0x1d14044894b046a 0xf40c082a3043e 0x246402082530d42 0x1434227844109fe) (w 0xd0c0188453025e 0x9cc0ae8a6c80f3 0x1acc0d389530262 0x11dc38287070a36))) (q (q (w 0x19ca06cc0b30842 0x4406c805d0392 0x246403c85211496 0x1041a1850d0062) (w 0xa1c1fc80188063 0x1af42b481290436 0x193c0a589b50242 0x1c142f9810b0106)) (q (w 0x293c067811f08ee 0xd0c52580b30356 0xc43508041007a 0x262a00cc01104a6) (w 0x2cc4a8825b0876 0x26c4262856280f3 0x1a1c31e82c5136a 0x150c24486bc8107)))) (q (q (q (w 0x1c2432781210cb2 0x1e4085808302be 0x125c52581ab0916 0x27bc3bf845309f2) (w 0xd0c00c812f13e6 0x6600880310082 0x14641f983310a09 0x14d43048931121e)) (q (w 0xff439b80791316 0x1cec0ac81ed03e6 0x7dc289887f0426 0x122c46f82af105e) (w 0x7540d5812f000e 0x110c47883411232 0xf41a1850d0032 0x4412980310082))) (q (q (w 0x134c1dc80f28033 0xd243a58565123e 0x1482041c3430926 0xd0c28680cf9232) (w 0x13cc44240d98032 0x3ce00c852081cf 0x144c25887b90dd5 0x26d4079844311be)) (q (w 0x192406c8495092e 0x183c37781270212 0x51200cc0310032 0x39a06cc12f0046) (w 0x1bac25b80f38862 0x1dfc22984f9029a 0x26d406c89f313de 0x20c37681090c92)))))) (q (q (q (q (q (w 0xf430786ef024e 0xd0c00c89ab0062 0x4c627785fe8253 0x1acc1f484610d79) (w 0x4c405dc0bb12ca 0x10c403085690376 0x104073855b0832 0x110c27c84f30252)) (q (w 0xd0c01e80190126 0xbfc05d4155896e 0x108c1a180191356 0x15409880410252) (w 0x644d582ff136a 0x133c4e340bb8686 0x21c05d836f0336 0x94c01e809302aa))) (q (q (w 0x110c27c84f30032 0x190a043c34308a6 0x4c62ff80bb8242 0x4c408589650c11) (w 0xe02098c2ff136a 0xd3404f836f009e 0x102c02583e910fa 0xf41a181050bfa)) (q (w 0x4a421184ff0032 0x5342a0810b0082 0x13e400c89ab0262 0x29941a1845309e6) (w 0x10409489ef010e 0x11410b819a8097 0x45c0658121048a 0x962022c08907be)))) (q (q (q (w 0x262c29d861f0552 0x11443e83fd0816 0x193c03c815902c2 0x12c2ff86510ca6) (w 0x21c532814d0a82 0xc44f784530916 0x13fc27c84f30022 0x26ac09481310886)) (q (w 0x1161a180410032 0x36432180fb01b5 0x1a8432886530c9e 0x51422184f304a6) (w 0x8d406c82b08097 0x1e60a2821f025e 0x1fdc15082b70d85 0x1e4383802b01c2))) (q (q (w 0x8d4336829b0512 0x22c04887bf0e3a 0x94c3508745011e 0x4bc221850109f2) (w 0x12c0598145043e 0x182410b81dc8057 0xac30d85ff01b2 0x87c09782350536)) (q (w 0x15a40a7402b828a 0xac4b2810b0c12 0x21f41fe82350536 0x51410f87450112) (w 0x1040988045025e 0x641a189ab0062 0xb42015c1290022 0x14d431d834d0376))))) (q (q (q (q (w 0x122c30e80b30082 0x1c441a1800708a6 0x6409480110062 0x147c155813a808b) (w 0x22405080cb11f6 0xff4201887d0c72 0x114c059848b008a 0x1c4438687090c3a)) (q (w 0x111c221802b000e 0x60401880410686 0xae09480110032 0x25ca022c3d7060d) (w 0x222c0b182a10006 0x42c33680790e0e 0x56443f894b07fa 0x1efc11a81e10512))) (q (q (w 0x2240458091127e 0x94c35080410e8a 0xc4003812f0022 0x1dfc0a28045043e) (w 0xac40a80190f46 0x12e09480b30a1a 0x15a44a5840b0bc1 0x18242fe8089042e)) (q (w 0x186c06c808d0e8a 0x1c0a280450096 0x1dfc40a87a3025e 0x60409480110056) (w 0x10428680310032 0x1b7c15a87ba8033 0x102c1f983f70a4a 0x23ba015c30f0a56)))) (q (q (q (w 0xd0c14582a5025e 0x4430d83db07fa 0x44c2f0404b8c1e 0x26ac2a5802b0ad2) (w 0x187203cc2170686 0x85c03c89d103c6 0x186c02586090e72 0x6430786070022)) (q (w 0xd0c4d5818107fa 0x1a9413d81e68097 0x122c26b84a7128a 0x85c28d89550a72) (w 0x1ab44b6806e80f3 0x1e437686af0ca6 0x195203cc2170216 0x42c07580c909fa))) (q (q (w 0x1c4e8827b13e6 0x10401e80790d62 0x85c1a189ab0032 0xa6c421864080f3) (w 0x85c29d844d0216 0xac4cd40878ad2 0x16b424580870d5e 0x1e42b4811309ba)) (q (w 0xff400c8041007a 0x85c02583431356 0x1e424982d280f3 0xf2c11d4079807a) (w 0x44209812f017a 0xd0c2998493130e 0x1dcc1b74087807a 0x137426981930406))))))))) (q (q (q (q (q (q (q (q (w 0xa2c34f408d8ada 0x64413640bd8d5e 0x10443d940c98312 0x32426b84b714ca) (w 0x23405e830f0056 0x114c2798501025e 0xf4286844f1232 0xd0c4d583db0032)) (q (w 0x1e402080870096 0x194c2fb85d2811b 0x105c4cd810b0126 0xff428c83f50a6a) (w 0x266c14588368193 0x102c351862881b3 0x8e404780d301b2 0x1f3c282821d046a))) (q (q (w 0x2f4064844b0a1a 0x51c00c83db025e 0x1e4046848b092a 0xf4020804b010e) (w 0x25543ec40c98686 0x2f40648515000e 0x12c1ed83fd0032 0x122c03c8041010e)) (q (w 0x2ea064c12f011a 0x37c0d240bb8216 0xcf4029802506de 0x9604982230bee) (w 0x94532840b0f65 0x961ef80bb061a 0x9435789b90d3d 0x122c24a80c90efe)))) (q (q (q (w 0x12c03c8087011a 0x10401e83431356 0x158a012c3fd0032 0x27fc4da8997096e) (w 0x189c35886410816 0x181c07c89550216 0x190a025c3fd0d5e 0x249c2ad84310ad2)) (q (w 0xac532810b096e 0x27ea03cc4f9061e 0x17ec43685f700a2 0x102c08f865514ca) (w 0x1e436286390216 0xff407c89551372 0x17dc1e2833c80a3 0x18dc10d81bd0816))) (q (q (w 0x484361811700de 0x292c028810b0ca6 0x13e424584970096 0x27bc4c3877f08a6) (w 0xf41a189f311e2 0x12e01280190082 0x129c25b89450c39 0x1e6245895480a3)) (q (w 0x741b783551495 0x24c402888a702a2 0xab42fe84110816 0xd0c307861b1376) (w 0x941fe8041007a 0x41a028c04b025e 0x1404468856d13a2 0x113c26b84d309e6))))) (q (q (q (q (w 0x194c447810e810f 0xed4043848b12aa 0x1400f850d06aa 0xd0c0a8801d06de) (w 0xff4012810b007a 0x104025800700a2 0x97c1328292810f 0x110c22c8517052a)) (q (w 0x1b641ad83f504c2 0x10400380870012 0x741b7832907b6 0x544002803d0686) (w 0x21e28680250096 0x133c03a85350e55 0x39c28c844f0916 0xed41d9857d0ac6))) (q (q (w 0xc3c28a802b0012 0x741b78329010e 0xd0c2868151000a 0x7c1fe8041007a) (w 0xae02880250096 0x15a42ab82851299 0xc0c45580e480a3 0x20419e407585b6)) (q (w 0x88c03a8275006a 0x1dcc261856d06de 0x13cc2808051000e 0x119c22784dd094e) (w 0x23cc0e288a7039a 0xac0d781d5092e 0x10401e83430a1a 0xae012804b003e)))) (q (q (q (w 0xac2498011019d 0xae01283430a1a 0x108428d81a7054d 0xe74066800707e2) (w 0x265c14d80e30ad2 0x104420589bb072e 0x3e408586270c82 0xa0400886af017a)) (q (w 0xac35086a50c0e 0x94025812f003e 0xf6c1fe80190082 0x121c355401f87be) (w 0x96338847712aa 0x1abc01280790545 0x143435286b10022 0x7c1fe80190686))) (q (q (w 0xb6c3fb87ae804b 0x15440da889d0446 0x13e40f884a70986 0xa6c22784dd09a6) (w 0x146c4aa85390916 0x14ea015c1ab07fa 0x114c141848b0536 0xff401580070e22)) (q (w 0x89c0e3856d0296 0x9400580850632 0xf7c020803d0a1a 0x174a012c343003e) (w 0x266c2fb8069007e 0xfd420b85350ca6 0x14341c483470a32 0xc3c11383db07fa)))))) (q (q (q (q (q (w 0x7c28a83430296 0x122c01e80250106 0x14ec107402b892a 0xac22582830536) (w 0xf7c18c80850222 0x7c012803d0106 0x122c286804107fa 0xa6c225824a8097)) (q (w 0x1b0c085853b0056 0x89c245804b0c12 0xf404183df010a 0x1041fe801f004a) (w 0x1304532402b8a1a 0x13e41b884110816 0x19cc23b86bc8097 0x1e6088854480eb))) (q (q (w 0x1d403c804b1481 0x52c286802b089e 0xc6400585150686 0x10400f808507be) (w 0x1d84303402b804a 0xa6406a84168097 0x6d40fe8371102a 0xcc446c84f109e6)) (q (w 0xd0c0a5850d110e 0x104431340758ad2 0x190403a89ff022e 0x12c17f86070216) (w 0x64015803d0106 0xd0c00f814b0082 0x28433f401f804a 0x5143f0833e804b)))) (q (q (q (w 0x1dfc40a84f50426 0x1434012887d1296 0x64303801f0686 0x26d40b340258082) (w 0xd341da878d0d62 0x11424b801d06de 0x205427a83d10426 0x21f44a5877f089e)) (q (w 0x7c01e83430a1a 0x1a94303810b0c82 0xae01280410032 0x176c34f81bd05b1) (w 0x22404f80990936 0x42c31386410056 0x44357802501f2 0x1041a186a50c0e))) (q (q (w 0xe1412240198032 0x402012c0ed06ae 0x1841db80c100fa 0x1f9c012835b0672) (w 0xedc3ee4025862e 0xfc532833900c2 0x114c27c8501029a 0x940a888f10efe)) (q (w 0x1041a180f90936 0x14541ee8089003e 0x2252012c019062e 0x17e41428a650436) (w 0x47c27c8a55029a 0xd0c0a8877f08a6 0x27d418b85150082 0xae01e80830032))))) (q (q (q (q (w 0x17dc02180d31335 0x9ec15981150c6e 0x1434223802b0e46 0x14542a5801f0686) (w 0x20c00c89f5062e 0x961b38025007a 0x182430683690019 0x17f424d85f70086)) (q (w 0xd0c012861b040e 0x20c04480190082 0x10c2fe4025807a 0xae30d8931040e) (w 0x10bc0a88a650efd 0x126c1228525089a 0x3b41ee801f01f2 0x94034802b0686))) (q (q (w 0xf404180190a2a 0x1b7a015c0410112 0x14ac21783fb01aa 0x94034899a8097) (w 0x12c01e80830056 0x6428a801f07ba 0xc4403d840e804b 0x9440a89ef02ea)) (q (w 0x7c01e83430a1a 0x39a012c019062e 0x24015c061096e 0x23c44f7877f06de) (w 0x9400280210036 0x7c01e83430096 0x9600c831707ba 0x714453805109b9)))) (q (q (q (w 0x125c22784530a02 0x14340d789ab03aa 0x6428a803d0686 0xda012c0250097) (w 0xec1b74037807e 0x80c0b4804f03f2 0x1dfc0da81510972 0xd0c01b8501045a)) (q (w 0x12c1878515007a 0x1fc13a403b8032 0x1c8c0ca818b06de 0xf41a1850d02a2) (w 0x64025830f0a2a 0xfe012803b018a 0x227a015c02b06b5 0x63c142817d0ad2))) (q (q (w 0x295413a802b06de 0xfc3bf84f90a02 0xf41a1803b018a 0x12c18780250a2a) (w 0xac1b740258032 0x14010801b0efe 0xc3c01e8343004a 0x84200dc0190096)) (q (w 0x1434025801b0886 0x17aa00dc3dd0032 0x8e2012c60d023e 0x9841a6802b8c42) (w 0x9ac18687f48077 0xdbc0dd8195031a 0xf403d80990076 0x1c249812f0112))))))) (q (q (q (q (q (q (w 0x125c0a880410036 0x1dfc0108343089e 0x9201dc50d0032 0x10401d83390376) (w 0xd0c227849702a2 0x963bf80210a1a 0x1bb4145871f0d6d 0x13c1b7834d0056)) (q (w 0x125c0a8802502de 0x4bc01080070926 0xd0c286877f089e 0x22400c8041007a) (w 0x23da012c01b07ba 0x1adc01b82db0606 0x1bb404c828b0bb2 0xf7400c803d04c2))) (q (q (w 0xe44010850109e6 0x4bc00d8041000e 0x94225801f0686 0x229c18881508057) (w 0x1c6c25382db014a 0xac210854f0aa6 0x6401e823909c2 0x8409780250112)) (q (w 0x86020801b000e 0x154c19e82db006d 0x22410385fd0132 0xf428d850109e6) (w 0x261c30d80250032 0x183c21083430042 0xae00d861d0082 0xac04f82070bf9)))) (q (q (q (w 0x261c04480410c36 0x2512015c3430042 0x18cc4aa81db0256 0xee07c851f0c72) (w 0x22404f82610e7a 0xc244a18652807f 0xcf401b82db061a 0x108408b86370132)) (q (w 0x140427986ed0e22 0xc3447b86c48097 0x982028c2db13a2 0xdc19e80990076) (w 0xfc025849b00a2 0x122c24b83350056 0x110c010898708a6 0x6c01284f30a02))) (q (q (w 0x10401e83430112 0x1e34290401b8032 0x1841da8927000e 0x1400e836f069a) (w 0x1140a384970fc2 0x13d427d83d10426 0x252c3bf844f102a 0xd0c286801b10fa)) (q (w 0x6400f8041007a 0x17c06b87f4800b 0xd5c186836f009a 0xf64109833b006e) (w 0xeac40a834709ea 0xf4286887d1296 0xd0c0a5801f0082 0x6e00c8005044e))))) (q (q (q (q (w 0x6404287b30081 0x186c002801b0142 0x113c121897a8043 0xd0c2868493130e) (w 0x7e00d8005003e 0xc3c18688f7000d 0x1ecc2fe402585b6 0x1c24589550806)) (q (w 0xae2798515089e 0xac01b87b303a5 0x52c01e850d004a 0x6c05082270686) (w 0x6400280850082 0xb3a012c01f0042 0xc343d780510e2a 0xcf401b82db061e))) (q (q (w 0x8401289f30efe 0x28404d80a3003e 0x140a582270036 0xd0c01e80410032) (w 0x662108272800b 0x16ac1f280b305ed 0x6e396842907a6 0x180c33d805d0f81)) (q (w 0x860dc878a803f 0x963c7802f0e39 0x1c742c582e106b9 0x87c0008077072a) (w 0xbc44f6878e8003 0x17fc4d9810c8057 0x293413c81710186 0x2912017c6090016)))) (q (q (q (w 0xbe0178037800a 0xc0c2ff80fd0c21 0x187407f861b05b6 0x116c01b403b860a) (w 0xdc0bc802e806f 0xec30482db0c16 0x18240888610807b 0x187418b85ff0076)) (q (w 0x1b4429f403b807a 0x68400f403d85e2 0x1061468246807f 0x122022c145003d) (w 0xc435340498ad6 0x67400f40318df6 0x1363bd801e8097 0x1460ac834d1251))) (q (q (w 0xdfa02ec95107d2 0x11a4235834d02b2 0x14412e405f8166 0x17c07382db0d82) (w 0x14628984b10166 0x15dc02fc3a90945 0x7d2030c4e10f6a 0x1a638e8025002e)) (q (w 0x1e0c32581090c21 0x1de520823e80eb 0x1e62ee81210bdd 0x1ee08e81230c21) (w 0x1f611382d705f5 0x1940f682f900d9 0x9b412682fb01ea 0xb740a48059061a)))))) (q (q (q (q (q (w 0x89c03e89d7013a 0xb741d7867c80cb 0x139c11389d7013a 0xb2c1ba406d8a2e) (w 0x1b452d8a490626 0xbc09080650a2e 0xc7403a807b00f2 0x44316406580ee)) (q (w 0xbe18e802e80db 0xbc09081d1142d 0x1a92017c06504f2 0x442e940658022) (w 0x1ec03c40758bb2 0x1e624083ac80ef 0x1cb203dc2270465 0x146c173407d88fa))) (q (q (w 0x2062b282cc80ff 0x7a041c20b003d 0x4fc00f4087841a 0x24e09e801e811b) (w 0x7a04ec1ff003d 0x85c00f40bb842a 0x30613d801e817b 0x7a061c27d003d)) (q (w 0x80c00f40c58432 0x336100801e8193 0x7a02ac055003d 0x50c00f404f809e) (w 0x34e13c801e819f 0x7a06ac169003d 0x5b400f40d782d6 0x36e0b9801e81b3)))) (q (q (q (w 0x7a06fc171003d 0x51c00f40e38282 0x14e029801e81cb 0x7a073c18b003d) (w 0x5bc00f40eb831a 0x3d60cc801e81db 0x7a07dc197003d 0x66c00f40fd833e)) (q (w 0x4062868454803f 0x116127804508a9 0x171a082c0df08dd 0x43623c8107800a) (w 0x11a2082c5170209 0x175c19e84b10672 0x2f4060832a8223 0x8ec2ed81350606))) (q (q (w 0x24fc2ed411391f6 0x176430682db0606 0x3841c987be8247 0x137c04580b3127e) (w 0x30429b81130bb6 0x147c0ee832b0536 0x4d409c80bd0892 0x42c3238123026e)) (q (w 0xcbc2dd860d0ad2 0x41c33b85d900ea 0x3043c585da81c3 0x2f40ee832b0536) (w 0x48c070810d0ad2 0x19dc306810b0c8e 0x2c438d827681c3 0xbdc2d280030b22))))) (q (q (q (q (w 0xe6428d8091008e 0x6b2001c4210e2a 0xc3a280b183b6 0x1c541cc8485021a) (w 0x3842eb84210216 0x18342ec86770b96 0xe19785bb00ea 0xc8c14d844911a5)) (q (w 0x4e402385db0182 0xcdc05e81010b8e 0x108438a82db067a 0x1d42ec80e10bae) (w 0x434097860d0cee 0x1832001c5cb0006 0xe33b80030242 0x182023c5130221))) (q (q (w 0x96412e822503ca 0x11e02385d680c3 0x18342ec86f70ced 0x176c19c810480eb) (w 0x11d432f804700ea 0x6a03ac33d021a 0x254c0d3835f074e 0x1d041e68399128a)) (q (w 0x3863f5851b0842 0xb942bb897100c1 0x1d42e340618a36 0x1d4086804480eb) (w 0xe19b833d0006 0x18c4326805b0be1 0x16e05e803e808b 0x1d600284790e01)))) (q (q (q (w 0x24406580150471 0x1bb422c86f8802b 0x32e1ac89290e22 0x32a080c1150c6d) (w 0x1c04296847901be 0x30402640cb800a 0x194c1748710820b 0x9c439989f5061e)) (q (w 0x186c04280d30d86 0x145c0018157045e 0x186c3ec86f8820f 0x40200ec01d020a) (w 0x1c4417486530bee 0xd8c45341018d86 0x43a086c4b11252 0x40408286f900aa))) (q (q (w 0x41c30d86ed021a 0x11e4296801d0006 0x7637680050e02 0xc08083671251) (w 0x3d402980c10c36 0x14b43808479003e 0x7600e86ed000a 0x1b0c2fc811d0c35)) (q (w 0x11e400e80bd018a 0x274200ec0050e02 0x3040258733011a 0x3d6126824a811b) (w 0x7606f80cb0039 0x32e04380c90369 0x40606f80c10ff1 0x186a020c0a10081)))))))) (q (q (q (q (q (w 0x140407841058022 0x294135827105b6 0xe628b80df0072 0x26604f80990005) (w 0x2961ac80db0871 0x39622180e50f85 0x55c0da822d0119 0x3f40258083013a)) (q (w 0x2d414e408d81be 0xfe043803e816b 0x882043c59112e5 0x1452d40f1853e) (w 0x7f406a807a820f 0x12c4052407b8492 0x43e002852c821b 0x3c00680090005))) (q (q (w 0xfa006c0670013 0x7bc07d400f8126 0x20439f403f84ce 0x12c428985651412) (w 0x13c029804680cf 0x32406c80fc808f 0x1a40e585808103 0x60008017012a)) (q (w 0x56c38e80b50305 0x87c05c87df05c6 0x1bcc00586f0802f 0x1b0a005c47708f2) (w 0x2132034c6af060a 0xec42ca4095853e 0x1a9c07c8626816b 0x3ee08a86268173)))) (q (q (q (w 0x181a088c1090c95 0x412b40b98172 0x630480230236 0x2872011c0af0f7d) (w 0x340394113800a 0xf1c004400d9222 0x360628911001a 0xb940c180250539)) (q (w 0x3344de4073817e 0x10442058008817f 0xa7c1558594818b 0x48e17e8326819b) (w 0x2fc15f84330369 0x1e640418122817f 0x2cc10f89f88107 0x304023808c8247))) (q (q (w 0x2362a58101045e 0x1f8a071c0e3030d 0x4061e782510412 0x37c494896908d5) (w 0x1f8a094c5150962 0x20e3cc8083013a 0x25204ec21d0df9 0x13c001412b87fe)) (q (w 0x1c4359405380a6 0x1e2a00cc4210032 0x1c610f82370592 0x592098c0050c25) (w 0x1f4401140d181a2 0x8e12986a10b2a 0x18da09ac1eb0e0d 0x233c35b406d80da))))) (q (q (q (q (w 0x21c13741378dda 0x87c04a89390b2a 0x242c05380728273 0x29e07880b480e7) (w 0x8da05ac0d504d9 0x49c377413b839e 0x4fe29486b6827b 0x1abc0a0c0df08b1)) (q (w 0x1c520a1c13501a2 0x3c40d6881d00be 0x274399405f83b6 0x1bfc379862f01be) (w 0xc0c06081d90732 0x11f44a286f4813b 0x147c2d78094828b 0x1bc407289d6812b))) (q (q (w 0x37c0db897113fa 0x16e4379864b119a 0xc7403c81790242 0x22d415287930716) (w 0x396486885f0a36 0x1aba0a3c0110df1 0x1364361406580ca 0xaac0e0813a8293)) (q (w 0xa8401089068277 0x7e02a801e8043 0x3fe35b80ff0d49 0x1922006c0550019) (w 0x3fc35b80ab04d2 0x52e37181210dda 0x31e3248565018d 0x1bbc08a862d0212)))) (q (q (q (w 0x1b9c376814b027a 0x50e0a181468297 0x4bc03780bb003d 0x3bc091878b028e) (w 0x7842c7803307d2 0x24404587bf02b2 0x70c0b280b3127e 0x4436181430e32)) (q (w 0x38c478401f8296 0x140c2858443097e 0x1a406f80c1011a 0x1c44361801f00ca) (w 0x52c00881350286 0x1a60908146803f 0x1be46f84bd01e5 0x4a200ec01d00c9))) (q (q (w 0x281408680c50132 0x1a400f409981be 0x6fc47d401f8296 0x4fc32440bb8e8a) (w 0x225a010c8f50042 0xa844e6878b025e 0xf2c01086ef026e 0x4d40c2801f0176)) (q (w 0x27c05f4021843e 0x29d42fb800300b2 0x18b42f6864900aa 0x6dc08a811d0212) (w 0x840c286a501fe 0x10c135003e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,31904007462512556924311231594878009368),(1,9798992004),(2,229),(3,17047003262),(4,14631420108),(5,100611756818473),(6,981872140478455848),(7,828757448319205416),(8,2072663),(10,238718269719232517),(11,262463238002848716361553928196),(12,38387195238940656766492694),(13,778590804504510143203671435431559478238015438962227920921),(14,1135034108012314664),(15,4575251926581971845145),(16,9334611003729477173273),(17,144296672407940112621933042039261132537860),(18,34088551882759),(19,138551418126388),(21,572024226576769071),(23,12281454644),(24,139653346148448),(27,843800),(28,69822255308792517060386856),(29,105015642398744),(30,122106193817080500637327413),(31,472950223541218124266982146088),(32,869295894159401012),(33,140202430685341),(34,8412377381734373883920),(35,1040411787466358824),(36,139101174431796),(37,828753601908244520),(38,869295894293446696),(39,9195020328),(40,9408879931157423513625),(41,9799016488),(42,9731907624),(45,869295894159228968),(46,77077543819580861120192534),(47,21104029996760114239478186765776568340),(48,38388006918205595376345110),(49,77078282130749906077515828),(50,12214829110),(51,1148557009576845495),(52,68175559925785),(54,10469998620),(55,1148544912465576095),(56,18135916674773720695455750),(57,2576128482901764992557662467203076),(58,16912449577),(59,1179713),(60,105561505751093),(61,9076667382909312073768),(62,33551455035463848864268334),(63,572025876515356719),(64,1040432680737505320),(65,9445602261633114284072),(66,12953509940),(67,311992928795602617047980539934),(70,77077544423121493894275112),(73,95118829191208),(74,2535563672762327739613111715799068),(75,9002857885865813893172),(76,1148544910854692904),(77,10000425012),(78,2152271027597032384983134496881550209409417241),(80,10537312308),(81,10000310324),(82,130857386958888),(83,170158797070188605132299327490936994332676),(84,391851654716317718),(85,572010482681241625),(87,14647012062339038109700),(88,172884213733364772104735740640730689028116),(90,74355948497810652570968104),(91,51682885427219),(92,819740902477447221),(94,12953460776),(96,106115288719400),(97,106115287646248),(98,14832746653),(99,9408979015301725863966),(100,11879702568),(101,12483698728),(102,14610384314609596538926),(103,90718635196456),(104,314467601165946956575693668377),(105,101717106917416),(106,100617059360808),(107,96218475716648),(108,127005338427432),(109,127004801294376),(110,125351036985369),(111,127005875298344),(112,2576175536713881281385732613005337),(114,172884213652292079838888801054843331616789),(115,101716034101288),(116,314467601055266492132563820548),(117,91820295004200),(118,100616522227752),(120,68723436593172),(122,846774597487591476),(123,12013690932),(124,563003283292266521),(125,819740898450915353),(126,828759099600601128),(127,139093992800310),(128,66195809783272061550076040),(130,8322211864),(131,1884256),(134,140203235794984),(135,16913318012),(136,86867861577753),(137,335896),(140,85771571437592),(145,20937491084451323974820405619376504857),(147,17113464896),(149,563003285842649141),(150,59243416400315122732539956),(152,819224),(153,238718270792998917),(154,15436054630),(156,1405117106305026816409583236299603887377293316),(157,68723033874452),(158,8456421440),(160,8523219990611120283688),(161,623960167769856368299729027097),(162,69827377848407),(163,8322285655),(164,12885917760),(169,139646432976921),(178,30830818381368988665061396),(188,38388006918186353922916405),(189,85768417230873),(194,139103723774005),(211,563017030140936269),(212,5839020087),(216,423386198426509337),(218,12483674284),(222,106113543577735),(233,81922609283096),(235,138554371768461),(237,572025875709927444),(239,9002857885867223318580),(244,9002839868169239298100),(254,106115557081140),(275,12282388532),(276,12550823988),(277,9002857885867223187508),(291,846777896022474804),(294,2007092),(296,986391683158745236),(315,563017027187785773),(326,106115556941876),(328,9002853371271070253108),(348,77380550654806286855954604),(350,14631444613),(352,9002857885867558862900),(355,9408866404422468894877),(357,103915527053364),(362,9002839868169843277876),(377,13503588686185123004494),(381,828760199649271860),(384,140200686059572),(391,140200551833772),(397,990907380098187316),(410,67),(421,105563586043928),(431,69825297080375),(434,125357210992681),(449,1148557008703840308),(454,103366442246196),(455,990895282786115731),(460,572025878663061551),(463,1148524020133584948),(465,69827377635407),(466,69827377619015),(477,8522967770889374326806),(480,8522967780235223162905),(485,85767678763029),(522,9408708777329153187864),(533,572025877991931983),(546,15436906723),(566,140203236368577),(568,15436906537),(569,8522967767039405907993),(580,9408947485158948462749),(583,172884213794315999365151217887529065201710),(588,138553901154345),(593,4095636594410358423596),(643,38387896237737305700835372),(660,139101174227101),(664,103912372674668),(672,86867257516055),(688,572025877991768095),(700,1823994134176776196),(703,3285261),(706,3350817),(707,126459139588160),(711,252559716987521837668862312452),(716,1819512527466643500),(717,1842030525603495980),(719,3285297),(720,454893802491289620),(728,572017630178107414),(735,69826370822199),(752,9445714862620055420952),(763,100615985537171),(819,454892702778163205),(820,16948995716527066676862577939511820292),(831,819740900598399001),(833,819742000110026777),(848,1491011),(872,572025875844210733),(895,7121298997547969659037),(906,69827377741886),(909,51682885394454),(912,391851654649405462),(921,8523251547150365376678),(928,4686035998007800373303),(929,15301664864),(930,30240126828564),(941,125357211312192),(944,864791190523265049),(958,563017030140600349),(969,69827377725500),(991,30240126844950),(999,9224480056518695641235),(1013,69824827285535),(1055,936845490053587077),(1056,1153061709118496958),(1061,8389484636),(1070,8523702366),(1074,2576128491667288936085707345477676),(1080,247725469846462489),(1089,15301525545),(1099,90166799401046),(1112,1148547662855405744),(1122,423386198426460181),(1129,69827377856572),(1138,69825498636355),(1144,15504023716),(1146,571987392802840601),(1149,32989040254996),(1151,7121289990348714901663),(1172,140203236311206),(1181,391858251249369095),(1183,391847256133115929),(1185,572004986935042073),(1186,572025879535558743),(1196,423386197420032007),(1198,572010485164728400),(1202,436896996973273119),(1210,4095641094161963606038),(1254,454899300049502253),(1282,15503843494),(1290,15301607465),(1294,15301156888),(1297,139653278580777),(1314,15436906520),(1320,125356539822121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2726678 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x3bc20c84890ca5 0x1b42c7803307d2 0x23c04587bf0d86 0x2cc49f80690122) (w 0x144c36d81a302ca 0x1bb409a81430e22 0x7c09a8021003a 0x87c0998072803b)) (q (w 0x23c200fc2530d42 0x16843a286e5025e 0x8429483ca8043 0x23d432481850d6e) (w 0x614374801d003e 0x61407f401f826a 0x1b8a00fc01f026a 0x4d40c2801f0242))) (q (q (w 0xf2c00b80c6803f 0x1ba436380210122 0x5e0c286ef024e 0x142400b80670d49) (w 0x7400f81850dde 0x1d400e4017826a 0x143724017802e 0x76008801708ea)) (q (w 0x7400b845b021d 0x14c06a80fc802f 0x30418185f70dfe 0x6f441f8002803b) (w 0xa43df401f8436 0x3c401180a7015e 0x225a010c8fb019a 0xcd437480210cce)))) (q (q (q (w 0x146c015821f03b6 0x863a2812f002e 0x1a9400ec0bd0039 0x84324862d0d6e) (w 0x32010c01701f2 0x1adc2f680550202 0x3e408f862d0c92 0x42c00b80210112)) (q (w 0xae07880b08043 0x16621083a51189 0x16403e812b0035 0x251438a81a70056) (w 0x42c06884210732 0x146c01088e5028a 0x4f400dc121002e 0x21c01280228043))) (q (q (w 0x96002808c8047 0x4e2010c1210041 0x2564211843b1096 0x22c3df81e10b1e) (w 0x6a449f80b30122 0x20a015c21f02ca 0x1aac38480c10ad2 0x3e431986bd0c9e)) (q (w 0x9431440598056 0x22033c6390172 0xc2c021806f08da 0x12a034c6b10d3e) (w 0x26436280070182 0x1a406f85f700a6 0x190c01286408097 0xac033804b0caa))))) (q (q (q (q (w 0x6c010805901f2 0x6e090810b002e 0x193431883cf003d 0x7e35d80450be2) (w 0x3e408f8475000a 0xae38d80148043 0x42c00d8021002d 0x86371801b8242)) (q (w 0x1ae437d80250d4d 0x2f404e40258de6 0x17c35c864b0d4e 0x960b2802502ca) (w 0x24246853104a1 0x18bc0188a050de2 0xe1c2a586f30c96 0x3a43df886502b2))) (q (q (w 0x2cc36882eb05e2 0x22412981a9127e 0x26012808f0122 0x192c317801d0d4d) (w 0x1ac092401d8d72 0x167c2c2805703f6 0x101c2e085c50afe 0x14dc04a838b0742)) (q (w 0xfa413b81230046 0x24ec01983ef09be 0x163c014802d0272 0x2cc00487bf03c2) (w 0x7410f81a9127e 0x94048808f0116 0x26010801b002e 0x2400ec45b020d)))) (q (q (q (w 0x2600d86f50036 0x17542bc835105e5 0x9dc2cd8599074a 0xbd442e81b10056) (w 0x138c19983d505da 0x146c4a18561085a 0xcc0544023815a 0x19a40b24025815a)) (q (w 0x1416340298352 0xc142b480c1064a 0x1bec31786a7017a 0x74014402b8d72) (w 0x21c400a82ef004a 0x8c015821f127e 0x2401080ad0206 0x392004c01b002e))) (q (q (w 0x10ac28340158212 0x4ec11b886509c6 0x1b2c0bc82df002a 0x1fc28d831d00f2) (w 0xa943c988d30716 0x10c0068076802b 0x1bec08a862f0222 0x5c00d8009002a)) (q (w 0x26010801b003a 0x22006c0051429 0x1406e401588f2 0x7600484790037) (w 0x1bc407c811f003d 0x5c00e8005002a 0x54085800c802b 0x3630780098012)))))) (q (q (q (q (q (w 0x150200ac0090c21 0x1c41fe829b071e 0xe8c009895d0006 0xd7c01e84a30af2) (w 0x2dc36883bb12b2 0x2940a08607043e 0xe644a28553094e 0x54210877d0bfa)) (q (w 0x116c30b860b0a36 0x2400681850c36 0x23404c834a8027 0x560048611000a) (w 0x185c30489cd0001 0x1782000c21f0012 0x105423688410a56 0x181c0008569017a))) (q (q (w 0x18740988611002a 0x116c0c2861b0026 0xda000c009001a 0x2400086150012) (w 0x1822000c0090226 0x26c0f440098e82 0x30c020400d81ee 0x6407040138002)) (q (w 0x5605982530d42 0x52006c0010019 0x40ef4015828a 0x6600081e8802f) (w 0x91a00ec0010455 0x4050401f8002 0x8e000809a8043 0x3da012c0010145)))) (q (q (q (w 0x412640298002 0xb600082268057 0xb02018c0010451 0x416540338002) (w 0x10600081fc807b 0x18a022c00105a9 0x417d404b8002 0x166000830080af)) (q (w 0x25a02fc0010635 0x41c640638002 0x1a6000839e80cf 0x74a035c0010259) (w 0x4024406d8002 0x9e00080268093 0xa32037c0010109 0x41c140718002))) (q (q (w 0x1d6000829080e7 0x33a03bc0010185 0x401740798002 0x1f600080d2805f) (w 0x3a03fc0010125 0x407a400f8002 0x1ee000807a8107 0x6d2000c0010015)) (q (w 0x2ac324400b8062 0x48430740858d4a 0xa043c6e30d6e 0x62011c023004a) (w 0x66015802500f2 0x132044c07111fd 0x1e400f404d80ee 0x19c0368003003f))))) (q (q (q (q (w 0x13c06b804c80db 0x1fc05e80888117 0x9400f40898026 0x22c0da401f8006) (w 0x8400e803100fe 0x18c00980790006 0x4e015807700e2 0x7a00ec0770111)) (q (w 0x36c026401f80ce 0x740bd4025809e 0x1b8c12980851106 0xc600280870c1e) (w 0x21c018806f0d49 0x136002875a8063 0x13e30d80110061 0x204007800b00ad))) (q (q (w 0xc4004804e8017 0x3e09081488013 0x260188009002a 0xb403e803b04d9) (w 0x185430380df0a2e 0xde004804f006e 0xee22d8011021d 0x1f401d80390269)) (q (w 0xc4004842100ca 0x11406482b88073 0x45c314802100ae 0x14cc015804d0d7a) (w 0x484002807d005a 0x15b401b80090ec2 0x262a580390a66 0x181a007c00f009d)))) (q (q (q (w 0xd94018802f0e82 0x3e002800f0012 0x24007812106c9 0x1240134009800a) (w 0x4424c400f80ee 0x41421080b30776 0x9c0378064804f 0x3e0188009001e)) (q (w 0x10404080550231 0x4c522802500da 0xc400a800500ee 0x181a013c009001e) (w 0x1bc33f403780de 0x2401380370026 0x540028a1d0027 0x2942007c00f0062))) (q (q (w 0x3c009800500de 0x51c01840098012 0x25d4030400f8012 0x2cc17285b10e42) (w 0x2435c86110de2 0x1ae2009c0050062 0x4c3538009005e 0x1d0a009c009001e)) (q (w 0x123a00ac0050012 0x1bc43c988d3080a 0xc400486f50d96 0x9400f4027800a) (w 0x16fc17880270536 0x1bcc1e084730776 0x1dc00e862f002a 0x192c00780b30026))))))) (q (q (q (q (w 0x2401886110fd6 0x1400486f108f2 0x3c03786a6801f 0x7a004c0130012) (w 0x6c098400f80f6 0x12c3e7401388ea 0xc5405a40158006 0x6e28a807d005a)) (q (w 0x145401580230029 0x1fc01f8032802b 0x9c41368035061e 0x6402b801501da) (w 0x145403e802d0056 0x2430e40158036 0x6c00481528037 0x2814062805e8037))) (q (q (w 0xf4041401d9252 0xf6400e80e701b2 0x7e08680210052 0x1ac06581d71161) (w 0x1e41a282bd00ea 0x43400f80530006 0x7e00280210056 0x444b285ff0086)) (q (w 0x4c2fe86110c2a 0x8600986148023 0xf6400680eb0039 0xac005810d008e) (w 0x44010800b8012 0x46c30840118bfa 0x6c30786070022 0x1cc00f800a8023)))) (q (q (q (w 0x1924316800b8086 0x4c373811b0212 0x7600d80110dc6 0x17200fc1210de5) (w 0x8605980510832 0x1a0c353401f803e 0x7c35580fb0016 0x4400d801d0026)) (q (w 0xd401f400b805e 0xac00680170006 0x16a001c07d005a 0x1dc006805300ee) (w 0x2c36280070056 0x842c340078012 0x1c005869f0c12 0x1dc02c400d800a))) (q (q (w 0x2c003813d001a 0x1fc001400b8012 0x37c3998271061e 0x1f401680190a2a) (w 0x54034800e8007 0x1f428a8003088a 0xe00280070016 0x1400180091445)) (q (w 0x4c423c8002800f 0x220c01084708013 0xc52880050006 0x1e0048007000a) (w 0x1bc1b281210011 0x40028003000e 0x3000e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h52 h58 h59 h60 h64 h81 h100 h106 h108 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u107 := (R u108 (R u106 (R u100 Z2251 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2260 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2263 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2264 100) 106) 108)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2726678 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1214,Z2343,(R Z3920 u76 76)⟩,⟨(R u65 Z443 65),(R (R Z1444 u76 76) u124 124),(R u37 (R u21 Z2720 21) 37),Z4028⟩,⟨Z776,Z1584,(R u121 Z2943 121),Z4146⟩,⟨Z989,(R u101 Z1898 101),Z3412,Z989⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1242 57),Z2388,Z3941⟩,⟨(R u106 Z504 106),Z1511,Z2797,Z4051⟩,⟨(R u16 Z796 16),Z1650,(R u57 Z3117 57),(R u16 Z796 16)⟩,⟨(R Z1041 u116 116),(R u37 Z1960 37),Z3598,(R Z1041 u116 116)⟩⟩,⟨⟨(R u65 Z130 65),Z1328,Z2488,Z3965⟩,⟨Z550,Z1537,Z2852,Z4074⟩,⟨Z922,(R u100 Z1750 100),Z3206,Z922⟩,⟨(R u21 Z1083 21),(R (R Z2034 u36 36) u56 56),Z3746,(R u21 Z1083 21)⟩⟩,⟨⟨(R Z298 u69 69),Z1373,(R u52 Z2604 52),(R Z3997 u107 107)⟩,⟨Z714,Z1558,(R u57 Z2925 57),Z4102⟩,⟨Z954,(R u100 Z1848 100),Z3262,Z954⟩,⟨(R u21 Z1140 21),(R u106 Z2168 106),Z3897,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u120 Z1218 120),(R u106 Z2361 106),(R Z3925 u76 76)⟩,⟨Z459,(R u21 Z1449 21),(R u101 (R u85 Z2746 85) 101),Z4034⟩,⟨(R u16 Z783 16),Z1588,(R u121 (R u106 Z2978 106) 121),Z4153⟩,⟨Z1016,(R u37 Z1908 37),Z3495,Z1016⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1268 121),Z2394,Z3946⟩,⟨Z516,Z1516,Z2823,Z4057⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1656 u80 80),(R u121 Z3138 121),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1049 21),(R u37 Z1972 37),Z3611,(R u21 Z1049 21)⟩⟩,⟨⟨Z155,Z1336,(R u52 Z2554 52),(R Z3971 u107 107)⟩,⟨(R u16 Z570 16),Z1541,(R u120 Z2889 120),(R Z4084 u107 107)⟩,⟨Z926,(R u106 Z1755 106),Z3210,Z926⟩,⟨(R u85 Z1105 85),(R u120 (R u100 Z2049 100) 120),Z3810,(R u85 Z1105 85)⟩⟩,⟨⟨Z346,Z1387,(R Z2641 u116 116),Z4006⟩,⟨(R Z721 u80 80),Z1563,(R u121 Z2931 121),(R Z4127 u107 107)⟩,⟨Z967,(R u108 (R u100 Z1855 100) 108),(R u120 Z3299 120),Z967⟩,⟨(R u21 Z1144 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3903,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u120 Z1223 120),(R u106 Z2373 106),(R (R Z3931 u76 76) u112 112)⟩,⟨Z473,(R u85 Z1482 85),(R Z2776 u56 56),(R Z4040 u107 107)⟩,⟨(R u16 Z787 16),Z1595,(R u121 (R u106 Z2982 106) 121),Z4167⟩,⟨Z1026,(R u101 Z1936 101),Z3517,Z1026⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1280 121),Z2428,Z3953⟩,⟨Z521,Z1521,(R u120 Z2837 120),Z4064⟩,⟨Z894,(R u37 (R u1 Z1672 1) 37),Z3155,Z894⟩,⟨(R u85 Z1062 85),(R u101 Z1988 101),Z3651,(R u85 Z1062 85)⟩⟩,⟨⟨(R u100 Z180 100),Z1340,(R Z2589 u116 116),Z3975⟩,⟨Z647,Z1545,(R u120 Z2901 120),Z4088⟩,⟨(R Z930 u81 81),Z1785,(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z930 u81 81)⟩,⟨(R u85 Z1109 85),Z2064,Z3821,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z403 u80 80),Z1391,(R Z2645 u116 116),Z4018⟩,⟨Z761,Z1571,(R u121 Z2935 121),(R Z4133 u112 112)⟩,⟨Z971,(R u37 Z1875 37),Z3318,Z971⟩,⟨(R u85 Z1159 85),(R Z2299 u173 173),Z3910,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u120 Z1227 120),Z2382,(R Z3935 u76 76)⟩,⟨(R u106 Z492 106),Z1496,(R u120 Z2793 120),Z4044⟩,⟨(R u16 Z792 16),Z1599,Z3105,(R u16 Z792 16)⟩,⟨(R Z1037 u116 116),(R u101 Z1941 101),Z3524,(R Z1037 u116 116)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2433 u107 107) u112 112),Z3960⟩,⟨Z529,Z1530,(R u120 Z2841 120),(R Z4070 u112 112)⟩,⟨Z903,(R u101 (R u65 Z1698 65) 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z903⟩,⟨(R u21 Z1077 21),(R u101 Z1998 101),Z3668,(R u21 Z1077 21)⟩⟩,⟨⟨Z284,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2593 u116 116),Z3983⟩,⟨(R u16 Z687 16),Z1552,(R u120 Z2909 120),Z4093⟩,⟨Z936,(R u100 Z1801 100),Z3258,Z936⟩,⟨Z1129,(R u121 (R u106 Z2100 106) 121),Z3866,Z1129⟩⟩,⟨⟨(R u1 Z415 1),Z1422,(R u60 (R u52 Z2662 52) 60),(R Z4024 u107 107)⟩,⟨(R Z772 u80 80),Z1577,(R u121 Z2939 121),(R Z4139 u112 112)⟩,⟨Z982,(R u101 Z1892 101),Z3325,Z982⟩,⟨Z1180,(R u101 Z2317 101),Z3916,Z1180⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z1215 120),Z2345,(R Z3922 u76 76)⟩,⟨(R u65 Z446 65),(R (R Z1445 u76 76) u124 124),(R u101 (R u85 Z2736 85) 101),Z4029⟩,⟨(R u16 Z778 16),Z1585,(R u121 Z2944 121),Z4147⟩,⟨Z990,(R u101 Z1901 101),Z3424,Z990⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1245 57),Z2389,Z3943⟩,⟨(R u106 Z505 106),Z1512,Z2799,Z4052⟩,⟨(R u16 Z797 16),(R Z1653 u80 80),(R u57 Z3118 57),(R u16 Z797 16)⟩,⟨(R u21 Z1044 21),(R u37 Z1961 37),Z3606,(R u21 Z1044 21)⟩⟩,⟨⟨Z139,Z1331,(R u121 Z2516 121),Z3966⟩,⟨Z555,Z1538,Z2858,Z4077⟩,⟨Z923,(R u106 (R u100 Z1752 100) 106),Z3207,Z923⟩,⟨(R u21 Z1085 21),(R u120 (R u100 Z2043 100) 120),Z3747,(R u21 Z1085 21)⟩⟩,⟨⟨Z331,Z1375,Z2613,(R Z3999 u112 112)⟩,⟨(R Z718 u80 80),Z1559,(R u57 Z2928 57),(R (R Z4124 u107 107) u112 112)⟩,⟨Z956,(R u108 (R u100 Z1849 100) 108),Z3263,Z956⟩,⟨(R u21 Z1141 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3900,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1219,(R u106 Z2362 106),(R Z3926 u76 76)⟩,⟨Z462,(R u85 Z1475 85),Z2753,Z4035⟩,⟨(R u16 Z784 16),Z1589,(R u121 Z2979 121),Z4158⟩,⟨Z1017,(R u37 Z1913 37),Z3500,Z1017⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1271 121),Z2399,Z3948⟩,⟨Z518,Z1518,Z2824,Z4058⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1657 u80 80),(R u121 Z3143 121),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1053 21),(R u101 Z1985 101),Z3612,(R u21 Z1053 21)⟩⟩,⟨⟨Z158,Z1337,Z2574,(R Z3972 u112 112)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1542,(R u120 Z2894 120),(R Z4085 u112 112)⟩,⟨Z927,(R u106 Z1758 106),Z3211,Z927⟩,⟨(R u85 Z1106 85),(R u100 Z2050 100),Z3811,(R u85 Z1106 85)⟩⟩,⟨⟨(R Z376 u136 136),Z1388,(R Z2642 u116 116),Z4013⟩,⟨(R Z723 u80 80),Z1566,(R u121 Z2932 121),(R Z4128 u107 107)⟩,⟨Z968,(R u108 (R u100 Z1859 100) 108),(R u120 Z3305 120),Z968⟩,⟨(R Z1154 u151 151),Z2276,Z3905,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z1224 120),(R u106 Z2374 106),(R Z3932 u76 76)⟩,⟨Z476,(R u85 Z1488 85),(R u120 Z2790 120),(R Z4041 u112 112)⟩,⟨(R u16 Z788 16),Z1596,(R u121 Z3036 121),(R u16 Z788 16)⟩,⟨Z1027,(R u101 Z1937 101),Z3519,Z1027⟩⟩,⟨⟨(R u1 Z104 1),Z1288,(R (R Z2429 u107 107) u112 112),Z3954⟩,⟨Z522,Z1524,(R u120 Z2838 120),Z4065⟩,⟨Z897,(R u37 (R u1 Z1677 1) 37),Z3158,Z897⟩,⟨(R u85 Z1064 85),(R u101 Z1995 101),Z3661,(R u85 Z1064 85)⟩⟩,⟨⟨(R u100 Z183 100),Z1341,(R Z2590 u116 116),Z3979⟩,⟨Z648,Z1546,(R u120 (R Z2906 u116 116) 120),Z4089⟩,⟨(R Z931 u81 81),(R Z1788 u36 36),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z931 u81 81)⟩,⟨(R u85 Z1110 85),(R u57 Z2076 57),Z3823,(R u85 Z1110 85)⟩⟩,⟨⟨(R Z404 u80 80),Z1392,Z2646,Z4019⟩,⟨Z764,Z1572,(R u121 Z2936 121),(R Z4134 u112 112)⟩,⟨Z972,(R u37 Z1879 37),Z3319,Z972⟩,⟨(R u85 Z1166 85),(R u101 Z2304 101),Z3911,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u120 Z1228 120),Z2383,(R Z3938 u76 76)⟩,⟨(R u106 Z495 106),Z1500,(R u120 Z2794 120),Z4048⟩,⟨(R u16 Z793 16),Z1603,(R u57 Z3106 57),(R u16 Z793 16)⟩,⟨(R Z1038 u116 116),Z1957,Z3525,(R Z1038 u116 116)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u16 Z2439 16),Z3961⟩,⟨Z531,Z1532,(R u120 Z2842 120),Z4071⟩,⟨Z906,(R u101 (R u65 Z1703 65) 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z906⟩,⟨(R u21 Z1078 21),(R u101 Z1999 101),Z3670,(R u21 Z1078 21)⟩⟩,⟨⟨Z287,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2594,Z3985⟩,⟨Z702,Z1553,(R u120 (R Z2910 u116 116) 120),Z4099⟩,⟨Z941,(R Z1817 u107 107),Z3259,Z941⟩,⟨(R u21 Z1130 21),(R u108 (R u106 Z2144 106) 108),Z3868,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z434 65),Z1425,(R u37 (R u21 Z2710 21) 37),(R Z4025 u112 112)⟩,⟨(R Z773 u80 80),Z1580,(R u121 Z2940 121),(R Z4140 u112 112)⟩,⟨(R Z983 u81 81),(R u101 Z1894 101),Z3327,(R Z983 u81 81)⟩,⟨(R Z1204 u56 56),Z2325,Z3917,(R Z1204 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1216,Z2349,(R Z3923 u76 76)⟩,⟨(R u65 Z447 65),(R (R Z1446 u76 76) u124 124),(R u101 (R u85 Z2742 85) 101),Z4032⟩,⟨(R u16 Z781 16),Z1586,(R u121 Z2945 121),Z4148⟩,⟨Z992,(R u101 (R Z1904 u69 69) 101),Z3475,Z992⟩⟩,⟨⟨Z87,(R u57 Z1248 57),Z2390,Z3944⟩,⟨Z512,Z1513,Z2804,(R Z4055 u107 107)⟩,⟨(R u16 Z801 16),Z1654,(R u121 Z3132 121),(R u16 Z801 16)⟩,⟨(R u21 Z1045 21),(R u37 Z1969 37),Z3608,(R u21 Z1045 21)⟩⟩,⟨⟨Z141,Z1334,(R Z2537 u81 81),Z3967⟩,⟨(R (R Z560 u76 76) u107 107),Z1539,(R u120 Z2887 120),Z4078⟩,⟨Z924,(R u106 (R u100 Z1753 100) 106),Z3208,Z924⟩,⟨(R u85 Z1103 85),(R u100 Z2044 100),Z3749,(R u85 Z1103 85)⟩⟩,⟨⟨Z334,Z1381,(R (R Z2620 u59 59) u179 179),Z4001⟩,⟨(R Z719 u80 80),Z1560,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4125 u107 107)⟩,⟨Z959,(R u100 Z1851 100),(R u120 Z3292 120),Z959⟩,⟨(R u21 Z1142 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3901,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u120 Z1221 120),Z2365,(R Z3927 u76 76)⟩,⟨Z465,(R u85 Z1478 85),Z2770,Z4036⟩,⟨(R u16 Z785 16),Z1591,(R u121 (R u106 Z2980 106) 121),Z4160⟩,⟨Z1018,(R u101 Z1933 101),Z3503,Z1018⟩⟩,⟨⟨(R u1 Z100 1),(R u121 Z1274 121),Z2401,(R Z3951 u107 107)⟩,⟨Z519,Z1519,Z2826,Z4059⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1658 u80 80),(R u121 Z3144 121),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1986 101),Z3613,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u100 Z174 100),Z1338,Z2586,Z3973⟩,⟨Z618,Z1543,(R u120 Z2899 120),(R Z4086 u112 112)⟩,⟨Z928,Z1765,Z3231,Z928⟩,⟨(R u85 Z1107 85),(R u120 Z2053 120),Z3816,(R u85 Z1107 85)⟩⟩,⟨⟨(R Z400 u80 80),Z1389,(R Z2643 u116 116),Z4015⟩,⟨Z724,Z1569,(R u121 Z2933 121),(R Z4131 u107 107)⟩,⟨Z969,(R u108 (R u100 Z1862 100) 108),(R (R Z3313 u112 112) u124 124),Z969⟩,⟨(R u85 Z1156 85),(R u37 Z2278 37),(R Z3908 u107 107),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1225,Z2375,(R Z3933 u76 76)⟩,⟨(R Z481 u42 42),(R u85 Z1490 85),(R u120 Z2791 120),Z4042⟩,⟨(R u16 Z789 16),Z1597,(R u121 Z3038 121),(R u16 Z789 16)⟩,⟨Z1029,(R u101 Z1939 101),Z3521,Z1029⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2430 u107 107) u112 112),Z3955⟩,⟨Z524,Z1527,(R u120 Z2839 120),Z4066⟩,⟨Z898,(R u37 (R u1 Z1678 1) 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z898⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1996 101),Z3663,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R u100 Z186 100),Z1353,(R Z2591 u116 116),Z3980⟩,⟨Z660,Z1549,(R u120 (R Z2907 u116 116) 120),Z4090⟩,⟨(R Z932 u81 81),(R u100 Z1797 100),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z932 u81 81)⟩,⟨(R u85 Z1111 85),(R u57 Z2080 57),Z3825,(R u85 Z1111 85)⟩⟩,⟨⟨(R Z405 u80 80),Z1393,(R u60 (R u52 Z2649 52) 60),Z4020⟩,⟨Z768,Z1573,(R u121 Z2937 121),(R Z4135 u112 112)⟩,⟨Z980,(R u37 (R Z1888 u5 5) 37),Z3321,Z980⟩,⟨(R u85 Z1168 85),(R u101 Z2310 101),Z3912,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1235,Z2385,(R Z3939 u76 76)⟩,⟨Z502,Z1501,(R u120 Z2795 120),Z4049⟩,⟨(R u16 Z794 16),Z1606,(R u57 Z3111 57),(R u16 Z794 16)⟩,⟨(R Z1039 u116 116),Z1958,Z3546,(R Z1039 u116 116)⟩⟩,⟨⟨(R u65 Z128 65),Z1322,(R u16 Z2444 16),Z3963⟩,⟨Z532,Z1533,Z2849,Z4072⟩,⟨Z920,(R u101 (R u65 Z1704 65) 101),Z3204,Z920⟩,⟨(R u21 Z1080 21),Z2009,Z3690,(R u21 Z1080 21)⟩⟩,⟨⟨Z288,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u52 Z2600 52),Z3987⟩,⟨Z705,Z1554,(R u120 (R Z2911 u116 116) 120),Z4100⟩,⟨Z944,(R u100 Z1845 100),Z3260,Z944⟩,⟨(R u21 Z1131 21),(R u108 (R u106 Z2147 106) 108),(R Z3895 u76 76),(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z437 65),Z1431,(R u37 (R u21 Z2716 21) 37),Z4026⟩,⟨(R Z774 u80 80),Z1582,(R u121 Z2941 121),Z4141⟩,⟨(R Z985 u81 81),(R u101 Z1895 101),Z3328,(R Z985 u81 81)⟩,⟨(R Z1206 u56 56),Z2329,(R Z3918 u76 76),(R Z1206 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z1217 120),(R Z2351 u42 42),(R Z3924 u76 76)⟩,⟨Z455,Z1447,(R u101 (R u85 Z2745 85) 101),Z4033⟩,⟨(R u16 Z782 16),Z1587,(R u121 Z2977 121),Z4152⟩,⟨(R (R Z1010 u28 28) u148 148),Z1905,Z3491,(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨Z88,(R u121 Z1265 121),Z2392,Z3945⟩,⟨Z515,Z1515,Z2806,(R Z4056 u112 112)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1655 u80 80),(R u121 Z3137 121),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1046 21),(R u37 Z1970 37),Z3610,(R u21 Z1046 21)⟩⟩,⟨⟨Z149,Z1335,Z2541,Z3968⟩,⟨(R u16 Z566 16),Z1540,(R u120 Z2888 120),(R Z4083 u107 107)⟩,⟨Z925,(R u100 Z1754 100),Z3209,Z925⟩,⟨(R u85 Z1104 85),(R u120 Z2047 120),Z3756,(R u85 Z1104 85)⟩⟩,⟨⟨Z335,Z1384,Z2639,Z4003⟩,⟨(R Z720 u80 80),Z1562,(R u121 Z2930 121),(R Z4126 u107 107)⟩,⟨Z962,(R u108 (R u100 Z1853 100) 108),Z3294,Z962⟩,⟨(R u21 Z1143 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3902,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1222,(R u106 Z2372 106),(R (R Z3930 u76 76) u107 107)⟩,⟨Z471,(R u85 Z1481 85),Z2771,Z4037⟩,⟨(R u16 Z786 16),Z1592,(R u121 Z2981 121),Z4161⟩,⟨Z1023,(R u101 Z1934 101),Z3505,Z1023⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1277 121),Z2424,(R Z3952 u112 112)⟩,⟨Z520,Z1520,(R Z2829 u56 56),Z4063⟩,⟨Z883,Z1659,(R u121 Z3150 121),Z883⟩,⟨(R u85 Z1060 85),(R u101 Z1987 101),Z3645,(R u85 Z1060 85)⟩⟩,⟨⟨(R u100 Z177 100),Z1339,(R Z2588 u116 116),Z3974⟩,⟨Z645,Z1544,(R u120 Z2900 120),Z4087⟩,⟨Z929,Z1782,(R (R (R Z3232 u59 59) u64 64) u191 191),Z929⟩,⟨(R u85 Z1108 85),(R u120 (R u100 Z2056 100) 120),Z3820,(R u85 Z1108 85)⟩⟩,⟨⟨(R Z401 u80 80),Z1390,(R Z2644 u116 116),Z4017⟩,⟨(R u16 Z734 16),Z1570,(R u121 Z2934 121),(R Z4132 u107 107)⟩,⟨Z970,(R (R u100 Z1867 100) u116 116),Z3317,Z970⟩,⟨(R u85 Z1157 85),(R u37 Z2281 37),(R Z3909 u112 112),(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1226 120),(R Z2379 u112 112),(R Z3934 u76 76)⟩,⟨Z491,(R u85 Z1493 85),(R u120 Z2792 120),Z4043⟩,⟨(R u16 Z790 16),Z1598,(R u121 Z3040 121),(R u16 Z790 16)⟩,⟨Z1036,(R u101 Z1940 101),Z3522,Z1036⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2431 u107 107) u112 112),Z3959⟩,⟨Z528,Z1529,(R u120 Z2840 120),(R Z4069 u107 107)⟩,⟨Z901,(R u101 (R u65 Z1692 65) 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z901⟩,⟨Z1076,(R u101 Z1997 101),Z3665,Z1076⟩⟩,⟨⟨(R Z272 u5 5),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2592,Z3981⟩,⟨(R Z670 u69 69),Z1550,(R u120 (R Z2908 u116 116) 120),Z4092⟩,⟨(R Z934 u81 81),(R u100 Z1798 100),Z3246,(R Z934 u81 81)⟩,⟨(R u85 Z1112 85),(R u121 (R u106 Z2096 106) 121),Z3854,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z408 1),Z1421,(R u60 (R u52 Z2656 52) 60),Z4021⟩,⟨(R Z771 u80 80),Z1574,(R u121 Z2938 121),(R Z4136 u112 112)⟩,⟨Z981,(R u101 Z1889 101),Z3322,Z981⟩,⟨(R u85 Z1170 85),(R u101 Z2311 101),Z3913,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u57 Z1239 57),Z2387,Z3940⟩,⟨(R u106 Z503 106),Z1507,Z2796,Z4050⟩,⟨(R u16 Z795 16),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z3112 57),(R u16 Z795 16)⟩,⟨(R Z1040 u116 116),(R u37 Z1959 37),Z3548,(R Z1040 u116 116)⟩⟩,⟨⟨(R u65 Z129 65),Z1326,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3964⟩,⟨Z533,Z1536,Z2850,Z4073⟩,⟨Z921,(R u106 (R u100 Z1749 100) 106),Z3205,Z921⟩,⟨(R u21 Z1081 21),Z2011,Z3742,(R u21 Z1081 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1369,(R u52 Z2601 52),Z3990⟩,⟨Z706,Z1557,(R u57 Z2924 57),Z4101⟩,⟨Z945,(R u108 (R u100 Z1846 100) 108),Z3261,Z945⟩,⟨(R u21 Z1133 21),(R u108 (R u106 Z2156 106) 108),Z3896,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1443 u76 76) u124 124),(R u37 (R u21 Z2719 21) 37),Z4027⟩,⟨(R Z775 u80 80),Z1583,(R u121 Z2942 121),Z4143⟩,⟨(R Z988 u81 81),(R u101 Z1896 101),Z3376,(R Z988 u81 81)⟩,⟨Z1213,Z2332,(R Z3919 u76 76),Z1213⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
