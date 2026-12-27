import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2507139 : Store4 := (node (node (node (node (node (lf 548869) (lf 132504104607919) (lf 53332555767885) (lf 3473785)) (node (lf 17043571204103) (lf 139100905971885) (lf 1908841) (lf 1925155)) (node (lf 85837127663781805736280084) (lf 12101532530700077023300) (lf 9445818464106941382832) (lf 14227955796)) (node (lf 10847144907794593103878) (lf 132505178579145) (lf 3490077) (lf 10847144907794593103878))) (node (node (lf 13221568645) (lf 33538661720085) (lf 123709890928797) (lf 98965710602256)) (node (lf 6493974569610265067656) (lf 141300197728433) (lf 16175145161) (lf 138549740404776)) (node (lf 10738720922) (lf 1695939) (lf 2056379) (lf 138553498501216)) (node (lf 97318121824393) (lf 14698602707) (lf 3522869) (lf 97318121824393))) (node (node (lf 13356032135) (lf 12953526441) (lf 1843297) (lf 105563585773596)) (node (lf 117108525670547) (lf 46734143692805) (lf 16175177933) (lf 117660629778496)) (node (lf 106113677910173) (lf 15906480325) (lf 17249034479) (lf 106113677910173)) (node (lf 11879686309) (lf 1761367) (lf 3195211) (lf 11879686309))) (node (node (lf 13490069641) (lf 35738221977629) (lf 9445746396616225063072) (lf 117658348077086)) (node (lf 118757994430600) (lf 56630687899719) (lf 16175194287) (lf 16107044931)) (node (lf 123708011454609) (lf 53331750412361) (lf 3187075) (lf 123708011454609)) (node (lf 11745419407) (lf 15101272265) (lf 3490145) (lf 11745419407)))) (node (node (node (lf 1597573) (lf 132503030833321) (lf 53332555702301) (lf 3219847)) (node (lf 113809185431687) (lf 35738356244511) (lf 66527500754985) (lf 98967321215016)) (node (lf 121506572181645) (lf 119311039013063) (lf 2056371) (lf 123159664394326)) (node (lf 15503532199) (lf 132505178579089) (lf 3424553) (lf 15503532199))) (node (node (lf 11074183301) (lf 1387141674136010772) (lf 121510330736797) (lf 116557896908816)) (node (lf 7674638256168252833928) (lf 1153027620096901280) (lf 1080992019110232232) (lf 109963242962996)) (node (lf 18144022470673) (lf 1679437) (lf 208915598770236) (lf 138553901154406)) (node (lf 8560118005452542083208) (lf 51132995510293) (lf 3440961) (lf 8560118005452542083208))) (node (node (lf 40134926016521) (lf 12953526441) (lf 12986944728738600452128) (lf 117658213859356)) (node (lf 12147925125) (lf 112713432342661) (lf 16980484301) (lf 131954281152576)) (node (lf 15100813471) (lf 8707854109071898083468) (lf 2097390) (lf 15100813471)) (node (lf 12684992677) (lf 118761685926086) (lf 3391829) (lf 12684992677))) (node (node (lf 9887797121271134789636) (lf 33538661785629) (lf 129757943185572) (lf 10604183582)) (node (lf 972878685320413320) (lf 127007486189767) (lf 1974385) (lf 16913031292)) (node (lf 29140078370853) (lf 62128917192781) (lf 3293443) (lf 29140078370853)) (node (lf 35737416622121) (lf 14832853203) (lf 3309933) (lf 35737416622121)))) (node (node (node (lf 106662426886276) (lf 132504104607913) (lf 123709890978005) (lf 3441021)) (node (lf 113810124955783) (lf 1581121) (lf 62129453998121) (lf 109962437656616)) (node (lf 8117414157133615890572) (lf 8560262138234951729288) (lf 137454121795762) (lf 131955757547606)) (node (lf 1035923583082487942) (lf 132506252353681) (lf 3162411) (lf 1035923583082487942))) (node (node (lf 1105927) (lf 12349489318) (lf 9298167940976811278492) (lf 9664552976)) (node (lf 1220629) (lf 565315) (lf 1958123) (lf 126455917625396)) (node (lf 53328528793617) (lf 5167947789) (lf 1711436585126035516) (lf 16912449643)) (node (lf 1532077) (lf 1531274456545656852) (lf 3547567) (lf 1532077))) (node (node (lf 11342520455) (lf 12550824091) (lf 141302345474265) (lf 10469965852)) (node (lf 1252017190627065862) (lf 14295867589) (lf 9298240007368015970476) (lf 14227767363)) (node (lf 10805813393) (lf 7449862223) (lf 17249050817) (lf 10805813393)) (node (lf 15906218125) (lf 119311441764553) (lf 3473751) (lf 15906218125))) (node (node (lf 95118293082253) (lf 106115557187741) (lf 1892455) (lf 12885426211)) (node (lf 120407060603027) (lf 127007083520135) (lf 13577312604388730732592) (lf 126457259802696)) (node (lf 11611218085) (lf 62128917192721) (lf 3514795) (lf 11611218085)) (node (lf 62126769446957) (lf 1126020867820241050) (lf 3441009) (lf 62126769446957)))) (node (node (node (lf 4630683653) (lf 1482931) (lf 121510733455517) (lf 3383707)) (node (lf 44533509398541) (lf 1441187619047702576) (lf 15638257833) (lf 126455112319016)) (node (lf 52231030448159) (lf 12175328519692063703106) (lf 25233924200) (lf 15033262176)) (node (lf 10920940892388331929636) (lf 8855446076609906966672) (lf 3326251) (lf 10920940892388331929636))) (node (node (lf 11208302727) (lf 1458342) (lf 53332690001999) (lf 86871887822876)) (node (lf 46732801122309) (lf 1728707) (lf 68727060930605) (lf 138550545711156)) (node (lf 53330676293661) (lf 14832771277) (lf 1153060609606910140) (lf 53330676293661)) (node (lf 1417261) (lf 990910679573217428) (lf 3457353) (lf 1417261))) (node (node (lf 11342520453) (lf 35738222026805) (lf 1013430876934635680) (lf 105563719991326)) (node (lf 12416458889) (lf 7822338331541218279556) (lf 16175194343) (lf 15033983072)) (node (lf 123708011454621) (lf 16040714439) (lf 141304224686273) (lf 123708011454621)) (node (lf 7449468943) (lf 14564384969) (lf 3375457) (lf 7449468943))) (node (node (lf 112711552966797) (lf 106115557138605) (lf 1071984270166999238) (lf 14227767331)) (node (lf 981886983818403986) (lf 7896134315035445444742) (lf 141303419314353) (lf 138551887888456)) (node (lf 12148056197) (lf 132506252353743) (lf 3457297) (lf 12148056197)) (node (lf 62126769446929) (lf 53332555816989) (lf 3252619) (lf 62126769446929))))) (node (node (node (node (lf 9518817198302440767492) (lf 132503030849681) (lf 68725987057749) (lf 3506553)) (node (lf 25840603766799) (lf 139100905906333) (lf 66528037642343) (lf 16107044899)) (node (lf 85837127663781805736280076) (lf 12101532526851584983048) (lf 9445818463007429755056) (lf 131955623329876)) (node (lf 11745435815) (lf 114912724066449) (lf 3522845) (lf 11745435815))) (node (node (lf 10000375941) (lf 169328817643556) (lf 139103322218701) (lf 105562780467216)) (node (lf 7674566190327676371080) (lf 141300197695649) (lf 16175145129) (lf 105565196386356)) (node (lf 10738720910) (lf 1794255) (lf 16846119099) (lf 15435915366)) (node (lf 101716168335497) (lf 14430134419) (lf 3277119) (lf 101716168335497))) (node (node (lf 1122313) (lf 1581241) (lf 1585320401457348688) (lf 10469531676)) (node (lf 10537312389) (lf 11953832472922519257092) (lf 16175177901) (lf 123158187999296)) (node (lf 123705863954589) (lf 13758931085) (lf 17181917422) (lf 123705863954589)) (node (lf 12685025453) (lf 1540282755446259734) (lf 3244363) (lf 12685025453))) (node (node (lf 13490266249) (lf 68723839311925) (lf 1892579) (lf 123155906297886)) (node (lf 118759605141652) (lf 47833655336967) (lf 16040911055) (lf 983107)) (node (lf 303139) (lf 62127843434569) (lf 3195139) (lf 303139)) (node (lf 16040452263) (lf 1008925627905638600) (lf 3514795) (lf 16040452263)))) (node (node (node (lf 1204359) (lf 106114751766673) (lf 68725987057693) (lf 3375485)) (node (lf 96217938927759) (lf 35738356146207) (lf 57731273269289) (lf 105564391079976)) (node (lf 6936696433977169445004) (lf 8560262142083443769540) (lf 1859795) (lf 126458199326806)) (node (lf 127004935774343) (lf 132506252353737) (lf 3457321) (lf 127004935774343))) (node (node (lf 13221666949) (lf 1387141674136010772) (lf 139103053717661) (lf 117657408552976)) (node (lf 1543675923) (lf 1153027620096835744) (lf 893035) (lf 116560312827956)) (node (lf 35736342749213) (lf 6241787981) (lf 208915598639164) (lf 16107044971)) (node (lf 8560118009301034107016) (lf 186923151433796) (lf 3473729) (lf 8560118009301034107016))) (node (node (lf 9731907719) (lf 4228358203) (lf 1585320401457250336) (lf 123155772080156)) (node (lf 14295408773) (lf 14295834821) (lf 16980484269) (lf 12885884992)) (node (lf 106113677910161) (lf 1695823) (lf 2048238) (lf 106113677910161)) (node (lf 11611185293) (lf 14497276102) (lf 3424597) (lf 11611185293))) (node (node (lf 86321394720901) (lf 68723570810925) (lf 127558517031076) (lf 138549069316126)) (node (lf 87421711769747) (lf 113812943986823) (lf 13577312605488510992464) (lf 116561655005256)) (node (lf 29139809902597) (lf 62128917192777) (lf 3326211) (lf 29139809902597)) (node (lf 62126769446959) (lf 16846135515) (lf 3342701) (lf 62126769446959)))) (node (node (node (lf 1409359877) (lf 132503030800529) (lf 139103322218715) (lf 3473789)) (node (lf 113811198828687) (lf 35738356260913) (lf 66527500509225) (lf 116559507521576)) (node (lf 1302559) (lf 8560262142083443769480) (lf 991335) (lf 14362280022)) (node (lf 1384489) (lf 8855446076609906966728) (lf 3244331) (lf 1384489))) (node (node (lf 4764803079) (lf 1507506) (lf 9298154428528259072156) (lf 131951059927056)) (node (lf 29139004465171) (lf 581699) (lf 2056427) (lf 12080472116)) (node (lf 53330676293663) (lf 7315628109) (lf 141304224653533) (lf 16107110512)) (node (lf 1925293) (lf 119311307530389) (lf 3178821) (lf 1925293))) (node (node (lf 13490004103) (lf 16845856923) (lf 141302345474257) (lf 138548935098396)) (node (lf 10805747849) (lf 117111747289221) (lf 1957999) (lf 14362001475)) (node (lf 12953329821) (lf 14027448519) (lf 17248952545) (lf 12953329821)) (node (lf 4228259887) (lf 14564384981) (lf 3490139) (lf 4228259887))) (node (node (lf 112710479126669) (lf 139101174472891) (lf 61029808136231) (lf 548899)) (node (lf 120409073885339) (lf 127008023109831) (lf 132507192074417) (lf 13422649416)) (node (lf 12148088997) (lf 123709085573321) (lf 3547567) (lf 12148088997)) (node (lf 35737416572945) (lf 1810525) (lf 3457393) (lf 35737416572945)))) (node (node (node (lf 9463472261) (lf 1532083) (lf 139103053766813) (lf 86871082516496)) (node (lf 82208726765350394861289480) (lf 1441187619047702560) (lf 132506789404873) (lf 11275165736)) (node (lf 52231030431771) (lf 1695949) (lf 2072827) (lf 15772418144)) (node (lf 10920940888539839889416) (lf 14430150867) (lf 3391797) (lf 10920940888539839889416))) (node (node (lf 13355786375) (lf 12953526453) (lf 53332690001951) (lf 10469269532)) (node (lf 10182981046450943836164) (lf 1859779) (lf 13429734148749316948012) (lf 12885450816)) (node (lf 53330676293649) (lf 15906513101) (lf 1153060609606779068) (lf 53330676293649)) (node (lf 4094042157) (lf 972894631594852500) (lf 3490121) (lf 4094042157))) (node (node (lf 13490004101) (lf 68723839311931) (lf 1153045214430691488) (lf 10603749406)) (node (lf 14564139169) (lf 1630279) (lf 132507192058063) (lf 15435874371)) (node (lf 12953329809) (lf 13893165199) (lf 141303419248833) (lf 12953329809)) (node (lf 11879702695) (lf 123709622493385) (lf 3408225) (lf 11879702695))) (node (node (lf 918828891648401540) (lf 106115557073053) (lf 1071984270166999206) (lf 14362001443)) (node (lf 981886983952621714) (lf 8486430125394151096454) (lf 9445818464107210014928) (lf 117661971955796)) (node (lf 810742502202318980) (lf 123709085573265) (lf 3522833) (lf 810742502202318980)) (node (lf 106114751783081) (lf 68725718605909) (lf 3408249) (lf 106114751783081))))) (node (node (node (node (lf 1106053) (lf 106114751766697) (lf 53332555767837) (lf 3539321)) (node (lf 43432789811215) (lf 9298023808194401697964) (lf 62129454243913) (lf 983075)) (node (lf 85837127663781805736230924) (lf 12101532530700077023240) (lf 2056419) (lf 14228062292)) (node (lf 127005338443943) (lf 132506252353741) (lf 3326245) (lf 127005338443943))) (node (node (lf 11074117765) (lf 169328817643540) (lf 123709890863261) (lf 9664225296)) (node (lf 7674638256168252850316) (lf 869298094524989600) (lf 15638012073) (lf 12080144436)) (node (lf 10671571086) (lf 1794243) (lf 2072701) (lf 131956831289446)) (node (lf 8560118009301034123428) (lf 14698569875) (lf 3350935) (lf 8560118009301034123428))) (node (node (lf 22541129293831) (lf 1515689) (lf 12986944728738600452128) (lf 109961632350236)) (node (lf 12147990677) (lf 117111747322053) (lf 139104396091597) (lf 126456722931776)) (node (lf 10805829777) (lf 14832738445) (lf 17181917422) (lf 10805829777)) (node (lf 11879686285) (lf 118761685926086) (lf 3293515) (lf 11879686285))) (node (node (lf 7379454313395251101828) (lf 68723839311917) (lf 15906414757) (lf 126454441230366)) (node (lf 118759605043336) (lf 56629748359175) (lf 16040911023) (lf 1597560)) (node (lf 319523) (lf 62128917192783) (lf 3227907) (lf 319523)) (node (lf 16040452239) (lf 6376104027) (lf 3539297) (lf 16040452239)))) (node (node (node (lf 1597575) (lf 132504104607917) (lf 68725718556749) (lf 3391869)) (node (lf 113810124972175) (lf 1432179870104240174) (lf 66528037642313) (lf 11274838056)) (node (lf 8117288054694580748428) (lf 7969930299079227113608) (lf 1859763) (lf 14362173526)) (node (lf 15503581351) (lf 123709085524113) (lf 3506473) (lf 15503581351))) (node (node (lf 13221798021) (lf 846777897163571364) (lf 139103053652125) (lf 123154966773776)) (node (lf 14161240211) (lf 1153027619828400288) (lf 909419) (lf 117659824472116)) (node (lf 53328528793629) (lf 7315529805) (lf 1711436585126035516) (lf 983147)) (node (lf 10994736881380318609442) (lf 186923151433748) (lf 3506497) (lf 10994736881380318609442))) (node (node (lf 92918464454791) (lf 4228341787) (lf 1585320401323032608) (lf 126454307012636)) (node (lf 14295670933) (lf 117111478853765) (lf 15906480301) (lf 138551351017536)) (node (lf 123705863954577) (lf 6376005711) (lf 17249050865) (lf 123705863954577)) (node (lf 15906218149) (lf 14430126278) (lf 3490133) (lf 15906218149))) (node (node (lf 95117487743109) (lf 68723570810909) (lf 129757540286628) (lf 11274616867)) (node (lf 102815008792731) (lf 127008023060679) (lf 13577312605488510992432) (lf 117661166649416)) (node (lf 10773132750418740527108) (lf 53331750363153) (lf 3350935) (lf 10773132750418740527108)) (node (lf 35737416605737) (lf 14832853147) (lf 3285391) (lf 35737416605737)))) (node (node (node (lf 2483101701) (lf 8855301943827497320616) (lf 123709890977949) (lf 3506557)) (node (lf 927837190414786694) (lf 35738356260897) (lf 16175145191) (lf 117659019165736)) (node (lf 34636831121435) (lf 8560262142083443753096) (lf 991319) (lf 138552827412566)) (node (lf 26940786647049) (lf 8265082710607389065360) (lf 3260715) (lf 26940786647049))) (node (node (lf 4765048839) (lf 12349489318) (lf 53332690034775) (lf 9664659472)) (node (lf 46732801122323) (lf 1614019) (lf 1941613) (lf 131953475846196)) (node (lf 35736342732817) (lf 7315496973) (lf 141304224653501) (lf 138554572243056)) (node (lf 1532079) (lf 119311307415701) (lf 3375433) (lf 1532079))) (node (node (lf 9731907717) (lf 1126003273486450842) (lf 141302345441489) (lf 92369580261406)) (node (lf 12416458901) (lf 13758931077) (lf 62129856897103) (lf 14362894422)) (node (lf 15100813469) (lf 16040730831) (lf 17248952513) (lf 15100813469)) (node (lf 4228243495) (lf 123709622509769) (lf 3211615) (lf 4228243495))) (node (node (lf 112710479093893) (lf 139100906021045) (lf 128108608413863) (lf 1597475)) (node (lf 120409073901723) (lf 127007486173319) (lf 141303419363537) (lf 131954818023496)) (node (lf 11342749829) (lf 132505178595529) (lf 3178765) (lf 11342749829)) (node (lf 62126769446953) (lf 53332555817045) (lf 3482023) (lf 62126769446953)))) (node (node (node (lf 10000343173) (lf 1466515) (lf 123709890928845) (lf 9663963152)) (node (lf 82209907429036952849072136) (lf 1441187619047604256) (lf 132506789404841) (lf 131952670539816)) (node (lf 87971601793166) (lf 1679555) (lf 16980599003) (lf 131956428636256)) (node (lf 10920940892388331929608) (lf 14698586323) (lf 3424565) (lf 10920940892388331929608))) (node (node (lf 11208351879) (lf 12416622761) (lf 53332689936415) (lf 92369446043676)) (node (lf 10537312403) (lf 1613893) (lf 13429788191944845393964) (lf 109964048269376)) (node (lf 10805829789) (lf 14027432077) (lf 1139548160517701820) (lf 10805829789)) (node (lf 7315267629) (lf 990909030104334484) (lf 3539273) (lf 7315267629))) (node (node (lf 110512261111941) (lf 68723570860085) (lf 1153045214430625952) (lf 109961766567966)) (node (lf 14564139145) (lf 47834058006599) (lf 132507192058031) (lf 876611)) (node (lf 15100813457) (lf 16040714383) (lf 1157563658807279808) (lf 15100813457)) (node (lf 11879702671) (lf 15101272277) (lf 3440993) (lf 11879702671))) (node (node (lf 918828892453707908) (lf 139101174472877) (lf 1044962122311188646) (lf 15033172003)) (node (lf 1286173) (lf 8486466157489704943750) (lf 9445818464107210014896) (lf 123159530176596)) (node (lf 1368103) (lf 132505178595473) (lf 3178773) (lf 1368103)) (node (lf 132503030849705) (lf 51133398294557) (lf 3424633) (lf 132503030849705))))) (node (node (node (node (lf 1204357) (lf 97318390276241) (lf 68725987057741) (lf 3187075)) (node (lf 87420906365063) (lf 9298010295745849426076) (lf 66527500755017) (lf 16912449571)) (node (lf 88521223397525) (lf 12101532530700077006856) (lf 2056403) (lf 138552693194836)) (node (lf 11342766215) (lf 123709085556881) (lf 3227943) (lf 11342766215))) (node (node (lf 13221601413) (lf 169328347742228) (lf 139103053717709) (lf 109960827043856)) (node (lf 7674638256168252850312) (lf 1153027620096901296) (lf 132506789159081) (lf 13087703092)) (node (lf 1318945) (lf 1053962173398220994) (lf 208915598770268) (lf 15436021862)) (node (lf 8560081976655523119240) (lf 1744981) (lf 3408193) (lf 8560081976655523119240))) (node (node (lf 40134925950983) (lf 106115288703145) (lf 1585320401457348640) (lf 116558702215196)) (node (lf 14295474325) (lf 13758963909) (lf 132507057627309) (lf 12885778496)) (node (lf 12953329823) (lf 15906480269) (lf 2097402) (lf 12953329823)) (node (lf 15906250925) (lf 14497276114) (lf 3342667) (lf 15906250925))) (node (node (lf 9887797121270329483268) (lf 68723839311901) (lf 129757943185604) (lf 131951999451166)) (node (lf 118759605141640) (lf 118211393167559) (lf 8855513644349823500462) (lf 16912449603)) (node (lf 1351717) (lf 53331750395977) (lf 3252619) (lf 1351717)) (node (lf 1450033) (lf 1558297154291458074) (lf 3178861) (lf 1450033)))) (node (node (node (lf 1597587) (lf 132503030833297) (lf 68725718556701) (lf 3416479)) (node (lf 96217938911367) (lf 1432179320012783646) (lf 66528037642281) (lf 13087604776)) (node (lf 8117414157133615939732) (lf 8560226109437932765320) (lf 1728691) (lf 15772336214)) (node (lf 15503515783) (lf 132505178546321) (lf 3522857) (lf 15503515783))) (node (node (lf 7231862348606289805445) (lf 846777897163571348) (lf 9298167940976811344076) (lf 126453501706256)) (node (lf 945853788618653843) (lf 1597507) (lf 1941739) (lf 123157382692916)) (node (lf 35736342749201) (lf 7315497029) (lf 1711436585126035516) (lf 1925240)) (node (lf 1433773) (lf 186922681532436) (lf 3522881) (lf 1433773))) (node (node (lf 110510650499207) (lf 12685107355) (lf 123709890961617) (lf 131951865233436)) (node (lf 117108525670533) (lf 13490495621) (lf 139104127393965) (lf 13422362691)) (node (lf 123708011454623) (lf 7449747535) (lf 17249050849) (lf 123708011454623)) (node (lf 15906349229) (lf 123709622509781) (lf 3359063) (lf 15906349229))) (node (node (lf 112709673787525) (lf 106115557187765) (lf 129757942939812) (lf 12080021539)) (node (lf 120407194837147) (lf 118210990497927) (lf 13577312605488242360368) (lf 123158724870216)) (node (lf 95119098552453) (lf 62127843385361) (lf 3416479) (lf 95119098552453)) (node (lf 62125695672361) (lf 14698569883) (lf 3342703) (lf 62125695672361)))) (node (node (node (lf 4630618117) (lf 8855234388183685070992) (lf 139103053766869) (lf 3539325)) (node (lf 927837191354310790) (lf 35738356162593) (lf 15638257865) (lf 123156577386536)) (node (lf 34636831121431) (lf 630851) (lf 843863) (lf 126458870415456)) (node (lf 57727649128485) (lf 8855378520966094717072) (lf 3309867) (lf 57727649128485))) (node (node (lf 9597689991) (lf 1507494) (lf 53332690034719) (lf 138548129792016)) (node (lf 46732801187861) (lf 1630403) (lf 68727060930637) (lf 12080578612)) (node (lf 53328528777233) (lf 14027432133) (lf 1153060609606910172) (lf 16912449656)) (node (lf 128655344124076) (lf 990910679573217476) (lf 3424585) (lf 128655344124076))) (node (node (lf 92918464454789) (lf 1548349) (lf 1153045214430691536) (lf 98966650126366)) (node (lf 14564139157) (lf 14295801989) (lf 13503516619794991923246) (lf 15033172035)) (node (lf 123705863938193) (lf 14027448463) (lf 17248821441) (lf 123705863938193)) (node (lf 7449468967) (lf 15101272279) (lf 3318163) (lf 7449468967))) (node (node (lf 112711552835717) (lf 139100906021021) (lf 131407143297191) (lf 13422362659)) (node (lf 981886983952629915) (lf 127008023044231) (lf 141303419363505) (lf 13422755912)) (node (lf 11611185285) (lf 114912858284177) (lf 3293453) (lf 11611185285)) (node (lf 62125695639569) (lf 68725987057755) (lf 3506545) (lf 62125695639569)))) (node (node (node (lf 11074084997) (lf 1482805) (lf 139103322218709) (lf 92368640737296)) (node (lf 82209907429036952849055752) (lf 1441187618913386528) (lf 128108608430249) (lf 11275272232)) (node (lf 87971601793166) (lf 1794253) (lf 2056411) (lf 15033368672)) (node (lf 10920940892388331913224) (lf 14295916691) (lf 3506485) (lf 10920940892388331913224))) (node (node (lf 13355835527) (lf 1515701) (lf 12913153249393756520526) (lf 98966515908636)) (node (lf 14295408787) (lf 46734412161093) (lf 16980517101) (lf 116561118134336)) (node (lf 88521357631633) (lf 14832738501) (lf 1153060608667254972) (lf 88521357631633)) (node (lf 7315365933) (lf 990910679573102740) (lf 3162443) (lf 7315365933))) (node (node (lf 11342585993) (lf 35738221977645) (lf 1153045214162190496) (lf 116558836432926)) (node (lf 101165808386184) (lf 43435608825863) (lf 16175194319) (lf 1925187)) (node (lf 15101075617) (lf 1712209) (lf 3162371) (lf 15101075617)) (node (lf 16040468655) (lf 14564368585) (lf 3473761) (lf 16040468655))) (node (node (lf 1171471) (lf 139101174472861) (lf 1071983720075411622) (lf 15435874339)) (node (lf 51129237020685) (lf 1646665) (lf 8892402629997261095088) (lf 126458065109076)) (node (lf 56627600613383) (lf 123709085556937) (lf 3211543) (lf 56627600613383)) (node (lf 106114751783057) (lf 68725718605853) (lf 3449251) (lf 106114751783057))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ea39cc2190465 0x18642e7407b8686 0x18322dac5b50e77 0x1cfe2ed873d8c1e) (w 0x6860d181a10549 0x11ea0d1c1e50129 0x141c2a147418a1a 0x44412780fa8e87)) (q (w 0x141c1dc4745821a 0x1d2628d85368e8f 0x3e23a5c2e70795 0x1ae23a6c21d0436) (w 0x39a3a7c6b5097e 0xf7c3824751828e 0xf8437b47538dee 0x183c2d347558e3e))) (q (q (w 0x1b2c124869e8eaf 0x186630c85d88eb3 0x16723adc55708b5 0x1544365459d8bfe) (w 0x15123afc7370ebb 0x183c2e4476189b2 0x119a3b2c5db0ec7 0x18642e74767894a)) (q (w 0x18660c4847c8b9f 0x178c2f0476985da 0x112c3b6c5ad0ed7 0x1dc63ab859a8edf) (w 0xf22224c5db0891 0x17fc2e5477385da 0x1dd616283b68b97 0xf2a3bbc51b0a71)))) (q (q (q (w 0x54c31c477985de 0x3462bf80d08ef7 0x15fe31f80cd0c8d 0xefa3bec205036d) (w 0x4f408f42c5858a 0x15c62b885808eff 0xc642cb85d70b89 0xbbc0084581835a)) (q (w 0x1e0e0a382ac8f03 0x16660d6856d0b31 0x8da3c2c39b0771 0x8741194787830e) (w 0x31406386aa8f13 0x10ac1dc40c58afe 0x86610c822e8aff 0x8be11f82450d11))) (q (q (w 0x42307c60f0b35 0x131429f46e58dca 0x178c2cf478b885a 0x11323c7c5cd0f1b) (w 0x87400847918eca 0x1e560c182368f27 0xef23cbc771053d 0x178c2e647998a1e)) (q (w 0x1e0615b87808f37 0x1e76384815f0d81 0x1e7e0aa813d0cc5 0x16a43d0c5ff0bf9) (w 0x1e963b185fa8f47 0x8d23d3c15501c1 0x165c0d647a98a1e 0x1eae0a4845e8b2f))))) (q (q (q (q (w 0x62417887930469 0xe9407883f08f27 0xe962ce861081e3 0x18423d6c52b044a) (w 0xe9429547af8bfe 0xb123d9c22b0f63 0xb2c1dd42c58852 0x1dc63b882248f6b)) (q (w 0x39a3dbc06101c1 0xfcc29547b980c2 0x1ef619d84668f77 0x130427f47bf866e) (w 0x1f0e0ed82a48f83 0x88a3e2c7570c19 0x30c07447c7874a 0x1f26303859081d3))) (q (q (w 0x11aa3e5c771053d 0x1f242ba47cd8596 0x88a3e4c067035a 0x9b420587cf8f62) (w 0x1f4e0b384688fa3 0x17742dbc5ff0b6d 0x112c3ebc3050fab 0x1f6e28d85428fb3)) (q (w 0x119c23581cd09a1 0x71c0e681aa8fbb 0xa040db47df89a2 0x16262ff85888503) (w 0x14aa13ac2750501 0x14aa140c56f0c1a 0x183622685ff8e7e 0xfc23f0c2630445)))) (q (q (q (w 0x119a3f1c0ef0836 0x132423447e58992 0x9dc14181b68fcf 0x15ae2b6856a84ef) (w 0x15b62b785c90755 0x148c3f4c21b0a21 0x16cc16145238742 0xb0e18c85bf0ac2)) (q (w 0x14422d9c21b036d 0x2dc1d647eb8a3a 0xaf423547ed880a 0x1cfe39f844c8fdf) (w 0x1fc6223876d0535 0xc9a3f9c765088d 0x140427e8353098e 0x17fc22347f5856e))) (q (q (w 0x14040e384fa8fef 0x1fee29081b68ff3 0x98c14f87c50a51 0x1ffe25c85288ffb) (w 0x16342ddc5e30b75 0x20061b8844a8b1b 0x15962b385650005 0xa9a2b3c2630f59)) (q (w 0x3b4090480383b6 0x201e1978526900b 0x20260c685b30465 0x163a405c36d0c41) (w 0x6140db458f8ae6 0xdac2488304901b 0x15ce2b985a0901f 0xeb22d0c7d50899)))))) (q (q (q (q (q (w 0xc02408c56f0b92 0x164c0d6481386d6 0x170e2e183188b27 0x14c2137c26f036d) (w 0x17d42f948158f8a 0xfc240bc5df0be7 0x16e21f8c51f01de 0x1ac08845b98bea)) (q (w 0x206e265853c9033 0xeaa40ec4cb08d1 0x157c001481f8802 0x3ac090455f8ac2) (w 0x162e2fa858a8ac3 0x1fea410c405088d 0xa042d347fb8966 0x147c2a54823853e))) (q (q (w 0xa7c3ab85c8904b 0x1d5e1cd83c68b93 0x292413c2d708d5 0x166c112482980e2) (w 0x1e34112456f8ade 0xf0c2e7844a8b37 0x1e3616583b68b9f 0x304415c0eb015d)) (q (w 0x892416c39f043a 0x1cc1c9482f8b3e 0x20c60a880a1014e 0x173a419c76d0899) (w 0x16d440745cf86d6 0x28419e83928b6b 0x1e443f6433d814e 0x9b405b87ac8f23)))) (q (q (q (w 0x20de09987f6906b 0x94612982510a21 0xa12129c59b0b99 0x14842a5424f849e) (w 0x14460f08094850b 0x17842f185ad053d 0x7cc14f459b889a 0x9be13c826e8b5b)) (q (w 0x17361f9812708b9 0x20d22f0c35308b1 0xcec27e4839881e 0x78404b483b8a02) (w 0xaa40ff826e907b 0x103c1d6483f855a 0x210e04580a69083 0xaa40ef81c3042d))) (q (q (w 0xe841e24845855a 0x21261d183c8908f 0x212e138827b036d 0x11ea426c1cb0221) (w 0x143c119484f88c6 0x80442582a890a3 0xde422f4853855a 0x215e20a845a90ab)) (q (w 0x11fa074c05b01d1 0x74071485985b6 0x76c156485b81ce 0x17f63d785fc90bb) (w 0x1d5a3d7c0ed04a9 0x155c2a3485f879e 0x124c24486f090c3 0x14e625f853890c7))))) (q (q (q (q (w 0x48a432c03b08f9 0x3341dd4867811e 0x21ae1b7830690d3 0x21b615681df0a89) (w 0x11f22b5c56b0005 0xc1a437c463092a 0x80413748718092 0x8c642e823090e7)) (q (w 0xc4a42ec08b0245 0x134c2a5487585e2 0x7d40f9863290ef 0x16be2d885ae8c67) (w 0x151243cc1db046d 0x9cc0db487b8ff6 0x2dc420487d84fa 0x6bc0da82869083))) (q (q (w 0x21f40ef87da850f 0x21fe231847883bf 0xeea43cc8790559 0x7dc36448818042) (w 0x1e8c14e46238c46 0x151c27087fa9107 0x123c37a48858a92 0x21cc15448878926)) (q (w 0x14142364873855a 0x68e1ae81a29113 0x20f203dc02700f5 0xf4288483d807a) (w 0xbf615b82fc8a23 0xbea273c4b109cd 0xadc17c42fb856e 0xb6615a82d885f3)))) (q (q (q (w 0x13423a5c3d50e95 0x8ec39c44d1895e 0x223611f87389117 0x12ea25ec4ab0979) (w 0x5940c044bb8956 0x135e25684d68303 0x1de20b6c16302d9 0x6cc3fa488f87aa)) (q (w 0x12be25787de8367 0x77a3c9c2b70f25 0x15a400141df8542 0xe2b180028543) (w 0x6b22b1c5910359 0x16fc18c41ad8b2a 0x16462e083188ad3 0xc622cac5c50631))) (q (q (w 0x174c1f343198b8e 0x15e62fa857887cf 0x160a1f3c5e307cd 0x16c42bd45838b62) (w 0x158e30385628af7 0xa2b4c6070ad1 0x18242c840038c12 0x161e2fc85868b23)) (q (w 0x15da0d6c5ed0359 0x175c15045778bae 0x16562eb85948543 0x422c2c5a50b09) (w 0xae400843218642 0xad615a80108573 0x422d2c6750021 0xadc00842af855e))))))) (q (q (q (q (q (q (w 0xaee15d8010856f 0x4218ec31d0021 0x1a3c0084325864a 0x16fe37480108b63) (w 0x422e0c6d50021 0x1a9c00845c58db2 0x3e00783268023 0xc9a004c009064d)) (q (w 0x9043c3400d801a 0x171e4048236864f 0x24006800f0dc9 0x9843e545d38e5e) (w 0xe1427d45d7816e 0x1e8c14d44fb8982 0x127426c84fc8bc7 0x98c133863e89fb))) (q (q (w 0x1ea40c382b88bdb 0x136424e87408beb 0x130c0c287fa893b 0x136427e854508f6) (w 0x11ea0c2c4a308c6 0x128c23184d90312 0x77e0ef82ac89fb 0xaa22fcc7970445)) (q (w 0xdac18341df83be 0x182628d85468c0f 0x19d610581ff036d 0x1a3e1b283690631) (w 0xa7a353c437088d 0x12b427646d583ea 0x58c0cc46d98956 0xe843f146e982ca)))) (q (q (q (w 0x19d431a451d8a3a 0x17a425e472f8e5e 0xfd41d547418b2a 0x1e5e1fa86a68f0f) (w 0x1b943e5c0870245 0x1f8e2a886088fbf 0xf123fac2eb0619 0x109c3ba480985ce)) (q (w 0x22461b4844c8eeb 0x224e25585290e61 0xeaa44ac0b10771 0x153430448978562) (w 0x226e2a687da9133 0x8ec15382791109 0x12ac29342798aaa 0x5940b1819a913b))) (q (q (w 0x6ee0dd8530913f 0x1402450c25b0a55 0x154436448a389b2 0x155436648a58a9a) (w 0x1522453c8a50e6a 0xbb423c48a989b2 0x22b626c849b1157 0xa6a457c02d0569)) (q (w 0x6ea458c25b0512 0x13642ae41bb837a 0x1dca459c5470a96 0x180a45ac39b07a2) (w 0x1e8c28c48b78b76 0xdf405247a3853e 0x3c15b48b9811a 0x22f619685269177))))) (q (q (q (q (w 0x22fe0f481ed0b2d 0x137626e818d08f5 0x155413c820d1109 0x2400685c084f3) (w 0xc1a387c70f001e 0x168c14747d58faa 0xf342858478851f 0x230624d82ed09b2)) (q (w 0xf12461c5050a95 0xf32462c2ef0736 0x1f5c22648c78736 0x10b420d85d28faf) (w 0x834100887a9193 0xe042e9487b8aaa 0x4fc05148cb86ea 0xc8c046837d0862))) (q (q (w 0x233e00688ae919b 0x152a3b6c76d088d 0xd4c1c948d186b2 0x2356201844691a7) (w 0x6da46bc40b088d 0xf22100c20d0402 0x1f5422148d985ee 0xb9c17788ba8fab)) (q (w 0x12e440a829e9177 0xbb41e5481584ca 0xc4c010830a91b7 0x237e1d182b891bb) (w 0x1d22470c4e10a89 0x292471c4c5084e 0x282472c2030116 0xc0436748e7810e)))) (q (q (q (w 0x112a474c2b30562 0x98c29448eb887a 0x23be3b5860291db 0x117a410c1391041) (w 0x42403e48f186e6 0x29c0e28023068a 0x80415640238146 0x64203ec2a904e6)) (q (w 0x1e6c1d841098072 0xd1626c887a84e7 0x21921d8c3d7078d 0x130428148658072) (w 0x102c13687f690f7 0x23d6477844a91e7 0x176c420c7631081 0x77a47bc403088e))) (q (q (w 0x11dc0c841df8aa2 0x1f6a47cc04103c6 0x156403e48fb8aa2 0x15663d483c880fb) (w 0xae2436c86d1095 0xe8c1e348fd80a6 0x240602a85b091ff 0x240e27788170899)) (q (w 0x14c2482c5550f05 0x123434e473f8e7e 0x4cc21d844a920f 0x242e23184689213) (w 0x2436061805501bd 0xf0a487c2cb077d 0x71c153491185c2 0x244e1cd83b6854f)))))) (q (q (q (q (q (w 0x52e0a586750549 0xa7a3c6c3db0f19 0x117a0ddc2650376 0xac1dc49158716) (w 0x100c44b402b876e 0x9ce139882e912f 0x1b4a400c1311001 0x123440949178a2a)) (q (w 0x1b3a48cc2b10566 0x1234474491b8596 0x24761af838d0d9e 0x6ec14f80990f91) (w 0x4e4133844d0206 0x436e86730816 0xba423c4001862e 0xf4c1e3409989c6))) (q (q (w 0x1d43a241038736 0xba626f854880eb 0xc5e0078009055d 0x892339c3570245) (w 0x124c18146dd816e 0x5ea3e4c2b10566 0x138c23f491f839a 0x154413f853a9243)) (q (w 0x22de45b85188a77 0x14f23e4c4930f92 0x146c47049238856 0x24960a287b691c3) (w 0x111a139c0b704e5 0x10741df49278266 0xac415988129253 0x24ae05882249027)))) (q (q (q (w 0x246648c848d116d 0xe6c1e980c70afd 0x38415180e4925b 0xfbc1f683b88547) (w 0x24c61788310925f 0x243a499c37f08b1 0xe7c1dc490f819a 0x1b7c0068316926b)) (q (w 0x24de0e884d0862f 0xeba49cc39f0f69 0x1522129c2b104a6 0x9943ff493b86aa) (w 0x7e41b784ee8fff 0x24fe1d083c6927b 0x13ba4a0c0bf055d 0xe8c3b9494383ea))) (q (q (w 0x16c02982af128b 0x25060658940928f 0x25261c480730151 0xaba4a5c54d11c1) (w 0x243a4a6c05100b2 0xf4c3c2490f87be 0xb2c4894785819a 0x253e28986da9227)) (q (w 0x1b8c4a8c31105da 0xe8c3b9894e92a7 0x1b8c4a98053055e 0x1dcc02d89508ee7) (w 0xbcc4a747738dc6 0x8da4a8c6e30796 0x1b6c3468189048a 0xc5a4a9c4870926))))) (q (q (q (q (w 0x21824a8c951127e 0x18cc3fe49558a36 0x1a34373812702ba 0x132426080e10d4a) (w 0x5e40ba86bb096a 0x218423584670052 0xbdc28383a3055e 0x118c4a883cb078e)) (q (w 0xa637185130db6 0x246437084c108cd 0x1b6c23180290dae 0x1b3c37189510a26) (w 0x1f2434640298ee6 0x22dc1814179848a 0x8d23e4c2b10566 0x1a340c4894d043a))) (q (q (w 0x1f2424384930db6 0x1dcc36780290086 0x13643a147fd8dc6 0x10c0bc87fc916f) (w 0x1b8c3b986cf0052 0x11ac48f84668053 0x145437147738a16 0xa601487fd8da6)) (q (w 0x5d448fc1890351 0x124c243868d0db6 0x24e605f8938929b 0x23a24a8c05301cd) (w 0x11d43d445a18b42 0x144c36d83c70796 0x1b8c48b86e30052 0x2c43d386d691d3)))) (q (q (q (w 0x94c48c86430086 0x1b8436788390f92 0x144c36d8495092e 0x117a129c48104c6) (w 0x18942a7891d02ba 0x180c02486d70b76 0x1b3c28c87c91232 0x1b6c24a84970dc2)) (q (w 0x13c248ec4810a26 0x95c1b8853d096a 0x49c0a887a30c4a 0x94c48e86e692af) (w 0x8fc35282450d1a 0x94e12186bb0dc6 0xa412987570da1 0xa6371891711d2))) (q (q (w 0x225a129c6df0b8d 0x1b7e37385190f4a 0x1b9a3abc9190dc1 0x17ec3b188971132) (w 0x254c48c85190dc2 0xf6436783d30da2 0x145436983d70dae 0x37a014c6e30052)) (q (w 0xebc0ae87a58162 0x14da474c7630c4a 0x14de28d84bf0a9a 0x225c40986e70dc2) (w 0x24760c482369027 0x1d2620f854f0e91 0x15624acc1890469 0x245a4adc0390076)))))))) (q (q (q (q (q (q (q (w 0x256c48b495d87a6 0x250607180e71282 0x8623fec3d30ff9 0x98c13386a5018a) (w 0x1a92062c257074e 0x39405880cd044a 0x1f2430280430ae6 0xa416586cf0a32)) (q (w 0xb2c36789530ffa 0x31606286e30052 0x1894205836d0b41 0x54c0ad86d70c86) (w 0x1b3c4a0812702be 0x1aec37180290596 0x1b8c4a987fd018a 0x31601482cb0d9e))) (q (q (w 0x8fc35282631255 0x124c28c86050ae6 0xb2c36782450d1a 0x1b8c12186bb0052) (w 0x46c00040cd818a 0x196c0e9828911e6 0xa6c14f86d70c86 0x49c0ae8151028a)) (q (w 0x18142c185af04c6 0x180c3b585fb0e7a 0x33407040018a32 0x12431280010086) (w 0x914346849302f2 0x1b8c01482cb0d9e 0x90c35d823f0d4a 0x6371895d018a)))) (q (q (q (w 0x31628d854f0a8d 0x246a066c0010dce 0x18242a686e11232 0x1b5c00086e70052) (w 0xa9c3bb4001819a 0x600086e2819b 0x1b8c36784d90ead 0x1b9c1f9853c8237)) (q (w 0x17ec3b188970756 0xc5c247851f0a32 0x136427181c90dc2 0x436882b104a6) (w 0x46c16386e308ca 0xbb448b411b8052 0x13fc37041798dc6 0x1b3c16c8919066e))) (q (q (w 0x11e412981c102f2 0x118c37180010236 0x17ea08dc02908ca 0x1464021804911d2) (w 0x1b8c15889530f92 0x245a10cc0010da2 0x11f40c782af1092 0x864367817907c2)) (q (w 0x46c36b82a78dc6 0x118c153411b88c6 0x1b4c1ec8944854f 0x11f40c782af0a2a) (w 0x5e6371846302f2 0xb644a987e70dbd 0x436881790d9e 0x1b5c08d802908c6))))) (q (q (q (q (w 0x1a3208dc6e3054e 0x1b5a08dc11b123a 0x1b3a0bcc9190432 0x247c34682cf0432) (w 0xa408d8021005a 0x225c40e86e68433 0x14642fd876304a6 0x436882190dae)) (q (w 0xb3c367894d08c6 0x46c010802d0dc6 0x144c371411b8052 0x1b8c08d894e8433) (w 0x1b8c24c894e8237 0x5e437042538236 0x1b6c24b84950d9e 0x46c129868d0432))) (q (q (w 0xcdc18b411b8dc6 0xf1c2f084590742 0x245c01483d70796 0x190c0aa83ab07e6) (w 0x17ec3b183af016e 0x146400086d10562 0x8fc35286e30dae 0x161c0c041798236)) (q (w 0xf644a380e08303 0x145428986d30db6 0x14dc37081f512ae 0x1aec28d88130d9e) (w 0x16ec122868d0486 0x2c430085f30c06 0xac41d583f3075e 0x8fc35287ed0c86)))) (q (q (q (w 0x17ec3b188970dce 0x5e408d86e30a32 0x5ea000c0010da2 0x63c15741798396) (w 0x1b84176886f1092 0xb3c24486db091e 0x1a3400084930d9e 0xa408d86e3048a)) (q (w 0x245a014c6e3122e 0x124c367802907b2 0x914371868d0002 0x143c11c40018236) (w 0x46e2aa88a88053 0xf2c1e382f711bd 0x94e0fd877c8433 0x10143f6812d0fe5))) (q (q (w 0x724016817a854f 0x186a157c46908ce 0x15aa18bc13b0266 0x15b21d7c0b50172) (w 0x123428c44658806 0xdcc1bf800c8b07 0x121c24687248b0f 0x186e12182368b43)) (q (w 0x1841f146258a22 0x69a321c0df01c6 0x15e02b816f040e 0x139a0d3c3d70795) (w 0x8c2103c1e506ba 0x212c43682318a12 0x196e12185570552 0x13fa352c1630fc1)))))) (q (q (q (q (q (w 0x99c3fb46bb866e 0xaf423746cf8816 0x1b7e289867e8db7 0x1a12370c5150d09) (w 0x62436f46e78a32 0x1d5e0c6884e8dbf 0x1ba23bbc95b01cd 0x19b2374c48f03ea)) (q (w 0x13643ed477d8926 0x12d412b853c8f93 0x113427887a307e6 0x1f6e0fc83710276) (w 0xf323f0c4631155 0xeb23f3c54b0a0e 0xdb422647f38806 0x8a4136863a8ffb))) (q (q (w 0x19bc0b180b1018e 0xf7c3da4229911a 0x213e02880de9027 0x8d402c821d0b49) (w 0x16960c4884f01be 0x10c33684930335 0x58c0b280df0b4a 0x2234352866e82cb)) (q (w 0xd142aa81848337 0x19fc33686830ce2 0x121c249848d0336 0x121e0b781aa830b) (w 0x9b405b840f0f65 0x1696446866f02c6 0x21f2352c4011121 0x86c3d747b389c2)))) (q (q (q (w 0x1da623187688f5f 0x213e37088db0cf5 0xb62436c5830d09 0x13943ab402d805a) (w 0x167c3cd87ec90df 0x19bc0b180b7044e 0xe4422f459f911a 0x17ec373479b82ba)) (q (w 0x182434346e78c1e 0x19b424986769123 0x144c33f84fd1182 0x1a14370867b0a32) (w 0x225e0cd860f0bf6 0x86c10048ab9122 0x1a0412182ad0466 0x19ea100c8ab0ce2))) (q (q (w 0x169433c86e10206 0x224410081530c76 0x1ed2100c8ab0ce2 0xe6c33b860f0452) (w 0x1696370867b0cf2 0x19bc0cd82630f61 0x213a340c891111a 0x144c33b867f07b2)) (q (w 0x1a0c370867b10da 0xaa23d8c6850402 0x15cc11182570486 0x58c0a987b10c0a) (w 0x223433788390c76 0x224420186810ce2 0x38402183068d03 0x18ec1dd8153057a))))) (q (q (q (q (w 0xdac246867104da 0x16ec0cd82230452 0x17ec30185730b4a 0x19bc0b187b10c0a) (w 0x22441008683111a 0x19ec1e9839b0d0a 0x8a634086790dc2 0x169637083c70cf5)) (q (w 0x144c33b884f0cfd 0x66c30785fb0b06 0x1a1444882010d06 0x169428388608403) (w 0x8a433e82010ce2 0x19ec114867d07ae 0x13f434142018dc2 0x1464289848d0cfe))) (q (q (w 0x153434342298d0a 0x12343418201030a 0x154410041858d0a 0x17c12280de8b4b) (w 0x19b43ed861d02a2 0x169433886e90a36 0x1dac2f982270162 0x180431d858f0ae6)) (q (w 0x21b42cf86050c06 0x1a140b18683091a 0x153433e888d0cde 0xf5c1e986790402) (w 0x4222cfc6e10cf6 0x37c11b81db0342 0x163c12182a502ca 0x89c058822304ae)))) (q (q (q (w 0x19c40b1888d0cde 0x1a1c34285730336 0x49c34285190c0a 0x183c2fd82288213) (w 0x42424981850cda 0x225c33841098d0a 0x11341b586830aaa 0x1a1c33e84030212)) (q (w 0x8a43be41098402 0x4242ee87a10a32 0xf4c1eb86790b3e 0x42634286e10cf6) (w 0x19ec08483d90ced 0x1b7c3d441098dc2 0x19ec1e38685048a 0x1a0a0b2c1090dc2))) (q (q (w 0x124c24786771182 0x59433686e10cf6 0x61634285130cfe 0x424427419b8dce) (w 0x68634285130cfe 0x19c40a882610c75 0x12430e82a301c2 0x227c02181a10cee)) (q (w 0x2c428c86050b1e 0x6140cd8223044e 0x19b4084820102c6 0x2234337868502ca) (w 0x58e1a389368213 0x244a0b2c54d0f91 0xf7c49c418587a2 0x68624c87688337))))))) (q (q (q (q (q (q (w 0x1d02100c23b10e5 0xf4446242278956 0xa8e0a9865a8453 0x20521a3c31b1199) (w 0x103445e43d183e2 0xfd420083188b3f 0x187600788ce8b4b 0xb231dc78f0455)) (q (w 0x145c393465b867e 0x1e6a337c5150cdb 0xe841e6467187ae 0x49409e80f88cef) (w 0x201c1d546798246 0x19ee39e8763081a 0x117233ec4e50a95 0x89a33fc385084a))) (q (q (w 0x1a0627584ef037a 0xef2341c2ed108d 0xcac22346858a16 0x4242af432b8896) (w 0xe08480028abf 0x15922b5c1090ad5 0x42415045658212 0x165e08485968543)) (q (w 0x164a2ccc1090b31 0x4242b145938212 0x6b608481ac8ac7 0x22fa2c0c1090b01) (w 0x4241d746878212 0xebe1b085808213 0x1c4a36fc5130d31 0x30c37246e187a6)))) (q (q (q (w 0x125c3f046e7817a 0x62424c847a8dd3 0xdac399474188c6 0x7340e084fe8ed3) (w 0x1e3e1b584ee8efb 0x3c004800d0b89 0x15ac18c471b8e36 0x1ec609c88d68f37)) (q (w 0x140a3f0c7a10a31 0x1ecc47d4807897e 0x7440e781108f67 0x2b41f780f8839f) (w 0x7461218232815b 0xc06843ef8a1e 0x62c17b847c8007 0x20561ec87b681a3))) (q (q (w 0x8dc11981830b65 0x1b7613086dc8b67 0xefa423c403124d 0x5f442c484f87be) (w 0x21b624a847a90b3 0x21ce23d804108f1 0x66225cc4b90b01 0x152a3e9c17d0fa6)) (q (w 0x37a258c4b10966 0xf433c44b38186 0x90c07148918016 0x227e05f80e4912f) (w 0x38406180bd056d 0x220c28c48ab82a2 0x1ea63d483c69107 0x22f612c825f0b31))))) (q (q (q (q (w 0x22fe1ec80610625 0xf22462c3fb0a4d 0x16642f743c98082 0x2336110829e8bdf) (w 0xa7a467c0c701c5 0xfc17d476d8eda 0x237e2b185e691af 0xa7a474c2a10d0d)) (q (w 0xe3422c48f38d0e 0x244e0fa829891f7 0x12f248bc25d0a51 0x10042264919865a) (w 0x247e28881229237 0x233a2f1c5e30a31 0x87441548cf82a6 0x249e2b986dc9057))) (q (q (w 0x13ba49bc0b90ac9 0x152249cc351069a 0x1caa4a0c4d90aa6 0x3b408e494589d6) (w 0x251e0fc84f0823b 0xb0616082dd0f35 0x164a3cdc1f50db1 0x146c29d41818302)) (q (w 0x25360c7847c8a77 0x253e0b4825f0455 0x254e24a84d910fd 0x255e20683fb0b85) (w 0x164a4aec25d0445 0xb022c9c2890516 0x152a160c2bf05c6 0x2452171c12306ba)))) (q (q (q (w 0x52431c491587c2 0x5e601281788c73 0x8ae0b482690455 0x9a623184d910d9) (w 0x1ad2436c49508cd 0x5ea4afc6b104d2 0x7d427849618996 0x25960be826892c7)) (q (w 0x1ad4436c46310d9 0x6da3a7c6b10e9e 0x12c42e341b78962 0x9de25882768b8f) (w 0x9ba3eec4b10fb9 0x12c4425426f8962 0x80625882009097 0x9d243ec4b110f9))) (q (q (w 0x12c441f42758962 0x262588008907f 0x3233ac4b10ce9 0x12c4007400d8962) (w 0x1f6258807c801f 0x214a0efc4b103bd 0x12c445d48538962 0x52e258814a9177)) (q (w 0x94a151c4b10545 0x12c42c342538962 0x1876258861c8b0f 0x1eca406c4b11019) (w 0x12c42d947b38962 0x16ce09b844c8963 0xa4b3c89d0e61 0x802001c0010156)))))) (q (q (q (q (q (w 0x2400840ab8ab6 0x16fe00785be8403 0xab40fd826f0551 0x3c006820084df) (w 0x8cc28485468403 0x2400785b092d3 0x25b612982ac92d7 0x48a3bdc1470ef5)) (q (w 0x1ac01740918122 0x25c6131853092df 0x16fe004800d0b7d 0x25ce12c825f0b2d) (w 0x192a4bac4d30a91 0x6da31cc79f0c72 0x155c137479f90ce 0xaa4138896c84df))) (q (q (w 0x219e120855704e3 0x171605e80c30b89 0x1dee3bd813d0cb1 0x43c03880ed036d) (w 0x219a087c2770222 0xf8447d486782b2 0xe05c800292db 0x25de26582830a79)) (q (w 0x25aa4bcc4d31279 0x143430c496b801a 0xb0a24fc49f12b2 0x12640d442b18562) (w 0x156c429418b8316 0xb0e40281b68353 0x127a30cc87d0551 0x205c277449f8f26)))) (q (q (q (w 0x205e0b8881c8f27 0x174a40ec4150ba5 0x1ff243ec37b070e 0x29c31a47fd8276) (w 0x62e432818a92b3 0x3a25cc4b70971 0x13b24bdc415084a 0x9c21a7c4f1069e)) (q (w 0x109440e427182b2 0x1304163846e903b 0x104c211820092fb 0x48c103854a92ff) (w 0x247648e866e840f 0x24724c0c0eb0dc9 0x16742f8491d848a 0x237e46f84ba8b3b))) (q (q (w 0x174c4c1c51f0a8d 0xeb43b28442930b 0x261e1c284608ecb 0x9c2281c3810a05) (w 0x24ec4c242718482 0x53c22d845f0672 0x261630786dc829f 0x13ba4c4c0ef0219)) (q (w 0x1434119498b86e2 0x263e43b8680931b 0x104e20984230ba5 0xbe2211c2f908fd) (w 0x1244354991807e 0x264e1b6887090d7 0x8da4cac049101d 0x1f8c363499783c6))))) (q (q (q (q (w 0x266e0e4817a9333 0x1b924cec08f036d 0x16c259499f831e 0x268e3af86089343) (w 0x11aa4d2c5250a2a 0x268a4b0c46712c2 0x14c37249a38a4a 0x26a64438690934f)) (q (w 0x1a224d5c4e508f5 0x26aa4d6c6b5091e 0x1f92406c1b7101a 0x80c42147e5858e) (w 0x269e02d89a69087 0x9da3d7c7af036d 0x146c29c48e191c2 0x1f2433745398a9a))) (q (q (w 0x125448549ab8a9a 0x26be2d382989217 0x1ebe29e84cb0f5d 0x14fa4d8c4b512c5) (w 0x133e13b81b7099e 0x25ca29fc047101d 0x1634303480f83d6 0x86c07982548c0f)) (q (w 0x132c26481b70ba6 0x187423340f38a7a 0x14cc20d842d08d2 0x98409c85c884ab) (w 0x9dc07945338fda 0x152a079c51b10de 0x106c21685d309c6 0x95407945c98a36)))) (q (q (q (w 0x118c24b86090132 0x7d429986510dee 0x1adc34f89ab0e66 0x1c7a079c66f134a) (w 0x3ce0798255818a 0x4ec30ec76f053d 0x26ce0b482228edf 0x1eba40cc0c31031)) (q (w 0x1dac48486690cfa 0x14f425a89630bee 0x17264d285c90a36 0x12442e4867d04ed) (w 0x1944079836b0a36 0x26ac39981f50a66 0x9544d286b70d3e 0x11c0ce40f38cde))) (q (q (w 0x14ce02586e484ab 0x24c04781e50845 0x24e1ea8682811f 0x25f20f2c0fd0ef5) (w 0x154c33844238942 0x17de1e9889e8b93 0x25b2338c48f0f35 0x14943a7468382ba)) (q (w 0x1dee12284b08e9f 0x6a2123c24704dd 0x124443541a982b2 0x1e6e2a688e084df) (w 0x12e2159c2b30581 0x155c0a742c18956 0x23e0f0808e829f 0x1eba0efc24303bd))))))))) (q (q (q (q (q (q (q (q (w 0x87411c44b984ee 0x21ae28482388f5f 0x13b2079c91d01e5 0x217416141bf837e) (w 0xdfc1b9800890bb 0x3ce44680f2913f 0x48226bc5ef09ad 0x90c03e40ef81de)) (q (w 0x116c478841280fb 0x104e38f854f0dee 0x3822f7c607033d 0x7ac2cc460780aa) (w 0x241c4d441f183e2 0x123c39548e1910e 0x145407948f18d36 0x241e17882b681e7))) (q (q (w 0x2036286821b1019 0x120e37a84830de1 0x112a484c37b08b1 0xe7c2bf47938f26) (w 0x15dc2cb457f8182 0x247612c86868aef 0x203e14d880f0539 0x1f324b6c08d0245)) (q (w 0x12e24bec463092e 0x6b414749a58cfa 0x105c21385d2851f 0x118c0ba88269353) (w 0x26ae0f9819e904f 0xb44006800f0569 0x63c11b49b585ae 0x160c1b588f4936f)))) (q (q (q (w 0x2336466819e91eb 0x14da4dcc0f1001d 0x1e6c3c549bb8856 0x16bc2c788cc8f17) (w 0x26f62138200919b 0x26f24dfc50b0fc9 0x15f405d49bd882e 0x43a05dc0010abe)) (q (w 0x7d430e410f827e 0x7e430f455f86d6 0x90c073457d83ea 0x270604380a28c3b) (w 0x270e19b83550019 0x271620b839d076d 0x120a3bac3df0ee9 0xdcc22b44838b42))) (q (q (w 0x1f60ad807c8b43 0x26aa4e3c3610b29 0x80c0db49ab8092 0xb2c1ef83b68407) (w 0x7d424787a29393 0x6b60d685a29397 0x12a22d1c6710e55 0x59c236846f08c6)) (q (w 0x13c40cf82bd096a 0xbfc0fb804910e2 0xe0c1bb896a833f 0x19c6165884e86ef) (w 0xc52427c1650e45 0xb2c1ef8063094a 0x12ac256894490e3 0x23be4778518928b))))) (q (q (q (q (w 0x1f324b9c9730f45 0x241c18847cd894a 0xf7c031819b0596 0x26fc3ba4827904e) (w 0xc441a982fd001a 0xf7c0318871138a 0x2415c47758596 0x1dce0658772920f)) (q (w 0x221f8c39d07e1 0x23ea4dfc3750702 0x63c11c48fb82ae 0xabe29a82ae938b) (w 0x139a29ac2d10779 0x78c23b835986b2 0x1524283886b079a 0xf541e244e78a8e))) (q (q (w 0x11e40d981b6939b 0x141428f852109ba 0x155426c83450a8a 0x273e0d086f28367) (w 0x23c639588f1091a 0x27324e8c4810366 0x1c024e6c8610a0e 0x259c1f98403030a)) (q (w 0x273438c89990e62 0x17ec39e829105da 0x61638689d10a32 0x1f8c15582571125) (w 0x1c64318855702c2 0x1bca155c36b06de 0x25140f382ab030a 0x180439e85f30db2)))) (q (q (q (w 0x274439585190bf6 0x1c8c08d870d0e46 0x1acc3c28700830b 0x259c47683f30806) (w 0x1c34255884f0e62 0xdac4e742ab8d8e 0x1cac2d189450d36 0x146430085f30556)) (q (w 0xaae36387230e1a 0x1ba434d84930de5 0x13f647884d909fa 0xaae28c85fd0555) (w 0x6922fec9410e45 0x1cc20b9c173047a 0x5cc35988ed018a 0x79c0c484ab0932))) (q (q (w 0x1cac2d186d90d36 0x180439e85f30bfa 0xaac38c85190bf6 0x13f439181850d8e) (w 0x144c39687230e1a 0xf3c1e241738e5a 0x7cc3d141858736 0x136c43f41a58276)) (q (w 0x255c1ff80ba847b 0x2ee00085650b86 0xaae1df8773076d 0x1e3a1e7c67308b1) (w 0x4ec22543ff8922 0x8941d2852e89b7 0x13f628a86fa874b 0x1e52297c5130e15)))))) (q (q (q (q (q (w 0x15dc03345a38482 0x15de020823880cf 0x21aa2fec3d51011 0x237415c46318a22) (w 0xb9c2fe877911fe 0xf122fec3d506e6 0xae41e246738a16 0x13d41c946b3856e)) (q (w 0x1b1e2a5854706aa 0x11e21f8c41907e1 0x1b1236cc4e305e6 0x146c29e46f38a26) (w 0x254c02082688e47 0x6a612181a88e63 0x2ba3b9c26b1365 0x67a3c2c3a3043a))) (q (q (w 0x17ac25e419f86de 0x98c14c44bd8b32 0x173e17085ce8f2b 0x12ba404c84b0551) (w 0x98c11244af8042 0x21fe28a86ac909f 0x117a449c4bf1215 0x109449948f187ae)) (q (w 0xd6c1ae87e69217 0x2d449b435d8246 0x24ce17d83cc8fcf 0x110a17dc35305f5) (w 0x155c4784937887a 0x251628d854a91e3 0x259e2a489578aba 0x12dc293499989a6)))) (q (q (q (w 0x273628a86e49367 0x18424e7c421077d 0x14aa3f0c52b0fc2 0xadc1e643fb87f6) (w 0x10344d949d18572 0x274e20184429367 0x21324eac5150e1d 0x21360e7846d0392)) (q (w 0x1c3a4e7c3dd139d 0xc8418e89d1139a 0x5240484321864a 0x1d6e0af875a8123) (w 0xc3a4e6c4910e65 0x1ef43ee49d18706 0x7c18747bd8616 0x119c0e6833b02f6))) (q (q (w 0x32c1dd47dd8fba 0x15402585c08777 0x13e02789c093af 0x14b629687c50da9) (w 0xa7a2d6c13b0b59 0x11323e2c1f3025e 0x8f24ecc367080e 0x98c140423d85e6)) (q (w 0x2a41ab80a093b7 0xdb441985ac86af 0x27760fa87949067 0x277e119821b036d) (w 0x3ea4c3c41d130d 0x4f42b040fb87da 0x43412781108ac3 0x99c09a829e849f))))) (q (q (q (q (w 0x1dde121877693c3 0x213e3028573109d 0xee2166c2cd0775 0x31c4e743bb8832) (w 0x249e49385e4939f 0x140a451c5531145 0xc8c2184503898e 0xb9c00449e38636)) (q (w 0xb4449448bb9176 0x279628783b09253 0x1d618f842500e9 0x15124f3c0c301c1) (w 0xaf43a74845908a 0xde41c282008e9f 0x11ac1a084ae93d3 0x110a1a0c17508d2))) (q (q (w 0x17fe20184af8bfe 0xab249dc93b08bd 0xe0443d49eb82a6 0x144c358487b8942) (w 0x22a645486b70d63 0x1ad24f6c4c110d9 0x21fa4f7c6a9091a 0x23bc22649f187ae)) (q (w 0x25161aa894491df 0xeaa4f9c3d90795 0x176c28987630e9e 0x1f43518139089a) (w 0xc241ca839309d2 0xfcc1af893f079a 0x106c31f83e910fe 0x26f435583390402)))) (q (q (q (w 0x1f64a2897f0d5e 0xbe2184c3d9078d 0x80217cc9530e62 0x21fa1cac3730126) (w 0xfa41e6463f916a 0xe5403e842f05da 0xce431f85150d5a 0x14541e386ac872b)) (q (w 0x113c19c820107d2 0x14540d386ac87d3 0x1ab21f4c3e906a6 0xc8c2178515118e) (w 0xe541f488d30726 0x1d821c9c07d0672 0xe4c22989e907d6 0x10bc1f586c68727))) (q (q (w 0x1f603e83390726 0x1f41c9c2ed13e5 0x47a03ec87f0206 0x1d0c1e2411f810e) (w 0x1f603e86b0872b 0xe561aa83530729 0xac203ec07d0d6d 0x19dc10040198032)) (q (w 0x118c24b84e30fca 0x1adc43f82ed0dd2 0xf1628783cc8563 0xac635b82b10d61) (w 0x226a1f4c05b11f9 0xafc40f442f89be 0x8f624a823c889f 0x2172229c04b1381))))))) (q (q (q (q (q (q (w 0x126406844df827e 0x32c44040d188c6 0x1ab621b85808c7f 0x2622363c0c70f4d) (w 0x13041a447438832 0x238a3a7c073136a 0x55c22c47a78a9a 0x207e1b088ea82af)) (q (w 0x1d242ec6e10771 0x1d60aa80070186 0x205e2318499102d 0x9e013834305b1) (w 0xb662fd873d0ffd 0x19d2027c383009d 0x146208ec13f023a 0x4e436743438926))) (q (q (w 0x1afc13386468d9f 0xbde17b894c8fff 0x1a7a1d0c3a10fd5 0x109c29e47eb8a2a) (w 0x226e28a86609103 0x1bb245ac5150d29 0x271419048c78a2a 0x188e319862291a7)) (q (w 0x198a319c2430549 0xa02471c62d025e 0x273437b48fd8806 0x19424a6c8e10d3e) (w 0x27c435b497f9072 0x26d643f86b69313 0x26f638280f30e25 0xbd60c782f51241)))) (q (q (q (w 0x2782490c7eb0d29 0xe0418a49c183e6 0x74c19685808703 0x228414f829b0a62) (w 0x196c44941bb8376 0xeba298c4bf10da 0xcac223844b07ee 0x104420e85d28657)) (q (w 0x196e0a88818875f 0x209a40cc14d12d9 0x57c4784827894a 0x16861ea85a091e3) (w 0x1872363c3dd0d8d 0x10b4267461d828e 0x12f625584bc899f 0x1dd2209c7550825))) (q (q (w 0x4ec4194755904e 0x6ee44e81ba8eeb 0x25a0cfc193033d 0x209e05480a303ba) (w 0xa02419c38b1145 0x4424e6c2630752 0x5e60bc824f0392 0x58e0b181cf049d)) (q (w 0x6203dc07b049d 0x661d583ad113a 0x73e2a9851f0ec1 0x11ea44ec3451145) (w 0x27a628287fb03b6 0x1aa24f8c0090641 0x223434449f3911a 0x27ce4f9849313eb))))) (q (q (q (q (w 0x1cda3d5c5530f55 0xf9429549f78a2a 0x246e1b3891a93f3 0x93c08881c9005d) (w 0x24ca0e4c339066e 0x1cc027400b8016 0x24ce0608934809f 0x3ba491c2771245)) (q (w 0x16c4f34935827a 0x27ee285846893cf 0x22ea4fec5090465 0x10443c649ff9216) (w 0xf64492478d873a 0x17602e8486924b 0x2742243c2871005 0x8c410b4803858e))) (q (q (w 0xab415481c3108a 0x25f416587dc8463 0x144c39447dd88c6 0x25461ec8950908b) (w 0x3324bec3d711fd 0x23e42a540cd84fa 0x274608186aa91f3 0x13ba3d5c38b0f55)) (q (w 0x280630085f310ee 0x1ee24f0c1f913c1 0xb4c1df47b982b6 0x80e107820285a7) (w 0x22aa501c33b08dd 0x166a502c2ef00c2 0x166e09c82670816 0xb761b082dd0fb1)))) (q (q (q (w 0x42503c2f3034d 0x205c1a081710316 0x143410e849d0932 0x62e0c482350962) (w 0x68635b81a110fd 0x8e21a0c7af0021 0x12641a08057101a 0x17cc49e862101a2)) (q (w 0x1a8c35b85830c02 0x1d04269818b0482 0x1aa4238818912be 0x9a44f740578342) (w 0x15c43f40d18d6e 0x1adc0d0818901a2 0x3462ab898280af 0x62e0db87fb0fd1))) (q (q (w 0x118c17683d90f79 0xac446082cf092e 0x11dc2a541a18d52 0xfbc30d8509079a) (w 0x12764da834183a2 0x250c269895709cd 0xdac1a186010be6 0x1ad40d084930882)) (q (w 0x1a2424e86a3136a 0x8e2258c6b700ae 0x141c287854b08ee 0x1abc4c481a7078e) (w 0xba258c9b50962 0x4440e4833f0efa 0x35c3fd820100ee 0x11d417980db01ba)))))) (q (q (q (q (q (w 0xf1c1e68233031a 0x147c284850710d6 0x1cf429585ed04ae 0x1a240d083430bf6) (w 0x154c35784030d6e 0x26d408186ab0a92 0x1a8c26c854b00ae 0x12c40b286b90236)) (q (w 0x1de2aa88a8805f 0x1f447788271015 0x1e432b81110266 0x1e1412b85ed01d6) (w 0x1fec008852b0402 0xbcc06d80dd01ae 0x8cc0c6818f0806 0x147c43586af079a))) (q (q (w 0x152c2a985070a12 0x17ec39e82190a92 0x1aa435184930686 0x59446080770d72) (w 0xbc02b868909b2 0xffa008c6b7136a 0x146c354854b09a6 0x7d4220855d0562)) (q (w 0x1aba03bc6b50d46 0x18042f980771312 0xbc10c84e70a32 0x15c34489ad136a) (w 0x274424e80110d6e 0xd842254011936a 0x15e0618606805f 0x4635b80110d61)))) (q (q (q (w 0x23e203bc1bb0899 0x74430d83cd0a12 0x5d4254407d87de 0x1f720d0c46708da) (w 0xd6c46b41bb892e 0x8060b2870a8393 0xac61c5849b1139 0x117c20883790e1d)) (q (w 0x421adc98708b6 0x236419043ef911a 0xb4e20e82d2893b 0x1c52258c4030f21) (w 0x304190450d93ee 0x145438840c1819e 0x3840298320819f 0x144c39245ed93ce))) (q (q (w 0x145403e87108c0f 0x127c30346218e66 0x127e3998241000e 0xc842fa82ef0799) (w 0x6dc252805c8beb 0x17d4119821b04a6 0x188424f82410b46 0x17639980cf0dea)) (q (w 0x216c129c7890641 0x4224fc3d912a2 0x8ec00845a38e72 0x10401c830c8beb) (w 0x8dc24389de8083 0x61421944879116 0x27f443041858b42 0x118421280088b43))))) (q (q (q (q (w 0x156c0ac885710aa 0xc8c173818488c3 0x83443d41858636 0x6144c188850012) (w 0x156c4aa83d508c2 0x145429741858716 0x1186106850285cf 0xe2c18782b105f9)) (q (w 0xb24002801f0636 0x6160c284a10846 0x156c4c182e90011 0x1922004c05d030a) (w 0xba44ea41858a2a 0x8da158c55b1306 0xac402e430f8072 0x3c15a830a8563))) (q (q (w 0x17f449f88bb001a 0x22ea15ac38b07aa 0x140e1ea8849127e 0x17415884a10569) (w 0x118424342b18012 0x255412084a704e2 0x5ec21142418ab6 0x8ec2ad84a108c2)) (q (w 0x1c2a11dc2410b42 0x9e400842418a2a 0x2411d82b084e3 0x46c378400980ba) (w 0x26004805d0a26 0x90c2e3820d0549 0x100c2058646841b 0xac628a87088477)))) (q (q (q (w 0x176008827900b9 0x15b213cc2630f9d 0x23342de42b5939a 0x108e024813b1326) (w 0x1922132c2650b31 0xcaa230c64701e6 0x22c414f81ed03d2 0x42a243c43b0266)) (q (w 0x167c2c040fb81f6 0x15c02582b88a5f 0x7e43b7456d81c2 0x98c15a87ac8b33) (w 0xdb425842b58806 0x168627185488b3f 0x114a1ddc39d0775 0x13dc0544453828a))) (q (q (w 0x17f6432887489ef 0x241a310c89f11b9 0x195e1bf83730b0e 0x1a2617888650621) (w 0x1a8e36082670c91 0x1054354c00d13e1 0x1aa2355c42512f6 0xe1c0ab400f801e)) (q (w 0x36006890682af 0x1aa620d842d001d 0x109e20b8427001d 0x116a357c37f001d) (w 0x554219416182c2 0xc8c18d845708be 0x1ac621089328637 0x6235ac0c71025)))))))) (q (q (q (q (q (q (q (w 0x6639e87630cf6 0x1ade3f5807d0d29 0x4235cc21d03a1 0xec17d47399116) (w 0x72403888290142 0xf7c16582aa8077 0xaae24d88328143 0x48a017c439005d)) (q (w 0xf1a083c125020e 0x1fda092c8ff0ada 0x32c169474187ee 0x1adc34542d387ba) (w 0x1df628986fe8edf 0xe5647885570729 0x42116c22d0021 0x8fc00840c98192))) (q (q (w 0x5ee10f817a847f 0x423c2c8690021 0x20fc008427584ea 0xa1e10f82868f13) (w 0x423d7c90f0021 0x2ac0084247848e 0x2ae10f89608023 0x93a157c21f055d)) (q (w 0x87c4cd424f843e 0x5e610f81788f7b 0x58a03dc21f00f5 0x87c0dd4163843e) (w 0x28610f80a08377 0x117210fc3d7127d 0x1ce23e7c45701b6 0x14340ac81851072)))) (q (q (q (w 0x91c0acc6fb12aa 0x1f7643c8808848f 0x1fa62fd80b90add 0x8c2404c2a30309) (w 0x20222fac5f50f12 0x1bec2ab85f51072 0x13a40ac89550a1a 0x67442c83048beb)) (q (w 0x17d60c985f48f13 0x91e2fa82470d29 0x91c41c88670309 0x143437d85f50d2a) (w 0x6a40c2424792aa 0x91c38880111072 0x1bec4aa850d02b2 0x57c1ee835a8023))) (q (q (w 0x566388855b0022 0x6a620c8429001d 0x24ea123c68508d9 0x1dec118435b8aae) (w 0x70c007841d02c2 0xd6c15482ad1306 0x13a41ee82430aae 0xa443ce801102b2)) (q (w 0xf320acc7130e12 0x58617986d90a16 0x1aba118c7710da9 0x15ec04e441986e6) (w 0x3de1f680f68853 0x156e1af837112b1 0xdc42ad811d0c69 0x96c132411d8282))))) (q (q (q (q (w 0x32c3de846c84cb 0xede1db83bf0a16 0x150a0a1c1430cfd 0x3cc4fb43bf8a3e) (w 0x156e4f282388a87 0x15ee17683d50795 0x10fe2c885d5087d 0x225a18dc3730635)) (q (w 0xfbc153865102a6 0x1ccc1b587650162 0x11041f185430806 0x10ec17f83a70782) (w 0x175608d87268b23 0x1c7a2c8c5170b22 0x150a2c8c5910546 0x164432885f59072))) (q (q (w 0x145c2ea45918e72 0x164628a85908bab 0x1b9233fc6e701bd 0xc9c03e46858d72) (w 0x3ec088407d8d0a 0x68207dc1b104f6 0x100c39f84b50aaa 0x1f0c12b827f0e6e)) (q (w 0x277c3ee898d046e 0xdb409880fb0b8e 0x37c31a80210036 0x44c17f86e7121a) (w 0x68600280070486 0x21e43e1875d050d 0x9ee14889df046e 0xab42aa87690961)))) (q (q (q (w 0x4b413e81c30e6e 0x1cdc2cf872e84fb 0x6c413e81df0c66 0x684328812d04f6) (w 0x90c42d83d70e3e 0x1544066407d80fa 0x3342588736819b 0x54c32881270486)) (q (w 0x1c7c0ad863506da 0x12c43af40cd82be 0x8dc0f185090a8a 0xdb406689df0466) (w 0x54c38f86350ca2 0x1f4093815f02b6 0x164438982910486 0x23c419c875a80fb))) (q (q (w 0x13042508466819b 0x2f418e41a1858e 0x67c38841df8186 0x180c2dd86050b1e) (w 0x67e24986010be6 0x14ac47683330975 0x56c152427b84c6 0xcfc12741ff83fe)) (q (w 0x1304039820f08de 0x46c173427d9292 0x9fe38986c10e22 0xfa416588d10619) (w 0xc761ef85070336 0xe6c17e80410051 0xb2c1868315092e 0x66c18e83e907be)))))) (q (q (q (q (q (w 0xbf609c82308083 0x12d423681670fa1 0x1944136840b074a 0xb2c05887370e3e) (w 0xe7402086570a16 0xce4218431d8336 0xbf613682fc864f 0x195c193831d0ce1)) (q (w 0xc760cd839d0082 0x5c4465833b09a1 0x142c16587cd0ece 0x19ba1d2c041073a) (w 0x3446583530376 0xf7c18e80c7058a 0x1c4c0cd839d0082 0xb9a162c3a50736))) (q (q (w 0x341ba83530376 0xe74020839b0672 0x15ba0ddc2c50336 0x125c173431d84da) (w 0xb141cd81bb0142 0xcec1a9800c8143 0xb2c25287670622 0xfa41ce850b07be)) (q (w 0x22020ddc0410336 0x34213833b076e 0x152a162c39d0a0e 0xb141aa833b8a0e) (w 0x1041ef82cb0142 0x152a050c1bb0336 0x1ebc19c800d06aa 0x141c1ce80410142)))) (q (q (q (w 0xc7438a400d8336 0x1fd400740418c92 0xb2c3c6841d0b0e 0x66c19080531392) (w 0x2861ef800d059a 0xfe186803f0045 0xb9a0ddc4971261 0x9243dc42c58452)) (q (w 0x14c0dd82c486eb 0xb340cd8321058b 0xe96165800d07be 0xe641ba855d1305) (w 0x21c44f18339064e 0x28411484a50eaa 0xf7c166819b0642 0xc9e00686b51392))) (q (q (w 0xc74096843b0891 0x1c7c32887370cd2 0x1b2c0ad811f06eb 0x3c39b83ed05fa) (w 0xd7c1f984270732 0x1944399871f0672 0x25144f1411f8d3e 0x1ed40588785023e)) (q (w 0x28411483a50e26 0xf7c166819b0642 0xb2c00686b51392 0xdc42d9411f864e) (w 0xfc18e86350bb6 0x14c1f980b1028e 0x18d40ad803e863b 0x1b2c18e837506e2))))) (q (q (q (q (w 0x1a7c213873705fa 0xbac38f87330ca2 0x1c4c193811f061a 0x14c0508229074a) (w 0xb2c3c2819b0642 0x1ed405882cd0d6a 0x344e483f307be 0xc2c02982b6807f)) (q (w 0x66c372411f862a 0x8a61ef800d059a 0xbbc175c66f0e25 0x8a402981bb0622) (w 0xfc16583df0942 0x6ee16583df058a 0xc4421880630155 0x6ec15b83250576))) (q (q (w 0x128408f83390716 0x1ad44e482cd007e 0x66c1ef800d0f0a 0x144c326400d8596) (w 0x2ae2898716807f 0x1c6a01cc0390471 0x47e282851f0342 0x1cda0cdc51504fd)) (q (w 0x145c38941bb8a6e 0x91e25a82468453 0x27a15bc22709e1 0x154c17440ff81fe) (w 0xce019856a8577 0x1a52162c36d09b5 0x23b2165c5150206 0x6f6131829f037a)))) (q (q (q (w 0x2a2165c2cb0d3d 0x16c2166c4531202 0xb3403580710f3e 0xb362b088050406) (w 0x25aa174c5130d3d 0x13640e7855309f6 0x145434a823d092a 0xad44f942fd8d3e)) (q (w 0xb141b685db11de 0x100c34f86910276 0xb32186c2cb0d26 0x110c0a8865506be) (w 0x20e42ed863d108e 0xc3430f83ef056a 0x1a2c35086970806 0x1a6435b853705fa))) (q (q (w 0xb36165869305d2 0x25aa186c36b13a5 0x20e449f863d02ae 0x2424165869307de) (w 0x1a5c0abc15d07ae 0x160c301876b061a 0x22d434986910d3a 0xc76165869f059a)) (q (w 0x4bc32a891f0ab5 0xfbc5038263053e 0x15f44f0863d02aa 0x16bc45a831d0c3e) (w 0x1dac18686970c0a 0xb3434e85830c06 0x1a4417486990d3e 0xc363b782cb0d26))))))) (q (q (q (q (q (q (w 0xc3418ec0c50d41 0x1c8c14184de864b 0xce626584de864f 0x187c31e8655064e) (w 0x23d416288210266 0x1dac34583250d2e 0x1a4434e85830c06 0xb3418686a10d26)) (q (w 0xb1635b82cb0d3e 0xc2c2d882c70a05 0xf5420c86210bfa 0xbb424b84630126) (w 0x7c50183988127 0xc441bb8355137e 0x17f200fc2cf11ba 0x7c2d886891386))) (q (q (w 0x1ba424b84631092 0xf6400fc09305da 0x1a6416289210127 0x2484176867705d2) (w 0xb161748699058a 0x24e04982ed0ced 0x17ec28c84d911c1 0x1a4c34f83ef056a)) (q (w 0xeaa166c6a10596 0x6dc2e584c30db6 0x14ac14281790c22 0x146430f88e102a2) (w 0x17ec31e80b10ffa 0x20e413185670bb6 0x1a441f78757056a 0x1a4c35084030d3e)))) (q (q (q (w 0x24c34582cd0596 0xabc13a42cd8d6e 0x17cc27584b50e46 0x25342c1836b0c02) (w 0x136427286090d3a 0x24c348846309a6 0x259a13ac2cd0d3e 0xb3413a86b70a6e)) (q (w 0x148c4b542758882 0x118c26584c9036e 0xd441b184ea855f 0x1a8446289b3087e) (w 0x1cf42f98757055e 0x25342c185fb0c02 0xb14346869b0d3a 0x1a7c04986910782))) (q (q (w 0xbcc13a82cb0d26 0xbf425a846308f2 0x22ba157c2750d2e 0xabc233846912fa) (w 0x118c43982750d2e 0x58c0bc8468855f 0xf5c0aa82190186 0x1a5c23186b709b2)) (q (w 0x18f429282af04ea 0xc7416586931072 0x5e64fa82750d2e 0x1a4a13ac44112cd) (w 0x1a82157c2cb0dba 0x1a020abc0c502ae 0x10f4099891b1332 0x146c4d28655086e))))) (q (q (q (q (w 0x1dac162868d0d42 0x18f430085f30c06 0x15cc34583ef055e 0x1a4c34f85190c0a) (w 0x1a7434b836b0596 0xb162ae84e6855f 0x55c15782cd8a4a 0x5e424086b7092a)) (q (w 0xec20abc0930d22 0x134c13a86970676 0x1a2c0ab861f127a 0x17cc24a869d0d6e) (w 0x5e424085190c02 0x24e34f80930d22 0x55e15f83670601 0x24c0bcc2e90d31))) (q (q (w 0xfba049c69f116a 0xb2c349863d1072 0x281c0bc4275863a 0x10544b587eb0d2a) (w 0x5e60498275084a 0xeac0b384810fdd 0x1e842e582230a32 0x185c30884630ae6)) (q (w 0x98c289852b0d32 0xfcc34f82cb0d26 0xfbc35b868b0126 0xdac44c869c84eb) (w 0x1a4c09c8927089a 0xabe35b868b0596 0x49c099896d0ca9 0xfcc3fe844d0c3e)))) (q (q (q (w 0xafe1b586b70d16 0x17743d085830d3d 0x25ac217869d057e 0xabc31e841b085a) (w 0x1a5c04983f307de 0x9d4350869102f2 0x5e63f383ac8127 0xf6449f801f0dbd)) (q (w 0x7e34f88b50126 0x95200cc0190a85 0x244438940938926 0x92400f42558dee) (w 0xc8c18f83968493 0xabe4ff83ca84eb 0xafe195881f0d59 0xca165c4951145))) (q (q (w 0x4e18383010026 0x251a019c4d30f1d 0x5144b642e986de 0x18142d7807685fb) (w 0x180c3b585fb0e7a 0x6ae0d5801e80ef 0x183209bc1370c19 0x34382430786da)) (q (w 0x146028801e8617 0x186a186c6130a55 0xc462fb86b30792 0xbe41a283530a01) (w 0x12542aa895309b2 0x125441d871a863b 0x155426c83bf047a 0x26408f431f868a)))))) (q (q (q (q (q (w 0x141418f8495063a 0x47e2aa84d90a8a 0xc8e45682ed0ce5 0xe52192c0871301) (w 0x1234393432b87ae 0xac438f433b890a 0x18ac28a86348563 0xc5e18b88e2868b)) (q (w 0x152c2c084d3037d 0x1dac2f98447086e 0x180c300836506d2 0x23aa0dfc51911de) (w 0x97c45e85810d1e 0x222429e43518266 0xd564fc874086a7 0x1eaa1b3c4a7003d))) (q (q (w 0x54402b436987c2 0x13e09f804e80af 0x150a066c3d70199 0xe8c005437591aa) (w 0x8360a3820c8017 0x135a1bbc5531109 0x12ac46f4395895a 0xe960a687ca8733)) (q (w 0xb721dbc3d91409 0x98c2b742dd8872 0xf260a8856c877f 0x17ba20ac3710b31) (w 0x9b4139441b8922 0x108e0f9842284e7 0x7a102c205003d 0x5bc00f42098412)))) (q (q (q (w 0x7ee0fd801e82df 0x7a108c211003d 0x126400f44278946 0x10fe252801e8863) (w 0x7a109c213003d 0x17c00f41fd83fa 0x18e031801e80bf 0x7a02cc059003d)) (q (w 0x91400f404d809a 0x60e0c1801e848b 0x7a0c4c189003d 0x5d400f417182e2) (w 0x7e0c3801e82eb 0x5ea0c3c1930321 0x64c10b417b8326 0x8560c982148323))) (q (q (w 0x19210bc1930951 0xfdc35340658326 0x34c06a81aa8327 0xfde12489ea81ab) (w 0x11260c48249046d 0x17ec39e89f900ed 0x180c3b5844d069a 0x8e41ae891e80ef)) (q (w 0x119e00f8320869b 0x21ac28783b11165 0x11dc0d344698472 0x13fa23cc8b30a96) (w 0xd3410784c70712 0xbcc06d89670b7e 0xf34119847708ea 0x147c3fd83b1078e))))) (q (q (q (q (w 0x63423c85070a12 0x13944b340db88d2 0x8240fe81b688d3 0x106e0fa841a83fb) (w 0xd2c16d86770ba5 0x1f9c2db85c30602 0x106c4b180470be2 0x12d425f873306d6)) (q (w 0x1c4039817b06a6 0x54432d8111004e 0x1cb400084230c6a 0x261432887630f0e) (w 0x2c4382840107e6 0x1c8c1b589b08603 0xf321a9c71f0e66 0x81c09185070392))) (q (q (w 0x100c4b8441b827a 0x121600f855888eb 0xf6407286e705de 0x1e2a177c24500c6) (w 0x21c0c3448d8a9a 0x2a401b80a48933 0x39c1878320814b 0x129605e83208947)) (q (w 0x54c44b885b0eee 0x7c11b44a78486 0x38c4ad84a48953 0x90c42944a581ce) (w 0x16c02982528957 0x58c4fd40e581ca 0x2cc05d44ad8772 0x7e00f861a8167)))) (q (q (q (w 0x90c002895b0621 0xbf403240058736 0x1e0424240658c7e 0xb1c25083808177) (w 0xe062ce89428623 0x86c11b8183036d 0x267419041838466 0x48409180eb01da)) (q (w 0x13cc27c854481db 0x13602688e6890b 0x1c74361831f0e2d 0x109e21381aa863f) (w 0x1c5a08fc11f0155 0x12c639085130f92 0x1ecc28d87610de5 0x46c42244c18a72))) (q (q (w 0x132624a84fa898f 0x228c265c7f913d1 0x260c00744d189b2 0x5dc16a888889af) (w 0xb4c0074177899a 0x57c35c835b0946 0xb4e06883dd0486 0x3a16ac5a109ad)) (q (w 0x336066832b043e 0xf32195c2bb09ad 0xddc0bb83210aee 0x218400585070a12) (w 0x2e06882bb001e 0x1062068c08b0931 0xf6c22f845b0822 0x14f413b864086b7)))))))))) (q (q (q (q (q (q (w 0xc821edc3f3080a 0x6aa028c05100b2 0x152a02cc1c7039a 0x10f44c741c792f2) (w 0x23d42f983e50802 0xdac099860111de 0x1bc433286ff0a32 0x144c38b86c50e4a)) (q (w 0x146c2928483040e 0x119a0e6c0010aba 0x18ba1f2c23702de 0x10143268151038e) (w 0xdac30088ef0be6 0x1c9437886ff0a32 0x49c28987170d8a 0x157428d8483039a))) (q (q (w 0x73611785a2838f 0x71e17381c709cd 0x4a0f8c1f10631 0x12f2009c0b50752) (w 0x1e6c29c422f8666 0xc840b784268667 0x8cc254821d00a2 0x71c12281830412)) (q (w 0xd74077800e82df 0x1ffc03b8446838f 0x180c3b586d10476 0xd861b089368477) (w 0x1046390854d0961 0x9041d8824510a1 0xa320b7c16f0a26 0x226442241ad835a)))) (q (q (q (w 0xcae2a9832a851b 0x1ca2213c08d001d 0x111e0b785130fc6 0x1ae419080510965) (w 0x19340a98249003e 0x111c39c88390a26 0xc820b7c77d02de 0x39405e80c30176)) (q (w 0x1b7401f83d9048a 0x1464302857302de 0x2124190403f8de6 0x11bc16382cf1176) (w 0x24fc02c83d902e2 0x120412284a90306 0x5bc1ec8063007e 0x16649f800e807f))) (q (q (w 0xa7a05dc36511d5 0xa2c144835103e2 0x1a9405d8595101e 0x1e5c00086050b5e) (w 0x262a05dc6030ed6 0x152c31484d303f2 0x1df2061c65f027e 0x4cc05d403f807e)) (q (w 0x268405e846683e3 0x18c12280df046e 0x14e428640bd827a 0x3a167c25704c6) (w 0xd460a2893512da 0x1afc32381390475 0x1cc04689d48477 0x2360a680a9014e))))) (q (q (q (q (w 0xfe0e6803f05cd 0x23141a7852f09e1 0x73611d8706829b 0x60c1f2820501a9) (w 0x1ae41ec849f01ca 0x5bc01f843f0492 0x35611083ac807f 0x5d40d582050305)) (q (w 0xfe01f82e682df 0xc82008c5150021 0x18c35c801f02de 0x89a0b7c249087e) (w 0x91411b4175889e 0xfe01f823b8312 0x1ea2124c0db0cd5 0x14da1a7c3d7048a))) (q (q (w 0x62413443658a62 0x1b641c2800e875b 0x154c3b0850509a2 0x10ec40043e5839e) (w 0x113e0c48236888f 0x178a22fc9970a95 0x25ca233c883123a 0x119c144828b0d0e)) (q (w 0x1e5c48d881f0b2a 0x40f881330dea 0x7c628c86030ed6 0x8cc2a583590789) (w 0x5fe0bf809286b3 0x164c237c7e70449 0x126609e82068907 0x4cc24780bb0a31)))) (q (q (q (w 0x5cc01f86070177 0x1264326449f81e6 0x127c28d85130cca 0x146430285730dba) (w 0xd6224cc03f091e 0x1264303435988be 0xa4416244998156 0x14fa24cc49905ce)) (q (w 0x1f8c362449f85ca 0x1b02254c4990a26 0x1f8c36444b18fc6 0x126416286c08967) (w 0xd6224cc5150952 0x95c31944a98a12 0x190c10d892b0cea 0x12f60a9824303a2))) (q (q (w 0x18ac0fb83711401 0x15cc0e884bd0a12 0xfc24785190c0a 0x90c25481d0897b) (w 0x145424c85130e16 0x8e40f181868933 0x143c26dc5770a96 0x69c1d8850709e7)) (q (w 0x126601f849909f3 0xb9a0f0c1e1030d 0xd2c16044998932 0x1a0c1f986ab12e2) (w 0xa2c14487c5068a 0xe5227dc9dd04c6 0xffc49c819903ae 0x13b425a872289ff)))))) (q (q (q (w 0x14063f1896709a6 0x140e35485c5021d 0x8ac40883fd044d 0x21c281864b016e) (w 0xd8c331862d0246 0x13b41ff893d065a 0x134c27184e51286 0x436a812712ce)) (q (w 0x35427f432d83ea 0x12d439183f30886 0x1264238836b12c6 0x17ec3b186050b1e) (w 0x18042f986030ed6 0xfc0fa848f0a32 0x35612c825f04ae 0x192c1ae86a90a01))) (w 0x35606a86630c72 0x110c1b0843702e9 0x12d41b5800107b6 0x2eb))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,3136185199805092503558),(2,972895731307782279),(4,1013416027151532104),(5,8892366595151787262145),(6,1745097),(7,14631420108),(8,1013427578131193977),(9,67963434172373460583078148600001634325),(12,126033911301106454944661576),(15,12953116712),(17,66800826099900788803485832),(19,116561655931021),(20,1728678),(21,990910679573217413),(22,954875284611965093),(23,12986944724889437282336),(25,111229993457177056246308912),(28,11946500231),(29,569512871704852527901645709457),(31,14228070440),(32,126039814817694329013182484),(38,53198639737299335484858408),(39,7564070381167729320071),(40,9799016488),(43,118757793079429),(44,118761685893324),(46,106110388863028),(47,9731907624),(49,13490004008),(50,4381527900321739766191606574661673),(51,262466260059102798556430442500),(58,1013422626704695429),(59,7646777934906457516293054781685792),(61,41875144485144063628145144922815725621),(62,7120983691141314945055),(70,37388959476645562440304785052983689337),(71,69823804974946434722029711),(72,123708950962311),(73,89464975092337560468635655),(76,1044962122311262409),(80,15101239497),(82,7674638256168252833927),(85,126458870571104),(86,116010960257179),(89,20771337599837721755893946054090997764),(93,2454451368530843888219423401910303),(94,110511590187048),(96,117108525670534),(97,500937186782759196960427540898078022705182),(98,2072801),(100,10000310324),(102,15101255873),(103,131955757621360),(104,8486254462465070981161),(106,1240261636905588605685359129300696339352951260129580558817254130827292),(109,9298199462873922789500),(114,118760746188948),(116,7969898764533436227717),(118,774707107509543044),(119,120407261962397),(120,1126020867819806867),(121,16979255381),(123,995397782834741403),(125,477897147109524877472645136524),(127,5517045693220848859899575601864712),(129,1761493),(131,87421711720590),(132,15089819494550180372486),(135,76472675441731484377055377),(141,16175128769),(142,3914898765892843050495893643731025),(143,1085490668451602528),(146,7969961801733878481041),(155,37782510945682611572547601),(161,9445818456958303461533),(165,7121289991448763293841),(166,34714767393885434938667962935482419152891448508460),(167,1013428676367474808),(171,99135754568062822179741766),(172,117660696969302),(176,127558852731087),(177,5111761502976050173704969630416949),(178,16980517095),(182,1315079681447600132),(183,13490462760),(184,11611185192),(185,876630),(186,2158008162856980570959043253159433071794173200064179437599),(187,138002468020357),(188,119998431797099967476572166),(189,774709854475821097),(191,89464975227459293654884359),(192,32040297616812779986280454),(193,12349440040),(194,117658214146076),(195,1035923583015108649),(196,15503515688),(197,124258908225708),(200,8855234388183684874281),(201,12987070831177366765599),(205,117655865262144),(207,933479333066105051410921234449),(208,132506319429833),(209,131401304367238),(210,36573843402994766131306513),(211,15101255878),(212,121510330744989),(213,8560118009300698333224),(214,3910998008641085620268),(217,132506722296001),(219,12483674284),(221,132505916113016),(222,114859759342582636816474144),(223,187083263444624289205876826095885511722717800460189727),(227,968386080809410717),(228,126457260597391),(230,113950556612560633918660692),(231,132506655138011),(232,1581234),(239,112710479159430),(240,1035919733113798697),(242,88521222651934),(248,326704305398429584587493201399264718430239),(253,106114751782952),(254,132503634845736),(255,869298094524981393),(256,1139543211238015062),(257,132503634845841),(258,106114751766568),(259,1126031863674306719),(260,132503030833192),(262,1085494516742848671),(264,132504104607784),(265,132503030603816),(266,8855301943827497320489),(267,1080992019110232105),(268,127008090284164),(271,15101288663),(275,37480722203628425615786028),(276,14362280039),(277,11363433064927097757716),(278,846777896962129972),(279,4575283473770535567404),(280,34154552751087973879250964),(285,1892392),(286,132506655056079),(287,1515572),(288,126458199482470),(290,1515560),(291,8117526766915979214957),(292,9298199462873922502686),(295,5111711971772292256281481385705525),(296,124258908332187),(297,12349128836),(298,103371053684300245210218518),(306,15089999660526313381934),(308,16175128742),(311,12101573059248096878609),(312,16174817332),(313,4612100396326914007069),(314,1080984321119551632),(315,139100905914525),(316,563000535318700068),(317,114861382656086962585641004),(318,2810221965768340547662135049978047168525697077),(319,117655261069376),(320,229256563753020),(322,1949883),(323,1135011021691519029),(326,132506587201657),(327,3910993502291873857566),(336,1823994134176776196),(337,15101075613),(339,3579091735397427044381),(341,1085494518890438832),(343,68010121106634758943932573),(344,15034138720),(345,262470492369558262365773406226),(346,15385147560759206092853),(347,500916249433725888358710319855722331242540),(348,116008275722372),(349,16175079631),(351,3925101313739088668212658934113614508121653279),(352,309519165997544756919495245870),(353,783720903901175965),(354,1135039062526845120),(357,1085494518890496176),(358,1080987070301208701),(359,1085485162303037493),(361,15101239489),(362,17181761740),(364,1697925786579247149),(366,31435650370187261385113608),(369,137452846317727),(371,15436791929),(372,111225344855152481691770897),(373,15436791928),(375,968384431340322856),(378,127008761307271),(379,1044962122311327879),(380,1085494518152282312),(381,1035942826683719814),(382,13892837521),(384,171556556272752973185775304671694716318066261459019003430032408597),(387,37782510945678763281874961),(388,14430126281),(389,13489864788),(390,233104854450236),(391,12349153415),(392,1085486271211053192),(395,1008893187613794337),(396,15053020595190753755202),(397,77380550627778094438146249),(398,1085494518152233153),(399,8265109680521260826688),(400,9798992004),(401,1085494518286573769),(402,48060594305458320926867576),(403,9335115471766043205777),(405,16175079628),(406,11513353195649182242309301395174287141271754174009199641347527879166337054),(409,16980517021),(412,1139541008524222609),(413,126451421356105),(414,4868332964281059952614886513688712),(416,15503909057),(417,206716306792489),(418,14362476560),(419,5111763974927156791759565879345288),(422,968371787158249616),(423,123709487890472),(424,112160857628817),(425,500937685811321084694425352213793478287401),(426,14020088499305101885472),(427,7637744768020833730696),(428,1126031863674757304),(429,1153045213960806560),(430,118211392831647),(434,1139543212379766984),(435,132506789158952),(436,132506252288159),(442,12986944728738264948768),(443,16175079596),(448,93393689024843901089357865),(457,15503909065),(458,4095636594410358423596),(460,4132561606655657492524),(464,1139534965237276850),(466,123705729622151),(470,16175128616),(471,1013431426489106552),(472,15101255890),(475,968384434159198353),(477,986407079945412756),(479,1878069768452743188),(482,14430027955),(484,7969943785685497561233),(487,8302025743848468381855),(488,4612194975767178092576),(498,1085495069049102551),(499,1932095923363209242),(500,116011966808201),(503,52),(504,120410818732189),(507,1153027619291373608),(509,1711436583985127484),(511,111225344864155832655675433),(520,1085490663821090912),(521,1139498674708807752),(522,4169401061503622676497),(524,123709689569481),(525,8855473101505803051165),(529,2109610781212800345787967090106385),(531,981896879624298639),(532,130869171668525777130995720),(535,16980517071),(536,15638257704),(543,15638011944),(547,12987016787981569875985),(548,15503728680),(551,15503654952),(553,936836143399403655),(559,16778723503),(560,1139528367697264668),(562,1878069770600489028),(563,8194393093405153348624284020711456),(564,1080990919195885743),(567,119997251173943606910558214),(570,114852565035850290759737397),(572,9298285040064479625383),(577,419245490041708581165140276767419340677126),(578,137455128617137),(579,3925366737142386083887481578132847604015636511),(582,139104395829405),(588,8855473099851233402933),(590,8523368657784918917252),(591,99136086636484343516962823),(593,972878685320396932),(594,7969961814928219414660),(595,118761685786781),(596,1080990368836026547),(597,1153054008711315613),(598,2810220604639177159488268379147661565448323125),(599,4612122919274464018492),(600,139102582915136),(601,139104327958592),(604,9335178522161833042077),(605,1639371844329504812),(606,37222724842577739019397601643161370677),(608,1153060609001988160),(611,1135039610201538681),(612,9445818464106874413261),(613,633901169101698146527235145905),(615,9445872489157440684189),(616,77380513806356338425209040),(619,17181556940),(621,1126026364035940393),(622,1085495069049110703),(623,94568671584401),(627,17181835479),(633,1126026364841418793),(635,636374026791797746632246788232),(636,126458938449961),(637,284378991100972239764890463420377219726654304996892703),(638,117661972242516),(640,7464553204347507427549739490279472),(646,16913186940),(648,113260906021007),(654,1139531116677685405),(662,309519165960660268824102510624),(664,9335137995815655211208),(665,657605269384102008),(666,990909030104408212),(667,16980517084),(669,139102986444957),(673,8322211925),(687,279803768797938281253037219872),(688,10671595667),(689,1751958533056086060),(690,1787965337157812228),(691,563000535318700052),(692,14352044320389790793794),(695,229252201357332),(696,3514653),(697,3547445),(700,3481873),(701,127008694264009),(703,1139529467276009619),(704,262470492037476332793191841836),(706,3350821),(708,3449129),(709,3481897),(710,2695465),(711,3547433),(713,14610298723676822274079),(714,14942340130748496445506),(715,1819512527466643500),(717,4612122911576070422557),(720,17181761743),(722,123314344747336099095494722),(726,11806353092076122742801),(727,3547457),(730,103669558433004410817028104),(731,3449161),(732,3481929),(733,3514697),(736,963850593599782998),(737,14610298737421724516418),(738,1008892638194090080),(739,15503655084),(740,132506252402833),(741,3449173),(742,1153045213624377377),(743,279805582297442755326731616278),(745,119860593524856),(746,132504104140887),(747,3136239255646682480669),(752,8302025743848468701344),(753,4464580475937247166496),(758,7969898751339095294098),(761,3481969),(762,47834460495901),(764,2398346974700163596320),(767,4612122919273994256444),(774,4612122918174146920480),(775,3416373),(780,9445872482560236699808),(781,1581222),(782,118760209113224),(785,1080969473349263401),(786,113262650851471),(792,138002534891663),(793,106115489988768),(797,1535760461839237140),(813,990895282651799685),(822,15436021847),(823,1884247),(826,106115355779217),(827,14698602694),(828,981886984019656846),(829,229256563695693),(830,16779108527),(831,6789122481386284957816),(833,123709823721617),(835,14905446628855839596585),(849,7896071240446439505981),(852,139103053660317),(853,123709890871453),(856,1013428677709635731),(860,1581203),(861,72846562344937562689806512),(867,123709353599112),(871,563003286044024861),(874,11806425149670160670752),(876,1044962122311327951),(878,1387155418836803613),(880,119311306784854),(882,80273342496888),(883,86321663099000),(889,126456723087424),(903,981902380337037398),(913,139104060407996),(920,16175128711),(925,3383639),(926,3416445),(928,4612122919274396745760),(929,66196547657539709675143308),(930,544759509646406076895413289100),(931,1130524467246309524),(932,139104060448981),(933,123709488226505),(934,119858781192347),(935,4888605473991654558326919414390929),(936,972883634733441160),(937,119305065365576),(940,101712879157288),(941,123709823844545),(944,140754267545831),(945,3416405),(946,3579091739247865626644),(949,3514721),(950,29319919527907518755242016),(953,1387177408263987241),(954,29319845655362830996938769),(956,118761685852295),(958,126458065264724),(959,87421711761550),(961,1153027619828400287),(964,446499651663900788226638423720145010892808),(967,111225344864159682557190192),(968,29319845709414272392757277),(969,279807698175895012607363776544),(970,11806479192865823432752),(971,12986944727088862855199),(972,990909029164671124),(977,4464580475937112850464),(978,101165808287765),(979,139104395894989),(982,563000534983155732),(984,12987070831177568362525),(987,972888031169249425),(989,208922041360444),(991,127558517137613),(992,8892402627796627202224),(994,11806208974137992667153),(995,209460992057380),(999,1153045214430625977),(1001,732931838440609541394807521321),(1002,257520848090887012944982867976),(1003,257520848017045989606123896840),(1004,257520848090832965900962103304),(1005,61151627840759837748313717404443615249),(1007,5903674256201889120376),(1008,563016480854868028),(1009,2072769),(1010,1139538264241840329),(1012,1697903792789823493),(1014,1531277205324603421),(1016,29319919527907518889558048),(1017,1531292599292960788),(1019,4612122919274463854624),(1021,16845750444),(1022,12986944727637813633041),(1025,8560212598639050236040),(1026,102815075917981),(1027,9445872508951737270448),(1032,229254349103124),(1034,968384431541878929),(1036,123708950962321),(1037,1139548159443697837),(1038,1013431426018943096),(1039,12986944720490987782175),(1041,4612100385331260817440),(1042,1949915),(1044,62870636653085369849487502),(1045,945843343459516563),(1046,117108659953811),(1047,235299515310100),(1048,4868332964281059952613237246247048),(1050,563000536660877341),(1051,37782510954696408232853535),(1052,68725181423645),(1054,113260906135695),(1056,1878069769794920477),(1057,72845455265533977341075592),(1058,138553901154425),(1061,106115557081245),(1062,68312426258419626032734356),(1063,1697925783357923348),(1069,118759605141637),(1070,8117526774611486638166),(1071,15101255893),(1073,1035937873579024425),(1077,2056358),(1078,132506990731460),(1079,15571148975),(1083,2048111),(1086,1013429776952729720),(1089,4464580475937247068192),(1090,17181843628),(1091,1080973869852729385),(1095,123709488177287),(1096,981886984556634247),(1097,139104396042404),(1098,990910679573217301),(1099,118760209121428),(1100,2072817),(1101,117658348363806),(1104,1711436584052072507),(1106,141304223629376),(1107,141295566585920),(1109,7969889742489767706758),(1110,1085494518957662409),(1112,11806479192865621934111),(1113,1135044560554819776),(1115,140753663484115),(1116,72845418376549429549342860),(1118,15089914069593136472110),(1119,8560257638483816398993),(1120,132506655056073),(1121,1949923),(1123,117661166936136),(1124,1139532215585316984),(1125,1085487370991116408),(1126,8782540869556344792471200375939080),(1127,972894630453903517),(1129,127005539582084),(1133,127008090284233),(1138,72845455265533977341075596),(1140,2150098845719447346883892655210500),(1143,4464580493531446640672),(1145,1000352269719158943043914375200),(1147,37782510954692559136620573),(1149,8302025743848065704081),(1150,1878069770600489020),(1151,14497276051),(1153,279807698175895011507852148768),(1154,1085473625417842847),(1157,8302007723402242293917),(1161,11806425149670295044137),(1162,1153054010859135136),(1163,1711436585125765173),(1164,1639378441399312428),(1165,12986944723789791436832),(1167,927833343197962384),(1169,9335178530960543432861),(1170,968384431474770065),(1172,1013428677710028948),(1174,139102651064477),(1175,986407079945396372),(1178,14698143901),(1182,111225344864159680946511889),(1183,14698610903),(1184,16175128801),(1185,111225344864159681416273961),(1188,72845344589573134576918664),(1189,16980517039),(1191,11363487112520941248532),(1193,16175128774),(1194,16980385985),(1198,1387177408666705956),(1201,111225344855152482161532969),(1202,16175128615),(1203,131957369077952),(1204,2097336),(1206,113810192195729),(1207,59243416400319521383055493),(1210,2097263),(1211,1139548159443574941),(1212,111229993457177054635630609),(1214,15101255827),(1215,702630269400293429),(1217,2097371),(1224,963883583378350223),(1225,99135754568056224505733137),(1226,99136086609449551411879953),(1228,131956429291631),(1231,1040423332942479480),(1232,905324690909929605),(1233,16979525696),(1234,9335178528212234002589),(1235,110510717608056),(1236,1139532216055480440),(1237,89464347903048400192700433),(1239,1873533183275270192),(1243,15503655047),(1244,9224362942036186472595),(1245,139104395894941),(1246,139102583947384),(1248,11806479192864413949969),(1250,15503605895),(1251,1002763471934451529142858489922),(1253,4464621008333759127584),(1254,126035128763687424691183637),(1255,123709353918621),(1258,981902380337037433),(1259,963850594338021462),(1260,12987070831176427577376),(1261,1878069770264780853),(1262,96718677764131257546350633),(1263,12349456556),(1270,132506654974148),(1283,127008694264015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507139,get4 s2507139 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507139 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f8c361899907fd 0x13940ba84ea86c3 0x259c1b5851b09a6 0xd840f787e30d86) (w 0x1dac2fd87630932 0x146430085f30c06 0x1f8c35e803f091e 0x7be35484b882eb)) (q (w 0x1aa41a881df021d 0x250c48c84ec86c3 0x259c2b184d30bce 0x88c145828902d2) (w 0x1aa21edc1f51226 0x1f8c4b3850109c6 0x192c1ed825707fb 0x18042f985af0176))) (q (q (w 0x7d43f183c102e6 0x146430285730dba 0xf6e24c803f091e 0x19741ae846903dd) (w 0x1b5419681270c8a 0x1b741c987e30a36 0x3541fe864483df 0x1b741ed81ef04ae)) (q (w 0x15cc2d785fb03ea 0x146430085f30c0a 0x12641c9803f091e 0x188c043836081ab) (w 0x134c271812309de 0x19042a5846903ca 0x5d43f6836b0cb2 0xe4c06a86c30d7a)))) (q (q (q (w 0x17ec3b184990fc6 0x123c28c86010be6 0x92206ac51b007e 0x1b320bac2910176) (w 0x35439081750682 0xf040b9803f0932 0x5d61a082c481ab 0xb7c18241e58a4a)) (q (w 0x3520f7c363008e 0x7c206ac49903ca 0xfc1c984b3110e 0x1cd438e872b0932) (w 0x1aa44d241e581aa 0x15cc36e864f03e3 0x138c44385190c0a 0x139c2a58393114a))) (q (q (w 0x126401f81e50cce 0x35606a87350a36 0x79600783c50741 0x35429281750931) (w 0x92623c823881ab 0xec4162c5070a1e 0x35424c80c5019a 0x146c17181f081ab)) (q (w 0x118c24b87e483e3 0x4f40f8849885bf 0x118438680bb0cc2 0x18142b984b10dba) (w 0x1454384848f0a32 0x17ea05dc0d5007e 0x19220f8c40313b6 0x7c43608839097a))))) (q (q (q (q (w 0x145424785190e12 0x35405d850d007e 0x7bc27d86ec8177 0x164c0a682c108de) (w 0x1e541fd828b0512 0x15cc39e85bb0be6 0x180416c81850b5e 0x20e430285fb0c06)) (q (w 0x1c34369848f0a32 0x314286826303ea 0x145405d80110d82 0x2320a6c0d5007e) (w 0x24f41af834513ae 0x234a046c48f1286 0x134c2a5850902ee 0x2c408881c3011a))) (q (q (w 0x1aac4ea8079109e 0x146430085f30d82 0x4840758935091e 0x118c04782c30dda) (w 0x20e40c281230022 0x52424c80c50a1a 0x14540a686610176 0xd12008c0d5007e)) (q (w 0x1bb40088819033e 0x14540a686610176 0xfc247851901aa 0x242c04c89d48023) (w 0x24d400883e1092e 0x118c2868839030a 0x2ec0a48499018a 0x35428a814d0cc2)))) (q (q (q (w 0x461f780d5019e 0xa74125828b037d 0x23628c86050b5e 0x23fc3bc80c90571) (w 0xf6411f83c701ca 0x32649f82ae8177 0xf1c1e5850709b5 0x81c14183fc819f)) (q (w 0x4cc323865f09be 0x272c31481270272 0x146c0fa86fd0b5a 0x18042f986050b5e) (w 0x44381848f0a32 0x21dc27640d5807e 0x4438181f5091e 0x8ba072c51b007e))) (q (q (w 0x96412f808d0516 0x23624781f5052a 0x23432f80c3040d 0x146c368870101ca) (w 0x146430085f30e0e 0x191c01f8703091e 0x197a046c01104c2 0x220c0938133040e)) (q (w 0x1c0c0fa848f011a 0x44383851b007e 0x95c130864707fa 0x1c1c0fa86fd01aa) (w 0x123c28c86010be6 0xfbc01f80110e06 0xc2427983ca811b 0xa44166808c8187)))))) (q (q (q (q (q (w 0x90c1a08358811b 0x1afc06ac1d10a12 0x33a046c011011a 0x141c28780c50492) (w 0x2341eb80d50762 0x212c319408d807e 0x142410d845f0cea 0x33e0ad824303a2)) (q (w 0x42c4b780eb0641 0x77410a81c30382 0x128a06ac0a90146 0xf40f040e590b6) (w 0x48c103886b0217 0x4404684fc829b 0x246c40f85948023 0xccc37c408d8f2e))) (q (q (w 0xc8c39441bf8c8a 0x59438b41c19132 0xf640e041dd8e42 0x23400881bf0383) (w 0x1464301876b0002 0x165c09987a304c2 0x150c0b982890516 0x7be100850c83c3)) (q (w 0x4443181650df1 0x7040f8c03f0926 0x144c0ee81ef03c2 0x7861f785430022) (w 0x80620881330f45 0x12240ee81330bf1 0x4412f81690402 0x5a60f083ef007e)))) (q (q (q (w 0x12240f881c103dd 0x138401e81868383 0x141c287854b0472 0xf3418481c883bb) (w 0x48c06d81dd83ba 0x22643358653027a 0x4f417184d681b7 0x198428d854d091a)) (q (w 0x36e06d850d0c92 0x98420881390f45 0x440e0803e83c3 0x78406d41c18a86) (w 0xa442a180110382 0x5a61f78169007e 0x7c446084c10e51 0x13a4453803f0912))) (q (q (w 0x130400841e18022 0x7bc26386cc83df 0x7be00884e9114e 0x2054377416982d2) (w 0x5fe018817f0b8a 0x205437789650125 0xc40bf85c50e2e 0xc5c32587730906)) (q (w 0xa7c00081270266 0x18142d7858f0ae6 0xfc41c80110a32 0x5cc089816904c6) (w 0x100c41140938782 0x1bba089c2630266 0x124c38b817f9182 0x4404982018912))))) (q (q (q (q (w 0xac40b4803f0226 0x1f82049c1690226 0xd32089c2630806 0x249418482158a1e) (w 0x1994431864d027a 0x98c411421b8912 0x80c3df87c0845f 0xa14461800f0c4e)) (q (w 0x124c24088251182 0x58400884d9007e 0x20e408984810436 0x98c3d680b10126) (w 0xfc201822f0276 0x59c3e3416182d2 0x1841a8827d0a56 0x18ac32486610dda))) (q (q (w 0x98c14885250022 0x120424985150806 0x49c09d81610226 0x100c3d680b1045e) (w 0x5a4131803f1072 0x5dc19041138126 0x1cc424a886f0ff6 0x71c07580ab1166)) (q (w 0x16bc14f81270242 0x149400885190c0a 0x20e432582630522 0x44c049866302d2) (w 0x44c008803f0402 0x24e1f781130562 0x12aa089c1a1001d 0x19340b0c55502a6)))) (q (q (q (w 0x23f42fd41778d8a 0x66411087f28343 0x9ac12e81ad03aa 0x1d8c302858f0342) (w 0x1af20d0c5190bf6 0x5dc0d6c1b31182 0x68424084890926 0x5cc008803f1072)) (q (w 0x9c400841a18782 0x24c0d083ee838f 0x44274819b02d2 0x47c36141698126) (w 0x24e008809302d2 0xe6208fc32f0731 0x5a62958529081a 0x68637788c10561))) (q (q (w 0x3142a484d91089 0x24c100c0110aa6 0xfcc1eb84568437 0xa2414583990a4e) (w 0x1cf41c2832909d2 0x14aa117c5190bf6 0x18142d7829f0b9a 0x1f3a11fc5fb0e7a)) (q (w 0x17ac25d852707e6 0x54116816d0b0a 0x7540cc819d02ce 0x95c131825b051e) (w 0x163c39e822f047e 0x13a428c86050bf6 0x86c28a8173007e 0x3c1c283290a12))))))) (q (q (q (q (q (q (w 0xaec2a985470a3e 0x5a200ac0110126 0x17ec39e801109d2 0x5a614582890a32) (w 0x5a40b6c26307dd 0xe14351823e82d3 0x5a4330832b0286 0x442a985150a32)) (q (w 0x132a0a1c2910126 0x13643b082ab0936 0x50a0b4c38b0aa6 0x2a00ac21b002a) (w 0xec2004c00905fe 0x9fc2a985470a0e 0x5428a801109d2 0x147c089400b8126))) (q (q (w 0xf942a388630a0a 0x4415d8553007e 0x5a437640158902 0x122424980150482) (w 0xdda00ac011007e 0x145400a800b0372 0x36a005c0110126 0xa4409c80938266)) (q (w 0xfc0088411053a 0x18142d7829902da 0x44e28a800b0a32 0x125413484b50fa5) (w 0x17ec2c7873d0a4e 0x4401f85190c0a 0x1b1426c88c30806 0x7bc00886c30a26)))) (q (q (q (w 0x144c0bb41438226 0x4408d883902d3 0x44c0f78143038e 0x20e40b480108227) (w 0x16bc0b682988287 0x44a0b4c5190c0a 0x5a600581690402 0x154c2a484d90de5)) (q (w 0x152426c84e90012 0x2613f80110aa6 0x44c28a84e902d2 0x12541f241138022) (w 0xad413189ae82d3 0x1c5c00581c102db 0xfbc01f81130912 0x4446081f08333))) (q (q (w 0x5fc0b683ee8373 0x124c00581990372 0x5b6008803f0226 0x66646083650df1) (w 0x59c15a88930a19 0x183c28a82230e12 0x4416782990b4e 0x5b417383ef0016)) (q (w 0x78441c81768017 0x13a40d686c500ba 0x124c24484810022 0x44274819b007e) (w 0x2e089800b00bb 0x2c08985150029 0xa2404685968017 0x44e14880da802b))))) (q (q (q (q (w 0xe3c1ec88ab0625 0xc40df84a100c2 0x18dc0898483002a 0xa5c14988990ca6) (w 0x7b40f481f302e6 0x1b7400086030ed6 0x36a00ac6050ae6 0x5cc0088467011a)) (q (w 0x180c3b582910a2a 0x18142b986dd0002 0x24a06dc03f0a32 0xedc45f40938522) (w 0x5b614680108227 0x11d423288a1023d 0x48a08fc73d0806 0x2aa0b9c15103ba))) (q (q (w 0x7b40f484e9023e 0x440b685190bf6 0x2ae1f7803f0016 0x1bca0b6c25d0a55) (w 0x2ac0f78143038e 0x50e2a688068157 0x44e41c81130c99 0x19ec45083990a4d)) (q (w 0x2ea0bbc4030e7a 0x50c39482e70226 0x1740f9862f071e 0x2ac240848910c6) (w 0x2c0f38011007e 0x5404980da8157 0x440cc83ef0dba 0x15cc28a80ab0016)))) (q (q (q (w 0x5601f85190c0a 0x54049c1650a19 0x7bc20880ab0022 0x5dc2fd40158022) (w 0x2ee0f481ed0a32 0x36e28f89ed001d 0x36c00784c30d75 0x21bc459851f0ff6)) (q (w 0x125411e85250366 0x2c0f380ab09b2 0x5405d827f0022 0x1454274803f0016) (w 0x257447440bb8022 0x27341818195008e 0x98c3f483bf016a 0x254c1f7817f05b6))) (q (q (w 0x13a418f87190dae 0x18142b985fb08e2 0x5400586030b76 0x1c2405580110a32) (w 0x5601f85150176 0x2ac00881b90125 0x100c13c4093802a 0x2c00a819707de)) (q (w 0x5402e8093007e 0x2ac00a84930342 0x18ba00ac011007e 0x7cc00885130b92) (w 0x17601f80150016 0x17400881690029 0x79c16582e700bb 0x7cc02e83450722)))))) (q (q (q (q (q (w 0x4400a800b007e 0x145427480088017 0x2600880150016 0x154190400b8efa) (w 0x80c04380eb0152 0x137c09080790712 0x4fc1a888050246 0x17614482be802b)) (q (w 0x174049c0150cbd 0x22b429586eb080e 0x178c3d181e91186 0x13643688701037a) (w 0xa440e685fb0e7a 0x1c1c13185ad0c52 0x2c301876b02ca 0x18142d786fd0022))) (q (q (w 0x176004803f0a32 0x18a402e81330125 0x73438382630b5a 0x2c30285af02ca) (w 0xfc37e85190022 0x1bec1f782910012 0x3a02ec5150012 0x250400540938992)) (q (w 0x13f202ec01100ba 0x124c37580111182 0xfc02e84890dfe 0x73c049403f8012) (w 0x1afa02ec4d90aa6 0x2c004803f0236 0xcc2a440098022 0x40c004400b852e)))) (q (q (q (w 0x14dc20b800e8023 0x1da019c7a7085e 0x1dac13387b10816 0x12a4119403f8c06) (w 0xfe09c803e80ef 0x1e8c14e828b04c9 0x207c18c85950d0e 0x16bc24981931162)) (q (w 0x180c3b589d90c0a 0x32c19040938686 0x252421380a68157 0xdf400740a7827e) (w 0x2ee1098949014e 0x9c13b81df0221 0x125443684dd05ee 0x21b206dc4c508c6))) (q (q (w 0x224c25f80db005a 0x25dc0c1402d8a62 0x1cdc1f982450a36 0x1c407640db8806) (w 0x4fc05d40ed80d6 0x36c49687048207 0xf1c1e086e081b7 0x46e38281138736)) (q (w 0x4fe19d800d0ded 0x50e1cd80bf0939 0x36c32884050235 0x596063885c81b7) (w 0x1c141cd86510782 0x1cdc0b4c4030816 0x5a206dc3f301b6 0x14dc399416987e6))))) (q (q (q (q (w 0xb7c36c81e482ef 0x5fe1768463092e 0x13c44a184d5044d 0x16ac30785f30456) (w 0x7d41b586d50b4e 0x5dc245813904c2 0x194400686f70dc6 0xfe43938737125a)) (q (w 0x194405881430812 0x24b4370885d0056 0xfcc1e087050736 0x50e0b4873701b6) (w 0x95c11083010bb5 0x12441d3855f0896 0x50c1d486f706d6 0x5de0b4873701b6))) (q (q (w 0x6d404585610cf1 0x23320c9c51d021e 0x4c08485bd008e 0x4cc0bb843d0b4a) (w 0x108c31a81930cd2 0x1cb41f980b10752 0x19440b487370dc6 0x12440a181f5080a)) (q (w 0x1ccc37b836b01b6 0x177c2f983528027 0x11042af844b04ae 0x426399836b0922) (w 0x183c2f9894f056d 0x5de0fa85a70b56 0x1b5414e828b1179 0x42421e85a502ee)))) (q (q (q (w 0x1b8c39683f30266 0x12440fa840107ea 0x5de39b873306d6 0x201413b881b036d) (w 0x4f40c9c51b08d2 0x1bdc00981770cd2 0x36c220829107e6 0x101432881690e6e)) (q (w 0x5fc39341958286 0x1c9c0b48737032a 0x5a41f981ba82ff 0x19a20bfc17f032b) (w 0x1bdc00981770836 0x50c202865102d2 0x4e0bf80db08e2 0xf64238851b0185))) (q (q (w 0x5fc0b4873701b6 0x3a009c1950026 0x1c12007c37b070e 0x8541e340db90be) (w 0xf5c22c893f10fa 0x87c2e9414382aa 0x55422c8379070a 0x4c38f816987ae)) (q (w 0x914252417787e6 0x116410f887c82ff 0x85a0cac3d702aa 0xe5c3df80750432) (w 0xf1c06485e10a16 0xf5c0aa8459034e 0x1c7c0bb8143032a 0x5fa064c3f30026)))))))) (q (q (q (q (q (q (q (w 0x3240bbc24510b6 0x4c38f83d702aa 0x5fe36e87048193 0x31439b840f01b5) (w 0x32432880130e3e 0x72417d80a28027 0x101429d86508193 0x162c2dc878881b7)) (q (w 0x66603e8668832f 0xac05f80050641 0x1c141cd86e110ba 0x4c36583f30782) (w 0x4c365873701b6 0x592002c71f07e6 0x102c38286510736 0xf0438f80050806))) (q (q (w 0x103c08d400587e6 0x4c36589550e6e 0x129c328402b800a 0x1b2c00283d70056) (w 0x22e42e940058026 0x10bc4d485368027 0xce01987368057 0x1cdc21788c90a6d)) (q (w 0x5963f1873681b7 0x8e20cdc8b111e5 0x7241e6850f0216 0xf543a580588217) (w 0x68641c870480b3 0x93400b833100cd 0x15c414d8101020a 0x20bc0fc81eb0b4e)))) (q (q (q (w 0xf442eb82731082 0x1cdc130872d0e66 0x19e0858122802f 0x682080c8390e6d) (w 0x19444d187370226 0x42e41a8704820b 0x4e400287910235 0x1ccc38f86f706d6)) (q (w 0x1da0d0c1050ca2 0x141c0614077848a 0x5fa061c3d9078e 0xa7c2d3860f001a) (w 0x4e4399807703ea 0x1c7c082865104c2 0x4160d083930342 0xd3a066c0cd0d95))) (q (q (w 0x5fe08280770312 0x5a0d0c14900cd 0x19a405b80c50256 0x1442f81a10e0a) (w 0x4140bf8651019a 0x31416283c6802f 0xf5c0668291002e 0x10fc18a4017820a)) (q (w 0xb241bf83c707d2 0x164447897d0642 0x5c2bd80c307ae 0x1c140808899020a) (w 0x1dfa00bc6510226 0xe8c07583cd0392 0x1f603e870480b3 0x19a425386cb07a6))))) (q (q (q (q (w 0x1bdc00b86cb0836 0x40620d8016819b 0x127c12f81790b25 0x1d8c2db86d5053a) (w 0x17942ed85dd0b5e 0x4043348133089a 0x33403b81f50236 0x1b8c002873306d6)) (q (w 0x1bdc38f87270e5a 0x8442aa83f680ef 0x4063658017019b 0x5c365815300cd) (w 0xf4c38281990202 0x5c25386cb0dee 0x233440840678d96 0x4ec3fe85e50bb6))) (q (q (w 0x406245804903e6 0x14744a584cf0ba5 0x322082c42f0a9a 0x2ec0768677009a) (w 0x1832026c80503fa 0x13431a836d0276 0x144082873704c6 0x1409e880500b2)) (q (w 0x13603386f7002e 0x1661318133060d 0x252433b83570ba5 0x17c0a8803b00e2) (w 0x60c10480590c6a 0x13433480db048a 0x19c37b8017000a 0x4040b986348077)))) (q (q (q (w 0x1bdc3938017000a 0x19c01d83d30e0a 0xa042d3819a809b 0x271a02cc2630266) (w 0x16dc0ab87d706aa 0x177417280470e7a 0x16404682a10bb6 0x98c2b380b50172)) (q (w 0x134334813301b6 0xf4c382803b0916 0x5c39686e3000a 0x11e03386f70e4e) (w 0x2c431a81510249 0x46c06d85670202 0x1dc03380470076 0x1c9c00b80050dee))) (q (q (w 0xbbc00b403b8e3e 0x5da01dc03b0186 0x5c01d815507ae 0x136058856e808f) (w 0xee02384f90075 0x1f8c0ba40478476 0x65a033c6cb0076 0x1ff448185df09a6)) (q (w 0x12441b580490276 0x10b41a8407783ea 0x18d400b8339064e 0x1c7c399846300ee) (w 0xec0ba80050076 0x4cc4cc890280ef 0xdac00280770cd2 0x7d438f82910922)))))) (q (q (q (q (q (w 0x11c37b80670e66 0x83426e884a80cf 0x5c01d8463092a 0xb401d407780ce) (w 0x5c496813d00ce 0x1dd400a8634805b 0x1b2c016873704c6 0x1bdc00b800500ee)) (q (w 0xb603380470e3e 0x19a4365811300f9 0x23203bc6f7005a 0x1cdc02c82b50bb6) (w 0x1bdc39686e306ca 0x1408987050266 0x19c023871f0076 0x1603b802d0cd2))) (q (q (w 0xb60d382f31039 0x11e01d80170286 0x174c0ca827508b1 0x86403a8a07103a) (w 0x5541eb803b008e 0x5a2023c017000a 0x5c0028047005a 0x236c01d40058076)) (q (w 0x48a002c00507b2 0x344de401781a2 0x94127402d8e6e 0x58c16b846d109a) (w 0x1b2a012c0c10642 0xf74494403b82ca 0x1661b584ae808f 0xd22033c0050451)))) (q (q (q (w 0x174a03ac079099a 0x118c023802505ea 0x1417540258842 0x50442582a4808f) (w 0x1e6416832080ef 0x1e0c0a381fb0c31 0x90c365407d8aa2 0x11ac0b881b6811b)) (q (w 0xecc1da8251011e 0x118c06f81210246 0x141404740bb8862 0x2ec3a8408f8cfa) (w 0x10ec33481470eb2 0x2ee36580050e26 0x3ac328840b026d 0x14402f86350242))) (q (q (w 0xdac02380bb0183 0x19a40a387330dee 0xec00287130876 0x30407340bb8d96) (w 0x1bdc1b5844107c6 0x1c4c21d8669028e 0x1d6439980bb000a 0x37a05dc6cb0076)) (q (w 0x102c32880c1818e 0x176418284430086 0x49c2e8873b0b72 0x4fc2e782e104aa) (w 0x1ccc37b836b0e4e 0x30e22480050e26 0x2ec06185ff0e09 0xec36586f706d6))))) (q (q (q (q (w 0x1b2c0b787330eb2 0x30e10889048177 0xdb431a815b0559 0x95439d85d9088a) (w 0x1bdc108831d0e4e 0x10ec205812d0aaa 0x1438980c30cd2 0x30c06686508187)) (q (w 0x1fb405b863a8187 0x334328800d0e0a 0x18c1b381ab02ce 0x1d6405d82110186) (w 0x1f7a031c03b0d96 0x189205bc0bf0196 0xf8c28480b705c6 0x18740e880df0246))) (q (q (w 0x110400281470486 0xfb41de40b78d96 0x8428783e30e9a 0x7440728121003a) (w 0x2dc35c830f0642 0x1436581470486 0x31c1f1401d8882 0x1104002861d01be)) (q (w 0x44205bc1470486 0x212c03b81b7038a 0x51c0918805011e 0x14240e84077818e) (w 0x1dc0d484e30a96 0x1b9c01b810680ef 0x2dc03b83e301c6 0x11040028047003a)))) (q (q (q (w 0x7636581470486 0x1bdc17085b504a9 0x30438240778e26 0x102c32881530806) (w 0x1ccc37b843b00b2 0x90c33480050e26 0x6c07d85c6816f 0x1c9c35c830f0642)) (q (w 0x54c05b804300ee 0x102c3828651018e 0x19a421d80590806 0x1b2c37b8243003a) (w 0x1c4c39980630076 0x25fc185401b800a 0x201444886e6803b 0x10e06f8935046e))) (q (q (w 0xf63b2803d0239 0x51c00e82430085 0x1d4c46786508087 0x1ae419040638e0a) (w 0x10e021805b00a6 0x1b9402dc18f0cdd 0x49c38989a1046e 0xa9c3fb86b90ca2)) (q (w 0x10ec00687050806 0x19a412180050e26 0x100c205806280ef 0x6c021807680c7) (w 0x1c9a00dc03b0d96 0x17543894043863a 0x6e365801b000a 0xae203bc1530cfd))))))) (q (q (q (q (q (q (w 0x94a025c04b00aa 0x37c1de830f0042 0x1c143288153018e 0x143c1f984030816) (w 0x15448f402183a2 0x63c19080cb01be 0x1ae40a382e30cda 0x2de0e885090c36)) (q (w 0x1bdc399843b00b1 0x2dc1f180e480b3 0x8402c8669028e 0x14389803b0d72) (w 0x16604686cb0882 0x2de170848b0fb1 0x1438985d500b1 0x33c00e40598d96))) (q (q (w 0x51c09182e30c4a 0x14389843b0cd2 0xf205dc1d10a12 0xc8401880530006) (w 0x19a40a3801d1342 0x1c1417f80630e66 0x16c1904003801a 0xa9c32881531342)) (q (w 0x3438280bb0006 0x1c4c01d86b90c36 0x23400d86cb000a 0x1d84337400380b2) (w 0xc2aa81d10a12 0xe36580050e26 0x1ae400f805100ed 0x9b432886cb0eb2)))) (q (q (q (w 0x1f7a00dc0030076 0xc9200ec5610cb6 0x7e091812100ae 0xc60a988050295) (w 0x48c288850905c5 0x19a4018823703a2 0x95c00287130876 0xec136865102a6)) (q (w 0xc604686cb0006 0xb8c06381a90779 0x142428783e3057a 0x840e880e50faa) (w 0x1ccc1b581530882 0x10a2010c6b90dee 0x1e4c2f2839503b2 0x4c422382dd016e))) (q (q (w 0x1c4c02480210cd2 0x1ccc37b849106d6 0x7fc10589de8043 0x79c0108635007b) (w 0x6c04680310c66 0x9ac12e8257000a 0xec136865102a6 0x10a00dc6cb0006)) (q (w 0x1b2c002801b00ce 0x6dc40286508037 0x1cdc0fd820504da 0x95c3ac807d054a) (w 0x68a010c6cb028e 0x144423d847d05e2 0xc624b84630132 0x53411b89a1133d))))) (q (q (q (q (w 0x9b432882430d72 0x19a40a38021005a 0x1b2c00287130876 0x128a010c01b0006) (w 0x1e943b2402d81d2 0x100c399863506e2 0xb43a989a7007a 0x54c12186b90c66)) (q (w 0x8401d826d0ca2 0xbfc00182570d96 0x584328401b8036 0xc00d803b04da) (w 0x2fc05540038d96 0x8602a85328037 0x4a016c3470351 0x1d0c127820f1292))) (q (q (w 0x10ac0874013818e 0x110401680128077 0x6da009c0030522 0x4842e9808b01ea) (w 0xb60a282fd0246 0x19b201ec02b0e09 0x10e12282370312 0x1cdc1ff851b10ed)) (q (w 0x7d42d5859b0be6 0x14609c836b0daa 0x1bc1c484f70a95 0x22c442802d0ff6) (w 0xb602a81450246 0x2a44c184f51049 0x6c4107806d01f2 0x4840038055005a)))) (q (q (q (w 0xbe400b4007828a 0x1c190821d0472 0x5144b68123010e 0x1cdc20587750c6a) (w 0x3f40288733007a 0xc13080430bea 0x1e00287130dee 0x914114844f0e4d)) (q (w 0xeb43374017800a 0xcc21d86ce805b 0x157c2fa87330e0a 0x1c334843b002e) (w 0x1bdc001813904c2 0x174a003c0050e26 0xfc406381a90a6a 0x4f40c982068067))) (q (q (w 0x10ac220843b0cd2 0xcdc3cc403d8a36 0x1cc0ed80a30472 0x22c01083511062) (w 0x19a401d882d05c6 0x49c09d81330c6a 0x146c063803d0212 0x1bdc14889bd0856)) (q (w 0x194422080050e26 0xee0018017000e 0x16ac2f9897507fd 0xf60fa86f70daa) (w 0x7c283803307c5 0x18d4334896d0a8e 0xf4093813b0266 0xec39b855d04c6)))))) (q (q (q (q (q (w 0xc1488733002e 0x1c3288441000a 0xee02f81028067 0x49c02a806b0025) (w 0x19a44dd813b0c6a 0x194401980030266 0xb4019403d800e 0x272021c0050e26)) (q (w 0x16ac091857900fe 0x1241b681f30b5a 0x84039801280a3 0x20b4028863506a2) (w 0x1cdc13186f7027a 0x1c32880331376 0xe62009c0030086 0xa7c3b9852903d2))) (q (q (w 0x16bc2b9873d1162 0x14613185e50bb6 0x1cf42f4877304f5 0xbc2d385950c1e) (w 0x1fdc2038051090e 0x19a4131843b0e82 0x26ec39b80430026 0x1bdc001872d0dc6)) (q (w 0x1c32880050e26 0x47a009c03309d2 0x1db42ed81d303da 0x98c20183750fe2) (w 0x54334402f8a86 0x1dd431a802f0876 0x150c20182630086 0x1bdc00180130e0a)))) (q (q (q (w 0x1c32880050e26 0x1e2009c03309d2 0xe240398453007a 0x1944099866906a2) (w 0x4ec31a8033000e 0x61a01ec0030026 0x43411c833f13da 0x38401080eb043a)) (q (w 0x2394373803d07c6 0xec039838908a6 0x18d4334893506a2 0x4c093813b0266) (w 0x110400386510066 0x34003c0050006 0x18d440185d28027 0x138c24b8477134e))) (q (q (w 0x169c0c3882b0b5a 0x22440f180b10ca2 0x21ac2b388390032 0x151c12285070a42) (w 0x98c4c189690a92 0x26f42a184030aba 0x10ec33480130e0a 0xa4422084350872)) (q (w 0xbfc00287130006 0x4e447b4033800e 0x98c20188368077 0xb1c06a403d8a86) (w 0xd440398383009e 0x1054058863500c2 0x19a405e813d0ace 0x98c01d8651007a))))) (q (q (q (q (w 0x4c38285430806 0xc14887330066 0xce00380050e26 0xb60028713005a) (w 0x18d42d680190b4d 0xbfc21a8439002a 0x98c2018033000e 0x150c01688390ca2)) (q (w 0x1c4c00180130e0a 0x59c13e4015800a 0x83c3fd848504f2 0x1841a880a71086) (w 0x54017813b0c6a 0xa4409e89351196 0x26f401984e9000e 0x194420185670162))) (q (q (w 0x1c142a1802d1072 0x1438980030026 0x4cc21d802e800f 0x1c1401680070cd2) (w 0xc01984e90026 0x116a001c0050e26 0x2843824007883e 0x2b403285d28027)) (q (w 0x560708121125e 0x6601b808f0129 0x21c4e282750e99 0x254497887c805b) (w 0x11641e7802d0036 0x524090812307ba 0x6c2908014805b 0xebc20e809105c6)))) (q (q (q (w 0x534091808f005a 0xf7400b80050292 0x5638280030e3e 0x1cdc11280b30a55) (w 0x5ac25a83350e92 0xba404f8081010a 0x1241b7809d1356 0x183c0fa84910e5a)) (q (w 0x16a42c485a70e7a 0x1b542d585f30af2 0x5c001871f0256 0x153c003402d84c2) (w 0xe7444a8224800f 0x169c3078459001e 0x574130812b0daa 0x54334802d0c6a))) (q (q (w 0x1ccc1ee86f70ca2 0xc38f82d30d96 0x1cdc3dd8705002e 0xb431a815d000e) (w 0x4ac36a85a70e7a 0x194413080150cd2 0xf7439986f7002e 0xc38f82d30d96)) (q (w 0x72c25640158e0a 0x81c10b807b0e8a 0xee41dd80250792 0x31c00387470d62) (w 0x540aa8421139e 0x1c7c38283dd05a6 0x65a003c0170006 0x1684318401592f2))))))))) (q (q (q (q (q (q (w 0x35c4db40258a8e 0x1634137402d8dce 0x21340be82bd033a 0xbe024849110d6) (w 0x17c415e85b704dd 0x134c2e9894300ea 0x1154017854b05c6 0x124431a802506de)) (q (w 0x118c077812303ea 0x740e180a8804b 0x9443e802101da 0x3ac07782a30d96) (w 0x7601681550242 0x7435584510b41 0x760aa814d0e66 0x9626983810449))) (q (q (w 0x1444070847f0162 0x6609180191322 0x138c1f981970619 0x1241b78019079e) (w 0xb0c00e801f0c6a 0x5340918463011e 0x98c0fa81550922 0x17d432882a30d96)) (q (w 0x1ccc001871f0dee 0x1438980070a86 0x17cc00a4019802e 0x1241b787c50b56) (w 0xd5a00ac1f50922 0x62c03881110386 0x21ac119818d01ba 0x138c2a585070a12)))) (q (q (q (w 0x1ac0bd846c803b 0x18d41d3824f004e 0x643348463002a 0x1ccc365854304c6) (w 0x3cc151815502c6 0x1c7c00b85f50ca2 0x1c4c37b80070006 0x20f4414401f800a)) (q (w 0x15242a5845510d6 0x150443e845c804f 0x29404b402f8a3e 0xbc2a384551052) (w 0x1c408881c3004e 0xb400e801f035e 0x118c00a863502aa 0x98c00c8669008e))) (q (q (w 0x194415186cb0a86 0x1438980070bea 0xc38f86f70e66 0xb54023401d802e) (w 0x194400e842508a2 0x1c001871f0bea 0x152a00ec0050e26 0x8407080b1004a)) (q (w 0xd7c007851f01e2 0x740aa849108b2 0x11c23180150c6a 0x150c13180190cd2) (w 0x17d432882a30d96 0x1ccc0028713000e 0x5c001871f0dee 0xf9c15983c2801f))))) (q (q (q (q (w 0xeac08b81150232 0x1cec2e586d51226 0x182c30886150b5e 0x159c05a852b0c2e) (w 0x64334800f07e6 0x194415186cb04c6 0x1ccc00385430bea 0x5c00287130e5a)) (q (w 0x1e37b80030e3e 0x1342007c02b1379 0x561bc8761092a 0x1c7c00380470aa6) (w 0xc38f805d0006 0x26f2003c047000e 0x31c2f640198142 0x1439b89bd0afe))) (q (q (w 0xc38f800707c2 0x4e2eb8012803b 0xf840a786cb026a 0x7dc001871f000e) (w 0x1c7a00fc0170e66 0x4c38f40198032 0x7dc00f86690252 0xc00380170e66)) (q (w 0xa1c0e181908027 0x155c12182ad0552 0x6400986cb02be 0xc38f80050c6a) (w 0x4e3288007002e 0x1a0c1f980a10215 0x57420987370ca2 0x1c17f871f0026)))) (q (q (q (w 0xc40a640138006 0x55400380170246 0x66001871f0026 0xf843ad831b0d55) (w 0x7e0aa855706b6 0x98c3e2804d0b4d 0x5c365801d0c6a 0x104c00f80190cd2)) (q (w 0x1c7c00982ff02aa 0x269c07080070006 0x10641b9851f1372 0x4c0aa890b08b2) (w 0x1c001871f07c2 0x1a4022809a8043 0x16042ba85650106 0x2e425b85690b86))) (q (q (w 0xf44450834b016a 0xfcc35582310a5a 0x15e409781f701fa 0x169c39e83fb0b56) (w 0x19a401082630f8a 0x1cb437186350032 0x7c36580a10e0a 0x7439982ff0826)) (q (w 0x1c7c00b801302aa 0x8a00cc0070006 0x1aac07086e70112 0x1841c6815507c2) (w 0xf84009801911f6 0x4e001871f000e 0xc4421983eb0a8d 0xe2c2a98457001a)))))) (q (q (q (q (q (w 0x1c7c00383e10026 0x4c002800f0006 0x2bc45b8186800b 0x364069821d046a) (w 0x3dc0028053134e 0x221422b81af0362 0x5c2a9838b07c2 0x1c7c003801306d2)) (q (w 0x4c2a989150006 0x16001871f000e 0x154c00281551229 0xc38f80070026) (w 0x6a41c4874e8007 0x1e0088002800b 0xbe2007c3a70011 0x91a009c553002a))) (q (q (w 0x257448b83f302ce 0x1cf4302857302da 0x8ec17340158bf6 0x4600180110006) (w 0x5e003889b0005 0x1c38a88990e21 0xef40ed80288033 0x22c4eb82d1067a)) (q (w 0x5c416835112da 0x248c12b86d50266 0xdac4b184b50e46 0x31c274800d0dda) (w 0x54430285af0856 0x18042f987db0c56 0x1464301876b0a36 0xc00887150962)))) (q (q (q (w 0x1bec0c280070562 0x5e00c8003000e 0x5c09c82611395 0x4415880190962) (w 0x31400387150006 0xc00780070e2a 0xc0d28010801f 0x1bb200bc00f04c6)) (q (w 0xc00880010126 0x6609980070e1a 0x54406383df0f6d 0xfc40028350803b) (w 0x64330815112da 0x1c4400b862b003a 0x24003800f0c92 0x1c13f40058006))) (q (q (w 0x16002827e802f 0x31c0a983df112d 0x1c00282b08033 0x17cc00589dc800b) (w 0x272c30286010b5e 0x157400686ed0a32 0xc008829104c6 0x1c158800f0a4a)) (q (w 0x37a005c00509d2 0x31c35c801d93ae 0x7e00381530486 0x75c01a80150301) (w 0x1e3c0ce82bd08e6 0x7dc0248993132a 0x17cc3b9801f0c56 0x18042c785730b76))))) (q (q (q (q (w 0x1bb428c86050c06 0x31c00586c10032 0x3c38680030022 0x1400382b10c92) (w 0x1b1a002c0030012 0x1ac428785c10072 0x10841ee82d70772 0x1432480c7139e)) (q (w 0x160018009000e 0xc000803f0a31 0xb9a000c005001e 0x2e00380030026) (w 0x2a009c9290e1d 0x1c4400082b1001a 0x3fc295400b800e 0x183c39e8579044a))) (q (q (w 0xdbc02485a70b56 0x1413689c1026a 0x5600881f5001e 0xee4070839f0095) (w 0x89429580b107e6 0xa7c2d3860f0e7a 0x6c49780128033 0x198440c83a50242)) (q (w 0x18ac0ae80190256 0x7d400686ed002a 0x415883dd0016 0x1413680070022) (w 0x2c400e4001801e 0x10431586b9024e 0xdac2fd819f11de 0x13a400686ed0a32)))) (q (q (w 0x90c0ac840b002e 0xc00880010d82 0x1407e8525000e 0x14540018009001e) (w 0x3446340018006 0xc0008493000e 0xfbc00180090022 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h59 h64 h75 h76 h81 h91 h95 h111 h114 h122 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2507139 := ⟨⟨⟨⟨⟨(R u1 Z7 1),Z1217,Z2340,Z3862⟩,⟨Z305,Z1544,Z2647,Z4006⟩,⟨Z694,(R Z1839 u44 44),Z2910,Z4118⟩,⟨(R Z962 u27 27),Z2049,Z3456,(R Z962 u27 27)⟩⟩,⟨⟨(R u65 Z65 65),Z1305,Z2368,Z3901⟩,⟨Z400,Z1647,(R u114 Z2685 114),Z4032⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),(R u101 Z1894 101),(R u127 (R u121 Z3144 121) 127),Z4139⟩,⟨Z1021,(R u121 Z2102 121),Z3570,Z1021⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1425 91),Z2435,Z3946⟩,⟨Z492,Z1727,(R u114 Z2791 114),Z4069⟩,⟨Z806,(R u101 Z1937 101),(R u127 Z3239 127),Z806⟩,⟨(R u85 Z1103 85),Z2170,Z3663,(R u85 Z1103 85)⟩⟩,⟨⟨(R u76 Z185 76),Z1512,Z2487,Z3971⟩,⟨(R u76 (R Z613 u75 75) 76),Z1773,(R u127 Z2841 127),Z4095⟩,⟨Z823,Z2016,Z3318,Z823⟩,⟨(R u85 Z1167 85),(R u76 Z2267 76),Z3762,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1221,Z2344,Z3868⟩,⟨Z333,Z1556,Z2656,Z4017⟩,⟨Z715,Z1849,(R u121 Z2941 121),Z4124⟩,⟨(R u91 Z971 91),Z2053,Z3510,(R u91 Z971 91)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1313 u25 25) u58 58),Z2373,Z3907⟩,⟨Z405,(R Z1655 u95 95),(R Z2698 u124 124),Z4038⟩,⟨Z779,Z1905,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4152⟩,⟨Z1039,Z2135,Z3616,Z1039⟩⟩,⟨⟨Z160,(R u76 Z1437 76),(R Z2459 u64 64),Z3951⟩,⟨(R u76 Z499 76),Z1751,(R u114 Z2796 114),Z4075⟩,⟨(R u76 Z810 76),Z1957,(R u127 (R (R (R Z3262 u95 95) u111 111) u123 123) 127),(R u76 Z810 76)⟩,⟨(R u85 Z1107 85),(R (R Z2220 u75 75) u123 123),Z3708,(R u85 Z1107 85)⟩⟩,⟨⟨(R Z272 u5 5),Z1517,(R (R u114 Z2589 114) u122 122),(R Z3978 u124 124)⟩,⟨(R u76 Z617 76),Z1797,Z2859,Z4100⟩,⟨Z894,Z2025,Z3325,Z894⟩,⟨Z1187,(R u101 Z2307 101),Z3816,Z1187⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1226,Z2356,Z3876⟩,⟨Z344,Z1606,Z2666,Z4022⟩,⟨Z723,Z1868,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4129⟩,⟨(R Z985 u81 81),Z2057,Z3517,(R Z985 u81 81)⟩⟩,⟨⟨Z88,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2379,Z3912⟩,⟨Z459,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2742 85) 101),Z4043⟩,⟨Z786,(R u37 Z1912 37),(R (R Z3184 u58 58) u64 64),Z4158⟩,⟨(R u85 Z1062 85),(R (R Z2142 u41 41) u58 58),Z3620,(R u85 Z1062 85)⟩⟩,⟨⟨(R u76 Z175 76),(R u85 Z1490 85),Z2473,(R Z3958 u124 124)⟩,⟨(R (R Z533 u12 12) u27 27),(R u114 Z1755 114),Z2803,Z4081⟩,⟨(R u76 Z814 76),(R u37 Z1972 37),(R u127 Z3294 127),(R u76 Z814 76)⟩,⟨(R u85 Z1112 85),Z2251,Z3721,(R u85 Z1112 85)⟩⟩,⟨⟨Z287,Z1529,Z2594,Z3987⟩,⟨Z651,Z1801,(R Z2885 u64 64),Z4107⟩,⟨(R u114 Z922 114),Z2031,Z3337,(R u114 Z922 114)⟩,⟨Z1197,(R Z2325 u111 111),Z3828,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 (R u91 Z1265 91) 121),Z2362,Z3881⟩,⟨Z369,(R (R Z1628 u28 28) u64 64),(R u114 Z2677 114),Z4027⟩,⟨Z734,(R u37 (R Z1888 u5 5) 37),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4135⟩,⟨(R Z1011 u28 28),Z2061,Z3525,(R Z1011 u28 28)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),Z2387,Z3940⟩,⟨Z479,(R u101 (R u65 Z1703 65) 101),Z2768,Z4048⟩,⟨Z793,(R u101 Z1933 101),(R Z3206 u122 122),Z793⟩,⟨Z1076,(R Z2166 u122 122),Z3656,Z1076⟩⟩,⟨⟨(R u76 Z181 76),Z1501,(R Z2483 u111 111),Z3966⟩,⟨(R u76 Z608 76),Z1760,(R u127 Z2837 127),Z4086⟩,⟨Z819,(R u101 Z1996 101),Z3305,Z819⟩,⟨(R u21 Z1145 21),(R u76 Z2258 76),Z3758,(R u21 Z1145 21)⟩⟩,⟨⟨Z293,Z1537,(R Z2641 u123 123),Z3995⟩,⟨(R Z669 u69 69),Z1813,Z2903,Z4112⟩,⟨(R u114 Z929 114),Z2045,Z3395,(R u114 Z929 114)⟩,⟨Z1202,Z2333,Z3854,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1218,Z2341,Z3863⟩,⟨Z308,Z1546,Z2652,Z4009⟩,⟨Z695,(R Z1842 u44 44),Z2911,Z4120⟩,⟨(R u91 Z967 91),Z2050,Z3458,(R u91 Z967 91)⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R Z1310 u25 25) u28 28) u58 58),Z2369,Z3903⟩,⟨Z401,Z1651,(R u114 Z2686 114),Z4035⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),(R u101 Z1895 101),(R u121 Z3150 121),Z4148⟩,⟨Z1023,(R u121 Z2106 121),Z3610,Z1023⟩⟩,⟨⟨Z141,(R u91 (R u76 Z1426 76) 91),(R (R Z2456 u44 44) u64 64),Z3947⟩,⟨(R u76 Z496 76),(R Z1735 u50 50),(R u114 Z2792 114),Z4070⟩,⟨Z807,(R u101 Z1938 101),(R u127 (R (R Z3258 u111 111) u123 123) 127),Z807⟩,⟨(R u85 Z1104 85),(R (R Z2192 u41 41) u44 44),Z3665,(R u85 Z1104 85)⟩⟩,⟨⟨(R u76 Z187 76),Z1513,(R u121 (R u114 Z2516 114) 121),Z3972⟩,⟨(R u76 (R Z614 u75 75) 76),Z1774,(R u127 Z2849 127),(R Z4097 u124 124)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2017,Z3319,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1168 85),(R Z2270 u124 124),Z3763,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1222,Z2345,Z3873⟩,⟨Z334,Z1561,Z2657,Z4019⟩,⟨Z718,Z1865,(R u121 Z2942 121),Z4126⟩,⟨Z972,Z2054,Z3512,Z972⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1314 u28 28) u58 58),Z2374,Z3908⟩,⟨(R u1 Z408 1),(R Z1656 u95 95),(R u37 (R u21 Z2710 21) 37),Z4039⟩,⟨Z780,(R u37 Z1907 37),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4154⟩,⟨Z1041,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3617,Z1041⟩⟩,⟨⟨(R u76 Z172 76),(R u21 Z1449 21),(R (R Z2460 u44 44) u64 64),Z3952⟩,⟨(R u76 Z500 76),(R u114 Z1752 114),(R u114 Z2797 114),(R Z4076 u124 124)⟩,⟨Z811,Z1958,(R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127),Z811⟩,⟨(R u85 Z1108 85),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3710,(R u85 Z1108 85)⟩⟩,⟨⟨Z284,Z1518,(R (R u114 Z2591 114) u122 122),Z3979⟩,⟨Z645,Z1798,(R Z2880 u64 64),Z4103⟩,⟨Z897,Z2028,Z3327,Z897⟩,⟨Z1191,(R u101 Z2310 101),Z3817,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1227,Z2358,Z3877⟩,⟨Z346,Z1608,Z2667,Z4023⟩,⟨Z724,Z1869,(R u59 (R u57 Z3001 57) 59),(R Z4130 u124 124)⟩,⟨Z989,Z2058,Z3521,Z989⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),Z2380,Z3914⟩,⟨Z465,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2746 85) 101),Z4044⟩,⟨Z787,(R u37 Z1913 37),Z3198,(R Z4162 u124 124)⟩,⟨(R u85 Z1064 85),Z2147,Z3632,(R u85 Z1064 85)⟩⟩,⟨⟨(R u76 Z176 76),(R u85 Z1493 85),Z2475,Z3959⟩,⟨(R u76 Z602 76),Z1756,Z2806,Z4083⟩,⟨(R u76 Z815 76),(R u101 Z1985 101),(R u127 Z3298 127),(R u76 Z815 76)⟩,⟨(R u21 Z1131 21),(R u76 Z2253 76),Z3739,(R u21 Z1131 21)⟩⟩,⟨⟨Z288,Z1530,Z2613,Z3989⟩,⟨Z654,Z1808,Z2892,Z4108⟩,⟨(R u114 Z924 114),Z2042,Z3339,(R u114 Z924 114)⟩,⟨Z1199,Z2329,Z3829,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 (R u91 Z1274 91) 121),Z2365,Z3897⟩,⟨Z374,(R (R Z1629 u28 28) u64 64),Z2679,Z4028⟩,⟨Z740,(R u101 Z1889 101),(R u127 (R u121 Z3132 121) 127),Z4136⟩,⟨(R Z1013 u28 28),(R u121 Z2093 121),Z3564,(R Z1013 u28 28)⟩⟩,⟨⟨(R u65 Z118 65),(R u91 Z1421 91),Z2389,Z3941⟩,⟨(R Z481 u12 12),(R u101 (R u65 Z1704 65) 101),(R Z2776 u50 50),Z4065⟩,⟨Z797,(R u101 Z1934 101),(R Z3207 u122 122),Z797⟩,⟨(R u21 Z1078 21),(R Z2167 u122 122),Z3658,(R u21 Z1078 21)⟩⟩,⟨⟨(R u76 Z182 76),Z1504,(R Z2484 u111 111),Z3967⟩,⟨(R u76 Z610 76),Z1765,Z2838,Z4089⟩,⟨(R u76 Z820 76),(R u101 Z1997 101),Z3310,(R u76 Z820 76)⟩,⟨(R u85 Z1156 85),Z2260,Z3759,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1540,(R Z2642 u123 123),Z3997⟩,⟨(R Z670 u69 69),Z1814,Z2906,Z4114⟩,⟨(R Z930 u81 81),Z2046,Z3399,(R Z930 u81 81)⟩,⟨Z1213,Z2335,Z3859,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1219,Z2342,Z3864⟩,⟨Z309,Z1548,Z2653,(R Z4011 u124 124)⟩,⟨Z697,(R Z1843 u44 44),(R u121 Z2939 121),(R Z4121 u124 124)⟩,⟨Z969,Z2051,Z3496,Z969⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1311 u25 25) u28 28) u58 58),Z2370,Z3904⟩,⟨Z403,(R Z1653 u95 95),(R u114 Z2689 114),Z4036⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),(R u101 Z1898 101),Z3158,Z4150⟩,⟨Z1037,(R u121 Z2109 121),Z3613,Z1037⟩⟩,⟨⟨Z147,(R u91 (R u76 Z1428 76) 91),(R Z2457 u44 44),Z3949⟩,⟨(R u76 Z497 76),Z1749,Z2793,Z4072⟩,⟨(R u76 Z808 76),(R u101 Z1940 101),(R u127 (R (R Z3259 u95 95) u123 123) 127),(R u76 Z808 76)⟩,⟨(R u85 Z1105 85),(R (R Z2217 u111 111) u123 123),Z3668,(R u85 Z1105 85)⟩⟩,⟨⟨Z190,Z1515,(R u114 Z2586 114),Z3974⟩,⟨(R u76 (R Z615 u75 75) 76),Z1775,(R u127 Z2850 127),(R Z4098 u124 124)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2019,Z3321,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1171 85),(R u37 Z2278 37),Z3764,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1223,Z2346,Z3874⟩,⟨Z335,(R (R Z1575 u27 27) u63 63),Z2664,Z4020⟩,⟨Z719,Z1866,(R u121 Z2943 121),Z4127⟩,⟨(R u91 Z980 91),Z2055,Z3514,(R u91 Z980 91)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1336 u122 122),Z2375,Z3909⟩,⟨(R u65 Z450 65),(R Z1657 u95 95),(R u37 (R u21 Z2716 21) 37),Z4040⟩,⟨Z781,(R u37 Z1908 37),(R (R Z3182 u61 61) u64 64),(R Z4156 u124 124)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3618,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z173,(R u21 Z1461 21),(R (R Z2461 u44 44) u64 64),Z3954⟩,⟨(R u76 Z501 76),Z1753,(R u114 Z2798 114),Z4077⟩,⟨Z812,(R u37 Z1960 37),(R u127 Z3292 127),Z812⟩,⟨(R u85 Z1109 85),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3713,(R u85 Z1109 85)⟩⟩,⟨⟨Z285,Z1519,(R (R u114 Z2592 114) u122 122),Z3981⟩,⟨Z647,Z1799,(R Z2881 u64 64),Z4104⟩,⟨(R Z908 u50 50),Z2029,Z3328,(R Z908 u50 50)⟩,⟨Z1193,(R u101 Z2311 101),Z3823,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1230,Z2359,Z3878⟩,⟨(R Z349 u69 69),Z1609,(R u114 Z2674 114),Z4024⟩,⟨Z727,Z1870,(R u59 (R u57 Z3002 57) 59),Z4131⟩,⟨Z1001,Z2059,Z3522,Z1001⟩⟩,⟨⟨(R u1 Z104 1),(R (R u91 (R Z1391 u75 75) 91) u123 123),Z2383,(R Z3915 u124 124)⟩,⟨Z469,(R u101 (R u65 Z1692 65) 101),Z2753,Z4046⟩,⟨Z791,(R u37 Z1915 37),Z3199,Z4163⟩,⟨(R u85 Z1066 85),Z2158,Z3652,(R u85 Z1066 85)⟩⟩,⟨⟨(R u76 Z178 76),(R Z1496 u95 95),Z2478,Z3963⟩,⟨(R u76 Z603 76),(R u114 Z1757 114),Z2812,Z4084⟩,⟨(R u76 Z816 76),(R u101 Z1987 101),(R u127 Z3299 127),(R u76 Z816 76)⟩,⟨(R u21 Z1140 21),Z2254,Z3752,(R u21 Z1140 21)⟩⟩,⟨⟨Z291,Z1533,Z2630,Z3990⟩,⟨Z660,Z1810,Z2893,Z4110⟩,⟨(R u114 Z925 114),Z2043,Z3372,(R u114 Z925 114)⟩,⟨Z1200,Z2330,Z3830,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 (R u91 Z1277 91) 121),Z2366,Z3898⟩,⟨Z378,(R (R Z1631 u28 28) u64 64),Z2680,Z4030⟩,⟨(R (R Z771 u75 75) u95 95),(R u101 Z1890 101),(R u121 Z3137 121),Z4137⟩,⟨(R Z1014 u28 28),(R u121 Z2096 121),Z3566,(R Z1014 u28 28)⟩⟩,⟨⟨(R u65 Z126 65),(R u91 Z1422 91),Z2391,Z3943⟩,⟨(R u76 Z486 76),Z1712,(R Z2778 u50 50),Z4067⟩,⟨(R u76 Z804 76),(R u101 Z1935 101),(R Z3209 u122 122),(R u76 Z804 76)⟩,⟨(R u21 Z1080 21),(R Z2168 u122 122),Z3660,(R u21 Z1080 21)⟩⟩,⟨⟨Z183,Z1507,(R Z2485 u111 111),Z3969⟩,⟨(R u76 Z611 76),Z1770,Z2839,Z4091⟩,⟨(R u76 Z821 76),(R u101 Z2000 101),(R Z3316 u124 124),(R u76 Z821 76)⟩,⟨(R u85 Z1158 85),(R u76 Z2262 76),Z3760,(R u85 Z1158 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1541,(R Z2644 u123 123),Z3999⟩,⟨Z671,Z1817,Z2907,Z4115⟩,⟨Z936,Z2047,Z3412,Z936⟩,⟨Z1215,Z2336,Z3860,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1220,Z2343,Z3866⟩,⟨Z331,Z1551,Z2655,Z4013⟩,⟨Z698,(R Z1844 u44 44),(R u121 Z2940 121),Z4122⟩,⟨(R u91 Z970 91),Z2052,Z3501,(R u91 Z970 91)⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1312 u25 25) u28 28) u58 58),Z2372,Z3906⟩,⟨Z404,(R Z1654 u95 95),Z2692,Z4037⟩,⟨Z777,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4151 u124 124)⟩,⟨Z1038,Z2117,Z3615,Z1038⟩⟩,⟨⟨Z151,Z1431,(R (R Z2458 u44 44) u64 64),Z3950⟩,⟨(R u76 Z498 76),(R u114 Z1750 114),Z2795,Z4073⟩,⟨(R u76 Z809 76),(R u101 Z1941 101),(R u127 (R (R (R Z3260 u95 95) u111 111) u123 123) 127),(R u76 Z809 76)⟩,⟨(R u85 Z1106 85),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3670,(R u85 Z1106 85)⟩⟩,⟨⟨(R Z270 u5 5),Z1516,(R (R u114 Z2588 114) u122 122),Z3977⟩,⟨(R u76 (R Z616 u75 75) 76),Z1796,Z2855,Z4099⟩,⟨Z883,Z2022,Z3322,Z883⟩,⟨Z1182,(R (R Z2299 u41 41) u61 61),Z3810,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1224,Z2348,Z3875⟩,⟨Z343,(R (R Z1579 u27 27) u63 63),Z2665,Z4021⟩,⟨Z720,Z1867,(R u121 Z2944 121),Z4128⟩,⟨(R u91 Z982 91),Z2056,Z3515,(R u91 Z982 91)⟩⟩,⟨⟨Z87,(R Z1337 u122 122),Z2376,Z3911⟩,⟨(R Z455 u75 75),Z1659,(R u101 (R u85 Z2736 85) 101),Z4041⟩,⟨Z785,(R u37 Z1911 37),(R (R Z3183 u58 58) u61 61),(R Z4157 u124 124)⟩,⟨(R u85 Z1060 85),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3619,(R u85 Z1060 85)⟩⟩,⟨⟨Z174,(R u85 Z1481 85),Z2472,Z3957⟩,⟨Z503,(R u114 Z1754 114),Z2799,Z4079⟩,⟨Z813,(R u37 Z1961 37),(R u127 Z3293 127),Z813⟩,⟨(R u85 Z1111 85),Z2250,Z3716,(R u85 Z1111 85)⟩⟩,⟨⟨Z286,Z1527,(R (R u114 Z2593 114) u122 122),Z3983⟩,⟨Z648,Z1800,(R Z2884 u64 64),Z4105⟩,⟨Z921,Z2030,Z3331,Z921⟩,⟨Z1195,(R u101 Z2320 101),Z3825,Z1195⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1231,Z2361,Z3879⟩,⟨(R Z352 u69 69),Z1614,(R u114 Z2676 114),Z4025⟩,⟨Z730,(R u37 Z1874 37),(R u59 (R u57 Z3013 57) 59),Z4134⟩,⟨Z1002,Z2060,Z3524,Z1002⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),Z2386,Z3916⟩,⟨Z478,(R u101 (R u65 Z1698 65) 101),Z2767,(R Z4047 u124 124)⟩,⟨Z792,(R u101 Z1932 101),(R Z3205 u122 122),(R Z4165 u124 124)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2164 u122 122),Z3654,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z179,Z1500,(R Z2482 u111 111),Z3964⟩,⟨(R u76 Z607 76),(R u114 Z1758 114),(R Z2832 u63 63),Z4085⟩,⟨Z818,(R u101 Z1988 101),(R u127 Z3300 127),Z818⟩,⟨(R u21 Z1142 21),(R u76 Z2256 76),Z3756,(R u21 Z1142 21)⟩⟩,⟨⟨Z292,Z1536,Z2639,Z3993⟩,⟨(R Z668 u69 69),Z1811,Z2894,(R Z4111 u124 124)⟩,⟨(R u114 Z928 114),Z2044,Z3378,(R u114 Z928 114)⟩,⟨Z1201,Z2332,Z3831,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1288,Z2367,Z3900⟩,⟨Z379,(R (R Z1632 u28 28) u64 64),Z2683,(R Z4031 u124 124)⟩,⟨(R (R Z772 u75 75) u111 111),(R u101 Z1891 101),(R u127 (R u121 Z3143 121) 127),(R Z4138 u124 124)⟩,⟨(R Z1015 u28 28),(R u121 Z2100 121),Z3569,(R Z1015 u28 28)⟩⟩,⟨⟨(R u65 Z127 65),(R u91 (R u76 Z1423 76) 91),(R Z2403 u63 63),Z3944⟩,⟨(R u76 Z489 76),Z1723,(R u114 Z2790 114),Z4068⟩,⟨Z805,(R u101 Z1936 101),(R Z3210 u122 122),Z805⟩,⟨(R u21 Z1085 21),(R Z2169 u122 122),Z3661,(R u21 Z1085 21)⟩⟩,⟨⟨(R u76 Z184 76),Z1511,(R Z2486 u111 111),Z3970⟩,⟨(R u76 (R Z612 u75 75) 76),Z1772,(R u127 Z2840 127),Z4092⟩,⟨(R u76 Z822 76),Z2011,Z3317,(R u76 Z822 76)⟩,⟨(R u85 Z1159 85),(R u76 Z2264 76),Z3761,(R u85 Z1159 85)⟩⟩,⟨⟨Z300,Z1542,(R Z2646 u123 123),Z4003⟩,⟨Z689,Z1818,Z2908,Z4117⟩,⟨Z946,Z2048,Z3424,Z946⟩,⟨Z1216,Z2339,Z3861,Z1216⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
