import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2713900 : Store4 := (node (node (node (node (node (lf 155653) (lf 11879686313) (lf 9076798002144061472918) (lf 3309867)) (node (lf 9731956871) (lf 8254890043) (lf 1876069) (lf 3539303)) (node (lf 1286173) (lf 125907840344261) (lf 1941613) (lf 16912810024)) (node (lf 127005875364007) (lf 14832771277) (lf 16980599003) (lf 127005875364007))) (node (node (lf 4630683653) (lf 6863008549520194945170) (lf 9150593986187843240136) (lf 3522881)) (node (lf 14161240211) (lf 139100906021021) (lf 13208364209916567371846) (lf 3252619)) (node (lf 4362313753) (lf 56630687883271) (lf 13503584176538449985582) (lf 126456722931776)) (node (lf 8560118009301034123400) (lf 14966972559) (lf 17114833089) (lf 8560118009301034123400))) (node (node (lf 13355786375) (lf 1396149973036711974) (lf 139103322218709) (lf 3293515)) (node (lf 100615582834835) (lf 69823216705591) (lf 57731139051561) (lf 16912613392)) (node (lf 29139809902597) (lf 44535120453641) (lf 1007715) (lf 16913072200)) (node (lf 11611185293) (lf 14027399313) (lf 3252619) (lf 11611185293))) (node (node (lf 110511187370119) (lf 136901614297269) (lf 123710025162959) (lf 3318163)) (node (lf 119309428007049) (lf 680003) (lf 15638241449) (lf 126454307012636)) (node (lf 8412526040113556504708) (lf 8560262142083443753096) (lf 1728691) (lf 2064491)) (node (lf 11745419407) (lf 51132995510293) (lf 3522841) (lf 11745419407)))) (node (node (node (lf 1335429) (lf 1466419) (lf 123709622509721) (lf 3473717)) (node (lf 11745222791) (lf 12819325083) (lf 13134550210374361710628) (lf 3178861)) (node (lf 120956816408716) (lf 125908377247941) (lf 15906676909) (lf 123157382692916)) (node (lf 1384489) (lf 15906480269) (lf 16980599005) (lf 1384489))) (node (node (lf 13221568645) (lf 1387141674136125476) (lf 14967087323) (lf 3211591)) (node (lf 46732801155093) (lf 103915996946589) (lf 127008828350631) (lf 3416479)) (node (lf 6510092313) (lf 127007486189767) (lf 16040714415) (lf 14228676692)) (node (lf 10994736881380318609442) (lf 53331750395977) (lf 2089185) (lf 10994736881380318609442))) (node (node (lf 13355901063) (lf 101717107957927) (lf 139103053652125) (lf 3375445)) (node (lf 14429659287) (lf 12953575599) (lf 1621353596925313064) (lf 98966247473176)) (node (lf 55528894275589) (lf 12101532530700077023300) (lf 811059) (lf 15772336214)) (node (lf 15906218125) (lf 6107603027) (lf 3350935) (lf 15906218125))) (node (node (lf 92919001325701) (lf 136901614297241) (lf 14967070935) (lf 3514795)) (node (lf 972878684850667656) (lf 1728707) (lf 16712016073) (lf 1597603)) (node (lf 30239321546759) (lf 1695949) (lf 16712130775) (lf 17047715966)) (node (lf 8781505959783715618958) (lf 120960776315090) (lf 3309861) (lf 8781505959783715618958)))) (node (node (node (lf 1597575) (lf 3959873587) (lf 123709622493337) (lf 3408183)) (node (lf 936828446616682632) (lf 9224227824150620029082) (lf 1062977070778040484) (lf 3244399)) (node (lf 120958896808076) (lf 8412634141899923931268) (lf 139104127590573) (lf 139650057355316)) (node (lf 10920940892388331929636) (lf 7449731143) (lf 2089087) (lf 10920940892388331929636))) (node (node (lf 1105927) (lf 103916265447589) (lf 9224371956933029675162) (lf 3375433)) (node (lf 83418980732527781374738436) (lf 9298023808194401697964) (lf 8781695141208057757862) (lf 3441023)) (node (lf 811043) (lf 127008023109831) (lf 1958125) (lf 2031811)) (node (lf 3288703013) (lf 114912858284177) (lf 2072801) (lf 3288703013))) (node (node (lf 40134925950983) (lf 9076653869361651925158) (lf 69825498701915) (lf 3539285)) (node (lf 14429642899) (lf 17114325175) (lf 16712016103) (lf 109961363914776)) (node (lf 99517145063557) (lf 114912455614661) (lf 2023651) (lf 16913268832)) (node (lf 4228259887) (lf 14430150867) (lf 3547567) (lf 4228259887))) (node (node (lf 110511187435657) (lf 136901614280873) (lf 6510338141) (lf 3391845)) (node (lf 1270064576834273307) (lf 55531042054213) (lf 893035) (lf 1925283)) (node (lf 56628540137479) (lf 1925327) (lf 16577781975) (lf 56628540137479)) (node (lf 35737416605737) (lf 1761367) (lf 3375401) (lf 35737416605737)))) (node (node (node (lf 1089541) (lf 12148170899) (lf 136904298930377) (lf 3522871)) (node (lf 1543675923) (lf 35738221977629) (lf 1892455) (lf 3482023)) (node (lf 122056126677134) (lf 56630151028807) (lf 69826438291535) (lf 16644489270)) (node (lf 92919941079177) (lf 14966972615) (lf 1720444884026638398) (lf 92919941079177))) (node (node (lf 4764917767) (lf 103366241173668) (lf 53332555767837) (lf 3539273)) (node (lf 47832446984199) (lf 69823350956091) (lf 1908841) (lf 100065222246416)) (node (lf 1859747) (lf 8486430125394151096454) (lf 1941713) (lf 117661166649416)) (node (lf 7315234853) (lf 114912724066449) (lf 3162371) (lf 7315234853))) (node (node (lf 84122371432583) (lf 9076653868811560468630) (lf 69825364451415) (lf 3473751)) (node (lf 14429905047) (lf 4362592317) (lf 136904835915945) (lf 16644243480)) (node (lf 125906229502117) (lf 8560262142083443769540) (lf 2056403) (lf 16644882534)) (node (lf 7449600047) (lf 14430134419) (lf 3391763) (lf 7449600047))) (node (node (lf 95118293082253) (lf 136902151184537) (lf 6913040483) (lf 3359079)) (node (lf 102814874558611) (lf 55531042021381) (lf 1941739) (lf 2064547)) (node (lf 96218610196615) (lf 6241755205) (lf 2056315) (lf 96218610196615)) (node (lf 11879702697) (lf 1540282755446259734) (lf 3522857) (lf 11879702697))))) (node (node (node (node (lf 9518817198302440767492) (lf 106114751766673) (lf 9076798001593970114710) (lf 3326251)) (node (lf 11745239183) (lf 12819341499) (lf 57731139018789) (lf 3178857)) (node (lf 103914386186381) (lf 125908377215173) (lf 1639370194860736556) (lf 100067638165556)) (node (lf 127005875298439) (lf 14832738501) (lf 16980598971) (lf 127005875298439))) (node (node (lf 4630814725) (lf 1482805) (lf 8265118743802991411352) (lf 3547567)) (node (lf 945853788618670227) (lf 106115557138589) (lf 13208364209916567371814) (lf 3449251)) (node (lf 4362313745) (lf 98531217785703672605851654) (lf 17114718439) (lf 16644571200)) (node (lf 8560118009301034107016) (lf 16040714383) (lf 2089209) (lf 8560118009301034107016))) (node (node (lf 11208351879) (lf 1396149973036711958) (lf 123709890863261) (lf 3342667)) (node (lf 118207768879251) (lf 69823216672815) (lf 1621353597059760200) (lf 85772107743256)) (node (lf 55528894308389) (lf 57729259986953) (lf 1007699) (lf 15772319828)) (node (lf 15906218149) (lf 15101206673) (lf 3260675) (lf 15906218149))) (node (node (lf 110512261111943) (lf 106115288719513) (lf 15101321431) (lf 3375457)) (node (lf 101165338640520) (lf 811075) (lf 136904835899593) (lf 16644276252)) (node (lf 1368103) (lf 647245) (lf 1126035161941164210) (lf 2064619)) (node (lf 16040452263) (lf 1531274456545771588) (lf 3162395) (lf 16040452263)))) (node (node (node (lf 1597573) (lf 3691421747) (lf 136903762043081) (lf 3506485)) (node (lf 13892706439) (lf 16845889723) (lf 13134568226422339960868) (lf 3244397)) (node (lf 120958896808090) (lf 125907840311429) (lf 16980484301) (lf 15772057652)) (node (lf 22542605918217) (lf 1695823) (lf 16980484317) (lf 22542605918217))) (node (node (lf 11074117765) (lf 1387141674136125460) (lf 16846135515) (lf 3227975)) (node (lf 46732801187861) (lf 139100905971885) (lf 131407143297191) (lf 3359103)) (node (lf 6510092305) (lf 127008023060679) (lf 140203773452495) (lf 14362894422)) (node (lf 1433773) (lf 53331750363153) (lf 2089153) (lf 1433773))) (node (node (lf 13356032135) (lf 105015777091751) (lf 9298167940976811344076) (lf 3391829)) (node (lf 118207768879239) (lf 12819325111) (lf 15638257893) (lf 100065759117336)) (node (lf 88255274378863047984037892) (lf 12101424440460528091144) (lf 679987) (lf 16644751446)) (node (lf 8707709976289488437388) (lf 5704933395) (lf 3449251) (lf 8707709976289488437388))) (node (node (lf 110511187370117) (lf 106115288703145) (lf 14967038159) (lf 3539297)) (node (lf 972878684850667656) (lf 1859779) (lf 16712016041) (lf 14228414548)) (node (lf 56628540153895) (lf 1794253) (lf 16712130743) (lf 56628540153895)) (node (lf 1450033) (lf 118761551708356) (lf 3211559) (lf 1450033)))) (node (node (node (lf 1335443) (lf 3691405331) (lf 136903762026697) (lf 3424567)) (node (lf 936845489248256140) (lf 1548349) (lf 1044961022799544484) (lf 3285391)) (node (lf 10403111055) (lf 8412670172895966150788) (lf 130307497500845) (lf 13087719478)) (node (lf 10920940888539839889416) (lf 14027448519) (lf 1720444884832075870) (lf 10920940888539839889416))) (node (node (lf 1543577607) (lf 846777897163571364) (lf 1810525) (lf 3408201)) (node (lf 1237015) (lf 9298023808194401632412) (lf 9076843046387410583718) (lf 3506559)) (node (lf 1351843) (lf 118211393151111) (lf 1958121) (lf 2064451)) (node (lf 4094042157) (lf 123709085573265) (lf 2072769) (lf 4094042157))) (node (node (lf 40134925950981) (lf 9076653869361651925142) (lf 53332690001999) (lf 3359063)) (node (lf 118209782145171) (lf 9371810785588751548590) (lf 15638257865) (lf 116558433779736)) (node (lf 125906229469349) (lf 119310502125705) (lf 2023635) (lf 16644866148)) (node (lf 7449485359) (lf 14698586323) (lf 3383707) (lf 7449485359))) (node (node (lf 110512261177481) (lf 136901614280857) (lf 1585320401457348688) (lf 3457381)) (node (lf 10537361555) (lf 46734143692805) (lf 909419) (lf 2031651)) (node (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 16577781943) (lf 88859811084653856798556166)) (node (lf 26941055115281) (lf 1540282755446358086) (lf 3408169) (lf 26941055115281)))) (node (node (node (lf 1409359877) (lf 12550856883) (lf 123709622395033) (lf 3350935)) (node (lf 82814444134824463330082835) (lf 106115557187741) (lf 61029942616135) (lf 3359091)) (node (lf 122058542629014) (lf 56630687899719) (lf 69826438291503) (lf 16912924726)) (node (lf 101716705222823) (lf 16040714439) (lf 14093884496544365527102) (lf 101716705222823))) (node (node (lf 4765048839) (lf 103366442524836) (lf 123709890977949) (lf 3162443)) (node (lf 10256632912558071889926) (lf 35738356211759) (lf 57731273498697) (lf 116557896908816)) (node (lf 1351717) (lf 8486466157489704943750) (lf 1941681) (lf 123158724870216)) (node (lf 7315365933) (lf 15101206733) (lf 3187075) (lf 7315365933))) (node (node (lf 92918464454791) (lf 106115288719541) (lf 69825364418639) (lf 3490135)) (node (lf 1253401) (lf 1441187619047702576) (lf 128108608430249) (lf 16912678936)) (node (lf 125906229436549) (lf 8560226109437932765320) (lf 2056371) (lf 16913317990)) (node (lf 11879702695) (lf 14698569875) (lf 3178773) (lf 11879702695))) (node (node (lf 112710479126669) (lf 136901614182553) (lf 106993846205060452603936802) (lf 3408231)) (node (lf 120407060603027) (lf 97926090784102505085681668) (lf 1958123) (lf 98967321215016)) (node (lf 127005338443943) (lf 7315497029) (lf 8523833435) (lf 127005338443943)) (node (lf 106114751783057) (lf 8191327264458147414166) (lf 3162411) (lf 106114751783057))))) (node (node (node (node (lf 1106053) (lf 11879686289) (lf 136903762043093) (lf 3375413)) (node (lf 13892722831) (lf 12685107355) (lf 13134568226422340206660) (lf 3211625)) (node (lf 121506572230797) (lf 117111478853765) (lf 16980484325) (lf 105565196386356)) (node (lf 6715398561535624495238) (lf 15906480325) (lf 17114816699) (lf 6715398561535624495238))) (node (node (lf 9463472261) (lf 33538661720085) (lf 1794139) (lf 3178821)) (node (lf 46732801122323) (lf 106115557073053) (lf 13208337187768711561254) (lf 3187075)) (node (lf 6510092317) (lf 98531217821735768159698950) (lf 16040911055) (lf 16913006656)) (node (lf 385069) (lf 1712209) (lf 17114800353) (lf 385069))) (node (node (lf 13355835527) (lf 1396146124410372118) (lf 121510330736797) (lf 3178833)) (node (lf 10268893319) (lf 12953575611) (lf 1621353597059760168) (lf 10939990040)) (node (lf 55528088969221) (lf 57729796874309) (lf 1007667) (lf 16644735060)) (node (lf 12684992653) (lf 1728595) (lf 3293443) (lf 12684992653))) (node (node (lf 84122371432581) (lf 101717107875993) (lf 15101321423) (lf 3408225)) (node (lf 118757524684936) (lf 1614019) (lf 136904835899561) (lf 16912711708)) (node (lf 30239724216359) (lf 745551) (lf 17114800375) (lf 2064632)) (node (lf 12819226767) (lf 1531274456545771540) (lf 3195163) (lf 12819226767)))) (node (node (node (lf 1204359) (lf 3959857203) (lf 119311441666201) (lf 3522869)) (node (lf 927837190414786694) (lf 12550824091) (lf 130307497435301) (lf 3342701)) (node (lf 990895282651873420) (lf 125908377182341) (lf 16980484269) (lf 16644472884)) (node (lf 57727649128485) (lf 5436465223) (lf 16980353213) (lf 57727649128485))) (node (node (lf 13221601413) (lf 1387137825643986964) (lf 14967070875) (lf 3293511)) (node (lf 46732801122309) (lf 139100905971869) (lf 9076870068535266394310) (lf 3383707)) (node (lf 303139) (lf 118210990497927) (lf 131407143362735) (lf 15033983072)) (node (lf 1532079) (lf 12396576851988690042896) (lf 2072825) (lf 1532079))) (node (node (lf 7305658333200028598407) (lf 101717107859607) (lf 1826911) (lf 3473749)) (node (lf 118209782161559) (lf 17114325179) (lf 136904835916005) (lf 105563317338136)) (node (lf 99517413531813) (lf 12101532526851584983048) (lf 1666398938913718322) (lf 16913186902)) (node (lf 1433647) (lf 5839151123) (lf 3482023) (lf 1433647))) (node (node (lf 110512261111941) (lf 106115288703129) (lf 9371954918371161194702) (lf 3342691)) (node (lf 118759605084296) (lf 1613893) (lf 15638012073) (lf 14362632278)) (node (lf 56627600613383) (lf 1695939) (lf 17114783975) (lf 56627600613383)) (node (lf 35737416622121) (lf 120960574963908) (lf 3309863) (lf 35737416622121)))) (node (node (node (lf 1597587) (lf 12282405043) (lf 119311307448473) (lf 3473719)) (node (lf 936845489248256136) (lf 35738222026805) (lf 1062975421309026468) (lf 3309935)) (node (lf 12819062927) (lf 1630279) (lf 9298226494919463764140) (lf 116560447045686)) (node (lf 10920940892388331929608) (lf 14966989007) (lf 1720444884832075838) (lf 10920940892388331929608))) (node (node (lf 4764803079) (lf 103366442524850) (lf 53332555817045) (lf 3457353)) (node (lf 47832447000599) (lf 1564735) (lf 9076870068535266164902) (lf 3539327)) (node (lf 1368227) (lf 127008023044231) (lf 1958097) (lf 2064579)) (node (lf 7315267629) (lf 14027448465) (lf 2040033) (lf 7315267629))) (node (node (lf 40134926016521) (lf 9076626847213796245654) (lf 69825498701911) (lf 3408215)) (node (lf 12282159239) (lf 1581121) (lf 15638257833) (lf 117657945423896)) (node (lf 125905424130181) (lf 128107668906181) (lf 2023603) (lf 16913301604)) (node (lf 4228243495) (lf 14295916691) (lf 3178761) (lf 4228243495))) (node (node (lf 110512261243017) (lf 106115288604825) (lf 1013431976714764496) (lf 3506533)) (node (lf 12550643867) (lf 55530236715013) (lf 876643) (lf 2031779)) (node (lf 88859811120685952352403462) (lf 1679437) (lf 16577650871) (lf 88859811120685952352403462)) (node (lf 35737416572945) (lf 1540282755446358038) (lf 3457321) (lf 35737416572945)))) (node (node (node (lf 4630585349) (lf 12282388627) (lf 136904298930329) (lf 3375425)) (node (lf 12013723795) (lf 103916399665309) (lf 57731273252903) (lf 3391859)) (node (lf 122058542629006) (lf 47833655336967) (lf 69826438094895) (lf 116561118134336)) (node (lf 8560081976655523119240) (lf 13893165199) (lf 17114833145) (lf 8560081976655523119240))) (node (node (lf 10134560903) (lf 1499191) (lf 121510733455517) (lf 3195211)) (node (lf 10256777027746147745798) (lf 69823350956087) (lf 57731273498665) (lf 123154966773776)) (node (lf 29140078370853) (lf 1646665) (lf 1908913) (lf 126457259802696)) (node (lf 11879686309) (lf 123709085556881) (lf 3195139) (lf 11879686309))) (node (node (lf 110510650499207) (lf 101717107974313) (lf 123710025195735) (lf 3539287)) (node (lf 1261021641035644936) (lf 565315) (lf 16712016101) (lf 100066027552796)) (node (lf 6641602578041397330052) (lf 8560262138234951729288) (lf 1859795) (lf 2031723)) (node (lf 12819243183) (lf 8043744303020015894674) (lf 3211543) (lf 12819243183))) (node (node (lf 112711552966797) (lf 9150449853405433594024) (lf 15504023779) (lf 3424615)) (node (lf 12550627475) (lf 97926681079912863791333380) (lf 1925347) (lf 105564391079976)) (node (lf 127005875314855) (lf 7315628109) (lf 8523833403) (lf 127005875314855)) (node (lf 11879702673) (lf 9076798002144061571222) (lf 3195179) (lf 11879702673))))) (node (node (node (node (lf 1204357) (lf 11879653521) (lf 119311441764505) (lf 3391797)) (node (lf 113811198713999) (lf 16845873339) (lf 13134568226422340206628) (lf 3342697)) (node (lf 103364630364300) (lf 125907571875973) (lf 15906676941) (lf 117659824472116)) (node (lf 8486285992611741450374) (lf 13758931085) (lf 16846119099) (lf 8486285992611741450374))) (node (node (lf 11074084997) (lf 11363464594523139899412) (lf 104576584825608357357961242) (lf 3162439)) (node (lf 46731190542357) (lf 139101174472861) (lf 128108608413863) (lf 3219847)) (node (lf 4362280977) (lf 118211393167559) (lf 16040911023) (lf 139650862661696)) (node (lf 483373) (lf 53331750412361) (lf 17114800321) (lf 483373))) (node (node (lf 11208417415) (lf 1396149973036613654) (lf 139103053717661) (lf 3211601)) (node (lf 12282175639) (lf 12953575607) (lf 1621353597059530792) (lf 92369177608216)) (node (lf 55528894341157) (lf 44535120437257) (lf 811091) (lf 16913170516)) (node (lf 15906349229) (lf 5839167571) (lf 3326211) (lf 15906349229))) (node (node (lf 110510650499205) (lf 136901614297257) (lf 17114603743) (lf 3490145)) (node (lf 118759605084310) (lf 1630403) (lf 128108474212521) (lf 12215148598)) (node (lf 56628003282983) (lf 12175328519692063703106) (lf 16712130791) (lf 17047683198)) (node (lf 16040583343) (lf 1531270608053633044) (lf 3178789) (lf 16040583343)))) (node (node (node (lf 1335431) (lf 3557187603) (lf 136903762043033) (lf 3359031)) (node (lf 792713258540826760) (lf 16845856923) (lf 1062977070778040516) (lf 3211631)) (node (lf 990895282651873420) (lf 7822338331541218279556) (lf 139104127590605) (lf 16912908340)) (node (lf 10920688686960707141640) (lf 7449747535) (lf 1139548160517701820) (lf 10920688686960707141640))) (node (node (lf 13221798021) (lf 1387141674136010772) (lf 14698569883) (lf 3342663)) (node (lf 83417800140907063963435012) (lf 139100905906333) (lf 9076870068535266394278) (lf 3408255)) (node (lf 319523) (lf 127007083520135) (lf 9372022478413690945710) (lf 2031683)) (node (lf 1053944579064430754) (lf 14027448521) (lf 16980582593) (lf 1053944579064430754))) (node (node (lf 1122313) (lf 7010591510958326464662) (lf 53332690034775) (lf 3490133)) (node (lf 12282159251) (lf 12819292335) (lf 128108608659625) (lf 13087473688)) (node (lf 125905692598437) (lf 12101532530700077006856) (lf 2056439) (lf 16644833376)) (node (lf 3288719399) (lf 6107586579) (lf 3514795) (lf 3288719399))) (node (node (lf 92919001391241) (lf 101716973658265) (lf 1843297) (lf 3375461)) (node (lf 1270046982634954770) (lf 46734412161093) (lf 136904835670185) (lf 15033720928)) (node (lf 56628540203047) (lf 1794255) (lf 17114783927) (lf 56628540203047)) (node (lf 26941189333009) (lf 120960776315076) (lf 3326247) (lf 26941189333009)))) (node (node (node (lf 873787397950718084) (lf 12550840499) (lf 136903762026649) (lf 3506487)) (node (lf 936845489248239752) (lf 35738221977645) (lf 1062977070777794724) (lf 3342703)) (node (lf 104463940632718) (lf 47834058006599) (lf 1957999) (lf 117659958689846)) (node (lf 10920940892388331913224) (lf 14027448463) (lf 1720444884831944766) (lf 10920940892388331913224))) (node (node (lf 2617434119) (lf 101167217918116) (lf 53332555767885) (lf 3490121)) (node (lf 47832446984211) (lf 35738356244535) (lf 9076870067985174806694) (lf 83572547584016)) (node (lf 1466531) (lf 7896134315035445444742) (lf 1941737) (lf 116561655005256)) (node (lf 4094009381) (lf 14027432137) (lf 2040001) (lf 4094009381))) (node (node (lf 79791760533807327459983364) (lf 9076653869361651826838) (lf 69825498701903) (lf 3424599)) (node (lf 14429642887) (lf 35738356260913) (lf 136904835915977) (lf 123155503644696)) (node (lf 99517413499013) (lf 119310502109321) (lf 2056419) (lf 15435915366)) (node (lf 7449468967) (lf 14698602707) (lf 3326217) (lf 7449468967))) (node (node (lf 86321394720901) (lf 136902151184553) (lf 1859683) (lf 3539301)) (node (lf 14698127515) (lf 55531042086981) (lf 1007723) (lf 2064419)) (node (lf 100617059377319) (lf 5436448837) (lf 1121531562716496056) (lf 100617059377319)) (node (lf 97318524493969) (lf 1540278906820018198) (lf 3506473) (lf 97318524493969)))) (node (node (node (lf 2483200005) (lf 12550824083) (lf 136903761928345) (lf 3408193)) (node (lf 14161207443) (lf 139100906021045) (lf 61029808136231) (lf 3539315)) (node (lf 122058542596238) (lf 56630687948871) (lf 13503516619794991923246) (lf 117660629778496)) (node (lf 8560118005452542083208) (lf 16040845519) (lf 2089213) (lf 8560118005452542083208))) (node (node (lf 11208302727) (lf 34638307581975) (lf 139103053766813) (lf 3244363)) (node (lf 10268893331) (lf 69823350956079) (lf 57731273269289) (lf 16644177936)) (node (lf 55528357437477) (lf 40136939708425) (lf 1071986469257216176) (lf 16644636744)) (node (lf 12684992677) (lf 14027432081) (lf 3227907) (lf 12684992677))) (node (node (lf 92919001325703) (lf 101717107974297) (lf 15101321435) (lf 3391835)) (node (lf 119307280507017) (lf 581699) (lf 15638241481) (lf 123155772080156)) (node (lf 8412490009117514285188) (lf 8560262142083443769480) (lf 1859763) (lf 2031851)) (node (lf 12819226791) (lf 1744981) (lf 3277079) (lf 12819226791))) (node (node (lf 918828891648401540) (lf 4228358203) (lf 8634112179769926238370) (lf 3457383)) (node (lf 981886983818403986) (lf 117111747322053) (lf 2056427) (lf 16644374568)) (node (lf 127004935774343) (lf 14027432133) (lf 8255135803) (lf 127004935774343)) (node (lf 97318390276241) (lf 9076770979996205891734) (lf 3244331) (lf 97318390276241))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfca3b5c31b07e5 0x1b8a3b6c31f08a6 0xa4c14c858f088e 0x16403280168edf) (w 0x93c2aa82568ee3 0x55c154823a849f 0x95e10a825282af 0xfd23b9c1510475)) (q (w 0x7040834775878e 0x150c2cb4777837e 0x19c635486708ef3 0x18c43bdc6ad0ca5) (w 0x12942a482448efb 0x17342e7867f0c2e 0x5ac1fc86590cb6 0x183a2e6c31b097e))) (q (q (w 0xe0c087477f8d5a 0x594120410f870e 0x17fc0a581a90586 0x16fc2dd85c10bce) (w 0x12ba3c0c0030b72 0x90a3c1c5550abe 0x1ac430b85970a8a 0x195c32d85cb0b9e)) (q (w 0x1e1e2a583f48f0b 0x1aaa3c4c55907d1 0x154c200478b8d5a 0x9ec37e43fb87f6) (w 0xb240d744018e46 0x107c39b42c9858a 0x10543a246fd882e 0x1b4a37ec6fd0e7e)))) (q (q (q (w 0x1bf436c86d10826 0x107c20e873a8da7 0x1d3c20d873e8dfb 0x106436b46fd8dfa) (w 0x106637e86d90da2 0x194c368c6ad0c91 0x1cde13c84008dfb 0x169e2d3859d0e49)) (q (w 0x169c3b485af0e4d 0x1cdc13a86fe8b4f 0x1a6c2a644018802 0x9cc37f45af8ba6) (w 0xcb4026469b84de 0x1d9c2d087228e4f 0x19622d0c5a70eca 0x18122d3c67f0d32))) (q (q (w 0x151c24447378efe 0x15bc16882528e77 0x192e354864a8f1b 0x19a4333478f8cca) (w 0x1e4619583fe8ccf 0x1b1c36682770db1 0x9ec38644018802 0x165a363c69b0df6)) (q (w 0x5fc02646cd857a 0x179635385e48df7 0x6ba05dc5dd0175 0xbfc1f745dd829a) (w 0x1e4e307824085ff 0x1c923cac20b0459 0x82c11347978b5a 0x18043308640844f))))) (q (q (q (q (w 0x8d23ccc1a906ce 0x13bc2bb479b8432 0xcb619680168f3b 0x180e0d485c90c05) (w 0xfca3cfc3d107d1 0x152424447a18ef2 0x1e9622383e88f47 0x1e9e1ae837f06bd)) (q (w 0x5a303c6a90c0d 0x1c62398c6f50e62 0x182a3d4c26504f6 0x8b43d5c64f0cd2) (w 0x82c3d7c3e70f5b 0x103420f874a8f63 0x1cfc20787388f67 0x1a6432647398f66))) (q (q (w 0x1ece24483e70ce6 0x93a3dac2ad0469 0x19a432747b782ee 0xcb6173832c8c9f) (w 0x19e23dcc46307f5 0x15ec2cb46798d5a 0x1ef62a583e68f77 0x14ba300c6010351)) (q (w 0xe0c1b947bf8736 0x1de41fa47c18852 0x1ed610a87b48f87 0x39217fc44505fd) (w 0x1c407547c580e2 0xfac3e083e88f8f 0x1dc607987708f83 0x1f061e887c107f9)))) (q (q (q (w 0x1b2e36482610d95 0x1b2c13482730e05 0x8842c485628d97 0xf443e080c307d2) (w 0x1f0615e82408443 0x124a3e4c42d08d9 0x161c2b147cb8606 0x1f3e2d686da8f9b)) (q (w 0x173c358865b0f41 0x90430986170b96 0x195a2e5c2bd08aa 0x195e35885cf8d46) (w 0x15142a586cd07e6 0x184a2e5c4550b96 0x904309c6b10d46 0x1a842df47a18b2e))) (q (q (w 0x1f4e00185ff0fa3 0xa7e14f82ab035d 0xd9c00187d10c7d 0x17762ee82368557) (w 0x8da3e8c20b0451 0x11541f947d5842a 0x3dc21f84308faf 0x1f6e287848e8fb3)) (q (w 0x6ba3eec20b0481 0x1222150c2a1055e 0xa2416947df8286 0x171a3f0c11f0232) (w 0x86405145c78b92 0x124429d81a28b93 0x6ba3f1c27102a6 0x8dc11a82cb037e)))))) (q (q (q (q (q (w 0x158a3f2c21504ae 0x19a432d47e78436 0x6423f4c6170cb7 0x86c0d747eb8286) (w 0x1fbe15e87dc8fdb 0x1fc621c80ab07c9 0x1fce0a184c10911 0xfca3fac507091d)) (q (w 0x66c0c247f7878e 0x16140d7419b83b6 0x1fee3f482448ff3 0x17dc31bc6690c6d) (w 0x17862e885e08bef 0xf8a334c46907f9 0x16fc00147fd85e2 0x174c3c945c18b82))) (q (q (w 0xf9437e87d68ba7 0xb1c1294793878e 0x1ffe07a811a858f 0x1a5a3e6c3d70f99) (w 0x17442fc48018c06 0x18662e886188bf3 0x18323cac0a90f29 0x1f4c0d445d18ba2)) (q (w 0x1f4e13087d48c1b 0x6a2401c5a30e21 0x152412045ff8bfe 0x201e31f8366900b) (w 0xa76154829d035d 0x13fc2ad82870bb9 0x168c2d687688bbb 0x202e28284909013)))) (q (q (q (w 0x8d2406c6710be5 0x1a6431a480f837e 0x204e03b81109023 0x124240ac26104ad) (w 0xbb41f348178a22 0x206e2a285969033 0xa40ec43707c5 0x1c922dcc5bb0b72)) (q (w 0x207e09485bb8b6e 0x208e3e788218b5a 0x1c92412c2bd1011 0xa7411a48278252) (w 0x17d634c85f49053 0x1d52415c1290f9d 0x20b609d81430926 0xfda40fc81f0f9d))) (q (q (w 0x13fc3fc482f8ff6 0x66e09a819a89ff 0x20023fcc3c70fad 0x165c0ec851f0572) (w 0x104c2bb48018b26 0x20ce18684929063 0x20d60a184c10325 0x178a41bc0f30215)) (q (w 0x81404945e38d4a 0x20ee2d685ba9073 0x20d241ec30d07dd 0x3cc05145f78bee) (w 0x1c1c1988220907f 0x16740d687110b96 0x1c3c38581850e0a 0x1b2c139827b04f2))))) (q (q (q (q (w 0x58c20b857704d2 0xb9c18a8567026a 0x36c25484a70096 0x16b438742219046) (w 0x208c365c2730b3b 0x16dc2e587248e0f 0xc540b1871b1012 0x158c06083dc8e17)) (q (w 0x6bc141828704ae 0x6043e98235037e 0x16b43a6870b042a 0xcdc1b8836f0b3a) (w 0x1c1c2bb840f083e 0x12c1738567026a 0x88441184a9094e 0x2ac21c87928183))) (q (q (w 0x112c3b4810b0dca 0x161414787470e9a 0x8862378583050e 0x159c225c40f0aed) (w 0x16164118269094e 0x1a6432c87f91011 0xbc426083490c6a 0x13c06380e28c6b)) (q (w 0x194c35686310696 0x1c1e13488090ff2 0x1c1ee82210ac5 0x14240d7815d0436) (w 0x1c1c176848f0926 0xc5409a86350eaa 0x30411184a905ce 0x208c25385670302)))) (q (q (q (w 0x8860be87010e9a 0xd141a3882d0325 0x1940ae434585da 0x124c29d8509012a) (w 0x1940484347891e 0xd1c187802d0c6b 0xc02888350eaa 0xd9c31f86a10b7e)) (q (w 0xf9c21a80a5015a 0x17c4324834507c6 0x20243fc86530d5a 0x8841d583a90d82) (w 0x1d343a08701078e 0x4d437b87330ec2 0xe4c1b783690446 0xb9c19b838b073a))) (q (q (w 0x129c25485850096 0x58c18a882302fa 0x1d1a060c5ad0182 0x30606082218b5a) (w 0x15da1a2c4170aed 0x129c4118269083e 0x112c19b43478ace 0xd141a380c106e2)) (q (w 0x12c173856704d2 0x17c2060c823094e 0x3dc08543478d5a 0x45c3b880e486e3) (w 0x4d409586c10192 0xc542e5874d05ce 0x77c09286e502c6 0x15dc13d818503c2))))))) (q (q (q (q (q (q (w 0x1c942e5874d081e 0xc5409a81630b6e 0x159c404871b0096 0x3042d68823094e) (w 0x112e13d83448183 0xa36147828d0ac5 0xac2147c0770c69 0x1d40764285850a)) (q (w 0x15da158c41f04f6 0x6fc15944a784e6 0x124c1c284908953 0x16fe1c984748b0b) (w 0x19ba31ac3d107d5 0x183e307863f8d5a 0x1ab613480c704a5 0x1c1e1168549090d))) (q (q (w 0x166e25085410b35 0x12ca385c0830129 0x1c462b384cd08fa 0xf921a3c3470ca5) (w 0x6ba3b8c7750dfa 0x15da14dc29b054a 0x169c1fb42a589c6 0x20b60e081109047)) (q (w 0x210628c851b0f31 0xd32421c5470949 0x11f425748458efa 0x3b40138236908f) (w 0x1aae36886aa9093 0x3b233fc6990cfd 0x1a6433946d180d6 0x159c26685768ce7)))) (q (q (q (w 0x8d414184a88d33 0x20c0f444a9846e 0x212e07a829083d3 0x8ea426c2ed0911) (w 0x18fc329484f804e 0xc6c17883f70912 0x104259463f88f2 0x21462af82328ca7)) (q (w 0xa429c55f046d 0x1541a745c78b8e 0x215e041811e90ab 0x8da42cc0810129) (w 0x77c12a485b82b6 0x128a42ec21504ae 0x15cc12b485f88f2 0x203e407823690c3))) (q (q (w 0x1882431c2870ac5 0x78408f46218c46 0x442311c2cf049e 0x11e425248658056) (w 0x21743f248678636 0x217602382508fcb 0xfa233ec6a30cf9 0xc0424746a38882)) (q (w 0xf1c3b848698a0e 0x21ae01483ea8ee3 0x1e32436c0c701cd 0x1252437c215018e) (w 0xbc43aa48718aae 0x7040af48738e82 0x14ba43ac1330056 0xb9c19d452f89f6))))) (q (q (q (q (w 0xce617383388677 0xcda175c2eb08fd 0xba41ee433785ce 0xc4e172831287bb) (w 0xc42187c2e5061d 0x4d40c2431185ca 0x61e09a8186830b 0x57a23fc4f90a29)) (q (w 0x4cc0ae415f8266 0x586099816082bb 0x205227cc4fb0f7d 0x97c43744fb8ad6) (w 0x140e27885028a2b 0x5ca0bac12f02e9 0xb7417e412f825e 0xbf616f832482e7))) (q (q (w 0x1482191c2df0645 0xb7417d432589e6 0x147e279851e85f7 0x52a23dc4f508f5) (w 0x15ac356414b825a 0x148625d886689eb 0x1e02356c4f31081 0x1714001412d825a)) (q (w 0x16f62de80028b8b 0x26a001c5c30005 0x17ec0d4409b8bb2 0x6a62fe81a88b87) (w 0xd9a2ecc63b06cd 0x19041b345fb8c7a 0xd9e32183668bfb 0x11ea213c65f084d)))) (q (q (q (w 0x1a742a6447b8cda 0x153634f854c8c77 0x109a04dc6a90135 0x1aa431d44278d52) (w 0x189e35286268c77 0x17622e1c6a50b85 0x1a9c2de45d98d4a 0x6a635381a88b7b)) (q (w 0x18aa2fdc6a70bf5 0x1a4c001462b8d42 0x18b6330862c8007 0x17f22e2c6610b89) (w 0x186c2f745fd8cc2 0x175e30d85d68bdf 0x5a1b6c36d002d 0xb9400b42e985d2))) (q (q (w 0xb9e173801685cb 0x5a30dc729002d 0x1cac00b463d8e6a 0x190e38980168c83) (w 0x5a32fc6cf002d 0x541b940178e5a 0x19863748372802b 0xdca005c00b06e5)) (q (w 0x1bc433040118022 0xbae09c82ea86e7 0x186a098c13108f5 0x1be431e447b8dd6) (w 0x18f637686408c37 0x197a320c6e70c85 0x1bbc00b46438d8a 0x197e27287e2802f)))))) (q (q (q (q (q (w 0x1c1a31fc4bb0c7d 0x50c24546618286 0x50c3d182288cdb 0x137c18183608d27) (w 0x203c013815e8d3b 0x19c4349469f846e 0x5439846938c0e 0x1a863af800b0022)) (q (w 0x5f4352c5730965 0x1aa630c82428d4f 0x54411b46c58d6a 0xf5417246cf842a) (w 0x1dd2374c3ef07d2 0x189417d46eb8f0a 0x8ec43a811085f7 0xf2c1e482aa8ddb))) (q (q (w 0x192c3de822a8557 0x5b430643cb8c0e 0x7ec0d7416782ce 0x11443dd41fb8406) (w 0x11460b5885e8407 0x1f62378c2171095 0x1c1e2c0846907ae 0x3461ec80d10145)) (q (w 0xd9a389c0f30432 0x3641634729886a 0x1c642ba821504b6 0xb1e21a83e284b7) (w 0x1cae23584690d41 0x19e03b8067012d 0x23a02ec05d10b1 0xc42396c08100f2)))) (q (q (q (w 0x4441f68387005a 0x1e0623583fa8e6b 0x176033805d0e61 0x1e8e0e881d30b31) (w 0x13c42ec86890a05 0xeb42ec864489e3 0x19160da85028bb3 0x12920f4c2cf03d1)) (q (w 0xe425247bb8a92 0x74c0e7885e8f7b 0x1ef601b87bc83a7 0x164a3dfc4790909) (w 0x165a27bc4f709e6 0x12123ecc2b90afa 0x11e43de437d86fa 0x4cc01782e4890b))) (q (q (w 0x20562be85948fc7 0x210604283b50125 0x72e03c850d0395 0x7b60f681f10c01) (w 0x21662938181095d 0x5400580110c79 0x167c3b2463d8e92 0x1e663ec87988e93)) (q (w 0x1a823ecc3c907c5 0x163a42fc449087e 0x20340c948678b06 0x203623c816b0912) (w 0x1d9234ac6950a3d 0xe44252486f8b66 0x5ac23c84bd08a2 0x21e60da848690ef))))) (q (q (q (q (w 0x21ee269832b06bd 0xede1d783b70d41 0x4a443ec86f0e45 0xfac1c1831090ff) (w 0xed4048488187d2 0x16b438d4883810a 0xe0c0058310910b 0x1a02443c3e907d6)) (q (w 0xf2416346818c32 0x174e2e985f0858f 0x1d52444c5ad0e65 0x10141f4488b8b5a) (w 0x1ad42cc488d87a2 0x4dc0998232911f 0x224e410887e9123 0xd7244ac1fd0125))) (q (q (w 0x61244bc7a70626 0x226625984ad03c6 0x2072175c4fd05d5 0xf6417444fd8c96) (w 0x227603d81109137 0x227e0fe80830125 0x228643a85610471 0x228e33a864f07c5)) (q (w 0x229615d816f0481 0x1282453c1710489 0xc921c7c38f071a 0x9404943258d1e) (w 0xc0c0af4093812a 0x4640f2808c8d1f 0x18ec35748a98236 0x22ae22083ee8c77)))) (q (q (q (w 0xce2456c0cd01cd 0xfc32948af8082 0x150e2a183f48ca7 0xce2458c06105d1) (w 0xf641ff83fd0732 0xc1434748b38ad2 0x16e431281728d1f 0x1896421876a82e7)) (q (w 0x210e28481590921 0x12ba45ac77b0ee9 0x13d245bc4ad0182 0x1bf43fe48b9859e) (w 0x11f424846fd8ed6 0x22f603280e29177 0x22fe266847d091d 0x230604181db011d))) (q (q (w 0x1a3e209868f07dd 0x8542b5885d09f5 0x230e282858e90bb 0x159c266847d116d) (w 0x6e60dc84f0918b 0x231e1fc85a70941 0x61a464c2f10f65 0x1a407648cb83b6)) (q (w 0x8d410c87e2919b 0x23461f688cf8476 0x1e1622a82bd0f09 0xfba469c77b0fad) (w 0xca425648d5860a 0x9bc0a9823a91af 0x118623085be91b3 0xffa2dfc0ab0455)))))))) (q (q (q (q (q (q (q (w 0x70c0ae48db8ae2 0x237e03a80e891bb 0xfaa3c8c5710f21 0x111c2c748e18606) (w 0x1aa6354865c91c7 0x3923cec27b0f39 0x19da012c111004a 0xe641ff48e58ba2)) (q (w 0x181411548e787fa 0x1bc07148e98b5e 0x23b610381a091d7 0x42477c2070339) (w 0xffc1fd839507ae 0x15a4205835f0f4e 0x124a3d3c03f008e 0x144c0ae48f1861e))) (q (q (w 0x172e0b585ca8a27 0x1e923cec41f0f39 0xd82479c3d1080e 0xfba47ac313075e) (w 0xf6405148f78606 0xfa247cc0c30432 0xf5447048fb87aa 0x23fe23e849291fb)) (q (w 0x15da480c2bd0485 0x1864447490389b2 0x24161ec8790911f 0x15a444c87a70965) (w 0x11f43d3c4d70656 0x242603a869e920f 0x242e1df807b012d 0x23da444c8890e5d)))) (q (q (q (w 0x101c3cf48f7882a 0x19a61eb86688f3f 0xff2486c2690aed 0x2374247490f87ae) (w 0x142424b48dd8926 0x244e298848e9223 0xd1248ac17d04a9 0x24321a2c56b04d2)) (q (w 0x138e20f856b09c6 0x8da48bc5310921 0x2424074491982a6 0x246e0e0815c9213) (w 0x24762b782d104b1 0x1f5612e81530fa9 0x11ea48fc7870489 0x1d0c008800b002a))) (q (q (w 0xb3616686f088f7 0xfec1fe83351135 0x20437d46f18ae2 0x1ec08446fb866a) (w 0x1374207890c8e87 0x85c119489b8aea 0x7e40d0423382a6 0x62c1a6492182f6)) (q (w 0x1f9a491c5210636 0x15b425a47e78ae6 0xbc0ae45238a46 0x68c0ed819e8adb) (w 0x6bc1508866924b 0x29405685c6924f 0x3fe14480fe9253 0x392144c283035d))))) (q (q (q (q (w 0x3fc08c492b818a 0xcc41d0840281ff 0x1c4210408d811a 0xc8a1d0c0e301ce) (w 0xf1c31f4403871a 0x14842d383f88c7f 0x208c252492d8636 0x24be20b83ea9047)) (q (w 0x93a498c2f10911 0x211a499c177059e 0x11043cf48478302 0x1fee3fd83f4926b) (w 0x1bca37dc05b0df5 0x155411b46f38b5a 0x1bce37986f6926f 0x12bc37bc39b066d))) (q (q (w 0x15ac13385769273 0x38c03a84209277 0x230c189493d81ce 0x10cc088802d070e) (w 0x230e1ef82ed07c6 0x1c2a486c56b1219 0x1d4072493f83ee 0x211e2b988469283)) (q (w 0x24124a1c7ab07c9 0xbc18749058186 0x4c61718130928b 0x23f2171c26110b9) (w 0x1034482485d882a 0x1b3e12e86ce91fb 0x1bea45bc567116d 0x135449046fb81ae)))) (q (q (q (w 0x24661378918920b 0x232459c00d1165 0x12f4406408d8ae2 0x12c42a884b4901b) (w 0x12d610c89188963 0x1afa228c4bd08a1 0x1cc248cc6ff00e6 0xf8a031c6ff00c6)) (q (w 0x14415589290e52 0xd241a683a9074e 0xd9a394c6f3015a 0x1f7a490c435086e) (w 0x1ef430647df88f2 0x8a40e8827f0132 0x1f741228191045a 0x82c30c85f90ba2))) (q (q (w 0x8a2306c6f302d6 0x174430681910366 0x6ce0b5820b0bf2 0x74c0ec85d30321) (w 0x74e228816b097a 0x843de80990b89 0x1dfc1168489048a 0x17cc2f886070ce2)) (q (w 0x50c23c88890416 0x174e379816b097a 0x17440d9801b0459 0x19120d9c8890416) (w 0x19dc244848706f6 0x174c0c981910366 0x12f430085c30d12 0x82c0e9847902d6)))))) (q (q (q (q (q (w 0x1bcc22884f30286 0x15fc1e7854c83a7 0x170e1bd84f0879f 0x15342dc83c905f5) (w 0x74c2e1857f079e 0x121c19f837b036a 0x22240d986770912 0x64422884f310ee)) (q (w 0x12f42528193006a 0x6ce379847902d6 0x5ca0dac1490459 0x248c24441738de6) (w 0x193433c88110ce6 0x11e41e387fd0c92 0x1dfc3bd891e85f7 0xf261c1894486f7))) (q (q (w 0x1ff41f389291241 0x239424443cf8de6 0x20142514451845a 0x11e418d84a08a9b) (w 0x170e18d83f68943 0x174e05b82130489 0x1bcc2dc85db015d 0x1836137893c815f)) (q (w 0x38a402c0b31259 0x2e405741998332 0xa2243bc0b5016e 0x42408581e5038a) (w 0x2f20e2c11b0232 0x2f61218241006e 0x796023804b07f5 0x90e01e804107f5)))) (q (q (q (w 0x2a144c62f0645 0x20021d9c3bd0766 0x1bcc35643bd8de6 0x59e379816687f7) (w 0xa2dcc6f30b71 0x1bcc2de40038de6 0xaae37982aa8b7b 0x17022e3c6f30b8d)) (q (w 0x1bcc2e245c18de6 0x180637986008b8b 0x17fa301c6f30c05 0x1bcc0d445ff8de6) (w 0x1ab637987988353 0x24a20f6c6f303d9 0x101c3a546f38de6 0x105c36a47998db2))) (q (q (w 0x4ba202c799080a 0x1f2a2f6c5c50bda 0x170434846d589be 0x1f5c1c8831d0a3e) (w 0x14bc29f46918ed6 0x70c0de853e8a5f 0x17562dc85d48f33 0x17a60a585c50bd1)) (q (w 0x2322400c4550b31 0x171c1b348c988f2 0x26401c838d11cb 0x1dd4239802105ee) (w 0x199c1f283e307e6 0x1ac4359864b0b9e 0x199e22a83c70d5e 0xd2248fc2b703d9))))) (q (q (q (q (w 0x8b2491c3a7062e 0x71c08849298286 0x90c39341c98392 0x17a20f2c0cb03ca) (w 0x90e114822b003e 0x2ea245c2250915 0x26405740bb8b7a 0x114c2278806815f)) (q (w 0x94c0bb87ec889f 0x17a6133856b049e 0x245214cc2990b7d 0x10541f745bf8ae6) (w 0x15243f94305860a 0x1fb602083368e4f 0x12b248ac143032d 0xc8a496c4af0096))) (q (q (w 0x1f72315c8070c56 0x6ec0e9494582d6 0x82c4a282290582 0x17c433c877f0c0e) (w 0x50c2f98671090e 0x6440e9c4bd08f2 0xa262e38288928f 0x15b6248856d091d)) (q (w 0x22b24a4c0b707e9 0x1e141fc426384c6 0x206c120494b88aa 0x21341f6494d8f16) (w 0x1e2c3bc876a909b 0x50c4a347798ef6 0x45a4a3c4bd02d6 0xbc43ef494f8206)))) (q (q (q (w 0x189618d862492a3 0x23aa2eac5d500ad 0x1eec1204953817e 0xffc45780e48f77) (w 0x255605280ba915f 0x18963bd86790c49 0x166217dc4bf05f5 0xaf43c287870d8a)) (q (w 0x1d8a362c455016a 0x127c3d047638b5a 0x11543c2894b0f0e 0x1b1605a82bd0d8a) (w 0x8a239bc7370451 0xbc41f347878286 0x115c28c85929297 0x255e2e281ec88af))) (q (q (w 0x256609f81f1032d 0x256e10e80cf107d 0xbe4244495d87aa 0x5a42e0495f828a) (w 0x6a42f549618bfe 0xae430041a9825e 0x58c12342bf857e 0x25962a084a292c7)) (q (w 0x17024b3c06901c5 0x76425149698172 0xc2ef44a383aa 0x87441f4003817a) (w 0x177e178873a817b 0x170239dc40d1281 0x1d8c3af483f815a 0x1d8e09f86008ebf))))))) (q (q (q (q (q (q (w 0x47c02181e1030d 0xf8a48ec91d05a2 0x24721bec2f706fa 0x20419d446788ce) (w 0xe761ad8095073a 0x164a48ec40307e5 0xec0c949418f16 0x163c2bc859292d7)) (q (w 0x25be07a811692db 0x140a0eac1d505b5 0x1a520ddc22f0376 0x18430d462d8c5a) (w 0x9b415186ec8d2b 0xa8e12f87b484db 0x1bb6179831711c9 0x1b92140c2810b5d))) (q (q (w 0x171c490426d84da 0x25ce0c184b292e3 0x8ba0f7c1ef0bfd 0x25524bac13d052e) (w 0xd9a4aac889015a 0x165c1c889778af6 0x222405d49798b32 0x50c0dd866092f7)) (q (w 0x82c09e812c8377 0x204026497d8286 0x15f413f859692ff 0x7be0f981ee84ff) (w 0x7ce28284df092d 0x7bc0e785d50325 0x64444485c10bfe 0x25ea0f7c88902ce)))) (q (q (q (w 0x15fc2d745d58132 0xde40b9457f8bfe 0x1bb22d7c3e507ce 0x25aa376c2ef063a) (w 0xcc0c9496b806a 0x25ae4b583f7006e 0x246a4c0c5c10d15 0xa5c16d49838056)) (q (w 0x4dc09a8250930b 0xc74028834c930f 0x262e265848e9313 0x262a288c51102b9) (w 0x1d7c0d7498b88fa 0xb263af82c8835f 0xa823f2c75f0fc9 0x1d7c14e42a18ebe))) (q (q (w 0xa6e3af829a853b 0x2a14fc75f053d 0x1d7c0fd400b8ebe 0x463af801083f7) (w 0x221a00ac75f0029 0x1d7c41448878ebe 0x1e9e3af87a69053 0x249a483c75f120d)) (q (w 0x1d7c1d949278ebe 0x7163af81c48767 0xa022f4c75f0bd1 0x2fc30d42818422) (w 0xaee15d86008ebf 0x263600580150c81 0x6040fe852703d1 0x263e00a861a83d3))))) (q (q (q (q (w 0x24423b1c5c50ec5 0x121a488c4e1029e 0x3fc08f499188f2 0x23fa07fc0c50116) (w 0x444c744cf899e 0x6c416d48ff8016 0x18020d8c2290486 0x8da4c7c295052e)) (q (w 0x3a209bc1370266 0x23a20dc0750836 0x44c150899383ee 0x265603b81090222) (w 0x6ba4cbc083011d 0x6ba4ccc1f90402 0x42c03c899b81ea 0x6ba4cec2a10222))) (q (q (w 0x132165c2cf0596 0x163a044c1790112 0x7dc150499f8392 0xee403d80970222) (w 0x19c189839c8773 0x71607981c48627 0x51e14b81470451 0xe7612182950c01)) (q (w 0x1a9a4c6c0111319 0x136e26d85bf0abe 0x1ede14f82cb0f6d 0x7124ccc9990341) (w 0x75c09741c5817e 0x33c06a80169343 0x71600981c4802f 0xdf20ecc1d90a3d)))) (q (q (q (w 0x268e338864b08f2 0x19c04b81c102c1 0x5862a0859680cf 0x16fc1a9821b1331) (w 0x706276817d09b6 0xd4e16587ff035d 0xb3c16582a1133d 0x136e2ab855f04b2)) (q (w 0x16fe18d884507e5 0x1ffe3ee89a10b31 0x17042ff82c312f1 0x9fc01181b70b8e) (w 0xf9c116822b06f2 0x1cc20dbc8890416 0x1482422c0d5019e 0x12ca4ccc5c30b4e))) (q (q (w 0x29c36c49399272 0x167438640a78dc6 0x268620e80e6933f 0x12224d2c2ed06b5) (w 0xba24d3c75510e6 0xbae1758563013e 0x1d9411a880f0f6d 0x1b3c37a8215108a)) (q (w 0x85440782ca8f6f 0x5f42ee82ea9353 0x26a4171825102ee 0x1f543e9823502a2) (w 0xbae3db856b042a 0xbaa2eec5b50ea1 0x4d43f242eb826e 0x15ac10a82eb04aa)))))) (q (q (q (q (q (w 0x168c3b442eb8f6e 0x1c262da87088f6f 0x682175c2eb133d 0x6bc10081c10fda) (w 0x1a9c2bb81e70736 0x157c12784d90f06 0x7062b582550436 0x1c32353c41f11bd)) (q (w 0xbac3c1c26704ba 0x2fc062873085d7 0x237e29384ae8fab 0xd324d4c43b0d41) (w 0x13fc16649ab809e 0x5e40d042cd835e 0x1b443ea417983f2 0x1cfc23786d90832))) (q (q (w 0x7e62d887648343 0x68639f81a10835 0x1a8220cc1f90e9d 0x16c43a7441b88ca) (w 0x68606d81a089ff 0xab430687730fa9 0x26b62cf87668da3 0x49437149af88aa)) (q (w 0xfc423786d11363 0x17c39846d187be 0x11543c287749367 0x2d44dbc9ad136b) (w 0x106436886d91373 0x1c8a368c7650e32 0x1b4443e49bb8b66 0x16c39646d185d6)))) (q (q (q (w 0x1414270849080b7 0x26f6156823a8e5b 0x47a4dbc9b70ec9 0x205c0d741dd83ba) (w 0x76c14f823310a2 0x1d4273819f0346 0x2fc320423382a6 0x205e2da86d0853f)) (q (w 0x2492428c2eb0e35 0x17c30d492589d6 0x86449289bf80d2 0x1be411d8237053a) (w 0x2cc0cc84b29383 0x1f5c3ba8477062a 0x1ac433885cf0912 0x16dc39286cd0d5e))) (q (q (w 0x4ec22a83c70ace 0x6c43b49c389d6 0xf1c31f88c90b7e 0x145c0cc84b090ef) (w 0x1dd42cc83150166 0x19bc3bd878b0fae 0x150439289a7057a 0xf1c27589c30b6e)) (q (w 0x4ec22a848110e6 0x270409d88770eb6 0x21cc3a0888908aa 0x1edc08087510902) (w 0x1b9409285ba8333 0x205c42887510332 0x16dc15941998da2 0x8dc2488217038e))))) (q (q (q (q (w 0x54c27288d910a6 0x214414e823a90a3 0x26fc0d1819f03b6 0x1d542728153096a) (w 0x66636881990df2 0x23d225ac5c1089d 0x21de19d885186d2 0x2422464c9370f39)) (q (w 0x225c428833b0092 0x159c32f88c902a2 0x1d420f85510aaa 0xf7c0cc84ef0f3a) (w 0x12220ccc6d107e2 0x16b40cc433b9146 0x1e3c3fe41998da2 0x67e0b1819e8cbf))) (q (q (w 0x240a3c7c5a70941 0x18ec40a48518ace 0x1b6a31dc57d0422 0x66636885ad0332) (w 0x8ec10b814d035d 0x205614e814d846a 0x16ec05a89b50ea1 0x205c36882eb0e36)) (q (w 0x7fc02d41998332 0x1b440cc87b680b7 0x7fe05a89b48333 0x66636885ad0331) (w 0x1c32368c9b50f6d 0x4ec0cf47098e12 0x67e1e3863f1332 0x1c342d681990e1d)))) (q (q (q (w 0x9c40fc41998332 0x664138874f0332 0x205e3a487668c7f 0x9ac39189b70c7d) (w 0x62436386d9016a 0xbac0cc82710e32 0x1afc48c88ee84d7 0x12c43ac463f8312)) (q (w 0x1c2613587089147 0x1c1405a89b51005 0x1b1c364870d04ee 0x9ac38181890332) (w 0x166a0ccc70905d6 0x196432d867f0d66 0xc7c22d851907e6 0x9de32787fc84d7))) (q (q (w 0x125a175c4431351 0x67a2cdc5070602 0xc6c3aa88731356 0x1d042e186591022) (w 0x5243d8419f878e 0x1b26062875e8b87 0x702381c5170961 0xc7c46341c182fa)) (q (w 0x16d43b2445b88b6 0x55418384968e0b 0x3cc398470989ce 0x44180835a8ebf) (w 0x1cc403180450116 0x18842e881b0808b 0x22e16585e880c7 0xf2a14fc0c5053d))))))))) (q (q (q (q (q (q (q (q (w 0x16fc32a803312aa 0xcf4178876b033e 0x1d020cfc755078e 0x36c0cf85e98d4e) (w 0x1daa0cfc45504f6 0x1e743a046a78f1e 0xa5c14a83fb0d4e 0xf1c21b8435033e)) (q (w 0x15ac11e87550e66 0xf1c37e419f88aa 0x7043ad819f0bd2 0x1da42758455018e) (w 0x1c143a8819907e2 0x1d9413d87550df2 0x1b020cfc7650b46 0x1bf647585e98256))) (q (q (w 0x1d443b489b50166 0x1c6c3b2827b0e0a 0x1eac14c419f833e 0x67a14cc20b0fe2) (w 0x1b6a0cfc7650b46 0x1d440cf878f8252 0x13c2df419f8e0a 0x24440a782ed0346)) (q (w 0x1da422a808b0402 0x99c37c875109ca 0x80627187410b46 0x31c10081c10eb5) (w 0x1c140cf83c707e2 0x67e3b282670df2 0x70606780d50c35 0x1c143a8819f0f1d)))) (q (q (q (w 0x80605986d0833f 0x1d94100827b0df9 0x1c143a8819f0e36 0x1c9438287510f1e) (w 0x11ca0cfc7650b6e 0x22d43244201923a 0x16fe18a835a89cb 0x2392368c0f70211)) (q (w 0x67a18fc321063e 0x1f5449e46fd89fe 0x16c40cf479d919a 0x1f56063893c8f57) (w 0x1eac3f8c3f107be 0x22d6059893c9007 0xf7c4018719136a 0x26ec3d5874f07e2))) (q (q (w 0xedc4d247ab833e 0x200e219843f07c6 0x8b42d7802307cd 0x228a011c6070c96) (w 0x58c18a8517093e 0x179a2d7c7f90b32 0x52c21a80f10bc6 0x2dc04d8297052a)) (q (w 0x8ac11683e50002 0x82c303864b0046 0x26b2000c3c70532 0x26e36c819f0f56) (w 0x1afa078c7030eb1 0x394037814b8256 0x10842f1c9b50166 0x1bf41f883df08de))))) (q (q (q (q (w 0x26c20086d90f52 0x10d437645e78312 0x67c2f389ac8e07 0x170e17c85c28bcf) (w 0x1eae37e89af033d 0x1ffc324849f11a5 0xf1c33383e30b32 0x140c24582da9147)) (q (w 0x6940e786210ce2 0x1ffc2f686b50d5e 0x228c21b892104d6 0xaf40c483c70fde) (w 0x16f42f586f30d1a 0x29405689b50172 0x10dc4bc41a58332 0x196c35a83e30ff2))) (q (q (w 0x184430b86190c96 0x1aac16341cf878e 0xaf40e781a50406 0x6644da80b90de6) (w 0x1ffc3f487d6834b 0xd9c333826b12f2 0x122e0cc8189078e 0x1afc31f820700cd)) (q (w 0xedc3d0812b02c6 0xf8424584250af6 0x16f42f581a505ee 0x26d415e80b90de6) (w 0x88c2cf84ed0ece 0x179c03a872f033e 0x1bf414c86e30416 0x26c20086d90f52)))) (q (q (q (w 0x2943d583c70312 0x19e2408199015a 0x15fa0d2c6a90ee9 0x51c100847902de) (w 0x17443bd86650482 0x1944324864b0c32 0x127c3ff416f8416 0x1dec3c587f90b32)) (q (w 0x1f841db80448403 0x7342c080f308da 0xe742c7810b0716 0xa4c14b84331242) (w 0x181432481b107c6 0x73c3f782010c3a 0xa64371846f0e5e 0x69405c80b3078e))) (q (q (w 0x1d4c28283f10416 0x8043f740458ece 0x11cc33586630c32 0x1141f0817306ee) (w 0x167c28287670e12 0x1d4c273833d0312 0x16f42f585c50de6 0x2b410581a50172)) (q (w 0x26b2022c0a50e5e 0x6640338045057a 0x6242008275033e 0x1b6404d87a904ca) (w 0x1163d586fd0bce 0x16f43f785eb0401 0x194432481490c32 0xaf41e383e70f62)))))) (q (q (q (q (q (w 0x19e4da80b70172 0x8b409d812b0c7d 0x1fbc0b182010c0a 0xaf4276820b0312) (w 0x52639785bd0bd6 0x196c35a81b70ff1 0x185c30c86070c96 0xf1c24581490c22)) (q (w 0x17ac2e382f7057a 0x66403382f90b7a 0x2dc39780b90312 0x5bc1f24149936a) (w 0x18bc0a4843502df 0x19c17c85c70b82 0x1cbc0cc8189078e 0x2dc05c82bd067a))) (q (q (w 0x16bc3f74149936a 0x430886550d5e 0x26d415e80b90292 0x67c2cf84ed0ece) (w 0x1bf42f3833d0e5e 0x100436c87a90332 0x1143d581890136 0x11409486fc808b)) (q (w 0x20ba022c19f1376 0x240204dc1710642 0x11241dc41498416 0x69615b82ba82e3) (w 0x6ba0d8c2930221 0x157c10d81b791be 0x73e2b982cb04b2 0x1bc3738995053d)))) (q (q (q (w 0x67c2d680448403 0x4c62e38130833f 0x9d622a82f100cd 0x18a4490816f06cd) (w 0x16f42e385c105ee 0x11541e385c300ce 0x26d405b80b9057a 0xa66333897882df)) (q (w 0x26a14fc14112f9 0xbc43d7409b8172 0x1c0c1f342bb8286 0x1dec32787d707ca) (w 0xdde1e386050c16 0x192430c8281053d 0x1eb41f242818ca2 0x5040988280853f))) (q (q (w 0x19442e8822b045a 0xe8c3f041318416 0x11ca140c52d073e 0xeac42a439d8cbe) (w 0xee637b88988757 0x6ee30386710375 0xaec212c5490f65 0x1dda15dc14305e2)) (q (w 0x1494258448b81e6 0x15fe42581ae89cf 0xf9a2d7c181039d 0x250c0da45c18906) (w 0x162c08841b5815a 0x179e249848f0056 0x17b605c81690ff5 0x874398806b01c5))))) (q (q (q (q (w 0x15cc12782530306 0xd8c1b282988c53 0xa2605686f30512 0x124a14cc3070bcd) (w 0x38a1b2c48f0a22 0x1afa288c0e706ae 0x18439845e78742 0xc1c0ad84928c7f)) (q (w 0x11e02384b28cbf 0x17d433f895f0365 0x11e430886150ce2 0x15fa333c20b0286) (w 0x15fe2b982590302 0x1ec35083b100b9 0x42c08880f701e6 0xaee26082ba80bb))) (q (q (w 0x1c8a1d8c32909cd 0x19ae2d984e78b5a 0x1f5a346c3010fb5 0x9fc30046a992f2) (w 0x1fbc114814702ca 0x196c30c85d10d66 0xa7c14487d70cba 0xaf40a181b50b8a)) (q (w 0xf1c10584550bda 0x1cfa0dac9b5016e 0x16ba13fc4d109a6 0x1b8c15082af018e) (w 0xa2637a866b024a 0x15fa2d7c1fd0e15 0x60412481af0b06 0x1bd406382cb039e)))) (q (q (q (w 0x4a436c81250dc6 0x16b433585b10e9e 0x31c1658628839f 0x4a436c81cf0dea) (w 0x16b433585b10e9e 0x3dc03e86a0839f 0x92642f810b0222 0x15fe29f82050295)) (q (w 0x143412483af0a4a 0x1cfc33581250dc6 0x1d3c39f81cf04fe 0x73e2d6827f0b62) (w 0x18143bd878b0d51 0xf1c2e1822d0b8e 0xaf437580b70416 0x1ac31f458388aa))) (q (q (w 0x42c07185c381e6 0x1bac0da80b30866 0x73c38c827d057a 0x1cbc3ae849905aa) (w 0x49437184550e7e 0x167c3b381290db2 0x1c343a985b10e9e 0x179a0dac5ad0cd6)) (q (w 0xaf437580b30256 0x6d4144871904fa 0x1d9c22a81290db2 0x16b42d8859f0e9e) (w 0x19ac16a83f107be 0x149446b41b584fe 0x1dd42ea83e4839f 0x17e43bd864f12d6))))))) (q (q (q (q (q (q (w 0x4a433b866f0cea 0x251213fc3c708aa 0xa2615e84bd0cce 0x1f5a2f3c4bd1321) (w 0x1dec21b8435063e 0x2b41e3866f04fe 0x16b44d6427f814a 0x19cc27885e6863f)) (q (w 0x8b414f8609086a 0xa5c14a81ef041e 0x50c3d982f705f2 0x1f5a0f7c4bd08f2) (w 0x175401c87bd0b4e 0xf9421a84f08b4f 0x181c32586710cc2 0x1db401c81ef0be6))) (q (q (w 0x50c3d982f70fae 0xa5c25e8479078e 0x83c2dc41ef8cd6 0x19fc11686890f7a) (w 0x195432c85d10376 0x11e425e81430cba 0x256409580568377 0x15ec49084f10bae)) (q (w 0x19cc474829f0bce 0x2ec304820f0bea 0x1db40f78039045e 0xbdc17c81bb0fae) (w 0x11e41e381430f66 0xe63358129097a 0xa541fd845b09e1 0x19c411789750cc2)))) (q (q (q (w 0x197432a84350ba2 0xbdc01c87750ee2 0x50c33583c70f66 0xe622a8479097a) (w 0x191c15c85e501dd 0xeb42bd84270406 0x1acc239838f0bb2 0x196c095867f0cc6)) (q (w 0x1dd432a86590ef6 0x1f7c2d382f707c2 0x2a405680a504fe 0x1d3c22a81250072) (w 0x1d7433583c70b62 0x11e425e81430e5e 0x1d4c386823d063e 0xe60da85ad0eb2))) (q (q (w 0x5ac33387ef1359 0x1d6425e80390e32 0x6d42d6870d0ea6 0x48436f40398cd6) (w 0x15b40de849080af 0x160421f858e8177 0x6bc165829081df 0x7f410281050abe)) (q (w 0x1c404a80910176 0x4ac36c86bf010a 0x162422481290d42 0x16c43a784df0dea) (w 0x41628280ef076e 0xf9c28b89410c91 0x123c24882ed0f32 0x163c2ab85790ada))))) (q (q (q (q (w 0x141407783b7020a 0x4162cf876709be 0x45c29f80f7076d 0x6d60ed81e103c6) (w 0x4a436c80c704b2 0x15b42a8855f0596 0xf1c08282af0542 0x115426f86f50a0a)) (q (w 0x167c3b381250dc6 0x4162d8874f0cd6 0xb9412580610099 0xe8c1cf80f3023e) (w 0x14443cc87770736 0x123c24882990492 0x31c26f86f50ada 0x13628280ef076e))) (q (q (w 0x6bc29481db0a7d 0x6ee16582591096 0x12c2ea84e51005 0xf1c0c3803100c2) (w 0x1aac40140318db2 0x1d9c28b84f90b32 0x786282857e837b 0xe7c0de85c30231)) (q (w 0x96415a81e10746 0x1a840dd81ab0062 0x157c23e858f0892 0xedc02685510aae) (w 0x1bd428283c701de 0x2b411e845509be 0x1b8c05486d9018e 0x167c3b38105024a)))) (q (q (q (w 0x19ac38685b10e9e 0x15440da84da8063 0xabc150856d0596 0x1b6406380310b1a) (w 0x1bd428281050152 0x19ac09286e309be 0xc638685b10e9e 0x7cc398848b02b9)) (q (w 0x38c288806b00c2 0x4a44da86d90166 0x1b8c018871904fa 0x167c3a78767024a) (w 0xe42d6873f0b62 0x1bfa018c66b05aa 0x13d2018c0310b5a 0x1362cb8039856a))) (q (q (w 0x172a082c78b0d99 0x58c25841b58636 0x166418a87c10a2e 0x1dec3c587d71036) (w 0x115432886490c32 0x21640d741bb857a 0x786165811e837b 0x193c4918989079d)) (q (w 0xbc426083c70c6e 0x1a443be892283c7 0x11542c983bd0a3a 0x15040a3859f0ece) (w 0x19d43f989510a92 0x1d740f186b30c16 0x2b417884c10e5e 0xf1c33582bb014a)))))) (q (q (q (q (q (w 0x78e18b851e828f 0xf2a0a3c14709fd 0x204432a864b0e52 0xc5c4b841ef8cb2) (w 0x1f5c05680a5063a 0x192c2e783e707c6 0x145c4b686af0d62 0xc3c1bf84490a7e)) (q (w 0x2ec15782ed005e 0x11f42b6848f0922 0xcf41e383df0996 0xb2a124c4550a0a) (w 0x3cc083811700f2 0x394147805906da 0xe9435f80c7010a 0x11cc350812b0db2))) (q (q (w 0x1bd421984490252 0x19ac09286e308aa 0x10dc21a86ac84ff 0xa6622a879312ea) (w 0x125408880251235 0x1ca436c82ed018e 0x146428d82990152 0x9fc2c7896d0aae)) (q (w 0xf7c210850501de 0xc6c25f833d07e2 0x19742e881b50e32 0x196440886550c96) (w 0x196c359877b0cc6 0x1b8c12487590ed6 0x51c3a9866b024a 0x1d74397870d0dfe)))) (q (q (q (w 0x1d3c2cf876708aa 0x961e380310b5a 0xa64115854508ad 0x20c4a7889e84ff) (w 0x31c09583a50d7e 0x2a41f086d908e6 0x7bc0e682cb04fe 0x9414982af0542)) (q (w 0x196c2e886630d66 0x1dac38c865d0ef6 0x1d6425f831b036a 0x115409286e30492) (w 0xf1c3a7859f0ece 0x19ac37a872f0eba 0x1c3437f81470ea6 0x962d885ad0062))) (q (q (w 0x21b2018c4cb1175 0x8c308414784d2 0x9261a3818e83df 0x8a213fc30f06c9) (w 0x10bc1ee4299827a 0x86c3f382910142 0x86e02c87308143 0xec2148c4df0b35)) (q (w 0x12f43ef429f89a6 0x79620681e48573 0x73a15dc57310b1 0xb8415541cf89a6) (w 0x5ce16e81728557 0x2ba16ec4c112a1 0xa7416640af9112 0xb860548954859b))))) (q (q (q (q (w 0x2052119c26f0465 0x22440a6431d826e 0x4de09b87e4829b 0x1bb21a3c2df0c55) (w 0x3407f436585be 0x68613781a081ff 0x18ea140c52b0501 0x1cc0b8436d8582)) (q (w 0x6ce0a181b282e3 0x1e6a16fc2df12f1 0xd540bc438f855a 0xfa41c2831106ae) (w 0x57c4488217035e 0x123446880050386 0x156c2c7856107da 0xab411d8447046a))) (q (q (w 0x8ee25d84a0842f 0x3fa17dc2f105f5 0x12f433340ff86de 0xb7e27b82de86ab) (w 0x1d8a100c0c70401 0x1f044af87b302ca 0xd5e2a285410afa 0x1e2c2e382df0fed)) (q (w 0x187405c80b70ef6 0xe7e15e82db0dd6 0x19c24183630b05 0x2e422a888902de) (w 0x17041164067936a 0x19542e8864b0046 0x2064267416f8cba 0x19aa1d1c3c70376)))) (q (q (q (w 0x16b436c874f0252 0x106a1d8c5b1075b 0x4a43a743bd88be 0x9942d687f08797) (w 0xf3e2d883b1004a 0x62419e80671359 0x1141e787190e1a 0x16b43a7875d004a)) (q (w 0x9d44d640678cd6 0x62439780670e7e 0xf3c38c874f004a 0x19e2d6870d0cd6) (w 0xc540b1849d01e1 0x1abc3eb87ef0b32 0xf1c000816f0c22 0xaf410584b90e5e))) (q (q (w 0x26d405b80b908aa 0x10cc2ab858e8003 0xc6c3c985050e5a 0xa4c09d83a30eb2) (w 0x41bb822b045a 0x62439789b5016e 0x82c3ae80450972 0x26b42d687530cd6)) (q (w 0x94386874f00ce 0x16c42d683cf0e32 0x19e09486d88003 0x4078c2a31361) (w 0x1d3c1d6866b0b5a 0xd7a0b7c5ad0e32 0x16c40b7422b80c2 0xfcc17685be82df)))))))) (q (q (q (q (q (q (q (w 0xf1c328865d07ce 0xb2c42b835284eb 0x2d44da84fe86a7 0x5bc33586d90ece) (w 0x644b843778b5a 0x174350807f0716 0x163c29d850d0a16 0x21d407b82390ab6)) (q (w 0x1d7421981110216 0x100a03fc2ad0e5e 0xe440eb849f0c5a 0x206c2cc84730482) (w 0x192c30c878b0cca 0x1e4c1f286510c92 0x2dc05c86e300fe 0xf1c22a89b5024a))) (q (q (w 0xcf43b382bd0002 0x19ac0b785ad0902 0x18321c8c5ad09fe 0xfc43a789b50166) (w 0xcf40d043a387be 0x5340bc87308343 0x53615687730f36 0x1d3c1d6c1250dc6)) (q (w 0x9bc27680750342 0x16b4000866b0722 0xd5c36641a186ee 0x9be30c878b0ce6) (w 0x11f40dd8819091d 0x1aac40d4357878e 0x1864176824107ce 0x1afc038827506b6)))) (q (q (q (w 0x5ac2e583150256 0xaf41e383570eb2 0xddc37a82330dfe 0x1d9c22a84df02de) (w 0x141407783b70cd6 0x415681a10ea6 0x16b433589b10b5a 0x19320d0c5ad09fe)) (q (w 0x1304328864904de 0xd5a119c2f11296 0x8cc3a985050996 0xe8c37f81b50eb2) (w 0x4397875d078e 0x11541bb81a10e7e 0x1d9c4da80b9016e 0x5bc2d6874f0cd6))) (q (q (w 0x1a0425240018b62 0x62cf800082df 0x68609281290d85 0x19aa119c0c7026d) (w 0x3c4335426f80ce 0x1d6426981ba84eb 0x51400d83e3101a 0x404057807f05f2)) (q (w 0x88c06d86ff078e 0x2e40008099004a 0x19ac22a82bd0dd6 0x1c6433589b10ea6) (w 0x1fe137802504ea 0xcec32485410209 0x163a04cc2f10ffa 0x156c2af86530a6e))))) (q (q (q (q (w 0x3cc11c87310aaa 0x10cc088810b10ea 0x640a280e50132 0x49437180af055a) (w 0x10840da84c10eb2 0xf7c1f8807f0e7e 0x88c06d8001078e 0xaf437580b90166)) (q (w 0x9413a871908aa 0x19ac37f876704de 0x1fe2d687530e9e 0x58c3eb81eb0491) (w 0xa0414f83230a7e 0x1a0c35086270716 0x126423e84c30d1a 0x137c19e85050902))) (q (q (w 0x200c02e4099876e 0x63c35f81eb00e2 0x1abc2fc864b0256 0x126c18a85990d6a) (w 0x2643ac816b0b96 0x1bac05c80b3078e 0x1c6426f8455057a 0x1414077866b05aa)) (q (w 0x73c2a788c280bb 0x6ec346848f0d42 0x137c33583c708fa 0x253204cc50501de) (w 0x5ac0c985f10efe 0x6c02e80990eb2 0x40415680af003e 0x2e411180db0002)))) (q (q (q (w 0x1c6422a82bd0dd6 0x44200fc66b04ea 0x123c1878449070e 0x6d43ac84cb08fa) (w 0xf7c282801f0e7e 0x2bc00c86e3055a 0x2e411180db024a 0x1c6415e86eb0002)) (q (w 0x1fc335827508aa 0x1d3c3b3826f004a 0x662cf85ad0dfe 0x122200fc06501c9) (w 0x17c4338878b02c2 0x7743f040258be6 0x186433f87ba80bb 0x6203fc65d0cb2))) (q (q (w 0xbdc27e40198b62 0xf1c16d839f0c3e 0x229204cc2bd08aa 0x2be15e851b111e) (w 0xf0403981710625 0x16f405c89b480e7 0x131c2cf86850ece 0x1d74022872f0312)) (q (w 0x1ea433580ad014a 0x405486d90032 0x1cc35f41018b5a 0x1d4c04c81eb0256) (w 0x2b437a872f07be 0x1b8c2cf876707e2 0x1d7402284b90156 0x1b6400c87a90cd6)))))) (q (q (q (q (q (w 0x1ce2d680010152 0x263c03984810991 0x167c3b38455015e 0x26c37985c50d0e) (w 0x6241e381010932 0x1cfc3ae80450e5e 0x19ac10580ad014a 0x2a436c80190f52)) (q (w 0x1c343a785ad0002 0xfc445a40738b5a 0x26605486d907be 0x1f5430c81490e31) (w 0x115404c83f50cba 0xf7c1f8859f0ece 0x1d3c00c866b078e 0x438680a90db2))) (q (q (w 0x1c62039c0730b5a 0x1a6c12e86d91372 0x1d3c00c866b0312 0x40603985ad0133) (w 0x29c0ff87b50e31 0x29e2d680010db2 0x1d9c05380750759 0x12e433581010b3e)) (q (w 0x1d3c3ae8019008a 0x1ce03985ad0e7e 0x19ac3d485e31359 0xcf4210874f0032) (w 0x1b641ef83f100e6 0x4062d680010152 0xfc419e84210f39 0x40405486d907be)))) (q (q (q (w 0x1cc2d680190002 0x404c870c8003 0x1dcc4d940738b5a 0x26c4156814d071e) (w 0x11425c866b014e 0x1c343a7875d0032 0x26b403985ad0002 0xc3a000c5b10b5a)) (q (w 0x94a00cc35106fe 0x90a022c5510abe 0x1d9a039c1a7052a 0x16b43a740999012) (w 0x4062d686f4814f 0x29a082c5ad0db1 0x53608285b10252 0x123c0e1858b0d1d))) (q (q (w 0x26ea0b0c3030f96 0xa540f6414d829a 0x44c1d9809082e3 0x21408f411381ee) (w 0xe5404a41bb88ca 0x1c8a0e1c085023e 0x1dc08941dd8252 0x90e0fa81968227)) (q (w 0xdcc008801505c9 0xb6a124c30d0612 0x184c3e14225844a 0x115415e81490f0a) (w 0x9be1e9824884bb 0x22242dc85db0161 0x252200dc01b0163 0x152c1144275879a))))) (q (q (q (q (w 0xb0c0b287dc8503 0x24604080908587 0x1e1a17bc27b10a1 0x151c42642f98416) (w 0x1f2408f4309878a 0x70e04181c3022e 0x1dec3c3854b0fad 0xc4e33b866f0ba2)) (q (w 0x94412981631009 0x9142a3816e84a7 0xbd4244416f905e 0xdcc17442f5828a) (w 0x15602a82428647 0xfa407283d51161 0xb92121c415060a 0x90c1f780c5017e))) (q (q (w 0x8aa121c305082a 0x111c121422b882a 0xc160fe81ae8487 0xcee39a88a10221) (w 0x164a1a8c05901c5 0x7f40e141d983b2 0xd6e12f813686af 0x1d5a1b9c0b712d1)) (q (w 0xc921bbc4f30476 0x8ec29085fb03ae 0xf344bd423b86ee 0x17141b988a6864b) (w 0xade15b81a50bfe 0x8e2039c20d00e5 0x6d44d64377891a 0x1d3c39f86ff0eb2)))) (q (q (q (w 0xc921c8c66b0b5a 0x1dac1fc848500a6 0x19e43bc82d7032e 0x19bc18985f90ef6) (w 0xc6c25e81430cee 0x5b4058419788aa 0x1e1c1178521041e 0x19643b785d10cfe)) (q (w 0xfb43eb85590cba 0x49437184470612 0xbd42f382ed0a02 0x167c3b381970912) (w 0x11e40a184bd0636 0x1d4c37f87590e1a 0x36c000874f0e7e 0x2c633583910b5a))) (q (q (w 0x2c433581290209 0x5b62d687588163 0x1cfa053c0b1014d 0x16c405340b18b5a) (w 0x1c640788066814f 0x1d3c37f87670b96 0xc6c05385ad0b3e 0x150a033c16d0cd6)) (q (w 0x115405a86c50f0a 0x16c403380b0814f 0x3c60f4899c80cf 0x1bd409286e3088e) (w 0x3c637a80f082db 0x5b435f41978866 0x1ec188416d8256 0xf5407983ed0212))))))) (q (q (q (q (q (q (w 0x38c03280590e62 0x2cc09286e3088e 0x5b438c827d04ba 0x88c1d8812b0d7e) (w 0xab419d406780ce 0x19c38689b1088e 0x16cc2cf866b0ece 0x19e2d885ad0e9e)) (q (w 0x5b62be82c10b2d 0x1eca0f4c40f1219 0x130417884510a96 0x5944b0420f8286) (w 0x12b40258184845f 0x1554425404b895e 0x79c16942d78a9e 0xbd617887be85a7))) (q (q (w 0xc2631e800108f5 0xc4e1c980110671 0xc9638b80010e29 0x14ba19cc4cd0925) (w 0x12ca19dc36906fe 0x23721c8c1350272 0x40437c439389ba 0xe7e29884ae8203)) (q (w 0x24e21d1c5050061 0x3e09c8135001e 0xeb609c81330921 0x82c05280ad0005) (w 0x39c39d827c8007 0xece052883e8763 0xf1609c81330da9 0x4e609c81330b09)))) (q (q (q (w 0xd4a0e9c1d30325 0x3243dc43cd81b2 0x135c44c43cf8812 0x6fc41643e18ace) (w 0x3fa0e4c1c9092a 0x177c1f140ff88ca 0x23a1f9c64b0ce2 0x5ba1cbc097072e)) (q (w 0x9220b7c16b0636 0x1bc41ff84290732 0x22621ccc57107a2 0x10f40054047808e) (w 0xa1408843f5888a 0x117448742858212 0xce623e833887f3 0xfa2201c40f094d))) (q (q (w 0xefc44f441b887a 0xbde20782f68843 0x1ac430c867d0a99 0x28a213c5950d6a) (w 0x2742b140a3843e 0xfa41f5842b0732 0x27623e857107a2 0x243a10fc5071315)) (q (w 0xe662b4840f0192 0x6e21f5c06b1161 0x19c449882f51346 0xbd6177881c8373) (w 0x2420ecc1d90b2d 0xd417e442980b2 0x236a01ac349069e 0x34c12a442b866a))))) (q (q (q (q (w 0x46210ec575043a 0x20402d80891336 0x10f4368405b81ae 0x35e1df80908113) (w 0xc3a217c40507d1 0x1b6a016c02d070e 0x25ba21fc70104f6 0x8ea0fdc1fb058a)) (q (w 0x9ec476423b8932 0xde40b942c580de 0x25ca0b9c3e707ca 0x1722197c573065e) (w 0xde610a8235049a 0x60442381e704b1 0x21a419b41e78ae6 0x1a941cd8451802a))) (q (q (w 0xf6c1ec800d08fa 0xa0c125823488af 0x73c00a424b842a 0x124c2488385061e) (w 0x15cc05088610462 0xf542ac800708fa 0x1e1ed809f07b2 0x1c1258457095d)) (q (w 0x1142003c47d0ae6 0x12bc12c839b01a6 0xa2c2c3800d0d4a 0x11f410a80070ac6) (w 0xa3414383790ae6 0x11f42b980070ac6 0x210c0d74007842a 0x1c009847d0302)))) (q (q (q (w 0x12440e38238801b 0x340db809f82b2 0x11f42b98013000e 0xf744314007842a) (w 0x14241b78239035e 0x56c32f8491066e 0x4d40c182e7000a 0x15cc25784ad108e)) (q (w 0x36003821508fa 0x4e10a847d013d 0xf741b5830f1225 0x12412c828b0ac6) (w 0x15cc19781830d4a 0x34003821508fa 0x27c1728912813f 0x6bc006800708fa))) (q (q (w 0x56c48b409f8026 0x27e006847d013e 0x124173865f066d 0x60429681e70d4a) (w 0x1c10a847d013e 0x4cc48b409f801a 0x3623e800d013e 0x42007c3c5001d)) (q (w 0x158c1e982490fea 0xcdc02482590516 0x210c0d782150956 0x34007847d0576) (w 0xb92024c5250ae6 0x244a04fc4931066 0x12cc0c1809f0fc6 0x3c003847d0092)))))) (q (q (q (q (q (w 0x27a024c573001a 0x12b40c182e702b6 0x3c003847d095e 0x244a007c573001a) (w 0x3400780490606 0x14c4256400d88fa 0x56c3f182e7091e 0x15cc23e8007013e)) (q (w 0x4d41cf83ac801f 0x3e2b9847d001e 0x1262b9833512e5 0xb9418585250015) (w 0x4c0d787cd1226 0x12cc25683910302 0x12400382150ae6 0x6f204fc47d001a))) (q (q (w 0x124c185800b0f9a 0x15cc00982e702b6 0x11f40248007042a 0x1e006809f0662) (w 0x24099813911e1 0x3c04f832b000e 0x132c23e800d0092 0x26124848e800f)) (q (w 0x363a280010e95 0x92400485130671 0x22fa004c4cd08fa 0x1b32007c389070e) (w 0x11b2009c7f70cae 0xe8a024c36906d6 0x27e282898b0792 0x1242050c0c506a1)))) (q (q (q (w 0x472062c50509be 0x15a420140d381ea 0x4d623483988267 0x6ca09cc4eb0589) (w 0x146422d41818416 0x6ce1c2833a8307 0x5ba0dbc2f107e5 0x239c457416f897e)) (q (w 0x71e20683b0837b 0x1c3a001c8890005 0x4420e7c6db0152 0x6fe4c18285037e) (w 0x12a0f3c301043d 0x12e29f84af03b6 0x1a5c1b3845903b1 0x6402541d992ee))) (q (q (w 0x15c4256815b02a6 0x132c4c5803108fa 0x12e1e188948033 0x23fa0d8c4330361) (w 0x130448a4135826a 0xc6c03f876a83b7 0x1fe1e3816b097e 0x392125c6711261)) (q (w 0x10943d7428380d6 0x3dc21d8430850f 0x263c0f882da8517 0x80c28d85fd0d5a) (w 0x9ae22a880104d6 0x1644146c8090ec9 0x1d04271881e8577 0x1c0425e84bf0eaa))))) (q (q (q (w 0xb163b287050ea2 0x1d443a084e30f1d 0xb963aa87650e0a 0x8242a2878b0099) (w 0x1361f387af0c92 0x13405581bf0dc9 0xcf4211830f0706 0xbb409d802f05ca)) (q (w 0x1a6429888bf0062 0x11541e383df07e2 0x231415d876905aa 0x1c3c38287510eca) (w 0xb143ad8755000e 0x9a43c7404d8e36 0x1d4438d8765009a 0x4a43a8404d8e0a))) (q (q (w 0x107c48642c58e0a 0x1d9416286db05cb 0x13426084b90e82 0x1d942dd871b0e02) (w 0xb9e2db8764809b 0x107c05987c50bd1 0x7fc15e86db0dd6 0x13043a082e70e4a)) (q (w 0x1da422a87010eca 0x13438287510576 0x20040f184c28607 0x1e2c4a282c30ff2) (w 0x1a5c343877f0ef6 0x1e3857a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(1,6287759928510736227634058669236230),(3,127008962437301),(4,41376907172466382389112919395623305348),(5,119860593524869),(6,139104865665236),(7,1121523316177870989),(8,119860593524871),(9,314473645684364581773125361719),(10,119860593524883),(11,1008906931979452512),(12,589330793846625478553500041397),(13,25388475337673277540737030),(15,972861642219069573),(17,567607605098280528745254893184366885879814),(18,735374770567666330341938282532),(22,116561655931021),(24,129757876101284),(26,6653437518339196800118881595760708),(28,1121496924475826239),(34,1022421581367271574),(35,609136625549358428175966994583),(36,1144037465621446861),(37,1013406133157740684),(38,9297915675617211883574),(42,89464347903048400192700433),(43,1008892084880941081),(45,4503227306075627347725015414014087),(46,76774980764688875527520398),(49,589385676195812714953657517110199597547526),(51,9335079439123485098071),(57,6247229765882245932743214602797062),(63,255044061059665595344949272617),(68,120410818715788),(69,9187302802008508219542),(70,571993285661066193087746924678),(72,936828446482432135),(73,936845489248256133),(76,2080894),(77,3800421137435417001991),(78,4685803661178187157829537433280644),(79,9335092958719869878472),(80,101165338599559),(81,945858736420995219),(83,38387195238940657437827097),(87,38387195225417763256680495),(88,16980181064),(93,71335183677961894102442152),(94,945856537599066259),(96,1121523314164293729),(98,1139536614974365860),(104,118209446625427),(105,999903583431532686),(107,923317647600320647),(119,1139540462795194525),(120,76473708716138327721615505),(127,1013423726082072711),(128,163),(130,16979787800),(135,923346238124040346),(137,68007870329103000978653317),(150,28318010464902690997973752619012672195767316824068),(151,10847144907794660253702),(152,31149669887231648398653689182141701081080587763718),(153,1121523864993964185),(154,9298280527668155351193),(155,1107986675685302422),(156,1121489227089125521),(163,136903694672025),(164,11437553318590417379350),(165,136349106315329),(166,16980574360),(171,828761848849604741),(174,810742502202318980),(175,1026915284316102788),(176,626472924070994128540091883688),(179,2150190453584585897409895756611588),(182,1720444882952609847),(183,31133049917338539434254358),(184,122105418783588687511167017),(185,6896266878942124277306173086023684),(186,10847144912193109417990),(188,8560118008751278063751),(192,886454532439467932373360123908),(193,38387232159456451411697686),(194,819750800968704134),(195,1035923583082487942),(203,76473708716117985011572829),(204,761165517469425716),(205,833265998501306502),(207,761166618121920597),(208,85772108308545),(210,14905446628856175190060),(212,262474118076930293647676858374),(215,102266259734690),(216,86321058783293),(217,76775349870719781284741294),(218,314467903397401870129397424169),(219,126034354072506568654004260),(220,567608270077408843649317672512805564653634),(221,1013423728363749521),(222,609136020532996765652469620886),(223,76170444067904165986476189),(224,138550747259012),(225,5152286701149666042906178862850184),(226,999920074092650643),(227,614083246664808811495439933590),(228,8449626720234194182301),(229,76471494859125663271723153),(231,1135006072345108501),(233,21103604058730494755186195042805252104),(234,11806208974138462560295),(236,8276168942867201505423600160178242),(237,89464237222577361335427080),(238,136352327540761),(240,8191178622027722571918),(241,4605659245423012984010748476721687108960821289),(242,8191322753158112985223),(243,127008962617545),(244,1121523864993980569),(246,14905446628855839596585),(247,423327881523802620236784059633297164222470),(249,1139536613296603300),(252,2031841),(253,58337201673477412225163406),(255,38386973832974677137874969),(256,626464157034187869881665462326),(257,1720444883154198590),(263,30528992889953937791459348),(267,1139527816062607517),(269,9150274191577006022788),(270,968375087236694163),(271,127008962617540),(272,16711843924),(274,96716463925152233394839573),(275,11363464595622852853780),(277,70125556787483129102409863),(279,2150098843603716459575852614696964),(281,1107986675685302425),(285,59485508650031222213458178638443257922),(289,9335011878529454547097),(292,1031444175731146949),(293,126034354072509867188887588),(295,855785096552431766),(297,40877614983828106289944744062851145801),(299,9076653869361651949718),(301,1117010918041362486),(302,38386973832963681350492182),(305,972895729965523097),(309,2341892650473189798089817202642203920591985609011303456809),(310,623990696688986379089479933980),(311,1031441426817859781),(314,1540282755446136851),(315,15827761329388399509577),(319,42041541452770861791971978035911262340),(320,1387154318989631524),(321,972888030699503749),(322,76170444067904166254846092),(323,257522056684620191652699734036),(324,314467903544966811121101479977),(325,9224385468831423414429),(326,2064510),(327,7674552683927042113669),(328,125907840344228),(332,11363464594523139973161),(333,869298643609600157),(334,851279847053607069),(335,127007486189734),(336,1139514621251829917),(337,1139511323186667673),(338,9187586560124268388536),(341,32039670540121858879045636),(344,136902687924377),(347,28317776302992558027903688022702974432708674076676),(348,13134545706772720951337),(349,2089212),(351,14905541226988472623148),(353,11437553313092724973609),(354,16911966233),(355,1531277205727518788),(356,106115691282594),(357,105015642783906),(358,9408654724793481052317),(361,9372022455321329352886),(363,1112493574183149725),(366,107598198429891477224464425),(367,123324527485173324740878398),(368,3136189716049103593478),(369,1121500773102297223),(370,1121523864054456473),(371,2064577),(372,950348591616016516),(373,1117016417478754461),(378,12544222866021097775177),(379,1121523315238051993),(380,11363649245956488470569),(381,31133566511758590756855849),(382,12027736550504854511622),(383,972894631259349149),(385,9297915675618151424085),(386,837766849014022289),(388,9335034403677772824780),(391,954875284611965060),(392,1026932878649892996),(393,8486484173537817460935),(398,828761848916811933),(399,2072702),(401,65894242622850078675615876),(402,1139528367697477686),(406,7933005284632488460420),(411,963883583378350214),(412,1121523316177797284),(418,1121523864859762841),(419,262474119257666047147497807878),(425,67102135271651103778979985),(426,93997782959226897801060393),(427,628941247698933842576762085512),(429,1107986125795041430),(434,262470492369558262365773406226),(438,4685968444562810036279),(440,120960977436829),(441,14647106643980540108804),(443,8744788123567508594866),(445,15237433991081509568534),(446,881516070503235683983752314957),(455,1139511872942481555),(457,75264081897717705106325636),(459,932341889620869256),(462,250093207855174734044971270217),(464,614085967227608363417778438289),(465,139103724937380),(469,99135754568056224505733137),(473,14647097636781151133702),(475,136354073288905),(476,40878608940755437874414784485063458950),(478,136354543165644),(482,125908377215139),(485,136354474762265),(486,67103315912816914985099409),(487,123709488152729),(496,616563963369035775440288284806),(501,7785431311701242953865),(506,995412629462950021),(508,9076811514592278274198),(509,314470321470415540720478142508),(512,101709120864280),(514,119311306506264),(524,2031712),(525,986407079945846941),(528,112711687086220),(531,314473646274736963220564008998),(532,936832844864520327),(533,8523368657784918950023),(535,990909030103433240),(543,1135044007710490648),(549,9187586561773334241433),(551,119687567288493311217205314),(560,8302025743849005637831),(563,77077507516117049700319382),(575,1135037413527748780),(593,13208337187768711503919),(595,9187586561773535666329),(596,76169411045734638519992476),(600,1071984270166769830),(602,2150175607069896720337864199553028),(627,16980115520),(632,4021795574921199894572),(637,1121500773102297238),(639,16980574304),(641,200118431744044),(650,140200014946457),(657,1148545463832068262),(718,16711581748),(720,1032256),(727,114360954527880),(733,16913473600),(734,1769950938648330244),(738,1823994134176776196),(739,1842008532686258180),(740,945855437886111891),(741,314467903397401868480129982505),(742,31133308234815862091358230),(744,3547445),(745,1396163716931960851),(750,16913473632),(752,3547417),(756,138548129570881),(758,28412966863738020437499911),(759,3350823),(762,3481897),(763,99437875234398051556966408),(764,3547433),(766,14942340130748496445506),(767,1783483730447679532),(768,1819512527466643500),(769,1842030525603495980),(771,3416373),(775,2924855),(780,3547447),(781,138548264091780),(784,3547457),(785,999900284628361366),(786,124825428261900238379884582),(794,118761685950660),(800,819735405523927094),(801,684627416702812184),(802,200118431744049),(805,3416405),(807,3514709),(809,9076843046387410083975),(813,3514711),(820,1108005919353659542),(821,2072640),(822,107598382910851808959569961),(824,3416421),(825,3481957),(828,3383655),(831,3481959),(841,126034354072493372836585513),(842,9298064320797154025604),(844,1121523316177961144),(846,8449581680390435315848),(847,8412544059460740776073),(848,136354073264332),(849,1139534415280120018),(851,272378244514577835265767391305),(854,519972560299795235629690440237428496515116),(867,101715093651496),(868,138548733993092),(869,136901614051380),(871,100617462030469),(873,119302649348120),(884,8117540287060575830148),(888,69823657410009289765077124),(889,15089819494550180372486),(893,1040449722765156487),(898,2064609),(899,139102919516317),(904,1121523316177813670),(905,118209647976595),(915,107598124516805045628854313),(917,136354408882380),(920,136349240836228),(922,68916889244808477935108253),(923,1400652473018236964),(924,119307279974472),(929,990904628500709521),(932,2089208),(943,1116979029653635204),(949,12618036868861838114889),(950,12618036870511105556559),(953,846777897163497605),(954,1540282755446382614),(956,124826276812127629019258942),(957,3383639),(959,3383607),(960,972895730905170070),(961,101717107875892),(964,138003475005653),(965,3383679),(966,1148519072331612310),(967,138548666441793),(968,8523368657784919367830),(970,11363577185613537116185),(971,16711680064),(973,103366442524819),(975,120960709206169),(977,1720444882952527919),(978,1139529467276443805),(979,75264155684704446714396840),(983,25692699239112873404039188),(987,16913473662),(992,11437553318590417354790),(994,972888030699503761),(995,7969898764532966408337),(999,16711352344),(1000,1387141674270367780),(1001,136901480063140),(1004,1531274456948449348),(1008,76774980764688875326193806),(1009,108312969494662),(1013,89464348029142593159110694),(1014,963883583378350217),(1015,11437553318590417379366),(1017,107598124629397786098835497),(1019,1540282755446382662),(1020,12618144956902162473030),(1021,28412966863738020437475350),(1022,12544240884268099321929),(1024,14093884489946423287870),(1027,14610298737421724516418),(1028,2039934),(1029,1139538264443338916),(1031,101167217918125),(1032,3481929),(1033,990895282651799685),(1035,2031742),(1040,16710901785),(1041,257522661627167870579594543126),(1042,136893560250423),(1043,138551350796313),(1044,6789217068525882196125),(1045,136899399000129),(1048,9187586561773334503608),(1050,89464237222577360865640456),(1051,120958896808083),(1052,936843839980814476),(1053,2039872),(1054,1031445275444158597),(1056,113811265822860),(1057,1044961022799421613),(1058,136351724003460),(1060,7969822201691711414405),(1063,846777897163235461),(1065,124806919266468),(1069,1031425481885761669),(1070,1031441426146336915),(1071,1139547059999326365),(1072,8523251547150365401238),(1074,990895283188768901),(1075,1139540462862303419),(1077,972894631594369157),(1078,118759605330073),(1079,2031809),(1080,1130533264211607716),(1081,1135032463845400645),(1083,315820256432433954840263435291243008016516),(1084,107598235323386769858469924),(1085,8523368657784785150088),(1086,2031680),(1087,16643792921),(1088,8412688192243150422148),(1089,113809185407112),(1090,16711598134),(1091,68916815471344631917691080),(1092,67),(1093,16711975012),(1094,136903963369685),(1097,794649),(1099,574473094970082794893887996036),(1100,609136625549358428175966994566),(1101,1121522215726538905),(1102,990904630581108881),(1103,114360954527884),(1106,11437445232199360462895),(1108,8191282194922742087814),(1109,1139534415280120004),(1110,972895729361543321),(1113,75264118746180302954217619),(1115,9187550532977523703905),(1116,1121496924476006553),(1118,828746454143213701),(1119,1121526065091354820),(1120,788221753742688392),(1122,1121527164602982497),(1125,1035925232349929606),(1127,887312493034512518),(1130,990910679573143685),(1135,9076843046387410395302),(1136,1031443076219551945),(1137,9335178530960543547549),(1139,9076770979996205965462),(1145,1139528917520195737),(1147,1031445275242733721),(1148,968373436022988947),(1149,120960776315027),(1150,1040449724912705683),(1151,138553096519884),(1154,1040432680737775752),(1155,75264155698215245596508328),(1156,564565947324812474809859645590),(1157,923334691171475592),(1158,1121523865061089433),(1167,122105418783589787157012521),(1168,123314344747336099095494722),(1169,99135754568063921825587268),(1170,9187307307257403048072),(1171,76473265944715673285705885),(1172,11363649242107862130708),(1173,118757524570247),(1174,9076870068535266394247),(1175,1121513419298078873),(1176,107598235323386772274618404),(1177,828762948495548566),(1178,1139534415213011097),(1181,1121523865061089449),(1183,936844941103079560),(1186,11437445230550093045801),(1187,38387195256937462955900969),(1193,828755250437578897),(1195,2150098845719447346883892655210500),(1196,89464348029149190027550728),(1197,115461003124883),(1198,117110270566547),(1199,107598235323386772274356229),(1201,1396207697866973206),(1202,13208422760010325221414),(1203,828755250437603461),(1207,855786744074911886),(1215,7305658333200229924999),(1216,1643850149081956356),(1217,98967322140813),(1218,11806208975238309740589),(1219,1107989974287311011),(1220,99135754523020228232028167),(1221,129757876101316),(1222,981897982156128310),(1223,14905446628856040955950),(1225,6457121613859492298888),(1227,792729751416569992),(1230,9335043388883439165585),(1231,1474612),(1232,1121520014622662806),(1240,136349911621697),(1242,38386973832974677137874966),(1246,1139511872942538909)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2713900,get4 s2713900 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2713900 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130c1a1865b0ff1 0xb0c057818f0c2e 0xa5c4c781ed045e 0x17143438229052a) (w 0x18142f880a5015a 0x82c2f686f303c6 0x892057c455078e 0x78c30e80af031a)) (q (w 0x82c2f686f3057a 0x1d842dd8455078e 0x1d9438287510e66 0x7bc4a240af8e1e) (w 0xce20c6c20b097e 0xf9c21982ed037e 0x6343ad813107ca 0x97409280b70dca))) (q (q (w 0x2bc1738725057a 0x1d84387820b0bda 0x1c043b283c70e66 0x1d4415d876908aa) (w 0xc0c3aa804d0e0a 0xa7407a810e815f 0xbc18781250dca 0x107c0d788bf0062)) (q (w 0x1a6429388430a62 0xf7c37c88c508fa 0x1d440ff86db04e6 0x1b0207ac7650e0a) (w 0x1d0420f812b0f8e 0x9cc07a875b097e 0x7fc4da86db0166 0x1c143a884b90eca)))) (q (q (q (w 0xc0c3aa80af0b76 0xaec3b487010eca 0x62c3ca404d809a 0x19742f085d101ba) (w 0x2d405487750ff6 0x2262054c20b078e 0x740b940af866e 0x17d432785d30326)) (q (w 0x1814304860b0efe 0x26c0b587af045a 0x1eda06ec3c70416 0xf1c3fd810f88aa) (w 0x5ac3b287050ea2 0x251445282b68263 0x8c2db86110e4a 0x4f40a083c70136))) (q (q (w 0x1d843998131016e 0x8e10587650286 0x168c3b482c10259 0x4f41058761128a) (w 0x4b639981410286 0x196c17a844f0ed5 0x4b430886170c96 0x4c405b83730046)) (q (w 0x82c04d87330ec2 0x5041e387050ea2 0x14e41ac40238eca 0xc5418d8741083e) (w 0x124c24b8477094a 0x1db449083e305da 0x185c325867f0cb6 0x1bcc09686110c2a))))) (q (q (q (q (w 0x137401181cf014a 0x1d8409d81430eaa 0x5ac02687650e66 0x1c3c105809b0e02) (w 0x8e1e387050ea2 0x9e4096c1710e49 0x4c42e280b301c6 0x64436d80ad009e)) (q (w 0x1e54114822d0326 0x184430a86070bea 0x1343b287330ec2 0x82c04d870102d6) (w 0x4c601183c70e1e 0x16dc39282970349 0x247c392413d8ec2 0x64402780e304f2))) (q (q (w 0x1f4430485f50326 0x1d8405685c5027a 0x12d4312413d8e66 0x6020a0c2f305de) (w 0x5040c980dd003a 0x181430486790bea 0x1b6c09e87af045a 0x251412280b3016a)) (q (w 0x1d9439987610262 0x26c380816b009a 0x1c143a8870f0416 0x37200ec023078e) (w 0x174c052816f06aa 0x5ac011801d016e 0x1c3c105804d0e02 0xc542918768803b)))) (q (q (q (w 0x9d41fb816308aa 0x18143bf877b0ba6 0xf1c05b80a5045a 0x134410587050ea2) (w 0x114c1a340238eca 0xf1c1fb877506ca 0x1c1408787508137 0x14d41ac40dd8eca)) (q (w 0xd942588741083e 0x2d436d87f7062a 0xf9421a84370136 0x1814305877b0c9e) (w 0x1d843d7822d05da 0x82c3828751078e 0x8c06e876509a2 0x145c400409b8eb6))) (q (q (w 0xc5429184b10ed2 0x1d443bd878b0fee 0x3743b284d10e0a 0x8a44c785ba816b) (w 0x8fc05a86050263 0x58c10587650ec2 0x19742e88130816b 0x2b42e280b50eea)) (q (w 0x58c0b481650136 0x82c3b287330ec2 0x1c3c3ad802301ba 0x6442db812c816b) (w 0x185430385f50452 0x4f42e282410c22 0x82c3998761015a 0x1d0420f835c825b)))))) (q (q (q (q (q (w 0x1fdc0c9804f067e 0x1824060877b0bea 0x8b404d82ed0c0a 0x1fec059812d0f5e) (w 0x13440268023016a 0x82c1e385ed0eca 0x1d6c06e80a90db6 0x1d44380870f003a)) (q (w 0x14c401840238e0a 0x50c3aa8031918a 0x743ad80230276 0x1d9438287510e1e) (w 0x8bc3e0401d8e02 0x19742a2857d0c32 0x26d405b87f90026 0xea43c582de8047))) (q (q (w 0x24843fe839d0c92 0x4fc2e38023062e 0x2e415e83c7028a 0x762011c9b5016e) (w 0x6dc1ce86af0752 0xdb204dc3c71242 0x12c430184770a2e 0x25640b181650966)) (q (w 0x26c2e380530326 0x2e41e38315062e 0x14e01189b5016e 0x4c32a85410495) (w 0x8c01280530ff2 0x3d415e875510e6 0x1da42db87410e4a 0x1d8425385a3083e)))) (q (q (q (w 0x1c0438287510e66 0x13442b3801d009a 0x4e3ad80dd0eca 0x20242db81ff0e49) (w 0x8e3b287050ea2 0x9b2009c0130db6 0x642012c4330872 0x180409f84870c8a)) (q (w 0x19fc2e282470946 0x196410982110c32 0x1d843ba87fb0cba 0xdf42f8816b0e66) (w 0x19bc4af83c70c92 0x4c23c804d0e02 0x26e09f887880a7 0x6942ff82c10b41))) (q (q (w 0x26e3b081d10136 0x3ac17d841f0e81 0x4fc0d28725004a 0x26c0ca8191009e) (w 0x13438287510ec2 0x1b6c139870102d6 0x11e400e87650046 0x19bc2f880130eaa)) (q (w 0x8640358694804b 0x1d0420f890901d2 0x1714012807f00d7 0x1ccc05980b706e6) (w 0x19bc4af876504e6 0x4c23c804d0e02 0x7401186db0eaa 0x14c1098980804b))))) (q (q (q (q (w 0xf1c39980250ff6 0x1c04337895f02d6 0x4c3aa8479009a 0xc8405c8822804b) (w 0x1894059806a80a7 0x1b6c139802506f6 0x14c00e87650046 0x1c040b5875508f2)) (q (w 0x961e3804d0026 0x1b6c139841f01cd 0x2cc00e87650046 0x1d442e587b680a7) (w 0x16ec18d87650e0a 0x1c0400980530e82 0x16ec3b240538eca 0x159420f82a480d7))) (q (q (w 0x26d42e687690e82 0x1d44012805300d6 0x9cc00987010e0a 0x743b280230db6) (w 0x1d943828751021e 0x146421a81b88027 0x1dac35382fb0caa 0x13743ad875508f2)) (q (w 0x1d941e3873309a2 0x1d4422a804d0e02 0x8cc211401d8e0a 0xfc43a0801d0aee) (w 0x1674130856b07be 0x1d9440480130e36 0x107c3c740238e0a 0x98401184e90aee)))) (q (q (q (w 0x15ac38287510b3a 0x1ac3b280130e36 0x1c143c787508047 0x1c6c172802580d6) (w 0x14e3b284e90026 0x4c38d80c70049 0xafc104829880ff 0xe63b082db0072)) (q (w 0x145c3f588c50ea9 0x9ac40081d70eb6 0x1d8401c82d9131e 0x1343b283c70e66) (w 0x1c0401180130e36 0xe6382875100d6 0xe43d181f10d59 0x1c0439987610bfa))) (q (q (w 0x1c143a8806b08aa 0xad402283928073 0xb1c10182ed10e6 0x11f40c1875a8137) (w 0xbb4439839308ee 0x22f404d80391246 0x1acc17a812b0d82 0x17e42e8864b1022)) (q (w 0x195432c865b0c42 0xa3422a87750cba 0x1343828751078e 0x1d0403580230446) (w 0x1c6c134807f00a6 0x23a01cc7650026 0x10c1028079007e 0x95445c82cb030e))))))) (q (q (q (q (q (q (w 0x15ac2af847d008a 0x194c0d9404384d2 0x188c0e280970fc6 0x1241bf80bb0922) (w 0xb418783850706 0x22f42b580430726 0x17dc4c4404384d2 0xa1c17080370066)) (q (w 0x10c3aa88730286 0x49409586e50d82 0xf1c1ef83f10df2 0x1343b287050ea2) (w 0x8c11180130e36 0x14c3a0870100d6 0x4e2c8803900fe 0x2022019c1250dc9))) (q (q (w 0x4e01287650026 0x1dec33c876d0475 0xbec3378435086e 0x743ad875505ba) (w 0x1d0400984d109ba 0xf1c399802300a6 0x1c043b287050ea2 0x259c059825c8027)) (q (w 0x5fc0be861b0e36 0x1d940c4843f12a6 0x4ac36086db0026 0x1c6a00ec7050ea2) (w 0x1864364808b0fde 0x1d5432e8155029e 0x743ad84bb0ed6 0x1d041e386f908aa)))) (q (q (q (w 0x67c3b286db0562 0x1c143a887610026 0x81c0d187b702c6 0x4ac360806f0272) (w 0x4c36d8189087e 0x16ec38287510eca 0x4c3b284eb0eca 0x763b285bb058a)) (q (w 0x7fc36d806f0bd1 0x168c3b482e70e4a 0x1c143a887650026 0x9606f81368047) (w 0x108c03681c1026d 0x1674138856b004a 0x24ec1ef83f10e0a 0x66425c80230e36))) (q (q (w 0x8e0098765003a 0x9c409b86cf0381 0x1d9400e859d0ad6 0x21dc44b40258026) (w 0x1d5425d8741083e 0x24140a981510eb6 0x12e41388179124a 0xe418e80328073)) (q (w 0x9438d81ff0db6 0x1c942d187690046 0x16740cc827105ce 0x1d443b28013003a) (w 0x4e1f883df0e0a 0x1b2443585611091 0x186a00ec0e701da 0x1d92011c0cb0186))))) (q (q (q (q (w 0x1d9200ec01d04e6 0x39a00ec01d082e 0x1d343b2840f04e6 0x32400e87470026) (w 0x743a380130e9a 0x961028304803b 0xce3f686531131 0x210a01cc0791071)) (q (w 0x227a021c47d0996 0x116041811d0206 0xdc2024c55306b5 0x4c3a3404d887a) (w 0x104c47040538e9a 0x1b622f828a80d7 0x93a03fc8cf0c69 0x11fa01ec03f007a))) (q (q (w 0x7436d408b8356 0xcd4023842a8137 0x2a61e9841a808f 0x24341a2840f00a5) (w 0xf4c03540b58f1e 0x2ee2d685dc80d7 0xa1a060c2770c15 0x1e4206ec20f0a8e)) (q (w 0x22c29f40df8aba 0x372045c19b030a 0x37617884c10286 0x3d644083f507d1) (w 0x16b444284d10169 0x4a05ac0bb1076 0x14d41af40138002 0x8f438883e1007e)))) (q (q (q (w 0xba2087c47d016a 0x476072801f00b2 0x13642b3844b0f9d 0xdc001412d8442) (w 0x17440a487ef045a 0xe10582bd0c32 0xf7c01bc5ad00a5 0x1ad2096c12d0263)) (q (w 0x11342cc81398006 0xbdc3e7413d8de2 0x1fc4cf412d825a 0x267c2d6809a80ff) (w 0x60008724827f 0x14941dc80331255 0x2d411e8567116e 0xce26880bb025a))) (q (q (w 0xca414f822b0115 0x1e02045c525075e 0x2c13f41418192 0xc601880ba828b) (w 0x52641d88250169 0xffc25880b312c5 0x102c06f87a6829f 0x222a06fc0b5047a)) (q (w 0x54605d8525118a 0x88412483d1125d 0x55644581510f9e 0xdfc214812b0d75) (w 0x20ec029850f117e 0x133405780bb0f9e 0x8f40a8812d08fa 0x3e0078567016a)))))) (q (q (q (q (q (w 0x3c20b84a70011 0x55405780050022 0x4b405a823d0ace 0x133423e81510f9e) (w 0x3e09880099116 0x1244011813b0279 0x16b410f85310616 0x202405a82bd0202)) (q (w 0x231428b847d1076 0x267c20783f10176 0x4c626687cf0266 0x4cc098814511fd) (w 0x133400483df001e 0x4b40a8888b08fa 0x58418440098f9e 0x43c1cd81e711fe))) (q (q (w 0x8f423e88c5120e 0x135c05d812d016a 0x1f3c004841f1116 0x2403580368013) (w 0x10a4360400f9116 0xc429a89830256 0x1f3c41d84a70b5a 0x3c05780bb118a)) (q (w 0xdbc445847d099a 0x2d411e812d0012 0x141445f40318ace 0xc420b8053061e) (w 0x159c00780af000a 0x1f3c05a812d047a 0x11f4004836b06de 0xc3a002c88b099a)))) (q (q (q (w 0x22fc01787e3013a 0xf5c02385310922 0x2314002840f120e 0xdac445847d099a) (w 0x8f42b387cf0012 0x40405d812d016a 0x262928134800b 0x1d1c49880030ced)) (q (w 0xe0a187410982 0xcc43f9860f029d 0xc31a80f505da 0x2445b855d08ee) (w 0x13443a084810ace 0x20ec40481250dca 0x744cf80b50292 0x2ec0968701000a))) (q (q (w 0x221c001400987e2 0x3e240855d08ee 0xc2a081390b29 0x3d2001c1430e8e) (w 0x22dc28b800307a2 0x1b942688481001e 0x52441d8809024a 0x4b43808005016a)) (q (w 0xda41b583f10176 0xe00e899f0012 0xcc00f855d1101 0x4ac12e86c10166) (w 0x202400180530e9a 0x2d4240883b0176 0x16b4002801d133e 0x103c20b80368007))))) (q (q (q (q (w 0x23fa001c7cf0006 0x1b9405482ff0116 0x20ec05d823d024a 0x135c41884130902) (w 0x1b6c05a80030ace 0x1609685ad000a 0x1b6c02980c901bd 0x16b40028003025a)) (q (w 0x1600583228007 0x1772004c56106ed 0xe00185ad1126 0x1c02002c0110009) (w 0x9c44cf400f8b5a 0xce22388d48063 0x267a012c0250125 0x10340a04047846a))) (q (q (w 0xefc04b4053864e 0x22e27d899e80d7 0x267a049c2a9133d 0x55c4cf4097846e) (w 0x2a612b899e813b 0x267a057c261133d 0x1dcc4cf40b58472 0x3d612f899e81bf)) (q (w 0x267a087c215133d 0x5644cf412d82a6 0x4ce0ad899e8263 0x57209ac22304f9) (w 0x8c44cf41398446 0x506156899e827b 0x267a09bc137133d 0x1f4c4cf4145853a)))) (q (q (q (w 0x53e427899e8293 0x267a0a8c515133d 0x12a44cf4153901e 0x55e429899e82ab) (w 0x267a0acc25b133d 0x1a7c4cf415b8e26 0x586414899e82bb 0x267a0b2c2e3133d)) (q (w 0x216c4cf416991f2 0x5c62e4899e82df 0x267a0b9c2a3133d 0xb344cf417990c2) (w 0x5fe3cd899e82fb 0x267a0c1c9bd133d 0xe3c4cf4185842e 0x63611181c68317))) (q (q (w 0x267a0c7c2230509 0x644cf4007800e 0x7600e899e8033 0x267a0c8c6cf133d) (w 0x1244cf409b8136 0x10e021899e8093 0x25a004c009133d 0x13040db41998aaa)) (q (w 0x141c26f848e8337 0x32c072419f8602 0x6a20d1c061081a 0x17440398063052e) (w 0x109c33f896480c7 0x16b43a540738c2a 0x840c041a58e9a 0x8610589290572)))))))) (q (q (q (q (q (q (q (w 0x1ce0b580731289 0xf141f584150d39 0xebc00241a990ba 0x21741e981a90702) (w 0x1620a88e111ee 0x62007c00f0dfd 0x32c0714007800e 0xea41a4401980b2)) (q (w 0x3d409b41a985de 0x1cc41ca828e8367 0x47c07b80f308da 0x1c403341b9822e) (w 0x16dc39041bf80de 0x24cc0b041c18006 0x71e3c1810f0dea 0x6460e381911089))) (q (q (w 0x1440e3c03b0699 0x7460418992839f 0x11a096c12d001d 0x16cc00e41d78ac2) (w 0x30c065873083b3 0x1040eb83fe83c7 0x1a82020c0cb01d2 0x14cc25940cb876a)) (q (w 0x17c00741d7896e 0x79e275800e80bf 0x103c00180c31165 0x56c00c873083df) (w 0x1d7a0ffc0c9117a 0x46e08f811b0102 0x261c12881770289 0x23020bbc783021e)))) (q (q (q (w 0x190c0be8077004e 0x944067814902a6 0x43c05781650116 0x68436c82d10ade) (w 0x40409581510d6e 0x1b5c2d286d88293 0x119a0a4c1510292 0x1e0c3c64165821e)) (q (w 0x1d3a0b2c10f02ca 0x4a40b282d10116 0x574047408b8292 0x232c0c3816f0106) (w 0x1dc06a810f049a 0x2bc3a7415d802e 0x15bc087815d04a2 0x5dc06f415d85a2))) (q (q (w 0x5c168815d0f06 0x16a42b786df0d7a 0x49c09481210116 0xc1e5408b8292) (w 0xc36c808b0b52 0x1b5a045c1510116 0x1afa02bc1a100ae 0x9542b586e30246)) (q (w 0x31c0878059007e 0x31c07a80e301ea 0x31c07a80e281bf 0x5fc0a982b28293) (w 0x1cc4006817101fa 0x1074204841105aa 0x1b8c09186bf00ca 0x5244368049083a))))) (q (q (q (q (w 0x3d408780c701be 0xf40a982ca81bf 0x66405440fd821e 0x1cc404e80270596) (w 0x38c02480bd01fa 0x40407a80c71342 0x15ac09b404981be 0x3d406fc74f017b)) (q (w 0x26c2091c049018e 0x3d40638123017a 0xb3c04181b88293 0x101c0b086bf01fa) (w 0x4ac0248101021e 0x48c05e80e701c6 0x52404580f5018e 0x1afc0ff83a08117))) (q (q (w 0x4ac05e81490116 0x31c02480f50246 0x53c08981068093 0xfc048408b80ee) (w 0x1adc09486bc807f 0x49c09586d681eb 0x4a405e86d881fb 0x94205ec04901be)) (q (w 0xb2c0a280271182 0x54c023809700ee 0x1b6432180278ad6 0x5a023c10f0202) (w 0x4a4377874f004e 0x2f406a80cf008e 0x12408780fd01ea 0x20c03b804a802f)))) (q (q (q (w 0x11e2da8844804f 0x22c0234027804e 0x16d437a4047828a 0x9e00b8027008e) (w 0x5c02485b50db1 0x49c2da86be808f 0x5c0138047808e 0x11e0238016804f)) (q (w 0x242045c5b5002d 0xd4c01e83bd00f6 0x1bd404080390596 0x1ec350403d8786) (w 0x154c0c3806d113e 0x93c0dd81910a9e 0xf41e180a902f2 0x2740bf87308123))) (q (q (w 0x24416782cb028a 0x11c04586f5007a 0x1b6200bc017004e 0x16d4013c6e30242) (w 0x5e024801700ae 0x5c0578049004d 0x2bc02486d8804f 0x24c409403d802e)) (q (w 0x1cc2023c11b06a6 0x227c0a28813007e 0xbac02383bd00f6 0xf0c08782590376) (w 0x454175810c807f 0x1e410280391082 0xf0c16782cb028a 0x1ec44f81ae808f)))))) (q (q (q (q (q (w 0xfc1de803905ae 0x1cc4422811b0102 0xfe02383c31026 0x20c025807b0779) (w 0x1161e18145008a 0x21442280d30049 0x110c17583bd0376 0x20dc01f40258786)) (q (w 0x1afc0238045004a 0x49c0138017015e 0x5c05786f5007a 0x2bc01e81290e9e) (w 0x1e41644017802e 0x2040fd811f011e 0xa9c409864100b2 0x1902012c1c50dce))) (q (q (w 0x71409a88bd0032 0xff2012c0c9004a 0x3242078569023a 0xccc4bf4027838a) (w 0x16408f898d03be 0x444320808300f6 0x940a08813133a 0x1c1c37381c5004e)) (q (w 0x21c42c740258192 0x16403d80d6804f 0xf6383846b131a 0x103c0a081d10269) (w 0x22f400f881300ca 0x3cc320401f8192 0xf44ce8109003e 0x11ac4c6807b0dce)))) (q (q (q (w 0xa9c088401f8e0e 0x11ac4c6807b003e 0x1ec189401f8e0e 0x1bec02d81d1127e) (w 0x1c1c00f81e5004a 0x1b9c4ce808100b2 0xc9420b8718807b 0xf602c892b007a)) (q (w 0x1904186820100cd 0x1e9447d83ef023a 0xc941218719082e 0xfe01e86e70e2e) (w 0x1bc03b81d11339 0x7c0e280250c82 0x7e373803d007e 0x9630d85ad0e61))) (q (q (w 0x1f1201ec2af0395 0x9ec007403f881a 0x11e277800e808b 0x3a024c4e1001d) (w 0x99c007404b89aa 0x16e103800e80af 0x3a033c1f7001d 0x1d4007406f80de)) (q (w 0x1a6034800e80eb 0x3a045c265001d 0xc4007408f82f6 0x3e0ce800e8063) (w 0x4e2048c18902bd 0x62409a40938312 0x2760288956812f 0x1a4a035c05b00d5))))) (q (q (q (q (w 0x50c178819b0362 0x60417e40a98982 0x87437987190c5e 0xd340b1803b071a) (w 0x18cc33d8193069e 0x13040a182f10be6 0x1ec054403b815a 0x42c1c580fb002a)) (q (w 0x10dc149829709e2 0x1a4c163866d0866 0xec32586710336 0x3840328059004a) (w 0x10243a78889009e 0x13040a182f1034a 0x1ce406e80ab0dc6 0xee06d84050e8a))) (q (q (w 0x38c04b80f10ec9 0x4ac35f881303c6 0xb7421982930eb2 0xb54338819b0d26) (w 0x13040a182f10e9e 0x2a606e80ab0dc6 0x130441a809d0fd5 0x2ac0cb86e2813b)) (q (w 0x13040a180550d7e 0x1d6411787190eca 0xa5c2f9809d02ce 0x2b43ae80a5052a) (w 0x217c07840bd81ba 0x2ac37188070716 0x13040a180550d7e 0x1d6411787190eca)))) (q (q (q (w 0xa5c2f9809d02ce 0x2b43ae80a5052a 0x140c336405581ba 0x1543ec864d0ce6) (w 0xa5c26082f1017a 0x15606e83b30d16 0x1541b183a90069 0x130417886f30c5e)) (q (w 0x17cc04e81670c66 0x1d740528295052e 0x2740e780dd015a 0x1304178875d052a) (w 0x17cc06e80ad014a 0x71c0c940558c66 0x14631985f300a2 0xaac49080c10451))) (q (q (w 0x7b41d4838d041a 0xbc40ed834f069a 0x171437984c10286 0x2ae06e80a5015a) (w 0x19b417e83630a05 0x8a4304867305ba 0x50c17881a7041a 0x11dc0eb40bd8982)) (q (w 0xbc430486730fe6 0xbe40ea81748183 0xc643ac85710182 0x16f42f5861f034a) (w 0x58c2e281ed062a 0x1bcc31780bd013a 0x130402883b30d16 0x17cc02a82f10286))))))) (q (q (q (q (q (q (w 0x1d7406e80a5015a 0xa043fe409d9112 0xae4339864d0c12 0xd0404e8921006a) (w 0x2ac06e86f30c5e 0xbc40a184c100a2 0x1d742f9863300aa 0x1c9c11440359112)) (q (w 0x194432685d10ce6 0xe9c155892107c6 0x1bcc01a83490352 0x2224319805500a2) (w 0x13040a182f10eba 0x52a01ac0dd015a 0x1ce401a80a90076 0x1d3c06d84050e8a))) (q (q (w 0x3a201dc1a50812 0x22c03a840d019a 0x44005802480a3 0xac049400b802a) (w 0x561ec895a8023 0x1d42015c0f90145 0x11c2bb40558b5a 0x1543a7404780ae)) (q (w 0x15ac209804680ab 0x12c04788de808f 0x1e28280068097 0x15e02f80690049) (w 0x2a034c0850015 0x2fc02b408b8776 0x219405a408f81da 0x1634020807e813b)))) (q (q (q (w 0x1aa020c4070f3e 0x1a404a406b80f6 0xed400540699216 0x16c485806900f7) (w 0x1ae203fc70700d3 0x1fa00fc71b003e 0x1084005407f80de 0xf3408b846b0206)) (q (w 0xa8415782cf0106 0x28e080870701b2 0x21401c846b03c1 0xe608080d9076a) (w 0xb40e48011004d 0x462c781110aae 0x2272013c143036d 0x28c383800b0892))) (q (q (w 0x32407540398072 0x2960f780570147 0x1fe095807f0d7d 0x1b62054c55b0b1d) (w 0x16b403fc12900fe 0x1d94055c5ad1362 0x1b6c20780a4815b 0x28a052c129087e)) (q (w 0x4a421f86db00ea 0x2ac05680a50816 0x1d141e8842e80eb 0x28e094843307e2) (w 0x39c35f8039012d 0xb541f8803b0256 0xabc049403b8192 0x14144c58011005e))))) (q (q (q (q (w 0x1d9401d87530746 0xe438c401187be 0x3cc3a1872a805f 0x28445e8025038a) (w 0x1afc0648039012e 0x1d416a84330256 0x1b8c09486d90eca 0x22b201cc0a30872)) (q (w 0x1d6a01dc40f04d2 0xe4050c0030b5a 0xfec0f889848147 0x1ad4238816d0b32) (w 0x1fbc3bf86190c3a 0x882052c16b057a 0x2ae01c8433111a 0x168c38d80a50ed1))) (q (q (w 0x222421b84351136 0x1c6a052c5ad1056 0x1d543db82890076 0x2ac41585ad014a) (w 0xe603a80390146 0xe427f403b8176 0xe601d87650076 0xf5c1fc854f00d9)) (q (w 0x32423a84610116 0xee2048463079e 0x19aa035c06f00d5 0xe42dd406d8072) (w 0x19c4cb403980da 0xe4036876480cf 0xff421686a08073 0xb54335406d91ce)))) (q (q (q (w 0x111421e800a80eb 0x28e42086a08117 0x29637181250e45 0x6ba055c87f0db1) (w 0x40414d40bd8202 0x3060808160817f 0xb2a067c101124d 0x4044ce40d38202)) (q (w 0x35e080824281ab 0x47206ec10107d5 0x40437440df8202 0x3ae080832c81d3) (w 0x21f2078c14d0ec9 0x21f207ac4191362 0x37443d40f9824a 0x3243348791076e))) (q (q (w 0x37647e8571081a 0x39c061805701d9 0xf6406f40c381e2 0x1fc43e40df837a) (w 0x1ab203fc76501ea 0x464226872b06ea 0x3cc01e80bd0106 0x7c409d83d90056)) (q (w 0x6540c9873103d6 0x1afc027805900ca 0x1ad4095820301c6 0x186428c851b0bea) (w 0x25c3e080730c2a 0x8f40b5820b057a 0x1d9c16a80c901ea 0x12fc078872f0eba)))))) (q (q (q (q (q (w 0x4ac35f80f5005e 0x21f439f807f0eca 0xbe3a787490eb2 0x3c406d84010185) (w 0x18400a8730807b 0x50c25e81d2802b 0x157c395819f0ea6 0x13c07980d11152)) (q (w 0x1f140d180e50e62 0x1d9c06480530506 0x1c8c131871902d6 0xbc206803d01ea) (w 0x1c8c2d5875901e2 0x3c4064818c807b 0x1d4c28280ee809f 0x3c4028804e80a7))) (q (q (w 0x1c4076404f85aa 0x8f404b812b0d7e 0x14616a80f1081a 0x3d4141801501c9) (w 0x1c6407880cd081a 0xbc01e804f00a2 0x1caa00ac1f90e9e 0x234083811900fa)) (q (w 0x157c02580bf017a 0xf6401580f301a2 0x38c02b805f00de 0x36c20087230ae2) (w 0x32407880f5002a 0xae3a780ad01e2 0x543a9809f0021 0x1d1443787230056)))) (q (q (q (w 0x1d3c07880f511e6 0x130401380348023 0x1cfc015803907e2 0x23cc3a280110e9e) (w 0x21bc39180f501e2 0xcc417540118eca 0x3d4078803b079e 0x52008c011002a)) (q (w 0x46078801101ba 0x4a42ee40159076 0x443e785ad004f 0x79c2bb4015802a) (w 0xae2078569008a 0x16b409580df0d81 0x20ec20785690006 0x7a2017c0bb0192))) (q (q (w 0xc1c011403589d2 0x1c41e08361007e 0x8409587550d82 0x181c33885f50cfe) (w 0x5ac3f786110c2a 0x103c001875b0ed2 0x20ec01784e90b5a 0x16b401a871b0056)) (q (w 0x542d180bb005e 0x4c3a240118022 0x860e180d4802b 0x18c4113801b0695) (w 0xaf418d87790c0a 0x82c39b87ee8037 0xd2403186388047 0x4bc2f78687098a))))) (q (q (q (q (w 0x1d6425883150046 0x124007813b0036 0xfb417683110902 0x77c03b83a507a6) (w 0x19c2d7806905a6 0x1bc01081ad039a 0x1afc02d80d500d6 0x8f422a80db0256)) (q (w 0x2cc00982bd0416 0x111c12e80b9016e 0x4943718765001a 0x11bc397875d0e7e) (w 0x21f416a80110e96 0x52a007c0f10ece 0x20dc026805700d2 0x34223800f0526))) (q (q (w 0x4409286e30eca 0xe8a007c0f110fa 0x22f40df81ab0126 0x52c071844701aa) (w 0x3c0da80970eb2 0x97405981250dc6 0x1d2c16a80f10e7e 0x343b3887d047a)) (q (w 0x1b8a007c0110eca 0x34007812501ae 0x4443e80f10eca 0x3e032821a801b) (w 0x28a00dc8830115 0x2240c782051216 0x8e16783568043 0x82015c44701a9)))) (q (q (q (w 0x6e43e82d50036 0x34c05e808112dd 0x6c03b80790e62 0x257400780230056) (w 0x1afc06380130e8a 0x3438c80f10256 0x21f423780110e96 0x1d942cf80f90dc6)) (q (w 0x4940e0400d8832 0x143aa401b801a 0x23c07340218db6 0xae41d800c8047) (w 0x9e00685ad004e 0x32017c5ad0019 0x88400640358142 0x10fc20b80228073))) (q (q (w 0x342d680270db6 0x1b6a01dc00d0442 0x7a01ec027005e 0x1b7200fc71b088e) (w 0x4ac0da801f024a 0x105c0a38011034a 0xac01d8035001a 0x7e0068221007a)) (q (w 0x7e00f88090019 0xbc36d843f0045 0x7c369800d004e 0x35c3704023804e) (w 0xc39e875b0036 0x1f14360401b801a 0x251c12e81f50166 0xbc3a087690042))))))))) (q (q (q (q (q (q (w 0x440d2802b0036 0x9c3698023007a 0x13a41a2401b803e 0x6c01787410e36) (w 0x168c00f800d007a 0x3405d8039001a 0x3600881a50026 0x46455826f0d45)) (q (w 0x1b1c00dc1571015 0x7e006812d0092 0x292010c0cd0365 0x3447981d90b5a) (w 0x1b2c2b480408047 0x8c3a74027801a 0x3400e8027126a 0x340a088e28047))) (q (q (w 0x9c0a08008804f 0x24b43f14009801a 0x33c41b854f0a4e 0x3401384470282) (w 0x10c1d1898b1362 0x14143ac84cb08fa 0x7c00280b1036a 0x5cc4d84005801a)) (q (w 0x342d680050e32 0x3fa002c1a5063e 0x1e2441e80e90012 0x110400888ab0d46) (w 0x139c00280550822 0x340ec801d0046 0x2600680b4800b 0x5043d285610169)))) (q (q (q (w 0x1e240134011801a 0x143c7401d888e 0xb9c39287650bba 0x7c0028104803f) (w 0x16b400f84ff03ba 0x1d400f4005803e 0x242c0654005800a 0x1f8402e80f70b5e)) (q (w 0x15d4010401f8232 0x1b1c36c4021801a 0x4b400d4023801a 0x8c04d800d0092) (w 0x3404d401b801a 0x227403d85ae8057 0xbe006814101aa 0x149c09e88670179))) (q (q (w 0x27c00383a30086 0x1e0068505000a 0x1b41ff816901d5 0x15442ae830703c6) (w 0x1034062829103e6 0xfc0a54035801a 0x3401a813303c6 0xa41cb86be806b)) (q (w 0xb418788110756 0x112442f861505da 0x1f0440584950a7a 0x2d4104855f0152) (w 0x1439f85050282 0x12fc0b589b1001a 0x38404a40298e7e 0x21c2a783b501be))))) (q (q (q (q (w 0x33c2c7800b03fa 0x1cac00f400b913a 0x2c00780810892 0x1204029815b004a) (w 0x78c09e81310a0a 0x4ac35f80290266 0x1c643b380070eb2 0xd44d8800d05aa)) (q (w 0x26a003c01b0056 0x1e00680070b3e 0x9409580190d7d 0x340c1818b0266) (w 0x1d2c003802b1362 0x76439140078db2 0x1e00680070db2 0x4a400380050029))) (q (q (w 0x3409f400790fa 0x1a00cc0070017 0x43a003c0191042 0x340a04019801a) (w 0x7e00681368037 0x562012c00d02a9 0x340ad4029801a 0xd600680c0805b)) (q (w 0x2ba01cc00d0309 0x34018403b801a 0x5e00680168063 0x152006c00d0139) (w 0x16d40fc4007800e 0x5c003c007007b 0x15d406c801e802f 0xa43a5401f8076)))) (q (q (q (w 0x5c003823d0e46 0x7c00ac005002a 0x400b871f000e 0x16dc00b80050e3a) (w 0x111c39a4001802a 0x2aa002c0010036 0x16bc3f040078042 0x561da846b010a)) (q (w 0x3c383885f005d 0x3c00a802b005a 0x49437180c9005a 0x1b642c8812b0d7e) (w 0x1c8c3a781290e9e 0x3c003874e801f 0x1e3b285b30e96 0x1c2ee88270055))) (q (q (w 0x1a007c0070b5a 0x292003c00f0b6e 0x4c3a280230072 0x3e0ee80070056) (w 0x29c3ad40158016 0x1c00a85ad0e4a 0xd200ac00f0006 0x94c0128019059e)) (q (w 0x642b580470e82 0x11543aa871b0eb6 0x16b400080310006 0xdc0078015000e) (w 0xe007800707e2 0x44007c50d0121 0x26c40008033003a 0x340074011882a)))))) (q (q (w 0x15642b080270012 0x400d8447000a 0x1c8c36c80111362 0x1d140ee80030056) (w 0x2c000c0070026 0x600087970252 0x15400085b710de 0xe40b8001807a)) (w 0xc2d180010131 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h28 h44 h58 h59 h62 h64 h74 h79 h120 h122 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2713900 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z1221 120),Z2221,Z3524⟩,⟨(R u79 Z331 79),(R u21 Z1456 21),Z2541,Z3792⟩,⟨Z671,Z1750,Z2753,(R Z4032 u62 62)⟩,⟨Z980,(R u101 Z1933 101),(R u121 Z3137 121),Z980⟩⟩,⟨⟨(R u1 Z44 1),Z1282,Z2270,Z3619⟩,⟨(R u65 Z450 65),Z1536,(R Z2615 u59 59),Z3854⟩,⟨(R u16 Z789 16),Z1785,(R Z2830 u56 56),Z4072⟩,⟨Z1040,(R u101 Z1999 101),(R u128 Z3294 128),Z1040⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1363 u28 28) u59 59),Z2367,Z3668⟩,⟨Z541,Z1566,Z2663,(R Z3916 u62 62)⟩,⟨Z897,Z1825,(R u57 Z2923 57),(R Z4112 u62 62)⟩,⟨(R u85 Z1108 85),(R u120 Z2056 120),Z3322,(R u85 Z1108 85)⟩⟩,⟨⟨Z176,Z1424,Z2413,Z3756⟩,⟨Z611,(R u37 (R u1 Z1677 1) 37),(R u120 Z2686 120),Z3954⟩,⟨Z934,Z1870,(R u121 Z2944 121),(R Z4158 u62 62)⟩,⟨(R u85 Z1167 85),Z2135,Z3439,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1235,Z2256,Z3568⟩,⟨(R u79 Z343 79),(R u85 Z1487 85),(R Z2565 u58 58),Z3810⟩,⟨(R (R Z719 u74 74) u80 80),Z1755,(R u120 Z2792 120),Z4041⟩,⟨Z989,(R u101 Z1941 101),(R u128 Z3187 128),Z989⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1310 u28 28) u58 58),(R u101 Z2304 101),Z3644⟩,⟨Z475,Z1543,Z2636,Z3875⟩,⟨(R u16 Z796 16),Z1797,(R u120 Z2842 120),Z4082⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2022,(R u128 (R u120 Z3298 120) 128),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1369,Z2375,Z3707⟩,⟨(R u79 Z545 79),(R u79 Z1587 79),(R (R Z2673 u56 56) u60 60),Z3923⟩,⟨Z903,(R Z1839 u44 44),(R u57 Z2927 57),Z4128⟩,⟨(R u85 Z1112 85),(R u57 Z2070 57),Z3328,(R u85 Z1112 85)⟩⟩,⟨⟨Z181,Z1430,(R u79 Z2421 79),Z3763⟩,⟨(R Z615 u74 74),(R u101 (R u65 Z1703 65) 101),(R u120 Z2690 120),Z3992⟩,⟨Z944,(R u101 Z1889 101),(R u121 Z3028 121),(R Z4167 u62 62)⟩,⟨Z1180,(R (R Z2166 u74 74) u122 122),Z3495,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1248 57),Z2262,Z3574⟩,⟨(R Z401 u80 80),Z1496,(R Z2589 u122 122),Z3821⟩,⟨(R (R Z723 u74 74) u80 80),Z1761,Z2797,Z4049⟩,⟨(R Z1011 u28 28),(R u37 Z1970 37),Z3211,(R Z1011 u28 28)⟩⟩,⟨⟨Z88,Z1325,Z2325,Z3652⟩,⟨Z481,Z1548,Z2643,Z3883⟩,⟨(R u21 (R u1 Z849 1) 21),Z1808,(R u128 (R u120 Z2887 120) 128),(R Z4098 u60 60)⟩,⟨(R u21 Z1077 21),Z2044,(R u128 (R u120 Z3304 120) 128),(R u21 Z1077 21)⟩⟩,⟨⟨Z151,Z1389,Z2385,Z3715⟩,⟨(R u79 Z551 79),(R u79 Z1598 79),(R u120 Z2678 120),Z3928⟩,⟨Z923,Z1845,(R u121 Z2936 121),(R Z4139 u62 62)⟩,⟨(R u21 Z1131 21),(R u121 Z2093 121),Z3339,(R u21 Z1131 21)⟩⟩,⟨⟨Z185,Z1435,(R u16 Z2439 16),Z3776⟩,⟨(R (R Z642 u5 5) u15 15),Z1726,(R u37 (R u21 Z2710 21) 37),Z4008⟩,⟨Z956,(R u101 Z1896 101),(R u121 Z3039 121),Z956⟩,⟨Z1193,Z2170,Z3508,Z1193⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1271 121),Z2266,Z3579⟩,⟨(R u1 Z408 1),Z1512,Z2594,Z3830⟩,⟨(R (R u79 Z772 79) u80 80),Z1771,Z2823,(R Z4062 u60 60)⟩,⟨Z1018,(R u101 Z1995 101),(R (R Z3236 u59 59) u64 64),Z1018⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1339 u74 74) u122 122),Z2342,Z3660⟩,⟨Z532,Z1557,Z2647,Z3902⟩,⟨(R u85 (R u65 Z875 65) 85),Z1814,(R u128 (R u120 Z2899 120) 128),Z4104⟩,⟨(R u21 Z1083 21),Z2050,Z3317,(R u21 Z1083 21)⟩⟩,⟨⟨Z172,Z1393,Z2394,Z3721⟩,⟨(R u79 Z557 79),(R u16 Z1609 16),Z2682,(R Z3937 u60 60)⟩,⟨Z927,Z1865,(R u121 Z2940 121),(R Z4151 u60 60)⟩,⟨(R u21 Z1144 21),(R u121 Z2106 121),Z3403,(R u21 Z1144 21)⟩⟩,⟨⟨Z287,Z1439,(R u57 Z2490 57),Z3784⟩,⟨Z650,Z1732,(R u101 (R u85 Z2736 85) 101),(R Z4014 u62 62)⟩,⟨Z968,(R u37 Z1910 37),Z3105,Z968⟩,⟨(R u120 Z1215 120),(R (R Z2195 u44 44) u59 59),Z3515,(R u120 Z1215 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1222,Z2222,Z3525⟩,⟨(R u79 Z334 79),(R u85 Z1475 85),Z2557,Z3793⟩,⟨Z705,Z1752,(R (R Z2777 u56 56) u62 62),Z4034⟩,⟨Z982,(R u101 Z1936 101),(R u121 Z3138 121),Z982⟩⟩,⟨⟨(R u1 Z45 1),Z1288,Z2271,Z3620⟩,⟨(R Z455 u74 74),Z1538,(R Z2616 u59 59),Z3861⟩,⟨(R u16 Z791 16),Z1788,(R u120 Z2837 120),(R Z4076 u60 60)⟩,⟨Z1041,(R u101 Z2000 101),(R u128 (R u120 Z3295 120) 128),Z1041⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1364 u28 28) u59 59),Z2370,Z3670⟩,⟨Z542,Z1571,(R (R Z2668 u56 56) u60 60),Z3918⟩,⟨Z898,Z1828,(R u57 Z2924 57),Z4119⟩,⟨(R u85 Z1109 85),(R u120 Z2057 120),Z3323,(R u85 Z1109 85)⟩⟩,⟨⟨Z177,Z1426,(R u79 Z2415 79),Z3758⟩,⟨(R (R Z612 u74 74) u80 80),(R u37 (R u1 Z1678 1) 37),Z2687,(R Z3958 u60 60)⟩,⟨Z936,(R u37 Z1873 37),(R (R u121 Z2945 121) u122 122),(R Z4159 u62 62)⟩,⟨(R u85 Z1168 85),(R (R Z2138 u44 44) u58 58),Z3441,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z1239 57),Z2257,Z3569⟩,⟨(R u79 Z344 79),(R u85 Z1488 85),(R Z2567 u58 58),Z3813⟩,⟨(R (R Z720 u74 74) u80 80),Z1757,(R u120 Z2793 120),Z4045⟩,⟨Z992,Z1958,(R u128 Z3198 128),Z992⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1311 u28 28) u58 58),(R u101 Z2310 101),Z3645⟩,⟨Z478,Z1544,Z2639,Z3880⟩,⟨(R u16 Z797 16),Z1799,Z2849,Z4084⟩,⟨(R u85 Z1060 85),Z2029,(R u128 (R u120 Z3299 120) 128),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1372,Z2376,Z3708⟩,⟨Z547,(R u79 Z1591 79),(R u120 Z2674 120),Z3924⟩,⟨Z906,(R Z1840 u44 44),(R u57 Z2928 57),(R Z4130 u60 60)⟩,⟨Z1128,(R u57 Z2074 57),Z3333,Z1128⟩⟩,⟨⟨Z182,Z1431,(R u79 Z2426 79),Z3764⟩,⟨(R Z616 u80 80),(R u101 (R u65 Z1704 65) 101),(R u120 Z2691 120),Z3996⟩,⟨Z945,(R u101 Z1891 101),(R u121 Z3029 121),Z945⟩,⟨Z1182,(R (R Z2167 u74 74) u122 122),Z3500,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1251 57),Z2263,Z3575⟩,⟨(R Z403 u80 80),Z1500,(R Z2591 u122 122),Z3823⟩,⟨(R u79 Z761 79),Z1763,Z2798,Z4052⟩,⟨(R Z1013 u28 28),(R u101 Z1985 101),(R (R Z3232 u59 59) u64 64),(R Z1013 u28 28)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1336 u122 122),Z2329,Z3653⟩,⟨Z512,Z1550,Z2644,Z3885⟩,⟨(R u85 (R u65 Z862 65) 85),Z1809,(R u128 (R u120 Z2890 120) 128),(R Z4099 u62 62)⟩,⟨(R u21 Z1078 21),Z2046,(R u128 (R u120 Z3305 120) 128),(R u21 Z1078 21)⟩⟩,⟨⟨Z157,Z1390,Z2387,Z3716⟩,⟨Z554,Z1601,(R u120 Z2679 120),Z3929⟩,⟨Z924,Z1853,(R u121 Z2937 121),(R Z4145 u60 60)⟩,⟨(R u21 Z1133 21),(R u121 Z2096 121),Z3341,(R u21 Z1133 21)⟩⟩,⟨⟨Z186,Z1436,(R (R Z2456 u44 44) u64 64),Z3780⟩,⟨(R u79 Z645 79),Z1727,(R u37 (R u21 Z2716 21) 37),(R Z4011 u60 60)⟩,⟨Z959,(R u101 (R Z1904 u69 69) 101),(R u121 Z3040 121),Z959⟩,⟨Z1194,(R (R Z2191 u44 44) u59 59),Z3509,Z1194⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1274 121),Z2267,Z3613⟩,⟨Z429,Z1529,Z2600,Z3833⟩,⟨(R (R u79 Z773 79) u80 80),Z1773,Z2824,(R Z4063 u62 62)⟩,⟨Z1020,(R u101 Z1996 101),(R Z3237 u59 59),Z1020⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1340 u74 74) u122 122),Z2359,Z3661⟩,⟨(R Z533 u15 15),Z1558,Z2650,Z3907⟩,⟨Z883,Z1817,(R u128 (R u120 Z2900 120) 128),Z4105⟩,⟨(R u21 Z1085 21),(R u120 Z2051 120),Z3318,(R u21 Z1085 21)⟩⟩,⟨⟨Z173,Z1421,Z2399,Z3722⟩,⟨Z565,(R (R Z1628 u28 28) u64 64),Z2683,(R Z3938 u62 62)⟩,⟨Z929,Z1867,(R u121 Z2941 121),(R Z4152 u62 62)⟩,⟨(R u85 Z1156 85),(R u121 Z2109 121),Z3412,(R u85 Z1156 85)⟩⟩,⟨⟨Z288,Z1440,Z2511,Z3786⟩,⟨Z651,Z1734,(R u101 (R u85 Z2742 85) 101),Z4017⟩,⟨Z969,(R u37 Z1911 37),(R u57 Z3117 57),Z969⟩,⟨Z1216,Z2218,Z3517,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z1224 120),Z2252,Z3563⟩,⟨(R u79 Z335 79),(R u85 Z1481 85),(R Z2562 u58 58),Z3794⟩,⟨Z706,Z1753,(R u120 Z2790 120),Z4035⟩,⟨Z983,(R u101 Z1937 101),(R u121 Z3144 121),Z983⟩⟩,⟨⟨(R u65 Z62 65),Z1305,Z2276,Z3632⟩,⟨Z469,Z1540,(R Z2618 u59 59),Z3866⟩,⟨(R u16 Z793 16),Z1791,(R u120 Z2838 120),(R Z4077 u62 62)⟩,⟨(R u21 Z1044 21),Z2011,(R u128 Z3296 128),(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1365 u28 28) u59 59),Z2373,Z3689⟩,⟨(R u79 Z543 79),(R u79 Z1582 79),(R (R Z2669 u56 56) u60 60),Z3921⟩,⟨Z899,Z1830,(R u57 Z2925 57),(R Z4121 u60 60)⟩,⟨(R u85 Z1110 85),Z2064,Z3325,(R u85 Z1110 85)⟩⟩,⟨⟨Z178,Z1428,(R u79 Z2417 79),Z3759⟩,⟨(R (R Z613 u74 74) u80 80),(R u101 (R u65 Z1692 65) 101),Z2688,(R Z3959 u62 62)⟩,⟨Z941,(R u37 Z1879 37),(R u121 Z3026 121),(R (R Z4165 u60 60) u62 62)⟩,⟨(R u85 Z1169 85),(R (R Z2140 u44 44) u58 58),Z3443,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1242 57),Z2258,Z3570⟩,⟨(R Z349 u69 69),(R u85 Z1490 85),Z2586,Z3817⟩,⟨(R Z721 u80 80),Z1758,(R u120 Z2794 120),(R Z4047 u60 60)⟩,⟨Z1002,(R u37 Z1959 37),(R u128 Z3200 128),Z1002⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1312 u28 28) u58 58),(R u101 Z2317 101),Z3649⟩,⟨Z479,Z1545,Z2641,Z3881⟩,⟨(R u21 (R u1 Z836 1) 21),Z1800,Z2851,Z4086⟩,⟨(R u85 Z1066 85),(R Z2034 u56 56),(R u128 (R u120 Z3301 120) 128),(R u85 Z1066 85)⟩⟩,⟨⟨Z139,Z1375,Z2382,Z3712⟩,⟨Z548,(R u79 Z1595 79),Z2675,Z3925⟩,⟨Z920,(R Z1842 u44 44),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4131 u62 62)⟩,⟨Z1129,(R u57 Z2080 57),Z3335,Z1129⟩⟩,⟨⟨Z183,Z1432,Z2429,Z3774⟩,⟨(R (R Z617 u74 74) u80 80),Z1712,(R u120 Z2692 120),Z3998⟩,⟨Z946,(R u101 Z1894 101),(R u121 Z3036 121),Z946⟩,⟨Z1187,(R (R Z2168 u74 74) u122 122),Z3505,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1265 121),Z2264,Z3577⟩,⟨(R Z404 u80 80),Z1501,(R Z2592 u122 122),Z3824⟩,⟨(R u79 Z764 79),Z1765,Z2804,Z4054⟩,⟨(R Z1014 u28 28),(R u101 Z1986 101),(R (R Z3233 u59 59) u64 64),(R Z1014 u28 28)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1337 u74 74) u122 122),Z2330,Z3656⟩,⟨Z522,Z1553,Z2645,Z3886⟩,⟨(R u85 (R u65 Z868 65) 85),Z1811,(R u128 (R u120 Z2893 120) 128),(R Z4100 u62 62)⟩,⟨(R u21 Z1080 21),(R u120 Z2047 120),(R u128 (R u120 Z3307 120) 128),(R u21 Z1080 21)⟩⟩,⟨⟨Z160,Z1391,Z2388,Z3718⟩,⟨(R u79 Z555 79),Z1606,(R u120 Z2680 120),Z3930⟩,⟨Z925,Z1858,(R u121 Z2938 121),(R Z4146 u62 62)⟩,⟨(R u21 Z1140 21),(R u121 Z2100 121),Z3351,(R u21 Z1140 21)⟩⟩,⟨⟨Z187,Z1437,(R Z2483 u80 80),Z3782⟩,⟨(R u79 Z647 79),Z1728,(R u37 (R u21 Z2719 21) 37),(R Z4012 u60 60)⟩,⟨Z962,Z1905,(R u121 Z3041 121),Z962⟩,⟨Z1199,(R (R Z2193 u44 44) u59 59),Z3512,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1277 121),Z2268,Z3614⟩,⟨(R u65 Z446 65),Z1532,Z2604,Z3835⟩,⟨(R (R u79 Z774 79) u80 80),Z1774,Z2826,Z4068⟩,⟨Z1038,(R u101 Z1997 101),(R u128 Z3291 128),Z1038⟩⟩,⟨⟨(R u65 Z116 65),Z1341,Z2362,Z3663⟩,⟨(R Z534 u15 15),Z1560,Z2651,Z3909⟩,⟨Z894,Z1818,(R u128 (R u120 Z2903 120) 128),Z4107⟩,⟨(R u85 Z1103 85),Z2052,Z3319,(R u85 Z1103 85)⟩⟩,⟨⟨Z174,Z1422,Z2409,Z3724⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),(R u120 Z2684 120),Z3945⟩,⟨Z930,Z1868,(R u121 Z2942 121),(R Z4156 u60 60)⟩,⟨(R u85 Z1157 85),Z2112,Z3424,(R u85 Z1157 85)⟩⟩,⟨⟨Z293,Z1442,(R u121 Z2516 121),Z3787⟩,⟨(R u79 Z656 79),Z1735,(R u101 (R u85 Z2745 85) 101),Z4019⟩,⟨Z971,(R u37 Z1913 37),(R u57 Z3118 57),Z971⟩,⟨(R u120 Z1218 120),Z2219,Z3519,(R u120 Z1218 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z1227 120),Z2253,Z3564⟩,⟨Z336,(R u85 Z1482 85),(R Z2563 u58 58),Z3800⟩,⟨(R (R Z718 u74 74) u80 80),Z1754,(R u120 Z2791 120),Z4040⟩,⟨Z985,(R u101 Z1938 101),(R u121 Z3150 121),Z985⟩⟩,⟨⟨(R u65 Z64 65),(R Z1309 u28 28),Z2299,Z3642⟩,⟨Z472,Z1542,Z2630,Z3868⟩,⟨(R u16 Z794 16),Z1796,(R u120 Z2839 120),Z4078⟩,⟨(R u21 Z1046 21),Z2016,(R u128 Z3297 128),(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1366 u28 28) u59 59),Z2374,Z3690⟩,⟨(R u79 Z544 79),(R u79 Z1585 79),(R (R Z2672 u56 56) u60 60),Z3922⟩,⟨Z901,Z1831,(R u57 Z2926 57),(R Z4122 u62 62)⟩,⟨(R u85 Z1111 85),(R u57 Z2067 57),Z3327,(R u85 Z1111 85)⟩⟩,⟨⟨Z180,Z1429,(R u79 Z2418 79),Z3762⟩,⟨(R (R Z614 u74 74) u80 80),(R u101 (R u65 Z1698 65) 101),Z2689,Z3986⟩,⟨Z943,(R u37 (R Z1888 u5 5) 37),(R u121 Z3027 121),(R Z4166 u60 60)⟩,⟨(R u85 Z1170 85),(R (R Z2141 u44 44) u58 58),Z3488,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1245 57),Z2259,Z3572⟩,⟨(R Z400 u80 80),(R u85 Z1493 85),(R Z2588 u122 122),Z3820⟩,⟨(R Z722 u74 74),Z1760,Z2796,(R Z4048 u62 62)⟩,⟨(R Z1010 u28 28),(R u37 Z1961 37),(R Z3209 u122 122),(R Z1010 u28 28)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1314 u28 28) u58 58),(R u101 Z2320 101),Z3651⟩,⟨Z480,Z1546,Z2642,Z3882⟩,⟨(R u21 (R u1 Z842 1) 21),Z1801,Z2858,(R Z4097 u60 60)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u120 Z2043 120),(R u128 Z3303 128),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z141,Z1388,Z2383,Z3713⟩,⟨(R u79 Z550 79),(R u79 Z1596 79),Z2677,Z3927⟩,⟨Z922,(R Z1844 u44 44),(R u121 Z2935 121),(R Z4138 u60 60)⟩,⟨(R u21 Z1130 21),(R u57 Z2083 57),Z3337,(R u21 Z1130 21)⟩⟩,⟨⟨Z184,Z1434,Z2435,Z3775⟩,⟨(R (R Z639 u5 5) u15 15),Z1723,Z2693,Z4000⟩,⟨Z954,(R u101 Z1895 101),(R u121 Z3038 121),Z954⟩,⟨Z1188,(R (R Z2169 u74 74) u122 122),Z3506,Z1188⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1268 121),Z2265,Z3578⟩,⟨(R Z405 u80 80),Z1511,(R Z2593 u122 122),Z3825⟩,⟨(R (R u79 Z771 79) u80 80),Z1770,Z2806,Z4055⟩,⟨(R Z1015 u28 28),(R u101 Z1988 101),(R (R Z3234 u59 59) u64 64),(R Z1015 u28 28)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1338 u74 74) u122 122),Z2340,Z3658⟩,⟨Z528,Z1554,Z2646,Z3895⟩,⟨(R u85 (R u65 Z873 65) 85),Z1813,(R u128 (R u120 Z2896 120) 128),Z4103⟩,⟨(R u21 Z1081 21),(R u120 Z2049 120),(R u128 (R u120 Z3308 120) 128),(R u21 Z1081 21)⟩⟩,⟨⟨Z163,Z1392,Z2390,Z3719⟩,⟨(R u79 Z556 79),Z1608,Z2681,Z3931⟩,⟨Z926,Z1859,(R u121 Z2939 121),Z4148⟩,⟨(R u21 Z1142 21),(R u121 Z2102 121),Z3359,(R u21 Z1142 21)⟩⟩,⟨⟨Z284,Z1438,Z2488,Z3783⟩,⟨(R u79 Z648 79),Z1729,(R u37 (R u21 Z2720 21) 37),(R Z4013 u62 62)⟩,⟨Z967,(R u37 Z1906 37),(R Z3102 u122 122),Z967⟩,⟨Z1214,(R (R Z2194 u44 44) u59 59),Z3514,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1280 121),Z2269,Z3615⟩,⟨(R u65 Z447 65),Z1533,Z2613,Z3841⟩,⟨(R (R u79 Z775 79) u80 80),Z1782,(R Z2829 u56 56),Z4069⟩,⟨Z1039,(R u101 Z1998 101),(R u128 (R u120 Z3292 120) 128),Z1039⟩⟩,⟨⟨(R u65 Z117 65),Z1358,Z2365,Z3665⟩,⟨(R u79 Z539 79),Z1562,Z2657,(R Z3915 u60 60)⟩,⟨Z896,Z1822,(R u120 Z2908 120),(R Z4111 u60 60)⟩,⟨(R u85 Z1107 85),(R u120 Z2053 120),Z3321,(R u85 Z1107 85)⟩⟩,⟨⟨Z175,Z1423,(R u79 Z2412 79),Z3735⟩,⟨Z600,(R u37 (R u1 Z1672 1) 37),(R u120 Z2685 120),Z3952⟩,⟨Z932,Z1869,(R u121 Z2943 121),(R Z4157 u60 60)⟩,⟨(R u85 Z1166 85),Z2117,Z3427,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u21 Z1449 21),Z2537,Z3789⟩,⟨(R Z669 u69 69),Z1749,(R u101 (R u85 Z2746 85) 101),(R Z4031 u60 60)⟩,⟨Z972,(R u101 Z1932 101),(R u57 Z3124 57),Z972⟩,⟨Z1220,Z2220,Z3521,Z1220⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
