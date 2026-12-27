import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2695527 : Store4 := (node (node (node (node (node (lf 57349) (lf 132504104607917) (lf 68725987057741) (lf 3162479)) (node (lf 113810124972175) (lf 12953575599) (lf 128108608430249) (lf 125355600674856)) (node (lf 17593863929864) (lf 40136872591368) (lf 2040037) (lf 17593863929864)) (node (lf 26940786647049) (lf 132505178595529) (lf 3162407) (lf 26940786647049))) (node (node (lf 10000375941) (lf 1581237) (lf 122609976598687) (lf 116557896908816)) (node (lf 3025491222364862709779) (lf 12953460897) (lf 13429788191944442740780) (lf 138551351017536)) (node (lf 8191210140627843072142) (lf 1794253) (lf 68727732019293) (lf 8191210140627843072142)) (node (lf 1532079) (lf 6107619411) (lf 3227955) (lf 1532079))) (node (node (lf 1122313) (lf 4094124059) (lf 9445746396616225063072) (lf 126454038577176)) (node (lf 117110136283283) (lf 125908377215173) (lf 132507192058031) (lf 131955757547606)) (node (lf 106113677910161) (lf 1695823) (lf 141303419248833) (lf 106113677910161)) (node (lf 3288719399) (lf 119311441649815) (lf 3293509) (lf 3288719399))) (node (node (lf 110510650499207) (lf 11658630518499585720364) (lf 60480052543558) (lf 92369580261406)) (node (lf 118207768879251) (lf 12027736550504854511622) (lf 132507057856721) (lf 118207768879251)) (node (lf 55528894275589) (lf 53331750412361) (lf 3326217) (lf 55528894275589)) (node (lf 35737416605737) (lf 123709622395033) (lf 3178845) (lf 35737416605737)))) (node (node (node (lf 1106053) (lf 1378133375302656018) (lf 123709890978005) (lf 3309935)) (node (lf 44533509398537) (lf 1581121) (lf 9150666052578913616040) (lf 109963242962996)) (node (lf 120409073901723) (lf 114912455614601) (lf 2072757) (lf 120409073901723)) (node (lf 26391030824968) (lf 123709085556937) (lf 3326247) (lf 26391030824968))) (node (node (lf 2617319431) (lf 1581225) (lf 53332555735073) (lf 126453501706256)) (node (lf 84672462880915) (lf 55530505183301) (lf 139104396091565) (lf 125357748158536)) (node (lf 35736342749209) (lf 5436448837) (lf 68727664902204) (lf 35736342749209)) (node (lf 4094042157) (lf 51132995624981) (lf 3277117) (lf 4094042157))) (node (node (lf 40134925950983) (lf 3959840795) (lf 59930162520133) (lf 1376296)) (node (lf 954862087049461892) (lf 1026937276964839556) (lf 1974385) (lf 131956428636256)) (node (lf 123708011454617) (lf 5302181903) (lf 3162371) (lf 123708011454617)) (node (lf 3154436111) (lf 122060287959190) (lf 3227975) (lf 3154436111))) (node (node (lf 110511187370117) (lf 139101174472877) (lf 128108608413863) (lf 116558836432926)) (node (lf 14429642899) (lf 118210990497927) (lf 8892402629997261095088) (lf 14429642899)) (node (lf 1026919682631073957) (lf 62127843434513) (lf 3227925) (lf 1026919682631073957)) (node (lf 35737416572945) (lf 8255152219) (lf 3293533) (lf 35737416572945)))) (node (node (node (lf 1409359877) (lf 32988906012708) (lf 1008927827197329612) (lf 3219847)) (node (lf 7674566190327676371080) (lf 35738221944865) (lf 62129722662957) (lf 138550545711156)) (node (lf 1302559) (lf 8560226109437932765320) (lf 1135043460841767092) (lf 1302559)) (node (lf 15637749927) (lf 132506252353737) (lf 3309867) (lf 15637749927))) (node (node (lf 4764917767) (lf 2039977) (lf 53332488618016) (lf 92369177608216)) (node (lf 46732801122323) (lf 55531042086981) (lf 1957999) (lf 123159530176596)) (node (lf 53330676293663) (lf 7315497029) (lf 8255299647) (lf 53330676293663)) (node (lf 7315365933) (lf 46734747664404) (lf 3277119) (lf 7315365933))) (node (node (lf 40134925950981) (lf 1548349) (lf 59380406698052) (lf 1736788)) (node (lf 47830433718291) (lf 43435608825863) (lf 62129789829200) (lf 136354743648356)) (node (lf 1351717) (lf 14966989007) (lf 3252619) (lf 1351717)) (node (lf 11879702671) (lf 119311441764505) (lf 3195211) (lf 11879702671))) (node (node (lf 7379454317793767399558) (lf 4362592315) (lf 1071984270166769830) (lf 131951999451166)) (node (lf 1253401) (lf 1035941177416278150) (lf 1007715) (lf 1253401)) (node (lf 1324083581899038726) (lf 53331750395921) (lf 3293463) (lf 1324083581899038726)) (node (lf 91880723694654925561987088) (lf 14967070875) (lf 3228003) (lf 91880723694654925561987088)))) (node (node (node (lf 4630683653) (lf 1564839) (lf 123710025162959) (lf 92368640737296)) (node (lf 1543675923) (lf 35738154827808) (lf 68726792429645) (lf 123158187999296)) (node (lf 122606352326811) (lf 647245) (lf 8389615675) (lf 122606352326811)) (node (lf 483375) (lf 8855378520966094717072) (lf 3244337) (lf 483375))) (node (node (lf 11208351879) (lf 1116998272785121432) (lf 8302034753247350751392) (lf 116558433779736)) (node (lf 46732801122309) (lf 11953940565911115702276) (lf 7449927759) (lf 138552693194836)) (node (lf 53330676293649) (lf 15906611405) (lf 901182) (lf 53330676293649)) (node (lf 15906349229) (lf 5839142982) (lf 3178821) (lf 15906349229))) (node (node (lf 40134926082057) (lf 35738221977645) (lf 1062977070777794724) (lf 1884262)) (node (lf 47830836371475) (lf 56630687948871) (lf 132507192107241) (lf 47830836371475)) (node (lf 55528894308389) (lf 13893165199) (lf 3326211) (lf 55528894308389)) (node (lf 35737416622121) (lf 119311441666201) (lf 3342667) (lf 35737416622121))) (node (node (lf 112159850864772) (lf 4228341791) (lf 128108608659657) (lf 109962437656616)) (node (lf 18143619751945) (lf 40136939708425) (lf 811059) (lf 18143619751945)) (node (lf 15503515783) (lf 101553310987325458780586000) (lf 3178789) (lf 15503515783)) (node (lf 106114751783057) (lf 68725987057755) (lf 3195245) (lf 106114751783057))))) (node (node (node (node (lf 155653) (lf 132504104607889) (lf 68725718556749) (lf 3211631)) (node (lf 783713206245908614) (lf 12953575583) (lf 132506789388489) (lf 126455112319016)) (node (lf 10268876937) (lf 43985364631560) (lf 2040021) (lf 10268876937)) (node (lf 26391030841380) (lf 114912858284177) (lf 3211559) (lf 26391030841380))) (node (node (lf 7231862348606289805445) (lf 1482921) (lf 1008928926708908190) (lf 117657408552976)) (node (lf 10134659219) (lf 17248559265) (lf 139104396091621) (lf 116561655005256)) (node (lf 8191210140077751713934) (lf 1794255) (lf 68727731888189) (lf 8191210140077751713934)) (node (lf 12483674284) (lf 5839151123) (lf 3309875) (lf 12483674284))) (node (node (lf 13745036271623) (lf 8254890043) (lf 6913040483) (lf 131951596797976)) (node (lf 117108257235077) (lf 117111478853765) (lf 131957436235982) (lf 138552827412566)) (node (lf 123705863954577) (lf 5436465223) (lf 1157563659344281792) (lf 123705863954577)) (node (lf 4228259887) (lf 122609976533143) (lf 3342661) (lf 4228259887))) (node (node (lf 110512261111943) (lf 11658900736126696767532) (lf 60480052543526) (lf 98966650126366)) (node (lf 118208171548823) (lf 118211393167559) (lf 141303419314353) (lf 118208171548823)) (node (lf 10773348923201055662084) (lf 62127843434569) (lf 3178765) (lf 10773348923201055662084)) (node (lf 62125695672361) (lf 9150593986187843240088) (lf 3195229) (lf 62125695672361)))) (node (node (node (lf 1204357) (lf 1482805) (lf 139103322218715) (lf 3342703)) (node (lf 44533509529617) (lf 35738356260913) (lf 1941613) (lf 123157382692916)) (node (lf 120409073868947) (lf 128106595147913) (lf 1876181) (lf 120409073868947)) (node (lf 11342766245) (lf 132505178579145) (lf 3162411) (lf 11342766245))) (node (node (lf 4764803079) (lf 1581209) (lf 6510313552) (lf 138548129792016)) (node (lf 1220629) (lf 55531042054213) (lf 132507057627309) (lf 131954818023496)) (node (lf 53328528793625) (lf 6241787981) (lf 68727664771132) (lf 53328528793625)) (node (lf 7315267629) (lf 51132995510293) (lf 3309885) (lf 7315267629))) (node (node (lf 13745036271621) (lf 12685107355) (lf 59930162520101) (lf 1474612)) (node (lf 954862087250813060) (lf 1630279) (lf 62129856946257) (lf 138553498501216)) (node (lf 123708011454609) (lf 7449731087) (lf 3187075) (lf 123708011454609)) (node (lf 7449468967) (lf 118761685827734) (lf 3293511) (lf 7449468967))) (node (node (lf 110512261111941) (lf 1135011022429913260) (lf 131407143297191) (lf 123155906297886)) (node (lf 10671546503) (lf 127007083520135) (lf 9445818464107209818288) (lf 10671546503)) (node (lf 1368103) (lf 53331750395977) (lf 3277077) (lf 1368103)) (node (lf 62126769446953) (lf 549489738181656602) (lf 3342685) (lf 62126769446953)))) (node (node (node (lf 2483101701) (lf 32988906012692) (lf 1135028616763703500) (lf 83572547584016)) (node (lf 7674638247921714299016) (lf 35738289143856) (lf 68727060930637) (lf 109964048269376)) (node (lf 34636831121431) (lf 8560262138234951729288) (lf 2039929) (lf 34636831121431)) (node (lf 11879653513) (lf 123709085524113) (lf 3326251) (lf 11879653513))) (node (node (lf 4765048839) (lf 2039961) (lf 123710025212065) (lf 98966247473176)) (node (lf 29138736029701) (lf 55531042021381) (lf 7584211047) (lf 125358553464916)) (node (lf 35736342700049) (lf 7315628109) (lf 999534) (lf 35736342700049)) (node (lf 11879686309) (lf 50583239688212) (lf 3309887) (lf 11879686309))) (node (node (lf 22541666230281) (lf 35738222026805) (lf 59380406698020) (lf 1753174)) (node (lf 17044108140551) (lf 56630687899719) (lf 62129789829168) (lf 131956831289446)) (node (lf 29140078370853) (lf 16040730831) (lf 3260675) (lf 29140078370853)) (node (lf 11745419407) (lf 123709622509769) (lf 3244363) (lf 11745419407))) (node (node (lf 7379454317793767399556) (lf 35738356146207) (lf 127558852591782) (lf 138549069316126)) (node (lf 18143619768341) (lf 1035945575865442438) (lf 1007699) (lf 18143619768341)) (node (lf 1324114368627269638) (lf 62128917192777) (lf 3326231) (lf 1324114368627269638)) (node (lf 91882494582086001678942224) (lf 122060556427418) (lf 3309923) (lf 91882494582086001678942224)))) (node (node (node (lf 4630814725) (lf 1564823) (lf 123710025162911) (lf 98965710602256)) (node (lf 5570207763) (lf 12953575601) (lf 68726792429613) (lf 125357211287616)) (node (lf 122608365609119) (lf 745551) (lf 1007707) (lf 122608365609119)) (node (lf 163831125229612) (lf 5839167571) (lf 3260721) (lf 163831125229612))) (node (node (lf 13355901063) (lf 1531963) (lf 9445746397716005191840) (lf 117657945423896)) (node (lf 10182836929063844724740) (lf 117111747322053) (lf 7449927727) (lf 123159664394326)) (node (lf 10625756967207516225552) (lf 14832738445) (lf 141304224686305) (lf 10625756967207516225552)) (node (lf 15906218125) (lf 5839142934) (lf 3195205) (lf 15906218125))) (node (node (lf 79791760533807327459983364) (lf 68723839311925) (lf 1892455) (lf 1966192)) (node (lf 47830836371463) (lf 56630687883271) (lf 132507192107217) (lf 47830836371463)) (node (lf 55528088969221) (lf 16040845519) (lf 3350935) (lf 55528088969221)) (node (lf 26941189333009) (lf 123709622493385) (lf 3211601) (lf 26941189333009))) (node (node (lf 112161729937549) (lf 4228243487) (lf 128108608659625) (lf 116559507521576)) (node (lf 17593863946260) (lf 44535120453641) (lf 679987) (lf 17593863946260)) (node (lf 1035923583082487942) (lf 101553901283135817486237712) (lf 3227941) (lf 1035923583082487942)) (node (lf 132504104607919) (lf 68725718605909) (lf 3244397) (lf 132504104607919))))) (node (node (node (node (lf 155655) (lf 3959857203) (lf 12839366271999406669900) (lf 3244399)) (node (lf 927837190414786694) (lf 12819325087) (lf 128108474212521) (lf 138549740404776)) (node (lf 7969714099905612644488) (lf 43985364615176) (lf 2072805) (lf 7969714099905612644488)) (node (lf 22542538801160) (lf 132506252353743) (lf 3227943) (lf 22542538801160))) (node (node (lf 1105927) (lf 1482905) (lf 1004422578034032798) (lf 123154966773776)) (node (lf 10403094675) (lf 9445602264933595480224) (lf 132507057823949) (lf 117661166649416)) (node (lf 1318945) (lf 14631420108) (lf 68726792364093) (lf 1318945)) (node (lf 1417261) (lf 12470404365078758055954) (lf 3178813) (lf 1417261))) (node (node (lf 22541666164743) (lf 4228341811) (lf 194620404039779) (lf 138548666662936)) (node (lf 117110136283269) (lf 1026937276964864197) (lf 131957436039342) (lf 125359358771296)) (node (lf 123708011454623) (lf 7449747535) (lf 1157563659344150720) (lf 123708011454623)) (node (lf 7449485359) (lf 122060287959238) (lf 3162439) (lf 7449485359))) (node (node (lf 84122371432581) (lf 11658900734477227950124) (lf 56631426072614) (lf 105563719991326)) (node (lf 14429659287) (lf 127007486189767) (lf 9445818464107210014928) (lf 14429659287)) (node (lf 10773348927599370608644) (lf 62128917192783) (lf 3260685) (lf 10773348927599370608644)) (node (lf 35737416605713) (lf 1794139) (lf 3244381) (lf 35737416605713)))) (node (node (node (lf 1204359) (lf 29140480991253) (lf 123709890928845) (lf 3252619)) (node (lf 2951623176328392572936) (lf 35738356260897) (lf 68727060930661) (lf 125356405981236)) (node (lf 102265185853586) (lf 8560262142083443769540) (lf 1876149) (lf 102265185853586)) (node (lf 11879653543) (lf 132506252353741) (lf 3195179) (lf 11879653543))) (node (node (lf 1543626759) (lf 2040001) (lf 6510313504) (lf 1245208)) (node (lf 29138736029715) (lf 46734143692805) (lf 1080994217999302828) (lf 138551887888456)) (node (lf 35736342749201) (lf 7315529805) (lf 68726725247036) (lf 35736342749201)) (node (lf 4094009381) (lf 50583239802948) (lf 3326269) (lf 4094009381))) (node (node (lf 22541666164741) (lf 12819325083) (lf 55531981545509) (lf 1572928)) (node (lf 1237015) (lf 47834058006599) (lf 62129856946225) (lf 126459138850916)) (node (lf 864779649745617040) (lf 495439944778039310) (lf 3195139) (lf 864779649745617040)) (node (lf 7449600047) (lf 122060220711062) (lf 3342663) (lf 7449600047))) (node (node (lf 110511187435657) (lf 1564735) (lf 130857454854342) (lf 125354929586206)) (node (lf 14429708439) (lf 127008023109831) (lf 9445818464106941382832) (lf 14429708439)) (node (lf 56628003282983) (lf 62127843418185) (lf 3162391) (lf 56628003282983)) (node (lf 62125695639569) (lf 14967087323) (lf 3318163) (lf 62125695639569)))) (node (node (node (lf 4630585349) (lf 29140413874196) (lf 123710025195735) (lf 1179664)) (node (lf 7674638256168252850312) (lf 35738289143840) (lf 68727060930605) (lf 116561118134336)) (node (lf 34636696870935) (lf 8560262142083443769480) (lf 1024123) (lf 34636696870935)) (node (lf 385069) (lf 132505178546321) (lf 3178801) (lf 385069))) (node (node (lf 11208302727) (lf 12953493657) (lf 123710025179297) (lf 105563317338136)) (node (lf 46730922074117) (lf 11953868503918762827780) (lf 7584211023) (lf 126458065109076)) (node (lf 53328528744465) (lf 14832738501) (lf 8188182590) (lf 53328528744465)) (node (lf 15906250925) (lf 990910679573102740) (lf 3326271) (lf 15906250925))) (node (node (lf 40133852274697) (lf 68723839311931) (lf 55531914428452) (lf 1835104)) (node (lf 47830836387863) (lf 47833655336967) (lf 62129789599792) (lf 138554572243056)) (node (lf 55528357437477) (lf 14966972615) (lf 3293443) (lf 55528357437477)) (node (lf 16040452263) (lf 136904298930391) (lf 3260747) (lf 16040452263))) (node (node (lf 1207006484530044932) (lf 4362592303) (lf 1071984270166769830) (lf 98967321215016)) (node (lf 13745439023113) (lf 1646665) (lf 1007667) (lf 13745439023113)) (node (lf 15503532199) (lf 53331750363153) (lf 3211553) (lf 15503532199)) (node (lf 91882494649641645491191824) (lf 1810525) (lf 3342691) (lf 91882494649641645491191824)))) (node (node (node (lf 10000343173) (lf 1368215) (lf 123710025097375) (lf 105562780467216)) (node (lf 3422740499) (lf 12953575585) (lf 13429734148748914294828) (lf 126456722931776)) (node (lf 122608365592731) (lf 181425459019852) (lf 1007675) (lf 122608365592731)) (node (lf 1433773) (lf 6107603027) (lf 3309873) (lf 1433773))) (node (node (lf 13356032135) (lf 4228358203) (lf 9445746397716005126304) (lf 123155503644696)) (node (lf 10182981059645083369476) (lf 125907840344261) (lf 13503521126143398363182) (lf 125358687682646)) (node (lf 88521357598865) (lf 15906480269) (lf 141304224686273) (lf 88521357598865)) (node (lf 8707709976289488437388) (lf 47834259308566) (lf 3227973) (lf 8707709976289488437388))) (node (node (lf 79791760605864921497911300) (lf 68723839311917) (lf 61029808365639) (lf 2031736)) (node (lf 10256524826167014998022) (lf 12027664488512367419398) (lf 132507192107185) (lf 10256524826167014998022)) (node (lf 29140078338053) (lf 8781650092566125265038) (lf 3178761) (lf 29140078338053)) (node (lf 62125695688745) (lf 123709622493337) (lf 3293521) (lf 62125695688745))) (node (node (lf 87420906365063) (lf 11732417495893935505438) (lf 132506789404873) (lf 117659019165736)) (node (lf 13745371906056) (lf 44535120437257) (lf 67076786634802) (lf 13745371906056)) (node (lf 1384489) (lf 101553901350691461298487312) (lf 3309861) (lf 1384489)) (node (lf 132503030833321) (lf 53332555767885) (lf 3309933) (lf 132503030833321))))) (node (node (node (node (lf 141838207991812) (lf 3557187603) (lf 12839492374438441861196) (lf 3285391)) (node (lf 927837191354310790) (lf 12819226783) (lf 132506789159081) (lf 105565196386356)) (node (lf 102815008776339) (lf 114912455614661) (lf 2072789) (lf 102815008776339)) (node (lf 26391030841352) (lf 123709085573265) (lf 3309863) (lf 26391030841352))) (node (node (lf 1543577607) (lf 2039989) (lf 1843297) (lf 125353990062096)) (node (lf 10403111059) (lf 1613893) (lf 139104396091597) (lf 123158724870216)) (node (lf 18144022437905) (lf 1679437) (lf 68727664902236) (lf 18144022437905)) (node (lf 3288703013) (lf 1744981) (lf 3244349) (lf 3288703013))) (node (node (lf 40133852209159) (lf 8254906427) (lf 1876069) (lf 1294366)) (node (lf 954862087250813074) (lf 1026932878649892996) (lf 131407076245678) (lf 126458870415456)) (node (lf 123705863905425) (lf 7449731143) (lf 1157561459784024256) (lf 123705863905425)) (node (lf 4228243495) (lf 999917878962077846) (lf 3211591) (lf 4228243495))) (node (node (lf 110510650499205) (lf 139101174472891) (lf 60480052314150) (lf 109961766567966)) (node (lf 118208171532435) (lf 127008023060679) (lf 9445818464107210014896) (lf 118208171532435)) (node (lf 810742502202318980) (lf 53331750412305) (lf 3178773) (lf 810742502202318980)) (node (lf 62126769446957) (lf 6241869907) (lf 3277149) (lf 62126769446957)))) (node (node (node (lf 9798992004) (lf 33538661720085) (lf 139103322218701) (lf 3187075)) (node (lf 2951695233922430500872) (lf 35738356162593) (lf 62129722662989) (lf 131953475846196)) (node (lf 119857371898002) (lf 7969930299079227113608) (lf 1745077) (lf 119857371898002)) (node (lf 11342766217) (lf 123709085556881) (lf 3244331) (lf 11342766217))) (node (node (lf 2617434119) (lf 1384601) (lf 6510215200) (lf 86871619387416)) (node (lf 46730922074131) (lf 55530236715013) (lf 1135037413527748780) (lf 117661971955796)) (node (lf 53328528793617) (lf 6241755205) (lf 1153060608667254972) (lf 53328528793617)) (node (lf 7315234853) (lf 50583239802900) (lf 3211583) (lf 7315234853))) (node (node (lf 40133852209157) (lf 104466222637210) (lf 59930162274341) (lf 1638472)) (node (lf 17044108140563) (lf 56630151028807) (lf 62129856716849) (lf 131956697071716)) (node (lf 1008894837821472912) (lf 14027448519) (lf 3227907) (lf 1008894837821472912)) (node (lf 11879702695) (lf 123709622509781) (lf 3162443) (lf 11879702695))) (node (node (lf 110512261177481) (lf 35738356244511) (lf 130857454854310) (lf 126454441230366)) (node (lf 14429642887) (lf 127008023044231) (lf 9445818463007429755056) (lf 14429642887)) (node (lf 56627600613383) (lf 62128917192781) (lf 3277079) (lf 56627600613383)) (node (lf 62126769446929) (lf 14832853147) (lf 3162467) (lf 62126769446929)))) (node (node (node (lf 2483200005) (lf 32988905898004) (lf 123710025195679) (lf 86871082516496)) (node (lf 7674638256168252833928) (lf 35738289045536) (lf 62129722466349) (lf 117660629778496)) (node (lf 88521357615255) (lf 8560262142083443753096) (lf 8389615707) (lf 88521357615255)) (node (lf 483373) (lf 132506252353681) (lf 3211569) (lf 483373))) (node (node (lf 13355786375) (lf 16711688345) (lf 9445746397716005191888) (lf 109961363914776)) (node (lf 46732801155093) (lf 11953940561512800755716) (lf 7584210991) (lf 131955623329876)) (node (lf 53330676293657) (lf 15906480325) (lf 999486) (lf 53330676293657)) (node (lf 15906218149) (lf 1761367) (lf 3350935) (lf 15906218149))) (node (node (lf 40134926016521) (lf 68723570860085) (lf 59380406452260) (lf 1867876)) (node (lf 47830433718279) (lf 56629748359175) (lf 62129655382064) (lf 47830433718279)) (node (lf 29139809902597) (lf 16040714439) (lf 3318163) (lf 29139809902597)) (node (lf 1450033) (lf 123709622509721) (lf 3293515) (lf 1450033))) (node (node (lf 94567664820356) (lf 4362592287) (lf 130857387475110) (lf 105564391079976)) (node (lf 18143619768329) (lf 44535120453701) (lf 811091) (lf 18143619768329)) (node (lf 15503581351) (lf 62127843385361) (lf 3244321) (lf 15503581351)) (node (lf 132503030849705) (lf 53332555817045) (lf 3178861) (lf 132503030849705)))) (node (node (node (lf 13221568645) (lf 12752044182) (lf 122610245099679) (lf 109960827043856)) (node (lf 5570224147) (lf 12953559217) (lf 13429788193594314162220) (lf 131954281152576)) (node (lf 8191210140627843104918) (lf 1695949) (lf 2072701) (lf 8191210140627843104918)) (node (lf 1532077) (lf 5704933395) (lf 3326257) (lf 1532077))) (node (node (lf 7305658333200028598407) (lf 4094124083) (lf 9445746397715736690848) (lf 125354526933016)) (node (lf 117108257235091) (lf 112713432342661) (lf 132507192058063) (lf 126458199326806)) (node (lf 123705863954585) (lf 8707854109071898083468) (lf 141304224555201) (lf 123705863954585)) (node (lf 1433647) (lf 5839044630) (lf 3260741) (lf 1433647))) (node (node (lf 84122371432583) (lf 68723570810925) (lf 61029808136231) (lf 2064508)) (node (lf 10256777031044682629126) (lf 12027736546106405347334) (lf 141303419347177) (lf 10256777031044682629126)) (node (lf 55528894341157) (lf 1712209) (lf 3293449) (lf 55528894341157)) (node (lf 62126769446959) (lf 119311307448473) (lf 3162451) (lf 62126769446959))) (node (node (lf 96217938927759) (lf 12953575611) (lf 132506789404841) (lf 123156577386536)) (node (lf 17593863946248) (lf 43985364631620) (lf 2072825) (lf 17593863946248)) (node (lf 22542605918217) (lf 123709085573321) (lf 3326245) (lf 22542605918217)) (node (lf 106114751766673) (lf 68725987057749) (lf 3342701) (lf 106114751766673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee236bc2d30771 0x145429b46d985b2 0x1b761cd83ba8db7 0x1b7e29384f30759) (w 0x84a370c4f30a6d 0xb4c1df46e3816e 0x1b9e05b80fa8dcb 0x432374c4b30a69)) (q (w 0x15407f40a5814a 0x1bb627d83ba8dd7 0x14aa377c39b075d 0xb8c1e346f18a2a) (w 0x3541df46f38832 0x1ae425186b28deb 0x110c23046f78d6e 0x1bee30885d08df3))) (q (q (w 0x115237ec6110b19 0x121434d46ff89ee 0x19da242c6770d26 0x18d2380c22b045e) (w 0x1c0638086310452 0x14ca381c2e70795 0x106c1e447058a2a 0x1c2627985328e0f)) (q (w 0x145429a470b8772 0x1c3e15d83b48e1b 0x14ba388c3910881 0x155c2b847138946) (w 0x14bc28386f68aaf 0x16442f685d68ae3 0x3a37bc19b063a 0xd2c38540c18182)))) (q (q (q (w 0xba400743498692 0x66c2ad85928697 0x1c2e27c84548b27 0x192238ac4b30a71) (w 0x156c2b94717845e 0x14ba38cc0dd0ae7 0x524343471b894e 0x122c297471d8d16)) (q (w 0x1c8620d83c68e3f 0x14da391c51b0a6d 0x103c21b472589ea 0x1ca627d83b08e4f) (w 0x131a2c8c5910335 0xcdc272472b86ae 0x1cbe27a82148e5b 0x1cc625481fd09dd))) (q (q (w 0x3a060c0c50181 0x412062c0c3017e 0x1454294406d80da 0x1cd627d82128e67) (w 0x12f418e86fb0c05 0x1cde13b82968df7 0x18342a747398262 0x1cee18e80070ba6)) (q (w 0x114a39ec60d0ba5 0x56422a473f89e2 0x15662ad85588e83 0xeb42adc4f708a1) (w 0x1d1625e85348e87 0x149a3a3c1590305 0x56422b47498a2a 0xd3c25583248e97))))) (q (q (q (q (w 0x13921a7c4ed09ce 0x139425784ed036a 0x1d3612d829889cb 0x1d3e02c83730605) (w 0x14a23a8c0590605 0xdcc2174753892a 0x1d5e15583ac8eab 0x14aa3acc4f3075d)) (q (w 0x1d6e28a83ff04b6 0x15442c7c58f0335 0x1a3aec0070a9e 0xeba2a7c5510a9e) (w 0x4022a8c21509f6 0xaac180475f80b2 0x1d8e02c83008ec3 0x1a323b2c2270c95))) (q (q (w 0x182a344c6890556 0x33407d47678b26 0x1dae19885268ed3 0x149a3b6c4f50425) (w 0xc723b7c3af09e6 0x4dc21745d38ba6 0x1dce02c81848ee3 0x19323bac0b70429)) (q (w 0x2dc3254777826e 0x16402a86188ef3 0x1524003477b8202 0x9c43b345498a96) (w 0x14cc29b81cd097a 0x1df605981008a97 0x3fa3bfc1590309 0x13d4295478180b2)))) (q (q (q (w 0x1dfa3c2c2130f07 0xfe4216478780b2 0x1e2e0ba86768f13 0x194a3c6c1eb0cb5) (w 0xf24329478f85ce 0x18442c6819a8f23 0x1d9e3b384bc8b1b 0x14da3c9c3ff0ca1)) (q (w 0x97c294479584ee 0x74c0424797892a 0x1e660f4829883a7 0xec23cdc41b0871) (w 0xa9c1da479d89e6 0x85427c84528f3f 0x1e8e02c81868f43 0x14ca3d2c3770605))) (q (q (w 0x1bf42c147a78966 0xf1237ec1730336 0x10541e247a98832 0x1eb607483ca8f57) (w 0xf2a3d7c0e9001d 0x149a21ac3cd086a 0x1ece22887b189e2 0x16ea3dac44308c5)) (q (w 0x12ec37b45bb8c22 0x13dc23247b78972 0x1eee25984608f73 0x11823dec4b309a5) (w 0xe2422047bf89e2 0x10fa3e1c40f0f83 0x106421f47c58836 0x123429447c7870a)))))) (q (q (q (q (q (w 0x1f2e24684568f93 0x1f3602b83770609 0x11ca3e7c3cf0791 0xe4427647d1806e) (w 0x156400347d38906 0x1f5616983bc8ab3 0x11923ebc2eb0629 0x14543ca47d98886)) (q (w 0x1f76040835c8fb7 0x99e13482670345 0x9ae0ce81a104d5 0xadc18e873d0b79) (w 0x74e01c81d28e7b 0x1b92379c3d30de5 0x147c2b847df81aa 0x15562aa80068ae3))) (q (q (w 0x1a2a6c54d000d 0x162c0cd40078aa6 0x154e2d082088337 0xc72104c5a30411) (w 0x174418e458b8b9e 0x168e2ea831c8b43 0xc722e7c5d70639 0x177c1d2431d8bb2)) (q (w 0x17462f88444874b 0x11122eac5f50889 0x17bc22245d78be6 0x15b6307856c888b) (w 0x17122c0c60f0b01 0x183c30045c58c1e 0x66e307819a8bb3 0xe922c5c60f0b15)))) (q (q (q (w 0x183c22243a58c1e 0x177e30885e2888b 0x15322f1c6110bf1 0x18442d0454d8c22) (w 0x15a630685688b43 0x16122bdc60d0af5 0x18342de45858c1a 0x172630685c88b7b)) (q (w 0x17422a9c60d0aa5 0x181c2df45d18c1a 0x159630385648b7f 0x1a2cdc6070b35) (w 0x181c2d140078c0e 0x157e2f6855e8b47 0x172a2e0c5ed0b81 0x17b42ee45cb8bda))) (q (q (w 0x17a62f685e88bbb 0x173a2aac5ed0aa9 0x16dc2da45cf8bda 0x15fe2db857e8b6b) (w 0x15822c4c5b70b11 0x16dc2d645618b6e 0x167e2db859e8b5b 0x8422dbc1590f41)) (q (w 0x197a2f6c1590e16 0x8143ae45ef84b6 0x84c0ab85f1840e 0x5d423945f3842e) (w 0x17e613b82948beb 0x11540d583310ded 0xb542a7460188a6 0xeec1df83a305ab))))) (q (q (q (q (w 0x18360ac82108c0f 0xad2307c7c909ea 0x11442c5815b0b72 0x7ac14c461188a6) (w 0x1ec63d884528f43 0x1f861cf839d0e75 0x10c23f1c3730609 0x1ca410947e586de)) (q (w 0x5b40b7875c8fcf 0x7fc0fc81a28fd3 0xd941b7831c83f3 0x14c629884fc8fd7) (w 0x1fac3f6c51b0a65 0x14742c947ef899e 0x1c8c26787eb0a6a 0x66c2d282648fe3))) (q (q (w 0x1fd607380a88fe7 0x37c3fbc0070add 0x173c2fe84a08ff3 0x1ff61ce83ae8ff7) (w 0x15623ffc7eb085d 0x112427e480181a6 0x1da609287689007 0x10b2402c3f70759)) (q (w 0x5cc0c1480787ee 0xfd438f4809889a 0x203622684fc9017 0x203e05780cf01f5) (w 0x1f92408c7e10761 0x8843bb481387fa 0x205e003856a902b 0x1144229815b0569)))) (q (q (q (w 0x206e20f83249033 0x135a3ddc4430f75 0xc140c4881d889e 0x196240fc05906e6) (w 0xaac182482185ce 0x9f2412c0591047 0x19322dac5b50a3a 0x9e429b48278442)) (q (w 0x11406980fe9053 0x14cc12385929057 0x10bc26787ef0fe2 0x193a123c1e303ba) (w 0xffc3a444cf9042 0x1fc628a87c88fdf 0x1a543f7c48d0fdd 0x7ac11086a10d36))) (q (q (w 0x20b62d282609043 0x145c12185930fd5 0x20be29685270862 0x20c624683ff0f61) (w 0x20b2410c5091041 0xdbc28b82430b16 0x135c296852706ca 0xffc418848d02aa)) (q (w 0xa2410586570487 0x20b641085090cbe 0x184627885170c21 0x984419c23d0db5) (w 0x11dc0b5818302aa 0x206422186b505ce 0x1fac2c585ad0b72 0x18443e4852707f2))))))) (q (q (q (q (q (q (w 0x1a8c1b2836f0962 0x123440f84d709a6 0xa2441686b90d66 0x206641085090416) (w 0x20b609b82430d35 0x134c14b81cd105d 0x20c4246824302aa 0x197c416865707fe)) (q (w 0xfe43ff42438416 0x7342c9882f105b 0xa5c269825504ba 0x1a5424681370532) (w 0x206412186b90d66 0x91a121c5091042 0x13415a4247902a 0x164a40cc18908ae))) (q (q (w 0xa5c13048219066 0x5544108199039a 0x162c2d685b91032 0x149c1fc84290ffe) (w 0xd941b786110f92 0x123440f84d709a6 0x10a621083c684c3 0x195a308c5190a55)) (q (w 0xe9c123865f04c2 0x194c10585090486 0x91e24687488487 0x14d2130c0ef0f5d) (w 0x14e23d7c1c3038a 0x6123ffc1c3038a 0x207e02280ff005e 0x176e1bd85a10bb5)))) (q (q (q (w 0x10b2410c1e90c99 0x178c2cb482f902a 0x6ac19681f5093e 0x162c2fb849e9063) (w 0x20d6155864e9067 0x14ca41bc1ab1065 0x13c42218839897a 0x7d40cb81a70c02)) (q (w 0x20ee2d085970c06 0x7d441ec19b0b29 0x210600c8456907f 0x127a421c2210d41) (w 0xb8c19248458356 0xad42ac85c2908f 0x6408048498032 0x37c15787f69097))) (q (q (w 0x40404c881f08ae 0x163a3fbc05901fe 0xc72426c2450aa6 0x110c27e484f8b3e) (w 0x1d0a429c4bd10a3 0x1eca42ac4990562 0x167224cc4990652 0x205c05e47b38b82)) (q (w 0x215e0188464902f 0x21660e281c10f69 0x216e02680b50201 0x212a42ec44308a5) (w 0xbc42b484b809a 0x217e2a7859890af 0x1142430c3290569 0x5cc3b948638886))))) (q (q (q (q (w 0x21060ad88408ee7 0x2196197833308ad 0xe92433c27d0a69 0x26e1d483e70136) (w 0x14cc426834510a5 0x2642ec809b0a6e 0x3fc08085950a3a 0x69c0c081f5107e)) (q (w 0x21821d4c7ff0416 0xfdc2dd85890ee6 0x12f441d86030c16 0x13c44258533068a) (w 0x207c42e845308ae 0xcac3ff88310752 0x88441043a9885e 0x90c41788150752))) (q (q (w 0x16ee19988368753 0x168413886030e89 0x114c42e84f10dee 0x164c2ff460390ca) (w 0x13c42994745908a 0x16ec13887228ee7 0x13c42a545bb8e8a 0x16ee2dd845310ba)) (q (w 0x9c4278874508a5 0x16ec1a285390a66 0x147429b45bb8656 0xd143b9482184e2) (w 0x20843a286f708a2 0x143c35c88070756 0xcac2dd81810202 0x20bc1218509085e)))) (q (q (q (w 0xea40f081d9026e 0x16ee19984508753 0x215a3a2c2e708d9 0x27c07e47738886) (w 0x112c27e83a50136 0x20fc122823d0a52 0x4d40fa86db0b2a 0x14543d783f907fe)) (q (w 0xd9c41c4831834e 0x166c03a81f5011a 0x159c2b585d90aca 0x205c05e802d0ee6) (w 0x20c407f81010132 0xffc0d3818102b6 0xb628a87af0802 0x155c06f82790db5))) (q (q (w 0x5cc2c185870b1a 0x210422a81ab0886 0x40404c88171096 0x14543d7818501fe) (w 0xd14299408d903e 0x6a42944565885e 0x14c046456b8936 0x15942c5859503ea)) (q (w 0xffc105802d102a 0x15ac3d783f90802 0x162c2b3402d8a2a 0x3fc0808099017a) (w 0xa52046c18102b6 0x1bdc292818184e2 0x4dc2b2808d0c06 0x10041ff820b005a)))))) (q (q (q (q (q (w 0x14542b587af07f2 0x23622584fc805b 0x112e24d873f0ad5 0x90c417802d0751) (w 0x5dc10f402d8cae 0xea600b81848487 0x8f42b5c5650ded 0xa5c13a8299052e)) (q (w 0xfe4291829904ba 0x1fca291c2990802 0x166e14b8299047a 0x20640b985890b85) (w 0x207c3fb885d0bb3 0x5540d8818310ca 0x6222cdc2990b36 0x1762301c15b009a))) (q (q (w 0x624432885d00b2 0x1fcc0aa81b10306 0xa5c11e859b1056 0x9d414b459b8532) (w 0x82c291859b0bb3 0x160c2b285a08a47 0x114c278881f02e6 0x5540d8818310ba)) (q (w 0xff41ff823d0fe6 0xa5c13a820b07ee 0x209c01685230532 0x3b410f402d902a) (w 0x87c01e83cc8a47 0xca419687428b37 0x1d0e30284bc8e7f 0x14d2016c02d0859)))) (q (q (q (w 0x205401647f78a3a 0xca419686de805b 0x20ac407873a8dbf 0x127240ac85b100e) (w 0x12f240cc5cf0bfa 0xb432b481f8c16 0x20ac407875c805b 0x9540c0482790b6)) (q (w 0x7640f085908303 0x13040bb846e905f 0x20de07783ca9063 0x208437b483985d2) (w 0x21061ce83ac9077 0xa92142c2850345 0x14ca422c2030282 0xb9c18a484b8962))) (q (q (w 0x153a429c47d109b 0x20ae415880f10b6 0x2012430c361085d 0xdac2184805873a) (w 0xdc4218486987fa 0x8040fd81a286e3 0x21ae28b852683f7 0xc5618a801f0619)) (q (w 0x14e2164c2c90619 0x1454374486d84ee 0xba407783c690df 0x21c601982dc85d3) (w 0x21ce15b85c10bf9 0xd0c2304875893a 0x21e62178877868a 0xa6243dc2cb05fd))))) (q (q (q (q (w 0x96c29441e583ca 0x21fe204832490fb 0x22060cd85f70939 0x1e003856f01b9) (w 0x10742b7c37f087d 0x221625987049107 0x134a443c35505e5 0xdc1784889891a)) (q (w 0xf5c0718706806f 0xd601a87d08e0f 0xf223e8c4a509dd 0x11ac0bd488b81ca) (w 0xbc2446c03d03aa 0xada447c3c906aa 0x1b5a448c5490b72 0x4c421747b98f72))) (q (q (w 0x225625a85329127 0x225e06880d70ab1 0x22662e9831d0c0e 0xb341a4c3490699) (w 0x73c0bd434d896a 0x226e1c884ee839f 0x10e23d2c0550f49 0x10641bf84370546)) (q (w 0x22761c8843e8547 0xf4c21b489f87a6 0xe5c21e48a18722 0xb9423648a38a76) (w 0xb2618a82c8914b 0x226c1c883d3094e 0x22a603d8022914f 0x22ae1e483550795)))) (q (q (q (w 0xa5a456c13d00d9 0xec1e448af83d2 0x4ac21648b1878a 0xfc420d810e9167) (w 0x22d60948294821f 0xfca45bc2c10769 0xb9c23a48b9882a 0x1d4e12e875288eb)) (q (w 0xf1245dc1eb09a9 0x9b410f48bd85e2 0x23061c88316917f 0x1c4a461c1390531) (w 0xfb421147138a76 0x231e1908422918b 0x5c2033c067061d 0x232623084650396))) (q (q (w 0x10ba1c1c3830fb9 0x2e42ac47dd81ee 0x96c25048cb8162 0x102c45c48cd82b2) (w 0xdfc1c483249173 0x17c62f88212919f 0x1a468c25f0a55 0x84c10b82070036)) (q (w 0x11ec2fa48d38756 0x23560d788808beb 0x97c10881af0a59 0x235e1a182de8a5b) (w 0xeea46cc3f50de1 0x177430448db8e12 0x14cc2b284bd06f6 0x4dc217842d0656)))))))) (q (q (q (q (q (q (q (w 0x2376029810086f7 0xbfa46fc56100b5 0x3cc1df48e18662 0x1c461f0871091c7) (w 0x16a238fc2510e3d 0x16a613182b70b7e 0x10b23cfc0ab0f3d 0xf6c22048e5826e)) (q (w 0x13cc1dc48e78722 0x10ba474c5650686 0x94440548eb86be 0x38607087029017) (w 0x23b6253838d09dd 0x382381c3d90e05 0x100c42a40e187b2 0xa8e1e982a290ab))) (q (q (w 0x112a466c1ad1199 0x14ec453444b834e 0x1c40048072914f 0x31c00580ca80e3) (w 0x31e195873e80e7 0x1b7a065c32b0931 0xd8c1a644998806 0x1b7e05183ca869b)) (q (w 0x1cfe1fb83fd0639 0x1d2a3a0c4430e81 0x1d5e2f687571016 0x852405c5d509f9) (w 0x1140c248ef82c2 0xcdc29748f182de 0xe8c06883bc866f 0x12dc2c848f385a6)))) (q (q (q (w 0x81c10285330aaa 0x1244227821509ea 0x23de169846091eb 0x23e61c883db086d) (w 0x40407f80991091 0x23f606883ba91f7 0x32600680090191 0x34447fc2d90e75)) (q (w 0x1142480c6dd0772 0x240e27b82a9091e 0x2416201876b0759 0x2ee2a485670175) (w 0xeea2b3c1a702c9 0xf9c215490789ee 0x7040e584d49213 0x243627988949217))) (q (q (w 0x792487c0b70b6d 0x39c1e441e58266 0xb9c3d540e78836 0x19e16180668f57) (w 0xeea488c0d511b5 0x173416f491381aa 0x81437149158ab2 0xe3c1c383248dc7)) (q (w 0x10bc195842c870f 0x22d613b88b4871f 0x1d1248bc7250425 0x4c414a491988f2) (w 0x56433e491b84ee 0x6cc274491d8d7a 0x15242ae41b3836e 0x15542be455d80ba))))) (q (q (q (q (w 0x16140b8491f82c6 0xdcc26a49218b1e 0x249607483c89247 0xcda493c4a309dd) (w 0x56410a4337866a 0x24ae09386469253 0x1012496c0b70ca1 0x247a497c58b0bc2)) (q (w 0x247e1088213002e 0x6d60dc81b50549 0x1b20dcc2cd0771 0x26405d406d87b2) (w 0x30c1ef83b48177 0x7418743df8586 0x1542498c2c3076a 0x5640c4493382b2))) (q (q (w 0x174c2e482de926b 0x24e609380fe926f 0x1bda49dc0b701f9 0x2b4424493d892a) (w 0x25060a58440927f 0x114a4a1c1290e6d 0x1b5a4a2c1ad0362 0x81c3f449478dc2)) (q (w 0x4dc14b4949840a 0x22f645888bc9297 0x163a3dcc2d30f71 0xfec293494d8af6) (w 0x1640c4494f8a2e 0xf2c01b810492a3 0x254e01e82f0806f 0x21724aac20f0531)))) (q (q (q (w 0x15542c3495782b2 0x1eee16987ba92b3 0x256e36b84f711ed 0x1f9a4aec3730855) (w 0x2dc49f495f816e 0x258615583b0927f 0x84239dc0ad0e75 0x12e42994963840a)) (q (w 0x259e05982b492cb 0x25a605b82ab0fcd 0x2102225c44b0eb9 0xee2420c2ab07f6) (w 0x1fe24b5c2d30742 0x117c0c2496d840e 0x5540f0818892df 0x34405780fc92e3))) (q (q (w 0x56c159845492e7 0x5bc16d87d892eb 0xc14197843092ef 0x11c42f436b86d6) (w 0x1fda42fc1f3009e 0xf4c3cd497984e2 0xd0c48683b88f37 0x25f602c830492f7)) (q (w 0x10b24bfc1c7030d 0x95c294482d905a 0x260e37b89818a32 0xa4a4c2c4b70b1d) (w 0x6ac268498783ce 0x179c203498989aa 0x9c42c8498b8b46 0xe6c482498d84ea)))))) (q (q (q (q (q (w 0x26461bb890a931f 0xc7200fc01f0769 0xe5c2754993868e 0x265e2788462932b) (w 0x1bda4ccc4b30f4e 0x1694131499b868a 0x10041b8499d8336 0x71c0e6846286e3)) (q (w 0x26861af830e933f 0x1bfa4d1c1b109ad 0x2e42a746ff8556 0x269e1a384d4934b) (w 0x15342e388d705be 0x1b741dc80d101ae 0x35c07e49a98736 0xcc0c349ab808a))) (q (q (w 0x26be16f802b135b 0xc742e38897077a 0x180c4d449b18b42 0x2ea4d9c1eb08b6) (w 0xe6c36e83b90062 0x440ad8188936b 0x82c0f589b3136a 0x13f425b88089367)) (q (w 0x162404e851b0fda 0x171c2e6854d0b42 0x269a404c031135e 0x25ee1dc880912f6) (w 0xacc1d7832f0dba 0x269e0f5839b0762 0x269a4dac01b0311 0x192432b845b1366)))) (q (q (q (w 0x16424d3c65b05ea 0x15540e3823d035a 0xa5c14c81870312 0x26ce07980f501ae) (w 0x225c2ac82db0779 0x17044c68538936f 0x8fc14949b9856e 0xfaa4ddc209048a)) (q (w 0x16ec1d642498492 0x20842c845bb8562 0x25dc0ec81e10aaa 0x26fe1f484fc937b) (w 0x15542f589bb080e 0x34436e49bb936e 0xcbc10589bb1383 0xe6c1d882b3075e))) (q (q (w 0x24024ddc9770886 0x5543db49c38736 0x270a4e2c7b50306 0xcbc4dd897707f6) (w 0xe6c1d882b3075e 0x271e1a387049377 0x27044de49c98772 0x26f61cd83b10566)) (q (w 0x19624ddc9bb0cb1 0xee24ddc9bb137a 0xe441f149c18736 0x101a189c3130622) (w 0x17ac4d789cb8636 0x225c36e49af8b9a 0xec419789c1135e 0x26c24d7c39b075e))))) (q (q (q (q (w 0xcbc4d783fb1392 0xec415982ab075e 0xb7a4d7c45b0736 0x17342f584070636) (w 0x10407e80d7112e 0x3c41db82cb0626 0xa9c1d385131382 0xacc15583af065e)) (q (w 0x11f422d839b0762 0x61422785289363 0x160c2c881730a32 0x35c148854d0aaa) (w 0xacc4b980fd0202 0x13f24b9c1d903c2 0x14a414a8449048a 0x15542c8851904aa))) (q (q (w 0xb2c1de80d101ee 0x25cc02080450626 0xe9c289847d1362 0xacc15380f1076e) (w 0x78422d839b0762 0x26ec4d789a703b2 0x20d41d84449888e 0xdea224c4490736)) (q (w 0x6544a284f10886 0x252c14c823d04ca 0x235c1dc4265826e 0xaac13289bd085e) (w 0x40402983af07fe 0x15542d588970b9a 0x4dc07d80d701a2 0x9961cd83b10566)))) (q (q (q (w 0x7ac4d486d90e7d 0x4dc07d889704ca 0xec415982ab075e 0x192410584490736) (w 0xdee28b852a84cb 0x2084417444987f6 0x20d606b85551366 0x99405780b50dba)) (q (w 0xc7442082de84cb 0x14a246bc5590b9a 0x99432449738936 0x13d4124820884cb) (w 0x197c1fd851709fa 0x16ec2aa89c30a12 0x82c1cd844312ea 0x92636e80d701a2))) (q (q (w 0x9f407b87ff12fd 0x14cc29c842f0a3a 0x354132851f080e 0x225c2f583af065e) (w 0xd0c18d854d0b5e 0xaac1598915068e 0x1b7406880d70762 0x145e1cd83b90492)) (q (w 0xd1c28b87051085 0xec415582b3122a 0x3441cd83b904ca 0x145e12486dd01ae) (w 0x6140c481c102e5 0x21544e388d6934f 0x145c05a85091086 0xee406880d70492))))))) (q (q (q (q (q (q (w 0x926132839b0dba 0x1922132c0330309 0x1fb44c542498492 0x16d429c45178a3e) (w 0x117c28b873f0a66 0x5400d818502da 0x34416982d91122 0xec419783b901ae)) (q (w 0x1b7406a839b075e 0x5940cb82088a2f 0x15f41f489a709fa 0x16416688990b06) (w 0x22442a685550baa 0xee406b80d1112e 0x5ac2394209865e 0x6c349818508f2))) (q (q (w 0x1a7410482ad002a 0x1a6c1cd83b90596 0xebc1d885171087 0x145e10586dd0736) (w 0x235e241853b124d 0x117c28b87050d41 0x224400a801b030a 0x344105884305a6)) (q (w 0xcbc1dc86dd01ae 0x145e1cd83af0762 0x117c421c28f0a71 0x6c42d81850312) (w 0xcbc1698891002a 0x26a628c8528924f 0xb7c2c6831b080e 0x177c2f185cb093a)))) (q (q (q (w 0x160c2c381eb03c2 0x62409b82910382 0x6c42d8185134e 0x249c10482ad002a) (w 0xebc1d8832f0a2e 0x3441cd83b90416 0x5ca28bc6dd01ae 0x159c0b28187032a)) (q (w 0x34441a45df934e 0x92428b80b50c9a 0xb4c44842498dba 0xee406b80d10412) (w 0x8841244209865e 0x160c2be85de8493 0x61a28bc54d0aaa 0x19222b3c1850ace))) (q (q (w 0xbe444842498492 0x5408045e3802a 0x249e2928216906b 0xfec4d7c9c70639) (w 0x8140d4899c9363 0x14e24d9c775042e 0x92411c49bb88be 0x98a4dec51301e2)) (q (w 0x1dd410b81b1040a 0xa24325890f02b2 0x35c06885550b56 0x72404749c18dba) (w 0x8142c881db030e 0x1d409d83e909fa 0x175c4d38153080e 0x224408082d305ee))))) (q (q (q (q (w 0x3544e082090bc6 0x225c2f585550512 0x158c2a685830aea 0x35c1dc80d10a92) (w 0xebc1d8832f0dba 0xcbc4d740758736 0xebc1d8807507f6 0xe6c1dc86dd112e)) (q (w 0x26cc32540758ef2 0x117c4d3408f8512 0x26c42c481c98e0a 0x76e0c2839b0772) (w 0x82638283470ded 0x23a2b1c2d90ded 0x6140c481c103b6 0xebc1d8832f0036))) (q (q (w 0x26f403a80b5009a 0x9241cd86dd01ae 0xd0c3ee89a680eb 0x153439f85831202) (w 0x3441598159112e 0xec41dc86dd01ae 0x2dc1d783fd07ee 0xb3418e408f8736)) (q (w 0x35c06888971122 0x6a40e0899c83b7 0x85c0c28189040a 0x4dc0ed801b0eea) (w 0xffc04785e30202 0xebc1d883f707fa 0x34406b864b016e 0x1d41cd86dd0772)))) (q (q (q (w 0x57c10b40758492 0xfa44c9408f84b2 0x76e4c685370a72 0x23c44b82498aaa) (w 0x34419780b70566 0x1d432447dd81ae 0x1b6c0e6820880eb 0xfec12f82098e0a)) (q (w 0x20bc4bd84bc9327 0x110c16f85cb0c12 0x9d4003809d09fa 0x208429b87ed0f2a) (w 0x193418d83b90062 0x1b7403a839b07d2 0x26be15582b3065e 0x60a4b9c25d12e5))) (q (q (w 0x76c417817302aa 0x1c420aac8210b0e 0x7ac4bd41db8a76 0x27442882de92f7) (w 0xc742e985590b92 0xc43828515068e 0x1a3c09f81da90a3 0x14e413b897b0cc6)) (q (w 0x1a444c5834705b2 0x89434586890d0e 0x1d44d7862d10a2 0xee41d7832f07ea) (w 0xaac15984470dba 0xc32331c39b0762 0x18ca4bdc47d0722 0x12cc40449af8442)))))) (q (q (q (q (q (w 0xee436e84d5068e 0x7b415582b30736 0x11041af83930c36 0xf840ed853f0d1e) (w 0x1a2c34486910e3a 0x111c03a89af046a 0xfec42841db8512 0xee436e866303b6)) (q (w 0xacc1d7832f07ea 0x76e1cd83b10556 0x1fb416f845d09f9 0x101c0f6c31b07d2) (w 0x16e42de85c50bca 0xcbc44882b7013a 0x1752331c3b90062 0x5ac27e85670afe))) (q (q (w 0x12c40038477013a 0x11de1f487ed0f2a 0x174c2bc85850bbd 0x190423b85678b16) (w 0x198c16682f905a6 0xee401882cb065e 0x13ba23bc6dd0736 0x235a251c4a30906)) (q (w 0x7ac30986430726 0x18dc0c481d703d2 0x11dc15680150036 0x7a631f863d0c8a) (w 0x16240c1845f02e5 0xd1c294831d035e 0x14540ca81e104ba 0x7a41fd82090e0a)))) (q (q (q (w 0xee4018832f1042 0x177a0f4c6dd0736 0xb4c2b344778b12 0xec2348c2cd05f2) (w 0x7a61cd83af03d2 0x1cf417c82d30bbd 0x1c7618e85890afe 0x5400d896f126d)) (q (w 0x1c141a3871d055a 0x26bc31a471d87f6 0x15e423b41e983d2 0x13f423bc4450baa) (w 0x198c04e82f905a6 0xee40188795000e 0xfa434886628bab 0xee4018832f0baa))) (q (q (w 0x17561cd86dd0c9a 0x158a331c2250d0d 0x163c2a9817303da 0x20bc2e5858d0b06) (w 0x704331882103c2 0x5400d8189030a 0xcbc2ea8003055a 0x1b741cd83b90062)) (q (w 0xee4018832f0e3a 0x159a0f6c6dd0736 0x27423b84fd07d2 0x5940c143e98a2e) (w 0x145e12a89a888ef 0xe6c1d781ed0761 0x7b603a81db03d2 0x170c2c0857f0bbd))))) (q (q (q (q (w 0x7b22b1c2b70b72 0x76c03a81e90456 0x7a62ac824883b7 0x10ba0f6c0750c59) (w 0x1bdc1a183471086 0x1bda124c82103b2 0x1bf22b3c2d902da 0x24dc1a3853904ea)) (q (w 0x25c412481870ace 0xee4018864d1042 0x16061fb86dd0736 0x16a124c1e10491) (w 0x159c2b089451186 0x110c16c89c50e7e 0x157c0aa456787ee 0x4e413a805b0ac2))) (q (q (w 0xd0c1a3842f0a72 0x20841248567126e 0xe6c1dc80310c9a 0xcbc2c083f70dba) (w 0x16e03a82ab0566 0x1cf42b9800301b9 0xbe41f441558e7e 0xe6c36b82ad059a)) (q (w 0x5521f4c031065e 0x170a0aac3f7065e 0x158615b856311be 0x15842b1c0151369) (w 0x1b641a1842f0272 0xc4124873902aa 0xee419783f707d2 0x16c32686dd0736)))) (q (q (q (w 0x8d4325405b80ea 0x16c03a862d02ab 0xe6c1d783b103b6 0x76e0bc847280b7) (w 0x8d613f82810345 0x622124c0110751 0x26ea1d4c011002e 0x161406e89a704ee)) (q (w 0x784417858f0aae 0x5c1d4818503b2 0x2ec01880990022 0x16c03a864d1042) (w 0x1b741cd83b90062 0x4fc0a3861680b7 0x3762c189a68177 0xfa6105822100b5))) (q (q (w 0x15861a1834709a1 0x159e0a98259042d 0x85c0c4828b0e49 0x15ce00a801b042a) (w 0x9640c181cb0b1d 0x9dc1498539041e 0x153c2aa8007105e 0x7a22c0c0b90162)) (q (w 0xec42b3832f0ae6 0x54c0d482168ae7 0x177e28e88288bab 0x198e2ea87ff0b1d) (w 0x14dc1a3851b0639 0x25142f146878a72 0x85410b818909f2 0x1a1c13d858f02a6))))))))) (q (q (q (q (q (q (q (q (w 0x622331c5df0cc6 0xcbc33146918356 0x15642a783af0762 0x1b741cd83b90062) (w 0xe6c1dc8031000e 0xa1c14246638dba 0x1c76282869a850b 0x76414585930d0d)) (q (w 0x146c1a3898a8e73 0x61a404c5370a72 0xadc17c82d302e6 0x26342c785c10b0a) (w 0x208439c880904ea 0x5640a9871d0e73 0x198c10382150426 0x147c36e83b90062))) (q (q (w 0xe6c1d783b1065e 0x16143d389a68e3b 0x704389858f0d3e 0x13d410282510352) (w 0x6240c286990d36 0x542b98215042e 0x1c7400181570566 0xc41d783b107ea)) (q (w 0x1c4e36e839b0772 0xc432688210b01 0x1c4c36e839b0772 0x192a02dc07500b6) (w 0x12dc29c43e987d2 0x1c7615587568e27 0x16e02d822b03d9 0xacc10a82070cc5)))) (q (q (q (w 0x1d5e1cd83b102b2 0xee401887390d41 0xebc1d8832f0dba 0x82239cc2130736) (w 0x1ce4104c3fb04ae 0x54c33182070426 0xcbc1dc815702b2 0x1ce61cd83af0762)) (q (w 0x8142b989930d41 0x1ce410a8217040e 0xcbc36e83b90062 0x1ce61cd83af0762) (w 0x824414c22b0c89 0xcbc1dc82070426 0x1ce41cd83af0762 0x117c38282628413))) (q (q (w 0x66c2c285a5134e 0x8140e085d50b1e 0x85410b81850312 0xee40188157002a) (w 0x16961cd83b10dba 0x81c10a81530411 0x1ce414485a50cc6 0x174c1fd83ea8413)) (q (w 0x1c144828115068e 0x1a8408ac5150db6 0x1c2a785df0b02 0xfae01880b90162) (w 0x1c1f581151051 0x82405c80b10a9e 0x1b741cd83b90062 0xfe03e803e822b))))) (q (q (q (q (w 0x1d402d811507d1 0xd0c089842e80b7 0x1b5c39e407d8d0e 0x8f429b41158db2) (w 0x72c29c42098a3a 0x1ffc1318187131a 0x173c37b85ad05f2 0xff41fb873f126e)) (q (w 0x16a21f5c20907fe 0xfac1a382cd1372 0x81c10981150412 0xc40ab81530cc6) (w 0xfdc1d886dd0772 0xebc1ff875707fa 0x169433141158736 0x45410a82070ae6))) (q (q (w 0xe6c1dc8031075e 0x1f439f41158dba 0xca4343407d87fa 0xeb4216842b0226) (w 0x2c4465800700fa 0xee401881150172 0x1d41f486dd0736 0xd0c217405b80b6)) (q (w 0xe141c6832480eb 0xada08ac43d00fb 0x179c2c585bf059a 0xfa619784070bc2) (w 0xfae0f181dd0b1d 0x15ce20183fb0ba5 0x163a2c0c25712c5 0x272a2d2c26f04e6)))) (q (q (q (w 0xcbc44845a98632 0x18fa2dfc3af0762 0x22722eac69b0456 0x14f434c43e187c2) (w 0xcc426b45e18a76 0x18b22f3c7eb063a 0x6bc0b246638456 0x1a1e110864a82cb)) (q (w 0x1c3236cc1eb09ad 0x200a39cc1cb038e 0x5f402d45218a42 0x19540a2864680b7) (w 0x200e01383028eaf 0x58a414c8571191 0xac1de4843889e 0x2bc44b80ff0ab2))) (q (q (w 0x8421dec39b026e 0x88c0f6485189ea 0x9642c841ed844a 0x2dc345489d84a6) (w 0x4cc30a468b8c7a 0x190c05b868e9187 0x232e3bc862c8d1f 0x1a3634680b70c7d)) (q (w 0x235e323813d0c29 0x23221dec0b50779 0x20d41d848df8886 0xef61cd83bd112e) (w 0x40421780411341 0xacc480869c906b 0x1a4c1cd84850902 0x240600d85be890b)))))) (q (q (q (q (q (w 0x241636385f50d89 0x1cfa0a3c1470c29 0xef609b842d077a 0x175a4b1c05b0c91) (w 0x91429084fd08ba 0x145429982091352 0x11763b988de848b 0x148632085f50c7d)) (q (w 0x16ea4b7c4b70a69 0x7b432545bb8886 0xef409b807483db 0xec203ac39b0772) (w 0x7b4105839b1196 0x264e10588ca877b 0x8421dec22f0779 0x133414949a1835e))) (q (q (w 0x14a43cb898d0a6a 0x1a824d4c51504b6 0xa4a4d7c5410a76 0x6c42149b18f5e) (w 0x96c2948217035e 0x26ce25b84d29087 0x2c405c854f0ae5 0x1c024dac3b1075a)) (q (w 0x914421827d01aa 0x16842e7857b0b5e 0x263c1d583fb0ae6 0xd1c4da81cd0a2a) (w 0xe6c1dc80310e0a 0x2c405c875c848b 0x1bc41d788d10412 0x1c1401881cd048a)))) (q (q (q (w 0x145436d86dd0772 0x9160f6805b0736 0x96410385931015 0x9d428d88d3000e) (w 0xe6c40483e904ee 0xab44108031065e 0x1fb2003c2d30556 0xfa413a8897103e)) (q (w 0xab41978809000e 0x135a1f4c2d30556 0xa341478217035e 0xfa4068810103d2) (w 0x6e417c8809000e 0xcbc1d582ad05ee 0x1b741cd83b90062 0xa3410b400783da))) (q (q (w 0x178c2df81010036 0xeac1cd87dd01a2 0x18b40f4c031065e 0x1c213832f1012) (w 0xe6c1dc842703da 0x8a432640078dba 0x23d42b0891485ef 0x1a742fa869b0566)) (q (w 0xb2c0f6863501a2 0x1b741cd83b90062 0xc740e385b485f3 0x1c5416c89990f4e) (w 0xeac31a82f901aa 0xee436e83bd065e 0x1c17b42f98736 0x1e11783bd048a))))) (q (q (q (q (w 0x263417bc7b70a71 0x96448d88d287d3 0xcbc4c585cf07d2 0x14821f4c03105b2) (w 0xb4c48283f71132 0xe6c1dc81b90596 0x148619782ad0556 0xcbc31e81e91011)) (q (w 0x14e414688d283d3 0xd0c1a38893085e 0xfdc03a83e9126e 0xc4197882103d2) (w 0x1d636e839b0772 0x18720f4c2290d31 0x20d4189813500de 0xe9c31a869f090a))) (q (q (w 0xb2c1538513076e 0x1b741cd83b90062 0xeac02d864f0452 0x144c1db83e3065e) (w 0x1d40f483f7074e 0x8bc0f683bd0a42 0xbe202dc245000e 0x7a41fb805b0452)) (q (w 0x7b4290824500ea 0x1e1de8007045e 0x7b400389930ddd 0x58a003c963045e) (w 0xbfa02dc213035a 0x7ec15240758656 0xe2415f830e83d3 0x8be25987be83db)))) (q (q (q (w 0x24f2122c7af1365 0xd1426942f98926 0xaf422c431389ae 0xfb4208432b894a) (w 0x102c2078324877b 0xfa613a89b087c7 0x1f9a22cc1df1365 0xfec37b44858036)) (q (w 0x6c1d844a58806 0x15ce2a785a48a43 0x1102143c287043d 0xe2c27745a5871a) (w 0xe161c284c68b6b 0x1e9a2f1c2db11fd 0x14842df45f58a36 0x9640b14521842a))) (q (q (w 0x58a36ec213042a 0xd9421746ef929a 0x1f76142821e8f7f 0x20263f38901042d) (w 0x8f4405c1ad1339 0x20d614884d6903f 0x8de32682370c59 0x16da421c13511b9)) (q (w 0x198238fc2170e3e 0x12fc2764893828a 0x23d613382a491a7 0x16fa251c3910945) (w 0xe0446945bf840e 0x229625f88a48703 0x1962469c4ff0cb9 0x9c43db48ff92ae))))))) (q (q (q (q (q (q (w 0x402480c5370a66 0x3fa482c0530266 0x5dc143491b808a 0x24de0ef889c850f) (w 0x61a49ec1530421 0x54c2c840498092 0x1eae1e987aa92c7 0xcaa4c5c3d11115)) (q (w 0x14ec476432b8906 0x128e29d84a291db 0x244a452c47d1149 0x128c453498f8742) (w 0x229e02a81008947 0x6c426949b18266 0x26e60ab8214936b 0x4124ddc1370c59))) (q (q (w 0x265c37449bd80ca 0x1db6146876c9383 0x1c7a469c00711a5 0x81c10a471f82b2) (w 0x85c0b085f09387 0x35c1dd49c5811e 0x1dc61b987709397 0xfa0b9c02902e5)) (q (w 0x5e417580eb00c2 0x18627a884a807f 0x1a8a075c5070d6d 0x141c33d41798a0e) (w 0x212e28386508d6f 0x16dc32b49cd91a6 0x23a6474842e939f 0x24de14a8937052d)))) (q (q (q (w 0x4824d3c157134d 0x274e20e89d18102 0x20409083510129 0x6bc0d384d68103) (w 0x85c0af85f0812b 0x23bc157870a86a3 0x240c2e9470b82c2 0x27561dd86070742)) (q (w 0xa624ebc2050425 0x276612c8217034e 0x228a45bc3db116d 0x4dc14a49db8286) (w 0x181c1a3874293bb 0x3723a1c3bf11b6 0x49407f40dd8a9a 0x27862dc82b893bf))) (q (q (w 0x1b8248dc0d71235 0x1d0c46d83bb039a 0x236e4aa81888e87 0xa6414a8271105d) (w 0xeee1d083ba905f 0x135c26a84971309 0x125e2e983eb06da 0x36e2a780db0c0d)) (q (w 0x85a4aac22b0c99 0x21223cfc5ed0f3e 0xee24c2c217040e 0xa9c3a549e389ee) (w 0x27961bf84368e97 0x279e1ed8389086d 0xa5a4f4c4c709d5 0x11f41c041d983b2))))) (q (q (q (q (w 0x76613a81d88703 0x12b20b9c1730305 0x36406d49eb836a 0x26142f640d98c0e) (w 0x151a06dc1590c1a 0x13444b45478456 0x2616026877c8c0f 0x12f2112c2250c95)) (q (w 0xefa25ec533039a 0x1b5c16984f71052 0x275616689d49053 0xc0c17f80150571) (w 0x2cc056855893db 0x27c6169876293df 0x170a449c8930ced 0xb6c1df4897912e))) (q (q (w 0xe8c47e49f381ae 0x27d613f824e91fb 0x18524eac9d5077d 0x39438149f78272) (w 0x56415584548e07 0x27ee1e783c493f3 0x3a4fec0cd01f9 0x1cd41d749ff862a)) (q (w 0xe2c26381b28e6b 0x10e20d9c19d063e 0x21da20bc4170812 0x92c08649e393c6) (w 0x8a500c117014e 0x67c0dd81b7014a 0x12b41838309001e 0x14bc28283c51162)))) (q (q (q (w 0xf2405381171402 0xfcc08b8790814b 0x45e205843b139a 0x10ea183c8d30ca5) (w 0x22e421b8391014a 0x2962058321060e 0xc26469888b0ca5 0x18fc155887b0789)) (q (w 0x10dc1af86370c76 0x102c28280a511a6 0x87423743098612 0x280429784e109b6) (w 0xc8c45c88bd0792 0x136e205843b086e 0x1af435280551045 0xe5c18484db0c46))) (q (q (w 0x102c21b835f0a0a 0x12b2052c0a511a6 0x434297819f0a0a 0x22e41e480a71402) (w 0x10ec19080a5060e 0x29642581170816 0x200208bc5070d29 0x25b2184c31d019e)) (q (w 0x4041098027009e 0x14144f544ad81f6 0x81c40444db8a5e 0x4a430b44e189f6) (w 0xf410f46178266 0x3c077859a807b 0x141416281690046 0x4340cf824d00f6)))))) (q (q (q (q (q (w 0x90c0d1407b8642 0x237433c4243846a 0x1f32126c77b0c3e 0x190c31f86310556) (w 0x232c12686370c26 0x14bc28284a91096 0xf34178824304d2 0x1ec00680a70216)) (q (w 0x52c039822900e2 0x14241918125028a 0xf3c1eb88b90816 0x14fc20a80a507a6) (w 0x12a4134852e849b 0x42c1e682f10486 0x1c403d800d014e 0x1cc19083230732))) (q (q (w 0x11bc17840718a12 0x141400682190912 0x7fc262810d054a 0x1ee0ce819f04d2) (w 0x34085824305e1 0x92c26d400d8646 0x8d400680a7821a 0xc8419183c100f6)) (q (w 0x8a403888a307aa 0xf5c1e783d3087a 0x102c29f88b9014a 0x86c053400d882a) (w 0x228c00683cd01d2 0xf5c45c832100e2 0x10f405283d3079e 0x14fc11484150816)))) (q (q (q (w 0x1fc0fc88f4801b 0x1c40e9821e80e3 0x42414180ed0242 0x14fc45c800d0646) (w 0x2734329824d082a 0x1c617183c4801b 0x1643bf81c10311 0x10644f2407b82b2)) (q (w 0x29e155886280ff 0x212a085c9970a69 0xf4c03841d3860e 0x24944ff40718832) (w 0xf4c1bf82e305d2 0x1de41d941f98832 0x7fc499868883ff 0x7fe32486570ef2))) (q (q (w 0x232c31889330c7d 0x212c11081ff0c66 0x18ca0ffc3f50452 0x866318863f0e3e) (w 0x884465871f0c95 0x195c29f884b03fe 0xec4245855a8487 0x92e4af82510a5e)) (q (w 0x19d433c86810556 0x14fc46582190486 0x8a40ff82211096 0x866495861483ff) (w 0x14140ff424381f6 0x93613d896e83ff 0x1de2134c0710649 0x1c7c30d42e98442))))) (q (q (q (q (w 0x1a0a178c8dd0c4e 0x10d416582e708ba 0x33406785550b0e 0x40407d80430096) (w 0xbc434088930c32 0xba4134840f0442 0xa24092814b0a0a 0x7fc114800d0a7e)) (q (w 0x15ba021c84b03a6 0x24e2174c3d30832 0xba419242f180a6 0x3429f80430f86) (w 0x18b40e981ff07a6 0x1054052400d8456 0x29646580fa8087 0x7fe17487690de5))) (q (q (w 0x3ea174c4b50a71 0x87a183c0ff0022 0x63614280ed031a 0xc721bfc25f1279) (w 0xac232439987f2 0xf063b980ff0052 0x1282054c0e90151 0xa4a1eac5930bfe)) (q (w 0x141c358440b84b6 0x13dc4b0443591a6 0xcbc03a445d93f2 0x136e199892e80eb) (w 0xeba29fc0b11349 0x15be058855b873e 0x166e39f85ad04c5 0x1f021acc3590241)))) (q (q (q (w 0x20f40f84619881a 0x18ce05b845c8c37 0x18de231887108c1 0x1f12321c3f910d5) (w 0x150c21d4675828a 0x15541d089ca8cf3 0x2cc05b80ad080a 0xa407e46898bd2)) (q (w 0x1da61c9879a8d4b 0x1c861eb80e30e41 0x1dee05780b50aa9 0x11cc23681d50989) (w 0x1e6e02c893a8f23 0x1d52373c12b0dcd 0xffc21547c18256 0x1f1625988f68f87))) (q (q (w 0x1c123e6c4151161 0xe5c4a04801896a 0x2b42a648098a82 0x1e0e3c1860c9047) (w 0xeb23ccc1390f31 0x100421843ad8dfe 0x20f60a288828863 0xf1220fc41f0791)) (q (w 0x3fa1e2c46d06b6 0x1ea2236c047005e 0x10541e447a985da 0x169620685a490d7) (w 0x21c60d881ab0531 0x85a43dc3290571 0x22ba449c1a9034e 0x12ac2da412d825a)))))))) (q (q (q (q (q (q (q (w 0x228e25a84a48b6b 0x17d62e385f50b41 0x1f2457c1eb1285 0x1f621d8441082a) (w 0x1f3a21dc8d90879 0x169443f47cf81da 0x1f61e7807d0f8e 0x20da2d2c04f0609)) (q (w 0x78c26b47c785de 0x21fe2588704906f 0x87a3e8c38b0fa1 0x11c2a748b184fe) (w 0x142c16348b9809e 0x38c45642c7876a 0x2366095842e917b 0xb9c23c81d508e5))) (q (q (w 0x231a0eac4c3098a 0x12f429b44c3863e 0x14cc1a382fe897b 0xac17044c586c2) (w 0x10aa170c2ff060a 0xbbc1e548c786c2 0x80c2a0899485df 0x7e061801e91bb)) (q (w 0x115a061c1070fe9 0x97413e4457835a 0x1c140e682090dee 0x173c2d985150a6e) (w 0x1fd60d482968b67 0x1d72375c1350dd5 0x1d7622188590782 0x278a411c0b31045)))) (q (q (q (w 0x13d41bf48598686 0x5415a48f58ea6 0x33c069857291ef 0x33c069854e8ae7) (w 0x76e17581da9257 0x191a175c0070ca5 0x11ec32449398252 0x18e4469863a88f7)) (q (w 0xbae1758650927b 0xe1a4a0c38b062d 0xabc17f496d90d6 0x173c1a68345093a) (w 0x1d2419688e0855f 0x200c2a7407580ea 0xe8c37b82af068a 0x1c141df83b90742))) (q (q (w 0x16442c9858f0bfe 0x1b6c0e68704855f 0x1f3e20d87ce9007 0x279a470c14313a5) (w 0xf4c03f4995881a 0x1da60a1876880ff 0x21aa3e8c4830fa1 0xbb41e249a5879e)) (q (w 0xeb615583ac878b 0xda4e1c0ad1385 0x2dc12540379156 0x2440e880868497) (w 0x5241f04091812e 0xfb438840978a82 0x13920a4c149012e 0xffc29541d18e5a))))) (q (q (q (q (w 0x234c28386b487c3 0x1c461a2870489cb 0x1944396c5070cbd 0x1a1635b86849397) (w 0x1ade0e381cd08cd 0x21ee181887b0601 0xb2618683350591 0x1562186c3d91179)) (q (w 0x159c3fd433582ae 0x1eac4678314917b 0x258419987e093a7 0x4023f0c2ab0766) (w 0xa62303c0fb0c0e 0x10c24f1c1e104ba 0xcf425744318fd6 0x251439941bb8376))) (q (q (w 0x170c47b433d8936 0x246c42488fb0c0e 0xaa4065830491f7 0xf161e287908197) (w 0x239a3c8c8710e65 0x241a4f2c541028a 0x182425e490781aa 0x1d8c1a186098b9e)) (q (w 0x145415588251082 0xc1c2f149e790aa 0x10ac19685268bc7 0x23f42f149eb8802) (w 0x178e09586f501aa 0x20da0f4c53d03d1 0x20d42944837892a 0x186a41ac36d0926)))) (q (q (q (w 0x186e26884d50356 0xd66071835907c5 0xe3c21781a91335 0x21b43ff87230bbe) (w 0x9dc09882970bf2 0x1dae197876a8263 0x1154229833111f5 0x205e124881688ab)) (q (w 0x141c47dc0070d65 0x1c9e29d87269337 0x3a4fcc1370531 0x8bc3d342ef85de) (w 0xe161c284e6845f 0x21d2273c2570c21 0x1d2c1da46118662 0x1c3a292c3f50a4a))) (q (q (w 0x178c48a470f881a 0x10bc1c783430056 0x3fc18383bf11fa 0x24a429043078f12) (w 0x174c2b284f509e6 0x201c1c7880f1056 0xd0e09580fb01a6 0xc52279c339095d)) (q (w 0x13b218ac47d05ce 0x7e61c881f9098e 0x106403f89fb0825 0x1cac18f832300ff) (w 0x10641ae4413898e 0x104c275435d85c6 0xc9419c84ea8827 0x1bcc4358441098e)))))) (q (q (q (q (q (w 0x86c140829b053a 0xe441e983150a82 0xc9420485108437 0x6d40a5808306ba) (w 0x2400684f30672 0x20e11083d30cea 0x1040dac0ff0c59 0x22c406683c303da)) (q (w 0x49419284ab0346 0x22841518441082a 0x8ac2a084d90106 0x8a4004817b0436) (w 0xe441e983150906 0x150400681f90826 0x20e1c883d3062a 0xc2c1e380cd0369))) (q (q (w 0x1cc44d80230082 0x265419c833b02d2 0x5a61e987d1057e 0x33431680a50ca1) (w 0x5a4192886b0812 0xf4c11485410866 0x273c32440a5824a 0xe4443f84ea82d3)) (q (w 0x195c107885c836b 0x122c39981690cb2 0xf4c18a87d1036a 0x1054192865f0722) (w 0x8ac11480a51142 0x9ac152819d0c96 0x1504110800d0106 0xb8c03f40838436)))) (q (q (q (w 0x93a03fc31f0646 0xa7c0fd843f021e 0x2c10d80830542 0x15041c883d300fe) (w 0x1de4328400b801a 0x20e10085b480ff 0xbaa052c0070ca1 0x2794212410f8016)) (q (w 0x43c0cec995081a 0x2c2a0831f0642 0x7423e88c0821f 0x102449883b505e6) (w 0xf6c0048391064a 0xb944bd41b58586 0x3543a4867283db 0x1d2436141f98486))) (q (q (w 0x7e43a486448403 0x6dc01180ab0402 0xc2c24581bb095e 0xa8427684eb0fa6) (w 0x23e40a2814b07ea 0x221c1ab8097087e 0x3400483910a82 0xf6c16181b503da)) (q (w 0x35410c80fe8047 0x18b40208647012f 0xc3c034883d0ca6 0xb0c0da802300ce) (w 0x8e1c8854107b6 0x19e21f83ed0881 0xbaa0a2c0b70aa1 0x8b4005810f0046))))) (q (q (q (q (w 0x122c46e400b8cb6 0x197c32380970e92 0xe44006830f0082 0x150447383f507b6) (w 0x19243a086568047 0x200c468823d0ece 0x145436d87050de2 0x744243865f0d0e)) (q (w 0xd5401182a70582 0x10fc44183f506b6 0xe442a0800d11ce 0x1922011c34107b6) (w 0x1d5c30a80d505e2 0x8a4213814b012f 0x198c17583250046 0x109c04b862c8047))) (q (q (w 0x1024404822900ce 0xe441ed85410292 0x196c32982eb0046 0x19e43583248047) (w 0x3a43d6886b108d 0x1bcc192409787a6 0x3be1e980ef0f9a 0x8c0778097001d)) (q (w 0x122c0b440238016 0xa7410f888d09d6 0x28c32587ad0542 0x143c285800f0156) (w 0x186415d8839076a 0xf4c1c88541081a 0x3be1e988388147 0xa040fd84ab13d1)))) (q (q (q (w 0x43e18f827f046a 0x73c3e880a30a21 0x43c110821f001a 0x3c07485410722) (w 0x28e114845b01de 0x3bc00784cf0f59 0x1c3a051c0a307a6 0x67417540e987b6)) (q (w 0x8c18f83210146 0x196c2a0822d0016 0xe7440c400b8c9e 0x5641d783b30ed6) (w 0x1dbc29585510362 0x6bc10b40238a2a 0xc1a051c25f0e66 0xf32077c0d50256))) (q (q (w 0x1a2c2a8410f908e 0x56411581498416 0x52e33f86c50d62 0x67631c88b30cd1) (w 0x22cc33081590cd9 0x176a0dac0b70aa2 0x14e40978345018e 0x18fc391842d0856)) (q (w 0x8ac0ce81b50c5e 0xa0c136800b0296 0x141c34383f50a0a 0x14f411a84a90a5e) (w 0xa0413382290cb6 0x57c19782f6818f 0x52e391885d10c6 0x15c434683430c7d))))))) (q (q (q (q (q (q (w 0x82c0a586810cda 0x52e1fa852f0916 0x67631889570c7d 0x198433d892b0dcd) (w 0x57c00d81590b1e 0x110c42e8863133e 0x15c43468342836b 0x6740da86810cda)) (q (w 0x12a40d1823b0296 0xfd429785070916 0x52e32d853d0416 0x184a0cec8b30c8d) (w 0x49409782a50406 0x52c0ce862f085a 0x14f406382290d0e 0x1c7a097c65b0a0a))) (q (q (w 0x1ac4345814907ea 0x19fc36281590a0e 0x1ad20a4c53d0416 0xfd438f8507016e) (w 0x1b34320812b085a 0x524097866f0d06 0x1a1c29e82290a0a 0x1afa097c65b0016)) (q (w 0x10d435d414b89ca 0x210c198893e833b 0x188c3a088f110ba 0x19f435e891d0c76) (w 0x4d44e18454836b 0x18e4310844302b2 0x141c469899b0d0a 0x147c0a5819d036a)))) (q (q (q (w 0x2cc06f80fc8297 0x170415a88f70006 0x127c2fb85fd0ada 0x217419880db128a) (w 0x110c0ac874111e2 0x51206dc67b0d66 0x189c0ac871f07ea 0x19240dac0b71086)) (q (w 0x196c29e851f01b6 0x169c13140db8222 0x84c2a78891128a 0x6c27d84f7073e) (w 0xfd42a883b3075e 0xe2c2538337067e 0x43a0dbc51f064e 0x1dc0db83250842))) (q (q (w 0x4240bd8009004a 0x67c11d89f51162 0x96076853d0512 0x6f4004833b00f1) (w 0x154410f815102f6 0x68c254852f07ea 0x3b4422802503f6 0x82c465853d0452)) (q (w 0x8a428288450296 0x36c35a40098a7a 0x52428380090c72 0x4bc422814b076e) (w 0x31c11486870016 0x196c32785050a7a 0x6d435740098456 0x1d140ce893d0cfa))))) (q (q (q (q (w 0x11f429e820309ba 0x243c3574025939a 0x1de49e867d0d7a 0xf341f881190845) (w 0x1dc1738473043a 0x122c4528025054a 0x14f4114852f0a0e 0x8ac4e6847d0a0a)) (q (w 0x1de38483ae804b 0x1d1425886511196 0x8ac23e820b0a0e 0x27d4012865307ea) (w 0x3b43294025939a 0xef40a783ef0246 0xe540ed80850822 0x20c29784ef0a0e))) (q (q (w 0x7a40d183810952 0x8ac4e6802503f6 0x2c004847d0a7a 0x196c32780c70d0e) (w 0x9623e88308013 0x1b1435881590289 0x232c2a840798cfe 0x18c431f863902b2)) (q (w 0x10b403c40838416 0x2c1fa85070106 0x7a411581250d0e 0x31c11480090342) (w 0x195a03cc65b0a0a 0x94343864911fe 0x193c28282290012 0x14f403c852f0916)))) (q (q (q (w 0x23c442440098cb6 0x2dc22986590662 0x17b410b84f9040e 0x195c32481590c1a) (w 0x1e3c238402584a2 0x11f42608177139a 0x193c3318267004a 0x1414343865b0012)) (q (w 0x16bc13e40098452 0x2cc39d40258b1a 0x20e12986e280f3 0x2160ec889d105d) (w 0x31e10980ad123d 0x21f206dc25b0c99 0x1ea4192410f89ea 0x16dc05585248233))) (q (q (w 0x164a091c1590f62 0x43c109412f84ba 0x3b44b68438821f 0x5643cf41498836) (w 0x52c1fa87828297 0x53e13082ee8297 0x20b20a8c9cd0cbd 0x18cc32b41778c0e)) (q (w 0xb4325417b8c9e 0x85c0ac8648805b 0x1934325825b00fe 0x195c27f865f0a06) (w 0x8c411682270a02 0x96c465821680ff 0x8dc0ac84ff0cbe 0x1fc318863f0ca2)))))) (q (q (q (q (q (w 0x192c28182330a02 0x37203fc231044e 0x2cc02c877f08da 0x56402c8101015a) (w 0x152c16682ae833f 0x12fc1768470836b 0x6ee0f58888836f 0x10aa0dec4990ded)) (q (w 0x1e5c4c141cf87f2 0x76e071842883a3 0x48e24681230c1d 0x1a5a01ac0350fad) (w 0xbe20f4c69511a6 0x18cc32841ed896a 0x7ee12f858e83f3 0x14a2100c58b13c1))) (q (q (w 0x1af2101c25f1342 0x91a10cc66d0836 0x16ac131421b894a 0x13c05980fc843b) (w 0x76e17181da8443 0x1352113c92f048d 0x1822118c4b70ffe 0x1e444c6423386c2)) (q (w 0x8de1c68726846b 0x26f2121c25b0f09 0x1ebc26a413d827a 0x1fc4063424f896e) (w 0x14543cb8257040a 0x9ae0d787bc84cf 0xa6443e81a710a1 0xc1213fc25910e2)))) (q (q (q (w 0x192a140c76b06da 0x1434325429b8a12 0x88e111864a853b 0x59a11cc20b0471) (w 0x30432541678416 0xa7e287864a8183 0x1ca064c20b0191 0x82c34540738416)) (q (w 0x82e105868e8543 0xa8e159872911dd 0x4c1d884fb0ee9 0x9140e84015802a) (w 0x14542468895129e 0x121410b42a590aa 0x54c10b42af8172 0xad605989b88567))) (q (q (w 0x4ba15fc3d31099 0x25340b2412f84aa 0x13a20b2c48d092a 0x121c25883170326) (w 0xc9433085330576 0x1ccc13b848b0296 0x64e28a825b0db6 0x197c32c88850015)) (q (w 0xbd436f82e70cba 0xf4c28180e90a0e 0x2ac11481688583 0xb0c32b83b5091a) (w 0x197c17a800b001e 0x20e4285829f0cba 0x5a6006822d07a6 0x5a60b482c1012d))))) (q (q (q (q (w 0x19bc44281930ce1 0x1f3c1e983b70432 0x64e3ed841500e2 0x64c33988b50c89) (w 0x3a432680bf0bde 0x25c17383890a0e 0xf4c14f89250f5a 0x25e0b487cf0a16)) (q (w 0xcfc21b84df0a85 0x740108193062e 0xa7c28185070a16 0x5a4326872d0576) (w 0x3c1e9838901d2 0x2fe1e98839012e 0xf4c1738931029d 0x2fe05f8389012e))) (q (q (w 0x53404984e30a85 0x24e21b8439062e 0xe441c9814d0cf1 0x4340d080870126) (w 0x10541f9801d0042 0xb0c2838325076a 0x20e43e7850307be 0x25c0b4807107a6)) (q (w 0xf4c41c800f017e 0x1024134401d812e 0x174a00ec01d081a 0x2cc079854f071e) (w 0x21e006811680e3 0x1f3c3614093886a 0x25e35c86cb0ce6 0x21e04b80870ca9)))) (q (q (w 0x21c049c0930cbd 0x436469865e817f 0x61c02c822b0c79 0xec41cf8548822f) (w 0x8ac31e82a1008a 0x17dc2fe85c1056e 0x13540ab832d0942 0x1d1c0c3818309a6)) (w 0x19fc34381170012 0x2fc32f8229001a 0x22f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,8120885333),(4,1139516816717905992),(5,1013416027151532104),(6,16980385985),(10,3136185197056112009221),(14,123709488275657),(15,8117540287059971874949),(17,309518863138878036757067407380),(18,2361467000100271521822),(22,8412152194057900466201),(26,8560329700476370624647),(27,569517707998534876020811677844),(30,109414158876807),(31,1040442025512673415),(33,9445872500154771898583),(36,328789163828887559),(45,722987208043732520057752944644),(48,1957939),(51,8302007728900136337558),(54,64987179116064012466552977),(56,1967616584337292349532083813761030),(57,116558434312245),(58,68724644716614),(59,60479314239508),(60,27203708975707365537128454),(61,3726571094802340061209),(62,9445818456958974992544),(63,249),(64,512564606734553706001419346056),(65,382841706414252057),(66,1819489987142688800),(67,4575224923128834031646),(70,4501496501875354517541),(71,454899300049461268),(72,515045321926098099812703469702),(73,558499136191234112),(74,62127776047141),(75,9297717512285738139678),(77,1751951388109856789),(81,68723033874452),(82,14228070487),(83,486445391383535689),(84,118207835963539),(93,1013398437112299536),(95,558499135989743646),(96,117107988676660),(97,968376734893375635),(98,117108257235078),(99,247606143699950350403966803974),(100,116558232870965),(101,563005483926495240),(108,1787976885721096196),(109,105561505374261),(110,30829121195326570865147908),(112,1040449724912705683),(115,1013428677843869843),(116,1013427027905683604),(117,139104327958612),(119,4612122915424830742553),(133,60480052248614),(134,8322211925),(135,4612172442925298786324),(138,77380144799411771899855008),(139,32070140716716686750101462535933050910),(140,8523409191831235911884),(145,65289853135177458309832745),(150,292768063391260689),(151,1842040971433844782),(152,6510092319),(158,65287861012938631364616325),(162,414377898519330841),(163,123705863905296),(164,68010194893611051030667409),(165,65289853135170858488602665),(168,1015895),(170,12953264180),(178,309519165997400627436425879556),(179,774711505958502453),(185,88859811093664354722414601),(187,309519165554809368008336810004),(188,139101643374664),(189,8412616064269830922265),(192,68723839295520),(198,968371238207824031),(205,213858904293420),(206,139103255052384),(207,30831334971267845892341785),(217,72846340956972236735357093),(218,1393962651314624340517837726606550369967652908),(219,8892375605649576943782),(220,47834259382345),(221,4612194985665198825513),(222,309512213788597724866498904108),(228,727946524651288886296765857798),(231,68725987041360),(232,2535603291982183741980529763196974),(233,2072790),(234,8855513641600037798089),(236,35737282355232),(237,7969961827575354613913),(242,292766964148019217),(244,1139528367697559616),(246,37783101327077308130345006),(252,7821874390950945824793),(253,14610384289870383587374),(255,77379554458557169306640404),(256,30226466282644251840389124),(257,563017027187785773),(260,499771),(261,8855121764102300934165),(268,8412728730129971986462),(269,309519165702374333741468598316),(270,14905527693099577851948),(272,328791911534084101),(273,1384500),(274,1253428),(275,309519165702423879936184533068),(279,7584145478),(280,7583957039),(281,302091223272154686376341241929),(282,14905532197249095270432),(283,9335137992517187469517),(284,1116998271979683893),(289,563000535318700052),(290,67077793480751),(291,68727060865116),(292,22542538678277),(293,633901772789227628772026916889),(294,67077792981023),(295,67077793251375),(304,14429642884),(306,319778115947659271),(307,37783101092859337825787910),(309,508963385963290661),(319,562985691106353184),(320,4612235519709502054408),(322,12819202207),(323,127005338362006),(333,2072628),(334,1876020),(337,454910295165534213),(338,563012082606972981),(343,46733271146501),(345,270245117720600596),(346,238718270792998917),(351,70126220946838673564442760),(355,66498890031623331374071940),(356,574473095154568256077478568134),(362,14647106647829904506884),(368,98531217821736868141146180),(372,7583948862),(373,14363033721),(380,37783101318059662709833774),(388,27203708975695270909239300),(390,7933005262641651941521),(393,62129655373872),(398,224306412503116),(405,1085493418036633764),(410,15089675365617135403014),(414,68726255534125),(420,495443793135919174),(421,968384434159108228),(422,62128246087753),(423,633898146676441616215547707565),(424,30527590793274302167826436),(428,42041399458570964633667109215316205721),(437,436891499951816712),(440,563003284902903825),(445,68725651497020),(447,562979093835259945),(449,71939277553794800009076881),(450,5192893616968946864287943627243694),(451,123709689569425),(460,15053106167432971141196),(466,14351972260597132320786),(468,26391030702085),(470,454914145604149284),(477,6107619350),(480,3800484196624749502471),(482,8855482117502225014982),(490,37480722248663321169739820),(495,990909029500002437),(496,563017030140862524),(497,139103322218702),(500,67074571862063),(501,1783487578738401321),(517,562985691710398512),(523,68010158000121807321170079),(527,986407080079646870),(536,123315045795670693455175712),(541,77379554490082913703403580),(546,213861857525859),(548,68725584339004),(549,309515537338333352333466976260),(555,486444289657118765),(556,62129655259183),(558,3726625148993387438100),(570,8781695141207319584934),(571,722987208006830026910370938884),(573,128108608659496),(587,119687825511375798970826793),(593,5132046386948807711423298992128176),(594,37782363340203724858834988),(598,212947751867141371484684099604),(606,1648384541343924302),(609,123160269267102),(610,549492486155345988),(615,118210855485512),(621,4021822604766240997454),(624,247613700187344257582085865478),(627,68725651234869),(651,68726725025851),(657,118210252030111),(662,563000534513369133),(664,499953440211329074),(671,1787975784867209222),(675,1157561459784024217),(676,213856219611140),(677,4501510013223724130348),(678,216055242866692),(679,218254266122244),(681,1787960941393371154),(682,222652312633348),(683,3318039),(684,224851335888900),(685,50583239294995),(686,21762140573662811898560516),(687,3318025),(688,62129655373895),(689,37936372719621),(690,67076719501344),(691,292763115857453076),(692,3252501),(693,302086689357514680561196957728),(695,50583239565331),(697,19647369056666439204921348),(701,3252517),(703,3350821),(704,68723436593188),(706,3252519),(708,3350823),(710,216057927548972),(711,217707194990636),(712,222105241501740),(713,224854020571180),(717,2515258979331090100191407926362156),(719,3350833),(720,216060075294796),(721,220458121805900),(722,360328106927661061),(724,1567320846489067599),(726,3350845),(729,4612091385279905505310),(730,77380144830927622167199917),(731,486444288650321940),(733,463926292661289037),(734,3252549),(735,2028451434957481429006789376000004),(736,3318085),(738,3187015),(740,3252551),(741,3318087),(743,222657145061452),(744,218259904036963),(745,217709342736460),(746,125351036977176),(747,222108194734179),(748,35737349513248),(749,33853243727977340482420752),(750,3318097),(751,483359),(752,1157564208629153856),(755,123314603001751481291939888),(756,3318109),(758,454900949786730537),(759,138542827675701),(760,18135842856281024290144260),(761,18135842856281025699545094),(762,1472739207469973580),(764,35738154696735),(768,250093509938992619872183500836),(769,454889953395154949),(771,15089828488004130512916),(774,454896551270432809),(776,33853944789817235360546820),(779,711647910324084761),(781,279807697290302658488111005712),(795,98531513046213137300832328),(801,68726725288027),(817,1581080),(835,1581108),(836,1002760449472315026431040233493),(840,490917101146767368),(850,175654130839355399),(859,56629546967087),(875,56630687973449),(876,508966136890007593),(877,1024062),(878,722987208486467894123423760388),(880,679998),(881,382838957635182617),(882,56630687899670),(884,67077793439806),(885,436889297707253777),(886,5838888982),(887,30225285519868054475153412),(888,8389361724),(889,1013428127551529110),(890,47833453682713),(891,3320765255823988736044),(892,60480052568134),(893,33854018585810625662386222),(894,3763397025106856566790),(895,454910297179234340),(896,4295295000),(897,127008023060633),(898,1024110),(899,123709487833241),(901,454903698095767557),(902,8389509182),(904,8389271631),(905,7583809583),(906,7584145470),(907,1253416),(908,15089571773478917521414),(909,9445872508950931939516),(910,633901768398830479986183807017),(912,1013428126947205273),(913,745534),(914,507955),(918,1745020),(919,67623522172948),(920,77380587593332631719485609),(921,8389492796),(922,414377898989232148),(923,35737349390367),(924,8388993063),(926,30226466255621554296102916),(927,1837521980522930254),(928,463926291520200745),(929,4132530087506586288132),(931,454892702644117542),(932,8389492828),(934,562985691106377760),(935,4169401049959085973529),(936,360328107062009881),(937,563017031214440493),(938,62128917127200),(940,67626139820052),(941,563003285440045109),(942,2089338270595290063989420543066116),(943,328785314934104084),(944,454910296508121096),(945,328801260268757017),(946,2039860),(947,33854018585804027250196524),(948,8302025743298309906577),(949,68727664648261),(950,4538191810746502094868),(952,508960089106292761),(953,56631627014151),(954,382835108740366361),(955,105559626096665),(957,1824004580007124998),(958,238708374114467845),(960,328785314934104086),(963,3726571094801937383449),(964,68725987041312),(965,1040437078246555688),(966,131945757810729),(969,116556621946973),(970,8187813919),(971,563017031214342189),(972,436884902009708561),(973,3136275284443231625238),(974,67625669918740),(976,508942496047636512),(977,328789163828887577),(978,508946894765105169),(979,8188207207),(981,1040455223679312073),(982,118761685827731),(983,8187682863),(985,2662705),(986,60480052568102),(987,4095641104608263618604),(988,56630687899686),(989,508963389520404553),(990,62129655570480),(991,62128917176352),(992,508960089106014233),(993,68725986992208),(994,508963389319077961),(995,127008090284167),(996,563017031214735420),(997,563012082606833700),(999,123709488275615),(1002,463918595878494230),(1004,56631627399206),(1005,8389140511),(1006,94569141362838),(1007,463918595274170393),(1008,269901457077455982749745725444),(1009,508960089106317320),(1010,508960090381459488),(1011,382843355748802580),(1012,31131979875570177766735876),(1013,1837530776884428881),(1014,901211),(1015,563012082607071317),(1016,68727060865084),(1017,4575067281746565644332),(1018,292768064733552672),(1019,7382483003),(1020,3172975101312455720964),(1021,37480722248671019093557292),(1022,50583642480660),(1024,8389533775),(1025,1024047),(1026,53332421550148),(1027,53332421550112),(1029,4575080794195117850661),(1030,4501460462632102674469),(1032,25692551701197325070286852),(1033,508960089911697440),(1034,240186060173064955812898922521),(1035,25389360857959355314749446),(1036,33853944789827131569438764),(1037,1004420928229703839),(1038,4169419068205819101221),(1039,4575080795294830805029),(1040,532539),(1041,1769943792292634630),(1042,3726625152843020312601),(1043,210467337800197694562903515161),(1044,1324114921134825512),(1045,14647097623035846582297),(1046,1837537375027994656),(1049,37480832969667857997201452),(1050,37783433377460240830177313),(1051,563012081197359145),(1052,118761685852295),(1053,3320765255824458498092),(1055,33852284393686771224117264),(1056,563005484866117705),(1057,436871705521192977),(1059,981902929958609095),(1061,2072660),(1063,167681563672652),(1065,72846304000439192561197192),(1066,68726255427661),(1067,56631425687559),(1068,56630687965263),(1069,382828510462550021),(1070,59380540940324),(1071,18610672678221916912980718385530798089),(1072,53331616145440),(1074,55531578957860),(1075,96114104160348151795269662),(1076,436895898267099168),(1077,1013430327178879126),(1078,7382507551),(1079,68727060881470),(1080,59927746158624),(1081,13466573575556983988228),(1083,56631426162767),(1084,463924644199129120),(1085,97926681115942210632744964),(1086,563017030878896181),(1088,33853944789819433645621292),(1090,8389533799),(1092,563012083211083824),(1093,122060287959193),(1095,69521204589664904475230342),(1097,29140346839060),(1098,8188207183),(1099,1463717709329129476),(1100,27204041026120539168776196),(1102,1819489987679658030),(1103,77380144799411771564171424),(1104,77380144799411771899830473),(1105,309519166071345247860969291820),(1107,328780366661976081),(1108,505138779740014902056903049349),(1109,118761685901462),(1110,65289410566464070132859025),(1111,508942494772486169),(1113,53332488216601),(1114,35738154688537),(1115,8449622216635707891860),(1116,1787969185918369801),(1117,508967236401635369),(1118,20605244964928205628136988629046468628),(1119,11141300287),(1121,79169199546393),(1122,1008928926910234782),(1123,53332488609865),(1124,10847149439983603220486),(1126,901253294632539205489865859109),(1127,123709689569481),(1130,33853944789819433645621285),(1131,88520953937936),(1132,53331682910233),(1133,19647000139804861551255560),(1135,10847149441632870662150),(1136,8301967182756440096913),(1137,391851652703002645),(1138,53332488495129),(1140,53332153065504),(1141,14026547232),(1142,9335137996365679403184),(1144,463893304023654407),(1145,463918595274121235),(1146,4612194960922965811241),(1149,1026937271394009175),(1150,5838675987),(1152,4501469474229873811500),(1153,508962288800735305),(1154,292756517445337105),(1155,54431664300057),(1156,53332421533776),(1157,62127776063527),(1158,7583981647),(1160,60478978252825),(1161,47834258989081),(1163,34088887427092),(1164,1071983720276877513),(1165,391835709717291015),(1168,2140029502325107515398),(1169,508967237542551600),(1171,4612176961917619044372),(1172,454892702778335252),(1173,1787946096174227460),(1174,116551789518869),(1175,3542193746401240399948),(1177,3726656680787848798228),(1178,454892702644117512),(1179,14905478154053499658272),(1180,86865780940825),(1181,382835107062530056),(1184,72846340893921841952358536),(1185,35737349382169),(1186,55531914371117),(1187,56630687899710),(1188,31131795439656287464644612),(1189,436884902143983641),(1191,68726725238869),(1192,328789163828871193),(1193,1035941177416278183),(1194,1253440),(1196,162179173105668),(1197,60480052453449),(1198,62128917282889),(1199,382843355748802585),(1200,454910297112125460),(1201,14905230449475850674213),(1202,8188125263),(1203,802210535703367721661031981077),(1204,3726625148993857298457),(1205,56630956449865),(1207,67077793103919),(1208,454899299512557576),(1209,563017030409134125),(1210,454917444138770437),(1211,463926292795170823),(1212,7382507579),(1214,360328106927792153),(1215,283753167957860360),(1216,68726724976693),(1218,238713322386694149),(1219,508942496182009901),(1220,62129789599789),(1221,122060220833945),(1222,222105711403052),(1223,50033617788953),(1224,508946893221715985),(1225,83568588398613),(1227,67627347927078),(1228,7584145446),(1230,4575080794195117850668),(1233,508950742452011053),(1234,1013430327111753878),(1235,88859811116179601865359365),(1236,1819522976518250549),(1237,391835709247488007),(1238,319781964573900807),(1239,1157557610485874752),(1240,328798508603834385),(1241,62129655119919),(1242,508967235126427693),(1243,123616465476733266517180420),(1245,83569393803297),(1247,441403896880578610),(1248,508967237945114662),(1249,29139474259987),(1250,30527775292244086690578438),(1251,8389255239),(1252,68725315878991),(1253,1015892),(1254,2072663),(1255,1026880092225478676),(1256,67103020796430335752716433),(1257,574474001996506921287833665669),(1258,4169419072054378020868),(1259,32989308690452),(1260,292763115857379348),(1261,76473450434700800018342033),(1262,436884902144081945),(1263,88512363937800),(1265,562985690569449504),(1267,309518863507884979674929242137),(1269,68727664812109),(1270,97926681115946059326627910),(1271,1842001386330562566),(1272,3800421132488487018521),(1273,56630687506439),(1275,79171347292193),(1276,436884902009765913),(1278,83014805782536),(1279,70125667467947571359662214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695527,get4 s2695527 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695527 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10f430e88e107c5 0x1a7c26a835f06ee 0x53e0fe818c829b 0x3c16280811151) (w 0x62c0c7840f07c6 0x141410f81150072 0x68c084810700e6 0x3b408f81210446)) (q (w 0x7a40a787070836 0x6441c287308073 0x12a40be821f0f16 0x1a4c0a6814f0072) (w 0xe60f480ed0836 0x87c3c589990d39 0x1a6401c89af0d3e 0x197c0f480ed02fa))) (q (q (w 0x187201cc665074e 0x50c4c98635114e 0x88c01c8125027e 0xe634986650d32) (w 0x1c841eb83590291 0x15c31a861d0176 0xe433b818700b2 0x7a434c841b0d26)) (q (w 0xe633283a70cbe 0x3b401c83d30791 0x19940f486990836 0x2fc1d3865f022e) (w 0x9ec0e181c7039a 0x9b40df819504ea 0x15e0ea89188073 0x1a42039c1590759)))) (q (q (q (w 0x16b42ff408182a6 0x127205dc49f04c6 0x14ac43e80bf8666 0x1140c4410784b6) (w 0x26040ac80be8213 0x195205fc1970b02 0xec01e4115803a 0x181c48d89ee8077)) (q (w 0x8244ce403d905a 0x5fc4a48214822f 0x48611a8294823f 0x156209fc5150369) (w 0x6042b541438056 0xa6420083f90356 0x1bc443e813707d2 0x24820a4c51504b6))) (q (q (w 0x94c4eb414d8066 0x1bdc252837a829f 0x5fe13a871282d3 0x62e399849502d1) (w 0x222a0c6c3730f85 0x249c0a2418f87ae 0x242c4cb4191816e 0xa520c9c4b3049e)) (q (w 0x171c31b41a18fea 0x1fdc29a858d09e2 0x1ebc0e089968357 0x6fe29d88a0836b) (w 0x86a0e0c4bb0e19 0x1d4c28b8459112a 0xa8a0e1c48d0a2a 0x6c422b40b98172))))) (q (q (q (q (w 0x13c411982e083d3 0x168405384510b8e 0x17ea116c3fd1066 0x1144168849f0a7e) (w 0x13141b084f105fe 0xbfa116c3fd045a 0x1c6a119c9c70e22 0x264c31c4235881e)) (q (w 0x15540424269925a 0x12e41a4429f930a 0x25cc4c642a18e22 0xaee25989c08547) (w 0x50a160c2230c91 0x4618282ff0022 0x1fe20a1c7930cbd 0x23c414f42c38062))) (q (q (w 0x37c001805c858b 0x4bc3d785d880bb 0x1e242e7831d0242 0x48628a813906e2) (w 0x1fda070c0e1001d 0x13e44a24139847a 0xb36405899d042a 0x622168c03912dd)) (q (w 0x24e4316417382e6 0xbb64dd865485c7 0x19440e1829d0cad 0x9c446a89508387) (w 0x1da436d864f051e 0x1bc41f483f50806 0xbbe28a88c30e66 0xbbc178c28d0db5)))) (q (q (q (w 0xbc4224890085df 0x1454177885512e6 0xf4c23e82c885df 0x279c32784cf0ed2) (w 0xbbc32c829d0cae 0x19440e1865b072e 0xbb411186490f9e 0xe0a0e1c2251186)) (q (w 0xc9420e82e5097e 0xf6c060841701d2 0x1cca01fc397007e 0x200c410813f051a) (w 0x193c02c80cb0db6 0x230c092865b007e 0x88c32482ed05d6 0x196414e865712e6))) (q (q (w 0x1d9432e81c30ca6 0x1f2201fc515044a 0xa7432b803f05e2 0x23f42a7403f8a2a) (w 0xa3c138858f0c06 0x25dc4b986db04ea 0x142c32b40c18a2a 0xbac01f80c10197)) (q (w 0x88c32481c30ca6 0x197a01fc7650cba 0x894316803f0536 0x8d201fc22505c6) (w 0x1e2441d40c18a76 0x1f8405340e98aca 0x4fe2438648814f 0x76a0e1c2ab0495)))))) (q (q (q (q (q (w 0x1fbc08641db87b2 0x88e00e84a2821b 0x7b20dac1c50369 0x96c08741c5896e) (w 0x2ee0d880ba821f 0xa820f6c51507d1 0x2d400a423585b2 0x2d622183c0802b)) (q (w 0x19220fec1fd0c91 0x1204324424b88fe 0x8a611486488543 0x19220fbc1f70c91) (w 0x18c324406f80de 0x5d60ba864880c7 0x59a035c06b0c91 0x5f4244416782fa))) (q (q (w 0x5f60be82388593 0x8e612f80810e65 0x112a16cc17508e5 0x1ec49a8581005e) (w 0xb9602c81590f0e 0xa7a177c0a30049 0x4c10a429f9236 0x16fa178c0b301fa)) (q (w 0xcbc15b42f389f6 0x24ea17fc3b105ef 0x29a014c7730052 0x156c2aa40a7859e) (w 0x12e437c43078ef6 0x7f40fb81a28617 0x1abc20d866883ef 0x170c1b189ec861f)))) (q (q (q (w 0x11c45c85590ba6 0x17cc1334315809e 0xc5e12b80010166 0x3640008051134d) (w 0x9644c340518b0a 0xd4c01a89fe81b3 0xb9c48c847903aa 0x252401780dc806b)) (q (w 0x24a438580fd040e 0x3763c3805902b2 0xae015803101f9 0x1ac20a5c25b0295) (w 0x223c1e541d58a16 0x59e0d98166863f 0x6ce15e84831281 0x77444481cb0e8d))) (q (q (w 0xaf612b89d68397 0x124c2c083350639 0x9d40e042f985f2 0xc863db87048383) (w 0xc8e0ac86ff0e39 0x2262198c00d0d29 0x1b5c27d83a1056a 0x15cc2aa8936866b)) (q (w 0xce627c86dc866f 0x4605883ab0021 0x17ea058c1a91345 0x26fa19dc1630af6) (w 0x13c2b9433f87ce 0xa6408080fb03ce 0x3fa0f3c129052a 0x2cc2c785731172))))) (q (q (q (q (w 0x9bc139827f015a 0x41a0f3c12903ce 0x220408741078676 0xb74464426f857a) (w 0x135a139c443016a 0x6f64a78313037a 0x96c09481e70529 0x1260b7804883cf)) (q (w 0xf8219dc8570ff1 0x163a1a0c2570a32 0xd0e2b7854f09ce 0x2012189c31306f1) (w 0x6c43fd84a110e6 0x135449184d306ca 0x204c3df8814868b 0x38c09e43498256))) (q (q (w 0xc0c1a388ba827b 0x174a1a3c05906c6 0x2b42a785590862 0x261407f80fb008a) (w 0x1f921a9c7890f7e 0xc241a943558802 0xd544c287bf0f12 0x15840e843098256)) (q (w 0x11da0e5c1cb091a 0xea40e681c70376 0x5dc12e857f025e 0x252c09b89f9105a) (w 0xfc3d0412f83d6 0x217a0bbc8f504ba 0x22742f841bb80aa 0x34c067804f0aaa)))) (q (q (q (w 0x7464ec80fb0202 0x276407d80cf066d 0x3ec08080d3009e 0x24bc29686f6819f) (w 0xcde45c830084bb 0xd4e02c88db0ebd 0x3fc05680d300e1 0x2042069c12b0202)) (q (w 0x10bc1b082fd85fa 0x153c04c86dc86ab 0xd6638b862c86af 0x13c023886906a9) (w 0x19441ac892d0202 0x82437143558c9e 0x14cc3b6853886b7 0x109c38b82ec86bb))) (q (q (w 0x1dda176c3550e02 0xbb61aa82ed0452 0x1a7c011822b0415 0xffc3ad88c7031a) (w 0x82e09c899c831b 0x22f21aac8bf0e49 0x1cfc1fb83fd0022 0x1b6445d84b512ba)) (q (w 0x19340c6844706e6 0x84c0a9899c8023 0x81c4e1823106b6 0x25f401582ad0ff2) (w 0x18b43e0879b0e9e 0x44144822b1326 0xbb41db8373031a 0x18b42a383228023))))))) (q (q (q (q (q (q (w 0x197c008817b0cae 0xbb42138513031a 0x98a008c64f0cb6 0x5ee109821502a6) (w 0x117411681e90bd9 0x7a61fb83ff0556 0x7a4116c5050cad 0x13241db82ed0286)) (q (w 0x8b432f41438022 0x50c039875b03d3 0x8c0f4432385da 0x231c19189551326) (w 0x44264814300e6 0x2202008c64f05da 0x248a011c37f0c1a 0x852039c4b703ba))) (q (q (w 0x13120a1c213103e 0x55c40c85c10572 0x2fc2c0860d0bfa 0x65c102898104ae) (w 0x65e1fc84010a2a 0x101a0f4c07f0cb9 0xab40834323867e 0xace12f82b2820f)) (q (w 0x1e616782d700f1 0x852167c01b0571 0xd7e15c82cf0166 0x228a156c2ad0b49) (w 0x95c0fd4361896e 0xdc641f818683f7 0x1842192c41f0649 0xecc29384fb056a)))) (q (q (q (w 0x2dc3ac80b7075e 0xf4c379806686f3 0x23b4423822280cf 0x10e1e9853b0086) (w 0x59a111c2e713a5 0x120c0d9832b00d2 0x5b40da818680d3 0x5be0b7846682cf)) (q (w 0x195a0d9c7cf0cd9 0x1f3c33741f983f2 0x6cc362432b8d8e 0xb7c02282648367) (w 0xaf406a827c84cb 0x1b6c44c80b30442 0x9f62d185b11006 0x263c36d88030049))) (q (q (w 0x5d423d846e86f7 0x1bc426d85288703 0x6bc08343838a2a 0x43c3f38969042e) (w 0x5d43ee410784b6 0xe1628d85ce835f 0x18e0358063001d 0x17ca035c9c30589)) (q (w 0xcc43d42c583da 0xe2e0d489b48713 0x4d41c6c1f10bcd 0x2b445c836b0fc6) (w 0x1c8c17485cf122e 0x164c0cd80250b2a 0xe3e3e0858f0b22 0x113c37581f109ad))))) (q (q (q (q (w 0x165c1b982e10ff2 0x1a821c9c54d0b8e 0xea64e683978452 0x84400b8393018d) (w 0xe92063c213015a 0x15e422284fd1212 0x242442743a582c6 0x113426b84fd03e2)) (q (w 0xc437582a9089e 0x31c02387e30606 0x5c05683a50f82 0x81437182110426) (w 0x31e1b9838f0a3a 0xea40e7840104f9 0x147444a80c712ba 0xdcc1188373071e))) (q (q (w 0x19641c08656818f 0x73c2488452839f 0x12c404a821109f2 0x2561b980c71312) (w 0x6e027801b0fc5 0x166409a838d05c1 0x15fc2bd87550b8a 0x12dc1b981630af2)) (q (w 0x31e10a801b096a 0x3f43f1809f1019 0x7c440e82e0839f 0x173c2e9859d0b92) (w 0x73c07b80a11206 0xdcc1c98755026a 0x6c25a84b70f82 0xac181401b842a)))) (q (q (q (w 0x6c06340a1808e 0x8f411f82410e46 0x2c41d4899d0a3a 0x12dc1b980a1012a) (w 0x31e01286da8037 0x1f0425b801b04ae 0x6e1b980950162 0xdcc05882311339)) (q (w 0x93c01240f78272 0x4e407b85150e1a 0x2c43e0801b01ef 0x45a00dc373012a) (w 0x12dc04a83730162 0x1c8c14086f6839f 0x95c0fd80251172 0x12dc25a81cf0a2a))) (q (q (w 0xdcc04a80b10f82 0x2c407b801b015a 0x196c1b987c1012a 0x2563b8865a8037) (w 0x11c181401b8036 0x14743d340b185ae 0x12cc4c48193071e 0x9443740f786e6)) (q (w 0x262407b8139133a 0xdcc25987c10326 0x6e00d80950cb6 0x163c45c892b01fd) (w 0x94c0ef80b3015a 0x17e439b80cf01b2 0x6c32a409584ee 0x44328401b8c5a)))))) (q (q (q (q (q (w 0xbd4283801183d2 0x36632f89cd0ca6 0x940e583170401 0x1f8c4ae86db07f2) (w 0xdcc41b807311b2 0x271c28a80590502 0x6c06c818d0e9e 0x1e341a940738cb6)) (q (w 0x6e00d8073026e 0x146c15a892b092d 0x14dc39285df096a 0x1952039c1130a72) (w 0xe240c2401b8036 0x164410785c10aaa 0x25ba06cc4e70a56 0x62a07bc1dd12fe))) (q (q (w 0x15d409d834704b6 0x1e6c15e80730b1a 0x3dc1408797016e 0x18b20c5c0590a2a) (w 0x25404b401b8036 0x19341d384270a0e 0x3432f418d8452 0x9841e541cb8c9a)) (q (w 0x109c2838096839f 0x4a400d81df874e 0x6c0c6801b0396 0xd8c1b682fc831b) (w 0x8f6114864c8463 0x15f422285e90645 0x258419781630af2 0x270c1cf856f0762)))) (q (q (q (w 0xab405087f9040e 0x13c1184163816e 0x33c4ec8163008e 0x194405b80fb0202) (w 0x63400d8427047a 0x58e0e5801a819f 0x257c1d8828d0dc1 0xaac11641cb816e)) (q (w 0x58c32f86510396 0x1932067c18d019e 0x63600d8163801a 0xf2a0e5c00d0d2d) (w 0x5fc37e42318596 0x19443cd8083005e 0x7ac4a881530f46 0x197c067818d0a0e))) (q (q (w 0x33e20d8646805f 0x79c0c6c7cf0c8d 0x1c120f3c2290c9a 0x145443e874d099a) (w 0x79e0f38652847f 0x906017823f0479 0x2844e384a50685 0xddc3d282ad049e)) (q (w 0x2dc15e85150f2e 0xf941c3843a8143 0x5a41c1830f0c42 0x150c0f682711002) (w 0x4a409986db106a 0x1e5c11e828904b6 0x147c21385130a2a 0x7a400d802f03ce))))) (q (q (q (q (w 0x1d8a0f3c241024a 0x8c61da82a70462 0x8c420681190cb1 0x24b408cc3cf134a) (w 0x1d7c07f80ab019a 0xb2c1e2423180b2 0x142c3b182c90d9a 0x3641fa83b5054e)) (q (w 0x88407e80ab015a 0x1640f482f50a26 0x1cc0c64241874e 0x145407b87970482) (w 0xf3c091823100b2 0x90601781e70036 0x109c32880a10315 0x83419f40a18036))) (q (q (w 0x21ec0198405030a 0x16f42e8854f0bd2 0x2b402c858f0b22 0x164140879701b2) (w 0x9040504033815a 0x79c017801b0462 0x1ed41ab402f8ca6 0x161445c8171040e)) (q (w 0x4e42c7899d0af6 0x3ec2568047009e 0x1c52050c4b30202 0xe2c05041718072) (w 0x77c32880b7095a 0x12cc0f4842702e2 0x11c02785f08143 0x9ac10b418b8202)))) (q (q (q (w 0x1e408041df9126 0x13c428d846105f6 0x12cc0c9824d06da 0x82c05b818a80f3) (w 0x254259872d0ca2 0x24b40ef407980f2 0x1e404ac38b0e5a 0xbc00d84b30142)) (q (w 0x28619886b880f3 0x79e37186ef042d 0x13d410280250a69 0x836259820b0426) (w 0x536230814d08c5 0x13c4109828d0dd1 0x8344bc814d09f2 0x7a421381710966))) (q (q (w 0x8c64258096841b 0x254213820d016e 0x1e4017801b0966 0x13e4102814c812b) (w 0x872106c20b0426 0x13d428d82130b9e 0x64c126836306da 0x876259820d0332)) (q (w 0x77a0e5c1cb0d85 0x12cc10e81df8716 0x90639680a0843b 0x254094821d016e) (w 0x2214017801b00f2 0xb5c0b74079805e 0x1d7c05b89ca812b 0x87610585f282df)))))))) (q (q (q (q (q (q (q (w 0x8720efc4b303bd 0x109c0b884b3012a 0x2332127c1e903be 0x7ac45d87bd06da) (w 0x17fc06f89c3049e 0x4e42c885930aae 0x16407e81df0be6 0x109c0b884b3012a)) (q (w 0x141c050413983d2 0x25e44b18950849f 0x25c2aa824f03d6 0x4e405b80b3015a) (w 0x12cc04a842702e2 0x1e6c120409583d2 0x5bc04a812900e6 0x221403c802f0036))) (q (q (w 0x1ce0a8802f805e 0x1e62c289a70a9d 0x1fb445c84cb0609 0x17a42c782cf080a) (w 0x1c4d481ed0b82 0x123424a81e904b6 0x84c10b82070926 0x8f412d810f0486)) (q (w 0x1e8a04ac2bd084e 0x163c1f5813b1322 0x71c20540978aee 0x163c1f580970f46) (w 0x3f406880d500f2 0x1643af82b31356 0x1e615e8427012a 0x21bc05186b70049)))) (q (q (q (w 0x1e41698095857a 0x84c27c87c4812f 0x1e43ef809704b6 0x1e6017801b00e6) (w 0x8042e982d50601 0xdec06b8266812f 0x34628a87970776 0x7a40038281012d)) (q (w 0x163c2498244812f 0x11c45c82670ba6 0x25a09cc5150f2e 0x34409c8281044e) (w 0x7a41a68515000e 0x8142eb833e81a3 0x36404b80330d12 0xd3405680b3000e))) (q (q (w 0x16414080f70f2e 0x2752019c1e90a2a 0x2cc068803305ca 0x1a243784033815a) (w 0x96c4d4823f106a 0x6c21385150066 0x6e017807900e6 0x25ac03a8315012d)) (q (w 0x1c28a834d0f76 0x21ea019c1e905a6 0xcc00d4097912e 0x1e405980ad00e6) (w 0x3d404b401b805e 0x6e00d865a805f 0x1b6a019c0b701d5 0x1a242fe40738226))))) (q (q (q (q (w 0x1e64c080bf0666 0x1e406380510b1d 0x2b4059805901b2 0x1d0a028c8030a2a) (w 0x16411c805105ca 0x3f2028c0ad0166 0x742039c10100e6 0x2dc0834097836a)) (q (w 0x1bdc35b870c81a3 0x25ac03a80a30f6e 0x36615e82d3046a 0x13ec273852d0641) (w 0xc7405989b7125e 0x8d44b5807501b2 0x18b203ac8f305a6 0x1ff437b401b8036))) (q (q (w 0xaf438284b506c2 0x15409a810081d7 0x3fc161830080ab 0x1cb4176865481eb) (w 0x70c32b40f785ea 0xf8c282853b0ca2 0x6c1258175036e 0x3dc32c872d0cbe)) (q (w 0x7e207bc1510ca6 0x197c07b85070a0a 0x41e110874281ef 0xfe438881cd0df5) (w 0x23644f587050db6 0x1cca089c5151166 0x12f209cc25f0936 0x52411e413b8c0a)))) (q (q (q (w 0x9b4291866a82df 0x8a434c86db04ee 0x5bc36386bb02ea 0x1604063417181ee) (w 0x8e40ac807b0387 0x1ce40c3407b80b2 0x65a0e8c5150f5e 0x52406384e70682)) (q (w 0x1640e882390226 0x95c37181d48227 0x8e403d80c70d8a 0x1324089805903a2) (w 0x5c40898654832f 0x5c607b801b0992 0x81c10f88b913f9 0x75605182130b1e))) (q (q (w 0xb2c4b983370b1d 0x142c15382d90cda 0x75405580ad076a 0x5d436d826d04e2) (w 0xcac3e783cf0496 0x22d40f684270a2a 0x75612d86f107ea 0x1942068c51501a1)) (q (w 0x75626480d103aa 0x22e44e2802b0601 0x163c4408207089e 0x7b40518213042e) (w 0x1bc428a887d0666 0xc6c2a541f984b6 0x25cc2c985eb080a 0x1b6c138850b0d7a)))))) (q (q (q (q (q (w 0xccc06881d50d5e 0x96c43e86f103da 0x145400d84c9047a 0x7560b8842701ee) (w 0x17dc222809b09f9 0x81415e84e7017e 0x8e428a807b018e 0x1f203dc05903a2)) (q (w 0x4642a080cd13be 0x2ac13480590c9a 0x1324329807b00e6 0x1640b880f70036) (w 0xa3c0cf407b83aa 0xccc1388881126a 0x96c43e86db0de2 0x16411c81d100f6))) (q (q (w 0x145400d84c903aa 0x354083407b81ee 0x26e15e80c680fb 0x1f40cb40cd8146) (w 0x14406641078992 0x1640e8800700fa 0x8f4083842703d2 0x6c264807b01ee)) (q (w 0x1f615e81f880a3 0x26344b9850b0d89 0x1b6c0a486890d62 0x21f412d86f10666) (w 0x34403e81078a2a 0x6e41c141198992 0x80c07984fb0776 0x7e4344898d04fe)))) (q (q (q (w 0x1bc419986db04e2 0x5c628a887d04b6 0x13240688119084e 0x44c003817081a3) (w 0x132403d805101a2 0x14607b81e90036 0x1ee25d827b0e19 0x110c3da85311295)) (q (w 0x15ec2cb86dd03e6 0x3462c7858d1242 0x3de0da82751295 0x94c103809f01a1) (w 0x26c4098818b0ff2 0x13c02389d901f6 0x13e07b81370202 0x43b9833910ad))) (q (q (w 0x15ec45c80fd01be 0x237c053823081a3 0xc00282070dba 0x155c2bd858501a2) (w 0x8f402885910b1e 0x29e01c8538800b 0x132402780d18976 0x7a411e80510036)) (q (w 0x6c264804f000a 0x16028823d029e 0x25e09480971285 0xb8c32f841b13b5) (w 0x19441d783f51186 0x8f400d8655031a 0x2764329821309f6 0x13c04b800504b2))))) (q (q (q (q (w 0x6c2648051047a 0x1d742e082b8800b 0x9c44c6836b01ea 0x2dc4fc89dd0376) (w 0x3dc09b80ad0166 0x2d443d404f8262 0x17042aa88b905ae 0x94c44e80978b1e)) (q (w 0x2b405980b7009e 0x10ba027c0f7026e 0x208c2c188c905f6 0xcec07f4047808e) (w 0x69c10884f9008e 0x4c4027825913f2 0x11e09b80ad0166 0x1554027c2d710f5))) (q (q (w 0x6ec3ae81138b82 0xa6401c8271131a 0x20842c64119852a 0x5c614981f30b2e) (w 0x21ec154830b06f9 0x155416b80b10602 0x5c2058c5c10bba 0x2c44c68293036a)) (q (w 0x7a408c813301f2 0x5c605680b3016e 0xa5a04bc0970b21 0x7a404b81b50072) (w 0x227425d85388317 0x4cc07c828d0162 0x2dc0b882530316 0x2c602380ad0166)))) (q (q (q (w 0x19420b8c2530315 0x194c32a818b831a 0x2dc0588259116a 0x14411e8005008e) (w 0x9a2002c01b0992 0x5243298655031a 0x1403e825b116a 0x1600d84c9047a)) (q (w 0x251c27d81c70285 0xb4c06c83b90f72 0x1b9425c8070808f 0x25ac47989f312b6) (w 0x1c403a809280e3 0x11e0f48007008e 0x46203ec0d902a1 0x1f52049c1e902e2))) (q (q (w 0x84442e84fb005e 0x9644388299034e 0x1d405988f30126 0x7a4169800700e2) (w 0xbc07986e4805f 0x14264804700fa 0x2672002c0510036 0x824109402f9126)) (q (w 0x12442b883f09f2 0x1c608b85f2808f 0x224c4a84047808e 0x26c023407582a6) (w 0x1d7c02a812b026e 0x1640b3807501fa 0x1d416b8070808f 0xd7202ac05902ce))))))) (q (q (q (q (q (q (w 0x15414887a308be 0x1d43af82d70be6 0x215a02ac05902ce 0x1c62f9821309f2) (w 0x3f403a8167022e 0x16a42b7407d80b2 0x158c2a7887b06fa 0x17042ee85e90092)) (q (w 0x53c44e82910b1e 0x1d8c194807d1362 0x3743af80550ea2 0x1d40b38071008e) (w 0x31a023c05901fa 0x11c12d825700e6 0x16407e816700e2 0x14400d84c900ea))) (q (q (w 0x1ecc0fa4047800a 0xdd402480b506be 0x177c21787f901ea 0x1e0404b836b040a) (w 0xdc202ac05902ce 0x117c29940718fd2 0x165c0fa818700eb 0x1c428e82d71046)) (q (w 0x16405980ad02ce 0x167c0fa804880fb 0x21ec2dc85c30a92 0x81403e82090c1a) (w 0x2dc02a813500e2 0x1640b380ad0166 0x16443c381128093 0x2cc05b80590fd2)))) (q (q (q (w 0x177c0434055815a 0x1542648049016e 0x13a024c05902ce 0x17dc2fe85490b82) (w 0x95c273860d017e 0x132402a82050092 0x59c05680b3016e 0x1d443d404980b2)) (q (w 0x27bc10885c309ea 0x23c40c2885d0352 0x1240a9808112a2 0x12602c80b3016e) (w 0x1540a981e112a1 0x1640b380491042 0x14028801b008e 0x27c419483348037))) (q (q (w 0x6c169875110b2 0x163168051000a 0x14543d787390e8d 0x18a448c86268037) (w 0x135a023c61f0c46 0x219a024c3d50626 0x3fc37b892b0a36 0x22c04483690efa)) (q (w 0xf5426884d303e2 0x16342d785970b1e 0x9e0138100809f 0x3ea028c08d0429) (w 0xa8423a4027804e 0x1c60e586ba80ab 0x84a03ac0a10d61 0x173c27a85ab04c6))))) (q (q (q (q (w 0x664174896f0e46 0x404013805c80fb 0x146c3f5405d81f6 0x194c02a864e8103) (w 0x12c402ac65902ea 0x14cc040842e810f 0x4dc04389790b26 0x1eac46782be8103)) (q (w 0x1af435486c50542 0x1bc35440898702 0x11e04480470702 0x123c02883690709) (w 0x27c26984d50dba 0x37c0f7804b040e 0x3ec2ab855f00ba 0x1cba028c0270202))) (q (q (w 0x9dc49585350026 0x15ec07d810100a2 0x16442c7808706ba 0x21b41184013829e) (w 0x4c05b80550962 0x1411e817f0102 0x7a4004864c8027 0x4c002839700a3)) (q (w 0xa8417382d880ab 0x1aac36986c10103 0xa9c4758310810f 0x543fc809f0762) (w 0x40407d80270082 0x92c2838651016e 0x16d440d408985ce 0x6bc0db83cd03fa)))) (q (q (q (w 0x1514339817501da 0x144c32782e70112 0x194c125842703d2 0x4dc09880870cb2) (w 0x39c30b40878512 0x10403780630202 0xcc3d588cf057e 0x1b0436482a107a6)) (q (w 0x227a019c6ab0daa 0x92c16c40638836 0x194c019864f05ce 0x4c00280870cb2) (w 0x2434a401380aa 0xd63d680348067 0x193a009c1510025 0xa142914055800a))) (q (q (w 0x21e0b1865480df 0x84c09b8061008d 0xedc32c89d9011e 0x19a2023c25903ca) (w 0x11c05b817500de 0x141c11e8259116a 0x140098659034a 0x4c04086ac8027)) (q (w 0x197c0e980050cb2 0x11e21089d08027 0x13d410288950b35 0x24a44998061842e) (w 0x11c02b865702b2 0x191c07682830282 0x132432886150692 0x1400482691086)))))) (q (q (q (q (q (w 0x141c043864d03d2 0x4a40ec8826808f 0x11c144817c80af 0x4c289865900aa) (w 0x1344ac404783d2 0x78c0c481730212 0x1a6a02ac153032a 0x6c42db806f8012)) (q (w 0xcc05b8505042e 0x7a44e1850700aa 0x141c496405582a6 0x4c00280550ace) (w 0x4e0e9865f008e 0x2dc10a80610289 0x4e009865e808f 0x15609b88fd053d))) (q (q (w 0x832030c0090cc9 0xb72040c4b303be 0x1f42fa86b70056 0x2040c9836f06ca) (w 0x4c002826903be 0x1be282806e80fb 0x1f4028408783d2 0x1464e68507000a)) (q (w 0x7740c9836f0689 0x1e9a03ec4b30416 0x55c03e821309ea 0x2dc0ef804702b2) (w 0x11e00980511096 0x85c15882050175 0x5643a089290b6e 0x11c01980b7010e)))) (q (q (q (w 0x4c028850703d2 0x21e41394033800a 0x12c10386dd0886 0x15ec2c2805d01be) (w 0x163c2af85570b96 0x3ec08080270b22 0x9a409b814f13b2 0x141c09883b701ee)) (q (w 0x74c00280130066 0x1ac0ac822c808f 0x11c0198013026e 0x1a4c00686a68067) (w 0x1dd2023c115001b 0x14605b82f300b6 0x77c02783290c35 0x1a62027c0b70966))) (q (q (w 0x2403085e100c6 0x1fea004c00d0cb6 0x13c428d88770652 0x6d416881931366) (w 0x7a405b81df009e 0xc1c04f82fe809f 0x15e42be85490b82 0x202a028c0b700a2)) (q (w 0xcfc28e87b7014e 0x84c2dd84fd02be 0x81c04f89c30ade 0x16e22181e9016e) (w 0x9cc25c85a900ed 0x15342c385e50b8e 0x14402d85550a9e 0x3ec0808027002a))))) (q (q (q (q (w 0x29c0404015816e 0x1460f480090966 0x664168804f0f39 0x7a405b80870102) (w 0xac01487d8809f 0xe543124029816e 0x8ec0fb804309da 0x251410582cd0962)) (q (w 0x196c2f0813f06a2 0x344221800d0102 0x49c02780b90052 0xedc00a812500a2) (w 0x7a40238075016e 0x1c4003824e801b 0x7a40068015833a 0x6ac18c82b6801b))) (q (q (w 0x10e2c880250b82 0x13e0b6899705a1 0x16b4028c35b02f5 0xec419782b70b86) (w 0xbcc3fc809f0ade 0x169c028405b816e 0x2614179805b1056 0x9e05b80fb004e)) (q (w 0x402681670439 0x257a028c1df0966 0x13a021c20b0086 0x1b8c021404f8966) (w 0x77c028804f0416 0x49405b80090966 0x340238075004e 0x260f48015076e)))) (q (q (q (w 0x59c0c48205005d 0x1340ab82b5055e 0x170417b4027816e 0x26742c8873512be) (w 0xbcc3ba402f816e 0x42a021c0b711e2 0xe625d816d0072 0x9e429a84b300dd)) (q (w 0x10c0a9802f0a3a 0x1d401380390012 0x340f48015008e 0x85c10282cc8013) (w 0x2dc00481591252 0xe400a804700ea 0x7ca004c1e9001a 0x12c13b89430576))) (q (q (w 0xc07d810101be 0x12e416e400d8002 0x13e400ac14d1192 0x3409480df05e2) (w 0x155c00180011242 0x165c2c185910b96 0x1192001c14f0b1a 0x3601588570d4a)) (q (w 0x1b7427c82070aaa 0x16440cd85790006 0x157407e4003829e 0x81c0ae800d0ff2) (w 0x4cc109821709f2 0x224c4ec82591286 0x172c00a40038006 0x362c685830b22))))))))) (q (q (q (q (q (q (q (w 0x5625d82750a71 0x110c014808f0019 0x2dc00a80830006 0x240f4884b000e) (w 0xe00280130066 0x5e4006c01d0ca1 0xcb402440158caa 0x7ac25987bd09aa)) (q (w 0x6fc2828218804f 0x196c29d81ff07c6 0x17741db864f004e 0x159c02b86550b22) (w 0x5405b89050106 0x9e0f480090072 0x25d401489c30aa9 0x164401381590886))) (q (q (w 0x5405b80830ace 0x74c0f480090072 0x1400980330006 0x265c29940038cbe) (w 0xbba004c4bb02da 0x238c4744013857a 0x5bc0014015938e 0x7ec1fc86f0804f)) (q (w 0x2cc4f7854f063a 0x23f436d89eb0026 0x2594401814901de 0xe62014c51513e6) (w 0x1bb4178402b8802 0x1a9c0058692805f 0xe600e86528067 0x2c34b801d0d29)))) (q (q (q (w 0xee406b82de8087 0x11e18d83a10776 0x101405b82af03cd 0x124c2e585e9008e) (w 0x1fc439989a90f2e 0x96c28a81ed0de2 0x1a241514049910a 0x145445b86570db6)) (q (w 0x1bc4399833307ea 0x1944025c0ab04b6 0x13e32781e9000e 0x17342f580470809) (w 0x13c0a780a30b26 0x1ccc19981ed000e 0x13e0f4825b0de2 0x152a028c0b7020d))) (q (q (w 0x28c10984fb1392 0x13c12d851500a2 0xc013823d0092 0x9fc4c6404f800a) (w 0x1a241dd86db01e6 0x1ccc19982350706 0x7a4003825b0de2 0x5844f985f080a3)) (q (w 0x53c05182171102 0x1bc439983330382 0x13c024805104b6 0xc11e8027000a) (w 0x13e01c86508093 0x143278049016e 0x79a028c0270caa 0x1f9c10b844f03da))))) (q (q (q (q (w 0x96c15780a3021e 0x16c027864e80b7 0x8f402880050092 0x9e01386550006) (w 0xe600280390c9d 0x56413788010949 0x28c0a7821703da 0x96c05b82430806)) (q (w 0xd2028c6510093 0x744012403585ce 0x56427086db008a 0xaf405182170426) (w 0x2c06d4025816e 0x16e001800503d2 0xb2c17380950cb1 0xf4c20d80ed078e))) (q (q (w 0x19b401a866e80bb 0x221426483d300ba 0xbac012805b054a 0xe432880b700a2) (w 0x7a40028003004e 0x21944b385b6804b 0x123412385b90f96 0x934359819b02b2)) (q (w 0x1ad401a87970bbe 0x145402184c9110a 0x7a402882eb07a6 0x271c25c8466806b) (w 0x1ec08f8343094a 0x13402288530d3a 0x28c1e980730082 0x2c1c880b7057a)))) (q (q (q (w 0xc1a021c1e90cb6 0x3ac02680450806 0x16e12680730b22 0x2dc05182bd0086) (w 0x1441758025006a 0x14540f48027000a 0x1c12012c0390006 0xcc01ac0c7096e)) (q (w 0x16c0f482bd0146 0x12405182bd0066 0xe401286a3016e 0x9c0f48005084e) (w 0x1952012c0030a2a 0x28c01a40338292 0x4e40e14035857a 0x10e0ac80398036))) (q (q (w 0x195c0ac801b0385 0x6c09c86568037 0x34a00dc0330a16 0x10041fc85db00a6) (w 0xc2446c87111166 0x6e00d86550067 0x2dc0ac81910b6d 0xffc05183788093)) (q (w 0x5240218651016e 0x144134803480a3 0x9c00d86550292 0xd60128003000a) (w 0x12c43db89190d8d 0x1461fd84030e0a 0x55c1ce890d0e79 0xebc1d983790926)))))) (q (q (q (q (q (w 0x1b140288749028a 0x2dc02480a3057a 0xcc00d86bb0d62 0x940138005006a) (w 0x6e002864f0006 0x960ac814b0071 0x1a6a01ac25b0589 0x9ba005c50b0016)) (q (w 0x7b4199804b0146 0x2c12d86f110fa 0x7a42138515004a 0x48c065400b87b6) (w 0x1cca005c3db0016 0x12f40e28265041e 0x155430582db1356 0x16442c989c70b96))) (q (q (w 0x9e413d86f506fe 0x244401786ed0746 0x35448986db131e 0xd2005c5150016) (w 0xe0a012c9ab0146 0x3cc27d83bb1392 0x7a2017c0850046 0x24344e44035814a)) (q (w 0x2e00580348073 0x1e41998689005d 0x96c378887d03da 0x2c327402f8a2a) (w 0x1400180270036 0x9440180cc8017 0x142c02186c4804b 0xbe05b802f0d62)))) (q (q (q (w 0x4ec37d85c9008d 0x1c14014801513d6 0x9401785151006 0x1dac3a086c4802b) (w 0x271c12e850b0ece 0x9e413d86b106fe 0x244437683bf0736 0x244c36d8033131e)) (q (w 0x5628a801501aa 0xefc17c84cd1359 0x3cc07c89810776 0x1b6c00980c711fa) (w 0xf4401870500aa 0xe428a87970caa 0xc2432a4013802a 0x6c00580150026))) (q (q (w 0x18b40138003000a 0x1607680668007 0xc92005c7170005 0x4e1ec80e303b6) (w 0xd2a00ac1310c99 0x23141f883df0152 0x18aa00dc98b0846 0x17bc3cc86270296)) (q (w 0x31400d8507061a 0xf2c005850b1072 0x6e00180e51156 0xea012c1310c8d) (w 0xf2c4c580370236 0x32a013c0e5063e 0x9401380ab1252 0xf2c005895306aa))))) (q (q (q (q (w 0x6c00180e51156 0x17bc2fc8646804b 0x7c2838105024a 0xc26188c5058e) (w 0x44446b8002803f 0x7ac1a786ce804f 0x6140c3815903ae 0x87c0b5846908d6)) (q (w 0x30c05481a3023a 0xc07282870016 0x3c09e86148053 0x9c08280410052) (w 0x142c2a285ef0f32 0x31400f841f0a0e 0x144c00d80250f8e 0xf2c4c581e90016))) (q (q (w 0x193400180e51156 0x5600a86468037 0x10bc2e783670c29 0x27dc0428651100e) (w 0xc9c00580e5115a 0x273a00fc0030026 0x196c2ff8069093e 0x1964004822f0b26)) (q (w 0xf2c16586510eb6 0x53c193800301ca 0x7c055800b0ace 0x6c00180150026) (w 0x2438180028013 0x195400d80110c9a 0xf441ec80108013 0x2632a80090006)))) (q (q (q (w 0x4610984f50f29 0x4e32387db0cbd 0x1eb416587610459 0x19402f864f001e) (w 0x41403686510082 0xc1eb80e50a0e 0x38438a8658801f 0x24406080210cb6)) (q (w 0x7437980670192 0xc1eb886b070e 0x6e28380c8802b 0x314328845d0459) (w 0x39400a864f0036 0x51c30a800f0156 0x2c0018277025a 0x6e0818002802b))) (q (q (w 0x6c00a82510021 0x51c30a800f0156 0x4c0058277025a 0x3e32380090006) (w 0x3c20d818f0005 0xc115864d0012 0x1c6401540098ca6 0x1bb41dc89c90062)) (q (w 0x71401184fb040e 0x1ccc4f5827107f2 0x145436d87050de2 0xc07881311006) (w 0x2432a825b0016 0x52c065400f8e5a 0x2c001800f07ba 0x8ac001400b8e5a))))))) (q (q (q (q (q (q (w 0x1c328800b0c9a 0x894001c1e90012 0xb02005c62d0013 0xc14e400f8006) (w 0x4e00186868023 0x1bea00ac003102d 0xac1fc85891052 0x27ac21688611006)) (q (w 0x6e3aa85150e0a 0x5c12481c90ec5 0x161405e80010032 0x3fc2c780990ad2) (w 0x1d7c4f181d90302 0x60018059007e 0x5e00186870c99 0x154a00cc0030535))) (q (q (w 0xc3f9401f8006 0x8e001802c8043 0x552012c00302c9 0xc01f40278006) (w 0xe001812e8053 0x60c0d682710041 0xae136852302d6 0x8e0058023001d)) (q (w 0x22d400082090041 0x1644b8802903b2 0xb600886568043 0x15a011c0110045) (w 0xec2017c2770342 0x3ec1cf809d101a 0x60c022877b0a9e 0x8c32a4031830e)))) (q (q (q (w 0x176a019c1510047 0x10bc00d812107f2 0x4dc4f5856511ca 0xd6432685150046) (w 0x278c074401b8066 0xa428a89eb1006 0x4c019801b0c9a 0x4438b863e8037)) (q (w 0x1bdc4b9864c806b 0x1fc4321820913d6 0x225436d8705039a 0xd401bc48d0a2a) (w 0xcf201ac0330036 0x27ac37b85b3120e 0x7343f886430412 0x145444a86db0e0a))) (q (q (w 0xee0168039891a 0xcc00d8023006a 0x44004863e806b 0xc34d4009806e) (w 0xd400480390022 0xe019801b0046 0x2600888fb0da1 0x6c011803b0cc5)) (q (w 0x18e201ac72d0006 0x9c14485d5021a 0xe400440278022 0xc01a8033004e) (w 0x195403f80230036 0x13f41d086008007 0x155400f815b0c06 0x6e410802e8013))))) (q (q (q (q (w 0xb9c23e8223039d 0x6435c401f87a6 0x6a00cc003003a 0x14323401b8252) (w 0x197c06783d3046e 0xc00c800f0036 0x1ab400d8020800b 0x1a8a00cc02d0016)) (q (w 0x64283801b0042 0x3c016800b000a 0xaac05780f48033 0x216c32780590ebe) (w 0x3c00c818b0052 0xb40058003000a 0x360068002800b 0x210413a82330ded))) (q (q (w 0x25cc33386db0556 0xc1a00cc8550a2a 0x215405a832107f6 0x133a00ec66f0037) (w 0x106c07683c70036 0x216c2c8801f003a 0x34014818103b2 0x25cc00182f507a6)) (q (w 0x4351400d8a2a 0x1f6c00186470f9e 0x2094327401b8016 0xc414581690e22) (w 0x1b6c136852302d6 0x216c2c8858f0032 0x2154014818103b2 0x1f6c007800d0036)))) (q (q (q (w 0x1454016800b12e6 0x194c009864d000a 0x360a880058cb6 0x110c11a88fd0011) (w 0x163c0028515005a 0x5408040098b22 0x23f437e854f009a 0x1c2c780090027)) (q (w 0x163a002c0051236 0x12004c91b0026 0x25cc01481d90302 0x34005802d0a2a) (w 0x1fc32e8017001e 0xa5c0158646800b 0x7ac45781d90f42 0xa40058005001e))) (q (q (w 0x1164252804e801b 0xb42468247112a 0x1400181810ea6 0x4e00685150052) (w 0x6f442d802512a1 0x109c0d986b30d52 0xe00880050006 0xc10d80010c9d)) (q (w 0x5dc12a81d90026 0x7ac4a188010532 0xa40058005001e 0x600b8653001a) (w 0x24005400382a2 0xa6412a81d9110a 0xa400781eb02ee 0xc0008007000a)))))) (w 0x3f865d002e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h27 h28 h44 h47 h52 h58 h59 h63 h64 h78 h92 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u91 := (R (R (R Z3945 u14 14) u27 27) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2695527 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1223,Z2343,Z3818⟩,⟨Z335,(R u91 Z1584 91),Z2683,Z4026⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u122 (R u121 Z2974 121) 122),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z1001,Z2043,Z3498,Z1001⟩⟩,⟨⟨(R u65 Z66 65),(R u92 (R u91 Z1421 91) 92),Z2426,Z3907⟩,⟨(R Z429 u137 137),(R u92 Z1649 92),(R Z2778 u53 53),Z4077⟩,⟨Z775,(R u101 Z1891 101),Z3166,Z775⟩,⟨(R u85 Z1066 85),(R u57 Z2076 57),Z3557,(R u85 Z1066 85)⟩⟩,⟨⟨Z141,(R u21 Z1455 21),Z2487,Z3933⟩,⟨Z495,Z1752,Z2839,Z4129⟩,⟨Z811,Z1958,Z3310,Z811⟩,⟨(R u21 Z1130 21),Z2205,Z3639,(R u21 Z1130 21)⟩⟩,⟨⟨Z174,(R Z1521 u14 14),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3963⟩,⟨Z542,(R Z1791 u33 33),Z2897,Z542⟩,⟨Z903,Z2016,Z3359,Z903⟩,⟨Z1193,Z2267,Z3742,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R Z1256 u17 17) u27 27),Z2356,Z3824⟩,⟨Z372,Z1606,Z2699,Z4038⟩,⟨Z660,Z1851,(R u122 (R u121 Z2979 121) 122),Z660⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2048,Z3506,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z91 1),(R u92 (R u91 Z1425 91) 92),Z2450,Z3911⟩,⟨(R (R Z455 u89 89) u105 105),Z1724,Z2794,Z4106⟩,⟨Z783,(R u37 Z1906 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z783⟩,⟨(R u21 Z1078 21),Z2124,Z3602,(R u21 Z1078 21)⟩⟩,⟨⟨Z151,(R u21 Z1464 21),Z2547,(R (R Z3943 u14 14) u78 78)⟩,⟨(R Z510 u78 78),(R Z1763 u97 97),Z2859,Z4137⟩,⟨Z822,(R u37 Z1971 37),Z3317,Z822⟩,⟨(R u21 Z1141 21),(R (R Z2219 u105 105) u123 123),Z3645,(R u21 Z1141 21)⟩⟩,⟨⟨Z182,Z1541,Z2630,Z3970⟩,⟨(R u91 Z554 91),Z1800,Z2908,(R u91 Z554 91)⟩,⟨(R Z931 u81 81),Z2021,Z3415,(R Z931 u81 81)⟩,⟨Z1199,(R u37 Z2284 37),Z3747,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2377 u78 78),Z3868⟩,⟨Z401,Z1620,Z2766,Z4048⟩,⟨Z724,Z1867,(R u122 Z2998 122),Z724⟩,⟨(R u92 Z1024 92),Z2054,Z3524,(R u92 Z1024 92)⟩⟩,⟨⟨(R u1 Z103 1),(R u92 (R u91 Z1429 91) 92),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3922⟩,⟨Z469,Z1729,Z2806,Z4115⟩,⟨Z787,(R u37 Z1911 37),(R u63 Z3226 63),Z787⟩,⟨(R u21 Z1085 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3610,(R u21 Z1085 21)⟩⟩,⟨⟨Z157,Z1500,(R (R (R Z2562 u52 52) u58 58) u178 178),(R (R Z3950 u14 14) u78 78)⟩,⟨Z516,Z1772,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4145⟩,⟨Z883,(R u101 Z1986 101),Z3322,Z883⟩,⟨(R u85 Z1158 85),Z2253,Z3663,(R u85 Z1158 85)⟩⟩,⟨⟨Z192,(R u63 Z1557 63),(R Z2643 u113 113),Z3977⟩,⟨Z565,(R Z1814 u97 97),(R u57 Z2923 57),Z565⟩,⟨(R (R Z957 u17 17) u27 27),Z2026,Z3428,(R (R Z957 u17 17) u27 27)⟩,⟨Z1203,(R u101 Z2317 101),Z3769,Z1203⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u92 (R u91 Z1372 91) 92),Z2413,Z3900⟩,⟨(R u1 Z408 1),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2770,Z4070⟩,⟨Z754,(R u37 Z1873 37),(R u57 Z3112 57),Z754⟩,⟨(R u21 Z1050 21),Z2060,Z3547,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u92 Z1446 92),Z2483,Z3929⟩,⟨Z479,(R Z1737 u33 33),(R u63 Z2823 63),Z4122⟩,⟨Z797,(R u101 Z1939 101),(R (R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64) u191 191),Z797⟩,⟨(R u85 Z1111 85),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3632,(R u85 Z1111 85)⟩⟩,⟨⟨Z161,Z1511,(R Z2590 u113 113),(R (R Z3954 u14 14) u78 78)⟩,⟨Z525,Z1782,Z2886,Z525⟩,⟨Z898,(R u101 Z1997 101),Z3327,Z898⟩,⟨Z1187,Z2258,Z3670,Z1187⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R u63 Z1569 63),Z2676,Z4022⟩,⟨Z576,Z1822,(R u57 Z2927 57),Z576⟩,⟨(R u91 Z982 91),Z2033,Z3488,(R u91 Z982 91)⟩,⟨Z1216,Z2332,Z3811,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1228,Z2346,Z3820⟩,⟨(R Z347 u69 69),(R u91 Z1585 91),Z2685,Z4027⟩,⟨(R u92 Z605 92),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u122 (R u121 Z2975 121) 122),(R u92 Z605 92)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2044,Z3500,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z87,(R u92 (R u91 Z1422 91) 92),(R Z2432 u127 127),Z3908⟩,⟨(R u65 Z434 65),(R u92 Z1651 92),Z2790,Z4103⟩,⟨Z776,(R u101 Z1895 101),Z3168,Z776⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 Z2080 57),Z3560,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z146,(R u21 Z1456 21),(R u57 Z2490 57),Z3936⟩,⟨Z500,Z1753,(R (R Z2853 u117 117) u127 127),Z4131⟩,⟨Z812,(R u37 Z1959 37),(R Z3312 u127 127),Z812⟩,⟨(R u21 Z1131 21),Z2214,Z3641,(R u21 Z1131 21)⟩⟩,⟨⟨Z177,(R Z1524 u14 14),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3964⟩,⟨Z545,Z1796,Z2903,Z545⟩,⟨(R Z906 u17 17),Z2017,Z3372,(R Z906 u17 17)⟩,⟨Z1195,Z2272,Z3743,Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1288,Z2358,Z3825⟩,⟨Z373,Z1608,Z2753,Z4041⟩,⟨Z663,Z1854,(R u122 (R u121 Z2980 121) 122),Z663⟩,⟨(R u92 Z1017 92),Z2049,Z3517,(R u92 Z1017 92)⟩⟩,⟨⟨(R u1 Z92 1),(R u92 (R u91 Z1426 91) 92),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3916⟩,⟨Z459,Z1726,Z2795,Z4110⟩,⟨Z784,(R u37 Z1907 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z784⟩,⟨(R u21 Z1080 21),Z2135,Z3603,(R u21 Z1080 21)⟩⟩,⟨⟨Z152,(R u85 Z1481 85),Z2548,(R (R Z3944 u14 14) u78 78)⟩,⟨(R Z511 u78 78),Z1765,Z2862,Z4139⟩,⟨Z823,(R u37 Z1974 37),Z3318,Z823⟩,⟨(R u21 Z1142 21),(R (R Z2220 u105 105) u123 123),Z3649,(R u21 Z1142 21)⟩⟩,⟨⟨Z183,(R Z1551 u78 78),Z2639,Z3972⟩,⟨(R u91 Z555 91),Z1801,Z2909,(R u91 Z555 91)⟩,⟨Z936,Z2022,Z3417,Z936⟩,⟨Z1200,(R (R Z2299 u47 47) u173 173),Z3749,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2380 u78 78),Z3895⟩,⟨Z402,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2767,Z4067⟩,⟨Z730,Z1868,Z3052,Z730⟩,⟨(R u92 Z1032 92),Z2055,Z3525,(R u92 Z1032 92)⟩⟩,⟨⟨(R u1 Z104 1),(R u92 (R u91 Z1430 91) 92),Z2465,Z3923⟩,⟨Z473,Z1732,(R u63 Z2811 63),Z4116⟩,⟨Z794,(R u37 Z1913 37),(R (R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64) u191 191),Z794⟩,⟨(R u85 Z1103 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3611,(R u85 Z1103 85)⟩⟩,⟨⟨Z158,Z1501,(R (R (R Z2563 u52 52) u58 58) u178 178),(R (R Z3951 u14 14) u78 78)⟩,⟨Z517,Z1773,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4150⟩,⟨Z894,(R u101 Z1987 101),Z3323,Z894⟩,⟨(R u85 Z1167 85),Z2254,Z3665,(R u85 Z1167 85)⟩⟩,⟨⟨Z193,Z1561,(R (R Z2644 u113 113) u123 123),Z3979⟩,⟨Z566,(R Z1817 u97 97),(R u57 Z2924 57),Z566⟩,⟨(R (R Z962 u17 17) u27 27),Z2028,Z3430,(R (R Z962 u17 17) u27 27)⟩,⟨Z1205,(R (R Z2325 u105 105) u125 125),Z3773,Z1205⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u92 (R u91 Z1373 91) 92),Z2415,Z3901⟩,⟨(R u1 Z415 1),(R u92 Z1637 92),Z2771,Z4071⟩,⟨Z760,(R u37 Z1879 37),(R u63 (R u57 Z3117 57) 63),Z760⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2067 57),Z3548,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z129 65),Z1447,Z2484,Z3930⟩,⟨(R Z480 u14 14),Z1749,(R u63 Z2824 63),Z4124⟩,⟨(R Z801 u14 14),(R u101 Z1940 101),Z3304,(R Z801 u14 14)⟩,⟨(R u85 Z1112 85),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3633,(R u85 Z1112 85)⟩⟩,⟨⟨Z163,Z1513,Z2594,(R (R Z3957 u14 14) u78 78)⟩,⟨Z530,Z1785,Z2888,Z530⟩,⟨Z899,(R u101 Z1998 101),Z3328,Z899⟩,⟨Z1188,Z2260,Z3690,Z1188⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R u63 Z1573 63),Z2677,Z4023⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1825,(R u57 Z2928 57),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R Z985 u81 81),Z2034,Z3491,(R Z985 u81 81)⟩,⟨Z1217,Z2335,Z3813,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z1242 57),(R Z2351 u14 14),Z3821⟩,⟨(R Z349 u69 69),(R u91 Z1591 91),Z2689,Z4032⟩,⟨Z613,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u122 (R u121 Z2977 121) 122),Z613⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2045,Z3501,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z88,(R u92 (R u91 Z1423 91) 92),(R Z2434 u127 127),Z3909⟩,⟨(R u65 Z437 65),Z1656,Z2791,Z4104⟩,⟨Z777,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3178,Z777⟩,⟨Z1076,(R Z2086 u33 33),Z3598,Z1076⟩⟩,⟨⟨Z149,(R u21 Z1458 21),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3938⟩,⟨Z505,(R Z1759 u97 97),(R (R Z2856 u117 117) u127 127),Z4133⟩,⟨Z813,(R u37 Z1961 37),(R Z3313 u127 127),Z813⟩,⟨(R u21 Z1133 21),(R (R Z2217 u105 105) u123 123),Z3642,(R u21 Z1133 21)⟩⟩,⟨⟨Z178,(R Z1525 u14 14),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3966⟩,⟨(R u91 Z548 91),Z1797,Z2906,(R u91 Z548 91)⟩,⟨(R Z908 u17 17),Z2019,Z3376,(R Z908 u17 17)⟩,⟨Z1196,Z2276,Z3745,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1296,Z2366,Z3854⟩,⟨(R Z375 u136 136),Z1609,Z2764,Z4042⟩,⟨(R (R Z665 u69 69) u78 78),Z1865,(R u122 (R u121 Z2981 121) 122),(R (R Z665 u69 69) u78 78)⟩,⟨(R u92 Z1020 92),Z2051,Z3519,(R u92 Z1020 92)⟩⟩,⟨⟨(R u1 Z99 1),(R u92 (R u91 Z1427 91) 92),(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),(R (R Z3918 u14 14) u78 78)⟩,⟨Z462,Z1727,(R Z2802 u117 117),Z4112⟩,⟨Z785,(R u37 Z1908 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z785⟩,⟨(R u21 Z1081 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3604,(R u21 Z1081 21)⟩⟩,⟨⟨Z155,(R u85 Z1487 85),Z2551,(R (R Z3946 u14 14) u78 78)⟩,⟨Z512,Z1770,Z2863,Z4141⟩,⟨(R Z824 u78 78),(R (R Z1983 u47 47) u167 167),Z3319,(R Z824 u78 78)⟩,⟨(R u21 Z1144 21),(R (R Z2222 u105 105) u123 123),Z3651,(R u21 Z1144 21)⟩⟩,⟨⟨Z185,Z1553,(R (R Z2641 u113 113) u123 123),Z3973⟩,⟨(R u91 Z557 91),Z1808,Z2910,(R u91 Z557 91)⟩,⟨Z943,Z2023,Z3422,Z943⟩,⟨Z1201,(R u101 Z2304 101),Z3756,Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2409,(R (R Z3896 u14 14) u78 78)⟩,⟨Z404,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2768,Z4068⟩,⟨Z736,Z1869,(R u63 (R u57 Z3106 57) 63),Z736⟩,⟨(R u21 Z1044 21),Z2056,Z3545,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u92 Z1432 92),Z2468,Z3925⟩,⟨Z474,(R Z1734 u33 33),(R u63 Z2814 63),Z4117⟩,⟨Z795,(R u101 Z1936 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z795⟩,⟨(R u85 Z1106 85),(R Z2165 u105 105),Z3612,(R u85 Z1106 85)⟩⟩,⟨⟨Z159,Z1504,(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R Z3952 u14 14) u78 78)⟩,⟨Z519,Z1774,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4163⟩,⟨Z896,(R u101 Z1995 101),Z3325,Z896⟩,⟨(R u85 Z1168 85),Z2255,Z3666,(R u85 Z1168 85)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u63 Z1562 63),(R Z2645 u123 123),Z4017⟩,⟨Z567,Z1818,(R u57 Z2925 57),Z567⟩,⟨(R u91 Z971 91),Z2029,Z3470,(R u91 Z971 91)⟩,⟨Z1206,Z2329,Z3774,Z1206⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u92 (R u91 Z1375 91) 92),Z2417,Z3903⟩,⟨(R u1 Z420 1),(R u92 Z1638 92),(R Z2776 u53 53),Z4072⟩,⟨Z766,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u63 (R u57 Z3118 57) 63),Z766⟩,⟨(R u85 Z1060 85),(R u57 Z2070 57),Z3550,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1449 21),Z2485,Z3931⟩,⟨(R Z484 u14 14),Z1750,(R Z2829 u53 53),Z4125⟩,⟨Z808,(R u101 Z1941 101),Z3305,Z808⟩,⟨Z1128,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3635,Z1128⟩⟩,⟨⟨Z164,Z1515,Z2606,(R (R Z3958 u14 14) u78 78)⟩,⟨(R Z533 u27 27),(R Z1787 u33 33),Z2889,(R Z533 u27 27)⟩,⟨Z900,Z2009,Z3351,Z900⟩,⟨Z1189,Z2262,Z3694,Z1189⟩⟩,⟨⟨Z331,(R Z1574 u27 27),Z2679,Z4024⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1831,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z989,Z2035,Z3495,Z989⟩,⟨Z1221,Z2340,Z3816,Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u57 Z1245 57),(R Z2353 u14 14),Z3823⟩,⟨(R Z352 u69 69),(R u91 Z1596 91),Z2692,Z4035⟩,⟨Z656,Z1845,(R u122 (R u121 Z2978 121) 122),Z656⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2046,Z3505,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z90 1),(R u92 (R u91 Z1424 91) 92),Z2435,Z3910⟩,⟨(R u65 Z443 65),Z1712,Z2793,Z4105⟩,⟨Z782,Z1905,(R (R (R Z3179 u58 58) u64 64) u190 190),Z782⟩,⟨(R u21 Z1077 21),Z2117,Z3601,(R u21 Z1077 21)⟩⟩,⟨⟨Z150,(R u21 Z1462 21),Z2541,(R (R Z3940 u14 14) u78 78)⟩,⟨(R Z508 u78 78),(R Z1761 u97 97),(R (R Z2858 u117 117) u127 127),Z4134⟩,⟨Z821,(R u37 Z1970 37),(R Z3315 u127 127),Z821⟩,⟨(R u21 Z1140 21),(R Z2218 u105 105),Z3644,(R u21 Z1140 21)⟩⟩,⟨⟨Z180,Z1530,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3969⟩,⟨Z551,Z1799,Z2907,Z551⟩,⟨(R Z930 u81 81),Z2020,Z3412,(R Z930 u81 81)⟩,⟨Z1197,(R u37 Z2281 37),Z3746,Z1197⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1305,Z2369,Z3866⟩,⟨(R Z376 u136 136),Z1614,Z2765,Z4046⟩,⟨(R (R Z666 u69 69) u78 78),Z1866,(R u122 (R u121 Z2982 121) 122),(R (R Z666 u69 69) u78 78)⟩,⟨(R u92 Z1023 92),Z2052,Z3521,(R u92 Z1023 92)⟩⟩,⟨⟨(R u1 Z102 1),(R u92 (R u91 Z1428 91) 92),(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3919⟩,⟨Z463,Z1728,(R Z2804 u117 117),Z4114⟩,⟨Z786,(R u37 Z1910 37),(R Z3208 u125 125),Z786⟩,⟨(R u21 Z1083 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3608,(R u21 Z1083 21)⟩⟩,⟨⟨Z156,(R (R Z1496 u89 89) u125 125),Z2560,(R (R Z3949 u14 14) u78 78)⟩,⟨Z513,Z1771,Z2869,Z4144⟩,⟨(R Z825 u78 78),(R u101 Z1985 101),Z3321,(R Z825 u78 78)⟩,⟨(R u85 Z1156 85),Z2250,Z3661,(R u85 Z1156 85)⟩⟩,⟨⟨Z186,Z1556,(R (R Z2642 u113 113) u123 123),Z3974⟩,⟨(R u91 Z558 91),Z1811,Z2911,(R u91 Z558 91)⟩,⟨Z946,Z2025,Z3427,Z946⟩,⟨Z1202,(R u101 Z2311 101),Z3765,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2412,Z3897⟩,⟨Z405,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2769,Z4069⟩,⟨Z751,Z1870,(R u57 Z3111 57),Z751⟩,⟨(R u21 Z1046 21),Z2057,Z3546,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u92 Z1439 92),Z2482,Z3928⟩,⟨Z475,(R Z1735 u33 33),(R u63 Z2815 63),Z4120⟩,⟨Z796,(R u101 Z1937 101),(R (R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64) u191 191),Z796⟩,⟨(R u85 Z1109 85),Z2170,Z3613,(R u85 Z1109 85)⟩⟩,⟨⟨Z160,Z1507,(R (R (R Z2567 u52 52) u58 58) u178 178),(R (R Z3953 u14 14) u78 78)⟩,⟨Z521,Z1775,(R (R (R Z2885 u52 52) u64 64) u184 184),Z521⟩,⟨Z897,(R u101 Z1996 101),Z3326,Z897⟩,⟨Z1182,Z2256,Z3668,Z1182⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R u63 Z1563 63),(R (R Z2646 u113 113) u123 123),Z4019⟩,⟨Z570,Z1819,(R u57 Z2926 57),Z570⟩,⟨(R u91 Z980 91),Z2030,Z3471,(R u91 Z980 91)⟩,⟨Z1215,Z2330,Z3810,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2421,Z3906⟩,⟨(R u1 Z421 1),(R u92 Z1643 92),(R Z2777 u53 53),Z4075⟩,⟨Z773,(R u101 Z1889 101),Z3158,Z773⟩,⟨(R u85 Z1062 85),(R u57 Z2074 57),Z3551,(R u85 Z1062 85)⟩⟩,⟨⟨Z139,(R u21 Z1452 21),Z2486,Z3932⟩,⟨Z489,Z1751,Z2838,Z4126⟩,⟨Z810,Z1957,Z3306,Z810⟩,⟨Z1129,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3637,Z1129⟩⟩,⟨⟨Z172,Z1518,Z2613,(R (R Z3959 u14 14) u78 78)⟩,⟨(R Z538 u27 27),(R Z1788 u33 33),Z2896,(R Z538 u27 27)⟩,⟨Z901,Z2011,Z3357,Z901⟩,⟨Z1191,Z2264,Z3697,Z1191⟩⟩,⟨⟨Z334,(R u91 Z1580 91),Z2680,Z4025⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u122 (R u121 Z2973 121) 122),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z992,Z2042,Z3496,Z992⟩,⟨Z1222,Z2341,Z3817,Z1222⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
