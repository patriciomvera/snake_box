import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2612671 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 9663963152) (lf 548871) (lf 548871)) (lf 106113677910161) (lf 175926223028272) (lf 66528037642313)) (node (node (lf 92918464454791) (lf 123155906297886) (lf 92918464454791) (lf 92918464454791)) (lf 1044931881915957412) (lf 128106595147913) (lf 2023603)) (node (node (lf 29139004465171) (lf 131953475846196) (lf 29139004465171) (lf 29139004465171)) (lf 91880723694654925561987088) (lf 53331750363153) (lf 3293463)) (node (node (lf 1253401) (lf 138552693194836) (lf 1253401) (lf 1253401)) (lf 12819325083) (lf 14295867549) (lf 3490121))) (node (node (node (lf 4630585349) (lf 85772107743256) (lf 4630585349) (lf 4630585349)) (lf 319523) (lf 565315) (lf 1941613)) (node (node (lf 7379382255801213173892) (lf 1597475) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4094042157) (lf 1794255) (lf 16980599003)) (node (node (lf 117110136283283) (lf 12885450816) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607913) (lf 123709085556881) (lf 3227941)) (node (node (lf 32437673631771) (lf 16107044966) (lf 32437673631771) (lf 32437673631771)) (lf 68723570745373) (lf 53332689936415) (lf 3490135))) (node (node (node (lf 1105927) (lf 15771828248) (lf 1105927) (lf 1105927)) (lf 11611185285) (lf 13490495621) (lf 62129856897103)) (node (node (lf 113809185431687) (lf 16107044899) (lf 113809185431687) (lf 113809185431687)) (lf 8707709976289488437388) (lf 13758931085) (lf 141303419248833)) (node (node (lf 47830433718291) (lf 14362001475) (lf 47830433718291) (lf 47830433718291)) (lf 33538661720085) (lf 117112082825364) (lf 3326251)) (node (lf 33537050976269) (lf 139100905906333) (lf 193520556818512) (lf 3309933))) (node (node (node (lf 7305658333200028598407) (lf 10469818396) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 783718705347707014) (lf 113812943986823) (lf 111225344864161882050265136)) (node (node (lf 7674638256168252850316) (lf 11275165736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226767) (lf 14027448463) (lf 3482023)) (node (node (lf 87421443301511) (lf 116561655005256) (lf 87421443301511) (lf 87421443301511)) (lf 1396149973036613654) (lf 1827035) (lf 3375425)) (node (lf 10551960982613777399830) (lf 106115691405495) (lf 129757942939812) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 100065222246416) (lf 1204357) (lf 1204357)) (lf 106113677893785) (lf 106115691323553) (lf 16175145161)) (node (node (lf 110512261111943) (lf 131951999451166) (lf 110512261111943) (lf 110512261111943)) (lf 1044931881915941000) (lf 936859236700815496) (lf 1859795)) (node (node (lf 46731190542357) (lf 12214362166) (lf 46731190542357) (lf 46731190542357)) (lf 97318524493969) (lf 101553901283135817486237712) (lf 3473689)) (node (node (lf 1261021641035644936) (lf 15772336214) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1548349) (lf 1135030266031145116) (lf 3244363))) (node (node (node (lf 4630814725) (lf 92369177608216) (lf 4630814725) (lf 4630814725)) (lf 1859747) (lf 1728707) (lf 13429788193594314407980)) (node (node (lf 42333143965709) (lf 13423108168) (lf 42333143965709) (lf 42333143965709)) (lf 7315365933) (lf 1053962173398220994) (lf 17249050813)) (node (node (lf 117108257235077) (lf 117660629778496) (lf 117108257235077) (lf 117108257235077)) (lf 8855301943827497320616) (lf 132506252353681) (lf 3309863)) (node (node (lf 87421711769747) (lf 16108052592) (lf 87421711769747) (lf 87421711769747)) (lf 139101174472891) (lf 6376054815) (lf 3408225))) (node (node (node (lf 4764917767) (lf 86871887822876) (lf 4764917767) (lf 4764917767)) (lf 30239724216359) (lf 7822338331541218279556) (lf 7449927759)) (node (node (lf 96217938911367) (lf 16912449571) (lf 96217938911367) (lf 96217938911367)) (lf 3288719375) (lf 1695823) (lf 3162371)) (node (node (lf 30238247673863) (lf 835651) (lf 30238247673863) (lf 30238247673863)) (lf 103366241173668) (lf 188022797295638) (lf 3309873)) (node (lf 1279055281468375052) (lf 35738356244535) (lf 23623114832) (lf 3309935))) (node (node (node (lf 40134925950983) (lf 138548935098396) (lf 40134925950983) (lf 40134925950983)) (lf 57727649128487) (lf 963883583311200390) (lf 132507057660081)) (node (node (lf 1543675923) (lf 138549740404776) (lf 1543675923) (lf 1543675923)) (lf 35737416622121) (lf 16040845519) (lf 3490055)) (node (node (lf 118207768879239) (lf 13422649416) (lf 118207768879239) (lf 118207768879239)) (lf 855784546461073558) (lf 16846119067) (lf 3522881)) (node (lf 122608365592727) (lf 106115691307167) (lf 61029808136231) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 109960827043856) (lf 1335431) (lf 1335431)) (lf 123705863905425) (lf 141300197630113) (lf 131957033337000)) (node (node (lf 92919001325701) (lf 11275624488) (lf 92919001325701) (lf 92919001325701)) (lf 1532077) (lf 1044949476249731208) (lf 1024121)) (node (node (lf 29139004465157) (lf 117659958689846) (lf 29139004465157) (lf 29139004465157)) (lf 132503030849681) (lf 114912858284177) (lf 3326235)) (node (node (lf 720660063086346376) (lf 15033221216) (lf 720660063086346376) (lf 720660063086346376)) (lf 33539064504349) (lf 1826911) (lf 3359055))) (node (node (node (lf 13221568645) (lf 10201096216) (lf 13221568645) (lf 13221568645)) (lf 10773132750418740527108) (lf 42336097181701) (lf 16175177901)) (node (node (lf 918828891648401540) (lf 14362632278) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686285) (lf 5436448781) (lf 25636487262)) (node (node (lf 117110136348821) (lf 15772155968) (lf 117110136348821) (lf 117110136348821)) (lf 8855301943827363070096) (lf 14698586323) (lf 3457321)) (node (node (lf 120409073901723) (lf 16913358972) (lf 120409073901723) (lf 120409073901723)) (lf 106115557138589) (lf 123710025162911) (lf 3514795))) (node (node (node (lf 11208302727) (lf 100066027552796) (lf 11208302727) (lf 11208302727)) (lf 56627600613383) (lf 56630687899719) (lf 131957436268718)) (node (node (lf 44533509398543) (lf 105564391079976) (lf 44533509398543) (lf 44533509398543)) (lf 4228243471) (lf 6375989319) (lf 3252619)) (node (node (lf 47832447049751) (lf 1597547) (lf 47832447049751) (lf 47832447049751)) (lf 103366241058964) (lf 135804653068487) (lf 3359031)) (node (lf 10537361557) (lf 4362592311) (lf 15906709701) (lf 3457393))) (node (node (node (lf 40134925950981) (lf 98966650126366) (lf 40134925950981) (lf 40134925950981)) (lf 10920940888539839889416) (lf 57729259970569) (lf 9445818464107210014896)) (node (node (lf 10403094675) (lf 13087703092) (lf 10403094675) (lf 10403094675)) (lf 35737416605737) (lf 53331750412361) (lf 3326223)) (node (node (lf 118209782145171) (lf 138551887888456) (lf 118209782145171) (lf 118209782145171)) (lf 1107989974220062870) (lf 14698586269) (lf 3293509)) (node (lf 8191210140077751713934) (lf 864796144299327646) (lf 13208364209916567142438) (lf 3359103)))) (node (node (node (node (lf 873787397950718084) (lf 9664512016) (lf 873787397950718084) (lf 873787397950718084)) (lf 8265006124671624773776) (lf 9445602264933595480224) (lf 1941739)) (node (node (lf 110511187435657) (lf 12215148598) (lf 110511187435657) (lf 110511187435657)) (lf 1925307) (lf 1679555) (lf 1024053)) (node (node (lf 99516071190675) (lf 15772074038) (lf 99516071190675) (lf 99516071190675)) (lf 106114751766673) (lf 123709085556937) (lf 3522845)) (node (node (lf 87971199107208) (lf 15033368672) (lf 87971199107208) (lf 87971199107208)) (lf 35738221912093) (lf 53332690001999) (lf 3424597))) (node (node (node (lf 11074183301) (lf 117657945423896) (lf 11074183301) (lf 11074183301)) (lf 99517145063557) (lf 117111747322053) (lf 15906480301)) (node (node (lf 9961593105863934074886) (lf 1335398) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 15906218149) (lf 15906513101) (lf 210014103650366)) (node (node (lf 7822230220957683957892) (lf 13422362691) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550856883) (lf 1744981) (lf 3195179)) (node (lf 981886983818403986) (lf 139101174472861) (lf 1008928926708908190) (lf 3457383))) (node (node (node (lf 13355835527) (lf 109961632350236) (lf 13355835527) (lf 13355835527)) (lf 100617059377319) (lf 98530627489893313900199942) (lf 62129856716849)) (node (node (lf 114910844690577) (lf 116559507521576) (lf 114910844690577) (lf 114910844690577)) (lf 16040468655) (lf 100949364644900102929432590) (lf 3326211)) (node (node (lf 84023517546408279781031942) (lf 983107) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 170428463505446) (lf 1108003719927611542) (lf 3522871)) (node (lf 12684894365) (lf 4228341791) (lf 129757943185604) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 13087522846) (lf 40134926082057) (lf 40134926082057)) (lf 128104984289447) (lf 12101532526851584983048) (lf 9445818463007429755056)) (node (node (lf 7748434236364146507923) (lf 123157382692916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416572945) (lf 62127843418185) (lf 3277077)) (node (node (lf 118209782145159) (lf 14227955796) (lf 118209782145159) (lf 118209782145159)) (lf 4094124059) (lf 15101239453) (lf 3342663)) (node (lf 123705863954589) (lf 1441187619047702576) (lf 62129454243881) (lf 3506559))))) (node (node (node (node (node (lf 548883) (lf 10939924496) (lf 548883) (lf 548883)) (lf 123705863954577) (lf 175926223011888) (lf 66528037642281)) (node (node (lf 110510650499207) (lf 10604036126) (lf 110510650499207) (lf 110510650499207)) (lf 8560081976655523119240) (lf 128106595131529) (lf 2056419)) (node (node (lf 46731190509587) (lf 12080578612) (lf 46731190509587) (lf 46731190509587)) (lf 91882494582086001678942224) (lf 62127843385361) (lf 3375385)) (node (node (lf 13745439023113) (lf 123159664394326) (lf 13745439023113) (lf 13745439023113)) (lf 16845889723) (lf 16980287645) (lf 3539273))) (node (node (node (lf 1409392645) (lf 86871619387416) (lf 1409392645) (lf 1409392645)) (lf 1351843) (lf 581699) (lf 68727060930637)) (node (node (lf 7379454313395251101828) (lf 1335363) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315267629) (lf 1925327) (lf 16980598971)) (node (node (lf 99516339658901) (lf 13087801408) (lf 99516339658901) (lf 99516339658901)) (lf 132503030800529) (lf 132505178579089) (lf 3309861)) (node (node (lf 50029859676187) (lf 983142) (lf 50029859676187) (lf 50029859676187)) (lf 95509714816837451367415836) (lf 6510338079) (lf 3539287))) (node (node (node (lf 1543577607) (lf 131951596797976) (lf 1543577607) (lf 1543577607)) (lf 12148056197) (lf 14295867589) (lf 62129856897071)) (node (node (lf 96217938927759) (lf 16107462768) (lf 96217938927759) (lf 96217938927759)) (lf 1433647) (lf 1941709) (lf 141304157569248)) (node (node (lf 17044108140551) (lf 14362894422) (lf 17044108140551) (lf 17044108140551)) (lf 1387141674136010772) (lf 1761367) (lf 3457327)) (node (lf 10478020865789331144716) (lf 9298023808194401632412) (lf 23623114846) (lf 3342701))) (node (node (node (lf 1122313) (lf 15771861020) (lf 1122313) (lf 1122313)) (lf 819747502366670982) (lf 118210990497927) (lf 13577312605488242360368)) (node (node (lf 7674638256168252850312) (lf 15771959336) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040583343) (lf 14966972615) (lf 3514795)) (node (node (lf 100615985504407) (lf 117661166649416) (lf 100615985504407) (lf 100615985504407)) (lf 105015642742935) (lf 1794259) (lf 3408193)) (node (lf 10551960982613777399822) (lf 106115691405471) (lf 61029942616135) (lf 3473785)))) (node (node (node (node (lf 1335429) (lf 105562780467216) (lf 1335429) (lf 1335429)) (lf 106113677893777) (lf 141300197744817) (lf 16175145129)) (node (node (lf 84122371432581) (lf 10604183582) (lf 84122371432581) (lf 84122371432581)) (lf 385069) (lf 8560226109437932765320) (lf 1859763)) (node (node (lf 29138736029701) (lf 13087719478) (lf 29138736029701) (lf 29138736029701)) (lf 132503030849705) (lf 101553901350691461298487312) (lf 3490073)) (node (node (lf 153933305790472) (lf 131955757547606) (lf 153933305790472) (lf 153933305790472)) (lf 35738222026805) (lf 1135030266031079580) (lf 3293515))) (node (node (node (lf 9463472261) (lf 98966247473176) (lf 9463472261) (lf 9463472261)) (lf 1351717) (lf 1859779) (lf 13429788191944845393964)) (node (node (lf 86321394720901) (lf 14227767331) (lf 86321394720901) (lf 86321394720901)) (lf 7315234829) (lf 1679437) (lf 16980484285)) (node (node (lf 117110136316053) (lf 123158187999296) (lf 117110136316053) (lf 117110136316053)) (lf 8855234388183685070992) (lf 8855446076609906966728) (lf 3326247)) (node (node (lf 102815008792731) (lf 983147) (lf 102815008792731) (lf 102815008792731)) (lf 103916399665309) (lf 123710025195735) (lf 3440993))) (node (node (node (lf 79187223900077411688054791) (lf 10940022812) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 56628003282983) (lf 1630279) (lf 7449927727)) (node (node (lf 113810124955783) (lf 16912769148) (lf 113810124955783) (lf 113810124955783)) (lf 7449485359) (lf 5436465223) (lf 3187075)) (node (node (lf 47830433718279) (lf 1597542) (lf 47830433718279) (lf 47830433718279)) (lf 103366241173652) (lf 188022327394326) (lf 3391797)) (node (lf 88521223397525) (lf 4362592315) (lf 15101321377) (lf 3342703))) (node (node (node (lf 13745036271621) (lf 10603487262) (lf 13745036271621) (lf 13745036271621)) (lf 57727112241161) (lf 1646665) (lf 141303419314385)) (node (node (lf 1812127763) (lf 100067638165556) (lf 1812127763) (lf 1812127763)) (lf 62125695688745) (lf 14966972559) (lf 3178761)) (node (node (lf 118209782161559) (lf 15772221512) (lf 118209782161559) (lf 118209782161559)) (lf 1107989974220161190) (lf 15101288661) (lf 3547567)) (node (lf 8191075032088930599054) (lf 105015911309471) (lf 1612349146718330950) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 116557896908816) (lf 1597575) (lf 1597575)) (lf 123708011454617) (lf 869299194305052832) (lf 1925227)) (node (node (lf 110511187370117) (lf 12080021539) (lf 110511187370117) (lf 110511187370117)) (lf 1925293) (lf 647235) (lf 991317)) (node (node (lf 46731190509573) (lf 123157516910646) (lf 46731190509573) (lf 46731190509573)) (lf 106114751766697) (lf 132506252353743) (lf 3375389)) (node (node (lf 720660063086346376) (lf 15033262176) (lf 720660063086346376) (lf 720660063086346376)) (lf 35738221977645) (lf 53332690034775) (lf 3178833))) (node (node (node (lf 10000375941) (lf 13087473688) (lf 10000375941) (lf 10000375941)) (lf 99517413531813) (lf 46734143692805) (lf 139104396091565)) (node (node (lf 918828892453707908) (lf 15033172003) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906250925) (lf 7315497029) (lf 25636487230)) (node (node (lf 117110136283269) (lf 131954281152576) (lf 117110136283269) (lf 117110136283269)) (lf 12282405043) (lf 14295916691) (lf 3506473)) (node (node (lf 837756402579759250) (lf 16107110512) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472885) (lf 123710025097375) (lf 3539297))) (node (node (node (lf 13355786375) (lf 105563585773596) (lf 13355786375) (lf 13355786375)) (lf 56628540203047) (lf 47833655336967) (lf 131407344681134)) (node (node (lf 10035389073414974177288) (lf 11274838056) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 91277957943850287122137102) (lf 7449731143) (lf 3260675)) (node (node (lf 47832446984199) (lf 1925315) (lf 47832446984199) (lf 47832446984199)) (lf 1499191) (lf 1108007568553951430) (lf 3424567)) (node (lf 10537361549) (lf 4362592303) (lf 15906709669) (lf 3482023))) (node (node (node (lf 22541666230281) (lf 100066161770526) (lf 22541666230281) (lf 22541666230281)) (lf 10920940892388331929608) (lf 57729796874249) (lf 8892402629997261095088)) (node (node (lf 14161207443) (lf 109963242962996) (lf 14161207443) (lf 14161207443)) (lf 62125695672361) (lf 62127843434569) (lf 3522833)) (node (node (lf 100615985488007) (lf 117661971955796) (lf 100615985488007) (lf 100615985488007)) (lf 9076653868811560468630) (lf 16980336797) (lf 3342661)) (node (lf 88521357631641) (lf 864796144299262110) (lf 1908841) (lf 3383707)))) (node (node (node (node (lf 1089541) (lf 15771762704) (lf 1089541) (lf 1089541)) (lf 8265006124671490523280) (lf 1153027620231053472) (lf 1958123)) (node (node (lf 110512261177481) (lf 12885426211) (lf 110512261177481) (lf 110512261177481)) (lf 1053944579064430754) (lf 1794253) (lf 696373)) (node (node (lf 117108257235091) (lf 131953610063926) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607917) (lf 132505178579145) (lf 3490079)) (node (node (lf 87971199090824) (lf 138553498501216) (lf 87971199090824) (lf 87971199090824)) (lf 68723839311917) (lf 6510338135) (lf 3359063))) (node (node (node (lf 13221666949) (lf 123155503644696) (lf 13221666949) (lf 13221666949)) (lf 12148088997) (lf 13758963909) (lf 9298240007368015970476)) (node (node (lf 9961593105864873598982) (lf 1925155) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12684992653) (lf 14027432077) (lf 141304224686305)) (node (node (lf 1237015) (lf 13423370312) (lf 1237015) (lf 1237015)) (lf 12282388627) (lf 186922681532436) (lf 3244331)) (node (lf 981886983952621714) (lf 103915996946589) (lf 1004422578034032798) (lf 3506535))) (node (node (node (lf 11208417415) (lf 116558702215196) (lf 11208417415) (lf 11208417415)) (lf 96218610196615) (lf 98531217785703672605851654) (lf 62129722499121)) (node (node (lf 6493974569610265067656) (lf 117659019165736) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226791) (lf 14027448519) (lf 3350935)) (node (node (lf 87421443301523) (lf 1597560) (lf 87421443301523) (lf 87421443301523)) (lf 170428463505430) (lf 1108007568553853078) (lf 3244349)) (node (lf 10537312397) (lf 4228309039) (lf 129757943185572) (lf 3375481))) (node (node (node (lf 79791760533807327459983364) (lf 109961766567966) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 97318121808009) (lf 12101532530700077023240) (lf 2056439)) (node (node (lf 1220629) (lf 12080431156) (lf 1220629) (lf 1220629)) (lf 62126769446953) (lf 62128917192781) (lf 3211543)) (node (node (lf 6715326495144419672198) (lf 15772319828) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12819341499) (lf 16980385997) (lf 3375433)) (node (lf 88521357598865) (lf 1441187619047702576) (lf 66527500755017) (lf 3539327))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 92368640737296) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454623) (lf 106115691421873) (lf 62129453998121)) (node (node (lf 92919001325703) (lf 10604077086) (lf 92919001325703) (lf 92919001325703)) (lf 1044928033423917192) (lf 128107132035209) (lf 2056403)) (node (node (lf 15944596496389) (lf 138550545711156) (lf 15944596496389) (lf 15944596496389)) (lf 91882494649641645491191824) (lf 62128917192721) (lf 3408153)) (node (node (lf 1261021641035644936) (lf 14362132566) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12550824091) (lf 16980222109) (lf 3162443))) (node (node (node (lf 2483200005) (lf 10200834072) (lf 2483200005) (lf 2483200005)) (lf 1368227) (lf 1614019) (lf 68727060930605)) (node (node (lf 7379454317793297612932) (lf 1597603) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4094009381) (lf 1794243) (lf 2072701)) (node (node (lf 117108525703317) (lf 109964048269376) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607889) (lf 132506252353737) (lf 3326245)) (node (node (lf 10404369013426366930962) (lf 16912449638) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115557187765) (lf 6376087639) (lf 3318163))) (node (node (node (lf 4764803079) (lf 10201530392) (lf 4764803079) (lf 4764803079)) (lf 6641602578041397330052) (lf 13758931077) (lf 7584211023)) (node (node (lf 113810124972175) (lf 983075) (lf 113810124972175) (lf 113810124972175)) (lf 3288719399) (lf 1679501) (lf 141304157438144)) (node (node (lf 30238650343447) (lf 15033172035) (lf 30238650343447) (lf 30238650343447)) (lf 103915996995749) (lf 52232641372183) (lf 3178801)) (node (lf 1279038238836817932) (lf 9298010295745849426076) (lf 193520556818512) (lf 3244399))) (node (node (node (lf 22541666164743) (lf 131951865233436) (lf 22541666164743) (lf 22541666164743)) (lf 819750800901554310) (lf 118211393151111) (lf 13577312604388730732592)) (node (node (lf 7674638256168252833928) (lf 131952670539816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8781505959783715618958) (lf 16040714439) (lf 3547567)) (node (node (lf 118208171548823) (lf 123158724870216) (lf 118208171548823) (lf 118208171548823)) (lf 135802505322647) (lf 1794203) (lf 3440961)) (node (lf 88521357615255) (lf 106115691372719) (lf 61029942616103) (lf 3506553)))) (node (node (node (node (lf 1597573) (lf 9664225296) (lf 1597573) (lf 1597573)) (lf 123708011454621) (lf 106115557105825) (lf 15638012073)) (node (node (lf 92918464454789) (lf 138549069316126) (lf 92918464454789) (lf 92918464454789)) (lf 10994736881380318609442) (lf 1044945627757707400) (lf 1728691)) (node (node (lf 46730922074117) (lf 109963377180726) (lf 46730922074117) (lf 46730922074117)) (lf 106114751783057) (lf 123709085573321) (lf 3522841)) (node (node (lf 153933305774088) (lf 14362280022) (lf 153933305774088) (lf 153933305774088)) (lf 35738222026781) (lf 1135026967093543068) (lf 3342667))) (node (node (node (lf 10000343173) (lf 100065759117336) (lf 10000343173) (lf 10000343173)) (lf 29140078370853) (lf 1613893) (lf 16980517101)) (node (node (lf 95118293082253) (lf 14228414548) (lf 95118293082253) (lf 95118293082253)) (lf 11879686309) (lf 5436448837) (lf 1153060609606910140)) (node (node (lf 99516339626117) (lf 12885737536) (lf 99516339626117) (lf 99516339626117)) (lf 8855301943827497320592) (lf 8855446076609906966672) (lf 3375401)) (node (node (lf 102815008776339) (lf 1925240) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021045) (lf 123710025195679) (lf 3473761))) (node (node (node (lf 9597689991) (lf 92369446043676) (lf 9597689991) (lf 9597689991)) (lf 30239321546759) (lf 47834058006599) (lf 110620845065368920025317422)) (node (node (lf 113811198828687) (lf 98967321215016) (lf 113811198828687) (lf 113811198828687)) (lf 3154436111) (lf 6376005711) (lf 3195139)) (node (node (lf 47832447000599) (lf 876611) (lf 47832447000599) (lf 47832447000599)) (lf 99517749035156) (lf 1540282755446259734) (lf 3424565)) (node (lf 88521223397517) (lf 35738356211759) (lf 17248821457) (lf 3375473))) (node (node (node (lf 22541666164741) (lf 10940039198) (lf 22541666164741) (lf 22541666164741)) (lf 10920688686960707141640) (lf 44535120453701) (lf 141303419314353)) (node (node (lf 1234000593027235859) (lf 105565196386356) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 35737416622097) (lf 8781650092566125265038) (lf 3211535)) (node (node (lf 100615985488019) (lf 131954818023496) (lf 100615985488019) (lf 100615985488019)) (lf 1107989974220161174) (lf 16980386011) (lf 3178821)) (node (lf 8191210140627843104918) (lf 105015642808479) (lf 1612349146718330918) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 117657408552976) (lf 1335443) (lf 1335443)) (lf 123708011454609) (lf 1153027620231151792) (lf 893035)) (node (node (lf 110512261111941) (lf 12080930868) (lf 110512261111941) (lf 110512261111941)) (lf 1532079) (lf 12175328519692063703106) (lf 991285)) (node (node (lf 83417800140907063963435012) (lf 12214648886) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 97318390276241) (lf 123709085573265) (lf 3391773)) (node (node (lf 87971199107220) (lf 15772418144) (lf 87971199107220) (lf 87971199107220)) (lf 35738221977629) (lf 6510338139) (lf 3211601))) (node (node (node (lf 11074117765) (lf 109961363914776) (lf 11074117765) (lf 11074117765)) (lf 95119098552453) (lf 11953832472922519257092) (lf 16980484301)) (node (node (lf 1171471) (lf 15033720928) (lf 1171471) (lf 1171471)) (lf 12684992677) (lf 12249124497688531337228) (lf 25636356158)) (node (node (lf 6641530511650192507012) (lf 12885884992) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12550840499) (lf 14698602707) (lf 3522857)) (node (node (lf 981871590655615122) (lf 138554572243056) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557073053) (lf 122610245099679) (lf 3359079))) (node (node (node (lf 10134610055) (lf 10469531676) (lf 10134610055) (lf 10134610055)) (lf 56628540137479) (lf 56629748359175) (lf 1974385)) (node (node (lf 10035389090457605750792) (lf 13087604776) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 11879702695) (lf 5302181903) (lf 3293443)) (node (node (lf 84022336846697872777953286) (lf 16107044931) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 34638307581975) (lf 999917328870719638) (lf 3473719)) (node (lf 10805813397) (lf 4362592287) (lf 15637979301) (lf 3506545))) (node (node (node (lf 40133852274697) (lf 105563719991326) (lf 40133852274697) (lf 40133852274697)) (lf 10920940892388331913224) (lf 12101532530700077023300) (lf 9445818464107209818288)) (node (node (lf 12013756563) (lf 116560312827956) (lf 12013756563) (lf 12013756563)) (lf 35737416605713) (lf 62128917192783) (lf 3522835)) (node (node (lf 118208171532423) (lf 123159530176596) (lf 118208171532423) (lf 118208171532423)) (lf 1531963) (lf 15101239501) (lf 3227975)) (node (lf 88521357631633) (lf 864796144030826654) (lf 66528037642343) (lf 3441023)))) (node (node (node (node (lf 872488965) (lf 9664659472) (lf 872488965) (lf 872488965)) (lf 1335331) (lf 1153027620096835744) (lf 1925347)) (node (node (lf 110512261243017) (lf 12886237248) (lf 110512261243017) (lf 110512261243017)) (lf 1417261) (lf 1925325) (lf 16577650871)) (node (node (lf 99516339626131) (lf 12214796342) (lf 99516339626131) (lf 99516339626131)) (lf 132503030833297) (lf 114912724066449) (lf 3522847)) (node (node (lf 1269787) (lf 876646) (lf 1269787) (lf 1269787)) (lf 68723839311901) (lf 53332690001951) (lf 3424599))) (node (node (node (lf 13221798021) (lf 10201382936) (lf 13221798021) (lf 13221798021)) (lf 11342749829) (lf 14295834821) (lf 1957999)) (node (node (lf 87420906365063) (lf 1335403) (lf 87420906365063) (lf 87420906365063)) (lf 15906349229) (lf 1679557) (lf 141304224686273)) (node (node (lf 17044108140563) (lf 14227767363) (lf 17044108140563) (lf 17044108140563)) (lf 12550824083) (lf 14295916693) (lf 3260715)) (node (lf 1286173) (lf 139100905971885) (lf 1843297) (lf 3539303))) (node (node (node (lf 13355901063) (lf 117658213859356) (lf 13355901063) (lf 13355901063)) (lf 100616656707719) (lf 98531217821735768159698950) (lf 13577312605488510992464)) (node (node (lf 7674566190327676371080) (lf 123156577386536) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11745419407) (lf 14966989007) (lf 3416479)) (node (node (lf 100615582834835) (lf 16912449603) (lf 100615582834835) (lf 100615582834835)) (lf 170427993604118) (lf 9076798001593970114710) (lf 3277117)) (node (lf 6936696433977169445004) (lf 4228309023) (lf 127558517031076) (lf 3408249))) (node (node (node (lf 79791760605864921497911300) (lf 116558836432926) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128104984289417) (lf 12101532530700077006856) (lf 2023651)) (node (node (lf 15944596496403) (lf 12080472116) (lf 15944596496403) (lf 15944596496403)) (lf 62125695639569) (lf 53331750395921) (lf 3227927)) (node (node (lf 7895918115861830975622) (lf 131955623329876) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12685107379) (lf 16980385949) (lf 3424585)) (node (lf 106113677910169) (lf 175926223028284) (lf 66527500754985) (lf 83572547584016))))) (node (node (node (node (node (lf 1106053) (lf 98965710602256) (lf 1106053) (lf 1106053)) (lf 88521223381137) (lf 106115691421857) (lf 66527500509225)) (node (node (lf 110511187370119) (lf 15771877406) (lf 110511187370119) (lf 110511187370119)) (lf 1044931881915957384) (lf 1044949476249747652) (lf 2056371)) (node (node (lf 29139004497941) (lf 105565330604086) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783081) (lf 101553310987325458780586000) (lf 3424537)) (node (node (lf 153933305790484) (lf 14362173526) (lf 153933305790484) (lf 153933305790484)) (lf 9224227824150620029082) (lf 1008926177527169180) (lf 3195211))) (node (node (node (lf 4630683653) (lf 10939990040) (lf 4630683653) (lf 4630683653)) (lf 1466531) (lf 1630403) (lf 62129722466349)) (node (node (lf 24740957921293) (lf 13422362659) (lf 24740957921293) (lf 24740957921293)) (lf 7315234853) (lf 1925339) (lf 208915598770236)) (node (node (lf 99516071190661) (lf 116561118134336) (lf 99516071190661) (lf 99516071190661)) (lf 7084346957107568115856) (lf 132505178546321) (lf 3211559)) (node (node (lf 10404369013426501148690) (lf 16107044971) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557187741) (lf 6376054863) (lf 3375457))) (node (node (node (lf 2617434119) (lf 138548666662936) (lf 2617434119) (lf 2617434119)) (lf 1368103) (lf 14295801989) (lf 7584210991)) (node (node (lf 113811198713999) (lf 1335416) (lf 113811198713999) (lf 113811198713999)) (lf 4228259887) (lf 15906480269) (lf 141303352131776)) (node (node (lf 47830836387863) (lf 15033983072) (lf 47830836387863) (lf 47830836387863)) (lf 103915996881045) (lf 188022797295686) (lf 3211569)) (node (lf 1279055281468424212) (lf 1564735) (lf 193520556818512) (lf 3285391))) (node (node (node (lf 40133852209159) (lf 10469965852) (lf 40133852209159) (lf 40133852209159)) (lf 1384489) (lf 927851487757353094) (lf 141303419363505)) (node (node (lf 1204243) (lf 11275272232) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 13893165199) (lf 3383707)) (node (node (lf 100615582834823) (lf 13422608456) (lf 100615582834823) (lf 100615582834823)) (lf 135801968320663) (lf 14967070875) (lf 3506497)) (node (lf 105014166282391) (lf 106115691372703) (lf 57731273252903) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 13087408144) (lf 1204359) (lf 1204359)) (lf 106113677861009) (lf 141300197728433) (lf 132506789159081)) (node (node (lf 110510650499205) (lf 11274616867) (lf 110510650499205) (lf 110510650499205)) (lf 1433773) (lf 1044949476249747592) (lf 1126035161941164210)) (node (node (lf 46732801155093) (lf 116560447045686) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607919) (lf 132505178595529) (lf 3244315)) (node (node (lf 88520954929289) (lf 138552827412566) (lf 88520954929289) (lf 88520954929289)) (lf 68723839311931) (lf 1135030265628426396) (lf 3391821))) (node (node (node (lf 11074084997) (lf 105563317338136) (lf 11074084997) (lf 11074084997)) (lf 10773096719422698307588) (lf 46734412161093) (lf 16175177933)) (node (node (lf 112710479126669) (lf 14362001443) (lf 112710479126669) (lf 112710479126669)) (lf 12685025453) (lf 7315529805) (lf 7449862207)) (node (node (lf 117108525670533) (lf 12885778496) (lf 117108525670533) (lf 117108525670533)) (lf 8855301943827497287824) (lf 14430150867) (lf 3424553)) (node (node (lf 120407194820755) (lf 16912449643) (lf 120407194820755) (lf 120407194820755)) (lf 106115557138605) (lf 123710025162959) (lf 3490145))) (node (node (node (lf 10134560903) (lf 98966515908636) (lf 10134560903) (lf 10134560903)) (lf 56628540153895) (lf 56630151028807) (lf 132507191861423)) (node (node (lf 1187857) (lf 100066832859176) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 7449747535) (lf 3227907)) (node (node (lf 47832446984211) (lf 1925187) (lf 47832446984211) (lf 47832446984211)) (lf 846776247694688404) (lf 1540282755446259734) (lf 3522869)) (node (lf 10805813403) (lf 35738356211743) (lf 1153045214564843680) (lf 3441009))) (node (node (node (lf 40133852209157) (lf 92369580261406) (lf 40133852209157) (lf 40133852209157)) (lf 10920940892388331929636) (lf 40136939708425) (lf 9445818464107210014928)) (node (node (lf 10134659219) (lf 12080144436) (lf 10134659219) (lf 10134659219)) (lf 62126769446959) (lf 1712209) (lf 3293455)) (node (node (lf 118208171532435) (lf 13422755912) (lf 118208171532435) (lf 118208171532435)) (lf 1107986125593821334) (lf 16980336853) (lf 3227973)) (node (lf 8191210140627843072142) (lf 864796144299327662) (lf 1612345848116068390) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 123154966773776) (lf 1597587) (lf 1597587)) (lf 8264866511433774596240) (lf 1153027620231151776) (lf 909419)) (node (node (lf 92919001391241) (lf 12214255651) (lf 92919001391241) (lf 92919001391241)) (lf 1925295) (lf 1695949) (lf 1024085)) (node (node (lf 83418980840616371454885892) (lf 12214689846) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132503030833321) (lf 132505178595473) (lf 3440925)) (node (node (lf 84122707067016) (lf 131956428636256) (lf 84122707067016) (lf 84122707067016)) (lf 68723839311925) (lf 53332690034719) (lf 3391829))) (node (node (node (lf 13221601413) (lf 116558433779736) (lf 13221601413) (lf 13221601413)) (lf 11611218085) (lf 11953868503918561476612) (lf 16980484269)) (node (node (lf 17043571204103) (lf 835619) (lf 17043571204103) (lf 17043571204103)) (lf 11611185293) (lf 1712333) (lf 210014103650366)) (node (node (lf 7822122132367603810436) (lf 138551351017536) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12148170899) (lf 14430134419) (lf 3162411)) (node (node (lf 981886983952629915) (lf 16912449656) (lf 981886983952629915) (lf 981886983952629915)) (lf 139101174472877) (lf 122609976598687) (lf 3424615))) (node (node (node (lf 11208351879) (lf 13087506460) (lf 11208351879) (lf 11208351879)) (lf 88859811084653856798556166) (lf 56630687883271) (lf 62129856946257)) (node (node (lf 10035389090457605734408) (lf 109962437656616) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12819243183) (lf 7449862223) (lf 3318163)) (node (node (lf 84023517438318590189256710) (lf 16107724912) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1396149973036613654) (lf 1108007568553951382) (lf 3506487)) (node (lf 10805813389) (lf 4228341815) (lf 15906414757) (lf 3539313))) (node (node (node (lf 40134926016521) (lf 10603749406) (lf 40134926016521) (lf 40134926016521)) (lf 97318121824393) (lf 12101424440460528091144) (lf 9445818464106941382832)) (node (node (lf 14161240211) (lf 117659824472116) (lf 14161240211) (lf 14161240211)) (lf 62126769446957) (lf 53331750395977) (lf 3178773)) (node (node (lf 118209782210711) (lf 14227914836) (lf 118209782210711) (lf 118209782210711)) (lf 4228358203) (lf 16980386005) (lf 3293511)) (node (lf 106113677910173) (lf 1581121) (lf 62129454243913) (lf 3473791)))) (node (node (node (node (lf 1409359877) (lf 138548129792016) (lf 1409359877) (lf 1409359877)) (lf 303139) (lf 1597507) (lf 2056427)) (node (node (lf 6198790635083801870468) (lf 548899) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288703013) (lf 1695939) (lf 25233924200)) (node (node (lf 117108525670547) (lf 138550679928886) (lf 117108525670547) (lf 117108525670547)) (lf 106114751733905) (lf 132506252353741) (lf 3178789)) (node (node (lf 17044376608787) (lf 1925222) (lf 17044376608787) (lf 17044376608787)) (lf 33538661785629) (lf 6510338127) (lf 3473751))) (node (node (node (lf 7231862348606289805445) (lf 10201423896) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12148121765) (lf 117111478853765) (lf 7584211047)) (node (node (lf 96216999387271) (lf 1925283) (lf 96216999387271) (lf 96216999387271)) (lf 15906218125) (lf 15906480325) (lf 141304224555201)) (node (node (lf 30238247673875) (lf 14228676692) (lf 30238247673875) (lf 30238247673875)) (lf 1482805) (lf 14295802005) (lf 3309867)) (node (lf 33537051025429) (lf 139100905971869) (lf 193520556818512) (lf 3178861))) (node (node (node (lf 13356032135) (lf 123155772080156) (lf 13356032135) (lf 13356032135)) (lf 100617059360903) (lf 118211393167559) (lf 13577312605488510992432)) (node (node (lf 7674638247921714299016) (lf 11275124776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452263) (lf 16040730831) (lf 3449251)) (node (node (lf 118207768879251) (lf 16913031292) (lf 118207768879251) (lf 118207768879251)) (lf 1396149973036613654) (lf 1794139) (lf 3350935)) (node (lf 1302559) (lf 4228243487) (lf 129757540286628) (lf 3424633))) (node (node (node (lf 84122371432583) (lf 117658348077086) (lf 84122371432583) (lf 84122371432583)) (lf 792726454291169416) (lf 110514274869385) (lf 2023635)) (node (node (lf 46730922074131) (lf 15772057652) (lf 46730922074131) (lf 46730922074131)) (lf 62126769446929) (lf 62128917192777) (lf 3277079)) (node (node (lf 7896026205551422750854) (lf 14228062292) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12685107355) (lf 16980287693) (lf 3457353)) (node (lf 123705863954585) (lf 1441187619047702576) (lf 57731273269289) (lf 86871082516496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x151a4dcc3cf07f9 0x17d448d49bb88a2 0x1a041b849bd922a 0x1f843d5436986d2) (w 0x170c4dfc70706e3 0x270e199836c9383 0x2716096823906a1 0x15324e3c3dd0d69)) (q (w 0x62c38186e70f36 0x1e6a4e5c59d1393 0x15343bd89cd8fe6 0x273e22885ff08f2) (w 0x1e7c37087b90bdd 0x17fc127854d0dc3 0x1fcc3a849d188a2 0xd6c4eac70313a7))) (q (q (w 0x43c4ecc18713af 0x27762d189c693b7 0x61a4efc7ef0fd9 0x18fc35949e1829a) (w 0x27964e6870293c7 0x1fd435a49e78a92 0xd6a4f4c79d0dbe 0x1fcc3f849eb82a2)) (q (w 0x56c0b0801893db 0x27c60a8854a93df 0x16a44f9c9e90a91 0x19fc2ad49f582a2) (w 0x16bc22f85558aaa 0x4cc21f85408ab7 0xcec19c81b893ef 0x1b9c3f886b693f3)))) (q (q (q (w 0x2404316890493f7 0x25f4316898093fb 0x24dc102888c93ff 0x7fc0cc4a019336) (w 0xf8c1f4829a9407 0x281e0fe8198940b 0x1782504c23b0509 0x1c52505c43d0476)) (q (w 0x27ec3b047158fde 0x81449a4a0d87f2 0x1d8a507c9991116 0x1fcc3d34a118fde) (w 0x171c50ac7f11427 0x1b9c3f886b4942f 0x1d3250dc7611433 0x17d4331474d8fc2))) (q (q (w 0x1ee43e9879e943b 0x28863f886b0943f 0x1edc36f87f50d71 0x288e3f787968d73) (w 0x10f42464a258f52 0x28a631685d8944f 0x1e6a515c60d0bb1 0x28b62e08a139426)) (q (w 0x1e9a509ca130a8d 0x1ec43d749fb93f6 0xdb2518c767145f 0x285c35a4a338d3a) (w 0x28de2318554946b 0x100251cc3d10d69 0x28ee3f886e70ec2 0x1bec0aa4a3d8d66))))) (q (q (q (q (w 0x1bee4e9876082ab 0x29062008a3f86b2 0x290e427812b10b5 0xa6a522c6810695) (w 0xb341ac4a478626 0xf4420042cd85a2 0x292e3a883589493 0x293646c812b1199)) (q (w 0x293e4b0812b11e5 0x243a528c7f30f99 0x25fa529c8eb0256 0x1c0252ac9030256) (w 0x1a1c35646d78dae 0x2404095897c8e03 0x1cfc3d2878a94af 0xdba52cc28d092a))) (q (q (w 0xcdc1a54a5b84ba 0x151a52fc12114bb 0x118c00c44d589aa 0x298e119835094c3) (w 0x1c5c36f87990a75 0x1b6c3a041c5838a 0x166c2e34741851a 0x171450a89c68f33)) (q (w 0x1bf63ec86fc94cb 0x290c091812511e9 0x299e31f86b69487 0x1f7c36f87651491) (w 0x29ae156829a94d3 0x623a5c7ef0e95 0x15624adc8c712b6 0xefc1a54a6d88c6)))) (q (q (q (w 0x29c612c836894df 0x1ada537c33314dd 0x28ec35a4a739476 0x29862138a6094eb) (w 0x29de4ba8213124d 0x29e611d83210511 0x29ee11182250509 0x1d943efc7e10fbd)) (q (w 0x29fe2d58a3694fb 0x19ba540c7f30f69 0x1a341b74a838c5a 0x1cfc1464a858cfe) (w 0x1fc652887f08e7f 0x294631f86b7143a 0x2882543c4e50ca5 0x278a510c6e70b22))) (q (q (w 0x1e6c2a44a899476 0x171c3cdc7a70dce 0x21b443c80189517 0x5940b4815f10f3) (w 0x250c4f7887e951b 0x21f2547ca8d1162 0x27be49f88ad13de 0x2264548c69d06dd)) (q (w 0xa1a549c225044e 0x107254ac60f0642 0xff254bc2090772 0xf441fe4a998df6) (w 0x2a7604c81929537 0xd5a54fc4470a81 0x1b9c52543578df6 0x29061e88a409497)))))) (q (q (q (q (q (w 0x1d44550c3d106b1 0x2a641ac4aa38dce 0x28443f64a9987a2 0x1cbc3f087648fdb) (w 0x2a9e5518760954b 0x151a554c43d0bb9 0x1e842a34aab8b36 0x166c1ac87570dc6)) (q (w 0x1f843ce4aad87a2 0x151c558c7f5155f 0x2ad61ea84009567 0x1eac55bc7e10ef9) (w 0x171c55dc47b1573 0x1d4e3f08752957b 0x2b061ac8abf8fea 0x1dc3fe4ac38d6a))) (q (q (w 0x177415c863a958b 0xae41444ac78bb2 0xa6a564c63b0566 0x1f843974acb877a) (w 0x2b2a567c7cf159b 0x1e742a34acb875a 0x1f643c446df8dbe 0x2b46199834c8f3b)) (q (w 0x1762569ca4b0f4d 0xe241a54ad58c6a 0x28d62d18a3495af 0x7bc0f5838107dd) (w 0x1b6636d86d895b3 0xa6a36dc33701f1 0xd341a583eb056a 0x1e8256dc3331386)))) (q (q (q (w 0x2b763ab87a18f62 0x105a52ec11d14b9 0x28c41fe4adf87c2 0x170a571c5c315c3) (w 0x13fc2e44a139426 0x2b7656e835c95cb 0x1e024e5c1471395 0x1b943864ae78f62)) (q (w 0x171a574c18d0e1b 0x13bc2e44aeb8a0a 0x1b44367800495db 0xb6c16a84148d9f) (w 0x27064e0818c8da3 0x62a577c1ab03d9 0x168c43f4af180e6 0xccc1a44af38b36))) (q (q (w 0xdc61b8872e95eb 0x1d62397c6e50e69 0x2ae423b47358dca 0x181423d47598b92) (w 0x2be603c8af789fe 0x2bd2372c6e50e9d 0x2ae42e4474f847e 0x1d66280875895f7)) (q (w 0xa3257ec4ff08e9 0x1e423c473b8e76 0x1e263c4849495ff 0xa6a580c3a50535) (w 0x1f421ddc3bb0756 0x2c0e3d687d18fa6 0x276a15ac2b50695 0x1dfa4edc14507ba))))) (q (q (q (q (w 0x2c16384877f8fa6 0x2a62583c0ad0581 0x1e5c29d4b098712 0x1d9420046dd8dba) (w 0x1e403a88049617 0x2c3e4df85c8961b 0x18dc2ed4b11831a 0x2c560a2835e9627)) (q (w 0x2c5e1af89d50315 0x1258cca230e09 0x2c52364c6cb0d92 0xf9c20946cb87ba) (w 0x2b7656e854a962b 0x1c24398c7d30e61 0x2c760a4818a9637 0x1c1a58fc2010825))) (q (q (w 0x2c863b287078fc2 0xf3c1af4b23830e 0x2c9e2cd8a12964b 0x6323cbca110f2d) (w 0x111c2ee4a1180de 0x100c590818a9653 0x2cb603c818a9657 0x1ebc597c59b0b85)) (q (w 0x100c3b386e38dc6 0x1b9c3a8835c8f5f 0x2cc62c885568dcf 0x1532599c0ad01c1) (w 0x2c140c54a2d945a 0x2cd618e80e0960b 0x1ad259bc3e703dd 0x236a59cc3d50b46)))) (q (q (q (w 0x6a407c4b3b8b36 0x2ba43d94b3d823e 0x2cfe51885c895d3 0x14aa5a0c08b01b9) (w 0x2d0e07180db0976 0x1d445a2c7f30e59 0x27d61ee89f48ea3 0x66a5a3c52f0aad)) (q (w 0xbe42014b49813a 0x2c061d78b009697 0x10025a6c073102d 0x2b3c139435786ae) (w 0x2c8e5918402969f 0x100a5a8c52f0a81 0xf5435a4b53873a 0x2c6c0c64b558b52))) (q (q (w 0x1e4302827316af 0x2d6e03c827296b3 0x106c20b830d1601 0x1a1c156834896bb) (w 0x11ea5afc2b30d5a 0x18fc3584b618a06 0x6840d18a5896c7 0x68e3f886628343)) (q (w 0x5f25b2c7e10fe9 0x15625b3c009000e 0x1a740b88b698a6e 0x2db60b8895a96d7) (w 0x204603c80731021 0x2dbe1d989b11601 0xa6a5b8c7b10f75 0x152a1d3c3a7076a))))))) (q (q (q (q (q (q (w 0x1e021dac5f1143e 0x17c1b7478196e2 0xe44ad4a1f80ba 0xccc1a58af501de) (w 0x19243258a5896e3 0x2dd63f087ce96e7 0x2a141b682db04c1 0x169452c4b778d1a)) (q (w 0x12bc31283d707b6 0x197c35986b1099a 0x1f843e687f50cc6 0x17c43da87b70fe6) (w 0x198a5bcc63f049e 0x15940dc4b7b8f9a 0x2dfe028819896fb 0x49c0cd802f0699))) (q (q (w 0x2e0e31f85ea9703 0x106c20e83e5074d 0xa6c1d38ade970b 0x2b7e5c2831b061e) (w 0x17b25c3c63f0cbd 0x2d943db46b98d72 0x107418d8a0496cb 0x1f4c3dc4b89882e)) (q (w 0x2e2e28985ce8f73 0x2a4a5c6c5b10b9d 0x16bc2e74a9382d6 0x2d143da4b8f8a26) (w 0x263c2d4888c8f6b 0x6640168194968b 0x2e4e09183509723 0x106a3becb750ef9)))) (q (q (q (w 0x2c045028b7585aa 0xc645024b95875e 0xb925cbc417083a 0x28141868b998186) (w 0x2e5c1d78b01172a 0xf9418d829a972b 0x2e6e20b841d07c2 0x17ba5cec9cd0fb5)) (q (w 0x2e742a44b9f8896 0x15dc2be81369743 0xa6a5d1c007001e 0x6ac1c34ba587c2) (w 0x2ea65588548974f 0x2eae016802f06a1 0x2eb630385fd12cd 0x1a445d7c6931301))) (q (q (w 0x2ece31686ac9763 0x25da5dac6ad1361 0x17b25dbc97d0c7e 0xb5c5354bb98c7e) (w 0xd2c1a8833514d7 0x4ac2a04bbb883a 0x2efe3458348977b 0x1a2c1a64bc18bb6)) (q (w 0x2f162978bbc9787 0x2f1e30485250ced 0x125e4c4c70165 0x29c0d046d98db2) (w 0x25fa0d0c1c70392 0xb8c33a4bcb8d2e 0x11f25e6c30f0836 0x11442f84bcf80ee))))) (q (q (q (q (w 0x2f4e4fa888a97a3 0x38a5eac0c303dd 0xdec1f94bd7817a 0x2f6614a83c287e7) (w 0xdaa5edc2430699 0xb6c1b74bdd85be 0x28325efc3331386 0x19ec3564a0d8c7e)) (q (w 0x1a8c5ef829a97c3 0x1df423d4be38cf6 0x1df6281863f0cc6 0xfce4e18bdf07e5) (w 0x5fa15ac2b50699 0x28325f2c009000e 0x1da2506c5a907aa 0xb740f747698ed6))) (q (q (w 0xda25f3c3ed06d2 0x11442f74be985aa 0x16a45d48b5497d7 0x4ec0b1888b1753) (w 0x2f7c56d83f297db 0x210a1f9c3330696 0x13b256dc7fd05fa 0x11441da4bef818a)) (q (w 0x10f42a043b58c7e 0x204c17e897c97e3 0x814502841a97e7 0x3c003813697eb) (w 0x1ede3f087b697ef 0xa6a3f0c3531525 0xf12549c3b70752 0x106a5fcc28f052a)))) (q (q (q (w 0x15025fdc3e517d2 0xf9c1b44bfd8062 0x1fd42d486de97ff 0x1c763b5871c8dbf) (w 0x10d424a879d0edd 0x2d541ea8a3a886b 0x181c301896c8f3b 0x22340a8891e9803)) (q (w 0xebc18d841c9807 0x301e34185de980b 0x2eec34386190d59 0x2eee1d984170696) (w 0x3026199833702fd 0x194a131c22504c5 0x109c23446538c36 0x194630d865088d3))) (q (q (w 0x1122233c42708cd 0x8941324449884a 0x986112826084cb 0x91231dc6190c75) (w 0x186c54342458446 0x29ae1118a6a950f 0x18a2315c6150c55 0x88412b46298c2a)) (q (w 0x10de210843684af 0x117222cc42308b1 0x108c22d445d8846 0x193630b864c88b7) (w 0x8c2117c21f045d 0xef45af4231843e 0x2b2630c8ac896bf 0x2dda5cbc201172d)))))) (q (q (q (q (q (w 0x169c26a4b778cfe 0xed62fb83b489ab 0x2e525b9c61716e5 0x17dc3be4b958402) (w 0x2de62fc8b788efb 0x1236ac6d50009 0x1b4c00246cd8d9a 0x12e374804a800b)) (q (w 0xa32076c6f501d9 0x1ce414646d38e6e 0xa3639e828c8dd3 0x1252169c74305a5) (w 0x1e1c24a46f58f0a 0x1ce63c584948e6f 0x12d224ac78d0929 0x1e4426c44b58f1e))) (q (q (w 0x1fbc25a44d98fe6 0xb4e3e982d2896b 0x1c6a385c7b10e15 0x1ec4025471b8f62) (w 0x1c663b587188097 0x3b2379c76b0de5 0x1fa436940ed8ed6 0x1bd63f486f48da7)) (q (w 0x1ba2366c7eb0d99 0x1fac39b46e98fd6 0x1c863ec87208e6f 0x1dd239ec7d90edd) (w 0x1f1c00247438fb2 0xa363e3828c800b 0x1dc2377c7a50ddd 0x1e943bb476b8f4a)))) (q (q (q (w 0x1b563d286d48edf 0x1bc239cc7a50e71 0x1d7c39246f18ebe 0x1c463af87108e4b) (w 0x62395c75f0e55 0x127c00c475f92a6 0x10a62148018893f 0x62212c4250031)) (q (w 0x254400c47719142 0x107e20f80188eeb 0x62213c4270031 0x126400c442b8856) (w 0x129625280188933 0x623bbc8d50031 0x24fc00c47859276 0x1e2e49180188f0f))) (q (q (w 0x623c6c95f0031 0x250c00c478f92ae 0x1e9648580188f23 0x623d8c94b0031) (w 0x251c00c47c79066 0x1f6647880188fa7 0x623f4c80f0031 0x5c254401990ae)) (q (w 0x1fae45284a8802f 0x12a2006c00d0951 0x22fc3f540138026 0x1d7e45f875e8953) (w 0x1dd23b8c21d0ee1 0x228c20f4775917a 0x10ae114842a883f 0x1e123bbc8910eed))))) (q (q (q (q (w 0x22b43c347859152 0x1e2e44e878a8f0f 0x1e3a3c6c8cb0f19 0x22c43c8478f9186) (w 0x1e9644c87a48f23 0x1f1a3d8c8b90f61 0x22d43e947c7904e 0x1f6644a87d88fa7)) (q (w 0x623f4c8030fd1 0x10f424840199096 0x256a3f5c5250c12 0x26b40068013002e) (w 0x149422084908fdf 0x57421247f38c12 0x5744ad480382ce 0xf3c4f5480f82ce))) (q (q (w 0x212e39a835a9067 0x18c41e148578ff6 0xd441a685db066a 0x2286305823b1786) (w 0x8ec452c3370699 0x22fe53e83fc9173 0x2356480863f11f5 0xccc478c2390699)) (q (w 0x2a1412e84289217 0x9d456786649247 0x24ee17e80730a0a 0x105c18683191749) (w 0xf9420d493f883a 0x24fc549830d1287 0x251e552826e927f 0x36a378c6f10175)))) (q (q (q (w 0xd224a5c2d705c2 0x13fc23e49518072 0x255e58c853a92a7 0x11f24afc109031a) (w 0xfdc3634acf95f6 0xc64186829a95f7 0x2c6609f86ce8633 0x18fc5d2c24f0bd9)) (q (w 0x30362ca86b49817 0x303e27a84fb0929 0x1562608c11d0f0d 0x4140c64c138d0a) (w 0x305e2cb85c2982b 0x9ba60cc2fb0805 0x1f5a60dc221043e 0x5bc07c4c1d8e1a))) (q (q (w 0xcdc610c537183f 0x2072611c11d0352 0x309646389ad0632 0x5660ac80050dfd) (w 0x1f0639c87c10c55 0x3034613ca150b85 0x4fc1ad4c298b2a 0x5dc1f3836c9857)) (q (w 0x222c616c69d0666 0x1cc43f14c2f923a 0x30ce2ca85c29863 0x30d607f813d030d) (w 0xa361d1828d0eb9 0x2ca37cc0050df1 0x93c2f7475d8982 0xf742d186b6986f)))))))) (q (q (q (q (q (q (q (w 0x484099841e9873 0x30f623084889877 0x30fe2db85b50fdd 0x1a740bb8c418aae) (w 0x1b52621c52f0afe 0x5c3c54c4581fa 0xd72623c00d0026 0x23c072424d849a)) (q (w 0x20c5eb4c498156 0x312e27d85c897af 0x62a1ecc3d90d69 0x2c62626c0650286) (w 0x7dc3ff4b198292 0x5141ad4c4f8416 0x314e1ee835a98a3 0x5d451b4c55828a))) (q (q (w 0x31661e3841898af 0x1552536c17514d9 0x2f5c4ad4c5b8b6e 0x5d44ad4bd79892) (w 0x5e45b64c5d82de 0xb1c16586b296db 0x317e07d818c858f 0xc14630c6d30e89)) (q (w 0x1e4e37a879298c7 0xf5c1ac45098a12 0x319e199834a98cb 0x1e325ccc3ed1731) (w 0x45a634c17902e2 0x4340c641178df2 0x135c2f546f980da 0xec443444d789a2)))) (q (q (q (w 0xecc6334c6b8766 0x31be38687e698db 0x2bd2638c07904e1 0x1af448d4c738766) (w 0x248263ac91f120e 0x31de4ae89550d7a 0x1ac263cc45d08f5 0x31bc34f4c7b8c2e)) (q (w 0x31f6293867298df 0x1ac263fc07908f5 0x32062cf85c7099e 0x45a641c3cb07f9) (w 0xf4212411781d2 0x321e03c818c990b 0x2c72644c50108f9 0x941384b1d80ca))) (q (q (w 0x32362d185c29917 0x1a7a647c7e50d3d 0x270a648c7310fc6 0x4cc3c64c938d3a) (w 0x325e6378186992b 0x30c634f8c3104e9 0x32660c68b1b04e9 0x2dba64dcae70fc9)) (q (w 0x32125b7c3b31196 0x29f434f4c858446 0xdca64ec40314fb 0x16442aa4c9f82ee) (w 0x24c46234ca18276 0x328e2cf86b4988f 0x32962a084bd0b15 0x145c0f581d301c1))))) (q (q (q (q (w 0x5d405e80130b6e 0x31428b80e083a7 0x32a61238372994f 0x2e9a655c017084d) (w 0x26fc0c54cad8d46 0x320e1c78c82995f 0x32c617482f10e7d 0x5c00680130f21)) (q (w 0xf9420a4cb39312 0x32de3b48c82996b 0x9ca5ebc1f517ad 0x2fc265cc401154a) (w 0x5e42ac4cbb8242 0xff265ec69d08c6 0x2aec2e44cbf8ed2 0x286e50d83fc9577))) (q (q (w 0x1ad2660c24704e1 0x1d941fe4cc38ff6 0x27b451c4cc58e0e 0x3326590818c998f) (w 0x332e2c285730fdd 0x333662e8c3f0aa9 0x1d84667c9d306b5 0x9c2669c40119a3)) (q (w 0x93c1384cd58f6a 0x335666a85ee99af 0x336619282010831 0x4ec66dc44b0aa9) (w 0x62c4ea86ca99bb 0xf7466749d5828a 0x146c3f74cdf8e06 0x2afc4ee4ce18a1e)))) (q (q (q (w 0x1ab2671c6cb13bb 0x309c35a4ce58d46 0x33a62d1888c99cf 0x1ab2675ccc90801) (w 0x33b614d8acb0c66 0x313461a86f90d9d 0x31362168478986b 0xd6a677c0131909)) (q (w 0x33ce4e98cf187a2 0x1ce267ac7350f79 0x1e2267bc59f0b2a 0xd6267cc59f0b2a) (w 0x292c3964cfb8e6a 0x2a8e551872c9497 0x612518ca310b85 0x62a67ec7570e16))) (q (q (w 0x14aa58dc2731636 0xb8c5804cff89b6 0x8045cb8b9516ba 0xc6c187829a972b) (w 0x89c11183488637 0x4ec225855c972f 0x340e09b834c9a03 0x634682c9bf0b8d)) (q (w 0x4c409980189a0f 0x342e1d883509a13 0x34363d383c71431 0x32ae22f84631955) (w 0x26a400b80130f1d 0x344609084269a1f 0x27da667c3cf199d 0x1ecc2e44d138a5e)))))) (q (q (q (q (q (w 0x34260908d089a2b 0x123a585c7071615 0x290268bc0830a4e 0x121a520c2fb049e) (w 0x334a68cc48f0062 0xdc41394d1b87a2 0xf542d18a7286e3 0x347e09085409a3b)) (q (w 0xd2a690c24f1971 0x1cd4550495192a2 0x348e1278c0b0f7a 0x1552692c3cf06ad) (w 0x1ac2693c46302f2 0x18fc50ac5c3142a 0x17b43db87649a53 0x34b62c88a149a57))) (q (q (w 0x339a697c53f069d 0x1d441384d318b46 0x322269ac3591a67 0x13442e34c8980ea) (w 0xd6a268c4f108ea 0x154a69bc145079e 0x135c2e34d398896 0x3186630830289af)) (q (w 0x34ee1e6825306b1 0x1b5458c825506b9 0x17aa69ec73f0e76 0x135c267c4cf0996) (w 0x38c01580e089af 0xbd617a84029a7f 0xdaa2d0c5a10b8d 0x5145924d4184b2)))) (q (q (q (w 0x163c24d8588964b 0x163e51787e48b13 0x2ca6a1c5010b8d 0xae07080e30056) (w 0xda26a2c4fd0b89 0x35261238d478276 0x173a6a5c0b301c9 0x353e2d98d4d8a1a)) (q (w 0xfc61f8829507e9 0xcc26281db0165 0xce06e80e30562 0x66a0edc4e308d1) (w 0x2eea1fac093024e 0x3c0514d518d7e 0x250a09cc1990272 0x2e6c1d48a930636))) (q (q (w 0x354e3e8865c9737 0x28a3bec4510ef9 0x14a428f8013001a 0x355631786788a3f) (w 0x237a6abc4511579 0x1440cb4d598bf6 0x168c4374d5b86de 0x1e6e3cd85c29abb)) (q (w 0x171a6afc16b0aad 0x1af45cd4d618b1e 0x358e045819a9737 0x35960b58a850ab1) (w 0x10a26b3c5050cc9 0x138c2334d69810e 0x35b60b081989ad7 0x17226b7c07f03f6))))) (q (q (q (q (w 0x1eb26b8c6631606 0x5a40cc4d539aa6 0x356446b4d7380fe 0x654027819a9aeb) (w 0x35e65e185dc9aef 0x2c9a6bdc60111c9 0xb8c5ee4d7d88a2 0x5b40b9877697bb)) (q (w 0x360629785589aff 0x9826c1cb650bd9 0x91c1b44d8580b6 0x36260a685489b0f) (w 0x191422684d509b1 0x1540be44d5939a 0x5f63f8865c80ab 0x136610083190825))) (q (q (w 0x35723f8c03501b5 0x1d43be4d5d87ce 0x36364e6854a9b17 0x9826c7c3e114d5) (w 0x2bd26c8c36905aa 0x1dec23d4d8f9b1e 0xda402b81ee9b27 0x2ac65588b629b2b)) (q (w 0x24fa5b2cb650d65 0x14942e7493f842a 0x366611083589b2f 0x61a6cdc14d0a95) (w 0x32124abc10912ae 0x36761a8834b066e 0x10026cfc107030d 0x42429d4da1879e)))) (q (q (q (w 0x3696078841e9b47 0x369e2cd83d113d1 0x1e8a6d4c4231b35 0x4a46d2484b9096) (w 0x36ae2ce879a9b4b 0x29e44aa4dad82a2 0x181c300806311a6 0x108c23a84770be6)) (q (w 0x1a4c49e4a798842 0x36c6348895c9b5f 0x2bf26d9c69511dd 0x2bf621084230c02) (w 0x2e766cd8b9d0d3d 0x7ba4f8c42313e1 0x8ec1a840cd819a 0x36de3fc86b49b6b))) (q (q (w 0x108c555859b13d1 0x242449089e987a2 0x91c11d82809b73 0x1a7c1ac88ef0be6) (w 0xe3442a4dbb8d2a 0x37c07186e9039a 0x203405c80970dda 0x28bc2e384ef01a2)) (q (w 0x227c2498dbb0fca 0xb9c39a8001129a 0xb2405a83fd0542 0x10040ce871d03c6) (w 0x170a05ac3cf0ed2 0x1a7c05cc7e5145e 0x234c1ac826901a3 0x1da439a8401016a))))))) (q (q (q (q (q (q (w 0x168c1e78cc3079e 0x2d6490894510ee 0xe340ab86fd0e75 0x10041ad8d3b0542) (w 0x1f9c3b4873507fa 0x24e44a485fb0d3e 0x2f142c1843d10aa 0x1a544ae893d11de)) (q (w 0x253444f86910d26 0x77c0c080030002 0x248405a83d11282 0x648489451b72) (w 0x107a001cc9b08f1 0x24f205ac017001a 0x1a44349895d0aee 0x6e2000c001039b))) (q (q (w 0xd420f1c37f0762 0x369420f81e30486 0xd2c1d98db083c7 0x78e6d281e301ea) (w 0x1084211860708f1 0x234c2fe89488593 0x1bf615c82448927 0x65a38ec1fd0329)) (q (w 0x108c61b4cc3813a 0x24f40f188ee986f 0x159400086930d2a 0x78e64d869e8003) (w 0xb2603c86070592 0x24e2135c26b0d3d 0x1a4c49e82c917e2 0x234c121841f01ee)))) (q (q (q (w 0x1a4c49e8c3b1b6a 0x3de348895d0766 0xcd419b85830371 0xecc61d80f7069e) (w 0x1a44349895d127a 0x3362d980cc81ef 0x4418856501ed 0x1f6c4e68d9a8003)) (q (w 0x60008db281ef 0x2b5e4908ad707f9 0x1aac49c843d0bc1 0x17ec4a44c9b95fa) (w 0x10f46d2c9391a77 0x18b46ddc5e11b73 0x8ec1a78c9b12aa 0x2adc34f85f30926))) (q (q (w 0xf4456b87650fbe 0x7344a28693127a 0x36c400089211212 0x66d980f501e2) (w 0xd2a078c58310a9 0xdfc6d980f59876 0x15940de81b9070a 0x3c40008693127a)) (q (w 0x66d88693127a 0x108421180750eb1 0xe1628a85ce81e3 0x15623acc9e5030d) (w 0x6524f2c55709c6 0x1d642a54ad78426 0x326e1e78ce68eb3 0x21542e18a251b45))))) (q (q (q (q (w 0x15fc2c28945127a 0x368a512c4210af6 0x15026dec7631446 0x33441fe4dbf897a) (w 0x370617c840099a3 0x25626e1c3d113c5 0x1742ab40018002 0x30dc4a44dc58aa6)) (q (w 0x11942aa4c379502 0x4c6e4c1751b8f 0x1c6c3ab4dcb836a 0x373e31685da9b9b) (w 0x62a6e8c05b0ab1 0x10f42ec4dd380ea 0x2ab61278aac9bab 0x20344aa83230ced))) (q (q (w 0x13bc28084ff0c7a 0x108421184750bd6 0x37660a6818a9baf 0x2d8a6edc59b1471) (w 0x1a4463b4ddd8b36 0x31dc31f89489bbf 0x1e843fc86910d62 0x3786211859b1556)) (q (w 0x1a346f1c6a90695 0x37826f2c12b177a 0x3786484895913d2 0x24f46f3c43d16a1) (w 0x168c43b4de98d26 0x37ae2e1859118ae 0x37b6484873519e1 0x61c07d8de91b49)))) (q (q (q (w 0xf441ad87570e16 0x25046f687e70d3e 0x256441889091bc2 0x2bf430081e29b4b) (w 0x2bf62db801283c7 0x118c2aa857f0aca 0x21dc0ba81e31272 0x257463b893d07ba)) (q (w 0x37b64a786910d26 0x78c6ef4def92b2 0x78438d8db69bbf 0x164462b4db78b46) (w 0x21dc42b8df18d6a 0x37bc6ef89391b6e 0x2504000819d1b4a 0x36964ac89091bc2))) (q (q (w 0x31dc6dbc5f51291 0x37c26f7c69f0d22 0x21dc6ef89391bda 0x37bc3ed89ed028a) (w 0x37b634989589bbf 0x6e26f7c4650ab9 0x4a6f8c6a30ad2 0x253c2b2857f1b8e)) (q (w 0x37b449e813b1be7 0x377c1fb85bd0d8a 0x37844a088311b4a 0x37d6000890912b2) (w 0x4c362857f1b5d 0xfdc6fa85670b6e 0x36940a288771bbe 0x2564000894f1062)))))) (q (q (q (q (q (w 0x37844a085bd1212 0x4c2328c5a9b4b 0x4ac6df8565036a 0x14bc2c1869511de) (w 0x3c4a78693127a 0xfdc362894102d2 0x6d26efc5bd12b2 0x15fc2aa856715fa)) (q (w 0x24e257ec00f08c6 0x24f42c18afd03c6 0x253c3528c770d26 0x28142094df582d2) (w 0x377c6fa8db09bef 0x2bf26efc94112b2 0x369257ec1690b06 0x36960008de11bbe))) (q (q (w 0x36c25bec37f16f9 0x1ab257ec94f15fa 0x160c6f8862d16fa 0x78c4aa869112ba) (w 0x36bc0078afd1272 0x2bf66d289590002 0x27a449081fd1775 0x1a544ae88ef0256)) (q (w 0x377e49e88a30d22 0x27c43d1873518a5 0x37b46ef887702a2 0x24244ac8afd1282) (w 0x1f6c34f4afd9b4a 0x25741d98db498a7 0x2ae453c4ddf8d22 0x105253cc5011a86)))) (q (q (q (w 0x2e540d9837f0702 0xc840988a79101a 0x78c46989551bbe 0x6ce4a788a30592) (w 0x183c54a805f1a2d 0x37ac4a04a798112 0x1f944e68a2f13e2 0x25542fa869f0fb6)) (q (w 0x2e5443b894914f2 0x289a4f8c94f1146 0x1a7c4a085f308c6 0x1eac4e687df1b52) (w 0x17c2474a278f4e 0x14144aa860f152a 0x203451385c709de 0x6cc49c808913e2))) (q (q (w 0x9ac56e480d801e 0x36a44e489cd0fb6 0x2fc2135c423029a 0x14bc386806318be) (w 0x170c4a087b3144e 0x24e440688d304d6 0x315a0d9c00f0366 0x6cc6d9426b8b6e)) (q (w 0x5d46f941b39062 0x36c42c885a310ee 0x20342cd8940901b 0x25620d9cdaf0366) (w 0x1614009480d9b62 0x253c2ae846513e3 0x5d46f886850cf6 0x15a400786a30376))))) (q (q (q (q (w 0x29e42db89f094f3 0x1a8c2b48df10376 0x36ba0ddc00f129e 0x289400945698b06) (w 0x159c2b481b50b6e 0x6d6007894f0b22 0x1ab42b284c31b95 0x3c5be800f129e)) (q (w 0x20c440681bb036a 0x44ac8da515fa 0x6d640689590ad2 0x24840da89e91281) (w 0x46d28afd0366 0x2512000c90912b2 0x25646d780010aee 0x19ec3428dc48003))) (q (q (w 0x7846e6835a8367 0x6ee2d88c56836b 0x15a628c843b0911 0x64ac80011b61) (w 0x3e24f4c3210cf1 0x57c08c83370a6e 0x156c53f801293e3 0x29e6351831a944b)) (q (w 0x106a05ac0130169 0x339253fc28105b6 0x253c05a4a958c5a 0x2bf60b48dc6816b) (w 0x28925bec0930fe5 0x21c0b484630ad2 0x289615f863a8ad3 0x1f6a62fc53317e1)))) (q (q (q (w 0x140c3314c37986e 0xaf431d4ce585fe 0x36960e689589a2f 0x1d926e3c5351b89) (w 0xbec3314dcb956e 0x377e1e886b29b9b 0x1ada6f0c13b06b5 0x369c6d44deb942e)) (q (w 0x37ce2cd89ba9be3 0x37d629180af01c9 0x182446982c91271 0x137c3384df98c16) (w 0x2d46fc8dfb8cf2 0x2a54350857f0636 0x253c451862d1766 0x37f66f6893d12b2))) (q (q (w 0x31dc6fe83b31b65 0x248432a895912ba 0x17826fec9590d22 0x1a444ac4dff888e) (w 0x1a7c2f98dfe9c03 0xff43b287df0c5a 0xe24700895d07a2 0xb24469823901ea)) (q (w 0x344c49c89091bfa 0x3d64ac8ded127a 0x24f434f85f31651 0x3182701c9591bda) (w 0xe34163894d113e 0x1004150858310aa 0x195448483d107fa 0x3c46fe8ded127a))))))))) (q (q (q (q (q (q (q (q (w 0x25646d289450592 0x380c3f38769101a 0x8e44f680f50d16 0x344c49c82c911a6) (w 0x3c64ac8ded127a 0x257411c862d1bfd 0x1a7c34885f30926 0x24f44ac80f10fb6)) (q (w 0x8ec1a740f19bda 0x26e434f83890926 0x256448487610fb6 0x307c09d8877199e) (w 0x3c420f833701f2 0x37f448480011876 0x3c66f6893d0a5e 0x183c0448aed091d))) (q (q (w 0x3d66d2894508c6 0x315c406c5910b85 0x25144ac82c91272 0x1aa41a7489f9b4a) (w 0x34ec4a4853f1bae 0x176c2f089390d16 0x227c469823b01ea 0x257443b862d1bf2)) (q (w 0x2b9c51786911a6e 0x37f44ac89090fca 0x37b449e8da5128a 0x3c654089d301e2) (w 0x124c2f9823b1b75 0x1a7c348895d0c5a 0x24f44ac80f101eb 0x1f6c07a40f19bda)))) (q (q (q (w 0x37b449e895901e2 0x3c46f8894081e3 0x36944a28dfd1212 0x1222078c9591b66) (w 0x118421e8a2715da 0x2d434a88ef1876 0x38044ae857f0ade 0x78c49c8693127a)) (q (w 0x251448480f112aa 0x323a07ac9591b4a 0x634469870b0c06 0x30ec07a80630112) (w 0x25540f1893901f6 0x24f434a88ef01e2 0x36944a289590d26 0x1f6c6db869e81eb))) (q (q (w 0x37a44a08da9139a 0x25540f1893901ea 0x36944a2890901e2 0x2f146d940f192b2) (w 0x78c49c843d01eb 0x20c44ac8da5128a 0x10f424341e381e2 0x124e22f850f0c12)) (q (w 0x3c441880f512b1 0x227e327867081eb 0x8ec561824f11a5 0x21dc2ed894907ba) (w 0x15642c885b70cfa 0x27c424f81690aaa 0x2424451869511de 0x3c441889590002))))) (q (q (q (q (w 0x234a43bc9550c5a 0x17cc305869f186e 0x3272484c9591212 0x31dc2fd88ef072a) (w 0x19bc4a489f105ce 0x139426d841f0ce6 0x111c484887708ca 0x18b4249893901ea)) (q (w 0x215435289590002 0x14bc07888310b06 0x15bc05a81e312aa 0x108c59340018afe) (w 0x36944a280011282 0x2d626e84888003 0x3c60b48555010e 0x36c207ac129153d))) (q (q (w 0x170a000c9590002 0x119c2a941e38b3a 0x36fc2c584a10ac2 0x25640008dae90ab) (w 0x21de29a85568003 0x194a484c6890bb1 0x1bf42ec494d85b2 0x317a37ec6890bba)) (q (w 0x21c0cc4a278236 0x242261bc167183f 0x4ac1a58bbd0d56 0x257449e88ef0666) (w 0x434886930d2a 0x59c6ad4c3b92b2 0x65c0438b7698c3 0x1a54477812b177a)))) (q (q (q (w 0x36ca63bc0011146 0x4a45f8868d17b6 0x289c63b8167083e 0x256461d860d0002) (w 0x248a63bc9591b5e 0x15040cb85330122 0x36ca491c0011146 0x1a4c49e89230256)) (q (w 0x248e4ac86550c22 0x65c542805116ed 0x4451812b177a 0x182c349893d1b66) (w 0x31dc61d892312aa 0xccc5ed492392b2 0x1a5449e88ef0252 0x57420f80010d26))) (q (q (w 0x2564000892302ce 0x255634e83729247 0xd325bbc5610b71 0x14c6b24c3b8256) (w 0x16e263bc69d00a2 0x1a745a3449b8936 0x2aac34e8940991f 0x1a54477812b07e6)) (q (w 0x1f6c4e681cd128a 0x253c45184230d3e 0x31b20e6c3f70002 0x7344908db30256) (w 0x25640008e0112ba 0x248c6dc8958839b 0x111c40141cd839a 0x248c00088a3039a)))))) (q (q (q (q (q (w 0x8ec08c834c839b 0x7346f6893c8847 0x228e15b8244839b 0x2b42490c1ad070d) (w 0xb2441849238476 0x23c24442c9839a 0x3400b8786999f 0x1e1a69dc97b0026)) (q (w 0xd226adc119024e 0x291a6b2c23b066a 0xf6c52c4a47860e 0xf41224da587ae) (w 0x36be1df88529b53 0x1a7a5f7c51117dd 0x5c3e34db18c02 0x36ce420800d0026))) (q (q (w 0x4a1c0c3810371 0x26826dbc50d0a32 0x343a6dcc5fb0c02 0x9fa687c9a9001a) (w 0x7aa6ddc039005a 0x18e42ef43818702 0x54c126822e8c73 0x1cfc39d86d50e42)) (q (w 0x375e2cd8548845f 0x5443ab87a10a91 0x2d524f5c9eb1bd3 0x223a6f6c76113da) (w 0x1dc26f8c5fd1246 0x2f6a6fcc34b01de 0x5743b88dfd824e 0x61a6ffc33302ce)))) (q (q (q (w 0x11444e54cc5998a 0x13fc55d49cb80f2 0x380e11f83489c03 0x33aa6a0c3e51a81) (w 0x2faa675c07305f2 0x5ac2ac4e058442 0x23045dc88b69c0f 0x17cc11086091773)) (q (w 0x87c1108c709c13 0x223c3058bb898e3 0x88470488a718e2 0x2a043f3872f0be6) (w 0x4cc4784bb98fb6 0x296e0bc8a5a91e3 0x37e2704c6911189 0x8ec6394df992a2))) (q (q (w 0x383634988aa9c17 0x22ba707c6931189 0x1a7c5e287e50dc6 0x383c4558c3b0baa) (w 0x20942f988c50666 0x38445dc869e9c23 0x306a5dcc5f3118a 0x15dc4554e1185fa)) (q (w 0x84c4124e138d26 0x9c446080731736 0x200410f82211c22 0x22ec10e86bf127e) (w 0x384e70988c49c2b 0x2ee44598e091192 0x385e0958e0c9773 0x23c47064e19918a))))) (q (q (q (q (w 0x23140908e0c9c37 0x23c470788aa9c3b 0xdbc12e8e1d0ee2 0xb41424e0f8666) (w 0x2ea444d4e1d8472 0xa1c43583471b1e 0x13c0b988af050a 0xd8c70e877102f2)) (q (w 0x3bc09d8bb91176 0x16c70d8770868f 0x383c077834706d6 0x28221a3c8c50666) (w 0xd9c70e8771009e 0xd1e1a38bb901de 0x2b2c504c6911191 0xd2446288bb043a))) (q (q (w 0xb5c1404e0f8666 0x2ee4707825906d2 0x51c5d44347868e 0x248c11d83469c1f) (w 0x386e707886a868f 0x231470fcc6d1411 0x18f45cc88009c43 0x306c2f682e705f2)) (q (w 0x1f9c3ed872f1502 0x2094707869f10d6 0xda4710889b1bfe 0x22bc1a3888f0442) (w 0x231445b8df10d3a 0x19cc2eb848a9c47 0x112c46088010a4e 0xbec17c8063114e)))) (q (q (q (w 0x306c1388c710bde 0x1f9c3ed872f1502 0x223c10f82210d3e 0x389470f889a9c4b) (w 0x23146f883471772 0x19cc01a8bc89c3f 0x644293820701be 0x18c45388c11002)) (q (w 0x9c470282fb05f2 0x1f6c3978a811836 0x388444d869f0fce 0xb541b38e1f104a) (w 0x87c11082df05ba 0xa3c1a3888f1772 0x1a744578333069a 0xd9e46288b71be2))) (q (q (w 0x226c45fc8bf0d3d 0xd9c71183c707ca 0xd2c45b83891be2 0x20921b3c8c50666) (w 0x2f261b38bdf1bfe 0x38926f8c2d71c49 0x22dc6f8836b05aa 0xd344648c6d1136)) (q (w 0xccc5ee8bc90d22 0x23145dc834706ce 0x2f262fe88b686cf 0xd1c44788c506ce) (w 0x1dc40998e0c86cf 0x23141b380ef04be 0xe246624e0597be 0xf9444d8df10692))))))) (q (q (q (q (q (q (w 0x2094702836b078e 0x2f745ef813b1bfe 0xd9c07d8bb90666 0x223c46288b70bfa) (w 0x2e6402a4df1868e 0xb9c31e880105ca 0x62460d85ed00e6 0x1f6c386872f1502)) (q (w 0xd94077869f0fce 0xd9c07d82210276 0xd1c44788b70bfa 0x23146f8869d0302) (w 0xfb470d889a80ab 0x22bc02a836907ca 0x209202acdf10d3a 0x23141b380551c2e))) (q (q (w 0x4cc090877080ab 0x15412f86931156 0x1f1202ac8c506ce 0x324463843658e86) (w 0x1dc63168a0886cf 0x23141a38bc9111d 0x18c70c81968f8b 0x1a7c3f3872f04e2)) (q (w 0x1f1410f8221118a 0x2e666ff8347111e 0x1ac2638c6bb1411 0x1f6c4f688b30b36) (w 0x200429386730c7a 0x87c110827100e6 0x306c17d88c105ce 0x1a7c44d87e70e5e)))) (q (q (q (w 0x1f144128367114e 0xd1c4478b99118a 0x149c33c8c711772 0x2ee444d82fb1182) (w 0xd9c4538c1b05ce 0x2e6441280731002 0x1a7c3f3872f04e2 0x223c3e2821f0442)) (q (w 0x2822638c8c5068e 0x3444624a099c2a 0x2824459859b0f8a 0x1f9c3978c711413) (w 0xd1c44787c50d3e 0x1cbc5044c71918a 0x223c3e2869f0fce 0x2302504c8c5068e))) (q (q (w 0x37c644d82fb0ee2 0x1cbc60d8c711412 0x1f14462869f0fce 0x37e2504c347111e) (w 0xa6c1f089c302f2 0xccc57a82b918e3 0x15445d8b010d3a 0x1cbc60d8df1043a)) (q (w 0x1f14462869f0fce 0x28244578347111e 0x18f42f688b69be3 0xbec46085270ce6) (w 0x37e617382211136 0x2c0457a823f18e1 0xccc45d821d1bf2 0x1541a3888f1772))))) (q (q (q (q (w 0x22bc6f8869d0f8a 0x1cc45388011412 0x9c45cc882506ce 0x1f6c3978a811836) (w 0x87c110869f0fce 0x1f141a3888f118a 0x87e039818c80ab 0x22da1a3cc770331)) (q (w 0x88455043678bf6 0x1d543dc85ec8f8b 0x2e66346834c9413 0x314a5dcc5f5116d) (w 0x37c65508c7193a6 0x37e644d8bb90442 0x2ee63168bb91181 0x105a6ffc23f1625))) (q (q (w 0x37c444d4e0583fa 0x2f265e4869e9be3 0x22aa706c3b31765 0x1dc444788a71416) (w 0x2f242f983670d26 0x29e420a43678d3e 0xecc45d821d1c1a 0x274c3ed83668ee3)) (q (w 0x1dc41e38d991417 0x1dc64628055112e 0x1dc444d8a0b0f89 0x1dc64628055112e) (w 0xf1c5dc8c711b31 0x291c34384150d5a 0x87411d8d650692 0x231402a88971176)))) (q (q (q (w 0xb9c20a47c58766 0x1cbc6cc8c1b078e 0x2f2430187e70e6a 0x225c1d987c5111e) (w 0x23143b888c100aa 0x230402a88971bf2 0x2f023b8c8c50ee2 0x2c7a3e2c23b0c1a)) (q (w 0x384460d880105ce 0x80457588009417 0x200459888ae9003 0x1a344128413029a) (w 0xd240958a470d02 0x223c11d8db51aca 0xf7409d886b1416 0x28bc6cc835d078e))) (q (q (w 0x1f9c3f287350e5e 0x231434988ab0d3e 0x22ec10e82210766 0x384c4598055112e) (w 0x20063db85ec843b 0x20964f1863f1b05 0x225c1e888b70442 0x87610e889b00aa)) (q (w 0x230435e8df11189 0x15444b8221043a 0xd9c363421d8ee2 0x1f6c3b88e13118a) (w 0xfdc1108aa113a6 0x1f1202ac055112e 0x180444788a71772 0x1af446088c50c06)))))) (q (q (q (q (q (w 0x226a110c7710766 0x15610e822100aa 0x112210ecabf0d65 0x16445b14221897e) (w 0x12fe28085c886cf 0x1dc6109812b1691 0x37da3e2c5331975 0xe946b2486b83fa)) (q (w 0x15470488c8911f 0x225e042819080ab 0xff244dc6951189 0x13bc2e348a787aa) (w 0x22be048819a9157 0x173a459c06304e1 0x22ee10888b78a52 0x15602a889b1125))) (q (q (w 0x28920e6c1cd1061 0x4ac6ad44c7898e 0x224e34e8a5a9063 0x147a3e0c6150f81) (w 0x181c6ac451f8a26 0x23061838a7e9137 0x1352462c6bf127d 0x7d40e944d58b4e)) (q (w 0xcbc147833083a7 0xcc619b8422865f 0x1352211c5250a3d 0x26c40e44d589e6) (w 0x2244ad451f91ce 0x3bc5b448c991ce 0x282e1198c72927f 0x289602a81051889)))) (q (q (q (w 0x35d252dc01719dd 0x2b1441a4a79975a 0x19413848119022 0x93c1ae4a7f84a2) (w 0x2ecc34185da958b 0x13bc23d4b1f8c5a 0x11440a0854a9663 0x279e4f381869693)) (q (w 0x17b25b4c37706b1 0x11442f54bb98596 0x2f260a681889783 0x2e862d48ba10d3d) (w 0x344260dc4510a95 0x7cc0dc4c458266 0xd7265dc1ef03e2 0x1bdc08a4cef829e))) (q (q (w 0x8c208ac0550d92 0x49c6b146f7853e 0x57c08c81949a23 0x356e109819a9ab3) (w 0x65c0fe885517c9 0x1a0404880070336 0xd441d883b30666 0x1a344fb812b0472)) (q (w 0x1a444d6485591e2 0x1264252858a9ac7 0x360e2d485489aeb 0x96c13f4d9982a2) (w 0x37de348899a9be3 0x36d26fcc6911331 0x37c414d4e098256 0x35d42538085148e))))) (q (q (q (q (w 0x89c3468337194a 0xe941d8823b069a 0x4ac70483af0766 0x5c3f4485590aa) (w 0x35d640d8013001a 0x197433182a30f81 0x285e50b8b629be3 0xd6c1ac804702ad)) (q (w 0x383609088b89c13 0x384602d805f0aa9 0x384e02780530aa9 0xd7a0d1c1a30d6d) (w 0x333a70ac3dd02a2 0x16943584ccf887e 0x360e0a38d829c2f 0x1542d285a714b1))) (q (q (w 0x68602a81a09c33 0x2dca5bcc05516f1 0x1543644b7380aa 0x1602a80048d93) (w 0x1b62366c0550d99 0x15436746d980aa 0x1b5602a86d48d9f 0x1d0239fc0550e7d)) (q (w 0x15439d474180aa 0x1b4e02a86d28e77 0x562374c0550dd1 0x15452c415980aa) (w 0x32c602a8cb094b3 0xa32631c05518c5 0x15461a428d80aa 0x45e02a8116986b)))) (q (q (q (w 0x34f258cc0551631 0x1546d24d3d80aa 0x15602a822e9b4b 0x8be36a872904ad) (w 0x207a70dc09704fd 0x1fea70fc9710a02 0xf5459c8cbf997e 0xae415686729673)) (q (w 0x1bae36486ea9c43 0x13fc331407d80fa 0x3400987d29c47 0x1252712c995002e) (w 0xf246584e278db2 0x155a714c3fd0806 0x38ae29b869d02e2 0x38b635686a10b0d))) (q (q (w 0xb4717c4b70911 0x216a21cc4391b7e 0x64a718c10f020e 0x323a719c1691c26) (w 0x119c2aa4c8f82d6 0x169c22685469c6b 0x55636681549c6f 0x45271cc14713cd)) (q (w 0x164c3c4411581d2 0xb2c32645938b32 0xd6c37d89b89c77 0x10bc71346fb879e) (w 0xc401d819a9c7b 0x1a544d64e3f8892 0x26a419088e29c83 0x391634889b09c87)))))))) (q (q (q (q (q (q (q (w 0x391e30c861f0d59 0x186430f86911769 0x30c25dac4050816 0x1a4c4d64c3180ee) (w 0x392e3468bbc9c93 0x4ac6bb834b1b3a 0x393e349897a9c9b 0x1a044a84e51935a)) (q (w 0x395634a88fe9ca7 0x1d461ac875104e5 0x395e0ae81670ebd 0xd62720ce4111fd) (w 0x17f47214e59849e 0x27b44f14e438bea 0x187430c8dd49cb7 0x2ed65da89ac9bab))) (q (q (w 0x1ab272ecdd51c9d 0x1a544d888ff0766 0x397e30c861f0d22 0x1af47224e61935a) (w 0x39964d68e611cc7 0x91c127836b1231 0x184421e8e4e9ccf 0x8ac2ed85df135a)) (q (w 0x17e430e861904de 0x395a734c8e31352 0x21040cd8e3f0252 0x238c24e896b00f2) (w 0x10f47284e6b80c6 0x39744d64e519cd6 0x246472883689cd7 0x394612388e3049e)))) (q (q (q (w 0x1a7c3ed89cd1b05 0x1a740b98989110e 0x36cc0778e670ebe 0x91472b8c670666) (w 0x129c251849d0526 0x93c48c83690bf2 0x141a6d9c24711c6 0x166c2d384af0f26)) (q (w 0x2e1c2a486631c2e 0x395e4a786130c7e 0x26b46d982431ca9 0x187430c8e510bbe) (w 0x1c340c44db39352 0x8ac57a8e409ca3 0x93c48c8db304ea 0x17e45da82e71cd2))) (q (q (w 0x103c4718e651352 0x1a7c4d644118822 0x17e420887310fc6 0x10464718e651352) (w 0x39825daccdb0be1 0x46c3af44118822 0x93c1ee835e9b67 0x5940b588871232)) (q (w 0x93c1394e418276 0xdac6c2836c9cc3 0x9cc373872c9ccb 0x270c6c2836a9ccf) (w 0x4a46ad4d858666 0x1f7c34f4e698126 0x141450e87cf8f9e 0x390c72f86bf1c4a))))) (q (q (q (q (w 0x128c18f8d7505ce 0x26a431f849d094e 0x26b44d884110642 0x35d622884748823) (w 0x187c297869d0d1d 0x215230fc3330c3a 0x358c208468f8ee2 0x1dc60a686e68823)) (q (w 0x218a721c3331ca9 0xec2244e6d8b06 0x176c6d485d89cdf 0x187430c82931b53) (w 0x39ce0ce81ec9ce3 0x3c02e80591975 0x1046208899e9977 0x65a5bfc05b16fd))) (q (q (w 0x391273ac15f0236 0x39de294866f0d76 0x153268dc14d1a35 0x176a2a6c59b1b4e) (w 0x187630e86190476 0x23fa67dccfb0fcd 0x155a30ec6950c3a 0x4a46d94a85950a)) (q (w 0xc8c4f189a89b67 0xb9c5244e799036 0x1f9c3b484111262 0x27b473c899e9cf7) (w 0x36342288e569cf3 0x17d44f689cd05ce 0x5940c84e57933e 0x17ec6ea896a9cfb)))) (q (q (q (w 0xe2c1c987409bab 0x3a064e689ba9cff 0x18744d64e838ec2 0x3a1e1ea88869d0b) (w 0x1cd4744c24f1541 0xe6c52c4e8b8fce 0x39dc4ca4e8d871e 0xca419386190c36)) (q (w 0x26b474282970526 0x940ac4e778822 0x62c0c6825101d2 0x1e4730827304ea) (w 0xccc7384e8f8bfa 0x2104720869d06de 0x1da455a85431d1e 0x253c173870d0e5e))) (q (q (w 0x25ac34f87e70e6a 0x3a1447185fd1cd6 0x267c2088931135a 0x390474489189c83) (w 0x17f434f87e70e6a 0x26b4742899f11c6 0x2622720c4111262 0x1f6c4e68e411be6)) (q (w 0x39dc735896b0d3e 0x238c4cf89ad0bfa 0x1bac03d4e419d0a 0x1bae0a389c880f7) (w 0x29d2735c1650aa9 0x39ec34f4e7185ce 0x39de4d68e410be6 0x100273dc6810691)))))) (q (q (q (q (q (w 0x1a7c3f38e858ed2 0x3a4603c82749d13 0x1a4c47f861f12f5 0x39dc48c88ff8d2a) (w 0x4ac7274e77935a 0xb9c1fd83890696 0x29f42088931135a 0xfee4d68e410be6)) (q (w 0xda453ec3c71d11 0x26b472085f305ce 0x100a744c4111262 0x1da43af8e530712) (w 0x221c3f3817302da 0xb9c4208e0f0d3e 0x24c44d68e410be6 0x3a2473b89890822))) (q (q (w 0xfec0b18e868ebf 0x3a2420889310ebe 0xfec53e836a87f7 0x26b472085f305ce) (w 0x351a1fdc4111262 0xfec72a475f878e 0x39e43ed43fb935a 0xcb406783290d3e)) (q (w 0x39042f98293052e 0xf4453ec9ad0822 0x104449883fb1232 0x394c3058e409ca7) (w 0x39e6745869e9ca7 0xfec48c8e5311c6 0x26b44cf8e410be6 0x24621fdc4111262)))) (q (q (q (w 0x238c34f8e8b1c86 0x26b44cf8e410be6 0x182c1fd84111262 0x351c48c43fb9c82) (w 0x33c1e383d11cae 0xfec4d4832d14fa 0x1a7c3ed87e30fa2 0x26b42f982970526)) (q (w 0x39dc4c484111262 0x9dc130432d9c82 0x17c6e8427780a2 0xcb41238bea87f7) (w 0x17ec34f87db1502 0x246253ec99f12d6 0x24c419682471542 0x23fc3f387350822))) (q (q (w 0x267c4b585fb0d3e 0x122247fca7d1312 0xc9c2938277087a 0x98402f82930652) (w 0x1044196829711fe 0x9e472e88fe84ef 0x119a13bc277065a 0x9dc727427980be)) (q (w 0xc9e3218a5884ef 0xd2a13bc2771359 0x13fc50b43298256 0x1ada208c59b065b) (w 0x166c0a683d110ae 0x15342f48ac291ff 0x5341e888ff0b36 0x27b41e389e28a9b))))) (q (q (q (q (w 0x29f62d18a1691ff 0x6525f5c4ff0f31 0x28c42014d47824a 0x374658e86d49463) (w 0x2d8a720ccc90805 0x662559c4511566 0xf446904e4380fe 0x2ba65748ae49ca7)) (q (w 0x221a72bc05908cd 0x397c4984e778b46 0x4fc0c34e5f935a 0x1a740bb8b469d0f) (w 0x26a473189309d13 0x19243584e63935a 0x398c72f4e938b3e 0x11442d285469cbf))) (q (q (w 0x142e3c9850a9cc7 0x14cc19d816d1679 0x2cf630486728f27 0x25ac13b86190c36) (w 0x1f945178aed1352 0x26c435d89950d3e 0x2bb64d689a91ac6 0x25ac57685f31cb9)) (q (w 0xe347364aed935a 0x172272ec3cb07fa 0x32c47474e6d89ee 0x253c30985a319ee) (w 0x25ec72e85c3135a 0x1cbc3b48df31c92 0x1f9c38687db139a 0x1a7c3f28a2f1cda)))) (q (q (q (w 0x26b457688e30c0e 0x1aec4ca88411cbe 0x267c4d48d631362 0xd040e0828c95db) (w 0x35c1bb82a507a6 0x100c200818d04ea 0x1da4386872f0de6 0x26b4309869f0fce)) (q (w 0x14a440d881105f2 0x17cc4718d630a4a 0x19d472f84ef0ce2 0x9dc30c861b15da) (w 0x17221a0c8411352 0x210634f87e5145e 0x17cc2778341132a 0x186c57686710cea))) (q (q (w 0x26b44d482770c32 0x26b4305861c8683 0x19c36687468c3b 0x26a2576c30300de) (w 0x1aca1a0c3410c3a 0x132c2a3461d8796 0x26b42bb8e4e9ac7 0x26b472289951be7)) (q (w 0x141e03985069c8b 0x1ac2727c07908f9 0x195e1a085c70cae 0x198c72ec63f133d) (w 0x180c34f87e30fa2 0x218a72fc9ad0682 0xaa407d85830392 0x25ac3e08bf10556))))))) (q (q (q (q (q (q (w 0x253c72f84ff09f6 0x16544d887e70e32 0x166c4c4852f0b3e 0x27b43f28a2f0cae) (w 0x26b4301869f0fb6 0x1722155c97b0682 0x28bc72482ab0cb6 0x180c722869f0fca)) (q (w 0xaae4d6834111c6 0x1f8c3e88e5d0cb9 0x26b41a086030d3e 0xd0430180d08caf) (w 0x2e1c4cf4863935a 0xf5c74489189cbb 0x13ec32c8a590d66 0x397417582f30cae))) (q (q (w 0x166c2d18989110e 0x218c2c885950b3e 0x184c1558e4912f6 0x1f443ed89ed129e) (w 0x180c722869f0fc6 0x1a444d6834111c6 0x52c36c42ab935a 0x2d8c4cf46138282)) (q (w 0x1a7c3ed89ed0682 0x17d44cf4657935a 0xd044d686570cb3 0x218e323873a8caf) (w 0x1972471ca190fb5 0x2d8a4a7c6630546 0x39763ed8a1993da 0x3a3e4d68e5f8d3e)))) (q (q (q (w 0x3622471c8e30d3d 0x37cc4d84d89939a 0x166c32b4995932a 0x1b1c7234df3932a) (w 0xfdc1e883fd0712 0x391e1a085bd0caa 0x26c4fb82011a95 0x13bc282896b1036)) (q (w 0x168c44385c915ca 0x246472389310b06 0x37cc4c4852f0c3e 0xaac13b849d0526) (w 0x28bc3f387690cae 0xd044d6869f0fca 0x26544d88e4912f6 0x26b432c89ad1caa))) (q (q (w 0xa4e4d686910682 0xaae1e983cb0e7d 0x17c21a0ca8118a5 0x22ac722449d848e) (w 0x186c4dd896b167a 0x1f6c4e682770c32 0x26a434f87e5145e 0x39142cd899f1d1e)) (q (w 0x99413f4277935a 0x186e09481968c33 0x1670480050dfd 0x391230fc3d1117d) (w 0x1a7c3f28a2f0b86 0x13bc2444657935a 0x1bfe15486648cb3 0x16fa40dcdb30525))))) (q (q (q (q (w 0x8246a3491989fe 0x206c5f884669263 0xa6414b83ef1976 0x323c29784a70946) (w 0xa4c13b89890b22 0x391432b85a3110e 0x64c23f8466852f 0x7f42518e330a82)) (q (w 0x168c4438555052e 0x39244bd852f0526 0x195c13b89890b22 0x1640f543ef9c8a) (w 0x49408d881b0372 0x221c14b81fd07de 0x39244bd85550b46 0x391414984a70532))) (q (q (w 0x195c2c882771312 0x195c73b8e44852f 0x9dc4c4829702ca 0x27346eb42778526) (w 0x37544cf42938fb6 0x17cc4d68e4912f6 0x32a4137427784ee 0xa6636a82aa852f)) (q (w 0xfbe2a384d30d61 0x4da23fc3b31b5d 0x128e6368c730072 0x2202253c07304e9) (w 0xecc58a841d0d7e 0x247c5ff888c8caf 0x221e32e89a69037 0x1bde13886f704e5)))) (q (q (q (w 0xd7e35985e906bd 0x19e24b5c0870f19 0x29ba4bdc62d0c12 0x113471349898246) (w 0x1afc20e49958866 0x9dc5f1499f8766 0xf94112829a9353 0x9dc1b6836f07c2)) (q (w 0x26c600f8c8a935b 0x105a537c213133d 0xf5c35a4b3d87ce 0x2ffe31b85de97c7) (w 0x20b2629c0bd00c1 0x1ad2645c82b18da 0xbac39d437786ee 0x18242f04ca985e6))) (q (q (w 0xe341fe4cbb8c5a 0xb4616880ba9a8f 0x26520dfc1bf07f1 0x24aa4cac42f08a6) (w 0x228a6a5c6bb0d7a 0x93c2f848a3806a 0x24ac63988f89b5f 0x1e326d9c99b1226)) (q (w 0x9dc14d4dd582ce 0x281613b8a048537 0x2b1a1ddc2770775 0x9dc5804ac784ee) (w 0xe9e13b83a69603 0x2e225c2c2771709 0x9dc5354b8984ee 0x2fd613b8bf494d7)))))) (q (q (q (q (q (w 0x2b2a549c2771525 0x9dc1f94acb84ee 0x2d7613b8b5c87e7 0xc62006c2770019) (w 0x9dc009431984ee 0x5e13b80168027 0x74a676c27719d9 0x9dc21141d384ee)) (q (w 0x2e5613b8b948847 0x2e6a18dc2770635 0x9dc56f4b9b84ee 0x32ae13b8caa95bf) (w 0x13622b4c2770ad1 0x9dc46244d984ee 0x363e13b8d8e918b 0x36da523c277148d))) (q (q (w 0x9dc4354db784ee 0x9de13b8a5a90d7 0x9c252dc15b0f19 0x343ec4d879b0e) (w 0x38260b983689be7 0x1cfa719cc671225 0x18fc6e64e45879a 0x392600b878c9c8f)) (q (w 0x14642868db7001a 0x5c00987b09cab 0x67c0764e77801a 0x67e10a88b681db) (w 0x22de11d860b1af1 0x37ca747c2591601 0xd326f9c0170026 0x65274ac2270446)))) (q (q (q (w 0x18c42f04e978276 0x104a74cc60b046e 0x1dda74dca05148e 0x197274ec00d002e) (w 0x223c5234e9f8966 0x291a751c99f1d43 0x3a9620e841707c2 0xea45498a471285)) (q (w 0xe040f749439d4a 0xfa1c0c1610196 0x18346bc4ea78156 0x4c7244d798476) (w 0xe4c39f4e49801a 0x18b42f0438b8716 0x114c2a54ea98c16 0x3ab612d82849d57))) (q (q (w 0x66a755c1531d55 0x30c06d4eaf812e 0xc2c18b829a9d63 0x3ace11d8af4862f) (w 0xfae1f683eb0535 0x196275ac3bf1b69 0x19660c685c700c6 0x3400b80130031)) (q (w 0x24419887e89d6f 0x247a75cc085012e 0x4c74e4dd59baa 0x3aee1f0829a9d3b) (w 0x211a321c6430cc5 0x3a6a645c82f1916 0xc7c0584e9b8356 0x28140ee8413098a))))) (q (q (q (q (w 0x31b44cd40b19d36 0x31cc46541dd9226 0x9747044e9b8446 0x2b2c1f58a709c13) (w 0x18c13f4ebd877a 0x183452382889d7f 0x37c2760c23b111e 0x5840c8446d88da)) (q (w 0xc4c5024df1810a 0x2fd2702ce05083a 0xf9475d4ec3948e 0x3b165cb8ea29d77) (w 0x1f4a71ec4331c79 0x1b62763c16d02e6 0x1aca764c0ff021a 0x8cc1f54ecb8c8e))) (q (q (w 0x280a766cacb15ea 0x1b0456f4ecf813a 0xfac577829a95bf 0x1b0435d893695df) (w 0x2e1418383a69da3 0x7fc0ca43a79d4a 0x5b44ad4b8582c6 0x4244224ea582e6)) (q (w 0x2c0c3314ed390ce 0x212408488229607 0xad44d683f29093 0x35045804ed58666) (w 0x1c0b381369a83 0xccc6a04ed781de 0x1b7e36f8b549a83 0x268c4d98d8b1039)))) (q (q (q (w 0x36ec30582e70612 0x3bc42281371c3a 0x2fb612c892317da 0x268c44584510dbd) (w 0x2b2c1df8bed1d7a 0x31cc49a88c71d66 0x3bc1b446df8476 0xa0414282d71192)) (q (w 0x248c133860d1c3a 0x25ba5f6c2590476 0x3acc5658bed0dbe 0x2f0236fc8c7136e) (w 0x306c31f879f0f72 0x1a4c34b86de9b17 0x18fc35c46df8a72 0x3acc5f68aca8d73))) (q (q (w 0x2fb646389b712de 0x240a70ec2371625 0x256a36fc6930dbe 0x2c275ec15b02c2) (w 0x2c61d889c514c6 0x366a4e2c06308f1 0xfd475e46e18dc2 0x298e4b7884503fe)) (q (w 0x3b3a6cdcdad1115 0x1fba531c96f14c6 0x6045314ecf8b66 0x3b66327867494c7) (w 0x3b6e56586ab0616 0x256a76ec59b0f35 0x369c2a44edf810a 0x256a6d3c14d0b36)))))))))) (q (q (q (q (q (q (w 0xc2413f4ee180a2 0x3ae611d881d1d72 0x37c40c8809112b5 0x13542268d929be3) (w 0x91c1da89a29b27 0x298c4638acb1d72 0x18b430585da876b 0x3b8e60d89a29d73)) (q (w 0x280a5c9c3bf1725 0x37c4093895b010a 0xa6a6f8c33103fe 0x84c7514ee59626) (w 0x1d844e68ee29d47 0x26cc1da82ff07fe 0xd445e183891d72 0x37c409d8ebd024e))) (q (q (w 0x3a8c49a83d10476 0x5445d443b5918e 0x3a8c49a83b51116 0xed648e896f118e) (w 0x2b2c6b28bbf1dc9 0x2ea6142828905aa 0x37c611d809d0c1a 0x1e6a751cd7d1345)) (q (w 0x25ba771c1970276 0x26644638df11d46 0xed64638df1076a 0x24d476983d11989) (w 0x21141c483b3077e 0x26cc6c589a2998b 0x8ec6628bbf1d72 0x24743498845029a)))) (q (q (q (w 0x1a4c4b78697136e 0xa6c4648eac9b17 0x2c4c19b803b084a 0xd445df83490bba) (w 0x8ec46382671aca 0x362c6628d658c1a 0x21140a68697136e 0x26dc1da8693123a)) (q (w 0xed636f86930d2e 0x1b7e04880850f19 0xeee09183bb06a1 0x29ee11d8a7b1751) (w 0x8825d4ce510f45 0x8862ee85db0076 0xd4419a82330535 0x22e42124cc58696))) (q (q (w 0x23b26bcce951af2 0x240a427c84f0772 0xed61da8d8b8d26 0x1002585cb0b0315) (w 0x169c71e4e5185de 0x3ab63bf847a9d47 0x3b6a1d3c20d074d 0x3a6c44e4edb8a26)) (q (w 0x3b9e08c895a9dcb 0x3ae404880850855 0x8ec198860b14f6 0x18bc21d85e09dd3) (w 0x3bb62b085869dd7 0x3bbe6da8bbf0441 0x306a778c23b1cf5 0x1a6c1da484b9096))))) (q (q (q (q (w 0x3bd603381889de7 0x11a252dc16114b5 0x3bde246849109b6 0x183411e84410bc1) (w 0x3bee3448ac69df3 0x17b277ec67d0bb9 0x287c2134b6596ca 0x3bfe16a8264943f)) (q (w 0x3c060b681730f19 0x2472781c5050b91 0x33241fe4f0597a6 0x88c11282809993) (w 0x3c2617f84009e0f 0x2662785c0c501c5 0x3c3649a86bf0b36 0x3c3e2b6857b0fdd))) (q (q (w 0x15ec6a7856d0fdd 0xf247224f1192de 0x21140ff8f109c8b 0x16a471c4f119332) (w 0x3c5675d84149e27 0x1d6278bc50108f5 0x230a22bc14b08ae 0x2eca3acc2231d72)) (q (w 0x14045e74f198cf6 0x105c5af8a049e37 0x26fc10f499f933e 0x2ea42a44f1d95d6) (w 0x38f62108e3c9753 0x3c7e1b586d11cc9 0x1ab420a86331409 0x3c8e064829a9e43)))) (q (q (q (w 0x152c35785a708d9 0x11b6217835b0a92 0x366a792c69b1205 0x105c20e8b5f140a) (w 0x222a793c3b3118e 0x3ca67938dad03fa 0x20740a885011515 0x3c9c0fe820f1116)) (q (w 0x1a4c4d14f278b36 0x110412185dc9e57 0x3cbe010853a9e5b 0x19e2798c63d0ce1) (w 0xc6c21d82770a1e 0x9de2ed85d90d42 0x17cc11182291b9d 0x3cd660088d69e67))) (q (q (w 0x9da79bc9f51225 0x18b45d98a950d06 0x237c30189a084ef 0x25bc46382769e73) (w 0x2d8a79dc96f0c12 0x3c445e94f3d8ff6 0x240c4228f291e7f 0x1b441954f298d36)) (q (w 0x105420b8369041e 0x49c407823f1d76 0x3d064638c6d18e6 0x240c7a08f291239) (w 0x21147798f3b0d36 0x17e413b89b29e53 0x3c9279dc5f3118e 0x3ca479d88e71be2)))))) (q (q (w 0x25bc46388451e56 0x1af469489b29e53 0x3ca478686bf1332 0x9dc43d4f299e56) (w 0x3ca63498f289e83 0x3ca47a1c3b31e49 0x2a40d04f298d26 0x3aec48e40a98392)) (w 0xd244cc823f1e4e 0xc6c343841514de 0x6864638a951766 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,13909313446075121041416),(2,51509329287318229683830175380585627652),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(21,515044718053547161499015979150),(25,7674566192526900969608),(37,129659876868988179732037639),(42,421967749017640905964235219188644524998660),(61,178283313818643190094904737796),(62,178283314408939000453610389508),(84,47189743978921096183509524786616369169),(88,477899565293223516106281689236),(90,8228180212511533465736),(92,25300836446),(102,68009715161149554038136982),(104,66527433597022),(118,15975019995365315346451),(120,64987400661665223802036359),(122,117112082473093),(123,1697904892972556313),(138,163423802254450953630540414980),(139,207993875794555024665588318212),(156,288592681500100164787053684230898517672068),(170,163424406791147737239764647940),(172,212945636025492529259076435972),(190,14130714927699797540944),(207,9445818456959444590737),(208,42540427911492468348679790310642606153),(209,34156213156235533949059120),(217,138003609215111),(218,3468267139272943026198),(221,1013428127148531847),(223,96716463925149483340619797),(226,3136252753249948565516),(230,548888),(233,4888600521324470866560491344502919),(237,122609909424262),(238,67706967156864590407270454),(241,193520556761119),(270,20871757886),(271,1261030437329993745),(272,8560307180278673342613),(279,252559716987521837668862312452),(280,1315079681447600132),(290,810742502202318980),(294,1396146123806261255),(299,10847144907794660253702),(304,95668787273862),(305,100066833784966),(306,100067236438150),(309,968387732828315783),(315,633901773564580915199077744802),(316,113263121064103),(326,307041168527758110209454997532),(329,207264452108310),(331,49186425787276915460773513363131277348),(332,262463238002884740209226858500),(333,102266259734690),(341,1819512527936544812),(346,99517749108884),(355,25635987503),(356,66525352976425),(358,170427993677839),(360,9961593115210722435078),(361,128452426897000134244352014),(378,1441187618913361937),(395,1085469776657326242),(396,869296994543485073),(397,1085473625552068770),(403,18777597050402363529304283675741339692),(404,959370086871089305),(406,508963389252026441),(407,1080969475564830864),(408,99517144965267),(416,24093073512),(419,7932924198398115102855),(427,2398355982998929981462),(431,115463853218432584549589014),(434,3006791),(435,210021687107687),(436,104465886920854),(440,13023869716791220813832),(443,210013029638203),(448,4503234736435614099234905578946695),(450,9445746397715132317841),(453,14905446628856040955950),(467,77379554359464781218594973),(474,761165517469425716),(477,6678505071188846551193),(492,210013029621791),(501,860288145685758111),(503,1720563080452825167),(504,105565935550622),(505,74356022280282247196229780),(506,905323041642455173),(509,1108003719927357575),(520,508963389251969097),(527,80273342496835),(529,8892344073304956797065),(530,887298196832829572),(531,896305396087570564),(532,950348591616016516),(533,124804368744580),(538,262470492037476336092465086468),(539,1459212463857246212),(540,7859258844035449143429),(548,954875284611965060),(555,463918592052854791),(556,12027664488512367419398),(557,12027736546106405347334),(558,12027736550504854511622),(563,113263121064070),(564,117661570228358),(566,275401535553621656889836491536505480757545670023766038),(575,1139514621720789020),(585,1085485721992159433),(586,15053020595190753755202),(588,923326993851793540),(589,1008928925903593630),(590,13208620918393929523270),(591,932334193106534532),(593,626461740068109465145184551058),(594,986377388634980484),(595,89464347790445215033270289),(596,119860593524899),(602,15385070990219155111948),(607,193520556646417),(611,138554573168781),(615,1612345848116158543),(616,106397573658627413702680644),(618,1860048774350102601),(619,13209454081026391023695),(620,58337681405932862709162129),(643,6815127335798129937043953392230409),(644,2271892346101135253292025345753104),(645,2271892347914856037619194541916176),(655,905298849701363728),(678,3800466176181140906009),(682,122060220711062),(685,1013428127551529110),(692,1013428127148482695),(708,138553499222172),(711,3088737),(713,119687567288493311217205314),(720,1585320400517718047),(777,15089828501747556081668),(780,55012618830098828113281158),(781,959350843336884357),(782,210014103412795),(783,544992733879042103),(788,1639378441600868396),(789,1639378441399271468),(796,1017926228882333860),(797,1135039063399170220),(801,111225344837137533896097839),(806,13503521126143398363182),(808,16108085422),(809,16040706222),(811,626455997301522404234647830558),(812,7140101487663216031230540560670740),(839,7859218305040390627481),(860,4169432591650762768422),(868,1751936540138848260),(869,1396146123605008409),(870,1769950938648330244),(871,1787965337157812228),(872,1153027620096827559),(873,1751958533056086060),(874,1823994134176776196),(875,3318039),(876,1842008532686258180),(877,7748447747163028619411),(878,229253879201812),(879,9297920205609078169724),(880,31435871731111196889497625),(881,28790497367),(882,3547445),(883,227052842434582),(884,1769972931565568044),(885,3468379737509964488712),(887,3318031),(888,15089787958356128948230),(889,3547409),(890,14352044320389790793794),(891,732948758678933967724783665156),(892,1261054627659587589),(893,292766964819157014),(894,8560239617486827618436),(895,111225344837124888237309997),(896,1153060608666992819),(899,3449113),(901,3514649),(902,3547417),(904,3350811),(906,3416349),(908,3547421),(909,3514655),(910,869282149525799060),(912,3252517),(914,3350821),(917,3350823),(919,3547433),(920,3481897),(922,3547447),(923,14499618272979467206722),(924,14942340130748496445506),(925,1783483730447679532),(926,3252549),(927,1819512527466643500),(928,1842030525603495980),(929,3252551),(933,3416373),(934,3449141),(935,103366375415981),(936,31434358953969869062979592),(937,3449143),(940,1139534961881407600),(942,887303695062114436),(943,100616454529047),(948,3547457),(949,3318085),(951,3318087),(952,1860034478551121945),(954,80273342496875),(955,756685010740740136),(958,34155954825245761330094088),(959,3481929),(960,2941257),(962,900800198816596040),(963,954843394345042004),(964,14610298737421724516418),(965,864771401797632064),(966,1134987379439861884),(967,1080944183911415920),(968,963850593599782998),(969,959367336615452819),(971,2793793),(972,193520556761168),(973,53332622893078),(974,47833118277663),(976,3514711),(978,819735405523927094),(983,436896996973314096),(984,80273342496870),(986,2941225),(987,3449191),(988,3481959),(992,37480722203628425615786028),(994,117111478722707),(995,684627416702812184),(999,24764162152),(1000,3481969),(1001,1008886589873487968),(1004,810728206269186100),(1007,3449209),(1008,118209782243481),(1012,657604719426961424),(1013,1085491219550249096),(1014,3121473),(1015,119860593524856),(1016,53198824209243672341971077),(1017,1085491218744410245),(1024,1896075923242672166),(1025,7268841412844082880644),(1030,23624147041),(1031,824242854582845560),(1032,900803498021822473),(1037,76169447826614099730939934),(1042,508963939410231334),(1048,815235655193903188),(1049,1396163717603188767),(1056,66527433597008),(1060,5829873772402676318229),(1061,3800421132488084480022),(1063,9334903780586948034588),(1066,8265100717857529208985),(1067,210560637919254),(1073,14610330274165867102252),(1077,58337607564905675761115289),(1083,1108007568822427798),(1084,711649014467035166),(1091,111230030337156604477898832),(1095,106115422920873),(1097,968374537145360519),(1099,6235720156976914792583),(1101,92367097765961),(1103,77380144848956864486310063),(1104,76171218831155811610493076),(1105,98967322140813),(1106,99516809379987),(1107,175926223011871),(1109,193528073035870),(1111,761196308224704645),(1113,10921089541962360733732),(1115,1085475274483900564),(1116,99517144924307),(1117,9445818456959444263057),(1119,544992733879058492),(1120,77379812613877415105822880),(1122,9335065917328345809041),(1124,7416248718502241697832),(1130,131953475838004),(1137,66527433572414),(1144,959366238378991749),(1151,227061969854567),(1156,129757943062724),(1157,824258248953725061),(1164,1585329197751713865),(1168,75564874335441879278280851),(1169,100617462030484),(1176,959372834039341206),(1181,279807093712985176152765308945),(1183,1108003719121903763),(1185,77380587377132908953485472),(1187,11843278096073809510436),(1189,7047444454062500708488),(1190,16040706225),(1191,13577312605488242360365),(1192,103366241173637),(1193,99136086640987943144554504),(1194,7932955736241568268438),(1195,382843353668198422),(1197,80273342496888),(1199,382843353668198408),(1205,76169742915970285777748092),(1213,9445872508950126600368),(1220,1139511323186667673),(1226,2150158273491421285300415744196626),(1231,5192923324203904674261184871137439),(1236,76473819180408546650243222),(1238,9076667379610442629270),(1240,10920940888539839766533),(1244,1441187618913443871),(1245,1540287703718486089),(1246,1080963974248079414),(1247,2892057),(1248,436900842579329032),(1249,1107989974220185750),(1250,12101681162681919782980),(1251,210013029589023),(1252,3468379737509561810952),(1253,31133418915280303409061913),(1254,3383639),(1255,255044061059611549399232200712),(1256,31133308234815862091358230),(1257,3383607),(1258,247718872306884616),(1259,154485544902678),(1260,279253415144636436),(1261,382836208453279769),(1262,170980568129567),(1263,3416445),(1264,1261055728110739476),(1265,210014305050686),(1266,1108003719927685270),(1267,423386195406536724),(1268,77380144848956864553558185),(1269,423386197889835039),(1270,3383679),(1271,7822108621017824526366),(1272,968373436022988947),(1273,51682885484566),(1274,5838921759),(1275,959382182841196677),(1276,981885336094474395),(1277,194071185047614),(1278,1067452076055724084),(1279,1067469668241768532),(1280,9297884160865784561694),(1281,1013397337601654920),(1282,869299742987010207),(1283,869282149525799048),(1284,1400679964231917606),(1285,9334921796642577686697),(1286,34155954825241364089143327),(1287,725145517147291678),(1288,1261048029516038149),(1289,53332622893126),(1290,7382769758),(1291,508963389252026448),(1292,227056735281246),(1293,51681409089596),(1294,111225640025578959729721392),(1295,74356280534697629862477956),(1296,27717787758),(1297,3416405),(1298,14942159953224739758086),(1299,117111478493331),(1300,1139543212446990532),(1301,1062973770363863209),(1302,3579091736498750930966),(1303,3514721),(1304,436900845264011312),(1305,968378385771675798),(1306,53331683164191),(1307,999917328266346631),(1308,210013029670967),(1309,210560839303216),(1310,60477502111792),(1311,176475777458214),(1312,508963387104223273),(1313,689132662241525788),(1314,135802303979668),(1315,869296994543542434),(1316,175926222970928),(1317,163281637924902),(1318,6198795141428650868776),(1319,7379386762146062336052),(1320,36574175471425634928410672),(1321,6715303975492518330420),(1322,689132664657707060),(1323,8855126288044705611828),(1324,262470492037476332793191841836),(1325,9297875169613139968124),(1326,103366241001619),(1327,117110606307475),(1328,7933005284632488460420),(1329,68008755835873332403568712),(1330,436900846270603295),(1331,1720437186975481918),(1332,207262304362544),(1333,105015844151461),(1334,9076766473647195152519),(1335,9335065917328211706009),(1336,855784546259771542),(1337,495447640419844144),(1338,51681409089584),(1339,7822144650911939199040),(1340,109962438058089),(1341,1139538261221646472),(1342,508963389251911711),(1343,89464348038143194538647559),(1344,3383655),(1345,9445872508952140120272),(1346,9076798001592157913238),(1347,16040648878),(1348,508963387104280624),(1349,436900846740570134),(1350,968358042658701342),(1351,689133764974657566),(1352,968374537145335958),(1353,1139516821281816738),(1354,1153060609002537147),(1355,9445872482559699689625),(1356,35738154885158),(1357,175926223011895),(1358,7416311777694326096017),(1359,117112082432133),(1360,170428664832038),(1361,163281839251494),(1362,2629929),(1363,176475978784806),(1364,1044959372659728548),(1365,188022998622278),(1366,31133418915278655752429609),(1367,3449175),(1368,188573828309086),(1369,508963389050642505),(1370,175926222913567),(1371,3449161),(1372,2892105),(1373,3837359660480806305800),(1374,31435650401713008532832264),(1375,3137847),(1376,210560637919270),(1377,51681207705638),(1378,1396172513025007638),(1379,9298240004618700030148),(1380,76171182140357687318487176),(1381,1139514621721690274),(1382,3449129),(1383,3837359660480806289416),(1384,100617461989524),(1385,194067963502630),(1386,1139538264241840324),(1387,1013416029299327124),(1388,549703412597448901392638066830),(1389,8855121781692070961176),(1390,391851654179504150),(1391,72846082535909921343668381),(1392,194068164886588),(1393,436900845264027708),(1394,193521630584905),(1395,3514697),(1396,4169401049956065902600),(1397,1585329197751713809),(1398,152458630924802334858062705820768063848457),(1399,4503148070659668846165739286274198),(1400,1261030437330010129),(1401,117658348167263),(1402,103366375415972),(1403,99136086609449551411879944),(1404,99136086609449551411879961),(1405,141303352131649),(1406,999917328669024391),(1407,99135754459968184181399577),(1408,869298644079460514),(1409,13023910283276955811888),(1410,180871340670984),(1411,71333560125763489279221905),(1412,103908211351590),(1413,2398355979149095649288),(1414,756683907134595081),(1415,18858385488),(1416,436893145997934600),(1417,1139538264241578148),(1418,7121289989798958989471),(1419,2287643984011888607240),(1420,14647012062339038109700),(1421,31433842382079911780335624),(1422,1261038134985170951),(1423,9445872508951737106596),(1424,2629913),(1425,2398346971949840908308),(1426,11437274089914821238809),(1427,6510272582),(1428,1044959372659425413),(1429,2398346971949840908296),(1430,1261048030589820950),(1431,23623114839),(1432,12102005421855090458632),(1433,62870636653085369849487502),(1434,72845455256526777146785932),(1435,67102504256071074493677710),(1436,53330676514847),(1437,963862685744357416),(1438,9445602263833748177055),(1439,21542740048),(1440,62870046267194771252543621),(1441,4868332964281059952614886513688712),(1442,1135024764445753439),(1443,1108007568553975958),(1444,12618036865012607426579),(1445,1441187618913329169),(1446,8264789916147530276873),(1447,13614165527149926465544),(1448,118211795779732),(1449,1441220604597764125),(1450,210012559908895),(1451,163279154610184),(1452,34154847844943360432480276),(1453,89464347903039054343880729),(1454,77378373754332164943773841),(1455,1153060604975915181),(1456,99136086640974748803276808),(1457,210014305050718),(1458,495453140528119846),(1459,963857191877664901),(1460,1396149423549374502),(1461,118210789040275),(1462,968374535333118072),(1463,869298644079460476),(1464,6936800029962537058424),(1465,33551491928950896100589612),(1466,9445602264932722991264),(1467,123160269275294),(1468,20771479608898944531284343423091736617),(1469,15200626083974682902576),(1470,1085491218744549509),(1471,91819959591047),(1472,815249399827603589),(1473,1612350795985772614),(1474,1013410532143866004),(1475,13577312604388730921008),(1476,77380144655277888233537695),(1477,9445818456959444705440),(1478,9445746393866908729503),(1479,9445818456958974943392),(1480,87971199107205),(1481,1139510222534189209),(1482,9445602259984048185489),(1483,12617949347),(1484,116010624778388),(1485,9335137974922383736992),(1486,4464580488032411901977),(1487,1612398074985766950),(1488,544992735355199510),(1489,1139534410984628359),(1490,13208364209916567019561),(1491,75564874335441879278280861),(1492,3468379712770348843016),(1493,103366240837765),(1494,109959283810345),(1495,138552693194873),(1496,16913170553),(1497,1153060609606951100),(1498,886432171444096440866301599782),(1499,131955623321684),(1500,13208337187765423038502),(1501,77380587377131808972079252),(1502,959382182505652377),(1503,124807187701924),(1504,13208364209916567281737),(1505,124806717800596),(1506,968391031027835033),(1507,9445818464106471563440),(1508,10330568524683177787400),(1509,14228103288),(1510,77380144848943669407244448),(1511,99135754491495030840434705),(1512,108202919607636519171989542),(1513,86869472370743),(1514,67102393539577835217404049),(1515,515043811359123902082040602744),(1516,9298023808193663434908),(1517,99517748904069),(1518,1108016912255041711),(1519,1107986125795221654),(1520,1153060609405583548),(1521,210013029621815),(1522,963870386419851397),(1523,8191178623676855869590),(1524,855784546394038422),(1525,1585329197751656521),(1526,6752323575427304980552),(1527,71939277553794800009076881),(1528,117112082866324),(1529,8855391997672062066729),(1530,77379554359460933129224351),(1531,954848893111279751),(1532,1135011022027219100),(1533,9445602261084432236694),(1534,959382179284066437),(1535,1139534963693428900),(1536,1080973869852729385),(1537,9297978755151536250903),(1538,9445818439364506919072),(1539,138004548583588),(1540,7896021713497137275014),(1541,13208377720715449131049),(1542,210013231210558),(1543,123314603042287727034376258),(1544,64079746868077093224218708),(1545,1130538760830238870),(1546,1261023840260128773),(1547,193520556793887),(1548,1441214007528095785),(1549,1540287703248609302),(1550,3023129),(1551,905311496300576903),(1552,7932901679850289528979),(1553,968373436358566035),(1554,869296994543140880),(1555,25703489630),(1556,6510305342),(1557,1396149973036507155),(1558,968380035039142047),(1559,7932969245937045520414),(1560,36573843294899027950469137),(1561,23623114843),(1562,119996218156275477900419097),(1563,905324141154082951),(1564,1720435537305067551),(1565,959366238378950809),(1566,7674777890300112208007),(1567,1004420928095117432),(1568,74356870952119471957000312),(1569,9335020892327188357240),(1570,7859209291242790887558),(1571,981897982156210240),(1572,62871559003799854209179781),(1573,193521630584909),(1574,12101951378659562012680),(1575,869283249304879120),(1576,1396149973036556313),(1577,59847953106111429574983815),(1578,170427993546777),(1579,999917328266420359),(1580,9445602263833278414911),(1581,968387732626989206),(1582,968361341193584760),(1583,117111478452371),(1584,9076622340863711936647),(1585,277330607695589446404865884176),(1586,170428262178854),(1587,103366375415956),(1588,9298127387684947132540),(1589,869298644079050780),(1590,1139516820879220884),(1591,18858582120),(1592,20871848040),(1593,1139516820879220900),(1594,9482446177196128600118),(1595,968374535467376775),(1596,54504960150234700186573878032471228422),(1597,25636462686),(1598,72846562344937562421198993),(1599,99135754491495030974652441),(1600,210030344020047),(1601,175930249584699),(1602,108312969494662),(1603,1261048030589820948),(1604,99135754568056224505602065),(1605,45944641940083268456448024),(1606,23623114783),(1607,999917329071923353),(1608,19932323944),(1609,968378385771700374),(1610,76170185763930494244798588),(1611,544992731194376212),(1612,31433842382078812268691464),(1613,436900845263970335),(1614,544992733879042096),(1615,74356870862035935812698271),(1616,118210788319255),(1617,210013231112254),(1618,76170591758968490734878868),(1619,72845418376549429549342860),(1620,14610330271413866733609),(1621,65894390187793823386845316),(1622,76471568700152851159310493),(1623,194065480204296),(1624,14905446628855839596585),(1625,981902380337037398),(1626,9445602263833748308143),(1627,238052656554043),(1628,31434469665959508711882760),(1629,1139543210366369956),(1630,968389382095954055),(1631,210560839303228),(1632,10921224649951181832200),(1633,905316444102901908),(1634,6936791018916199809172),(1635,227055459901495),(1636,2398355985746165399560),(1637,139102046625912),(1638,7933018794881413316728),(1639,7859249834636969386117),(1640,292768064666525718),(1641,292768064330924054),(1642,31435871654534059164729352),(1643,89464348038150891455676424),(1644,77380144655278989489987729),(1645,122060220317767),(1646,122060219670551),(1647,154485074944022),(1648,1085487370991116408),(1649,436879402975092761),(1650,111225344864159680946511889),(1651,6510329918),(1652,1134993975838253151),(1653,2398355975300804935697),(1654,633901773896662832675353378978),(1655,1396163716931960851),(1656,170428664832022),(1657,227053513662486),(1658,2941239),(1659,14942340134597927993410),(1660,14610298741271156064322),(1661,207262103035942),(1662,1400633229484130312),(1663,8855446076609772716231),(1664,9076798001593969074199),(1665,524941287118118364878981972100),(1666,154487894032464),(1667,3579091732646768836616),(1668,959366236432547868),(1669,869294244891959444),(1670,23690993758),(1671,1080983771162443888),(1672,815239503753126021),(1673,968391031363379333),(1674,28991823952),(1675,1135039063399170237),(1676,1044949476249747589),(1677,391848905400516633),(1678,495449289687171103),(1679,959382182505652371),(1680,257522660409570156879196528648),(1681,4169432591648816554025),(1682,2398324453952576544790),(1683,999917328266616967),(1684,62129319977054),(1685,1445715960505622566),(1686,14966177889),(1687,7859200287893102149796),(1688,6510067743),(1689,11474343210751126437896),(1690,31434358953966020570939400),(1691,1396151622303997977),(1692,1108007568553951303),(1693,981901280825409620),(1694,421967749342159459622661945971799740268548),(1695,7674638256168252850309),(1696,74356059200793093166407842),(1697,1585320401457192977),(1698,1585320401457225745),(1699,1441187619047694365),(1700,104465885880343),(1701,1157564208629153856),(1702,9445746397715132653728),(1703,9445746389468392456351),(1704,76472859994752709356159124),(1705,13023910283277224443984),(1706,9445818460806795862192),(1707,257522661590305910379017478152),(1708,968373436425642131),(1709,1013416029299310728),(1710,58337718276893112024162344),(1711,9076798001593969991833),(1712,207264452165712),(1713,1540282755446349903),(1714,9334957828188375687288),(1715,111225344855152483302244369),(1716,63778253305456582278062212),(1717,122608969900166),(1718,720663361822457991),(1719,87421443252359),(1720,4169459613798484279344),(1721,968361891083722887),(1722,99135754595085519656919108),(1723,87971199090823),(1724,7416406362082459566212),(1725,8855193826645483528232),(1726,56631359103049),(1727,6752265023136403062824),(1728,1108003720128938134),(1729,188022327074841),(1730,9076653868811761860776),(1731,732917933985560745725237952520),(1732,1860038328989442073),(1733,12080291892),(1734,227054990180374),(1735,7121303503347090104497),(1736,7010587004059492991110),(1737,34155991718737759120728072),(1738,67102393575606632236368007),(1739,9445818456959444656288),(1740,188022327271455),(1741,711634718332477495),(1742,887312492832915590),(1743,1261037034668236822),(1744,1441187618577842207),(1745,1531270607113789465),(1746,262470492037476332793527459884),(1747,436896996973273113),(1748,8707908162161353261224),(1749,53332152672278),(1750,53332152868895),(1751,108202919607636518030991401),(1752,206716307120201),(1753,67705896988974545163960372),(1754,103366241099924),(1755,1013429776953188487),(1756,131949516365897),(1757,792726454291046533),(1758,1445702214193750041),(1759,117112082899092),(1760,1441187619047546897),(1761,1720437186975244343),(1762,1108007568553951367),(1763,1108007568822427783),(1764,999917328669073543),(1765,2695489),(1766,111225344864159681416273961),(1767,1139543212446990500),(1768,1002816059063748984961352482820),(1769,1261048029516054545),(1770,76167972019532010070442038),(1771,188022998622230),(1772,1261055728110739464),(1773,1720428389808480311),(1774,1720437186975506519),(1775,210014103412791),(1776,170434436251703),(1777,1157564204603293844),(1778,9482765981703577444505),(1779,118211795820692),(1780,1400671166997651487),(1781,495449291633590334),(1782,176477455261727),(1783,74357129229057803783684231),(1784,9334957824339279626393),(1785,981897982156111924),(1786,72845344589573134576918664),(1787,138553498476640),(1788,15033409632),(1789,9445818463007429746864),(1790,99517748945029),(1791,1139538264241643693),(1792,4169432588350818664456),(1793,103366241173677),(1794,633883637721648075729028767897),(1795,9076766473646994022553),(1796,855784545857036423),(1797,1139516820879220905),(1798,117110136447123),(1799,47833118138393),(1800,122060220457095),(1801,122060220211335),(1802,1396163716931960863),(1803,210014103625815),(1804,262472003526792244406432153644),(1805,6494015113553259995281),(1806,1139538264241578153),(1807,9298059812248247607377),(1808,8892402627796626940069),(1809,111225344864159682557190192),(1810,1008926177124515936),(1811,262470492037476332790507159556),(1812,122113314174702019414515753),(1813,122060220588179),(1814,633901773380077451713015414940),(1815,923348437818704008),(1816,954848886466486293),(1817,8264988121267559989302),(1818,8191322755910046236806),(1819,188022327468105),(1820,423386195809214484),(1821,13503521126143398363185),(1822,262470492295739760873408970758),(1823,7822338331541218001049),(1824,2398346971949840891912),(1825,720660063086321799),(1826,14905446628856175190060),(1827,111225344837137533896237097),(1828,1135026966690889852),(1829,959374484917608601),(1830,959370086870941849),(1831,99135754491495030840434713),(1832,1441214007528112175),(1833,31435871632023758280400904),(1834,9298172442926567202940),(1835,113263121064079),(1836,1396172513494884393),(1837,227056735281214),(1838,207265525981278),(1839,544997684298965086),(1840,89464348038150891925479432),(1841,1540287703517159497),(1842,9076653868811560534184),(1843,31434100668023791245508616),(1844,8301994210403799998597),(1845,999917328065093785),(1846,193520556679241),(1847,954875284611965077),(1848,97313087823934),(1849,8191210140627843072027),(1850,968391028141875336),(1851,119860593524838),(1852,4464580496828169379881),(1853,135802303979684),(1854,7932820615056929751176),(1855,15089914069593136472110),(1856,1860043277261791305),(1857,1445712111543705673),(1858,238048629997616),(1859,1261038133911388179),(1860,999917329071923359),(1861,1697913688730034217),(1862,2535563670948496279326200072478766),(1863,58337644489923968843964578),(1864,89464347903039054343864345),(1865,210013633912911),(1866,12148039828),(1867,87971199090711),(1868,132504305901737),(1869,869295345544487036),(1870,981897982156013608),(1871,111225344864159681416372293),(1872,869294245764472994),(1873,17614197995917986568886079444981268486),(1874,824246153117728888),(1875,59243416400319521383055493),(1876,1139543210030604452),(1877,1540278906215915527),(1878,15680200880999730036744),(1879,761196308224704657),(1880,53199193144132843315757192),(1881,103366375415977),(1882,1139510222869733524),(1883,981897982155915292),(1884,1139543212043870372),(1885,869299743725289634),(1886,716156463525953656),(1887,792726454291169289),(1888,7416460411876467294344),(1889,633893309312749000191349375135),(1890,76472859994756558921998496),(1891,8264965591174996852832),(1892,15089819494548301324294),(1893,210014304714799),(1894,626455392838612595821153370271),(1895,8302039255746660786296),(1896,1157557610485874752),(1897,702645112807268373),(1898,9076622342513583374484),(1899,7822243731756700311687),(1900,77380144848943670346776751),(1901,5192923329040788629913211222958242),(1902,6510272534),(1903,6235688627930359955576),(1904,752181411314696312),(1905,5645370294073274646615),(1906,824258248550875200),(1907,6678410487348455309432),(1908,1139543209023971481),(1909,1085495067304075428),(1910,1008928926306238620),(1911,70125519857959036698042532),(1912,135802303979689),(1913,92915712581717),(1914,10330505457795518857223),(1915,8560253131035562279046),(1916,129755862343813),(1917,9298240004617693397188),(1918,135805256892580),(1919,100067437764742),(1920,9297983259302731743356),(1921,193521630584849),(1922,100066162311255),(1923,127555161366691),(1924,1441214007528112145),(1925,62871780364728738858016904),(1926,9482765930569507987520),(1927,139103322095736),(1928,77380587223975882106929176),(1929,47830836387860),(1930,77378373745326066140283042),(1931,99135754568056224639754248),(1932,1153060609405624508),(1933,99135754568056224505733137),(1934,34155733495824480477544465),(1935,633899656173320000190058741928),(1936,5192923331761461956805540697096351),(1937,6862963503626974257287),(1938,12080578645),(1940,76471678925697648844865560),(1941,835669),(1942,1044959371854258309),(1943,1531270603892400133),(1944,9445818463007429492847),(1945,139104395485289),(1946,8855337967673156640840),(1947,1008906378532282399),(1948,1080956277666685030),(1949,5192923316950349756539870892580905),(1950,237502095745118),(1951,633901769099856297131759820824),(1952,42540427911504255559920003829935439902),(1953,1139516821281374293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612671,get4 s2612671 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612671 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x247444581511095 0x2d7c6c783c7140a 0x26641098a6f082e 0x231c0d089b30822) (w 0x3ca4795869b1206 0x26620d0cf43108a 0x1afc4d981c98822 0x3ca479581a10d7a)) (q (w 0x166c4f941a18d26 0x24740fb8bd29b1f 0x3ec7698c6d1776 0x53476e4bd3918e) (w 0x3ec636891d1e4f 0x24740a68d8e9e53 0x309426c8b15078e 0x2c5640e8201118e))) (q (q (w 0xd2c0d581ad026d 0xf8c19a838712a2 0x3c744458b150d46 0x2c560c085391c72) (w 0x15f47694d8f9e52 0x9de30482769e3b 0x18fc504ca0906b9 0x53412782771366)) (q (w 0x3ca679d88c70342 0x2c5420b8e39141d 0x9dc11f89b31d76 0x6045e98c73118e) (w 0x283c59e4b158342 0x2c542cd85a91116 0x2c567928f29123a 0x239c34d8d651205)))) (q (q (q (w 0x35944734b15962a 0x3c340d08f251b1e 0x1afc4cc86bd1366 0x2c564b789a3162a) (w 0x2c524bdc52512f5 0x9dc4b24b159e86 0x3ccc4614b3d932e 0x4c3c24d658c06)) (q (w 0x2c526c7c017001a 0x1a4c7924b158d26 0x2ea40c08bd29c73 0x26ca794c14d00f2) (w 0x1f44289853b08da 0x1fbc51189d3139a 0x15b438287030e12 0x3c742bd85cf0312))) (q (q (w 0x166c2d28999141e 0x1a9479485910b52 0x1e44ac8e390302 0x11b60d0814d162a) (w 0xc6a794c5ff1345 0xb9c64c4f33952a 0xecc11f8ebb082a 0x31cc1158079118e)) (q (w 0x3ca4236891d17a6 0x38e458a81a10302 0x11b611d8eee8343 0x11ac71c83b30be6) (w 0x239c7798b150a72 0x2acc4d141a18342 0x3bbe2fb89a297a7 0x3cee4738f299de6))))) (q (q (q (q (w 0x3c347a1cbd31365 0x1a4c58a81a10d7a 0x2c562fe892c8343 0x24d256ac43b15a9) (w 0x6860d08f0d8d26 0x6427a2c64f0cdd 0x37a470a48b39166 0xab42ed4de98b52)) (q (w 0x114455642ad9b52 0x151c0a58ea29c2b 0x7ba2a3c9950a96 0x1ed42f7454b87d6) (w 0x26560b181988f6b 0xaaa751c0731931 0x1be414c4f478e72 0x1c343b482fb0802))) (q (q (w 0x52c0328ba88533 0x396455f8a669753 0x3d2625787c0957f 0x17aa032c0650315) (w 0x5042a282990f7a 0x3d246e64f4b8bf2 0x390603c8e409e93 0x2dea7a6c6af0cc5)) (q (w 0x135627984d50c8a 0xc9a5bdc2ef0715 0x1fc4ad43278c82 0x1d7601b875c8c83) (w 0x37f27a7c33311e1 0x18247754dfd8666 0x1d6611487589dd7 0x2e1a4bdc6bb12f5)))) (q (q (q (w 0x17f47304f518bea 0x2a1634e8a849cc3 0x55203dc1cd00f5 0x73408a4155839a) (w 0x2b7e1068ade822b 0x3312076c10101d9 0x108421a4cc5972e 0xe0600783808843)) (q (w 0xc9a21ac1fd1c09 0x3a541f943278c2e 0x2ee61298bb887e7 0x3b6a279c4f31b25) (w 0x13346b14d938d76 0x358e1df8a5c899b 0xe02702c3b31d89 0x7dc05843818942))) (q (q (w 0x36ae0a38daa8163 0x2782762c0791791 0x7fc6a74edb93ae 0x13e40388e269a9f) (w 0x1fd45578aaa80e3 0x3d5611d8eb89ea7 0x3b3a7abc0750319 0x26ec4d145ad8b5a)) (q (w 0x28a63048a289d9f 0x26ec31f896f1366 0xf1c4e1867d1346 0x27b429d86b5085a) (w 0x1e9c09d8a23139a 0x2cbc50a879b0f52 0x24744cc859b1e4a 0xa6c3418dfe9eb3)))))) (q (q (q (q (q (w 0xb645658a951766 0x25ec31686090cde 0x1aec79288c70a4a 0x321c4734dff9eb2) (w 0x11e27aec8451eb7 0x11442ff8b490a8e 0x3b3c2d289a300f2 0x1c0c38489cd0efe)) (q (w 0x25644d588e71eba 0x151e4228dff12de 0x231c7598d931e1d 0xd2411f89a89b27) (w 0x2fa2767c3331766 0x144c327867514d6 0x15b422487ef0bbe 0xeb45ef867d0af6))) (q (q (w 0x37f44078ecf1596 0x37fc3168d930a8e 0x3c9446385390d76 0x197a2a3cf59123a) (w 0x364e2018be98552 0x1fdc3b482990fa2 0x18fc2fc86b10ff6 0x26ac4f381411346)) (q (w 0x151c4d982fb12b2 0x2fb44738ba90342 0x3c9448e86a508d6 0x2f545774299908a) (w 0x1f346c94aef87d6 0x17ac3de8a810ed2 0x115c17d85451e96 0x3d1a22bc5f90c7e)))) (q (q (q (w 0x197c20084af0552 0x1c2c3e887671b9a 0x115c0c38b230e12 0x169c17d863f0bf2) (w 0x239c14c89a30b4a 0x26ac352846b17da 0x247479281a112b2 0xa6642285471366)) (q (w 0x386222bcbd312dd 0x1abc1528dcd09f2 0x100420183cb07a6 0x1c2c64c87d10ece) (w 0xbec03c86050e12 0x25644d588e71eb6 0x26cc0d084571e52 0xa644b788450a8e))) (q (q (w 0x25bc2a38f428533 0x2e4461b8ee688af 0x197e0b181ff170a 0x29cc5d4c63f1345) (w 0x2fb447382fb14e7 0x11ac2a389b30d4a 0x3d6432f888b07aa 0x684792891d0532)) (q (w 0x3c9432f888b0b52 0x115c14c8f59123a 0x8fc1f58d9488af 0xd2c4a8811912b6) (w 0x7fc5f38acb0692 0x16442d4888b02c6 0xccc7ac829908ae 0xa6679288c7123a))))) (q (q (q (q (w 0x21140a683d11db5 0x282222bc2990342 0x151e127863f0bf2 0x268a1b2c3650c99) (w 0xf445618bd3849e 0x231c7928df111ce 0x6842cd829908ae 0x266435d8f3e97ab)) (q (w 0x115c0c0846b17aa 0x278c4d14bd58532 0x10043b089ed17db 0x326617d8c3787a2) (w 0x37c44738d939366 0x3c9422b8bd5118e 0x17ba5eac1a10532 0x33d6127835919ea))) (q (q (w 0x239c4d184510bfe 0x3c944d984571dd2 0x25bc0d0829907a2 0x28ec51c445797aa) (w 0x68417d829907a2 0x1c423c4a3988ae 0x1e0a038c60508ea 0x151471e80711d0a)) (q (w 0x334c17d814f02a6 0xbec26a8a390b4a 0xf444ac89ab0c0a 0x25bc14c81a108ae) (w 0x25bc22b8f3b17aa 0x1b9c381414f97aa 0x38c2758f0e8533 0x207404c82111176)))) (q (q (q (w 0x149435d82e705f2 0x1104401819888af 0x1a0c58985df0906 0x3aec53586370d5a) (w 0x120e20e841707c2 0x2c2a373c24f1531 0xddc146480380e6 0x10041fe82e905e2)) (q (w 0x9b42f38b2686ef 0x60c0a586d51962 0x1b5465882748bcf 0x3b740c1814b0bce) (w 0x1ccc07f810d1346 0x1d9c3fc83770796 0x1a942cd81090dc6 0x25640a781a1021e))) (q (q (w 0xefc1a8822b1356 0x2114769810f1206 0xdde473814f01f6 0xf541ec8cb107fd) (w 0x27b402481550daa 0x1e9c593879b0ed2 0x40c59783890f66 0xccc433834b0226)) (q (w 0x53c07d83531312 0x6842cd89591356 0x2b0435b41558302 0x268c1278aad0bc6) (w 0x68448e859b07a2 0x268c1278d3487b3 0x454012801f07b2 0xcfc0c0814f037a))))))) (q (q (q (q (q (q (w 0x166c1e889f302a6 0x960d08155123a 0x1da41c68cb10801 0x2cbc36a87b315c6) (w 0x268a089c59b0226 0x9443341159c2a 0x26ac4ac80e90226 0xf444f9814f02a6)) (q (w 0x6840aa859b123a 0x239c4cc83771e4a 0x141459f8f08804b 0x1c671e80708227) (w 0x2e2a0aac3d1157d 0x7fc2bd8f0f0b5a 0x1d840df81e086ef 0x20cc3ab89d30e36))) (q (q (w 0x16a44b788e708ae 0x53a0dfc3dd02a2 0x920f0c0251e3a 0x2aca1bbc1e106ee) (w 0x2b2c4d18be70b22 0x231c19981630696 0x16942a2807087b3 0x2adc755835b0d6a)) (q (w 0x1d944e989cd13da 0x24741e884010ec2 0x219c081807187b2 0x181479284d50afa) (w 0x6841bb89b305f6 0x53c07d81ff1e22 0x25644d580250b7a 0xdde0f0818111ce)))) (q (q (q (w 0x203c16c8acb1d9d 0x2df4292891d0cde 0x25bc0df860912f6 0x15f4433862d118e) (w 0x3c3c2898674837f 0xd2c1c483f905ce 0x37a21ecc62d0666 0x18f41ec891d049e)) (q (w 0x1e7c3b487b90bd6 0x17fc22889bb0f46 0x16a41ea81bf1346 0x239c012814f01f6) (w 0x3c941bb888b03c2 0x28344d141bf8342 0x2474199834b0712 0x6fc4d982fb13ea))) (q (q (w 0x239c0a780fb0342 0x68679283771116 0x920dfc7d10ea9 0x30dc48e43778afa) (w 0x239c49a82fb0cbe 0x181426a807087b3 0x3ec0ff83d912de 0x24d417d89591356)) (q (w 0x1aec4d988e70d7e 0x78479280250342 0x53c1bb88670206 0x16a41ea8a7280e3) (w 0x24d417d80711116 0x1aec4d988e70d7e 0x1d02012c0250342 0x3312038c2f705de))))) (q (q (q (q (w 0x3ec75a41039596 0x6867928025029e 0x6847698ee90049 0x25ba0f0cf25029e) (w 0x7844d98eef1be2 0x3bcc79281a11da6 0x964638025029e 0x53e46e85fd1321)) (q (w 0x6862fa85fd11c9 0x78646e8603132d 0xdde6008d7b1e69 0x921eccd651121) (w 0x1a2c1b640258d26 0x3421543ff8cfa 0x23ea22bc013002e 0x178226ac9010bea))) (q (q (w 0x1516759823b0d56 0x179e4b685f512cd 0x1f6232fc14113cd 0x3a720b6c17302da) (w 0x171a0b9c56f0afe 0x1ecc3cc46e39606 0x1e660c6871b8e1a 0x6323cfc9bf030d)) (q (w 0x1e430387a398de 0x22ee34a88fa9067 0x2a4a4f3c69511d9 0x23d24f9c1ef0186) (w 0x1a544154a398d2a 0xff45bd84009477 0x7ba556c2ab14e7 0x34ea55fc5b3018a)))) (q (q (q (w 0x177a560c56d0af6 0x23e2581c6350886 0x15fc3f74b0b8d2a 0xb5c14d4b138ade) (w 0x2e2e756870896f7 0x2f562c18b2f10bd 0x216a5f3c2f70555 0x1cfa600c5770afa)) (q (w 0x100a61bc38d0732 0x1cfa5f3c3fd17ce 0xe2a1c8c391073e 0xe2e5568be70516) (w 0x100a1cfc08118a5 0x2ab61c98343053e 0x2112629c59b1b11 0x180432e4cd38d2a))) (q (q (w 0x359634a89989a6b 0x10926bdc2f904e9 0x110c2548013002e 0x1a544bf4d89888e) (w 0x19c22989c89b2b 0x37fe34a891c9bd3 0x1eca70ac76d086d 0x358270cc0d70de6)) (q (w 0x1926b0cdb109fe 0x52c6f440658296 0x22ae3d388aa9bd3 0x1f6a71ec14d1bad) (w 0x8b402a4cf399e6 0x166c27f8a8a80ab 0xd4c0008054845b 0x3416682818a80ab)))))) (q (q (q (q (q (w 0x3a166d8858f15c9 0x3aae2b7857f1be5 0x1994331862710c5 0x189e3c48ca909f2) (w 0x22fa332c6951365 0x24476f486387aa 0x27ae1ee89ea9953 0x932756c69512b5)) (q (w 0x359447c424d82a6 0x36566ca88f49acb 0x106c20e82db1525 0x18244848bf09d6b) (w 0x61a484c62d087a 0x137433a4edd8532 0x3b9e19084149dbf 0xd22779ce810f4d))) (q (q (w 0x34bc2ef4f098466 0x28143438f089a5f 0xecc1908ee71e42 0x207403a896e9dcf) (w 0x7f40958bba9e23 0x2e2e5c5818c9777 0x19d2582cb0508f5 0xc6c76c4f1d89d2)) (q (w 0x2c12790c3a91526 0x534277899108a2 0x32d432789130cea 0x34bc11f88b50536) (w 0x3894194883b00f2 0x1a0c34386a10afe 0x2ecc7998a950c0e 0x22d432a83b3167a)))) (q (q (q (w 0x145c40b46a18c5a 0x2cf617382f90cea 0x3ca62b7857f1c49 0x387418b889f0535) (w 0x182c31686830d46 0xc8444f8a929c3b 0x89c1d98348913f 0xecc7784f358446)) (q (w 0x3cee12786e09de3 0x3cfe12784510dc1 0x4d22f3cdb90bcd 0x9645494f4381de) (w 0x3d2e25484289e8f 0x6227acc2131735 0x16a43754f5b81f6 0x3cfe2ff8f3e8dd7))) (q (q (w 0xaa7aec30f1525 0x38a27afc28f0622 0xba42004e29986e 0x38a671483cd1ec3) (w 0x351a6bdc0771af5 0x166c05c4d478796 0x134c1b2845a9ec7 0xd6455585e9059e)) (q (w 0x375c1e881530d6e 0x274c4e689ed0b36 0xb3e1e98f6082a7 0xecc50a8f331e61) (w 0x1a5434f88cd0be6 0x18b42e187ab0fbe 0xd96468859b1122 0xaee07082bb0055))))) (q (q (q (q (w 0x23ea22dc59b01a1 0x9dc53c44d38766 0x2c541ec869509a6 0xd961b2845b0bfa) (w 0x1ac2269cd0d0b85 0x1f7c34f85f31e62 0x1e9c3d582e713da 0xe242cd85c31462)) (q (w 0x176421e8a789557 0x1eac3ef869f0be6 0x2ecc341859b0b86 0xd9631683651556) (w 0xd9446e86a11ac9 0x2aae188829a8d43 0x259258ac12b1211 0x17cc303866f0a1e))) (q (q (w 0x2b2c3278b3d193a 0x18b41c48f291616 0x1a8449588dd116a 0x3b1c1b94d0d86ca) (w 0x10041e383d11226 0x2d541378881048e 0x1da439789ed167a 0xa6c3f387db0c9e)) (q (w 0x8ac121823f0d3e 0x53c34a88f91a5e 0x19ec34186871e52 0x24ac6868bb3152a) (w 0xd9445a88dd0d42 0x160c43243658c5a 0x11fe23f884e86e7 0x3ce2350ce4b0651)))) (q (q (q (w 0x3d8c34f884f8342 0x2e5c44a4b3d86ca 0x28261278a08972f 0x3272686c607117d) (w 0x2c2a6b2c2fb0c06 0x3272725cb3d0766 0x24ac17d838903c2 0x23741b289971c96)) (q (w 0x2d340c54c9d967a 0x27d44404b4d8402 0x1a940958bbb03ba 0x18fc5044bbb916a) (w 0x20ec0a689911413 0x35240c34e4b9776 0x8fc07d826f1d76 0x244c6d981dd0456))) (q (q (w 0x1c3445a86a51c96 0x20ec34f87e70e5e 0x352649588f91776 0x2d3420c83c706b5) (w 0x1cd40a68d991102 0x1f6c4e687e70e1a 0x2d365dd883b0d3e 0x244c6d9823f1e29)) (q (w 0x23e46a482e7169a 0x237445a86a50d2a 0x32741b2899703c2 0x26425a6cb3d1256) (w 0x18843e782fb1ea2 0x2eee0958e328f9f 0x352634f8e8b1321 0xfac763872f052d)))))))) (q (q (q (q (q (q (q (w 0x383c34f88810fce 0x35244898bbb1076 0x34bc115823f0486 0x1ab433d86830d0e) (w 0x22d434a88f90f9e 0x2d3417d8c9d03c2 0x2cf446e8365132e 0xff417b8e4483c3)) (q (w 0x740e142978806 0x1c643868105031a 0x70e03f8190803b 0x3d7a17bc06d1829) (w 0x184c3e543658186 0xbdc35885490c9a 0x1c344e689ed059e 0x2cbc3d987a70ed2))) (q (q (w 0x193622d85fd0b36 0x171c64084cb1ea5 0x27b41f747cf8b36 0x166c3e787a7139a) (w 0xe64178840287df 0x1f6c50c88de8f9f 0x23942a18b3b0d3e 0x16f40f088d10d7a)) (q (w 0x78446886bd109e 0x166c7404b3d8b7a 0x3ce435e892c969b 0x78459e845b0bfa) (w 0x1b243b64b3d8b7a 0x234435e88e4982b 0x366634485de993b 0x116a719c59b1431)))) (q (q (q (w 0x1a545264e4b9136 0x9472588d71212 0x17f458a88ba9c97 0x116c7258a7908b6) (w 0xffa58ac45b109e 0x15344678d7f07d6 0x1764121823f11be 0x226c46b843d1976)) (q (w 0x383c34a886f119a 0xf642f98b3d1052 0xf663168b1508b6 0x20f443083ef0c99) (w 0x2cf41ec85fd1292 0x160c32a8b1508b6 0xfdc2de81e10d8e 0x18fc70b43d9967a))) (q (q (w 0x19361ef86b687df 0x107420d82e11525 0xc7c04b820f01c6 0x30dc1e68e509293) (w 0x2c5639c83cd852e 0x1f6a4f4c6bd13d1 0x18342484b3d9d02 0x1fa26bfc43d013a)) (q (w 0x4411182251c36 0x221a112c0150016 0x10da3f4c6150c2e 0x221e23d84750042) (w 0x216270dcc4b1629 0x5346cf4e4b8b06 0x39462888f0a9b3f 0x1a7a785c6bd1dcd))))) (q (q (q (q (w 0x122a149c14d0526 0x29ea245c60d087a 0x28643d34a7b8c1a 0x3ca63068aa89e2b) (w 0x227c28d856f1be5 0x27f4479827713d2 0x17d42f986a5112a 0xf6434a86bd0bf6)) (q (w 0x1a5426a489f88b6 0x22ec22d889f1e63 0x1804486489f93ce 0x22ac6bf4f399236) (w 0x23ac479859b02a6 0x17d444f83d90d2a 0x22ec51d845b0bf6 0x1a542a688ea82a7))) (q (q (w 0x54e45d8153113e 0x3d5441783b3177d 0x32ea44fcee90476 0x8ec41a88ab887a) (w 0x116c2fd83d91dd2 0x166c4f58f409177 0x24941d98f0b0d7a 0x8ec3ac8ea9087a)) (q (w 0x195422d85f307b2 0x24341d9827693d7 0x27ac44c890718ea 0x116c2fd86550d4a) (w 0x22660a988bb0a9a 0x243411d843d1d51 0x116c1ec85fb1132 0x227c1ec489982a6)))) (q (q (q (w 0x11cc4f5489f82a6 0x1c0c3d3818b0b8e 0x53422d859b18a6 0x22640a9889f122a) (w 0xf64774883c913f 0x245245dc89902a6 0x226444f88bb1b4e 0x20f42fa88429133)) (q (w 0x3ca41148df11e4e 0xf6411d845b0bce 0x116c0a98899137a 0x11a42bf801282a7) (w 0x35fc2b7848d09b6 0x249244cc43d013a 0x176244fc92d0bf6 0x362400680130856))) (q (q (w 0x15bc25b84df002e 0xc8435e89e90ce2 0x17cc44f88bb8c5a 0xdac7a38276937b) (w 0x19543ac86bd1d76 0x176433e868b13ce 0x26f421e8e990a8a 0x116c2f983d90c5a)) (q (w 0x3421449bd82a6 0x23ec2fd88f293cf 0x20f42fd883493d7 0x116c34a89ea9477) (w 0xfac0b683fe98eb 0x1a544158e0f10e2 0x226477c8e990bb2 0x17cc2a18c75087a)))))) (q (q (q (q (q (w 0x18b44de815308b6 0x5b61ec86550eb2 0x2b2c18b82590501 0x5b411d8eb3075a) (w 0x116c2f983d90eb2 0x3ca20b6c65502a6 0x3cc21ffc2230452 0xf642f3843d0a8a)) (q (w 0x5b40a9845b0be6 0x244c73c8d4a82a7 0x26440f088dd029e 0x114457f416d82a6) (w 0x5b62bb816c87b3 0x378a2a2c1531615 0x26f60f083330256 0x16940a582f71c4d))) (q (q (w 0x2f5471b89bb1836 0x2d2463f8479095a 0x28bc4de883b00f2 0x1f9438689cd15ce) (w 0x1a7c22887e70fb6 0x23744c9894512ca 0x37924ddc54502a6 0x5040c349bd887a)) (q (w 0x32c457fca250daa 0x1da445f84030796 0x31d634f87e70e1a 0x1cbc53f822b1155) (w 0x30da455c69f0fce 0xbdc1678c7515fe 0x1c3451788ab17aa 0x1a7c3f387e50ed2)))) (q (q (q (w 0x15144dd89bd1076 0x78446e814f1a96 0x54c4a289931322 0x36ba0b6c57702da) (w 0x20cc41d48ab8682 0x22ac0ee8bbb01f6 0x24ac31f85450766 0x259422888dd0d4a)) (q (w 0x7844cb8afb02a6 0x5b41bb81531322 0x22ae31f8bc08a8b 0x36c43ed89bb9502) (w 0x2bfe0a68a08937b 0x1dca2a2c5770a89 0x289461b46138c26 0x54c2bb88dc9777))) (q (q (w 0x54c3508b0a9783 0x151441d843d0d52 0x9d2350c15303c2 0x1cdc15387950a0e) (w 0x198c25784cd0f82 0x27343f3872f1ea2 0x18fc70b87e30fa2 0xa9e34f87db13da)) (q (w 0x23e432b8aff1225 0xbf440b82010d2a 0x360c44082a705ce 0x251423586a51256) (w 0x1f6c4e681531326 0x265c0f08afb0d3e 0x151435081a102a6 0x121a0b6cbc102da))))) (q (q (q (q (w 0x5b20d0c49100a6 0x15dc4c8416d8aee 0x5b60a9816d03c3 0x1f1a153cf351129) (w 0xd7c07b44cd8266 0x1f9c39a814d07a2 0x40a07bc7db13da 0x3b1c3e98a710242)) (q (w 0x40e45a8f4f1c12 0xd7e287851b0019 0x22d408183ed1d99 0x141e30688988207) (w 0x2a046c683550be1 0x259444c883a86ab 0x15162f985fb0aee 0x3ba44b289bd132d))) (q (q (w 0x1a5441d88f90a0e 0x150c0a9816d0a8a 0x91c75f45078aee 0x114438686e11792) (w 0x3ca434f89650fce 0x291c6da8bbf01f6 0x8ec44783b31b66 0x1a94495869511f2)) (q (w 0x244a2a2c153116a 0x383c07b88810206 0x151434f869511f2 0x8ec58540f782a6) (w 0x265c4b2843d1d52 0x54c07b85f50bf6 0x7840b685070aee 0x51c0c540f782a6)))) (q (q (q (w 0x54e17e84a68207 0x5b65128a110da9 0x78612184470bbd 0x129e34f82fb14d1) (w 0x1d12283c6bd1269 0x195e18185458da6 0x2472350c3cb14b1 0xf44467479598a6)) (q (w 0x269c27f87e88f83 0x186e049861a8fd3 0x154a4a2c13317b5 0x1a444d749a78a5e) (w 0x284634a88fc937b 0x2a141e385910d6d 0x1a4c4bc4a6986d2 0x26f64de89aa950b))) (q (q (w 0x26ac4de85771509 0x5c40bc8774937b 0x22140bb836c950b 0x31ec35985a3078e) (w 0x2672442c69d0c2e 0x32ac2ac4afb8bf6 0x344c2bf856f150a 0x22f6297869d117a)) (q (w 0x1a7c3ed89ed1109 0x25e445e896915f6 0x26ac3488693135e 0x28444c98333130e) (w 0x22164d58917137a 0x25c245ec6051c45 0x245e4cd89810fd6 0x155c2ac85b708cd))))))) (q (q (q (q (q (q (w 0x2fd41d2831a937b 0x2dd2508cc051712 0x17d44bb42db85b6 0x249c07b8928950b) (w 0x2c2e707897295ff 0x2b9c0c58d0108f5 0x2dd63f387e50e1a 0x2f06481869311e9)) (q (w 0x2f2647a802511ed 0x25825eac6951319 0x1e1a63ac81300ea 0x25fa63dc0f7004a) (w 0x3dc4814d01804a 0x1a546804d8391ea 0x3aec20b4d019b06 0x36be63983b3047e))) (q (q (w 0x36bc680c5771a01 0x3dc4634db38d7e 0x91c4004de3915a 0x1a546c148018fea) (w 0x360e2bb897f1c16 0x25dc2fc873102a5 0x3b3c0c2897d0e12 0xecc07d80ef0456)) (q (w 0x340463684a318e6 0x51c6c188d900e6 0x15dc41b887d1026 0x36cc1028215041a) (w 0x1e42680c6bf1bc6 0xda434e80ef1746 0x3ccc19586d106d6 0x1afc11f8ebb082a)))) (q (q (q (w 0x31cc01c83330766 0x1a9474d88c518da 0x154a5d1cd010da3 0x2e8c6ca4d8388be) (w 0x5c44d64ba38aee 0x128e1998a0b0946 0x22b434e83a71b2a 0x34045d1857712e6)) (q (w 0x1a742514a0b8d7e 0x2e8e349895a8947 0x1afc1d384a31c71 0x231a1d3ca0b0a72) (w 0x3b94251c8950d2a 0xe9e1fb86a5074e 0x2112680c4e50ce9 0x1a4c4c64db38d26))) (q (q (w 0x282c6f2c0251bc7 0xadc6d443a7874e 0x16bc6c142b78bb6 0x943688f249b07) (w 0x2a21d3c3a71416 0x1b461c48a930586 0x349c7158d190851 0x1a74286845f1b06)) (q (w 0x16bc6a64d278b5e 0x282c34983a69a9b 0x282e3f088b0874f 0x378a6f8c5771b29) (w 0x120c5498bfb02d6 0x941d382130d7e 0xe9c6f880251416 0x120c74d8dae8907))))) (q (q (q (q (w 0xe9c10986bf0d4a 0x22c401288ac8907 0x2fee34e8e069417 0x37c665980251a75) (w 0x36bc3f0c7e11415 0xe9c10986bf0aee 0x1dc3be89769417 0x25f446c8bf31026)) (q (w 0x25ca3bec02512c2 0x250c462877d1bca 0x15dc3f08f590d7e 0x1df61d382130906) (w 0x5ac0ca8b910271 0x250c4628a0b0efa 0x120c2bb857d0fc2 0x4e635f83a70426))) (q (q (w 0x177477e86890aa5 0x136c0098466874f 0x1df6349891c8907 0x36523a8c0770ea1) (w 0x15dc6ca8d8b0d36 0x30423280608fc3 0x1e1c0b48b7f00fe 0x16bc1c248c59582)) (q (w 0x250e3498f0e870b 0x49c19588c5070a 0x3ccc20b8d5105ae 0xecc6ac8b9716be) (w 0x1f8419f857714de 0x2ca195c6bf0426 0x3ad44a585211b76 0x66c1db8a931292)))) (q (q (q (w 0x107420d8225152e 0x1afc067831f012e 0x1a6c4bf40cf8426 0x1f62290c695044b) (w 0x1a543f747e18d2a 0x38142b6857b1be6 0x1b52462c32b0426 0x1c64054839101da)) (q (w 0x1ab431086610fae 0x268c31f825304aa 0x26cc4d585550276 0x188431f86608153) (w 0xd82076c6ad1346 0x26cc05480ed037e 0x247440e888b10ce 0x155409d80010d2a))) (q (q (w 0x2f041d385f3078e 0x13240678e050272 0x13bc2bb8e3f0afa 0xb9c20b855502ca) (w 0x2e3c24b832b083a 0x16bc10985cf09b6 0x3ec1c186bf118a 0x6c4578039148e)) (q (w 0x2a4c24f841d082e 0x15540af81690656 0x84c35f85cf09b6 0x9fa054c8c50b5e) (w 0x22bc01c830705b6 0x128c24f80a90122 0x136c2aa816902be 0x381446285af0b9e)))))) (q (q (q (q (q (w 0x2a635f82130656 0x1fbc2bb86931a75 0x3b62b6857b019f 0x1afc10980a91a9a) (w 0x15b424f80ce8153 0x31543a98716819f 0x3b4c433881d0da2 0x211448e89ab1116)) (q (w 0x28e20dfc00112fe 0xd862bb832b8d26 0x15f42bb8139037e 0x123c2e886ad0766) (w 0x8540d98e130912 0x4c2648d4d0b5e 0x32ac06781bb1b6e 0x33e35f856d0152))) (q (q (w 0x35342ad820502f5 0x4e406780110952 0x33e35f856d0152 0x33a0d9c67b1825) (w 0x5c00680cf8af6 0x1c0bd41bf8ada 0x167c32286b68707 0x434797818c874f)) (q (w 0x1ea451187b30e1a 0x19862fb8d748947 0x1ade0bc81710849 0x162a368c3d119a1) (w 0x23ca2b1c5410ac6 0x28123a9c8070132 0xf9c51943b7876e 0x1a8c1d489208faf)))) (q (q (q (w 0x90c5e18b288753 0xcec0b880f8918b 0xb141ac40f98a6e 0x1a0434685529243) (w 0x109c21485529293 0x28ce348878c9417 0x243a51cc6930f0d 0x2bfa54bc911004a)) (q (w 0x1f0c3154b7f8d26 0x290c1a5462b8e82 0x1d0619f8389073a 0xc6a3e1c3951671) (w 0x399420d8a438672 0x9407b89749723 0x35047848eba972f 0x33125e0cc930666))) (q (q (w 0x3a8413f4c139602 0x23dc07b8bc8998b 0x2f2629e8ee291ef 0x22b26bac3211e0d) (w 0x1a444654d958d26 0x30ea6ddcc7b1b5f 0x1562703c223044e 0x1a740b58c8f1ad6)) (q (w 0x113c23a4d6b8a5e 0x30ec44a4e09899e 0x88c11387870d2a 0x1a4c008800b002a) (w 0x177a705c827118e 0x385e11482230c5a 0x38de12a84550be1 0x8a411186091551))))) (q (q (q (q (w 0x34e62c88d389c73 0x363271fc4db08cd 0x36364f689e30ebe 0x89c1118c3b1b29) (w 0x33dc1554e99912a 0x2c742895a9d37 0x1ec2750c011002a 0x396c3b04ea994ce)) (q (w 0x3afe348895a9d6b 0x3b1e00880150016 0xc026ddcdbb12b5 0x28643d845458a8a) (w 0x3b1e76388ca9d9b 0x2e8a767c3d70d65 0x22b4008800b002a 0x1ec431f8d2c9dc7))) (q (q (w 0x3b96008800b002a 0x1e9450483ff1121 0x154c2aa869d0276 0x117c3d885f51dca) (w 0x1e442978ea11152 0x4400a800b18f6 0xffc2b784a887ff 0x54005895b0afe)) (q (w 0x2c4ad8d950022 0x256c6d78011002a 0xffe008800b002a 0x340a454c2051719) (w 0x22d411182270aee 0x54705818107fe 0x100a681cec70016 0x15e47714daf85fe)))) (q (q (q (w 0xffe68183ff116a 0x22d62ba856b0951 0x444ad83ff0fc1 0x2bba1ffc0150016) (w 0x278c3d847e182ee 0x2e8e5d187869a07 0xffc21484270ab1 0x3b1e2fa87b09d43)) (q (w 0x16445054ee38d3e 0x3b8c4ad4a0b87fe 0x1f6c4f68d029dcb 0x3b8a772c3d11dca) (w 0x1f7e75487f50fbe 0x3b943d2869d1415 0x21e40bb8ea09417 0x256c50587df07aa))) (q (q (w 0x1f7e77287a50d3a 0x282e3c385771465 0x1e9242bc85714cd 0x150c0b58a8f07ba) (w 0x1ec42fa8e5e94cf 0x299c2aa859112b6 0xc02533c3ff084e 0x18443a382671e06)) (q (w 0x188415185d90dd2 0x1e1427f8e230cba 0x10943ba842b0caa 0x1f94517863f07fe) (w 0x17d434f87e30fa2 0x1b52180c95b0f62 0x17aa3a3c0ff021a 0x11be29d818908de))))))))) (q (q (q (q (q (q (q (q (w 0x4243ec80b11d6d 0x129423780fb021e 0x2a045058499093e 0x38943bb870d1446) (w 0x28243f387dd0fb6 0x311c2358db10602 0x1264252849f0fbe 0x299c3e383db07ae)) (q (w 0x1ec431f895b0bea 0x1a743d283dd10f2 0xffc21385550276 0x183424640b18b22) (w 0x4261ff8427084a 0x1c3408480630315 0x1a7c50487e70eee 0x109c2aa813b0bea))) (q (q (w 0x2c46c7859107fe 0xffc24c84a5093e 0x299c3e3869d0f4a 0x1f6c76687b112b6) (w 0x256c3d885f50d3e 0x1f6c51085528163 0x109c4ad85f50d3e 0x18fc05883ff0852)) (q (w 0x1cd479e40b18f62 0x105c535841c8213 0x2c60588d028603 0x2c2237cec712b5) (w 0x256c34f87db13da 0x350475940b188de 0x32cc63d8a3288df 0x129424c849f0162)))) (q (q (q (w 0x3712058c95b07fe 0x16ac6e247dd8b5e 0x282e34b89b69413 0x18144d94a21804a) (w 0x299e12e827e9467 0x1502535c691108d 0x3d42154c478252 0x19f42ab8dc502be)) (q (w 0x59c3c840f58d12 0x1fc3c84c7b82ba 0x2443c84cb38116 0x1fb460c4d03810a) (w 0x15023f6c39d0d4e 0x34cc1ae45d58baa 0x388e21e86fc9a67 0x138607284e101b5))) (q (q (w 0x21da711ce2317e1 0x2cfc5a54e5f8b6a 0x13c45164b3f8a02 0xa640c545998b32) (w 0x61a750c06704aa 0x155232cc6591942 0x335a650c4e509d2 0x39c3674cd780f2)) (q (w 0x62a754c06700de 0x2dd2023c067008e 0x2f0275bc59100f2 0x14cc68f4bc18d3a) (w 0xe8431286a69a3f 0xcd418d86c28743 0x10da312c413082e 0x16ac43b4437895a))))) (q (q (q (q (w 0x3b1e2da8d8890ef 0x2692766c43f188d 0x12842c54ee39cb2 0x13742964ee5892e) (w 0x32ac22f800c8a5b 0x171c4df8b2c9957 0x3c1e26d85549df3 0x3c260b4815f0fb1)) (q (w 0x38ba785c4b70921 0x7f44764e2f88d2 0x331e66387609e4b 0x3cbe127810906b9) (w 0x3cc62e48e5b0f4d 0x3d5a653cca70ca5 0x4d2587c501161e 0xf545444f35800e))) (q (q (w 0x3d0634889049e7b 0x3d1e337830f0ca5 0x201c438807313a9 0x23ac4668215040a) (w 0x3d46054882b0272 0x17062e08ab9179d 0x17fc57c87810be1 0x290e52184148f03)) (q (w 0x3b1a33ccf470cf1 0x23dc7a04ab98b6e 0xc3c5498f32979f 0x1e7e3cf85c89d8f) (w 0x3aac7a04f338276 0x27ac26a84931e8f 0x3d662d18d609ea7 0x19547afc69113f9)))) (q (q (q (w 0x83c73c88ec9ec3 0x9c403b880701b6 0xab4127822b0f6a 0x16447582b70bb6) (w 0x323c07a8e130896 0x23ec7a98e350aaa 0x111c7848f61119a 0x36242b0843d11e6)) (q (w 0x93c4d886f680b3 0x1a7409d88eb0312 0x1e242a985550e42 0x11e426584f70896) (w 0x1c343978ae71c9e 0x23bc34f87e70fca 0x23ec7a9852f11fa 0x10f44798079085a))) (q (q (w 0xab42b588f8855b 0x36242af88cd0ac2 0x23aa02cc0591056 0x225409d86b7158a) (w 0x16bc06888f8855b 0x155215bcf530b22 0x2b9c23c844b055a 0x1a7c3f387e50e6a)) (q (w 0xab603c842d1ea6 0x23cc22388fb056e 0xade02c88cd087a 0x388426e84830aa9) (w 0x328433e85db1b52 0x20ac7848f6113ca 0x14bc02c84a1056e 0x16621e8443088e)))))) (q (q (q (q (q (w 0x176c339827b1ce9 0x2bf426d87d91ebe 0x3d402c86551942 0xade2238f090aaa) (w 0x22ec3398e7111d9 0xf74348890513fa 0x16dc26e88eb10e2 0x328415b869d0b22)) (q (w 0x14bc7848f4713ca 0x16602c84470caa 0x29d44fe82e70ce5 0x137443883d50d22) (w 0x19542c885b709d2 0x5dc34e855c856f 0x157e6ef88ea8997 0x1ac42d188710996))) (q (q (w 0x145c339863d09ca 0x2b9c64488070646 0x1a7c3ed87e513da 0x10b4297857711f2) (w 0x10f4479882b056e 0xade7a9860b00b2 0x1c8603780670d9d 0x21023dace6b10e1)) (q (w 0x143428788f909aa 0x14bc62344d589de 0x210447c47d9888e 0x13544f5832b0aee) (w 0x1a746af44d589de 0x29d6755832a93d7 0x13564818f4109aa 0x1ac06980230319)))) (q (q (q (w 0x34e39e88868047 0x1cf62c885a30f69 0x240c47b8f530655 0x221e35e8ec68f6b) (w 0x240c47b84931d55 0xaea562c9030656 0x311e18682010186 0x3226481856f0655)) (q (w 0x15fc21e8cab090d 0x240c44a88f70656 0x3532644c4d51912 0x15b46f9824f1ea2) (w 0x4e435f857b11d6 0x23ec476890311ee 0x357e644860d119a 0x168c2aa817710e1))) (q (q (w 0x3d0c2aa4da98b22 0x4d239ec5910e7a 0x93c3a988eb16d6 0x1edc51785ed15d6) (w 0x1cf435887f50ff2 0x10f42c18489005a 0x23546c588f51bce 0x183446687b508d6)) (q (w 0x357c47c8c8911f6 0x23dc22f8ac51202 0x240c53a84d51206 0x1cf656288d489ab) (w 0x240c47b845f14e9 0x23dc6d4855e8ea7 0x1f6c4f686b11206 0x1ed447c87530d3e))))) (q (q (q (q (w 0xd84481873d09aa 0x24c6b443619206 0x157e21f848889ab 0x117224dc4970935) (w 0x1ac623a847d008a 0x16fa39ec1f50fc1 0x1ed62cf875389e2 0x23b23f0c3dd1bd5)) (q (w 0x27f430582b71176 0x122a15bcae51202 0x3d02245c08908c2 0x4a45fe48bb8aee) (w 0x168c1ee8ce691db 0x112c2c88abc91ef 0x2a7a4fec5590aae 0x1f647844a758a5e))) (q (q (w 0x23343058058953f 0x17bc2f5824f11aa 0x23e202cc8fb1ea6 0xcb62c885af065a) (w 0x21c40f78dc31e49 0x1fdc35983c707ba 0x112c27385eb0f72 0x240446a832d0aaa)) (q (w 0x182c466432d91f6 0x17bc02c824f0bb2 0x241431688fb1ea6 0x155422583410d22) (w 0x1a74475832d0cfa 0x23cc7a3852f13ca 0x3d4c348890506c2 0xf744714059953e)))) (q (q (q (w 0x1642c885b710e2 0x3d1c4f2869d11d6 0x1667a98a9f0a5e 0x240a196c5011081) (w 0x3d4c068405980b2 0x37ca1a0c5911206 0xd0447c85af0aea 0x6b461043418ac2)) (q (w 0xd867a9869e835b 0x23cc15682b71199 0x10f42238eab11f6 0x1644158691120a) (w 0xd843f28a2f1206 0x1504481834111f2 0xab648188bb0a5e 0xade481857f1e81))) (q (q (w 0x1e221a0c00f1e69 0x23cc736806f1632 0x23bc6f98cab0992 0x3d1a1b0c89511fa) (w 0x1a7447583610942 0x4ec2aa852f0aae 0x325c3f3870d031a 0x28bc61982ad01f6)) (q (w 0x240c7a9869f0fca 0x203402c882b056e 0x3d4c34f87e5145e 0x16bc6f943619206) (w 0x1a7447545ef8b56 0x20ac09d8145168e 0x3d4c4158c9700b2 0x1ee602c80fb1206))))))) (q (q (q (q (q (q (w 0x3ec02c8c971055 0x80c01948959ea6 0x136c0318075100e 0x156c479818d09ce) (w 0x1c3444a813b0aaa 0x1ee4438869f0fce 0x240c7a980591056 0x17bc1568df301f6)) (q (w 0x15ac15b836111f2 0x100202cc36111f2 0x33cc34f42ad8542 0xd8667c85c2856f) (w 0x11222f7c3d11b81 0x1e1a01bc0370982 0x1306077802d009e 0x1e1a3dcc165140d))) (q (q (w 0x2dea3c3c16702ba 0x9fc1bdc37b055e 0x20ae3488980900f 0x327a438c6070d3d) (w 0x1554346844b093a 0x18a224ec1770aae 0x26d2314c6d30f7e 0x1a4c4db47bf922e)) (q (w 0x22ee3488bca912b 0x1092466c691131d 0x1e3a46ac5dd1652 0x2354121878f8162) (w 0x181c001887091ab 0xffc461400380f2 0x23be34889b491d7 0x177a479c6931365)))) (q (q (q (w 0x23a2222c243088a 0xef41a748f98d22 0x8fc31c48fd847e 0x3aec580874e8c73) (w 0x2406349897c8e9f 0x236248bc69112e1 0x1a4c4934a078d26 0x474096878e953f)) (q (w 0x2b1601b85de823b 0x2ca641b80251071 0x17625b5c23f17fd 0x28cc4b74b7b9b12) (w 0x26da519c37711ce 0x944c64bfd8d32 0x15c41a04bff92fe 0x127a610c5310a82))) (q (q (w 0x133208dc11b0252 0xbe45a941298242 0x32264fa887c899b 0x267a1c2c2150709) (w 0x267e10283b30d7e 0x1b3a679c1070319 0x70a6afc2f700ca 0xcdc05841c382c2)) (q (w 0x35a61a882430696 0x36a631686090bb5 0xffc46182290446 0x15ac2ba87ee8453) (w 0xffe1ff87589187 0x23aa3acce1711d5 0x1a4c5104df39c72 0x2b062bb8ac09443))))) (q (q (q (q (w 0x31ea6bacd7511d5 0x16c47444c7b82d6 0x6b619e81ac9c2f 0x4a2538c3e514e1) (w 0x80c55f41298256 0x231609988c4957f 0xea23ebc1770fad 0x14d450443a987c6)) (q (w 0x327e34e8c9e9413 0x26523a7c3e50e9d 0x1af413b499583fa 0xffe1ff8e1c84ef) (w 0xf62315c6150c55 0x17dc45543d98bfe 0x59e0b383469157 0x3b521a3c6150c51))) (q (q (w 0x7d457746159d2a 0x2bbe35e8f208c53 0x28424ddc5f71375 0x11342cc4a118d82) (w 0x16662ff8cd6889b 0x200a66bc2f91d45 0xf6c490480385f2 0x38760a48ea09243)) (q (w 0x2692313c6050c4d 0x245271cc9710bf6 0x2692735c90d0bf6 0x365a738c9b50bea) (w 0x15846cbc6c10426 0xbd61cd82f49d13 0x3a5673b85fb1b1d 0x3a864b886011369)))) (q (q (q (w 0x23a2751c00d0f1d 0x2362755c9710c0e 0x2f62763c9770bfa 0x2fec3d24bd9851e) (w 0x1f823d2c4270852 0x52476447e18b46 0x3b560c6818b17f7 0x19c36c8ec91d0d)) (q (w 0xdaa764ced500de 0x2a7c49a4ed59d76 0x22be09388ae9e13 0x2eca790c12706a1) (w 0x3c9635e862d180e 0x32fe1e88cbf1bbd 0x25da5c6c4b71719 0x25da79ac02501ee))) (q (q (w 0x18ac32e4f418af2 0xb8e17186509e87 0x19464d186931e81 0x137c2bf856f1d29) (w 0x18b44f486bd0ce2 0x179c53c83210be6 0x23a407b88d889bf 0x11ec21b847893d3)) (q (w 0x79e0f383f0886f 0x3aba1f8c3d11095 0xbfc524447b8422 0x3a567098e349097) (w 0x10da757c24f1349 0x17e45c34c15982a 0x1a4c53a8980970f 0x379c4c04f41936e)))))) (q (q (q (q (q (w 0x90c5cc4f478d26 0x232c3c68c4513ee 0x23a27a8c43d1a3e 0x1244738860d1e76) (w 0x15ac72a843d0fd6 0x3cee4db86931302 0x14c7a886951209 0x26dc34989811e76)) (q (w 0x26d279dc44b131e 0x183430488e90a8e 0x10f42b58e55090e 0x26dc34989811e76) (w 0xa0279dc98f029a 0x3d4611d888f148e 0x241634a823b1209 0x2ebe36f8e0d175d))) (q (q (w 0xa227a9c1ff0335 0xbf403d4f5f847a 0x3cba03dc27104de 0x25aa797c14d0b36) (w 0xbe465c40938126 0x3d8604e8ec092d7 0x242c7b1c15d1ba9 0x3d9e27f88409ecb)) (q (w 0x375648f890b1ba9 0x37541e78ded0801 0x356c446893705fe 0x207c36f81971ea6) (w 0x22544c0847b1c1a 0x3d9c4cd447b936a 0x26dc4b88ea108f6 0x3d9448f447b936a)))) (q (q (q (w 0x23c434689f69bab 0x26e41c48db49ecb 0x296c44689b99bda 0x330c49b8dd51eca) (w 0x22544c0847b0d1e 0x37544dc893688f7 0x2ebc6ad468f911a 0xc5c30c49b990aa)) (q (w 0x23c41a8833517b2 0x296c0b080910472 0x37541a989b90d1e 0x26dc44a89811196) (w 0x228423d461988f6 0xdfc5ec829a88f7 0xcdc36d8a5f056a 0x2b5c42a437f8a66))) (q (q (w 0x22544c0861908f6 0x300c4e889a488f7 0x21c1b48971123e 0x1866446859d00a2) (w 0x18643c68a270145 0x26041a58945080e 0x2b5c4cd88e9112a 0x6540fe820f032e)) (q (w 0x3aac70f85c08c33 0x1e34216808712e2 0x1a3419b88ed177a 0x207c446859d0c32) (w 0x6540cb820f03fa 0x266c47488951302 0x131407045c195ae 0x26dc23d85c0898b))))) (q (q (q (q (w 0x22545f889808b83 0x22342ce818f1792 0x22544c085c103fa 0x2a2a30cc2131336) (w 0x22342ce86191c3e 0x84c10781fd1336 0x38230cc5c10276 0x15ac6c48515018e)) (q (w 0x23c64e789a48d1f 0x1d74347899b0b3a 0x28c68f830d085a 0x77c6048b810f1a) (w 0x170409d88e90a86 0x2dbc6bb897108f6 0x22544c08e4d075e 0x1a3e30c819b00c6))) (q (q (w 0x1d76476868d1701 0x1a3c44689b994b6 0x170444a89810336 0x3d8c48f468f8c32) (w 0xfd46bb878c939f 0x186434789d18f8a 0x22fa30cc8951302 0xe24446868f879e)) (q (w 0x6547268a5b139e 0x26dc75588951302 0x387c4204a8b88f6 0x3aac3c6807f15af) (w 0x2e06465847b06fe 0x223256bceab15ad 0x1b6c1c481a910c6 0x1fc3c6853314ba)))) (q (q (q (w 0x2e0449b8eab15ae 0x1fc3c64ad7975e 0x17f44d24b818116 0xa4c4cd4bc991d2) (w 0x300e5b78af48527 0x375636785930b85 0x39360b4815f0f19 0x33d422585551e82)) (q (w 0x26e40ca4f41934a 0x266c09581ff1ea6 0x186454589369373 0x27443ae8e4d131e) (w 0x15e409581950336 0x3d0448f46199336 0x37046f6898f191e 0x172c49b881f07aa))) (q (q (w 0x2f2430c82130422 0x266c4db812b11d2 0x26d230cc9b9111a 0x1d844f68dc31142) (w 0x84c49b89a5114e 0x263c2d789eb123e 0x66a450c38908f6 0x2bf46ce88a1175e)) (q (w 0x263c5e2852f0b5e 0x26e4446861908f6 0x26dc2ba8e490af2 0x1866095899b0ad6) (w 0x4ac0cd8e0d0dbd 0x167421688f09143 0x296c4c78d1f111a 0x1d744b88e4d0f1a)))))))) (q (q (q (q (q (q (q (w 0x66c4e8813b00c6 0x186409581951aee 0x32923aec8a111d2 0x14cc36d81af0352) (w 0x65c3e28092835f 0x370440f40938256 0x1f9c52f87691702 0x3aac347869f0712)) (q (w 0xdfa347c3cf11d2 0x26da0ecca5f03b2 0x65c44680930d1e 0x1584709437f8256) (w 0x14bc0188ca50146 0x8242e0898f178a 0x1d7430c85bd041e 0x24da2e0c12b032e))) (q (q (w 0xdfe04985c106fe 0x4ac70686df032d 0x263c44d8d568d1f 0x33a44d28e1f136e) (w 0x7641f98b810d3a 0x247c0cb85c100c6 0x24c4b8868f06fe 0x1d7430c812b1196)) (q (w 0x247c6fe89ce83b3 0x111c726437f83b2 0x36b44c745c1978a 0x223430c81d90b82) (w 0x1bbc16841d986fe 0x1bcc6e08e2901aa 0x171c22987b30ed2 0x1dc22682f9145a)))) (q (q (q (w 0x26bc4b88e1f0b36 0xb4640f893710d2 0x10fc7728e2f0ac5 0x77c30c85bd05a2) (w 0x63c0b0813b03f6 0x23a40b1891f14b6 0x4ac0b2898f08f6 0x1d740ec81fd03e6)) (q (w 0x23b40178b9882c3 0x2b5c4db418f8256 0x4ac0cb8093031e 0x1d740ec81fd0c32) (w 0x24c74a42d182c2 0x15847728161032e 0x18642de852f194a 0x1d740ec81f30256))) (q (q (w 0x229a049c2d1131e 0x46450f41619bda 0x70a0ecc333024e 0x22544c041c383f6) (w 0x307a168c09303e7 0xccc548437f82d2 0x1e340278a66887f 0x110c31c444d94e2)) (q (w 0x289409f8c9688a7 0x1da471486d508f7 0x1a7c3f3870d05ee 0xc0c1d38e1a8ac7) (w 0x28943a287a300d6 0x248461b86d30daa 0x27b45178a49181a 0x52409f87690e6a))))) (q (q (q (q (w 0x1f6c3f2838d0732 0x1a7c30f82b70fce 0x2aa44c0430387a2 0xc0a2e0c693120a) (w 0x415b81490ac6 0xe7c40c430386a6 0x38ec73b82ff08ca 0x1ec439b87cb0956)) (q (w 0x95c00d87270e56 0x18746518247045e 0x2694146857316d2 0x218446f8c230d22) (w 0x38f44c2888311f6 0x1f6c4f68c0d139a 0x1a540a2813b0542 0xd4c00082b70292))) (q (q (w 0x30ac3b48a491242 0x1a7c3f383d10e6a 0x2702117c3030c3e 0x93c5b242b780f2) (w 0xe3e1c78cd0873f 0x2aaa2b1cbdd1cc9 0xf546984619863a 0x164e6af85928c73)) (q (w 0x1a2437e802f1551 0x1b4e76484948d1f 0x1e2236dc0ad1669 0x8c453f46df986a) (w 0x23d402c8bce8ddf 0x17c202cc9031b16 0x3d7a393c2c50596 0x10bc727472b812a)))) (q (q (q (w 0x144132473789ee 0x1d160a48ef484cb 0x197433182a30a89 0x15163b887da8547) (w 0x25ca3aec4e71cad 0x13741c047718d26 0x38c06d84bb0a56 0xd2a1c0c0bd00fe)) (q (w 0x2ca295c3370232 0x12ee4a580e30976 0x2c041d7837b05c2 0xa3c18684ba8f97) (w 0x20664438a6e8977 0x10740fe8af309a5 0x221c20a88191306 0x134e1d986bd1162))) (q (q (w 0x16240cc6bb1505 0x223c02c489b9602 0x23b61d980589143 0x1132478c3d1073d) (w 0x248c7a78c030242 0x1136465888f148e 0x2c046098a5f1929 0x18347a8488f9196)) (q (w 0x247a47ac0f71196 0x211c482844d173a 0x25c42288e3905a2 0x113607b89a511ea) (w 0x91c56e84511349 0xb44423814d089a 0x48421548f581ee 0x18342e0872b1af2)))))) (q (q (q (q (q (w 0xc1c12d88f512e2 0x25c22e0c44d01ee 0x223c02888f51d82 0x113407b88cb0b82) (w 0x96412e888e8b83 0x3dc22685c1123e 0x1e42288cd4889b 0x15ac72a84888b83)) (q (w 0x223c22d899a911f 0x2f242e08971087a 0x8ac168884711d2 0x14402f82471806) (w 0xccc4a8878d134a 0x17064658b0114be 0x247c4468f011035 0x3ec2e08f131037))) (q (q (w 0x232c5808c6712a2 0xb44423891f0666 0x25145d0881a8b83 0x247c19983690276) (w 0x18c31f87be9037 0x9c46eb8c1b0bda 0x1f6c39789cd1502 0x9c22f6c69f0fce)) (q (w 0x17b40c187bf9922 0x206c12385390456 0x3ec1a682d1108e 0x1fc22f6c91f0666) (w 0x17b44d247f18402 0x23a45e4891f07ca 0x1f144b845ed8b82 0xb4442388e900f2)))) (q (q (q (w 0x1efe12387be911f 0x207a447c88f0f19 0x18c039888f0fe2 0x211c474822b0f7e) (w 0xb7412f8bc905a2 0x48464a47bf85aa 0x1fc43df834c8fe3 0x22323dfc33304be)) (q (w 0x206c2f687bf1e26 0x211c5e485c107ca 0x1b8a2e0c91f05a2 0x17044db45ed8c7e) (w 0xd3401e8b508b83 0xccc0bc8c690fe2 0xfec3f8403d931e 0x1a7401e836f0c2a))) (q (q (w 0xccc2e0898f0a5e 0x53476d403d923e 0x2c0470143fb878e 0x170646583e9140a) (w 0x1704446814513b1 0x3ec1688847078e 0x252c01a87ca8b83 0x2bc40c5881f00c6)) (q (w 0xec41e388cb13ae 0x211c0a2840716de 0xad4502888d05a2 0x23a4465834b069a) (w 0xd601e85c1007a 0x281472f84530025 0x4ec0a289e5111a 0x211c46580fb13b2))))) (q (q (q (q (w 0xd42229c3c705a2 0xfa45028b01047e 0x25c23dfc8cb0b83 0x275c0c580791e8e) (w 0x1efc44647cb828a 0x211c22987cb0f7f 0x2d12229c3c705a2 0xfea3e5c8cb0b82)) (q (w 0x1e842a487cb01f6 0x263c0a6835b0eae 0xf1c168884708a6 0x211c62887be87f7) (w 0x1fc463883c705a2 0x1a04345868d07f6 0xf45e488e9006a 0xf5c09f8d3c806b))) (q (q (w 0x1664730835d053e 0x25c44d28079049e 0x130c1618d170c12 0x23140f0835116de) (w 0x1cd43978ee30486 0x1e3400d869f0fce 0x25744d7868b066e 0xd763f882d1108e)) (q (w 0x32442cc43fb928a 0x25c43d0c9a508a7 0x211c1fd878d0f8a 0xd741a6822b05a2) (w 0x1fc4474803d1792 0x28243ee801286bb 0x26d403187ea87f7 0x22340a2854713aa)))) (q (q (q (w 0x93c16888470376 0x7ba0ddc8e9134a 0x223450080c90b62 0x3ec64b813b028a) (w 0x8ac1a4834d16de 0x26940dd897108a6 0x211c47483f70d02 0xd45e4803d05a2)) (q (w 0x2762064c35d0b7a 0x3ec0ddc14507ba 0xfec2d88dbf111a 0xb4442380c91b8a) (w 0x326297835d007a 0x10f43868a2f0cb1 0x25c43f387e508c6 0x266c07d88330d3e))) (q (q (w 0x211a1fdc2d1108e 0xd82229c2d11066 0x1f9432cca2f1cda 0x41458c87bf8d3e) (w 0x25c44ae89af08a6 0x211c4cd83fb1bce 0x7dc312445385a2 0x114c63588690696)) (q (w 0xfec4658145111a 0x1e82229c2d1108e 0xb4442383510456 0x41436787be8c4b) (w 0x18946358c9701fa 0xfec6f3897108a6 0x25744d780c91336 0x2f24168884711d2))))))) (q (q (q (w 0xd740208035007a 0x211c5e482928193 0x3cec4d2429385a2 0x263c14982d1108e) (w 0x189a1fdc03d0192 0x3f408285a50d9e 0xd6c762854907ae 0x1cd438689cd0fa2)) (q (w 0x13cc3f387db0fc6 0x280450889b50d3e 0x25744d783f7111a 0x1e42de814d1196) (w 0x40a229c2d1108e 0x25c403c845319be 0x2f24474829307f6 0x263c0a6835d0082))) (q (q (w 0xb44423803d0192 0x207c39781528207 0xc6c18c87e7136a 0x211c46584130d3e) (w 0x3abc699429385a2 0xa4c105881f00e6 0xd2c1a883350456 0x40c63588690262)) (q (w 0xd4064898f029a 0x2f24168884711d2 0x31946314035807a 0x1c3458c8b2c8193) (w 0x21c441987e7020a 0xd44db41038f7e 0xd765708ae48527 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,4464440867097980248089),(2,51509329287318229683830175380585627652),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,15975150599754777567237),(17,84634842762101855451463685),(18,16979255381),(21,515044718053547161499015979150),(25,7674566192526900969608),(26,76170185817991283435602041),(27,116561655931021),(30,76170185817991283435601974),(35,1261048030455603207),(37,129659876868988179732037639),(42,421967749017621098016838501415330152333316),(44,1474612),(50,1261055727171215367),(56,15089945617330784911409),(61,402913099889380477215662886066372529405956),(62,178283314408939000453610389508),(73,1135024216233681020),(84,1139534415212847257),(88,80273342496881),(90,8228180212511533465736),(92,25300836446),(100,51509856729003732233087007804929392656),(102,68009715161149554038136982),(103,76472860093842898354847876),(104,66527433597022),(105,983023526947101451548082380870),(118,16980385998),(120,64987400661665223802036359),(122,1022439175633936537),(123,139102516093015),(124,968374535534575763),(129,20106723629185686970741674708203446297),(132,170981642264670),(137,508960088569397265),(138,36271353648642479012372521),(139,207993875794555024665588318212),(141,7859245309593845407878),(142,1080963426908545158),(148,959366236432547864),(156,139103321989303),(167,1008898683628757088),(169,89464680084040120937947153),(170,4169428083101386858537),(172,212945636025492529259076435972),(176,47833118375967),(179,968374535937269895),(182,1002816059322052934992117514246),(185,1139527817538895912),(190,14130714927699797540944),(199,959366236701008005),(207,9445818456959444590737),(208,1044949476249731207),(209,34156213156235533949059120),(214,968376734893375635),(215,623989487504858292137007153299),(217,138003139313814),(218,3468267139272943026198),(221,30238650343444),(223,76472860093845647872565441),(225,716156463324733575),(226,3136252753249948565516),(228,8264681839106483478601),(230,548888),(233,4888600521324470866560491344502919),(236,74356280534699279129976981),(237,122609909424262),(238,67706967156864590407270454),(240,1062973771169046661),(241,193520556761119),(243,864796144030720151),(249,16913170556),(270,20871757886),(271,1261030437329993745),(272,8560307180278673342613),(274,14228062261),(276,16980189347),(278,508960090045882390),(279,2454434036766015504572192984989721),(280,1315079681447600132),(290,810742502202318980),(294,1396163716931985415),(299,10847144907794660253702),(304,95668787273862),(305,100066833784966),(306,100067236438153),(309,968387732828315783),(315,9335137979321101549730),(316,113263121064103),(326,307041168527758110209454997532),(329,9298118385985264091260),(331,122113314206249757130063927),(332,154485075001366),(333,102266259734690),(337,500914421684389411279827512961182669799440),(339,139101174259764),(341,1819512527936544812),(342,1441187619047710765),(346,99517749108884),(347,3579091728799551922196),(349,515044718533180521813973803150),(355,25635987503),(356,66525352976425),(358,170427993677839),(359,175926222905385),(360,138550613057660),(361,128452426897000134244352014),(365,1153027619224346784),(369,16108085439),(378,1441220604597739537),(379,1261030437598470149),(384,9445602263833949544608),(385,299613529878641466431978577945),(395,1085469776657326242),(396,869296994543485073),(397,1085473625552068770),(403,279808000370424893023302664236),(404,959370086871089305),(405,14228553849),(406,544992736026632209),(407,1080969475564830864),(408,99517144965267),(416,810733705035423879),(419,4575296993365510701100),(426,1022571721747150195295640870967),(427,2398355982998929981462),(430,4169401049958750601276),(431,1085487370991116421),(432,14611406631727425749058),(434,596749970605233053198351302801),(435,210021687107687),(436,104465886920854),(440,13023869716791220813832),(441,1139542661415174172),(443,1080973873006977129),(445,105016045478050),(447,968384431541919879),(448,39881383628527908515178591336019402887),(449,6715326495144419672197),(450,9445746393866841890961),(453,14906410425567597305909),(455,4611978786491987320854),(456,14905446626656480772125),(463,4058752127206357917737),(464,1711436585461194781),(467,1720437186572705854),(468,9334921798841399500947),(474,761165517469425716),(475,9334921801041160978591),(477,6678505071188846551193),(486,122113314206249757130022941),(492,99135717629532080812924953),(501,860288145685758111),(503,1720437186975457367),(504,3800421132488285806614),(505,9076662876011016405140),(506,905323041642455173),(511,9445872514449899380905),(520,508963389251969097),(527,80273342496835),(528,32039854985043498058162180),(529,8892344073304956797065),(530,887298196832829572),(531,896305396087570564),(532,950348591616016516),(533,124804368744580),(538,77378373745318368619258009),(539,812186592599899355134134648836),(540,7859258844035449143429),(543,968374537346662550),(546,1062973770632175749),(548,954875284611965060),(550,64382421152935905049124951),(555,124809201172684),(556,12027664488512367419398),(557,66527433597015),(558,12027736550504854511622),(563,113263121064070),(564,117661570228358),(566,8560244123286015221929),(567,9076667379610643931298),(573,8214675502402940111637174663929862),(575,1139514613868953628),(577,981899631423717575),(581,7859249837935705792647),(585,1085485721992159433),(586,15053020595190753755202),(588,923326993851793540),(589,123160269267102),(590,59487942833847847839469779504709042279),(591,932334193106534532),(593,194069506760709),(594,986377388634980484),(595,4464621029774571528233),(596,119860593524899),(602,15385070990219155111948),(605,3914977999496187675971710406951044),(607,193520556646417),(608,954846144130785364),(610,7674768869354546274446),(611,138554573168781),(613,8191322758108935544991),(614,11806479192864413949969),(615,1612345848116158543),(616,106397573658627413702680644),(617,76473450385145258581368918),(618,7785431311701242953865),(619,13209454081026391023695),(620,58337681405932862709162129),(623,9335011877981778813033),(624,7637744768020833730696),(633,4169432582853663203336),(643,1157564208629350464),(644,2271892346101135253292025345753104),(645,2271892347914856037619194541916176),(655,905298849701363728),(656,1736757),(661,103366240968851),(662,8855446084306689687696),(674,1697904891965784089),(675,508963386433019926),(677,549700692145365843807275499662),(678,3800466176181140906009),(682,122060220711062),(685,1013428127551529110),(687,7859249834636969312389),(689,9076874549041927962792),(692,1013428127148482695),(708,138553499222172),(711,3088737),(713,381133865190024195672912568119749062631442),(716,89464311009554755215458329),(720,1585320400517718047),(726,1013432525396369528),(736,7121303499497389940884),(746,1049455825259896980),(755,131954818097257),(758,34155991790804700014182448),(759,1441187618577784849),(777,11990775497364351410180),(778,1107986125795016852),(780,1085469776657268881),(781,959377231817392261),(782,210014103412795),(783,544992733879042103),(788,549700692145365843257385468049),(789,4575283464424686731308),(796,6510092319),(797,1135039063399170220),(800,5645361291824506896504),(801,111225344837137533896097839),(806,1720435537103675423),(808,15100780646),(809,16040706222),(811,277330607474187983474303238160),(812,15829089898975860432962),(815,423386195406520339),(816,99136086636478846428848196),(818,16107044917),(828,77380144848956864553664705),(839,574468561313742256951499489417),(848,2150158270771006118245676999884844),(856,6653437518339196800118881595760708),(859,7932987261437885997188),(860,4169432591650762768422),(868,1751936540138848260),(869,1396146123605008409),(870,1769950938648330244),(871,1787965337157812228),(872,35738154885142),(873,46525130010744942251767835077227503641),(874,1823994134176776196),(875,3318039),(876,1842008532686258180),(877,72845455256526777952116878),(878,229253879201812),(879,46525130010744942251767831227258888217),(880,31435871731111196889497625),(881,34156213156237184156172336),(882,3547445),(883,463906499774046249),(884,1769972931565568044),(885,391851652568784904),(887,49187358565168813515078392299078606852),(888,15089787958356128948230),(889,3547409),(890,14352044320389790793794),(891,732948758678933967724783665156),(892,1261054627659587589),(893,292766964819157014),(894,8560239617486827618436),(895,111225344837124888237309997),(896,1153060608666992819),(899,3449113),(901,3514649),(902,3547417),(904,3350811),(906,3416349),(908,3547421),(909,154487893975120),(910,869282149525799060),(912,14647043593583743614985),(914,3350821),(915,13208337187766832341039),(917,1044945626281091205),(919,3547433),(920,3481897),(922,3547447),(923,812120101421570639296444309529),(924,14942340130748496445506),(925,1783483730447679532),(926,549710363957796167558068674705),(927,1819512527466643500),(928,54710461067571678857928765),(929,3252551),(930,10330505474288394600455),(931,14942245541958624911366),(933,3416373),(934,3449141),(935,869299743725363362),(936,257513593355211053671976845329),(937,1585320401457242185),(940,16980148387),(942,13423403151),(943,100616454529047),(948,3547457),(949,3318085),(951,3318087),(952,117661972242518),(954,80273342496875),(955,756685010740740136),(958,12214509622),(959,3481929),(960,2292184663154700393794776561139737),(962,900800198816596040),(963,7822243730107432730708),(964,14610298737421724516418),(965,864771401797632064),(966,1134987379439861884),(967,131951194325124),(968,963850593599782998),(969,959367336615452819),(970,15237830325993479004185),(971,2793793),(972,3579060207449377243144),(973,53332622893078),(974,47833118277663),(975,436893145997950996),(977,544992731194359816),(978,64985740238497216365363254),(983,436896996973314096),(984,80273342496870),(986,193520556695625),(987,3449191),(988,968380033428299912),(991,119688120731352867623477314),(992,819747495520755752),(993,436884901539864605),(994,117111478722707),(995,684627416702812184),(999,1441187617906696221),(1000,3481969),(1001,1008886589873487968),(1003,968380035039117471),(1004,118211795427461),(1007,7932757550916841644097),(1008,495449290693861407),(1012,13577884560991651110985),(1013,1085491219550249096),(1014,4612194984563271082013),(1015,119860593524856),(1016,9298118379386046562428),(1017,1085491218744410245),(1024,1724970473886646375),(1025,2398355975300804952081),(1027,57733181517058012800630920),(1030,23624147041),(1031,824242854582845560),(1032,900803498021822473),(1036,9335137999664684212432),(1042,508963939410231334),(1045,138552693170260),(1048,815235655193903188),(1049,544975689837912084),(1056,66527433597008),(1060,5829873772402676318229),(1061,1441214007528054801),(1063,131952670613609),(1066,8265100717857529208985),(1067,4169428083101185531926),(1073,544992733879042079),(1077,58337607564905675761115289),(1080,206716306792489),(1083,1108009218089869462),(1084,711649014467035166),(1090,7181353014),(1091,1139543209829343394),(1097,968374537145360519),(1098,16912449621),(1099,6235720156976914792583),(1100,76473118343762928268026009),(1101,869298643609600052),(1103,900825486711398464),(1104,106115422822452),(1105,98967322140813),(1106,99516809379987),(1107,175926223011871),(1108,9445746393866908999839),(1109,1612350795918532681),(1111,815244452025278597),(1113,6003989429740413057247955105660964),(1114,123709354000547),(1115,1085475274483900564),(1116,99517144924307),(1117,1736829),(1118,111225344864155832655675433),(1119,544992733879058492),(1120,77379812613877415105822880),(1121,123709354000504),(1122,127557644492933),(1124,7416248718502241697832),(1126,138552827387990),(1130,594281344893407867997734977670),(1137,66527433572414),(1141,1966243),(1142,139101174472756),(1143,138554572218480),(1144,4058752127206559244329),(1145,16107044949),(1147,6510010399),(1148,138549740380200),(1150,1139510223473844372),(1151,227061969854567),(1152,131955623403632),(1156,1139543211171717268),(1157,824258248953725061),(1163,138551887863880),(1164,1585329197751713865),(1168,170427993694255),(1169,100617462030484),(1176,959372834039341206),(1181,279807093712985176152765308945),(1183,1108003719121903763),(1185,139103322095701),(1186,117110136520837),(1187,11843278096073809510436),(1188,122060220711091),(1190,16040706225),(1191,13577312605488242360365),(1192,103366241173637),(1193,99136086640987943144554504),(1194,7932955736241568268438),(1195,382843353668198422),(1197,80273342496888),(1199,382843353668198408),(1205,31434469665955660219686920),(1213,1139543211977023664),(1220,1139511323186667673),(1226,869295344068010120),(1231,9335065917328211591327),(1235,1108007568553976006),(1236,76473819180408546650243222),(1238,9076667379610442629270),(1240,10920940888539839766533),(1245,1860048775423909961),(1246,74356870952117272933744774),(1247,2892057),(1249,1107989974220185750),(1250,12101681162681919782980),(1251,210013029589023),(1252,3468379737509561810952),(1253,31133418915280303409061913),(1254,3383639),(1257,3383607),(1258,247718872306884616),(1259,154485544902678),(1260,279253415144636436),(1261,382836208453279769),(1262,170980568129567),(1263,3416445),(1264,1261055728110739476),(1265,210014305050686),(1266,1108003719927685270),(1267,65894242622850079749456006),(1268,6198664521646495924264),(1270,3383679),(1271,7822108621017824526366),(1272,968373436022988947),(1273,42041338539532261265604426541458178193),(1274,5838921759),(1275,959382182841196677),(1276,981885336094474395),(1277,194071185047614),(1278,4990005140189343659227067907121160),(1279,1067469668241768532),(1280,9297884160865784561694),(1281,1013397337601654920),(1282,869299742987010207),(1283,116559507824680),(1285,16912416853),(1286,34155954825241364089143327),(1287,725145517147291678),(1288,72846082535908821832040607),(1289,53332622893126),(1290,7382769758),(1291,508963389252026448),(1292,227056735281246),(1293,51681409089596),(1294,111225640025578959729721392),(1295,74356280534697629862477956),(1296,712789),(1297,3416405),(1298,14942159953224739758086),(1299,117111478493331),(1300,1139543212044132548),(1301,1062973770363863209),(1303,3514721),(1304,436900845264011312),(1305,131954818482281),(1306,53331683164191),(1307,999917328266346631),(1308,954843394345042041),(1309,900803496478842904),(1310,60477502111792),(1311,176475777458214),(1312,508963387104223273),(1313,633898145016045481903590367394),(1314,135802303979668),(1315,869296994543542434),(1316,175926222970928),(1317,163281637924902),(1318,6198795141428650868776),(1319,7379386762146062336052),(1320,36574175471425634928410672),(1321,6715303975492518330420),(1322,689132664657707060),(1323,8855126288044705611828),(1324,262470492037476332793191841836),(1326,103366241001619),(1327,117110606307475),(1328,7933005284632488460420),(1329,68008755835873332403568712),(1330,436900846270603295),(1332,14094280846850437333102),(1333,138548666638360),(1334,9076766473647195152519),(1337,122113314206249757130080309),(1338,118211795386501),(1339,7822144650911939199040),(1340,109962438058089),(1341,1139521218791415944),(1342,508963389251911711),(1343,89464348038143194538647559),(1344,3383655),(1346,954829649040187476),(1347,16040648878),(1348,508963387104280624),(1350,968358042658701342),(1351,689133764974657566),(1353,1139516821281816738),(1354,1153060609002537147),(1355,1139528367697477686),(1356,35738154885158),(1357,175926223011895),(1358,7416311777694326096017),(1359,116561118437440),(1360,170428664832038),(1361,163281839251494),(1362,2629929),(1363,176475978784806),(1364,1044959372659728548),(1366,11807303351597028188180),(1367,3449175),(1368,188573828309086),(1369,508963389050642505),(1370,175926222913567),(1371,3449161),(1372,1004420928699408543),(1373,3837359660480806305800),(1374,31435650401713008532832264),(1375,8301967182756440096913),(1376,139103322095700),(1377,51681207705638),(1378,8707881132868349755533),(1379,9298240004618700030148),(1380,76171182140357687318487176),(1381,1139514621721690274),(1382,3449129),(1383,3837359660480806289416),(1384,100617461989524),(1385,194067963502630),(1386,1139538264241840329),(1388,549703412597448901392638066830),(1389,8855121781692070961176),(1391,8892344059559316570269),(1393,436900845264027708),(1394,193521630584905),(1395,3514697),(1396,4169401049956065902600),(1397,1585329197751713809),(1398,152458630924802334858062705820768063848457),(1399,626470506366834265832541364386),(1401,117658348167263),(1402,103366375415972),(1403,99136086609449551411879944),(1404,99136086609449551411879961),(1405,66527634989129),(1406,999917328669024391),(1407,9335016377178527531072),(1409,1139534964834541732),(1410,31435023117833409453539336),(1411,71333560125763489279221905),(1412,103908211351590),(1413,7896161272852541333529),(1414,756683907134595081),(1415,436889297707237393),(1416,436893145997934600),(1417,139102516789368),(1418,53171412006152339592386521244270780445),(1419,2287643984011888607240),(1420,14647012062339038109700),(1421,31433842382079911780335624),(1422,1261038134985170951),(1423,9445872508951737106596),(1424,2629913),(1425,2398346971949840908308),(1426,11437274089914821238809),(1427,6510272582),(1428,1139528367697231896),(1429,2398346971949840908296),(1430,1261048030589820950),(1431,23623114839),(1432,12102005421855090458632),(1433,62870636653085369849487502),(1435,67102504256071074493677710),(1436,53330676514847),(1437,963862685744357416),(1438,1697913690676453449),(1439,3578997148810605830161),(1440,62870046267194771252543621),(1441,4868332964281059952614886513688712),(1443,1108007568553975958),(1444,12618036865012607426579),(1445,1441187618913329169),(1446,1860043277463117897),(1447,13614165527149926465544),(1448,118211795779732),(1449,1441220604597764125),(1450,210012559908895),(1451,163279154610184),(1452,34154847844943360432480276),(1453,89464347903039054343880729),(1454,77378373754332164943773841),(1455,1153060604975915181),(1456,99136086640974748803276808),(1457,210014305050718),(1458,495453140528119846),(1459,963857191877664901),(1461,1139534963693494445),(1462,968374535333118072),(1464,6936800029962537058424),(1465,33551491928950896100589612),(1466,62644859323837023775130256417501683720),(1467,123160269275294),(1468,20771479608898944531284343423091736617),(1469,8707908162163903733966),(1470,1085491218744549509),(1471,1139528366354800704),(1473,1612350795985772614),(1474,1013410532143866004),(1475,13577312604388663361577),(1476,77380144655277888233537695),(1477,31435023117833409453522952),(1478,9445746393866707402911),(1479,9445818456958974943392),(1480,42540285934625242860782817722070483104),(1481,1139510222534189209),(1482,9445602259984048185489),(1483,1139533859148005463),(1484,116010624778388),(1485,9335137974922383736992),(1486,4464580488032411901977),(1487,1612398074985766950),(1489,116558031536260),(1490,13208364209916567019561),(1491,75564874335441879278280861),(1492,8053989487),(1493,103366240837765),(1494,109959283810345),(1496,16913170553),(1497,1153060609606951100),(1498,886432171444096440866301599782),(1499,131955623321684),(1500,13208337187765825708079),(1501,2150098845719558013830939430526982),(1502,959382182505652377),(1503,124807187701924),(1504,64986884071757018981220502),(1505,124806717800596),(1506,968391031027835033),(1507,9445818464106471563440),(1508,1134999473396588649),(1509,14228103288),(1510,77380144848943669407244448),(1512,108202919607636519171989542),(1513,65974388989991),(1514,14362001461),(1515,515043811359123902082040602744),(1516,1135012671898640540),(1517,99517748904069),(1519,1107986125795221654),(1520,1153060609405583548),(1521,210013029621815),(1522,963870386419851397),(1523,14906410425567597305916),(1524,111225344864159680141066285),(1525,1585329197751656521),(1526,210014774894654),(1527,71939277553794800009076881),(1528,117112082866324),(1529,8855391997672062066729),(1530,77379554359460933129224351),(1531,954848893111279751),(1532,1135011022027219100),(1533,123615801299356177391607829),(1534,16912416821),(1535,139102583947384),(1536,139103321096220),(1538,9445818439364506919072),(1539,138004548583588),(1540,7896021713497137275014),(1541,13208377720715449131049),(1542,210013231210558),(1543,123314603042287727034376258),(1544,64079746868077093224218708),(1546,54500457405776322641773450942004379652),(1547,193520556793887),(1548,1441214007528095785),(1550,3023129),(1552,8080633278769633886343),(1553,968373436358566035),(1554,869296994543140880),(1555,25703489630),(1556,6510305342),(1557,1396149973036507155),(1558,968380035039142047),(1559,7932969245937045520414),(1560,36573843294899027950469137),(1561,23623114843),(1563,14905446628856040898589),(1564,1720435537305067551),(1565,959366238378950809),(1566,7674777890300112208007),(1567,1004420928095117432),(1568,74356870952119471957000312),(1569,9335020892327188357240),(1570,7859209291242790887558),(1571,515044718680813029445344657553),(1572,62871559003799854209179781),(1573,193521630584909),(1574,12101951378659562012680),(1575,869283249304879120),(1577,1860039978256883737),(1578,170427993546777),(1579,999917328266420359),(1580,9445602263833278414911),(1581,968387732626989206),(1582,968361341193584760),(1583,117111478452371),(1584,9076622340863711936647),(1587,103366375415956),(1588,9298127387684947132540),(1589,869298644079050780),(1590,1139516820879220884),(1591,18858582120),(1593,1139516820879220900),(1594,7822320286348798533641),(1595,968374535467376775),(1596,54504960150234700186573878032471228422),(1597,824242854582845526),(1598,72846562344937562421198993),(1599,99135754491495030974652441),(1600,210030344020047),(1601,175930249584699),(1602,108312969494662),(1603,1261048030589820948),(1604,954849988260298807),(1605,45944641940083268456448024),(1606,23623114783),(1607,999917329071923353),(1609,968378385771700374),(1611,544992731194376212),(1612,540494082053955625),(1613,436900845263970335),(1614,9482765956958927716392),(1615,7932955736241568268447),(1616,131406069620886),(1619,596759338747312894847092924556),(1620,761192459464155256),(1621,8043748802220925706402),(1622,76471568700152851159310493),(1623,194065480204296),(1624,14905446628855839596585),(1625,7895895594564756512854),(1626,9445602263833748308143),(1627,238052656554043),(1628,31434469665959508711882760),(1629,1139543210366369956),(1630,968389382095954055),(1631,60477502095415),(1632,10921224649951181832200),(1633,905316444102901908),(1634,58337349278960148035158152),(1635,176477925023799),(1636,2398355985746165399560),(1637,139102046625912),(1638,7933018794881413316728),(1639,7859249834636969386117),(1640,292768064666525718),(1641,10200981528),(1643,31434469571377318393446417),(1644,77380144655278989489987729),(1645,122060220317767),(1646,122060219670551),(1648,1085487370991116408),(1649,436879402975092761),(1650,111225344864159680946511889),(1651,6510329918),(1652,1134993975838253151),(1653,2398355975300804935697),(1654,633901773896662832675353378978),(1655,1396163716931960851),(1656,170428664832022),(1657,1261037034668236808),(1658,3837386676580274069545),(1659,14942340134597927993410),(1660,14610298741271156064322),(1661,207262103035942),(1662,1400633229484130312),(1663,8855446076609772716231),(1664,77380144848943670346965168),(1665,7895967656007152246870),(1666,3579091732646768853000),(1667,3579091732646768836616),(1668,959366236432547868),(1669,869294244891959444),(1670,4464440864348798681129),(1671,1080983771162443888),(1672,815239503753126021),(1673,968391031363379333),(1674,28991823952),(1675,1135039063399170237),(1676,1044949476249747589),(1677,391848905400516633),(1678,495449289687171103),(1679,117111143178387),(1680,257522660409570156879196528648),(1681,4169432591648816554025),(1682,2398324453952576544790),(1683,70125999540869394259697826),(1684,62129319977054),(1685,1445715960505622566),(1686,14966177889),(1687,71334962244954524896084132),(1690,111225640025578960065265737),(1691,1396151622303997977),(1692,1108003719926767687),(1693,981901280825409620),(1695,7674638256168252850309),(1696,74356059200793093166407842),(1697,1585320401457192977),(1698,1585320401457225745),(1699,175926223003677),(1700,67704310478912213662228521),(1701,1157564208629153856),(1702,9445746393866841956512),(1703,9445746389468392448153),(1704,76472859994752709356159124),(1705,13023910283277224443984),(1706,9445818460806795862192),(1708,968373436425642131),(1709,1013416029299310728),(1710,58337718276893112024162344),(1712,544997683829129289),(1713,139100368904339),(1714,544997681681367081),(1715,111225344855152483302244369),(1716,846776245681176689),(1717,7933059328379182063750),(1718,720663361822457991),(1719,87421443252359),(1720,4169459613798484279344),(1721,968361891083722887),(1722,127556302217379),(1723,87971199090823),(1725,89464347903048400192700433),(1726,56631359103049),(1727,959381083329470617),(1728,1108003720128938134),(1729,9076811512392852299977),(1730,9076653868811761860776),(1731,732917933985560745725237952520),(1732,119861063303365),(1734,124828343131201107447701574),(1735,981897982156275784),(1736,7010587004059492991110),(1737,1080929885629112361),(1738,14228414585),(1739,8892344075503443386521),(1740,129756533653668),(1741,711634718332477495),(1742,887312492832915590),(1743,10330568524685056909337),(1744,1441187618577842207),(1745,1531270607113789465),(1746,262470492037476332793527459884),(1747,436896996973273113),(1748,1139543212044132516),(1749,53332152672281),(1751,1441214007528095761),(1752,206716307120201),(1753,10201243672),(1754,103366241099924),(1755,1013429776953188487),(1756,131949516365897),(1757,734167012603887703),(1758,1445702214193750041),(1759,117112082899092),(1760,1441187619047546897),(1761,1720437186975244343),(1762,1108007568553951367),(1763,1108007568822427783),(1764,999917328669073543),(1765,2695489),(1766,111225344864159681416273961),(1767,1139543212446990500),(1768,1002816059063748984961352482820),(1769,1261048029516054545),(1770,7139670653093377691281150787502084),(1772,1261055728110739464),(1773,1720428389808480311),(1774,1720437186975506519),(1775,210014103412791),(1776,170434436251703),(1777,14362001493),(1778,16980295765),(1779,118211795820692),(1780,423386198627786759),(1781,495449291633590334),(1783,74357129229057803783684231),(1784,9335034403677772824780),(1785,14295834787),(1786,72845344589573134576918664),(1787,138553498476640),(1788,15033409632),(1789,9445818463007429746864),(1790,100617461899397),(1791,12214255669),(1792,4169432588350818664456),(1794,9335065917328211648672),(1795,117110136397977),(1796,108210962388052655999623236),(1797,1335320),(1798,117110136447123),(1799,47833118138393),(1800,122060220457095),(1801,122060220211335),(1802,1747442840008957956),(1803,1013428127954034847),(1804,13023761630398553096200),(1805,479170744036687511012086748975743252226077),(1806,463910897484767239),(1808,8892402627796626940069),(1809,70125556755946384825417860),(1810,1008926177124515936),(1811,262470492037476332790507159556),(1812,122113314174702019078856733),(1813,122060220588179),(1814,633901773380077451713015414940),(1816,954848886466486293),(1817,1860048775423991895),(1818,8191322755910046236806),(1819,108202919607636518232317959),(1820,1135017065582633065),(1821,13503521126143398363185),(1823,114912388505734),(1824,22065294554938933353062420),(1825,720660063086321799),(1826,14905446628856175190060),(1827,111225344837137533896237097),(1828,1135026966690889852),(1829,1139527817135456284),(1832,62569327548896197049720968),(1833,31435871632023758280400904),(1836,1396172513494884393),(1837,227056735281214),(1838,207265525981278),(1839,1108005919286091926),(1840,89464975227449398050234376),(1841,1540287703517159497),(1842,9076653868811560534184),(1843,31434100668023791245508616),(1844,8301994210403799998597),(1845,900819989153259574),(1846,193520556679241),(1847,954875284611965077),(1848,1135039055815188585),(1849,8191210140627843072027),(1850,968391028141875336),(1852,4464580496828169379881),(1853,135802303979684),(1854,7932820615056929751176),(1855,15089914069593136472110),(1856,1860043277261791305),(1857,1445712111543705673),(1858,66528037576777),(1859,1261038133911388179),(1860,8892344073854175944857),(1861,1697913688730034217),(1862,2535563670948496279326200072478766),(1863,58337644489923968843964578),(1864,89464347903039054343864345),(1865,210013633912911),(1867,87971199090711),(1868,89620466311220),(1869,262472608284849956900842233900),(1870,981897982156013608),(1871,111225344864159681416372293),(1872,9298239987019668201577),(1873,8855419053362740609158),(1874,824246153117728888),(1875,59243416400319521383055493),(1876,14647376863807211249673),(1878,80273342496821),(1880,53199193144132843315757192),(1881,103366375415977),(1882,176479200403518),(1883,62644859306504348157110138259374415897),(1884,1139543212043870372),(1885,869299743725289634),(1886,716156463525953656),(1887,80273342496893),(1888,7416460411876467294344),(1889,633893309312749000191349375135),(1891,954855488100311124),(1893,210014304714799),(1894,959382182840967301),(1895,210014103363639),(1896,1157557610485874752),(1897,702645112807268373),(1898,74356059173768746019111074),(1899,7822243731756700311687),(1900,77380144848943670346776751),(1902,247718871904206868),(1903,77380144857966263838302384),(1904,752181411314696312),(1906,138553499181212),(1907,633901773564405263816883191967),(1908,1139543209023971481),(1909,132504910110884),(1910,1008928926306238620),(1911,65978281828425),(1912,1139546508364259497),(1913,1589827299619561545),(1915,8560253131035562279046),(1916,29319919473868719998050326),(1917,9298240004617693397188),(1918,135805256892580),(1919,100067437764742),(1921,193521630584849),(1922,100066162311255),(1923,999917328803684502),(1924,14228652096),(1925,1044947826982289544),(1926,12885598272),(1927,139103322095736),(1928,900799098364567561),(1930,194071386447966),(1931,99135754568056224639754248),(1932,1153060609405624508),(1933,99135754568056224505733137),(1934,77380144848951916751347888),(1935,633899656173320000190058741928),(1936,846776246755074181),(1937,6862963503626974257287),(1938,9335137976572322480292),(1939,53332152868889),(1940,1017930627264356516),(1941,835669),(1942,1044959371854258309),(1943,34155954870289454655152153),(1944,508963389251911742),(1945,680096875415805972),(1946,139096341921879),(1947,1008906378532282399),(1948,8855337975369738035254),(1950,508963387104165919),(1951,3800421132487614603289),(1953,61147003104704681136526135748672733228),(1954,77380144848956864553672879),(1956,4103505915361204218941152340773624211686391849),(1957,65894242622850078675615876),(1958,111225344837133135849709616),(1959,959367338091946117),(1960,8560158544446459527330),(1962,1139543212043968681),(1963,1261048029516038161),(1964,544997683828957215),(1965,1261089810957910024),(1966,9335137974922786513058),(1968,7416460411876467294361),(1971,544997684298915913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612671 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35b21fdc3331875 0x56c3c74453810e 0x11622a4c45302b7 0x221c20e44598ede) (w 0x2c6467c46258766 0x1dbe34b81f28c4f 0x1e8a3d0c9dd18a9 0x2ee416947cb80e6)) (q (w 0xf6c166864b04a6 0x94c16382d28fbb 0x94e1ed82cd0c96 0xb3607b802512f9) (w 0xfd46ac837f0f1d 0x262c16688ee85a7 0x223e23084869037 0x26cc480857711dd))) (q (q (w 0x23d640d89b291df 0x26d247dc1fd05a5 0x16d43488d0f0afe 0x344c3c78c570b6e) (w 0xecc0d7490380b2 0x240c0908a5f02de 0x199447a890100b2 0x6be47789b312da)) (q (w 0x265a332cd9d16a1 0x23bc0d7888911ee 0x1e3c6898900835f 0x1d3c649817902e2) (w 0x206e4d9881b11d6 0x162477ce8f1ea1 0x6bc48d896d1036 0x1620d7c9b30d2a)))) (q (q (q (w 0x16dc265481b8d2a 0x17c028848891eb 0x241602e84889207 0x252e0bc81710f1d) (w 0x1cae190860f0e55 0x2fe41e2837d1cc9 0xf165218f1e86fb 0x19d42b1833306f9)) (q (w 0x14943608139081a 0x349c32986768ac7 0x269c2c649b98a4a 0x2a1c24b84a10b5e) (w 0xaf433a89a78ca6 0x4e475d83e5080a 0x101634e85250d82 0x1036187840d1721))) (q (q (w 0x19d42b1828f134d 0x106c34e85250272 0x1b04202840d0d82 0x2b42202cadf0d3a) (w 0xdf412187f3005a 0x4e41e28405057a 0x1cac0058adf0d3a 0x18244dc437d8d82)) (q (w 0xdf41f083e50636 0x20da18dc00b0d82 0x4e45d8437d8d26 0x321f0c575078b) (w 0x10246c844058ad6 0x173c1028b67178e 0x1b040ed84e51b2e 0x101439580070a4a))))) (q (q (q (q (w 0x76c3048d1883b7 0xc6c1f08bb10a4a 0x216a0edc1af0272 0x1a44724431b8d26) (w 0x1440278368880b 0x1036226881a8813 0x1a44206803d1035 0xf61e2813906a6)) (q (w 0xf601e81391199 0x5c435b8427090d 0x109424343c582f2 0x21dc6558013002e) (w 0xf1634e8d27078a 0xf12206c5251b2a 0x22d21e2c5250c12 0x10322b1c52f1b06))) (q (q (w 0x1a741e285630c12 0xf60ed81af007a 0xf20edc69312ed 0xf609c891707c2) (w 0x25821e2cced00b1 0xf8634f869309be 0x166c4b18c2d1035 0x28bc64685c310f6)) (q (w 0x245c4b283e10fca 0x23bc75943e1807a 0x7cc2268034881b 0x10345e44035931e) (w 0x33a406888cb0be6 0x1643488035185a 0x1036168884681a3 0x37da226c69312e9)))) (q (q (q (w 0x9da01ec03d01a2 0xf415380d18766 0x1a541f081af00b2 0xece016849e807b) (w 0x260a1f0cf351309 0x944c144df972e 0x1cae4fd85c28ac7 0x4ec77c8d391609)) (q (w 0x2d023f9c07913fa 0x161469d48b5841e 0x4b460848ef8ae6 0x4841a7491790b6) (w 0x4c468549a7866e 0xf241c749b980b2 0x56e0ad8194871f 0x7ba1e4c9ed1bbd))) (q (q (w 0x5a43c749c18402 0x158e2b18974939f 0x37c24a8c95100b1 0x3400980170fbe) (w 0x1e3a3efc57b0aee 0x199402c49d19ae6 0x27760b28c5a8ccb 0x56a1a5c34b00b1)) (q (w 0x56e0fd8d6f1a22 0x279a4f5c5ef1025 0x279e28c850d1b6e 0x2d4a4fdc00d1e95) (w 0xe7442e49fd85f6 0xac40594a099252 0x374a06ec0e301ba 0x4c75142b193ae)))))) (q (q (q (q (q (w 0x1bb405d49d7802e 0x290e3228dea945b 0x24a252dcc4b1c4d 0x27ea533c927004a) (w 0x5240b649fb8026 0xf243b04a6f986e 0x15cc2c289d694e3 0x15bc2bf89d69507)) (q (w 0x29962d18a64950f 0x275a545cc750315 0x26fc78145198a32 0x1bd470a49bf843e) (w 0x229609088a49523 0x1e2a555c6231b49 0x34fa3c5c16f02ea 0x2c3478b4ad78c32))) (q (q (w 0xec402c4add900a 0x2b8628b8aee95bf 0x2bbe11f83af0691 0xec419a83e3174d) (w 0xf8e31f87e08763 0x239a38ec1650e39 0x1a4c4f44af18d22 0x27a2586c6911603)) (q (w 0x5bc3bb4b358d22 0x2fec24a4b418aaa 0x23a444880d0968b 0x346473881b15e2) (w 0x105a5b3c17311f1 0x23a220bc41b1eba 0x21ba5b4caf10aee 0x9ae41487a104d6)))) (q (q (q (w 0x333c43785911681 0x28bc4028c8d0b86 0x21043f284ef0a0a 0x237406888e50d3e) (w 0x236c0b9845f16d2 0x23a429c88e713d2 0x117c078480595e2 0x233c21e826b01e3)) (q (w 0x23a40b98805197a 0x2bc44f488db0a5e 0x2da446e853911ce 0x9ae06888e7109e) (w 0x13fc32a83771081 0xdde473826b11ae 0x1cf43bb829115ad 0xa46448879303ea))) (q (q (w 0xff42008727186d 0x10dc75481b88e4f 0x9840ce801d052a 0xf4c1b481f1186e) (w 0x1e243b68727078e 0x39b461986f50e72 0x128447088d311a2 0x2a043f387690992)) (q (w 0x1f945178ae70fb6 0x67642688df0d3e 0xa440ce8201166d 0x119426d84e715ba) (w 0x2b9c0bb84cb0896 0x14e42db869f0fca 0x34fc052419d8a5e 0x18b433a41b981c6))))) (q (q (q (q (w 0x804646886e8523 0x60423284db0372 0x6e619280d10eba 0x20163d08369119d) (w 0x38c2da85230905 0x2014437820103de 0x9e4233805300ba 0x1d7456e83250372)) (q (w 0x2b9c22580d111ae 0x9e634f87e5145e 0x1f945178b3b0b85 0x1c8459844838d3e) (w 0x233c1008c2b01c6 0x168c67c8d5d10de 0xf1c233805311c6 0x120c73682790372))) (q (q (w 0x1f9c39a88e111a6 0x2b74192875d145e 0x1f9457380d111ae 0x346473844b0d3e) (w 0x2ccc06d80531c7d 0x239206dc75d015a 0x112c46f80d11706 0x239c34f87db1502)) (q (w 0x2e62d180b881a3 0x1a7a0dccb3511b5 0x1abc39342798172 0x2132233ce6d0e72) (w 0x135c46c84670b06 0x238446986930bd6 0x2a043f387690896 0x1a7c3f28a2f0fb6)))) (q (q (q (w 0x237c2ca88e911a2 0x1f9451785c301a2 0x239a068c6910d3e 0x24fc3bb4467940e) (w 0x10e62978dbf0872 0x12243d08db711b9 0x13c43788cf1052 0x120e5368cbd02d2)) (q (w 0x10e401680b51d39 0x2d4449f84830eee 0x2d66c0852f0aa6 0x158405a853f1bcd) (w 0x20a205ac52f0aa6 0x293446e884d0606 0x1a546f385770b06 0x233c427869111d2))) (q (q (w 0x14e447080b50d3a 0x2d613588d10caa 0x23921e4c3c90fb5 0x2d9c22f8493016a) (w 0x23e205ac5390372 0x4c402c41b98aee 0x10e651784be8263 0x7ba091c12300b1)) (q (w 0x3a720e5c1f10396 0xcdc02c44838b6e 0x191c1638662866f 0x1da47a684008d5f) (w 0x1dde3f187d10fce 0x20164d780f712f1 0x206a427c0251801 0x9445686bd0c4a))))))) (q (q (q (q (q (q (w 0x1647738c8891c7 0x9445686bd0d2a 0x11442fd8b9c91f3 0x23641278544927f) (w 0x213c6cf80591dce 0x1afc3f3870d115a 0x1a7c3ed8c5309be 0x944fa887d0a86)) (q (w 0x2c04702832a909f 0x814427897d0a8e 0x27d443e814d0d4a 0x1a7c3ed8c5309be) (w 0xcae2a1802512ee 0x299c6ef85e90a89 0x2e743ed89ed0656 0x944bb85430d3e))) (q (q (w 0x2a541d6881a8657 0x137c35d897b062e 0x299a18bc5430a9a 0x3b1c4be831711f2) (w 0x150c4bb832b0bea 0x238a18bc025115a 0xcae1fb802514ee 0x1622a2c1071559)) (q (w 0xd2402c42338466 0xd361a680588693 0x16240dc9c300b1 0xebc02c43a5874a) (w 0x4ae0958058875f 0x1621a7c34f00b1 0xcfc09a435186a2 0x4b60968058826b)))) (q (q (q (w 0x16208cc11900b1 0x49c02c41218242 0x4ce0998058824f 0x16211cc23900b1) (w 0xd1402c43338666 0xcd619a8058868b 0x1621d5c3ab00b1 0x8ec02c43ad875a)) (q (w 0x8fe11f80588477 0x912121c24300b1 0xefc02c4245867e 0xef61de8058877f) (w 0x162427caf500b1 0x301402c48e395a2 0x270e5d5805891f3 0x1624f4cbbd00b1))) (q (q (w 0x2d7c02c4a07978a 0xad615a8058949b 0x162565cacb00b1 0x2dc402c43f387e6) (w 0x2b5e5ef805895a3 0x16256ecbdb00b1 0x2efc02c4af196ba 0x2c065e1805895eb)) (q (w 0x162598cc2f00b1 0x242c02c4b339846 0x2cd660480589217 0x16245cc8b900b1) (w 0x31b402c4b379926 0x2d0663980589677 0x1625aecc6700b1 0x30b402c47c58f8a))))) (q (q (q (q (w 0x27de4fb805896bf 0x1625b3cc6b00b1 0x2e5402c4b699a12 0xfd61fa805896df) (w 0x1625b8cdb500b1 0x27c402c4b819b3a 0x20c6418805893e3 0x16237ec33f0df9)) (q (w 0x248c02c4b839a26 0xcc619880589247 0x162522ca4500b1 0x356402c485590aa) (w 0x2e5668880589723 0x1625cece0d00b1 0x3d3c02c4ba1988a 0x2eae6c28058974f))) (q (q (w 0x1625d7ce7b00b1 0x26a402c4bbd9bfa 0x26264c480589353 0x16230ac61500b1) (w 0x350402c41dd83ba 0x2f0e7608058977f 0x162531ca6300b1 0x297402c48b7916e)) (q (w 0x2f16759805894bb 0x1625e3ce0500b1 0xeec02c4bcf9aa2 0x2e4e5c980588777) (w 0x1625edcee900b1 0x358c02c446d88da 0x2f7e796805897bb 0x1625fccf5500b1)))) (q (q (q (w 0x3bc402c43298652 0x3006697805897f7 0x16253dca7b00b1 0x1d0402c41e183c2) (w 0x231646280588e83 0x162601ccc500b1 0x284402c4bc19782 0x301670380589423)) (q (w 0x162604cd1f00b1 0xcfc4514a5f94be 0x1d3e3a780589147 0x1624cfc99f00b1) (w 0x111402c446f88de 0x235646a8058888b 0x308247ec8fd00b1 0x4a402c4c11867e))) (q (q (w 0x47608e80588253 0x1621a0c33f0681 0x251402c4c139ad2 0x2dae5b58058928b) (w 0x162457c8af00b1 0xb4402c443f887e 0x24e049805885a3 0x162347c33f0d1d)) (q (w 0x3c8402c4b999732 0x7660ec80589837 0x1620c7c18f00b1 0xb4c02c43fb87f6) (w 0x1036206805885a7 0x162312c62500b1 0x134c02c48fb91f6 0xd601a805889a7)))))) (q (q (q (q (q (w 0x1622e0c5c100b1 0x1fc402c49a7934e 0x245e48b80588fe3 0x388a295c52b00b1) (w 0x3d8402c433f867e 0xa4e1498058983f 0x1620adc15b00b1 0x2bbc02c48a5914a)) (q (w 0x1661d8805895df 0x26321d8cc8912e5 0x17a421b4c219e0a 0x30b603a8cf29847) (w 0x30be2b8858113ad 0x21f261ac07915d1 0x21fa61dc0f7004a 0x2612622c87d004a))) (q (q (w 0x256a628c977004a 0x1462629c083199e 0xeac1a745198a1a 0x15940db43ab866a) (w 0x1a5c461897e836f 0x24644cc4565892e 0x1ad43fc8a2f0aca 0x23543448bf08d6b)) (q (w 0x121c24880531742 0x93c7334c5b9812 0x2a2449a4c63829a 0x24741b483c70e9e) (w 0x17cc4d1898d18c6 0x183447382fd108a 0x19542b5851918b6 0x1a6434b897f087a)))) (q (q (q (w 0x156c3f74c5b918e 0x13c40e8c5b0aca 0x12240318c53010e 0x10f448186991812) (w 0x25fc2b586550a32 0x131c6cc45658d2e 0x90c099803f0a82 0x226a263cc0912b6)) (q (w 0x2c042ee4c63988e 0xd1426185de98cb 0x11445094c678886 0x321c4b74a139332) (w 0x26346f3896e98d7 0x26cc78a8aea98db 0x314c40e86091346 0x256c2318489090e))) (q (q (w 0x26dc34c81211706 0x26344b7857f096e 0x3152575c53f0b22 0x12240a2806319fa) (w 0x1fbc655888b09ba 0x3ec29f8aeb187e 0x15844c6896f118e 0x1fba636cc6d15d7)) (q (w 0xfd2638c561096e 0x3f432f4c738426 0x321e31f83c88cbf 0x379a648c69517f9) (w 0x15ac00b855b01de 0x384c1d94c938aea 0x14bc21e8bf10912 0x32560d789328767))))) (q (q (q (q (w 0x32ac2d788eb0765 0x15ac47589d70a32 0xece2498c930aea 0x15d41d984051185) (w 0x14ea1d9c5770ad6 0x20aa202c87d1092 0xc5c4b04849862e 0x17f467d869e9927)) (q (w 0x23b41a54ca3849e 0x23b44568276994b 0x15244188194998b 0x21f40fe83f508a6) (w 0x307c46c445393ea 0x14144bb8a5105fa 0x83c1ee85a31026 0x23ec169887d14ee))) (q (q (w 0x22b44bf845312e6 0xd3a229c97d07ee 0x3c9425e86871cde 0x23b435e8bb304ee) (w 0x27d62fd869e91b3 0x3dc54b813915fd 0x247a528c543172e 0x266c446898f1c2e)) (q (w 0x385c57f4a779302 0x2e5e09c892710ea 0x2e5e5cb8577121d 0x244c0bb8695166d) (w 0x29dc5cb89831102 0x150c34a8034972f 0x29465cb8a51126e 0x294244ac0251129)))) (q (q (q (w 0xf4c1ef83db0d26 0x8445ca43df878e 0x2e56340834c94a3 0x1a540c480fb0699) (w 0x6262aa89490276 0x97c56888ed1415 0x11bc5d58b3706d6 0x263434e88c70e9e)) (q (w 0x11be48e83331442 0xccc4498ad11781 0x2e5e34e88c7177e 0x163624b84a10b19) (w 0x17625d5cb8f1e1d 0x176621d862f0c12 0x263a5dfc1690325 0x8ec2f04ccf8b06))) (q (q (w 0x340c6ad4cd58c1a 0x337e095833110aa 0x33a6186820f0825 0x9d439887e31b61) (w 0xbf44b180770c06 0x262c26988cc99db 0x4ac1a8822b19da 0x1a4466744d39252)) (q (w 0x2fc67484bb199f 0x134c40a820f1966 0x1e4414d8bf1131a 0x90c11f868d066a) (w 0x22c41a8834b14be 0x24a466f88db0256 0x12ee348898c817f 0x24a405f88ed131e)))))))) (q (q (q (q (q (q (q (w 0x13dc2cb8738817f 0x2fa269c5c90b86 0xd7c248459797aa 0xedc5c4435f8c12) (w 0x68a1dbc6bd082e 0x17e431f850505fa 0x28fe51f85ee882f 0x1a822f7caa70bdd)) (q (w 0x1a861fe82cf0f9e 0x2fc41e78d0d12c5 0x4ac1fd8b991222 0x26321fdc98d017e) (w 0x30c2431c60710c6 0x258c40a860705f2 0x1a343c88bf10386 0xd2c52f822b0486))) (q (q (w 0x263405f812b06a2 0x9d42fe89849713 0x2d2c17c8765159a 0x65c0fd8063102a) (w 0x263405f812b032a 0x90c5478b890712 0x260a5eac87f0456 0x20540ca81ff065a)) (q (w 0x21fc54787910386 0x70e4c689630c0e 0x70c0f086ab1199 0x2e641a68bf1066e) (w 0x26345c48bd51602 0x18ea0e1c87f0256 0x22dc15e88cd8d56 0xd34633844703c2)))) (q (q (q (w 0x65a15ec23b1602 0xcc468182bd151e 0x4ac0e188db16e2 0x26142fd88be8387) (w 0xe241e78f2912c6 0x8ec5b889111602 0x263405f812b1246 0xfec0e142bd8386)) (q (w 0x2fa1e7c2bd11b6 0x236c0e1898d10c6 0x1bec48843fb857a 0x1bee0cb813b18c2) (w 0x135437d82430f21 0x258c5138bf10cfe 0xe241e7834507f6 0x70c05f812b1162))) (q (q (w 0x21c42c784d2868b 0x15bc4c18d890992 0x282461b898f0aee 0xfdc4a0898710ba) (w 0x134e667898c879f 0x2fc4c683cf13d1 0x134c0958bf112c6 0xa6c4b182c307f6)) (q (w 0x8fc346833517e2 0x236c1a283510696 0x22c409581c3057a 0x70e4c68771017f) (w 0x40a15ec2051421 0x4945f841038c0e 0x177c15f803e824b 0x2ac42a7403f8482))))) (q (q (q (q (w 0x26dc17e8b788483 0x26344d1891d103a 0x228c45a86951356 0x6040e6863b0bbe) (w 0xafe2978689007e 0x33bc126805500f5 0x4241ed83d70e5a 0x93c2cd839f1c66)) (q (w 0x268c48e89990c7e 0x15dc34a89ab131a 0x11ac13581af057e 0x6c22585f30302) (w 0x118408d84270a5e 0x182424b848909ce 0x289c26a8d7f0922 0x24d202acdf3087a))) (q (q (w 0x268c48e88e70dce 0xa6c1c383890d2a 0x7ec0f2832f05ca 0x186c0cd8be503ce) (w 0x1824346826300aa 0x109c344803f09ce 0x124427284610236 0x13546bf843d0912)) (q (w 0x37cc342852f144e 0x3064719876080ab 0x160c4cc8867072a 0x26cc49a8bfd0aee) (w 0x1a544c689a311ce 0x35fc21e84910c12 0x37cc2978a2709aa 0x222c2d4824080f7)))) (q (q (q (w 0x82477280f71346 0x186c0cd8e690276 0xfdc0d789950b2e 0x14bc235805500f6) (w 0x109c22584910c12 0x135424484610236 0x15621e8a271be6 0x90c0f088cd069d)) (q (w 0x46c213803f00aa 0x1a24346849708c2 0x135424886090912 0xfe21e8a271be6) (w 0x11a402e853d032d 0x135421e84890a5e 0xfe513803f1be6 0x3202ac4b70b15))) (q (q (w 0xbac321407b89b6 0x12e426d89fa8213 0x10f43068a2b091a 0x37cc26a85310d12) (w 0x1ea0d7c03f144e 0x1a2424686fd15aa 0x18fc2cd86e280f7 0x268c40e82fd03cb)) (q (w 0x263447389991366 0x1444297869503cf 0x1ec2f98609150e 0x13bc26a843d1922) (w 0x14c46f9803f13ce 0x79203dc1af144e 0x268c4cc898d09de 0x239c4d9881d05fa)))))) (q (q (q (q (q (w 0x3dc34880928483 0x12342f98241017e 0x27ec287851109b6 0x279c0d7807b096e) (w 0x14c429784d5007e 0xfe513843d1be6 0x15d46db8c3d13ad 0x1e3c043843d0ad6)) (q (w 0x1ee01f8ecd144e 0x152049c5111879 0x15542448a870ac2 0x21c0b4846301e2) (w 0xfc34a89e880ab 0x22645fe40bf887a 0x1ec02a89e90c1a 0x4947668a270f1e))) (q (q (w 0x3c605f843d007e 0x136c0d7ca8717f9 0xfc05f843d13d2 0x6bc28881e68483) (w 0x13bc120848d0be6 0x15405f808713d2 0x3b34513878f00f6 0x3c421e803f024a)) (q (w 0x122423081ae80ab 0x1e3c04380bf00aa 0x3b3421e89e9144e 0x21c2134055807e) (w 0x256a03dc491090e 0x2fe01f8ecd144e 0x2fc009856f17f9 0x1ec28784b713d2)))) (q (q (q (w 0x289c01f8ecd0c12 0x1a5402a8df3087a 0xfe21e803f13d2 0x162c22b862d16f5) (w 0x1542b78c9080ab 0x121c25b85250a1e 0x15203dc609087a 0x124c304857f0ade)) (q (w 0x3c62bb84de817f 0x254016868f17e1 0x9ec1224125887a 0xecc05f8bfc835f) (w 0x6bc33940bf8d2a 0xe42728ef71c42 0x24243168b1319c2 0x182421e8c910ade))) (q (q (w 0xe605f869500f6 0x10f401c8cbb17f9 0x1fac2c540398d2a 0xcfc34480890bb2) (w 0xd046088bf11212 0xfc21e8039000e 0x143c24540398c12 0x14cc4fd86fd0852)) (q (w 0x1ee304843d1be6 0x2fe009850f111d 0x1ec5f8811f1d59 0xe42c08571017e) (w 0xd7a03dc43d0c12 0xe42b8807b024a 0x127a01cc609087a 0x1a244fd80bf17be))))) (q (q (q (q (w 0x4c42c08bf10ae2 0xe460486091be6 0x149402a407b887a 0x109c24c849f090e) (w 0xe460486091be6 0x68202ac07b087a 0x27da03dc0bf0a36 0x15205fcbdf0d12)) (q (w 0xe405f843d00f6 0x1a445e440558c12 0x53c3e5407b9082 0x29ac03d881711ba) (w 0x2c9c4cc407b89de 0x15ac01f807b131a 0x149c5f880fb0ade 0x129433e8dc50342))) (q (q (w 0x30246f98609017e 0x14c421e80390ac2 0xa1a03dc44b00aa 0x17c03d8cd50cd2) (w 0x2fc25281a100a6 0xe402a8c091be6 0x266203dc43d0c12 0xfc4c688450f32)) (q (w 0x1c3468a814e824b 0x494535818d0f46 0x3ec2b7856b007e 0x19f42b08dc509de) (w 0x18c2988bf10342 0x129403d848d0112 0x37cc30480bf00aa 0x1ee21e80391812)))) (q (q (q (w 0x239c42280731621 0x23a2092c999103a 0x24dc40f8bc919ae 0x8ac3488293081a) (w 0x1ec554823b024a 0x3ec0d084ef0a4e 0x14c42b784a517e2 0x302405f80550ad6)) (q (w 0xfc21e8df30072 0x137c6fb40398c12 0x1ee0448bc280ab 0x248c5d3812112b5) (w 0x1aa47a28aca817f 0x53e08f8c5e824b 0x268a0d0c0830125 0x53c3c741af9e5e))) (q (q (w 0x79e01c808f0106 0x26340a38caf03c5 0x266401f88451bce 0x26fc46441e38af2) (w 0x53c0f180fb025e 0xe44d985791332 0x2074031803f108a 0x7aa0f1c88b03ce)) (q (w 0x72a0e8c4dd03a2 0x341a0e5c4ed05c6 0x16442d989990a0a 0x211401c89b30396) (w 0x118406580fb007e 0x74408f812f12b6 0x4bc4ad80cb009e 0x79c40e8063023e))))))) (q (q (q (q (q (q (w 0x166c6f5411f83c6 0x266431e83c70a0a 0x26cc2bc84ed03de 0x268c2fc85ec825f) (w 0x16cc4cc85050397 0x232417e812f0b22 0x1c0658461009e 0x72a065c9b3001e)) (q (w 0x141404a88e705fa 0x2472097c0391366 0x4bc4ad87931bb2 0x14142e387b30e1a) (w 0x18c01c89b30b36 0x21146f3898d103a 0x32c2bc8999007e 0x78c0f3881d0072))) (q (q (w 0x32e08f8de7131a 0x12145f885831df5 0x10f424b811f0196 0x32e01c8c2f0072) (w 0xd2a08fc58317f9 0xe421e8cd51a2e 0x207428281e4825f 0x239c4d18c5305f6)) (q (w 0x4bc2f984850902 0x1a343448999158e 0x2fc42c085790b06 0x4c46f3898d029e) (w 0x26cc21e8935023e 0x1674682412f8072 0x21146f3898d028e 0x14144458063007e)))) (q (q (q (w 0x82c40e80391366 0x32c0fb820d1332 0x32e06581d5025e 0x63438687b3165d) (w 0x219c422810700c6 0x2caa097c03f0196 0x269c48e8389029a 0x8ec05f82ff1192)) (q (w 0x239c28f8089012a 0xfc42280391366 0x28bc78140bf80c6 0x386478141478ece) (w 0x36bc4df85050382 0x37520a3c2fb028e 0x28bc17b80651896 0x30643b287670e0e))) (q (q (w 0x256c0738a5f0712 0x51c40e808f0106 0x26ac4ac8935017e 0x2114065886700c6) (w 0x4bc01c89b3007e 0xc3406184c4817f 0x51e100889b18c6 0x20720a7c12f0f89)) (q (w 0x53c3c7808f1e06 0x25646258dd50082 0x3f401c89b31356 0x21140658867020a) (w 0x37744d140cb807e 0x26cc06587a713da 0x196c13a40cb8072 0x17e411585c90d4e))))) (q (q (q (q (w 0x2cec4db89a311c6 0x6343ca8702829f 0xfc42280630196 0x297c1c4814e8397) (w 0x2514204895b0242 0x1ecc0e5874f0666 0x1c2438689df0e62 0x37cc065818d0e0a)) (q (w 0x26cc01f884500c6 0x32e05f812f0072 0x8ec4ad812118c9 0x9ac306807b012a) (w 0x37cc09780bf0196 0x2c4c5fe407b887a 0x2bac2aa845f017f 0x2fa065c98d08d6))) (q (q (w 0x32c48e869d13ca 0x211421e8c0901de 0x26346f3852f007e 0x31b448e40cb80f6) (w 0x32c3c78cbd1c26 0x26346f3852f005a 0x211401c846b00f6 0x1d3c1b4407b807e)) (q (w 0x15dc62d89b68197 0xe401f80631366 0x207403d89990766 0x1e3c041804f00a2) (w 0xd3a097c039005a 0x53e2ef8d170d32 0x53c01785650f1d 0x1a343448ac70902)))) (q (q (q (w 0x15d42bb8bf1136e 0xe44d9843d025e 0x2ff2097c07b1332 0x4bc604814f8aee) (w 0x1ee03d8999087a 0x34a2097c94b166d 0x4e426341cb8b36 0x26642b585191206)) (q (w 0x268c21e80cb0396 0xccc4a2812f131a 0xe44d9807b0e9e 0x241426341cb9be6) (w 0x10f42b585190272 0x26620e8c07b0072 0x222c0e881e39b56 0x4bc4c681cb1d4a))) (q (q (w 0xe4199874f128a 0x72e6f9803f108a 0x211401c81af1365 0x239c01f81cb123a) (w 0x74603d8df31786 0x93c1ee85a30d71 0x12344d1888b0be6 0x1740e8898d02ea)) (q (w 0x247401c89b3087a 0x37cc5e188e70396 0x4843c7405d80f6 0x79601c8de71706) (w 0x1740f281af1319 0x247442280391366 0x2f0c473803f0396 0x28da02ec07b1be6)))))) (q (q (q (q (q (w 0x7444c681e518da 0xfc422846b00ba 0x131a02ec1cb123a 0x12242bb88c308c2) (w 0x10f401c856b0a32 0x1744cc81af80f6 0x72e68d891c80bb 0xe2447382fb0f5d)) (q (w 0x2e641a5898d0476 0x2664346852f0a7a 0x24d401c89b3035e 0xe243d741d180ba) (w 0xbec0e583330696 0xe44d9805d126a 0xfc42281af1332 0x50438385928397))) (q (q (w 0x28c459187650c46 0x26dc1ce8b530fda 0x256c40e8093150e 0x4cc09089bf10ce) (w 0x10f40e580fb0262 0x266403d89ab12b2 0xbec01f8845035e 0xe44d9805d126a)) (q (w 0x4ec692888a8127 0x2bac127855518ae 0x118c65e89a3123a 0x24c4c68de703ca) (w 0xfc422846b05f6 0xe44d981af1332 0x1760e8805d126a 0x335453d84c31591)))) (q (q (q (w 0x10f402e88e70c1a 0x266202ec07b0072 0x172049c05d029e 0x6120a7c9b70d32) (w 0xbf409d8663183a 0x20742aa863f00e6 0x144426e89a311ce 0x12242f9860d09de)) (q (w 0x3ec589845f091a 0xe44d9843d1bce 0x53c03d803f108a 0x1ec597898c80f7) (w 0x24a0a7c7a70126 0x268c01c89b31bba 0x53c4f6807b131a 0x11602286d880f7))) (q (q (w 0x23a2049c5b50905 0xa6a0a7c6910b06 0x210411f84ef1db2 0x1a1c600817314f2) (w 0x221c5d98a950d06 0x22444728c9d0c5a 0x23b41fb81b911ba 0x23720d7c69111d2)) (q (w 0x6ba0e5c1b906ee 0x233a0d7c1cb0d2a 0xc0c06885910996 0x3d643008d6110de) (w 0x6740b940d191c2 0xc0c05c88cf10de 0x3444728a790d3e 0x14bc47081af11a2))))) (q (q (q (q (w 0x1a444748b0d11b6 0x21340dc88dd11ae 0x1c9c46f40d1829e 0x1ce4647844b0f82) (w 0x5cc268809313ba 0x23a4503842d097a 0x2a043f387690d22 0x30cc7368ae70fb6)) (q (w 0x1f94517814f109a 0x238434f80b910de 0x234c0dc88dd11ae 0x2c3446d80d11052) (w 0x112c4e240938d2a 0x5940fe89dd0326 0x2d442168c8d10de 0x5cc4068afd0236))) (q (q (w 0x1f944688ae7145e 0x20a453c869f0126 0x237444888d701a2 0x23a458688db0372) (w 0x119c47380b50d22 0x2d627f8d348127 0x2efa068c03701c9 0x27b4357414f80fe)) (q (w 0x5ce3f187d10fb6 0x12720c9c2ad117d 0x13ec67b419d8d3a 0x6e664285da835f) (w 0xff20e5c243069d 0x36f454d41d18556 0x166351805883cf 0x25fa0f5c56d0fbd)))) (q (q (q (w 0x3252105c5bd0656 0xf740a8820b10ae 0x353c2e78c450b22 0x25cc4bb8ac10a1a) (w 0x11ac35f83f7007e 0x2112105cde50426 0x82c41c8b2901ee 0x9066d988368417)) (q (w 0x82e10580a90766 0x19ec34285cb0aa5 0x241c142458d5a 0x274c62a84048013) (w 0x61438287031446 0x121c247842d00c6 0x6045fd860d1c62 0x12242e8848e849b))) (q (q (w 0x14dc6c1824d013e 0x83400480cf001e 0x35341c288a90276 0x6fc22f850d0ab6) (w 0x60435f83530c6a 0x23b2007c3b30416 0x117c6a682450a42 0x3e00783b30d7e)) (q (w 0x3e007857b037d 0x3c10583170ee1 0x3e2bb800f17fe 0x1a5404fc5770449) (w 0x6fe2d587ee819f 0x267c5e7812b0761 0x2a41098de5054e 0x17cc236420b819e))))))))) (q (q (q (q (q (q (q (q (w 0x8364b086070126 0x20dc4b08b2d0125 0x2f1c10a8a8a848b 0x82c6378837048a) (w 0x33c476897f041a 0x267c43e4245801e 0x20dc4568245028a 0x9162bb820b019e)) (q (w 0x93612285af1285 0x4c00b817b1c69 0x89c111834e82f7 0x3292131c49f026e) (w 0x3c642ab426b866e 0x23b429b826b01de 0x3be35f824d019e 0x98c23289490695))) (q (q (w 0x33c47680ef026e 0x5ec2be82450a72 0x82c2b6857b049a 0xd42077c353001e) (w 0x221c14842638472 0x3bc00580091942 0xd4c126817b0a26 0x1afc2b6820b001e)) (q (w 0x2e3c4a140098af6 0x1afc1228009040a 0xbf45e98b1a8013 0x1a4c42289b3103a) (w 0x28cc2aa88110276 0x22a45e384db0126 0x82c12280cf040a 0x275c1c285af001e)))) (q (q (q (w 0x1afc2bd856d0012 0x20741ee82b0819f 0x514422888b12de 0x3c34988451116) (w 0x275c1c282450416 0x1afc2bd856d0012 0x31c14d4009819e 0x912007c4970056)) (q (w 0xf82004c0091bca 0xf4457f402b9946 0xac063c009004a 0x2ecc1ff8ac08057) (w 0x17ec1f040cf8d76 0x33c4dd897c81df 0xf8406383fd0712 0x1a7c3f387db0ed2))) (q (q (w 0x2bfc015809301de 0xae012800901ee 0x25ba063c14d07e1 0xdaa067c169146e) (w 0x142c06940ef900e 0x3dc59440d38f12 0x7420bdc54314d6 0xfb44aa41d1986e)) (q (w 0x1d3a122c17904be 0x2112126c82719a6 0x2f14049425f8d22 0xa4e03b896a8523) (w 0x11f423a801f0089 0x4fc0a486c8803f 0xab6349890e808b 0x1662024c04902b1))))) (q (q (q (q (w 0xd82158c07916ae 0x61c736806f1632 0xafe3858a2f031a 0xb8e24b84a10b0d) (w 0xb9600481391221 0xd6a0bec17d0d65 0xbfe31f821d843a 0x2632186c63f14e1)) (q (w 0xcae2bb83178ee2 0x2b7c1d281b713e1 0x281c6028b81084a 0x162a0dbc12b0e3a) (w 0x36042b08a4511da 0x24c410980531c26 0x4ac0b48d77032e 0x6da197ca07097a))) (q (q (w 0x70c503832f088e 0xd061448092867f 0xd444768df905a1 0xb421a2c1270486) (w 0x26621afc8ed0d2e 0x1a444bf43618d26 0xe0e45d82d086ef 0x49c1a28213179e)) (q (w 0xb421a2c33f0016 0x84c0548b911d7e 0xec645c8092870f 0xcfc1a283870899) (w 0xd141c389990386 0x1d3c09743458386 0x155424d8eec825f 0x21e0438a7a870f)))) (q (q (q (w 0xcfe19f836112e9 0x23b41e7c69105a1 0xf6e11d809287af 0x1b0421184c31799) (w 0x222c1ee86b51366 0x226c348896f123a 0x1b04187841c87e3 0x140c5d481a2861f)) (q (w 0x24c4d98a3305fa 0x17cc33c43fb92de 0x93c525827487ff 0xffc1a489a30456) (w 0xa6c17384c3066a 0x108c18788f9083a 0x222c1ee83fb0d82 0x1fc031881d123a))) (q (q (w 0x16bc00983f10126 0x384c2c885b10b56 0x5a40cc8167010a 0x84c054837f05a2) (w 0x2a416886910022 0x1fe0e18345067e 0x464054c3370699 0xe0420581ee82cf)) (q (w 0x7f473e430f817a 0x7640b58386867f 0x1a7415388ed16ba 0xd1635e862483b3) (w 0x9aa187c20f061d 0x90c60d426b8232 0x9ac47689d10703 0xe1e153820f068a)))))) (q (q (q (q (q (w 0x31e21f8c74f166d 0x167c3978ae71cc2 0x35843f387e50e86 0xfee27f88710f7e) (w 0xf1c4bb85a3082d 0x243c5af8b3710fa 0x204c5f9807707f6 0xe1c4be89790082)) (q (w 0x7340b4832f12c2 0xb4434980930302 0xfee0e1807f0d22 0x20c43c7824306a1) (w 0xb4413588ed07f6 0x204a1fdc6930d22 0xcb61078961065a 0xffe095832f0cc9))) (q (q (w 0x8341fd832d0689 0x23b41ff82a700fe 0xcb60e1869105a2 0x764487827708a5) (w 0xffc15385bd03fa 0xd1416943fb91da 0x8241fd82a7854e 0x1fc0e1832d054e)) (q (w 0xa9e349869105a2 0xa9c3488bdb05a1 0x1e3c0b48896865b 0xfee13588ed04c6) (w 0x21f427f8bb70fc1 0x273c661440592fa 0x21c3c7426384c6 0x9ac4768263024e)))) (q (q (q (w 0x293c2028a52810f 0x98e2de88550d26 0x8240fe81d916e2 0x16f442a808711da) (w 0x2bd456282c083b3 0x23ac43582330c6e 0x2284523420991da 0x5a45e082630412)) (q (w 0x7641fd81270f1e 0x16f442a826b010e 0xa9c19683cf11d6 0x307a043c07f0386) (w 0x2143c741d991d6 0x10d416d889a84c7 0x300c47b888b03fa 0x1b0c5cb8ca9123a))) (q (q (w 0x16f435283310476 0x70c03f808711d6 0x8241f1888a854f 0x23ac45089a3148e) (w 0x25bc27f85bd10aa 0xb445cb891d1366 0x1fc04381d9054e 0x23dc23741d98386)) (q (w 0x182c65482888413 0x76419083310476 0x82444541d9810e 0x8ee463834503fa) (w 0x222c1ff820912fd 0x191c053862a8413 0x1dc6b386e301ae 0x2072053c4ff05fa))))) (q (q (q (q (w 0x1f445f180a7070e 0x1e9c3d686f313da 0x30fc2df84ab0f66 0x77c59886a50b22) (w 0x29e433896f09fe 0x1de206bc30f16dd 0x1bcc22e80d50de2 0x1ecc322863f0c8e)) (q (w 0x1dc2e48d711576 0x29c06b881d05fa 0x5a402088c70b7a 0x25bc4d984ff03be) (w 0x1fc04381c311f6 0x7bc2db8cca814f 0x48c2e0833f009a 0x7f447d8a33014e))) (q (q (w 0x256c0b4823b0412 0x764049807f04d6 0xffc4bf8381118e 0x2f2a053c0870386) (w 0x5ac1f840d787fe 0x35e06b82d083b3 0x8261bf8b9112b5 0x21c0e180a701ad)) (q (w 0x2f2c19781b6814f 0x222a06bc8ed05a2 0x49c38e81b791ee 0x76448e80a701ae) (w 0x21c463807f0386 0x21e0b58ad680ff 0x29e0af816912b5 0x1e6a06bc20f1c85)))) (q (q (q (w 0x7f452a859b1d2e 0x23b44db869700fe 0x766343834a82bf 0x8ee4cc8d9b1239) (w 0x9ae4ba859d10f9 0x114c0a8822d12c1 0x30ec07b82cd121e 0x8b603f854309be)) (q (w 0x25ba144c4111345 0x266414482a7807e 0x225459d822d12fe 0x8b44d982d100fe) (w 0x1fc16888951676 0x2d7411d807e845b 0x243a116c22d0d22 0x2cd41a5423b9912))) (q (q (w 0x1fc2a18d77032a 0x1e3a116c22d0426 0xcdc6bb819b005e 0xd4411681fd0696) (w 0xb6e79b8880845b 0xb446bb852b1d7d 0xbc1168223068a 0x2472017c19b06a2)) (q (w 0xb6c34881b7836e 0xccc03f802f03fa 0xb6e3498c20805f 0xbc16886bd1765) (w 0xbe1a5822d03b2 0xd2a0ecc1b71331 0x84c3608301066a 0xbe1a8822d005e))))))) (q (q (q (q (q (q (w 0x5fc3e2858d0b75 0x2b7c476807f0a86 0x3af2116ce891b2e 0x31cc11682bd1d32) (w 0x1f144768382845b 0xbc0ca822d0f1e 0x8b61098d7718e6 0x36fc6c485150575)) (q (w 0x1fa180c56b0a82 0xb8418082db0476 0x3cc44d831915e2 0x1fc2a1817f002a) (w 0x35dc01783a515be 0x106a079c213032a 0x56c0cf832503d2 0x3ce109819501e6))) (q (q (w 0x28a0cfc54305b5 0x84c6ad818f1aee 0x28c51083768147 0x23b416880f30147) (w 0x3ce03f822d005e 0x23b416880a300fd 0x56a051c22d005e 0x3c4eb415b8d82)) (q (w 0x8ec2b585750b9a 0x23ac051815b033e 0x1fc079840f0d82 0xbc1d283af15be) (w 0x63c131400f8426 0xdda051cd5b173a 0x3bbc1da40f3833e 0xddc3498a631366)))) (q (q (q (w 0x1fc36080a301e6 0x3c01788ed05a2 0x67c4638ec28147 0x1fc34983a5075e) (w 0x5fc5ce837682b7 0x150c111827b17ea 0x230444d418f875e 0x2e74079419f9aea)) (q (w 0xb4403f854302fe 0x30144f740f391da 0x106c07981df140a 0x22bc0c7819f04fa) (w 0x1fc6bb819b032a 0x84c47682d1075e 0xbc00780a302b6 0x28e1af802e801f))) (q (q (w 0x1fa079c15f1331 0x1a44079415b9442 0x3c01788ed05a2 0x5fe01c896482bf) (w 0xf5c017418f92ea 0x57c00781d90337 0x57e1fa8548801f 0xa9c0cd80a312fd)) (q (w 0x2bcc50940a38336 0xbc4d1854301e6 0x266403f80a30336 0x203c0ca40a38336) (w 0x3c0518213177a 0xbc47682d10d22 0xbe09c83ce801f 0xbc487820b079d))))) (q (q (q (q (w 0xbe007812b0d26 0x2ffc168869714a9 0x150c007812b005e 0x114c487402f80fe) (w 0x28e32a800f0256 0x3b5c5b188010195 0x28844ba80a30b36 0x49c05885f90c7e)) (q (w 0x3c08c812b0246 0xbc03f81811c16 0x33141e740a38126 0x28c64a815b14aa) (w 0x11ac007812b07ee 0x28e0c08e0b183e 0x83c4098ef31a85 0x295c34882d1068a))) (q (q (w 0x382c52a84110b36 0x25d40518a4f0302 0x1fc017800f0256 0x24a017c07f1442) (w 0xbc4bb407f810a 0x3e007812b02b6 0xfc486402f8d32 0x28e3188674810b)) (q (w 0x84c6e289e516ed 0x382c3d281690332 0x2c63dc8e750302 0x3c058869d1bfd) (w 0xbc58989b68163 0x15bc2dc402f89c6 0x26dc3dc806109d6 0x66400782130d32)))) (q (q (q (w 0x2b4c2e2406182d2 0x25bc280888b07ba 0x16440178061048e 0x84c4cc87b90162) (w 0x5a406b881d0332 0x1861428092805f 0x3c0178afd017d 0x4a017c00f0d2a)) (q (w 0xba058c57f0ade 0x16d4712402f807e 0x15bc65540bf8b6e 0xf7c76540d78afe) (w 0x49e257862a81e7 0x56e2fb86011345 0xb4565825901dd 0x8e4199890b12a2))) (q (q (w 0x656349887c81df 0x66e40e86931025 0xad411583eb1b0d 0xc6a0cfc33311c6) (w 0x220a0ecc85d01ee 0x23fc40d41e98bea 0x195443680ef1296 0x252c40d420b8d3a)) (q (w 0xe242008951078e 0x82c0498d6505f6 0x1f9c3ed87691106 0x195419981e90d3e) (w 0x7a6446888b0d3a 0x7a443f8c3b1115 0xe40ca41e9911a 0x222c049883310f6)))))) (q (q (q (q (q (w 0x21e20cac1e91112 0xfcc56e817902e2 0xfdc199819501f6 0x222c61d887f0d3a) (w 0x2b2c5e24195911a 0x3bc43c817115ae 0x21fc34e81951126 0x2234436888b1876)) (q (w 0x182440c40ef8666 0xb2449c41958a4a 0x244407b8a9683d3 0x83e3be890e8417) (w 0x28a2109c58311dd 0x1e3c31686090372 0x16bc25441b98856 0x321422181890b56))) (q (q (w 0x88e75f878c8313 0x373c11141b98372 0x88e642842b0f1e 0x1f9c225870d0311) (w 0x1ec421689f50006 0x382c305809300f2 0x1e3c4ad84250446 0x256c51c81b90f0a)) (q (w 0x6246dd87908313 0x30cc3504189884a 0xefc4768019113a 0x28bc1a78e6d0712) (w 0x1f9422780fb0ed2 0x21c400188330fce 0x3ae470587b10126 0x1e1434886951196)))) (q (q (q (w 0x1f4c4ad8ba31be6 0x321421282270312 0x10ac3ba878f085a 0x1e343ac8003883e) (w 0xc75689e88033 0x1fba0c4c0190852 0x129424c878d01ee 0x4d20dcc019093e)) (q (w 0x28a46c741358b06 0x2fe404942239066 0x10ac5a880fb0446 0x256c24c84a5093e) (w 0x1e3c00c81890f8e 0x6e43c8878d0006 0x88c09a8b508447 0xc0c481b90f22))) (q (q (w 0x183c04940038f1a 0x62644a8804826b 0xea200cc0150031 0x2da448b41b9867a) (w 0x89e2db8dc88447 0x2fa116c4dd18e1 0x8a413b40bf8b62 0x8ee1998ed48453)) (q (w 0x1d02084c5f90211 0x23ac46a4263872e 0x51e56f814684ef 0x49213dc5fd11e1) (w 0xc4c04941258d56 0xa1618a809284fb 0x24a11ac2350125 0xc1c04942338466))))) (q (q (q (q (w 0xad618f8092854f 0x24a164c3210125 0x183404942db8c16 0xc06191809285c3) (w 0x24a183c30b0125 0x25c04943098612 0x26e04d8092812f 0x24a04ec09d0125)) (q (w 0x23404940918122 0x2060408092811b 0x24a044c0890125 0x96404942398472) (w 0x96e12d809284b3 0x24a11bc2370125 0x254049423d847a 0x97612e8092812b))) (q (q (w 0x24a140c2810125 0xa1c049427f84fe 0x24e1418092850f 0x1842130c26704c1) (w 0x99c052428384ce 0xe0018ba2814b 0xa133c74f1035 0xf6c2ee40039d7e)) (q (w 0x249401f89268617 0xc4e1998328861f 0x195a18ac2db0615 0xac26f431b858e) (w 0x19f4620402b8a86 0x31742f085db0876 0x326a18fc5e10882 0xb5c1b443218b46)))) (q (q (q (w 0x16bc0df42d784b2 0x25cc2d8887c837f 0x18bc22185e08647 0x20747888b608653) (w 0xa460a432d92de 0x2d245ad827504a2 0x1e42288aaf159a 0x36ba13acab707b2)) (q (w 0xcbe40e832d1b96 0x3a941738a0d1115 0x974204836904fe 0x39402680e08663) (w 0x38607b8960809b 0xba072c23504fd 0x25c0cc433d80fe 0x66609c882c812f))) (q (q (w 0x17dc03c82fb1a41 0xd161738092867f 0x8761ee81450439 0x29a42c882471769) (w 0x18fc54089ed16c6 0x1c63b802e8697 0x1d740f7402f8a5e 0x3b7a1bfc55506bf)) (q (w 0x14bc19e438189d2 0x111c5034007800e 0x13c0298d80867b 0xd0477f8060809f) (w 0x6ac791800280a7 0x6a60f681ef0352 0x238a0d5c9d31cb1 0x150c02a438387b6)))))))) (q (q (q (q (q (q (q (w 0x39141ac40559332 0xdec14042f185e2 0x192c359438786d6 0x5fc4cb439787a6) (w 0x5fe4c885f50bf6 0x15721d2c4db1a01 0xe9428b83a99e3a 0x226c12c823a876b)) (q (w 0x4400c423b875e 0x8cc1a040198016 0x8ce12d80510536 0x9fa1d7c0391c71) (w 0xc1e2825b009e 0xd240998687066a 0x23b44d38baf06a2 0xe941d4404f8592))) (q (q (w 0xf3e47686ac8753 0xf5e3ed8a811749 0x3400980170005 0x2409c890c801b) (w 0x2409c890e8027 0x49458f4017924e 0x1a9400c82db07b6 0xb6c1ed85e08033)) (q (w 0x2df42b4800287e3 0xfee12d80a087eb 0x321ffc2330501 0x2e3c00644058aea) (w 0x8161028b8d0ad6 0x102e5c7856b0809 0x8dc05682850581 0x18dc11b85da850b)))) (q (q (q (w 0xacc15c8340846f 0x57408c83f28567 0x974040827e82bb 0x103e36a8a728573) (w 0x10fa20bc7e912d1 0x260a20dc25d02f2 0x1c424a441d80aa 0x107e73f849480e3)) (q (w 0x103a211c2a10dfd 0x103e1a980011856 0xffc1a080910005 0x48c1dd83ab060e) (w 0xeee1ed816705b6 0x38c05780c113ad 0x91c5e8404d809a 0x306062800c815f))) (q (q (w 0x5400580110005 0x460cc88468017 0xa1200ac4f50b41 0x110475341998c6e) (w 0xd161238344850b 0x280a212c3070681 0x9fa0afc1ff02be 0x14a213c36306f6)) (q (w 0xd0202fc06100be 0x20d2214c2b50136 0xd22215c8430c02 0xc9c7a14435866a) (w 0x10fe16e8260864f 0x312c00a8c170dbd 0x110e57a8220802b 0x2c1a08ec11d1825))))) (q (q (q (q (w 0x113e1df823f0c6e 0x23e121808f0509 0x72a142cadf0239 0xccc0bc894b0446) (w 0x258466d8af88447 0x1bda229c83712ea 0x26c402281830e3e 0x10fe02b843e808b)) (q (w 0x3a1a22bc16b1035 0xd4c00086d50e8e 0x117e0ba8dee88bb 0x1e3a230c07515d9) (w 0x30da232c081011a 0x15bc00644679772 0xf6c16d809288d3 0x5be0b780028127))) (q (q (w 0x254170823d0681 0x11b623d816c847b 0xfcc1a6823918d1 0x8e620d83330fe2) (w 0x36fa06dc0db0995 0x211a1f9c52f0256 0xb6c6aa446f8afe 0x37d406080e288eb)) (q (w 0x145c00640c183ea 0x3061808df50182 0x38e30b8ddf1109 0x2a4a180c00b076d) (w 0x13fc723447b84b2 0x1b6c2db854a88fb 0x7d40bb8517018a 0x193452c44818016)))) (q (q (q (w 0x167c521448396e6 0xc9e4a78326890b 0x121e3b486e51559 0x207403181f50181) (w 0x37aa060cf57031a 0x12262cf84f10c92 0x122e3d987bd09ad 0x171c3d389ed1d25)) (q (w 0xe2a248c4f10b3e 0xafc3b3438b8ed2 0xc3454d44939536 0x125e03d896e861b) (w 0xe5465f449982b6 0x12766638a9a8937 0xce41b644a1872a 0xce600583eb0536))) (q (q (w 0x2642252c2071539 0xf040cc44a98ca2 0x16d406d873c8333 0x36e00581f50a6a) (w 0xf062008b2118d5 0x126a255c5830449 0x84404b449b8c7e 0xc3618689a2812f)) (q (w 0x5f2184c3091d61 0x28bc00a417d8c7e 0x563fd87f90e1a 0x10660fb83e90831) (w 0x222a25bca651115 0x2c640c544b98376 0x4e448e44c38e42 0x159c3f741398012)))))) (q (q (q (q (q (w 0xa8a262c9e50aae 0x2ee43868ecf185a 0x1ecc3ea87f90f76 0xa8e57282bf1ae2) (w 0xa8a0dcc1b90005 0x25bc27f81070c7e 0xfdc03d89591356 0xa8e4d984991346)) (q (w 0x15744fc875d03e1 0x5dc1f387d70b6e 0x25bc27f8a7d1116 0x7c64d1891d0d3a) (w 0x2db411680950abd 0x7c465589e50aa6 0x15fc151891d0d3a 0x26cc297856f150e))) (q (q (w 0x2114112800b10ce 0x2ff42558bfd1332 0x2a4c23a8c46812b 0x13bc280881d19b2) (w 0xfdc28382c90f3e 0x219c08381bb1116 0x71a0f8c00b12de 0x20741c882011ce6)) (q (w 0x1c641298c2d02da 0x26ac3d987ad0e1a 0x94e70e810712b2 0x207466c820113e5) (w 0x141c12985c90a02 0x1d5c0dd888b07ee 0x25644d582bf0ff2 0x2c4a129c00b020e)))) (q (q (q (w 0x4fc12942a38b6e 0x25bc43381f10276 0x15745498be083e3 0x18cc09d8b13074a) (w 0xf1c1f48a0513b2 0x141c16482a303e2 0x41c0dd888b07ee 0x7c6005852f10ce)) (q (w 0x18b4129cdfb1625 0xfdc28382c905b6 0x338468c8ccc8547 0x15fc09a856f01ae) (w 0x41c0dd888b03e2 0x257a06bc00b10ce 0x89209ac43300de 0x105206bcbfd01ae))) (q (q (w 0xf9c0ddc36908f6 0x6ea0f8c00b02ee 0xed458941bb8016 0xb240dd8ebb0c66) (w 0x14bc1fb85070d3a 0x1aac57043698016 0x3921c8c00b1626 0xe4420a8ebb06c6)) (q (w 0xb241b48b6d011a 0x39600583f70a0e 0x194c33a85231c59 0xf94203863305c6) (w 0xa1a1b1c00b1d76 0x2db412c808d05b6 0xd8c20a81bb1526 0x141c0f8821701ca))))) (q (q (q (q (w 0x2c5cd82c907ee 0x268c06b891d17fa 0x35e04a88451332 0x35c04a81f70601) (w 0x43c2c1897e81cb 0x6ec07284b88377 0xdba072c84501ae 0x8d45b6800304ba)) (q (w 0x73c38082c101f2 0x3aec31981d503ae 0x247434e8b9b082a 0xfdc1dc850701ca) (w 0x2c06b80950592 0x16042b8800c812b 0x25604a8bfc81af 0x207478885011621))) (q (q (w 0x391453940e592de 0x1d1409f806f0daa 0x13fc3cf8487031a 0x2b943d9870d0ed2) (w 0x33c40a4840e81f3 0x1da439a810b07a2 0x25bc07c8ae50f66 0x25644cc89351366)) (q (w 0x1ec11240f99356 0x25442280f90217 0x6ee6218bfc81f3 0x8940dd87c31115) (w 0x219c08f82248377 0x24d407c891d0376 0x124a07cc999012a 0x24d41ca89591356)))) (q (q (q (w 0x6ee4228867020e 0xff42e18e6d1d35 0x1d2c3b387b30a8a 0xe54382870b0e1a) (w 0x100c1e5831a839f 0x1d343b1854507fa 0x1c4c38b871513da 0x1bc0ac80eb038e)) (q (w 0x73c0c3818d0086 0x41c58783950f86 0x19544ac89ab0a86 0x25449a88670376) (w 0x25bc07c8999108a 0xb1427b841e8377 0xff452485c90f6a 0x1d9c3d98aa1181a))) (q (q (w 0x1c2c38689d313da 0x39b20e3c3d10e06 0x2c643b38cf9145e 0xf4466883fd15c6) (w 0x222c2b980c083ab 0x25644d589db038e 0x25fc34b89b7021e 0x25bc4cc8935023e)) (q (w 0xb2c09e84608183 0x1c342008187031a 0xe4c39587b30ed2 0x2ce41ea85a3191a) (w 0x222c2408cca827b 0x1a5c07289b7027a 0x256408f897f021e 0x25bc32a8999126a))))))) (q (q (q (q (w 0x3e40dd80c1123a 0x89204ac845012a 0x25607c80950072 0x41c03d8c3512dd) (w 0x2544cc884510ce 0x306112811f1366 0x222c49a8201076d 0x1ecc4db8c8d039e)) (q (w 0x1e40c6870d0d32 0x25644d5896f01ca 0x41c4cc80c1012a 0x219c03d800b108a) (w 0x32bc6464095823e 0x3962c0800c8183 0x1a742408e5f0019 0x25604a822481f3))) (q (q (w 0x1a141d283810aa5 0x221c5d98ccb0cf6 0x41e00583b90c5a 0x2552087c3851185) (w 0x1d74265868d087e 0x156c43b800c823f 0x6ee005829a827b 0x226a0e3c00b1409)) (q (w 0x2c56541cf8016 0x7c6005831883af 0xf1210bc00b093d 0x2c65542358016) (w 0xa6e00584d8850f 0x26a2162c00b1741 0x2c1f542cb8016 0xc6600586288603)))) (q (q (q (w 0x1ada18dc00b1a4d 0x2c3a743638016 0xdbe005888686d3 0xdea08dc00b0235) (w 0x2c50f437b8016 0xe1600586188703 0x236215ec00b0579 0x2c0a343918016)) (q (w 0x32e00580ca828f 0x2982092c00b0249 0x2c13343938016 0x67e005819e84cf) (w 0xeea0d4c00b0351 0x2c09743b58016 0xede0058426825f 0x13a1dcc00b07fd))) (q (q (w 0x2c11d404f8016 0xe1e00583868477 0x252005c00b0465 0x30e204acbfd013e) (w 0x268c48e89ed0c7e 0x27942e2869d0f4e 0x26cc53a80a70b46 0x46c38e888b0a5e)) (w 0x24d44bf8007150e 0x2544d9896f09fe 0x3c9990d36 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,9798992004),(2,51509329287318229683830175380585627652),(3,5132043908650508498947435512897576),(4,139103321989175),(5,70124560519169264784408616),(6,14631420108),(7,12953264180),(8,8301904111468586385432),(9,1139534414206214216),(10,7768442684687581539294152189272089),(11,1139534415010627648),(12,77380587593319437511852072),(14,15975150599754777567237),(15,8296317647994327530687072294838290),(17,84634842762101855451463685),(18,16979255381),(21,9334597489634342150199),(23,7933059324530891366535),(25,7674566192526900969608),(26,9298122889581065871412),(27,116561655931021),(28,16174981321),(30,869295341517537352),(31,14295834777),(34,49183545378065376905500901325257498645),(35,1261048030455603207),(36,212947147625596995554257289220),(37,129659876868988179732037639),(38,4868318109604165922084120947654791),(39,5192923329040419722055532677595176),(41,8560108995502494761000),(42,15033172055),(44,9334921798840124416052),(46,117111478222900),(47,8560185566593643773992),(48,1044926384022028328),(50,1261055727171215367),(56,2292174755704676234238833057022001),(61,14295834744),(62,178283314408939000453610389508),(63,84121834545192),(64,79723788034088),(66,959366786456289334),(67,9076766458802043297844),(68,110510113611816),(70,79723788017704),(71,7416298264146329247796),(72,84121834528808),(73,8892123368331013423144),(74,118207701516341),(75,1013394038865403944),(77,110510650499112),(78,110511187370024),(79,139103321391157),(81,9445818464105330507949),(82,7379382251952721133609),(83,968358042658701432),(84,90169886793780),(87,108205022563483070654767177),(88,139102516789383),(90,111225640025578960065405001),(92,25300836383),(95,1004420928095117408),(96,436866207963070472),(99,3800421132488285806617),(100,51509856729003732233087007804929392656),(101,869295344537747508),(102,68009715161149554038136982),(103,8191322726768625778760),(104,524949448179206132652487876744),(105,29962032551311633023828754033677628698882195603472),(107,14295875741),(109,542282724349322731707281154193),(110,515044717463179285298995593348),(112,9334953287748799856712),(113,210013902258241),(114,119861063303325),(118,16980385998),(119,55314185976978668372869145),(120,1139528367764086880),(121,14093870985195928944687),(122,1022439175633936537),(123,139102516093015),(124,596752086225453407046535921809),(129,2454434034649325269473229829021721),(131,77380587593323284863885432),(132,13577312601638340780073),(133,13489864757),(135,77379554458560467305635960),(137,508960088569397265),(138,36271353648642479012372521),(139,207993875794555024665588318212),(140,84122639949876),(142,8855283918431186722868),(143,4503227306680865115360117824544809),(144,117107988783156),(145,86321931657268),(146,76473450466218299956371508),(147,4575283467173465800748),(148,959348643239198744),(149,117108257234996),(150,86321663090740),(151,8855405535415623516212),(152,117108525670452),(153,117107988668468),(154,382846102447267845),(156,139103321989240),(158,9076811512392449597590),(163,7674714833305776300084),(167,7932820611758059298951),(169,89464680084040120937947153),(170,4169428083101386858537),(172,212945636025492529259076435972),(173,7584161865),(174,9076662876009137332276),(175,72543851117021866325246004),(176,47833118375967),(179,90170222338100),(182,1002816059322052934992117514246),(183,968361341193601156),(185,1697919188905623599),(189,83571004596248),(190,4169450606599632191550),(191,1008923422640382048),(196,68177841971287),(199,1085490661941739592),(201,11806461199907992092717),(202,1139543212849635529),(204,1139505824017817640),(205,14228258832),(206,7261652348471514111895649307656295),(207,6004046376795608914162544965656584),(208,932355636938809479),(209,34156213156235533949059120),(212,549702807765541161659186462852),(213,1860043275114045481),(214,968376734893375635),(215,122407908677576755488890946),(217,138003139313814),(218,3468267139272943026198),(219,100066162311265),(220,9334921798840124227716),(221,12483674284),(223,1013432526134935672),(225,117658012532788),(226,3136252753249948565516),(227,106115691282591),(228,8264681839106483478601),(229,846774596413726772),(230,548888),(231,106115557081140),(232,122113314174702018474901533),(233,4888600521324470866560491344502919),(234,2150175600420029899663415984726020),(235,139100905914420),(236,1139528363938881564),(237,14228070502),(238,67706967008232606685118516),(240,1062973771168653364),(241,1008872293067382809),(242,968391031362994228),(243,25692182716771859280666649),(244,109959283499049),(245,1139534414608212033),(248,106115355779217),(249,16913170556),(258,77380144799407923139190943),(260,64987179116064011258363956),(261,1139528365683712054),(262,64080447983948087526326324),(263,14228570166),(265,139102046625876),(267,113809252466820),(270,60476830769177),(271,1261030437329993745),(272,8560307180278673342613),(273,594276205556586831735085760540),(274,14228062261),(275,118211392823431),(276,1139543210366345404),(278,14966988920),(279,2454434036766015504572192984989721),(280,1315079681447600132),(282,77380587633869974691758132),(283,1139538264241578024),(284,5111776351607171335983418193641512),(285,9076667382909312073768),(286,110512730841128),(287,11611185204),(288,14228324376),(289,11074052148),(290,7932924208295196221575),(294,869299743725125656),(297,633901773564598946641359536248),(299,10847144907794660253702),(300,100617059360808),(301,96218475716648),(302,100616522227752),(303,10201571352),(304,95668719894569),(305,6567730009708702474301),(306,100067236438153),(307,1107991623487373364),(309,8265096195010676318292),(314,69952732903821922914033695318264324121),(315,72544109484058575287402548),(316,66527433596959),(317,4464607518425933602857),(318,106114751766568),(319,792724804889280552),(320,1044931881714614312),(321,131957033336873),(322,8855306436429323575348),(323,981902929958609095),(324,540494084201701449),(326,307041168527758110209454997532),(328,103366374359080),(329,31434764827383183528214545),(331,122113314206249757130063927),(332,154485075001366),(333,7121298999747663880337),(337,9335137985918170759208),(339,106114751782952),(341,1819512527936544812),(342,116560447348790),(344,31132533327431984753090580),(345,1067480666646577192),(346,106114751537192),(347,3579091728799551922196),(348,6752301054681798467624),(349,515044718533180521813973803150),(350,1085491218207727668),(351,1062184593820073212896604266516),(354,959376132037197876),(355,25635987503),(356,132504104607784),(357,9335183005420361007156),(358,1139542655241158743),(359,175926222905385),(360,138548733771828),(361,8855405539812126695476),(363,824256050333138984),(365,16175145000),(368,15638011944),(369,123159531085980),(370,1139534415145738326),(376,1000349247404609903721594560550),(378,1441220604597739537),(379,1261030437598470149),(383,508963386902896662),(384,105015642783903),(385,299613529878641466431978577945),(387,132503030849576),(388,52896408282395678191190056),(389,1044959371517657128),(390,540494082053996599),(391,864775246732394560),(393,959370087005102132),(394,1085491768163991592),(395,14363033686),(396,67102135271649454511538321),(397,8560302678328783478967),(399,584377824173282956373300338808),(400,53330676473887),(401,8302039252440206442526),(403,4103505915361204206561449716473930502281576494),(404,1085495067840979108),(405,139103322161238),(406,812149117375392979105582989337),(407,4056838483733592295321003320901657),(408,2118819907804907691140859111506422713775783976),(409,12282388532),(410,12550823988),(411,12013690932),(412,9076622338665963839638),(414,968391028141760564),(415,279805581411868421654376161305),(416,1044931881580167208),(418,8560027915310200061991),(419,4575296993365510701100),(420,103366039732276),(421,124829523799403360160645223),(422,97867541938228),(423,846774597487591476),(424,103365100077108),(426,1022571721747150195295640870967),(427,2398355982998929981462),(430,4169401049958750601276),(431,67102762582562193206927510),(432,15033172053),(433,968382234062151812),(434,596749970605233053198351302801),(435,210021687107687),(436,106115691372596),(439,139104395731121),(440,13023869716791220813832),(441,1139542661415174172),(443,14228103252),(445,12819341489),(446,116558434082840),(447,67103315989388004120846486),(448,9076694401208206639236),(449,100615246479400),(450,132503634845841),(451,609136623999638260204197675048),(453,15976699884211450421301),(455,562985691509088278),(456,9335137985368415305780),(457,968384434159108228),(459,210013633650735),(463,4058752127206357917737),(464,1711436585461194781),(466,9445818463005751959728),(467,1720437186572705854),(468,42540285934638239735802494555430191254),(469,842263300809064500),(470,139100906020916),(471,9298244497766121152617),(472,81373725884456),(473,123709488275657),(474,1085453832127152168),(475,57733181580107307199561768),(476,70124560519167615516966952),(478,139100905906228),(479,139100905775156),(480,495212285887096527985060290580),(484,207265324343351),(486,122113314206249757130022941),(487,9445872513899807907892),(491,13909340484717529980969),(492,99135717629532080812924953),(493,11073388584),(495,558512880690389039),(496,139102583201894),(497,4169428084751660933151),(503,1720437186975457367),(504,1085497265722130472),(505,968391031631585332),(506,8892344071655152361618),(509,495228912380657396922425835560),(514,123709689602254),(516,104465886683271),(517,9445818456958974992544),(518,138546787024920),(520,508963389251969097),(523,13577884612119143186529),(524,77378373745322217782370461),(525,968374534258720808),(526,15034138720),(528,32039854985043498058162180),(529,13577312602188096708653),(530,8892375574859828232232),(532,8560194579840212541480),(533,8855337958877063618584),(538,103366643712052),(539,812186592599899355134134648836),(540,235851754315793),(545,70125519857959035557027892),(546,1062973770631782452),(548,954875284611965060),(550,123159530381408),(551,9334845229949743407156),(553,446487688287380552016400161017108548452393),(555,9076766462650870865972),(556,14942250052158476574726),(557,66527433597015),(558,122414069795498687861932036),(559,74357129229057803783757959),(560,18610672720312785016853357644136726537),(562,1080944184649654312),(563,67133275152251083079786674996017242141),(564,139102516789452),(566,67297846660913312805367847116700065798),(567,959379430773325848),(574,911158024905830687024360202281),(575,1139514613868953628),(576,72845713664078841734471825),(577,519969071015459071414569056472053036974111),(578,508960089576169534),(580,463924093235306558),(581,1945612220541706319),(584,56631359037513),(585,2150175600420029899663415984726036),(586,15053020595190753755202),(587,14295171144),(588,117106042347625),(589,4169428067157797150749),(590,51681409073207),(592,423374102792151069),(593,194069506760709),(594,7416298266895443984529),(595,4464621029774571528233),(596,10536927328),(597,139098757988405),(602,15385070990219155111948),(603,711634718332420151),(605,14362320982),(607,193520556646417),(608,954846144130785364),(609,983009018693486864887382687748),(610,74356870952119471688564856),(614,11806479192864413949969),(615,1612345848116158543),(623,1139533865389334624),(624,7637744768020833730696),(633,4169432582853663203336),(643,1157564208629350464),(644,2271892346101135253292025345753104),(645,2271892347914856037619194541916176),(655,905298849701363728),(661,103364361871412),(662,8855446084306689687696),(675,508963386433019926),(678,3800466176181140906009),(682,122060220711062),(689,1139533865390080096),(692,1013428127148482695),(708,138553499222172),(716,89464311009554755215458329),(726,1013432525396369528),(746,1049455825259896980),(755,131954818097257),(759,292764215100620817),(777,11990775497364351410180),(778,1107986123714625588),(782,210014103412795),(783,544992733879042103),(787,2150175607069490846926199471661060),(789,4575283464424686731308),(796,6510092319),(800,5645361291824506896504),(809,16040706222),(812,15829089898975860432962),(815,423386195674996755),(816,99136086636478846428848196),(848,53171269989667405922270528088012300317),(856,6653437518339196800118881595760708),(868,1751936540138848260),(869,1396146123605008409),(870,1769950938648330244),(871,1787965337157812228),(872,35738154885142),(873,46525130010744942251767835077227503641),(874,1823994134176776196),(875,3318039),(876,1842008532686258180),(877,72845455256526777952116878),(878,229253879201812),(880,31435871731111196889497625),(883,463906499774046249),(884,1769972931565568044),(885,391851652568784904),(887,49187358565168813515078392299078606852),(889,3547409),(890,14352044320389790793794),(891,732948758678933967724783665156),(892,1261054627659587589),(896,1153060608666992819),(899,3449113),(901,3514649),(902,3547417),(904,3350811),(909,154487893975120),(912,14647043593583743614985),(914,3350821),(917,60479649857598),(919,3547433),(920,3481897),(922,3547447),(923,812120101421570639296444309529),(924,14942340130748496445506),(925,1783483730447679532),(927,1819512527466643500),(930,10330505474288394600455),(931,14942245541958624911366),(933,3416373),(936,257513593355211053671976845329),(937,1585320401457242185),(943,100616454529047),(948,3547457),(949,3318085),(951,16913170517),(952,117661972242518),(955,113945427931266051492814896),(959,3481929),(960,2292184663154700393794776561139737),(963,7822243730107432730708),(964,14610298737421724516418),(965,7932964730244871258176),(971,2793793),(974,47833118277663),(975,436893145997950996),(976,53330005188633),(977,544992731194359816),(986,193520556695625),(987,3449191),(993,436884901539864605),(997,4464580462740624277521),(999,1441187617906696221),(1000,3481969),(1004,118211795427461),(1006,128461577598984191853649967),(1015,119860593524856),(1016,9298118361792853803060),(1017,4990005140187646527237742917918745),(1025,2398355975300804952081),(1031,824242854582845560),(1032,900803498021822473),(1037,1107989974219931700),(1042,508963939410231334),(1045,138552693170260),(1049,544975689837912084),(1056,66527433597008),(1060,64080484575676366804410393),(1061,1441214007528054801),(1063,103366375276596),(1080,206716306792489),(1083,1108009218089869462),(1090,7181353014),(1098,8322211925),(1103,900825486711398464),(1106,117108995416116),(1107,175926223011871),(1109,1612350795918532681),(1113,6003989429740413057247955105660964),(1117,1736829),(1118,111225344864155832655675433),(1119,544992733879058492),(1121,123709354000504),(1122,127557644099636),(1142,139101174472756),(1145,16107044949),(1146,7933045821429597528223),(1150,1139508573870653492),(1152,131955623403632),(1164,1585329197751713865),(1168,170427993694255),(1181,279807093712985176152765308945),(1183,4464575984432985858073),(1186,117109934825524),(1187,11843278096073809510436),(1188,122060220711091),(1190,16040706225),(1191,13577312605488242360365),(1193,99136086640987943144554504),(1195,382843353668198422),(1197,80273342496888),(1199,382843353668198408),(1213,1139543211977023664),(1220,1139511321576022068),(1235,959370085729984564),(1238,9076667379610442629270),(1244,959372834509135924),(1246,74356870952117272933744774),(1247,4169401032363879858193),(1248,67102504287595721525436558),(1249,103363288014900),(1251,210013029589023),(1252,3468379737509561810952),(1253,31133418915280303409061913),(1254,3383639),(1257,3383607),(1258,247718872306884616),(1260,279253415144636436),(1262,968387732626989209),(1263,3416445),(1264,1261055728110739476),(1265,210014305050686),(1266,1108003719927685270),(1268,959382182505422900),(1269,96721887637222117018624041),(1270,3383679),(1272,968358592548855860),(1274,206716307038281),(1278,11806479219254303727645),(1279,1067469668241768532),(1280,9297884160865784561694),(1283,968391031027605556),(1285,16912416853),(1287,725145517147291678),(1290,7382769758),(1291,508963389252026448),(1292,227056735281246),(1293,51681409089596),(1294,111225640025578959729721392),(1296,712789),(1297,3416405),(1298,14942159953224739758086),(1302,14462598659850004193286),(1303,3514721),(1306,53331683164191),(1309,900803496478842904),(1310,60477502111792),(1311,2398355982998460219409),(1312,508963387104223273),(1316,175926222970928),(1318,1153060604707446836),(1320,1013394038529761332),(1325,58488323989294119146916940051577356292),(1326,103364630306868),(1330,53331683106847),(1331,1139528367697559616),(1334,9076766473647195152519),(1335,3122248619648405979245350634697130091508588562),(1338,118211795386501),(1339,76166901860644766840438814),(1343,89464348038143194538647559),(1344,3383655),(1345,139104328728733),(1346,954829649040187476),(1347,139104328786126),(1348,508963387104280624),(1350,968358042658701342),(1352,262470492258846274375257702404),(1354,1153060609002537147),(1356,35738154885158),(1357,175926223011895),(1359,116561118437440),(1360,170428664832038),(1361,163281839251494),(1362,2629929),(1363,176475978784806),(1364,1044959372659728548),(1365,20771479616327491572077829284180713516),(1369,508963389050642505),(1370,175926222913567),(1371,3449161),(1372,1004420928699408543),(1373,3837359660480806305800),(1374,31435650401713008532832264),(1375,8301967182756440096913),(1376,139103322095700),(1377,51681207705638),(1382,3449129),(1383,3837359660480806289416),(1384,6936800013468721676340),(1387,1107986125392363572),(1388,549703412597448901392638066830),(1389,8855121781692070961176),(1391,106115556941876),(1393,436900845264027708),(1394,193521630584905),(1395,3514697),(1396,4169401049956065902600),(1399,106114818875444),(1401,117658348167263),(1402,124807187562548),(1403,99136086609449551411879944),(1405,66527634989129),(1407,9335016377178527531072),(1408,124805576818740),(1409,1139534964834541732),(1410,31435023117833409453539336),(1412,103908211351590),(1413,7896161272852541333529),(1415,436889297707237393),(1416,436893145997934600),(1418,53171412006152339592386521244270780445),(1419,2287643984011888607240),(1420,14647012062339038109700),(1422,1261038134985170951),(1423,9445872508951737106596),(1426,11437274089914821238809),(1430,1261048030589820950),(1431,23623114839),(1433,968361341596360756),(1436,53330676514847),(1437,1139516820878950452),(1438,1697913690676453449),(1439,3578997148810605830161),(1440,1139516820879081524),(1441,4868332964281059952614886513688712),(1442,17614096571487847502513097820594167829),(1443,1108007568553975958),(1445,1441187618913329169),(1446,1860043277463117897),(1447,13614165527149926465544),(1450,210012559908895),(1452,34154847844943360432480276),(1453,89464347903039054343880729),(1457,210014305050718),(1458,495453140528119846),(1459,869298640253255708),(1461,1139534963693428788),(1462,968374535333118072),(1466,62644859323837023775130256417501683720),(1467,123160269275294),(1471,1139528366354800704),(1474,1013410532143866004),(1475,13577312604388663361577),(1477,31435023117833409453522952),(1481,1139500876215558196),(1482,135800693096500),(1484,116009483796532),(1487,1612398074985766950),(1493,77380587593328783898443896),(1494,109959283810345),(1495,135802303840308),(1496,16913170553),(1497,1153060609606951100),(1499,131955623321684),(1501,2150098845719558013830939430526982),(1502,100615582687284),(1509,14228103288),(1515,515043811359123902082040602744),(1516,1135012671898640540),(1518,139098758209588),(1521,210013029621815),(1523,14906410425567597305916),(1524,111225344864159680141066285),(1525,1585329197751656521),(1526,210014774894654),(1527,71939277553794800009076881),(1531,954848893111279751),(1534,16912416821),(1535,139102583947384),(1536,71334962244954524694642740),(1539,138004548583588),(1541,13208377720715449131049),(1542,210013231210558),(1543,123314603042287727034376258),(1545,846758102799622196),(1547,193520556793887),(1548,1441214007528095785),(1553,54504919602747258523345471454717214724),(1554,869296994543140880),(1555,25703489630),(1556,6510305342),(1557,1396149973036507155),(1561,23623114843),(1562,4169401049957139685396),(1563,14905446628856040898589),(1567,1004420928095117432),(1568,74356870952119471957000312),(1572,62871559003799854209179781),(1573,193521630584909),(1574,12101951378659562012680),(1575,869283249304879120),(1576,139102583947366),(1580,9445602263833278414911),(1582,968361341193584760),(1588,9298127387684947132540),(1589,10331077467176272338964),(1594,7822320286348798533641),(1597,824242854582845526),(1598,72846562344937562421198993),(1599,99135754491495030974652441),(1600,210030344020047),(1601,175930249584699),(1603,1697919188838391863),(1605,45944641940083268456448024),(1606,23623114783),(1609,626461737411345919634829664281),(1610,131948912115776),(1611,544992731194376212),(1612,540494082053955625),(1615,7932955736241568268447),(1616,131406069620886),(1619,596759338747312894847092924556),(1622,76471568700152851159310493),(1624,14905446628855839596585),(1626,9445602263833748308143),(1627,238052656554043),(1628,31434469665959508711882760),(1629,1139543210366369956),(1630,968389382095954055),(1632,10921224649951181832200),(1634,76473450376142458177880116),(1636,2398355985746165399560),(1637,139102046625912),(1638,7933018794881413316728),(1640,292768064666525718),(1644,77380144655278989489987729),(1646,122060219670551),(1648,1085487370991116408),(1649,436879402975092761),(1650,111225344864159680946511889),(1651,6510329918),(1653,2398355975300804935697),(1656,170428664832022),(1658,3837386676580274069545),(1659,14942340134597927993410),(1660,14610298741271156064322),(1663,8855446076609772716231),(1678,495449289687171103),(1681,4169432591648816554025),(1685,1445715960505622566),(1686,14966177889),(1691,1396151622303997977),(1695,7674638256168252850309),(1697,1585320401457192977),(1698,1585320401457225745),(1699,175926223003677),(1700,67704310478912213662228521),(1701,1157564208629153856),(1705,13023910283277224443984),(1712,544997683829129289),(1714,544997681681367081),(1717,7933059328379182063750),(1720,4169459613798484279344),(1725,89464347903048400192700433),(1726,56631359103049),(1729,9076811512392852299977),(1734,124828343131201107447701574),(1737,1080929885629112361),(1744,1441187618577842207),(1745,1531270607113789465),(1746,262470492037476332793527459884),(1747,436896996973273113),(1748,1139543212044132516),(1752,206716307120201),(1753,10201243672),(1756,131949516365897),(1760,1441187619047546897),(1761,1720437186975244343),(1762,1108007568553951367),(1763,1108007568822427783),(1766,111225344864159681416273961),(1767,1139543212446990500),(1768,1002816059063748984961352482820),(1769,1261048029516054545),(1773,1720428389808480311),(1775,210014103412791),(1776,170434436251703),(1777,14362001493),(1779,118211795820692),(1780,423386198627786759),(1792,4169432588350818664456),(1796,108210962388052655999623236),(1799,47833118138393),(1800,122060220457095),(1801,122060220211335),(1805,479170744036687511012086748975743252226077),(1806,463910897484767239),(1812,122113314174702019078856733),(1813,122060220588179),(1819,108202919607636518232317959),(1820,1135017065582633065),(1821,13503521126143398363185),(1823,114912388505734),(1824,22065294554938933353062420),(1826,14905446628856175190060),(1829,1139527817135456284),(1832,62569327548896197049720968),(1833,31435871632023758280400904),(1837,227056735281214),(1838,207265525981278),(1840,89464975227449398050234376),(1841,1540287703517159497),(1845,900819989153259574),(1846,193520556679241),(1847,954875284611965077),(1848,1135039055815188585),(1852,4464580496828169379881),(1856,1860043277261791305),(1857,1445712111543705673),(1858,66528037576777),(1861,1697913688730034217),(1862,2535563670948496279326200072478766),(1864,89464347903039054343864345),(1865,210013633912911),(1871,111225344864159681416372293),(1872,9298239987019668201577),(1874,824246153117728888),(1875,59243416400319521383055493),(1882,176479200403518),(1883,62644859306504348157110138259374415897),(1895,210014103363639),(1896,1157557610485874752),(1897,702645112807268373),(1902,247718871904206868),(1904,752181411314696312),(1906,138553499181212),(1909,132504910110884),(1918,135805256892580),(1921,193521630584849),(1923,999917328803684502),(1924,14228652096),(1925,1044947826982289544),(1926,12885598272),(1928,900799098364567561),(1933,99135754568056224505733137),(1939,53332152868889),(1941,835669),(1944,508963389251911742),(1945,680096875415805972),(1946,139096341921879),(1948,8855337975369738035254),(1950,508963387104165919),(1951,3800421132487614603289),(1956,4103505915361204218941152340773624211686391849),(1963,1261048029516038161),(1964,544997683828957215),(1965,1261089810957910024),(1971,544997684298915913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612671 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18fc1278b4f1179 0x2794543411b8c0a 0x277454342338a5e 0xeec2a8835e8777) (w 0x268c31f839f078e 0x18140b281fd0466 0x2544bf896f1366 0x26644b784ff096e)) (q (w 0xbc6b541fd9366 0x2544bf81fd123a 0x7f608f81ee805f 0x24d4003869b005d) (w 0x10ec785400797fa 0x1e0858006805f 0x24741a587a70b91 0x1f0c44581650936))) (q (q (w 0x56c4d184ff012a 0x26cc4b7800710ce 0xb8401740079332 0x1c01f8224805f) (w 0xad413f4007812a 0x1a6404f89b68217 0x19d2003c007056b 0xe946508555045a)) (q (w 0x1f641b7862d014e 0x141c2b7857f0fde 0x2544bf8935000e 0x373a1a5c69b17fa) (w 0xd0c2c8822b01ea 0x2a6c3b1874b0942 0x44400240f5872a 0xb6c07a40058202)))) (q (q (q (w 0x1d8412a89d3000a 0x1f0c1e88a9b1532 0x2540c089590a86 0x1b9c4338395000e) (w 0x219c1ca8699136e 0x2662002c34b044a 0x164d18005056a 0x14bc4f280b117f9)) (q (w 0x2546b5869d02d6 0x161128005123a 0x8940028039000d 0x1dc17e811a800b) (w 0x2ff42558004800f 0x30346a28482800b 0x1d9c32489ed145e 0xbe46e08d1d0ec2))) (q (q (w 0x1cfa04ac3d50b46 0x92c5a740b19d9e 0x7f207ac10905d6 0xb1c139410182ee) (w 0x5d411941098496 0x7f611382168223 0x2792112c5af0809 0x67210bc21702d2)) (q (w 0x18fc54089ed06ce 0xa041328340833b 0x36c18e83188467 0x2bc6c640db8b6a) (w 0x2be228863f1502 0x268a125ca2112fd 0x144c681390392 0x1ee03d8bfe8393))))) (q (q (q (q (w 0x144db849717fd 0x26cc4db89350392 0x22ac1c587bc8393 0x724002898d1356) (w 0x25bc55985a70e72 0x144c689a31366 0x19820e4c9591356 0x2a0457387cd1d3e)) (q (w 0x7242f584f90f76 0x2ffc24c84510c7e 0x26cc4db89a312de 0x1ea0e4c005131a) (w 0x1ee4db81c9000a 0x1ec2d28ab3092d 0x26cc4db8bff1346 0x1ee34c8005131a))) (q (q (w 0x25ba0e4c24b1319 0x2664002898d1afa 0x1a644db809f1346 0x3361f680cc813f) (w 0x27c03d803917fd 0x1b52002cbfd000a 0xa244d9406b80d6 0x11442ff8abc80f7)) (q (w 0x9560e381a8813f 0x9962cd8e8307f9 0x27e03b8501013d 0x2662045c08b0c81) (w 0x21441642b58af2 0x27b41aa89e285d7 0x3d245c343198c7e 0xd0e17d863f07de)))) (q (q (q (w 0x6862b781a10019 0x1d921a5c5110019 0x329c338435584ea 0xa3c18e8631015a) (w 0x9400b8562815b 0xd7e01c8834804b 0xd9e1a98001057d 0x1c3a002c6950009)) (q (w 0xa845f4438b9632 0x1bc01489528543 0x350c2c88b7480df 0x181c75b8d60872b) (w 0x1de21cfc4ff10e2 0x269200fc6b1003e 0x2449743bb87c2 0x185c44289af1bbe))) (q (q (w 0xb961728928878b 0x3ce3ed89ed01e5 0x263a00bc0171301 0x184c21b42e585ca) (w 0x2442341838306 0x14041ca40118022 0x62c0248478872b 0x28bc03a83948093)) (q (w 0xb6c58f40758fca 0x305c7368482872b 0x10da1f0ce930b46 0x1dac36a872108aa) (w 0x2b9c2fd873f0e76 0x247a1f2c9f50fca 0x16c4080420b8416 0x33dc3a9873887cf)))))) (q (q (q (q (q (w 0x26b21f5ce6d1866 0xcee34e81710676 0x21821f6c57f08d1 0x10c3d143ef8952) (w 0x1a7c3f3870d030e 0xb9617289828087 0x25da1ffc01712e9 0x10164b383bb1bce)) (q (w 0x259c1dd83b312ed 0x103e1808c9e880f 0x24321a5c51d0695 0x221220fc925007a) (w 0xa1c47a44278312 0x373c7758689001a 0x6260c489868867 0x4e492801312c9))) (q (q (w 0x5a1e2c3c51325 0x137c172869301ee 0x192c1ef86b285cb 0x10c0a0806a87bf) (w 0x2582035c187031a 0x3844b1443b8aee 0xebe1d78e7081c3 0x312400180830099)) (q (w 0x20e1a581f1009b 0x4f2026c34b0099 0x253209ec1770d3a 0xcac4c7431b8636) (w 0x17946ef432b883a 0x243c4f58926887f 0x11d601f887a88d3 0xf6c16d8b011b9d)))) (q (q (q (w 0x39e44304479800a 0x2b0a23dcbad10a2 0x112c4ee84750b46 0x10141e8824f19ea) (w 0xfb40958539010a 0x1a82042c00505a2 0x30cc202c3eb186e 0x27b451782cf01c6)) (q (w 0x1f6c3f284f70ed2 0x21434f88410fce 0x150c0c081cd08f6 0xb441f684c90b06) (w 0x2b62042c005175a 0x2ae40fd80c506ca 0x202c54688750a2e 0x2b9c5178f1b191a))) (q (q (w 0x214492869f0fca 0x3c0958479175a 0x160c19e83f3007e 0x281c21682d107da) (w 0x2e5410b4475800a 0x14bc09583db0762 0x244a10bc005067a 0x11d45d6892b1a92)) (q (w 0xfb410b8577007e 0xec6002800f05a2 0xf5e31f83d70d3d 0x2144838933125a) (w 0x216002800f175a 0x265c4c8863f04f5 0xec4042892b1226 0x85c2bb803f001e))))) (q (q (q (q (w 0x21600282d107da 0x1a740b5c16b0c29 0x216002812b010a 0x19cc17389471b41) (w 0x8ac2ea881d0a2e 0xe641c6834f012a 0x93c4d58a990712 0x256002896f0bfe)) (q (w 0xd5c729806902ad 0x1b5c2ea867305ce 0x93c1c48c37069e 0x2a6400283d10bfe) (w 0x39c0d681bb0586 0x33341138e3f12b6 0x150c0e680951116 0x25bc12789ab0a5e))) (q (q (w 0x1a0447e89351346 0x29c48e89e51942 0x4ac0c0862d10ce 0x160c1f9803f001e) (w 0x14bc19e83ed042e 0x29044d94069800a 0x3c49a891d00d2 0x268c10b85771332)) (q (w 0x279434e800507da 0xcf41f68085014e 0x1a600282d10a5e 0x70a042c6071cf1) (w 0x1403482d101ee 0x55e2bb8998812b 0x11e44b789b30512 0x6b6002803f0256)))) (q (q (q (w 0x6b401f811512dd 0x1cb4031819e822b 0x222c0fd8e810322 0x2ef4407826507aa) (w 0x268c04f881d0bfe 0xe2404fc0050b36 0x25bc08a891d0626 0x140d6803f0256)) (q (w 0x15dc20e4115931a 0x1a404a8935022a 0x1a6002800f05a2 0x21a448f8e710605) (w 0x379c0f28131197a 0x26bc03488470072 0x256002898f0a5e 0x118476785e91899))) (q (q (w 0xb1c1468aa1062a 0x29240c98c2b0d16 0x1cd44f68ae7069e 0x1f6c3f283890ed2) (w 0x27d418188bf0fce 0x211c4d7895d0bf6 0x195404a897100d2 0x45600283db07a2)) (q (w 0xc0c08a813110d1 0x1a44238e39134a 0x4560028095135e 0xd4411585991349) (w 0x22fc3f383890e5e 0x20cc303887101f6 0x1a442383d1022a 0x456002809512e2))))))) (q (q (q (q (q (q (w 0x5dc24080db01c9 0x56439186ee81b7 0x21a417b87cf07d6 0x207c0c580e901b6) (w 0x1c343978a2f01de 0x1f9405c80750ed2 0x1a7c03c88330fce 0x1a7471c89a50472)) (q (w 0x26bc4ae8115123e 0x14bc034884707ee 0x1404a8971131e 0xf444f1822e81cb) (w 0x247c34e8238822b 0x1ddc4f682fb022a 0x1a7c27f8d610fb6 0x25c40728ea1136a))) (q (q (w 0xfdc4d7898f012a 0x2560028069108e 0x25c44fa8b4d0fb5 0x26d2072c5430776) (w 0xebc01c869f1cba 0x150c2cd83bb01ca 0x30ac5374095812a 0x1c34524892106b6)) (q (w 0x22fc3f387690e6a 0xf92072c3d10d3e 0xe3417b883301fa 0x64c4d28239058e) (w 0x1a741ea8ab5114e 0x29dc3b4870d13da 0x3943f387db123e 0x21a44b883af0d3e)))) (q (q (q (w 0x14e44c785790766 0x1a44d7895d108e 0x1404a899b07ee 0x25c449f83ba812b) (w 0x211c04a85430072 0xf2434f419180d2 0xeec2fa81938c7e 0x2542a18191136a)) (q (w 0x325c12e875e8323 0xe2407d87f107fa 0x1f9c3b482910706 0x64410583af0d3e) (w 0x1a442380950a86 0x9c0c14191800a 0xf6441984510316 0x2b9c3f3870d00f2))) (q (q (w 0xd0a0c1c69f0fca 0x18fc1548663099e 0x26d460c82fb170e 0x6440c189710072) (w 0x1da454089ed0fa2 0x1a7c3f387db0fc6 0x2542a183bb075e 0x257403488470a72)) (q (w 0x1fc40548002812b 0x2314140834100a2 0x141ed82db0592 0x37145368b7680a3) (w 0x7941708ee51dfa 0xf6c29783b3087a 0x5cc19340a9800a 0x28bc27f8c331896))))) (q (q (q (q (w 0x18fc3f187d10fca 0x51c3f88c128323 0x140c1bf881f02ea 0xa744a781c709de) (w 0x51e00285b112e2 0x3cc0a3846d0e7d 0x22340c8899b1402 0x18fc10e8e371d9e)) (q (w 0x21a44d7895d108e 0x2a043f3870d075e 0x1f8c3e887db13da 0x26e405489711b62) (w 0x1444da898f07b6 0x140348095126e 0x1a7411d829080a3 0x24dc4d28051123e))) (q (q (w 0x146002898f012a 0xd3c34080750191 0x40c4348b670262 0x14bc49b89af12ba) (w 0x27b4084824f0e6a 0x166414f822b0fb6 0x1f9c39780791cc2 0x812054c00510e2)) (q (w 0x2234054899b1da2 0x195449b824f0d96 0x269443887e70e6a 0x211c01c8971075e) (w 0x144034898f012a 0x26d430183d68153 0x14602880a9134a 0xccc133894518d1)))) (q (q (q (w 0x263c028891f0d3a 0x1460028095126e 0x25449b85430069 0x123201ac00500a2) (w 0x79417084630112 0x1002028c005087a 0xf441f58a9b08ce 0x13e35e804e812b)) (q (w 0x2a045178095105e 0x1f6c3f288210ed2 0x20f434f85830fce 0xf6c2bb883b1476) (w 0x14441a883f039a 0x2a600280f71072 0x1edc1ad8cdd0bd5 0x3263fd87f50e6a))) (q (q (w 0x36c44178c871079 0xfac39f40f39086 0x18fc0b98ecf129e 0x1f9451787db13da) (w 0x51e27f87e30fa2 0x3cc008883b107a 0x2a4421842b1b62 0x14441a883f039a)) (q (w 0x1a401a80f71072 0x106c09483828023 0x1a441c8011105a 0x46002803501ee) (w 0x2a6002853f069d 0x274c4f6843f06b1 0xe24079ca9b0ec2 0x4a61e883030152)))))) (q (q (q (q (q (w 0x2164094804f1249 0xfc44b3868b0b06 0x18b416d8dcf031e 0x441ed85390aee) (w 0x140288969006a 0x179c0c989668253 0xa0b9c05112da 0xd4443d81330222)) (q (w 0x23b43d089a7175e 0x4a40b989250026 0x14400883db006a 0x11c12b4111800a) (w 0x28bc1f583590e52 0x17ec57d89d30e0e 0x1d843b2876702fe 0x41e883fd117e))) (q (q (w 0x1c8421b412986a6 0x1bd43c4844b0eda 0x39b408280fd0aba 0x2ae43c58e091866) (w 0x2a045738a2f06ce 0x1e843ed87e510ea 0x227c496892b0d3e 0x14e4094847f125e)) (q (w 0xd4c00080510a5e 0x111c216867d0aee 0x23b40eb82c30712 0xb6c6e7868b0152) (w 0x141ed862d07e2 0x160c08a88648253 0x1a7c3ed89ed01c6 0x160c42f411581ee)))) (q (q (q (w 0x2194643886082e7 0x39408a81730af2 0x1a7c3ed89ed01c6 0x36e41a9800101ee) (w 0x4408880350252 0x167c548801e82ff 0x30cc6b0810501fa 0x214c6258367028e)) (q (w 0x14e449984ff0b06 0x2b9c1a9800101ee 0x7e34f87e5145e 0x23b41a880fb06cd) (w 0xf6c20b801f028f 0x1f8c3e887e500a2 0x7e0028db90d3e 0x37120c8c2a70375))) (q (q (w 0x18fc10e8881017e 0x2ebc4cb852f1322 0x4cc0018af51606 0xf6c47689a706a2) (w 0x7c2bb892b000a 0x4408880350252 0xd8c56b401f82fe 0x20404940bf800a)) (q (w 0x206002830704b6 0x1c840d3801d0091 0x30cc24a87890e22 0x2e445f83cb1cda) (w 0x28bc57387e70e1a 0xc07389070fca 0x2a045738e090102 0x1d43ed87e51012))))) (q (q (q (q (w 0x21444898e6b13ea 0x2fc000890d122a 0x2a41c488ed03ae 0x1a2c21684470b06) (w 0xb6c6e783f10cfa 0xf6c07b85770c5a 0x7600280510a5e 0xe0c4a281210005)) (q (w 0x12600283330836 0xbbc1f58c3717cd 0x171c2c1877710a2 0x1da448d800109fe) (w 0x24e3f28a2f0fce 0x36c404985771225 0x33fc2ae40939236 0x119409d80dd0b22))) (q (q (w 0xc10080bd1ac2 0x4cc4398809192e 0x3d64581807501f6 0x160c57a8baf06a2) (w 0x15dc4768913134e 0x3ce46d88093120e 0x74024890d1236 0x14bc028801f084e)) (q (w 0x1400883db006a 0x6241818114803b 0x7e07b898b0bea 0x7c57f88ed15e9) (w 0x261455485771306 0x14e4070803905c2 0x3dc00e801107b6 0x2dfa00fc005006a)))) (q (q (q (w 0x1da45408a2f012a 0x1f9c3ed87e511da 0x17ec4fa80a910ba 0xfc41dd868b0b06) (w 0x18b416d8dcf1306 0x25040c483db0aee 0x7c01a80f7003a 0x160c0ec4095800a)) (q (w 0x262c300894101ca 0x51c17240bf81ee 0x36c43f280bf15fe 0x14e400f80951316) (w 0x441ed803501ee 0x7e002801d0312 0x10f41708efd070d 0x14148833307b6))) (q (q (w 0x22fc3af8c96812b 0x25407085fb017f 0xe240eb80fb04b2 0xa441c183bb15fe) (w 0x7400f820b1682 0xd429c83db0022 0x168c0d14011800a 0x208c282863f07ba)) (q (w 0x89c56d87fd107a 0x20ec1f681a10c06 0xecc21e81e51086 0x1a441a835f08de) (w 0x392a00ec005006a 0x157200fc9690606 0xe942db845f02de 0x19ec34183ed03c2)))))))) (q (q (q (q (q (q (q (w 0x249435e836f079e 0x1e8443d8bad003e 0x15dc3168039031e 0x256002852f0a72) (w 0x684113821f0ffd 0x10f40f280fb07da 0x3760028de70afe 0x1cd43868d37003e)) (q (w 0x268200fc69f0fce 0x61a088c6030bfa 0x379c06e80fb028a 0x151c3138a1881bb) (w 0x259c08ac3530002 0x160c42c8c4b05ee 0x25a43f28a2f0fb6 0x1a7c3f3870d01ba))) (q (q (w 0x44400f8c950222 0x1f2c40b401f812a 0x10f40f280fb0342 0x141d98de70afe) (w 0x1a7c643840681bb 0x3744b689650026 0x7404a8111003e 0x4e00880350a72)) (q (w 0x20d41758cbd03c9 0x202200ec0050a5e 0x68406e891b137e 0x79408880fb197a) (w 0xe46f3857f087a 0x23d200fc0050a5e 0x103c12383ed173e 0x2a04199852f11fa)))) (q (q (q (w 0x145d6869f0fb6 0xc11383ec812b 0x37600281210266 0x107c05c80ef012a) (w 0x24344b389650caa 0x2eb429c843b0d3e 0x4c034801d003e 0x44600280350022)) (q (w 0x2e1c27d82a10c55 0x18746e682cf1aca 0x27b43f3876905f6 0x1a7c3f187d10fb6) (w 0x4cc09741298c7e 0x4a44928b3b028f 0x2eb44b3811112da 0x7c21d890d12ca))) (q (q (w 0x1a429c8013003a 0x4e0028011006a 0x9c40e38cd91021 0x3004411822b047e) (w 0x2ecc3808683191a 0x21441786bd11da 0x11ac316883d049e 0x1f9451787e70e5e)) (q (w 0x7600286070d3e 0x1f6c5408c0b1079 0x181c00e88430d3e 0xdbc4768414803b) (w 0x14416824d0d7a 0xfac3e781d0803f 0x208c04a81311042 0x7c41780b9059e))))) (q (q (q (q (w 0x1da441f81cd08d6 0x1a7c3f28a2f0fce 0x74416883d0c0e 0x51c645401f800a) (w 0x7c421847d105e 0x1f4400e882d107a 0x181c01a869f0fc6 0x1403480110026)) (q (w 0x742bb883a803b 0x218200ec03500d2 0x40c2c18045049e 0x3dc0718833165a) (w 0x1cbc386846b03d2 0x1a7c3ed89ed0fce 0x214a00fc0050c0e 0x21649785830206))) (q (q (w 0x16644ce810310c1 0x1c043418c010456 0x1af447685831766 0x11ac0f4801f010a) (w 0x181c34f87e70e5e 0x2cb200fc0050c5a 0x11ac0f48833008a 0x1a7c3f3872f0e1a)) (q (w 0x3ba042c0050c0e 0x3ec01a846b012a 0x44009801d1066 0xaac45f40ef800a) (w 0x7a41f587cf186e 0xb3c3f28a2f08d6 0x181c34f87e70ed2 0x5be2c188508223)))) (q (q (q (w 0x3bc0bfc58310c1 0x1a7c05c811102de 0x7400f84270c0e 0x3be01a80110026) (w 0x2520b7c60704f1 0x5bc43a883301f6 0x7c2358907125a 0x19d428b8808812b)) (q (w 0x8fc0dd864f196a 0x1a0c1f680751802 0x2a545d987010cf6 0x14bc35e836f11da) (w 0x25203ac0050c5a 0x1a7c00f807501de 0x4c0088607003a 0x12cc08a401f806a))) (q (q (w 0x18fc4a9806f016a 0x1e42cc858310ca 0x1f94573872f0fb6 0x1f4420b81030fce) (w 0x7a4303869f0fc6 0x7a4081817f08d6 0x1f8c3e8846b082e 0xdca037c6070d3e)) (q (w 0x24c088869d073e 0x1f4423584170a5e 0x1bc303869f0fc6 0x241c34e839e80eb) (w 0x99a049c52f1266 0x1442882230d3a 0x246c7ac8158812b 0x3a437b8b3b008e)))))) (q (q (q (q (q (w 0x20cc596872301f6 0x160c04a82f707d6 0x1bc03a809311da 0x7a403c80f70a72) (w 0x28bc3f3872f0e1a 0x1f4423584170fca 0x14303869f0fc6 0x4c00e8035003e)) (q (w 0x3940b9401f8022 0x11e23581e90c0e 0x2ecc38086831801 0x11c4958d4b11da) (w 0x1f9c39785990456 0x1431686070d3e 0x1f3c6a383e480df 0x3a42c1885f05ee))) (q (q (w 0x1e429c88330316 0x1c343b4846b03d2 0x2644303869f0fce 0xda420a40758aee) (w 0x352c049c36f11da 0x1bc48980751256 0xf142bb899107be 0x1a7c3ed89ed003e)) (q (w 0x440098607003a 0x1be002803501ee 0x15e44328e5b07dd 0x7a41e880e5008e) (w 0x1f6c4f683c508d6 0x11e07b86070d3e 0xf5a03ac5771255 0x244cb89910c0e)))) (q (q (q (w 0x7401a804700ea 0x1bc00f80110026 0x2562bb8172808f 0x3a41f2838d1831) (w 0xb3c17b8991132e 0x1f3c2bb88330316 0x11ac0f480790a72 0x1a7c3f3870d0ed2)) (q (w 0x1d604a80750c0e 0x14489814703b9 0xf1402380750aee 0x1a7c3ed89ed003e) (w 0x440098607003a 0x4e037803501ee 0x40c00ec58310b9 0x7e07b89411072))) (q (q (w 0x7607b81110039 0x7457f86bd0125 0x624008801f0416 0xe401a853901c2) (w 0x7600280690026 0x312c17b81150775 0x1c340c4858310ba 0x1f9451787db0fce)) (q (w 0x744c586030d3e 0x3dc00988390022 0x2bca00fc069006a 0x2d8c02b85911382) (w 0x20540c3813b0196 0x3ec09081530006 0x2cec1b4822b0486 0xeec0948aff1682))))) (q (q (q (q (w 0x1f9c397870d0a72 0x180c34f87db13da 0x20e4008801d1316 0x1a401a80f70026) (w 0x7c1054011800a 0x4c07880130022 0x140274011806a 0x7600889b68027)) (q (w 0x7e00880691089 0x303473684c30f11 0x4144f68707145e 0x1d843b2876701fa) (w 0x219c1c483fd0926 0x1a2c24485830152 0xb6c1f88dcf1346 0x24d44d983d10c5a))) (q (q (w 0x12400083db1356 0x2474002805112de 0xe241ae40358092 0x11e0998a748073) (w 0x1c043108d5315c9 0x37400284ff069e 0x268c0ad863f0072 0x13fc1e88a351116)) (q (w 0xd432a85bd0d8e 0x1444b7891d126a 0x741ed8049003e 0x222a01ac0050022) (w 0x24744d183e301ba 0x4c4d984ff0092 0x23b41a8805112de 0x4401a800507b6)))) (q (q (q (w 0x740088157003a 0xac45dd8a988027 0x394c17483510456 0x93c58b81490bfe) (w 0x374002807907a2 0x2a6c5528044806b 0x219c01a83890926 0x275458b85831116)) (q (w 0x25644d5824f07a2 0x17fc00f893500f2 0x1744b7801d1346 0xd600280130022) (w 0x2eea01cc5830039 0x30415b864b0286 0x168c1ea872b15c6 0x1e44ac89ab1116))) (q (q (w 0x25bc00f89350026 0xe443389a300ba 0x37a027c0050022 0x294130821b0622) (w 0x117c080811f1c7e 0xfb461f80b311ea 0x13c20783010afe 0xd3c47e824316da)) (q (w 0x174009852f00d2 0xccc34e801d0b7a 0xe40088035123a 0x39b4202404f800a) (w 0x1ecc24581091866 0x1c344f687310ece 0x17fc38187090e16 0x1aa41d288f480af))))))) (q (q (q (q (q (q (w 0x222c20782d507da 0x13c1c481d71672 0x15c0c680fb11fa 0x2474199803910ce) (w 0x14bc31689a3006a 0x1e44ac89ab003a 0x25bc00f89350026 0x7e002801100ba)) (q (w 0xbec01ac63f1ae1 0x24d44d184ff0c0a 0x1402e896f1366 0x7e0098011003e) (w 0xe61e8833f1345 0x74008801f02ad 0x157462e888a803f 0x19d4127822d13aa))) (q (q (w 0x6ec65a864f123a 0xe940f08c01047e 0x268c1f6867b0d06 0xdbc54a83cf0e02) (w 0xfdc297862d0a0e 0x1744b7807911da 0x27b4058404f800a 0x1664158872d144a)) (q (w 0x5d461f855c80df 0x1a0434582771606 0x2ba203ac0050a5e 0x269c03a834f01f6) (w 0x112c22a806f0456 0xf8c17987811116 0x26ac476811b049e 0x3d431f828312b2)))) (q (q (q (w 0x219c03c860509fe 0x13c4d989a30b06 0x1744b781391332 0x4c00f8069108a) (w 0x1be0028011003a 0x145a08243025d 0x1d4037891c80eb 0x4c0348845009e)) (q (w 0x4e008801d003e 0x48418383b912b5 0xb6c4a281d7075a 0x26cc19982910706) (w 0x25bc2a68411123a 0x268c00283db00ba 0x2634034884502ae 0x24d400889b70026))) (q (q (w 0xaac50d401d8022 0xb3c0c6816d1776 0x1ecc3b4870d0f9e 0x166c6f4865f0b86) (w 0x219c03c89591356 0x1402e896f0b06 0x4c4c68069108a 0x740088935136e)) (q (w 0x7600889b702ae 0x3ec27f871b13c1 0xa441a889b3123a 0x1744b783db0546) (w 0x1409c899911da 0xadc07d85d4803f 0x1a0c342859b1802 0xdbc1e7870104a6))))) (q (q (q (q (w 0x1744b7862d0a0e 0x4e44cc88ed07ee 0x266400f807b000a 0x25bc4c6801d0272) (w 0x1a442289b700ba 0x4600280130022 0x4e00283ad1529 0x3400185611b8d)) (q (w 0x85c19e8b9502ce 0x70c41c400d8256 0xf6c006401d800a 0x3600283f3000a) (w 0x8cc1a0821507f5 0x1b0420588c50502 0x1441ed82db0592 0x97a00fc005001a))) (q (q (w 0x36008801d001a 0x24d2027c59b0939 0xe2402780518d22 0xf6c008812b06a2) (w 0x34008825f000a 0x9fc02d8196809f 0x111c157800300fe 0x59c4f483350786)) (q (w 0xd445cc834d0af2 0xf6c00886a50256 0xeac0dd405b800a 0x107402d825e80d3) (w 0x342a18011009e 0x13e57a85da801b 0x3402dc00f04bd 0x1b9a006c0050022)))) (q (q (q (w 0x2794340834f0712 0x14297812b01ae 0x1d61ce86e680df 0x175c337822d1e0d) (w 0x219c06b806f0baa 0x17fc5b2863d00ea 0x25bc05389a3049e 0x281c1e8803f0256)) (q (w 0x14008852f067a 0x42037c0110d22 0x348c4d1407b8d22 0x1ec4b789b30c0a) (w 0x3425d803f00de 0x4435285bd0d8a 0x219a01fc01100a2 0x1be4d1857900ea))) (q (q (w 0x3400886911332 0xfe0088051007e 0x1442cd8c271bb5 0x1bc00840518022) (w 0x146028805500f6 0xfc028807b1269 0x16c008825f001a 0x73a006c0050022)) (q (w 0x38445d7827f054e 0xfe0028dc51c26 0xc223808d1d4d 0x7d405681bb0102) (w 0xf6c0988b330756 0x26e2028c00505b6 0xb145ca4055800a 0x16e0028b470aaa)))))) (q (q (q (q (q (w 0x2b3a023c005008d 0x14047ab8117004e 0x222c028881d1e22 0xd4c0008539028a) (w 0x268c4b78e1d10ce 0x14006807b00ba 0x1fec1f0888a80df 0x1cd41cd8051145e)) (q (w 0x33c46688f110eae 0x4037818b071e 0x1744b789ab06a6 0xf4400680111346) (w 0x1be002807b10ce 0x30341fe8e6d1d19 0x1d9c3d987dd0103 0x1c344e98a8113da))) (q (q (w 0x1bc38187090e16 0xf444d583530002 0x444b789a30922 0x1be002807b00ba) (w 0x8c17686e91459 0x1bcc5248c8305ea 0x178c6ef40238ed2 0x8c3c187fb08ee)) (q (w 0x14047ab8117004e 0x222c028881d1e22 0x429c81450292 0x268c24889ab06a6) (w 0x174006801112de 0x14037807b10ce 0x11cc02884b68047 0x174006896f1e22)))) (q (q (q (w 0x62a028c00500f6 0x1bc028800d0046 0x202011c07b10ce 0x27b43b387b3072e) (w 0x1244381870b0e1a 0x124c08281d480a3 0x1b140288023073a 0x435283f707a2)) (q (w 0x344b789ab06a6 0x266400889a300ba 0x282011c00500f6 0xb7462e8c3f1382) (w 0x6dc14a83e90016 0x8cc14088c50682 0xd4c01189350592 0x17400689990302))) (q (q (w 0xf6c16d832900f6 0x2e03d89b3000a 0x16543fd8cb700e1 0x2a2450b89e30c46) (w 0x26ac0ad89a302fa 0x41e884ff090a 0x25bc005801106a6 0x1403d899900ba)) (q (w 0x19742ca8aaa8047 0x18fc50b8e9313c6 0x1f441d083530002 0x1e9c3d689df13da) (w 0x56c4d185c90f52 0x8c49a805510ce 0x444cc800b09fe 0x1744b789ab07b6))))) (q (q (q (q (w 0x1a9a005c00500f6 0x2d1c33e85db0c42 0x277c36880110276 0x6fc1e883fd0ec6) (w 0xe741ed82db0652 0x441a9801f126a 0x26cc005857910ce 0x7e002807b131a)) (q (w 0x219c008839d0619 0x1ec4c6800b0af2 0xfc02d4023803e 0x4ec0a2888b0b62) (w 0x31741bf403f8a5e 0xf744458a0f0b62 0xbfc02ac5bd078e 0x8c49a89a3007e))) (q (q (w 0x26340058047003e 0x1ec02e83db001a 0x14452400b800a 0xd047708280803f) (w 0x7c16d82c9118a 0x32011c00507b6 0x1744b7800b018e 0xfe002807b1346)) (q (w 0x62c19680630215 0x91c18c87030ef6 0x56c4d184510dc2 0x8c4d9814d12de) (w 0x174005803f126a 0x1400683db00f6 0x2d1c43b82248017 0x63455180448047)))) (q (q (q (w 0x93c2ff8051162e 0xf4403c83530002 0x26ac00889a3000a 0x1742bc899912de) (w 0x14006800b00f6 0xc942c081d2807f 0x2b9c0018f1b103a 0x45c399801b004e)) (q (w 0xd4c0008539008a 0x17fc12785791332 0x52443385711666 0x30cc6d2401b800a) (w 0x9cc7368359053e 0x1c344e987310f66 0xac40c687030e12 0x1e41a980010922))) (q (q (w 0x26ac00d85ff049e 0x26641278ce31116 0xa6200dc8670af2 0x317412a4051849e) (w 0x31428b86db1a7e 0xc942c080d7187e 0x6c0288dd3103a 0x2664671888b03ee)) (q (w 0x268c12788670af2 0x25bc005803f126a 0x1ec02e800d10ce 0xe4006401b800a) (w 0x25bc00d89b30016 0xe6002807b00ba 0xb9c6278c5916c9 0x2994003863f0d86))))))))) (q (q (q (q (q (q (q (w 0x181403c86a50236 0x141278adf09fe 0x26644b7800b0022 0x26cc02e800d0af2) (w 0x219c01c89350036 0x1ec4d1800500f6 0x2c6432c8732800f 0x40c682f7008a)) (q (w 0x17fc127807906a6 0x1d24182401b800a 0x17241f5829f0a02 0x1ecc084859904e6) (w 0x1c2438689ed0e62 0x1e41a980010e06 0x62a01cc5ff049e 0x1d403c80390036))) (q (q (w 0x3400389ab0022 0x2c03d805d12de 0x1c8c37b401b800a 0x11540138a250e5e) (w 0x38045888acf0f66 0x17fc00d84ff15ca 0x1e41a98001049e 0x1ec02e800b12de)) (q (w 0x268c0028007001a 0x12a00dc07b131a 0x1c7c36480b708aa 0x61407e81050dee) (w 0x1d543ab87310e16 0x222c40e81450d96 0x43608205021e 0x17fc127807906a6)))) (q (q (q (w 0x20944d94027800a 0x1d449a8055004e 0x444b785ff049e 0x1c02e800b001a) (w 0x263400d8999008e 0x1ec4d1800500f6 0x1c79f89a2800f 0x1744b7800b001a)) (q (w 0x5aa003c00500f6 0x2e002869d0256 0xa04030837b0811 0x5e4001400d84ba) (w 0x1a74011804702e2 0x1024153827e8037 0xa441ed8369039e 0x25ba011c00504ba))) (q (q (w 0xe241c1805d013e 0x4ac005898d0626 0x1c48e800f126a 0x1072013c00500f6) (w 0x5844458027170a 0x3c49a83130712 0x2474095800b131a 0x1403d8845000e)) (q (w 0xcc41bd82b88017 0xb6c49a89b3065e 0x114400680230be6 0x25144c6838912b6) (w 0xf6c0248291003e 0x268c199805d12de 0x2c03d8007123a 0x2cfc40e400d800a))))) (q (q (q (q (w 0xe2459c888b01b6 0x174006896f069e 0x2474199801b1332 0x14098800700f6) (w 0x35ec21c8732803f 0x18e444580db103a 0x17fc433801f0456 0x26644b789a3001a)) (q (w 0x174003891d0036 0x194a00fc00500f6 0x18c418e80a30752 0x1a741998261081e) (w 0x174c33a4023800a 0x103c1a782df0cee 0x8c1478bd90622 0x10422a8abb09de))) (q (q (w 0x3ec07e81590276 0xbdc596888b103a 0x15c59c8b3f031a 0x1b1400f81bd073a) (w 0xccc4ac89ab0d4a 0x25bc00685ff00f2 0x174005852f1346 0x263400d899907ee)) (q (w 0x4403d8007123a 0x7e03d89b3000a 0x7c17d84ff0069 0x268c4b7800d0bfe) (w 0x24744c6801b1332 0x1403d805d000e 0x26b44a28b6c8037 0x1a7400d893515de)))) (q (q (q (w 0x1ec48e8333131a 0x35f400dc005000e 0x1ec4d1805d12de 0x1ec15a801f800a) (w 0x9e0d887ee8047 0x17fc17c83550999 0x7b455f8026806b 0x1a9a013c5ad0406)) (q (w 0x169428589df095e 0x272458287050b4e 0x9c0dd40398316 0x31446140278602) (w 0x8fc18e834f0576 0xccc2ba8365004e 0x14a4003807b123a 0xf62013c0050406))) (q (q (w 0x398c26780d30862 0x2734540877f0daa 0x1c0c38483cb1962 0x6346648e411716) (w 0x5040a5802701f6 0xd440e80390276 0x222c0118867073a 0x26ac00885390dd6)) (q (w 0x342ff807912b2 0x25bc00d84510016 0x7c4cc89a300ba 0x7e002865500f6) (w 0x1d944fe802310cd 0x7c4d982fb04ea 0x17fc4ac80110a72 0x6c4d1896f001a)))))) (q (q (q (q (q (w 0x14005807b00ba 0xaf4375888a8023 0x3304065401f800a 0x3a942568a910052) (w 0x1dec44583d918fe 0x2bc2d285a90e5a 0x7c4d98ab309e6 0x26ac29c8d7d1332)) (q (w 0x342ff807912b2 0x25bc00d84510016 0x24d44a289a300ba 0x1ec48e83330022) (w 0x902003c005000e 0xc1c1dc80030232 0x2c040eb83ad0076 0x18b46e783f115ea))) (q (q (w 0x1416d83db000e 0x16f41da85888017 0x14a006c005000e 0x97a008c0030122) (w 0x14005840d001a 0x155406c852c8017 0x17c1a08169091e 0x274169802f0022)) (q (w 0x141ed816705c2 0x75c21a81ba801b 0xd040308a4d04b6 0x59c008800500fe) (w 0x3d9c4be401b800a 0x1c349801f92c2 0xf4427f8f308047 0x268c48e89b312de)))) (q (q (q (w 0x3400d85f30046 0x1b1c00e83db081a 0x142de83f70016 0x3600388ba8017) (w 0x2e00382410016 0x21f2011c0071761 0x16442d1855502ca 0x93c67a844b1586)) (q (w 0x1a4c4bb83d10bfa 0x1c1568027800e 0xbe1f58e288053 0x13142ac89f10725) (w 0x19f43448441014e 0x146d48eeb1976 0x12942f7881c806b 0x1401a8243014e))) (q (q (w 0x207410384e08073 0x11243bf8f1b0062 0x332c3aa842d006e 0x373c2ef866d0b0a) (w 0xd3c34587011542 0x25bc3168123077e 0x342018c005000e 0x177c04583850cd6)) (q (w 0xcdc19a87011b9e 0x1431680070d16 0x1ea421786dc807f 0x30a4714802f0e72) (w 0x3ec553804587a2 0x1401f834e808f 0x20740fd80471612 0x122431c888b0526))))) (q (q (q (q (w 0xf444d5803110ce 0x17fc127800712fe 0x13dc25a403192de 0xd1c3d481c1085e) (w 0xb3c022838d0e72 0x2a6c71487cf005e 0x12fa017c3d11852 0xfe03b82f906e2)) (q (w 0xe2022c0071795 0x144d1824f0246 0x123c29583928073 0x2a6404c85270712) (w 0xfdc2de81df0432 0x28fc40e4049800a 0xe4024888b03f6 0xf444d18209049e))) (q (q (w 0x11420680350486 0x103201ac0050c12 0x2c014897f0d2e 0x53a01cc005000e) (w 0x17fc01f881d040e 0x90c00189a3049e 0x25bc0918b9317ba 0x2b344594049800a)) (q (w 0x2074053876503f6 0x90c01780471116 0x122431c803f0456 0x195412785ff0062) (w 0xf44352896f1356 0x124433800712fe 0xd401c89a3000a 0x2c0008029123a)))) (q (q (q (w 0x1c1208007062e 0x2c013837c8053 0xab40038771000e 0x364c0054027800e) (w 0x2e0148027123a 0x9e003800f153d 0x23b41144029800a 0x1c014837c805f)) (q (w 0x1400580268053 0xc612d8060804f 0x9e003802706f9 0xd6422800f1269) (w 0x2e002800b004e 0x2bd403f842503ad 0x59c16d8dcf0022 0x2ec4013c00507b6))) (q (q (w 0x3cd201fc0070073 0x3cd2023c69f1d16 0x1a440f980470bfa 0xfc00382ad000e) (w 0xb8400f403f8016 0x7cc44a801b0be6 0x1a4400283db000e 0xb340aa8f348037)) (q (w 0x166c003869103e6 0xfc363801b055a 0x1c1fb800b0b7a 0x13a00dc00b02f6) (w 0xf6c1a082af0566 0x6c125401f800a 0xa4005c00b000e 0x2e002800b006a))))))) (q (q (q (q (q (q (w 0xf441c480f30c3d 0x276409d85568037 0xd3c07d8ce70b22 0x19f434586890036) (w 0xf444c08dcf12ee 0xf6c00389730d22 0xab4349800505b6 0xab200dc00b000e)) (q (w 0x17f44bb40299b4e 0x11a201ac85b0606 0x112c4b0876917de 0x33d4042863d0fce) (w 0x17f4127827b0d3e 0x16443d0887d12ee 0xa400d83f719ce 0xfe005800707a2))) (q (q (w 0x260401f82130069 0xa400d89790d22 0x38ea00dc00b000e 0xbc4767824f1902) (w 0x1f240718a491962 0xab4349801a806b 0x2a14181401b800e 0xb64034403f90b6)) (q (w 0x2fbc0628e510066 0x6640fa82870696 0xf6c2b98a830b0a 0xfc019c0050136) (w 0x339c4b088130b22 0x25f44bc8e850226 0x21f4348898107a2 0x129a01fc0070f42)))) (q (q (q (w 0x25f401f80478c06 0xd201fc00712e6 0xfa01aca4905f6 0xa400d82ad0d26) (w 0x20aa00dc0070016 0x1400383db0722 0x1064081885a8053 0x331411f81bb12c2)) (q (w 0xe441b786bd0026 0x1e8443e897911da 0x20ac0028029000e 0x6c3498007124e) (w 0xa014c00b0002 0x1456f8a5d1386 0x1c01482ac807f 0x83463a87a28053))) (q (q (w 0x104c0fb8137047a 0x71c0dd829b054e 0xd4407d8181000e 0xf6c1a48335066e) (w 0xb8401b4049800a 0x18dc13e8b6b0582 0x23b457a8049046e 0x1e8443e83db1056)) (q (w 0x16201bc005000e 0x72c0014049800a 0x252409d81751eb6 0x2bdc2c8844b08a6) (w 0x1344b080791232 0x6042de85731666 0x12e002800712fa 0x12a026cbeb1925))))) (q (q (q (q (w 0x804476804903e2 0x3f464b404b800a 0x170c67c8b190d9e 0x216c62582f7163a) (w 0x204c02689730096 0x2b9c51780231e06 0x1a7c3f387e50e1a 0x1e8443e80370c06)) (q (w 0x44bc897d124e 0x2c014801b000e 0x30cc369401b8d26 0xd0400f81908053) (w 0xa141a48089066a 0x1417083db15be 0x15cc0248082803f 0xde00281f71666))) (q (q (w 0x6e003801b0559 0xd0401f80890441 0x2b7c164835115ea 0x1416d83db000e) (w 0x222c18f8e6e807f 0x1a2425e8321069e 0xefc6e783f10d16 0x22544db898d0c5a)) (q (w 0xb6c01f8935008a 0x26cc003897f07b6 0x6c022403f800a 0x200c5a28cea8097) (w 0x199c54a404d89fa 0xa1c06284ed070a 0x20742c28ccb17ae 0x17242c8859f009a)))) (q (q (q (w 0xf4461489ab0b86 0x15cc670800712fe 0xbc2026c005077e 0x1c345248b1d08ba) (w 0x1ecc25187690e6a 0x25fc4d1824f009a 0x1c190888b1356 0x27b43b38034809b)) (q (w 0x33dc381870b13a6 0x170c3da8e6d0052 0x2f8c39b8cf88053 0xbc465886cf04d2) (w 0x29246158b1d08ba 0x1cd438689ed156e 0x1e9c3d584a30ed2 0x1344b780290f66))) (q (q (w 0x26dc4c68bdd07a2 0x1c4bf804b112a 0x247401f89b31356 0x1400d800b0002) (w 0x1c505897e8053 0x41a01fc01b006b 0xfc0038bff0d7a 0x6c4d98029126a)) (q (w 0x36a4344831e8053 0x1a5c4db803f8c5a 0x2634003897f07b6 0x144d986091e4e) (w 0x69c036838a8097 0x255c0f3837901d6 0x12c425681c512be 0x170c2e4859f0a12)))))) (q (q (q (q (q (w 0xf446758c290642 0x38a46158dd0809b 0x128c3b487350e1a 0x11ac025804d0f66) (w 0xc8444583d11356 0x33c2025c00712fe 0x2924163873b1632 0x1d5c3fc8399071a)) (q (w 0x4d415f84930ece 0x25fc4d5804b12de 0x14017404b800e 0x12c49a89b3006a) (w 0x3b4c4338001123a 0x25fc00581810052 0x268a017c01b000e 0xe4411583db0562))) (q (q (w 0x25bc5058005000e 0x12c49a89b3005e 0x604003897f1da6 0x2c48e802910ce) (w 0xca014c01b0002 0x20745058585187e 0x195419081131116 0x25fc1e88da7131a)) (q (w 0x2c52017c935000e 0x846258da30f2e 0x4fc0a4807d0946 0x386a010c187031a) (w 0x1c2c38687670f66 0x13d424240218042 0x219c76981130042 0x24d41e88c29005e)))) (q (q (q (w 0x26ac003897f0302 0x1a9c4db402188d6 0x2bd4310838911da 0x368c216830b0bc2) (w 0x3c0c3d48a2313be 0x7c4338429103a 0xf6c32a800712fe 0x4010800505c2)) (q (w 0xa400d891d0016 0xe9c37c8a5a803f 0x27b43838a2f1856 0x1d943b3804113a6) (w 0x2924614811d0ec2 0x25fc00082fb07a2 0xa432a89ab000e 0x1400d891d0016))) (q (q (w 0x168c00a89c68043 0xdc4df881c805f 0x1c4bf802f1116 0x6d2019c6551356) (w 0x303c5f18711034a 0x29942d180151852 0x9b200ac14507ba 0x2ec14582490462)) (q (w 0x1c8c3768ccb0992 0x2c7406a87470d9a 0x1ecc386872f0de6 0x1cc17e85051e06) (w 0x544458037103a 0x24d4019810d01fe 0x26dc4c683bf0042 0x1c4bf8001112a))))) (q (q (q (q (w 0xa432a891d1356 0x6f400d800b003e 0x5600d8045000a 0x26ac003802f12fd) (w 0x1be46258420805f 0x1c1c51783a71b46 0x1d943b389ed1446 0x292461487610ec6)) (q (w 0x26ac49a82fb07a2 0x7c00a886708d6 0x25fc005891d0052 0x155a019c01b000e) (w 0x93c76e813b1a5a 0x1a0434689a30c7e 0x3b4c4c688ed0692 0x140c0800712fe))) (q (q (w 0x2f40dc81ba806b 0x28542c881ef0186 0x71c62e89a30c7e 0x80401a823f0486) (w 0x22544db898d0066 0xbc44589bf103a 0x1c4bf80151da6 0x2474014801f0302)) (q (w 0x1400d80010016 0x6c003897f0d2e 0x7e00d81b6802b 0xc245a180ab03f9) (w 0xdd417381bb0186 0x108c72283a30802 0x6640fa875b052e 0x11c409f8b190daa)))) (q (q (q (w 0x1d1429d881d00c6 0x26ac5878b11030e 0x26dc27f85bd0caa 0x22544c68b33037a) (w 0x1da4003897f0946 0x1ea451187b30e1a 0x25bc57287ad0fa2 0x3784620402f800a)) (q (w 0x22544c683d10b0a 0x26dc49a800712fe 0x3ec1a786810d1a 0x2b943d98735005e) (w 0x247400083bf003e 0x2c014801512de 0x6c49a83db136e 0x1da41e6401f800a))) (q (w 0x19c09f87b30daa 0x4d4588879f15ca 0x24d400f88671da6 0x25fc00581810002) (w 0x13fc48e89ab000e 0xa400d801512de 0x3f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491011),(1,9798992004),(2,53),(3,213),(4,139103321989175),(5,12214607896),(6,125),(7,12953264180),(8,70124412891165783737024552),(9,140754468872379),(10,13490372705),(11,1013426472713093184),(12,77380587593319437511852072),(13,12214804577),(14,14362001432),(15,864791192335556648),(16,6936795513165145710633),(17,2064505),(18,9335016388171966111808),(19,1139543209090949160),(20,12214730849),(21,9334597489634342150199),(24,8560077470305103175720),(28,8892285506714833199144),(30,869295341517537352),(31,626470506219291835139775258744),(33,544992731194359815),(34,1024120),(35,544997681681326121),(36,1139516821147476125),(43,46691283542408124350247060861570228232),(48,1044926384022028328),(50,1261055727171215367),(53,8215069172474769692611897544835089),(63,84121834545192),(67,9076766458802043297844),(71,7416298264146329247796),(75,1013394038865403944),(78,110511187370024),(83,968358042658701432),(92,25300836383),(95,453136229264543663660942434324),(100,948329173408185307327560663095),(101,869295344537747508),(102,68009715129624356646543510),(103,8191322726768625778760),(118,16980385998),(124,596752086225453407046535921809),(136,36573917189975459351568413),(140,84122639949876),(146,76473450466218299956371508),(147,4575283467173465800748),(150,86321663090740),(158,8302003219252859297951),(172,212945636025492529259076435972),(173,7584161865),(174,9076662876009137332276),(175,72543851117021866325246004),(176,47833118375967),(179,90170222338100),(182,1002816059322052934992117514246),(193,2454429084703073447282828437168153),(202,1139543212849635529),(205,14228258832),(206,1022603459223115387545014042727),(212,549702807765541161659186462852),(213,1860043275114045481),(215,122407908677576755488890946),(217,138003139313814),(221,12483674284),(227,106115691282591),(228,14363033720),(231,106115557081140),(235,139100905914420),(237,14228070502),(241,1008872293067382809),(245,1139534414608212033),(249,16913170556),(263,14228570166),(270,60476830769177),(275,118211392823431),(282,77380587633869974691758132),(287,11611185204),(289,11074052148),(290,7932924208295196221575),(300,100617059360808),(305,6567730009708702474301),(309,8265096195010676318292),(317,4464607518425933602857),(319,792724804889280552),(322,8855306436429323575348),(326,307041168527758110209454997532),(328,103366374359080),(336,13577312605488242204717),(339,106114751782952),(350,1085491218207727668),(357,9335183005420361007156),(359,175926222905385),(363,824256050333138984),(365,16175145000),(368,15638011944),(369,123159531085980),(384,105015642783903),(391,864775246732394560),(395,14363033686),(397,72241878024652421569372337),(401,8302039252440206442526),(405,117656066457686),(409,12282388532),(411,12013690932),(412,9076622338665963839638),(413,968380035039068307),(416,1044931881580167208),(418,8560027915310200061991),(420,103366039732276),(423,846774597487591476),(424,103365100077108),(427,2398355982998929981462),(432,15033172053),(436,106115691372596),(443,14228103252),(446,116558434082840),(448,9076694401208206639236),(449,100615246479400),(450,132503634845841),(451,609136623999638260204197675048),(457,968384434159108228),(458,9445872508948784119848),(468,42540285934638239735802494555430191254),(475,57733181580107307199561768),(478,139100905906228),(479,139100905775156),(480,495212285887096527985060290580),(486,122113314206249757130022941),(493,11073388584),(498,1349339381350191526868113181999568251806433284),(499,557138004820778824051820060713),(506,8892344071655152361618),(511,954831297166606400),(518,138546787024920),(519,7932924208294994952351),(526,15034138720),(537,5132046386948549457000218536214687),(545,70125519857959035557027892),(546,1062973770631782452),(550,123159530381408),(551,9334845229949743407156),(555,9076766462650870865972),(556,14942250052158476574726),(557,66527433597015),(574,911158024905830687024360202281),(608,954846144130785364),(655,905298849701363728),(682,122060220711062),(692,1013428127148482695),(755,131954818097257),(782,210014103412795),(796,6510092319),(876,1842008532686258180),(891,732948758678933967724783665156),(901,3514649),(902,3547417),(914,3350821),(919,3547433),(920,3481897),(922,3547447),(927,1819512527466643500),(936,257513593355211053671976845329),(948,3547457),(951,16913170517),(952,117661972242518),(963,7822243730107432730708),(974,47833118277663),(977,544992731194359816),(987,3449191),(999,1441187617906696221),(1000,3481969),(1017,4990005140187646527237742917918745),(1031,824242854582845560),(1037,1107989974219931700),(1045,138552693170260),(1049,544975689837912084),(1060,64080484575676366804410393),(1061,1441214007528054801),(1063,103366375276596),(1080,206716306792489),(1090,7181353014),(1098,8322211925),(1118,111225344864155832655675433),(1119,544992733879058492),(1142,139101174472756),(1145,16107044949),(1150,1139508573870653492),(1152,131955623403632),(1181,279807093712985176152765308945),(1213,1139543211977023664),(1220,1139511321576022068),(1246,74356870952117272933744774),(1247,4169401032363879858193),(1253,31133418915280303409061913),(1270,3383679),(1279,1067469668241768532),(1285,16912416853),(1290,7382769758),(1291,508963389252026448),(1292,227056735281246),(1294,111225640025578959729721392),(1296,712789),(1303,3514721),(1310,60477502111792),(1316,175926222970928),(1318,1153060604707446836),(1320,1013394038529761332),(1330,53331683106847),(1331,1139528367697559616),(1343,89464348038143194538647559),(1344,3383655),(1348,508963387104280624),(1376,139103322095700),(1384,6936800013468721676340),(1387,1107986125392363572),(1395,3514697),(1396,4169401049956065902600),(1399,106114818875444),(1413,7896161272852541333529),(1426,11437274089914821238809),(1431,23623114839),(1433,968361341596360756),(1438,1697913690676453449),(1440,1139516820879081524),(1445,1441187618913329169),(1446,1860043277463117897),(1450,210012559908895),(1452,34154847844943360432480276),(1453,89464347903039054343880729),(1462,968374535333118072),(1467,123160269275294),(1475,13577312604388663361577),(1493,77380587593328783898443896),(1495,135802303840308),(1496,16913170553),(1497,1153060609606951100),(1499,131955623321684),(1501,2150098845719558013830939430526982),(1502,100615582687284),(1509,14228103288),(1526,210014774894654),(1531,954848893111279751),(1535,139102583947384),(1539,138004548583588),(1548,1441214007528095785),(1553,54504919602747258523345471454717214724),(1554,869296994543140880),(1555,25703489630),(1557,1396149973036507155),(1562,4169401049957139685396),(1563,14905446628856040898589),(1576,139102583947366),(1582,968361341193584760),(1589,10331077467176272338964),(1597,824242854582845526),(1598,72846562344937562421198993),(1611,544992731194376212),(1612,540494082053955625),(1615,7932955736241568268447),(1622,76471568700152851159310493),(1624,14905446628855839596585),(1628,31434469665959508711882760),(1629,1139543210366369956),(1637,139102046625912),(1650,111225344864159680946511889),(1678,495449289687171103),(1685,1445715960505622566),(1720,4169459613798484279344),(1729,9076811512392852299977),(1744,1441187618577842207),(1753,10201243672),(1761,1720437186975244343),(1767,1139543212446990500),(1777,14362001493),(1799,47833118138393),(1813,122060220588179),(1819,108202919607636518232317959),(1832,62569327548896197049720968),(1837,227056735281214),(1838,207265525981278),(1847,954875284611965077),(1852,4464580496828169379881),(1864,89464347903039054343864345),(1865,210013633912911),(1882,176479200403518),(1897,702645112807268373),(1924,14228652096),(1926,12885598272),(1941,835669),(1945,680096875415805972),(1950,508963387104165919)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2612671 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x263414282271995 0x1c32a897f112a 0x26f2017c005136e 0x222c0178bf71e66) (w 0x2ebc07d868d14ca 0x7c47683510692 0x13fc0058181123a 0x26dc014801512de)) (q (w 0x1c4bf8895131a 0x7e00283db0036 0x7c4db83bf0041 0x86002801b126a) (w 0x25fc0108ed31869 0xa400a896f000e 0x6c0058181003e 0x113c0e384128043))) (q (q (w 0x1244df881d184a 0x23b4532888b03ee 0x1fca017c00509fe 0x25bc1a786810d1a) (w 0x268a019c00511da 0x31740d48591142e 0xcc11f8243038e 0x18140fb802f01f6)) (q (w 0x26344db8a651116 0x13fc003897f112a 0x2ba2017c00512de 0x1e4010802f1da6) (w 0x25fc0058181003e 0x544b7891d000e 0x6c022801b0052 0x1c22183508017)))) (q (q (q (w 0x140474015800a 0x1c01c88368037 0x862fe8e78803f 0x20dc0078927003e) (w 0x25fc4bb8005000e 0x6200fc00712fa 0x20ec35d80ed0a26 0x66002800b004e)) (q (w 0x462013c005069d 0x1419b4029800a 0xce0028332805f 0x90a01ac005047d) (w 0x144764037800a 0x10600283be8073 0x213a024c0050779 0x140e7404b800a))) (q (q (w 0x13e0028a4c809b 0x2b42028c00503ad 0x1456b4053800a 0x1660028b3280ab) (w 0x2d0202dc0051035 0x1411a405d800a 0x18e002828c80bf 0xb2a033c0051779)) (q (w 0x144c44069800a 0x1c600286f680df 0x1112039c00506d1 0x1447e4075800a) (w 0x1ee002840c80ef 0x4b203ec00515dd 0x1415e4081800a 0x2160028a508107))))) (q (q (q (q (w 0x492044c0050195 0x141ed408b800a 0x3e002800e811b 0x59a043c005010d) (w 0x14148408f800a 0x24e00283828123 0x57a04ac00502b9 0x1422b4099800a)) (q (w 0xb842b48010800b 0xc204dc08d011e 0x54008805100fe 0x23ca008c08d011e) (w 0x5600f807b0032 0xbc01480770375 0x6541fa801305b2 0x661b086bb12f6))) (q (q (w 0xa635d82111755 0xa440e82f90ea1 0xd84349896f0bfe 0xcac12783d10032) (w 0x1ec005801f112a 0x7c0078f0d002a 0x7c479801f1b66 0x7a00ac01f0d2e)) (q (w 0x113200ac0151e56 0x2c4cc800b000e 0x3b4289808a8033 0xb6c04686bb072a) (w 0x7c01189b6803f 0x6ea006c00d0032 0x6544bd804f05b2 0x1c0a00fc6bb0026)))) (q (q (q (w 0x3b4c00f8c6b0356 0x844bf89b70afa 0x861e88181000e 0x84349800712ed) (w 0x1a44010c0211346 0x2f2c00a8019001a 0x640068021000e 0x1a4c1ff400d802a)) (q (w 0x1a440058007002b 0x245054021801a 0x844bf800d126a 0x722006c019000e) (w 0x344804021800e 0x3600689b3000e 0x1c9436c825100e1 0xa6003820e8047))) (q (q (w 0x25c409400d801a 0x1f441ad8ce50276 0x370c3fd87f70e6a 0x26c2f38bb712c2) (w 0x3400c865512ee 0x5c003897f07a2 0x1a4c00c8007106e 0xc604d8844805f)) (q (w 0x207404280a7012d 0x17cc72d87cd19ca 0x3431f801112de 0xf4442280311346) (w 0x1ec004802f126a 0x11434880118032 0xc8c06440118022 0x17d410e86931b86)))))) (q (q (q (q (q (w 0x76c1e885430c7e 0x1c0068019002a 0xbe34880110016 0xb9c1018e5103d5) (w 0x212c524851f103a 0x24d2018c009126a 0x1164db80091b86 0x3684592851f0689)) (q (w 0x1fec3b487351096 0x26dc0048935008a 0x222c75a8030808b 0x2449a83d1008a) (w 0x25fc4d18697136e 0x3400382e1005e 0xc60088019011a 0x24d41e88bed0019))) (q (q (w 0xbc00c89b70012 0x219c0b683cc808b 0x1edc6158e370afa 0x1fd43b487350e1a) (w 0x24d41e880450ff6 0x26ac00089b70012 0x56c4d1863f0022 0x34018802f12de)) (q (w 0xbc4bf86970032 0x2edc13d4001800e 0x11c006401192ee 0x2c00380150002) (w 0x464c800c802b 0x2449a4001802a 0x6400a8001136e 0xc3a004c6910003)))) (q (q (q (w 0x560038837001e 0x244bf86970001 0x5441ab4001800e 0x18443e82e7048e) (w 0x2741e880990682 0x25cc046837d002a 0x2124003896105c2 0x1a4c003897312c2)) (q (w 0x400c800d0caa 0x56003897e8013 0x1a5c017cbff03e5 0x2400a80070002) (w 0x195400880168013 0x1c004800d0032 0x401086930d22 0x1c00087708013))) (q (q (w 0x340158bb0801b 0x724004800b000e 0xc5a000c001000e 0x40144009800e) (w 0x2e17d8f3c8003 0x19f4006c259070d 0x260416d8dcf00a2 0x234019800712fa)) (q (w 0x142008c0010122 0x26cc4db82db001a 0x4048808d0066 0x44000869d0d26) (w 0x56349802e801b 0x360038011001a 0x234033808f0005 0x1c1bb40118002))))) (q (q (q (q (w 0x3434b800d002f 0x2db401683b6801b 0x14412c805506d6 0x2340198693136e) (w 0x434e80930122 0x13041db40198d2e 0x1c12c805506d6 0x24c048808d0066)) (q (w 0x14441540218002 0x244003897f0042 0x6600c80010d3a 0x1e1c03f82d704fd) (w 0x23400380670022 0x20da008c00104b2 0x25fc2fa8011017e 0x2441c4805104b2))) (q (q (w 0x25dc006809301f6 0x2602006c0070002 0x36003800d06ee 0x3400c80070029) (w 0x299a006c00d0d2e 0x234000800700ba 0x222008c019001a 0xa9c12c827f0982)) (q (w 0x2340038927009a 0x3400080930122 0x1c008876e801b 0x18e443e400d801a) (w 0x14402580350672 0x150c0338c7b010e 0x1c4ba80010d3a 0x15cc07381368023)))) (q (q (q (w 0x32ec21981590076 0x10c4b0806d0c12 0x3ec41987a3192e 0x150c0198353004e) (w 0x25dc00685fd127a 0x1c43e88370002 0x3a4c22c8cb0802b 0x19cc31e861d0be2)) (q (w 0x204c4b085270c12 0x9c417382f900f2 0x29fc207824704de 0x2214019822b006a) (w 0x342fe83530a86 0x66000800712ee 0x4444b0860918f9 0x103c16a82df1026))) (q (q (w 0x1240288b4b10b6 0x6400a83890082 0x1cbc54089ed10fa 0x1f9c3ed80b90ed2) (w 0x25d400888370d3e 0xd4c2a188850066 0x1c4bb800d0bfa 0x6cc02f40118002)) (q (w 0x31ec04a80870702 0x1a742a1803300ce 0x5635d80130002 0x1dcc1388c230c39) (w 0x1f3c011822b07ca 0x27b45738027059e 0x41407e87690e5e 0x1f9c3ed87e501f6))))))) (q (q (q (q (q (q (w 0x258403c88711066 0x1ab407686851b06 0x150c442869d0066 0x342fe893d06a6) (w 0x216c35d800112ee 0x4400a88370afa 0x152008c00707ee 0x22fc1ea887d02ee)) (q (w 0x17f4008838900a2 0x44bb869d001a 0x1c4c0897d13fe 0x2a22008c00712fe) (w 0x434e8005078e 0x49a00cc00d05f6 0x187450e8b870542 0x27b43e88c19059e))) (q (q (w 0x1f9c3ed87e30ed2 0x18fc00685f905f6 0x17e44bf869f0043 0x3400389770022) (w 0x8e3498011802e 0xd418086391115 0x1404380510096 0xa64cc80010d3a)) (q (w 0x6ea015c609007d 0x1640018245195a 0xc041b6402d8066 0x222c0bb802b006a) (w 0x434e80330c72 0x161407c402b9332 0x31aa017c00102ee 0x2564769886700ae)))) (q (q (q (w 0xc6422896f00f2 0x3417c802f1039 0x3ec03b840e805f 0xcc65c83c1048e) (w 0x268c4b785ff00f2 0xb201dc00d0002 0x3ec03b8027006e 0x2d6c399870b18d6)) (q (w 0xec1e38c9f048e 0x222c0188041005e 0xac4b785ff0c72 0x150c442800d0066) (w 0x266400089a306a6 0x444db8029108a 0xf9a014c0231366 0x182418d402b8602))) (q (q (w 0xbe000819512f6 0x3b434285130751 0x1aec000869d1766 0x1d41c940318c5a) (w 0x155471586350d12 0x5dc34e813d0aae 0x1aca01fc5b10002 0x14a433a863d07aa)) (q (w 0x1aec17382f9103a 0x31ac38189ed0c5a 0x54422857d1da6 0x34017801107ee) (w 0x10e7378c068083 0x8ac2bd8bb3004e 0x1041fc8e910712 0x1aec019800707aa))))) (q (q (q (q (w 0x268c4b785ff0c5a 0x1c2c3b387090e62 0x21142be8ed318d6 0xbc00883f7002a) (w 0xaa013c00d0002 0xc440e80490406 0x5dc00682e705f2 0x15ec021402b8002)) (q (w 0x103c147807700be 0x2d6c74882470456 0x1cc4013888b0056 0x25bc63585ff0e12) (w 0xbc7698013108a 0x15f435d862d002a 0x8c4d989a3136e 0x41fb8033000e))) (q (q (w 0x5600680290022 0xb8c5bb847d019d 0x396c01a87cd0672 0xf1c00180510096) (w 0x1bc0028095010e 0x1a740038067101e 0x3400089a30bf2 0x28f2002c99907ee)) (q (w 0x344d1863f05f6 0x20400d881c804f 0xaa4152802d1276 0x150c4428063053a) (w 0x268c2fc89b706a6 0x6e0de800d0002 0x30dc6b881af1429 0x150c442801b10ce)))) (q (q (q (w 0x222c2fc895906a6 0x266400288451a3a 0x268c31f800d05f6 0xf2c1e983c70002) (w 0x5401189b7004e 0x342fc8d2a8037 0xe2400d40298c7e 0x327c12380291832)) (q (w 0x222c0198027078e 0x3417d89991a3a 0x8c00089a30c7e 0x6743e6401b802a) (w 0x25bc01d88bd078e 0x211468e888b0036 0x26dc17d8999000a 0x268c31f800d0bf2))) (q (q (w 0x1600a80010046 0x91c0fc8ed316b1 0xec1e38c9f07ce 0x2c445803f12de) (w 0x26dc0028019108a 0x401980231346 0x3400a82fb0022 0x1434b8010800b)) (q (w 0x16746138b54800b 0x2e002841d003a 0x7c4b08b3d0d3d 0x2ffc4be85fd0b52) (w 0x1c0f9889518a2 0x340058005003a 0x20dc13181608017 0x1400e8033000e)))))) (q (q (q (q (w 0x1400e8a210002 0x1e7400e400b8016 0x3400582fb000a 0x2c2c0028de28017) (w 0x383c00380050016 0x14004400b8016 0x17c0668ac0800b 0x2635d80130002)) (q (w 0x1a401a80490095 0x2cbc4ba81ff0012 0x1434f87e5145e 0x25dc00685fd12fa) (w 0x1c005887d02c6 0x25fc41b8bb10002 0x260028a21000e 0x1c4bb85fd08b5))) (q (q (w 0x2eec035400b801a 0x1874201819b0e7e 0x18f417383850f9e 0x6544bd885b0026) (w 0x2c4ba857d0d76 0x25844be897903e6 0x1f6c4f6893d0306 0x1c340328769059e)) (q (w 0x25dc2fe869f0fce 0x24002800712fe 0x145108017001a 0x2434880208013) (w 0x25dc4bf85f90d3e 0x2884004800d000e 0x3c41b4005800a 0x260028007124e)))) (q (q (q (w 0x36cc002800f1e19 0x1745d840098012 0x16c0bc8003006e 0x1cc03e833b0d3a) (w 0x1c493897312fe 0xe00280010066 0x5e402980391415 0x2634039869d00b6)) (q (w 0x140008693126a 0x397401e40038006 0x9ac2fe89cb0d3e 0x25dc493887d12ea) (w 0x340028001000e 0x78c445400b8d26 0x2600180090016 0x16f4005c0251761))) (q (q (w 0x7240038543000a 0x1c00185430012 0x140038f088013 0x20c5a68974801f) (w 0x3c004897d007a 0x25dc2fe869f0fb6 0xc0068001000e 0x28642cd800a8003)) (q (w 0x17f434f87db0002 0x342a1800512ee 0x63498003000e 0x44bf8a210005) (w 0xe 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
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
  intro h16 h28 h44 h58 h59 h63 h64 h92 h108 h110 h114 h115 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612671 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3898,(R u1 Z11 1),(R u1 Z11 1)⟩,Z811,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2664⟩,⟨⟨Z173,Z3972,Z173,Z173⟩,(R Z1037 u92 92),Z1854,(R u121 Z2938 121)⟩,⟨⟨Z465,Z4046,Z465,Z465⟩,Z1203,Z2029,Z3428⟩,⟨⟨Z565,Z4122,Z565,Z565⟩,(R u85 Z1487 85),(R u110 Z2373 110),Z3658⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3918,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1666 1) 37),Z2753⟩,⟨⟨Z189,Z3990,Z189,Z189⟩,(R u21 Z1078 21),(R u101 Z1895 101),(R u121 Z3137 121)⟩,⟨⟨Z495,Z4065,Z495,Z495⟩,Z1226,Z2052,Z3491⟩,⟨⟨Z621,(R Z4150 u115 115),Z621,Z621⟩,Z1520,Z2391,Z3722⟩⟩,⟨⟨⟨Z88,Z3935,Z88,Z88⟩,(R u114 Z928 114),(R u114 Z1754 114),Z2812⟩,⟨⟨Z333,Z4009,Z333,Z333⟩,Z1128,(R u101 Z1938 101),Z3310⟩,⟨⟨Z516,Z4083,Z516,Z516⟩,Z1305,(R (R Z2167 u108 108) u122 122),Z3525⟩,⟨Z688,Z1546,(R (R (R Z2457 u16 16) u44 44) u46 46),Z3816⟩⟩,⟨⟨⟨Z139,(R Z3954 u115 115),Z139,Z139⟩,(R Z985 u115 115),Z1798,Z2882⟩,⟨⟨Z403,Z4028,Z403,Z403⟩,(R u85 Z1169 85),(R u101 Z1988 101),Z3335⟩,⟨⟨Z543,Z4103,Z543,Z543⟩,(R (R Z1367 u25 25) u59 59),(R u110 (R u101 Z2304 101) 110),Z3614⟩,⟨(R Z747 u16 16),Z1580,(R (R u114 Z2593 114) u122 122),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3902,(R u65 Z21 65),(R u65 Z21 65)⟩,Z815,Z1640,(R u114 Z2685 114)⟩,⟨⟨Z177,Z3977,Z177,Z177⟩,(R Z1041 u92 92),(R Z1866 u108 108),(R u121 Z2942 121)⟩,⟨⟨Z472,Z4051,Z472,Z472⟩,Z1214,Z2034,Z3436⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4128,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1500,(R u110 Z2378 110),Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3922,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1703 65) 101),(R Z2775 u50 50)⟩,⟨⟨Z262,Z3994,Z262,Z262⟩,(R u21 Z1085 21),(R u101 (R Z1904 u69 69) 101),(R u110 Z3200 110)⟩,⟨⟨Z500,Z4069,Z500,Z500⟩,Z1230,Z2057,Z3505⟩,⟨⟨Z645,Z4155,Z645,Z645⟩,Z1530,(R u63 Z2401 63),Z3759⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3940,(R u1 Z103 1),(R u1 Z103 1)⟩,Z941,Z1760,(R u63 Z2823 63)⟩,⟨⟨Z343,Z4013,Z343,Z343⟩,(R u21 Z1132 21),Z1958,Z3317⟩,⟨⟨Z520,(R Z4089 u115 115),Z520,Z520⟩,(R (R Z1336 u92 92) u122 122),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3550⟩,⟨(R (R Z697 u16 16) u46 46),Z1554,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3824⟩⟩,⟨⟨⟨Z151,Z3959,Z151,Z151⟩,Z996,(R Z1817 u115 115),Z2901⟩,⟨⟨(R u1 Z408 1),Z4032,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1187,(R u101 Z1998 101),Z3347⟩,⟨⟨Z547,Z4108,Z547,Z547⟩,(R Z1388 u92 92),(R u101 Z2322 101),Z3619⟩,⟨Z769,Z1587,Z2613,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3906,(R u65 Z26 65),(R u65 Z26 65)⟩,Z821,Z1652,(R (R Z2698 u115 115) u124 124)⟩,⟨⟨Z181,Z3982,Z181,Z181⟩,(R u85 Z1062 85),(R Z1870 u108 108),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z476,Z4055,Z476,Z476⟩,Z1218,Z2044,Z3449⟩,⟨⟨(R Z612 u92 92),(R Z4134 u115 115),(R Z612 u92 92),(R Z612 u92 92)⟩,Z1506,Z2382,Z3680⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3926,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z908 u50 50),Z1725,(R u114 Z2792 114)⟩,⟨⟨(R Z296 u69 69),Z3998,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1105 85),(R u37 Z1909 37),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z504,Z4074,Z504,Z504⟩,Z1234,(R u121 Z2096 121),Z3512⟩,⟨⟨Z660,Z4159,Z660,Z660⟩,Z1538,Z2415,Z3763⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3945,(R u65 Z117 65),(R u65 Z117 65)⟩,Z946,Z1773,(R (R Z2854 u115 115) u127 127)⟩,⟨⟨Z363,Z4019,Z363,Z363⟩,(R u21 Z1143 21),(R u37 Z1969 37),Z3322⟩,⟨⟨Z531,Z4093,Z531,Z531⟩,(R (R Z1340 u92 92) u122 122),Z2213,Z3572⟩,⟨(R u110 Z704 110),(R u63 Z1560 63),(R u114 Z2579 114),Z3829⟩⟩,⟨⟨⟨Z157,Z3964,Z157,Z157⟩,(R Z1013 u28 28),Z1834,Z2907⟩,⟨⟨(R u65 Z437 65),Z4037,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1193,Z2016,Z3390⟩,⟨⟨Z554,Z4112,Z554,Z554⟩,(R Z1392 u92 92),(R u110 Z2362 110),Z3639⟩,⟨Z776,(R Z1602 u127 127),(R Z2619 u59 59),Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3911 u115 115),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z827,Z1656,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z185,Z3986,Z185,Z185⟩,(R u85 Z1073 85),(R u101 Z1890 101),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z488,Z4060,Z488,Z488⟩,Z1222,Z2048,Z3458⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z4138 u124 124),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1514,Z2387,Z3710⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3930,(R u65 Z69 65),(R u65 Z69 65)⟩,Z923,Z1749,(R u114 Z2798 114)⟩,⟨⟨(R Z323 u5 5),(R Z4004 u115 115),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1109 85),(R u101 Z1934 101),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨Z510,Z4079,Z510,Z510⟩,(R u121 Z1274 121),Z2117,Z3519⟩,⟨(R Z669 u69 69),Z1542,(R Z2432 u127 127),Z3789⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3949,(R u65 Z127 65),(R u65 Z127 65)⟩,Z967,Z1787,Z2869⟩,⟨⟨Z399,Z4023,Z399,Z399⟩,(R u85 Z1159 85),Z1983,Z3327⟩,⟨⟨Z538,(R Z4097 u124 124),Z538,Z538⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2220 u108 108),Z3579⟩,⟨(R u110 Z713 110),(R u63 Z1569 63),(R (R u114 Z2588 114) u122 122),Z3854⟩⟩,⟨⟨⟨Z161,Z3968,Z161,Z161⟩,Z1022,(R Z1842 u44 44),Z2911⟩,⟨⟨Z455,Z4041,Z455,Z455⟩,Z1199,Z2023,Z3417⟩,⟨⟨Z558,Z4118,Z558,Z558⟩,(R u21 Z1455 21),(R u110 Z2368 110),Z3651⟩,⟨Z807,(R (R Z1627 u16 16) u28 28),Z2654,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3899,(R u1 Z16 1),(R u1 Z16 1)⟩,Z812,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2665⟩,⟨⟨Z174,(R Z3974 u115 115),Z174,Z174⟩,Z1038,Z1860,(R u121 Z2939 121)⟩,⟨⟨Z466,(R Z4047 u124 124),Z466,Z466⟩,Z1205,Z2030,Z3432⟩,⟨⟨Z567,Z4124,Z567,Z567⟩,(R u85 Z1488 85),(R u110 Z2374 110),Z3660⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3919,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1672 1) 37),Z2767⟩,⟨⟨Z190,Z3991,Z190,Z190⟩,(R u21 Z1080 21),(R u101 Z1896 101),(R u121 Z3138 121)⟩,⟨⟨Z497,Z4066,Z497,Z497⟩,Z1227,Z2053,Z3495⟩,⟨⟨Z622,(R (R Z4151 u115 115) u124 124),Z622,Z622⟩,Z1525,(R u63 Z2392 63),Z3724⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3936,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u114 Z929 114),(R u114 Z1755 114),Z2813⟩,⟨⟨Z334,Z4010,Z334,Z334⟩,Z1129,(R u110 (R u101 Z1939 101) 110),(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z517,Z4084,Z517,Z517⟩,(R (R Z1309 u25 25) u28 28),Z2170,Z3540⟩,⟨(R Z692 u16 16),Z1550,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3817⟩⟩,⟨⟨⟨Z141,Z3956,Z141,Z141⟩,(R Z986 u115 115),Z1800,(R Z2884 u64 64)⟩,⟨⟨Z404,Z4029,Z404,Z404⟩,(R u85 Z1170 85),(R u101 Z1995 101),Z3337⟩,⟨⟨Z544,Z4104,Z544,Z544⟩,Z1384,(R u110 (R u101 Z2307 101) 110),Z3615⟩,⟨(R Z748 u16 16),Z1582,Z2600,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3903,(R u65 Z22 65),(R u65 Z22 65)⟩,Z817,Z1641,(R u114 Z2686 114)⟩,⟨⟨Z178,(R Z3978 u124 124),Z178,Z178⟩,(R u21 Z1044 21),Z1867,(R u121 Z2943 121)⟩,⟨⟨Z473,Z4052,Z473,Z473⟩,Z1215,Z2035,Z3437⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4129,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1501,(R u110 Z2379 110),Z3668⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3923,(R u65 Z62 65),(R u65 Z62 65)⟩,Z883,(R u101 (R u65 Z1704 65) 101),(R Z2778 u50 50)⟩,⟨⟨Z284,Z3995,Z284,Z284⟩,(R u21 Z1086 21),Z1905,(R u110 Z3204 110)⟩,⟨⟨Z501,Z4070,Z501,Z501⟩,Z1231,Z2058,Z3506⟩,⟨⟨Z647,(R Z4156 u124 124),Z647,Z647⟩,Z1532,Z2409,Z3760⟩⟩,⟨⟨⟨Z113,Z3942,Z113,Z113⟩,Z943,Z1765,(R u63 Z2824 63)⟩,⟨⟨Z344,Z4014,Z344,Z344⟩,(R u21 Z1133 21),(R u37 Z1959 37),Z3318⟩,⟨⟨Z521,(R Z4090 u115 115),Z521,Z521⟩,(R (R Z1337 u92 92) u122 122),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3564⟩,⟨Z698,(R u63 Z1557 63),(R u110 Z2465 110),Z3825⟩⟩,⟨⟨⟨Z152,Z3961,Z152,Z152⟩,Z999,Z1818,Z2902⟩,⟨⟨(R u1 Z417 1),Z4034,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1189,(R u101 Z1999 101),Z3351⟩,⟨⟨Z548,Z4109,Z548,Z548⟩,(R Z1389 u92 92),(R u110 Z2356 110),Z3620⟩,⟨Z772,Z1591,(R (R Z2615 u49 49) u59 59),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3907,(R u65 Z27 65),(R u65 Z27 65)⟩,Z822,(R Z1653 u92 92),Z2700⟩,⟨⟨Z182,Z3983,Z182,Z182⟩,(R u85 Z1064 85),(R u37 Z1878 37),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z477,Z4056,Z477,Z477⟩,Z1219,Z2045,Z3451⟩,⟨⟨(R Z613 u108 108),Z4135,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1511,Z2383,Z3689⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3927,(R u65 Z66 65),(R u65 Z66 65)⟩,Z920,Z1727,Z2794⟩,⟨⟨(R Z298 u69 69),Z3999,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1106 85),(R u37 Z1911 37),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z505,Z4075,Z505,Z505⟩,(R u121 Z1265 121),(R u121 Z2100 121),Z3514⟩,⟨⟨(R Z665 u69 69),(R Z4162 u124 124),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1539,Z2417,Z3764⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3946,(R u65 Z118 65),(R u65 Z118 65)⟩,Z954,Z1774,(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R Z375 u16 16),Z4020,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1154,(R u37 Z1970 37),Z3323⟩,⟨⟨Z532,Z4094,Z532,Z532⟩,Z1341,(R Z2217 u108 108),Z3575⟩,⟨(R u110 Z706 110),(R u63 Z1562 63),(R u114 Z2580 114),Z3830⟩⟩,⟨⟨⟨Z158,Z3965,Z158,Z158⟩,(R Z1014 u28 28),Z1837,Z2908⟩,⟨⟨(R u65 Z447 65),Z4038,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1195,Z2017,Z3399⟩,⟨⟨Z555,Z4114,Z555,Z555⟩,Z1393,(R u110 Z2365 110),Z3641⟩,⟨Z804,(R Z1603 u127 127),Z2647,Z3881⟩⟩⟩,⟨⟨⟨⟨Z35,Z3913,Z35,Z35⟩,Z829,(R Z1657 u92 92),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z186,Z3987,Z186,Z186⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1891 101),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z489,Z4061,Z489,Z489⟩,Z1223,Z2049,Z3465⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4139,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1515,(R u63 Z2388 63),Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3931,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u114 Z924 114),(R u114 Z1750 114),Z2803⟩,⟨⟨(R Z326 u5 5),Z4006,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1110 85),(R u101 Z1935 101),Z3304⟩,⟨⟨Z512,Z4080,Z512,Z512⟩,(R u121 Z1277 121),(R (R (R Z2139 u41 41) u44 44) u46 46),Z3521⟩,⟨(R Z670 u69 69),Z1543,(R Z2434 u127 127),Z3791⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3950,(R u65 Z128 65),(R u65 Z128 65)⟩,Z968,Z1788,Z2875⟩,⟨⟨Z400,Z4024,Z400,Z400⟩,(R u85 Z1166 85),(R u101 Z1985 101),Z3328⟩,⟨⟨Z539,(R Z4098 u124 124),Z539,Z539⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2221 u108 108),Z3601⟩,⟨(R u110 Z715 110),(R u63 Z1571 63),(R (R u114 Z2589 114) u122 122),Z3858⟩⟩,⟨⟨⟨Z163,Z3969,Z163,Z163⟩,Z1027,(R Z1843 u44 44),(R u121 Z2935 121)⟩,⟨⟨Z459,(R Z4043 u115 115),Z459,Z459⟩,Z1200,Z2025,Z3424⟩,⟨⟨Z559,Z4119,Z559,Z559⟩,(R u85 Z1475 85),(R u110 Z2369 110),Z3652⟩,⟨Z808,(R (R Z1628 u28 28) u64 64),Z2655,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3900,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z813,Z1634,Z2666⟩,⟨⟨Z175,Z3975,Z175,Z175⟩,(R Z1039 u92 92),Z1863,(R u121 Z2940 121)⟩,⟨⟨Z470,Z4048,Z470,Z470⟩,Z1206,Z2031,Z3433⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4126 u115 115),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R u85 Z1490 85),(R u110 Z2375 110),Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3920,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1692 65) 101),Z2768⟩,⟨⟨Z191,Z3992,Z191,Z191⟩,(R u21 Z1081 21),(R u101 Z1898 101),Z3158⟩,⟨⟨Z498,Z4067,Z498,Z498⟩,Z1228,Z2054,Z3496⟩,⟨⟨(R Z643 u5 5),(R Z4152 u115 115),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1527,(R u63 Z2394 63),Z3756⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3937 u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,Z930,(R u114 Z1757 114),(R u63 Z2814 63)⟩,⟨⟨Z335,(R Z4011 u124 124),Z335,Z335⟩,(R u21 Z1130 21),(R u110 (R u101 Z1940 101) 110),(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z518,Z4085,Z518,Z518⟩,Z1319,Z2188,Z3545⟩,⟨(R (R Z693 u16 16) u46 46),Z1551,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3821⟩⟩,⟨⟨⟨Z149,Z3957,Z149,Z149⟩,(R Z988 u115 115),Z1809,(R Z2885 u64 64)⟩,⟨⟨Z405,Z4030,Z405,Z405⟩,Z1180,(R u101 Z1996 101),Z3339⟩,⟨⟨Z545,Z4105,Z545,Z545⟩,Z1386,(R u110 (R u101 Z2311 101) 110),Z3616⟩,⟨Z751,Z1584,Z2601,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3904,(R u65 Z23 65),(R u65 Z23 65)⟩,Z819,Z1646,(R u114 Z2689 114)⟩,⟨⟨Z179,Z3979,Z179,Z179⟩,(R u21 (R Z1059 u5 5) 21),(R Z1868 u108 108),(R u121 Z2944 121)⟩,⟨⟨Z474,Z4053,Z474,Z474⟩,Z1216,Z2042,Z3439⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z4130 u124 124),(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1503,(R u110 Z2380 110),Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3924,(R u65 Z63 65),(R u65 Z63 65)⟩,Z894,Z1712,(R u114 Z2790 114)⟩,⟨⟨Z287,Z3996,Z287,Z287⟩,(R u85 Z1103 85),(R u37 Z1906 37),(R Z3206 u122 122)⟩,⟨⟨Z502,(R Z4072 u115 115),Z502,Z502⟩,Z1232,Z2061,Z3508⟩,⟨⟨Z656,(R Z4157 u124 124),Z656,Z656⟩,Z1533,Z2412,Z3761⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3943,(R u65 Z115 65),(R u65 Z115 65)⟩,Z944,Z1770,Z2829⟩,⟨⟨Z346,Z4017,Z346,Z346⟩,(R u21 Z1141 21),(R u37 Z1960 37),Z3319⟩,⟨⟨Z522,Z4091,Z522,Z522⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2195 u44 44) u59 59),Z3566⟩,⟨Z699,Z1558,(R u110 Z2475 110),Z3826⟩⟩,⟨⟨⟨Z155,Z3962,Z155,Z155⟩,(R Z1010 u28 28),Z1819,Z2903⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4035,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,Z1190,Z2009,Z3384⟩,⟨⟨Z550,Z4110,Z550,Z550⟩,(R Z1390 u92 92),(R u110 Z2358 110),Z3632⟩,⟨Z773,Z1596,(R (R Z2616 u49 49) u59 59),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3908,(R u65 Z31 65),(R u65 Z31 65)⟩,Z823,(R Z1654 u92 92),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z183,Z3984,Z183,Z183⟩,(R u85 Z1066 85),(R u37 (R Z1888 u5 5) 37),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z480,(R Z4058 u115 115),Z480,Z480⟩,Z1220,Z2046,Z3452⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4136,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,Z1512,(R u63 Z2385 63),Z3690⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3928,(R u65 Z67 65),(R u65 Z67 65)⟩,Z921,(R Z1735 u50 50),(R u114 Z2796 114)⟩,⟨⟨Z300,Z4000,Z300,Z300⟩,(R u85 Z1107 85),(R Z1931 u46 46),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z506,(R Z4076 u124 124),Z506,Z506⟩,(R u121 Z1268 121),(R u121 Z2102 121),Z3515⟩,⟨⟨(R Z666 u69 69),Z4163,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1540,Z2421,Z3784⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3947,(R u65 Z125 65),(R u65 Z125 65)⟩,Z956,Z1775,Z2859⟩,⟨⟨(R Z378 u16 16),Z4021,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u85 Z1156 85),(R u37 Z1971 37),Z3325⟩,⟨⟨Z533,Z4095,Z533,Z533⟩,Z1358,(R Z2218 u108 108),Z3577⟩,⟨(R u110 Z710 110),(R u63 Z1563 63),(R u114 Z2583 114),Z3831⟩⟩,⟨⟨⟨Z159,Z3966,Z159,Z159⟩,(R Z1015 u28 28),(R Z1839 u44 44),Z2909⟩,⟨⟨(R u65 Z449 65),Z4039,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1196,Z2019,Z3410⟩,⟨⟨Z556,Z4115,Z556,Z556⟩,Z1447,(R u110 Z2366 110),Z3645⟩,⟨Z805,(R Z1604 u127 127),Z2652,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3915 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,Z830,(R Z1658 u92 92),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z187,Z3988,Z187,Z187⟩,Z1076,(R u101 Z1892 101),(R u121 Z3041 121)⟩,⟨⟨Z491,(R Z4062 u124 124),Z491,Z491⟩,Z1224,Z2050,Z3467⟩,⟨⟨Z618,(R Z4148 u115 115),Z618,Z618⟩,Z1516,Z2389,Z3719⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3933 u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u114 Z925 114),(R u114 Z1752 114),Z2806⟩,⟨⟨Z331,Z4007,Z331,Z331⟩,(R u85 Z1111 85),(R u110 (R u101 Z1936 101) 110),Z3305⟩,⟨⟨Z513,Z4081,Z513,Z513⟩,(R u121 Z1280 121),(R u110 Z2150 110),Z3522⟩,⟨Z671,Z1544,Z2435,Z3792⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3951,(R u65 Z129 65),(R u65 Z129 65)⟩,Z970,Z1791,(R Z2880 u64 64)⟩,⟨⟨Z401,Z4025,Z401,Z401⟩,(R u85 Z1167 85),(R u101 Z1986 101),Z3331⟩,⟨⟨Z541,Z4099,Z541,Z541⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2222,Z3602⟩,⟨Z718,(R u63 Z1572 63),(R (R u114 Z2591 114) u122 122),Z3859⟩⟩,⟨⟨⟨Z164,Z3970,Z164,Z164⟩,Z1034,(R Z1844 u44 44),(R u121 Z2936 121)⟩,⟨⟨Z460,Z4044,Z460,Z460⟩,Z1201,Z2026,Z3425⟩,⟨⟨Z560,Z4120,Z560,Z560⟩,(R u85 Z1478 85),(R u110 Z2371 110),Z3654⟩,⟨Z809,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2656,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3901,(R u65 Z19 65),(R u65 Z19 65)⟩,Z814,Z1635,Z2667⟩,⟨⟨Z176,Z3976,Z176,Z176⟩,(R Z1040 u92 92),(R Z1865 u108 108),(R u121 Z2941 121)⟩,⟨⟨Z471,Z4050,Z471,Z471⟩,Z1213,Z2033,Z3434⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4127,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1496,(R u110 Z2377 110),Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3921,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1698 65) 101),Z2769⟩,⟨⟨Z261,Z3993,Z261,Z261⟩,(R u21 Z1083 21),(R u101 Z1901 101),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z499,Z4068,Z499,Z499⟩,Z1229,Z2056,Z3500⟩,⟨⟨(R Z644 u5 5),Z4154,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1529,(R u63 Z2399 63),Z3758⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3938,(R u1 Z102 1),(R u1 Z102 1)⟩,Z936,(R u114 Z1758 114),(R u63 Z2815 63)⟩,⟨⟨Z336,(R Z4012 u124 124),Z336,Z336⟩,(R u21 Z1131 21),(R u101 Z1941 101),(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z519,Z4086,Z519,Z519⟩,Z1331,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3546⟩,⟨(R (R Z694 u16 16) u46 46),Z1553,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3823⟩⟩,⟨⟨⟨Z150,(R Z3958 u124 124),Z150,Z150⟩,Z989,(R Z1814 u115 115),Z2894⟩,⟨⟨Z406,(R Z4031 u124 124),Z406,Z406⟩,Z1182,(R u101 Z1997 101),Z3341⟩,⟨⟨Z546,(R Z4107 u115 115),Z546,Z546⟩,Z1387,(R u101 Z2317 101),Z3618⟩,⟨Z756,Z1585,Z2604,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3905,(R u65 Z25 65),(R u65 Z25 65)⟩,Z820,Z1647,Z2692⟩,⟨⟨Z180,Z3981,Z180,Z180⟩,(R u85 Z1060 85),(R Z1869 u108 108),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z475,Z4054,Z475,Z475⟩,Z1217,Z2043,Z3445⟩,⟨⟨Z596,Z4131,Z596,Z596⟩,Z1504,(R u110 Z2381 110),Z3672⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3925,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z906 u50 50),Z1723,(R u114 Z2791 114)⟩,⟨⟨Z288,Z3997,Z288,Z288⟩,(R u85 Z1104 85),(R u37 Z1908 37),(R u63 Z3231 63)⟩,⟨⟨Z503,Z4073,Z503,Z503⟩,Z1233,(R u121 Z2093 121),Z3510⟩,⟨⟨Z657,Z4158,Z657,Z657⟩,Z1537,Z2413,Z3762⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3944,(R u65 Z116 65),(R u65 Z116 65)⟩,Z945,Z1771,Z2842⟩,⟨⟨Z353,Z4018,Z353,Z353⟩,(R u21 Z1142 21),(R u37 Z1961 37),Z3321⟩,⟨⟨Z528,Z4092,Z528,Z528⟩,(R Z1339 u122 122),(R (R Z2196 u41 41) u59 59),Z3570⟩,⟨(R u110 Z701 110),Z1559,(R Z2486 u108 108),Z3828⟩⟩,⟨⟨⟨Z156,Z3963,Z156,Z156⟩,(R Z1011 u28 28),Z1822,Z2906⟩,⟨⟨(R u65 Z434 65),Z4036,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1191,Z2011,Z3388⟩,⟨⟨Z551,(R Z4111 u124 124),Z551,Z551⟩,(R Z1391 u92 92),(R u110 Z2361 110),Z3635⟩,⟨Z775,(R Z1601 u127 127),(R (R Z2618 u49 49) u59 59),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3909,(R u65 Z32 65),(R u65 Z32 65)⟩,Z825,(R Z1655 u92 92),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z184,Z3985,Z184,Z184⟩,(R u85 Z1068 85),(R u101 Z1889 101),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z484,Z4059,Z484,Z484⟩,Z1221,Z2047,Z3454⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4137,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1513,Z2386,Z3708⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3929,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u114 Z922 114),(R Z1737 u50 50),(R u114 Z2797 114)⟩,⟨⟨Z305,(R Z4003 u115 115),Z305,Z305⟩,(R u85 Z1108 85),(R u110 (R u101 Z1933 101) 110),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z507,Z4077,Z507,Z507⟩,(R u121 Z1271 121),(R u121 Z2106 121),Z3517⟩,⟨⟨(R Z668 u69 69),(R Z4165 u124 124),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1541,Z2426,Z3787⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3948,(R u65 Z126 65),(R u65 Z126 65)⟩,Z959,Z1785,Z2862⟩,⟨⟨(R Z379 u16 16),Z4022,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u85 Z1157 85),(R u37 Z1972 37),Z3326⟩,⟨⟨Z534,Z4096,Z534,Z534⟩,(R (R Z1362 u25 25) u28 28),(R Z2219 u108 108),Z3578⟩,⟨(R u110 Z712 110),(R u63 Z1566 63),(R u114 Z2586 114),Z3832⟩⟩,⟨⟨⟨Z160,Z3967,Z160,Z160⟩,Z1021,(R Z1840 u44 44),Z2910⟩,⟨⟨(R u65 Z450 65),Z4040,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1197,Z2022,Z3412⟩,⟨⟨Z557,(R Z4117 u115 115),Z557,Z557⟩,(R u21 Z1449 21),(R u110 Z2367 110),Z3649⟩,⟨Z806,Z1606,Z2653,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3916,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R u1 Z836 1) 21),Z1659,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z188,Z3989,Z188,Z188⟩,(R u21 Z1077 21),(R u101 Z1894 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z492,Z4063,Z492,Z492⟩,Z1225,Z2051,Z3488⟩,⟨⟨Z619,(R Z4149 u115 115),Z619,Z619⟩,Z1517,(R u63 Z2390 63),Z3721⟩⟩,⟨⟨⟨Z87,Z3934,Z87,Z87⟩,(R u114 Z927 114),Z1753,(R u63 Z2811 63)⟩,⟨⟨Z332,Z4008,Z332,Z332⟩,(R u85 Z1112 85),(R u101 Z1937 101),Z3306⟩,⟨⟨Z515,Z4082,Z515,Z515⟩,Z1288,(R u110 Z2161 110),Z3524⟩,⟨Z677,Z1545,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3952,(R u65 Z130 65),(R u65 Z130 65)⟩,Z979,Z1796,(R Z2881 u64 64)⟩,⟨⟨Z402,(R Z4027 u115 115),Z402,Z402⟩,(R u85 Z1168 85),(R u101 Z1987 101),Z3333⟩,⟨⟨Z542,Z4100,Z542,Z542⟩,(R (R Z1366 u28 28) u59 59),Z2276,Z3613⟩,⟨Z724,(R u63 Z1573 63),(R (R u114 Z2592 114) u122 122),Z3860⟩⟩,⟨⟨⟨Z172,Z3971,Z172,Z172⟩,(R Z1036 u92 92),Z1848,(R u121 Z2937 121)⟩,⟨⟨Z463,Z4045,Z463,Z463⟩,Z1202,Z2028,Z3427⟩,⟨⟨Z564,(R Z4121 u124 124),Z564,Z564⟩,(R u85 Z1481 85),(R u110 Z2372 110),Z3656⟩,⟨Z810,(R (R Z1630 u16 16) u64 64),Z2657,Z3897⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
