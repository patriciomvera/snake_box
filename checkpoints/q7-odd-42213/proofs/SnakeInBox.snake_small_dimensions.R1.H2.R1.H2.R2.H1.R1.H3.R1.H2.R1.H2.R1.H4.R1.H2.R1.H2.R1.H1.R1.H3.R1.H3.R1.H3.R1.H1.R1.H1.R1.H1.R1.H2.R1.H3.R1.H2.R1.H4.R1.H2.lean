import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s2720568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107724912) (lf 57349) (lf 57349)) (lf 1925295) (lf 16040714439) (lf 132507057660081)) (node (lf 96217938927759) (lf 4094074901) (lf 119311441764553) (lf 141304359002337)) (node (lf 1761439) (lf 106115691405471) (lf 69825498701915) (lf 11275468816)) (node (lf 53330676293657) (lf 14430052551) (lf 59380406452260) (lf 548899))) (node (node (node (lf 11074084997) (lf 14227955796) (lf 11074084997) (lf 11074084997)) (lf 15906218125) (lf 132506252353741) (lf 1728691)) (node (lf 15944596496403) (lf 4228358203) (lf 14967087323) (lf 3350935)) (node (lf 87421711769747) (lf 35738221944865) (lf 123710025162959) (lf 98966247473176)) (node (lf 123705863938193) (lf 14564270277) (lf 16174882985) (lf 13423149128))) (node (node (node (lf 1630343) (lf 138553498501216) (lf 1630343) (lf 1630343)) (lf 1450033) (lf 5839151123) (lf 16980599003)) (node (lf 99516339626131) (lf 68723839311901) (lf 53332555767837) (lf 3178813)) (node (lf 121506840682645) (lf 565315) (lf 53332689952801) (lf 11275567132)) (node (lf 95119098552453) (lf 5436448837) (lf 68727060930605) (lf 123157382692916))) (node (node (lf 110511187435657) (lf 132504104607889) (lf 8117540287063797563540) (lf 9335178535360133824700)) (node (lf 7822230218758660702340) (lf 139101174472861) (lf 123709890928845) (lf 3211615)) (node (lf 35736342749213) (lf 97926090784102505085681668) (lf 141302345441441) (lf 98966650126366)) (node (lf 1433767) (lf 8707854109071898083468) (lf 13503521126143666798638) (lf 131954281152576)))) (node (node (node (node (lf 1106053) (lf 116561655005256) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 53331750412361) (lf 1007699)) (node (lf 114910844559497) (lf 846776247694688404) (lf 119311441666201) (lf 141304358772929)) (node (lf 18143619751945) (lf 17114341567) (lf 69825498701903) (lf 109960827043856)) (node (lf 88521357631633) (lf 7896134315035445444742) (lf 130307497435301) (lf 14362001443))) (node (node (node (lf 13221601413) (lf 139652204838996) (lf 13221601413) (lf 13221601413)) (lf 7449485359) (lf 132505178546321) (lf 16980549813)) (node (lf 15944596496389) (lf 12685107379) (lf 14967070875) (lf 3326241)) (node (lf 120409073885339) (lf 141300197744829) (lf 140202699612375) (lf 109961363914776)) (node (lf 123708011454617) (lf 12175328519692063703106) (lf 909419) (lf 15302197348))) (node (node (node (lf 40133315338245) (lf 131956697071716) (lf 40133315338245) (lf 40133315338245)) (lf 106114751783081) (lf 14698602707) (lf 2072701)) (node (lf 99516339658901) (lf 95507501207548606221221916) (lf 51132995575837) (lf 3178821)) (node (lf 8117414157133615939724) (lf 1614019) (lf 53332622835744) (lf 109961632350236)) (node (lf 99517413499013) (lf 7315497029) (lf 110016824868412175078228012) (lf 131953475846196))) (node (node (lf 7379454317793767399556) (lf 1466419) (lf 9003002018649834291348) (lf 69827176546366)) (node (lf 14429659283) (lf 139100905906333) (lf 123709890863261) (lf 3211631)) (node (lf 53328528793625) (lf 117111478853765) (lf 9445746397716005191840) (lf 116558836432926)) (node (lf 11879653543) (lf 7449747535) (lf 140203907735727) (lf 14227767363)))) (node (node (node (node (lf 1597575) (lf 13422649416) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 62128917192777) (lf 2056437)) (node (lf 7674638256168252833928) (lf 9002857884217955877012) (lf 123709622395033) (lf 141303419248833)) (node (lf 14563877013) (lf 12819325087) (lf 69825364451359) (lf 15771762704)) (node (lf 106113677910169) (lf 43985364631620) (lf 130857051930790) (lf 1925155))) (node (node (node (lf 7231862348606289805445) (lf 15772336214) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702671) (lf 8855446076609906966672) (lf 2056315)) (node (lf 29139004465157) (lf 9224227824150620029082) (lf 53332555817045) (lf 3162411)) (node (lf 981886983952621714) (lf 141300197728433) (lf 122609976598687) (lf 125354526933016)) (node (lf 303139) (lf 1925325) (lf 1958123) (lf 16912810108))) (node (node (node (lf 92919001325703) (lf 16108052592) (lf 92919001325703) (lf 92919001325703)) (lf 106114751766697) (lf 51132995624981) (lf 68727664902236)) (node (lf 117110136316053) (lf 103916399665309) (lf 105181121531399715726917660) (lf 3162443)) (node (lf 423355959239458830) (lf 1613893) (lf 123710025179297) (lf 125354795368476)) (node (lf 1026915284316102788) (lf 15906513101) (lf 132507057627309) (lf 13087801408))) (node (node (lf 112710479126669) (lf 1482931) (lf 5839142982) (lf 141304358756543)) (node (lf 1253511) (lf 1564735) (lf 139103053717661) (lf 3252619)) (node (lf 18143888220177) (lf 8412670172896167502018) (lf 1859683) (lf 10604077086)) (node (lf 876589) (lf 7449862223) (lf 62129856946257) (lf 15033172035)))) (node (node (node (node (lf 4630683653) (lf 139651399532616) (lf 4630683653) (lf 4630683653)) (lf 11611185293) (lf 123709085573321) (lf 2056403)) (node (lf 10403094675) (lf 532533) (lf 6376104027) (lf 3227907)) (node (lf 119307817394325) (lf 17114325167) (lf 69825364353055) (lf 85772107743256)) (node (lf 88521223381137) (lf 114912455614661) (lf 1974441) (lf 12080971828))) (node (node (node (lf 1122439) (lf 125359358771296) (lf 1122439) (lf 1122439)) (lf 12819226767) (lf 5839167571) (lf 8523833435)) (node (lf 83417800140907063963435012) (lf 68723570860085) (lf 51133398294557) (lf 3277107)) (node (lf 51129505521685) (lf 9445602264933595480224) (lf 9371950412022486253726) (lf 138548666662936)) (node (lf 55528894341157) (lf 1794243) (lf 68727060930661) (lf 13087703092))) (node (node (node (lf 92919001325701) (lf 17047576702) (lf 92919001325701) (lf 92919001325701)) (lf 132504104607917) (lf 46734747664404) (lf 9445872513900345131228)) (node (lf 117110136283269) (lf 106115557138589) (lf 123709890977949) (lf 3293515)) (node (lf 8191210140627843104910) (lf 46734143692805) (lf 141302345474257) (lf 138548935098396)) (node (lf 11745435815) (lf 13758931085) (lf 9298226494919463764140) (lf 123158187999296))) (node (node (lf 918828891648401540) (lf 1466515) (lf 14967054551) (lf 1153061709118423230)) (node (lf 14429708435) (lf 69823216705567) (lf 9298167940976811278492) (lf 3309947)) (node (lf 53328528777233) (lf 47833655336967) (lf 59930162520133) (lf 139648580960286)) (node (lf 1433773) (lf 14966989007) (lf 62129655382064) (lf 876611))))) (node (node (node (node (node (lf 286725) (lf 16912449603) (lf 286725) (lf 286725)) (lf 128655344124076) (lf 16040845519) (lf 17248952529)) (node (lf 113810124972175) (lf 33538661720085) (lf 119311441764505) (lf 141304359002305)) (node (lf 1761415) (lf 140200686117051) (lf 53332690001999) (lf 98965710602256)) (node (lf 53330676293649) (lf 118210990497927) (lf 130307497681061) (lf 1597475))) (node (node (node (lf 13221568645) (lf 15772319828) (lf 13221568645) (lf 13221568645)) (lf 8707709976289488437388) (lf 123709085556881) (lf 1126034062429536434)) (node (lf 46730922074131) (lf 4094124083) (lf 14832853203) (lf 3211529)) (node (lf 102815008792731) (lf 292768064666468384) (lf 140202833862871) (lf 105563317338136)) (node (lf 123708011454621) (lf 14564335817) (lf 131956697792680) (lf 14228455508))) (node (node (node (lf 1122313) (lf 139653010145376) (lf 1122313) (lf 1122313)) (lf 62125695688721) (lf 14430150867) (lf 16980598971)) (node (lf 117108525670547) (lf 68723570810925) (lf 68725987057741) (lf 3309885)) (node (lf 6936696433977169445004) (lf 581699) (lf 53332622934096) (lf 98966515908636)) (node (lf 99517145063557) (lf 6241787981) (lf 68726792429645) (lf 125356405981236))) (node (node (lf 110512261243017) (lf 7084346957107568115856) (lf 9003002018649834406036) (lf 9445872510601273245884)) (node (lf 7822230220957885309060) (lf 103915996946589) (lf 139103322218709) (lf 3318163)) (node (lf 53328528793629) (lf 97926681079912863791333380) (lf 141302345375905) (lf 105563719991326)) (node (lf 1368199) (lf 1695823) (lf 13503584176538449985582) (lf 138551351017536)))) (node (node (node (node (lf 1204357) (lf 117661166649416) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 62127843434569) (lf 1007667)) (node (lf 6493974569610265067656) (lf 1098981675319574692) (lf 123709622493385) (lf 141304224686305)) (node (lf 17593863929864) (lf 106115691307167) (lf 69825498701855) (lf 116557896908816)) (node (lf 106113677910173) (lf 1646665) (lf 9003074083391570215076) (lf 15033172003))) (node (node (node (lf 11074183301) (lf 123159664394326) (lf 11074183301) (lf 11074183301)) (lf 7449600047) (lf 132506252353681) (lf 16443547861)) (node (lf 46731190542357) (lf 12685107355) (lf 14698569883) (lf 3227941)) (node (lf 102815008776339) (lf 106115691323553) (lf 122610245099679) (lf 116558433779736)) (node (lf 123708011454609) (lf 1695949) (lf 876643) (lf 1376363))) (node (node (node (lf 40133852274697) (lf 138553766936676) (lf 40133852274697) (lf 40133852274697)) (lf 132503030849705) (lf 14698569875) (lf 68727732019293)) (node (lf 117108525703317) (lf 106115557187765) (lf 68725718556701) (lf 3227973)) (node (lf 8117414157133615890572) (lf 1630403) (lf 53332488618016) (lf 116558702215196)) (node (lf 125906229502117) (lf 7315628109) (lf 139104396091621) (lf 138550545711156))) (node (node (lf 1155085) (lf 3959857203) (lf 1761367) (lf 69827176415294)) (node (lf 10671562887) (lf 7084401006900703232156) (lf 139103322218653) (lf 3285391)) (node (lf 35736342749201) (lf 125908377247941) (lf 9445746397716005126304) (lf 117658348077086)) (node (lf 11879653541) (lf 6375989319) (lf 17114718415) (lf 14228676692)))) (node (node (node (node (lf 1597587) (lf 15772221512) (lf 1597587) (lf 1597587)) (lf 11879686285) (lf 53331750363153) (lf 2007267)) (node (lf 1204243) (lf 1098981675319459988) (lf 1008925627905638600) (lf 1157564759124345056)) (node (lf 10805780617) (lf 17114325179) (lf 69825364418639) (lf 131951059927056)) (node (lf 123705863954585) (lf 40136872591368) (lf 1876169) (lf 16107044899))) (node (node (node (lf 1105927) (lf 131955757547606) (lf 1105927) (lf 1105927)) (lf 16040468655) (lf 8855446076609906933904) (lf 8523849851)) (node (lf 46731190509573) (lf 1548349) (lf 68725987057755) (lf 3244331)) (node (lf 1286173) (lf 869299194305052832) (lf 140202699579551) (lf 10201423896)) (node (lf 417827) (lf 1695939) (lf 1925347) (lf 17047027838))) (node (node (node (lf 110512261111943) (lf 16912449643) (lf 110512261111943) (lf 110512261111943)) (lf 97318390276241) (lf 51132995510293) (lf 68727664902204)) (node (lf 99516339626117) (lf 139100906021045) (lf 105181121517887267174711324) (lf 3195211)) (node (lf 10805829787) (lf 46734412161093) (lf 141302345490593) (lf 10469859356)) (node (lf 1026919682631049348) (lf 14027432077) (lf 139104127590605) (lf 109964048269376))) (node (node (lf 112711552868493) (lf 12550840499) (lf 6308945990) (lf 140203773386943)) (node (lf 14429659271) (lf 69823350956091) (lf 139103053652125) (lf 3162491)) (node (lf 35736342732825) (lf 8412634141899923931268) (lf 13060772240729089523746) (lf 15771877406)) (node (lf 483363) (lf 7449731087) (lf 62129789829200) (lf 15033983072)))) (node (node (node (node (lf 2508919334607006007301) (lf 117661971955796) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 15906218149) (lf 114912858284177) (lf 2056371)) (node (lf 14161191059) (lf 434201) (lf 8255152219) (lf 3252619)) (node (lf 972865490711117960) (lf 17114325151) (lf 105785658228184424664121374) (lf 86871619387416)) (node (lf 106113677893785) (lf 14027399367) (lf 1646761) (lf 12886278208))) (node (node (node (lf 11208302727) (lf 15033262176) (lf 11208302727) (lf 11208302727)) (lf 16040583343) (lf 6107603027) (lf 8523833403)) (node (lf 86321931657363) (lf 68723570860061) (lf 68725718605853) (lf 3309875)) (node (lf 51131384602653) (lf 1153027620231053472) (lf 1843297) (lf 139648178307096)) (node (lf 55528894275589) (lf 1925339) (lf 62129722662989) (lf 109963242962996))) (node (node (node (lf 110511187370117) (lf 138554572243056) (lf 110511187370117) (lf 110511187370117)) (lf 106114751733905) (lf 50583239688212) (lf 9445872513900345131196)) (node (lf 6641530511650192507012) (lf 139101174472885) (lf 139103053766869) (lf 3342667)) (node (lf 1318945) (lf 55530236715013) (lf 123709890896033) (lf 139648446742556)) (node (lf 11342766215) (lf 15906611405) (lf 1957999) (lf 125357211287616))) (node (node (lf 918828892453732493) (lf 12550824083) (lf 14967038151) (lf 1153061708313116862)) (node (lf 1761427) (lf 69823216607263) (lf 9298167940976408625308) (lf 83572547584016)) (node (lf 53330676293661) (lf 12027628456416746422278) (lf 59380406698052) (lf 1376291)) (node (lf 1532077) (lf 16040730831) (lf 132507192107217) (lf 1925187))))) (node (node (node (node (node (lf 155655) (lf 16913031292) (lf 155655) (lf 155655)) (lf 1417261) (lf 16040714383) (lf 9445818464107209818288)) (node (lf 927837190414786694) (lf 270245118056103956) (lf 123709622509769) (lf 141304358904033)) (node (lf 963857191877623942) (lf 12953575599) (lf 69825498701911) (lf 105562780467216)) (node (lf 87045020344130017658339344) (lf 14430101703) (lf 15906676901) (lf 13422362659))) (node (node (node (lf 10000375941) (lf 131955623329876) (lf 10000375941) (lf 10000375941)) (lf 1433647) (lf 132506252353737) (lf 16980549861)) (node (lf 46731190509587) (lf 8254890043) (lf 16846135515) (lf 3326229)) (node (lf 120407194837147) (lf 106115691421873) (lf 140202833862863) (lf 10201096216)) (node (lf 106113677861009) (lf 7969930299079227113608) (lf 1925227) (lf 14362673238))) (node (node (node (lf 13745036271623) (lf 15301697636) (lf 13745036271623) (lf 13745036271623)) (lf 62125695672337) (lf 14698586323) (lf 17114816731)) (node (lf 117110136283283) (lf 68723570810909) (lf 68725987057693) (lf 3309887)) (node (lf 8117288054694580748428) (lf 680003) (lf 436900847076114464) (lf 105563585773596)) (node (lf 125906229469349) (lf 7315529805) (lf 68726792429613) (lf 12080472116))) (node (node (lf 7379382255801213173892) (lf 8855301943827497320616) (lf 9002984002601856041108) (lf 2089087)) (node (lf 10671562899) (lf 139100905971885) (lf 123709890928797) (lf 3309923)) (node (lf 18144022437905) (lf 117111747322053) (lf 9445746397716005191888) (lf 13087522846)) (node (lf 97318121824421) (lf 5436465223) (lf 17114734831) (lf 139650862661696)))) (node (node (node (node (lf 1597573) (lf 123158724870216) (lf 1597573) (lf 1597573)) (lf 7315365933) (lf 62128917192783) (lf 811091)) (node (lf 7674566190327676371080) (lf 1098981675319574676) (lf 123709622493337) (lf 141304224686273)) (node (lf 10805780629) (lf 140200686117039) (lf 69825364451415) (lf 117657408552976)) (node (lf 123705863954589) (lf 44535120453701) (lf 1958055) (lf 15301640227))) (node (node (node (lf 13221666949) (lf 125358687682646) (lf 13221666949) (lf 13221666949)) (lf 11879702695) (lf 8855446076609906966728) (lf 16443547829)) (node (lf 46730922074117) (lf 16845873339) (lf 9224371956933029675162) (lf 3260709)) (node (lf 837756402579759250) (lf 141300197744817) (lf 140202699612319) (lf 117657945423896)) (node (lf 7084274890716363292816) (lf 1679555) (lf 1007723) (lf 1925288))) (node (node (node (lf 9739988966106397196292) (lf 139653278580836) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 106114751783057) (lf 1744981) (lf 68727732019261)) (node (lf 99516071190661) (lf 106115557187741) (lf 68725718491165) (lf 3227975)) (node (lf 1302559) (lf 1728707) (lf 123710025212113) (lf 117658213859356)) (node (lf 125906229436549) (lf 14027432133) (lf 139104396091597) (lf 139650057355316))) (node (node (lf 86321394720901) (lf 3557187603) (lf 51682885648454) (lf 69826371108926)) (node (lf 1302681) (lf 9298023808194401632412) (lf 139103053717709) (lf 3309935)) (node (lf 53328528793617) (lf 117111747289221) (lf 9445746397715736690848) (lf 123155906297886)) (node (lf 11342749833) (lf 7449731143) (lf 17114718383) (lf 14362001475)))) (node (node (node (node (lf 106662426886276) (lf 131954818023496) (lf 106662426886276) (lf 106662426886276)) (lf 15906250925) (lf 62127843385361) (lf 2007251)) (node (lf 3422724115) (lf 1564839) (lf 977398781112287384) (lf 1157563658807279808)) (node (lf 14563942553) (lf 140200551866527) (lf 52232641437727) (lf 138548129792016)) (node (lf 106113677910161) (lf 43985364631560) (lf 1876137) (lf 16912449571))) (node (node (node (lf 4764803079) (lf 138552827412566) (lf 4764803079) (lf 4764803079)) (lf 12819226791) (lf 8855446076609772716176) (lf 8389615707)) (node (lf 46732801187861) (lf 35738222026781) (lf 53332555816989) (lf 3309867)) (node (lf 51129237069845) (lf 1153027620231151792) (lf 8265145767599913156766) (lf 15771828248)) (node (lf 811043) (lf 1794255) (lf 2056427) (lf 105565196386356))) (node (node (node (lf 84122371432581) (lf 16913358972) (lf 84122371432581) (lf 84122371432581)) (lf 132503030833321) (lf 50583239802948) (lf 68727664771132)) (node (lf 117108525670533) (lf 139100906021021) (lf 123709890978005) (lf 3244363)) (node (lf 14966595743) (lf 55530505183301) (lf 123709890961617) (lf 15771861020)) (node (lf 11745435815) (lf 14832738501) (lf 139104127590573) (lf 116561118134336))) (node (node (lf 95118293049477) (lf 12148170899) (lf 119311441748167) (lf 1153061709118554334)) (node (lf 1761433) (lf 69823350956079) (lf 9298167940976811344076) (lf 3187075)) (node (lf 53328528777241) (lf 1630279) (lf 1876195) (lf 131951999451166)) (node (lf 876603) (lf 4058707078566841466894) (lf 62129789829168) (lf 15301640259)))) (node (node (node (node (lf 9463472261) (lf 123159530176596) (lf 9463472261) (lf 9463472261)) (lf 12684992653) (lf 123709085573265) (lf 1859795)) (node (lf 1269907) (lf 532505) (lf 8255168603) (lf 3293443)) (node (lf 50029859676187) (lf 140200551768223) (lf 123710025195735) (lf 10200834072)) (node (lf 123705863938201) (lf 114912455614601) (lf 16175112361) (lf 1376323))) (node (node (node (lf 1171591) (lf 15772418144) (lf 1171591) (lf 1171591)) (lf 16040452239) (lf 5704933395) (lf 114248139091603012690067514)) (node (lf 99516071190675) (lf 68723839311925) (lf 53332555767885) (lf 3227961)) (node (lf 88521223397525) (lf 1153027620096835744) (lf 53332690051153) (lf 86871887822876)) (node (lf 10773132750418740527108) (lf 1053962173398220994) (lf 62129722662957) (lf 116560312827956))) (node (node (node (lf 110512261111941) (lf 139654083887216) (lf 110512261111941) (lf 110512261111941)) (lf 132504104607913) (lf 119311307530389) (lf 9445872513900345000124)) (node (lf 7822122132367603810436) (lf 106115557073053) (lf 121510733455517) (lf 3178845)) (node (lf 18144022470681) (lf 55531042086981) (lf 141302345474209) (lf 10603487262)) (node (lf 1384615) (lf 14832738445) (lf 69826572574799) (lf 12885778496))) (node (node (lf 17043571204103) (lf 1482805) (lf 999917878962176198) (lf 1148555359906676926)) (node (lf 1302663) (lf 11732417495893935505438) (lf 1826911) (lf 85771570872336)) (node (lf 35736342700049) (lf 12027664488512300269574) (lf 59380406698020) (lf 12080021539)) (node (lf 1925293) (lf 14027448463) (lf 132507192107185) (lf 1597547))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17047249022) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094042157) (lf 1712209) (lf 1007715)) (node (lf 927837191354310790) (lf 103915996881045) (lf 123709622509721) (lf 141304358904001)) (node (lf 1253401) (lf 12953575583) (lf 53332690001951) (lf 13087408144)) (node (lf 88521357631641) (lf 13893165191) (lf 15369543845) (lf 14227767331))) (node (node (node (lf 11074117765) (lf 138552693194836) (lf 11074117765) (lf 11074117765)) (lf 4228259887) (lf 123709085524113) (lf 16980549845)) (node (lf 46732801122323) (lf 12819341499) (lf 14832853147) (lf 3326235)) (node (lf 120407060603027) (lf 106115691421857) (lf 140202833862815) (lf 13087473688)) (node (lf 123705863905425) (lf 876623) (lf 893035) (lf 15033761888))) (node (node (node (lf 40133315338247) (lf 15772450916) (lf 40133315338247) (lf 40133315338247)) (lf 62126769446929) (lf 14295916691) (lf 17114816699)) (node (lf 86321931657349) (lf 68723570745373) (lf 68725718556749) (lf 3350935)) (node (lf 8117414157133615939732) (lf 811075) (lf 53332622934048) (lf 13087506460)) (node (lf 125905424130181) (lf 6241755205) (lf 110016382146554406048989228) (lf 15772057652))) (node (node (lf 7379454317793767399558) (lf 8855234388183685070992) (lf 9003002017000365523092) (lf 69827176546398)) (node (lf 1253523) (lf 139100905971869) (lf 139103322218701) (lf 3309933)) (node (lf 35736342749209) (lf 125908377215173) (lf 8302034753247350751392) (lf 109961766567966)) (node (lf 11342766245) (lf 6376005711) (lf 140203907735759) (lf 13423370312)))) (node (node (node (node (lf 1204359) (lf 125357748158536) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 62128917192781) (lf 67076786634802)) (node (lf 7674638256168252850312) (lf 1098977826827436180) (lf 119311307448473) (lf 141304224555201)) (node (lf 10268876937) (lf 140200686117023) (lf 52232909938719) (lf 125353990062096)) (node (lf 88521357598865) (lf 44535120453641) (lf 16040648871) (lf 876579))) (node (node (node (lf 13221798021) (lf 14362173526) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 8855378520966094717072) (lf 16443416757)) (node (lf 46732801155093) (lf 12819325083) (lf 1810525) (lf 3309861)) (node (lf 981871590655615122) (lf 106115557105825) (lf 140202699579599) (lf 123155503644696)) (node (lf 8264866511433774596240) (lf 1794253) (lf 1941739) (lf 16107503728))) (node (node (node (lf 92918464454791) (lf 16107044971) (lf 92918464454791) (lf 92918464454791)) (lf 132504104607919) (lf 51132995625029) (lf 68726792364093)) (node (lf 117108257235077) (lf 139101174472891) (lf 105180088500219139439820828) (lf 3260743)) (node (lf 279240771163602958) (lf 1859779) (lf 123710025212065) (lf 123155772080156)) (node (lf 1026919682631073957) (lf 14832771277) (lf 139104396091565) (lf 12885450816))) (node (node (lf 95118293082253) (lf 11289668610479358230546) (lf 6308946002) (lf 141304358887615)) (node (lf 14429708441) (lf 9298010295745849426076) (lf 121510330736797) (lf 3342703)) (node (lf 53330676293663) (lf 125908377182341) (lf 9445746396616225063072) (lf 125354929586206)) (node (lf 792726454291169416) (lf 5302181903) (lf 1974385) (lf 14362894422)))) (node (node (node (node (lf 1089541) (lf 138551887888456) (lf 1089541) (lf 1089541)) (lf 12684992677) (lf 62128917192721) (lf 2007219)) (node (lf 1220755) (lf 12752142502) (lf 1008925627905540248) (lf 3195139)) (node (lf 14563877001) (lf 12819226783) (lf 69825364418591) (lf 139647641436176)) (node (lf 123708011454623) (lf 43985364615176) (lf 1974473) (lf 17046683683))) (node (node (node (lf 4764852231) (lf 139652339056726) (lf 4764852231) (lf 4764852231)) (lf 16040452263) (lf 1728595) (lf 8389615675)) (node (lf 46732801122309) (lf 68723839311931) (lf 68725718605909) (lf 3326251)) (node (lf 33537319477269) (lf 1153027620231151776) (lf 9371954918371161129118) (lf 131951596797976)) (node (lf 1351717) (lf 1925327) (lf 1941613) (lf 12080144436))) (node (node (node (lf 92918464454789) (lf 17046683755) (lf 92918464454789) (lf 92918464454789)) (lf 106114751766673) (lf 50583239802900) (lf 68726725247036)) (node (lf 117110136348821) (lf 106115557138605) (lf 139103322218715) (lf 3260747)) (node (lf 12819095695) (lf 55531042054213) (lf 141302345474265) (lf 131951865233436)) (node (lf 96218610196615) (lf 15906480325) (lf 8855504637150434525356) (lf 117660629778496))) (node (node (lf 112711552966797) (lf 1532083) (lf 122610110881991) (lf 1153061709118554302)) (node (lf 1302675) (lf 69823350956063) (lf 9298167940976811344028) (lf 3219847)) (node (lf 35736342732817) (lf 47834058006599) (lf 1876069) (lf 138549069316126)) (node (lf 10994736881380318609442) (lf 14027448519) (lf 62129789599792) (lf 15302418532)))) (node (node (node (node (lf 10000343173) (lf 125358553464916) (lf 10000343173) (lf 10000343173)) (lf 15906349229) (lf 123709085556937) (lf 1859763)) (node (lf 1220629) (lf 171528109326360) (lf 4501428942933745877018) (lf 3326211)) (node (lf 10404369013426366930962) (lf 1581121) (lf 140202833862875) (lf 11275534360)) (node (lf 106113677893777) (lf 14564270279) (lf 15369576617) (lf 1597608))) (node (node (node (lf 1368199) (lf 131956428636256) (lf 1368199) (lf 1368199)) (lf 8781505959783715618958) (lf 6107619411) (lf 17114833147)) (node (lf 117108257235091) (lf 68723839311917) (lf 68725987057749) (lf 3326265)) (node (lf 103914654638235) (lf 1597507) (lf 53332690051105) (lf 10469269532)) (node (lf 99517413531813) (lf 1679437) (lf 68727060930637) (lf 117659824472116))) (node (node (node (lf 92919001391241) (lf 139654889193596) (lf 92919001391241) (lf 92919001391241)) (lf 132503030800529) (lf 9003002018649834406084) (lf 9445872513899808129212)) (node (lf 7822230220957885309074) (lf 139101174472877) (lf 139103053766813) (lf 3277149)) (node (lf 18144022470673) (lf 55531042021381) (lf 141302345441489) (lf 11275583518)) (node (lf 11342766215) (lf 15906480269) (lf 69826572574767) (lf 15772155968))) (node (node (lf 87420906365063) (lf 33538661834773) (lf 123709622509781) (lf 141304359002353)) (node (lf 14429708423) (lf 12953575611) (lf 53332690034775) (lf 86871082516496)) (node (lf 53328528744465) (lf 118211393167559) (lf 55531914428452) (lf 12885426211)) (node (lf 1532079) (lf 14966972615) (lf 16175177937) (lf 1925315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4a31ec5ad0c79 0xb8c144c2890c2e 0xa22430c0d30392 0x19aa431c0d30386) (w 0x10e423748658c66 0x85c10c814290cf 0x1944304845490d3 0xc0c186820290d7)) (q (w 0x21b6304866a8607 0x197a437c6890add 0x11ca32fc6630c22 0xb6414646638a0e) (w 0x21ce261854690e3 0x19d2042c23d0109 0xb41b9423d8c32 0x196422f84630b96))) (q (q (w 0x21d622286270c82 0x4f609e80990259 0x5140a582ab0261 0x11a430a846090ef) (w 0x196430c846288c3 0x18fc32c44698c4e 0x10e422b48798c4e 0x21f6319865490f7)) (q (w 0x21fe07280eb0029 0x364440c36908c9 0x1f8c0cb87769107 0xc2c10148859082) (w 0x123c3de48878602 0x1a0c32e48898f76 0x344231488b8c7e 0x6a40c8876c911b)))) (q (q (q (w 0x1e8c24687a6911f 0x224e31f865c9123 0x225616d86291115 0x1a0431f82e50cb9) (w 0x22662f28676912f 0x1f5244dc60d0afd 0x1f4a44ec7d3091e 0x22863cd889f8b36)) (q (w 0x228e394859b0e3d 0x199a452c6330ccd 0x22a623688a78c12 0x1f62455c36508bd) (w 0x210a456c7d30922 0x1db2457c8190922 0x196a458c7670922 0x18bc44648b38c7e))) (q (q (w 0x22de3408892916b 0x1cf245cc6430561 0x3443a548bb8336 0x94410148bd8e86) (w 0x230612e833c917f 0x15ba461c3df0cc1 0x3443cc48c5884a 0x189c3de48c78f46)) (q (w 0x34441248c98c52 0x1b8c36c48cb8f92 0x23360fb83a90d6a 0x233e06282750519) (w 0xfbe1f783f31151 0x521f9c25d0669 0x6fc14448a98706 0x234e16d865c91a3))))) (q (q (q (q (w 0xc3c19d48d58c52 0x1a8435b48d78322 0x18a432e46b783ee 0x190c10148d985ce) (w 0x32406587bc91b7 0x189c23148bd917a 0x9c414648dd89e2 0x2386107820291bf)) (q (w 0x189c471c2e70519 0xc4c10148e581ae 0x1f040d487b491cf 0x22a61a588a891d3) (w 0x23ae40e81a90fa9 0x23b641581a90fad 0x23be0ce819b0fb1 0x1db2478c5530cb9))) (q (q (w 0x19aa479c19d030e 0x190425646398c72 0x1ad635a81f691eb 0x49e22581270959) (w 0x19e2225c25d0675 0x32408d48f78c22 0x1d9400a48f98336 0x3bc07980e90ecb)) (q (w 0x1fbc43f876a81e7 0x18a447140f381e6 0x39c00a487f84e2 0xcf2471c80701e2) (w 0x195a47dc19b05c2 0x8b419948fd8b72 0x31c08d48ff846a 0x240e0b7871a9203)))) (q (q (q (w 0x1a62482c63f0ce9 0x1c35989078de2 0xb4c17282029213 0x1c48386d49217) (w 0x1bc436a49078752 0x243e303857c921b 0x244609284df0959 0xb5616a82e90405)) (q (w 0x15ea34fc6a10d3d 0x244e22a86a18c1a 0x21fa48ac2770c45 0x34c43f49178182) (w 0x246e31986509233 0x1f4a48ec2ff066d 0x152a48fc7db06ae 0x191c10149218822))) (q (q (w 0xcec16e88869247 0x1522492c18b067a 0xd5c22a4927882e 0x24ae05587429253) (w 0x1a6634d8699000d 0x8d611a822d0669 0x1a6e3dd83570f85 0xa2a496c3c90ca1)) (q (w 0x9c43e3492f84e2 0x24ce17886689263 0x7da49ac25b0121 0x72c49749099212) (w 0x1ace35981f6926f 0x15ea49cc1dd0f41 0x7743cd493b8c0e 0x1b5636a83a8927b)))))) (q (q (q (q (q (w 0x237a49fc2cb0405 0xb44101494185b2 0x1f7c3a282d185c6 0x251630486549287) (w 0xd5c1c8494788aa 0x252e015828c9293 0x24aa4a6c2170519 0x105c384492b815e)) (q (w 0x182c335494f8822 0x254e183833292a3 0x151a4aac4c108ad 0x5d42a349578982) (w 0x256e184867692b3 0xcca491c5b51245 0x9dc158495d832a 0x258631f867692bf))) (q (q (w 0x51a4b1c31b0cf9 0xdbc23049658242 0x1e9428287b292cf 0x25ae18a867c92d3) (w 0x10b24b6c0ed0ec1 0xf4e047808b07a6 0x151a4b7c4f108c5 0x16e4328497182c6)) (q (w 0x1704161865292e7 0x191c189867c92eb 0x25ae323896a92ef 0x24fa4bcc0630235) (w 0x85c176493f85ae 0x25ee2218464842f 0x25f628b82f70cd5 0x24fa4bfc15b0121)))) (q (q (q (w 0x260619d8337049a 0x2ac4c1c4cb10f5 0x261e04b80dc930b 0x196c30d820f0515) (w 0x2040474989842a 0x263626584569317 0x263e00580090209 0x80a4c8c617052d)) (q (w 0x84413349938bda 0x265619d83370466 0x24ba4cbc52108f9 0x147423e494b9296) (w 0x83c14449998892 0x1634302499b867a 0xc2429186788c0b 0xb6c42a893e933b))) (q (q (w 0xb3416e8202933f 0x26862938678859b 0xa2a4d1c91f08b1 0x26960fd827303a2) (w 0x7424d3c1b70511 0x8414749a9805e 0xcea4d5c0cd0236 0xc1416649ad849e)) (q (w 0x24724d7c33b067a 0x9641278203059a 0x16c480491d935e 0x26ce265887c9363) (w 0x16e432949b5858a 0x176c1ba8590936f 0x26ee203856e9373 0xa5a4dec2f110c9))))) (q (q (q (q (w 0x26fe18486770b1a 0x20d442f85170eed 0xa3415382169383 0x3241444217851e) (w 0x8b6116833a9387 0x271616b893f110e 0xcdc19e8257110d 0x8fe040823e938f)) (q (w 0x24fc4e28887049a 0xcf24e2c9c705ae 0xc34181893f04ae 0xa324e4c1ab1302) (w 0x96410149cb8c36 0xcdc19e82ff060a 0x273e0f08296939b 0xac24e8c2ff0405))) (q (q (w 0xc2414b49d38246 0x275e1a8857e93ab 0x276600f80210511 0x26724edc09f134d) (w 0x145c432499d8d12 0x238611788e093bb 0xcf4146829304e6 0x277e06884648527)) (q (w 0x16024c5c3311315 0x145c43349e1934e 0x184c30f828a93c7 0x279e20a839693cb) (w 0x184e309861f051d 0xcec4f4c2330ced 0x1a7c00349eb8606 0x27b6127893e8d3f)))) (q (q (q (w 0x8b6182822d052d 0x3d44e088671069 0xc1449f49ef81da 0x1da24f8c33d0676) (w 0xc6447349f38a2e 0x27d6265865491cf 0x84413181ff05d9 0x18b40e6828e84c7)) (q (w 0x27e611b829693ef 0x27ee31f83190cee 0x269a4a6c94d051d 0xbc414b49a78566) (w 0x27fe20a85f893fb 0x27ec48581110519 0x280613886810c52 0x280e13889fb1215))) (q (q (w 0x1dd2502c9230ced 0x221c19d4a078b72 0xfc14b4a09832e 0x283627184629417) (w 0x283e16f82cf0405 0xbba508c0b51319 0x2582509c1f903fe 0x19da50aca0f0466)) (q (w 0x8b41198a178c36 0x286e01184649433 0x248a50ec63312f9 0x287e33d86790bd2) (w 0x1b2e1d4890d0d95 0x16e42df890d86c6 0x26a64d4828e9443 0x11a431085cf0b96))))))) (q (q (q (q (q (q (w 0x1234271888d08c2 0x16242eb4a2381a2 0x18841eb828f129a 0x138c446846108d2) (w 0x11a2446c0d1091a 0x1234271888d0b5e 0x2732234ca2301a2 0xcf2446c9f113da)) (q (w 0x196a4f6c2d704b2 0xa34149861b0b5e 0x212a149c2db066e 0x7424f8c81706ae) (w 0x212511c0270432 0xd2c1c44085880a 0xdc61a483708713 0x175a1b9c34906e5))) (q (q (w 0x16bc2ec44058b5e 0x176606488708baf 0x171a2e4c5a70b91 0x6cc13745c78b4e) (w 0xd8e1a0836284df 0xdea1bec34306f9 0x6c40de437b8686 0xd861a08360837b)) (q (w 0x17822f1c5a90bc5 0x16ac2b945e18b52 0x21c631488968ae7 0x262244bc62f13bd) (w 0x1a244e4498985ca 0x271e0ca89c69393 0xfba43ac3b910e9 0x13144b843ef8a26)))) (q (q (q (w 0xcc61988a1492e3 0x27124efc5a71441 0x1a7400349c5832a 0x1e34b80068d3b) (w 0x9ba0fbc6b103ed 0x1aec13746978d72 0x1ac636883a884df 0xea235cc6d30751)) (q (w 0x1b641d446bb8dae 0xea636d83a88da3 0x18f22b9c6e50ae5 0x1bcc31e46d38df2) (w 0x7de37a81f68c7b 0x18f2358c6f50d61 0x1bdc003463d8dea 0x1ae637b86b8800f))) (q (q (w 0x1af2355c6f10d55 0x1bc436646bd8de2 0x1ab637586ac8d9b 0x1aea367c6eb0d9d) (w 0x1b8c34e46bb8dd6 0x1b4637186d08d3b 0x1a92353c6c70d4d 0x1b1c35446a58d8e)) (q (w 0x1afe36386be8d53 0x52363c7ff0029 0xd3400a43b38766 0xd261a48014869b) (w 0x5236bc7830029 0xcfc00a46d98ffa 0xd2e1a58014867f 0x521a7c34f0029))))) (q (q (q (q (w 0xee400a43ad875a 0x1b6e3cf80148773 0x52371c7f70029 0x1fac00a46e58fce) (w 0x1bc63e880148dd7 0x52379c8050029 0x200400a46f5900e 0x1be63f780148def)) (q (w 0x52393c7270029 0x1ee400a47838fe6 0x1c1e38380148f3f 0xef200ac7470029) (w 0x341de40138026 0x4600883bc801b 0x26221dec1b50ae5 0xebc43a45738c52))) (q (q (w 0xcc619283308e8f 0x1bc23dcc34113bd 0x162a3e8c0f101ce 0xd323f3c6570b6e) (w 0x118c230844706d2 0x7423f5c62709c6 0x1fbe147894d0042 0x1fce07880e70691)) (q (w 0x1fde28f85250021 0x1ff6202821f0cb9 0x191c4a682ed0519 0x9d414747ff8c36) (w 0x33c36d4801838a 0x16e44ff4805817e 0x1a6243ac247100f 0x11bc239844106f2)))) (q (q (q (w 0x145428786d09313 0x21341ab881893bf 0x28860e1828e942b 0x289e3148a2584e2) (w 0x1d0a3ffc6110ffd 0x1962514c2bd0582 0x111c1a447fd8ffa 0x28b623088b51457)) (q (w 0x28be22f83d70ff9 0x28c607880e70db5 0x28ce07880e70f3d 0xcea51ac1d91245) (w 0xc365078331061a 0xcdc126825713a1 0xc1419d4331867a 0xcc4507824d146f))) (q (q (w 0x28ee1a884669473 0x2482186c30d066d 0xac1454a3d8302 0x80c4d2c9a504e6) (w 0xcf419b8573045e 0x288c0a54a3f8526 0x181c3284a418512 0x10ec4834a438afa)) (q (w 0x2ac22d443b887a 0xa240db857e887b 0x116c22a809f0c1a 0xf6c10d8404920f) (w 0x197410a88da948b 0x18fc33c48db8cbe 0xb6c3148a3e948f 0xac10d81d0947f)))))) (q (q (q (q (q (w 0x197430d828b051a 0x26941464a498cbe 0x93410149a584e6 0x140431c425784ae) (w 0x103420783a89497 0x293e06086ea949b 0x17d2528c27313a5 0x2442529c5a70b52)) (q (w 0x2446320852b0892 0x172636886e70b91 0x1de252ac5010a8d 0x101252bc3070612) (w 0x8cc10143db87b6 0x296e321865c94b3 0x22aa52ac4b514a9 0x4c37848ab89da))) (q (q (w 0x24252ec00d0022 0x12f44664a5f80da 0x19ac2a185dd0c76 0x291a530ca4b0cda) (w 0x16dc2f94a638d06 0x299e187833894cb 0x19aa207c40f0a95 0x15f43c64a6985f2)) (q (w 0x17ca535c1b1036a 0x4043b14a6d87e2 0x29c608186f494df 0x1fd440185b90af5) (w 0x26da539c341068e 0x1b041644a758c66 0xa9615281f70d83 0x1a4a53bc6b71499)))) (q (q (q (w 0x29e619e83330612 0x29ee2dc84bf1485 0xa9253ec3090cf9 0xa9632b86510b5a) (w 0xf661ec802906e5 0xaec53fc6370ca9 0x220e31788829503 0x89e11382290cd1)) (q (w 0x2a0e1a2834108a9 0x299a542c6831165 0xe0423e4a678d0e 0x8fe18b823e950f) (w 0x15f2544c31b148d 0xb5c50f4a8b8b56 0x2a363438309066a 0x2a3e08180fb0de5))) (q (q (w 0x195a151c2a30c1d 0xd744894207840e 0xadc53f4a918b86 0x299e0c58a66856f) (w 0x115c22d835d0875 0xb643ac4a7f9506 0xb6c46f4a9385b6 0xf041b04a958c52)) (q (w 0x18a416d892e86c3 0xf1c1e58580952f 0xa4430d865c9533 0x199a148c62905b6) (w 0x1f8254dc5ad0b52 0x217254ec67f0d06 0x2a7654e87e50d1a 0x216c3f1868710bd))))) (q (q (q (q (w 0xf2c2bd4a9d953a 0x2a862f2867a953f 0x119a551c62f104d 0xfa43334aa58886) (w 0x2a2a553c5090a92 0x24ec3294a8b8b4e 0x2aae01783489553 0x1b8a556c413072d)) (q (w 0x2abe00680130022 0x1a52103c209040d 0x82633c867d0bca 0x2a8a558c50b10c9) (w 0x3643794aa38c52 0x29763ef8a5c9567 0x2ad61e083c51225 0x2ade38b826110b9))) (q (q (w 0x2ae623283d509f1 0x22ca2f3c5e71209 0x2aee31482e50b9e 0x224a499c5db1265) (w 0xd2a449c6290cfe 0xf144354abd8026 0x1bbc2f043c58782 0x2a3412c8a1e957f)) (q (w 0x1be2546c6870612 0x20c4009800d0022 0x2b0e18283349583 0x287a562c3070669) (w 0x2812563c6870606 0x1a1c12c824f0606 0xb6406b88de940b 0x8f423e4ac98c5e)))) (q (q (q (w 0x12042218a869597 0x11941ea8372950f 0x2b3600580c508c6 0x151a567c6430cb5) (w 0x140436a4ad18a16 0x100433e4ad38a12 0x2b561fb842c8803 0x27144c0823b127d)) (q (w 0x80a4c0c195138e 0x21624e2c259049e 0x271e2d885b50cea 0xcf255dcabb0605) (w 0xacc4a34ad7833e 0x16e44894ad9920e 0x36400a4adb897e 0xb641444add81ae))) (q (q (w 0x29862ef8a6095bf 0xe0e1bf83831579 0x2b72441c4431105 0x3142324abd818a) (w 0x2b8601c83a495bb 0x2b8e2e684ed10f1 0xa32572c317139d 0x2ab2573c0d705a2)) (q (w 0x170c2bd4aad8096 0x1aac0de45c386aa 0x13c02b86f095d3 0x2bb60ea829695d7) (w 0x1041ff847b0711 0x2bbe04e813088f7 0x150a578c5070a8d 0xebc27b4af38822)))))))) (q (q (q (q (q (q (q (w 0x141c3af44f789f6 0x2bd6064887e89f7 0x5fc57bc4130a91 0x2bee0bd895695f3) (w 0x28c257ec9b11461 0x3d43d24aff80b6 0x1e8c05a887b1603 0x12bc27584e30e82)) (q (w 0x80c19e82150cbe 0x1e6418282ff141e 0x28c251fc7ad147e 0x9c43148b039356) (w 0x28fa582c2990f32 0x2c143cd868f0b26 0x33c3d145938922 0x28c402d811b136a))) (q (q (w 0xc243d98afd0e82 0x46a4dac2990f36 0x266a51fc05b019a 0x266e344830305ae) (w 0x2c1e3cc8a3f1461 0x12442c987b1136a 0x1a3c31482928b27 0x124457f811a8527)) (q (w 0x2bfe2488b06936b 0x2754583c58d0ced 0x1e944f187a29613 0x1ecc51880f5019e) (w 0xab41548b091617 0xcec50982110406 0x2bf432487ad066e 0x284c3448b0a9427)))) (q (q (q (w 0x2bfc13e82990f36 0x26d42c9875f0922 0x278c4b087b29427 0x3d406787a50f46) (w 0xcec50782331462 0x2c143cd868f066e 0x164c4da8a130f62 0x3b424887ad0ebe)) (q (w 0xc41a889468b27 0x239c0e48289043a 0x21f43d986851132 0x1ebc0868a310226) (w 0x1e8c16084cb11fa 0x18b431787b10f52 0x1e6c3d686110c52 0x22660ce87410352))) (q (q (w 0x278c3d9868113f5 0x1eb43f5890b0f46 0x3c424881930ebe 0x3d43d28899051a) (w 0xe923f5c10d04e2 0x158c2a989770b1e 0x28743d98297160e 0x1ec410b82ed055a)) (q (w 0xa343d2802f0fd6 0x3d4089828f129a 0x6a43cd810d1462 0x12440c9875f033a) (w 0x23c2156c89904e2 0x1a2c32c42ed8a9e 0xa6415687988a9f 0xab62c981a90f36))))) (q (q (q (q (w 0x18a4138810d0519 0xbdc12383228aa7 0x1a0434587b30f5e 0x1c040c9875f02b6) (w 0xacc0d4879b034e 0x278c3d242f78aa6 0x280c3d187b301ea 0x1d7c2a982f708d2)) (q (w 0xbde31487ad0326 0x2244234c9e30f65 0x1d7c4d587a51402 0xbdc0768a3101ea) (w 0x14ec3d682710c52 0x154e271846085ef 0x1d7a2b1c5cb0cb1 0x163e3d287b313c6))) (q (q (w 0x163a186c3090619 0x1d1c217458f81ea 0xfe407a8539075e 0x1e8c271856f0ad2) (w 0xc34234458f8b1e 0x271451b44698f5a 0x164e4e682cf141e 0x121c44884690f49)) (q (w 0x3b43af830d0b1e 0x1e6c0d4868f1472 0x1eb417b87990532 0x2b6217bc2ad0a76) (w 0x27dc518446986ae 0x1ea44c6809f0b1f 0x9c4265894508d2 0x163e138858e8fd7)))) (q (q (q (w 0x1e8414c87eb0f31 0x6a43cd82c1055a 0xbdc3d8819d0e82 0x13842eb86049133) (w 0x21d423087af0ab6 0xa5c3d481d1005e 0xa3414782630b1e 0x9c4317894d042e)) (q (w 0x1e8414c8799118e 0x1e6c0d38701055a 0xbdc3d8819d0352 0x14ec44c88910f46) (w 0x11844a689a884c7 0x163c3f587a30c5e 0xa643cc8271021a 0xb04131855d0ac2))) (q (q (w 0x6740d487410f36 0xbdc3d882ad0f42 0x18bc3f7811a84c7 0x15763cc87a3118e) (w 0x159c2b48685085d 0xed41d784a90f66 0x1e9443b814513c6 0x3d4073801d00aa)) (q (w 0x12bc064811b1462 0x1e843f584690e82 0x27645184145829a 0xb043a080c90236) (w 0x3b43af45618566 0x15742b081450baf 0x5163d4879904e2 0xb442aec319139d)))))) (q (q (q (q (q (w 0x1d7c50e87b31482 0x132c04f874101da 0x10e456c8459095e 0x121c44887a506ae) (w 0x14ec3d687a9028a 0x5163cc82710f42 0x5142c780cd1461 0x1ec415682990f32)) (q (w 0x2c0a0a2c26305ee 0x33c518456184e2 0x1e8c448811b0b1f 0x1d02302c2630a76) (w 0x3d406387a51306 0x27c17b87b11462 0x8443238a588fd7 0xcdc19d86790cf6))) (q (q (w 0x278c3d986890612 0x13f43d680ed0ebe 0x46c24387a510ce 0x1e6c13186050fd6) (w 0x17945024605828a 0x1eb40a2879b0fd7 0x2266184833a8fdf 0x231e58089e30bad)) (q (w 0x29405983791211 0x132c54083950b82 0x1d0420a89ff1306 0x24fc16c8701044a) (w 0x1e743bd87ad1392 0x286416648f18f56 0x23c43cc8a110e82 0x90421c87ad064a)))) (q (q (q (w 0xcda478c6891132 0x1e8434488f10612 0xab444c87ef0f5e 0x10c13182f70f62) (w 0x5143cd86890c0a 0x2b2a478c8c70f66 0x22421783f707f6 0x15a41e788990fde)) (q (w 0x1e9424385230ada 0x231c3d9868911e2 0x5143cd8263055a 0x83c2c540898c0a) (w 0x1ea42ba83030c22 0x16dc2dc867b0cea 0x17dc2fc83510bb6 0x1eb42b68407072e))) (q (q (w 0x1642107c2410d12 0x1ea440285750076 0xdd42ed85b908c2 0xe542fb85f906a2) (w 0x10c203854d072e 0x4c00686da8077 0xec43784e10fee 0x1eb4107851f0a4a)) (q (w 0x1fbc3d782410086 0xab43d086891132 0x18140a2879b04c6 0x14ec04488910f46) (w 0x158201dc2f70f62 0x22443d187990c5e 0x21f416186b2828b 0x12bc4c482fb05f2))))) (q (q (q (q (w 0x1d7c230851713ba 0x28c407680170046 0x1eac3ce877b021e 0xab43d087a5028a) (w 0x181413182f70f62 0x14ec04488910f46 0xee07a803b0f66 0x104c0b684af0a89)) (q (w 0x1e8438084610a0e 0x16c02a80230ebe 0x3d451880ed0f4a 0x163c08d803b0f4e) (w 0x22628385d680b7 0x1824237410f8f4a 0x83e2db857a828b 0x56c2cb8af70f41))) (q (q (w 0xab62838b0084c7 0x1d7c0d2870104c6 0x249c3d742638322 0x69438082ad04c6) (w 0x98e0c8875f02b6 0x151a156c50708dd 0x17f454242c3898a 0x25842f48a0f066a)) (q (w 0x1516285897085ef 0x16c14c82630f35 0x151a02dc03b0f4e 0x1a0c1864263897e) (w 0x1eb407a89690a9b 0x142c53187b28ac3 0x13f42b081910ebe 0x15d634189608ac3)))) (q (q (q (w 0x163e0cd89570e81 0x15222fec68d0b25 0x158443346058822 0x98a2b0c0f50f4a) (w 0x1e942b087b10112 0x1e8c01d87a701ea 0x15408d456180b6 0x1d0438080c700ab)) (q (w 0x3b43af816302da 0x15843f7c15b1462 0x151a2b0c03b0f4e 0x98a3fbc0f512d2) (w 0x142c02d87a30fde 0xec3d383070ebe 0x20162b083090f66 0x52a2c7c15b0b1d))) (q (q (w 0x13043a08075018e 0x28c43f787f7095e 0x20143d88a0f0b1e 0x80c3d9875f0a16) (w 0xc1417f8309060e 0xec3d387ad0ac2 0x1e6a02dc05b0f46 0xb3202dc05b0532)) (q (w 0x1d7a2b0c2dd13d6 0x3b43f787a515e2 0x12fc3d8458f81ea 0xec3d3887f0b1e) (w 0x16c3cc80c90f46 0x1d04260858e8fef 0x1fdc01d87a30f4e 0x27b418183368b1f))))))) (q (q (q (q (q (q (w 0x201625785468fef 0x34446f486f88c2 0x161c0e848918c5e 0x141c43741d1805e) (w 0x3d43af802f0f4a 0xa3c07687ef1462 0x34401d87a704e2 0x16c3cc858f0c5e)) (q (w 0x161e01c811a80b7 0x1e9401d80890f4d 0x1e8c433805b0912 0x16c24487a5091e) (w 0x163e530866c8113 0x1bc380816d0c09 0x163c3d180cb0296 0x10443d5879d0ef6))) (q (q (w 0x81417882e10336 0xc143d682ff0406 0x1ecc183875f0a16 0x1b4518458f8612) (w 0x4440a5821304ce 0x84e0cd82e10666 0x124c098844508cd 0x3b40a581470052)) (q (w 0x4440738a3101ea 0x66c170821303fe 0x1fbe07a84928427 0x1e9c2c782130c4e) (w 0x1fba109c5ef0f42 0x150a109c21309e2 0x84c02d458f8a16 0x1522109c03b0112)))) (q (q (q (w 0x1d7c3d9850b02c6 0x21be20883070612 0x18142ebc1630bad 0x13f45318968918f) (w 0x1fbc4378483118e 0x84c3a087a70f42 0x84e01d808900b6 0x1fbe0b1850b0c09)) (q (w 0x1d7c437c5070a85 0x104407a80ed0f4a 0x2243d0803b0f4e 0xddc4c486d4918f) (w 0x1dec5188473002e 0x3b427d87ab0f3a 0x130c3d184830f4a 0x16c46384bf0966))) (q (q (w 0x84c3d8803b0f4e 0x235a109c0890f42 0x141c563875f04b2 0x1e943d684fd12d2) (w 0x69457b870084b3 0x13ee3d685fd02b6 0x231e3a084c50a85 0x1ec43d68115123a)) (q (w 0x21943d948f189f6 0x98419d889905e2 0x23c42098701034a 0x84c3d784fb0f62) (w 0x1e9c02d80890f42 0x18bc14644fb8076 0x13142eb854691e3 0x28c22ebc68d0f62))))) (q (q (q (q (w 0x1d04484c11714be 0x1c040d282610bae 0x24222ebc4070826 0x5b438082610c06) (w 0x66c076875f0a92 0x231c3d785d70f5e 0x13ec34687b10bae 0x2243d082130f5e)) (q (w 0x13ee01d87a700b6 0x25a22ebc2b310f9 0x962301c66501ea 0x180c3d9868701ea) (w 0x1e9c10987af09f6 0x201423342138076 0x9c41478a31005e 0x13ee21b846e84b3))) (q (q (w 0x1d7c317816f04b2 0x3b43d28493021e 0x1e643d3811101ea 0x1e6c044805b0532) (w 0x27e201dc03b0426 0x36436d405b8476 0xa7438f4089812e 0x95c133410f8076)) (q (w 0x15d419a8233042a 0xd5c21e42138f5a 0xa6c56487988477 0x275212cc03b0e3e) (w 0x10f60f085ed142e 0x13143d182590e81 0x43c3cd8603897e 0x24260b48546918f)))) (q (q (q (w 0x219c3d281010ebe 0x1c7c12c87a3118e 0x966087879b0076 0x231c12c89590e81) (w 0x255a12cc03b0e3e 0x128409748c782ea 0x55415880970282 0x2a1452382f70426)) (q (w 0xc24138830d152a 0x1e6431482db112a 0x1ec4341863f0536 0xec38f87ad04b2) (w 0x1b6a0a0c10f0f36 0x55614b8097007e 0x5a410d88050cbd 0xc1417f875f0406))) (q (q (w 0x2a540aa87ad060e 0x252c087879b152e 0xa6c3cc82710c52 0x552109c03b0e3e) (w 0x18ec53b425984e2 0x292c33585490bbe 0x80c0b482050cda 0xc1c18282ff0ebe)) (q (w 0x1a343d7825905e2 0x18a454a894b0426 0x1eac3ce877b0f5a 0x5043d9810f0f36) (w 0x1c7c14d879904e2 0x98434942138076 0x5fc19b83330e02 0x1ec44de853b02b6)))))) (q (q (q (q (q (w 0x1e6c0a087b30426 0x151c01d871f021e 0x1e6c10987b10c06 0x180c4ac4141821e) (w 0xb6c16c87b10e82 0x1c7c14d87990282 0x43e087879b0076 0x199a0a0c04b0215)) (q (w 0x85419a42138bba 0xddc1f783f484b3 0x8cc16642f78bba 0x62c18783370cf6) (w 0x16c49143ef924a 0xfd6473867b0cf2 0x1c7c301c29d0f35 0x163433e47018076))) (q (q (w 0x142c080875e8b1b 0xcca3cec7b312d2 0x1d7a4a3c19504ae 0xc2418387b30a16) (w 0x25a4308858c92d3 0x1e7427e827113aa 0xa6c3cc8701021e 0x24fa2c6c03b0e3e)) (q (w 0x1e744ea87ad03c2 0x1e641388701021e 0x1e7601d871f0536 0x9c44a5815511bd) (w 0x25a43ce858d12ef 0x43c380829b0f32 0x290a087c03b0e3e 0x27c144858d836e)))) (q (q (q (w 0x1eca380c5b910f6 0x1c043d2899d1236 0x1e8c308810f0f4e 0x18a43d885b90c5e) (w 0x1e92380c62d0f52 0x1d7c43285170206 0xbc418483070f66 0x34c06081550db6)) (q (w 0x132c3a081a31482 0x43c3d38701095e 0x18a43d8862d0c2e 0x1e820aac62f0f46) (w 0x18b43d4823b0b2e 0x27340d187410996 0x1eb40aa87af0d22 0x43c3d3862f0f46))) (q (q (w 0x18a43d8803b0e3e 0x8ee18289ce82ab 0x1eb430b8155127e 0xc1413889ce82ab) (w 0x117a380c7ad127e 0x279a245c48b06ce 0xc244bb479d8096 0x261a4b4c70102aa)) (q (w 0xbfc47049a98346 0x1c0417f8976936b 0x5544bb49c982aa 0x1b6a4f1c701139f) (w 0x132c3a080c10206 0x219428b8a430f4a 0x1d7c0e587a90b72 0xbc418283070406))))) (q (q (q (q (w 0x252c0db89c913c6 0x1ebc138892f11be 0x1eb434786910f62 0x1c040aa810f0f4e) (w 0x27263d189690f66 0xbfc47089a90679 0x252c49789c90f5a 0x1c040aa88df04e2)) (q (w 0x25dc08787a70076 0x24ba4d4c70102aa 0x1eb419b833d136a 0x197a4dac70102aa) (w 0x10423e49c989c6 0x1e9423f844313c7 0x43c3d384fd0a2e 0x27243d889eb90ca))) (q (q (w 0xbfc04482030436 0xbc449788df060a 0x1ecc38081550f5a 0x65c3af89a912d2) (w 0x273c08787a7136a 0x27ac3af49b58e02 0x2244bb82f1060e 0x26d434787b111be)) (q (w 0x1c044b487b31352 0x22608787a702aa 0x28e2087c4fd10cd 0xa6c3cc41558356) (w 0x22601d871f0112 0x17da380c2e3126d 0x2243014969848e 0x274201dc03b0e3e)))) (q (q (q (w 0x2382044c3351586 0x180e19e8337055e 0x25de22f802d08c5 0x2aaa4d4c0591201) (w 0x26d6144828d04ea 0x5b449349cf88ce 0x27ae24688b493a3 0x19d24fcc1c50511)) (q (w 0x149433d49fb8bca 0x2816170865e9403 0x1642509c25d11ad 0x180c1444a178bd6) (w 0x28661b384648c07 0x28c631384f10cc1 0x189431f82df0cb5 0x189c5064a398baa))) (q (q (w 0x118c1ea8464941b 0x297e55c846294b3 0x22aa50cc62b1431 0x22ae22184810c4e) (w 0x25be31380cb12dd 0x158a530c8870665 0x6a42b445638c4a 0xb644fc4a778d1e)) (q (w 0x172e2e58ace9503 0x23d255cc4471431 0x1a3c46948f58a3a 0xfe41fd867a91a7) (w 0x2b2e4f1834a9587 0x117c567c6190cb1 0xf3631383cd07a2 0x51a56cc4fd13c5))))))))) (q (q (q (q (q (q (q (q (w 0x115257bc19b0192 0x2f44004afd897e 0x2fc55c48018c5a 0x2bfe203856a9573) (w 0x2c061a2834308e1 0x1fb2581c15b1009 0x117a580cb0101ea 0xa3a582c4e30c4e)) (q (w 0x14da583c0d10c5e 0x34454a4537875e 0x96612c88b29613 0x22ce138862d051d) (w 0xac22f3c5250bcd 0x714459412b8256 0x3400986ea9167 0x2942585c8230022))) (q (q (w 0x3343754315862a 0x31c3754a51817a 0x9cc14540bb8176 0x92445f4b0d838a) (w 0x2c3e1738744917f 0x1a7a481c1811205 0x1c9a588c0a7016e 0x1cd400680110026)) (q (w 0x135c22488f49627 0x87c153820291eb 0x7ba58ac65d0cb2 0x7ba00ec027003a) (w 0x46a58bc02b003e 0x2c6e0318b19891e 0x2c76209816d0a91 0x158458fc61b0459)))) (q (q (q (w 0xc243448337059a 0xf961f2837a8ac3 0x27da590c1dd052d 0x8440f749f7819a) (w 0x2c961828aec9647 0x1dea593c0f50e39 0x3645104b298b2a 0x16643c94a218c5e)) (q (w 0x29ac2dc877b1657 0xa5a596cb290f1a 0xa3c4a681e711ce 0x220a597c2710f22) (w 0xd5c2bf48838902 0x1c72598c1b50362 0x166c3c24b33853a 0xd8259bcb31166b))) (q (q (w 0x15242dd840d0d96 0x1814535857f14aa 0x5d407e875d0a16 0x31439f871d0dae) (w 0x2cdc3c388e51612 0x1e040da81b10006 0xb6c4a58a950f1e 0x1e5c0e2878d0c52)) (q (w 0x1e5454b81e713aa 0x222001c271165a 0x7ac00187930d1a 0x1e4416d8a97037e) (w 0x1e22001cb2d0f2a 0x142c282875d0202 0x79e59a87930c0a 0x18a459780d11665))))) (q (q (q (q (w 0x1e5a1b0cb2d0f2a 0x5ec2cc836103ce 0x1e5413888e50e7e 0xe001877f165a) (w 0x2cdc0f3c5950f19 0xe3bd80030f0e 0x1e440df81eb0111 0xc3c5868f05b6)) (q (w 0x1dec5968795152e 0x2260668a268007 0x22407880e70dad 0x1dfc14e871d0ef6) (w 0xe59687950006 0x4121b0c5b91485 0x11ba206c1db013a 0x1d72365c67d09fa))) (q (q (w 0x229c23746d78a0e 0x139c202865a8ebb 0x23960c88336914f 0x150a52ac5e512c1) (w 0x249a584c661095e 0x334144492782f2 0x18cc2828666965f 0x29860c88a609667)) (q (w 0x2c3631682cb1619 0x27b449f83031359 0xc2422547f78fee 0x2cd62ed85f2935b) (w 0xa5a578c16915e1 0xa6c3be4b3784ee 0x12444624b398006 0x2cee14c877e918b)))) (q (q (q (w 0x2cf6001877d0352 0x23143c68b310f09 0x158e3458b3d0ac6 0x13ac22b80b50e7d) (w 0x1cfe001877d095e 0x189432e82b30509 0x6c40d98b310f1a 0x15a20d8c0030efa)) (q (w 0x6c43c28491021e 0x1e54318871d167a 0xc3be80b5165a 0x43c3478b3a821f) (w 0x1df40da81b30c1e 0x10e439f8b390006 0x1d72087cb2d0f2a 0x18f435885dd0a26))) (q (q (w 0x126c1e384d10dba 0x1e040f9845708b2 0x158c3c9853b0f1e 0x18c459c871d0e7e) (w 0x10e40da81b30c1e 0x43e0878b2d0f2a 0x6c61ef82210809 0x79a0d9c49112f1)) (q (w 0x1dec0d987851662 0x1c7459e810f013e 0x1b5c433410f9672 0x103a0dac78b01da) (w 0x6d438e41e7897a 0x1972087c10f1672 0x122c3fe41b589d6 0x10bc29c84450c82)))))) (q (q (q (q (q (w 0xc342c983cd07f2 0x55453b80ed0ade 0x123431387910352 0x9dc4e941f389c6) (w 0xf1e0208388861b 0x283a0f9c68f03e5 0x1a0c1848a85087a 0x26e43ae43cd8f22)) (q (w 0x141414b861f08e6 0x18c42f88b0887bf 0xc14335866d141e 0x1e5c28283df05e2) (w 0x29ac2db81dd079a 0x1dec31387911652 0xa643bf81f30f16 0xc3be829b0e3a))) (q (q (w 0x2cb43ca810f0f0e 0xe3bd8b2b08d6 0x2c9a087c0590235 0xe00187891672) (w 0xef20f9cb010e49 0x1a0c51c4347868e 0xf3633f8a54877b 0x2ae2207c0d114a1)) (q (w 0xa6c0f9449b891e 0x158e31687008a73 0x172a245c62b0915 0x18a446945938c4a) (w 0x18f616c8af68b97 0x1ffa36bc4db0e8d 0x18bc56647018c7e 0x1c962638a908e3b)))) (q (q (q (w 0x172239fc0d11459 0x18bc57345c98b4e 0x1dee3148a488e8f 0x2aea3bec6870fed) (w 0x18bc4e7477f8d0e 0x55634781548f03 0xbda2b0c19b0ac1 0x2403442f78a26)) (q (w 0xeac219406780ce 0x2c0714069886a 0x111c38e40df81be 0x10ce1e18ab481c7) (w 0xf1221ac3190879 0x102c17b43c5898e 0x102e0df8a9685ef 0x10f625884bd0751))) (q (q (w 0x197c0d8c1b10295 0x1c7634089048963 0x197a3c2c4eb0e89 0x2c4421e478787ae) (w 0x10f6001892908b2 0x15a42b584250929 0xe4421b8a3a8f13 0x211c557478b88da)) (q (w 0x1e3e31f86228f1b 0x1dda3c8c6d1068d 0x1e5639c879381da 0x146e35c86e10a35) (w 0x18341aa85bb0af5 0x131c49684548dc3 0x15606680548f2f 0x1fde24681a90235))))) (q (q (q (q (w 0x152a3ffc2711441 0x5e42a548c58826 0x7ba469c4c50826 0x16c449f88bf046e) (w 0xd2427c8466925b 0x16424bcc3ad0772 0x25e401fc03f0082 0x188413a892d925a)) (q (w 0xb6c317828f0c26 0x20da4dcc2d90596 0x1de24e7c50b0a0e 0x273e4e7876b0a0a) (w 0x20ca4e9c5070c09 0x151c283882d11fa 0x11ba516c163098a 0x141c2dc857d0c1a))) (q (q (w 0x28b43a8874d0eae 0x1dd42628360945b 0x28b6516876f0e7a 0x205c41a816313a5) (w 0x28b442d87590eee 0x3c40738978945b 0x1ffc16c82db0c5e 0x16645164a3981a2)) (q (w 0x28e4223834d01d6 0x1ffc06889b9036e 0xb6c1598483091e 0x24b24dcc11705b2) (w 0x71414786130c42 0x18bc08b89b91002 0xb2c16d87ff01a2 0x17b433e492d85b2)))) (q (q (q (w 0x28b64e785469373 0x344317892d11bd 0x75e0eb81ee925b 0x3c451cc0e70f05) (w 0x243e48789b69477 0x24b4524c7ff1475 0x22fc0eb8202925b 0x297c4bc83bb00a2)) (q (w 0xb2c16c862104ea 0xa2414782d705b6 0x24b43ff80d10c5e 0x25e61a6897883af) (w 0x290a1b0c3611065 0xd842a38507140e 0x1dd21b0c82d106a 0x152c28386ff082e))) (q (q (w 0x20d21b0c3610a8e 0xd82161c74d0586 0x12bc07180e90b42 0x644078873f12f2) (w 0x7b408d815b034a 0x71444882db05b2 0x24b452481d7036e 0x3a6068862f0ffe)) (q (w 0x75e2c885b11325 0xd8620b84131029 0x4400680130e0d 0x182410947078e22) (w 0x1c4623f8b048427 0x2752448c30f1341 0xafc32a492d83ba 0xf242de88cc92f3))))))) (q (q (q (q (q (q (w 0x15fe001857f0afa 0x1d722dec3811331 0x143c23749938a2e 0x26863408a889333) (w 0x281e3fe85d50cb1 0x29262a483c30a8d 0x10ea003c003000d 0xc34f443b8006)) (q (w 0x1a6600186988d3f 0x1ad234ec0030d39 0xc35b46b58006 0x1ace00186b28d6f) (w 0x26220fbc00303ed 0xc53f49898006 0xa9600182a494a3 0x2c42466c0031199))) (q (q (w 0x128429a40038006 0x297e0ee803a94ab 0x202a535c6bb0dbd 0x10442fb4a7f8822) (w 0x3400887829523 0xea2557c83d0026 0x137c5894ab58d3e 0x10444864ab989e6)) (q (w 0xf561ea87869577 0x16dc2dc858b0e61 0xce23c3c61f0c2e 0x17ca10ac21f042a) (w 0x2b362ee866707ce 0x1b52573c37708d9 0x19f257bc50309fe 0xd4c55a4b0191ce)))) (q (q (q (w 0x260c22a80b3014a 0x2c261bc83770872 0x33c588c48f08c1 0x145c2374b2786d2) (w 0x2cae0ee85909653 0x196a596c59b0f59 0x2cc62d785b50c4a 0x21f428082b91199)) (q (w 0xfc43fd85a50bbe 0x17042a184fd138e 0x10f2280c4bf0b7e 0x1241f685bb0876) (w 0x252454885f9008e 0x104c3fd85a5072e 0x140442a404986ae 0x211c54885f91662))) (q (q (w 0x1c1c42884130092 0x9043d6825b04ba 0xedc5578325065a 0x12640983bb0762) (w 0x9042ca88070f19 0xeec1db825b0e0e 0x214459688130762 0x2d422d443b84ba)) (q (w 0x1241ab84eb0eaa 0x2cc425788230f1a 0x215432f865b0c4e 0xedc1d885b50876) (w 0xcb419285af0776 0x1263d68b2d1026 0x9c446f845d0c45 0x1f1c31785b30b6a))))) (q (q (q (q (w 0x225a21dc3250092 0x161c14689b50c42 0x74221ec62f01a2 0xa34310846503d6) (w 0x74631781fd0512 0x364062803f0d8d 0x16cc2d8843b03a2 0x74602487c7064a)) (q (w 0xfe2d985b1007d 0x12fc41e8aff0721 0x21541ab8469095e 0x188c31686290f1a) (w 0x204c1c4847708ea 0xedc1d885b5073e 0x7ae1ba85b30776 0x12fc41e89bb0721))) (q (q (w 0x18a442a8469095e 0xeec316878d06ae 0xdd440983b70762 0x188c04d86c6873f) (w 0x16cc2da894b051a 0x16c40f585908137 0x7743d641eb8b66 0xe6c1cf41eb83d6)) (q (w 0x20f4560856d08fa 0x219427e850b0a2e 0xc1c42c877303d6 0x185431488550612) (w 0xedc1d8803f0136 0xcb419582f10776 0x208c02487c7064a 0x1b341bd41d183a2)))) (q (q (q (w 0x9c40e841eb8daa 0x196a024c0490f8e 0x7462d785b50c52 0x1dca192c0970235) (w 0xa6c3e3439b860e 0x10ee260854a873f 0x1fda22dc5c11199 0x1a0c0e8445d819e)) (q (w 0x11d61008855133e 0x188a23bc0cf0235 0x9c42d985b50886 0x24c414b45018c5e) (w 0x2c4c3d681dd0536 0xec61dd83b70762 0x267c0e840498092 0x152a0e8c8550402))) (q (q (w 0x3c41c443bb895e 0x166c0f4859101ea 0x16cc1db85b10f5a 0x26cc4cf40498092) (w 0x166c13241e98566 0x12410081fd0b2e 0x165e1388b0683fb 0x25da2d2c4430e21)) (q (w 0x170627186270886 0x3d4383c29d0e69 0xe22024c0490fbe 0x16440fe8049007e) (w 0x16cc1db85b103ba 0x16c4595403f8f5a 0x275c23340498b66 0x16ce138829683fb)))))) (q (q (q (q (q (w 0x1c46105820d0af9 0x1fee31a84b70ca1 0x1f7a377c6b70ddd 0x18cc3294813853a) (w 0x252628288309263 0x150a4dac4c50ea9 0xe7a4ddc4110a0a 0xd5c22c439f83a2)) (q (w 0x16c42da895a938f 0x275e2cc87ac92b7 0x21f2548c4bf08d1 0x26d615982d9136a) (w 0x6f2428c9d710a1 0x10cc2fc46af8d5e 0xb8451844338b76 0x6040ba87df0eaa))) (q (q (w 0x19422ddc5af0b6a 0x194a4ebc6350932 0xe7a57fc6370572 0x1cd438387df0d1e) (w 0xf1a1cfc855107a 0x1eb41db80490b36 0xbc41d8404988d6 0x21644ce88128763)) (q (w 0x20f439a85b510ca 0xec40248831073e 0xec62dd8822873f 0x267c3308b030665) (w 0xa6c3ef87c70c52 0x16bc10085b5053a 0x215439a839f007e 0x1a0c4ad43b785e2)))) (q (q (q (w 0x151c22b83b0878f 0x198404f84af10da 0x18a454a899f10b2 0xa6c3ef87c7078e) (w 0x16d442a83b7053a 0x1cd41cf85af0402 0x1d5426289588763 0xede43388231592)) (q (w 0x1dcc411816904c5 0xedc41881010a02 0xa7414d87df0f8e 0x98e39a839f0762) (w 0x18a413881030135 0xe7c4a4883c873f 0x11d44cf868f10b2 0xa6c3ef87c703a2))) (q (q (w 0x98c39a8201053a 0xf0c2fc41d190aa 0xb640f48754873f 0x3ec36341e98402) (w 0x1944265875510c6 0x26c31688470b72 0x1404081882303d2 0x744319885104e2)) (q (w 0xbcc35a409b8f5a 0xc1c19d420185ea 0x16c42da8a7c85e7 0x22cc06286c685eb) (w 0x26dc41188471442 0x65c19982b303d2 0xfc28b877301fa 0x1f1c13888510f5a))))) (q (q (q (q (w 0xbd442c86330536 0x13f439a829d0fbe 0x1f1a0f4c1d104c6 0xbd442c829b0136) (w 0x13f439a829d0fbe 0xe6c0f4409b84c6 0x216404d88310a2e 0x1cd414e87df05ea)) (q (w 0x1dca04dc26309fa 0x1a4c28589b5158a 0xbd442c809b107a 0xa7414d87df0f8e) (w 0x98c27e81d10c92 0xfc39a88510bde 0x26e21c8796807f 0x28120e8c0f51061))) (q (q (w 0x259a0f4c68f09d6 0x1240e8426381aa 0xd5c44d403f807e 0xfc41f385f68093) (w 0xbd629389a083a3 0x17e21cdc1eb08e1 0x6d21d8c3c50b7e 0x11520dac68b05ce)) (q (w 0x183a1dbc35d153e 0xf162d681f50d2e 0x144c23683ed1149 0x1aec36f84d0878f) (w 0xf162d583c487e3 0x1f8223ac2db161d 0x18fc449866114ca 0x372268c6290fca)))) (q (q (q (w 0x140654a8a970056 0xfd2293c689066d 0xb5c3a7875b0d12 0xfc138828905b2) (w 0xb6c347877a8b5f 0x13ac3c484b08b63 0x298a2dac1a30d1e 0x1a3c3b645bb861e)) (q (w 0x1a5e16d8953067a 0x1db235ac5f3109d 0x183a35dc18b0346 0x2cd433e46c78da6) (w 0x149e18485268da7 0x1b7e3ad8a8d0ead 0x1f2c3e082f50f99 0x1a7413742f58ec2))) (q (q (w 0x16d617085b48d3b 0x144c319809b0751 0x3b43b647078a1a 0x1d5607687668e6b) (w 0x1dce06482d91481 0xd661ac83771569 0x1e2616d868f0679 0x217c3bb868911ad)) (q (w 0x13423cbc1a90f12 0x1dca268c7e308ea 0x132455a47738336 0xea225cc0b30972) (w 0x6a43c444c986a6 0x1f1e31d8a688f5b 0x18ee31d82a10cd5 0x239a3efc3770f21)))))))) (q (q (q (q (q (q (q (w 0x12dc36a4813807e 0x1e143ec4823898e 0x132626484548f0b 0x20c642f8a950f99) (w 0x20f6340867f107d 0x211e41d84eb0ea5 0xd661a9837906b1 0x29c21c885188e2)) (q (w 0x1cf242cc50f10ab 0x15843ab489b8326 0x1cdc42e883f0fc2 0xf242fc48e7807e) (w 0x216448683c11293 0x256e28780b703a2 0x12641f883cb073d 0x25241d441d183a2))) (q (q (w 0xc24531439f949a 0xfc634788428797 0x1ce442085610eb1 0x252601f885f0fc6) (w 0x259e34186810fb1 0xfc64b383f10fc9 0x18fc34189630ec5 0x259e544876292c7)) (q (w 0x11c24d0c3090cf1 0xc1d489b587d6 0x1f02502c1f30872 0x298e42087d9152e) (w 0x2434532c37908e1 0x3c43794a698002 0x1cba562c0e7153f 0x18fc4d04b038e6a)))) (q (q (q (w 0x12e2587c7cd0f6a 0x3b43b144b9814a 0x1ed43418b0e9657 0x266c19b4b0f8f9a) (w 0xc0a596c03f0352 0xfc1014303807e 0x221e01f88868407 0xb52492c03f1249)) (q (w 0xfc16842d5807e 0x24fe01f893e85a3 0x26ba166c03f0599 0xfc44649af807e) (w 0x238601f88e0911b 0x28224e6c03f1399 0xfc5074a09807e 0x242e01f890a941f))) (q (q (w 0x32501c03f1405 0xfc198400d807e 0x236e01f88da8663 0x4212bc03f04ad) (w 0xfc0094011807e 0x2b1e01f8ac68027 0x266a3a3c03f0e8d 0xfc4c0499b807e)) (q (w 0x271601f89c49303 0x1dfa3bec03f0ef9 0xfc3f5477f807e 0x17f601f85fc8fd7) (w 0x24722a6c03f0a99 0xfc1c1491d807e 0xfd601f83f48707 0x180a4a3c03f128d))))) (q (q (q (q (w 0xfc1f74603807e 0x55601f815487df 0x2c522b0c03f0ac1 0xfc45f4b15807e) (w 0x298601f8a60917f 0x1f3201fc03f1601 0x16ee3b087b50b76 0x1cec580c0ed139d)) (q (w 0x2ce649f82889663 0x2cb419d8233127d 0x1c6a59dc6890352 0x2cf6447872f032e) (w 0x1d3a546ca8d107d 0x1d3a59fc19b0352 0x2cec33d49419282 0x22325a0c99b1677))) (q (q (w 0x2d163ab8b438d22 0xcca5a3c4bf10f5 0x1a241f74b498482 0x2d36006879e9697) (w 0x1cf22ecc62d0bb1 0x26c4664b4f81da 0x237a5a8c2b712f2 0x525a9c8390c5a)) (q (w 0x9c44fb8b5581e2 0x269c32b4b578ea2 0x2a3442149a79486 0x1d6a546c7c10fb2) (w 0x7dc3604b598336 0x1b0602d803e83ef 0xa2430882e305a2 0x1d3c13880c9051e)))) (q (q (q (w 0x2d6e39787c11086 0x242a587cb0f0f95 0x2534146803f00b6 0x210c138863f007f) (w 0x27bc39c405b8c52 0x2d76409867893df 0x21c6340863f10e2 0x1c84397873b0e72)) (q (w 0x2d86138892c96bf 0x24e413889d50fa5 0x82c0de4b638b36 0x2d962dc8a7b0cae) (w 0xec21c892916c5 0x2d9e1838b2096c7 0x273c3f28b6984e2 0x2d8e01d846b16c6))) (q (q (w 0x9c4116893f066d 0x2c0c59e8689061e 0x8b6391873b0e36 0x9c45b5c31b052d) (w 0xcdc124899e96db 0x1d8c49e8b6c96df 0x6dc56f4b6d96c2 0x27c0558a430eb6)) (q (w 0x2d0c42e85b910f6 0x210c3bc87e5032e 0xec1168b6d10be 0xb2c45f422d96c6) (w 0xc3c344833b066e 0x1cec38d872f167a 0x1a1c41f4adf8e46 0x18444974b638d12)))))) (q (q (q (q (q (w 0xfd44d081bf05ae 0xec5b6c68904e2 0x23025b8c7230e5e 0xea5b9c2d90346) (w 0x16643f04b7596c2 0x277c10586ae96ef 0x2b43928a430cae 0x1f8c5bb85b910f6)) (q (w 0x13f45b88b750f9e 0x8b4283827d0076 0x12c2d088188d5f 0x6ac055810b0e2e) (w 0x2dcc44686df02b6 0x1b7e39d885d0d22 0x2ac52181b70b5d 0x1b7c2dc887b013e))) (q (q (w 0x1cec42f88430fca 0x13f411685070d5e 0xa0c32b422d8076 0x1cdc53d85b90b5f) (w 0x2d438c83ef0d0e 0x1ce438d8721168e 0x62c343844a8d5f 0x2bc49587610f92)) (q (w 0x2d1c14d87ca8897 0x2bdc3558b648dbf 0x1edc3e58afd06ba 0x1b7c05780ad0896) (w 0x13f421c8a570d5e 0x1b7a225c22d0076 0x112c3da8723015e 0x191c45f444b845a)))) (q (q (q (w 0x1a24357c9a10676 0x1f0236fc72f167a 0x2bc49587611696 0xec52b86df10f6) (w 0x112c11684fd0dbf 0x1ed414d87228897 0x1f3414d873a911b 0x268430d892c96e3)) (q (w 0x223401d872f0d12 0x2de612482cc96eb 0xc24344833b066e 0x1f045bec1a316f7) (w 0x21ec5bfc0af1256 0x2dc4225850716ea 0x13f401d822d111a 0x2bdc35e829e845b))) (q (q (w 0x10e43ca8afd06ba 0x8b413e810703e6 0x266c3448b3a8897 0x1df441f46bd8f4e) (w 0x1dd41878b3a9337 0x2cf45b1899b0efa 0x16e44d34b3b820e 0xc3c3448b6e934f)) (q (w 0x269c3bb88410f2e 0x41c59e86bd1676 0x1e5e04f887a8d7b 0x8b427e844b0d7a) (w 0x1af607687748897 0xfbc3ab4b3b8d0e 0x2dbe3e48775016a 0x66c5baca570675))))) (q (q (q (q (w 0x1d845c0c0b50e7a 0x2cec5b7825d11ae 0x16bc5b24b3b89fa 0x1aac3c985b914f6) (w 0x11541af835d15ee 0x7cc21c803b1676 0x21ec225822d020e 0x2d41f7874094f7)) (q (w 0x1d7c3d387990d12 0x2dbc12e8b7487df 0x1d7e0838b3d16c6 0x275c28d83e714d9) (w 0x6cc40b43e78b72 0x11541ae83e71082 0x1d7c08381f31252 0x112c27e843907de))) (q (q (w 0x8b40838a7b167a 0x284c3e443e7813e 0xf9c43d43ef8ec2 0x1d8c076822c87cf) (w 0x11ac59843e787ce 0x27b4504444b820e 0x20623afc69104ba 0x10e404f81b31252)) (q (w 0x210c4ebc87b0f66 0x1de43f281910896 0x2a321f3c22d07ce 0x27c4d3827d0352) (w 0x27b45a0899a93db 0x266e04f89a716c6 0x27b634481a91681 0x266e04f899b1082)))) (q (q (q (w 0xcec19e82d70605 0x24fc18183369427 0x284e509824904a2 0x260a4cdc99b10f5) (w 0x141c4748b3f016a 0xcf416e830294db 0x2d8c41f825d0676 0x16e42d78a4294f7)) (q (w 0x21ec05a874f14f6 0x2d447345af8f82 0x16bc34489ad0f92 0x195c141869a91cf) (w 0x239c2dc8a431226 0x41c2bb809f0366 0xc2435745af8b5e 0x29b42d7887a8d5f))) (q (q (w 0x94417745af8a0e 0xcec19b86478c8e 0x252418489a10266 0x16bc42086890352) (w 0x13f44cd803b020e 0x16be11683e70a0e 0x16bc42181a913ad 0x16be1f38507045a)) (q (w 0x204c33a86111299 0x1a142f2867b04e2 0x1e5c3ec89a70fc2 0x24a43e946758fc6) (w 0x1d1447781b30872 0x1f643cd809f016a 0x1f9433a87b510f6 0x8b41f385070b5e))))))) (q (q (q (q (q (q (w 0xb643ab422d89fa 0x212439b89f90156 0x79c55d43e7813e 0xa920f3c3410a96) (w 0x17cc1038229026e 0x24343dc83b10cae 0xe5209bc0190682 0xd04051810906b2)) (q (w 0xa3c3c386568213 0x27e40e2862d0566 0x4dc08482a58e62 0xec13e81e70a82) (w 0xd4404f84ff0a06 0x16be21c8afd0032 0x2ac509818b0ea1 0x1a1c2ce87310ede))) (q (q (w 0x141c01d85af07ce 0x27e40558a928ceb 0x19d43c3c84b0e72 0x10e422b803b013e) (w 0x239e2ce885c8ceb 0x217c4268b470b5e 0x16be01d822d0cea 0x1aec3a781970e79)) (q (w 0x20e4540874e8ceb 0x266e3448a129227 0x2b7c05586751226 0x2ac48949ad813e) (w 0x7da489c09f0e5e 0x81c11489d78c6e 0xec404d86570be6 0xd6448687b90782)))) (q (q (q (w 0xa9405580a308e2 0x115454183510032 0x27c13e803b0872 0x27e416b8ac6854b) (w 0x1d4253dc73114db 0x2dcc53d80ab14da 0x143c34482a507ce 0x27c27e89ad0a2a)) (q (w 0x1d6a152c03b1226 0x213405589f905b2 0x1e1a1f3c09f0e76 0x8b404f83e7054a) (w 0xa9643d85af0076 0x19ec53385e90599 0x16be187868704ba 0x94445f89230619))) (q (q (w 0x62c1878a790492 0x18dc1e4845a861b 0xb3432a8657044a 0xc3401d45e98566) (w 0x17a405a87190a76 0x2d438c85af0e6e 0x1ce4390871b15fa 0xc3601d843903e6)) (q (w 0x79c2a08109026d 0x1d8457e85af0f92 0x24ac05680af0f96 0x141c28184ff061a) (w 0x42601d84fd0872 0x2dc2186c59d0e6d 0x90419e45af8dbe 0x1454287895b0bd2))))) (q (q (q (q (w 0x68c18684550b5e 0x1c8434480b50e32 0x7cc39c87310e5e 0x2dc4084803b09fa) (w 0xc3611682a50872 0x16be00980111699 0xcdc19e82510605 0x4245bf830c8bd3)) (q (w 0xa945b8803b045a 0x11c1ca410990f6 0x1aa40018359030a 0x7cc1d8839f121a) (w 0x11e05380b50032 0x1dd407580590ded 0x2d8c11b850703de 0x186c18186790cfa))) (q (q (w 0x22fc14782d7127e 0x2c340e2862d13f2 0x8de27e88491002 0xa96283859d0edd) (w 0x1df40d48a6d1071 0x124c4d48750861b 0x3ac1c58b090dc6 0x212c3b7813701ca)) (q (w 0x41c0f9846b089a 0x10e4238815b08aa 0x186c2db86d2873f 0x184c147858b0652) (w 0xe7c0e2862d13f2 0x79c0ad85411426 0x13fc22a83510032 0x10e429d85070a06)))) (q (q (q (w 0xca604f827d09fa 0xacc22a83510fcd 0x71431689f90c26 0x10e419488391082) (w 0xca627e809f13da 0x97418688d70549 0x13f419482370d0e 0x2143654237813e)) (q (w 0x248c091815901d6 0x92412d8251117e 0xa96187819b0666 0x195c1e488511219) (w 0x2bf43ba82a50566 0x10e4283850309fe 0x216c08381f309fa 0xc345b186ae861b))) (q (q (w 0x2dc05387570336 0xc3627e87c9016a 0x235c2838b8107dd 0x23a405a8b3e8653) (w 0x9741948899073f 0xec11b830d0d0e 0x1e7a186c22d0212 0x46c2c380e500b2)) (q (w 0x1d8409b838b0926 0x56c04f844d0f96 0x1d641208046826f 0x10e418782a50666) (w 0xca605a815b020e 0x9041d8ca570665 0x41c1948777008e 0x115400c81e702b6)))))) (q (q (q (q (q (w 0x90c0c243298872 0xf241d488cd0d52 0x195432b82070c6e 0x640f381f3008e) (w 0x1e4c05a843908aa 0x4dc08383290566 0x115400c81e70a82 0x14ec283850309fe)) (q (w 0x8dc27e843908d6 0xc3411681090076 0x195431889a0826f 0x1f0434485e90566) (w 0x1d3a0c2c4fd0f96 0x17a4344876d054a 0xf244da851a854b 0x115432a8657093a))) (q (q (w 0xa94159810703e6 0x1d62152c43909fa 0xa9442087771696 0xa0432b42a589fa) (w 0x10e422a88550f72 0x25242878515016e 0x2d408381f3054a 0xc3409b839f030a)) (q (w 0x42401d822d046e 0x616473884c826f 0x24fc45f830b0675 0x249211bcb0d13f2) (w 0x2d4023875b0482 0x6442a082370f9a 0x13fc4e7869303ce 0x11ac29d85070a06)))) (q (q (q (w 0x17bc426809f020e 0x217c0c284550032 0x4dc11681090076 0xacc3f340478872) (w 0x71431689f90c26 0x221c2ab8336830b 0x50c27480791352 0x94445f8123028e)) (q (w 0x1de40d483b104b6 0x195424e885083cf 0x21643ad81e70566 0x6143e680b5014e) (w 0x210c0d481b31032 0x213422a8351008e 0x10e404f813710be 0xec08381f3045a))) (q (q (w 0x22ca023c87b0212 0x1f6c446879b013e 0x42643d822d008e 0x2caa09bc5071655) (w 0x1f3c0d987d310b2 0x2d43a288ef0fb2 0x11541a881850f6a 0x1f8c3ed809f0872)) (q (w 0x8b402381370f36 0xf2a023c87b0212 0xcca084c04709fa 0x62c0c2c887117e) (w 0xa343ad81bf04e6 0x21ec04f80ab0512 0x1d6a0f3c46b139e 0x113404f80ab0b6a))))) (q (w 0x79c421887b0e76 0x1cec5b8862905b6 0x13f423585770212 0x2a5a0f3c03b008e) (w 0x21345b8822d838a 0x11c01d81e70212 0x3cf 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(3,1769950938648330244),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(14,792726454290980997),(29,168),(31,631425893818105602715646574740),(35,623959864874287155542561038400),(36,454910297179234340),(42,7969808679346279424133),(45,76472823231868950190997600),(51,900812294652559497),(52,1080987069898621072),(66,131401304367238),(68,1139510222869700741),(77,563017029469773901),(93,7822126636516986896468),(111,954862087519273109),(113,8412688192242479177875),(116,8265100717857529208985),(121,84121498599454),(132,5172492331871414570389653542314048),(135,7969754636150751002757),(147,9224371956933029240979),(149,75564874335441879278280851),(155,7084238828380145508416),(158,837758051981418645),(160,328780366661976081),(162,8255160407),(170,139103321989265),(194,58337607609941672504590495),(216,594282856124500891624589729940),(217,8301940149613870915732),(218,76473782561672965406498973),(222,1315079681447600132),(232,2515298597341762051054508045631516),(235,9408857399971791863974),(243,3914881425361789602922382234394688),(244,1139540463197888669),(245,262470492037476336092599304198),(249,548888),(251,262462633392378466706752110620),(254,604181237950603191448037507108),(256,14905541226988472623148),(257,12483674284),(259,68725651152941),(260,77078319285468826546208958),(263,130298906689604),(265,572019281391935567),(266,9445800424966601416864),(267,623995531359238162279860240532),(275,69827176046639),(278,1139536612759609513),(282,1153027620096827559),(285,12953469103),(286,1153061708313116883),(287,8781442908838572581009),(299,106115355779217),(300,633902378470266619079974944941),(305,8449599696438547423365),(311,1819486138784964626),(324,103366241058964),(328,77380587498735597255950484),(329,9335065917328211574932),(337,549493036112388155),(342,53332153090079),(347,68725651284027),(353,76170222544800060187263008),(358,106115557081245),(360,103915996954781),(362,139100905914525),(374,76473782561664169179316385),(377,1153027619291398303),(378,6641395388264651063326),(379,572019280922140745),(385,140200686117036),(394,77078245219249011094184093),(402,972865490711109768),(408,1153027620096704657),(415,80273342496835),(419,27112800355),(420,108311694327940),(421,109411205955716),(422,116008275722372),(423,124804368744580),(428,2150158273491421285300415744196626),(432,1080973868241920017),(433,11953940561512800755716),(440,1026937276964864197),(441,1026932878649892996),(445,1468216364308684806),(446,1468220762757849094),(449,8043748802220925706372),(452,963883583378350214),(461,2150158273491310627356720604135430),(468,15053020595190753755202),(470,112709740839044),(473,113809252466820),(475,454917444139106381),(476,120406322233476),(477,121502545084448),(478,1148557008569901229),(482,1801498680323637266),(483,572025877991931983),(485,140204712902849),(486,140204713058494),(489,4868332964281059952614886513688712),(490,1153060606586691772),(492,125357748953229),(493,1080994217999442092),(495,855775197189120087),(498,1468218013576126470),(499,5152209938892817466144016176947221),(504,1157564200911634496),(505,9445818439365111021737),(506,1153061707239014572),(512,9408965499558397796542),(514,1080994217999302828),(517,1139516820744937641),(518,7895967663704539095192),(519,815235655193903188),(537,508962288934953008),(538,140754602696879),(541,436895898468089885),(542,7969952809929397239961),(549,9371635109463182794839),(557,20771479616327491572077834781940203566),(558,8301994206003068993669),(560,990910679573102740),(564,6678284360167790911561),(570,1139514621720789020),(571,7969952794534355206277),(573,14966915271),(581,8449622216635707965641),(589,1031441426146336915),(600,5192923328738667914020240177209492),(604,262471398990104467994314973190),(612,8275485589386824681509549414883394),(616,4462605536486995554869333811789852),(635,1135030266232471708),(637,14160740439),(640,76472380379406792505098386),(659,1148541612991152288),(667,9371954918370355814558),(668,548917),(674,572025878662602781),(678,140204712665248),(679,76473782561672966145056988),(681,9335065929974743072916),(686,17114218671),(688,1148541612990898329),(689,125906229502109),(697,1153060604975915181),(698,1148557009173881022),(703,18777495625973433720823837405930176548),(707,972865490711117959),(710,743162665241452636),(711,572010485164671007),(713,9445872508951535780027),(715,117110136406169),(722,1139534415213011140),(727,981897982156111924),(728,76472970819353782246613160),(729,12752167078),(730,42041460313227718019010626660561256596),(733,76472749255711228795715614),(734,1013430327178879177),(736,9335065929974877429893),(737,563005485335814217),(739,13429734148748914294828),(740,307042076661112988414421516332),(741,9335178524913699397813),(747,103912372674652),(748,8449478080004806123673),(752,1648379043718479918),(753,1648386740299874350),(755,9445881522748665897167),(756,9445881489759759835296),(766,139104395731104),(769,77378373745324965554774164),(770,508960090515644448),(777,124806717800596),(796,69825297342526),(797,69825297096763),(798,8117436686676624883865),(803,5172638446578192265074828335456412),(815,1153060608667254972),(817,53332152991775),(826,869283245211238428),(843,76471679349086047502598174),(844,1787965337157812228),(845,8412616116498780954676),(846,19949416080169151068422148),(847,1842008532686258180),(848,59380406575172),(850,3350805),(851,3350811),(853,3252517),(854,3285285),(856,14352044320389790793794),(857,1783483730447679532),(858,1080924390957080656),(859,1842030525603495980),(860,14499618272979467206722),(861,869283249305419806),(862,131951663906846),(863,3350841),(864,9408965499556451442860),(867,1000293637481139055464473378866),(870,3252551),(871,3285319),(872,14942340130748496445506),(874,14610298737421724516418),(875,77380587593325485431103688),(876,80273342496875),(877,92368775725188),(880,508962288800735305),(881,1026900988382969956),(882,900800198816596040),(885,954843394345042004),(887,1652879341253935148),(888,864771401797632064),(889,1134987379439861884),(890,1143994578694602878),(891,1080944183911415920),(892,963850593599782998),(896,9408969986663605567636),(899,1010197460063806521014512951362),(904,55531914371117),(910,1148557009174143198),(914,68726255427661),(915,684627416702812184),(922,123155570753566),(927,66498890031610683836121220),(931,959366238379032733),(938,109961431023646),(942,69826371108951),(943,72846082535908822301802655),(946,711649014467035166),(953,68916889154720540321357977),(957,77380587534779238151790760),(958,1148550409084117152),(959,9408979020801700782261),(960,66498779337639292866560134),(961,1008886589873487968),(962,9335047902374241239068),(964,9335065917328211706016),(965,4949452701289053704875105606770758),(966,1026940575633997924),(967,9408979022453182972082),(968,32040224014508261408079938),(969,138548733771806),(970,138546786844696),(971,81919790997589),(974,508946894630887441),(975,810728206269186100),(982,9335065917328211706009),(995,69825297080351),(1000,105563385004096),(1007,2150183035919168982243682177048642),(1013,140203907358897),(1015,4685981954811332124701),(1017,13221699716),(1019,8301994206003069091976),(1021,68726725238869),(1022,633901773896676373164203933900),(1023,117110136447109),(1026,121502545199136),(1027,4612194980715517313041),(1033,17114325164),(1041,119688268305299409180672066),(1048,9371815265544851914804),(1054,1157565308946219104),(1059,1139532208941039644),(1068,17614197988489741427524116663320698901),(1072,99517413433477),(1073,846776247090651269),(1074,69827377741886),(1075,6308946005),(1076,6383316631413488566420),(1077,563009333223923780),(1078,69825297276990),(1079,436899747228942367),(1080,9408979012007554154677),(1081,563003286044123168),(1082,4612194980715517452305),(1083,544759509646406076895413289100),(1084,9445881522748330311893),(1085,50583374045204),(1086,69827377725500),(1087,139100368904340),(1088,73752444949314405024301189),(1089,968391031363379333),(1090,9297884160865784561694),(1091,106115691282591),(1092,8006697660041149349940),(1093,9408979022452780179644),(1094,105565197107264),(1095,869283249036984350),(1096,9445881521098324451487),(1097,9408979020803512697013),(1098,1148557007965921461),(1099,7969952822025031950489),(1101,8301759998481479745564),(1102,8006751703236677795904),(1103,105564458254400),(1104,12885491776),(1105,10201137176),(1106,69827377872990),(1107,42540427933790804778689814218281549996),(1108,968384434159108228),(1109,1139528917520589001),(1110,8006751703237483102272),(1111,9371923354684687646792),(1112,8006598580850152505374),(1113,125906229469332),(1114,8117540287063797440665),(1115,9408979022453115945148),(1116,9334908288592877338778),(1117,7121168378863580069916),(1118,689132662241525788),(1119,106115355779241),(1120,9445818439364976648352),(1121,76473782561661419192287373),(1122,436899746289025041),(1123,436900846605934617),(1124,139104663273524),(1125,8855126288044705611828),(1126,262470492037476332793191841836),(1127,1098995419684708499),(1128,846776247359185044),(1129,563003284634443793),(1130,9445872513898734166197),(1132,9445872513898734067869),(1133,77380587606836832189685934),(1134,9335025395928627650708),(1135,134153036538004),(1136,105015844151461),(1137,139648245465214),(1138,9445602264933595340953),(1141,7822144650911939199040),(1142,7895931627206777421888),(1143,725165861937872960),(1144,959370086871089300),(1145,725165861937872926),(1146,1139534415481462938),(1147,1153061708782878910),(1148,7969862734086948462728),(1149,9445872482559699689625),(1150,563012082607030332),(1151,869298093920936096),(1152,7969714102104837128325),(1153,711652310518341665),(1154,1153061709319880926),(1155,6936790978778857381956),(1156,436900847075713049),(1157,139100905971886),(1158,2150183033198643116711202311913476),(1159,4612194984565687156772),(1160,1139531116677685405),(1162,1126034062429536443),(1163,139100368904339),(1164,139100368904325),(1165,69827377856604),(1166,1153054008711315613),(1167,8412616123095850721344),(1168,508960090381426720),(1169,140204578291884),(1170,1153027619291390109),(1171,508960090515283985),(1172,454914145604223049),(1173,810733700538114069),(1174,140200686010537),(1175,134153036538020),(1176,69827377856572),(1177,131404458352762),(1178,62871263824369476659413128),(1179,1099004215777730733),(1180,13423140936),(1181,67627213692996),(1182,12886270016),(1183,106115557138606),(1184,73752740007131645353918492),(1185,7084401004151520624668),(1186,68725651431484),(1187,7121298999747663880337),(1188,76166975773727347460767768),(1189,1098981675319574661),(1190,1098977826827509908),(1191,900799097895395409),(1192,69825297104947),(1193,869298093987987615),(1194,436895898602283028),(1195,436900846605959197),(1196,436900847075696665),(1198,7121298999746992791697),(1199,1126004373065261210),(1200,1153061709319880894),(1201,77682892889259078853328926),(1202,66497856775239681491239059),(1203,77380661434346623453364254),(1204,508967236401635345),(1205,1148548761762881695),(1206,98966314582046),(1207,9335025395928627650713),(1208,563003286043746333),(1209,563017031214735452),(1210,563017031214342189),(1211,9003002018649834406021),(1212,563017029805154349),(1213,9002984003701568995476),(1214,572024228724351007),(1215,7674638247921580048417),(1216,1153027619626934417),(1217,562997787881611284),(1218,562997787881611289),(1219,954848893111279748),(1220,14647138180724012105732),(1221,5213094309532466471032427897823368),(1222,562996688168656916),(1223,117658348617861),(1224,16443228326),(1225,69826371051551),(1226,633897844481704544924962390160),(1227,8302007728900404797638),(1228,50033618206751),(1229,9408852893623049855136),(1230,1148555359034204353),(1231,869298644079460476),(1232,1153061709118423233),(1233,68916151280401209981665300),(1234,9003038032051945513128),(1235,6678387956154769383516),(1236,7969754636151019479173),(1237,73752444805181622010978437),(1239,1153027619291398301),(1240,7969898751339095335045),(1241,572025877857533981),(1242,52232641462351),(1243,563017031214735420),(1244,1148555358832672943),(1245,4685981954812607651913),(1246,105011884302430),(1247,1153061709118185650),(1248,9372081014208897974367),(1249,846776246755106969),(1250,132504104681649),(1251,454910297112125460),(1252,9445872506202488479932),(1253,1130537659506532500),(1254,1153054008711544992),(1255,1144031963700273247),(1256,508960090515300369),(1257,4169401057655868620831),(1258,140200686010534),(1259,2535605765745018684318307206922268),(1260,103366240837765),(1261,103366240018453),(1262,572025877991768095),(1263,122407650373614628820762655),(1264,6936791004618454507588),(1265,999917878962176135),(1266,124807187701924),(1267,508946894630821896),(1268,9445881521095975510191),(1269,8302025742199402438809),(1271,1144052852139401240),(1272,9298185943824139460677),(1273,7822131125819338842196),(1274,563017029335351325),(1275,1031423832416788613),(1276,1031427680908943508),(1277,1153061709118578910),(1278,11946737727),(1279,508966136420106257),(1280,9445881514501254799550),(1281,1153061709319479477),(1282,17614197995917986568899581444951810054),(1283,633901773896676373163666931885),(1284,9445746381770133438623),(1285,12752142471),(1286,9335065929974743187604),(1287,139101174472878),(1288,562996688168853533),(1290,9371972920119111884869),(1291,1148542163686572198),(1292,8449581680390569533588),(1293,73752444949314401467441285),(1294,572025877991792671),(1295,9445881516150320775340),(1296,959366238378991749),(1297,125355601207437),(1298,1098977826223325317),(1299,1139510222869659781),(1300,810733703222796349),(1301,959382732328190084),(1302,9371909846632638414880),(1303,348491185633614272747359012979740235178194),(1304,9335178530960543547549),(1305,98966315237428),(1306,1148555905232871591),(1307,1153027619291521184),(1308,1008890438164185184),(1309,123155571048544),(1310,4169401060404647960601),(1311,7969898762884168753285),(1312,564567155771003225575670390932),(1313,563009333827960868),(1314,1080994217999442085),(1315,1153061709319749822),(1316,53332622811168),(1317,69825498669118),(1318,123314603042287727034376258),(1319,64079746868077093224218708),(1320,262473817100029646078455365636),(1321,7584178224),(1322,8265145769249180598430),(1323,106115690905630),(1324,9002984002601856114836),(1325,9445872510600199241915),(1326,981897982156210240),(1327,167),(1328,7121289985950399848601),(1329,8264880003536931782708),(1330,47834259333127),(1332,17614299407966004716580256585609658375),(1333,12876304794493026664514),(1335,118210385412126),(1336,1144032512651067518),(1337,138553766846531),(1338,572025879736918076),(1339,76472860125378542650794137),(1340,76171182081789450612244640),(1342,1148555359906676929),(1343,7896107245602079424593),(1345,6174711875),(1346,9408979022453853921468),(1347,122060220833993),(1348,1153061709319749791),(1349,7181475876),(1351,138552894587004),(1352,6678284360168126455881),(1353,869298644079050780),(1354,139101174407316),(1355,139101174407332),(1356,55531578957860),(1357,8523702366),(1358,1157494381789184064),(1359,1134991228535865468),(1360,1153061708514443454),(1361,134702322122836),(1362,9003002018100078477460),(1363,572024229395554336),(1364,563009333827764284),(1365,108312969494662),(1366,436889300592959505),(1367,1008926177124515936),(1368,572025878662856735),(1369,76170185763930494244798588),(1370,262470492037476332790507159556),(1371,9371815281487770419216),(1372,9335047910074916995096),(1374,959366236432547868),(1375,1837530228068040750),(1376,981902380337037398),(1377,1153061706366836926),(1378,138548733837436),(1380,117110941851805),(1381,67103352950441143683924100),(1382,572024230469533775),(1383,9445872510601273245907),(1384,572010485164277791),(1385,119688342092277903713206338),(1386,8855446076609772716231),(1387,9445602263833278390417),(1388,972895731105980511),(1389,4612194980717128228932),(1390,73752444949314404689027219),(1392,7969930299079227113607),(1393,9445881522748665798861),(1394,11946811551),(1395,423386199232208969),(1396,1787957642321502212),(1397,7084310912915574169664),(1398,104465551450281),(1399,119859250970779),(1400,436899747228540953),(1401,508960090515800137),(1402,139100368904345),(1404,436900845800595473),(1405,436900846606229533),(1407,68726724976693),(1408,1144031963364728927),(1409,123151745007640),(1410,9335065929974743187652),(1411,959366238378950809),(1413,981901280825409620),(1414,1031430430090764457),(1415,8191165085937522180148),(1416,8117526769666905809044),(1417,981897982155882520),(1418,77380587633871626241040558),(1419,792726454291046533),(1420,7859218286896569548936),(1421,7859218291844841676948),(1422,436900845800644625),(1423,1153059506269577376),(1424,12752142505),(1425,6973648475517619568776),(1426,106114818891945),(1427,990909029500002437),(1428,69824827506719),(1429,105563384447006),(1430,633902377437019264621860823188),(1431,846776246755074181),(1432,9371909829040452395032),(1433,572025879535558743),(1434,131399223705680),(1435,12752216230),(1436,869294245563105428),(1438,869283245211238424),(1441,1085491218207908000),(1442,68009198611774846918328348),(1444,869299194304921649),(1447,85772174868508),(1448,170161456337568177857095719329379058720814),(1449,8264988121267560022112),(1450,702645664308297756),(1451,6678424000347165720604),(1452,9371815272693489451036),(1453,554664239033938537583833481240),(1454,1153061709118423212),(1455,549711873971165366796736167960),(1456,140200686035113),(1459,106114818842783),(1460,106115020169375),(1461,140199679279263),(1462,9408852909566773862569),(1467,105564458582080),(1468,869298643810984093),(1469,9408852893622244475037),(1470,1148541612990996637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcea11bc2cf117d 0xb7c1678303117e 0x22ea140c6830bd2 0xc2e14082a58322) (w 0x236c5868643114d 0x23041248573117e 0xc3631482db0f12 0xcf419b82ff117d)) (q (w 0x283c45f8a368653 0x6a41cfc329059e 0xec622583f11086 0x11c0f381090f66) (w 0x2ac43f87448213 0x21ec4468723013e 0x4da0f3c0470212 0x237a09bc1e70212))) (q (q (w 0x27c1f7c6291406 0x1c742fd84b08897 0x18fc32e865f0c4a 0xba45ae44b18ad6) (w 0x1d143c288ef0962 0x27c22587b5016a 0xba63ec863f09fa 0x21ea088c1110ad1)) (q (w 0xfc40f387e505d2 0x11e0848137008e 0xac414b81530819 0x1d82084c20304ee) (w 0x2c8209bc71b015e 0x166434a41e79026 0xba629d803b063e 0x11a206c2711641)))) (q (q (q (w 0xa644b642e985d2 0x253228dc5070897 0x1c6c1fa831b11ee 0x141c27e829d04e2) (w 0xba4023887b013e 0x1d542d087748a83 0x1e543b78929134e 0x150408380ed1166)) (q (w 0x27c28384390076 0x186c590454190f6 0x21ec09b831b0cf2 0x13f42a0803b0896) (w 0x2cc417480470a0e 0xba6023829d08d6 0x1cda225c2990f99 0x24a44d387290b42))) (q (q (w 0x11a2a0c8b30e62 0xec2a08573853a 0x17a621c887b013e 0xfd22fdc599107d) (w 0x24c07886e510c2 0x9c413e80b90e92 0x1c044fd467b820e 0x2054342867b0266)) (q (w 0xea435285fb0b36 0xba418f84fd07d6 0xec22a80191506 0x269c21c89290bd2) (w 0x11c4023887b013e 0x168442e43eb8872 0x24a44d383eb1032 0xec43d809f0872))))) (q (q (q (q (w 0xa5c430881287d7 0x2d5c07881dd0dc6 0x29a434c8093014a 0x3b43b785150daa) (w 0xec45983eb109a 0x115400c8a83013e 0x17a4138887b0872 0x1d440ce81b287d7)) (q (w 0xa3431687a9101e 0x195c15982c116a6 0xfac1ae83530792 0x21ec04f82e90bd2) (w 0x9c421c804708aa 0xec14e854086bb 0xf2643d809f0872 0x3b43aa84690edd))) (q (q (w 0x2d3c581819d0366 0x18b41e481070076 0x195415982c1051a 0x9c41ae850f093a) (w 0x11c43d809f05d2 0x1cbc05787c086bb 0xa7414c87208793 0x12761ae804707d7)) (q (w 0x23f22a0c29d0e41 0x16840ce87c91452 0x15dc3e0869b0366 0x1f0a2f4c03b0532) (w 0xd742f485fb8b2a 0x21ec04f843908aa 0x127401d804705d2 0x218a1aec0470532)))) (q (q (q (w 0x3dc0ea86f305a2 0x9c418d829701fa 0xa2410e81e6893b 0x39c37981c30062) (w 0x1e5c031827101e2 0x11543d8835113e2 0x10e42bb85730e72 0x22ca0f3c35d10be)) (q (w 0x1ec40f3884b0f2e 0x216440b41e786ba 0x67407681b30eee 0x2bc05a87390eb2) (w 0x1f2c22b8455013e 0x1ec4401884103ce 0x79e21c82e906ba 0x18fc43d809f007d))) (q (q (w 0xa7413886290e76 0xfe0f3804709fa 0x2c0410ec63f0d81 0x27c146894d1216) (w 0x18a427e846b10f6 0x1a041f742e984e2 0x224471879700b6 0x13f401f82e90076)) (q (w 0x2bc3e4403f83ce 0x2d4390405b8e6e 0x1012174c92b0e32 0x52c330806f00e2) (w 0xc7618e89b886bb 0xfbe479889b0e9d 0x6242a584170df5 0x1dc589457382b6)))))) (q (q (q (q (q (w 0x51c09181250406 0x17ac16a8ab90296 0x16c2b9863f063a 0x2a2418d867f0cfa) (w 0x18fc27e82e9026e 0x146c43d809f0a0e 0x17943e4405b853a 0x16c41e89050532)) (q (w 0x13f402381e7007e 0x277c13786c680ef 0xf042e48579056a 0x91c2fb85f50646) (w 0x69c3a18703014a 0x41c0f9815b033a 0x1dc22a887b07d6 0xbd428785150872))) (q (q (w 0xbc438e85db0c92 0x1a045238813040a 0x79c023805b0f82 0x17ea03bc03f09fa) (w 0x6cc092c69b0aee 0xfac3cc87c100ee 0x27c0f3803f00b6 0x10e4023845510f6)) (q (w 0xfc22580470532 0x12743ac403f808e 0x87448540478eee 0x259c2ed896280b7) (w 0xa5a03bc89509a2 0x101440983ad03b6 0x24bc33081bf038a 0xb9c48b89191126)))) (q (q (q (w 0x79e314863f04e2 0x1dc0f3829d0e31 0x12bc27e803b008e 0x14f426084bf0a0e) (w 0x2bd43ca4047807e 0x13040238107169e 0x11e01f8507097e 0x6dc03bc5b90b01)) (q (w 0xa745b087d883cf 0xad6023872f0f4e 0x16a18ec1c31475 0x2104314892f05ca) (w 0x41c18e8b5b0996 0xfc27e87a7056a 0x1d8a02dc271008e 0x1d1215ac71b053a))) (q (q (w 0xf0638c831d853a 0x132c33a82b5031a 0xb64293449d807e 0x146e14e86f089a3) (w 0x75416888630e4e 0xc6c07e829701ee 0xec24e84d1056a 0x266c18e42b584e2)) (q (w 0xec24e82b50e32 0x42215ac03f0996 0x18440df88130d82 0xc7613888df0512) (w 0x250c24ec81315d9 0x227a268c27105c6 0x9543f085b913fe 0x158c0f787db0482))))) (q (q (q (q (w 0xa5c01c8813037e 0xc7406086f103b6 0x11ac38284d110c6 0x1274168452784e2) (w 0xc76138831d05c6 0xfc26585270075 0x16c0d181a109fa 0x1bec4ff81ea8a4f)) (q (w 0xc8c14e864f0e6e 0x6fc0f7824104aa 0xe414b82f11026 0x9c4082803303b6) (w 0x11641a0847104ab 0xc7404f80c10a4e 0x131c24c84390342 0x145427e803f0076))) (q (q (w 0x11c02d82b5029a 0x1bc218ec15b08d6 0x204c04e829703b6 0x52c0a382890432) (w 0x7aa10cc86304e2 0x204c2b187db06ae 0x1bc401981db052e 0x86404f80c108b2)) (q (w 0x1f3c268886308e2 0xf0418e82710872 0xad428a803b16da 0x126426584c7008e) (w 0x13f401f84af00b6 0x204c16888d08433 0x2740a343238632 0x76c0ea810505a2)))) (q (q (q (w 0x13461388323052e 0x94c12a816b0df5 0x204c23881bf03de 0x1c9c0ed82970072) (w 0x304069829d03e6 0xf0418e821909a2 0xad40a6851516da 0x11c24c843908d6)) (q (w 0x132c01d84c704e2 0x13f401f84af00b6 0x9c41918b208433 0x2c8c14442558192) (w 0x5415ac1bf00b2 0x9c414b80e71026 0x2d5218ec0f103ba 0x95418e80bd019a))) (q (q (w 0xfc265803b0432 0x95614e87e28433 0xec5af887116da 0x204c15a86f2863b) (w 0x774138829701ce 0x33454f42b581e2 0xc7443882b5017a 0x11c02d82190076)) (q (w 0x11e01f84af09fa 0x16e34082d50961 0x2c3c14e80ed0e41 0x13f428384bf0ec2) (w 0x1ed210cc047007e 0xb560d182b5853a 0x1c8416a8b7b0569 0x1d0c10c87c10f32))))))) (q (q (q (q (q (q (w 0xb56023803f0996 0x2aa42c082bf0379 0x5c2ca87c30b72 0x1f2218ec7991466) (w 0x4943cc831d0b32 0x1ed40ce87990366 0x132c3a182d50ac2 0x208c35582190f82)) (q (w 0x49602387b7007e 0x1d8218ec0c71465 0xc7407681250a2a 0xfc265874305aa) (w 0x1f40a74125808e 0x25a203ec4b9026a 0x16842b287c9080e 0x1f422c869b0922))) (q (q (w 0x1e643db84af0872 0x1c0c0ce874302b6 0x145434084fd034e 0x16a03ec7cb0c4a) (w 0x18fc33c83190222 0xde425c405b8d02 0x1d0c21c84590722 0x101c3dd869b00b6)) (q (w 0x1f42b4856b0922 0xc6458a86250a82 0x145433c85db05e2 0xbd431f86810e3a) (w 0x1f0409287cb161e 0x13f402387b70432 0x1cba023c03f095e 0x12fc023807d8536)))) (q (q (q (w 0xa644774111807e 0xde42cd880c824b 0x1fc41cd413588e2 0x26a451c414f8716) (w 0x1e9c235814f0926 0x113409a80f10e9e 0x131c08881250872 0x1d3c3d38499008e)) (q (w 0x26d401f84bf0996 0xa643ec41118872 0x1a0c14c8722824b 0xa6c39c871b1512) (w 0x1f4023850709fa 0x1d8a09ac111008e 0x2caa0a7c2a5030e 0x53e0a787930a9a))) (q (q (w 0x61e3bb80fd0de5 0x1d043ac830b0e89 0xfc2608299029e 0x11c08881350a0e) (w 0x53e12381d0826b 0x11c27e83cb0249 0x44608881351082 0x4d60c681a30ec5)) (q (w 0x86638c8b7d0e45 0x862123c29b008d 0x44402382470532 0xf2c39142198076) (w 0x132c14d82990e72 0x11c01f84fd0432 0x1d042b0879a8433 0x2d3c5bd8b2a848f))))) (q (q (q (q (w 0xa9629d83ef048e 0xb560d4819d0e89 0xc0d98a650fa5 0x41c0f98439013e) (w 0x6cc2ca891e85eb 0x10e422c87d1018e 0xb541238b7b05ea 0x2684323833a85eb)) (q (w 0xc2e34483090652 0x131c1d482f50e8a 0x9f401f84990c92 0x145408381f3008e) (w 0xb5412384fd054a 0x1d12123c1110432 0x91c4a483cb00b6 0xfc25784fd05aa))) (q (q (w 0x86408381110a76 0x4b2123c0470532 0x107c52e84ad01ce 0x22b43e985650832) (w 0x18540c981a90a76 0xa941c589a2854b 0xc641898b150c4a 0x1f8c31f86810cf2)) (q (w 0x4cc25784fd0872 0x91c2658047016a 0x86408881a9007e 0x1e6a152c0470532) (w 0x1f8a16ac7b10796 0x18944d142f58616 0x15a418c8491162a 0x18fc34083cb148e)))) (q (q (q (w 0x13f421c82d505ea 0x864088827d095e 0x132c02380b50266 0xa64152803f048e) (w 0x79c1444047808e 0xb6404f845307ce 0x24ba088c4cb0eb6 0x28520f3c62d038a)) (q (w 0x10e408884590b36 0x210c0d18b4310ba 0x1d6c16c81e7097e 0x1ecc3e6803f0996) (w 0xb6443188e3008e 0xfc265875b0f66 0x80a088c0470f9a 0xb4210cc3170622))) (q (q (w 0x70c43181ef045e 0x77414b88e300b2 0x1f9414e873b04e2 0x1d6c3d987cd0222) (w 0x446023803f0996 0x3b43bc42478536 0x22bc4d488e2854b 0xe2c2ca8a1485ab)) (q (w 0x2994502845885eb 0x91c39d82d505ea 0x1ecc24c84390346 0x1d6c25f8843098e) (w 0x444023803f0996 0xb5614c87e4848f 0x4460238111048e 0x3f43ad89170de9)))))) (q (q (q (q (q (w 0xb6c4a589cf0982 0x1402123c62904e2 0xc340d182f5812e 0x20c4123884307e2) (w 0x1f9442f844d0f9a 0x68c1708328848f 0x8de11b82f28617 0xfc235829b048d)) (q (w 0x11c39d81110f66 0xfe023873b053a 0x238a123c3b10fc9 0x217c3d982f38112) (w 0x112c023803f0222 0x217c3d9803f048e 0xd7201fc0470222 0xa34144861b038a))) (q (q (w 0x219a023c62905ce 0x944084403f807e 0x42618483350492 0x291c4b084030a69) (w 0x91e0df892e8223 0x3400980110029 0x30406987268623 0x18d424f43178e32)) (q (w 0x1d9c494876e863b 0xc24128833a86bb 0xbfc10143b18d12 0xf9e260875a8783) (w 0x107e01f850510cd 0x6fc03c861b1185 0xa240a5828d008e 0x2782023c8630c52)))) (q (q (q (w 0x26dc4b982b308a6 0x1d7c39887370b72 0x1cbc38d8b3d1166 0xa8c164444b813e) (w 0x21f41b185c50af2 0xa8e31984551236 0x1b92164cb670e79 0x51c2cd87670242)) (q (w 0x12bc16482d910c6 0xcc1bc82710546 0x1b5436186c90d32 0x10e41a186d10d62) (w 0x27c04d85130a1a 0x261433a80ad0146 0x107c01d86330896 0x10e4238803f0a2e))) (q (q (w 0x250c43186f08547 0x1d140198ae501ee 0x28c05682710d3e 0x1c8c3b18707130a) (w 0x145c01d82a30f9e 0x22fc4a942a3807e 0x7aa1b1c2d90246 0x1dbc3b283570066)) (q (w 0x218c0a3809d06c6 0x143428b82d913f2 0xfc319809b0a26 0x9c416443638682) (w 0xb241b184708593 0x116422b84af0076 0x260c28b86750872 0xcc1cd4363807e))))) (q (q (q (q (w 0x2da43b7876506ae 0xb6406080d303ce 0x144c1a0803b0872 0x145c28686330136) (w 0xec1b182c9007e 0x145c20f843908b2 0xb2601f82a31306 0x1bc20c2c1230309)) (q (w 0x51c090836381fa 0x2b944a1412190c6 0x145c3b184af0242 0xd8a090c2710e8a) (w 0x4d409080c101a6 0xb243ec87630e8a 0x10e415184571306 0xfc28b841f0076))) (q (q (w 0xa8e30f82968243 0x1eea164c185028d 0x1a7c23883790b36 0xec21c80a3015a) (w 0xfc39087b70e0e 0x944164439b8242 0x16e42fd444b8666 0x92450486910f92)) (q (w 0xacc16682dd0ca6 0x25c3cf42dd8c66 0x9440c28149004a 0xc1c16e83330896) (w 0xe6c22b84af01fa 0x1d840cb89850e86 0x4843e087b50e42 0x145c20f803b0872)))) (q (q (q (w 0x96c03c4121807e 0xb240a1833307ba 0x27020a4c185110e 0x13f40a4876d0b6a) (w 0x1d3c14987588593 0xa240df81c30592 0xb26549867513f2 0x1cbc39c8b3d0525)) (q (w 0x27c22682c90156 0x186c0da80468593 0x1e143a2828d026a 0x1f8c055862908ea) (w 0x27c16487d90e46 0x4d654a8884808f 0x1ce40dac68f0619 0x2a5442042c98e5e))) (q (q (w 0x1ddc07b818685bb 0xa4e14481c30526 0x267c18281d50b65 0x4d4149c2dd0526) (w 0x1aec22682f4826b 0x26445c42dd910a 0xb6c0e18783117e 0x3f418382710d2e)) (q (w 0xc363b6884114c6 0x42c238804503d5 0x10cc0e8835702e2 0x90412d871508b2) (w 0x212c42d895310f6 0x6d45a188030eee 0x144c28685170872 0x1160f382c9007e)))))))) (q (q (q (q (q (q (q (w 0x75458b8097030d 0x114165899f117e 0x4d416e830d036a 0x4842358665008e) (w 0xec20f803f0a2e 0x3f407b86f0808b 0x2b944854047944e 0x3f404b86f0826b)) (q (w 0x11c09a82711296 0x1f8c3b1862904e2 0xfc28b803b008a 0x8dc19440458242) (w 0x1d8409ac68f032e 0x1f043da87cb03d7 0x145c20f803b008a 0x1164338121007e))) (q (q (w 0x18a416d89cb11a9 0x8de347830a8243 0xb2607680e70ec9 0x2d12165c2890386) (w 0x194c3a787510b72 0xb2c15982d91366 0x145c44780f11166 0xb2e01f86330a0a)) (q (w 0xb7625c869f0991 0x223c04f82cb0525 0xc2e01f85050a2e 0x1cf21cdc7df0c1d) (w 0x2f4066801501fa 0x145c4c182cb0192 0xa4a165c30b007e 0xfc2828517111e)))) (q (q (q (w 0x6d40c342938596 0xa4c05e80cd061a 0x11401d888f0596 0x61e01f85170a0a) (w 0xa4e01f85171655 0x29605980a505b9 0xa4a059c24b03dd 0x25b20c3c045030e)) (q (w 0xfc022824b8a2e 0x9444434045830e 0xf020c3c8e5067a 0x1144334293860a) (w 0x7bc2ce81d2808b 0xb4410c8aec8597 0x866138886310c2 0x28e05180ad0d3d))) (q (q (w 0x15e4307809504dd 0x114c48682b71236 0x6636886330032 0x9be39382190e31) (w 0x1d2215bc59b0dc9 0x132c15b82190b36 0x143421c801908aa 0x9ba10cc3430a26)) (q (w 0x86416ec983053a 0x26c21c84710076 0x3dc01f8633008a 0x28c137421981fa) (w 0x8641bc82dd014a 0x1c1c289850d0076 0x11421c84710686 0x28e07e80f7007e))))) (q (q (q (q (w 0x28c38d829d0089 0x1c9a051c03f0a2e 0x1ce451380fd01ee 0x28c14e80a58e36) (w 0xfc28b803b008a 0x8662cd87288147 0x9be1ab85950e61 0x27c22c829d0432)) (q (w 0xec02280a30872 0xb762ef86688147 0x246c1ab82010b8e 0x114c00c897916a2) (w 0x26c36886e70872 0x24cc2c840198c66 0x183c2b881dd052e 0xb22100c271012a))) (q (q (w 0x3c410080b9002e 0x41c319847106ea 0x6422a84cb0a2e 0x144c286803b0872) (w 0x41c0f987070d4a 0x6601f80450146 0xd5c45980ed0edd 0x1cf445889b08173)) (q (w 0x39c07682b70ece 0x260c05c83ef01e2 0x141421c801908b2 0x28c01d803f0a2e) (w 0x2e607887648033 0x27bc51380ed01ce 0xfc28b86650032 0x6601d80a3020e)))) (q (q (q (w 0x806485822f03dd 0x33405e80ed0171 0x28c01f85170032 0x18cc25b839a8033) (w 0x219a051c3430872 0x92c01f40198032 0x6402285410032 0x7443ba401990ce)) (q (w 0x6dc0f785990482 0x7742ca876f1532 0xf0c1cb804301da 0x2d40018a050e0e) (w 0x6421c8a6508b2 0xfc28685170a0a 0x1cda001c10703e6 0x1a3c3458723029e))) (q (q (w 0x15a439c8397009a 0x63426383c30d46 0xf2409b8a05000e 0x29c05a80b705d2) (w 0x14e45328459015e 0x13f400c827d0872 0xfc28685170a0a 0xe2c2358495095e)) (q (w 0x10e422a8003089a 0x1e0d987548007 0x116404f80b507de 0x145c28280190872) (w 0x141439a803f0006 0x62022c03f0a2e 0x2bc10c404d8532 0xc00c843908b2)))))) (q (q (q (q (q (w 0x4d43914003808a 0xc01d40458e72 0x29e348891c8007 0x1dba05bc2990fa5) (w 0xfc28b83570b2a 0x26c404b87648173 0x1d9c458800701e2 0x132c1f7873d0172)) (q (w 0x1e01f85170a0a 0x22c453b82990ec5 0x3b400387770172 0x141427e8019095e) (w 0x1e001803f0a2e 0xd7205cc5790f21 0x2d41f781b30b2a 0x1c076887b013e))) (q (q (w 0x145c28280190872 0x145c39a4007807e 0x1e003803f0a0a 0xd041ac826d0145) (w 0x26c286847106ae 0x62051c4390c66 0x53e10c81378536 0x53a0c6c29b0e4d)) (q (w 0x28e01f80190146 0x28a0a7c5df0be9 0x183a051c003000e 0x21ec48d827f0172) (w 0x144c28680a310fa 0x18cc04d80030682 0xe21c8019007e 0x4dc39780450e35)))) (q (q (q (w 0xfc28b8505009a 0x219c01d8003000e 0x1ce411b87188007 0x9743468334800f) (w 0xfe1788b488033 0x16b433482f11641 0x1eac138804d8b52 0x2d24529409b8006)) (q (w 0x15ec1af869c8147 0x79c36c88450126 0x194c3a982b310c6 0x7d42d685a70996) (w 0x24e3e287f90b56 0x2e654585951089 0x26e001809b0f89 0x165442283570af5))) (q (q (w 0xc3d585ab0b4e 0x6ce367837a826f 0x21c4078809310a5 0x21ec14e84af0e66) (w 0x4dc0d983c5012a 0x1dc423885071076 0x275414b87dd0636 0x16b421c860f03ba)) (q (w 0x215c3d585ab074e 0xc3e282710136 0x6f405c409389fa 0x1400083c50d5a) (w 0x1eac0f884390126 0x28a000c8670006 0x29c334884f05e2 0x20ec4ea81a310ae))))) (q (q (q (q (w 0xacc15e84bf0fba 0x284432986510ea6 0x162d485ad0b4e 0x67402d804d10ad) (w 0x1363a9883b108e 0x13428380ed0ee1 0x214c05780b50e66 0x9a43d581dd000a)) (q (w 0x42d585ad0c1e 0x13627e80030872 0x101c42b86810ac9 0x213c3b885f30a2e) (w 0x169c2d0849101da 0x1dc202dc4fd0b52 0x1414283885716d6 0x16c14d87328127))) (q (q (w 0x21ec25780931076 0x7740028853009a 0x16b430782690f56 0x204421c80010b56) (w 0x64338003026e 0xe1948b79135d 0x84440940058336 0xa240ee829703de)) (q (w 0x8340fb404d8386 0x2c9449f405b8456 0x25614382008127 0xa5a04dca350c45) (w 0x9c404940a38526 0x2be2dc87c28127 0xb6443188d10291 0x80c49183148173)))) (q (q (q (w 0x52617389c2826f 0x25ca0d9c19f0665 0xb4414441bd9276 0x89c0a741d18192) (w 0x9cc0df8202829f 0x116a0f8c28d0512 0x3943cf41f58b7e 0x1364274801283ef)) (q (w 0x89e303857e8403 0x16ba001c1a30005 0x2ad211bc4d709ce 0x1041a5424b86f2) (w 0x5fc20b854a8083 0x22fc1968b3684db 0xa1e13b892c84ff 0x1b92164c4210add))) (q (q (w 0x2332185c0e701e2 0x6dc142430d8372 0xd0604e812c862b 0xcd21acc1910501) (w 0xd7612e85cf0526 0x4261cf863f0211 0xc0a1bcc22f11b5 0xe6e33c837b877a)) (q (w 0x18fc33b8403148d 0xcec1678256874f 0xef618381950662 0xf0613489fd12a1) (w 0x19ac2ef85dd044d 0xcd2113c7c70cda 0x17b42ba43c38492 0xf26321895e878b))))))) (q (q (q (q (q (q (w 0x9c40ee840b0145 0xb7c18183c487df 0x102c14943c5941e 0x19601c80648807) (w 0x80a20fc5931389 0x5cc3a744338b9e 0x23411882648873 0x13cc32c42658122)) (q (w 0xf443fe444b8ba6 0x12a409843d18cb2 0x2ee06580ba88a7 0x27da22cc4850b79) (w 0x11fc2e0445b84e2 0x126634085e688eb 0x112a24fc6891121 0x10fc4cc444b8c4a))) (q (q (w 0x4de16881368963 0x2742053c1a3014d 0x1a2459644b78a16 0x11e54a80468973) (w 0x8720c3c191030d 0x169c0fa421d83f2 0xd76346835c83eb 0x4220c2c18b0309)) (q (w 0xe841b941098d06 0x1e04004846307ae 0x198431084670b12 0x18a4278828d0c36) (w 0xe8617380d70512 0x1dea05cc18b0171 0x10ca173c2e709d6 0x10ce32e865f0c86)))) (q (q (q (w 0xc64409890b048d 0x178a123c1dd052e 0xf0418a43198dde 0x5ec0c08718862b) (w 0x18a416989a48783 0x18a448581f08993 0x13ce0448a3a89a3 0x18a44858a5b0405)) (q (w 0x7de07581f68a1b 0x2372293c0510691 0xe9a29cc0c3088e 0x141c2dd45418612) (w 0x1cea2b1c4fd0a0a 0x15ce27e85050796 0x1bec17081790e31 0x56c18383bd066e))) (q (q (w 0x1bec1708330877b 0x1c6c0b1816d0e32 0x222a1dec15b077a 0xac2304579878a) (w 0x1b406a814a8af7 0x135c2738b0a8aff 0xcdc1bc833c89cf 0x8be117820286f3)) (q (w 0xfac2c4c29b0f69 0x10fc37086d48b27 0xf7a2d5c46f1312 0xa043b087cd060e) (w 0x16b6302815b02d2 0xe7c381815b0281 0x16b22d9c68f02aa 0x1eec2d987c10ac6))))) (q (q (q (q (w 0x16642cd829b0f92 0x4222d6c31f03ba 0x16b42c945b3878a 0x145c0a245ad8076) (w 0xfac391414592fa 0xa8c2c845b58b5a 0x21b41ba85db05e2 0xa8e23784730eba)) (q (w 0x16f638d85bb8a2e 0x16cc39d81dd026a 0x15cc151413588d6 0x1cec0ee81350e5e) (w 0x16d409ac46b0b66 0x1e7a2b9c03b0b5a 0x30c4b245ad8186 0x4400983488b67))) (q (q (w 0x92a1b5c36f06d6 0x92e1cb839506aa 0xd0e1a1834508d9 0x1ed21a2c1a306f1) (w 0x16643cc436f87d6 0x145c0f587c086f3 0xa8a0f5c31f0ac6 0x1e640f5856383ba)) (q (w 0xd120f5c29b0b26 0x14d21a2c2e10d1e 0x119a29ac3ab075e 0x13b432c83d709f6) (w 0xe9c27e852d0b5e 0x18fc2b9809f1512 0xc6c00087bd1192 0x14b614d81eb0f9a)))) (q (q (q (w 0x1f34296868306dd 0x16ba296c29b03d6 0x15e41b7457389da 0x23243de84e306df) (w 0xa6c0f587cd0002 0x4464836e8af3 0x7ae14d81eb0f9a 0x1f040f584af15e1)) (q (w 0xa6c29687610af2 0xdbe26d857283d7 0x14b601480230119 0xfac39181350075) (w 0x145c3b1413583d6 0x15ce27e8a770fca 0x1f442bcc68f073d 0x28322c9c0cf021a))) (q (q (w 0xa642b9859309f6 0x138c246803b01da 0x16ec3b64573826a 0xec0ee80ed0b27) (w 0x4d42b988430b6b 0x3b42dd87608ae7 0x15cc3e6803b03ba 0x166401d4573826a)) (q (w 0x171e35b8abe8b83 0x1e8a2e4c3731609 0xa6447545798af2 0x44426d87fc8bc7) (w 0x189c1e583090a6a 0x2fc29341118c7e 0x117c4bb84630596 0x149e31082968597)))))) (q (q (q (q (q (w 0x7f208ac115073d 0x1e6a0fec4370c1a 0xa2a2f2c7e10b32 0x36c23345e7837e) (w 0x4c0068011069a 0x17a631385d306d6 0x21e43fe83d708c1 0x10ca1ebc63f0c4e)) (q (w 0xa6c15a4433941e 0x188451083728beb 0x12344f580d10aa6 0x25dc2e445f789c6) (w 0xa2a2e4c4e30c4e 0xb6c46a81c50c36 0xf5c086856e838b 0x189c31f83d1091a))) (q (q (w 0x25c06d410d89c6 0x179c20289c887af 0x138c3fe861b05b6 0x96c19d46478c4e) (w 0x17a45678b048c9f 0x17a6271862706d6 0x186422580110699 0x17a4582853904c6)) (q (w 0x287a131c4e306d6 0x87c58588130a3e 0x18fc32e854f0b9a 0x101210fc49909ce) (w 0x3442334215842a 0x119c24783d88897 0x52c518861912de 0x189c065819b0362)))) (q (q (q (w 0x134a1ecc2e109e2 0x13ec231449994d6 0xf643a844d3891e 0xf643ad44e78fb6) (w 0x8ac2f045398d06 0x1824436854f8cce 0x134e06584d28b9b 0x1de21b3c3671621)) (q (w 0x29322f4c75b02c6 0x19d62a48547096a 0x283a33dc0eb0029 0x23c19e833b0472) (w 0x1a2e12d805f034a 0x1af234bc15b073d 0x1d9a34cc75702c6 0x1a760b180ed0b36))) (q (q (w 0x1bc2179c2f30f99 0x2c6c0788325019e 0x1a7e3e9889d00c6 0x134e3b384d30e79) (w 0x1a8e3e98b270fa1 0x123c59380f10e7d 0x1182352c8150f92 0xddc2d546a98fe6)) (q (w 0x1aae34686968b57 0xec29d80e912d9 0x126c593867a8d5b 0x1d4372449b8e92) (w 0x52c0a385b3030a 0x32c170836701d6 0x1d631384d30936 0x13c40c2c59f0e91))))) (q (q (q (q (w 0x58c2cf87548937 0x1c24036830a89a7 0x32c17083670296 0x126c03a816d030a) (w 0x56c000869f09a6 0x6c1c7846c80eb 0x6ec058806b0b9a 0x26240488a9d06b6)) (q (w 0x69412d868b0dd2 0x1c4c35c86d500be 0x166442487c9109e 0x7cc29d864901d2) (w 0x104c2048407020e 0x6e01d84b516ee 0x2ddc2cc83d90ead 0x151c524801b0076))) (q (q (w 0x11ba00dc6050a92 0x9c458381b703fa 0x442487c91196 0x104425785c10c4e) (w 0x6c14c85490a8e 0x3a41ec87428037 0x1ed41d0874480d7 0x1aac2f2406b80d6)) (q (w 0x2c600d803b0bde 0x58c34b85630a71 0x13c42d5878a830b 0x32c3e880170822) (w 0x6143ee87e10e8a 0x189c0b180b109ce 0xec00d810703e6 0x77418a81ee802f)))) (q (q (q (w 0x1bfc3bc805f04b6 0x56c2a680ed0d5a 0x4e40bc80170076 0x1a64579801b0276) (w 0x5c00d81331656 0xf645a740b18b82 0x5c2e080b11656 0x2d3c1d0896c802f)) (q (w 0x5c0b7817b0532 0x165401d40178036 0x1f4a00bc0170037 0xb2a058c7bb01d2) (w 0x97408a81d509f6 0x189c346843303f2 0x2fc07886f6822b 0x20542478b270d52))) (q (q (w 0x21b417883de817f 0xa0440c846f1272 0x105c2cd8709034a 0x5c01d8115017e) (w 0x151c257854904fa 0x1a9433a806a817f 0x14ec07481150f8a 0x151c257810703e6)) (q (w 0x5c2a384af0d46 0x41c01d829f0d7e 0xec29d80b10b3e 0x5c35180bf002e) (w 0xc2a035c547095e 0x1ac14c87bb0ffe 0x28ca058c03b002e 0x22d205fcb270532))))))))) (q (q (q (q (q (q (q (q (w 0x2c424780bf09f6 0x1d22035c80500d6 0x2c635583d90d3a 0x3c400a81630ec9) (w 0xc9406780cb01da 0x56c24780631636 0x2fe0b7875480c7 0x2fc34f80750161)) (q (w 0x5c035815b00c6 0x1ad200bc03b0002 0x1342031c5a70b52 0x1d8a035c76101a2) (w 0x2c0407680758796 0x5c28384fd08d6 0x9c410e40b18532 0x2c4076876100d6))) (q (q (w 0xec00b84fd0a0e 0x5e00b846b1602 0x1ae00b827d0269 0xec39183ef0e41) (w 0xa64035c06b002e 0xb9424e890a8163 0x204c14b40bf84e2 0xec3138246822b)) (q (w 0x314393413984e2 0x4e42b1873a8277 0x5c01d80b10e42 0x5c1f5806a8163) (w 0x29407e813a80d7 0x141c38d806b0ffe 0x5c01d86490162 0x2c600b813480d7)))) (q (q (q (w 0x6616d84030031 0x4e63418a57148d 0x1ffc02380c506c5 0x1bd203ac0750272) (w 0x1ffc02380fd018a 0xa7427e8075139e 0x1f9203ac5050a0e 0x6fc08a41398546)) (q (w 0x2fc084892f127a 0xfbc09c410984e2 0x189c235810903ba 0xa74058803b002e) (w 0xec235807500d6 0x36a00bc0b100d6 0x5c3d3406b8132 0x283c1938aec80eb))) (q (q (w 0x9f42c440998c42 0x2c405f87b48163 0x1f642718627116e 0x36439340b1802e) (w 0x4e6220846e8213 0xeb2086c6810219 0x38c2a9836d01e2 0x616068813b8bee)) (q (w 0x210c1f883590221 0x1d43ec859908d6 0x19942b94111802e 0x1f6439780e90222) (w 0x2572088c075002e 0xfbc0f541bb84b6 0x1f6403a8111020e 0x13cc3e04111802e))))) (q (q (q (q (w 0x1d414e82990e5e 0x15ca03ac0170222 0x4d400b8599021a 0x43200bc03b00ea) (w 0x119a086c0750b32 0x86c30c840507aa 0xb6c14885cb0cbe 0x44627186270d1e)) (q (w 0x5c03a848d0309 0xfbc39141858076 0x61601d8017030a 0x61401d80b10fc9) (w 0x2c601d801707de 0x11c0c2c5bb0ec5 0x5c03a8111127a 0x11e05885c10076))) (q (q (w 0x44601d83ef002d 0x1bc40ef80fd0309 0x11c06280d90222 0x166c01d80170162) (w 0x2fc45b40478076 0x2c627186270e76 0x1d4058810d05e5 0x2c601d801704fa)) (q (w 0x29205fc48d0275 0x192405f81dd0b76 0x2c401d801700ea 0x77407e85bc80eb) (w 0x34406280d90e4e 0xec00b80b100ea 0xec2cd8047053a 0x18e411340178036)))) (q (q (q (w 0x1d61ab8ada808f 0x18a026c2710099 0x11f2031c84f0822 0xea052c44308fe) (w 0x168401d40b18b3a 0x43630a847c817f 0x4b2088c1e50669 0x54c04e82ab027e)) (q (w 0x86c09e80308277 0xe741a581fb0442 0x11f44f184050732 0x4ec32e865f0c4a) (w 0x10ba0c2c09d02a6 0x7961d783b50dae 0x794212848b07a1 0x23d20f2c4d70c82))) (q (q (w 0x7920f5c449030a 0xa743ea41e5888a 0x400b81fd8e56 0x79631381e48437) (w 0x8763eb829d0e59 0x54e26b81530ad1 0x86c0a988f50439 0x135c2b481970326)) (q (w 0x190446c83ea82a7 0xc7c2b28427035a 0x64e0a984d70ad2 0x109432083af03d5) (w 0x7ae26b85690aca 0x188c17585830c25 0x197432c83d1140e 0x1efa10dc641075e)))))) (q (q (q (q (q (w 0x88600086290532 0x4f409682750435 0x197450382ab05d6 0x8842558641075e) (w 0x10940ce831f09ae 0xf442cf87a48437 0x7ac10d84ad0c2a 0x54c2b486410326)) (q (w 0x135c2b284250002 0x14ec0f588ec8327 0x1efa0f5c4d70ad2 0x1cb446a821b8536) (w 0x426b86410fae 0x10940c285688443 0x88422488f50aca 0x19041d7819303d6))) (q (q (w 0x19620c2c4d70002 0xa643df86290bfe 0x69c21780f50fae 0x19041d783b514ee) (w 0x426b85690aca 0x17fc32f4193830a 0x15942b488f5027e 0x410e413f89ae)) (q (w 0x15a40d6813f03d7 0x1594215819302a6 0xd7438f421d89ae 0x1cb447a813b0cbe) (w 0x135c2b4821d0002 0x180419a42218326 0x4ec096865f05fe 0x54c2b288f5013a)))) (q (q (q (w 0x89e26b85690346 0x87446a82210436 0x87600084d70c82 0x197c0fd86250809) (w 0x27409d812d0cba 0x6ac0d081eb11ea 0x6140c9821d085e 0x159432083af076a)) (q (w 0x6160a984d70ad2 0x101421582270359 0x197432f81fb0c4a 0xebc04e813b025a) (w 0x135c2b285690c82 0x10ba0c9c8f502a6 0xed40c981a1027e 0x135c2b28569075e))) (q (q (w 0xa64464413f81ea 0x87c0a288288327 0x1da43ea881b0326 0x29dc0d381e5085e) (w 0x15942b483af076a 0x4fc0c2815309ae 0x1f5409087bc828b 0x42c14e829b013e)) (q (w 0x1cac38588090096 0x1f5a090c4d703ca 0x4f20c9c7d5002e 0x28343df84ad05a6) (w 0x135c3208017088a 0x4f414e872a827b 0x64c32088c90cba 0x54c0a281210356))))) (q (q (q (q (w 0x135c2b4856502b6 0x1caa09ec185027e 0x1ac256413f8536 0x189c2228a0d12ee) (w 0x68409e827d027e 0x159432081450242 0x61426b856902b6 0x4862cf87a280d7)) (q (w 0x235409ec29b0f79 0x17d20a2c72b035a 0x1cac0a281a311b2 0x190409083d0828b) (w 0x1ac212842703ca 0x4860c284d70aca 0x15a429d85e30289 0x48432088c902a6))) (q (q (w 0x1594035842703ca 0x22a035c18509ae 0x59c37f4121810e 0x7ec1a0414582fa) (w 0x197c1ae8625080a 0xee20a9c13b0cba 0xdc40e780310206 0xaac03d865d0c4a)) (q (w 0x19041d7812d03f6 0x173c16f865e8063 0x19c04e803080f7 0x55432088d501be) (w 0x121423f848711ea 0xe7c28e84d700d6 0xa4c19c40318d1e 0x482033c9c50b9e)))) (q (q (q (w 0x38400f83050012 0x854202806f04ae 0x1894033842f0362 0xb840f481290cba) (w 0xed40808031024e 0x23d432088d5075e 0x1ac242847f090e 0x147426b868f0ad6)) (q (w 0x68c0a9803a8063 0x1a3c47a8031032e 0xc626b8641075e 0x4ec32e86270929) (w 0x190434784a900d6 0x19e0d4803109ae 0x1ae30a80990cb9 0x2663de80010f7d))) (q (q (w 0x4fa06fc29b0e59 0x189c04c80df0002 0xc446a82ed01c3 0xec03584ad0352) (w 0x19c26b86410d1e 0x7bc2c281d280cf 0x264432c806500d7 0xcbc50781d5131e)) (q (w 0x235403382df064e 0xc4347864109ae 0xec0d481ab032e 0x1ac029810480cb) (w 0x75414b898f04f2 0xb7c193832f141e 0x38446a865d0cb2 0x135c46a803b00ca))))))) (q (q (q (q (q (q (w 0x65c018868f0c82 0x5c3d140538352 0x147c4d040658002 0x5c00086ea80cf) (w 0x1a3c1cf87a480d7 0x192018c0530062 0x1a3c0298031073e 0x14e00b85788063)) (q (w 0x138c34781c50269 0xcd2032c03b0c4e 0xb6c2018643117e 0x19409a85cb0b62) (w 0x2a52032c68f09c6 0x14c0d180e185ea 0xa5a029c13500ca 0xcd420f8267046a))) (q (q (w 0xb6c34781cb0526 0x1960aa8a9704e2 0x206c090c0fb0a01 0x19417385b109c6) (w 0x1e92032c0530d1e 0x1e8a093c05301f6 0xdfc23e41298c4e 0x11d406d8a0c825b)) (q (w 0x1e9409dc44308fe 0x4a43d184e3068a 0x1960328053024e 0x148405280fb1595) (w 0x110c23f847504c6 0x1cb4116821a814b 0xc4347822d014a 0x37a052c06500a6)))) (q (q (q (w 0x49e02987bf00a6 0x102c20183c30a19 0x194347812705b6 0xf54323412789c6) (w 0x6634782db0032 0x6400180fb0275 0x1a3c05281270b4a 0x48409e401980ca)) (q (w 0x6440d872b0006 0x66347805300ca 0x14e19a82b1117d 0x1c0a032c35713cd) (w 0xa6c3dd40a58536 0x166c08580a50096 0x554090892b02b6 0x11343478003073e))) (q (q (w 0xcbc1e440a58032 0x1cc2093c32b117e 0x1742ea872900ca 0x740f782230086) (w 0x88c1ae87370382 0xa4c0ee81c1003a 0x49c0aa86fb066a 0x1c9c347839f025e)) (q (w 0x11400c80fb0206 0x2940038133063e 0x279a032c0310c92 0x10c02e872904de) (w 0x1cdc14281b703de 0xa5c13485990df6 0xacc1938a0f03aa 0x1c840aa82e900ca))))) (q (q (q (q (w 0x1a3c1cf812f024e 0x48407d81030e4e 0xc7c0228019089a 0x192405280070266) (w 0x37c3df40078062 0x1a3c226800301c2 0x1e00380190002 0x6629084850259)) (q (w 0xb72003c0070075 0xe7c01d403185f6 0x1e00381a90d1e 0x11623e861d0b21) (w 0xea02ec59f0075 0x1774336406583de 0x3ec1a440a58a12 0xb3c09540e18206))) (q (q (w 0x138422f41218c86 0x188452c412786d6 0xd3423e41298c2e 0x275c328412d8696) (w 0x43eb413d8cae 0xb0445e828c82a7 0x26fa0aac27d0566 0x84410189230552)) (q (w 0xc2421a833b066e 0x18dc31a81f482fb 0x64e0e081ee830b 0x20720d0c5c31199) (w 0x7c20d6c001002e 0x5c04c41b1927e 0x165436d41c58f7e 0x74e2cd803a839f)))) (q (q (q (w 0x115a0f2c2c50029 0x2cd42c841e9928a 0xd4c2df886a83d7 0x85614d879e83e3) (w 0x263210dc4e508c1 0x63210ec4cb128a 0x63210fc56f091a 0x87e344821f0352)) (q (w 0x1e3a110c0f51625 0x7c2111c2710c52 0xa7411041f1898e 0x89e1dc83b3075a) (w 0x632116c1dd0db5 0x103436d423581ea 0x8d617882350f3e 0x24c14b8111125d))) (q (q (w 0x204166411184e2 0xcdc470833c848f 0x9a6317845e84c7 0x19a42ed822d0b21) (w 0xd2c1a786f30c66 0x1c52e422d846a 0xeb41dc83b3044e 0x9c4311426f845a)) (q (w 0xd341a7866b0c62 0x8b611a822d0c52 0x8b428581010ec9 0xeb41d9826f155e) (w 0x5a4302422d8772 0xa6c11042358a16 0xecc1dc822d0f3e 0x24c0f34221875a)))))) (q (q (q (q (q (w 0x297414d86db0f3e 0xeb41dc83b3044e 0x26a116c0f50e4e 0x24c4ea862f0bce) (w 0xa6c36d879f04e2 0x25ca04dc34d069e 0x269c04f84570c12 0x1e7c11186f3097e)) (q (w 0x1b8c1a6834f0536 0x1c9c04d86eb045a 0x297411086f501ea 0xeb41dc83b3044e) (w 0xc2430881108137 0x1a2414d879f133a 0x26c55741118076 0x297407a87270222))) (q (q (w 0xeb41dc83b3044e 0x233204dc2210dea 0x8a426184b30a06 0x17cc2fc854b0a92) (w 0x88615b86da8223 0x271c2c082831551 0x35c10a422386ae 0x125c22f846509f2)) (q (w 0x1bac1c5834d0692 0x26c560806b0002 0x8841dc83ad0766 0x53c46642278e4e) (w 0x133425d82bb058e 0x12bc2338abd045b 0x1b8c4b985b9136e 0x1b6431982f70b2a)))) (q (q (q (w 0x1bac1a68349067e 0x2b0403586f30002 0xee41d683b30136 0x65c082426f8442) (w 0x9bc37a851b1336 0x26c36d818d0f3e 0x168a0c6c2270e4e 0x852113c59103ba)) (q (w 0x1bac393818d0c5e 0xecc04d8ac10002 0x11820c6c3b9075a 0x2abc188848d0176) (w 0x85625784b30976 0x225c27281e50f3d 0x150a137c48d08be 0x9bc557841109fe))) (q (q (w 0x25cc32a878d0c56 0xd341a48635042a 0x1ac37980010dd6 0xeb41d9809b1582) (w 0x8560c682210772 0x25cc0e7c1cf0f19 0x26c560806b0de6 0x9be1dc83ad0766)) (q (w 0x16e42f985db044d 0x2ec233862b0dc6 0x9bc25784c50622 0xd241a785ef0822) (w 0x1bac1c5834d0696 0x2b0403586f30002 0xee41d683b30136 0x26da137c18d0442))))) (q (q (q (q (w 0x32c3718015058a 0x1bcc22f84610c56 0x123444b879f00d6 0x6341a6826f155e) (w 0x26c56080010dd6 0xd241dc83ad0766 0x13940f286548503 0x225c3cf8281095e)) (q (w 0xd241378aaf091a 0x1bcc00086eb069a 0xecc04d8ac100d6 0x7960c683b9075a) (w 0x7b423387f709f1 0xa6401d809f14ba 0x18ac2c581b7050a 0x195c2db85b90f1a))) (q (q (w 0xd241a78015058a 0x1bcc00086eb069a 0xecc04d8ac100d6 0x182c0c683b9075a) (w 0x16e40e741ed83ca 0x2b0403586f30cae 0xee41d683b30136 0x9041878332839f)) (q (w 0x193415e85f914ba 0x141c3b281cf0566 0x10442a5854302b6 0x79431986f50442) (w 0x26c560806b0de6 0x73e1dc83ad0766 0x2abc10dc48d0435 0xd240f680bb039e)))) (q (q (q (w 0x26c56080010dd6 0x6341dc83ad0766 0x8a4190813c8177 0x19342f985f9040e) (w 0x162c0e58136827b 0x16e40c2878d044a 0x1d9409e86570b6e 0x150c09985030a0e)) (q (w 0x2abc27c84110a96 0x225c0688467091a 0xd3c05d879f0c5e 0xd341a4833f0db2) (w 0x63411080010dd6 0x1bcc0f286330dea 0xecc04d8ac100d6 0x112a05dc3b9075a))) (q (q (w 0x14fc57341378c5e 0x6e41148111119a 0x130c2be85f30bf2 0x18ac55786e30822) (w 0x1b642308467091a 0x18243038215067e 0x1bcc0f2864b0c6e 0x12bc09b879f00d6)) (q (w 0x4375818d0176 0xecc04d8ac10442 0xd241a683b9075a 0x1a24327842e8223) (w 0xc2455781a9043e 0xec14c84c514ba 0x1e7c08880cb002a 0x1bd405d84af026e)))))))) (q (q (q (q (q (q (w 0x1bac0c681e50c66 0xe2c03586f30002 0xd3404d8ac10442 0xee41a483b3075a) (w 0xb1c329406b8bde 0x26da04dc6b703ea 0x18cc48d8acd045a 0x16402640bb8b72)) (q (w 0x39c07886f9019a 0xa7439682990f7e 0x33437c404d8076 0x3c437c4111817a) (w 0x344478413781ce 0xa240788110827b 0x7540598832831b 0x132c3a682d1136e))) (q (q (w 0x18cc2cd880b08d2 0x164044882d106a 0x9c4583881b08b6 0x20dc09b818d0566) (w 0x2240e181368113 0xa7439682990f7e 0x132c23440898076 0x13602680888167)) (q (w 0x22602880590df1 0x11ac3bc89cf12e1 0x6340c882d4831b 0x1260248454831b) (w 0xb32017c02f0af5 0x3ec53841b9849a 0x73e1c289968397 0xb220f2c62f15b9)))) (q (q (q (w 0x70c0e541ed89c2 0x3d439d829b0f9a 0x76c37a41cb8f66 0x18bc0498297119e) (w 0x6fc0e1829304e2 0x81e14d87b30f9a 0x85604b809d0285 0x20a2098c4a70261)) (q (w 0x111c0f24207840e 0x81c14e87e483cb 0x1f340e188e2840f 0x81c39d803b0532) (w 0x101c4bf8716843f 0x150c58e8547156e 0x71c4268a430b72 0x6dc4718021004e))) (q (q (w 0x1a4a0e3c8190a0e 0x13143ad80050b32 0x5c42f848f038e 0x6345ac40059086) (w 0x14471802b021e 0x1f34421801710be 0x43a002c2a501d2 0x12340d488e30056)) (q (w 0x72c41b8829000a 0x81c39d821f0fca 0x32c10d40058f66 0x111c06284628057) (w 0x8c515410f8c5e 0xac2c3811b08c6 0xf5a0c6c19d09ca 0x135423f846312ee))))) (q (q (q (q (w 0x13e20cec4490c56 0x320e3c3ab076a 0x16ba0e5c38306fe 0x81e25083f9079e) (w 0x86e211841d0b5d 0xea10fc0f50f7d 0x8a608d822180b2 0x1d82116c9950ced)) (q (w 0x4043b0424d81de 0x936126872084df 0x9ba06dc00901b5 0x78411f42818a16) (w 0x7dc3b041e1859a 0x1ef445e80cf02c6 0x195c0c28654847f 0x61615982cd044a))) (q (q (w 0x1e62112cac30ad9 0x6e41984283917e 0x283c20f41b9935e 0x49c2d7424f849e) (w 0x3ec3cf41278c56 0xa462ca8798850b 0x11f214fc05f0f31 0x932152c4430906)) (q (w 0x1c0c1dd817f02da 0x101c20c841b0f82 0x3d40e2424d838a 0xaae08081c48553) (w 0x1c0c390815f0281 0xaa43de874305d2 0x1eec27184eb083a 0x101c2c7415f849a)))) (q (q (q (w 0x9360af87c1095e 0x1a0c3da816f0a95 0x101c12687cd120a 0xfec0af87c1095e) (w 0xaac3b0415f840e 0x101c2a5415f82be 0xaa43908175095e 0x137c3a182370f82)) (q (w 0x57e1e7815f0b5e 0xc1c199824702b1 0x16ba11bc03b04b6 0x1c82123c41908b2) (w 0x22040fb424d81ea 0xc3c33e86110c32 0x32c2a185050f9a 0x1d8439087b51112))) (q (q (w 0x152c437817f0306 0x106c3e084f90e06 0x101c2d783fb0832 0xe2c0af83cf095e) (w 0x81c54387bf089a 0x17cc50c80ae8307 0xc3c33e85db047e 0x22242a185050f9a)) (q (w 0x5ec3b087210f6a 0x1d0c2a5886f02ea 0x135426e84a50f82 0x2a1c3df8183088a) (w 0x81c2578407089a 0x2be1c5815f0f96 0x67c10384a7046d 0x13d41da843109ee)))))) (q (q (q (q (w 0x43df824702be 0xf3c3e480af0f7a 0x8de2fd803a8307 0x6043b081830f69) (w 0x1224390854b02d2 0x1f0427a84a308fa 0x43df82470702 0x12bc20380af0f7a)) (q (w 0x1f240af83cf040e 0x1f3405d8236815f 0x1f243e287b7047a 0xc1c0ee899108ca) (w 0x42c01d85f5013e 0x5c4025879d06a2 0x16bc10d83fb0e06 0x155427284d50e86))) (q (q (w 0x1ef41e782070ab2 0x1f2408087bf0002 0x1eec390815f0f96 0x25ac4a34183815e) (w 0x1ed43e68185061e 0x26ec1f183fb038e 0x1f042168069147a 0x1edc08087bf0306)) (q (w 0x1f241e78207095e 0x1eec390815f0f96 0x5a42a54183815e 0x1c8425784070f82) (w 0x1120c2c1830ec2 0x92c3e1404594be 0x12c42ca80a90142 0x139401d87430216)))) (q (w 0x1143df80010f7a 0x1074381804b02ca 0x1edc1f183fb07ee 0x1c8410384070f8a) (w 0x60c3b080af0f76 0x22c1850aaa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,712789),(1,1153045212618367133),(2,139649050722388),(3,16980385985),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(11,16980287575),(12,1013428127752904905),(13,229),(14,792726454290980997),(21,1013427027301343385),(23,990910679572848773),(24,572024230469034015),(29,168),(31,869298092913451057),(32,13355860100),(34,72543703579124463758934068),(35,2576145826152901525248643592126495),(36,3726656680789191196708),(38,14362001473),(41,633900865099139614818897830042),(42,7969808679346279424133),(45,2251617368972795316747496375877660),(46,1876169),(49,131948576776265),(50,96768164659336),(51,9445881521098324664513),(52,1080987069898621072),(53,80273342496881),(58,4612194980717128228937),(59,563012082606833700),(61,9445872508950931841197),(62,123155503644725),(66,131401304367238),(68,7895967656007152246870),(73,106115557138601),(74,626455393059973521956687487112),(76,117661972725812),(77,556722723944823243670832252445381093605405),(81,106114818867366),(82,572019281593229374),(83,132506252222621),(87,8855432565810689114164),(88,1974501),(89,6678284360167321051165),(91,109964048269365),(92,7121258456903845126292),(93,38388006967747942472499229),(95,1974473),(109,6641530511650192507015),(111,117657945423925),(112,14430019716),(113,8412688192242479177875),(116,8265100717857529208985),(121,84121498599454),(132,64381978300462753186365464),(134,1103503968993730758),(135,990910679572979859),(136,7896021699202881994838),(138,140199679328422),(144,76471679389624492671361171),(146,123158187999285),(147,4645228938148338070026940874915892),(148,972894631259168916),(149,75564874335441879278280851),(150,8191327264453851922564),(152,995397782834733202),(154,139100301754455),(155,117658012909654),(156,6308945939),(157,626465669888815059372287918226),(158,959370086871089305),(159,116558433779765),(160,328780366661976081),(162,711647910324084761),(164,1139510222534189209),(167,572024230469533743),(169,117660629770304),(170,604169449632333145829630550077),(175,1139532215786831924),(190,140754602696864),(194,72543814313633201056317492),(195,9445602263832808644761),(198,73752777004220176993034388),(201,6494033129601170997381),(206,567044548150699784109613613208),(208,170158797780179415287230888715701123924012),(214,139103254085719),(216,9002880402215824334996),(217,7121298999746992775313),(218,9335065917328211648672),(220,1153027618217631889),(221,7121298999746523029649),(222,4612194984565687418948),(226,139102583685172),(227,1135030266232430748),(229,981902929958609095),(231,1013428677844287695),(232,815247201072816281),(233,201),(235,9408857399971791863974),(240,71938207561559985049804945),(242,972894630655205523),(243,125906699329705),(244,563000536660934676),(245,8338820125309985980496),(246,77380144799408472895103136),(248,563012081533165641),(249,548888),(250,309519165997544756919495245870),(251,810735354369835060),(254,116561118691412),(256,1013431426018943123),(257,12483674284),(259,1004424226965717044),(260,77078319285468826546208958),(263,130298906689604),(265,572019281391935567),(266,846764701413171340),(267,623995531359238162279860240532),(268,92918933684248),(270,562996686692261908),(271,98966314860596),(272,10268778629),(273,37782916814587380084842549),(274,633902377437149884405962490016),(275,8855509137451392762054),(276,972865490711117957),(278,5192928283521582204839591849230480),(279,105015844151468),(282,4685981954811332124697),(285,12953469103),(294,118209580007448),(295,9445872508951535820977),(298,138551351017497),(299,106115355779217),(300,633902378470266619079974944941),(305,9445602263833949544608),(306,4868293345967529398097962876371080),(308,8117540287063797563573),(310,508960090381033489),(311,118209580007454),(319,1157531218985951398),(320,7932910669453532586036),(321,869296994744934452),(322,968372884924825652),(323,140200686084265),(324,103366241058964),(328,15369404468),(329,12953575596),(335,810732055298121780),(337,91267988701271),(338,999917329072046233),(340,139100301762612),(342,53332153090079),(346,105565196288025),(353,76170222544800060187263008),(358,106115557081245),(360,103915996954781),(366,572024230469156911),(385,140200686117036),(390,17614319690372888063741565640496234533),(395,6678405983748827086872),(396,38085258972469627871150124),(398,4612109407376003186714),(401,9408699764637844086932),(402,972865490711109768),(404,1153027620096778400),(417,6308945987),(419,27112800355),(432,1080973868241920017),(439,9335047913926496256052),(441,1026932878649892996),(444,16174710836),(445,1148557008569901247),(446,1468220762757849094),(452,963883583378350214),(461,77380661434362019100475585),(464,139102516584605),(467,1153061709319626942),(468,15053020595190753755202),(472,9408852893622512984224),(475,454917444139106381),(476,120406322233476),(478,77380587377115861690359832),(480,702645111263600673),(482,140204712665277),(483,572025877991931983),(485,140204712902849),(486,140204713058494),(489,4868332964281059952614886513688712),(491,810733705035423876),(493,1080994217999442092),(495,855775197189120087),(498,1468218013576126470),(499,9371648620262064889941),(501,12080840769),(505,9445818439365111021737),(506,1153061707239014572),(512,9408965499558397796542),(518,12752167081),(519,815235655193903188),(537,77380587606848379209392302),(538,140754602696879),(540,8264843959344669401113),(541,436895898468089885),(542,7969952809929397239961),(553,1004404982089474194),(556,123709756727497),(557,125906229338245),(558,8301994206003068993669),(560,990910679573102740),(564,6678284360167790911561),(571,7969952794534355206277),(573,14966915271),(588,2515281262251981731506388558430236),(591,1148555359034024095),(603,572019281592836113),(604,77077322904563873509220500),(612,1139536062601142440),(659,14161526950),(662,7674732831760427630725),(666,1008928926440464542),(667,9371954918370355814558),(672,1153061709319626945),(674,572025878662602781),(678,140204712665248),(679,110621398517234025210953791),(686,17114218671),(688,1148541612990898329),(698,1148557009173881022),(703,66498779238544706290983045),(707,972865490711117959),(710,743162665241452636),(713,8264889029429964832855),(715,117110136406169),(726,64381941429492603098791988),(727,981897982156111924),(730,1008890437694128215),(736,241),(739,33854018603818425759678508),(740,626466576952128180762808254664),(747,103912372674652),(748,8449478080004806123673),(752,1648379043718479918),(755,9002857884217955950761),(756,9371657643955940237345),(762,12886376473),(765,98967388717108),(766,139104395731104),(769,77378373745324965554774164),(770,508960090515644448),(797,69825297096763),(798,8117436686676624883865),(817,53332152991775),(845,8412616116498780954676),(848,59380406575172),(851,3350811),(852,8117540287059971965060),(856,14352044320389790793794),(857,1783483730447679532),(860,14499618272979467206722),(870,3252551),(872,14942340130748496445506),(874,14610298737421724516418),(882,900800198816596040),(885,954843394345042004),(888,864771401797632064),(890,1143994578694602878),(891,1080944183911415920),(892,963850593599782998),(904,55531914371117),(914,68726255427661),(915,684627416702812184),(931,959366238379032733),(946,711649014467035166),(953,68916889154720540321357977),(958,1148550409084117152),(959,9408979020801700782261),(961,1008886589873487968),(974,508946894630887441),(975,810728206269186100),(982,9335065917328211706009),(995,69825297080351),(1000,105563385004096),(1013,140203907358897),(1015,4685981954811332124701),(1017,13221699716),(1019,8301994206003069091976),(1021,68726725238869),(1023,117110136447109),(1026,121502545199136),(1027,4612194980715517313041),(1033,17114325164),(1041,119688268305299409180672066),(1072,99517413433477),(1074,69827377741886),(1076,6383316631413488566420),(1078,69825297276990),(1079,436899747228942367),(1081,563003286044123168),(1082,4612194980715517452305),(1083,544759509646406076895413289100),(1084,9445881522748330311893),(1086,69827377725500),(1089,968391031363379333),(1091,106115691282591),(1095,869283249036984350),(1098,1148557007965921461),(1104,12885491776),(1105,10201137176),(1106,69827377872990),(1108,968384434159108228),(1109,1139528917520589001),(1113,125906229469332),(1118,689132662241525788),(1119,106115355779241),(1120,9445818439364976648352),(1122,436899746289025041),(1123,436900846605934617),(1124,139104663273524),(1126,262470492037476332793191841836),(1127,1098995419684708499),(1129,563003284634443793),(1135,134153036538004),(1136,105015844151461),(1142,7895931627206777421888),(1148,7969862734086948462728),(1149,9445872482559699689625),(1150,563012082607030332),(1151,869298093920936096),(1152,7969714102104837128325),(1153,711652310518341665),(1155,6936790978778857381956),(1156,436900847075713049),(1157,139100905971886),(1159,4612194984565687156772),(1160,1139531116677685405),(1162,1126034062429536443),(1163,139100368904339),(1164,139100368904325),(1165,69827377856604),(1167,8412616123095850721344),(1168,508960090381426720),(1169,140204578291884),(1170,1153027619291390109),(1171,508960090515283985),(1174,140200686010537),(1175,134153036538020),(1176,69827377856572),(1178,62871263824369476659413128),(1179,1099004215777730733),(1183,106115557138606),(1184,73752740007131645353918492),(1187,7121298999747663880337),(1189,1098981675319574661),(1191,900799097895395409),(1194,436895898602283028),(1195,436900846605959197),(1196,436900847075696665),(1198,7121298999746992791697),(1205,1148548761762881695),(1208,563003286043746333),(1209,563017031214735452),(1210,563017031214342189),(1211,9003002018649834406021),(1213,9002984003701568995476),(1216,1153027619626934417),(1219,954848893111279748),(1220,14647138180724012105732),(1221,5213094309532466471032427897823368),(1224,16443228326),(1225,69826371051551),(1229,9408852893623049855136),(1230,1148555359034204353),(1234,9003038032051945513128),(1235,6678387956154769383516),(1237,73752444805181622010978437),(1239,1153027619291398301),(1243,563017031214735420),(1245,4685981954812607651913),(1246,105011884302430),(1250,132504104681649),(1251,454910297112125460),(1254,1153054008711544992),(1255,1144031963700273247),(1257,4169401057655868620831),(1258,140200686010534),(1260,103366240837765),(1261,103366240018453),(1262,572025877991768095),(1265,999917878962176135),(1266,124807187701924),(1268,9445881521095975510191),(1273,7822131125819338842196),(1274,563017029335351325),(1276,1031427680908943508),(1279,508966136420106257),(1280,9445881514501254799550),(1281,1153061709319479477),(1285,12752142471),(1287,139101174472878),(1291,1148542163686572198),(1293,73752444949314401467441285),(1294,572025877991792671),(1297,125355601207437),(1298,1098977826223325317),(1299,1139510222869659781),(1300,810733703222796349),(1302,9371909846632638414880),(1303,348491185633614272747359012979740235178194),(1305,98966315237428),(1311,7969898762884168753285),(1312,564567155771003225575670390932),(1314,1080994217999442085),(1317,69825498669118),(1319,64079746868077093224218708),(1320,262473817100029646078455365636),(1321,7584178224),(1322,8265145769249180598430),(1324,9002984002601856114836),(1326,981897982156210240),(1327,167),(1328,7121289985950399848601),(1335,118210385412126),(1337,138553766846531),(1338,572025879736918076),(1340,76171182081789450612244640),(1342,1148555359906676929),(1343,7896107245602079424593),(1346,9408979022453853921468),(1349,7181475876),(1351,138552894587004),(1352,6678284360168126455881),(1354,139101174407316),(1355,139101174407332),(1357,8523702366),(1360,1153061708514443454),(1361,134702322122836),(1362,9003002018100078477460),(1363,572024229395554336),(1364,563009333827764284),(1365,108312969494662),(1366,436889300592959505),(1368,572025878662856735),(1369,76170185763930494244798588),(1374,959366236432547868),(1377,1153061706366836926),(1378,138548733837436),(1380,117110941851805),(1382,572024230469533775),(1384,572010485164277791),(1385,119688342092277903713206338),(1386,8855446076609772716231),(1387,9445602263833278390417),(1388,972895731105980511),(1392,7969930299079227113607),(1393,9445881522748665798861),(1394,11946811551),(1396,1787957642321502212),(1397,7084310912915574169664),(1399,119859250970779),(1402,139100368904345),(1404,436900845800595473),(1405,436900846606229533),(1407,68726724976693),(1409,123151745007640),(1417,981897982155882520),(1419,792726454291046533),(1420,7859218286896569548936),(1423,1153059506269577376),(1424,12752142505),(1428,69824827506719),(1429,105563384447006),(1431,846776246755074181),(1433,572025879535558743),(1436,869294245563105428),(1441,1085491218207908000),(1447,85772174868508),(1470,1148541612990996637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2674159887d0f99 0x1e642fa825b067a 0x12943de80010f7e 0x1142d7842f09aa) (w 0x1c840c285590ab6 0x57c3e583cf095e 0x410f4045815e 0xf3c2d784d50f7a)) (q (w 0x9140d040a1808a 0x181c31a86370486 0x17ec2dc89730bf2 0xf8c20387c50f6e) (w 0x2843cc841d0e06 0x57c3e587c9095e 0x7da050c0af0f76 0xc6c56140a980da))) (q (q (w 0x2a404582570d2a 0x26ec3b087cd12d6 0x1eec257840710de 0xa7c1fe83fb0f82) (w 0x10b40e380690332 0x1141e780af0142 0x1a60af87c9040e 0x13d403482a50f7d)) (q (w 0x2842168ad5076a 0x2bc0af83cf040e 0x16ba022c5c1008a 0x1e7a034c52b0a62) (w 0x1a34127408b81f2 0x2a61bd83a68143 0x255a057c6830735 0x1a0c05440f982c6)))) (q (q (q (w 0x142c0b485488153 0x57e1d585368217 0x19aa045c0ff0115 0xfb41c840ff8a9e) (w 0x59628484090cce 0xe441cb803506f9 0x1784333853d006b 0x1b5435c86cd0dd2)) (q (w 0x16c452416582ca 0x219443e82a10ca2 0x2a943de405b8c66 0xa4c3a189910982) (w 0x2440e08aab033e 0x15c58b801d03de 0x7625780fb0f3e 0x1f2c34688c90865))) (q (q (w 0x60e25784c1098a 0x17f419989bd0f95 0x60c3a1819f059a 0x98401d801d03aa) (w 0x60e0678a1a803b 0x16b202fc05f0075 0x25643a1418581aa 0x1d820d0c4af09de)) (q (w 0x1c840d080691212 0x71e25784fd01ea 0x14840fbc4e10b5d 0x71e25081c70f82) (w 0x16bc103c36d01c1 0x71c230851d0a42 0x57c1b6808a8437 0x82c2c0408b88c2))))) (q (q (q (q (w 0x12cc46685c50ca6 0xbe42a38873154e 0x22c034876102d2 0x1f0443288a50456) (w 0x1f2c3e186330436 0x1184313862b06a2 0x1edc27e81c708c6 0x3d439084430f8a)) (q (w 0x18140b240698cca 0x151c1b484b30f76 0x219443980e105f6 0x189c1a887cb0c66) (w 0x1f143db846308c2 0x5a4285844308d6 0x1ed2045c0f50e42 0x1d840ca81891452))) (q (q (w 0x57e0ad85470a16 0x57c048825f0f31 0xdcc38180230052 0x21f41a8838b155a) (w 0x40c1b482848053 0xa43e4415f8f76 0xa63e1863312e6 0x20c29681950be9)) (q (w 0x5d42a3850b0ec2 0x1f2c278836f0e86 0x2ab41b987030052 0x114148815f0716) (w 0x3d439087c1095e 0x22c137402986a2 0x16a014c7c10052 0x142c484404582ea)))) (q (q (q (w 0x1184257826f00b7 0x3d439087c10052 0x16bc22181ce8053 0xee2041c02909aa) (w 0x72c1b484ad013a 0x6ac2fa408b8886 0x12c20387030ace 0x22c3dd83930722)) (q (w 0x4341a889e306ea 0x20c23184610c22 0x3d439084430052 0x81c230402980d2) (w 0xa040d0404b8052 0x12c034c4e10f82 0xa607a87210052 0x12e07a80690e41))) (q (q (w 0x1162a381810089 0x18ec46682bf05f9 0x18cc33588a50456 0x24d2034c6d10d8a) (w 0x1a440f640838356 0x27608181848117 0x22c086c0bb0f91 0x1c843e287b70bea)) (q (w 0x4ec3e587430f86 0x110c1d58127013a 0xa404b80f5075e 0x1f143db810c8117) (w 0x4ec3e587430f86 0xeac093809d012e 0xa407a83af0886 0x14c159865282bf)))))) (q (q (q (q (q (w 0x57c34885d10526 0x9401683e10b6e 0xf5c4bb86170c22 0x4ec3e586330096) (w 0x17d40cb812f0076 0x27404580f50e42 0xa404b83af0886 0x1edc210810c80a7)) (q (w 0x4ec3e580530f8a 0x49c3e1809d0e86 0xebc1d580f50886 0x112029c029012e) (w 0x189c3e5808b898a 0x6143cf874312ee 0x14c3e082810206 0x110c3e2804b012e))) (q (q (w 0x12e01480f50e42 0xf5c016880508bd 0x5d409980290886 0xa0404587cb0c4e) (w 0xb63e280f50e42 0xa4016809d0e85 0x3e00780da805b 0x14e28e85210b5d)) (q (w 0x1eec04181410e05 0x64012801f07ee 0x17d407d812d08fa 0x1c84221815d0076) (w 0x3d4099800f013e 0x14c01485af04de 0x66025802d0f82 0x62012c6910be9)))) (q (q (q (w 0x20e01687c108b2 0x10ac38181710281 0x2740128564813b 0x17243e580bb0f92) (w 0x6743e180830f76 0x1edc099801909aa 0x3d439084430f8a 0x1f040298029013e)) (q (w 0x61200cc04b005a 0x14c00c874313c6 0xa4025802d0f82 0x743e440198886) (w 0x42c02d84070822 0x1eec081850b0bea 0x1f0407a87210902 0x763b0801908fe))) (q (q (w 0x742858af90e05 0x3d439081010ec2 0x11fc3e084810f76 0x1a1c55040198032) (w 0x9633f8ae2803b 0x382014c4d503ed 0x324394402d86d2 0x271a025c7bb0e92)) (q (w 0x14e1ab85b90d42 0x20e33e861b052d 0x27607380f10dd5 0x36e1538211045d) (w 0xffc20040e183de 0x1ac37b410d8712 0xa4c49f8936824f 0x59c39e412d8c5a))))) (q (q (q (q (w 0x30406981268267 0x78c1c38a168277 0x42606281088283 0x734146827500d5) (w 0x7aa035c2890c5a 0x15c42388375071a 0x5762c0857d0c1a 0x57e432822b1149)) (q (w 0x4da0b2c6830a81 0x18bc467413781ea 0x426068810882e3 0x19a0c0c2d70bcd) (w 0xc0409040678c8a 0x4b6182812c8243 0x1220c2c5a90b8d 0xd0c4c4404986ae))) (q (q (w 0x1a654d80688313 0x21a023ca8b008d 0x21e048808d0462 0x246a046c00d024d) (w 0x18cc0fa809b099e 0x26e35886dd0752 0x1f520cac001103d 0x18cc4b9415382a6)) (q (w 0x17c41f48184833b 0x219445285430456 0x1d34469870c8343 0x1c4a0d5c82b1016) (w 0x234c208870f0b3a 0x20e20e3c54b08d2 0x1bf20f1c4690b2a 0x71e0f181c7118a)))) (q (q (q (w 0x25544ab843715b1 0x71c02586e5101a 0x33404f810704fa 0x32400081ab017a) (w 0x4640d281a902b6 0x1a1c18483f28097 0x1840688b188233 0x5b428385488357)) (q (w 0x130402441c7882e 0x8b458f826683c7 0xc2419d83370422 0x7b65128ac483d7) (w 0x60e0c186211355 0x18bc06881ed0f61 0x407a883483db 0x9620f6c1ed104e))) (q (q (w 0x22fc0c941f585be 0x24c20c9c2ff0526 0x2120fbc5c50e22 0x62c0ac896b007a) (w 0x1d843e68123061e 0x13f428385050e86 0x5fc1368549098a 0x1f2c3df8703082e)) (q (w 0x96c3cc403d838a 0xf61418721007a 0x13d2042c36d08c1 0x24c2091c3ab076a) (w 0x2ccc03480ff0be2 0x130c25985050c66 0x152455386d10dda 0x141431987b70f8a))))))) (q (q (q (q (q (q (w 0x4d43e584c30966 0x104401b83e480d3 0x1bb408f80ff02a2 0x1b5436886a70d9a) (w 0x198c553810b0752 0x1a417c85050272 0x12cc3e287b70c66 0x4d43e584c50986)) (q (w 0x1f2c2828865020e 0x1f140228107026a 0x141408381350f96 0x1a4c0f08338806f) (w 0x14ec23585ef007a 0x1f2c59985db060e 0x1f2201ec7cd026a 0x1d8401e806986f2))) (q (q (w 0x5d40b487030e86 0x1ed401b815b02fe 0xde3e68107053a 0xbc418389dd0ec1) (w 0x68c001827f0666 0x26dc05d82b30e86 0x1edc3e285950f86 0xad40ee87cd0c66)) (q (w 0x41c09a87cb0f82 0xe3cc803700d2 0x2b34411820b15d1 0x6744db8077015a) (w 0x1f1431980530b72 0x17d201bc3570f6e 0x1f0401b87cb000e 0x1eec3e485fb046a)))) (q (q (q (w 0x1efc00c87bd0b36 0x1efc13787cd0006 0xe3cc85990006 0x87c28289bd07bd) (w 0x1e640ee80030e42 0xaa43e540198f9a 0x6600187210032 0x1ed201bc0030499)) (q (w 0x33c3b087f7143a 0x1f2c51980ed00b2 0xdc3df81c50132 0x1e643e680190f82) (w 0x17d2001c0030e42 0x9b43e0401984a2 0x119c2f584af0052 0x1a6c1ba87bd044e))) (q (q (w 0x10540018397072a 0x26442ca87bb0f92 0x188430f81dd0612 0xfac3da8003125a) (w 0x7c39087030b32 0x10c02c80570046 0x71440387ca8053 0x1c0c00c872101ea)) (q (w 0x7bc3e4824104a6 0x16543e181dd0b32 0x9e44ea85f48033 0xa4519879f0e42) (w 0x1eec0ee80190072 0x16e43e540198006 0xa63df81c502ba 0xa201bca3307d5))))) (q (q (q (q (w 0x24b413c879f0206 0x16643e480370f6a 0x77400c81b70382 0xc2ca87bb0f86) (w 0x17b423d867c8033 0x187c13b820303ae 0x644098b210c36 0xe2cd81dd0006)) (q (w 0x245200cc68900cd 0x1e62014c2031246 0x6e40f540038006 0x3e201bc68916fa) (w 0x23a01ec76b139e 0x10e4c0832d02ae 0x18402181bb0f49 0x1a3441984111016))) (q (q (w 0x2bec3eb82db1302 0x1cb42a1840702b6 0x151c0bc870d02ea 0x1e9202cc82b0982) (w 0x1be403f808f04b6 0x18420380bd019a 0x1a64c5893e80cf 0x98441689a71065)) (q (w 0x1a41448333039a 0x101c030806701e6 0x3ca033c76b1302 0x10c033407f80aa) (w 0x7b403f849300c2 0x1cb4386876b00b2 0x5d40bc8163080e 0x151c2a187d702b6)))) (q (q (q (w 0x1d34260844d15f6 0x28fc07940599056 0x19e0c8814d0922 0x13240f684bf134d) (w 0x1ac4a381bb105a 0x334004882b1036 0x19e0c881ab00ce 0x1844c083a300d1)) (q (w 0x1ae0c8814d00fe 0x2cbc03381c9110d 0xcca033c83300d6 0x984214804300d2) (w 0x10e0c880611302 0x534021806701e5 0x2844d289c48087 0xb6c3d681b500c3))) (q (q (w 0x182033c1a90c52 0x18612e82db0c52 0x206a034c5a11015 0x273c3d280e912ae) (w 0x1d343bf815b0322 0x20ac47d8335067a 0xb6c346806700c2 0x20dc4e7886480cf)) (q (w 0xa242d0804a80d7 0xbc40358303037e 0x7b418f88ed098a 0x206c0cd874d00ce) (w 0x23040c381a901d2 0x38c044404b87e6 0x34407487f7091a 0x167441680b31036)))))) (q (q (q (q (q (w 0xb643a685a11016 0x12e03381ed0096 0x3a440d8a9100d1 0x1a44415806703da) (w 0x1674416404b8096 0x1df4001404b8096 0x1ae49f800280d3 0x2aca03fc2db0005)) (q (w 0x18bc49f81b102e2 0x9c40c080a28113 0x76c04440998c5e 0x22600b809903aa) (w 0x19e204cc0c51565 0x130441340a18c8a 0x2162708084815b 0x18bc08b81130305))) (q (q (w 0x43c4bb86f081e7 0x39409340ff8c5e 0x42e000882481cb 0x43e41a8001104d) (w 0x18616d80610679 0x30e06a80c3024d 0x39206ac0170215 0x39614481c301d6)) (q (w 0x2a1444a8a450511 0x166c40a410b85b6 0x35442d41138f5e 0x47e14d800281ab) (w 0x4d608180fb024d 0x20a209cc0e7024d 0x44a0a6c8370002 0x43a54151817e)))) (q (q (q (w 0x24c08f41578e9a 0x44c2cc87a0823f 0xb140f4415182a2 0x142c31d81a082b3) (w 0x57625f891b041a 0xa0bfcaff1199 0x2243d841819592 0x1ce2044c835021e)) (q (w 0x40438d418383da 0x6860e48b2e830f 0x6c625f84c50e95 0x20720dac7eb0669) (w 0x1a1c0da41bb8002 0xfcc01d41b58612 0x7260d6882a838b 0x2820e2c68d0389))) (q (q (w 0x68c01b40a18a3e 0x73618481f4806f 0x50a0f0c5b9121d 0xfb40c241eb8262) (w 0x7d607a87d6830b 0x293a103c1010ed1 0x6f2105c74b01a6 0x25d40bf41bd8b72)) (q (w 0x14c228822282ff 0x28020dec5b9037a 0xd5c554420d8bd6 0x4404642118b72) (w 0x13a410084d9011b 0x236009808c8403 0x14c03b82b313b5 0x1c4a029c3570422))))) (q (q (q (q (w 0x13b4046407786c2 0x96c56b421b89b6 0x88e16c8002843f 0xa115c43d0005) (w 0x57443e422d9296 0x35c001415d897e 0x326064800281af 0x212117c2750005)) (q (w 0x1ea118c48d019e 0xb8c001407b8d1a 0x6fe0df8002846b 0xa11bc28b0005) (w 0x2184001423d851e 0x9061468002847f 0xa123c2d70005 0xa2400140d181a2))) (q (q (w 0x34e06980028497 0xa060c0c10005 0x31400140bd817a 0x3360668002818b) (w 0xa06cc0d90005 0x18bc001424d8c52 0x9663168002849f 0xa0e1c1c30005)) (q (w 0x9f4177425f84e2 0x9be139800284c3 0xa138c2e50005 0x24bc001427391f2) (w 0x9fe48c800284eb 0xa140c2d10005 0x85c001428393b2 0xa164858002842f)))) (q (q (q (w 0xa144ca030005 0x289c001428b93ca 0xa3e4838002851b 0xa148caa30005) (w 0x2a5c001429f952a 0xa9646f80028543 0xa071c0e30005 0x2af400142a78e8e)) (q (w 0xaae52080028553 0xa15ac9f90005 0x103c00142b78c06 0xafe31e80028577) (w 0xa163c8830005 0x3a400142c99166 0x15602a800281d3 0xa165c4690005))) (q (q (w 0x116c00142cf8ffe 0xb4e548800285a3 0xa16acaf50005 0x1dcc00142d78972) (w 0xb6e4d3800285b3 0xa049c0930005 0xc5c00142df8bb2 0x25604a800285c7)) (q (w 0xa172cb390005 0x266c00141e783ce 0xba65a1800285cf 0xa175c3230005) (w 0x2e400142ed9282 0x7460e880028173 0xa0a4c1490005 0x245c00142ef8742)))))))) (q (q (q (q (q (q (q (w 0x4f609e800285e7 0xa17ac27d0be9 0x55400142f7881a 0x9a6134800282ab) (w 0xa0f2c1e50005 0x4b4001417182e2 0x4260848002825b 0x3a09dc13b0005)) (q (w 0x6ac001400f84fa 0x7b60f680028357 0xa13ecb2f0005 0x2cc00142fb944a) (w 0xbf62cb80028167 0xa072c0e50005 0x60c001405980b2 0x18603080028307))) (q (q (w 0xa07fc0ff0005 0x444001406780ce 0x12e02580028223 0xa021c0430005) (w 0x68400140898112 0x3ce07980028343 0xa04cc0990005 0x42c001420b8416)) (q (w 0xe02980028217 0x21b402383b70619 0x177c2ee866b0c0e 0x97c49640538cda) (w 0xc2e2eb81e68603 0xb2c186c59b1015 0xc040a6830b105a 0x55c265803b01be)))) (q (q (q (w 0x43c40d81a90346 0x6744164301800e 0xc32185c8330616 0x88c0f3882d0006) (w 0x20cc18584cb02ae 0x206c17382e9029a 0xec1808007021e 0x1fec0a7817e85cf)) (q (w 0x53e31985b9159a 0xacc26580b503d1 0x1a4405389cd02ae 0x20bc392814f1066) (w 0x1c087881b0fda 0x5620f4c14d0602 0x6c41641598996 0x9820f4c2e703d2))) (q (q (w 0x15841d88329050e 0xb9c06f81e90d12 0x7a601d8301000e 0x1be20a7c725029d) (w 0x232130c0fd01ee 0x892143c4dd09de 0x89629283090d12 0x7a424680cf0451)) (q (w 0x4dc415831f11da 0x92c257858c819f 0xacc0f042298556 0xbda114c5b90452) (w 0x12340c642e785d6 0xc0614d8738831b 0x138417a810301fd 0x11fc0e7851d14ba))))) (q (q (q (q (w 0x135452e430b8886 0xbd407f430d89c2 0x73c18589e3061a 0x8b207fc44308fe) (w 0x1f8c0f7824d01b6 0x4d40018aeb0386 0xbd412f82f701f6 0x1f6c48f879d0e0a)) (q (w 0xe2c3cd81dd0036 0x22843f080ff0faa 0x3fe16289f48007 0x12e3d2804b1065) (w 0x52a0eec16315a1 0x1a0c0e641eb83d6 0x7be0138078839b 0x113425f81e91055))) (q (q (w 0xbd606787d6858b 0xed41d7842d010d 0x31c076806d10ee 0x260cc800b0012) (w 0x152a005c2d1026d 0x66c16140c794fe 0x5f41e684fd02b6 0xc240678687003a)) (q (w 0x46200ec8330fae 0x20cc3eb87a5023e 0x13e200ec01d0e5a 0xa643eb411f879e) (w 0xb0e164803a82fb 0x8f20f3c1e70075 0x97401d40c5818a 0x96e12d803a85a3)))) (q (q (q (w 0x1f1a185c30712b9 0x67c2bf430d8a16 0x1982187c4f105c2 0x83e3188607041e) (w 0x902124c2490075 0x92a188c24d00fe 0x174c04643158386 0x34401786a8862f)) (q (w 0x70c01d402f85fa 0x197213ec27d0643 0x872191c65b07b6 0x1c9a193c7390582) (w 0x5c02680fb0206 0xa5a167c299059e 0x7c14281d5012a 0x97c1268135045a))) (q (q (w 0xb8c000804d064e 0x170439182990076 0x84204ac09f0e56 0x92c39c87290566) (w 0x4d40e1828d0b36 0x70e16487310e6e 0x70a070c0e1052d 0x40268103012a)) (q (w 0xa642e0803b0e56 0x78439c40958e46 0x1cc415982cf036e 0x97c1648241047a) (w 0x25412785c10e6e 0x70e01d87230532 0x204c0df80e104e9 0xe43988a750e76)))))) (q (q (q (q (q (w 0x97c0ed82f70036 0x1cb400b87390582 0x42406b81030e32 0x1cdc04a824f0386) (w 0x1c8c01d82990b82 0x38617b803a812b 0xda41d2801f12f5 0x72c23e813507f2)) (q (w 0x1c643f787290902 0x13c427684db0436 0x1cb422186270e6e 0xb422f41c3802e) (w 0x83a016c4430902 0x19ac2a1849906aa 0x10443f78a4b014a 0x1cb40e1802d0e52))) (q (q (w 0x7cc2268627002e 0x1cdc28586490e66 0x14c0db82a0805b 0x11e1868a4b008e) (w 0x1a3439b802d0e56 0x283c178873303e6 0x1c397850b060a 0xc1c38d83090e76)) (q (w 0x1cda029c01b0e62 0x142c39981f3008e 0x11e003872f0e62 0x1ec25783bd0a8d) (w 0x1c397850b008e 0x1ea023c72b0e76 0x1cbc285802d100a 0x1cec1de8731000e)))) (q (q (q (w 0x14c02380070e5e 0xc241788a0f0036 0xc1c38d8293060a 0x13540e78b12805b) (w 0x2c5c011808508c2 0x110c17f88bf0326 0xa54393803b08fe 0x1cb2023c0fb0206)) (q (w 0x1c6c178804713ba 0x1ce4184873b060e 0x2ac43974047805a 0xbc4183871b008e) (w 0xc2439d802d0e72 0x14e2f78150808f 0xd4307844f0ca9 0xd1c366826b0572))) (q (q (w 0x1b4436a88cd0be2 0x7c416e866902fe 0x1cdc43285190a22 0x1ccc0f980010162) (w 0x18cc10283070e36 0x1ca42bb87390e56 0xb4023812d00ba 0xbc414983090e76)) (q (w 0x1c6407f80b280bb 0x1cac2f78151014e 0x1ccc0f9814e80f7 0xb8c0598218810b) (w 0xec0df810305ca 0x1cb403d8737010a 0x1cc439586330002 0x1ec0ae872e80f7))))) (q (q (q (q (w 0x1ce4023872b00ba 0xa4c39d871b005a 0xb61848305060e 0x12bc43e4047812a) (w 0x6c4056875880bb 0x2160b6870c80f7 0xea052c04d0fad 0x10ec40d40a781d2)) (q (w 0x1c3420b80ad814e 0x23b40cd81a50e9a 0x20dc00e815b0352 0x6043a640b18fae) (w 0xb6c16284c51036 0x153409b8835019a 0x2c416801d019e 0x67402540ff8fae))) (q (q (w 0x12e005882d058a 0x2c641b80b101fd 0x12c07fc0a71035 0x12e29d831f0162) (w 0x1d344e789270e19 0x19940cd8191034a 0x202c0d5881a825b 0x4b433287ef007a)) (q (w 0x20cc3b584b70e1a 0x2c4025883500ce 0xb543a6403d863e 0xf60258835007a) (w 0x202c20b80430e19 0x6dc25780490a86 0x2e40a4881b05b2 0x2c41682ef0192)))) (q (q (q (w 0x12c41a80671066 0x16407f403d807a 0x29a01ec53b007a 0x78c40d40498a76) (w 0x20b4021880b0092 0x199401e89cf0016 0x10e0db831f0162 0x1c3420b81790159)) (q (w 0x19c419853b0086 0xa3a021c04b106a 0xcc2608a5106be 0x27c06881111036) (w 0x20b441780430496 0x12c41a807f0016 0xc7c058803d0a12 0x32405c803a8017))) (q (q (w 0xf44e7800b0e9a 0x33c18f80b10cca 0xce18a803a8017 0x92a005c0f50015) (w 0x6fc01d403d8446 0x126028803a8087 0xf2025c1df0075 0x91c0d0403d8192)) (q (w 0x19e4a7807680a3 0x1d92030c68d00c1 0x1de37a86eb02ba 0x27e40484c10e91) (w 0xcf419b826f11c1 0xf60cd803d05be 0xea056c1d90075 0x97453040b1856a))))))) (q (q (q (q (q (q (w 0xec12581bf01ca 0x184430d8240819f 0x209403d82da81cb 0x3fe000881d103e) (w 0x15f43b4860d0559 0x16e425f82290172 0x66c00581b705b6 0x44a05cc00b0376)) (q (w 0x2e441f882505a6 0xb5c0cd8069032a 0xc440f6813d0496 0x1a6005824104b2) (w 0x2e616981b50225 0x65405c81b51049 0x1e9a05cc1ed0016 0x2e605c883f0232))) (q (q (w 0x1a405c85ef01fd 0x7b409e82d70016 0x1a612082590622 0xc0c10189e90669) (w 0x9bc34380430173 0x446125806901ca 0x192407482b501fd 0xec00582d70222)) (q (w 0x21a412b81ee81d3 0x14d422983330286 0x66c53e82630ce2 0xb5c072800b08d6) (w 0x1a4117826f0496 0x42c1bd85748233 0x7b408c80e88217 0x1a430b81110216)))) (q (q (q (w 0x66c074410b819e 0x8cc341833303da 0x9bc07282030172 0x92c021810b00d2) (w 0xa7c0f640698612 0x192405380fe81d3 0x2c6058800b01d2 0x288c1ee821f00f1)) (q (w 0x7ec15f8143004e 0x92c01e8263056e 0x1a434940278336 0xf614f80b1004e) (w 0x1e618a80f10271 0x155c155825f05bd 0x288a013c0270352 0x49c12f821505be))) (q (q (w 0x9c13985870042 0xf40d4824b00f2 0x46c0108138804f 0xf40d4824b0b0e) (w 0x21c1da812e8163 0x157c10182670562 0x28c19b833311fe 0x39c09380510526)) (q (w 0x97c0d480f1022e 0x2c415282591446 0x9c01e824b01ca 0x8bc095402780f2) (w 0x221c5308127117e 0x3940df831501d6 0x9e01d80270496 0x11ac01ec0a70925))))) (q (q (q (q (w 0x1dc3c140518016 0x8ac2c380e700ef 0x1840f6806900a2 0x92c01080cf004e) (w 0x8401e811a8043 0x1da010c00b08d6 0x7b407880e70066 0x64412f8311027a)) (q (w 0x9c05f80690042 0x840d482e88043 0x22fc01d4021804e 0xce049803a804f) (w 0x97c010823b00d5 0x2e000800a8043 0x8400580f10575 0x8651786588017))) (q (q (w 0x87201ec0cb0319 0x8540f540518156 0x1860fd823500de 0x543f9802b0139) (w 0x1c2a00ac0e701e2 0x46c00a805501e6 0x15437c4015917a 0x3d400a80010e1a)) (q (w 0x38200ac0e701e2 0x8042b4402b8636 0x12540a086730cde 0x1042cd828b044e) (w 0x34c09d80c9037e 0xbac4098281054e 0xec17b855d0b32 0x10600d815b04be)))) (q (q (q (w 0xa0410a8a230495 0xb9c00d825f0aba 0x1060ad8041012e 0x1a60b981610e35) (w 0x1de03481330e31 0x5ac0ab848d0029 0x10403b815b02c2 0x123402a40158056)) (q (w 0x5dc00086ff0ed2 0x56c5a7876b0eca 0x3c4073801500ee 0x56015804100ee) (w 0xaac141855904c9 0x15741fa82810d0a 0x1b4173801b04be 0xb8c37d804180c2))) (q (q (w 0xc7c0b3816b0e4e 0x40c07d852302b6 0x5407a807700d2 0x34c02040558056) (w 0x15438d8765028a 0x148c07d810300ee 0xc7c015801501ea 0x59c397401582b6)) (q (w 0x404020c9030eda 0xac020405581ea 0xc4c098402b802a 0x288c52a81430412) (w 0x74407282ab0246 0x15741738281054e 0x3b407382d50192 0x56c18f825f0056)))))) (q (q (q (q (q (w 0xae00a80550036 0x1060bd816f0e79 0x10458181610e9d 0xac00a810701da) (w 0xf0421c872e80ab 0x5600a802b00aa 0xea015c29d0129 0x10c13a405585f6)) (q (w 0x1a61598a7480c3 0x82a036c27b0241 0x40413040778552 0x21e0cf81b880f3) (w 0x28a049c63f015d 0x16a418c409784be 0x2ae15e8154814f 0x82045c29b0115))) (q (q (w 0x94401d40218c4e 0x2c6129803a815f 0xea05fc1c10075 0x13c01d405780ae) (w 0x13e2e081268077 0x297c4ea40c981f6 0x386110845c819f 0xc94072c0f1009d)) (q (w 0x3a4024804e81d3 0x38607380e10093 0x297c15140eb891a 0x1caa07fc51701e7) (w 0x1c6a083c739002e 0x3aa085c29b01fe 0x3cc4e7876d111e 0x3fc3b180010ed2)))) (q (q (q (w 0x42c23586650532 0x3fe05f806481d7 0x13a085c29905e9 0x3a2088c0f101ce) (w 0x2f407240e988ee 0x88407f40bd819a 0x9e4014804f015e 0x297c30b861f0c42)) (q (w 0x432066c0cf01e2 0x186c30f81d703a6 0x3c452f81f903fe 0x33618480cd019e) (w 0x16d442180e588d6 0xb0a086c12501ff 0x2f641c810d017a 0xbf405581b703c1))) (q (q (w 0x207414c824f04be 0x170441f80bd0002 0x72442080ff0fb2 0xa7439740bd88d6) (w 0xc5c43c40ff817a 0x2a4049821b0a52 0x86c23c80208127 0x110c31f81650796)) (q (w 0x1c3ea40218126 0x12340d480e08127 0x124118808c8153 0x12340d480e7044a) (w 0x28404640198032 0x15440944049841a 0x2bc082833b001e 0x80c24f8679133a))))) (q (q (q (q (w 0xdc30d827904ee 0x12400c80cf086a 0x34027400f8612 0x192006c0130022) (w 0xa6c04a40118072 0x6603188108027 0xde126827100c1 0xa2401b81e70645)) (q (w 0x20ca024c63f049a 0x18600084bf018e 0x209440d89d30ed1 0x122030c0611012) (w 0x1dc12540498d02 0x1de05a815880c7 0xa12046c0070e71 0x4d414b822d015a))) (q (q (w 0x93412f80371026 0x14616080508143 0x36c03240ad8e9e 0x96c0d940b5852a) (w 0x1c6403b8738818f 0x38600081e881b7 0xa64082c0f50e45 0xa640a9410d8536)) (q (w 0xc3914117821a 0xf140e680b88233 0x186c13b83010d06 0x297c06780f51322) (w 0x1cc205cc1170612 0xa6c394873700ea 0x2e605c80f50036 0x1f605c80f500f9)))) (q (q (q (w 0x1f205cc3570379 0x33408b407d83a6 0x406f411b80fa 0x1f62e0807d0236) (w 0x37e067861b1339 0x1f608b807d01c2 0x1cdc39480b90e61 0x28412a81828173)) (q (w 0x1d43ed40e180fa 0x1f6203ac02b0fa6 0x1443ab40ad815a 0x8fc05680750fc2) (w 0xa5c0278813008e 0x297c00d80fb0206 0x38403e80f504be 0x452028c5c103a6))) (q (q (w 0x1d612f8a5f006e 0x14602880010149 0x144056c25f019d 0xa74001405180fa) (w 0x297c07a8297008e 0xe028807d04be 0x4001804d02a5 0xe03e80ad0b82)) (q (w 0x45c028c0f50199 0x7f203ec003027e 0xc7c00180e181ea 0x45405687d4822b) (w 0x1d208ac00300fa 0x54030407580fa 0x2b414b87d50636 0x1f412f8a5f03a6))))))))) (q (q (q (q (q (q (q (w 0x1d44138115103a 0x17c01540158006 0x21d438580b100ca 0x204c02181d31012) (w 0xa5c413881f0faa 0x12452f801b015a 0xc412807d04be 0x49a001c5c1002a)) (q (w 0x4d200ac03b00ae 0x8b409a403b80aa 0xf4a024c25f0066 0x1a0c0104055833e) (w 0x1ce447e87308043 0x29e4159829b0e6e 0x2a942578287035e 0x19400a801f0046))) (q (q (w 0x17b401480af017e 0x264430f801b0bd6 0x4d407d80830202 0x4341848021019e) (w 0xc07a8a5f0886 0x5406f8012802b 0x36401d401381ea 0x93c08180fb009e)) (q (w 0x17040018013002b 0x8f41908a8e8027 0x40c12f824f0132 0x94010810c8047) (w 0x14bc294800d0006 0x1443f140218026 0xa6414d80210e72 0xc01280a08043)))) (q (q (q (w 0x4c2978529001a 0x8600180210046 0x1bec03880fb10ed 0x181438d815b02da) (w 0x14cc27e82870186 0x4c2978529001a 0xc07a87370206 0x8c4b887188047)) (q (w 0x14cc27e80f50e36 0x432010c0210026 0x148c010872f00a2 0x862e0829b0026) (w 0x110c24180d114b1 0x8400a4023849e 0x228a00ac5c10006 0x8600a810d00a2))) (q (q (w 0x1043a281630ec5 0x22a408f8ae0804b 0x79413480d70212 0xb1c455836514b2) (w 0x93c01187290902 0x148c00184430042 0x4c2978529001a 0x8e14d8021802a)) (q (w 0x54010829d0fa5 0xc011824f0092 0x13a00ac01500a6 0x35c08f88a915c2) (w 0xd9452c826903ca 0x5424082c71156 0xc2218023049e 0x14bc294800d0a46))))) (q (q (q (q (w 0xf9c41440138026 0x1ce44888718802b 0x142c25f84c10e36 0x1cdc20886050a96) (w 0x4c07a872b0e76 0xd5c00d87308043 0x2b4c3668023806a 0x1cec302854b097a)) (q (w 0x104407a872b0e66 0xf8c0f9801308d6 0xa407a87368053 0x217400a89208053) (w 0xa400640158026 0x3d4394400d8042 0x3614d800d0043 0x4c014c0f50e75))) (q (q (w 0x11ac07a8022806b 0x2b4c36684110a12 0xd430281f30032 0x1caa00cc00d077e) (w 0x6600c802381ea 0x142c3ba80ef0e6d 0x1f8201dc01310ba 0x664048825b0532)) (q (w 0x101c033805f00e2 0x6439b803b0a92 0x1d9a00cc29b001a 0x4c40c850b01de) (w 0x24412d80b68077 0x19c02f80710332 0x1ca401d8549080e 0x6600680190536)))) (q (q (q (w 0xee26080f50e31 0x10601184110a96 0x1cc0408a0f14c1 0x96c048808f0093) (w 0xa6402f818f0fc2 0x216c20380670eea 0x130403b854b03ba 0x10441287370eae)) (q (w 0xa6c00c800d002a 0xf4c0248090802b 0x63c14c87d304b6 0x101c033876700be) (w 0x255c2a588170a16 0x1d2404f872900ee 0x5440488190536 0x4c00683ab0032))) (q (q (w 0x61a006c5c10a76 0xb406386fb02da 0x1ce417080158e46 0x1ce200cc723097e) (w 0x5415982e110fa 0xa6407a87230032 0x8c14d800d006a 0x5d401440158536)) (q (w 0x1c6a00cc0130eb6 0x142c014c10101ea 0x6600a800d0032 0x36c39185fd0e6d) (w 0xec2a1841101ea 0x3400a815b0532 0x1cf200cc0210032 0x640b481750202)))))) (q (q (q (q (q (w 0x8a00cc015001a 0x5400c874b02ea 0x12fc3f1400d801a 0xa4a00ac7d50fb2) (w 0xcda00cc9af015e 0x24940c580af110e 0x3e344800e8043 0x249401082490599)) (q (w 0x8e41da80548043 0x1bc157820315de 0x8e02f825b018e 0x663498019066d) (w 0xc72010c6930041 0x1f6201ac50f023a 0x17c074403b81fe 0x3f40274041834e))) (q (q (w 0x21c18786928093 0x12dc3f786fb0e32 0x1cb40068029026a 0x1cdc391802d07be) (w 0x297c39d838b0e5e 0x1d32006c2990536 0x20a014c759002e 0x17cc2ed822708f6)) (q (w 0x33c398861f0b72 0x1c8c00d804714be 0x41c39787370822 0x4c3968003089a) (w 0xa6414d838b001a 0x14e00387d6801b 0x20d202ac093104d 0x9dc013405380a6)))) (q (q (q (w 0x9e18382970666 0x1cac257847f12ed 0x1cc405c8135033a 0x297c00d89910a4e) (w 0x1cb40468737008e 0x15e14d800d0716 0x6c01380690e61 0x15c075819714be)) (q (w 0xa6c006808d0e6e 0x1cec007800280af 0x25414d800d00ae 0x7441b400d8536) (w 0x217c0098834801f 0x1f9400987d6803b 0x1860d6884080af 0x20aa006c5c10019))) (q (q (w 0x1c421405380a6 0x4e00e80530026 0x14c000801700a9 0x4c02b401d8392) (w 0x19e00188288027 0x1f5a013ca5f004d 0x84c1e3406f83d2 0xa6c45140718a26)) (q (w 0x1ce085800d801a 0x1cc03ac0f50019 0x4dc110890080e7 0x2a43f04077801a) (w 0x340548b2a80fb 0x3407680ea8103 0x622046c0730107 0xddc28a839106b6))))) (q (q (q (q (w 0x2bfc2f986b3014e 0x10544ff8243048a 0x1f8c38287d30b72 0x1040e987db0fba) (w 0x1f4040848d0152 0x19c14c80170b82 0x1cc05e808d0002 0x1f42020c01b001a)) (q (w 0x17c2a184af0012 0x71c3028705004a 0x1f843b184110a0e 0x14ec3e985c101da) (w 0x26020800d0532 0x66c2e080cd0031 0x104235800d0a76 0x1d6a00cc009002e))) (q (q (w 0x3940064025819a 0x17c34989ae80bf 0x170400c82cd0492 0x34020853b0336) (w 0x28b200cc009002e 0x131406680ed0bd2 0x340048019004a 0x260e9804108d6)) (q (w 0x2442f80cd0fc5 0xa64006846b002e 0x14403a88368013 0xa64006800900ae) (w 0x6628280f28013 0x212012c0410012 0x20cc3498605010e 0x273c2a2874d0b82)))) (q (q (q (w 0x14ec40580ed0ed6 0x7d400486650082 0x19240068299004a 0x51a028c00d01ea) (w 0xb84386814b0046 0x56c0b680cb09e2 0x20cc3f786050052 0x3b43b589cf0b82)) (q (w 0x10429d880b106a 0x940fa80090cca 0x3d4028800d0532 0x1f52004c1d3001a) (w 0x5f400482990002 0x96001814c8047 0x1da014c0830012 0x1d32028c00d0336))) (q (q (w 0x273c249805101f2 0x206c07681d30ed6 0x14ec00680230052 0x3d400480030082) (w 0x12ec01a4009801a 0x8bc062400d887e 0x133448d40238012 0xbe404d40298b7e)) (q (w 0x18cc4ee800d0062 0x2c3eb400d8052 0x18a014c0090e5a 0x240d884c50446) (w 0xd600482368063 0x902020c0090479 0x2412540518012 0x17e00480d680af))))))) (q (q (q (q (q (q (w 0x932031c00901b1 0x2412740738012 0x1de004825e80eb 0x9d203ec00900fd) (w 0x2413f407f8012 0x1ae004806a8103 0xa42041c009042d 0x2414f40858012)) (q (w 0x23600482a0810f 0x8b2047c00901c5 0x2416540918012 0x26600482d28127) (w 0xbca04dc00905d9 0x240b8409f8012 0x11600480448143 0x2ca04bc009012d))) (q (q (w 0x2402c40a78012 0x226004808880b3 0x302054c0090301 0x2415d40ad8012) (w 0x2ce00480d08163 0x4ea05bc0090445 0x2406940b98012 0x2e004800a817b)) (q (w 0xba05fc0090641 0x24021402f8012 0x306004827c8087 0xca01bc009006d) (w 0x2f402740098012 0x2f600188368067 0x13a04ac31f0129 0x30e03a80a10122)))) (q (q (q (w 0x18c020c0bf0081 0x40c06480c580ea 0x3d401540cb80ee 0x29406580e0819b) (w 0x27c040804e8197 0x1d8c00a805a813f 0x1f642268101013e 0x297c14b40158206)) (q (w 0x231c2858a6e819f 0x1f6408280150e8a 0x1e200ac0cb019a 0x5405240798102) (w 0x2bc0218064802b 0x20603e81c480cb 0x30a052c0bf00ad 0x2be03b81030012))) (q (q (w 0x292065c00b0e56 0x52031c04f00c6 0x27c4c340a5815e 0x1dc08180870122) (w 0x209c04fc07d0016 0x29600a8085014a 0x32608180bf0191 0x40c06480310089)) (q (w 0x2bc10388210a16 0xc600a80cb014a 0x2072022c0a100c5 0xc600a8031015e) (w 0x2c03b802d019d 0x15c2f780b8805b 0x2dc08180c902a2 0x1dbc0ce877680c7))))) (q (q (q (q (w 0x544050c01b00b6 0xb4226806300f6 0xce056803280c7 0x2dc08180c900ae) (w 0x1dbc04c8776814b 0x29403d805b0036 0xb6016844d00c6 0x11340168073013d)) (q (w 0xb600a80310202 0x1d3c05380bb02a1 0x23402b88410066 0x20ec08180090192) (w 0x5401688390fe2 0xc2a016c01b0062 0x21f438689cf0566 0x54416888d30116))) (q (q (w 0xa441786651066 0x1fb405d84c5063e 0xc600d882f105a 0xdc02282931415) (w 0x1d34018883500fa 0x282022c0770152 0x5443a685ef0042 0x43c16280990062)) (q (w 0x11440d882d0cca 0x54415831f0052 0x1c32010c01b005a 0x1e4063876b096e) (w 0xa4c040883300fa 0x251c3864031806e 0x13044e7806d04da 0xc43a6805901ba)))) (q (q (q (w 0x24414980811066 0x1cc03e8087006e 0x1dc022881b0042 0x199401680291056) (w 0x2e00a800b063e 0x5652f8083052d 0x1f8a00cc0190015 0x1840054017802e)) (q (w 0x6401d40218032 0x3f42c940298016 0x2c062804f0096 0x30a016c0770032) (w 0xc65728a0b00d6 0xe2c24b808f0059 0x2c2da846b02a2 0xa2016c01b0032))) (q (q (w 0x2ec3a7805f0136 0xb403a883b0fe2 0x6c00c88390042 0x2e00c800b0376) (w 0x6600d85c11091 0x1d5a010c0f70091 0x3d441940298066 0xa402b402d8b82)) (q (w 0x216c4128009014e 0x1c05780c90206 0x1cdc14e87e10226 0x20cc0058019005a) (w 0x22400b40078b82 0x11ac29d8055003a 0x264c3b840178002 0x57c0c2401d8b52)))))) (q (q (q (q (q (w 0x145c4c984730f8e 0x18340fb4029800e 0x1c00c8b290052 0xbc055805c8033) (w 0x35424680770053 0x2c000882500ea 0xc7c01585c1000e 0x1dc1838030805b)) (q (w 0xb43f080190eea 0x1c06a8001104a 0x3d404a40078b82 0x2d200cc29d009a) (w 0x7c09a402d817e 0x7e52f809700ca 0xbe064800900ae 0x1c2f780f50231))) (q (q (w 0x17bc017800b0032 0x2ec3a64031800e 0x1fb403787d70152 0x14c4168007105e) (w 0x2c00c853b0062 0x5c00540198036 0x10402740178032 0xac07880e70162)) (q (w 0x21403b8017063e 0xfa00bc0190002 0x745298669032e 0x1c00585a90fba) (w 0x7600c80170c66 0x1c400680210edd 0x17c0518744801b 0xd4028804b0086)))) (q (q (q (w 0x8603b80750186 0x9e079802713e5 0x207c03a848d0051 0x2c00b80190002) (w 0x6c03b831f0056 0x2cc01e80148053 0xac005864900ea 0x5600b8077063e)) (q (w 0x5404e80690181 0x1c18f802b0052 0x5600b80190002 0x1f6c054800d0ea1) (w 0x1c29d87f5108a 0x5400b80190002 0x6c0058077018a 0x7405d8020801b))) (q (q (w 0x345398a750566 0x5400b8649000e 0x68c013400d8036 0x207c05d8157016e) (w 0x340a988210fd2 0x2c0008017002a 0x6c00c846b000e 0x88401680c0800f)) (q (w 0x297c14b80470222 0x2d2005c29d00ee 0x8c01a804f0072 0x42006c07700ea) (w 0x13c035804b0492 0x1d4062807f0046 0x2c3f28067000a 0x2f2002c00700ee))))) (q (q (q (w 0x11342f78001005e 0x1c00587e5000a 0x23404c885e8023 0x544000800f0192) (w 0x2c3f2884d0022 0x3e00d8007000a 0x32402b85ef003d 0x24c0a840118012)) (q (w 0xcc3ad84cb0022 0x40c064800900ae 0x3c00080250026 0x1f944268005089a) (w 0x600d80070016 0xa5c40980430019 0x19c03b80c514be 0xa002c0070002))) (w 0x8005089a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h60 h64 h75 h81 h91 h115 h116 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4096,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1068 85),(R u101 Z1996 101),Z2901⟩,⟨Z334,(R u28 Z1300 28),Z2251,Z3293⟩,⟨(R u91 (R u75 Z557 75) 91),Z1582,Z2385,(R Z3900 u20 20)⟩,⟨Z796,(R u115 Z1799 115),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3989⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4118,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1112 85),Z2051,(R u121 Z2944 121)⟩,⟨Z460,(R u21 Z1449 21),(R u101 Z2304 101),Z3328⟩,⟨Z645,Z1620,Z2413,Z3923⟩,⟨Z818,(R u116 Z1858 116),(R u116 Z2692 116),(R Z4022 u20 20)⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4139,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1182,(R u57 Z2080 57),(R u121 Z3137 121)⟩,⟨Z491,Z1516,Z2342,Z3598⟩,⟨Z710,(R u37 (R u1 Z1666 1) 37),Z2444,(R Z3943 u20 20)⟩,⟨Z921,(R u37 Z1906 37),Z2768,Z4041⟩⟩,⟨⟨Z185,Z1228,Z2165,Z3209⟩,⟨Z509,Z1542,Z2366,Z3752⟩,⟨Z780,Z1734,Z2480,Z3964⟩,⟨(R u115 (R u91 Z980 91) 115),Z1957,(R Z2829 u51 51),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4103,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),Z2016,(R u57 Z2924 57)⟩,⟨Z398,(R Z1335 u92 92),Z2258,Z3300⟩,⟨Z576,(R u91 Z1586 91),Z2390,Z3906⟩,⟨Z805,Z1813,Z2586,Z3997⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4123,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1133 21),Z2056,(R u121 Z2979 121)⟩,⟨Z470,(R u85 Z1478 85),(R u101 Z2317 101),Z3475⟩,⟨Z654,Z1636,Z2420,Z3928⟩,⟨Z822,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2716 21) 37),(R Z4026 u20 20)⟩⟩,⟨⟨⟨Z154,Z4144,Z154,Z154⟩,Z1213,(R u121 Z2102 121),Z3158⟩,⟨Z497,Z1521,Z2347,Z3632⟩,⟨Z721,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3949⟩,⟨Z926,(R u37 Z1911 37),Z2778,Z4046⟩⟩,⟨⟨Z193,Z1235,Z2169,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u75 Z542 75),Z1546,Z2370,Z3820⟩,⟨Z784,Z1753,Z2484,Z3970⟩,⟨(R u116 Z1022 116),(R u37 Z1961 37),Z2841,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4108,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1104 85),Z2028,(R u121 Z2931 121)⟩,⟨Z405,Z1339,Z2267,Z3310⟩,⟨(R u75 Z595 75),(R u91 Z1591 91),Z2398,Z3913⟩,⟨Z809,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R u115 Z2646 115) u123 123),Z4006⟩⟩,⟨⟨⟨Z87,Z4128,Z87,Z87⟩,(R u85 Z1158 85),Z2061,Z3105⟩,⟨Z476,Z1496,Z2330,Z3517⟩,⟨(R Z670 u69 69),Z1647,Z2426,Z3932⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1892 101),(R u101 (R u85 Z2742 85) 101),(R Z4032 u20 20)⟩⟩,⟨⟨⟨Z175,Z4155,Z175,Z175⟩,Z1219,Z2124,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z501,Z1532,Z2353,Z3661⟩,⟨(R (R Z746 u11 11) u143 143),Z1712,Z2468,Z3953⟩,⟨(R Z932 u81 81),(R u101 Z1934 101),Z2795,Z4066⟩⟩,⟨⟨Z288,(R u121 (R u91 Z1265 91) 121),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3247⟩,⟨(R u91 (R u75 Z546 75) 91),Z1553,Z2374,Z3854⟩,⟨Z788,Z1759,Z2488,Z3975⟩,⟨(R u21 Z1048 21),(R u37 Z1972 37),Z2862,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4113,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1108 85),Z2042,(R u121 Z2940 121)⟩,⟨(R u65 Z437 65),(R u60 (R u28 Z1407 28) 60),(R u37 Z2278 37),Z3321⟩,⟨Z604,(R u91 Z1597 91),Z2402,Z3918⟩,⟨Z814,Z1845,(R u116 (R u115 Z2680 115) 116),(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4133,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u85 Z1169 85),(R u57 Z2067 57),(R u57 Z3117 57)⟩,⟨Z480,Z1507,Z2336,Z3559⟩,⟨Z684,Z1656,Z2434,Z3938⟩,⟨Z901,(R u101 Z1898 101),Z2764,Z4037⟩⟩,⟨⟨⟨Z181,Z4161,Z181,Z181⟩,Z1223,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3205⟩,⟨Z505,Z1538,Z2359,Z3668⟩,⟨Z774,Z1727,Z2475,Z3959⟩,⟨(R u115 Z969 115),(R u101 Z1938 101),Z2804,Z4070⟩⟩,⟨⟨(R Z296 u69 69),(R u121 (R u91 Z1277 91) 121),(R u75 Z2203 75),(R Z3260 u123 123)⟩,⟨(R u75 Z551 75),Z1569,Z2379,Z3871⟩,⟨Z792,Z1774,Z2547,Z3980⟩,⟨(R u85 Z1060 85),(R u101 Z1986 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4099,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1998 101),(R u116 Z2902 116)⟩,⟨Z335,Z1305,Z2253,Z3294⟩,⟨(R u91 (R u75 Z558 75) 91),Z1583,Z2387,Z3901⟩,⟨Z797,Z1800,Z2574,Z3990⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4119,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1128,Z2052,(R (R u121 Z2945 121) u123 123)⟩,⟨Z463,(R u21 Z1452 21),(R u101 Z2307 101),Z3352⟩,⟨Z647,(R (R Z1630 u64 64) u160 160),Z2414,Z3925⟩,⟨Z819,(R u116 Z1861 116),(R (R u116 Z2699 116) u124 124),(R Z4023 u20 20)⟩⟩,⟨⟨⟨Z141,Z4140,Z141,Z141⟩,Z1192,(R u121 Z2093 121),(R u121 Z3138 121)⟩,⟨Z492,Z1518,Z2343,Z3603⟩,⟨Z718,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3944⟩,⟨Z923,(R u37 Z1907 37),Z2770,Z4042⟩⟩,⟨⟨Z187,Z1229,Z2166,Z3210⟩,⟨Z511,Z1543,Z2367,Z3756⟩,⟨Z781,Z1735,Z2481,Z3966⟩,⟨(R u115 (R u91 Z982 91) 115),Z1958,(R Z2832 u51 51),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4104,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1081 21),Z2017,(R u57 Z2925 57)⟩,⟨Z400,(R Z1336 u92 92),Z2260,Z3304⟩,⟨(R (R (R Z587 u11 11) u44 44) u140 140),Z1587,Z2392,Z3907⟩,⟨Z806,Z1818,Z2592,Z3999⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4124,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1144 21),Z2057,(R u121 Z2980 121)⟩,⟨Z472,(R u85 Z1481 85),(R u101 Z2320 101),Z3491⟩,⟨Z656,Z1640,Z2421,Z3929⟩,⟨Z823,(R u101 Z1889 101),(R u37 (R u21 Z2719 21) 37),(R Z4028 u20 20)⟩⟩,⟨⟨⟨Z159,Z4146,Z159,Z159⟩,Z1215,(R u121 Z2109 121),Z3166⟩,⟨Z498,Z1527,Z2348,Z3635⟩,⟨Z723,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3950⟩,⟨Z927,(R u37 Z1913 37),Z2790,Z4048⟩⟩,⟨⟨Z247,(R u57 Z1242 57),Z2170,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u75 Z543 75),Z1547,Z2371,Z3823⟩,⟨Z785,Z1755,Z2485,Z3971⟩,⟨(R u116 Z1028 116),(R u37 Z1969 37),(R u115 Z2849 115),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4109,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1105 85),Z2029,(R u121 Z2932 121)⟩,⟨Z406,(R Z1340 u92 92),(R Z2270 u124 124),(R Z3311 u124 124)⟩,⟨(R u75 Z596 75),(R u91 Z1592 91),Z2399,Z3914⟩,⟨Z810,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u116 (R u115 Z2676 115) 116),Z4009⟩⟩,⟨⟨⟨Z88,Z4129,Z88,Z88⟩,(R u85 Z1159 85),Z2062,(R u57 Z3106 57)⟩,⟨Z477,Z1500,Z2332,Z3521⟩,⟨Z671,(R Z1653 u92 92),Z2427,Z3934⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1894 101),(R u101 (R u85 Z2745 85) 101),(R Z4033 u20 20)⟩⟩,⟨⟨⟨Z177,Z4158,Z177,Z177⟩,Z1220,Z2135,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z502,Z1533,Z2354,Z3663⟩,⟨(R u75 Z751 75),Z1723,Z2471,Z3955⟩,⟨(R Z934 u81 81),(R u101 Z1935 101),Z2796,Z4067⟩⟩,⟨⟨Z289,(R u121 Z1268 121),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3257⟩,⟨(R u75 Z547 75),Z1557,Z2375,Z3865⟩,⟨Z789,Z1761,(R Z2511 u51 51),Z3976⟩,⟨(R u21 Z1053 21),(R u37 Z1974 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4086⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4114,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1109 85),Z2044,(R u121 Z2941 121)⟩,⟨(R u65 Z441 65),(R u60 (R u28 Z1410 28) 60),(R u37 Z2284 37),Z3322⟩,⟨(R Z617 u92 92),(R u91 Z1598 91),Z2406,Z3919⟩,⟨Z815,(R u116 Z1850 116),(R u116 (R u115 Z2683 115) 116),(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4135,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1170 85),(R u57 Z2070 57),(R u57 Z3118 57)⟩,⟨Z486,Z1510,Z2339,Z3560⟩,⟨Z687,(R Z1657 u92 92),Z2435,Z3939⟩,⟨Z903,(R u101 Z1901 101),Z2765,Z4038⟩⟩,⟨⟨⟨Z182,Z4163,Z182,Z182⟩,Z1225,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3206⟩,⟨Z506,Z1539,Z2361,Z3670⟩,⟨Z777,Z1728,Z2476,Z3960⟩,⟨(R u91 Z970 91),(R u101 Z1939 101),Z2806,Z4071⟩⟩,⟨⟨(R Z297 u69 69),(R u121 Z1280 121),(R u75 Z2214 75),(R Z3262 u123 123)⟩,⟨(R u91 (R u75 Z554 75) 91),Z1573,Z2381,Z3895⟩,⟨Z793,(R Z1788 u51 51),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3981 u20 20)⟩,⟨(R u85 Z1062 85),(R u101 Z1987 101),Z2888,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4100,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1076,(R u101 Z2000 101),Z2909⟩,⟨(R Z349 u69 69),(R (R Z1313 u58 58) u154 154),Z2254,Z3298⟩,⟨(R u75 Z560 75),(R u91 Z1584 91),Z2388,Z3903⟩,⟨Z798,(R u115 Z1808 115),(R u116 Z2580 116),Z3993⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4120,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1129,Z2054,(R u121 Z2977 121)⟩,⟨Z466,(R u21 Z1456 21),(R u101 Z2310 101),Z3420⟩,⟨Z648,Z1634,Z2416,Z3926⟩,⟨Z820,Z1866,Z2700,(R Z4024 u20 20)⟩⟩,⟨⟨⟨Z146,Z4142,Z146,Z146⟩,Z1198,(R u121 Z2096 121),(R u121 Z3143 121)⟩,⟨Z495,Z1519,Z2345,Z3611⟩,⟨Z719,(R u37 (R u1 Z1677 1) 37),(R (R Z2457 u44 44) u176 176),Z3946⟩,⟨Z924,(R u37 Z1908 37),Z2771,Z4044⟩⟩,⟨⟨Z189,Z1230,Z2167,Z3211⟩,⟨(R u75 Z539 75),Z1544,Z2368,Z3773⟩,⟨Z782,Z1749,Z2482,Z3968⟩,⟨Z1016,(R u37 Z1959 37),(R u115 Z2837 115),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4105,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1085 21),Z2019,(R u57 Z2926 57)⟩,⟨Z401,(R Z1337 u92 92),Z2262,Z3305⟩,⟨(R u75 Z592 75),Z1588,Z2394,Z3908⟩,⟨Z807,Z1819,(R u116 (R u115 Z2627 115) 116),Z4001⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4125,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1156 85),Z2058,(R u121 Z2981 121)⟩,⟨Z474,(R u85 Z1482 85),Z2325,Z3493⟩,⟨(R Z665 u69 69),Z1641,Z2424,Z3930⟩,⟨Z824,(R u101 Z1890 101),(R u37 (R u21 Z2720 21) 37),(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4147,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1216,Z2117,Z3167⟩,⟨Z499,Z1529,Z2349,Z3645⟩,⟨Z724,(R u101 (R u65 Z1703 65) 101),Z2463,Z3951⟩,⟨Z929,(R u101 Z1932 101),Z2793,Z4049⟩⟩,⟨⟨Z284,(R u57 Z1245 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u91 (R u75 Z544 75) 91),Z1550,Z2372,Z3824⟩,⟨Z786,Z1756,Z2486,Z3972⟩,⟨(R u116 Z1031 116),(R u37 Z1970 37),(R u115 Z2850 115),Z4083⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4110,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1106 85),Z2030,(R u121 Z2933 121)⟩,⟨(R u1 Z414 1),(R u91 (R u75 Z1384 75) 91),(R Z2273 u124 124),(R Z3316 u124 124)⟩,⟨(R u75 Z598 75),Z1595,Z2400,Z3916⟩,⟨Z811,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u116 (R u115 Z2677 115) 116),Z4013⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4131,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1166 85),Z2063,(R u57 Z3111 57)⟩,⟨Z478,Z1503,Z2333,Z3524⟩,⟨Z678,(R Z1654 u92 92),Z2430,Z3935⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1895 101),(R u101 (R u85 Z2746 85) 101),Z4035⟩⟩,⟨⟨⟨Z178,Z4159,Z178,Z178⟩,Z1221,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z503,Z1536,Z2356,Z3665⟩,⟨(R u75 Z757 75),Z1724,Z2472,Z3956⟩,⟨(R u91 Z967 91),(R u101 Z1936 101),Z2797,Z4068⟩⟩,⟨⟨Z290,(R u121 Z1271 121),Z2198,(R Z3258 u123 123)⟩,⟨(R u91 (R u75 Z548 75) 91),Z1562,Z2376,Z3866⟩,⟨Z790,Z1765,(R u121 (R u115 Z2516 115) 121),Z3977⟩,⟨(R u21 Z1057 21),(R Z1983 u167 167),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4115,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1110 85),Z2046,(R u121 Z2942 121)⟩,⟨(R u75 (R u65 Z443 65) 75),(R u60 (R u28 Z1413 28) 60),(R u37 Z2290 37),Z3325⟩,⟨Z622,Z1599,Z2409,Z3920⟩,⟨Z816,Z1851,(R u116 Z2686 116),(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4136,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u85 Z1171 85),(R u57 Z2074 57),Z3129⟩,⟨Z488,Z1513,Z2340,Z3583⟩,⟨Z698,(R Z1658 u92 92),Z2437,Z3940⟩,⟨(R Z904 u20 20),(R u101 (R Z1904 u69 69) 101),Z2766,Z4039⟩⟩,⟨⟨⟨Z183,Z4164,Z183,Z183⟩,Z1226,Z2147,Z3207⟩,⟨Z507,Z1540,Z2362,Z3742⟩,⟨Z778,Z1729,Z2477,Z3961⟩,⟨(R u115 (R u91 Z971 91) 115),(R u101 Z1940 101),Z2814,Z4073⟩⟩,⟨⟨Z305,Z1288,(R Z2217 u123 123),(R Z3263 u123 123)⟩,⟨(R u91 (R u75 Z555 75) 91),(R Z1574 u27 27),Z2382,Z3896⟩,⟨Z794,(R Z1791 u51 51),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3983⟩,⟨(R u85 Z1064 85),(R u101 Z1988 101),Z2889,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4102,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1078 21),Z2011,(R u57 Z2923 57)⟩,⟨(R Z352 u69 69),Z1331,Z2256,Z3299⟩,⟨Z565,(R u91 Z1585 91),Z2389,Z3905⟩,⟨Z804,(R u115 Z1810 115),(R u116 Z2583 116),Z3995⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4122,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1131 21),Z2055,(R u121 Z2978 121)⟩,⟨Z469,(R u85 Z1475 85),(R u101 Z2311 101),Z3449⟩,⟨Z651,Z1635,Z2418,Z3927⟩,⟨Z821,(R u37 Z1880 37),(R u37 (R u21 Z2710 21) 37),(R Z4025 u20 20)⟩⟩,⟨⟨⟨Z148,Z4143,Z148,Z148⟩,Z1202,(R u121 Z2100 121),(R u121 Z3144 121)⟩,⟨Z496,Z1520,Z2346,Z3613⟩,⟨Z720,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3948⟩,⟨Z925,(R u37 Z1910 37),Z2776,Z4045⟩⟩,⟨⟨Z192,Z1231,Z2168,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u91 (R u75 Z541 75) 91),Z1545,Z2369,Z3816⟩,⟨Z783,Z1752,Z2483,Z3969⟩,⟨(R u116 Z1019 116),(R u37 Z1960 37),Z2840,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4106,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1103 85),Z2025,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z404,(R Z1338 u92 92),Z2264,Z3306⟩,⟨(R u75 Z593 75),Z1589,Z2395,Z3910⟩,⟨Z808,Z1825,(R u115 Z2639 115),Z4005⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4127,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),Z2060,(R u121 Z2982 121)⟩,⟨Z475,(R u85 Z1487 85),Z2329,Z3495⟩,⟨(R Z666 u69 69),Z1646,Z2425,Z3931⟩,⟨Z825,(R u101 Z1891 101),(R u101 (R u85 Z2736 85) 101),(R Z4030 u20 20)⟩⟩,⟨⟨⟨Z173,Z4154,Z173,Z173⟩,Z1217,Z2122,Z3178⟩,⟨Z500,Z1530,Z2351,Z3647⟩,⟨(R (R Z745 u11 11) u143 143),(R u101 (R u65 Z1704 65) 101),Z2465,Z3952⟩,⟨(R Z931 u81 81),(R u101 Z1933 101),Z2794,Z4065⟩⟩,⟨⟨Z287,(R Z1256 u27 27),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3246⟩,⟨(R u75 Z545 75),Z1551,Z2373,Z3825⟩,⟨Z787,Z1758,Z2487,Z3973⟩,⟨(R Z1036 u92 92),(R u37 Z1971 37),Z2859,Z4084⟩⟩⟩,⟨⟨⟨⟨Z35,Z4112,Z35,Z35⟩,(R u85 Z1107 85),Z2031,(R u121 Z2934 121)⟩,⟨(R u75 (R u65 Z434 65) 75),(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z2274 u124 124),Z3319⟩,⟨(R u75 Z600 75),(R u91 Z1596 91),Z2401,Z3917⟩,⟨Z813,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u116 (R u115 Z2679 115) 116),Z4015⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4132,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1168 85),Z2064,(R u57 Z3112 57)⟩,⟨Z479,Z1504,Z2335,Z3525⟩,⟨Z683,(R Z1655 u92 92),Z2432,Z3936⟩,⟨Z883,(R u101 Z1896 101),Z2753,Z4036⟩⟩,⟨⟨⟨Z179,Z4160,Z179,Z179⟩,Z1222,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z504,Z1537,Z2358,Z3666⟩,⟨(R u75 Z767 75),Z1726,Z2473,Z3957⟩,⟨Z968,(R u101 Z1937 101),Z2802,Z4069⟩⟩,⟨⟨Z293,(R u121 (R u91 Z1274 91) 121),Z2201,(R Z3259 u123 123)⟩,⟨(R u91 (R u75 Z550 75) 91),Z1563,Z2378,Z3868⟩,⟨Z791,Z1770,Z2541,Z3979⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4116,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1111 85),Z2048,(R u121 Z2943 121)⟩,⟨Z459,(R u28 (R (R Z1415 u20 20) u27 27) 28),(R Z2299 u173 173),Z3327⟩,⟨(R Z643 u5 5),Z1606,Z2411,(R Z3922 u20 20)⟩,⟨Z817,(R u116 Z1852 116),(R u116 Z2689 116),(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4137,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1180,(R u57 Z2076 57),(R u121 Z3132 121)⟩,⟨Z489,Z1515,Z2341,Z3587⟩,⟨Z700,Z1659,Z2439,Z3941⟩,⟨Z920,Z1905,Z2767,Z4040⟩⟩,⟨⟨⟨Z184,Z4167,Z184,Z184⟩,Z1227,Z2164,Z3208⟩,⟨Z508,Z1541,Z2365,Z3746⟩,⟨Z779,Z1732,Z2478,(R Z3963 u20 20)⟩,⟨(R u115 Z972 115),(R u101 Z1941 101),Z2815,Z4074⟩⟩,⟨⟨Z331,Z1294,Z2250,Z3292⟩,⟨(R u75 Z556 75),(R u91 Z1580 91),Z2383,Z3897⟩,⟨Z795,Z1796,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3987⟩,⟨(R u85 Z1066 85),(R u101 Z1995 101),(R u116 Z2897 116),Z4094⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
