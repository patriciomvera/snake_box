import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2628954 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 57349) (lf 57349)) (node (lf 105014166282395) (lf 125356405981236) (lf 105014166282395) (lf 105014166282395)) (lf 16980091061) (lf 9298167940976811278492)) (node (node (lf 84122371432581) (lf 3162443) (lf 84122371432581) (lf 84122371432581)) (node (lf 125906229436549) (lf 16644923512) (lf 125906229436549) (lf 125906229436549)) (lf 963883583311200390) (lf 13134568224772871192612)) (node (node (lf 29139004465157) (lf 3449251) (lf 29139004465157) (lf 29139004465157)) (lf 8707709976289488437388) (lf 5436448785) (lf 17248936173)) (node (node (lf 1261025489527685128) (lf 126454307012636) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 34638307680279) (lf 136903762043033) (lf 16846119099))) (node (node (node (lf 1089541) (lf 3522847) (lf 1089541) (lf 1089541)) (node (lf 18144022437905) (lf 138550679928886) (lf 18144022437905) (lf 18144022437905)) (lf 11732412989545260630046) (lf 6376054863)) (node (node (lf 17043571204103) (lf 3408215) (lf 17043571204103) (lf 17043571204103)) (lf 127004935774343) (lf 1794253) (lf 1108016365720846502)) (node (node (lf 117110136348821) (lf 3539327) (lf 117110136348821) (lf 117110136348821)) (lf 16040452263) (lf 102157552558725185994768402) (lf 679987)) (node (node (lf 120407194837147) (lf 10604077086) (lf 120407194837147) (lf 120407194837147)) (lf 2039991) (lf 104576584825608357357961242) (lf 9445872513900345131196))) (node (node (node (lf 13221666949) (lf 3260715) (lf 13221666949) (lf 13221666949)) (node (lf 15100813471) (lf 16913031292) (lf 15100813471) (lf 15100813471)) (lf 1153025970829394080) (lf 53332690051105)) (node (node (lf 6493974569610265067656) (lf 3408225) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 792726454291169416) (lf 14027432133) (lf 893035)) (node (node (lf 47830836371475) (lf 136349106503696) (lf 47830836371475) (lf 47830836371475)) (lf 1450157) (lf 119311307415701) (lf 1728691)) (node (node (lf 51131384569883) (lf 15033172003) (lf 51131384569883) (lf 51131384569883)) (lf 4228358203) (lf 53332555767885) (lf 17249050849))) (node (node (node (lf 11208417415) (lf 3522871) (lf 11208417415) (lf 11208417415)) (node (lf 1466531) (lf 125359358771296) (lf 1466531) (lf 1466531)) (lf 125908377247941) (lf 123709622460577)) (node (node (lf 12013723795) (lf 3162479) (lf 12013723795) (lf 12013723795)) (lf 1053944579064430754) (lf 7449862223) (lf 16980484269)) (node (node (lf 118209782145171) (lf 10201423896) (lf 118209782145171) (lf 118209782145171)) (lf 12550824083) (lf 122610110882003) (lf 16577781943)) (node (node (lf 8117288054694580748428) (lf 13087604776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723570860061) (lf 139103053766869) (lf 3514795)))) (node (node (node (node (lf 548883) (lf 3195163) (lf 548883) (lf 548883)) (node (lf 122606218076303) (lf 136351522422836) (lf 122606218076303) (lf 122606218076303)) (lf 139100905971885) (lf 53332690034775)) (node (node (lf 756688309476966532) (lf 3293515) (lf 756688309476966532) (lf 756688309476966532)) (lf 8412526040113556504708) (lf 5436399625) (lf 1062975421309026468)) (node (node (lf 83418980732527781374738436) (lf 3219847) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449485359) (lf 14027448465) (lf 16040730801)) (node (node (lf 14563877013) (lf 10603487262) (lf 14563877013) (lf 14563877013)) (lf 1396149973036613654) (lf 136904298930329) (lf 68726792364093))) (node (node (node (lf 4630585349) (lf 3227941) (lf 4630585349) (lf 4630585349)) (node (lf 53328528777233) (lf 14362894422) (lf 53328528777233) (lf 53328528777233)) (lf 12819292319) (lf 105784551419033653416149022)) (node (node (lf 96217938927759) (lf 3539287) (lf 96217938927759) (lf 96217938927759)) (lf 127005875298439) (lf 1794243) (lf 9076870067985174806694)) (node (node (lf 7822230218758660702340) (lf 9663963152) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 8781505959783715618958) (lf 14698602707) (lf 2007267)) (node (node (lf 102815008776339) (lf 11275624488) (lf 102815008776339) (lf 102815008776339)) (lf 1482921) (lf 14832853147) (lf 9445872510601273245884))) (node (node (node (lf 2617319431) (lf 3457327) (lf 2617319431) (lf 2617319431)) (node (lf 10805813393) (lf 126458065109076) (lf 10805813393) (lf 10805813393)) (lf 680003) (lf 12986944728738600452128)) (node (node (lf 7674638256168252833928) (lf 3514795) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 385059) (lf 15906480325) (lf 1941739)) (node (node (lf 47832447049751) (lf 10200834072) (lf 47832447049751) (lf 47832447049751)) (lf 11879653521) (lf 9002984002601856041108) (lf 16712114389)) (node (node (lf 51131384569877) (lf 15435874339) (lf 51131384569877) (lf 51131384569877)) (lf 4228341787) (lf 53332555702301) (lf 2105569))) (node (node (node (lf 1122313) (lf 3162431) (lf 1122313) (lf 1122313)) (node (lf 29139809902597) (lf 136354475212896) (lf 29139809902597) (lf 29139809902597)) (lf 954875284410613892) (lf 9445746397716005126304)) (node (node (lf 1220629) (lf 3309935) (lf 1220629) (lf 1220629)) (lf 4094009357) (lf 14027448463) (lf 139104127393965)) (node (node (lf 118209782145159) (lf 86871887822876) (lf 118209782145159) (lf 118209782145159)) (lf 33538661720085) (lf 118211661586583) (lf 16712130777)) (node (node (lf 8117414157133615890572) (lf 125355600674856) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723570745373) (lf 139103322218709) (lf 3244301)))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 1335429) (lf 1335429)) (node (lf 8191210140627843104918) (lf 116560447045686) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1564735) (lf 6510338135)) (node (node (lf 86321394720901) (lf 3277139) (lf 86321394720901) (lf 86321394720901)) (lf 56628540153895) (lf 1477224662940811272) (lf 1892455)) (node (node (lf 117108525670547) (lf 3441021) (lf 117108525670547) (lf 117108525670547)) (lf 4228243471) (lf 15101206673) (lf 140753462198448)) (node (node (lf 17044376608787) (lf 100066161770526) (lf 17044376608787) (lf 17044376608787)) (lf 12282290327) (lf 1117015867454554264) (lf 14020088513050138345532))) (node (node (node (lf 9463472261) (lf 3227943) (lf 9463472261) (lf 9463472261)) (node (lf 88521357631641) (lf 15302418532) (lf 88521357631641) (lf 88521357631641)) (lf 860289795624386718) (lf 123710025162911)) (node (node (lf 113811198828687) (lf 3178845) (lf 113811198828687) (lf 113811198828687)) (lf 1384489) (lf 6241787981) (lf 991335)) (node (node (lf 30238247673875) (lf 100065222246416) (lf 30238247673875) (lf 30238247673875)) (lf 11879702697) (lf 1744981) (lf 2023651)) (node (node (lf 981871590655615122) (lf 12215148598) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711590057) (lf 16846119067) (lf 210014908956734))) (node (node (node (lf 4765048839) (lf 3473717) (lf 4765048839) (lf 4765048839)) (node (lf 15100813457) (lf 138552693194836) (lf 15100813457) (lf 15100813457)) (lf 1728707) (lf 1585320401323032608)) (node (node (lf 5570207763) (lf 3228003) (lf 5570207763) (lf 5570207763)) (lf 1433773) (lf 15906480269) (lf 1941613)) (node (node (lf 87421443301523) (lf 100065759117336) (lf 87421443301523) (lf 87421443301523)) (lf 3959857203) (lf 52232641470487) (lf 16980549813)) (node (node (lf 85837127663780156267462668) (lf 1925283) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 16845873339) (lf 68725718556701) (lf 3227907))) (node (node (node (lf 1677795333) (lf 3350935) (lf 1677795333) (lf 1677795333)) (node (lf 55528894275589) (lf 15772450916) (lf 55528894275589) (lf 55528894275589)) (lf 5839118407) (lf 106993846205060452603936802)) (node (node (lf 29139004465171) (lf 3391859) (lf 29139004465171) (lf 29139004465171)) (lf 12685025453) (lf 16040845519) (lf 7449927727)) (node (node (lf 1253401) (lf 98966515908636) (lf 1253401) (lf 1253401)) (lf 1387137825643986964) (lf 9076770979996205891734) (lf 2056315)) (node (node (lf 52229017165847) (lf 136350717116456) (lf 52229017165847) (lf 52229017165847)) (lf 12685107381) (lf 139103322218653) (lf 3227925)))) (node (node (node (node (lf 1597575) (lf 3522845) (lf 1597575) (lf 1597575)) (node (lf 1318945) (lf 126456051843126) (lf 1318945) (lf 1318945)) (lf 34638307647519) (lf 6510338079)) (node (node (lf 112710479093893) (lf 3473749) (lf 112710479093893) (lf 112710479093893)) (lf 56628540137479) (lf 745539) (lf 61029808136231)) (node (node (lf 117108257235077) (lf 3383707) (lf 117108257235077) (lf 117108257235077)) (lf 11879702695) (lf 6107603027) (lf 140753327751344)) (node (node (lf 10404369013426366930962) (lf 117658348077086) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12282405017) (lf 6241869851) (lf 141304224653501))) (node (node (node (lf 10000375941) (lf 3522857) (lf 10000375941) (lf 10000375941)) (node (lf 10805829785) (lf 1597547) (lf 10805829785) (lf 10805829785)) (lf 2105535) (lf 1008928926708973774)) (node (node (lf 44531361882121) (lf 3244383) (lf 44531361882121) (lf 44531361882121)) (lf 11879653543) (lf 7315497029) (lf 8120999977)) (node (node (lf 47830836387863) (lf 117657408552976) (lf 47830836387863) (lf 47830836387863)) (lf 11879686313) (lf 12544200348022960848916) (lf 2056403)) (node (node (lf 1286173) (lf 14227767331) (lf 1286173) (lf 1286173)) (lf 2039961) (lf 68725987057755) (lf 141304224751841))) (node (node (node (lf 13355786375) (lf 3408183) (lf 13355786375) (lf 13355786375)) (node (lf 417827) (lf 14362173526) (lf 417827) (lf 417827)) (lf 6778691653) (lf 123709890961617)) (node (node (lf 10134659219) (lf 3539301) (lf 10134659219) (lf 10134659219)) (lf 1532079) (lf 6376005711) (lf 16980484325)) (node (node (lf 118207768879239) (lf 117657945423896) (lf 118207768879239) (lf 118207768879239)) (lf 12550840499) (lf 1540282755446358038) (lf 16712130791)) (node (node (lf 121506840682651) (lf 16912769148) (lf 121506840682651) (lf 121506840682651)) (lf 9224227824150620029082) (lf 105181121517887267174711324) (lf 3326211))) (node (node (node (lf 2751602697) (lf 3408201) (lf 2751602697) (lf 2751602697)) (node (lf 125906229469349) (lf 15772467302) (lf 125906229469349) (lf 125906229469349)) (lf 127008023109831) (lf 59930162520101)) (node (node (lf 46731190542357) (lf 3252619) (lf 46731190542357) (lf 46731190542357)) (lf 15906218149) (lf 1712209) (lf 16040911023)) (node (node (lf 10330320810210796666888) (lf 116558702215196) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12685058213) (lf 136903762043093) (lf 1007707)) (node (node (lf 86441664369572614550798358) (lf 13087703092) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100906021045) (lf 139103053652125) (lf 3277079))))) (node (node (node (node (node (lf 155653) (lf 3473689) (lf 155653) (lf 155653)) (node (lf 122606352326807) (lf 126455917625396) (lf 122606352326807) (lf 122606352326807)) (lf 12684992669) (lf 9298154428528259072156)) (node (node (lf 92918464454789) (lf 3195211) (lf 92918464454789) (lf 92918464454789)) (node (lf 6641602578041397330052) (lf 16912449643) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1035941177349128326) (lf 130307497681093)) (node (node (lf 46732801187861) (lf 3506553) (lf 46732801187861) (lf 46732801187861)) (lf 1433647) (lf 6510223377) (lf 16040960209)) (node (node (lf 1261025489527668744) (lf 10469859356) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1396149973036711974) (lf 136904298930389) (lf 1135045110511911098))) (node (node (node (lf 872488965) (lf 3293473) (lf 872488965) (lf 872488965)) (node (lf 53328528793625) (lf 14227767363) (lf 53328528793625) (lf 53328528793625)) (lf 12819325111) (lf 52232641437727)) (node (node (lf 25840603766799) (lf 3424599) (lf 25840603766799) (lf 25840603766799)) (lf 100617059360903) (lf 1695939) (lf 1071983720075411622)) (node (node (lf 117110136283269) (lf 83572547584016) (lf 117110136283269) (lf 117110136283269)) (lf 12819226767) (lf 14430150867) (lf 1666398938913718322)) (node (node (lf 102814874558611) (lf 136350046027806) (lf 102814874558611) (lf 102814874558611)) (lf 12282306713) (lf 14967087323) (lf 9445872513900345000124))) (node (node (node (lf 13221798021) (lf 3309867) (lf 13221798021) (lf 13221798021)) (node (lf 88521223381137) (lf 117661971955796) (lf 88521223381137) (lf 88521223381137)) (lf 1597507) (lf 53332689952801)) (node (node (lf 7674566190327676371080) (lf 3440993) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 385069) (lf 14832771277) (lf 909419)) (node (node (lf 47832446984211) (lf 138548129792016) (lf 47832446984211) (lf 47832446984211)) (lf 11879686289) (lf 9003002018649834406084) (lf 9224480056518695862450)) (node (node (lf 33537319477269) (lf 15033720928) (lf 33537319477269) (lf 33537319477269)) (lf 4094124083) (lf 68725987057749) (lf 17249018081))) (node (node (node (lf 13355901063) (lf 3178813) (lf 13355901063) (lf 13355901063)) (node (lf 1859747) (lf 126458870415456) (lf 1859747) (lf 1859747)) (lf 117111747289221) (lf 9445746397716005191888)) (node (node (lf 12013756563) (lf 3211631) (lf 12013756563) (lf 12013756563)) (lf 1417261) (lf 14027448519) (lf 15906480301)) (node (node (lf 100615985488007) (lf 15771828248) (lf 100615985488007) (lf 100615985488007)) (lf 6863008549520194945170) (lf 119311441748167) (lf 16577650871)) (node (node (lf 8117414157133615939732) (lf 116559507521576) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33538661785629) (lf 121510733455517) (lf 3547567)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 105014031999119) (lf 138550545711156) (lf 105014031999119) (lf 105014031999119)) (lf 139100905971869) (lf 6510338139)) (node (node (lf 15944059559941) (lf 3342667) (lf 15944059559941) (lf 15944059559941)) (lf 1368103) (lf 581641) (lf 1099004218327990436)) (node (node (lf 86321931657363) (lf 3375485) (lf 86321931657363) (lf 86321931657363)) (lf 4228243495) (lf 15101206733) (lf 17248919761)) (node (node (lf 14563877001) (lf 10940039198) (lf 14563877001) (lf 14563877001)) (lf 12282388647) (lf 1008925627905638552) (lf 1711436586065690716))) (node (node (node (lf 2483200005) (lf 3309861) (lf 2483200005) (lf 2483200005)) (node (lf 53328528744465) (lf 15033172035) (lf 53328528744465) (lf 53328528744465)) (lf 12819226783) (lf 123710025195735)) (node (node (lf 113810124972175) (lf 3391835) (lf 113810124972175) (lf 113810124972175)) (lf 6715398561535624495238) (lf 1053962173398220994) (lf 8121016421)) (node (node (lf 7822230220957885309060) (lf 10939924496) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1450033) (lf 14430134419) (lf 2007251)) (node (node (lf 120407194820755) (lf 12080021539) (lf 120407194820755) (lf 120407194820755)) (lf 1482905) (lf 16846151899) (lf 8255168575))) (node (node (node (lf 4764803079) (lf 3375413) (lf 4764803079) (lf 4764803079)) (node (lf 123705863938193) (lf 14227955796) (lf 123705863938193) (lf 123705863938193)) (lf 811075) (lf 1585320401457348640)) (node (node (lf 1204243) (lf 3539297) (lf 1204243) (lf 1204243)) (lf 483375) (lf 13758931085) (lf 1958123)) (node (node (lf 47832446984199) (lf 10939990040) (lf 47832446984199) (lf 47832446984199)) (lf 1450129) (lf 9003002017000365523092) (lf 16712114357)) (node (node (lf 85835946946058649289785356) (lf 15436374118) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 8254873627) (lf 68725987057693) (lf 3162371))) (node (node (node (lf 22541666164743) (lf 3211583) (lf 22541666164743) (lf 22541666164743)) (node (lf 55528894308389) (lf 138553498501216) (lf 55528894308389) (lf 55528894308389)) (lf 1026932878448541828) (lf 9445746397715736690848)) (node (node (lf 15944596496403) (lf 3342703) (lf 15944596496403) (lf 15944596496403)) (lf 7315365933) (lf 14966972615) (lf 9298226494919463764140)) (node (node (lf 6715326495144419672198) (lf 10469269532) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11363464594523139899412) (lf 9076798002144061571270) (lf 16712114393)) (node (node (lf 1302559) (lf 126455112319016) (lf 1302559) (lf 1302559)) (lf 11658617006051033448476) (lf 123709890928797) (lf 3358995)))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 1597573) (lf 1597573)) (node (lf 8191210140627843104910) (lf 117659958689846) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 34638576148511) (lf 53332690001951)) (node (node (lf 95118293082253) (lf 3375445) (lf 95118293082253) (lf 95118293082253)) (lf 56627600613383) (lf 630851) (lf 6913024039)) (node (node (lf 117110136283283) (lf 3506557) (lf 117110136283283) (lf 117110136283283)) (lf 7449600047) (lf 1008921229322190992) (lf 130857723101360)) (node (node (lf 32437673631771) (lf 10603749406) (lf 32437673631771) (lf 32437673631771)) (lf 9076653868811560468630) (lf 1794139) (lf 14020088513050138345532))) (node (node (node (lf 10000343173) (lf 3309863) (lf 10000343173) (lf 10000343173)) (node (lf 88521357631633) (lf 15435874371) (lf 88521357631633) (lf 88521357631633)) (lf 1564861) (lf 123710025097375)) (node (node (lf 927837190414786694) (lf 3277149) (lf 927837190414786694) (lf 927837190414786694)) (lf 22542605918217) (lf 7315529805) (lf 8121016361)) (node (node (lf 47830433718291) (lf 9664225296) (lf 47830433718291) (lf 47830433718291)) (lf 11879702673) (lf 1531274456545771588) (lf 2023635)) (node (node (lf 981886983952629915) (lf 1597475) (lf 981886983952629915) (lf 981886983952629915)) (lf 16711590041) (lf 9224371956933029675162) (lf 210014103650366))) (node (node (node (lf 9597689991) (lf 3506485) (lf 9597689991) (lf 9597689991)) (node (lf 1335331) (lf 123159664394326) (lf 1335331) (lf 1335331)) (lf 1859779) (lf 123710025212121)) (node (node (lf 1812127763) (lf 3309923) (lf 1812127763) (lf 1812127763)) (lf 1532077) (lf 8707854109071898083468) (lf 68726792429645)) (node (node (lf 118207768879251) (lf 10201096216) (lf 118207768879251) (lf 118207768879251)) (lf 3557187603) (lf 47834326425623) (lf 16443547861)) (node (node (lf 85837127663781805736230924) (lf 16643981347) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12819325083) (lf 68725718491165) (lf 3252619))) (node (node (node (lf 2751537157) (lf 3547567) (lf 2751537157) (lf 2751537157)) (node (lf 88255274378863047984037892) (lf 136354743648356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6912925767) (lf 15504023779)) (node (node (lf 46732801122323) (lf 3424627) (lf 46732801122323) (lf 46732801122323)) (lf 15906250925) (lf 14966972559) (lf 7449731119)) (node (node (lf 18143619768341) (lf 100066027552796) (lf 18143619768341) (lf 18143619768341)) (lf 1387141674136010772) (lf 9076798002144061472918) (lf 1024123)) (node (node (lf 52231030448159) (lf 138549740404776) (lf 52231030448159) (lf 52231030448159)) (lf 12685107357) (lf 139103053717709) (lf 3326229)))) (node (node (node (node (lf 1335443) (lf 3359007) (lf 1335443) (lf 1335443)) (node (lf 18144022470681) (lf 12214689846) (lf 18144022470681) (lf 18144022470681)) (lf 4228309039) (lf 6376087639)) (node (node (lf 112711552966797) (lf 3490133) (lf 112711552966797) (lf 112711552966797)) (lf 88859811084653856798556166) (lf 12175328519692063703106) (lf 127008828350631)) (node (node (lf 117110136316053) (lf 3408255) (lf 117110136316053) (lf 117110136316053)) (lf 12819243183) (lf 5704933395) (lf 1007699)) (node (node (lf 10404369013426501148690) (lf 123155906297886) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16711606453) (lf 6376087635) (lf 141304224522429))) (node (node (node (lf 11074117765) (lf 3162411) (lf 11074117765) (lf 11074117765)) (node (lf 123705863954585) (lf 16643981379) (lf 123705863954585) (lf 123705863954585)) (lf 1548465) (lf 1008928926708908190)) (node (node (lf 114908697059469) (lf 3293535) (lf 114908697059469) (lf 114908697059469)) (lf 11342766217) (lf 5167947789) (lf 827433)) (node (node (lf 30238247673863) (lf 123154966773776) (lf 30238247673863) (lf 30238247673863)) (lf 97318390276241) (lf 1531274456545656852) (lf 2056371)) (node (node (lf 18143888236565) (lf 14228414548) (lf 18143888236565) (lf 18143888236565)) (lf 16711491737) (lf 53332555816989) (lf 17249050873))) (node (node (node (lf 10134610055) (lf 3424567) (lf 10134610055) (lf 10134610055)) (node (lf 811043) (lf 15772336214) (lf 811043) (lf 811043)) (lf 5704818693) (lf 123709890961569)) (node (node (lf 10403094675) (lf 3178861) (lf 10403094675) (lf 10403094675)) (lf 1925295) (lf 7449747535) (lf 15906676941)) (node (node (lf 118209782161559) (lf 123155503644696) (lf 118209782161559) (lf 118209782161559)) (lf 12148170899) (lf 1540278906820018198) (lf 16712130775)) (node (node (lf 103914386186381) (lf 98967321215016) (lf 103914386186381) (lf 103914386186381)) (lf 1548349) (lf 123709890978005) (lf 3350935))) (node (node (node (lf 2751668233) (lf 3424585) (lf 2751668233) (lf 2751668233)) (node (lf 125905424130181) (lf 136354877866086) (lf 125905424130181) (lf 125905424130181)) (lf 118211393151111) (lf 7315693637)) (node (node (lf 29138736029701) (lf 3375481) (lf 29138736029701) (lf 29138736029701)) (lf 12684992653) (lf 6510223439) (lf 16040714415)) (node (node (lf 10330320810210796666888) (lf 117658213859356) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12148056213) (lf 119311441764505) (lf 1007675)) (node (node (lf 86441664369572614550765582) (lf 116560312827956) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139100906021021) (lf 9298167940976811344076) (lf 3326231))))) (node (node (node (node (node (lf 548869) (lf 3490073) (lf 548869) (lf 548869)) (node (lf 122606218076311) (lf 12080472116) (lf 122606218076311) (lf 122606218076311)) (lf 16980091053) (lf 9298167940976408625308)) (node (node (lf 92919001391241) (lf 3244363) (lf 92919001391241) (lf 92919001391241)) (node (lf 8412526040113757855906) (lf 16913358972) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 581701) (lf 1099008066820260036)) (node (node (lf 46732801122309) (lf 3539321) (lf 46732801122309) (lf 46732801122309)) (lf 3288719399) (lf 15101206735) (lf 16040960177)) (node (node (lf 10805780631) (lf 136349911810076) (lf 10805780631) (lf 10805780631)) (lf 1396149973036711958) (lf 123709622493337) (lf 2072701))) (node (node (node (lf 1409359877) (lf 3178789) (lf 1409359877) (lf 1409359877)) (node (lf 18143888220177) (lf 14228676692) (lf 18143888220177) (lf 18143888220177)) (lf 12819325087) (lf 6376054815)) (node (node (lf 87420906365063) (lf 3473751) (lf 87420906365063) (lf 87420906365063)) (lf 127005875364007) (lf 1794255) (lf 1108012517094375590)) (node (node (lf 6641530511650192507012) (lf 85771570872336) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040583343) (lf 14698586323) (lf 2023669)) (node (node (lf 120407060603027) (lf 138549069316126) (lf 120407060603027) (lf 120407060603027)) (lf 16711606441) (lf 14832853203) (lf 9445872513899808129212))) (node (node (node (lf 1105927) (lf 3326251) (lf 1105927) (lf 1105927)) (node (lf 10805813401) (lf 123159530176596) (lf 10805813401) (lf 10805813401)) (lf 565315) (lf 53332555735073)) (node (node (lf 7674638256168252850316) (lf 3473761) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 368675) (lf 15906513101) (lf 876643)) (node (node (lf 30238650327047) (lf 85772107743256) (lf 30238650327047) (lf 30238650327047)) (lf 11879653521) (lf 8117540287063797563540) (lf 16980582645)) (node (node (lf 51129505521685) (lf 15301640227) (lf 51129505521685) (lf 51129505521685)) (lf 4094124059) (lf 53332555767837) (lf 2105593))) (node (node (node (lf 13356032135) (lf 3277117) (lf 13356032135) (lf 13356032135)) (node (lf 1351717) (lf 15033262176) (lf 1351717) (lf 1351717)) (lf 125907840311429) (lf 8302034753247350751392)) (node (node (lf 14161240211) (lf 3244399) (lf 14161240211) (lf 14161240211)) (lf 4094009381) (lf 14966989007) (lf 139104127590605)) (node (node (lf 118208171532423) (lf 136349643374616) (lf 118208171532423) (lf 118208171532423)) (lf 1482805) (lf 122610110881991) (lf 2039929)) (node (node (lf 8117414157133615939724) (lf 117659019165736) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723570810925) (lf 139103053766813) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 3277083) (lf 1106053) (lf 1106053)) (node (lf 7010483411371519295630) (lf 12214362166) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 139100905906333) (lf 53332690034719)) (node (node (lf 42333143965709) (lf 3162451) (lf 42333143965709) (lf 42333143965709)) (lf 30239724216359) (lf 5436383241) (lf 9003074083391570215076)) (node (node (lf 117108257235091) (lf 3391869) (lf 117108257235091) (lf 117108257235091)) (lf 3154436111) (lf 123709085556881) (lf 15906513073)) (node (node (lf 7969714099905612644488) (lf 92369580261406) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819292327) (lf 1117012018962530456) (lf 1711436586065690684))) (node (node (node (lf 4630683653) (lf 3162407) (lf 4630683653) (lf 4630683653)) (node (lf 10625473221738958618640) (lf 15033983072) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105015911309471) (lf 123710025195679)) (node (node (lf 96217938911367) (lf 3440987) (lf 96217938911367) (lf 96217938911367)) (lf 8486285992611741450374) (lf 1679437) (lf 843877)) (node (node (lf 1237015) (lf 92368640737296) (lf 1237015) (lf 1237015)) (lf 11879702697) (lf 14698569875) (lf 2007219)) (node (node (lf 120409073901723) (lf 12080930868) (lf 120409073901723) (lf 120409073901723)) (lf 2039989) (lf 14967070875) (lf 210014909087838))) (node (node (node (lf 2617434119) (lf 3391797) (lf 2617434119) (lf 2617434119)) (node (lf 15100813469) (lf 15772319828) (lf 15100813469) (lf 15100813469)) (lf 1614019) (lf 12986944728738600452128)) (node (node (lf 1543675923) (lf 3162467) (lf 1543675923) (lf 1543675923)) (lf 483363) (lf 15906611405) (lf 1925347)) (node (node (lf 84023517438318590189256710) (lf 92369177608216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1466419) (lf 9003002018649834291348) (lf 16980549861)) (node (node (lf 85837127537679366701088780) (lf 1925155) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 12819341499) (lf 68725718556749) (lf 3187075))) (node (node (node (lf 1677795335) (lf 3309887) (lf 1677795335) (lf 1677795335)) (node (lf 29140078338053) (lf 126459138850916) (lf 29140078338053) (lf 29140078338053)) (lf 1026937276495052932) (lf 9445746396616225063072)) (node (node (lf 29138736029715) (lf 3482023) (lf 29138736029715) (lf 29138736029715)) (lf 7315234829) (lf 16040714439) (lf 1957999)) (node (node (lf 7896026202252887867526) (lf 10940022812) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1387141674136125476) (lf 8191327264458147414166) (lf 17249018073)) (node (node (lf 34636831121435) (lf 11275165736) (lf 34636831121435) (lf 34636831121435)) (lf 11658900734477227950124) (lf 139103322218701) (lf 3490067)))) (node (node (node (node (lf 1204359) (lf 3440925) (lf 1204359) (lf 1204359)) (node (lf 8191210140627843072142) (lf 123157516910646) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 4228341815) (lf 6510338127)) (node (node (lf 112710479126669) (lf 3391829) (lf 112710479126669) (lf 112710479126669)) (lf 30239724199943) (lf 745549) (lf 6912794663)) (node (node (lf 86321931657349) (lf 3539325) (lf 86321931657349) (lf 86321931657349)) (lf 7449468943) (lf 1728595) (lf 1153052362329948336)) (node (node (lf 50029859676187) (lf 13087522846) (lf 50029859676187) (lf 50029859676187)) (lf 1499317) (lf 6376104027) (lf 139105067180221))) (node (node (node (lf 11074084997) (lf 3326247) (lf 11074084997) (lf 11074084997)) (node (lf 10805829789) (lf 15436636262) (lf 10805829789) (lf 10805829789)) (lf 1564849) (lf 122610245099679)) (node (node (lf 927837191354310790) (lf 3293533) (lf 927837191354310790) (lf 927837191354310790)) (lf 10920688686960707141640) (lf 5436448781) (lf 843817)) (node (node (lf 17044108140551) (lf 13087408144) (lf 17044108140551) (lf 17044108140551)) (lf 1450159) (lf 1531274456545771540) (lf 2023603)) (node (node (lf 981886983818403986) (lf 1335363) (lf 981886983818403986) (lf 981886983818403986)) (lf 1384601) (lf 1810525) (lf 1720442135247568958))) (node (node (node (lf 10134560903) (lf 3522869) (lf 10134560903) (lf 10134560903)) (node (lf 303139) (lf 125358687682646) (lf 303139) (lf 303139)) (lf 1613893) (lf 123710025179345)) (node (node (lf 3422740499) (lf 3342691) (lf 3422740499) (lf 3422740499)) (lf 1925293) (lf 1695823) (lf 68726792429613)) (node (node (lf 87421443301511) (lf 13087473688) (lf 87421443301511) (lf 87421443301511)) (lf 3959873587) (lf 52232641372183) (lf 16443547829)) (node (node (lf 88521223397525) (lf 16644333688) (lf 88521223397525) (lf 88521223397525)) (lf 12550824091) (lf 105180088500219139439820828) (lf 3260675))) (node (node (node (lf 22541666230281) (lf 3342663) (lf 22541666230281) (lf 22541666230281)) (node (lf 99517413531813) (lf 138553766936676) (lf 99517413531813) (lf 99517413531813)) (lf 5839052807) (lf 1876069)) (node (node (lf 15944596496389) (lf 3506547) (lf 15944596496389) (lf 15944596496389)) (lf 12684992677) (lf 16040714383) (lf 13503516619794991923246)) (node (node (lf 13745439023113) (lf 10469531676) (lf 13745439023113) (lf 13745439023113)) (lf 12148170917) (lf 9076798001593970114710) (lf 8389615707)) (node (node (lf 52231030431771) (lf 100067638165556) (lf 52231030431771) (lf 52231030431771)) (lf 16980091067) (lf 121510330736797) (lf 3211543)))) (node (node (node (node (lf 1597587) (lf 3440927) (lf 1597587) (lf 1597587)) (node (lf 18144022470673) (lf 15772074038) (lf 18144022470673) (lf 18144022470673)) (lf 4228309023) (lf 52232909938719)) (node (node (lf 918828891648401540) (lf 3539285) (lf 918828891648401540) (lf 918828891648401540)) (lf 127005338443943) (lf 1695949) (lf 131407143297191)) (node (node (lf 99516339626117) (lf 3441023) (lf 99516339626117) (lf 99516339626117)) (lf 12819226791) (lf 6107619411) (lf 1007667)) (node (node (lf 87421711769747) (lf 125354929586206) (lf 87421711769747) (lf 87421711769747)) (lf 1499305) (lf 6376087579) (lf 139104127525053))) (node (node (node (lf 13221601413) (lf 3195179) (lf 13221601413) (lf 13221601413)) (node (lf 10805829777) (lf 16644595832) (lf 10805829777) (lf 10805829777)) (lf 1548449) (lf 1843297)) (node (node (lf 114908697059465) (lf 3318163) (lf 114908697059465) (lf 114908697059465)) (lf 11879653541) (lf 7315628109) (lf 991273)) (node (node (lf 47830433718279) (lf 125353990062096) (lf 47830433718279) (lf 47830433718279)) (lf 11879686313) (lf 119311307530437) (lf 1859795)) (node (node (lf 33537319477275) (lf 14362001443) (lf 33537319477275) (lf 33537319477275)) (lf 1116992775226982552) (lf 68725718605909) (lf 17249050849))) (node (node (node (lf 11208351879) (lf 3473719) (lf 11208351879) (lf 11208351879)) (node (lf 1351843) (lf 136353804124246) (lf 1351843) (lf 1351843)) (lf 55531042086981) (lf 141302345474257)) (node (node (lf 12013707411) (lf 3309933) (lf 12013707411) (lf 12013707411)) (lf 1532067) (lf 6375989319) (lf 15906676909)) (node (node (lf 100615985488019) (lf 125354526933016) (lf 100615985488019) (lf 100615985488019)) (lf 12550856883) (lf 1540282755446259734) (lf 16712130743)) (node (node (lf 121506572230797) (lf 100066832859176) (lf 121506572230797) (lf 121506572230797)) (lf 33539064504349) (lf 139103322218715) (lf 3416479))) (node (node (node (lf 84122371432583) (lf 3457353) (lf 84122371432583) (lf 84122371432583)) (node (lf 125906229502117) (lf 138553901154406) (lf 125906229502117) (lf 125906229502117)) (lf 127007486173319) (lf 6778560549)) (node (node (lf 46730922074117) (lf 3408249) (lf 46730922074117) (lf 46730922074117)) (lf 15906349229) (lf 53331750412305) (lf 131407143362735)) (node (node (lf 1261025489527685140) (lf 123155772080156) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 9002857884217955877012) (lf 136904298930391) (lf 16980599003)) (node (node (lf 86441664369572064459407374) (lf 117659824472116) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 12685058221) (lf 8265136760400524181660) (lf 3375385))))) (node (node (node (node (node (lf 155655) (lf 3522841) (lf 155655) (lf 155655)) (node (lf 105014032031887) (lf 15772057652) (lf 105014032031887) (lf 105014032031887)) (lf 16980091037) (lf 1826911)) (node (node (lf 684626317392527492) (lf 3260747) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8412490009117514285188) (lf 138555109113976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4765294601) (lf 1099008066820260004)) (node (node (lf 83417800140907063963435012) (lf 3187075) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228259887) (lf 123709085573265) (lf 17248936145)) (node (node (lf 14563877015) (lf 138548935098396) (lf 14563877015) (lf 14563877015)) (lf 1396146124410372118) (lf 136903762026649) (lf 68727732019293))) (node (node (node (lf 2483101701) (lf 3195173) (lf 2483101701) (lf 2483101701)) (node (lf 53328528777241) (lf 14362001475) (lf 53328528777241) (lf 53328528777241)) (lf 12819292335) (lf 6375989279)) (node (node (lf 96216999387271) (lf 3490135) (lf 96216999387271) (lf 96216999387271)) (lf 127005338427527) (lf 1925327) (lf 1108016365720617126)) (node (node (lf 7822230220957885309074) (lf 86871082516496) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 16040452239) (lf 14295916691) (lf 2056437)) (node (node (lf 120409073885339) (lf 11274616867) (lf 120409073885339) (lf 120409073885339)) (lf 16711606425) (lf 16846135515) (lf 9335178535360133824700))) (node (node (node (lf 1543577607) (lf 3440943) (lf 1543577607) (lf 1543577607)) (node (lf 123705863938201) (lf 125358553464916) (lf 123705863938201) (lf 123705863938201)) (lf 581699) (lf 1585320401457348688)) (node (node (lf 7674638256168252850312) (lf 3490145) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 483373) (lf 14832738501) (lf 1007723)) (node (node (lf 47830836371463) (lf 86871619387416) (lf 47830836371463) (lf 47830836371463)) (lf 1450153) (lf 9003002018649834406036) (lf 16712114405)) (node (node (lf 51131384602653) (lf 15302156388) (lf 51131384602653) (lf 51131384602653)) (lf 4228341811) (lf 68725987057741) (lf 17249018081))) (node (node (node (lf 7305658333200028598407) (lf 3309885) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 29140078370853) (lf 15772418144) (lf 29140078370853) (lf 29140078370853)) (lf 125908377182341) (lf 9445746397716005191840)) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7315234853) (lf 16040730831) (lf 139104127590573)) (node (node (lf 118209782210711) (lf 138548666662936) (lf 118209782210711) (lf 118209782210711)) (lf 33538661834773) (lf 119311441649815) (lf 3080313)) (node (node (lf 8117414155484147122316) (lf 123156577386536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723570810909) (lf 123709890928845) (lf 3178765)))) (node (node (node (node (lf 1204357) (lf 3293467) (lf 1204357) (lf 1204357)) (node (lf 8191075032088930599054) (lf 13087719478) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 9298010295745849426076) (lf 53332690001999)) (node (node (lf 9887797121270329483268) (lf 3227987) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 30239321546759) (lf 663561) (lf 1099008066820014244)) (node (node (lf 99516339626131) (lf 3416479) (lf 99516339626131) (lf 99516339626131)) (lf 7449468967) (lf 14027432081) (lf 140753462198480)) (node (node (lf 1269787) (lf 98966650126366) (lf 1269787) (lf 1269787)) (lf 12819292311) (lf 1117015867454570648) (lf 1711436586065559612))) (node (node (node (lf 4630814725) (lf 3211559) (lf 4630814725) (lf 4630814725)) (node (lf 10625756950164884652048) (lf 15301640259) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 105015642808479) (lf 123710025162959)) (node (node (lf 113810124955783) (lf 3490139) (lf 113810124955783) (lf 113810124955783)) (lf 8486322024707295297670) (lf 5436448837) (lf 6913040425)) (node (node (lf 17044108140563) (lf 98965710602256) (lf 17044108140563) (lf 17044108140563)) (lf 97318524493969) (lf 8043744303020015894674) (lf 2056439)) (node (node (lf 837756402579759250) (lf 12214255651) (lf 837756402579759250) (lf 837756402579759250)) (lf 12148088985) (lf 14698569883) (lf 210014909087806))) (node (node (node (lf 4764917767) (lf 3424565) (lf 4764917767) (lf 4764917767)) (node (lf 15100813465) (lf 136353669906516) (lf 15100813465) (lf 15100813465)) (lf 1630403) (lf 1585320401457250336)) (node (node (lf 1812111379) (lf 3195235) (lf 1812111379) (lf 1812111379)) (lf 10994736881380318609442) (lf 14832738445) (lf 2056427)) (node (node (lf 84023517546408279781031942) (lf 98966247473176) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691421747) (lf 1761367) (lf 16980549845)) (node (node (lf 85837127663781805736280084) (lf 1335403) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12685107355) (lf 51132995575837) (lf 3195139))) (node (node (node (lf 22541666164741) (lf 3326271) (lf 22541666164741) (lf 22541666164741)) (node (lf 55528894341157) (lf 15301697636) (lf 55528894341157) (lf 55528894341157)) (lf 1630279) (lf 1859683)) (node (node (lf 46730922074131) (lf 3359091) (lf 46730922074131) (lf 46730922074131)) (lf 11879686309) (lf 13893165199) (lf 7449927759)) (node (node (lf 7896026205551422750854) (lf 92369446043676) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1387141674136125460) (lf 9076798002144061571222) (lf 1153058410315284696)) (node (node (lf 34636831121431) (lf 15771959336) (lf 34636831121431) (lf 34636831121431)) (lf 11658900734477227884572) (lf 123709890863261) (lf 3178773)))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 1335431) (lf 1335431)) (node (lf 8191210140077751713934) (lf 125356540198966) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 4228341791) (lf 53332689936415)) (node (node (lf 95118293049477) (lf 3424597) (lf 95118293049477) (lf 95118293049477)) (lf 56628540203047) (lf 745551) (lf 61029808365607)) (node (node (lf 117108525703317) (lf 3359103) (lf 117108525703317) (lf 117108525703317)) (lf 91277957943850287122137102) (lf 5839167571) (lf 140753461969072)) (node (node (lf 10404369013426501156891) (lf 116558836432926) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12282405033) (lf 6241869907) (lf 141304224719037))) (node (node (node (lf 13221568645) (lf 3457321) (lf 13221568645) (lf 13221568645)) (node (lf 123705863954589) (lf 1925187) (lf 123705863954589) (lf 123705863954589)) (lf 1564833) (lf 122609976598687)) (node (node (lf 1187857) (lf 3342685) (lf 1187857) (lf 1187857)) (lf 11342766245) (lf 6241755205) (lf 991333)) (node (node (lf 30238650343447) (lf 116557896908816) (lf 30238650343447) (lf 30238650343447)) (lf 11879702673) (lf 1531270608053633044) (lf 2056419)) (node (node (lf 981886983952621714) (lf 1597603) (lf 981886983952621714) (lf 981886983952621714)) (lf 2039977) (lf 53332555817045) (lf 17249050873))) (node (node (node (lf 11208302727) (lf 3359031) (lf 11208302727) (lf 11208302727)) (node (lf 319523) (lf 126458199326806) (lf 319523) (lf 319523)) (lf 5704884293) (lf 123710025179297)) (node (node (lf 82814444134824463330082835) (lf 3391845) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1433763) (lf 5436465223) (lf 13429720636300764741676)) (node (node (lf 118208171548823) (lf 116558433779736) (lf 118208171548823) (lf 118208171548823)) (lf 3691405331) (lf 1540282755446358086) (lf 16443416757)) (node (node (lf 103914654638235) (lf 16912449571) (lf 103914654638235) (lf 103914654638235)) (lf 16845856923) (lf 105181121531399715726917660) (lf 3293443))) (node (node (node (lf 1677860873) (lf 3375433) (lf 1677860873) (lf 1677860873)) (node (lf 125905692598437) (lf 15435915366) (lf 125905692598437) (lf 125905692598437)) (lf 98531217821735768159698950) (lf 59930162520133)) (node (node (lf 29139004497941) (lf 3539315) (lf 29139004497941) (lf 29139004497941)) (lf 11611185293) (lf 8781650092566125265038) (lf 16040911055)) (node (node (lf 18143619768329) (lf 13087506460) (lf 18143619768329) (lf 18143619768329)) (lf 103915996995749) (lf 123709622509781) (lf 8389615675)) (node (node (lf 52231030431767) (lf 12080144436) (lf 52231030431767) (lf 52231030431767)) (lf 103916399665309) (lf 139103053717661) (lf 3227927)))) (node (node (node (node (lf 873787397950718084) (lf 3490079) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 53328528793629) (lf 136351656640566) (lf 53328528793629) (lf 53328528793629)) (lf 4228243487) (lf 6376087583)) (node (node (lf 918828892453707908) (lf 3359063) (lf 918828892453707908) (lf 918828892453707908)) (lf 127005875314855) (lf 1679555) (lf 1108016365720846534)) (node (node (lf 117108525670533) (lf 3506559) (lf 117108525670533) (lf 117108525670533)) (lf 11745419407) (lf 5839151123) (lf 811059)) (node (node (lf 102815008792731) (lf 126454441230366) (lf 102815008792731) (lf 102815008792731)) (lf 1499289) (lf 8255135771) (lf 9445872513900345131228))) (node (node (node (lf 11074183301) (lf 3244331) (lf 11074183301) (lf 11074183301)) (node (lf 123705863954577) (lf 16912449603) (lf 123705863954577) (lf 123705863954577)) (lf 2105533) (lf 53332690051153)) (node (node (lf 114910844559503) (lf 3375457) (lf 114910844559503) (lf 114910844559503)) (lf 11342749833) (lf 7315496973) (lf 1925227)) (node (node (lf 47832447000599) (lf 126453501706256) (lf 47832447000599) (lf 47832447000599)) (lf 11879686289) (lf 121510599237829) (lf 1859763)) (node (node (lf 33537051025429) (lf 14362632278) (lf 33537051025429) (lf 33537051025429)) (lf 1531963) (lf 68725718605853) (lf 2105597))) (node (node (node (lf 13355835527) (lf 3506487) (lf 13355835527) (lf 13355835527)) (node (lf 1368227) (lf 138552827412566) (lf 1368227) (lf 1368227)) (lf 55531042021381) (lf 123709890896033)) (node (node (lf 10403111059) (lf 3342701) (lf 10403111059) (lf 10403111059)) (lf 1925307) (lf 7449731143) (lf 16980484301)) (node (node (lf 118208171532435) (lf 126454038577176) (lf 118208171532435) (lf 118208171532435)) (lf 12282388627) (lf 12617996332616565440534) (lf 16577781975)) (node (node (lf 6936696433977169445004) (lf 11274838056) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570860085) (lf 123709890977949) (lf 3449251))) (node (node (node (lf 92918464454791) (lf 3490121) (lf 92918464454791) (lf 92918464454791)) (node (lf 125905692565637) (lf 16643981419) (lf 125905692565637) (lf 125905692565637)) (lf 127008023044231) (lf 59930162274341)) (node (node (lf 46732801155093) (lf 3424633) (lf 46732801155093) (lf 46732801155093)) (lf 15906218125) (lf 6510223437) (lf 1076488969238724782)) (node (node (lf 1261021641035644936) (lf 125354795368476) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1499191) (lf 123709622509721) (lf 16980598971)) (node (node (lf 88521357615255) (lf 123157382692916) (lf 88521357615255) (lf 88521357615255)) (lf 12685058205) (lf 9298167940976811344028) (lf 3408153))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x230a544c4730aad 0x192c545c8011202 0x2a3e3b987b0951b 0x145c2ac4a91883a) (w 0xbd417b81de9527 0x1e2c38d8532952b 0x2a6638d87b0952f 0x157246bc90f11ad)) (q (w 0x2a6e3fe87e5113e 0x2a7e3098a9d8302 0x1e92550c4cb0139 0x15723d2c7a90e4e) (w 0x3fc1b747a98c26 0x246444f4aa3869e 0x2a9e48c8856954b 0x5f41c28aa98ffa))) (q (q (w 0x2ab607f8aab869e 0x2432557c6191521 0x2ace4608ab1921e 0x2ade3258ab58f16) (w 0x1a2634487290d1d 0xb3c20d828d0705 0x1f4c412883f04e6 0x2c3e587d10f9a)) (q (w 0x1cd439f86a08d1f 0x2aee09f817c9573 0x151c36c804108d5 0x1d3c3be879f0a86) (w 0x36c0d74abd8a4a 0x2a943fe41d583aa 0x1dc0c08559157f 0x1ec438e83849583)))) (q (q (q (w 0x1f8448e885f1587 0x2b1645188a70fbe 0x2b1e319862d0955 0x1512564c7210ab1) (w 0xe122a2c54d0e56 0x2b2e0a4854d869e 0x120a566c5170a69 0x2b3e2b6856f0ebe)) (q (w 0x156a568c919122d 0x2b5628b8ad38292 0x15b62b687330ae5 0x6d22b9c0f706dd) (w 0x1ea256bc35f06ba 0x1b6450047a98272 0x1b645234ad99416 0x1f1c5354adb94a2))) (q (q (w 0x1cbc3cf4add8f76 0x109421582e095bf 0x204e4878812884b 0x1d9c48b891911f5) (w 0x46e08d854695c3 0x227c571c9191125 0x29a412089a295cb 0x213c480881495cf)) (q (w 0xdae1b581d315d3 0x27c2575c9091105 0x266a576c3b9076a 0x22fa577c24f0472) (w 0x2bce48b8af19232 0x2b9429b4af58c9e 0x2be628b855715ef 0x23be3f288ef0e45))))) (q (q (q (q (w 0x1dba57dc7450edd 0x245c3d84afd8e92 0x24044274aff8fca 0x2c0e553884a9603) (w 0x2304582c90f1129 0x2c2636c8684960f 0x2c2e3ef88ff0ecd 0x2c361cf83b513b9)) (q (w 0x2c344a8839d1299 0x2bc6578889e961f 0x66a463c8c9118d 0xdc21e5c59f0796) (w 0x25922cfc7dd109a 0x2bb4588c94d076e 0x2c563b987ac9627 0x205458bc901112d))) (q (q (w 0xdc258cc1d30a72 0x2c6e44d87e110a6 0x1eb258ec6310add 0x241c4314b1f8e36) (w 0x2c8e58588c29643 0x2532592c90f1181 0x1eba593c3ab0752 0x1d5c08d4b298ee6)) (q (w 0x9e453882e08237 0x1d9a13ac25d04ea 0x2254595c7dd11fa 0x20264848808965b) (w 0x16662ce85990c99 0xb82326c2310419 0xed44b743398672 0x2cae595884c965f)))) (q (q (q (w 0x2cce1a78b3186e2 0xc36188830d0705 0xdc2188c231041d 0x1d145054b35869e) (w 0x1b643d24b378e96 0x205e3f088169673 0x2cee3a2874f149d 0x2cf61d583b513b5)) (q (w 0x2cfe3a8874f13f5 0x22225a0cb230c9d 0xb3c24d8843117a 0x2d1620087a29687) (w 0x2d1e2da83db0f45 0x21120e5c1cd0396 0x23f2422c2cf0fb6 0x151a5a4c84d121e))) (q (q (w 0x1d443d14b4b8a46 0x1dfc1704b4d8816 0x1fde47c87f6969f 0x2d462fb874f0a8d) (w 0x2d4e4ed83a313e9 0x2d4c1d7839913b9 0x1fee3ed87fa8733 0x7a5a9c90f1099)) (q (w 0x1e9251ec9d5147a 0x214a5aac5f90dbe 0x14da5abc89b1192 0x232444d4b1b9636) (w 0x2d6e12789fe96b3 0x23fa5aec24f1489 0x2c1447e4b5f9202 0x145c5b0c7670a6e)))))) (q (q (q (q (q (w 0x2d96123818c96c7 0x1ec25b3c6310ad9 0x1c743d84b698ef2 0x2db63be85b296d7) (w 0x12aa5b7c5ed0cc5 0x1c8429b4b718bca 0x210e42182ce96e7 0x12aa5a6c5f11699)) (q (w 0x19b427585a3098e 0x6942d94b758cd6 0xd1c38b4b778a5a 0x2dee54c855896f3) (w 0x26564c58995003d 0xd8a5bec5cb03a5 0xedc1d682ab05b2 0x2c044884b7f84be))) (q (q (w 0xf9c3c7836f1703 0x1dcc5c1c0f70b96 0x2e1e4808910970b 0x1e3a5c4cb810f1d) (w 0x1eec52f4b8b8b96 0x1dcc3c74b8d87ce 0x2e463b9878c971f 0x2e4e4ab83b313f5)) (q (w 0x13ac5cac5ad0c71 0x22a25cbc215041a 0x2e66430855f0fc6 0xdb25cdc7810e85) (w 0x1dcc1f385cb1712 0x2e7e3088556973b 0xdba5d0c7e5113e 0xac45894ba38e42)))) (q (q (q (w 0x126c57588e2974b 0x1f143b74aeb8dea 0x1d245d4c759174f 0x2eb648088a29757) (w 0x240443d4baf923a 0x216a5d8c8c310f7 0x2ece48e885b9202 0x1c5a5dac7b10706)) (q (w 0xe841558bb78632 0x1d943b68b130562 0x1e44914bb984be 0x2ef647c87d09777) (w 0xb825dfc00b107e 0x22121fcc3f90812 0x2ef624d800b177a 0x113c24084e31771))) (q (q (w 0x19434e8bab0af2 0x2ad655a86469773 0x1944559cab30f1d 0x2f0e1a7836c9783) (w 0x224a5e2c3db0f19 0x243c43c4bc79742 0x17942d94bc9912a 0x1b943434bcb8342)) (q (w 0x2f3e1a78382979b 0xb825e8c619128d 0x2dc21fdc3fb081a 0x2bcc3d84b718bf2) (w 0x1f663ed87d897a7 0x1e043edc35d0e85 0x16c43c14bd58a52 0x37c2b48b7f0e86))))) (q (q (q (q (w 0x15a60328213042a 0x186448f88c70c8d 0x23244534bd7955e 0x1e2a5edc85f17b3) (w 0x40c29a4bdd8ee6 0x162c3b74bdf8b8a 0x1f1431e875917c3 0x1c8a5f1cbb90a9e)) (q (w 0x14d429983670cee 0x170c3b9878f0f16 0x1d143a3896712ba 0x1f94485889317c6) (w 0x22843ee88f1113e 0x145c23786110aae 0x253a33bcbb912ae 0x19de33b8be3875a))) (q (q (w 0x259c48585c3171d 0x251442b84070fca 0x251c20e821f0706 0x864220821507b6) (w 0x2f9e11a856897cb 0x1dcc30c841d1769 0x1944592884c97d3 0x40c1f3850306de)) (q (w 0x2f9c11e89451246 0x170c5f489470ad2 0xdfc4b1828b12ce 0x1aec4ae4b25869e) (w 0x2c9438886d917d7 0xc7c18e831917ca 0x2c4c1db82ab05b2 0x97c3b2837f069e)))) (q (q (q (w 0x1a6c34e80650516 0x25643b785650ace 0x2f8c3e287590cee 0x254233bcbb912ae) (w 0x2c4a33bc6770742 0x2574592c7650d76 0xaaa33bc6770e8e 0x1d1c3b74bb98742)) (q (w 0x2f961ed844097c7 0x12aa5f6c5170aad 0x1c5c38884e30dc6 0x2acc3254bef889e) (w 0x1c5c179870e97e3 0x2fd6578864a97e7 0x2fde3a485790edd 0x1baa5fccbdb0ab9))) (q (q (w 0xaaa5fdc70f17e6 0x2ee25fec3190572 0x2ee612f87170572 0x2ee25ffc3b70555) (w 0x113c24084e3176e 0xe1a5dbc69d00ca 0xd3c2ae8bb997b6 0x300e3088c01827e)) (q (w 0x301624084e30e2d 0x21fa54fc139153d 0x1f8c403487f9192 0x2454603c183100f) (w 0x265c5f389789813 0xc741a78be91706 0x28444fd82d9063e 0xedc1d083ad0556))))))) (q (q (q (q (q (q (w 0x2fdc2b28a4d0ee6 0x97c3ac876f176e 0x1e1434d80650516 0x1e343688710976f) (w 0xdb442787df1222 0x25e411a844107b6 0xd3c5f48b83132e 0xaac508831d0632)) (q (w 0x1dcc145825f0742 0x291c1db89e304d6 0x1d2c3a4874713f6 0x19dc34e8065176e) (w 0x302e22c853a976f 0x25c2606c4590a65 0x2c5c4884c0f81f2 0x11543c5853b1823))) (q (q (w 0x304e343868b0da2 0x226c3c7871b0a69 0x214c3ef87e11222 0x1f4400547e1909e) (w 0xf6c55147d18fa6 0x213e3a38c128fa7 0x1c843ef88970a69 0x1f843c7836f1222)) (q (w 0x30563a386849137 0x2f2629d8bc90921 0x994135884f14a9 0x145c5e38534909f) (w 0x1e2c10c8c08978f 0xc6438886d10882 0x1c8429a4c17863a 0x213444a8c1986e2)))) (q (q (q (w 0xc7418c84409837 0x2a365468182983b 0xaac2e1807b182d 0x97c44d83db0742) (w 0xedc2e1869d00ca 0x1dcc5db867701fe 0x24b41158650982f 0x1c44387834b09f2)) (q (w 0x2304488878b0da2 0x225444b87dd0fbe 0x3fc2e184590a76 0x2fa45f3898c912f) (w 0xb6418f831d069e 0x25bc1d082ab13ba 0x1dbc2b2889b07ce 0x279444b89e90e8e))) (q (q (w 0x1dcc5e38c1713de 0x97c3ac846f01fe 0x1a6c34e80650516 0x2edc1db85c30f0a) (w 0x16c407348978cee 0xa043a1801f0f06 0xb6c16c837506f6 0x263c27c8bd697cf)) (q (w 0x1e0c2d882170e2e 0xa0c0078b7f0e86 0xc7418c8be713ea 0xb4416c82db063e) (w 0x1d1c3c2825f0556 0x305e35d8a0097cf 0x13143754c1f93b6 0xc64610c7110e2e))))) (q (q (q (q (w 0x29c41cd82ab05a2 0x276a611c25f1402 0x308c35d8c25875a 0xb4c3c14c238f0a) (w 0x1d0c50382830942 0x10c1c5839b08d2 0x1b44343868517ce 0x1e1412f87730f16)) (q (w 0xe6e2e18531121a 0x115424884f90e2d 0xaac5f383190d16 0x19412f846f089e) (w 0x309e0cf821097cf 0x170c03d83a117cd 0x159c1cd87dd10f2 0x1dbc2c585630aca))) (q (q (w 0x225c611863d0a62 0x1a6c5db8677076e 0x113c3ac80650d3a 0x1d1c1db8897184a) (w 0xedc34e80651846 0x19ec3c5439b912e 0xf6c3c7467b8a66 0x225e31e858a90f3)) (q (w 0x2e6a5dbc0750301 0x11645004b9b8a52 0x308e42288ea97cf 0x2f9a612c459142d) (w 0x1e2a614c4550d16 0x3a429d4c2b8972 0x20e63f18838985b 0x1242430c7e310c1)))) (q (q (q (w 0xb825d8c6511762 0x67c0f24c2f853a 0x30ce07f8b349863 0xb3a3f1c7e310a9) (w 0x1f141cd4855977e 0x30d6368878a977f 0x306a5d8c5031761 0x11543454c1b81fe)) (q (w 0x225460d853b04ca 0x1f841b74c3781fe 0x20fc16747e18e3a 0x1e2c6088534907f) (w 0x14d438d878a9873 0x1c743908c389877 0x2216442849a9873 0x1e3a1f8c3f105c1))) (q (q (w 0x24342998c3d8e36 0x1f6a61fc7dd112a 0xae417082ab0efe 0x97c38b8bf30632) (w 0x2fce0d085b28573 0x3106426890f0ffd 0x1e941bc82f50505 0x30540218469098e)) (q (w 0xa1416882aa9887 0xadc12f83ad0742 0x14c412f8c43050b 0x3c5bf4c43856e) (w 0x1d0c1c583750506 0xa1437284ab0efa 0x113c62186c905f2 0x1d1415b806504be)))))) (q (q (q (q (q (w 0x1a6c3ac876f0ac6 0xdc2142c74508f2 0x1f74426889516e6 0xa121bac1830ffe) (w 0x3fc1b842858f76 0x4dc20e8aac96ff 0x21f6476887c9887 0xd8a607c0ff181d)) (q (w 0x88c621436381c6 0x1f7444a853a988b 0x312603b892c988f 0x310c4c64c4b80f6) (w 0x1942627c9dd189b 0x1a1a628c1831516 0x243c61b4c538dce 0x315609b8388986f))) (q (q (w 0x130c5f782f10f49 0xb8437480650572 0x1b3c3be877f0956 0x113c3b6838b0e86) (w 0x113c567874504be 0x1a6c34e80650eb2 0x1dba1c5c2a508f2 0x158e2b18acf8f6e)) (q (w 0x1d145674bef8e8a 0x15942b3838a98af 0xe2e3ac8bef18ae 0x11646148c431339) (w 0x30a662789da97df 0x1ec5e48bef1849 0x307460782191852 0x85c2da879d16e2)))) (q (q (q (w 0x113c1d683630b66 0xb6c16c874508de 0x97c155831d063e 0x1df43a1877d00ca) (w 0x13e436f86d90956 0x159c3b682b90e22 0x1a743ac844f0aca 0xc6416d874508f2)) (q (w 0xe2c032825f0556 0x1a6c33b8285076e 0x158c3a28759159e 0x1ffa142c7590e8a) (w 0x170429942b9960a 0x1f343e5800a8717 0x116413583748ac7 0x1d1c59b8a7501fe))) (q (q (w 0x1aec53a437580f6 0x30841688bfe8f97 0x97c11589430696 0x27ca3e6c7c5150a) (w 0x1f341ba8acf876e 0x8f42b443758e8e 0x15a462289a48ad3 0x1c5c61086db0a26)) (q (w 0xc7c18e83190e22 0xaac50582d105b2 0x1dbc2b283b7075a 0x1d641d08a2106ea) (w 0x1a74032825f0c7a 0x1f1454284790d36 0x15a620e8c5486eb 0x1d1c59b826b14e9))))) (q (q (q (q (w 0x2efc14283748f9b 0x225429a42858cee 0x14d21bac7ff0fba 0x2a9442548958b8a) (w 0x4fc619855b150b 0x23b441b4b718a2e 0x2fbe1d08a20906f 0x28825b8c46f16e2)) (q (w 0x2afc2ad4bff9806 0x145c09f8abb9576 0x29d461b88a09807 0x300c135855b0c82) (w 0x28844f9813f1802 0x11bc5b883a1076e 0x297c28b869b0516 0xeb450580ff050a))) (q (q (w 0x145c5cf4c258cee 0x30de2e2864a9853 0x156a627c2270c95 0x4fc1a78c559772) (w 0x27cc3e68b7098b3 0x2cdc62c8a21053e 0x11bc52f8517184a 0x1f3614286770516)) (q (w 0x2dc62e180ff178d 0x2dfa612c12d0ab9 0x30e448a8c5b8fc6 0xae40be4c398f16) (w 0x2c844704c5d8a6a 0xc4c26d86f507d6 0x1eb417583c10d82 0x191c3c7878b151e)))) (q (q (q (w 0x1f7c45f890b123a 0x3e444f88a30fca 0x1dcc3088bc7173e 0x145c2e1869108de) (w 0x95412c8b7e8fbf 0x11bc5b887de91c3 0x1f7442c83868fbf 0x213c5cb8c1b025a)) (q (w 0xaac4f2831f063a 0x3fc032828b04be 0xedc509834f0ee6 0xd3c5f48999046a) (w 0x2e344bd83a11426 0x18f407f87731136 0x1f7c2e1869b0516 0x1a6e33b82850736))) (q (q (w 0x1f7c34d83ad13f9 0x1a6e33b82850f9a 0x1f363ee890d171d 0x6023efc4550a65) (w 0x88c54f484f8276 0x2c863dd869a953f 0x20025b8c1a10955 0xd741ec48019202)) (q (w 0x2ff612f8bfc971b 0x307260dc1391321 0x2f8262fc407046a 0xa1434d87451642) (w 0xa1631e87590a62 0xdc234dc44f0901 0x1c40c14b219882 0x30162278c0498c3)))))))) (q (q (q (q (q (q (q (w 0x3012631c34f070d 0x30163a2876f0af2 0x278c38886bb15b5 0xedc1d08bfd180a) (w 0xa1434e80650eb2 0x1a2a602c7bb0f0a 0x1c842ad4c6588ce 0x31a603d818098cf)) (q (w 0x60a635c6110c95 0x1aec5234c6d81f6 0x30145df8a5098df 0x215c1c34285850a) (w 0xedc4f147e58fca 0x2efe5ff8a5e90af 0x78a5ffc0650d35 0x24c0624c71833a))) (q (q (w 0xdbc38e878e98e7 0x1f74426890d18eb 0x25e04b81e88fbb 0x21362ae8af10c9d) (w 0x24360e788130ffd 0x1512578c3430189 0x1aec4bf4c7788ce 0x31ee074854a98f3)) (q (w 0x279263ec6bb14a9 0x6740734c7f8c22 0xa2c5df4c818222 0x1f141cd8a0b0742) (w 0x301433b846f08f2 0x2fdc240439b875a 0xe6c3e28481889e 0xa163ac8065050a)))) (q (q (q (w 0x1e421cdc8bf18d5 0xee414246778ee6 0x1e463db8716850b 0x78a5dfc5f70a8d) (w 0x1aec4f94c058342 0x320e096838698d7 0x32161f3821f17e1 0x1c8c37a825b1845)) (q (w 0xf7c1b384db0626 0x1eb454786c105d6 0x23d43c5878f0c8e 0x232448588bf123a) (w 0x228c45389191202 0x145c6148bc7113e 0x15ba451c5c30ee6 0xf543a148a78a46))) (q (q (w 0x18444514bc787ae 0x308e18f80b29147 0x278a1f8c3fd07e1 0x321e52383fd8d76) (w 0xdba644c58715f9 0x13bc5b84c8b9606 0x113c56382150422 0x3236264868696e3)) (q (w 0x148c2a44c8f8d16 0xf9c2e8889a9923 0x1c5c26287109927 0x325e23c858a992b) (w 0x326623986250ab9 0x326e07c85d11599 0x14d264ec0a9018d 0x19cc3524c9f8ba2))))) (q (q (q (q (w 0x24c0f44ca18eb2 0x3296317856a9947 0x329e294862b0ad5 0x7a2654c1611479) (w 0x2b9429a4cab849a 0x224c29a4cad9526 0x303c44f85d11232 0x1d244fd85171526)) (q (w 0x100c170489f92e2 0xdd40bd4caf87e6 0x1bbc3788b4282f7 0x32ce33986a09963) (w 0x156a65ac5a90369 0x145c2398acd15ca 0x32de3128a9095cb 0x245a608cc110f25))) (q (q (w 0x2b1c4c7491795c6 0x14da563c9f9140e 0x19aa571c51717ce 0x18bc3354be78c62) (w 0x177c3334cb98a0a 0x28c42a4cbb8c56 0x7ec0c981910142 0x14e2051c21d03f2)) (q (w 0x2a4194419196ae 0xa2c23786a48327 0x1e3c5c388fe83f7 0x23fe55288fa843b) (w 0x2a4a5c3c19f07b1 0x15dc4534cbd975e 0x32fe376869e914f 0x1e82660c19f03c5)))) (q (q (q (w 0x32f465b4cc38db2 0x85265ec1490c4a 0xdc3454cc5815a 0x3326262866c998f) (w 0x1a923ecc7d90015 0x268a665c6730ebe 0x2a410a4cbd997a 0x333e2828716999b)) (q (w 0x1c52668c72f0f41 0x340b74cd38da2 0x17a42a3416f801e 0x10141fa82e099ab) (w 0x327e0818c9e99af 0x103e16882d9081d 0x32b266cc6730d3d 0x21cc4104cad8a2e))) (q (q (w 0x336e39b868c9043 0x116453a4cdd8f3e 0x33863128a8e99bf 0xa1e01d82f7050d) (w 0x308a550c03d1541 0x9741434c2380ba 0x1b3e3678782850f 0x120a37fc6cb0dfd)) (q (w 0x11442974483889e 0x11a622684688a5f 0x11b2235c44d08d5 0x97c155446d889a) (w 0xabe12f82ae8557 0x1baa156c25f0559 0x97414146eb8d92 0xa2612e82888507)))))) (q (q (q (q (q (w 0xd8a3c1c75b17ed 0x1b0436b436387aa 0xa6e12b829a87ab 0x11da290c4490a41) (w 0x1b0c37a4477888e 0x19c636286708daf 0x2f32139c25504e5 0x1d3462946f58e9a)) (q (w 0x2fde3a98c64979b 0x3372629c1391931 0x11345ba4c658e9a 0x324e0818c9296eb) (w 0x2af25b8c23716e1 0x172c6424abd8952 0x32663618cb0990b 0x1a3a44fc74b113d))) (q (q (w 0x1f5c005468f84aa 0x1f3e3e7800a8faf 0x35a005c7d50015 0x1fb406b47d58fd6) (w 0x1fae41d82ce81af 0xb3a3f6c83d059d 0x212418b42cf9082 0xc5e42383169077)) (q (w 0x126a41ec8810935 0x221c24d48419106 0x2126444849a908f 0x148224dc88b0935) (w 0x22442904881911e 0x148644685209107 0x1682443c8ab0b41 0x22b42d04889915e)))) (q (q (q (w 0x222e46886708b43 0x19c2446c8d50ce1 0x234c338488f919e 0x19c646686709123) (w 0x1c8a455c8f10e45 0x23dc39148ad91e6 0x1c8e47a8722915f 0x1f5240dc9191035)) (q (w 0x243c44347d59232 0x22ae48788aa910f 0x22b241dc8ed1075 0x232440248ad9202) (w 0x207e464881e900b 0x222206bc8c901ad 0x21cc40c48899192 0x21a648388689033))) (q (q (w 0x1faa416c9071059 0x241c41e47eb920e 0x14864838520907b 0x209a338c9070ce1) (w 0x24243e748279212 0x1fb648487ec8f9f 0x223a420c9091081 0x23e43f848739212)) (q (w 0x20a647c88288fe3 0x2202418c8f91061 0x23e4445488191f2 0x2e473800a9117) (w 0x211a167c8e7059d 0x22f4407484791ce 0x208e45e8822901f 0x22ea447c8bd1169))))) (q (q (q (q (w 0x22f43eb48b5917a 0x212645e88488faf 0x20d2437c87110dd 0x21c43f9483590e2) (w 0x128e251801e8fe7 0x7a228c451003d 0x26cc00f444d889a 0x22ee51c801e90e3)) (q (w 0x7a221c443003d 0x114c00f444f889e 0x127e24f801e88a7 0x7a254c4a9003d) (w 0x28c400f48bd93c2 0x2336512801e9193 0x7a467ca41003d 0x283c00f48d19452))) (q (q (w 0x235651a801e91a7 0x7a473c955003d 0x27e400f48ed945a 0x23ce49a801e91e3) (w 0x12aa00fc977003d 0x26dc255401d803a 0x4e00984aa91eb 0x23d200cc0190955)) (q (w 0x9841b144ab93a2 0x21c6129887086c7 0x110a45dc9cf1175 0x98c2294443936a) (w 0x223612d888c88a7 0x19c2448c25b1121 0x96c439467184b6 0x222e12d888a90e7)))) (q (q (q (w 0x232245ec9a91179 0x26ec46648c9938e 0x233e4ec88ce919b 0x234a468c9bf11a1) (w 0x272c46a48d39362 0x239e4a588e691ab 0x23c2476c9c311d9 0x24ac47948f1935a)) (q (w 0x7e4b6801e91e7 0x2cda47ac4a11579 0xd4442a489f913e 0xdcc1b7826906a6) (w 0x6400e8a3c90ab 0x1a9247bca810026 0x240614f88f98ec2 0x2484483c8610709))) (q (q (w 0xd3c20e8cb71213 0x142c387490f8292 0x107456549198db6 0x147c23a87d09257) (w 0x212249ac5590aba 0x2672311c6230c3a 0x1adc50b49558d6e 0x26ce35b8a4692ef)) (q (w 0x28024dbc5050cc5 0x1adc53a49cf8d6e 0xd3c6458aca93a3 0x27e65628a9293c3) (w 0x1e92507c29f0d41 0x14645de4a258bee 0x3e429d4a298a36 0x28c615c853a945b))))))) (q (q (q (q (q (q (w 0x171407c8a358306 0x2c145b9836e9473 0xbcc5a74a4196a6 0x226a179c7a50f46) (w 0xccc17047e18fc2 0x4c43e8433f867e 0x2af63058b689137 0x2b0a306c60d0c95)) (q (w 0x2f2a5a7c41d026e 0x2da63be86350a52 0x2dce295815f01cd 0x2ef6087819d06b6) (w 0x2754540833f1281 0x53c00587f89797 0x24c41248972829f 0x33760b983849963))) (q (q (w 0x4c4671c3570709 0x339e305864a99cb 0x16dc3064ce98b6e 0x3bc097817c8c1b) (w 0x2b4454c853499d7 0x192c46088bf160a 0x33be390838499db 0x1ff45828aa70a6a)) (q (w 0x33c609b817d0ffe 0x339a679c77f0f45 0x4dc0c04ce78b76 0x107430c87b299eb) (w 0x44c091844299ef 0x18dc31a88f699f3 0x33f607587d699f7 0xe1a67fc71d0705)))) (q (q (q (w 0x24c0604d01851e 0x1ec2682c0a51a07 0x4ec44d4d07882e 0x92411a89269137) (w 0x342e09b83849a13 0x34363d88ad10ff9 0x22fc4308ad11585 0x170c3284ac39196)) (q (w 0x1b1c3c68a829a1f 0x218c1f54d118d82 0x345620884409a27 0x132c68bc03d08d5) (w 0x4840f4854b1a33 0x1b1c3c54d1b8eae 0x347e3bb878e9a3b 0x2ac45ee43e187c2))) (q (q (w 0x348e2fa88f69a43 0x34960af81651479 0x1eba654c1691951 0x14ca693c3070612) (w 0x60a694c449088a 0x11ec00c4d2b81d2 0xc1467f8d269a5b 0x10bc0c94305860e)) (q (w 0x33fe3608d1c860f 0x347603780fd0305 0x14d429d845d1451 0x201c4824d279a52) (w 0x34c627d88849a5f 0x1efc5104d3389fe 0x3bc07585d89a6b 0x221442387d11166))))) (q (q (q (q (w 0x22ce3df8a3e81d7 0x34de1be873b0f45 0x34e636386c30f59 0x34da69dc77b0f61) (w 0x148c2a54d378ea2 0x193c26d87ac9a7b 0x19e44774d3f8c2a 0x10c22646798f0e)) (q (w 0x350603d81828f0f 0x192a035c06b109d 0x64464484f8c32 0xe1a6a1c013003a) (w 0x20140be4d458566 0x352643f89029a8f 0x1ec26a5c235036d 0x9743c34d4d8822))) (q (q (w 0x353e096856c8f0f 0x1b5a6a8c1670725 0x18543d84d5391ca 0x355e3bd87ae9aab) (w 0x25a26acc137070d 0x18026adc9970bee 0x312300c549098e 0x13da6aec0ab0a12)) (q (w 0x2ac28486f708f2 0x17dc4a144f78c6e 0x12cc54b4d5f924a 0x23741ea4d61895e) (w 0x23ac36b4d639092 0x24c37083009acb 0x1be415286a09acf 0x4c00c88d09ad3)))) (q (q (q (w 0x2e3a6b5ca5b003a 0x1aec5394b8f87b6 0x1ec26b7c6bd1adb 0x179447b4d719242) (w 0x1dfc3d34d738bf2 0x349467d856c9aeb 0xd2c11e84409aef 0x35ee20d88429af3)) (q (w 0x15a26bec6ed0f59 0xb826bfc1811552 0x1dfc352869f0642 0x1e943d186e10e6e) (w 0x360e37b88f69b03 0x2aba6bfc1371afd 0x361e2b48d859766 0x151c2a484c708d5))) (q (q (w 0x362e3bf87a09b13 0x19ee5828ab10cf5 0x2bfa6c6c6f90d4d 0x1dcc5f84d8f8ee2) (w 0x11aa6c9c6191b23 0x182c4244d958026 0x182c4424d978c2a 0x15e42a34d998c2a)) (q (w 0x20140bc4d9b8a46 0x170c3254d9d90be 0xd0419a82e09b3f 0x368e6cc86489b43) (w 0x193a604cc090f1d 0x1a926d2c1831516 0x28826d3c5750e7a 0xeb46b74da98b86)))))) (q (q (q (q (q (w 0x44e089844e9adf 0xaaa6d5c1a103bd 0x36b6352869f0642 0x1eb26d7c52b08a1) (w 0x3126d8c64b15e6 0x36d619b8db38152 0xdf26dbc0a50181 0x295a143c2870e82)) (q (w 0x4dc4cc4db98d5e 0x36f66948a229b77 0x12426dfc4c908d5 0x117454b4dc188de) (w 0x2a5e5588b050da6 0x1f5c44d8299070d 0x3126e1c843107e 0x23da6e2c0c70062))) (q (q (w 0x185c3274dc78982 0x37265968d288c2f 0x117e22f80fd0a75 0x17fe30284a10bfd) (w 0x8ac302c5030c9d 0x31c018809e9b97 0xc8c0594031818a 0x1e7a6e6c211041e)) (q (w 0x17a42a24dcf8f7a 0x374e36c879e9ba3 0x1a226eac3cf0369 0x1b6c38c4dd78db6) (w 0x376e0ad856e9bb3 0x321630c87731909 0x194190869d0559 0x3776054820c8d3b)))) (q (q (q (w 0x377e2b784eb0905 0x279a6f0c6b113d5 0x9f43434de38c22 0xa143504de58dba) (w 0x19cc3434de78d3e 0x37ae3398c149bd3 0x58c45e4ded8da2 0x148c2b84def82ba)) (q (w 0x43e08788bc9be3 0x1572516c4591459 0x2f4c3254df388e6 0x1d643398de697a7) (w 0x4cc09e87d89beb 0x37de442849b126a 0x2d2a6fcc8291109 0x17a43d24b4b8aee))) (q (q (w 0x43e08e810e9bf7 0x80e101820503c1 0x37f63b98ae10f5d 0x37fe2ca859b0a69) (w 0x380612b82590705 0x24ca701c13f0ab5 0x14442488e0580ee 0x381e222844709f2)) (q (w 0x8641258e050301 0x38263e486689c0b 0x1d9a702ce071c0a 0x382e70188ff91fe) (w 0x14ca706c449088e 0x3fc5b04e0f965a 0x27da708c4450892 0x28ba709ce11072a))))) (q (q (q (q (w 0x99436886d90d02 0x11143df8d370f4a 0x88467a4d378896 0x67c499899300ea) (w 0x28dc4da8da10696 0x4dc3038e0499eb 0xbdc21289931522 0x38165688a37136a)) (q (w 0xdf43aa86b9145d 0x19a270ac385069a 0x4dc4c986311c0e 0x11042088e051c2a) (w 0x78c1d489df19ea 0x28ac3e4824d03d2 0xffc69b8a3f0b86 0x16d407480f912ea))) (q (q (w 0x235c43f8dbd0a6e 0x240c4308807160a 0x289c48288fd11f6 0x384c5068e0d0ece) (w 0x27dc22284490a62 0x1dcc51f4cf59c22 0x199c702c7c11a6f 0x1d9c55388fa9c27)) (q (w 0x1d0a70bc3851c2b 0x1d242a34e198ce6 0x38761a7836e9c37 0x351e1b78d4710a5) (w 0x28e270fc7731155 0x15e45158a2300f6 0x264c2b7821b0afa 0x2ddc0d580df12ea)))) (q (q (q (w 0x16b42d785b1088a 0x28ca710c75b0b52 0x1aec35a8a2f0ce6 0x388e3ad876b0e86) (w 0xf9c5158add0ccd 0x1f8c0be8aa3044e 0x112429b889d100e 0x199a712c0f7088a)) (q (w 0x1042a34e278f8e 0x38ae3a48e298a86 0x6844ba8e251446 0x15bc096816b03fe) (w 0x277c71084431c46 0xd8c1dc83b712a6 0x16bc2d88a0d06ca 0x38863ad85a90b5a))) (q (q (w 0x3884712c3ad13ed 0x28e61138a389c43 0x7e2518ca3102f9 0x18644908821083a) (w 0x170c6944821955e 0xf6c55189f69c5b 0x1d143dd87a3075a 0x16a42d88e2d147e)) (q (w 0x228458288a90fc6 0x289c22384491c06 0x38c60d089929c5f 0x3dc0be4e3392ea) (w 0x27dc4ba82271c6b 0x1eec3d18401080e 0x201c09f85a90b62 0x111c2248e031152))))))))) (q (q (q (q (q (q (q (q (w 0xd3c70f4e378e92 0x380c450844b1c73 0x38ca71dc4470892 0x277a719c223044e) (w 0x38f61d8818100f6 0x112470188a9100e 0x38cc71fc13f088e 0x38dc51f8e3b13ee)) (q (w 0x38be5138e2f1446 0x1994719c4f90921 0x38f44ef821900f6 0x16a42d684450762) (w 0x21f44548807027e 0x111c2248e03114a 0x1ec71986689c6f 0x1db471e89df0432))) (q (q (w 0x38dc22284470762 0x201c09f85a90b5a 0x380c452887d1152 0x229651584470892) (w 0x3fc51185831c35 0x14dc5114e1b81d2 0x5f410c8e270b06 0x28ac45289f71c36)) (q (w 0x22844038b051c5e 0x11242238e031152 0x16a42d685af088a 0x157a452ca27027e) (w 0x14ea70dc625158a 0x110a717c0f90b8a 0xee44a94e3781b6 0x283471088a51c83)))) (q (q (q (w 0x11242238e02914b 0x390e2e88d289c43 0x2f7c722cb5706dd 0x2e7c5134e478206) (w 0xdbc07485470af6 0x241447d87e3154a 0xd3c22484470ece 0x38de08c8e369c93)) (q (w 0x2e863b38ba111f5 0x25d47238e491445 0xd3c22483db080e 0x392645987a29c8f) (w 0x16a42d785b11c8e 0xeac4fb4e47947e 0x2d82723ce471c97 0x277a5b0c4450892))) (q (q (w 0x1a04726c3b504d6 0x1d9c36888fd11ae 0x28bc22584450f4a 0x40c4ba84071166) (w 0x1d4451189f716c2 0x28fc723874f0e9a 0x2cb47164b618b52 0x1d9c70f88fc9c8f)) (q (w 0xd3c727c44b0892 0x394e35b8a2e9ca3 0x395672889f70eaa 0x119c1b68e4d145d) (w 0x6ac4ba844307ce 0x156c0a489930342 0x241447d87e3154a 0x152c2bd8767144e))))) (q (q (q (q (w 0x391c5118e370a8e 0x39542248447069e 0x392c2d785a916c2 0x38de47d876696c3) (w 0x11247098e4d91de 0x2b547184e138896 0x23ec0818aa512ea 0x1114223876716c6)) (q (w 0x15fc2c28a271446 0x28ac127834f1c26 0x16a44528a3b16c2 0x46a5b0ca0d0b5a) (w 0x2d84725411b8b0a 0x15dc7068a2696c3 0x33e43ab85471c63 0x16a42d78cf51446))) (q (q (w 0x395e3a68e529cab 0x1f8c55183db0f46 0x112407f8537113a 0x380c5134e59888a) (w 0x25d409b8e349cb7 0x90412688071326 0x1d9c70989050432 0x38445118e31069e)) (q (w 0x16a42d68e5513ee 0x254c50688a51476 0x393c51f4e1396c2 0x25d272ac74f1c9f) (w 0xf6c203836f01ee 0x397651f88b30f46 0x1f8c4558e550ee6 0x1d9c511890511fa)))) (q (q (q (w 0x112c224834f1c22 0x254c50685a90b62 0x2d864528a3b16c2 0x1e1c2e5887906f9) (w 0x21e60d081ab12ea 0xd3443c8aaf1325 0x2b44225844911de 0x1d5c558854b0ee6)) (q (w 0x288c47e88fb19f2 0x16a42d78e470ece 0x10043a88e4890f3 0x2d844fb8879147e) (w 0x28ac50685a90b62 0x21e64528a3b1c26 0x19a2452c6d91ca5 0x28325b0c7bd0a22))) (q (q (w 0x111c5694e139ca2 0x111c5d04ad38892 0x24143b34ba18892 0x3926452879e9c8f) (w 0x6c272ac6b11465 0x1d9a11dc2470476 0x111c70d4d499a92 0x156a70dc1490892)) (q (w 0x28fa72fc449088e 0xebc3de89f71c72 0x112c22486bd13be 0x16146e48a229c73) (w 0x4c2214dc98b6a 0x398e2828e61803a 0x23f20c8c19106dd 0x13a410a47cd8f9a)))))) (q (q (q (q (q (w 0x1dcc4774e658cd6 0x39a6081836e9ccf 0x156a735c9030ecd 0x1d7c2b84e6d91fe) (w 0x39c635e89de9cdf 0xbe41414e73876a 0x39de20387a49ceb 0x1e8a73cc41d1325)) (q (w 0x13947304e7b880e 0x19b433385450982 0x39f651b824f0b0a 0x39c2731c50b1cc5) (w 0x1f343b34e7f8752 0x1d3c2fb87a68f9b 0x288c3a98dd29d03 0x1dc47264e839c22))) (q (q (w 0x9ca742c44b0892 0x2f3c3f482b31052 0xf8c05c87ab011e 0xdbc0e5864b0ca2) (w 0x206445588c70306 0x240c43088070fc6 0x1d9c599890511fa 0x16d42f48a2b044e)) (q (w 0x112c00284491d06 0x3dc33a818f0926 0x288c3a98e8512ea 0x1e14459834f1c22) (w 0x36c08f84428397 0x22ac3b88e5c9d07 0x1d9c48288fd0fc6 0x11243c281cb0bee)))) (q (q (q (w 0x288c3a9834f0896 0xd3c7298e4f1c22 0x39cc4a98e7f13ee 0x2cac1b741cb941a) (w 0x241c4544e4f81ee 0x3a163a78cd4920f 0x23ba743c7e306dd 0x3a2622584490ee2)) (q (w 0x111422380771761 0x3a2444985369763 0xd3c222844901fe 0x7a401e854a9d17) (w 0x3a2c5114e8d9d06 0x6dc11a8e8d1d1f 0x1d143d187390efe 0x254c20387bb0886))) (q (q (w 0x1b645174e8d8772 0x1e843f18b7f04d6 0x3fc29b8e8b113a 0x277c74685f71446) (w 0xd3c1dc83b712a6 0x112420383ad13ee 0x1d1443c8a0d088a 0x3a360e58a3b0f76)) (q (w 0x2362748c5070cd5 0x9ac34083710fc6 0x152246cc44b088a 0x330a749c76f0e66) (w 0x23645174e958e8a 0x1b441db89df1d2a 0x23663dd87450f42 0x236274acabf02f9))))) (q (q (q (q (w 0x27dc720834f01ee 0x6d41e783d7075a 0x21e45068e8d12ea 0x15c246cc1cb1476) (w 0x15ba746c56f09d6 0x156a74bc75b0af2 0x112422382271d2a 0x388462388a09d33)) (q (w 0x3a6451585e91446 0x4fc2da844501ee 0x88c07f8c02988f 0x17dc4c98a2b1446) (w 0x311c4ba819d0be2 0x388c7464c03888e 0x277c6018a270eb6 0x254c1d683b713ee))) (q (q (w 0x1e84266801d0772 0x1d1451b87bb0f46 0x38e07180df01ca 0x300e1b78ae9039d) (w 0x89c07b8e950abd 0xeb44a989f7027e 0x311e22484470772 0x160c7474e238c22)) (q (w 0x3a5466a8e8e9d2b 0x388c51583b912a6 0x388e3a283ad13ee 0x366a58ec57d1639) (w 0x3a2c5118e8f8be6 0xee431b8953003a 0x1cbc3a28a370ade 0x288c74589529d2b)))) (q (q (q (w 0x289c74a85790b02 0x3944ba81b31c46 0x1dfc1d689f701be 0xd3c6854e2381b6) (w 0x3a2c45588589d17 0x112c22483b912a6 0x21845654e95869e 0x264c20e8e949d33)) (q (w 0xeb44fb8e23033a 0x1dba071c0e30ee2 0x40c0c84e238eb2 0x3a3a0c8c4450892) (w 0x89c55d4e8f8e8a 0x2aee09f8449088e 0x3a563a2858319a9 0x288c7108a411141))) (q (q (w 0x111455d8a2b1d2a 0x17140c84abb81ee 0x3a3c31b801c9d2b 0x28ac74a8a231d2e) (w 0x2aec513875b163a 0x25d40d989f7069e 0xee44a984070802 0x37c07183db079e)) (q (w 0x28dc46c80db01ca 0x72c51d8879141a 0xf9c07b8c0281c7 0x15e430041b3869e) (w 0x18063a485231b36 0x33e43008e3f144d 0x172c0c781b313ee 0x25d45158227147e))))))) (q (q (q (q (q (q (w 0xee451d46019c82 0x387c45048d98396 0xeb44fb8e03069e 0x111c2a48523144e) (w 0x2aee3a4844b0892 0x1aec601c3b713bd 0x28fc55d8467145e 0x23644a984431d06)) (q (w 0x72c51d80e30c02 0x254a55dca0d10f2 0x15e47128a271c76 0x38c51f88d91576) (w 0x2aee50681cb1476 0x390409b82231041 0x2aec0ce8993031e 0x28ec43c8a0d0c02))) (q (q (w 0x28ac0718a3f0396 0x23bc1a78e248c03 0x28fc22584490ee6 0xcfc22048219126) (w 0x28ac4108e2c9577 0x28ec5068a23147e 0x180607186010396 0x22aa410ca371cc5)) (q (w 0x6cc7124cf9869e 0x8640ec85b512ea 0x1f0c0c7866b0cc6 0x76609f855e8367) (w 0x2f8a70fc57d1cb5 0x111c70f4be38eb2 0x111c0ec4e1f8892 0x107474541d98892)))) (q (q (q (w 0x289c31889931c77 0x22bc5ec886103b2 0x112c224834f0e46 0x289a71fc6070ee6) (w 0x3892720c76f0eb6 0x9343344e5b9c7e 0x11241a787229cc7 0x6ca741c7730896)) (q (w 0x3a0c71241b39042 0x179c2a24e8f97b2 0x3a3c70f81b29d2b 0x28ec43c8a0d1cb6) (w 0x18040718a3f0396 0x2bda071c8d912a6 0x289c5118e2101fe 0x1114224857d0b06))) (q (q (w 0x72e3f183708367 0x18062b580630add 0x21e60b2847b0ad9 0x17c42f681b10032) (w 0x15e430048d9802a 0x300a70fc75b0a46 0x3a0c4fb4e5b8d6a 0x3a6e40f885e9d1f)) (q (w 0x11a274ec4e50031 0xa9c60a83fb16aa 0x332c33986d912ea 0x1aec03d8a2f1472) (w 0x28dc4da83b713be 0x288c23f800d088a 0x254c2be8a2b0f06 0x1d143ad876f0b02))))) (q (q (q (q (w 0xe0471e4e9f8f6e 0x1ebc24889f70c86 0x23bc43e8e830f5a 0x22645ac880715a2) (w 0x38b403d889d1126 0x160451589530ee6 0x1dbc3768a230afa 0x1d1c3e2869f0f06)) (q (w 0x277c35d8a2f0ce6 0x111422484470542 0x28fc23f875b0896 0x5942ba48999d3e) (w 0x1eb44c986071d43 0x170c33d891b155e 0x1dba33dc7730892 0x1d6c2be8ea38f86))) (q (q (w 0x16b4102863a9d4b 0x1d6c2bc8e1f0ae2 0x81433d8a22840b 0x1bb437b8ea51456) (w 0x1a9c394873d145e 0x28fc44c86a51942 0x81623f875b1d3e 0x28ca33dc6d90d0d)) (q (w 0x38c5068e5b040a 0xeb47478a3e840b 0x111c5cf8bd90f76 0x1f1c51548998892) (w 0x8dc33348999132 0x25d42da86071326 0x390c2998bed15aa 0x3a0c5158b5917b2)))) (q (q (q (w 0x27dc5118a3f1146 0x1dbc3a587490e8a 0x111422484471132 0x1a441028a27141a) (w 0xee42c548998eb2 0x38925f6c63d15ab 0x28ac2c489530366 0x2ce451741b397da)) (q (w 0x25d435d85f7080e 0x28fc1db8c4713be 0x2f641d689f71d06 0x160c5158611173e) (w 0x289c22484470366 0x112407f85368367 0x1db40d94bed888a 0x226650682051132))) (q (q (w 0x22aa623c3790d0d 0x1b7c2354e438ee2 0x142c00c4e5b8db2 0x199c33685ad09ca) (w 0x8ec0aa82149d1f 0x1dc0c04e9f802a 0x277c1488c589d4f 0xee41db89f712a6)) (q (w 0x289c2248447075a 0x22645198a0d040a 0x22661d489f6840b 0x1dcc47e88ab069e) (w 0x1af44ef88b30ece 0x385a62cc44b0892 0x31645064e178e3a 0xb8262cc2051476)))))) (q (q (q (q (q (w 0x28dc4da8425198a 0x11ee23d8574998b 0x3aa63bf85b10369 0x15ec3a78117177d) (w 0xd3c7264bbf8a46 0x32d2726c44b0892 0x22943d0879f079e 0x1dcc51f874f177e)) (q (w 0xeac4fb8e4d0ee2 0x22943d24cb5802a 0x28fc4ba84071d57 0x34a471685b50b8a) (w 0x288c3b388fd160a 0x81451d80e3196a 0x289a65acc59141a 0x16a42a34ba19742))) (q (q (w 0x10741c24d298b5e 0x28ec65a8ba09c5b 0x88c3254ba1840a 0x27dc7288a3e996b) (w 0x1e82756c7570e9e 0x22942d485f71baa 0x1f8c3b98a3f1cba 0x39343b38771120a)) (q (w 0x229600a8ead069e 0x27da5d8cbb11265 0x254c4528dd59cfe 0x229467a8a22914b) (w 0x39444fb48a592a6 0x395623f8e549cbb 0x31645d088a501c5 0x229650682051476)))) (q (q (q (w 0x254c45480f71d0d 0x85409681551cbe 0x10ac05685ad0482 0x335c1a781b5035e) (w 0x1e8c4fb83db079e 0x17a43a787c1168a 0x28ac5068a37136a 0x547548975114a)) (q (w 0x2bdc7104ba181c6 0x3166222844901f2 0x28bc6e9c74d1ba5 0x3a7a72fc7c10d6e) (w 0x6d400c83d3015e 0x264c72f85a90bda 0x224c3038aa515a6 0x28dc223853715f2))) (q (q (w 0x5475484450892 0x2b4e4ba8c5912a6 0x254c56981031c95 0x28ac511897518b2) (w 0x81451d80e31742 0x28ea569c8a5141a 0x392257cc2051cae 0x1fcc083834f1d12)) (q (w 0x2c146de85d7116e 0x1d9c5b188fd11f6 0x124c2228009000a 0x14c40b887850932) (w 0x2b4c2f881b915f2 0x81451d88a51456 0x229451587bd141a 0x199c2648e9c800b))))) (q (q (q (q (w 0x1f04004c79f0cda 0x34a42a38dd10e72 0x288c3a78585022e 0x38c51b8247000a) (w 0x22945158ad30be2 0x147058952800b 0x81451d8449088e 0x13146964005941a)) (q (w 0x18c40b286690aea 0x1ce43bf85b1036e 0x288a0dbc0150e5e 0x1e8c4fb874f1cb2) (w 0x101c3d281b7169a 0x254c51b85f1049a 0x18c40d841b78f82 0x1c3422044938b5a))) (q (q (w 0xf3c1e986690f4a 0x1f040d881b50482 0x1d4472c89f68933 0x15dc3d185d79446) (w 0x6b46628667080a 0x1fce3e081650482 0xf3c3d1874f0bad 0x1f0424c87f3035e)) (q (w 0x126600a84931d52 0x5941e980af0429 0x17b40d881b50032 0x12642d488d90cb6) (w 0x5451b81b70926 0x81451d80e312a6 0x289c4528a2b141a 0x3a6c1c240af800a)))) (q (q (q (w 0x1ef474741b583f2 0x126666487a4836f 0x124c11d85f1036d 0x15fc00a8a370b5a) (w 0x8ee72a856c836f 0x2bc2bf8159036e 0x28ec0718005144e 0x164528a2b040a)) (q (w 0x2be23f82a11995 0x6de20e8ae1151d 0x289c0b286310475 0x8ee73989531c1a) (w 0x381a249c7090881 0x16a42d686651a92 0x196e4028e6a8baf 0x22de03b87f38302))) (q (q (w 0x86c2eb82511266 0x6c64c989750362 0x175e2da85eb1b79 0x175c33286071521) (w 0x2c14568887f1c0e 0x1d9c47e88fb1206 0x264c09b81b1049a 0x39cc4a980150476)) (q (w 0x22945158005147e 0x28341028a3b01c6 0x288c7088898800b 0x254c35e8e3113be) (w 0x28ac0028a3b1ce6 0x165068205114a 0x38e12683ff03c5 0x3a407c89f712ea)))))))) (q (q (q (q (q (q (q (w 0x36f429b8bed0b6a 0x6c651184450892 0x6c2102c3470e31 0x28340028e31165a) (w 0x1d9c71c88fc8363 0x3a24425836c8477 0xf6c343879f04ca 0xd3c59c874d0db2)) (q (w 0x175c7098a3e8baf 0x1ac451986731b92 0x254c11d86b7145e 0x27da11dca0d0362) (w 0x1af44ef823b075e 0x19b20d8c1b112a6 0x64410423b8f92 0x208629385468baf))) (q (q (w 0x398244cc77f1b41 0x1b646c548a58032 0x141451b85d691b3 0x229651b88a48baf) (w 0x2db2569c6730d15 0x1f045a24ae18c56 0x2d163a68cc295f3 0x391429b4b4d945e)) (q (w 0x8ea5b6c4450892 0x254a5d0c50b0bde 0x27dc62cce111ce6 0x2292661ce7f1446) (w 0x289a662c62b0c5e 0x2a94303862b0aae 0x1d9c3b888fb0b66 0x1422484471c9a)))) (q (q (q (w 0x17ac11d85d70a4a 0x39fc4fb824d1742 0x8ee6618a0d0362 0x149412780091cf9) (w 0x3dc2a28cd512a6 0x1e8c1ed836f01d2 0x28dc3b98a3f0e9e 0x24143f18771069e)) (q (w 0x6c470287671c9a 0x393411d89751986 0x265068e7f13ee 0x393400485e91a6d) (w 0x39fc4fb8a0d1986 0x6461f381908013 0x17bc51f81b192ea 0x24aa11dc5b50bda))) (q (q (w 0x1e7a5ccc1491732 0x13142a18ba18e72 0x19aa661c74f0982 0xd3c0c84cc9849e) (w 0x28fc4ba83b313ee 0x179c2f685ef1446 0x93c33641918b6a 0x36720c8c1910f8e)) (q (w 0xedc4ef8e8b00ea 0x25d407b841d026e 0x90412689331326 0x17b4336821904a2) (w 0x28ec3e3819112a6 0x28321d9ca0d0012 0x288a66aca3f1c7e 0x198a11dc5e70476))))) (q (q (q (q (w 0x1f1c1d9823b19aa 0x28ec0c88953069e 0x36f211dca0d0012 0x38f21d9c5b50bce) (w 0x2c141d9866d0432 0x4fc45488a1100e 0x39040c8895303b2 0x7663e386070e96)) (q (w 0xece00487c71475 0x224c5528e211c81 0x288c4ba80f90a72 0x198c2da85e70bde) (w 0x27dc3a581d90766 0x11240c889530476 0x2451d8a0d088a 0x16d42ef81b08323))) (q (q (w 0x18b473c87b48363 0x24740d886630c0e 0x1bdc4528773115a 0x28fc5fd834f0dda) (w 0x1d143a389f71446 0x1d643b7874b0e92 0x7662258449146e 0x18b411dcb991325)) (q (w 0xece3038449088e 0xecc45286330475 0x289c3038449088e 0x367211dce25198a) (w 0x3dc03a8d59026e 0x9044ba89331326 0x277c126829104a2 0x28344fb834f0432)))) (q (q (q (w 0x2451d83b712a6 0xeb40048a3b0772 0x764519823b0cd6 0x28340048a3b0322) (w 0x6460048a3b0f8e 0x7660048ea31475 0x28ec3ac86b51465 0xd3c0d8423b8012)) (q (w 0x1d242d989f71446 0x764393872b0e96 0x1450685d70476 0x7660c880091476) (w 0x76451f87b915f5 0x175a11dc0091476 0x175a29cc0050b66 0x1cbc39985390bba))) (q (q (w 0x6440ec8a3f0476 0x264c20e8e1a83b3 0x139451388a50c5a 0x64450681d9198a) (w 0xec41d989f683b3 0xece6628a270477 0x16cc51181b1147d 0x1c9c39587490e8a)) (q (w 0xec44fb834f0ede 0x2451d83b3000a 0x1f1c0ec89df141a 0x6442eb80091476) (w 0xece3b98c928363 0x28fc511897513ee 0x17742ed85df0762 0x64400285d70b66)))))) (q (q (q (q (q (w 0x1ccc39781d913be 0x160048a3b0362 0x14272823b1149 0x277c0d8875b144e) (w 0x2451d8a0d03b2 0x160c8850b0322 0x22845828bed1c49 0x289c22384491c06)) (q (w 0x16244a98a0d0afa 0x28ec00285831446 0x2bd43d940058012 0x64604a80c88013) (w 0x6cc3b741b18a1e 0x28cc51787590e8e 0xedc4ef86b50d76 0x6ce506854f0f8a))) (q (q (w 0x28fa0ecc2b902fd 0x3a0c3b886bb169a 0x224c5ac83db11de 0xd3c07f8bed16da) (w 0x288c712844b0892 0x28340d98a270f06 0x300c3e283b912a6 0x6cc67a8a3a8367)) (q (w 0x6cc3558a3a8477 0x14e627b8bb08763 0x1b6446c8da10e31 0x14e451983b1145e) (w 0x192c27c86191326 0x22944ba82270ca2 0x16d42f985e10bee 0x289c3a78a37136a)))) (q (q (q (w 0x1d9c48188c71c1a 0x14515823b1446 0x3aac50681b31476 0x1c42002c1b31476) (w 0x393a11dc71909ce 0x101c4fb8975069e 0x22cc00283db0802 0x6cc51d8a0d147e)) (q (w 0xec611a81e2800b 0x143b98e4d1ba9 0x1650681b31476 0x14e60d98e531475) (w 0x1a222c4c6730d09 0x1bec38845d784ca 0x2d1466b83350e97 0x26d41a78e891166))) (q (q (w 0x23ec36c8785146e 0x28340d98a3b0ece 0x229400289531c96 0x229629c85f30bc2) (w 0x28340d98e511475 0x254a452c8a5147e 0x27dc002c0050756 0x184c32548a5914a)) (q (w 0x24ce241856a915b 0x16d44528e0f1445 0x6cc51d84450892 0x25d615586a0914b) (w 0x28fc50680051cb9 0x1e7a4c9c1b31476 0x27dc1a78e891166 0x28ec3b388fb000a))))) (q (q (q (q (w 0x1e144528a0d0366 0x264c29c86d90e9a 0x6ce294856e800b 0xe9c51d83a31ce1) (w 0x14e63a68b08874f 0xe4a452c7bd1671 0x1d3c2a148b38ec6 0xbdc14149938bd2)) (q (w 0x14b40d280e6936b 0xe9e1d380048a5b 0x2332506cac9070d 0x293400c8013003a) (w 0x15bc23f8dae9457 0xce251fc75f0ada 0xcc43884339865a 0x2c263d283fb0df2))) (q (q (w 0x1a6a5a6c5171cd9 0x2db635086a30ebe 0x2e6625e85950935 0x2d0a3edc7610fb5) (w 0x2bf25d8c4150836 0x1dcc55b4afd8b06 0x10c1414bfb8b86 0x1a1c60a82f51807)) (q (w 0x1b6459c879f0e6e 0x19cc4804c938f6e 0x170c3b98db0998b 0x101c3df87a499ab) (w 0xb841fd8d7499eb 0x3cc08287d89a53 0x34de2e18c3e9a5b 0x4c00c801d11cd)))) (q (q (q (w 0x14a45704d4992c6 0x2b241c24ae18bba 0x35d65528aa7027e 0x38d26c5c3cd05c1) (w 0x1f645cc4d9d8436 0x1e3c1b7878d0056 0xf9c5c54b9986da 0xf943c74b8b8ee6)) (q (w 0x11e427985749b5f 0x34041394dbd8166 0x20fc3eb88290296 0x1442ad4dc99086) (w 0x23ec4308aa5070e 0x2a7a6e8c14b120a 0x60a54fc07b08e6 0x5f2697c7671a5e))) (q (q (w 0xa94659465b8cb6 0x375635e89a69967 0x37a258fcb1f0ab1 0x381e13c8e058db2) (w 0x4c00c801d10e1 0x382e6ea89d290e3 0x1562707c13f070d 0x9f45e64bb99772)) (q (w 0x384670a838684fb 0x3802709c76713a5 0x211c4414e1b8822 0x38961d489a69c43) (w 0x11a2718cbb30f5d 0x18dc4384e358992 0x380a71cc9cd0c6a 0x145c4554e3d9142))))))) (q (q (q (q (q (q (w 0x383a71fc25b04b2 0x1eb2720c25904ae 0x2b32724c7730c22 0x1af47124e4b8b86) (w 0x3632712c3ad13a6 0x1dcc71f4d8d853a 0x2db271fc76711fa 0x60a726c6a309c6)) (q (w 0x14644554e4f844a 0x394e276869a9ca3 0xed47054e558d42 0x21c272cc3b91caf) (w 0x39764e685f50bc6 0x274a480ce551201 0xe847054e5f8d7a 0xedc7094e0b873a))) (q (q (w 0x109472e8ca29cc3 0x37d44c489290dee 0x2bf44e082230456 0x8643ac87c50882) (w 0x27144e989c90656 0x1af435a82b50302 0x39844d3807b0d76 0x9544e6825304ae)) (q (w 0x25ac41b880511f6 0xf6c42e885f154e 0xdb41c380e901ee 0x382c4d7813f06e2) (w 0x96412b8e591292 0x26e471289ab04aa 0x88c456492996a6 0x23f41d08e12915b)))) (q (q (q (w 0x383c4d74e0b9252 0x216412c82571c16 0x39644a449299252 0x26ba494c9291c17) (w 0x32144b54e0f870e 0x8e412289c11312 0x321671289ab049e 0xee44e98e3f1251)) (q (w 0x30cc5818e409c7f 0x2c0e71289ab04aa 0x38944d5884b11c1 0x145c12d82591cce) (w 0x24a64948e3f1292 0x26ac71fcb2b11c1 0x16d43ef4e5d9c4a 0x397472b89488fbf))) (q (q (w 0x9645984e5793a6 0x2cc671289ab04aa 0x397635c8b451389 0x395a730c6110c8d) (w 0xee44a44e678742 0x395c73389af1606 0x395e2f887a29607 0x3dc64985f712d5)) (q (w 0x1ec35d817f138a 0x390409f885f100a 0xedc4d78949134e 0x38944d583a10772) (w 0x275c58189b90e9e 0x14fc6f54e679252 0x39c639c854a9cdb 0x11044d388991cb9))))) (q (q (q (q (w 0x1f8c1b683db076a 0x27341298767120a 0x104471289ab04aa 0x5244c482391c02) (w 0x275c12c8257070e 0x226673389d31252 0x397649487bf13ad 0x2262739c32f1939)) (q (w 0x274c70a89491cba 0xe7c4a448999cce 0x19b244cc899135e 0x2cac1b64e1589ca) (w 0x39e63bc88aa9cbb 0x39f612d82590a3a 0x2a822ecc4b10bb1 0xbfc214854b1576))) (q (q (w 0x1e940cf89af0e72 0x7a40f18e410f46 0x24144b58861080e 0x2cc43b380e901ee) (w 0x26ac3a789cd04a6 0x399c4e988991c4a 0x2c0c4dc85e90f82 0x2aee120892913ae)) (q (w 0x26bc35e839d134d 0x22644258aa71c82 0x152a73fce6713a6 0x2d540f487391a2e) (w 0xf6c4b587a31672 0xdc41b680e901ee 0x1d3c12a82591cfe 0x1f0444c8e251356)))) (q (q (q (w 0x275c58189b90bd2 0x2c846ce4e7f9252 0x39fc126896b01ee 0x96455d89890272) (w 0x226471289ab04aa 0x21a42108a989577 0x88c0b988630ab2 0x39041b6864b07de)) (q (w 0x1f8c5528ad1118e 0x241447d890310c2 0x1844598876701ee 0x95412c8abb1382) (w 0x24a416682c9058a 0x274c44c8e251356 0x10845bd4e7f9cce 0x1764327822302e6))) (q (q (w 0x218c4338869111e 0xb3416482c507de 0x3dc3088b031252 0x39041b68e251356) (w 0x39f45528ad1118e 0x23ec48188610fc6 0x2cc43b3890511fa 0x38944d5825504b2)) (q (w 0x39fc73389d31132 0xb263b08cb2858b 0xb161628abb1381 0xb363a386bb1389) (w 0x1be46578e1b0881 0xcac4e4896b1bea 0xad435a8219044e 0x1aec03d89c50306)))))) (q (q (q (q (w 0x94c12b857d1382 0x1f1416289bd139a 0x2a9c07f83b7134e 0x201442888371096) (w 0xe844d78c3310a6 0x26ac1dc894904aa 0xb343b745d99c4a 0xb144de875b0bb2)) (q (w 0xb361db89a70f8a 0x1f1416687831371 0x1f82166c2c5137a 0x273443845d98b86) (w 0x21c61668e1290a3 0x95c096815b1c1d 0x226616289bd04b2 0x1c4438c84e70dfd))) (q (q (w 0x2aee1668e5e9253 0x1102581c04308d1 0x10441ed832b048a 0x17dc71f89b89967) (w 0x38944d582cd13a6 0x1bec26088509c1f 0xa0c19887110e32 0xfec34386850086)) (q (w 0x2ce439b877d081a 0x273412986d91ba6 0x3972129c74d1c4a 0x274c12a825907b6) (w 0x214671289ab059a 0x39644a48e0f04a5 0x152c22a868084a7 0x26e446b85230e9e)))) (q (q (q (w 0x1d9c07480ff11fa 0x26f412d82551662 0x26ac16689d3058a 0x21443d286d11c4a) (w 0x25247078253138a 0x142c38c42539cb2 0x3dc59846818dbe 0x39644a4825312d6)) (q (w 0x38944d582cd13a6 0x12662f6849884a7 0x7260e481c30c95 0x275a428c40716a9) (w 0x32cc700425384a6 0xe7c4d389af056a 0x15fc0c68069076a 0x26f412a82571132))) (q (q (w 0xf9c4b5824d058a 0x226671289ab04a6 0x15143a9850b1a2d 0x15dc2a3866d03d2) (w 0x252447089b90bd6 0xb144de824d1132 0xdb41f3896b07b6 0x26ac129825904aa)) (w 0x8999c4a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,4058720597062372016160),(5,14794586003383372529668),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(24,515044718053547161499015979150),(53,10330424401798990340103),(75,66497856833787026402869381),(81,3189150858733221330172583010611119795462086660),(87,1040457422433755271),(107,129660319644891343849947155),(113,8302025724603659403412),(117,1382790497486574173689316830798016512346079236),(135,6678478045741919027240),(137,64382642513860942950875268),(141,8302025742199402438809),(167,1744450650320982405170890815881220),(183,963870386419851397),(189,227806659927586938473215590408),(200,62871706577752443885592712),(201,71938096822548198350643345),(216,7563957791726800871560),(217,9076798003793396162710),(218,232751467765222564116929134614),(219,563016480183476255),(228,12986944728736519659541),(229,1950087779065298964),(234,837758051981418645),(236,1535741218305245192),(253,1108012517093335079),(257,67405731727066671241920652),(258,140753327751337),(270,1697925787183448124),(285,140753327743152),(297,17180885027),(313,10773348923201055662084),(314,6863004042621361627236),(318,1139536614974202029),(321,810742502202318980),(322,1121523314164293729),(323,604183655728356383366185123981),(324,1026919682631049348),(333,10847144907794660253702),(341,819750800968704134),(342,1035923583082487942),(343,1035927981531652230),(348,2793753),(354,712739),(356,1071983720276615343),(358,2039843),(359,14794766160564486242338),(377,5192923329947815094563755007525026),(386,1720545485649223727),(387,71937838568131166416920721),(390,1396146124410445839),(392,67101249760377172994998414),(395,126941269622481847775969294),(412,1053944579265732770),(415,1053944579265675409),(433,100067639189659),(437,1866130252360779871084523250941964),(442,1265562078530912276),(453,12544222866021097775172),(460,84116263829544),(461,1855536378965319712),(467,1253443),(472,8117414156583860125844),(473,68725181423645),(485,1270082716897075218),(490,1639370194458083372),(496,1711436584052023325),(504,1053946228801650850),(508,9335106447525834768546),(509,9335106447525364908189),(510,116559507660884),(519,1135011022027219100),(530,1053947327709200543),(545,80273342496835),(550,887298196832829572),(551,896305396087570564),(552,950348591616016516),(553,124804368744580),(559,12544240884268098854917),(564,116561924366468),(565,125358017388676),(566,125358554259588),(571,12027736550504854511622),(573,74357129229057803783684231),(576,77380440041887594685456518),(577,126457663250566),(585,9445809440961949302944),(588,77380587521266241387331744),(589,15053020595190753755202),(591,923326993851793540),(593,932334193106534532),(596,986377388634980484),(597,119860593524899),(635,1040449725315408017),(656,14351972260597132320786),(662,8080475631340185878675),(663,981902380739747986),(668,139103590695108),(674,990910679573102740),(678,1396149973036736534),(689,14351864145614343290884),(692,1396146123605008409),(694,999917878962077846),(697,11363464594523139842073),(708,1099008066954502340),(716,12986944727088527310875),(719,1878030185027371028),(720,126941712488478997090025498),(747,129757741613093),(748,4612122914324513988628),(767,1135030266232471708),(768,9076798002144061571207),(770,1585320401456857105),(774,12986944727088862855199),(779,12986944721041146249247),(785,122407650373614628820762655),(806,57429843203460139597349006),(813,544953148775776276),(824,1751956336851836994),(827,1711436585126035516),(828,1022576255403432186992226877477),(829,1139544861513105572),(832,1153060607928934576),(836,129757741613220),(839,3456759802112509794809503356636015011421011972),(845,117661570228358),(846,131404995559591),(871,138555311210682),(875,1648378493358686254),(885,1135037413527748780),(890,1139536614974398628),(895,131407076245678),(913,1927607717301207090),(933,1153051260871901359),(961,140754200223957),(963,108312969494662),(968,1139547610896007344),(978,1153060608667254972),(980,12618009843414641926169),(997,138553766936617),(998,68727597662268),(999,14499438098204019703812),(1000,14647012050793696116740),(1001,11364045576467592421401),(1002,124824616366432827151122451),(1003,14942159955973048942596),(1004,15089733908562725355524),(1005,75566866777478066511241399),(1006,15385147558008749203476),(1007,1531345382561980498),(1008,4612100396326377136148),(1009,3547445),(1010,1860016886029533206),(1013,14352044302795457003554),(1014,14499618255385133416482),(1016,3252501),(1017,544953148775776264),(1019,3252503),(1021,3350807),(1024,3449113),(1026,3514649),(1027,3547417),(1028,3219739),(1031,3318043),(1033,3416349),(1035,3514653),(1036,3547421),(1037,3383583),(1039,3514655),(1040,9003002018649833898131),(1041,3318049),(1043,3219749),(1044,3252517),(1046,3186983),(1048,3252519),(1050,3350823),(1051,3481897),(1052,3547433),(1053,128452426897000134244352014),(1054,14352044320389790793794),(1055,14610298719827390726178),(1056,14499618272979467206722),(1057,14905446625006743552034),(1058,15089914065743839068194),(1059,14794766178158820032578),(1060,14942340130748496445506),(1062,29319919505397767626555414),(1063,1585320401322639391),(1064,140754468577437),(1066,419245489656327939787882393942537349005318),(1067,136903425425448),(1069,3449143),(1072,3547447),(1076,3187007),(1079,3350847),(1080,3080227),(1081,1769970735361318978),(1084,8191327264457945768071),(1085,3449161),(1086,3481929),(1087,3514697),(1088,14647120165776485146642),(1089,14757800630218742456338),(1090,14610298737421724516418),(1091,126035018123768025208995866),(1092,129661795582611912733114394),(1093,1787985133870800962),(1094,1837524729771876418),(1095,3318109),(1096,1819510331262394434),(1098,12544222866021097381908),(1099,977398781111894113),(1100,767615922566671633733722996771),(1101,119988322814686348131360772),(1103,616568192026378310131313221654),(1105,37782695435645196773670965),(1106,1139536614907412668),(1107,9076811516241478590614),(1109,1878068121400131634),(1110,12986944727638752878617),(1111,1945622115810689074),(1113,7932955736241568268438),(1114,3318111),(1115,544953148775776273),(1117,80273342496875),(1118,756685010740740136),(1123,3514721),(1124,1026900988382969956),(1126,954843394345042004),(1127,1134987379439861884),(1128,963850593599782998),(1129,819735405523927094),(1130,1035908187637710950),(1132,9445872510600803221691),(1136,1387155418031349785),(1139,684627416702812184),(1142,1008886589873487968),(1143,1860053722890649650),(1144,810728206269186100),(1145,657604719426961424),(1146,9445872497405992829141),(1147,1117012568181407864),(1148,1040455772025577638),(1151,2809977),(1152,609136323133382032338839715974),(1155,1544768760739938326),(1156,1724912745834758166),(1158,84930433299070833855250452),(1159,562997785868541983),(1163,3137877),(1164,1153052361860325581),(1172,1153051262415405230),(1173,1396163716932083743),(1177,609136020754362200886062203014),(1178,983027757818548724375484547076),(1194,125354929758238),(1210,609138438938087841323099160710),(1211,125356540370998),(1225,9335065929974743187652),(1226,711649014467035166),(1241,125358553636948),(1242,810740302977540228),(1243,9445746397716005191887),(1255,125356406153268),(1256,138553766936697),(1264,26296424243129542303277076),(1276,3468379745758382317590),(1286,103374594981762691779313686),(1287,9076870067985174683817),(1298,9445872506201682968733),(1300,2150145892881844370974053398265860),(1301,981901280825409620),(1302,12544240884268098887705),(1304,27808430103891370167156756),(1306,27808430103891370167140360),(1308,3579051193653321211912),(1310,1116972980930379896),(1311,69823657410009289765077124),(1312,15384967400829514850324),(1346,2810165),(1348,1540287703718486098),(1349,2892057),(1350,29319919527889374464344072),(1351,210015110283326),(1352,1720443783440949279),(1353,1540282755446382614),(1354,6383316631413488566420),(1355,15385147562958699274317),(1356,210013029818430),(1357,1265563178176659478),(1358,28412966809682178847457288),(1359,3800466176179530096665),(1360,108313439240333),(1361,11363577188362450542617),(1362,3383639),(1363,3383607),(1364,2547993),(1365,18740379584583234373206036),(1366,25691961310803128658108438),(1367,1720443783642275871),(1368,3416445),(1369,1589839396126556220),(1370,37783433354953239219109968),(1371,37783433354953239219109920),(1372,130857387319462),(1373,335907),(1374,210013231210558),(1375,2810137),(1376,28412966863725374375903249),(1377,1589822349669490710),(1378,1544786353395785750),(1379,8302039248048467902494),(1380,1540282755446104086),(1381,11437373172956055117855),(1382,1531274456680013844),(1383,138555176222760),(1384,3383679),(1385,1099005318040944804),(1386,1121519467081941204),(1387,981885336094474395),(1388,1067452076055625780),(1389,1067469668241670228),(1390,141303955292256),(1391,9445872512251077689564),(1392,1139534415481462938),(1393,102767107193236858792738836),(1394,3800443658184345960468),(1395,1116981226327769118),(1396,2531613),(1397,274854729019115366590001463342),(1398,10268639272),(1399,88520954478622),(1400,7674624745369370738828),(1401,3137889),(1402,1724931989905735712),(1403,1544781406935744532),(1404,9335178535359395627189),(1405,1153060609539883224),(1406,1153058410315129045),(1407,227057339187262),(1408,3449141),(1409,116561924366501),(1410,3416405),(1411,2892117),(1412,5192923327529963504891684208263325),(1413,3448953),(1414,10268098600),(1415,3624206360),(1416,83570937102360),(1417,8053391384),(1418,210015110414430),(1419,3449173),(1420,1866192158128120523177374324523020),(1421,25692699239112873404039188),(1422,75264709082523058977366166),(1423,14094852763866106617878),(1424,1265540635704983572),(1425,2891897),(1426,16710934552),(1427,12147032088),(1428,210015110414398),(1429,2531449),(1430,2793593),(1431,85772174950428),(1432,8120459284),(1433,544965795038658580),(1434,1387138925356941332),(1435,136905640345652),(1436,1153060608197492924),(1437,139104663568468),(1438,10268082216),(1439,139104663273524),(1440,544988887534665760),(1441,2150158270771006118241827568320546),(1442,1153060609606852796),(1443,9445872513900343959613),(1444,3088693),(1445,9003024538847128756372),(1446,544983389372465174),(1447,14094708639879320035353),(1448,9335025395928627650708),(1449,3416373),(1451,2793781),(1452,3514709),(1453,810736453881167924),(1454,954851641957023828),(1455,3449209),(1456,9335065933273747423377),(1457,544983389372448788),(1458,68010047053911997807755400),(1459,8302007728899599098006),(1460,1139531116677685405),(1461,210013029646387),(1462,8781690634858308878470),(1463,77380587521269540660576461),(1464,579423947990079194407487381654),(1465,7932901679850289528979),(1466,633896030576569881606447734944),(1467,9224371956933029240979),(1468,140753461969065),(1469,14094852755069543628822),(1470,703187724824897537175839735820),(1471,11363577184513824161817),(1472,3121461),(1473,37783433305389451108917273),(1474,4612122896731656658969),(1475,75564874335441879278280861),(1476,1391681012522254396),(1477,1711436584387518493),(1478,9224227824150620070042),(1479,208919893876828),(1480,208915598770236),(1481,1121512861085368344),(1482,1008928926440472731),(1483,554661822473859659052858130574),(1484,284377893859581741964303672503540174658025827975970822),(1485,74357940935341591244529842),(1486,4612122896731656716317),(1487,1540284404713799750),(1488,9445872510601273245907),(1489,1387154318989631508),(1490,11342381080),(1491,136905708437720),(1492,136905574113496),(1493,136904701575381),(1494,3449175),(1495,3137879),(1496,2150158270771006118244576951369762),(1497,3137847),(1498,4501428926438655279142),(1499,10330361346455935041553),(1500,28412966863738020437475350),(1501,684626310949175305),(1502,968373436358566035),(1503,1139528917520195737),(1504,37783433305410893599178784),(1505,1387141674270367780),(1506,1711471770639220844),(1507,9076897086833086128283),(1508,27808430157955459302195208),(1509,1116994974048518160),(1510,1139536614974136484),(1511,1396149973036736550),(1512,711652310518587416),(1513,4501442454832206561312),(1514,74357940935341591244529847),(1515,4612122918174146879519),(1516,3514711),(1517,2810167),(1518,208915598770268),(1519,12544222866021097578525),(1520,633900564823282797148320202904),(1521,1153058409308528856),(1522,1153025970023956541),(1523,77379554463065167451390111),(1524,4612122897831168360479),(1525,125354526449688),(1526,1531270607046877209),(1527,138555176222774),(1528,37783433305411993916112928),(1529,75566055071195379098968221),(1530,1544788004811014176),(1531,1031448573777313925),(1532,1400671166997774358),(1533,4612172460519766794272),(1534,100067437764742),(1535,117661570228391),(1536,28412966809694825110355993),(1537,887308094182588581),(1538,66499000599473590939918484),(1539,1950076232515354632),(1540,309521885453314458048673251336),(1541,1531279404817883156),(1542,1531279404817883218),(1543,810733700538114069),(1544,12581242475300793319484),(1545,4949474988139360190908788021829652),(1546,1121526064957112516),(1547,125356405588009),(1548,102770058275970783453151252),(1549,6715326459403781218327),(1550,1153024870445277344),(1551,125356406538292),(1552,77380550686334786272100524),(1553,113260906021007),(1554,1540314091997552710),(1555,67102393593621030745907350),(1556,1540284404713824326),(1557,14020088513049064480837),(1558,1531305793096949828),(1559,70730683680981960566825122),(1560,66497856896837421320347788),(1561,11363577185613537116185),(1562,1711498158918287452),(1563,12986944728738130296861),(1564,2535603290470436149120139872378900),(1565,114860497212369227316109332),(1566,1711436584052219964),(1567,15385147558010427047996),(1568,2531609),(1569,3136194219649335025689),(1570,3579051186508106293273),(1571,9003074083391570157749),(1572,756683904920002569),(1573,92368640614409),(1574,415995608905956769868378538009),(1575,12986944728738600034329),(1576,29319845686869884097691656),(1577,1540287703248265241),(1578,26297162157928486757777430),(1579,139104933036248),(1580,66526158282805),(1581,15975263202941212065817),(1582,27808430166941764950343700),(1583,9445872472663491076253),(1584,1261025489527668741),(1585,1396146124611698710),(1586,77380587570812985120686244),(1587,1540278906014556182),(1588,1261030437799796758),(1589,138549740404837),(1590,10330415389651463372805),(1591,125358553333801),(1592,66497856775239681491239059),(1593,62870636653085369849487502),(1594,114859316620739711664037908),(1595,8449599696438547349637),(1596,125354794885148),(1597,9003002017000365522965),(1598,125358687567913),(1599,963862685744357416),(1600,64383048328718116948459667),(1601,1396198901304148006),(1602,88520954716195),(1603,125358554021972),(1604,1153058410315030681),(1605,1400652473018236948),(1606,9003042556543501901988),(1607,1099004218328064164),(1608,9002984003701568995476),(1609,76473745668178220582076584),(1610,140753461944496),(1611,69823731201487537983512728),(1612,274853821881965740856030101538),(1613,12544348967910376710169),(1614,62870636662092569238446216),(1615,12544348966810663952413),(1616,1121523316177813670),(1617,66497856833787026402869393),(1618,74357239914028594649227462),(1619,9076811514592278274246),(1620,9150553435095270719608),(1621,8302025728451950051468),(1622,3468402264857574031380),(1623,1053946228331790493),(1624,819743646491574288),(1626,12986944728738600050713),(1627,1720443782971187231),(1628,9445746394417134690464),(1629,77379554476576516559077533),(1630,74959230550250231008239671),(1631,1108012517094375535),(1632,66497856896837421320347796),(1633,77380587498748243787522253),(1634,1040457421293019305),(1635,9003042556540749947013),(1636,9445746397715736690841),(1637,1040457422433992870),(1638,67102393539577835217404049),(1639,1153052361591742640),(1640,9445872512251077689532),(1641,1153052360450637933),(1642,4612181467719021535264),(1643,1139539361270186146),(1644,1108016365720871110),(1645,9261364533069014925476),(1646,93694038664124370534998037),(1647,1135032458745126981),(1648,1720443782971244575),(1649,1396149973036482579),(1650,1396149973036507155),(1651,1585320401255530525),(1652,1585320401255964704),(1653,10330559504839942021139),(1654,29319919527918514005606420),(1655,1396161518378606614),(1656,227806659189820762165157765140),(1657,9445872510600199241915),(1658,139104060407965),(1659,1720435537305067551),(1660,15385134050509878386741),(1661,9150589481488032718968),(1662,1002751380351690879196421210116),(1663,208915598762076),(1664,11437229051169969717255),(1665,53199119357155448965939336),(1666,435807185773826451725500874887),(1667,1720442134173540383),(1668,88521222373392),(1669,11437260579116744433689),(1670,154489571754046),(1671,12987070831176964505632),(1672,208924121587772),(1673,14314948152665208881180),(1674,1153024870512328767),(1676,15302434957),(1677,564567156693471044646867304605),(1678,10330559509787811454981),(1679,1711436584052031547),(1680,229256563884124),(1681,74961555258889419034435704),(1682,9150553421901131186296),(1683,56494340006368608041272482465790869508),(1684,5132053815798301307210009802981533),(1685,1261089811427696648),(1686,123615801299355078483943430),(1687,544953148775759880),(1688,119687567288490562035482690),(1689,14610298741270820560962),(1690,141299458998326),(1691,15385147560759206117436),(1692,25636462686),(1693,210013029646395),(1694,9003002018100078477460),(1695,14094897806459651350560),(1696,1261030437799796756),(1697,8634103167071704154212),(1698,93693780387184392930508809),(1699,18135842874288826065534996),(1700,981897982155882520),(1701,8043618174189278814354),(1702,210019539697758),(1703,999917878962077719),(1704,74356870862035935812698271),(1705,1783486482179801134),(1706,1720442134375030846),(1707,210014103388219),(1708,11437229051169768464409),(1709,9335047883681737981980),(1710,7637744768021773295756),(1711,8154420226473410658320),(1712,114860497212360430753292365),(1713,269902968788186869195566759980),(1714,1837529677708247086),(1715,76471494859125663271723153),(1716,1108012517094252719),(1717,981902380337037398),(1718,136354743648297),(1719,15302303785),(1720,237502699651134),(1721,9335169515514481582200),(1722,15237433991081979469849),(1723,614083549412826601206813065336),(1724,1153025970829254801),(1725,122105418774579839123161122),(1726,210022760923230),(1727,2029313002488157380616),(1728,42540427923887284243059351183133474978),(1729,9150661547879103561848),(1730,1400688210098970655),(1731,4612122897830362996761),(1732,73752887684684622807072900),(1733,8633936517940425097378),(1734,1108012515215138985),(1735,227065996230718),(1736,4612122919274463854624),(1737,4612122918172804513823),(1738,8634103167071704154309),(1739,14942340134597927993410),(1740,14610298741271156064322),(1741,9187577547977144311956),(1742,10330415389101976133654),(1743,12987070831177568526368),(1744,128655344148642),(1745,8032705744873831698109764559454240),(1746,29319919473846178935898120),(1747,74357461301979076122427542),(1748,9297978721614351212598),(1749,66195625320336024197562508),(1750,74357461319984127709347974),(1751,14020088513049064284205),(1752,4501501003276764282912),(1753,62870636662092569238446220),(1754,7674633752569565028492),(1755,53198639737299335484866695),(1756,1035945568818085929),(1757,7895918079571503816727),(1758,4990044755783971990484111563284614),(1759,130307430326404),(1760,1477290084553752584),(1761,28317776302989068642130713059196548773031746617348),(1762,7674638256168252850309),(1763,9150566960191495512184),(1764,231979223440663917566649080893901694027242964015792132),(1765,1585320401456799761),(1766,549707643026093256057979797638),(1767,9335178535360133865692),(1768,13909236889828251287559),(1769,1153060609606852828),(1770,11275280419),(1771,125907840303268),(1772,1153047412648550576),(1773,74357129233564152391721113),(1774,57430433512784046031290513),(1775,609136020532996765652402487430),(1776,126455112474664),(1777,1008898681883779112),(1778,1099004218327867565),(1779,9187586565073077551201),(1780,1099008066954502308),(1781,1121526065091354820),(1782,1121523316177797229),(1783,6752265023136403062824),(1784,9076770979996407218326),(1785,1540287703718486038),(1786,1121527164602982497),(1787,465523892125557326400555437714272176775172),(1788,10810269458237556883522),(1789,9445872506202488479932),(1790,68727597809726),(1791,1531276106215890964),(1792,170428463505443),(1793,12617964804669589348377),(1794,1139544861647347876),(1795,9335151506615073939625),(1796,1013431976714698912),(1797,286744),(1798,544983388164382745),(1800,544965794837348374),(1802,77379554494593114159308960),(1803,554009278781251606),(1804,75566940623003906559590578),(1806,1387141674270367764),(1807,1121518367436087431),(1808,2150158273189152981948456065581074),(1809,1153058410180960472),(1810,1482787),(1811,9187491980684071469216),(1812,9003002018649834406021),(1813,9187469459386929922181),(1814,1396146124410314774),(1815,12544222866020157857817),(1816,170982246301758),(1817,1477295581440802824),(1818,130306356584580),(1819,3375225),(1820,1004420928095117347),(1821,1396146124611641369),(1822,15348082927578602987545),(1825,1878139039900123186),(1826,1535760461839351828),(1827,3539065),(1828,1720443784515035223),(1829,12544348973408069525524),(1830,8781690634858510205062),(1831,10330307299411780313096),(1832,15385134050510482612274),(1833,131406002446470),(1834,74357461319992924943204486),(1835,77380587633871626576560285),(1837,139104127328388),(1840,1585320401323090000),(1841,9445746397716005126301),(1842,5192853998655858964055549866664086),(1844,11363577188362316300317),(1845,3506297),(1846,75264340174670879870623957),(1847,8523368657784919343254),(1848,9261364524271848161428),(1849,62870599741582824055120008),(1850,1067452079008948356),(1851,1153060608667254941),(1852,1878054926790836274),(1853,9445872513900345000093),(1856,9335178530960543547549),(1858,9335065929974743187604),(1861,11437260579116945760281),(1862,9076770979996205965462),(1864,77379554490087314904318097),(1865,77380440032882045167894676),(1866,8302007727800557535380),(1867,9187478466036428849302),(1868,15975272215088604815391),(1872,74357129229057803179778183),(1874,136905574064343),(1875,1261025489527685137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2628954,get4 s2628954 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2628954 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7a42a287531a31 0x38044d748d78a8e 0xd1c2208411073a 0x361c1ce89ae939b) (w 0x269c4e682351312 0x25ac1ed82571576 0x270412a836d07ce 0x23f445585151132)) (q (w 0x1dcc12d8e251356 0x20e43f1825904a6 0x375212dc90510c2 0x96c4a48c85139a) (w 0xdb459883db01d2 0x21c448288610fc6 0xb344e9825504b2 0x1efc1298e251356))) (q (q (w 0x684367874284a7 0x38e212dcbc706c6 0x8440ef81e3099e 0x1044096823504b6) (w 0x356470083871312 0x1d4c129839d135e 0x27244e2875f0ce6 0x218412b86b10d6e)) (q (w 0x148c074836d07b6 0xb144de88e11372 0x1f8c1b880f712d6 0x1af44d38871120a) (w 0x95412c82cd13a6 0x94e7058e251356 0x224212ac3a712a5 0x112c44542578896)))) (q (q (q (w 0xb16225888c84b3 0x21ca166c44b0ce1 0x1d246cd43a78896 0x20e62918e968ce3) (w 0x2142438cbed04a9 0x1d646f348518f7e 0x222e706825490e7 0x2c72446c4c31985)) (q (w 0x1d3446c48918eb6 0x23663a88af89133 0x2a5a470c5e111e9 0x1d1c64948f58b9a) (w 0x254e3af8dbc9293 0x49e093800f0255 0x4ae35187310d4d 0x2cca351c5cd1ac1))) (q (q (w 0x132c0f246a784d6 0x3d467e496b898e 0x1af46f0498984a6 0x26ae03d8bba934f) (w 0xf0441f8c9904b1 0x2a3c3d682eb0626 0x221c48f8cff0f16 0x22845ec8ab11156)) (q (w 0xd5c0a180cf1526 0x94c28b837f000a 0xc4c1e0883e819f 0x1e2c54787ad05d6) (w 0x2f64558891f19fe 0x11d40a5855b1142 0x143f787f10ac6 0x35ea3f8c25306fe))))) (q (q (q (q (w 0x1e2c54782eb0782 0x2f64558891f19fe 0x20fa4d7c2531142 0x242c69c878b05d6) (w 0x106c45588ef1236 0x26e612983810782 0x126c08381bf1111 0x2ac44558cff06ce)) (q (w 0x26e43d8891b123e 0x155c2388473058a 0x1f443eb87d9135e 0xdfc002814b027e) (w 0xf520dfc2530fe2 0xf0420d87eb11b6 0x33fc3c58a8f05d6 0x22845ec8ab1123e))) (q (q (w 0x145c06781bf1526 0x94c22b845b08b2 0x6fe16288ee819f 0x11cc0a183810fb2) (w 0x155c2ac8a8f08ea 0xdfc0028aa515a2 0x33c29a438184a6 0xe0448588930f1e)) (q (w 0x33e28b845908b6 0x106c17588451ac9 0x1e3c23884730782 0x2a3c3d68d390f16) (w 0x2a9456889130aae 0x33c299889316b2 0xdc2067c2530a2e 0xd0c38c438184e2)))) (q (q (q (w 0x13243d247f18dc2 0x2a9c5528a0c9113 0x26e62638b02935f 0x163433349bd8d0e) (w 0x5f455f8a929383 0xf041e18382938b 0x273609f817e9393 0x1e924e9ca711a85)) (q (w 0x1562204c6e10812 0x11cc2ad49d78266 0x44e0918112941b 0x48e0a18357070d) (w 0x2c142e68c2b0a65 0x1fbc0834a979562 0x29e2083c2530ac6 0x1ac453e4abb8d62))) (q (q (w 0x189420e8b7a957f 0x1adc5304af98292 0x2cc670a8666963b 0x2d5628585ef0cd1) (w 0x165e2cb859b0c8d 0x220a5ddc5771325 0x8743b348838b36 0xc8c17d8d8a843b)) (q (w 0x84418881e103c6 0xe0c026814c8623 0x1642b64bed870a 0x57c51f4c8580aa) (w 0x324e00d800f0c62 0x32ce3bc861b0f59 0x330e09c8625163d 0x187609c861d0ab1)))))) (q (q (q (q (q (w 0x2d0a67ece170f5d 0x345e129861b0c42 0x3466394873d0a95 0x12c632784b10c95) (w 0x28a62bc75b18ad 0x94c64c40a384a6 0x215612988549933 0x2a2b1c2530ac5)) (q (w 0x94c3e7400b84a6 0x28a61298a288f9f 0x1f423ecc2530fb1 0x94c3eb47d184a6) (w 0x210e12988428faf 0x20fa422c2531089 0x94c3f5483f84a6 0x1fb612987ec8fd7))) (q (q (w 0x24d2167c253059d 0x94c693493584a6 0x53e129814e9a4f 0x3aa5a1c2531685) (w 0x94c44d40eb84a6 0x350e1298dc29137 0x2ec26acc2531bed 0x94c5cc4bb184a6)) (q (w 0x34b61298d2c9733 0x1c62129c2531b91 0x44445e4d6189f2 0x25942bd8a5c9af7) (w 0x15e42c389589b0f 0x45451e4d879b0e 0x20cc14d4d8b8216 0xe8c51048338fae)))) (q (q (q (w 0x1f5c4214d9b92ce 0x370e3398a0e9b7b 0x1c4a6e4c6ff0e25 0x20aa6eac2f905de) (w 0x2712415c2730fae 0x644764de1827e 0x379e533801d0026 0x11026fbc7d90935)) (q (w 0x38c45e74e018492 0x382e14b86f10836 0x2222706c6d90e31 0x1df42fe4889898e) (w 0xdc22fec7a10f4a 0x1b4c5a14e0f84d6 0x385610d8c429c27 0x3fc70dc0f712f1))) (q (q (w 0x93c2bf866c9c4b 0xbfc17e81e89c63 0x30be12f8c2e85fb 0x38e641e88b10ba9) (w 0x38fe51f84830ad9 0xdb41b7802b1055 0x9fe13f86889c83 0x396631084710aad)) (q (w 0x1a924e2c1391389 0x39763af82a108fe 0x31d2066c0cd020d 0x2ac45a985d10206) (w 0x31d622b8df6820f 0x397e1a7813f0709 0x399e31281390ab1 0x23f43f18b051831))))) (q (q (q (q (w 0x1af44f74c19920a 0x39fe54083471cfb 0x370a741c28b0d41 0x16434d4dc38ec2) (w 0x283e3b08a0e9d0f 0x1a7a744c46f0255 0x1b2c747c6a100ca 0x11fc7504e978d9a)) (q (w 0x1dcc30880ce9d37 0x1acc1a389ee9d3b 0x8840c14e9f9502 0x1a1c1d68c029d43) (w 0x1b2416a8747182a 0x8840c042d58d9a 0x3aa607f817e9d47 0x5fa16ac2d51d3d))) (q (q (w 0xb545384e9f900e 0x387c291893285ab 0x1abc16a4eab8eb6 0x20146ce42d593de) (w 0xb561a382d49d5b 0x19b2757c3a117f9 0x3a5c7574eb184a2 0x1d6436686cb0d42)) (q (w 0x26ba16ac2d514f2 0x296c3088a79827e 0x4ac34f828b0ebe 0x157274bc6cd0d96) (w 0x11bc6124eaf827e 0x1d843548c258726 0x3ad602084689d67 0x380a16ac2d51cfd)))) (q (q (q (w 0x1a1273fc3870e42 0x22aa75bc6871806 0x63c1084eb98a3e 0x3af60a185589d77) (w 0x25d275fc0610555 0x13646fb497588fe 0x3b062f586689bef 0xb6c53882750d0d)) (q (w 0x9d636686c905be 0xb7e36686cb141d 0x21845688b6b0705 0x380a507c90511f6) (w 0x2414430813f19de 0x2eea5b5c8fb154a 0x148c7144bbb8a46 0x9d2677c5e90e9e))) (q (q (w 0x78a13aca710eaa 0x24ca761c1e50072 0x1d4c34349338c02 0x1dd42de878a9d8b) (w 0x3b2614883829d8f 0x1c42765c84511d5 0x3b3636486cb05aa 0x9941b94ecf8f8a)) (q (w 0x242656489089da3 0x9ac1b64ed3958a 0x3b5e02f84829dab 0x226a76cc4590a6d) (w 0xf6c1b74edb80e2 0x2a0435b82749dbb 0x184475742759d9e 0x9946198a4c9d5f))))))) (q (q (q (q (q (q (w 0x1b2434286890ea6 0xb9441f4a4d8d9a 0x5d444d8b3306de 0x2a0451b86bf00e2) (w 0x29c20bac34f1d9e 0x124435b8455149a 0xe1c20d841502ea 0x39745b6828b179e)) (q (w 0x1b2c13a8a07069e 0x218427c86cd094e 0x240c43f89050fc6 0x11bc7678a810ece) (w 0x3abc52d875f12ea 0x1b3416d8e9708de 0x1b2436582d50e26 0x1d9c47d8aa506fe))) (q (q (w 0x5f20bacecf1502 0x5d455d42758262 0x39f20bacecf1502 0x2aec7678a8105be) (w 0x1f245338175143a 0xdb20bacecf1502 0x1bbc3d642d586a2 0x5d476642db8c2a)) (q (w 0x1164520417592c6 0x1fac46d42df81fe 0xd7c0ae8c80894f 0x1af454046bf8a4e) (w 0xa3c3e846c99d9e 0x4f43ec46cb907e 0xf7c3c641338266 0x172c62746cd8eee)))) (q (q (q (w 0x25d62e0865092c7 0x20ba503c89b0709 0x2a5a50ec29b0fda 0xdc2a24a378a2e) (w 0x1f042f88e76806f 0x296e08f8c76949b 0x7a2533c28b0711 0x144438a4a71807a)) (q (w 0x2aee0a587d09503 0x1fe65f6800b0ff1 0x1f425b6c45904e5 0xed44f74c4f820a) (w 0x210a0bac1750d92 0x137c58a46c985ca 0x31de310855713df 0x37f24f7c4dd13dd))) (q (q (w 0x17c44e04c818822 0x1eb273ec24d0f82 0x1ddc3c64e978ee2 0x8d4126899a8eef) (w 0x156c243817e9d9b 0x3b3e28b84878a6e 0x3b7e1f782cf10c9 0x23ba770c2a90d49)) (q (w 0x341a477c6c70d8a 0x1de424d4d078ef6 0x34ee20a8d3a9dc7 0x3b961a782670d1d) (w 0x3b92773c34b0881 0x2940334ee584d6 0x1dec1e087b080cf 0x3ba642482568ef7))))) (q (q (q (q (w 0x25ca775c47108e6 0x16f44424eed880e 0x1b643444eef8b9a 0xb561ef82d49de3) (w 0x1e2a779c4070881 0x3b446324ef58e3a 0x319636c8b3907b6 0xdca01dc03b1369)) (q (w 0x35a4dac26707c6 0x1eac0df40d78286 0x6fe1c383850522 0x338a768c7370d09) (w 0x1d342c44ce38286 0x3bde5008a0315b2 0x2dd2170c17505c1 0x5d42124b7582ea))) (q (q (w 0x30860ba8c20884b 0xfc21fdc17507f5 0x5d465743f182ea 0x2dc60ba8b70995f) (w 0xfe266bc17519ad 0x5d400943f982ea 0xbce0ba82f28027 0x6219fc175067d)) (q (w 0x5d400e401982ea 0x36060ba8d80803b 0x36826cac1751b29 0x5d419c4da182ea) (w 0x2c260ba8b088673 0xc42694c1751a51 0x5d4617431182ea 0x30be17583d482eb)))) (q (q (q (w 0x2bbc4ad8241128d 0x3bee00988f09df3 0x234a689c7eb1a25 0xc1a77ec013003a) (w 0x2d8449843078df2 0x3c0600e88ce9dff 0x4c00e801911a9 0x8f411a89249e07)) (q (w 0x37461a78dd09e0b 0x9044b44f079a5a 0x3bea766cecd12fa 0x3c2600e8efb8032) (w 0x3c2e13b86dd0d0d 0x9dc786c6dd0d11 0x4c00e88bc9e1f 0x27d407f89509e23))) (q (q (w 0x3c1e28b8f069e27 0x3c0600980191e01 0x3c564ad80ff13fd 0x253a78bc4750ab5) (w 0x3c6660789450206 0x2b4a78dc14b1e2d 0x30278ec75504f2 0x4fc7674f1f8152)) (q (w 0x3c8e09c8d9c9e43 0x2642792c19f05c1 0x10b41704f278482 0x1cb45c34f29885e) (w 0x3cb62088bce9e57 0x221a797c2f50f49 0x9bc1b648878eea 0x3c4600c8f109e63)))))) (q (q (q (q (q (w 0xb8277ec0191df9 0xc2c14d4f338846 0x3cde0918ce31e6b 0x12c409984d70935) (w 0x5cc07e864f19d2 0x2852099c4470c22 0x2a9479044d79e4e 0x23f447d8807160a)) (q (w 0x104410a4f21920a 0x3ce60ba86a09e4f 0x31d2799c4271e65 0x3f43ec4c7588b6) (w 0xb1473c4f3b81de 0x18b43198f089cf3 0x3cfe381812a9e7b 0x19a27a0c2e706d9))) (q (q (w 0xb827a1c7bd0a0a 0x27627a2cf29184e 0x3b42778c25d1de2 0x3b466e986d90e9a) (w 0x39e27a3c2e504e5 0x116c22c8c750fb2 0x3d266d084409cf3 0x327c2e883e71821)) (q (w 0x58c0ae8a3c9823 0x395672a86a482bb 0x3d2e4c280f912c9 0x231c54981330aad) (w 0x344a099c51717b2 0x170c6564f4d85d6 0x1ee472b4f4f8c22 0x3d4613b8bcc9caf)))) (q (q (q (w 0x5460a881551479 0x23da0aac6f90d41 0x2d542828f538bbe 0x23da7aac66b0cce) (w 0x23da7abc5070a1a 0x1ab453d4f598c66 0x3d763198f429eb7 0x3b3a7afc6fb0e29)) (q (w 0x2c144028f6197b2 0x34127b1c85910be 0x1ef46e94d0580fe 0x3a762e18e9c9ecb) (w 0x1a827b3ce350d0d 0x1bd42344f698dda 0x3a7e74f88a88deb 0x1a2c34380411c69))) (q (q (w 0xcee19d8d048083 0xa22682c5c318b9 0x17bc00e4289801a 0xc3c3d74e358bbe) (w 0x3db60958a7a9ed7 0x3d4a7b7c27b08d1 0x38d477d4f538bde 0x5d40aa4efb8bbe)) (q (w 0x1cdc3bf8f7185c2 0x17742f68f089ee7 0x3dde036817e9eeb 0x397a7bcc6ed0255) (w 0x3b3a7bdc13f1ec6 0x214c552880516b2 0x4fc5518ecf9096 0x3dfe14583869efb))))) (q (q (q (q (w 0x37b2253c4a707a9 0x142c2344ded88aa 0x10be21783929f03 0x191a65eccbd143d) (w 0x19b2583c535160e 0x23dc7a98f838a16 0x3d567aa862d0c66 0x317444e81f31d31)) (q (w 0x3fc28b8535195a 0x301c44e4e998272 0x3e160d081e0980f 0x32b27bec0ff1ef9) (w 0x25127c3c13f0c22 0x1b446b04f898ba2 0x3e2e3ac8e549ac3 0x3de27c6c3b912b9))) (q (q (w 0x2ac0634f7988de 0x241e4838a929f1f 0x23da62dcc5b1139 0x23da7c8c5dd0bda) (w 0x1a6c3544f9389ce 0x3d9439b867a8d53 0xcb41794f958e9a 0xd740aa82e09f2f)) (q (w 0x1d8479483930e7e 0x3e6e1f18aa29f33 0x5c42a785311381 0x3e7653482410c0e) (w 0xd147cfc41117c9 0x1f8c4a08e5f1546 0x261444e822510c2 0x16d42f88c5d0a6a)))) (q (q (q (w 0x3fc28b82411f3a 0x27027cec13f14d2 0x5c42a78531049a 0x3e862da860714d2) (w 0x10645a98f9b1085 0x2ab43ff86230826 0x261410d8d9d0b9e 0x3e744d18e991f42)) (q (w 0x3b7a209c13f1476 0x89c62e441985ca 0x6740f245cf8b8a 0x6660cc81fc8c47) (w 0x7f66c683fb1b01 0xdba6c6c7d90589 0x97433d4b47968e 0x1e8c64c8e969d33))) (q (q (w 0x2a8c61983db05ca 0x22a45ec87e3123e 0x10542da85b70b82 0x18444838cad0ab2) (w 0x16de1a780ff0a2e 0x22a43d187e30fa5 0x145c65685590b6a 0x9a477245c181fe)) (q (w 0x2b965a38ae48fa7 0x19a25a3c4071cad 0x1a6a74bc4eb09c6 0x394c6d64ee580be) (w 0x2ede1158bb69ca7 0x272c203833f0881 0x1dfc2088981127e 0x173c10c822b0b6e)))))))) (q (q (q (q (q (q (q (w 0x378400285c113f2 0x184428b837f027e 0x109422045b781fe 0x1a1c2f68b028b9f) (w 0x19cc36c89491bd6 0x3dee07f8f7a9f37 0x30cc40382b302fd 0x2a4c7678bb91152)) (q (w 0x3fc28b813f069e 0x3a7e74f8a929f3b 0x21140bf81bf0ff9 0xe1c61982670566) (w 0x3d8c76784150836 0x145c09f834f1ef6 0x3a7a159cf9d01fe 0x31d27bdc1390c4a))) (q (q (w 0x30740aa4c75888a 0x1dfc17e82e11f3b 0x17c41268a4d0e6e 0x26b460784071cae) (w 0x3a43dd8745075a 0x1ec0ec8ae29caf 0xeb433a89f5027e 0x174793838883b3)) (q (w 0x32846d6828b00c2 0x2a9c552855b08de 0x263c30387fd0482 0x19cc7bd8e9f02fe) (w 0x27d4500813f00f6 0x395c0ec83ad0a2e 0x1a1c2028c0283b3 0x1b64571cb45182a)))) (q (q (q (w 0x189420e89069caf 0x26d64da88549d3f 0x27d25a3c745168d 0x30ca793c3ad0742) (w 0x212c42c817f1a8a 0xd3c47788ab0ffa 0xedc1d089ed1436 0x3dee07f86c50d8e)) (q (w 0x2f827d0c7d306e1 0xee431e854f0a62 0xb825f0c7450f76 0x19f429b4fa3970e) (w 0x22843f18b051866 0x145c09f8a931152 0x3e6c4ae4fa581fe 0x256c589895f0d76))) (q (q (w 0x380a7d3c7450eca 0x201c552817f0916 0x116429b889d1126 0x1aec4ee813f1f53) (w 0x280a7d5c51701fe 0x7664ff89db03b2 0x285450c8f9b142d 0x3eac3a285310566)) (q (w 0x30cc132867a9f37 0x27a409f86731d9e 0x3eac7cd89eb13ba 0x14c47d381d901fe) (w 0xe841dc83b7075a 0x2c4a0ecc74517c2 0x1a4c67c4be18d6a 0x2b941c388a10ee2))))) (q (q (q (q (w 0x4fc7b18ecf141a 0x276c4ee80ff069e 0x145c0ec8be10d6a 0xe841db83ad0eca) (w 0x5fa0ecc7450f76 0xee44af4ae59882 0x10927cdc7591d9f 0x1abc5894fa78dc2)) (q (w 0x3e6e0ec87651f36 0xedc1dc8e5712b9 0x1cc43978745075a 0x3e6e7cd81d90f76) (w 0x1d142db83ad1405 0x1d743ac8a190f76 0x260407c8fa88b6f 0x4fc2db8a63168e))) (q (q (w 0x1d6439785171432 0x16de7cd81d90eba 0x16da5a3c2411319 0xacc4f545b78d5a) (w 0x28641d683b71406 0x285a7d4c75d0eb2 0x1cc439787451cae 0xedc1d687bb0eba)) (q (w 0x280456c8ae29caf 0x1d143c28e570566 0xeb43dd87310e5e 0x33e471e42b3876e) (w 0xe1c3d586950d26 0xd3c2e08f631cbe 0x27744ed813f01fe 0x145c1d683b70566)))) (q (q (q (w 0x1eec3ae872f0e8a 0x7647cd85b71f52 0xace17a828283b3 0x281450d813f1ef5) (w 0x258428b83ad0742 0x1c5a0ecc1d90772 0x2e1c6d045b78dee 0x2b417045c18882)) (q (w 0x1eae0a48e9e8d2b 0x300c23484051111 0x1b6434286870086 0x23da571c6730e9a) (w 0xd3c3d54c0389aa 0x1aec5718a729c7b 0x14c44b283b51626 0x29ec3df836503b2))) (q (q (w 0x1843524e5783b2 0x3a7e444846880c3 0x1a1c3428f7b8502 0x1aec53986730db2) (w 0x395c1d58a089f37 0x1c4272bc1d912ca 0x335c2204fa98dda 0x2b4c3ef82f29f57)) (q (w 0x1d3422082bd065a 0xcb63a6867a857b 0x98c4d486b9138e 0x1ae44ae47df84ba) (w 0x2cf435c8a009f5b 0x1ae44ed4faf8756 0xed44a74fb19402 0x3ed61da894a9f67)))))) (q (q (q (q (q (w 0x3dea703c7551c0d 0x2b8c34386850802 0x27a43a686730db2 0x3a7c3424f7b934e) (w 0x19cc33d86d904f6 0xed44ae467b8e9a 0x3ede298867b1d3f 0x3edc7dcc3b512bd)) (q (w 0x14c435e86b71ef6 0x1c4436c8e9e9f6f 0xd1c7da8cd70df2 0x3dec7db8fb91d3f) (w 0x395c29886bd0d6e 0x23fe47f8a929caf 0x251272bc7bf1cad 0x2f8472b4b2f965e))) (q (q (w 0x2e325f0ce570d62 0x104a72bc19f0efe 0xaf2209ca7f0c22 0x8644508411160a) (w 0x3784549890714e6 0x4fc1a784131f4a 0x275428b839d143e 0x16d44e042bd81fe)) (q (w 0x18b456b49078c0e 0x287a4e0c215041a 0x29ca56bc39d1efa 0x390c3d14de18e9a) (w 0x16d445086930e9a 0x32b45498bb914e6 0x145c09f834f1f4a 0xe7450f469381fe)))) (q (q (q (w 0x2f840ec86931c87 0x1a4c2098e428d27 0x2b5a209c1d917c2 0x10045048be107b6) (w 0x4fc47f469383b2 0x2b5e2128f4891ff 0x1102721c1331cd5 0x4e426b4e6b9f2e)) (q (w 0x3d1c55144d7827e 0x3d264128f479866 0x1d9a7beccf91409 0x31041b94f979e42) (w 0x3ede35a8a7a9f4b 0x29cc158853115c6 0x39927dcc1d90d76 0xaf453d4e658c66))) (q (q (w 0x2f840ec86930826 0x7645048fb913e2 0x104e07f8f96857b 0x1a4e38886f919ad) (w 0x2b641a3867b8cf6 0x1e144d689cf1406 0x286436c867a9f2f 0x14c41ce8347142e)) (q (w 0x271c37a8ef08cf7 0x1e14008825d04c6 0x1bd4358867a8deb 0x14c435b86bd1ef6) (w 0x1ac47bd8f970826 0x14c415e86bd0d6e 0x29ea15ec7bf17c2 0x104e3a886b51f36))))) (q (q (q (q (w 0x104a33dc8991b41 0x76415e84010a62 0x27c41d482bc8827 0x7663df81d90826) (w 0x1af429883a91ef5 0xaf40ec87bf0d6e 0xaf61a4871883b3 0x1c6210bc12d042d)) (q (w 0x17943d144138dbe 0x1bdc25582e08deb 0x1df43bf88730df2 0x226636f86e10e6e) (w 0x1e8a5f0c6e105c1 0xcdc64e48999132 0x68404d88f6866f 0x16ca64ec1e303d2))) (q (q (w 0x3bc63958727034e 0x1c3a7bdc3190e21 0xc847bd4f978df6 0x3dee17787188643) (w 0x26f633989bd1bd5 0x3e6e75b82f50d0d 0x3dee75b8f7b0d0d 0x3ee675b82ef0d0d)) (q (w 0xb827ddc28b1ef1 0x3ef639b877f1ad2 0x305434388891605 0x1edc3a28b450e6e) (w 0x1ad45314fbf8db2 0x3f0e79482149f83 0x3ada7e2c6ad13d5 0x17e43cf4fc78e6e)))) (q (q (q (w 0x3f1c3cf4fc98dca 0x10be152842e9f8f 0x2f363738f2f1799 0x134a797c59d032d) (w 0x99c1b644d3812a 0x10be3b0842e9f97 0x39607285af0a5d 0x2c405683270d51)) (q (w 0x16be2bb8cee8a5f 0x3a62340c7bd0d01 0x1d846b446a984c6 0x35a63a68fc899df) (w 0x1872514c4491451 0x15e4755461d8a3a 0x369e3af8da69d33 0x3bda066c2550199))) (q (q (w 0xd5c06b4eab8f0a 0x3bae2258eea81af 0x33a297c31f0a5d 0x8c418840cf8ee6) (w 0x3bde0038f368623 0x1aa273cc4451cf1 0x147c06b46a98e9a 0xcee119833a81af)) (q (w 0x3baa083c3e7020d 0x1ec4e64eeb8d8a 0x3f2635a8a189e6f 0x2f827e6c6b512bd) (w 0x2f863d187a50efe 0x1dc0c14fcf87f6 0x1cbc39d83929fa3 0x3d663168f589fa7))))))) (q (q (q (q (q (q (w 0x33367948ccd1e89 0x222438786f907f1 0x1a1414084690a16 0x1ef43a886731bd2) (w 0x1ab453948898db2 0x1b263eb86c89e53 0x8423f2c7e50ff9 0x9a41b84fd58342)) (q (w 0x3f6616c8d289faf 0x27a27edc6bb14d9 0x3f7e4f58fdd8d5a 0x3f8653986bb13e1) (w 0x25ba040c0810319 0x19a20c6c94d01f2 0x142c7ac4fe38a0e 0x19a27f2c66d0cce))) (q (q (w 0x23da7f3c2371eb2 0x1edc71145078a0e 0x3fae35c899c9fd3 0x27a27d6cfad1299) (w 0x1eca7f6c6bd0d6e 0x18445cf8a0f1f76 0x3fbe47d8ad1154a 0x199a7f8c4c108d1)) (q (w 0x5527f9c5dd0c5a 0x1af44f34ff58e5e 0x37a417a8eb69fef 0x6b42d94ff98ce6) (w 0xe4c20887b29ff7 0x1a94095873f0dda 0x2e7c2ac846f025a 0x18443b08aa515a2)))) (q (q (q (w 0x3ffe1d1895c9ffb 0x2c22536c6b114d9 0x1ef435486d90be2 0x400e3588a02a003) (w 0x2862802c3a312bd 0x33cc17050078d62 0x272a679c75107f2 0x29b2804c9c70d56)) (q (w 0x1adc4ae4a6d8d6e 0x271e35b89c6a017 0x403639b87290f45 0x279c807c6bb14c1) (w 0x2a6e54d817ca023 0x2bf2809c13d0ab1 0x278c4f390158f72 0x39b42c5501793e2))) (q (q (w 0x39b67f486d91292 0x25247368afd1379 0x26f63ac87b70db2 0x39b636c8ff91149) (w 0x40662f085f31e21 0x406e088852716a1 0x40761d086bb142d 0x5f27ced00d1f39)) (q (w 0xe844ee501f9516 0x40844de901ca043 0x40860ec8b3b0a9e 0x1c5a73bc5f71ced) (w 0x11846c150238df2 0x1a147dc871111c2 0x360e33986d90b1e 0x35b2779c34b1de5))))) (q (q (q (q (w 0x293c59d854f1b06 0x1efc31e89f103b2 0x39b46b64d83a042 0x293c2f489f11676) (w 0xccc179502583b2 0x409453450278882 0x335a6c1d0211b06 0x409610a90218152)) (q (w 0x2e7a814c6bd1b05 0x13ec2448d590a3a 0x60c258864f00e2 0x201c55288c70913) (w 0x1d9c48288fb1206 0x40a44ef89ed18fe 0x2332814cd830a9e 0x4400b896d0bee))) (q (q (w 0x3bcc4bc502b8036 0xa94183502d926e 0xd2c220830799ae 0x40ac3c2902d1abe) (w 0x395c19f4d5f8852 0x24dc4bc84070882 0x7646af4e578852 0x395a6adc1d91ab6)) (q (w 0xcd42204d5f9376 0x40ae2038fcf1caf 0x2494813834b060d 0x23ca183c4292056) (w 0x4400b896d1de6 0x1d3c21483070036 0x363a183c1d91abe 0x409c3d188fb0822)))) (q (q (q (w 0x1d3c30884070ece 0x262c4cb892712d2 0x8640ec8d5b060e 0xef4113822b0446) (w 0xc1e6c187652052 0x1b224b6c34d0725 0xc1a364c3c1004e 0x2ce47d643078f7e)) (q (w 0x3ccc152896c9ab7 0xf6c2028cd706de 0x1efc6ad4d8f8ec2 0x240c463864b0b6a) (w 0x24143f18d8f0c22 0x3bce4a7894b0ece 0x251c49184291dcd 0x17dc4a2821f0452))) (q (q (w 0x252c6c782191ab6 0x3bcc3df81d912ae 0x24143f1894f025a 0xc1c4a88d830ece) (w 0x19cc65f8b1e9247 0x11bc1b8826b12ba 0x1844491855d1592 0x23ec3f18aa515a2)) (q (w 0x25443b38761120a 0x360c183894f129a 0x248e35e89da860f 0x7a265fc6b9148d) (w 0x852773c091023e 0x278a779c6330156 0x40b60ec90298d7a 0x2ac10a84e5018d)))))) (q (q (q (q (q (w 0xbcc1528fd2a05f 0x3fda179c4410f46 0x3f4a818cd83060e 0xbce3d182f304be) (w 0x363c130825f0725 0x3faa7e9c76105e6 0x335c1708dfb0dce 0x10a421384231316)) (q (w 0x1d3c09681391fa6 0x5fa213c7c10bd2 0x109e213898b80f6 0x10bc39f852f1381) (w 0x10a4179840719ae 0x153c0968139131e 0x1f042f4874f0ec2 0xbce213898b135a))) (q (q (w 0x4e47e984291319 0x409c6244427825a 0x26a43e085e90e9e 0x1c84245855a9317) (w 0x10a44c583db06de 0x1d3c2f487c1084e 0x2a6420890269317 0x24b44b78559080e)) (q (w 0x2634110821b0c4a 0x109c0be817f1316 0x201c17989a913b6 0x2b4455289050fc6) (w 0x17a43a7876711f6 0x1d449342f38f82 0x60c0be8139131a 0xbcc10c824104a2)))) (q (q (q (w 0x2414403902d2062 0x1d941de8d830ece 0x1f046ad42f39b06 0x7644ab895b0bd2) (w 0x1c8478b89b4884f 0xdbc4a2812d0606 0xf6c2038d8f19ae 0x23ec3f18aa5084e)) (q (w 0x252c4b08767120a 0x9544a7894d12a2 0xbce6c1830705e6 0xc1e2f085f311ed) (w 0x2c7a18dc31b05c1 0x1d8448044278dda 0x1a6c0954901853e 0x26d63ac90149317))) (q (q (w 0xbcc1ce83b7143d 0x3126591864a9383 0x356e339827b17ed 0x1bb40958ab91849) (w 0x1c6c54c87ad0822 0x2a943b086111ffa 0x17c44bc4ab995a2 0x1de42d04c258bd2)) (q (w 0x210a2d0c61b0a3a 0x11aa6c1c3dd07c6 0xe741794d8f8982 0x181c21387169e2f) (w 0x24c41a38b610a22 0x5f40bf821900ee 0x2b445528905100e 0x17a43e0876711f6))))) (q (q (q (q (w 0x3f42213c1d91422 0x1e8c77f8eed044a 0x1a0477e877d0c5a 0x4e44c883471eba) (w 0x1f042f4842709ae 0x764508874f0c7a 0x109e3b38905100e 0xdbc1b883130d91)) (q (w 0x2c7c28f8a990096 0x18442ac855d1592 0x12e50d800502fe 0x17dc73b8fa72055) (w 0x86411389730f7e 0x764508874f1362 0x285402581391322 0x23ec5528ad1084e))) (q (q (w 0x1d9c48288070fc6 0x109c50a86110912 0x240c4038aa5118e 0x286c3b3890511f6) (w 0x270478b800513ea 0x20240cb404b85e6 0xa7c55c41978b3a 0x12261a8836e884f)) (q (w 0xbcc025839d12a1 0x1bb47448b6a8097 0x4fc5688cfd0ece 0xbce09f8aa714ce) (w 0x6f40cb44d79c6e 0x35c417855903da 0xf04419829b0a3e 0x3874185806d00e2)))) (q (q (q (w 0x397c1c389cd02fa 0x218440387e3154a 0x1d9c48288fb1206 0x4fc1bf8005069e) (w 0x3c006816c832f 0x143479e809f042a 0x335c0548e730182 0x26b48138407080a)) (q (w 0x27e2f487c1068a 0x1564286c51f1065 0x27c4ff8611135e 0x24bc17984110836) (w 0x1c403b8219131e 0x5f457c806900da 0x201c5528ad1139a 0x142a7890511f6))) (q (q (w 0x2cfc4fd813f06fe 0x1a4402582b1032e 0x2c7a04fc76703b2 0x3abc4d786c99f76) (w 0x2ccc6a281969013 0x276a4e0c13f069e 0x201c4e689c11e6e 0x27c3b3890510c2)) (q (w 0x31c204fc04b0d22 0x106c28649c18222 0x2a946ba89af0ab2 0x143609f837f000a) (w 0x4fc5528ad11011 0x141c06448098c22 0x10943be82ff0dd2 0x1f048138dfb0f46))))))))) (q (q (q (q (q (q (q (q (w 0x35c2283c5e913aa 0x397c3128a6790c2 0x141c20887711346 0x1f0459d90270f46) (w 0x76452785e913aa 0x84c0c780d68a0f 0x181c21280a91066 0x2a9c28689a3070e)) (q (w 0xc0c42588531e46 0x101466b8edd130a 0x25041a28507080e 0xdfc002869113aa) (w 0x5fc034834f0562 0x1dc09f817d0432 0x4fc0bf806d00e2 0x3b7473540d7876e))) (q (q (w 0x397c57c841115ce 0x2d4c5538aa515a2 0xd3c06b87ff0ffa 0x293c2f489d50c7a) (w 0x76459d87c1076e 0x10943df8e6a81af 0x3b9c4e08a3d0676 0x25044d184070bee)) (q (w 0x89c1158223130a 0x2cec09f817d0432 0x29a40ec8a4f13aa 0x20243fe433b81ae) (w 0x35c534833b0a0f 0x35e025809f076e 0x35c19dc3b71411 0x147c7d040d7813e)))) (q (q (q (w 0x1430884150ab2 0xd3c1c3828f06fe 0x35c1bf83bc96d7 0x3cdc80b4c718096) (w 0x33f631e875903b2 0x19b4598888d1e21 0x160c2f482411fe6 0x35163dd89e3131a)) (q (w 0x26d470789bd148d 0x2cec2a78af91a8a 0x2d4c63881d9013e 0x1ff45688aa50ffe) (w 0x33f4025834f01ae 0x31c406b809f0096 0x10445338e5e99fb 0x17dc3d190270ee2))) (q (q (w 0x89c496896f080e 0x5fc0be80770432 0x7644f189a9027e 0x279c3dd85070c22) (w 0x2cec4de8a608a0f 0x184469c8b6a9a8b 0x2b447078e5f1a8a 0x1ff45a98aa7154a)) (q (w 0x153c2838f370ffe 0x76404f8b3b027e 0x31c4025834f01ae 0x2234784450799fa) (w 0x9047f9866d1662 0x160c2f48af9131e 0x31c63dd81d913f6 0xa2c2378ca1183d))))) (q (q (q (q (w 0x27fc30889af0aba 0x1ff45528ad118e2 0x141c50489db1e6e 0x12c09f809f01ae) (w 0x25741c08832813f 0x1ebc373804d061e 0x10945e7838519c6 0x1dc41588e6b0822)) (q (w 0xf6c3d187a5077a 0x24ac70e89471df2 0x23ec43087e315a2 0x252c1bf8005120a) (w 0x7644ab874f069e 0x1f042f48767129e 0x7644ab86910c7a 0x35e04f89650096))) (q (q (w 0x36fc3768f511e71 0x1dfc71485430f5a 0x403439787390ee2 0x141e3a787a30f4a) (w 0x352427c86f716f1 0x16d42f085f30c8e 0x255c2a7858f0a0e 0x141e4ad861103b2)) (q (w 0x23ec568837f077a 0x38741ed8903118e 0x35c3b389050fc6 0x12c04f894f12ca) (w 0x2b4454c8fee8097 0x157206bc61111f6 0x52c1c38b7980a2 0x12e3df804a98e3)))) (q (q (q (w 0x2cc4336888d1a91 0x18f44a38ef91fe6 0xd2c38b4cfd8bd2 0x153c4de895c9a8b) (w 0x255c025874f076e 0x12c592809f03b2 0x2f347e3404b813e 0xa747e78972813f)) (q (w 0x4aa6b8c25f053e 0x1c3438182c11d0e 0x1a02739c6691e86 0x1a6c6ca80170672) (w 0x1a84352854b0dee 0x1cdc39c877f0efa 0x3a262f4874f0e5e 0x3d0c73982890d35))) (q (q (w 0x3aca144c6691e7e 0x1cdc39d87711afa 0x1dc45528ad11a9a 0x1df46ca854a9a9b) (w 0x11326bec74f0e72 0x11842558019003a 0x11442a54eb388ce 0x640098d95003a)) (q (w 0xa947e74eff8956 0x3c8e35e896e9e2f 0x155a78bc25f1e2d 0x354a223c4470892) (w 0x157458f893509be 0x1b423a8a9c9aa7 0x3cf62c78b509e73 0x40043d18d711d11)))))) (q (q (q (q (q (w 0x25cc50a8eed0bee 0x35c63a7854f073a 0x181c2c7824d1e85 0x35f439c8d4d16a2) (w 0x3c5c4288b390f46 0x153c79184070bee 0x1d9c47d8d710e9e 0xef402580e901ee)) (q (w 0x12c07b80e91ae2 0x1e8c39c8f3c9ae3 0x25cc7768f3f8bee 0x18f42a784270e9e) (w 0x3cfe2038f3e9f43 0x1d9c47d8fa11e45 0x1d3c6b8863d1e7e 0x12c07b80e90a9e))) (q (q (w 0x13ac278869e9ae3 0x7a42d684d11456 0x293473e900d03c6 0x25e42038c25049a) (w 0x1e1435c8ada9e47 0x8ac6af4f3f83b2 0x22b432589970432 0x278c79f8cf50b6a)) (q (w 0x3c8c5228611073a 0x35c450889790ec2 0x153c3b38903118e 0x12c07b80e903b2) (w 0x2a847999026915b 0xbf620381e905fa 0x2d4417e824d0b1d 0x39dc3d187390a96)))) (q (q (q (w 0x293c4c284070bee 0x22b459d8a1f13aa 0x3dc07481d90a9e 0x3ec2456c7bf0096) (w 0xbf47384d5f9cda 0x1f041268a4d0f46 0x2a6217ec5f7080e 0x354c58f85590626)) (q (w 0x27ec2f48d5e949b 0x354e0ec839d167e 0x4f4075c4fb01d5 0x12c43278ce718d2) (w 0x1e1407a82270c96 0xe744ed89f7140a 0x3c5c6a64d5f8c22 0x25c420385f70f46))) (q (q (w 0x354c4ff86111abe 0x23ec4818807118e 0x27d43df8767120a 0x22b450489fb167e) (w 0x1242456c04b03b2 0x35363a7854b08aa 0x13e46a68e7d12f1 0x35363e08c250cd2)) (q (w 0x35344be8f3d1489 0x3abc2ae82190c0e 0x12402885150302 0x153c15888331ba2) (w 0x201c1bf800503b2 0x240c43f88fb154a 0x106c1a7813f070e 0x353648288611cbe))))) (q (q (q (q (w 0x354e135826704a5 0x1a443b38d4d0779 0x3dc456837f01d2 0x357e02580ed01f6) (w 0x163c6df824d14e1 0x1e8c39c854b0a8e 0x101c2fb8e771672 0x357c59d8a4f130a)) (q (w 0x7642a780f70f7e 0x1432538c04b01d2 0x2a9409f89af16f2 0x1e8c14e8e888a1b) (w 0x1efc2038fcf2002 0x3d941444b798bd2 0xfd43be81751b9e 0x3d747358f09080a))) (q (q (w 0x181c208898f0482 0x2b4428682f315f2 0x26b4348854f154a 0x17a43df82b1167e) (w 0xd1c34081d913f6 0xa2407a89708513 0x23ec40489ff16f2 0x27ec074854f0ece)) (q (w 0xef40ec8b3f135a 0x22b41bf8a711412 0x3424042898096 0x1e4468c84e308d6) (w 0xcc40aa86df0db2 0x120663c896e85e7 0x22b65528ad11499 0x2c240fe829d05e5)))) (q (q (q (w 0x17dc7e786f90eb2 0x35f20fec7450f6e 0x1e8c6c0871709c6 0x26f44288407066a) (w 0x17dc7e786f903fa 0x1edc3ac897d1386 0xbce3a28fe90b06 0x17dc20388991ced)) (q (w 0x120444cc7b70e8a 0x153c17983b7137a 0x3dc144874501d2 0x31cc21242f38096) (w 0x3e72526c249086a 0x30947e78407049a 0x225c4bc89bb148a 0x153c1798fe90f6e))) (q (q (w 0xa243ac874503b2 0x305a179c04b01ee 0x7f444bc9db137a 0x12c07489ad0a9e) (w 0xbcc4fd82890e8a 0xe9444b41fd83b2 0xa243a2854f13ea 0x339c075489785e6)) (q (w 0x22fc327864b0962 0x225c09f88091e72 0x7f44b880f5044e 0x18444fb8a050f0a) (w 0x7644fd89b513fe 0x3ae179804b0512 0xdfc002834f1aa5 0x7f65bb801c81eb))))))) (q (q (q (q (q (q (w 0xa2617e8b790779 0x3c22179c13f1835 0x156217ec5e10be6 0x29c630d88978a3a) (w 0x253257ccf31107d 0x3ac1ce8b098d7a 0xef40ba8e72967f 0x6b42028dbf0086)) (q (w 0x1e8c3cf8f650a96 0x35243be85250b66 0x1ef43a786690a16 0x2dde2f482411eba) (w 0x335c6d086f90e29 0x1b7c6e78dfb0efe 0x2ddc31686551a92 0x90467e8f5d167e))) (q (q (w 0x252c02580e90a9e 0x7644ab85e90e9e 0x1ef4075896503d6 0x42232ac0eb12b6) (w 0x42612a85630fde 0x51e3e881471269 0x3eb2144c74f0511 0x17a43a7839d1cda)) (q (w 0x1fbe07581d912ae 0x5243b388ad11f5 0x95434887ef12a2 0x251408089470c4a) (w 0xa24075894f0096 0x3a42a7895b0caa 0x7644ab894b0096 0x3af2144c0eb12ca)))) (q (q (q (w 0x339c69846558a3e 0x25923f7c4b10c9e 0x109c4a68b3f8d7a 0x3ac4b2876711f6) (w 0xf6c72d8e8096ef 0xac2a2873906da 0x4242fb8b510042 0x2d464ab80e9128a)) (q (w 0x3a7c20d841515f1 0x258428380d707b6 0x24143f1834f0c7a 0x240c46388fb15a2) (w 0x2c243df89650ece 0x163c5a881010fa2 0x18f40ec82550a9e 0x2a9463886550fc6))) (q (q (w 0x1d9c482886111f6 0x25441a789650c22 0x253c025828916ee 0x26f45f540d781d6) (w 0x1d3c2a783a5129a 0x35c0ec80eb12ae 0x168469986468513 0x3b544298b01118e)) (q (w 0x18440e281bb0386 0x106c1468bce8377 0x1f8c76a8d83038b 0x1f440dd87ef1196) (w 0x2a9c456814b0fae 0x3c4080834f0c22 0x22fc0e48ed48377 0x26f44ae81bb1096))))) (q (q (q (q (w 0xd3c4a28b13076e 0x153c14489511132 0x25844a782550d22 0x256c30887650e9e) (w 0x7644ab80d7136a 0x30a025c0eb0096 0xc2c42240c3814a 0x48c6718655037e)) (q (w 0x1a9c3e9851f0286 0x23ec5528861069e 0x24143f18e1d05ca 0x340206bcb330ece) (w 0xd3c06b81238296 0x35e3b3890510c2 0x12ac228844d1325 0x142c00c8013003a))) (q (q (w 0x17a43368b3111c2 0x93c0ddc7bd0b0a 0x35920e4c04b037f 0xe7c0254289908a) (w 0x1dfc3708ad6874b 0x1f5a283c7a30f4a 0x35c078c0f10202 0x17dc4be83dd1b06)) (q (w 0x29943a783db0a0e 0x48c495899b1386 0x241443081c5069e 0x381453040d78ece) (w 0x35c1b68ed504ca 0x1efc57783b513ce 0xe9450a834f1256 0x1d9c48288610fc6)))) (q (q (q (w 0x1d3c025817104aa 0x6ea06bc1c914d2 0x12c06b89ff16b6 0x726235899281af) (w 0x1d3c06b85871fd1 0x68451540d78096 0x3c60788d82874b 0x3d7442883a503c5)) (q (w 0x3a40788c2512f2 0x37a2078c3db1496 0x2b6c52383a58e9a 0x2ccc353865584ca) (w 0x19541b646a78f0a 0x265c35380f11daa 0xd3c0e2892b0246 0x21843f1839f1422))) (q (q (w 0xed44f18767120a 0x12c0b882550f0a 0x35c4fd8a4f148a 0x35c0258b5d03b2) (w 0x35e02583b903b2 0xe02078c34f1da9 0x139438a41238202 0x5f46208e1c8cab)) (q (w 0x2a94564836e8d4f 0x36743ff87fd16a6 0x29ca44cc13901ee 0x1b647fc492b8d5e) (w 0x17dc11a8506936b 0x3ab442f45078e9e 0x2b2a4dec1491cbe 0x2b5e20e814917f2)))))) (q (q (q (q (q (w 0x40bc1068b950429 0x1dc4a04aef8152 0x2c260078dbe95f3 0x6422881250a95) (w 0x3acc255801d0026 0x26f25a8c74f0dca 0x1c845cf49bd883a 0x2dde39b8b4496bb)) (q (w 0x2a9c5528b6b1ae9 0x2dae3ff87fd16a6 0x39ea5bccfa50305 0x3aca5cac74f0bee) (w 0x2fe66e98ed10efa 0x14fc759877d1ba5 0x1b646fa8deb0dee 0x1a9260dc74f1fd2))) (q (q (w 0x2dac79b4c259efe 0x4925b5c13f0c22 0x142c7884c71803a 0x3bfc0098c7099c7) (w 0x19b459888e10a16 0x17a43a78407087a 0x189444c41bf837e 0x335c6d08f5e9133)) (q (w 0x335c5f04c7187ea 0xce43a582e097c3 0x1b6439b877f1ea2 0xd1c3a58cd699fb) (w 0x34061128ea68e97 0x2b5a68cc0f71c39 0x1c0c3344ad78c4a 0x1d3c71481c89a63)))) (q (q (q (w 0x33f45fc41c98bd2 0x16141278b309a67 0x354e399854a9a93 0x397a6afc0d90249) (w 0x352c0f34c8b9916 0x2c865908f369a97 0x311a6b2cbb10709 0x374c59c89490e6e)) (q (w 0x1ce40e449498db2 0x6fc6fd87a30dbe 0x40520dfc5e90e9e 0x17a46e98c478e5e) (w 0x2d445d089929ae3 0x2d462f4874f1d66 0x645d0c4ab08a1 0x406c52d87391ad2))) (q (q (w 0x17a47598b511326 0x1d3c62387a29327 0x18cc3354a5b8bd2 0x3a40bf4b518a0a) (w 0x35a62048cf2988f 0x852444c88915c5 0xadc6504d7d80be 0x374620a88429b3b)) (q (w 0x257a283c4070a0d 0x1942702c981044e 0x2dea735c4ff0b92 0x10740a48ac51212) (w 0x10142008fc69213 0x1b643a78ac59672 0xd2c28487189cdb 0x40646248229125a))))) (q (q (q (q (w 0x25bc3088e6d0b6a 0x39b67f686d91cee 0xbee06282fb0061 0x39b2562c6d91589) (w 0x2422736cff70d7a 0x5040a349098c4a 0xa1c0f44141926a 0x1bc63641479a36)) (q (w 0x1eb418986d680df 0x346e38d8a99050f 0x18f4736c7bf1cd9 0x39ee6c1836e9ce7) (w 0x8123d9c41f0f65 0x50c55d42058f7e 0x11bc2aa8c249577 0x3ec07687d88aab))) (q (q (w 0x39f60588328984b 0x257a740c3b51ce5 0x39cc1da8e898096 0x3b46a64e9f8d62) (w 0x1d9c07480fb01ee 0x1ac450c8a03032e 0x3ac73982b10eca 0x1a126a6ce9f02e2)) (q (w 0x39ca262c4c50982 0x257a6a6cd4d0752 0x1adc4bf4e9f875e 0x6422986849d5b) (w 0x139c00e8eb30026 0x81438888e1111a 0x1b643a783470f7e 0x3a0453687650b1e)))) (q (q (q (w 0x3a06739863d0a9e 0x3af66b483312045 0x3a041d183a90095 0x257a6a6ce731a9a) (w 0x8fc3344e738d62 0x58e0b183929d03 0x3d924ebc51f13ad 0x1ef435485e91a66)) (q (w 0x298c4d38a6d1a67 0x2e3278bc6b11a9a 0x2ffc35044238846 0x35c78b4b8d8d3e) (w 0x353458e40d79a9a 0x262463087d697ff 0x2bfe57f88fa9313 0x35a20b1c2a902c5))) (q (q (w 0xb0216cc2dd05b2 0x14140958e8706f2 0x35a475e83390df2 0x1e8c1d7894b0673) (w 0x102416c81750e9e 0x33ca1bcc7bd0bd2 0x1ce40aa811b1296 0x5d41bc872f0e6e)) (q (w 0x1ef42f4840905b2 0xb640ba83388237 0x1a8219cc7bd0812 0x1be43d1900d0e5e) (w 0x35a19ccd690672 0x2ffc78b854f0236 0x271c19c411b9fda 0x3ac20482d902ea)))))))) (q (q (q (q (q (q (q (w 0x1ef47f6811b02e2 0x17a478b874f0a9e 0x1e647cd411b97fe 0x39b470380d682eb) (w 0x3fd219ccf170236 0x19cc7b286d90642 0x46c78b83f90f7a 0x229419c80d70bd2)) (q (w 0x1f7c08d83390bd2 0x46c1d480d68237 0x46e35a89da81af 0xc867ef86b51fb5) (w 0x1eec19cc0d71fc1 0x10261d6804a86f3 0xde464483210672 0xce619083390eb2))) (q (q (w 0x17ea1bcc72f1f79 0x130c32c87998b52 0x2ffe06481e903be 0x2442125c24b0cd1) (w 0x1af44f64b0b9616 0x8548108d7898c3 0x1bdc66c4c898852 0x35a63e48e629a9b)) (q (w 0x389a703c72b0ad5 0xe746304e63849a 0x5f2630c3a114fe 0x286a0f9c1f303ee) (w 0x2e8c29a41f798c2 0x306e3db8c1a98c3 0x2fc2736c0ff02f9 0x89c743c5cb07ce)))) (q (q (q (w 0x1b2e14686ca9d7b 0x221477785bf0211 0x23a084c2550fa2 0x12e41ea44bf897e) (w 0x3c5e3568a468b7f 0x3ec365889b070d 0x3caa791c34f01da 0x1941554f2b8e4e)) (q (w 0x2e1a798c6a10d3e 0x1e4a5c3c72f0e6a 0x40c2e8836f1702 0x32f45434f3987ce) (w 0x2d647b04cbd83b2 0x391464f4f3d900a 0x116c58d4c9f8206 0x75c0d74b1b84d2))) (q (q (w 0x75e0ff80df079e 0x315c52b86ad14a9 0x17743a28fe91eca 0x3d944d941ff8efa) (w 0x2952722c77d11c2 0x9043334f3f8d6e 0x542414f5f8bba 0xf3c0eb81af0ada)) (q (w 0x3e6e30084829ec3 0x3d843d187251265 0x273c1a78e109267 0x1c0c726828b12ee) (w 0x6bc80687a505b2 0x4b406f81d702b6 0x24cc3af81b30c02 0x91c7af852915c2))))) (q (q (q (q (w 0x129433186671eca 0x3d9479f85dd0efa 0x56e0ec85dd0efa 0x1e9438183910d41) (w 0x37c0eb816b201a 0x24cc3af81b30c02 0x1df4252852915c2 0x199c1268f5f0cc6)) (q (w 0x3d9479f81af8bba 0x56c0ec85dd0efa 0x6bc0ff8a5c82b7 0x27920ffc15b03b2) (w 0x1d141dd8fe91b72 0xb667b28a5d14aa 0x24cc3af81850365 0x91c16c852915c2))) (q (q (w 0x12940ec815b03fe 0x3d7c2ee86670efa 0x1e8c4d98b3a82b7 0x1d7c7b281b303ae) (w 0x6bc123893311c2 0x1df4252852915c2 0x56c7af85dd0cce 0x56c2ee8e44830b)) (q (w 0x16cc1e781d4835f 0x17743be85251d0a 0x247c54c855e83ab 0x7e440e881f175a) (w 0x1074312814908e6 0x16cc5088a49031e 0x1dbc399875d0eb2 0x7544cb8a43149e)))) (q (q (q (w 0x6140d78b3b0f46 0x177433382190efa 0x1e920adc15b1ebe 0x6be3708185880a) (w 0x75613082630e85 0x27f20ebc9231411 0x2cea0fcc9fb03b2 0x24da0ffca5d03b2)) (q (w 0x12c190426180ee 0xc861ce82d9872a 0x1acc1c8c3a1149d 0x29241ce89e30777) (w 0x17a46e944058096 0x1f041908395080a 0xe743ca809e8643 0x1f041ca87370e4e))) (q (q (w 0x27e2f488a50bd2 0x27c4f183bb1491 0xc841ce83950096 0x293a04fc39d05b2) (w 0x297216cc9e3197e 0xc864f28a550d72 0xc843e08577037d 0xe541d082d90742)) (q (w 0x40a41c8409f813e 0xc863a68ac485b3 0x27c16c87c10bd2 0x13b438a409f873a) (w 0xe4635e89e485b3 0xbde34382f71d6d 0x27c43e083211ad9 0x1f041ca8ae28643)))))) (q (q (q (q (q (w 0x27c29886b514f6 0x35b41d0839d13e2 0xeee1d0839d13e2 0x272202c39d1fda) (w 0xe60f281e30072 0x1f043ef8889134d 0xe7429884050abf 0x3a8a04fc09f0776)) (q (w 0x76451543bb80ea 0xe7c04f44059ad6 0x3e4435e8f10813f 0xee465c85dd0bda) (w 0x1d762bf824f0f82 0x2cc4718850b1455 0x93c2bf86670c56 0x157c7f647958f82))) (q (q (w 0x157c1dc83208abf 0x1e52190c5310eba 0x93c190875d0376 0xc863178e908377) (w 0x56a2afc72515bd 0x1c94703415b8c56 0x6ee1da81ba8ebb 0x14ea3cac41d179d)) (q (w 0x201c07e81830052 0x1f7e4608b051196 0x20760b481610899 0x155a444c3e71a31) (w 0x5f2499cb151ef2 0x349a56fc181004a 0x117c0be8183008e 0x32fe12880c695c7)))) (q (q (q (w 0x150a68cc75919b1 0x3f2a693ceb30bce 0xa45144db987ca 0x60c29d8535008e) (w 0x4845a54e0782fa 0x5840734b4b8eae 0x15aa295c52b06be 0x15aa708c7350e82)) (q (w 0x2842722c44f08a2 0x322a742ca1303b2 0x98c3524c8b869e 0x35fc4c74e9184be) (w 0x7e26bfc9f5129e 0x388a751c9fd01ae 0x39d460a4f5f8f86 0x232273ac7470d16))) (q (q (w 0x1b641d24f618d5e 0x97c00b8e54874b 0x16542ab4e5584c6 0x9747624f798a3a) (w 0x1b643464ec584c6 0x1a36131825d0e9a 0x1fe27cec6b31179 0x1fe61a780f3020a)) (q (w 0x14d2627c0f3189d 0x18127d0c0f30a36 0x138c24146058452 0x28f41da8f9c9f4b) (w 0x6c008894b0772 0x9746474f9d802e 0x3b6c0c1426384c6 0x11c42ae4c8f82fa))))) (q (q (q (q (w 0x75425286ce9db7 0x148c16e875b1d32 0x355e20a8d569f5b 0x30ea690cd2111f9) (w 0x1d9c47e8b051562 0x380a7d8c5c31877 0x17ac2a24a85950a 0x3eb431586ce9f77)) (q (w 0x1d6c29181d505ba 0x3eb61208be683ab 0x199a7dec4c30ccd 0x3f2e3158fc78bb6) (w 0x2d2a7e8c6d117b9 0x186c8094b4b8bd6 0x3b42ea87d70a3a 0x223c07d80ff01ee))) (q (q (w 0x3a5e74b869a911f 0x3f4e2f385db0955 0x15aa666c1671999 0x2d9a7efc75b0afa) (w 0x1f5a5b3c57f02ae 0x15227f0c0ef01fa 0x3aa27f5c5770ea6 0x17ac2a14fef80f6)) (q (w 0x1c7410e4ff38e92 0x3eee2c28fba9feb 0x3ac27fbc62b0c01 0x21ca758c7c90a22) (w 0x3b43e74ff98e7a 0x145c5428aa29ffb 0x40062768712950b 0x194264fc3e7193d)))) (q (q (q (w 0x3532809c4ff0b8e 0xbe4494501588f2 0x2c82177c2d105de 0x13a40604b21869e) (w 0x1a12274c2490192 0x18d40d950178db6 0x183c27d884ca037 0xa643f281808c1f)) (q (w 0x13ac759484d80da 0x148c51f85710b46 0x13c42b544eb8ebe 0x39a2b8c75f0d3e) (w 0x1340c050218e76 0x1846d6502780da 0x17d42f1801280c3 0x1d7c23c8ca4a053))) (q (q (w 0x40b62f38f82994b 0x77a47cc67311f1 0xdca817c0d901be 0x1c5a818c0f707ce) (w 0xf7c36550339c9a 0x6fe3e081bea06b 0x1d341d28f6f0b11 0x40de31581b29edf)) (q (w 0x40e628287c30cc5 0x3aca569c74715a5 0x178c2a3503b8c6a 0x3eee08b8fbaa07b) (w 0x2e5c577831900cd 0x1c84608503f814a 0x1c6c79c50418e3a 0x3782821d041193e))))))) (q (q (q (q (q (q (w 0x2c8c3284de18e8a 0x1a8e2e186a3208b 0x3c226c8c6111b21 0x411e2d184e50986) (w 0x41263278a8b18d1 0x2a9453c81fb0ab9 0x118474a41fb827e 0x412e35a8a029d2b)) (q (w 0x2f8a826c3270169 0x3c22827c04b0b0e 0x1edc82750518bca 0x7e419c811b1406) (w 0x46e1db8a0b0a9e 0x1c5c64a85091e11 0x2542878db4a09f 0x413c11986fb1e12))) (q (q (w 0x104e2878412a09f 0x28fc0b2815f1c89 0x28b422a8eaaa0a7 0x282c60385c51c5e) (w 0x89c1db89db00f6 0x3c641db89db0d6a 0x492516c97102e2 0x15e462b4c07801a)) (q (w 0x27f451689fb20ab 0x276a516ca0b0236 0x3fa482bc3b72096 0x282c516894f0b02) (w 0x46e08d89fd166e 0x1be47e785f920a1 0x307a516c9ad0dee 0x28b46fa9051876e)))) (q (q (q (w 0x282c08d8b370f6e 0x28b66a2892e8237 0xedc4ed811b2095 0x3dd47c18f088237) (w 0x3c227bac15b1972 0x7e282cc5050a16 0x27fc50587b91ae2 0x7e63568a010236)) (q (w 0x1d6c2be8b370edd 0x46c4ff87b903f2 0x15f471141f99416 0x7e4501804b13fa) (w 0x46c4ff83b90f72 0x199a08dca0b166e 0x7e665c8b551df6 0x2fd23b7c41d19e1))) (q (q (w 0x191a59bceaf044e 0x33c62e18bf59566 0x1b2a6b8ccaf0881 0xa3c3f2435586aa) (w 0x3bee390806b0276 0x280c71187c51411 0x28241db89db0d6a 0x1e3c36a8d12a0b7)) (q (w 0x105420d89130f16 0x170c65689f90266 0x227c50089fb0372 0x4fc82d87470e92) (w 0x46c3b98a050c22 0x282479383b9129e 0x105420d8d12913f 0x27f43ad8ba693f3))))) (q (q (q (q (w 0x305a44fca09113e 0xedc4ed889f0e8e 0x1be4610489f9412 0x2a3a500ccaf0806) (w 0x1be46fa4c179da6 0x11046578a011da7 0x25c41a58c170822 0x2edc10c8227125e)) (q (w 0x280c40487fd18d2 0x1844793813f0d6a 0x15e42c389fd129e 0x227c08d8785135a) (w 0xcec4ed8a090f8a 0x110465789709407 0x1be466a8219044e 0x1f1408d89ad0dda))) (q (q (w 0x416e50483b9129e 0x27ec82d8df5183d 0x416e19d8a091406 0x4124175822713f1) (w 0x170c3b98ab519e2 0xd2c82d904aa093 0x28148248503125e 0x280c4fd833b13b6)) (q (w 0x3c9c1dc894f0236 0xd2c5f250499412 0x2ac449782190f1e 0x2b0c48d8dcb1b3e) (w 0x1f143b99049151e 0x46c50189fb0b86 0x282479383b9129e 0xf6c6bc892e9587)))) (q (q (q (w 0x2ac4463878f1b96 0x1f143b9891b123e 0x46c50189fb0b86 0x3e44fc50499412) (w 0x140c5fd8da505d6 0xf6c6bc892f0456 0x280c4fd87c5140a 0x1ec419d89db00f6)) (q (w 0x2b0c09b898f2092 0x3c9c3b983b9129e 0x28b25fdca090236 0x2fec67884f90a06) (w 0x263c8248b150dda 0x46c3b98ac3026e 0x253c50189fb0f8a 0x28b65048f270772))) (q (q (w 0x36646348d1d1135 0x84a561c4ff0c86 0x413c0548bfb8342 0xd2c11e8d79195e) (w 0x8ac4974cf1935a 0x4126113897119e2 0x21d424886b508ed 0x1ac0988f3b18ea)) (q (w 0x201c43d8c690306 0x140c32888cb1186 0x303c604406b80f6 0x24bc6bc8cf107b6) (w 0x18544c7904900d6 0x28b430386190c16 0x1f143b98a0513ee 0x27ec7938e9d0b86)))))) (w 0x253c03d811b1406 0xcec4ed8a090772 0x8ef 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(4,4058720597062372016160),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(24,515044718053547161499015979150),(27,8117540287059636330629),(28,544755279439118145865691381904),(29,98967322140813),(32,9003042556543971393685),(37,1139537711398584407),(48,74357461319984127709347991),(51,59847953106111429574983815),(53,9683530058698227154677410654384493344789119574033),(55,10330415394599735599109),(64,65287897906426778783719557),(75,66497856833787026402869381),(79,16980385975),(81,389300641935207681905832873525591345864708),(87,1040457422433755271),(97,62870046294216368882516103),(102,15717068780757343856017412),(103,4612109407375734775863),(107,139102516093015),(113,8302025724603659403412),(114,117661972979867),(117,9335092931777203462169),(120,11363649245956488470569),(122,421967749017621098016838501415330152333316),(131,1878069769794920477),(132,20771337599837721755763337266649415684),(135,6678478045741919027240),(137,7859209291242790887558),(141,136901278269492),(145,11363649242107862032389),(147,954862087519273109),(149,130857387475110),(153,1062184593820167800035664404501),(160,119998505593084561080967172),(163,40546078805587566226675590888072388756),(167,212945636025492529259076435972),(168,9150301217023463555192),(170,1108012517094187174),(173,9445872500154771898583),(174,9150409306713055330424),(177,74357461157846294518292615),(183,963870386419851397),(186,636377653753818643135878037672),(189,227806659927586938473215590408),(194,1153060608667254957),(198,6198808653876867432469),(200,62871706577752443885592712),(201,71938096822548198350643345),(203,299612320325443395514253123604),(204,389329884951174371177438964367626783047694),(215,140754468700333),(216,7563957791726800871560),(217,9076798003793396162710),(218,232751467765222564116929134614),(219,563016480183476255),(221,139103322169497),(223,9335079445721628975284),(226,1396146124611772457),(228,76472970819351584565772492),(229,1950087779065298964),(234,623997044435149728809328746659),(235,136351522816052),(236,16979255381),(249,10330604557878645956628),(251,876598),(252,5192853998655859000078849327472692),(253,1022612829911044034013405044761),(254,75566055071188231870718099),(255,1139547061610004600),(257,67405731727066671241920652),(258,139104060309673),(267,8191210140077751648279),(270,563017031751532604),(285,140753327743152),(293,77379554490089513994657937),(297,28317776298909169624835092882556359134184931999748),(298,548888),(299,222108194734179),(300,218259904036963),(301,41875671944170399535920279178701938843),(304,954842291477094409),(305,134155788198051),(313,10773348923201055662084),(314,10330424396850718212115),(318,1139536614974202029),(319,1062975419295572101),(321,810742502202318980),(322,1121523314164293729),(323,115465919339354277517312063),(324,33551602663459632861003820),(333,10847144907794660253702),(341,819750800968704134),(342,1035923583082487942),(343,1035927981531652230),(345,851279296895164548),(348,2793753),(350,1153051260938952849),(354,224307217989731),(356,1071983720276615343),(358,213861857525859),(359,1806001728584532012),(362,1387177408666705956),(364,9445795929614452318384),(365,1720442134777831503),(367,15385039467769401614361),(368,102266259734690),(375,140752924811429),(377,819741999438700567),(379,73753182891143742128193677),(381,515044718533180521813973803150),(382,9335047913926496256052),(386,1720545485649223727),(387,9335169515514951745656),(390,1396146124410445839),(392,4503239674595318867594980774559892),(395,126941269622481847775969294),(397,860289795288826018),(400,77379554463065167384281233),(406,139103590695076),(411,7674633752569565028488),(412,1139536064345866327),(413,98967388880948),(415,102266460979345),(426,2150098842696874520912291057254404),(433,100067639189659),(437,1866130252360779871084523250941964),(442,1265562078530912276),(444,9335183031809378451618),(448,11363649242107861958661),(453,12544222866021097775172),(456,117659019452502),(460,84116263829544),(461,1855536378965319712),(466,139103724937380),(467,216060880781411),(472,8117414156583860125844),(473,68725181423645),(477,10330361345906179227665),(485,1270082716897075218),(490,1639370194458083372),(496,1711436584052023325),(504,103915996954786),(508,1139514621721690274),(509,1139514621251829917),(510,116559507660884),(514,9335034403677772824780),(516,1139547610425786455),(519,1135011022027219100),(521,1153060606586519697),(524,37480611392548597034950684),(529,1126003273486491802),(530,105014904504479),(531,15238051037014668353623),(535,8523220018653901873302),(545,80273342496835),(547,188022797295683),(550,887298196832829572),(551,896305396087570564),(552,950348591616016516),(553,124804368744580),(559,12544240884268098854917),(564,116561924366468),(565,125358017388676),(566,125358554259588),(571,855782893300752436),(573,74357129229057803783684231),(576,125355601133596),(577,126457663250566),(579,6937425968303602832920809016836116),(580,1387141674538803220),(585,9445809440961949302944),(588,77380587521266241387331744),(589,15053020595190753755202),(591,923326993851793540),(593,932334193106534532),(595,32947139744644019507281964),(596,986377388634980484),(597,119860593524899),(600,1585320401457225760),(607,9887945740058032709636),(610,1099004218328096973),(617,71334740861516989099909265),(619,8522940745441641685017),(628,7637744766371566289032),(629,38386103597323469354081110995491799172),(635,1040449725315408017),(643,9445872493553876459677),(646,1022569303526504009374862876676),(656,14351972260597132320786),(661,968374535534575763),(662,8080475631340185878675),(663,74357461319992923332534415),(668,139103590695108),(674,990910679573102740),(678,1396149973036736534),(682,6288156113455150677474847945580594),(687,1153060609405583580),(689,1751936540138848260),(692,1396146123605008409),(694,999917878962077846),(696,69823804983961882663182534),(697,11363464594523139842073),(708,1099008066954502340),(715,1585320401255948368),(716,12986944727088527310875),(719,1878030185027371028),(720,1891562427138105370),(727,1139534415213011077),(731,1153048512160194736),(735,1639370194458026028),(736,5192915885985383527864351333802141),(743,77378189223836085262745759),(747,129757741613093),(748,4612122914324513988628),(766,5192923329947888899567644306800796),(767,1135030266232471708),(768,9076798002144061571207),(770,1585320401456832529),(774,12986944727088862855199),(775,3579060206902641426454),(779,12986944721041146249247),(782,1540281106178498585),(785,66497856775239681491230860),(806,57429843203460139597349006),(810,9445804952207943655600),(813,544953148775776276),(824,1121517267924459668),(827,1711436585126035516),(828,1022576255403432186992226877477),(829,9445872502351714459810),(832,139103322087600),(836,129757741613220),(838,139103590449315),(839,3456759802112509794809503356636015011421011972),(841,77380587570814082551775394),(842,6862963503626974257287),(845,117661570228358),(846,131404995559591),(849,940937193163787259717503000608),(851,18135916674775919785852948),(852,16980418723),(863,959367336615452819),(868,945889561694426729069674815510),(869,2150098843603716459575852614696964),(870,1711436585125765173),(871,138555311210682),(875,1648378493358686254),(885,1135037413527748780),(890,77380587633871626173907101),(895,131407076245678),(913,1927607717301207090),(933,77380587570800888412184738),(942,1103503968993730758),(951,27808430045344575414018068),(955,1711436585125773371),(957,210013029638203),(961,140754200223957),(963,108312969494662),(968,1139547610896007344),(970,1396146124611698719),(972,9298167940976408625307),(978,1153060608667254972),(980,12618009843414641926169),(981,391859900516810783),(985,1720435537103675423),(997,138553766936617),(998,68727597662268),(999,1769950938648330244),(1000,1787965337157812228),(1001,51509734935509093791522631834990166022),(1002,124824616366432827151122451),(1003,1823994134176776196),(1004,1842008532686258180),(1005,75566866777478066511241399),(1006,15385147558008749203476),(1007,13023815693936053395461),(1008,4612100396326377136148),(1009,3547445),(1010,1265541735216627734),(1013,1751958533056086060),(1014,1769972931565568044),(1015,980554900497293909559236362269),(1016,1153060606787821713),(1017,544953148775776264),(1019,3252503),(1020,421964425907086625676175469955228434079750),(1021,3350807),(1024,3449113),(1026,3514649),(1027,3547417),(1028,15238050989730165088281),(1031,3318043),(1033,3416349),(1035,3514653),(1036,3547421),(1037,3383583),(1038,7932987261437885997188),(1039,3514655),(1040,9003002018649833898131),(1041,3318049),(1043,3219749),(1044,3252517),(1045,247607956756593339174915981316),(1046,3186983),(1048,3252519),(1049,252559716987521837668862312452),(1050,3350823),(1051,3481897),(1052,1121518367436087446),(1053,128452426897000134244352014),(1054,14352044320389790793794),(1055,1783483730447679532),(1056,14499618272979467206722),(1057,1819512527466643500),(1058,1842030525603495980),(1059,14794766178158820032578),(1060,14942340130748496445506),(1062,31131869222122384531832839),(1063,1585320401322639391),(1064,16980222109),(1066,51177427936563469212387987541813526534),(1067,136903425425448),(1069,3449143),(1072,3547447),(1076,3187007),(1079,3350847),(1080,186922681524277),(1081,1121527164602957921),(1084,8191327264457945768071),(1085,3449161),(1086,3481929),(1087,3514697),(1088,14647120165776485146642),(1089,14757823148216879308818),(1090,14610298737421724516418),(1091,126035128804232467466305562),(1092,11363757329598631878681),(1093,66526292500535),(1094,9445872495206566863053),(1095,67299104108408413215215053980158861333),(1096,9187491976835109216406),(1098,12544222866021097381908),(1099,1540282755714834454),(1100,3210003713942242959385),(1101,14647012062339038109700),(1103,972876483612385332),(1105,37782695435645196773670965),(1106,1139536614907412668),(1107,9076811516241478590614),(1109,1878068121400131634),(1110,124825354434387697194942468),(1111,1945622115810689074),(1113,7932955736241568268438),(1114,3318111),(1115,544953148775776273),(1117,80273342496875),(1118,756685010740740136),(1123,3514721),(1124,1026900988382969956),(1126,954843394345042004),(1127,1134987379439861884),(1128,963850593599782998),(1129,819735405523927094),(1130,1035908187637710950),(1131,544758907139085345617897300116),(1132,1139548159779504309),(1136,1153060607526371541),(1139,684627416702812184),(1142,1008886589873487968),(1143,227056332455986),(1144,810728206269186100),(1145,657604719426961424),(1146,1878069770868924493),(1147,1117012568181407864),(1148,1040457421293019302),(1151,4464535452037144829977),(1152,8523413693229625057414),(1155,5192910944804286691784377194242141),(1156,5838921759),(1158,84930433299070833855250452),(1159,562997785868541983),(1163,3137877),(1164,1153052361860325581),(1169,98967321780276),(1172,1153051262415405230),(1173,1117018059967356969),(1177,945889561694751009135110316114),(1178,119998505593084561080893444),(1188,77380587629368027217887400),(1193,571993285661066193087746924678),(1194,125354929758238),(1201,12987070831177568067609),(1205,7564052382712339865754),(1206,9076653868810755031091),(1210,12986944723789992796192),(1211,125356540370998),(1220,1002816059063645395572853194758),(1221,8781690628261239111814),(1225,42540427881791579919349884147113296024),(1226,711649014467035166),(1235,15436415097),(1237,83572547723273),(1239,15237433991081509568534),(1241,125358553636948),(1242,76473561142190686250369192),(1243,9445746397716005191887),(1244,121510263562405),(1246,3209981195944106106905),(1248,66498779238544706425299091),(1250,28412966877236173660692500),(1251,15302156409),(1252,1396149423549374502),(1254,10330568524683177787400),(1255,125356406153268),(1256,138553766936697),(1257,1026940575633997924),(1259,1540282755445891091),(1264,26296424243129542303277076),(1271,210015110160455),(1276,32038858784290777862602780),(1280,633901470964173109070872723613),(1281,959365684730273844),(1283,983018085378861543177427558404),(1286,1540287703248683030),(1287,1697908740726382630),(1294,262474118076930293647676858374),(1298,9445872506201682968733),(1300,32039670540121858879045636),(1301,981901280825409620),(1304,27808430103891370167156756),(1306,27808430103891370167140360),(1307,15385147574503235821645),(1308,3579051193653321211912),(1310,1116972980930379896),(1311,69823657410009289765077124),(1312,15384967400829514850324),(1318,62871190005867435479146638),(1325,9445872513349314060476),(1331,170982246170686),(1334,15436906617),(1336,188022595969046),(1340,15237433991081509568537),(1344,9445804952208077619345),(1346,26297272838395678129823769),(1348,1540287703718486098),(1349,2892057),(1350,29319919527889374464344072),(1351,210015110283326),(1352,1720443783440949279),(1353,1540282755446382614),(1354,6383316631413488566420),(1355,15385147574503101579341),(1356,210013029818430),(1357,28412966809682178847457300),(1358,28412966809682178847457288),(1359,3800466176179530096665),(1360,108313439240333),(1361,11363577188362450542617),(1362,3383639),(1363,3383607),(1364,2547993),(1365,18740379584583234373206036),(1366,25691961310803128658108438),(1367,1720443783642275871),(1368,3416445),(1369,1589839396126556220),(1370,37783433354953239219109968),(1371,37783433354953239219109920),(1372,15238051037014467027031),(1373,14647106643980540108804),(1374,210013231210558),(1375,138553901154425),(1376,28412966863725374375903249),(1377,46525130028079125374589126679793573913),(1378,9445872510600803483816),(1379,8302039248048467902494),(1380,1540282755446104086),(1381,11437373172956055117855),(1382,1531274456680013844),(1383,138555176222760),(1384,3383679),(1385,1121523316177797284),(1386,1121519467081941204),(1387,391851654179627039),(1388,1067452076055625780),(1389,1067469668241670228),(1390,141303955292256),(1391,1261025489527685125),(1392,1139534415481462938),(1393,56497869158021764166160151371535556628),(1394,1391626030229389320),(1395,1116981226327769118),(1396,2531613),(1397,274854729019115366590001463342),(1398,10268639272),(1399,37222724788103240020365959704943403144),(1400,7674624745369370738828),(1401,3137889),(1402,1724931989905735712),(1403,1544781406935744532),(1404,1116971880478351369),(1405,1153060609539883224),(1406,1153058410315129045),(1407,207266129887294),(1408,3449141),(1409,116561924366501),(1410,3416405),(1411,29319919527918515348176916),(1412,130307430326419),(1413,3121273),(1414,10268098600),(1415,3624206360),(1416,83570937102360),(1417,8053391384),(1418,210015110414430),(1419,3449173),(1420,1866192158128120523177374324523020),(1421,25692699171557229121929221),(1422,125359358943328),(1423,14094852763866106617878),(1424,26296165957179615255666708),(1425,2891897),(1426,16710934552),(1427,12147032088),(1428,210015110414398),(1429,2531449),(1430,2793593),(1431,85764591550488),(1432,9445746396616225054880),(1433,544965795038658580),(1434,1387138925356941332),(1435,240188780772717478332772622361),(1436,1153060608197492924),(1437,139104663568468),(1438,10268082216),(1439,136349642727448),(1440,544988887534665760),(1441,262470492037476332793191841836),(1442,1153060609606852796),(1443,1013402285939949598),(1444,3088693),(1445,1013428127954018461),(1446,544983389372465174),(1447,14094708639879320035353),(1448,9445746394416597434527),(1449,3416373),(1450,9445746397714998100125),(1451,2793781),(1452,3514709),(1453,810736453881167924),(1454,1540284404713701427),(1455,3449209),(1456,9335065933273747423377),(1457,544983389372448788),(1458,68010047053911997807755400),(1459,1013428126947205273),(1460,1139531116677685405),(1461,262472607989607468980878123028),(1462,88254721089133026606358532),(1463,77380587521269540660576461),(1464,68009604521225754697244822),(1465,7932901679850289528979),(1466,77379554463061318557016224),(1467,1153060608197550268),(1468,18135842811238431282331656),(1469,14094852755069543628822),(1470,703187724824897537175839735820),(1471,11363577184513824161817),(1472,3121461),(1473,37783433305389451108917273),(1474,4612122896731656658969),(1475,9113547359708362563741),(1476,1391681012522254396),(1477,1711436584387518493),(1478,9076870067985174937806),(1479,208919893876828),(1480,208915598770236),(1481,1121512861085368344),(1482,1153060609606721693),(1483,554661822473859659052858130574),(1484,34714098371530974360876913147404806476809793323014),(1485,74357940935341591244529842),(1486,4612122896731656716317),(1487,1540284404713799750),(1488,65894242622850078675615876),(1489,1387154318989631508),(1490,11342381080),(1491,136905708437720),(1492,136905574113496),(1493,136904701575381),(1494,3449175),(1495,3137879),(1496,262470492037476332793527459884),(1497,3137847),(1498,4501428926438655279142),(1499,10330613552982870114321),(1500,28412966863738020437475350),(1501,1139534415213011140),(1502,968373436358566035),(1503,1139528917520195737),(1504,37783433305410893599178784),(1505,1387141674270367780),(1506,1711471770639220844),(1507,9076897086833086128283),(1508,27808430157955459302195208),(1509,1116994974048518160),(1510,9445872502354264948909),(1511,1396149973036736550),(1512,711652310518587416),(1513,4501442454832206561312),(1514,74357940935341591244529847),(1515,4612122918174146879519),(1516,3514711),(1517,2810167),(1518,208915598770268),(1519,12544222866021097578525),(1520,9445872510600199127202),(1521,1153058409308528856),(1522,1153025970023956541),(1523,77379554463065167451390111),(1524,4612122897831168360479),(1525,125354526449688),(1526,6288235297788053268561628361850898),(1527,138555176222774),(1528,37783433305411993916112928),(1529,75566055071195379098968221),(1530,37783433305411993916276796),(1531,1031448573777313925),(1532,9445872502353862238414),(1533,67103463518288104782012558),(1534,100067437764742),(1535,343040685466027991641699281211697637982344),(1536,28412966809694825110355993),(1537,1117012568046501967),(1538,66499000599473590939918484),(1539,6641530511650192507015),(1541,1531279404817883156),(1542,1531279404817883218),(1543,810733700538114069),(1544,37783433354946641343717405),(1545,4949474988139360190908788021829652),(1546,1121526064957112516),(1547,4612109404625277739030),(1548,13909259409475521249300),(1549,9335174024613211054177),(1550,1153024870445277344),(1551,125356406538292),(1552,9445868003702573760684),(1553,113260906021007),(1554,15089733919008555704326),(1555,67102393593621030745907350),(1556,1540284404713824326),(1557,14020088513049064480837),(1558,1531305793096949828),(1559,1639370194458083389),(1560,66497856896837421320347788),(1561,11363577185613537116185),(1562,1711498158918287452),(1563,12986944728738130296861),(1564,2535603290470436149120139872378900),(1565,4612231013362102345748),(1566,1711436584052219964),(1567,15385147558010427047996),(1568,2531609),(1569,3136194219649335025689),(1570,3579051186508106293273),(1571,1261089810957910024),(1572,544988887534764064),(1573,92368640614409),(1574,415995608905956769868378538009),(1575,14647097636781151133702),(1576,29319845686869884097691656),(1577,1540287703248265241),(1578,26297162157928486757777430),(1579,139104932790487),(1580,66526158282805),(1581,12581062293378654568473),(1582,27808430166941764950343700),(1583,9445872472663491076253),(1584,102770058275970783923052564),(1585,1396146124611698710),(1586,762648444787333532176175505428),(1587,1540278906014556182),(1588,1261030437799796758),(1589,138549740404837),(1590,10330415389651463372805),(1591,125358553333801),(1592,77380587570801439376122018),(1593,62870636653085369849487502),(1594,32039855016569794759639046),(1595,14094852772111974023247),(1596,125354794885148),(1597,9003002017000365522965),(1598,125358687567913),(1599,963862685744357416),(1600,105011750051950),(1601,1396198901304148006),(1602,999917878961578119),(1603,125358554021972),(1604,5192923323296841257563603413942417),(1605,26296424243129542303227924),(1606,9003042556543501901988),(1607,119996218070701037062397972),(1608,9002984003701568995476),(1609,8523409190731656716435),(1610,140753461944496),(1611,69823731201487537983512728),(1612,33551491928950896100589612),(1613,12544348967910376710169),(1614,41210530509533317509903960959219826808),(1615,4612068869479248314397),(1616,1121523316177813670),(1617,66497856833787026402869393),(1618,8523409190731657134287),(1619,9076811514592278274246),(1620,9150553435095270719608),(1621,8302025728451950051468),(1622,3468402264857574031380),(1623,103915527094429),(1624,819743646491574288),(1625,210014103625815),(1626,12986944728738600050713),(1627,1720443782971187231),(1628,9445746394417134690464),(1629,77379554476576516559077533),(1630,9150404802561591402581),(1631,8301971678658546483336),(1632,66497856896837421320347796),(1633,14094852763865636397081),(1634,1040457421293019305),(1635,9003042556540749947013),(1636,9445746397715736690841),(1637,1040457422433992870),(1638,4503227301542266204636248473313425),(1639,1153052361591742640),(1640,9445872512251077689532),(1641,1153052360450637933),(1642,4612181467719021535264),(1643,139100905914530),(1644,1108016365720871110),(1645,9261364533069014925476),(1646,93694038664124370534998037),(1647,1135032458745126981),(1648,1720443782971244575),(1649,8302016732800855900200),(1650,1396149973036507155),(1651,1585320401255530525),(1652,1585320401255964704),(1653,10330559504839942021139),(1654,29319919527918514005606420),(1655,127008761110703),(1657,77380587498728999716487330),(1658,139104060407965),(1659,1720435537305067551),(1660,15385134050509878386741),(1661,9150589481488032718968),(1662,77380587638366978658607266),(1663,208915598762076),(1664,1261023840260243473),(1665,53199119357155448965939336),(1666,309514329408786528776199782420),(1667,210013029621791),(1668,88521222373392),(1669,11437260579116744433689),(1670,154489571754046),(1671,12987070831176964505632),(1672,208924121587772),(1673,32038784983802034472189980),(1674,1153024870512328767),(1675,262472003526792244406432153644),(1676,1121527164602982598),(1677,14094960845859116965966),(1678,10330559509787811454981),(1679,1711436584052031547),(1680,207266331328604),(1681,74961555258889419034435704),(1682,9150553421901131186296),(1683,4949474987839121394242693149343949),(1684,626471413061253001856599474333),(1685,1261089811427696648),(1686,15089819494550180372486),(1687,544953148775759880),(1688,77380071066480321991770272),(1689,1139536614907355305),(1690,141299458998326),(1691,15385147560759206117436),(1692,25636462686),(1693,210013029621815),(1694,9003002018100078477460),(1695,14094897806459651350560),(1696,1261030437799796756),(1697,3456759802610970293228846808983953707041439748),(1698,140753461969041),(1699,18135842874288826065534996),(1700,9445746396616023728281),(1701,4462669911486872354917104068214924),(1702,1108012517295775942),(1703,999917878962077719),(1704,74356870862035935812698271),(1705,9113790571682171748500),(1706,1720442134375030846),(1707,210014103363639),(1708,56826646987983072070380302455355416580),(1709,1040457422299537541),(1710,7637744768021773295756),(1711,6641530511650326749316),(1712,140749300408401),(1713,269902968788186869195566759980),(1714,51509734994936261081140763764432666646),(1715,76471494859125663271723153),(1716,1013431976714698909),(1717,981902380337037398),(1718,136354743648297),(1719,15302303785),(1720,77378263010813479612579997),(1721,9335169515514481582200),(1722,15237433991081979469849),(1723,614083549412826601206813065336),(1724,1153025970829254801),(1725,64381498707634834069553192),(1726,67102725648525156399890567),(1727,450664581791616781401574342664),(1728,5192923330552646988809733282431138),(1729,14905446626656480772125),(1730,1400688210098970655),(1731,977398225181523992),(1732,73752887684684622807072900),(1733,9150292209824074612856),(1734,30831298194880434066735108),(1735,125358352932996),(1736,4612122918174616682528),(1737,4612122918172804513823),(1738,1026940575633998021),(1739,14942340134597927993410),(1740,14610298741271156064322),(1741,1135000023151853592),(1742,9187519006128649609381),(1743,12987070831177568526368),(1744,12483698850),(1745,8032705744873831698109764559454240),(1746,29319919473846178935898120),(1747,8523395679381877997718),(1748,9297978721614351212598),(1749,66195625320336024197562508),(1750,74357461319984127709347974),(1751,14020088513049064284205),(1752,4501501003276764282912),(1753,62870636662092569238446220),(1754,7674633752569565028492),(1755,53198639737299335484866695),(1756,11363757328498919055401),(1757,7895918079571503816727),(1758,262463237744553761983627837444),(1759,130307430326404),(1760,1477290084553752584),(1761,1071983720276615337),(1762,7674638256168252850309),(1763,9150566960191495512184),(1764,8707899145068238733486),(1765,1585320401456799761),(1766,549707643026093256057979797638),(1767,9335178535360133865692),(1768,14905446627756126617644),(1769,1153060609606852828),(1770,130855843766437),(1771,125907840303268),(1772,1153047412648550576),(1773,74357129233564152391721113),(1774,57430433512784046031290513),(1775,609136020532996765652402487430),(1776,139104663568484),(1777,1008898681883779112),(1778,1099004218327867565),(1779,1008926177124515936),(1780,1099008066954502308),(1781,1121526065091354820),(1782,1121523316177084485),(1783,6752265023136403062824),(1784,9076770979996407218326),(1785,1540287703718486038),(1786,1121527164602982497),(1787,2150170653798360943369593620054020),(1788,10810269458237556883522),(1789,9445872506202488479932),(1790,68727597809726),(1791,1531276106215890964),(1792,9445588753034396278929),(1793,12617964804669589348377),(1794,8486204919017993150497),(1795,56497869158019043824780075127055523860),(1796,1013431976714698912),(1797,549495783079452719),(1798,1153060608197394608),(1799,11363649242107862130708),(1800,999917878962077875),(1801,20771398479259925572409333558976823340),(1802,3136194219649267900441),(1803,554009278781251606),(1804,75566940623003906559590578),(1805,7822122094977765023765),(1806,1387141674270367764),(1807,1121518367436087431),(1808,2150158273189152981948456065581074),(1809,1153058410180960472),(1810,954848886466486293),(1811,9187491980684071469216),(1812,9003002018649834406021),(1813,9187469459386929922181),(1814,1396146124410314774),(1815,12544222866020157857817),(1816,9445746396616157954201),(1817,1477295581440802824),(1818,1013431426018943123),(1819,3375225),(1820,2150173130585465956269840052797468),(1821,1396146124611641369),(1822,391859900516835359),(1823,549710667369995814319500083332),(1824,51177306242105847302383458256748167174),(1825,299613529620373550697803882517),(1826,609133602681357510002217107588),(1827,3539065),(1828,1720443784515035223),(1829,12544348973408069525524),(1830,8781690634858510205062),(1831,10330307299411780313096),(1832,15385134050510482612274),(1833,609138741169542762573115752582),(1834,135255434117283),(1835,1153025970829385888),(1836,188022327492687),(1837,139104127328388),(1838,1040455773166313607),(1839,11437373172956055117849),(1840,1585320401323090000),(1841,9187491980684071469213),(1842,633893310161393813069164175510),(1843,1540278906819698713),(1844,11363577188362316300317),(1845,1585320400316006429),(1846,10330559516384881221654),(1847,8523368657784919343254),(1848,9261364524271848161428),(1849,126454038732824),(1850,75264081897717705106325636),(1851,1153060608667197597),(1852,69288159468272187665677615170941239302),(1853,1000348642941646050462498267156),(1854,71938724074897649618436255),(1855,846844681832268992830538719254),(1856,77379554490089513994674321),(1857,1108016365720846375),(1858,1139528367697477686),(1859,37783433305411991298637853),(1860,9334863232799689334808),(1861,11437260579116945760281),(1862,9076770979996205965462),(1863,1108016365720846471),(1864,135255433986211),(1865,77380440032882045167894676),(1866,8449622214436684669076),(1867,77379554481079015601078406),(1868,9187514498681872752846),(1869,74357461301979076927676551),(1870,563003285574426679),(1871,1035927431439761432),(1872,10330316306611035054088),(1873,1139528365549494324),(1874,136905574064343),(1875,1261025489527685137),(1876,10330559516384411435016),(1877,9334935305786890158132),(1878,125354795540508),(1879,12618009843414642122777),(1880,123709823844497),(1881,1031444175731146949),(1882,116561924366485),(1883,73753182891143742128226472),(1884,15385134050510213890067),(1885,8191210140627843072027),(1886,37783433305411991298613273),(1887,819750800968704151),(1888,77379554490085665703985309),(1889,8117414157133615939717),(1890,129757741752483),(1891,1711436585126027349),(1892,11437445230550093021225),(1893,1652879341253935148),(1894,88517128732700),(1895,136904633532440),(1896,1153060608197492932),(1897,1121523316177625185),(1898,11363649245956354228265),(1899,126457663250575),(1900,1531279404348096532),(1901,1540282755446333462),(1902,1387212592636117012),(1903,37480611392548597035008028),(1904,9076838540037124972679),(1905,15053097165180512075842),(1906,117661570228367),(1907,66498779238544706290983045),(1908,262474119626695511910847709250),(1909,3689794720588882346055),(1910,1139514621787815964),(1911,119688268305299409180672066),(1912,9039904516195933970589),(1913,68009715161141307633746065),(1914,1711436585126035507),(1915,93702598165064096694992915),(1916,88517128732696),(1917,3062407236757427003399),(1918,981897982156128310),(1919,604183656060532902276514807956),(1920,1135026966690889852),(1921,1035947774888738918),(1922,88521356574736),(1923,1012748896604056054748563283989),(1924,981897982156111924),(1925,1099004218327802025),(1926,125907236135076),(1927,125907236135081),(1928,981897982156013608),(1929,6715425574331791884309),(1930,8264952076524132671509),(1931,125358553489492),(1932,810733705034899477),(1933,1540278906819895303),(1934,1040457421158785193),(1935,53199193144132843315757192),(1936,13909236891477518524436),(1937,540419908405385789073630399235132445892629),(1938,6420241645857945133211),(1939,16710549556),(1940,136354743648359),(1941,9039760383413524357277),(1942,1396220891536728102),(1943,10404391531424638009371),(1944,74357719596934550942761128),(1945,105015642783906),(1946,10847144917140509089798),(1947,10330568524684251570196),(1948,37783433354946639397535773),(1949,15089819494548301324294),(1950,15827698275141298602004),(1951,125358687854678),(1952,11363685274753373192237),(1953,9335065933273747808416),(1954,4503148070659668846165739286274198),(1955,6247705145133938837241673724141572),(1956,7870337527507329603326250598998020),(1957,9150287705672744869909),(1958,32947139568993738032529436),(1959,4612122915425703084052),(1960,1139536614974136489),(1961,9150598491985956544632),(1962,633900261816938506417595457656),(1963,9150598490336890331256),(1964,9150598493085333971064),(1965,136354877866085),(1966,9335065932173363380383),(1967,1121530463137833176),(1968,8412372896833289904169),(1969,11474266673745844420628),(1970,1139548160047980764),(1971,73752924623208215871783044),(1972,1108012517094113391),(1973,1720442132025958439),(1974,9150657026134043983974),(1975,76473265994285508441243817),(1976,74357461319977529968500898),(1977,76473819464162810965336226),(1978,633901772974213054942042914868),(1979,1261021641035644935),(1980,1540282205959020614),(1981,633899053297005844492358942888),(1982,126037158072189611890327607),(1983,1396207697397170198),(1984,1013426478418272388),(1985,9445746396616225038496),(1986,66499000473372251483439244),(1987,29319845718424220560728084),(1988,5756068766866458976280),(1989,9187519004480455884934),(1990,136904499298328),(1991,62871780364728738858016904),(1992,9335169517714511872120),(1993,9150661540731674001528),(1994,1139536614907412644),(1995,1153051260939264175),(1996,69822218365786218780942486),(1997,609136020754362200886062203079),(1998,10939588632),(1999,1153018272368025661),(2000,1531274456545533971),(2001,5071072874953927396989990335668381),(2002,126457864577158),(2003,1139541010671747231),(2004,140753327489135),(2005,77380587363618262116221088),(2006,9445746394417134698655),(2007,125354594213940),(2008,4612231013362437890068),(2009,98967388323864),(2010,11342733336),(2011,136354877866025),(2012,73753182891143742128267432),(2013,1013427027301343385),(2014,77379554490087315038904480),(2015,1139547610292060348),(2016,126458870366249),(2017,549700692145365843807275499662),(2018,126455112310824),(2019,77379554490088964776173728),(2020,126456051449897),(2021,77379554476576516559511712),(2022,126454038077464),(2023,77380587606836831250038941),(2024,208923115102300),(2025,1013431426489106595),(2026,67103463518288104782012566),(2027,11363433067675876753413),(2028,626471413061253009003425054877),(2029,126459138850857),(2030,125355600699432),(2031,9187491980683735875782),(2032,14942245541958624911366),(2033,77379554490089513927573649),(2034,633900261816956551602497642616),(2035,5192910944804508034723052925460600),(2036,1139547611298848984),(2037,69219305176161721517637780),(2038,15302197369),(2039,10330559516385485201430),(2040,116562259910788),(2041,75263934278738467018539165),(2042,563016480049299507),(2043,74357239927539943622721671),(2044,1121527164602835041),(2045,75566055071195379099197599),(2046,118779396986059571631013892),(2047,1026921331696631832),(2048,1062963875161890992),(2049,126455917781044),(2050,1035928530951389208),(2051,126456051998774),(2052,126459139350649),(2053,125354527105048),(2054,1153060608063275196),(2055,125359358738473),(2056,125359359328352),(2057,1585335794821341216),(2058,1108012517295841487),(2059,1099004218328064196),(2060,9335047913926496157736),(2061,9076784491345179041942),(2062,136904498921513),(2063,1589788262325731348),(2064,9261211365596405596307),(2065,1153048512159940783),(2066,5131999332532265356726569031352465),(2067,1261029338288168967),(2068,995412629462950021),(2069,633901773675207330396412051613),(2070,9445746394417000456352),(2071,6936696433976968110220),(2072,11363757328497979400217),(2073,77380034145971123476807814),(2074,170158797070203461017491916287379673071620),(2075,9076811514592278274198),(2076,9187491980684071469263),(2077,69219231389185426411004063),(2078,73752555643291296035217556),(2079,37222724788102937235504225288597864583),(2080,4612172453919945285661),(2081,563009332753899549),(2082,544988887400448032),(2083,1004424226965717044),(2084,5192846561342888313059643333287961),(2086,1076473571243581574),(2088,136904499953716),(2089,609136322985817104540134269060),(2090,139104932782293),(2091,136904634171444),(2092,1013429776953016372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2628954 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ebc43ac6d11f51 0x1ff45588ad10f16 0x3c22516c7730ffe 0x12b46ae81df0342) (w 0x3a478c8d990126 0x31a40c18d1d1136 0x253c03d8a0513ee 0x3c22604c619131e)) (q (w 0x81c0d08a4d0a1e 0x26b421280931aba 0x304a103c437086a 0x369c60f873d05de) (w 0x2f24155846f0aea 0x4ec1078c75014a 0x3a40bf812d0262 0x25c4049820703be))) (q (q (w 0x1da43b98c09044e 0x18f42c5876b0742 0x181c21b843300f6 0x109421586150c16) (w 0x2b0c4d68619131e 0x11dc2088435145a 0x253c08d87c50b86 0x27ec5048f270772)) (q (w 0x227c19d89db1406 0x1aa103c9f7140a 0x1854103892f0456 0x276c50289f70c16) (w 0xee44a785c30676 0x280c4fd8f271d3a 0x191a035ca090236 0x2ac4463878b1ac2)))) (q (q (q (w 0x1ac547891b123e 0x1dcc23b8411086a 0x280c4fd85c30f8a 0x305a035ca090236) (w 0x3c9a103c611027e 0xbbe504811b019e 0x346435080651d2d 0x2ff219dc7590ce6)) (q (w 0x19634f86a100ca 0x2c54376833b183d 0x4fc5498bd9123e 0x25c412683b71e4e) (w 0x46c17785b50ba2 0x415c1dc894f0f8e 0x153c504806b13fe 0xbbc57e89fa85df))) (q (q (w 0x27fc82b87590f8e 0xd52177ca0900d6 0x10941c2838905c6 0x2f8c82843558822) (w 0x27fc82b87c70afa 0x96a21bca0900d6 0x16c4367447781ca 0x2822367cbc70e86)) (q (w 0xae479b4769a0a2 0x25c4607876b9936 0x3cdc15c8acc913f 0x84423780609407) (w 0x218455283551c06 0xd5609f889d1126 0x36b4212816d16e1 0x39d40228a95001e))))) (q (q (q (q (w 0x14cc22a8c7515a6 0x3a407780fd06aa 0xedc33985171406 0x1f1c5aa87590742) (w 0xbdc0f2416d8482 0x19a437c8703195e 0x11dc0b685b50676 0x3c9c1d089db113e)) (q (w 0x1da43a38673076e 0x263c1208afd13f6 0x181c312861b0c42 0x1d6421b89fd05de) (w 0xee43e39057129e 0x46c3c2806b13fe 0x26b450289f71412 0xcd466b867a82db))) (q (q (w 0xd561b080e685df 0x10de3a98d271e11 0x176c81b80d90a8d 0x39746ad88f1086e) (w 0x19cc652875313b6 0x400c4e786bd0ebe 0x1d0a21bc5230aee 0x36406e856f0b56)) (q (w 0x13ac070874281bb 0x3742a385490b4e 0x19cc3af87530a46 0x3863af901481bb) (w 0x3acc275c6db0b11 0x3740708f090a93 0x276c72e8d5b11e2 0x26b480186bd0ce6)))) (q (q (q (w 0x407c328456f8ea6 0x15be2b789ce8b4f 0x10746bf848f0011 0xa2c37686190446) (w 0x332c34f898f13ea 0x253c2b3815f02c2 0x3432004c6730ebe 0x107409b81811c2e)) (q (w 0x5841ce89f482c3 0x6ac81085b282c3 0x150429f8eb30c6a 0x34ac2a545ab8a46) (w 0x2adc48285b5100e 0x282c36887670ee6 0x263c2d58eab0d0a 0x23c4070852302c2))) (q (q (w 0x19cc3a98e5d1ab6 0x2d020b0c57b129e 0x1ac435b8161091e 0x39746ad88f10012) (w 0x400c33986bd13b6 0x5862b7857b139e 0x172c2a5811112e1 0x23f4558878b0b6a)) (q (w 0x282c36887670ee6 0x123e3a98eab0d0a 0x263c30c822302c1 0x1adc291848f0b56) (w 0x23c400480e10d62 0x1af44ed8e5d1ab6 0x253c4e790030ce6 0x27fa004c56f0af6)))))) (q (q (q (q (q (w 0x372004c009086e 0x1d8c2ba4161801e 0x13d4826443782ce 0x1c403687d0891f) (w 0x16ae3a9846a8adf 0x19ee2a285470982 0x276c35e806b13fd 0x1d7c66c406b810a)) (q (w 0x139c2719003139e 0x1d8c6ed47699d46 0x1b647b789da913f 0x28b680189cf0d7a) (w 0xbf63b482fd0986 0x1da60b382350421 0x4112526c5910365 0x2a564ff85b509f2))) (q (q (w 0x10e45ee88751bf9 0x1c847bf48758822 0x3a401f85350582 0x32bc81781df0252) (w 0x2ec05e80a9025a 0x27d443a82130422 0x21844d68345073a 0x23f45588b05120a)) (q (w 0x24bc111898f0ece 0x2a5410c894f0456 0x17fc26185fb0b52 0x282c2da89fb208e) (w 0x2f649189ff05fa 0x2a4c016804f0199 0x2a9429a85330aae 0x191c46088bf160a)))) (q (q (q (w 0xe62027c5170c22 0xb82066c37f0d7a 0x3c3c08580e706c2 0x39e4d6846911e2) (w 0x4545ff83db0439 0x1d7c4ed81b301ce 0x1af405d80bf014a 0x144c80189cf00d6)) (q (w 0x84410783230ee6 0x27f40ab90470b52 0x8c40dc8171009e 0x282c27c8bd7131e) (w 0x3344fa89ff0b6a 0x130c2fd84a50b4a 0xbf42ff80bd13f6 0x27d42148210809f))) (q (q (w 0x4b409c813f131e 0x3c64112807702f6 0x16a44b88b3d129e 0x16d435e90590bbe) (w 0x1444497865f208e 0x27ec4fe8517009e 0x4b411288b680d7 0x2f659e894e8177)) (q (w 0x7e40d989710176 0x1ac3af86bd20b2 0x197c8018511125e 0x411c027865d0cb2) (w 0x13c2ed9058809f 0x1844591864680d7 0x1ac4ff85b509f2 0x13e027800913fa))))) (q (q (q (q (w 0x1c8428d86cb070d 0x2ee052820e80d7 0x15aa027c04f02d9 0x2fe3ad85790a46) (w 0x2bfa066c2330425 0x107409b87671c2e 0x42e3df82ee81cf 0xccc11e80a905f5)) (q (w 0x1864111864e82f7 0x39e30c80e683f3 0x3e8a177c34b1c01 0x1b84393872d084a) (w 0xfec3df8cf517c2 0xbf622b838a85f7 0x3332143c2870f61 0x13ec323438b8466))) (q (q (w 0x13c33343998c2a 0x28a429943fb8cd6 0x34471045a581fa 0x11fc737459b8b36) (w 0xd2c3e48a808cbb 0xde08c80368cbf 0x2d92004c00902d9 0x3642274875822e)) (q (w 0x20e605f8e1f1072 0x2dca0b6c76502d9 0x186465a48b78352 0xc4c3bd842091e3) (w 0x21b43b987b1162a 0x1f24816486d9092 0x2a562f18bf29503 0x3c22561c015180d)))) (q (q (q (w 0x3e12566c62b0c5e 0x8ac7534aff8bc6 0x1fbe6cc87ee9647 0x30c25a0c1ab16e5) (w 0x2d96199833f195e 0x2f263a984671a79 0x15e471588390ce1 0x13ec30b48398a46)) (q (w 0x4d43e888850c2f 0xc8c05a4bf3825e 0xc8e3b98e86816b 0x40c5d1cba317bd) (w 0x230458288cb0fc6 0x301e6c3854697ff 0x11a2604c6731ea1 0x3ff260fc03d0996))) (q (q (w 0xbc418d4c3181f6 0x9c59942f1879a 0x3da218dcc6d01f6 0x308c10643cd8516) (w 0x326e1ae819f0726 0x25ea65acc4b02fd 0x27f4666c95901ee 0x1dec1898eca99b3)) (q (w 0x186c6598a8f050e 0x4d43e84cf18ee6 0xdec020412f825e 0x347612e83a49a1b) (w 0x1c0638087030cc5 0x3792695c6bd1479 0x11fc7704d618eaa 0x34843b34d7f8ec2))))))) (q (q (q (q (q (q (w 0x58e3b081629a43 0x369e4ab81d912b1 0x376e4f181d913c9 0x327a6f2ceb30d09) (w 0x1d4c6f24e018a2e 0x293c0ec8a5c9bcb 0x13442658dea9c3f 0x14642de88868997)) (q (w 0x176c2f38f10910f 0x39761e08f4c9c43 0x393a190c2510641 0x1ba40c24e6f81ee) (w 0x16244dc83a4830b 0x144412546e98db2 0x26e63a98e188497 0x38661c28f35070d))) (q (q (w 0x2c522d2c5a50a75 0x3a5e5478e878626 0x179e2ed85e711ed 0x3fa20ffc74503fd) (w 0xbb425f4ea78e8a 0xd861b088b685db 0x296a25fc23f1de5 0x14a47fb48b78f72)) (q (w 0x2e9e3a38ba694b7 0x405a765c5831fe5 0x148c7f54ee18e8e 0x35463b18d509de7) (w 0x2a5243ac58510e9 0x1aa467e4a958a4a 0x26d63a689b48d53 0x25225f0c7bf17c1)))) (q (q (q (w 0x1efc28349498e8e 0x33f63978f728a0f 0x414a2b8c4790ae1 0x10a43b44f358ebe) (w 0x39763608e5c8ed3 0x31c2144c6c30511 0x1efc5624c718f7e 0x5d63cb8174958b)) (q (w 0x183a3cbc6d91edd 0x9245b2460f88e2 0x24d6223893496cb 0x40aa3a5c7bf0e95) (w 0x111c0a04f4d8f7e 0x7563a481d48283 0x51a223ce911b01 0x41458d41478242))) (q (q (w 0x213609d884c9637 0x1aa3fcc2550ff1 0x34e4436406b8892 0x137626e8bb08893) (w 0x1b1c3628f7d1435 0x259c7908a2090db 0x3fc5054d8183b2 0x25b44554e9192ce)) (q (w 0x2d3447e8411025a 0x145c3b387731bfa 0x3c3c7cc89a492db 0x2d3422a812d0272) (w 0x3314237829f16c6 0x3ba2790c1d913b2 0x25b451b86c50896 0x2b4465988fd0ee6))))) (q (q (q (q (w 0x23ec55285570c42 0x108a225c5170ece 0x108e3c08caf034e 0x18f43e48ecd0cd1) (w 0x1a8418c8f308aaf 0x410464f43198e26 0x14b61af852c9967 0x3a427a8c3a91d21)) (q (w 0x1ac47814f69872e 0x3dce35889809edf 0x23be4778ee91155 0x1d5478e82791ecd) (w 0x1bb44b64ee98ce6 0x33146e1876108de 0x31d46968b6292db 0x186c4b6886d0936))) (q (q (w 0x145c4998a3718ee 0x31641a9871f0e3a 0x23ec5688aa511fa 0x3da4790471d8ece) (w 0x28841d1871f9b36 0xa8402281d90e3a 0x1c76298800d1dd2 0x1bb41d1844b0e3d)) (q (w 0x33146e1876108de 0xe8e33a869103b2 0x3964499861b1091 0x22ac5528ad104ae) (w 0x23f447d8a370897 0x288450d87730ece 0x76438e83a3000a 0xa8433a86910a2e)))) (q (q (q (w 0x28dc436844a8747 0x1dcc3b388fd11f6 0x112e00286910a2e 0x3c1c77b8e7916c5) (w 0xdfc002834f106a 0x3964482886111fa 0x145c3b388fb154a 0x2d8c1da8e908e3b)) (q (w 0x33e43bc849b08ae 0x2a9472c871d058a 0x145c3b388fd11f6 0x141588675008a) (w 0x112c0ec8a8306fe 0x3ba415086750d22 0xdfc1a78531001a 0x3cec7d943a38746))) (q (q (w 0x27d41ab8c7516c6 0x23bc24d825712da 0x24cc72c861b1092 0x23ec51b8aa515a2) (w 0x27dc3b9876711fa 0x3ba41d18a051416 0x145c0ec85310542 0x19d4022800d0d22)) (q (w 0xe8e35e89f284af 0x112e4ed83ab1299 0x23bc24d834f1e76 0x186c067471f93da) (w 0x1dcc28b871f0b7a 0x23f451b80450d7a 0x2a945688c770ee6 0x222c28b876711f6)))))) (q (q (q (q (q (w 0x19d434881d90746 0x27b463a40cf84ae 0x23bc1ab871f8d7a 0x33c5b185350b7a) (w 0x19d402286911116 0x1dcc47e8a37160a 0x23ec5528ad118ee 0x76412b83a30ece)) (q (w 0xe544ed40cf8a2e 0x20d635e877993ba 0x16f447783530e3d 0x1a445b18535088a) (w 0x28dc5828675008a 0x2b4463b877311fa 0xe8c3b388fb154a 0x1c7e41a851703b2))) (q (q (w 0x186c1b38d110935 0x23ac16282871156 0x20d438f8c591a5a 0x2a945688c77019e) (w 0x23f447d8ab1146e 0x1a4428b87730ece 0x95c1d18675008a 0xe747f640cf83b2)) (q (w 0x3f41d7895c84af 0x273c63a87d116c6 0x95c4bb871d06ae 0x28bc442849b11de) (w 0x11434886b714de 0x1dcc47e8a370d7a 0x2a94499861b18ee 0x145c3b388fb15a2)))) (q (q (q (w 0x3fb415081d913a2 0x36bc1ea40cf819e 0x34b408488df17ba 0x4263b9810501e6) (w 0x23f451b8ab11f5e 0x2a945688c770ee6 0x7644e8876711f6 0x25745178a6f0a2e)) (q (w 0x35463a42578d6e 0x12142de8b4d11de 0x2c1428b8b630a6a 0xa1a06ac6b7146e) (w 0xd5e475849b0c36 0xd5c06a8f3b04ad 0x31dc35b8a6f145e 0x23ec5688517154a))) (q (q (w 0x1dcc3b388fd146e 0x95e34881d913a2 0x2d344bb813d1ffd 0x1adc12b84751e36) (w 0x3fb43b388fb154a 0x1af458642578a2e 0x33c2a7890112a2 0x277238fc2570ce6)) (q (w 0x1af438f894d073e 0x23ec55285171e36 0x11d45a6471f8ece 0x199a38fc71f027a) (w 0x240450d488b8f92 0x111406a493393da 0x31dc3b988fd16c6 0x1d9c47d8ad1154a))))) (q (q (q (q (w 0x3cec1ab40d58a2e 0x3fc41a8901000a 0x1a442a7893301aa 0x2a9463b86bd0ce6) (w 0x28dc28b88fb15a2 0x11163b388fd0ee6 0x14cc10c85b51115 0x122c24286070fe6)) (q (w 0x1114701813f11fe 0x1c7c12b80cf0a2e 0x153c29881710b1a 0x23ec55288fd160a) (w 0x2cf2222c7650ece 0x21b4245c0d50212 0x1af45588255075e 0x23ec5688aa518ee))) (q (q (w 0x23f43b98a370a2e 0x27d21d7c37f0ece 0x42441a89010752 0x1a442a7893301aa) (w 0x2ac412a86730cea 0x2b445528c770d7a 0x1dcc51b851711f6 0x253a445c76711fa)) (q (w 0x21b406a8109075e 0x95433a86910752 0x2b445528c771562 0x1dcc51b851711f6) (w 0x222c1bf876711fa 0x33c12b871f088a 0x25344f6848a8213 0x1dcc63b8a370212)))) (q (q (q (w 0x19d434885170d7a 0x23f455882550e3e 0x1d9c47d8ad1154a 0xd5a084c257088a) (w 0xed41d143579dc6 0x36021d7c1d90212 0x24043b383af1ea2 0x95c339854f0746)) (q (w 0x33e0ec8109019e 0x1c7479d8e9f2005 0x1af44d38f1b01aa 0x23f451b8a3306ae) (w 0x2b4463b8a770ee6 0x145c3b388fb154a 0x1ac406781d9157e 0x42480290068213))) (q (q (w 0x95e06786b1134e 0x3fc79e813d01a9 0x401c1cb900304ae 0x269c3588a770212) (w 0x76455f87671206 0xb9c5e140cf819e 0x24143f183e51722 0x3fb206ac8fd1562)) (q (w 0x170c10e4109868e 0x1dd42ca878e84af 0xebe0ec8a46872f 0x4ec79d444594aa) (w 0x25d2245c1830302 0x3cec13a459589fe 0x122c038806d0fb2 0x122e1f3857284eb)))))))) (q (q (q (q (q (q (q (w 0x15ce1e183c10709 0x1efc36c8cdb1689 0x11f46a6471d8e9a 0x1d643398ee10032) (w 0x21b604981e48e3f 0x2082445c7bd1bf5 0x3fc418c48218222 0x19cc3af828104f2)) (q (w 0x23fe3aa85891bd2 0x380c72f84dd0ab1 0x137609f8aa7154a 0x24063188fbd17cd) (w 0x24ce0ec80d71491 0x136626d84d91629 0x22ca4b6c0d50ecd 0x17847b7416982d2))) (q (q (w 0x1c442738bf90be6 0x29b436c82050f7e 0x278a4bac9a7068e 0x3f52517c9f301ae) (w 0x18b47e34a338462 0xae615c8fee946f 0x283628b8af71419 0x380a3aecf9b0eb9)) (q (w 0x155655281fb0aaa 0x1f2a57bc6b514f9 0x1ad45674b4d97c6 0x18f456e8b4c98b3) (w 0x2b765678c5914fa 0x3d8c3fe86730aa9 0x1aec07f8fef14ea 0x145c09f8759069e)))) (q (q (q (w 0x15541d6811a8aab 0x15f42c18a5f14a2 0x2b3c62c8a7d15ba 0x2b3a08dc3b912ce) (w 0x46c5f745558f96 0x6842ef85b28237 0x2d3634c8b1e95bb 0x2a1a5f7c6b11159)) (q (w 0x390a62cc11b019e 0x29ac54386111506 0x12146144c7798b2 0x1d9c5b188fb154a) (w 0x31dc62c8a6b150e 0xed41d18a86890b 0x2f8a1d1c48512ce 0x29d4298854f15aa))) (q (q (w 0xe8c3e28c5918d6 0x36b2242c9f315ee 0x3fc4e24a758d36 0x12141db83a2938b) (w 0x4ac02f83288747 0x133c0624485854e 0x2b563908ec8899f 0x14d428c851b18e9)) (q (w 0x1ec5464b638a76 0xbfc26886ea951b 0x13463088e9685ff 0x2a9c5528c670709) (w 0x30a623185448dd7 0x1d7262cc7471d49 0xd8c3a1475d8e56 0x9d424d40e581ca))))) (q (q (q (q (w 0x126c1ea8ec684eb 0x39743c7436391be 0x37a246fc77317ba 0x5b40eb4c678ea6) (w 0x2bc60498af083af 0x5b4504839d1245 0x9dc60f83009247 0x3cea635c6dd1e1e)) (q (w 0x15bc0c18181026a 0x185c675849b110a 0x2022cac60d0b2a 0x12cc3c54081822a) (w 0x165208ac5c70c8e 0x4e42ae44b38446 0x18360e1853a8b2b 0x1c8429d89f919b9))) (q (q (w 0x1a8c54b84b9044e 0x282449189f5140a 0x170c5588b0502da 0x2fb263bc2eb0ee6) (w 0x253a5f6c7210a36 0x331649189f51012 0x237c5a181bd110d 0x2a3c32384db0836)) (q (w 0x312408a8d3b162a 0x23ec56889f7140a 0x2f741758903118e 0x170c3b388fd1562) (w 0x248c4fa877304ae 0x18320dec16d1412 0x237c5d886a30972 0x2c144fb8a050836)))) (q (q (q (w 0x23f45588bdd05d6 0x1dcc12b85c30ece 0x5b4504892313ea 0x6f60de86150c16) (w 0x281425cc6b71ac5 0x240c463839913ee 0x23f45588bdd05d6 0x28243b9821d0ece)) (q (w 0x31dc05e460d82da 0x27ec0eb82b10c1a 0x2ac45ee890510c2 0x1d9c3b9821d11fa) (w 0x5b450489ff0012 0x1d9c47d8ad1157a 0x2f60b68a0913fe 0x14cc22a86b11d55))) (q (q (w 0x5b450489fb181a 0x12b4575460d9416 0x27dc5028a2d0d62 0x1ebc187816d1412) (w 0x1834390871b0706 0x23f4582890510c2 0x2af448188c70732 0x243b388fb15a2)) (q (w 0x282449189f513fe 0x2f605e8a0b02da 0x194432386072091 0x27fc56c820509f2) (w 0x282c3df83b5129e 0x6f44c786b703ae 0x231c05e8411083a 0x248c4fa87671206)))))) (q (q (q (q (q (w 0x282400489fb13fe 0x3f647b840bd82da 0x1d343af86731812 0x1adc4e7900315b2) (w 0x282c0b68a09135a 0x16d42e185c512e2 0x75c00489fb017a 0xac459e40bd93fe)) (q (w 0x6f46628e36837b 0x27fc05e89fd2006 0x2f60eb816d1412 0x3a8c3de857f1ee9) (w 0x6f605e816d1412 0x15fc4fd80cf13f9 0x2f40b68a090b0a 0x8164da8b3883af))) (q (q (w 0x27f431881b7131d 0x18362858dd8836f 0x27fe563890913f9 0x276c1a3860d159a) (w 0x2f43e489cf0d7a 0x248c4fa816d1412 0x25c40748f84958f 0x27403b8d01139a)) (q (w 0x19a42889059125e 0x3c2c4c788070482 0x1d4c6ad8909120a 0x33c09f89fb0ece) (w 0x2b1c49189f513fa 0xd1c30690030ce6 0x28244e786bd13b6 0x273605e87c902da)))) (q (q (q (w 0x1c9c3c08f0b1ee1 0x303c7274acd8ce6 0x24bc03b8add12e2 0x2b1c12086690a22) (w 0x2414403852913f6 0x3c2456680090ece 0x1f241a3860d01c2 0x276c4e6875f017a)) (q (w 0x282480189cf0d7a 0x37f24d6c9ad02da 0x263c20e8569079a 0x1d9c4828861135a) (w 0x243af87971416 0x276c1a3860d139a 0x400c4e786bd0ce6 0x5b450480bd0f92))) (q (q (w 0x2baa4d6c92313ea 0x14cc22b8c750532 0xc3c39086270c3e 0x339468587b10f5e) (w 0x21845828ad10ad2 0x1d9c48288fd11f6 0x281409b841d1c2e 0x16d449189f513ee)) (q (w 0x5b450489fb135a 0x187e09d8f768ad3 0x201c58289cd96c6 0x28b24e7c90511fa) (w 0x28244d680bd0bda 0x1bb464049db82da 0xd1c38a844113ef 0x2ac45ee83bd0da2))))) (q (q (q (q (w 0x1d9c10e88fd07b6 0x9044ed8a0b0ee6 0x2f43e48569131e 0x13c2da892302e2) (w 0x15a60b68a09135a 0x24bc36882bd0779 0x201c5588d0117ba 0x4fc3b3890511fa)) (q (w 0x17ac4fe8a0b12e2 0x13c2b480090bd2 0x27d40b889ad0b6a 0x1f240b68a091246) (w 0x2a044ff404f817a 0xfec49189f50012 0x18f45ad87c903ae 0x26027894f017a))) (q (q (w 0x244fd80cf036d 0xfec303892313ea 0x6f450587c903ae 0x18f45ad816d1412) (w 0x26027894f017a 0x2ec2027c4ef1dad 0x2a643d683e309b6 0x23ec3f18ad11c3a)) (q (w 0x14643b384af120a 0x40c5ef853b0e36 0x1714463864716b2 0x5b663887a0817b) (w 0x3d920dbc3f10011 0x75e2ee81bd8efa 0x1b64306874b1ad6 0x3cfc4df83f51b42)))) (q (q (q (w 0x39c45ca42bd8722 0x163475843f58e9e 0x266462182211272 0x26fc3d286e1084a) (w 0x110404f8a130eca 0xd1c1da89591486 0x295a1fdc391057a 0x136e35587170dee)) (q (w 0x136c52a86a91689 0x17742f684050a0a 0xe4415e834707f6 0xfec6998f3e87f7) (w 0xea400443fb8722 0x17742f68d6a8753 0x15a6200800889b7 0x3872355c4b71855))) (q (q (w 0xfc4657800919b2 0xfc61ed8171137e 0x3f2a3a5c6731ac1 0x1be40c949238aee) (w 0x24be2e28a508327 0x8cc10981db1b69 0x1ef45b749398152 0xebe06b83ae929f)) (q (w 0x3c7a4b8cb2b1545 0x274a4c7ccaf16ca 0x30124d6c6370c6a 0x377465749db8bc6) (w 0x358a0edc23303b6 0x27d654787af09c2 0x19724fdc42b195d 0xe8c52849fd82b2))))))) (q (q (q (q (q (q (w 0x134472e49ff94be 0x247c60b878b0f1e 0x184465681331226 0x28161d680088267) (w 0x1762504c5c30a69 0x170c7c345d981fe 0x1abc5234a0b81fe 0x1cb439385c0945b)) (q (w 0x10ac36e89288b83 0x2802494c435084a 0x1c147dc4a018876 0x122c6208e6e9533) (w 0x278c3c189e4958f 0x36e45c08dae959b 0x2cae6c28e3a95b3 0x2d6e3fe8aa71c75))) (q (q (w 0x343a5b2c72118b9 0x1c842cf4b6f9516 0x3fc7368d050ffe 0x2b763168adc8b3f) (w 0x1bc414b83051075 0x199a182c41b061a 0x2a42186c24d0bd6 0x106241dce3b1766)) (q (w 0xe1c1c285730616 0xf9c2e88b888833 0x12bc09d8df69523 0x60c28d85190052) (w 0x38bc61b817d0ca2 0x89c2e280f9112a 0x23f45828905100e 0x30363b38903118e)))) (q (q (q (w 0x122c1f385cb1fe9 0x8325a4c7671692 0x22615c21109e6 0xd4c75c4395872a) (w 0x246078e1a86a7 0x30de07f8c18981f 0x175a624c0ff0305 0x31de36885d788aa)) (q (w 0x32064bd80cf12f1 0x326a656c34b197d 0xf9c44c4b87970e 0x152c5848d4a9133) (w 0x1c9c39c85b107ae 0x1d4c69e43d783ce 0xa8c05383289613 0x2e441738372814f))) (q (q (w 0x2f247f642e787ca 0x36846578cc0997f 0x25e2660c235066a 0x295a662c5c30b96) (w 0xebc52a49339266 0x1fb44358420875f 0xfc1db828299b3 0x37ac56982f906f6)) (q (w 0x547c54cdb8a82 0x10401f82b70252 0x336c0c486730e8e 0x547298f30856f) (w 0xfc141812905a2 0xadc02086730eb2 0x336c0c486730e8e 0x19cc3a3854f1a1a))))) (q (q (q (q (w 0x8644b542b799b6 0x305422a8469146a 0xa0c159807b05f2 0x4a406d83b713ba) (w 0xdec01f85c3024e 0x284c2be8041142a 0x254466d8a11056e 0x19cc3a380e90312)) (q (w 0x11fc030865c81b7 0xace3e28be2824f 0x8161d686e90409 0x306c3a387bb076e) (w 0x33f43748dd2856f 0x15f4742437b9812 0xacc15b8a150b06 0x1eee0328716856f))) (q (q (w 0x304477e85df12e5 0x1eec36884cd0dee 0x336e33986591ef6 0xfcc0d3824d03c5) (w 0x30441708efd12e6 0x26c436886dd0db6 0x1c640218f80834f 0x2a640d38c150d0e)) (q (w 0x336c06d86f70df2 0x19cc3b983ad1e4e 0x15f450985170f86 0xadc51085831422) (w 0x69e3ac87470566 0x69c19d86610f75 0x1dcc1d68f2719b6 0x19cc3a387590f86)))) (q (q (q (w 0x284c28b82b71442 0x28542c18a110afa 0x18c10a41a78566 0x19863b682b287e7) (w 0xdb20d3c3b7034d 0x24743f18bad16ba 0x32c23b6ce491242 0xbd40f489511b96)) (q (w 0x3adc17b85870a82 0x1b445088c150d0e 0x1e3c3c685b50b86 0x3dea17bc9730e8e) (w 0x39843c584f90da2 0x2ac448f88c70ee6 0x161e3768e491236 0x78c04983d305c1))) (q (q (w 0x24c465882ef03d2 0x161c2da86f91b96 0xee417b895107b6 0x1dcc1db89b10e8e) (w 0x25cc48f88c70c22 0x392448d8ab11716 0x2433988730dda 0xacc33080db034e)) (q (w 0x1c6206dc2b71442 0x10c23484c10f8a 0xbde3a38c151f72 0x99417b86d11871) (w 0x28442e18f131826 0x284c2c0857912a2 0x1d1c004877301b6 0x69c15b8a210566)))))) (q (q (q (q (q (w 0x36e1d683b70ce6 0x39020d3c7470409 0x392a102c36f01da 0xe8406d42b381fe) (w 0xade232801281b7 0x19721e9c11b14d5 0x13c4095446582ca 0x19766b780088b0f)) (q (w 0x19864d2822318d1 0x80a114c2290645 0x4c5aa85ef0132 0x4a101cadd046e) (w 0x4072191c5ef0bbe 0xedc4ee40db81b6 0x263206dc0db0742 0x2eb64ce8b5d8d76))) (q (q (w 0x2792608c6191519 0x40a47144c3998fa 0x1bdc23c812a9963 0x33ae11b821299b7) (w 0x99c2e685bd09b9 0x3fbc5908a030ffa 0xe8c28b837f000a 0x137607f813f03b2)) (q (w 0x39d22dec79903bd 0x280e006879988d2 0x388a265c4cb03bd 0x225a682c7450f72) (w 0x37d461046098c12 0x3562168c2d10df2 0x40a461448979db6 0x8040f34c218026)))) (q (q (q (w 0x26e2fa809b03d2 0x79e2dc877517e9 0x1fe2100c3b912b1 0xd3c1c28383009a) (w 0x1fe62be8d048eeb 0x2faa5d2c7651749 0x25344ad87c717c6 0x256a5facba50772)) (q (w 0x16065fa85810afa 0x2d8a5fac3b912b5 0xb1412c8d2d1dde 0xdfc0028b0519f2) (w 0x19cc54c80649853 0x1eec32c833a80cb 0x19cc06d837f0eb2 0x132c3cc47bb97c6))) (q (q (w 0x540068caf0252 0x11dc3dd8e530df2 0x25141268e3d128e 0x1e141bf8517193e) (w 0x1d1c5d287c70a62 0x1d6472a83b90ce6 0xeb406d8009069e 0x2fd45928f8d0402)) (q (w 0x2bf44ab40158b02 0x11de5fa87c70772 0x369a00ac759002a 0x256c23b85310ff2) (w 0x1d6400a83d30772 0x30fc6f68676802b 0xf9481a44779562 0x2f4a265c37f000a))))) (q (q (q (q (w 0x160630c841d043e 0x251412d8caf0761 0x246c4a38ab11716 0x150429e8e491212) (w 0x39d437c80090a7e 0x342048967075a 0x19cc6fa86ed1ca6 0x2e9406d837f0eb2)) (q (w 0x542a783b91296 0x25345f58bab0e92 0xec61dc8957174a 0xec40ec8e9d12cd) (w 0xec61dc801501b6 0x2fe23c8637017d 0x86411a8bd119a9 0x2f1c12d84308813))) (q (q (w 0x79401d80408863 0x134614403b83c6 0xe145e783990a2a 0xec43088c70862) (w 0x1ebc490891b123e 0x32bc20484410822 0x1dcc2e183b3128a 0x252437686f912ce)) (q (w 0x1d1c3398df51532 0x25841bf86910cea 0x241a78ba51296 0x255c06d8759075a) (w 0xec44ac87c50f06 0x55201dc0150772 0x111c7e7900d050a 0x1f143ac8745080e)))) (q (q (q (w 0x253401d8bea850b 0x132a01dc3b9174a 0x2d8a079c0f3020a 0x2f3c0798399051e) (w 0x21845828477118e 0x1ebc490891b123e 0x102465784410822 0x37d454c86ed0df2)) (q (w 0x1dcc4ae87470ce6 0x18f44b385ff0d76 0x2e944a5894d12c2 0x1e0c4ab801501b6) (w 0x241d889590f8a 0xec2da83b9075a 0x1d143748bea802b 0x1f143c1803b002a))) (q (q (w 0x2e944a683b112b2 0x149481e40158772 0x4166468ad28077 0x1e9a1d8c339148d) (w 0x178429289b906ee 0x7641d843778efa 0x11644f143b194aa 0x10c609f8dba8813)) (q (w 0xe6a223c0131741 0x3acc38f439b9012 0x145465244778dee 0x1c7e07c876a8cef) (w 0x1012082c6730209 0x64223476b8efa 0x26642088216888f 0xd3c71d8bcf070e))))))))) (q (q (q (q (q (q (q (q (w 0x1fe61db8c38842f 0x5c4502836501d6 0x6f420249b9802a 0x195c19d84f1037b) (w 0x5c44dc858b0f72 0x6f42c54405802a 0x6f600a81711372 0x13bc2768e83042d)) (q (w 0xa2c27a821689db 0x2a9c2768ca10d3e 0x1e8c1ed8aa31096 0x36c1bf875901ca) (w 0x3ac52186730e8a 0x540b88a0506ca 0x310c120899881cb 0xb8437e833b0432))) (q (q (w 0x10140de80e50efe 0x2f3452189bf01b6 0x26e42c586730f72 0x5c4502836501d6) (w 0xedc75b40e5802a 0x1d145e680e50dca 0x1ee450283650ce6 0x26e400a81710b16)) (q (w 0x3964dc87450dd2 0x19cc0068d5b14e9 0x160c60d8a52837b 0xd9407589b901ca) (w 0x39600a8171140a 0x1d143db837b034d 0x69e68e80e50af2 0x291c35d83b71599)))) (q (q (q (w 0x5c41b280eb034e 0x3942bc87b7002a 0x3e9c6bc40eb940a 0x2a8c20983db0bfa) (w 0x227462587e30696 0x302c5ae89a91472 0x6e407f86bb08b2 0xf743e942178b8a)) (q (w 0x2f7c28d8efb1546 0x2d4c5828aa706e2 0x1ec0c187ff0ffa 0x310c10b8a6f13d2) (w 0xd3c1bf8005044e 0x3afc2ba421781fe 0x1bdc7fc89ad18be 0x2da44e98c9719b6))) (q (q (w 0x1d644bf899d10a2 0x540b880db06fe 0x69c07285790afa 0x28d219dc3b70f6e) (w 0x13dc625892d0456 0x21441428f110b6a 0x2d744d4896f16d2 0x311419d86bb08b2)) (q (w 0x15f43a280db042e 0x3fc0d380e50af2 0x1edc502801501d6 0x15f41db9011076e) (w 0xe02072c1a701ca 0x3ae0388c6d1882 0x69e42f880502fd 0x3fba075c0fb01d5))))) (q (q (q (q (w 0x226c1c382179552 0xdfc002883f0d96 0x3947534285869e 0x16d41ba8cb481cb) (w 0x4dc10b8e3a8677 0x266c312883a842f 0x2a144f2437594a6 0xf2c5c1440593c6)) (q (w 0x4ec011800b101a 0x2df40e781370262 0x201440b818302fa 0x122c1f385cb10a6) (w 0x36c1a7837f000a 0x541138a0501ee 0x115c44d8da289db 0x5f429d8071091a))) (q (q (w 0x20145ac88c70306 0x5406d837f000a 0x2b3a27ac0e51506 0x17f6072801500f6) (w 0x28e422a8ad319bd 0x214c61982650bfa 0x13b452885c509ea 0x3dc07280db044e)) (q (w 0x28aa27aca05002a 0x40dc3e389010642 0x290c4cb89370afa 0x22445d645fd948a) (w 0xa6c1588c7d2022 0x66c16583c9179e 0x202c41782ed03a2 0x116c44d87cf0fd2)))) (q (q (q (w 0x115479c86d11bd6 0x14ec38d85150a32 0x8642fe85d1193e 0x4b409b81310276) (w 0x1a44563817f0306 0x3dc1bf80050eb2 0x20144258aa707ce 0x122c4298b59102e)) (q (w 0xd3c07284f507a6 0x74600a80db140a 0xf2403a8833179d 0x202c0cd82ed0596) (w 0x226c0e781d30fd2 0x1409b813b02ee 0x2a9c1f380f706fe 0x122c42988171096))) (q (q (w 0x1ec4194075869e 0xe1c2a680490616 0x146c0148f3900ea 0x327c29d871b0a32) (w 0xdfc00286910ba2 0x2d644258aa701ee 0x28141a7848b10a6 0x215a03ac01501b6)) (q (w 0xf4c0e8807500f6 0x1d600a80e509ea 0x2f8a0bbc7491ebd 0x2eac03a41d18f8e) (w 0x160c2bc8a5285db 0x297a176c07505da 0xbb617680e509da 0xbb41e4c5791751)))))) (q (q (q (q (q (w 0xf2203ac0750e92 0x2fc0b542ed8e92 0x3c0068cb11d1a 0x5c406d837f0eb2) (w 0x148c2bc8749002a 0x2fe5ad817c801f 0x37a21e4c0e50aa9 0x110421286dd05ee)) (q (w 0x311454c89a5046a 0x1f1437c83b7195e 0x2764502836501b6 0x3941768a51002a) (w 0xf246fa86730e8e 0x384a1e4c0e5130e 0x1ebc3c5860b0836 0x1bb43b98399162a))) (q (q (w 0x36c1bf800510e6 0x2ec444d854c89eb 0x1c8c3698519110a 0x143b983990f16) (w 0x2c14460886106fe 0xd3c1c08b591226 0x22743f18c3304de 0x15562e180ff1816)) (q (w 0x37441085f50039 0x28241ef806a81bb 0x2c145538aa31b72 0x3fbc3ff87fd16a6) (w 0x13d2035c0ff069e 0x2b4446089130cde 0x224c5828b590aaa 0x3fc35d8c0b13da)))) (q (q (q (w 0x17641ef83e50b86 0x13d6502801501b6 0x116c1348c5b0a75 0x18545b1455581fe) (w 0x106c42c8bb5160a 0x4ec14286cb038a 0x27a42aa806b0262 0xf941ef84f514de)) (q (w 0x321c07f85c30bb2 0xdfc0028773076e 0x28141e480db069e 0x25a2035c01505da) (w 0x4dc03b8d091e0a 0xa1610c817d0306 0x28141b282f70d0d 0xbba17bc6730e8e))) (q (q (w 0x1be436e8caf084a 0x173a27ac2f70f8a 0x155637c86dd195e 0x8d417b87c500ca) (w 0xd9406d837f0eb2 0xac46fa8747140a 0x2cac4cb45fd9376 0x36c50289790bfa)) (q (w 0x5403582ed0792 0x9940e589148bfb 0x1dcc3688c130f16 0x1d1c06d834f05ee) (w 0x281400a80ff0ce6 0xac42fe81cb8b86 0x17f603582ed0792 0xbb41e483b70395))))) (q (q (q (q (w 0x17f4176885700d6 0x138c4e9406b80ea 0x18c44808be70ada 0x72e0968137133a) (w 0xc8459885150675 0x38ec4ce42ed994a 0x2a9c17689d31202 0x1aec0e58fef0ffa)) (q (w 0x5450280ff01b6 0x9342be87c71976 0xcee2f78f828397 0x18bc23c8d4f05d9) (w 0x32ec0e5833b1e22 0x5450280ff049a 0x404424087c70afa 0xbb61108c428397))) (q (q (w 0x3cc20e5c3b70395 0x8446e6842b09ea 0x19cc06d837f0eb2 0x2c6c6c688ae8677) (w 0xbdc38285548793 0x11e42b2833a8903 0x96c2408d191d1e 0x266c3b983c90a2a)) (q (w 0x4b409b81310276 0x1f8c4028fef050a 0x143ac869110a6 0x36c1a7836506fe) (w 0x19d429880e507a6 0x279c4e186730e8e 0xedc4be87c517c6 0x72c502801501fe)))) (q (q (q (w 0xcee11a8daa850b 0x379c19d82171335 0x1e640068dad08f2 0x1045698105183e) (w 0x30cc551826507b6 0x1d644be89e7050a 0x14c41b280db06fe 0x19cc3a38a05002a)) (q (w 0x742082c3b70396 0x72c08281d18afa 0x15c406e88ec820b 0x148c00783b7024e) (w 0x270c522897d0af2 0x1d643a3867303a2 0x37608280db06fe 0x11945538e3b1335))) (q (q (w 0x44470788ed1096 0xedc6c489e701d2 0x1d242bc8523001e 0xd3c522897d14c2) (w 0x41400a80db140a 0x363c336412781ba 0x148c2f58ecb001e 0x15f47af400f8afa)) (q (w 0x265c303883a8397 0x28ac2f789011cc6 0x3c0e5872b194a 0x5406d824d1976) (w 0x3e3e3857d140a 0x15f4007817712f1 0xf4c08280dd024e 0x3e03a806b01ca))))))) (q (q (q (q (q (q (w 0x1ae3e3875915f9 0x280a06ec00f0ff1 0x1eec17b8e530db6 0x37433983b7020b) (w 0x1d6412687c700d6 0x28141b280db06fe 0x1ae03a800f12f6 0x36c5028b2b1331)) (q (w 0x1ac52980e514be 0x11da06ec00f002a 0x162c657854113b6 0x345d386f91cea) (w 0x37411a83b71ca6 0x5c406d837f0eb2 0x26fc5028365002a 0x37d4339807512f6))) (q (q (w 0x1fe4007806b14a6 0x2e0470e400d801e 0xc2c50e400f8f1a 0x5f43fe8aa7070e) (w 0xd3c00380ed1556 0x1f540fa8f2e800f 0x9a407a89350a3e 0x210c791880f1642)) (q (w 0x2a941bf8005107e 0x2a9c1c3828d1cbe 0x122a035c34f027e 0x3a03ac0f715ca) (w 0x1a9a007c0f707ce 0x265c1f380dd8436 0x3d61b28c0f12f2 0x49e4d28b5b0cc1)))) (q (q (q (w 0x4ac4ed86f71e01 0x225c2378a01095a 0x182475786730516 0x1455281fb14f2) (w 0x2a0c4ec813f06fe 0x8d4308854f13fe 0x24c6ae8f0082ef 0x35e44ed84250136)) (q (w 0x250c1a582d1195e 0x8d40bb87fd176e 0x3ec07b8987024e 0xedc4f98b6b01d2) (w 0x276454189ff0f8a 0x394502875907a6 0x54006813f0a9e 0x1aec49e412781b6))) (q (q (w 0x35e422085c100ca 0x32ba0bbc2b106ca 0xdfc0bb8a011da6 0x395407280db140a) (w 0x5de006854f0eb2 0x20fc7918bdb1269 0x3ec09f837f000a 0x260c3e281768397)) (q (w 0x49c2768f370396 0x3409f8a05176e 0x36e4782801501b6 0xd3c3fe884b176e) (w 0x13b406d813f140a 0x20240938015001a 0x106c20a84110c22 0x54093800d040e))))) (q (q (q (q (w 0x2f6c70c417781b6 0x4fc038806d126a 0x1bb426a898a83a3 0x39241ab81f58516) (w 0x11423a891f1802 0x20fc49a87d117b2 0xdfc0028691108a 0x106c20a813f0a9e)) (q (w 0x1dcc4858115040e 0x3b440488bf0c22 0x3d043c641fb81f6 0x7440bf428587ca) (w 0x184409f869103f6 0x1fb4417883f0ffa 0x2024485884b050a 0x105420d834f0ee6))) (q (q (w 0xedc4f681d1840e 0x5406d8a0502ee 0x121a0bbc127001a 0x1c8c40388a116b2) (w 0x3fc28b88af1156 0x29943e18afd1496 0x4fc1a787590d8a 0x540068a0501b6)) (q (w 0x1a6c6ce8ad283f7 0x1bdc60f82ff014a 0x1c5c38c80c9018e 0x278c13083490a22) (w 0x342a780e5002a 0x1a43ac87c315fa 0x106c1f28a1c84c3 0x397c1c38aa3082a)))) (q (q (q (w 0x98479e885f10a6 0x5fc0be806d0432 0x4fc1a786911e6e 0x540068a0501b6) (w 0x49c3b9817703f6 0xdfc339810484c3 0x153c502836501b6 0x1d643e18afd001a)) (q (w 0x8dc1db89e318de 0xd9413080ff181e 0x1f0c57e8015140a 0x36e403541058eb2) (w 0x30a2035c34f0916 0x3b645498f1b0c42 0x1ac42b80ff0a2e 0x2a9c5528e5f082a))) (q (q (w 0x1ffc3fe8b53160a 0x1a443e18afd020a 0x5406d813f140a 0x49c3b9817703f6) (w 0x279a035c00d0eb2 0x5400684dd076e 0x1dcc0fd8a0501b6 0x14bc6574105824e)) (q (w 0x109412d84410426 0x19463386dd0a7a 0x9945308ad30ce6 0xd941bf836d01e2) (w 0x281407280db069e 0x1f143a48ba91caa 0x279c006854f0eb2 0x3cc2130c177076e)))))) (q (q (q (q (q (w 0x26c2158de70dee 0xcac3398441084a 0x276c35d82b514c2 0xdfc1ed83690996) (w 0x3b407489e700f6 0x174106409b81f6 0x109465080611b5a 0x14f436e846f04b6)) (q (w 0x2b4c63386730aba 0x9841328a610c0e 0x5fc04d836d01e2 0x2d4c41b880517b2) (w 0xdfc42c885d10be 0x1d6472a80e506ca 0x1d245d487c50a9e 0x3b344be8105148a))) (q (q (w 0xedc4f3807b00ea 0x7ec035834f027e 0x281400681270ee6 0x5dc0f580db002a) (w 0x1940aa8d7080c3 0x1044145900f0ce6 0x3b340308e5f070e 0x279c03d807512fa)) (q (w 0x29143a487c5076e 0xd941bf806b020a 0x36c09f8a05069e 0x49c0bb801503d6) (w 0x342a787591caa 0x291c1db83fc80c3 0x24843da86ed0f76 0x1074312824d10c2)))) (q (q (q (w 0x153c4cb80f51c76 0x1f0c57e8773027e 0x3409380610eb2 0x19606d8015140a) (w 0x13743d583b71319 0xd3c31e81fb00ca 0x281406d8015001a 0x19603081270ee6)) (q (w 0x74414281cb16d5 0x105420d890b1096 0x2cac10388091342 0xdd43b9834f0c22) (w 0x342a78015140a 0x194030812701b6 0x19ac1238602801b 0x56252849d0cc6))) (q (q (w 0x3c42030c75b194d 0x18ac78840658a0a 0x14a431a8ffa80d7 0x36e1ff80088137) (w 0x116c42987eb1e91 0x283479e82970812 0x3fc1ef83e518aa 0x376c20285170746)) (q (w 0x4fc1a789ed13c6 0x3f12072c9e508e6 0x11cc59b40f5801a 0x2b344ee894d18fe) (w 0x27ac1d083b90f06 0x41629887c5001a 0x412093c2271625 0xecc50241058b96))))) (q (q (q (q (w 0x25bc4f3810513c6 0x84c6268008820b 0x10f42008b13024e 0x3efc192832712de) (w 0x168c2f285a913c6 0x139c78890190dfe 0x1c6438889dd0986 0xe844a486d90216)) (q (w 0x26a44f980f513d2 0x279c3e2800d0eca 0x8ac5b7818281eb 0xbbc4968c4b0a06) (w 0x1f844c683db1252 0xeb40048b2b01fe 0x1d944d485c31626 0x4144f387c5001a))) (q (q (w 0x4161d089dd01ea 0x35e414c83db0409 0x24b41a78c01050a 0x2ac41d68b230012) (w 0x228449488070fc6 0x3abc4c6813f1152 0x18442398909129a 0x27740828acd0772)) (q (w 0x26a44ef89e90742 0x1dcc3e2800d13d6 0x347e280f513ce 0x17a44a481be81eb) (w 0x4161d687c50b06 0x376c093cc591fb9 0x3d400689eb020a 0x14c409380e4820b)))) (q (q (q (w 0x2c4c07a800d13d6 0x241d089dd0eca 0x2d4478840e5875a 0x26345a38a371502) (w 0x32e45408f10824f 0x25bc4f2824d1976 0x2d4c5ec848b18a6 0x49c71d885910be)) (q (w 0x27cc07289e30b06 0x2774004834f020a 0x1d941d08b13075a 0x3d43e2800d13d6) (w 0x3d6759854281cb 0x642082c75b15f5 0x220bbc2490696 0x6461ed83ff12e2))) (q (q (w 0x5fa0dfc2851685 0x39c20e5c07101f6 0x221c5a141d18e4e 0xbac20f81ed09b2) (w 0x8743258647022a 0x170c3b98bdd151e 0x240c46388fd1562 0x1d9c47d8ad11a0e)) (q (w 0x2c9c00441ed8c32 0x219461b83ea83f7 0x1aac6b188470cfe 0x81617588fd1562) (w 0x2c1410280ff0a75 0x1dec5a1420591fa 0x279463f84d1022a 0x23ec56889ed13be)))))))) (q (q (q (q (q (q (w 0x8741758903118e 0x1d9c47e8ab10f16 0x96e3b980e513e2 0x9865478bb10891) (w 0x276c57f84030139 0x2bfa14bc4a1046a 0x3c4445e8a4d023e 0x324060850f014a)) (q (w 0xe2c04983431aba 0x32c11989dd0ec6 0x15bc625812d1136 0x60c0be806900e2) (w 0x181c0b8863d1352 0x18644c68c7f0eca 0x32e4f689df1b32 0xb464d380e11fd9))) (q (q (w 0x31cc06080591f49 0xa1a02cc04f0126 0x13ec31f884111c6 0x118c57f8efe85ef) (w 0x3fc703430b9792 0x2441858d3c864b 0x35ea185c2332052 0x344f84327823e)) (q (w 0x2d2c004434393d6 0x48609080088693 0x253a1b4c62f2071 0x3acc2c4436d8a16) (w 0x3c421bac7530db2 0xeb62d1838b8c6e 0x7a21adc35b0011 0xf2604a89a9195e)))) (q (q (q (w 0x67c0f282f10419 0x30c0628055067e 0x44445e8055814a 0x26a46da83c9023e) (w 0x38d409440c3812a 0x1522178c5eb0646 0x4e44f243238ea6 0x3c4411087f30c56)) (q (w 0x2a04333892d1896 0xcfe3e48eb1024e 0x2634214862d1fa9 0xf26126812d0272) (w 0x1f242ab8b5500c9 0x2fba032c24d0372 0x17ac4ef80650c0e 0x3944f880cf13c6))) (q (q (w 0x6be3df81ae87a7 0x221d5c3ab0011 0xd94092437d86fa 0x4a61b28128824b) (w 0x2208ec11d0011 0x1d5c00443fd8ea2 0x10063aa800887ff 0x221acc3590011)) (q (w 0x9e400443f787ee 0xa06140800884f3 0xa0a1dec3650779 0x102c004428386ca) (w 0xfe61fc8008880b 0x22204c365081d 0x43c004440b977a 0x38e0718008821f))))) (q (q (q (q (w 0x22207c8d90011 0xd9478a41138226 0x11de1b28f1888c7 0x22240c3651d6d) (w 0xd944da427d84fa 0x130e6798008890f 0x264a273c3651d11 0x51c00444ed86ca)) (q (w 0x5d61b28174828f 0x357a025c3650095 0xd9456144f586ca 0x150647f80088a7b) (w 0x222a4c3651531 0xddc00445558e96 0xbc61b282f08013 0xd9629b872116fd))) (q (q (w 0x297450984310cb5 0x293c0068a4886ef 0x2d610580b48aaf 0x39a22b8ccbd14b9) (w 0x3e41bb458b869e 0x1e8a2d1c9990436 0xeaa2e0cb310ed6 0x273c3b345fd8206)) (q (w 0x320c732460381f2 0x2fb44f28411051e 0x25643e081eb076a 0x514716463f8e42) (w 0x126c3fd863f1332 0x14d422b87210a32 0x180c5138b630a76 0x17c464084db09aa)))) (q (q (q (w 0x218452c8e850b6a 0x1d9c47e8b05120a 0x25642fe809f1486 0x3a145218a590c06) (w 0x17c464085b5013e 0x16320a2c4db09aa 0x5160a287650756 0x99422c871d14a9)) (q (w 0x162c1ed853b08aa 0x32040a281031832 0x24143f185b50be2 0x3a143b388fd160a) (w 0x17020a2c09f1486 0x15a41d5858d0932 0xeba24cc7c107fa 0x5143e08b390d6e))) (q (q (w 0x101c2c58c8089b7 0x51424c84db07b6 0x1d943b389050fc6 0x51604f8e851486) (w 0x9046d385a31901 0x27c0a2824f049a 0x168a0a2ca430eca 0x25641208765072a)) (q (w 0x320452183b3049e 0x12660a289ff049a 0x37fc52a88f51685 0x2a3c635830f09c2) (w 0x10442128bcf0f5e 0x29643e483470882 0x2c145218a27137e 0x126471d89990ee6)))))) (q (w 0x23ec56888fd10c2 0xf941ef83db01fe 0x25640a289ff12e2 0x284c3b38905076a) (w 0x5161c883a91486 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1491011),(3,144296672407940112621859237044169738469395),(4,42041825443646537109557233356562014260),(5,1805979735667294212),(6,2040039),(7,37783433354930146722947097),(9,119860593524869),(10,5192920848324896140774745310879897),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(24,515044718053547161499015979150),(27,8117540287059971874949),(28,544755279439118145865691381904),(29,9002997515050206601364),(32,9003042556543971393685),(37,1139537709519003701),(39,15436669071),(42,4462645144827109580117484097339527),(44,69520577224711166858862737),(48,9187491979034535583942),(50,557140121178959005144284725278),(51,59847953106111429574983815),(53,68010305569566948811145256),(55,10330415394599735599109),(58,37780887443024900887068680),(64,65287897924442826694860933),(75,66497856833787026402869381),(77,9224362949183750496415),(79,16980385975),(81,389300641935207681905832873525591345864708),(83,71938096854073946101915783),(87,1040457422433755271),(90,927846536733384838),(93,67101286662872519467475079),(94,71282305708000763784584952374337380381),(95,16624685518705196548669460),(97,36558090552375784300455111153973076008),(101,381144167924000480895086208182416685867028),(102,67102393467518591576449166),(103,123703179010133),(106,1697925782686834733),(107,139102516093015),(109,12684861492),(110,148569429399759833485304578068),(112,127008962699471),(113,8302025711409318494260),(114,16711483432),(115,544988884917018649),(117,3726481021159518445573),(120,11363649245956488470569),(121,2535563669436711720926666868187157),(122,604183958291987807583545737422),(130,1153060609539637463),(131,1878069769794920477),(132,15302271097),(133,139103590293666),(135,6198813155830515793960),(137,7859209280796557885492),(138,114860939934234693262360653),(141,138555177050236),(142,86321663090740),(144,117108525670452),(145,11363649242107862032389),(146,5756068780064155664437),(147,77379554463064065254424606),(148,7822104116319625445429),(149,130857387475110),(151,14647012049144898576388),(153,1393962650317459930005106548136323594399719446),(160,14648255077280829923332),(162,8301998720050002862166),(163,4949472510447700955397587853353012),(167,212945636025492529259076435972),(168,9150301217023463555192),(170,1108012517094187174),(173,9445872500154771898583),(174,9150409306713055330424),(176,571997517233665424539738456211),(177,8523251546600273862791),(180,7932955736241568268423),(182,633901773896676370963838394530),(183,963870386419851397),(186,77682818994189793674723381),(187,936861432972189832),(189,62871669742819338093822097),(194,1153060607593390253),(198,6198808653876867432469),(200,6973576391529865863193),(201,69822476638222597294907537),(203,299612320325443395514253123604),(204,389329884951174371177438964367626783047694),(211,1400633229484130312),(215,16980345005),(216,7563957791726800871560),(217,9076798003793396162710),(218,232751467765222564116929134614),(219,103915527094324),(221,139103322169497),(222,609136323244062513276254601349),(223,34714098371530974360864533747380914579881737994286),(226,1396146124611772457),(228,76472970819351584565772492),(229,1261037034399776773),(232,1130524467044843668),(234,76171514150221969146683555),(235,139103590686939),(236,16979255381),(237,470474342650882534234549002381),(243,4612122919274396909628),(246,37783396452457891941072927),(249,10330604557878645956628),(250,8523359606048798924839),(251,876598),(252,1585320400517324825),(253,3489988632),(254,75566055071188231870718099),(255,139104664338552),(256,136903559659544),(257,42540367024654714735253421508955111557),(258,2311096822875715095747618545093043389944641525227827986457),(259,4612122915424159850521),(267,3136194219649939005465),(270,563017031751532604),(276,4612122919271846354961),(285,140753327743152),(293,9445746397716004708497),(297,28317776298909169624835092882556359134184931999748),(298,548888),(299,4612235524108890841148),(300,218259904036963),(301,529889116310689490256980983848),(304,519972227992796289400722214285663157977118),(305,134155788198051),(313,10773348923201055662084),(314,46525130010744942251767831228198420505),(316,125905424130100),(318,1139536614974136372),(319,1062975419295572101),(320,125905155432500),(321,774711505958502453),(322,114859316620756203868667949),(323,14094960856854770204750),(324,4095636594410358423596),(331,66196547653035009932132484),(333,10847144907794660253702),(341,819750800968704134),(342,1035923583082487942),(343,1035927981531652230),(345,102763306790158905553362969),(347,1031444175261311109),(348,12581062293378050498582),(350,77380587521265140801413206),(354,224307217989731),(356,1071983720276615343),(358,213861857525859),(359,1806001728584532012),(360,118211392897145),(362,1387177408666705956),(364,9445795929614452318384),(365,1720442134777831503),(367,15385039467769401614361),(368,102266259734690),(371,14020912673427523215380),(374,3136194219649267867665),(375,1153025970829238417),(376,68010231742031315801907253),(377,819741999438700567),(379,63473111515175497950936534564070850626),(381,9335043388883439181981),(382,1531277205324841037),(383,138554371768461),(386,128462463042699176935047215),(387,9335169515514951745656),(389,4949440321890800966157370173563013),(390,9445746397715736731805),(392,4503239674595318867594980774559892),(395,126941269622481847775969294),(396,609138439122577824249869156520),(397,84629271732816998652125189),(400,9445746394417134690449),(401,8523427206229543993549),(402,56497869158019043824780075128464867353),(403,7859069666459330330664),(406,139103590695076),(411,7674633752569565028488),(412,1139536064345866327),(413,8080520668436440973452),(415,37389000046418042164906850800426614809),(417,92367030632488),(420,1013428127953821748),(425,15385134050510213914643),(426,7748474768760792842387),(427,1010274528383812660026277462082),(428,12550823988),(429,12013690932),(432,968376734893375635),(433,67798335410197147198151780023988142124),(434,841892317138421679822616076308),(436,9187491979584291397839),(437,1866130252360779871084523250941964),(438,1139534415682797773),(442,9335092958719668560078),(443,614082943732224457863361404948),(444,9335183031809378451618),(445,633901773675256891436145385634),(446,9002857882567748780084),(448,11363649242107861958661),(453,67405658192317795200655400),(456,117659019452502),(458,1499188),(459,1711436584253612092),(460,193520556802127),(461,69819045165474132657438745),(465,138546787311701),(466,139103724937380),(467,216060880781411),(468,1384500),(469,1253428),(470,67405768872782237457965096),(471,1139536064412590180),(472,1139536064412975204),(473,68725181423645),(477,10330361345906179227665),(478,1116992774421545013),(484,4564084433873387902439561445449751),(485,1270082716897075218),(486,1108012517093662759),(489,68625959364349741370023516204494405636),(490,1639370194458083372),(491,41709335863394957651619372624898064524),(496,1711436584052023325),(504,93095184168065986996920345),(505,67102725648525156399825031),(506,77380587498746593378803860),(507,103916399468596),(508,1139514621251829812),(509,633901772974204017502258380853),(510,16980549684),(511,16443416628),(512,16443547700),(514,139100905775156),(516,1135011021691519029),(517,968361341596360756),(519,1139548159779504180),(521,1153060606586519697),(524,6287854018300545576021958355812374),(529,8080516178032094101661),(530,105014904504479),(531,15238051037014668353623),(535,8523220018653901873302),(536,963857185367072791),(539,8191322758108935544991),(545,80273342496835),(546,1139536064413335652),(547,981900731069595794),(548,63473172332690120484586986730611458078),(549,92362466721816),(550,887298196832829572),(551,896305396087570564),(552,950348591616016516),(553,124804368744580),(559,12544240884268098854917),(561,8264825944947502260245),(562,8523368657784919023751),(564,116561924366468),(565,125358017388676),(566,125358554259588),(571,702645110458195989),(573,74357129229057803783684231),(576,73753182891143741591322677),(577,126457663250566),(578,8781690615065086386311),(579,9335092958717722034229),(580,1387141674538803220),(581,11363757328498918924313),(583,131402243891334),(585,9445809440961949302944),(589,15053020595190753755202),(591,923326993851793540),(593,932334193106534532),(595,32947139744644019507281964),(596,986377388634980484),(597,119860593524899),(600,1585320401457225760),(601,871594416375427377095166386201),(604,299614436646761635649541390380),(607,8301967182756440096913),(609,77380587498725151291490356),(610,1099004218328096973),(613,2535563662182935433296210846433284),(615,66800826302577616448790670),(616,1720443783642538031),(617,71334740861516989099909265),(619,8522940745441641685017),(620,210015110176847),(622,32039744336092707045056537),(627,9334737104521325355032),(628,7637744766371566289032),(629,1099005318041018564),(630,42540427881791579919349884147113066549),(634,5756068781163868618805),(635,1040449725315408017),(643,1139527814586032285),(646,1022569303526504009374862876676),(656,14351972260597132320786),(661,968374535534575763),(662,8080498149338322731155),(663,74357461319992923332534415),(668,139103590695108),(670,702645114753835061),(672,589330793846625478553500041268),(674,990910679573102740),(676,73753293571608184184176693),(678,1396149973036736534),(682,127008962355252),(683,116556286443604),(687,1153060609405583580),(689,1751936540138848260),(692,16980090932),(694,999917878962077846),(695,1787965337627672585),(696,9150548930946357198933),(697,1396149423549374486),(704,4501442453730211651613),(707,1040454123362238630),(708,1099008066954502340),(709,11363577188362450542621),(714,12617996332615759814681),(715,1585320401255948368),(716,12986944727088527310875),(717,2150170652589545835751205056823317),(719,309514329408655926586499080214),(720,1891562427138105370),(722,6896281736338326593711902633959430),(723,29319845686869884097708052),(725,1103499020385951876),(727,1139534415213011077),(731,1153048512160194736),(734,41875225674209645930340890209701494924),(735,1639370194458026028),(743,77378189223836085262745759),(747,129757740572709),(748,4612122914324513988633),(755,9150598491986426708088),(767,1135030266232471708),(768,9076798002144061571207),(770,1585320401456832529),(772,1540284404982276118),(774,1153047413789401264),(775,436896997912608790),(779,1585320400450224159),(782,1540281106178498585),(783,1261038133911388167),(785,66497856775239681491230860),(806,57429843203460139597349006),(810,9445804952207943655600),(813,544953148775776276),(814,15301247017),(815,130857723240593),(824,1121517267924459668),(827,8523409190731657109587),(828,1022576255403432186992226877477),(829,66498890031626630512935044),(832,139103322087600),(836,129757741613220),(838,139103590449315),(839,3456759802112509794809503356636015011421011972),(841,77380587570814082551775394),(842,6862963503626974257287),(845,117661570228358),(846,131404995559591),(849,940937193163787259717503000608),(851,18135916674775919785852948),(852,9445872514449094074537),(853,1711436586065436741),(863,959367336615452819),(868,945889561694426729069674815510),(870,1711436585125765173),(871,76171403532808471092543643),(875,1648378493358686254),(884,9335151506615074267348),(885,15237402456538739040278),(890,77380587633871626173907101),(895,131407076245678),(896,8818611144054810575064),(910,1139536612960993444),(911,37782141979262194819506201),(942,74357977846845786507894990),(948,8191322743262911111322),(950,309518258860444672981253660708),(951,27808430045344575414018068),(954,6287759928510736227634059071914005),(955,1711436585125773371),(956,92362601037864),(961,140754200223957),(963,108312969494662),(968,1139547610896007344),(970,1396146124611698719),(971,9335092958719265833129),(978,1153060608667254972),(980,12618009843414641926169),(985,1720435537103675423),(997,138553766936617),(998,68727597662268),(999,1769950938648330244),(1000,1787965337157812228),(1001,51509734935509093791522631834990166022),(1003,1823994134176776196),(1004,1842008532686258180),(1005,75566866777478066511241399),(1006,15385147558008749203476),(1007,13023815693936053395461),(1008,4612100396326377136148),(1009,3547445),(1010,1265541735216627734),(1013,1751958533056086060),(1014,1769972931565568044),(1015,980554900497293899663631712285),(1016,1153060606787821713),(1017,544953148775776264),(1019,3252503),(1024,3449113),(1026,3514649),(1027,3547417),(1028,15238050989730165088281),(1033,3416349),(1036,3547421),(1037,3383583),(1038,7932987261437885997188),(1039,3514655),(1041,3318049),(1043,3219749),(1044,3252517),(1045,247607956756593339174915981316),(1046,3186983),(1048,3252519),(1049,252559716987521837668862312452),(1050,92367097348148),(1051,3481897),(1052,9187478468785342161058),(1053,4612109387032487518233),(1054,14352044320389790793794),(1055,1783483730447679532),(1056,14499618272979467206722),(1057,1819512527466643500),(1058,1842030525603495980),(1059,14794766178158820032578),(1060,14942340130748496445506),(1062,3800277004653611393031),(1063,1585320401322639391),(1064,16980222109),(1066,51177427936563469212387987541813526534),(1069,3449143),(1072,3547447),(1076,3187007),(1078,66497856833787026402918545),(1079,3350847),(1080,186922681524277),(1082,8301994186211859808392),(1084,8191327264457945768071),(1085,3449161),(1086,3481929),(1087,3514697),(1088,14647120165776485146642),(1089,14757823148216879308818),(1090,14610298737421724516418),(1092,11363757329598631878681),(1093,1139540463198052540),(1094,9445872495206566863053),(1095,67299104108408413215215053980158861333),(1098,12544222866021097381908),(1099,56826646987983072070371289755791048708),(1100,4612077860734107885593),(1101,14647012062339038109700),(1103,8191327264458147291289),(1105,37782695435645196773670965),(1106,1139536614907412668),(1107,9076811516241478590614),(1109,1878068121400131634),(1110,124825354434387697194942468),(1113,7932955736241568268438),(1114,3318111),(1115,1139547610023633084),(1117,80273342496875),(1118,756685010740740136),(1123,3514721),(1124,1026900988382969956),(1126,954843394345042004),(1127,1134987379439861884),(1128,963850593599782998),(1129,819735405523927094),(1130,1035908187637710950),(1131,544758907139085345617897300116),(1135,114852564963774002809389084),(1136,1153060607526371541),(1139,684627416702812184),(1142,1008886589873487968),(1143,567659611894114294978831787170373013356594),(1144,1585320401322631193),(1145,657604719426961424),(1147,1117012568181407864),(1148,1040457421293019302),(1152,77379554463065167250063519),(1155,5192910944804286691784377194242141),(1156,5838921759),(1158,84930433299070833855250452),(1159,562997785868541983),(1163,3137877),(1164,1153052361860325581),(1169,9445746396066402181280),(1172,9445768919560486142111),(1173,1117018059967356969),(1175,9298113844446847803421),(1177,1139537163924217958),(1178,14648255077280829849604),(1180,549708248595942827329437540497),(1193,571993285661066193087746924678),(1194,125354929758238),(1201,12987070831177568067609),(1205,7564052382712339865754),(1206,563016477566214189),(1208,4464494904795078238233),(1210,139103657697401),(1211,125356540370998),(1220,1002816059063645395572853194758),(1223,4462598103105616735667037930619016),(1226,711649014467035166),(1235,15436415097),(1237,83572547723273),(1239,15237433991081509568534),(1241,125358553636948),(1243,9445746397716005191887),(1246,3209981195944106106905),(1248,66498779238544706425299091),(1250,28412966877247718599942169),(1251,15302156409),(1252,1396149423549374502),(1254,6896712543703496560642097605189652),(1256,138553766936697),(1257,1026940575633997924),(1259,1540282755445891091),(1261,66196547783641049131622548),(1264,26296424243129542303277076),(1271,210015110160455),(1274,519972228317351986096842500730718748393516),(1275,131404458336377),(1276,32038858784290777862602780),(1277,860291443549528221),(1278,8523368657784918974599),(1279,138552828133500),(1280,77380550654806287728263325),(1282,2039860),(1283,983018085378861543177427558404),(1284,12544348973407935283220),(1285,37782510923167361879416857),(1287,1697908740726382630),(1294,262474118076930293647676858374),(1298,9445872506201682968733),(1300,32039670540121858879045636),(1302,1026937270185918505),(1303,6198664521646495924264),(1304,27808430103891370167156756),(1305,67103463518287554891948182),(1306,27808430103891370167140360),(1307,77379554476576516424859807),(1310,1116972980930379896),(1311,69823657410009289765077124),(1312,15384967400829514850324),(1325,9076811514592278274183),(1331,170982246170686),(1334,15436906617),(1336,188022595969046),(1340,15237433991081509568537),(1344,1013428677710028960),(1348,1540287703718486098),(1349,2892057),(1350,29319919527894322736472084),(1351,210015110283326),(1352,11400650854581838192669),(1353,1540282755446382614),(1354,9224371956382870790301),(1355,15385147574503101579341),(1357,28412966809682178847457300),(1358,28412966809682178847457288),(1359,3800466176179530096665),(1360,108313439240333),(1361,11363577188362450542617),(1362,3383639),(1363,3383607),(1365,18740379584583234373206036),(1366,25691961310803128658108438),(1367,1720443783642275871),(1368,3416445),(1369,1589839396126556220),(1370,37783433354953239219109968),(1371,37783433354953239219109920),(1372,15238051037014467027031),(1373,14647106643980540108804),(1374,210013231210558),(1375,138553901154425),(1376,28412966863725374375903249),(1378,1139544861513056424),(1379,37780887443024900887027720),(1380,1540282755446104086),(1381,11437373172956055117855),(1384,3383679),(1386,11437445242095434915881),(1387,391851654179627039),(1388,37783433282871452972195881),(1389,1067469668241670228),(1390,9224385467181551575197),(1391,1261025489527685125),(1392,1139534415481462938),(1393,56497869158021764166160151371535556628),(1395,1116981226327769118),(1396,2531613),(1397,274854729019115366590001463342),(1398,10268639272),(1399,37222724788103240020365959704943403144),(1400,7674624745370176069774),(1401,3137889),(1402,1724931989905735712),(1403,138553901154345),(1404,1116971880478351369),(1407,66196547657539709675143308),(1408,3449141),(1409,116561924366501),(1410,3416405),(1411,29319919527918515348176916),(1412,8449599695888791928980),(1413,3121273),(1414,10268098600),(1415,3624206360),(1416,83570937102360),(1418,210015110414430),(1419,3449173),(1420,1866192158128120523177374324523020),(1422,125359358943328),(1423,14094852763866106617878),(1425,1261061223655587857),(1428,210015110414398),(1429,4612122897831369629721),(1430,2793593),(1431,85764591550488),(1432,9445746396616225054880),(1433,544965795038658580),(1434,1387138925356941332),(1436,1153060608197492924),(1437,139104663568468),(1438,10268082216),(1439,136349642727448),(1440,8080642276071874658451),(1441,262470492037476332793191841836),(1442,1153060609606852796),(1443,1013402285939949598),(1444,4612231007312170688537),(1446,945889556972060246200029601814),(1447,14094708639879320035353),(1449,3416373),(1450,9445746397714998100125),(1451,2793781),(1452,3514709),(1455,3449209),(1456,9335065933273747423377),(1457,102762605791365006471888902),(1458,27808430027330176501858324),(1459,1013428126947205273),(1460,1139531116677685405),(1461,262472607989607468980878123028),(1462,88254721089133026606358532),(1464,68009604521225754697244822),(1465,7932901679850289528979),(1466,77379554463061318557016224),(1467,1153060608197550268),(1468,18135842811238431282331656),(1469,14094852755069543628822),(1471,11363577184513824161817),(1474,4612122896731656658969),(1475,34231475014808256350252543395738337424),(1476,1391681012522254396),(1477,1711436584387518493),(1478,9076870067985174937806),(1479,208919893876828),(1480,208915598770236),(1481,1121512861085368344),(1482,1153060609606721693),(1483,554661822473859659052858130574),(1484,34714098371530974360876913147404806476809793323014),(1485,74357940935341591244529842),(1486,4612122896731656716317),(1487,1540284404713799750),(1489,841892317581220102634742194196),(1491,136905708314840),(1495,3137879),(1496,262470492037476332793527459884),(1497,3137847),(1498,4501428926438655279142),(1500,28412966863738020437475350),(1501,1139534415213011140),(1503,1139528917520195737),(1504,37783433305410893599178784),(1505,1387141674270367780),(1506,1711471770639220844),(1507,9076897086833086128283),(1508,8449599695888791535749),(1509,1116994974048518160),(1510,9445872502354264948909),(1511,1396149973036736550),(1514,74357940935341591244529847),(1515,4612122918174146879519),(1516,3514711),(1518,208915598770268),(1519,12544222866021097578525),(1520,1139544860908699810),(1522,1153025970023956541),(1524,4612122897831168360479),(1526,6288235297788901944896407315136536),(1528,37783433305411993916112928),(1529,479135186863242090425056509307759737626628),(1531,1031448573777313925),(1532,9445872502353862238414),(1533,67103463518288104782012558),(1534,100067437764742),(1535,13023838211936069525533),(1536,28412966809694825110355993),(1537,1117012568046501967),(1538,66499000599473590939918484),(1539,604181237950603191449312477208),(1540,1139537714687090857),(1541,1531279404817883156),(1542,299613529620333006754272223257),(1544,29319845511229499032936468),(1546,1121526064957112516),(1547,4612109404625277739030),(1548,13909259409475521249300),(1550,1153024870445277344),(1551,14228693133),(1552,65894427121817113412665477),(1553,113260906021007),(1554,15089733919008555704326),(1555,67102393593621030745907350),(1556,4649875535349972517949877382022667729516273670),(1557,7637807818416556556438),(1558,1531305793096949828),(1559,1639370194458083389),(1560,14499438108649850052614),(1561,11363577185613537116185),(1562,1711498158918287452),(1563,13909259409475521249305),(1565,4612231013362102345748),(1566,1711436584052219964),(1569,3136194219649335025689),(1570,3579051186508106293273),(1571,1261089810957910024),(1572,10330559516384881221640),(1573,92368640614409),(1575,14647097636781151133702),(1576,29319845686869884097691656),(1577,1540287703248265241),(1579,139104932790487),(1580,136904567431383),(1582,27808430166941764950343700),(1584,102770058275970783923052564),(1585,1396146124611698710),(1586,762648444787333532176175505428),(1587,1062976521022120100),(1588,1261030437799796758),(1592,9335115465172194926754),(1594,32039855016569794759639046),(1595,125901396811813),(1596,125354794885148),(1597,9003002017000365522965),(1599,963862685744357416),(1600,8301998720048258031644),(1601,1396198901304148006),(1602,999917878961578119),(1604,5192923323296841257563603413942417),(1605,26296424243129542303227924),(1607,119996218070701037062397972),(1608,9002984003701568995476),(1609,8523409190731656716435),(1610,140753461944496),(1612,33551491928950896100589612),(1613,40877939517238254298639882952757133456),(1614,41210530509533317509903960959219826808),(1617,66497856833787026402869393),(1618,8523409190731657134287),(1619,9076811514592278274246),(1620,9150553435095270719608),(1621,8302025728451950051468),(1622,1013424275099598984),(1623,103915527094429),(1625,4612172453921891459101),(1627,1720443782971187231),(1628,9445746394417134690464),(1629,77379554476576516559077533),(1631,66498853138115389255884921),(1632,8117364618637360734356),(1633,14094852763865636397081),(1634,954848891298914397),(1635,9003042556540749947013),(1636,9445746397715736690841),(1637,1040457422433992870),(1638,7895909108658213396501),(1639,1153052361591742640),(1640,9445872512251077689532),(1641,1153052360450637933),(1643,139100905914530),(1644,32038858770779428822024222),(1645,127008023109798),(1646,93694038664124370534998037),(1648,1720443782971244575),(1649,8302016732800855900200),(1650,1396149973036507155),(1651,1585320401255530525),(1652,1585320401255964704),(1653,68010268563462969030295694),(1654,29319919527918514005606420),(1655,127008761110703),(1656,7748189985645057212470684732071980),(1658,139104060407965),(1659,1720435537305067551),(1661,9150589481488032718968),(1662,9335183031808640229538),(1663,208915598762076),(1664,1261023840260243473),(1665,53199119357155448965939336),(1667,210013029621791),(1669,11437260579116744433689),(1672,208924121587772),(1673,32038784983802034472189980),(1674,1153024870512328767),(1675,262472003526792244406432153644),(1677,14094960845859116965966),(1679,1711436584052031547),(1680,68727597793372),(1681,74961555258889419034435704),(1682,9150553421901131186296),(1683,4949474987839121394242693149343949),(1684,626471413061253001856599474333),(1685,1116972980930379817),(1687,544953148775759880),(1688,77380071066480321991770272),(1689,1139536614907355305),(1690,141299458998326),(1691,15385147560759206117436),(1692,25636462686),(1693,210013029621815),(1694,9003002018100078477460),(1695,14094897806459651350560),(1696,1261030437799796756),(1697,3456759802610970293228846808983953707041439748),(1698,140753461969041),(1699,18135842874288826065534996),(1700,9445746396616023728281),(1702,1108012517295775942),(1704,7932955736241568268447),(1705,9113790571682171748500),(1706,1720442134375030846),(1707,210014103363639),(1708,56826646987983072070380302455355416580),(1710,7637744768021773295756),(1713,269902968788186869195566759980),(1714,51509734994936261081140763764432666646),(1715,76471494859125663271723153),(1716,1013431976714698909),(1717,981902380337037398),(1718,136354743648297),(1720,77378263010813479612579997),(1721,9335169515514481582200),(1722,15237433991081979469849),(1723,614083549412826601206813065336),(1724,1153025970829254801),(1726,67102725648525156399890567),(1727,1040455773166428295),(1729,14905446626656480772125),(1731,977398225181523992),(1733,9150292209824074612856),(1735,125358352932996),(1736,4612122918174616682528),(1737,4612122918172804513823),(1738,1026940575633998021),(1739,14942340134597927993410),(1740,14610298741271156064322),(1743,12987070831177568526368),(1744,12483698850),(1746,29319919473846178935898120),(1747,1139528367697231896),(1748,9297978721614351212598),(1751,14020088513049064284205),(1752,4501501003276764282912),(1753,62870636662092569238446220),(1754,7674633752569565028492),(1755,53198639737299335484866695),(1756,11363757328498919055401),(1758,262463237744553761983627837444),(1759,130307430326404),(1760,1477290084553752584),(1762,7674638256168252850309),(1763,9150566960191495512184),(1764,8707899145068238733486),(1765,1585320401456799761),(1766,549707643026093256057979797638),(1767,9335178535360133865692),(1768,14905446627756126617644),(1769,1153060609606852828),(1770,130855843766437),(1771,125907840303268),(1772,1153047412648550576),(1775,609136020532996765652402487430),(1776,139104663568484),(1777,1008898681883779112),(1778,8707894651365021622478),(1779,1008926177124515936),(1780,1099008066954502308),(1783,6752265023136403062824),(1784,9076770979996407218326),(1785,1540287703718486038),(1788,10810269458237556883522),(1790,68727597809726),(1791,1531276106215890964),(1792,4612077878327770497053),(1794,8486204919017993150497),(1796,1013431976714698912),(1797,549495783079452719),(1798,1153060608197394608),(1800,999917878962077875),(1802,3136194219649267900441),(1804,767611684168060962188527058950),(1806,1387141674270367764),(1807,1139547059529613432),(1808,8302030245798761267240),(1810,954848886466486293),(1811,9187491980684071469216),(1812,9003002018649834406021),(1813,9187469459386929922181),(1815,12544222866020157857817),(1816,9445746396616157954201),(1817,1477295581440802824),(1820,2150173130585465956269840052797468),(1821,1396146124611641369),(1823,549710667369995814319500083332),(1826,609133602681357510002217107588),(1827,3539065),(1828,1720443784515035223),(1830,8781690634858510205062),(1832,15385134050510482612274),(1835,1153025970829385888),(1836,188022327492687),(1837,139104127328388),(1839,11437373172956055117849),(1840,1585320401323090000),(1843,1540278906819698713),(1845,1585320400316006429),(1846,10330559516384881221654),(1847,10330415388002196004872),(1849,126454038732824),(1851,1153060608667197597),(1853,1000348642941646050462498267156),(1854,71938724074897649618436255),(1855,846844681832268992830538719254),(1856,77379554490089513994674321),(1857,1108016365720846375),(1859,1720443783441014831),(1861,11437260579116945760281),(1862,9076770979996205965462),(1863,1108016365720846471),(1865,77380440032882045167894676),(1866,8449622214436684669076),(1867,210015110283311),(1868,9187514498681872752846),(1869,74357461301979076927676551),(1870,563003285574426679),(1872,10330316306611035054088),(1874,136905574064343),(1876,10330559516384411435016),(1878,125354795540508),(1879,12618009843414642122777),(1880,123709823844497),(1881,1031444175731146949),(1882,116561924366485),(1885,8191210140627843072027),(1886,37783433305411991298613273),(1888,77379554490085665703985309),(1889,8117414157133615939717),(1890,129757741752483),(1893,9187491975735597891741),(1894,88517128732700),(1895,136904633532440),(1896,1153060608197492932),(1898,11363649245956354228265),(1902,1387212592636117012),(1903,37480611392548597035008028),(1906,117661570228367),(1907,66498779238544706290983045),(1909,3689794720588882346055),(1910,1139514621787815964),(1912,9039904516195933970589),(1913,8449622213886928781460),(1914,1711436585126035507),(1915,93702598165064096694992915),(1916,88517128732696),(1921,1035947774888738918),(1926,125907236135076),(1928,981897982156013608),(1931,125358553489492),(1938,6420241645857945133211),(1940,136354743648359),(1941,9039760383413524357277),(1942,1396220891536728102),(1944,74357719596934550942761128),(1945,105015642783906),(1946,69823657410009289765150852),(1949,15089819494548301324294),(1950,15827698275141298602004),(1953,9335065933273747808416),(1954,4503148070659668846165739286274198),(1955,6247705145133938837241673724141572),(1957,9150287705672744869909),(1958,76473561092629648060448925),(1959,4612122915425703084052),(1961,9150598491985956544632),(1962,633900261816938506417595457656),(1963,9150598490336890331256),(1964,9150598493085333971064),(1965,136354877866085),(1966,9335065932173363380383),(1968,8412372896833289904169),(1973,1720442132025958439),(1974,9150657026134043983974),(1976,74357461319977529968500898),(1977,126454307168284),(1980,1540282205959020614),(1988,5756068766866458976280),(1991,62871780364728738858016904),(1992,9335169517714511872120),(1993,9150661540731674001528),(1994,1139536614907412644),(1995,1153051260939264175),(1996,69822218365786218780942486),(1998,10939588632),(1999,1153018272368025661),(2000,1531274456545533971),(2002,126457864577158),(2005,77380587363618262116221088),(2006,9445746394417134698655),(2008,4612231013362437890068),(2010,11342733336),(2011,136354877866025),(2013,1013427027301343385),(2015,1139547610292060348),(2016,126458870366249),(2017,549700692145365843807275499662),(2020,126456051449897),(2022,126454038077464),(2023,77380587606836831250038941),(2024,208923115102300),(2025,1013431426489106595),(2027,11363433067675876753413),(2029,126459138850857),(2031,9187491980683735875782),(2032,14942245541958624911366),(2033,77379554490089513927573649),(2034,633900261816956551602497642616),(2035,5192910944804508034723052925460600),(2038,15302197369),(2039,10330559516385485201430),(2040,116562259910788),(2048,1062963875161890992),(2051,126456051998774),(2052,126459139350649),(2053,125354527105048),(2054,1153060608063275196),(2055,125359358738473),(2057,1585335794821341216),(2061,9076784491345179041942),(2065,1153048512159940783),(2066,5131999332532265356726569031352465),(2067,1261029338288168967),(2070,9445746394417000456352),(2072,11363757328497979400217),(2073,77380034145971123476807814),(2075,9076811514592278274198),(2077,69219231389185426411004063),(2079,37222724788102937235504225288597864583),(2081,563009332753899549),(2082,544988887400448032),(2090,139104932782293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2628954 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c8445c80fd140d 0x1aac54b86290a76 0x3f65588b05092a 0x5141c8c39d0721) (w 0xdce1338372828b 0xf6c21d8cd31721 0x136e03b8e6e8933 0x210c2c988b50c51)) (q (w 0x2e6428283df1ad6 0x181c2708b551d82 0x37f4547897b061e 0x297c171848b0ee6) (w 0x266409d83fb084a 0x3394745854d0706 0x26fc52c863d0822 0xd3c3e48145144e))) (q (q (w 0x2ac448287e310c2 0x1d9c47d8ad111fa 0x284c1da89590752 0x1bbc5cc43fb8722) (w 0x20cc3b98dfd151e 0x29642a683830276 0x2ac4430834f144e 0xac47d8ad111fa)) (q (w 0xf6c70e80ed1786 0xaf452f83f10606 0xea43b389050fc6 0xed44ac83911426) (w 0xd1c3e483fb0882 0x319c50045a393ca 0x10543688d4314ae 0xc0c2d1896d1722)))) (q (q (q (w 0xac66680ed07e2 0x2f0c70e8a5f04ca 0xfec22083db057a 0x51451389bf14b2) (w 0x21841a783470f92 0x23f455889050fc6 0xed44ac83a90ece 0xaf61c88a1313ca)) (q (w 0x9341208ccd06ed 0x25641d482bd0432 0xe443b289e5076a 0x1ad452b42bd8d7a) (w 0xdde1db89e5001a 0x1b6c38c84c10d11 0x69e0d383868723 0x295a1f8c0fb1fad))) (q (q (w 0xdf21fdc55703b2 0x3d21fbc35907ee 0x3d62bb85230ea6 0x179a2d1c17b036d) (w 0xf9c10e45c18c5e 0x8dc5aa45fd8ee6 0x2c7c34c8a48846f 0x2b444d788090aba)) (q (w 0x4fc3b388fb154a 0x1572301ca430c22 0x2b4455289af0d92 0x1aac23a8e328c53) (w 0x2ec450e866b0ade 0x1f241208387107e 0xd3c0cb80d501da 0x105430386210c36))))) (q (q (q (q (w 0x135c31483a90836 0x278c2c686b11492 0x21fc30186bd148a 0x23ec48188611562) (w 0x1d9c4cb890511fa 0x288c525813f1212 0x1dcc3b28a4302e2 0x1d341bd89e281ab)) (q (w 0x155c4dd89b30d7a 0x37f21bdc7c11492 0x3ad41be46039762 0x2d1438e84c70e76) (w 0x10042b487bf1672 0x16bc72d8bba8c37 0x12c4442463f9116 0x12c607d81730fa2))) (q (q (w 0x26121d1c1d90745 0x87c42746579902 0x25045e58d02843f 0x302c53942d385a6) (w 0x2c146304661960a 0xe7c50f466f96a6 0x1a661a3860c8cff 0x80652e81710401)) (q (w 0x27941bb86bd14b9 0xf9c2e587dc8d8b 0x1b2e1138d908d93 0xbce17984311425) (w 0x10c62938525088d 0x1432153c2a702a9 0x4fc53c8eaf169a 0x111e5688aa50c22)))) (q (q (q (w 0xa447b6450d81f6 0x3e5c1fc42918516 0x1efc76843f98f36 0xccc05484ce8a4b) (w 0xcce11e81b70b46 0x2c7a267cb85150d 0x149e5688aa50c22 0x1de2369c3a3145d)) (q (w 0x24b426d8d01027e 0x144424c84408ddf 0x1044377834b04a2 0x1f2458a8a8f0dda) (w 0x2414403896313ce 0x23ec56888fd1562 0x1b4c3b38903118e 0x49c65b8b0c8933))) (q (q (w 0x12644a685850f92 0x1d9c47d8ad112de 0x1ac467847238da6 0xe6410e825b07d2) (w 0x1dcc39189e70b96 0x2b442a7896f13da 0x1d9c48188c711f6 0x19cc5c6425b8da6)) (q (w 0x3c42391cfed0ec2 0x269c7f682d10646 0x151c06c8e448e97 0x40dc52d862b1c52) (w 0x1d2c3af87531c42 0x26a44d38fed05a2 0x1d7206cc5770a46 0x1f2459847518e4a)))))) (q (q (q (q (q (w 0x49a3aac5eb049a 0x1d5412d87c90c4a 0x2c3a3aac0d913ca 0x242412d824d067e) (w 0x27943e481270c4a 0x49e3aa8e2101b2 0x51c66085550b9d 0x1f2412085eb0242)) (q (w 0xef4377896f07fe 0x135c3e484111af2 0x241440387651352 0x277435889eb0ece) (w 0x16144a680d913ca 0x23ea0a3c3db024e 0x241440381cb07a6 0x37bc108433f8ece))) (q (q (w 0x18b44ed81a1023e 0x18cc5c38da087a7 0x1f2403282ef0882 0xe541e9833f025a) (w 0x3644f289a90bd6 0x7ac0938585129a 0xe5219fc4290482 0x51c19f896f07ce)) (q (w 0xf6c06c89e50da6 0xf940e58dbc828f 0x147c2ca8475072a 0x18944ee841f082e) (w 0x32dc67081391cce 0x277c4f68147131a 0x24144038585129a 0x1d9c47d8ad1154a)))) (q (q (q (w 0x3644f286d3024e 0x16542388aea828f 0x314c6618625083e 0x108219fcce10c3a) (w 0x14744378559027e 0x2c541abcaeb06ae 0x23ec5528ad1067e 0x27b44ef86d30ece)) (q (w 0x38221e9c47308e2 0xe5c71c86ef0a22 0x241440383d30c0e 0x12f419f8b470b6a) (w 0x51c5c887730f1e 0x2ac447d8aa515a2 0x16144a6876711fa 0x277c298863d0da6))) (q (q (w 0x2794093847113da 0x122c1ca43d381b2 0x277c4f683971c72 0x1dcc3c784bd0c7a) (w 0x223c1b743ff9562 0x277c143839511d2 0xf1c4ee83ff0c7a 0x12f448287e3082a)) (q (w 0x51c5c887730f1e 0x2ac447d8aa515a2 0x16144a6876711fa 0x11cc23885310da6) (w 0xf1e09380d913ca 0xb0c74b83970971 0x12f423883c707a6 0x51c5c887730f1e))))) (q (q (q (q (w 0x23f455888fb15a2 0x3644f286d30ece 0x1bba161c9ed13be 0x18843348e390a22) (w 0x14c44ef89ed0c0e 0xf1e3e485b50c7a 0x175421088691161 0x3a5c2ae8499027e)) (q (w 0x2d1c4828807078e 0x2b445c884bd067e 0x14c431e8585129a 0xb0c7bc89ed13be) (w 0x51c3c788fb154a 0x1d9c47e8ab10ee6 0x3644f286d3024e 0x1354671871487a7))) (q (q (w 0x277471c8da10792 0x96c24c83bf0dda 0xf4c58a8d3b0aba 0xb0c7bc87c9078e) (w 0x1b4448288071352 0x1e3c25e833f168e 0x2b440a38b910ee6 0x23f455888fb154a)) (q (w 0x49c2c2894d0ece 0x18f406c89e50da6 0x96e4f689df0a62 0x96c5478397078d) (w 0x1e3c25e833f168e 0x2b443b981471722 0x23ec4038ab1154a 0x1d9c4a6890511fa)))) (q (q (q (w 0x279436981270b0a 0x3664ef89ed01b2 0xd5c46f83df0439 0x11cc575861d0b72) (w 0x392455289df13da 0x2ac408a8a8f09a2 0x18444b1877311fa 0x1b4c4f78903118e)) (q (w 0x279c3b388fb15a2 0x12c41b7412781b2 0x1c8c4f541478892 0xe540a384d505b6) (w 0x2774390851d027a 0x1ea47578b9f0aba 0x1bb44eb8115024e 0x27b472487730c22))) (q (q (w 0x1f8c369854f13be 0x2a9447e8ab1120a 0x240c46388fb15a2 0x49e06c89e70ece) (w 0x143c061414783f6 0x1ac457540c38bea 0x3acc233829684b7 0x14547f687530a96)) (q (w 0x16e412d84d51cb2 0x2dc2818e610b6a 0x45c55289df13da 0x13447248127129a) (w 0x1dcc08a88fb15a2 0x240c46388fd1562 0x279c2a78c7f0ece 0x76a161c6d301b2))))))) (q (q (q (q (q (q (w 0x15744ed8aff025a 0x26a426a84711e22 0x45c3b388fb154a 0xcfe093894d0462) (w 0x36bc3c783c50511 0x14742dc85a11512 0x27b4061833f04b6 0x51c5528b5f13be)) (q (w 0x3924093894d0462 0x2ac43b9811509a2 0x104448188c711fa 0x1d9c47d8ad1151e) (w 0x31fc36980d913ce 0x24b406c89e70a9e 0x2c3a12dc96f0586 0x1b4c12d898d155e))) (q (q (w 0x279c3b388fb15a2 0x51c5c5812701b2 0x1b4c3b388fd1562 0x254a093c0d913ce) (w 0x7a402f804f0126 0x15d47a280e9042a 0x59c30380cb046a 0x277458a898d0ec6)) (q (w 0x10445d88313083e 0x241440389df13da 0x171c2da88fb15a2 0x26a41818caf0b72) (w 0x17c35b89f480bf 0x34fc2e3849b108a 0x2b4448188c70ee6 0x16e44ef876711f6)))) (q (q (q (w 0x1afc4c6414793da 0x1140c088bd025e 0x27a43ec856f1792 0x277407480fb01da) (w 0x51c4b682e70daa 0x171c2dc849b110a 0x148c5c8821d0b6a 0x2e2c4b7812713ca)) (q (w 0x277c48287e3100e 0x279c3b98d3f13da 0x2b4448188c701b2 0x23ba0a3c76711f6) (w 0x166c37883670d6e 0x17c54787af0196 0x23f44f289df13da 0x1dcc69f8905100e))) (q (q (w 0x23ec5688903118e 0xf5202fc3e50ece 0x236c02f8d210d6e 0x277c4f6883d1686) (w 0x49c4f285230a62 0x3644f387731a7e 0x23ec5688903118e 0x192a02fc3e50ece)) (q (w 0x4112065c60b0b72 0x32c02f85c709fe 0x231c5c5896f028e 0x3644f387671206) (w 0x365c7438abc80bf 0x236c46e8d630fd6 0x32e3c483d50732 0x27920a3c6350715))))) (q (q (q (q (w 0xef212dc1270e96 0x51c12d81a10ed2 0x263449680c38186 0x17c10c82230456) (w 0x25bc09389e50eca 0x3644f381711716 0x27943b280c280bf 0x30e11a8171024e)) (q (w 0x24b20a3c6191a0d 0x2e2c4b78dcb0186 0x51c4c68903118e 0x3644f388fb15a2) (w 0x20a433c82728187 0x30c30a8d990b36 0x8741b785c701f6 0xf7c3bb835105aa))) (q (q (w 0x277c4f6805f058e 0x49c06c89e70a62 0x24143f188fb0ee6 0x1d4c7f6405f8ece) (w 0x45c29185b50a8e 0x27944a6857b12de 0x3644f38b8b024e 0x178c3a540c380be)) (q (w 0x1e3c1ed824511ae 0x25342bd81170186 0x49c4f2852300be 0x279c5c5896f0ee6) (w 0x30e1d5805f81b2 0x87417586b70195 0x89c1f08e6b17ba 0x1dcc4ef89ed0b96)))) (q (q (q (w 0x240c46388fb15a2 0x276c12d41478ece 0x2774073898d046a 0x25bc09080db072a) (w 0x279c061894d028e 0x17e585805f01b2 0x27cc2fb811f197d 0x30e09389e500be)) (q (w 0xc9c20882a302d1 0x18641fa87b113ba 0x36fc39d877101ce 0x33d459c8b95131a) (w 0x2b443df850717c2 0x30c203876711f6 0x26a45df85f7129a 0x49c4f280d913ce))) (q (q (w 0x30e02f89f30e9e 0x1efc6bc84290779 0x2d143be825a81cf 0x17c4f985690f7e) (w 0x39c2438974828f 0x5c402f89f30eca 0x51c07b8d2f1896 0x30c4b782271fda)) (q (w 0x2632073c0d913ce 0x39ac67380e717e6 0x196c4818071118e 0x51c07b87671a5e) (w 0x89c4ef89ed1fda 0x3644f380c312de 0x1e9c0ba80088187 0x19cc2f0877d11c2)))))) (q (q (q (q (q (w 0x96c36c875f074a 0x27cc3a78fed134e 0x30c4a6857b00be 0x27c202fc12713ca) (w 0x17e02f80c381ca 0x1e8c4ee83db12e1 0x1f0404f840f129a 0x278c07289f10376)) (q (w 0x144474040d980be 0x32e4285806a81cf 0x93c2bf8e310cce 0x1ac44f8406b8f92) (w 0x2f44ee412781ca 0x2ce41cf896f0ad2 0x27b436c87bf19ea 0x27c402f89e313be))) (q (q (w 0xbac06540bd81ca 0x170c69081150782 0x51e3b98a8f04ae 0x7a20b4c6e51e21) (w 0x2b1208ec091023a 0x231c0a341758e9a 0x23ec4818ab115a2 0x277c4f6876711fa)) (q (w 0x278c00689f10cea 0x1f24387424580be 0x23ec5688b150dda 0x3c4436d850b0ece) (w 0x278c06789e50c56 0x312441a425b80be 0x8544c68b4f0442 0x1a7c35085671846)))) (q (q (q (w 0x2a3c58a84110dda 0x201c568892d1896 0x241447d851110c2 0x1f243b386670cd2) (w 0x38412d875f0ce6 0x9144f380cf13ca 0x278c0ba89f3129a 0x27ac00689f100be)) (q (w 0x6340c1425b824e 0x864128824d1896 0x1d9c482880704b6 0x5d44f9824513ce) (w 0x27ac00689f1129a 0x91602f89e3024e 0x278c067806b13c9 0x27ac00689f100be))) (q (q (w 0x27ca035c245024e 0x1ac4f38147017a 0x240c5588ad1118e 0x27b43b388fd11f6) (w 0x344f8867513be 0x27ac122805f13c6 0x320c10a406b824e 0x1a8c17e82190e42)) (q (w 0xc7c4ee89c91686 0x27b418182c90856 0x1dcc12b82eb13be 0x241443085c31a42) (w 0x1d9c47e8ab1160a 0x17c4f1800d13e2 0xe7c4a640bd8516 0xe541d983df040a))))) (q (q (q (q (w 0x34843b389df13da 0x27c43b982570b86 0x81602f89e3001a 0x19cc35080bd1e61) (w 0x30144b740bd840a 0x38407481c31e22 0x1a8c22b82190a76 0x1bb46fe8bb1095a)) (q (w 0x2ac410289dd017a 0x23f41ed82eb160a 0x1854690898d04ae 0x18643b987670c16) (w 0x277c4f689f30b86 0x27c43af806b0c0e 0x5d402f89e3001a 0xb245ea82e0817b))) (q (q (w 0x26320bac75f0ce6 0x1cec1c18add083a 0x2bac6fe41c3869a 0x2632102c627083a) (w 0x1d0c2d8820519d6 0xc0c18e831f0386 0x25bc0ba89dd0556 0x24142e885cd10c2)) (q (w 0x1d9c69085930a52 0x1b7436d89f31e22 0x26a44f686d10db2 0x1a44035860713be) (w 0x17c4f1800d13e2 0x11e474780bd13ce 0x19cc350828b0d3e 0x375424041758ebe)))) (q (q (q (w 0x10c7f88319072a 0x17c0ba86850d0e 0x227a0bac75f0ce6 0x3bc46d041c38afe) (w 0x24641c68f110882 0xb243e4824d195e 0x279c03586071352 0x1a7c23c86a1017a)) (q (w 0xecc4b7875f0ce6 0x5d4200874d13e6 0x2632102c05f13c6 0x4b420e824d042a) (w 0x24144308c63179e 0xaac3b3831d063e 0xecc4b7820513ba 0x5d4200874d13e6))) (q (q (w 0x181c74786a10516 0x27c43af867300d6 0x279c02f89e3001a 0x2b740324175817a) (w 0x181c4ee841d131a 0x1c9c05e89e700d6 0x10041d9896f0e56 0x27cc0ba86ed1bfa)) (q (w 0x278c00689f10e9a 0x1a746a8406580be 0x3fc0f9898d086e 0x201c03281c3129a) (w 0x1d9c6fe89050822 0x344f8806b0c0e 0x2f44f3805f13c6 0x1cb439581750dda)))))))) (q (q (q (q (q (q (q (w 0x1963a689f30802 0x91c33287070ccd 0x15246b841c38afe 0x7cc5a386f90f92) (w 0x201c0e1894d01fe 0x1d9c6fe89050822 0x181c4d483b312de 0x344f8867300d6)) (q (w 0x2f44f3805f13c6 0x70e03281750dda 0xd920f9c4871149 0x1a14343845504ca) (w 0x7cc4f9420581fe 0x70e05e89e70386 0x1e943be86fd02d1 0x15a43e080d90986))) (q (q (w 0x279c33989a904fa 0x70c0328175017a 0x6dc249866880cb 0x10745a386f90f92) (w 0x181c4d48dfd0822 0x279c00689f100d6 0x27740ba86ed017a 0x1944f981c3072a)) (q (w 0xe9c728884080cb 0xe14026829b105e 0x3fc3ba40bd8706 0x18452d848281b3) (w 0x2772030c75b0afa 0x49c4f541698eea 0xd341be406580ca 0x1ac0678de2824f)))) (q (q (q (w 0x17c4f1806513ca 0x129403040658186 0x16244d34061801a 0x2c1429d84550da2) (w 0x16d461d876711fa 0x25bc1d9840100ca 0x17c4f180e513e2 0x25bc1d98b3c80d7)) (q (w 0x17c4f1806b031a 0x33c07089e480d7 0x17c4f180e513e2 0x27cc2f685dd1e22) (w 0x27c44d3806500d6 0x1145b1406b81ca 0x278c4f680e9021e 0x115c6fc40c380be))) (q (q (w 0x43e01782730a32 0x3fc61b85350a76 0x344a0bac8fd160a 0x4ec2b98389052a) (w 0x342c07e83628387 0x3cec43383eb0786 0x1ec44e681c31fc2 0x5d41ca89dd13f2)) (q (w 0x6e433a89df13da 0x34843b9821d05d6 0x201c43080650b6a 0x23f45588b05120a) (w 0x278c3b388fb15a2 0x3f607289f100be 0x382c4f586771851 0x27b45b18c4f107e))))) (q (q (q (q (w 0x1942da867513be 0x1dcc26a805f13c6 0x1342a641f3960a 0x55c5b8404d979e) (w 0x104420e898d16ce 0x112c1ef81f3009a 0x25342bf839f13ba 0x241447e886101fa)) (q (w 0x1d9c4f28d2105d6 0x27c43b980cf043a 0x27cc78884d501ca 0x1ac2f885ef0bbe) (w 0x16d402f89e30c7a 0x10a40b4404d80ca 0x17ec29d8a330822 0x31fc256845702ae))) (q (q (w 0x51c06586070c22 0x2c145588ad1118e 0x23ec481898d10c2 0xbac1ef890511fa) (w 0x1f34690876703da 0x16d433a89df13da 0x17c03285ff13c6 0x279c3c280e513e2)) (q (w 0x16f2035c94d009a 0x32e2ff8c1f098e 0x1a8a035c06b03f5 0x14cc2d2872119ba) (w 0x3bc0e18abd18ea 0xe544ee89cd13f2 0x34843e682eb13da 0x2c14482880710c2)))) (q (q (q (w 0x23ec56888fd1562 0x1d9c48188c70732 0x17c4f180e513e2 0x240c463839902ea) (w 0x1f34690876705d6 0x16d433a89df13da 0x1942ff81b913c6 0x1e1407289f100be)) (q (w 0x1ae035804d13ce 0x17e478882d113e1 0x27944f980650bca 0x17c4f1806b0746) (w 0xe6408740ef81ca 0x231c1728bdf0a76 0x240c60c8b050cde 0x3944f8876711fa))) (q (q (w 0x27b4077896f0206 0x1942da867513be 0x17c4f1804d13ce 0x272414c80bc81df) (w 0xfb44ee82cb0782 0x278c4ef89ed072a 0x241443088fd00be 0x89c0fd40bd8ece)) (q (w 0xba40cd81cd01fb 0x1ac33a80bd058e 0x87c482881901de 0x146c38d872116c6) (w 0x115c4238865101a 0x2c1444a85190a76 0x231c1cc89ed11fa 0x16d44f887671206)))))) (q (q (q (q (q (w 0x278c02689e700ca 0x73a05ec9df00be 0x3f6163819b01fa 0x1fd46068bb117d9) (w 0x3f43bc85191082 0x115c423880d017a 0x225429d851b0a32 0x1ac1d189df13da)) (q (w 0x241440c886101de 0x87c1cc88fd160a 0x240c46380650b6a 0x27c402689e70ece) (w 0x2cf205ec05f13c6 0x2f40c680fd81de 0x2f602f89e312de 0xdf47088479134d))) (q (q (w 0xeb443c88bd0502 0x1644259898d0816 0x27944ef89ed129a 0x2414403874d0746) (w 0x2c1407780c3080a 0x240c463839911fa 0x1344f389f10ece 0x3c442da805f13c6)) (q (w 0x19405e85e50bf2 0x39407e806b13e6 0x17e616837c809b 0x27a47f686ad0685) (w 0x7640a2404d809a 0x76410080658a62 0x8641ed86a680d7 0x2f6120837f05e6)))) (q (q (q (w 0x17a4598862f114a 0x13d42b640c38f82 0x17a406189b681cb 0x1e8a061c0e90f82) (w 0x72439c8523017a 0x1d3c24e80e90186 0x2f63e085e91662 0x3dc66680d71309)) (q (w 0x1ce421e87a28187 0x1d3c59880bd0a8e 0x2b9a05ec7c10bd2 0x30c555865b083a) (w 0x864126824105e6 0x1f042f48d490c7a 0x2f42bb837f0b06 0x26f47ae89a28187))) (q (q (w 0x15dc2f48a5d130a 0x30e06180bd0b06 0xaf2077c6331fc5 0x15dc06180fd81ae) (w 0x15dc07e40c3817a 0x141c4d140fd817a 0x3f44ea8a5d1212 0x2f42c185770186)) (q (w 0x30e6f98a5c817b 0x160c598843d116d 0x39207ec5e90f82 0xc34331854709c6) (w 0x18bc2d785230aee 0x3f44b280d712b2 0x17a43a78d49017a 0xed402640bd8f82))))) (q (q (q (q (w 0x1ac358837a81cb 0x257a035c0bd0376 0x1adc358895d01c2 0x1ae05e806b1b4e) (w 0x3f63e0857d0209 0x1ac05e8da712ca 0x6ec1dc8e1e820b 0x1ae05e806b020a)) (q (w 0x4161db86b50099 0x14d2087c0bd1c3e 0x15b428a812d0572 0x389c27185b51fbe) (w 0x15f431782411f5a 0x17c47f1416981fe 0x86c11089851282 0x5b20bacc430432))) (q (q (w 0xef428286d90d52 0xdfc62c89d502db 0x43c03581710f82 0x85c4ce410f9bc2) (w 0xedc0268169031b 0x43c2228a4714e6 0x43e03580bd0f82 0x13410b8169133d)) (q (w 0x1f040068a57076e 0xef20b4c1d900d6 0x70e035817106fe 0x109437e8bfd1f55) (w 0x2bc604869f0d4a 0x5d44d18ae70386 0x18bc339875f08f2 0x387c4ea8a7314f6)))) (q (q (q (w 0xdfc087855702d2 0x1ac05e87c10c7a 0x14ec2da8f42815f 0x116407f8859160a) (w 0xe0c1458cda821f 0x1f0466b84410822 0x18f4573810f069e 0x1aec02689d5068e)) (q (w 0x2f470f8a4f0c5e 0x39f2087c06b015e 0x43c37e829d0856 0x1aec02689a3068e) (w 0x5d40578f5b015e 0x1f0470f8a4f0c5e 0x132087c06b017a 0x43c35d8169876e))) (q (q (w 0x1f040b640af815e 0x1d940b8837f0e9a 0x1a32035c0af00d6 0x2f4035801108d2) (w 0x1bdc667406b893a 0x1f040358a6d0212 0x424340406b815e 0x24f440284da815f)) (q (w 0x38744bf8b6110a6 0x1e8c1ed8407087a 0x274c3be85dd0f82 0x1341a386810d6e) (w 0x255205ec06b0d7a 0x3bc40d6897f1c2a 0x6bc05e87291ee2 0x274c2ee862b15c2))))))) (q (q (q (q (q (q (w 0x1ac3af8797138e 0xd1c34080ff0d6e 0x3c0a05ec6bd009a 0x1a0405e8a6d03ae) (w 0x134358806b068e 0x1a643cb40bd8d7a 0x4263e0895f12ba 0x26cc52486810f2d)) (q (w 0x6ec08480bd068e 0x1af402686b70d62 0x2f4032837a817b 0x34cc1d740bd8d62) (w 0x13b40578d948213 0x6ec5dd857702b6 0x1adc02680bd0212 0x2be03587c10d7a))) (q (q (w 0x1e7c53d8cfd0099 0x36fc0c286ad0d76 0x275427688f714e6 0x16bc2bb878302b6) (w 0x1f042f4874f1776 0x3478140bd8376 0x2be4737410991ee 0x26145b087ff1282)) (q (w 0xf6c203843d05be 0x268a087c7c10f46 0x3bc40d689851c2a 0x1d7c08787291ee2) (w 0x6bc4ea896514f6 0x18ac0308ae10efa 0x1ab42ab81090bba 0x1ac05780bd0376)))) (q (q (q (w 0x29ca087c3470d02 0x1320b6cde11d4a 0x2bc0b686bb021e 0x1a0415b8468821f) (w 0x1e7c08585250efa 0x316436c89d51f22 0x2f43e0810f0e9a 0x2fe205ec06b015e)) (q (w 0x43e3e08e1f1f22 0x1ad42f685dd0211 0xedc0bac04d158a 0x12a087c1ff021e) (w 0x1ab44708a7b0b0a 0x387c52e8a7311ee 0x1f041a38681076e 0x1ac05780bd021e))) (q (q (w 0x13435d83b0830b 0x2bc05e810f030a 0x1ad42ab406b80d6 0x2f631588f6815f) (w 0x43e712847712ad 0x1ad40c2c3a90099 0x6120e1c06b06f6 0xce436241c98d7a)) (q (w 0x15a431f88a50752 0x70e0e1806b0bd2 0x1dba0ebc06b0751 0x3840ba41d98436) (w 0x1ad435d816d14f6 0x1ac50283fd009a 0x1af4026416d83ae 0x387a0b6c16d03ae))))) (q (q (q (q (w 0x14c40358065140a 0xce2032c16d0386 0x4dc05f4085810a 0x3dac5e740bf8446) (w 0x5b620d8aa715a2 0xc2a0bace9d0745 0x1ac44b241c3823e 0x7b60ce8b7283af)) (q (w 0x7ce098813b0ac5 0x318c75480491c31 0x3d1c412882d03e6 0x106c4b68dd08093) (w 0x8066d48a1083ff 0x876662892f130d 0x12210fc0cb03d1 0x241443088070fc6))) (q (q (w 0x33c50940498ece 0x375a122ca151422 0x12212bc013056e 0x226c3f74049869e) (w 0x60c0be8e6b00e2 0x284a038c805118e 0x351a12dc065013e 0x9e4026427d81fe)) (q (w 0xa567ce89ca84f3 0x28f214cc6b71191 0x16020a9c15302b2 0x287c4d189850b96) (w 0x33c2b841598ee6 0x142c71842a38a9e 0x349c08442b78bde 0xb0e36e87148573)))) (q (q (q (w 0x1a84237828b1cfd 0x379a164c13f0d3e 0xc02168c6370c6a 0x138414442df8682) (w 0xbce533854c85d3 0x12aa17ec6b31479 0x11b2180c62b0c5e 0x7560068c5903aa)) (q (w 0x272c185c00d1a55 0xc66226804d0d6a 0x28f418ec6b111a9 0x16d4380432798b2) (w 0xc9c690875f0d42 0x28f419688cf04be 0x114c34386d118b2 0x11a42bb83010f0e))) (q (q (w 0x7a193c44d04c6 0xf9c26383db1956 0x11a407f81291482 0x100447e88cd183e) (w 0x5c419387670ea6 0x233c62c8a3d08aa 0x4a62298787065a 0x2dd47f8870318cd)) (q (w 0x93c3af8ccb0d42 0x252c14a857f0f92 0x97c3c384530252 0x1944694129889a) (w 0x1adc51e4327813e 0x11343c281d50673 0x2762094c1291192 0x4a62268129064e)))))) (q (q (q (q (q (w 0x343e186ff0e1d 0x127419c844d05ae 0x118446484c90982 0x3435688d483ab) (w 0xc6219fc9d505af 0xa540b880870582 0x3b14381870d1c9a 0x113412f878708a6)) (q (w 0x75628881d508d6 0x7fc3f98823045d 0x1d405b8dfd121e 0x21c376813f147a) (w 0x234c1db834f00d2 0xe741d482c10e2e 0x22ec0b88319068e 0x18f4226825f0f0e))) (q (q (w 0x234419388cf0f92 0x161c7e943198252 0x93c336866b16ea 0xc644a582950b0a) (w 0x7543e4844d04be 0x13435c8a3c83ab 0x1d1c1318468852b 0x233406789d504c7)) (q (w 0x113409488d103aa 0x1132094c1d508da 0x1f143c141d5938e 0x11340ea89d50633) (w 0xa520eac8d108da 0x11344a58fb50772 0x2b7c6ac42959192 0x88c09c86130c3a)))) (q (q (q (w 0xb5e16b88c8864f 0x23ec40484271361 0x402435c804d0ece 0x75414a82d7147a) (w 0x4a4476844d1192 0x12444f78b4283ab 0xb04469806902da 0xd1c1ce86cd07ca)) (q (w 0x21fc5c882f70392 0x171c2dc8ab115a2 0x348447e88fb1206 0x1ac435e804d0ece) (w 0x97c22a84431176 0x233c3b9812911da 0x1b442298787065a 0x7260ea844d1d8a))) (q (q (w 0xa56006810511a9 0x72622681c913aa 0x98e0ea82630899 0x1a1c29d80ff0801) (w 0x348447e86d1160a 0x1af40268fb50ece 0x23342e18263147a 0x23b422684550392)) (q (w 0x75419688cf0252 0x271a094c4530f0e 0xcfc46781290d1a 0x233c094868d1192) (w 0x7562fb83f48393 0x14e2131c2991479 0x233c14c812908a6 0xb5c356810885af))))) (q (q (q (q (w 0x724251849f0952 0x4a422985391192 0x16c05a42d7919e 0x2d600d81c880b7) (w 0xfea04dc7810135 0x18c416841c99266 0xbde0068e9885a3 0x20216ec2dd0845)) (q (w 0xacc1d140818486 0xcfe08f8c208567 0xc8a1a1c5111959 0x143c0bb4323893a) (w 0x3be11f80ee82ef 0x1ba211fc8a30745 0x10346b343638e9a 0xd9e37c848486cb))) (q (q (w 0x2baa1bdc6c1094d 0x1b046b143838d86 0x76e4fd81da870b 0x168a199c0db0665) (w 0x10b464d438981b6 0xe5e11e898e8717 0xe8a004c3fd0011 0x1e741fc43a78e3e)) (q (w 0xae63a982b88753 0x33c21d6c43f1401 0xf5c0f443af892e 0xcf619e804c8763) (w 0x1321a2c3450099 0xe740264347868e 0xcc6198804c873b 0x132197c32f0099)))) (q (q (q (w 0x1fc02640838106 0xa7614e804c80ff 0x132150c2a10099 0x9dc026429f853e) (w 0x9ee13d804c84ef 0x13215dc2bb0099 0xb0402642bf857e 0xaae15882aa809b)) (q (w 0xa0a156c2b10559 0xac404442838562 0xac615883bc8113 0x982003c131000d) (w 0xbc42a142619a72 0x1d4c7798577024a 0x100413c868a8583 0x30dc07288e685e3))) (q (q (w 0x3f4434443b584ca 0xed647e8ab1076a 0x12448288070395 0x15d44668767025a) (w 0x2354178875f0582 0x239c46986b10d7a 0x23b41688b67086e 0x113c09484530886)) (q (w 0x19d4251849f08a2 0xbc41da87668583 0xb5c2e184530252 0x16d463d8b32876b) (w 0x1a9414f8d2111a6 0x99435888d50ebe 0x1d4c6f2868b0da2 0x114422783b5119a))))))))) (q (q (q (q (q (q (q (q (w 0xb5c16084a30952 0x1af4229812905e2 0x5a451e42c1932a 0xb0408486b50582) (w 0xb0625184a9093e 0x1a2c17cc2f90505 0x1a121dac747182a 0x233217cc68b05f2)) (q (w 0x15d417b812d0b3e 0x128c228844f05ae 0x37f217bc63b0eb6 0xa7c37688d3083a) (w 0x114c3af86a50d3e 0xb04227831d05ae 0xbdc178431d8d7a 0x42447382230d6a))) (q (q (w 0x128c2548c591bce 0x1d1c3458265093e 0x7ac0948a3d08a6 0xc7451e83b90582) (w 0xbde3a9868a8583 0x392178c2f11191 0x1adc178431d8d7a 0xbc635e84530252)) (q (w 0x28f21dbc3b51ec1 0xbf218ec31d0772 0x4a435788c9076a 0xc2c46a42fd88a6) (w 0x92c04342fd85fa 0x23b402687c90602 0x30ec2da85c3068e 0x7c36d825f01fe)))) (q (q (q (w 0x28f434486d12086 0xb0412e868b0e8e 0x239c22982fd0252 0x21e14c82d7063a) (w 0x97e51e82fd02d1 0xc644664087810e 0xb0217ec339010e 0xbf446482f704ba)) (q (w 0x21c46684530252 0x28f43a98298810f 0x2cc42188ecb0a86 0x4a42f5824d1502) (w 0x17f416b42998f92 0x4a43a48e928583 0xb0451e42fd8f92 0x7c2a285b505fa))) (q (q (w 0xc740948299024a 0x10a472f88d2824b 0x234418e88e70822 0xbe41a34299810e) (w 0xbf635e839c8583 0x11041ed8e1d11a6 0x1adc46487530582 0x4a443087e30532)) (q (w 0x28f412087c908a6 0x28f472381250b06 0x1c5a14cc1250b06 0xd1c2888343091e) (w 0x884034807b11e6 0x2414403817d02fe 0xa644ca81390ece 0x28f404388d10f92))))) (q (q (q (q (w 0xc7447381250b06 0x4942c182628533 0x114412e868a84c7 0x4a413187530a96) (w 0x97614c80e908a6 0x16d42f585fd003d 0x4942c18a3d04ba 0x88c30b401f85ae)) (q (w 0x2a944828807064e 0x1d9c48188c711f6 0x4f45648284824b 0x10844358c310fda) (w 0x1dcc55280fb088e 0x2b443088a8f09a2 0x2ccc1738cd884bb 0x1f8c16a86bd04ba))) (q (q (w 0x2b4454784d1120a 0x184408a812511f6 0x231c3b988fd1562 0x7c47687671206) (w 0xc74473808711a2 0x49622188bb05ae 0x9c4223839d11a5 0x114c09482f71192)) (q (w 0x21c468876711f6 0xc74473801f11da 0x97c09286bd04ca 0x23b459682b2803f) (w 0x234418e88e7019e 0x7e00f88cd010e 0x340b483b711a9 0x114c094801f147a)))) (q (q (q (w 0x21e14a8a3c803f 0x496043801f05e1 0x74206ac0d514a1 0x72c4194129807a) (w 0xdc2028c05108e6 0x74607d817f004e 0x166212ec7810b65 0x2c406819b091a)) (q (w 0x23a005c0d3008e 0x3664163864909fa 0x2f7c25d8a290016 0x1f9c4298b591c5e) (w 0x53c2b187d11546 0x19bc3ff8183008e 0x2e06980ff17fe 0x53c0e98ae91545))) (q (q (w 0x1ffc0c180470016 0x2e06980ff0cde 0x8c1b587211631 0x2e8a011c0270052) (w 0x73c40a8b171602 0x1ffc0c180230016 0x1ed2005c0ff0cde 0x3d1c1878ae30c2a)) (q (w 0x2c5c58081c5179e 0x204440a8aa715a2 0x132011c41b01fe 0x7145e783470516) (w 0x360c20d885b0053 0x1ed2023c2650fae 0x12ec1928d990de6 0x218401440d39c5e)))))) (q (q (q (q (q (w 0x11c48e80d3113a 0x3fc0c1806904ca 0x1f5c6c1841b0fa2 0x2b445ac80d28053) (w 0xdc2023c84b10a6 0x360c20d80470052 0xd3c07f87d10fae 0x2f3c18787b48053)) (q (w 0x2274449886115a2 0x125c24a859d064a 0x8c01481cd0336 0x20fc20d880b01fe) (w 0x1922011c3dd07c6 0x1fa46cc808f0172 0xa425a86508053 0x2c1440c88c1039a))) (q (q (w 0x1c6c1e58535113a 0xf8c07f81830046 0x36643da40239016 0x1a3c22e871b061e) (w 0xdc47178bdf179e 0x2d4c5828aa715a2 0x106c01187ff0ffa 0x226c0f9883f104a)) (q (w 0x3fc098813b069e 0x1bd2011c3e307ba 0x117a014c77d080e 0x11e1a7812316ae) (w 0x4dc11380230015 0x2b444658d3e8047 0x201c1f18bb10e36 0x2ab462e845d0ffa)))) (q (q (q (w 0x8c5188e6d04fa 0x89c07c834f008e 0x2e605480cc811f 0xb82066c00d1d9d) (w 0x2ce2069c33d0662 0x18bc05e40f98f7e 0x48e2be8368817b 0x66e36d84610d11)) (q (w 0x1b6c1a387c90e31 0x97e35e81cd8a16 0x732131c4a10645 0x97c1318a7b0d6a) (w 0xcbc6d9425f8b06 0x32402980c484c7 0x9c608f815c80a7 0x352019c0330111))) (q (q (w 0x68c09240d5819e 0x9f615282a905c2 0x153c02580d70391 0xdbc0158272852b) (w 0x1fb41ef835105aa 0x68c1aa402b904e 0x17d423085448347 0xaa66ef8df08533)) (q (w 0xb06339827b17ed 0x324216ace2909e9 0x13c432a42d788ce 0xaa629182a885e3) (w 0x6740cf8695010d 0x2cd217bc211042a 0x1222017c02f005a 0xa7c47c430187be))))) (q (q (q (q (w 0xc3e03f8db68617 0x2d216cc4e305b1 0x20aa05ac011002e 0xd8c59c431d88b6) (w 0xc9608586d90d26 0x15d201ec03d0761 0xa740aa432789ca 0x6400e8124865f)) (q (w 0x17b42ee80138026 0xcb43408b028033 0xf4439b80d30d0a 0x1e1405a8b391ba6) (w 0x26da00ec74d0db2 0x27c50c40b58c5e 0xce65bb832c8663 0x52141c0430505))) (q (q (w 0x131c33440158a0a 0xd0e1268b54867b 0x33221a8c24d1ae1 0x5c00f43558b0a) (w 0x1bfa1b4c01b0022 0xdae22087150812 0x4a1dad02d0025 0x40b433385050bb6)) (q (w 0xd562c2824f06aa 0x240451b8cb90025 0xed21dbc5770482 0xed62bb8cb91246) (w 0xef651b86330025 0x32e465d82b70025 0xd9c81942b7849e 0xf0633986f9053a)))) (q (q (q (w 0xf0e13b86dd18cd 0x7c1c9811f0405 0x2b439b873f0e7a 0xa94194852f0162) (w 0xda435f83510df2 0xd42056c4290ec2 0x1a1a058c3470782 0x80e3a686e704ee)) (q (w 0x14ec1ed80e9043d 0x2c1422a8c1f1a6e 0x31dc29d421f8b86 0x4a152cc371f62) (w 0xbc29d43698156 0x115439f805e8727 0x17e20086890d0e 0x6c00880170249))) (q (q (w 0x2ac461e8a088023 0xa9200bc5c3160a 0x23f45828a210402 0x24c403b8ea08037) (w 0x1fc0b280668403 0x14ea033c47f0542 0x24143f183710bae 0xab2152c8fd160a)) (q (w 0xd645cd42ad863e 0x17602e82ac863f 0xab636e809305bd 0x347a1acc34f1b71) (w 0xdec3c543c187be 0xf1e10481de878b 0xc3a1e4c16508f5 0x70c0098125012a))))))) (q (q (q (q (q (q (w 0x28545a489728797 0x13c1f9848287a3 0xf561e8895087a7 0x2f221ebc89b18c5) (w 0xe14366411f823e 0x1d4c16b42c7858e 0xf867598b0885af 0x31a121c2430361)) (q (w 0x31e11981b106d2 0xda63df840705dd 0x31c1f1c5090025 0xc720d8c3450362) (w 0x21c47d0853b1816 0xafc1b28424863b 0xd145b483690362 0x307c34443658022))) (q (q (w 0xda636e827705be 0x1b64101832f1a51 0x1d7c33983630e9a 0x444bb90071442) (w 0x80e1018d2887d7 0xfac3b387850035 0xe7458780ff12ee 0x1b6433982048037)) (q (w 0x34d419243eb8e9a 0x401c1e880111442 0x6c587839d12ee 0x3a0c507401b8c7a) (w 0x186467b841d0dda 0x39ca1e8c8fb15a2 0x1efc19243ed81ca 0x44072900b12ce)))) (q (q (q (w 0x3cd413d868887e7 0x51c11a8607043e 0x164480589470d6e 0x2abc69086d101ca) (w 0xfcc3c285c319fe 0x1431e876507da 0x2b4447e8ab106fe 0x1d9c48188c711f6)) (q (w 0x3b7a0a3c0110036 0x1c6c69c8d3b02da 0x14ec29b86410b86 0x2c14403802f0636) (w 0x3fc47d8ad111fa 0x24143f18b7f05ca 0xfb64b8834f0ece 0xdfc00286b10091))) (q (q (w 0x6e40a383ed0d6e 0x1b6455f41478036 0x17140818107054a 0x40e47e8a6d1ee6) (w 0x41e3a6836317c1 0x3944b342a58022 0xa96339832f054a 0x40c15280e52015)) (q (w 0x2cba152c34f0ece 0x23f455882a51716 0x1d9c0a381030ebe 0x29ba152c01b069e) (w 0x3ab46068e2f0cfa 0xe4a1f6c37f000a 0x19d41d28049043a 0x38945bf826507da))))) (q (q (q (q (w 0x51c0818691054a 0x241447e87e3160a 0xdfc1a78767000a 0x1d34101401b8036) (w 0x19cc5288adb06c6 0x3a41b041038022 0x99413d8b33003e 0x10406581e2803f)) (q (w 0x1454232801f0d16 0x21142c882c51156 0xefc795819f01ca 0xda411a82e1084a) (w 0x1dcc4b6816d195e 0x292c3b281030f0a 0x29243af8673065e 0x1d9c47d88fd069e))) (q (q (w 0x41c528401f8022 0x265c00f89791716 0x1d9c47e83d11562 0x19cc197839d1422) (w 0x1ac435b8a490ebe 0x4431e801b1366 0x2bc431b8fc28037 0x8cc0b385090156)) (q (w 0x1ecc5a1401f8022 0x3b541bd40cb9932 0x8cc0d841039b72 0x1bec2628012820f) (w 0x51e38c87110e6e 0x21a101c3090511 0x436291810d13fa 0x87627a853d0551)))) (q (q (q (w 0xcfc39681ed0249 0x27f42a38e8d2036 0x25946c3811702ae 0x7b63af85230a9e) (w 0x23da119c0eb1135 0x29ca152c0e10646 0x11404386bb1792 0x60c07480ed029e)) (q (w 0x153c400806f18d2 0x35b2037c07b1476 0x18dc81d414f8ea6 0x1aec1528a728553) (w 0xcb41418c14858b 0xa0e36c8dd30e6e 0x15e43388e2b0439 0x8763ad800d0a46))) (q (q (w 0x403c141c7b70505 0x1e7c39b8bcc8613 0xc2435d86e114c2 0x132184c7450f6e) (w 0x4a13dc27b198e 0x1ef41b6815b016a 0xb5616a854682b7 0x6364ae818d142d)) (q (w 0xc642ab8ba71e2d 0x170c80743198eb6 0xc645d381690f96 0x155a18cc75b18ae) (w 0x13c43c8432d945a 0x2144014801309ca 0x443a28be1066a 0xd862e28c788053)))))) (q (q (q (q (q (w 0x15e41418029015e 0xc242da81af0f7e 0xa618c85b502d2 0x2bda1b6c579015d) (w 0x341b683938b86 0xc64014800d1f82 0x1b640a3402982d2 0x10947a641479ba6)) (q (w 0xc6600881af046a 0xe8418c86bb0319 0x5a40d782830e8a 0x6341b08308831b) (w 0x6bc0b48283065a 0x442da80291072 0x341c98fc0831b 0x20e40c68169015e))) (q (q (w 0xa600885b50052 0x2be50c8c45133d 0x387418083e51685 0xa0e1f28372831b) (w 0x35b42da840701f1 0xb641938c708613 0x1df42338eb3103a 0x1b640858dd318ca)) (q (w 0x1d8c29185b501f2 0x60c3ff8b530022 0x89c07b8d6d00f6 0x25945348309130a) (w 0x107417943098052 0xbce4d18619026e 0xac218cc2d90ae9 0xc263df80290612)))) (q (q (q (w 0xc9e11a842b0881 0x2e543b8850705e5 0x2fc4d142f38022 0xe741798a1e865b) (w 0x51a179ca690f7e 0x2f841a38dd30efa 0x287a0a3c0110f7e 0x268c05f8361873a)) (q (w 0x2d4c0e0836e86db 0x4dc20e8859036a 0x6d607b834f1c76 0x365c57c84fb1b49) (w 0xf746c18d791686 0xdc41b7826f07b6 0x28ec53f807110a6 0x7061a780f7044e))) (q (q (w 0x1ffc4248b531cf5 0x2be447b8e6f09aa 0x35e43be86df1282 0x28ec53f87a30f4a) (w 0x10945f0830301ee 0x33ea137c011035e 0x2a419b82150a1e 0x60c4a08069047a)) (q (w 0x214c096880509b6 0x9bc1ed836f1a8e 0x6bc07b8227084a 0x9be008874f17c2) (w 0x9bc4d186190369 0x16ec2e485b5069e 0x29a41b087bf044e 0x259418482f3130a))))) (q (q (q (q (w 0xc9c17d41b58052 0xd82137c011080e 0xd1c13789a3188a 0x1efc07c8a730d76) (w 0x261420389650b6a 0x29a40da8a4f0b8a 0x27ec10841b58052 0x8d40af819d1382)) (q (w 0xb04092415f8022 0x9be291875f1d36 0x6344298805191d 0x2134705818d984a) (w 0x126c3b9826f14f6 0xbce1a78a7f1476 0xeb422080970849 0x2ec204bc011046a))) (q (q (w 0xbee3538aab07ca 0x2ac455382851ac9 0x6043ff87fd16a6 0x226c17d80ed0ade) (w 0xbee1a7877301d6 0x57c50f82f314e6 0x18646cc89a3073a 0x16d430386410c2a)) (q (w 0x16e42e38a3b14fe 0x172c4c285c3149e 0x13ec57a82da85e7 0x126c0c6888485b7) (w 0x1dcc4268e0b05b6 0x349417b418d869e 0xb0421286350613 0x4411a83c3054a)))) (q (q (q (w 0x14240d083ca864f 0x110465789390172 0x1d4c11a83471252 0x3b9c18440b98022) (w 0x2d0c20882e3087e 0x28ec53f8d3b151e 0x6fa171c011046a 0x246c3f18ab1058e)) (q (w 0x28ec53f82e31242 0x2ea0dfc34f0ee6 0xf2c69280870342 0x2e40df84d50386) (w 0x19d411a834702be 0xc9c53d8e0b0ea6 0x143c26940b98ee6 0x2e467d82a90db6))) (q (q (w 0x29ec0c6822b1282 0x268c51d8a7f064e 0xbec44240b99656 0x15bc44d81808177) (w 0xa1469d8007107e 0x1f8c5588ad102da 0x232c46088bf100e 0x63405d84fb0c9e)) (q (w 0x1e1a7877301d6 0x3b9c0488083072d 0x78205dc011046a 0x4440ce89c103b6) (w 0x2fea075c011046a 0x5dc0d8842519f6 0x494052807f05a6 0x250405d8d2501d6)))))))) (q (q (q (q (q (w 0x2e453980070456 0x29fc59589a3046a 0x1c4a003c0111476 0x2e634184f109ca) (w 0x606201824910d9 0x29a4527800706c1 0x171c2da82f3150e 0x170c2e589850b72)) (q (w 0xf4a003ca69150e 0x10dc2148e9b0792 0x2d0c0e28a1f0ec6 0x2d4c55383010506) (w 0x30940c187ff0ffa 0x47c092807b008a 0x29fc51d849b0a46 0x268c6b6815f046a))) (q (q (w 0x181c32086150c32 0x293c2dc85c70b6a 0x6362e589850b86 0x18d40cec75f1d35) (w 0x10da0d8c523054a 0x25402a41bf9afa 0x15600882350a1e 0x2c220edc1b11f6d)) (q (w 0x21c088815f0552 0x26146b6811f03b6 0x16d42e18a4f0b96 0x25940da8a87000e) (w 0x3eda0edc02914d2 0x3e9480041e188fe 0x368415283e10d06 0x68c2968b090d9e)))) (q (q (q (w 0x21c088835f0a56 0x47c654857503c2 0x443b185230ea6 0x172c4c285b51ada) (w 0x287c00385c3149e 0x25940ed89a31656 0xa40da8a8714d2 0xc0414180ca83c3)) (q (w 0x1ffc3fe8b5315a2 0xb6c24d8c250306 0x32e03d82230ee6 0x32c53d86731afd) (w 0x287c51d8a7f008a 0x2e41f040cb9656 0x14b458486cf1b42 0x4441af852b0346))) (q (q (w 0x47c65480cb010e 0x287c3b185230ea6 0x35b40088a871656 0x16d40ed89a303c2) (w 0x172c4c285b90b8e 0x1c0c685c3149e 0x29a44b281b5150e 0x5dc57c40078052)) (q (w 0x27c50f402980d2 0x18bc07a406980ca 0x20ec1b0409f8c56 0x2e630386311346) (w 0x1cbc107804f0ae9 0x32e2948add0342 0x151c16a853d1c7d 0x3d600885231c52))))) (q (q (q (w 0x16cc06f839d02d5 0x1c9439388a70c02 0x2d428588f701ea 0x148c2bb83b70cc6) (w 0x16d44c285d1149e 0x1c3e48069150e 0x3494611827a81bf 0x24a410987270e6e)) (q (w 0xd1c0d08add0196 0xd0c47b8529049a 0x1092065c0110f92 0x32c05889fb06d2) (w 0x443e4824d076a 0x37347618d248197 0x1ab453d819d075a 0x268c0d080cb14e6))) (q (w 0x14a41ce8a1f05da 0x14144a08a4f11ee 0xd0c6b4824b076a 0x25942da80df049a) (w 0x4400387c900d2 0x1a454389650172 0xb9800e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1491011),(3,8265109702512701317173),(4,5132058767558347808823805551616052),(5,9683530058697562520350061430657619366278882074647),(6,2040039),(7,37783433354930146722947097),(8,163),(9,14631420108),(10,633901470742785173434417143961),(11,15385147560759206051860),(12,139103322218702),(13,7933054781343073214504),(14,77380587539285588705968168),(15,7933032297433958424721),(17,1182071540368354799847419423767130289849163780),(20,9150508384803264602121),(21,7971749583082149293950498632990760),(23,1387146622072692741),(24,515044718053547161499015979150),(25,684629066171596841),(27,8117540287059971874949),(28,544755279439118145865691381904),(29,9002997515050206601364),(30,41709335863394957651659919864951373957),(32,9003042556543971393685),(35,250091696365692171649774985221),(36,20106642489640125014014135105067622404),(37,1139537709519003701),(38,792724804889280552),(39,15436669071),(40,381130707746119746003516050035947564351506),(41,7674638256168252833927),(42,8117490717777525350535),(44,69520577224711166858862737),(45,113262516691087),(46,126455045546025),(47,841870561786871402707760619572),(48,136904298946775),(50,16980385847),(51,8523364123394603802664),(52,139104865755256),(53,139103320858677),(55,38458527424158211045831335390811156559417854640153),(56,8701416192573781456079710201258004),(58,37780887443024900887068680),(63,79723788034088),(64,7969700589106730508421),(65,79723788017704),(66,76472970765273749857050711),(67,80273342496888),(68,684622468900487209),(71,1182076985717114739071475297163353702447423513),(75,42540407604334643192792494890980376709),(77,990912328974688415),(79,8449622218285445210325),(81,389300641935207681905832873525591345864708),(83,71938096854073946101915783),(86,42539981658873454537697495009243406389),(87,569507430025697939867275010073),(88,633895124029819645722801446952),(90,9445746396616225120463),(92,74961333600671824238518312),(93,66498779107938667024392232),(94,9150598493086072537208),(95,3578916077418297106452),(97,103372308125947652242915350),(99,65894131807252909323853960),(102,16710942744),(103,123703179010133),(105,102266460979240),(106,623989789773346274635218870297),(107,139102516093015),(108,767548819398283230912360726549),(109,12684861492),(110,148569429399759833485304578068),(112,127008962699471),(113,8302025711409318494260),(114,1253416),(115,9445746397716004724881),(117,66498779107938667360051345),(119,9445746396615620681873),(120,11363649245956488470569),(121,2535563669436711720926666868187157),(122,40545957111130852007286074235289796661),(124,139103590645948),(126,139104932864215),(129,51177813408813617934255669873480155177),(130,2039911),(131,8043496574799511093288),(132,981897982155620454),(133,139103590293666),(134,571993588077164179517206462584),(135,954848893110493205),(137,7859209280796557885492),(138,114860939934234693262360653),(141,138555177050236),(142,66497856775238581174181940),(144,117108525670452),(145,1121520017039089871),(146,9798992004),(147,9002857874870092857395),(148,9261256434028138045573),(149,130857387475110),(151,14647012049144898576388),(153,1393962650317459930005106548136323594399719446),(160,14648255077280829923332),(162,1013427578130604118),(163,1139544861513056296),(167,1117027412057456681),(168,9150301217023463555192),(169,9150553418602596302968),(170,1108012517094187174),(172,74960116142604350529667169),(173,9335065933273747882199),(174,9150409306713055330424),(175,67103500524395379943514259),(176,571997517233665424539738456211),(177,8523251546600273862791),(180,2039848),(182,1860053720004730927),(183,963870386419851397),(186,53332153114679),(187,112710479126664),(189,62871669742819338093822097),(192,990887036314665105),(194,426024),(200,6973576391529865863193),(201,69822476638222597294907537),(203,299612320325443395514253123604),(204,389329884951174371177438964367626783047694),(205,125908377247908),(206,8523395679382683246727),(211,16624574865259053319356424),(215,16980345005),(216,614088083401208537972323967096),(217,9076798003793396162710),(219,103915527094324),(221,139103322169497),(222,609136323244062513276254601349),(223,4503227309703179664397241121161351),(224,191584598002401969676265151148629861218921391826640921),(225,604179726793310664814132076677),(226,1396146124611772457),(228,1139537163924963430),(229,1261037034399776773),(230,125909182554152),(232,93097618525725993520513029),(234,9445872493556158144660),(235,136349643235352),(236,27808430045344025523986452),(243,4612122919274396909628),(246,5030609576502617248936363771756568),(249,14351864157159685283844),(250,8523359606048798924839),(251,876598),(252,1585320400517324825),(253,3489988632),(254,75566055071188231870718099),(255,122106120012089807289638965),(256,84631522636414907742101524),(257,4095636594410358448172),(258,6896781910058950629535139049676825),(259,4612122915424159850521),(267,3136194219649939005465),(270,75263749806794126671413301),(271,69291121002170078033085543527498915925),(276,4612122919271846354961),(281,8052366696486954209330348005990423),(283,9445746397714998091933),(285,140753327743152),(287,3763572688035064102965),(289,7563957790077264994440),(290,7896161326732369723446),(293,9445746397716004708497),(297,28317776298909169624835092882556359134184931999748),(298,548888),(299,1031444175261040773),(300,218259904036963),(301,139103322161238),(302,8191345281055680061594),(303,1031448024290336973),(304,63473172332690120484586986730611376158),(305,62870599701049876713406504),(311,571997517344341384279232757800),(312,614082641537667584993763958904),(313,10773348923201055662084),(314,46525130010744942251767831228198420505),(315,125905692565544),(316,125905154768936),(318,571983612852525207852974039172),(319,1062975419295572101),(320,125905155432500),(321,11363757328498583478292),(322,114859316620756203868667949),(323,14094960856854770204750),(324,4095636594410358423596),(328,74962182358064795186700327),(330,9334737114967692730421),(331,66196547653035009932132484),(332,8449581680390233628820),(333,10847144907794660253702),(334,127005338427432),(335,127005875298344),(336,127004801294376),(337,9150598470542258004053),(338,74961924243313238510051448),(339,1108012517094187143),(341,819750800901324841),(342,8449455557607683235985),(343,1035927981531652230),(344,1116992773346992169),(345,12544222867120810532889),(347,9445746394417134280857),(348,4645228938148338070026940874424422),(349,11208302632),(350,123709420413014),(351,11074084904),(352,1040457422299242536),(353,9445804948358646071469),(354,74961924193771993206554665),(356,6937351681630947817694941963280409),(358,213861857525859),(359,1806001728584532012),(360,1004420928095117408),(361,614070551430912195864778702864),(363,8449581681490282053765),(364,1153051260872089776),(366,986391135013683357),(367,1062952877763625100),(368,102266259734690),(371,14020912673427523215380),(372,4095636603756207259692),(375,1153025970829238417),(376,1153051261945897136),(379,36889930966756450204000665196936855672),(380,73752924623199415415775273),(382,1499257),(383,138554371768461),(384,1387177408666705940),(386,128462463042699176935047215),(387,9335169515514951745656),(389,1040457421293019176),(390,9445746397715736731805),(391,53198639737299335484858408),(392,4503239674595318867594980774559892),(395,126941269622481847775969294),(396,5192905996368970715646977545470102),(397,84629271732816998652125189),(398,6896247071900425673975706371129350),(399,74357940935341591244529716),(400,9445746394417134690449),(401,1040457422635442381),(402,9445872503453977837730),(406,614066016483078851296640573460),(407,1108012517094187048),(408,1139537164662259766),(409,66800826230512325762359348),(412,1153060608197230756),(413,8080520668436440973452),(414,77379554490082916723892384),(415,8043753310768690602117),(417,1153045214564819101),(418,11879456808),(419,1450024),(420,1013428127953821748),(424,77379554345950134381330589),(425,15385134050510213914643),(426,1153045214564884633),(427,2341909111366131053325630411035328295042103448895676989465),(428,11363757329598632009769),(429,12013690932),(432,136347495350312),(433,1139537714687484116),(434,76472490911240352498327592),(435,1040435979339817095),(436,1031440875518271528),(437,348491019196126393188101097210316762349621),(438,614066016483078850196256530452),(442,9335092958719668560078),(443,16711860310),(444,9335183031809378451618),(445,4021840609816753848364),(446,9002857882567748780084),(448,11363649242107861958661),(449,33551455035463848864268334),(450,32946918338680239438708780),(452,62871669742812191268151348),(453,4989982850318530796942535959953552),(456,1153047412446986404),(458,1499188),(460,193520556802127),(461,69819045165474132657438745),(462,1499176),(465,8322211925),(466,139103724937380),(467,3210116305033109938201),(468,76472712488368409553420340),(469,1253428),(470,9298199470020547068061),(471,945823972857062648006675243052),(472,5091471663012079791457442678866060),(473,68725181423645),(474,1153045214095122592),(475,1153045214095122591),(477,10330361345906179227665),(478,633893310419688775145080750239),(480,1711436584052023349),(481,1040457422299570216),(482,7707625171273383367602563061235756),(483,552178082938475752425625084044),(486,1108012517093662759),(489,69521425910060841983803551),(490,554652149480711595650594553909),(491,983018085378830016879719030788),(496,69219120722232883017269396),(497,119860794851473),(501,841892323337261872088598618137),(504,11363433067675876794373),(507,9002853371271070253108),(512,16443547700),(516,1135011021691519029),(517,968361341596360756),(521,1153060606586519697),(524,6287854018300545576021958355812374),(530,105014904504479),(535,8523220018653901873302),(536,117112150016204),(539,8191322758108935544991),(561,8264825944947502260245),(565,125358017388676),(581,11363757328498918924313),(583,131402243891334),(589,15053020595190753755202),(607,8301967182756440096913),(613,2535563662182935433296210846433284),(615,623996737628303221552551534617),(616,1720443783642538031),(620,210015110176847),(621,1261037034668236817),(622,32039744336092707045056537),(627,9334737104521325355032),(628,7637744766371566289032),(629,1099005318041018564),(635,1040449725315408017),(643,1139527814586032285),(646,1022567792110830957768873287701),(656,14351972260597132320786),(659,1860047125753815062),(672,589330793846625478553500041268),(674,990910679573102740),(682,127008962355252),(683,116556286443604),(687,1153060609405583580),(694,999917878962077846),(708,1099008066954502340),(709,11363577188362450542621),(715,1585320401255948368),(719,309514329408655926586499080214),(723,29319845686869884097708052),(725,1103499020385951876),(727,1139534415213011077),(731,1153048512160194736),(735,1639370194458026028),(736,74961702855364405498650744),(748,4612122914324513988633),(755,9150598491986426708088),(769,20771641878080200864011986909748715564),(770,1585320401456832529),(772,1540284404982276118),(774,1153047413789401264),(775,436896997912608790),(781,1139536614034538548),(782,1540281106178498585),(783,1261038133911388167),(785,66497856775239681491230860),(788,15238050988080897646614),(806,57429843203460139597349006),(811,9150598488138068492316),(814,15301247017),(815,130857723240593),(816,126039667306772343313571860),(823,15384998935372755279892),(829,66498890031626630512935044),(831,136349710483510),(836,129757741613220),(845,117661570228358),(853,1711436586065436741),(863,959367336615452819),(868,15385147560757058314260),(869,37782510945686459863244825),(875,1648378493358686254),(885,15237402456538739040278),(910,1139536612960993444),(936,9039940546092263465166),(948,8191322743262911111322),(950,309518258860444672981253660708),(961,140754200223957),(970,1396146124611698719),(978,1153060608667254972),(998,68727597662268),(999,1769950938648330244),(1000,1787965337157812228),(1001,51509734935509093791522631834990166022),(1003,1823994134176776196),(1005,75566866777478066511241399),(1007,13023815693936053395461),(1008,4612100396326377136148),(1009,3547445),(1010,1265541735216627734),(1013,1751958533056086060),(1016,1153060606787821713),(1019,3252503),(1024,3449113),(1026,3514649),(1027,3547417),(1033,3416349),(1036,3547421),(1037,3383583),(1039,3514655),(1041,3318049),(1044,3252517),(1048,3252519),(1049,252559716987521837668862312452),(1051,3481897),(1053,4612109387032487518233),(1055,1783483730447679532),(1057,1819512527466643500),(1058,1842030525603495980),(1060,14942340130748496445506),(1062,3800277004653611393031),(1064,16980222109),(1066,51177427936563469212387987541813526534),(1072,3547447),(1080,186922681524277),(1082,8301994186211859808392),(1085,3449161),(1086,3481929),(1087,3514697),(1088,14647120165776485146642),(1089,14757823148216879308818),(1090,14610298737421724516418),(1092,11363757329598631878681),(1094,9445872495206566863053),(1099,56826646987983072070371289755791048708),(1100,4612077860734107885593),(1101,14647012062339038109700),(1107,9076811516241478590614),(1109,1878068121400131634),(1110,124825354434387697194942468),(1113,7932955736241568268438),(1123,3514721),(1136,1153060607526371541),(1144,1585320401322631193),(1147,1117012568181407864),(1148,1040457421293019302),(1155,5192910944804286691784377194242141),(1156,5838921759),(1158,84930433299070833855250452),(1159,562997785868541983),(1163,3137877),(1164,1153052361860325581),(1169,9445746396066402181280),(1172,9445768919560486142111),(1173,1117018059967356969),(1177,1139537163924217958),(1178,14648255077280829849604),(1205,7564052382712339865754),(1206,563016477566214189),(1210,139103657697401),(1211,125356540370998),(1220,1002816059063645395572853194758),(1237,83572547723273),(1248,66498779238544706425299091),(1250,28412966877247718599942169),(1252,1396149423549374502),(1256,138553766936697),(1259,1540282755445891091),(1261,66196547783641049131622548),(1264,26296424243129542303277076),(1271,210015110160455),(1275,131404458336377),(1276,32038858784290777862602780),(1277,860291443549528221),(1278,8523368657784918974599),(1279,138552828133500),(1282,2039860),(1285,37782510923167361879416857),(1294,262474118076930293647676858374),(1298,9445872506201682968733),(1300,32039670540121858879045636),(1304,27808430103891370167156756),(1305,67103463518287554891948182),(1306,27808430103891370167140360),(1307,77379554476576516424859807),(1310,1116972980930379896),(1311,69823657410009289765077124),(1325,9076811514592278274183),(1336,188022595969046),(1344,1013428677710028960),(1349,2892057),(1350,29319919527894322736472084),(1351,210015110283326),(1352,11400650854581838192669),(1353,1540282755446382614),(1354,9224371956382870790301),(1355,15385147574503101579341),(1357,28412966809682178847457300),(1358,28412966809682178847457288),(1359,3800466176179530096665),(1360,108313439240333),(1361,11363577188362450542617),(1362,3383639),(1363,3383607),(1365,18740379584583234373206036),(1366,25691961310803128658108438),(1367,1720443783642275871),(1368,3416445),(1369,1589839396126556220),(1370,37783433354953239219109968),(1371,37783433354953239219109920),(1372,15238051037014467027031),(1373,14647106643980540108804),(1374,210013231210558),(1375,138553901154425),(1376,28412966863725374375903249),(1379,37780887443024900887027720),(1380,1540282755446104086),(1381,11437373172956055117855),(1384,3383679),(1386,11437445242095434915881),(1387,391851654179627039),(1388,37783433282871452972195881),(1395,1116981226327769118),(1398,10268639272),(1399,37222724788103240020365959704943403144),(1400,7674624745370176069774),(1401,3137889),(1403,138553901154345),(1404,1116971880478351369),(1407,66196547657539709675143308),(1410,3416405),(1411,29319919527918515348176916),(1415,3624206360),(1416,83570937102360),(1418,210015110414430),(1419,3449173),(1422,125359358943328),(1425,1261061223655587857),(1428,210015110414398),(1429,4612122897831369629721),(1432,9445746396616225054880),(1433,544965795038658580),(1434,1387138925356941332),(1436,1153060608197492924),(1437,139104663568468),(1438,10268082216),(1439,136349642727448),(1440,8080642276071874658451),(1441,262470492037476332793191841836),(1442,1153060609606852796),(1449,3416373),(1457,102762605791365006471888902),(1458,27808430027330176501858324),(1460,1139531116677685405),(1461,262472607989607468980878123028),(1462,88254721089133026606358532),(1468,18135842811238431282331656),(1469,14094852755069543628822),(1471,11363577184513824161817),(1476,1391681012522254396),(1477,1711436584387518493),(1479,208919893876828),(1481,1121512861085368344),(1482,1153060609606721693),(1483,554661822473859659052858130574),(1486,4612122896731656716317),(1495,3137879),(1496,262470492037476332793527459884),(1497,3137847),(1498,4501428926438655279142),(1500,28412966863738020437475350),(1501,1139534415213011140),(1503,1139528917520195737),(1504,37783433305410893599178784),(1505,1387141674270367780),(1506,1711471770639220844),(1507,9076897086833086128283),(1511,1396149973036736550),(1515,4612122918174146879519),(1516,3514711),(1520,1139544860908699810),(1522,1153025970023956541),(1524,4612122897831168360479),(1528,37783433305411993916112928),(1531,1031448573777313925),(1533,67103463518288104782012558),(1536,28412966809694825110355993),(1537,1117012568046501967),(1539,604181237950603191449312477208),(1541,1531279404817883156),(1544,29319845511229499032936468),(1547,4612109404625277739030),(1550,1153024870445277344),(1553,113260906021007),(1554,15089733919008555704326),(1555,67102393593621030745907350),(1557,7637807818416556556438),(1559,1639370194458083389),(1560,14499438108649850052614),(1561,11363577185613537116185),(1562,1711498158918287452),(1571,1261089810957910024),(1576,29319845686869884097691656),(1580,136904567431383),(1582,27808430166941764950343700),(1585,1396146124611698710),(1587,1062976521022120100),(1588,1261030437799796758),(1596,125354794885148),(1602,999917878961578119),(1604,5192923323296841257563603413942417),(1605,26296424243129542303227924),(1609,8523409190731656716435),(1610,140753461944496),(1612,33551491928950896100589612),(1614,41210530509533317509903960959219826808),(1617,66497856833787026402869393),(1618,8523409190731657134287),(1619,9076811514592278274246),(1623,103915527094429),(1625,4612172453921891459101),(1632,8117364618637360734356),(1633,14094852763865636397081),(1637,1040457422433992870),(1640,9445872512251077689532),(1643,139100905914530),(1644,32038858770779428822024222),(1645,127008023109798),(1650,1396149973036507155),(1651,1585320401255530525),(1652,1585320401255964704),(1654,29319919527918514005606420),(1655,127008761110703),(1658,139104060407965),(1661,9150589481488032718968),(1663,208915598762076),(1664,1261023840260243473),(1672,208924121587772),(1674,1153024870512328767),(1675,262472003526792244406432153644),(1677,14094960845859116965966),(1681,74961555258889419034435704),(1682,9150553421901131186296),(1688,77380071066480321991770272),(1692,25636462686),(1693,210013029621815),(1694,9003002018100078477460),(1695,14094897806459651350560),(1696,1261030437799796756),(1697,3456759802610970293228846808983953707041439748),(1698,140753461969041),(1700,9445746396616023728281),(1702,1108012517295775942),(1705,9113790571682171748500),(1706,1720442134375030846),(1707,210014103363639),(1710,7637744768021773295756),(1716,1013431976714698909),(1718,136354743648297),(1721,9335169515514481582200),(1722,15237433991081979469849),(1723,614083549412826601206813065336),(1724,1153025970829254801),(1727,1040455773166428295),(1729,14905446626656480772125),(1731,977398225181523992),(1733,9150292209824074612856),(1735,125358352932996),(1737,4612122918172804513823),(1739,14942340134597927993410),(1740,14610298741271156064322),(1743,12987070831177568526368),(1744,12483698850),(1746,29319919473846178935898120),(1751,14020088513049064284205),(1752,4501501003276764282912),(1754,7674633752569565028492),(1759,130307430326404),(1760,1477290084553752584),(1762,7674638256168252850309),(1763,9150566960191495512184),(1764,8707899145068238733486),(1765,1585320401456799761),(1767,9335178535360133865692),(1769,1153060609606852828),(1771,125907840303268),(1772,1153047412648550576),(1778,8707894651365021622478),(1780,1099008066954502308),(1790,68727597809726),(1791,1531276106215890964),(1792,4612077878327770497053),(1794,8486204919017993150497),(1797,549495783079452719),(1798,1153060608197394608),(1804,767611684168060962188527058950),(1806,1387141674270367764),(1807,1139547059529613432),(1810,954848886466486293),(1812,9003002018649834406021),(1821,1396146124611641369),(1828,1720443784515035223),(1835,1153025970829385888),(1839,11437373172956055117849),(1840,1585320401323090000),(1843,1540278906819698713),(1846,10330559516384881221654),(1851,1153060608667197597),(1862,9076770979996205965462),(1863,1108016365720846471),(1866,8449622214436684669076),(1867,210015110283311),(1869,74357461301979076927676551),(1872,10330316306611035054088),(1874,136905574064343),(1880,123709823844497),(1881,1031444175731146949),(1882,116561924366485),(1885,8191210140627843072027),(1886,37783433305411991298613273),(1894,88517128732700),(1902,1387212592636117012),(1903,37480611392548597035008028),(1906,117661570228367),(1909,3689794720588882346055),(1910,1139514621787815964),(1914,1711436585126035507),(1915,93702598165064096694992915),(1916,88517128732696),(1926,125907236135076),(1938,6420241645857945133211),(1940,136354743648359),(1941,9039760383413524357277),(1942,1396220891536728102),(1945,105015642783906),(1946,69823657410009289765150852),(1949,15089819494548301324294),(1950,15827698275141298602004),(1957,9150287705672744869909),(1959,4612122915425703084052),(1961,9150598491985956544632),(1962,633900261816938506417595457656),(1963,9150598490336890331256),(1964,9150598493085333971064),(1988,5756068766866458976280),(1991,62871780364728738858016904),(1993,9150661540731674001528),(1994,1139536614907412644),(1996,69822218365786218780942486),(1999,1153018272368025661),(2011,136354877866025),(2013,1013427027301343385),(2015,1139547610292060348),(2016,126458870366249),(2020,126456051449897),(2022,126454038077464),(2023,77380587606836831250038941),(2029,126459138850857),(2034,633900261816956551602497642616),(2035,5192910944804508034723052925460600),(2039,10330559516385485201430),(2053,125354527105048),(2054,1153060608063275196),(2057,1585335794821341216),(2061,9076784491345179041942),(2065,1153048512159940783),(2066,5131999332532265356726569031352465),(2067,1261029338288168967),(2070,9445746394417000456352),(2072,11363757328497979400217),(2079,37222724788102937235504225288597864583),(2090,139104932782293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2628954 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24aa065c75101e9 0x2d453d80cb013e 0x3d2065c7c90aee 0xb1206fc577029e) (w 0x2d406580df0c56 0x26142e88a4f0aee 0x1f240348a870b6a 0xac205ac0070172)) (q (w 0xc5a065c1a10ed2 0x2e206fcc99083e 0x9fa07aca7b0d6a 0x7f4248812508aa) (w 0x8142ba872708de 0xb841a886dd071e 0x2d4c582887d1b42 0x33bc3ff880305ba))) (q (q (w 0x88450f8d411afe 0x14a406589a3042e 0x92c47b84f91282 0x3fc03d83431ad2) (w 0x29cc07086730ebe 0x9341da8a4f0d76 0x44600889650f92 0x9941ec825704f9)) (q (w 0x20dc10282b50e4e 0x1ffc4018b53160a 0x250414582211a82 0xd2c6658f3306ba) (w 0x32bc19583411b42 0x1be438c8a1f0aca 0x246436d82170cda 0x18c405e89a30a16)))) (q (q (q (w 0x38433981110c56 0x3fc35d8a7301ea 0x2d412683b5149e 0x25943e480b900f6) (w 0x2d600880070b6a 0x2de205ccf8912ad 0x25e452383e704d6 0x5a44d5821918b2)) (q (w 0x46c05c8e251d62 0x19b4126821d01fa 0x48c03080130a16 0x2d400387c30afa) (w 0x174463c40b98b6a 0x93407e811b0172 0x142c3368c5902d2 0x16d409180610026))) (q (q (w 0x1c05a87c30afa 0x3a32030c0e5000f 0x38a42a18eb302a6 0x26142e28a4f1b0e) (w 0x101c2af87390efa 0x1d3407c86d91ba6 0x1efc0b885b50a9e 0x1c54380e51ada)) (q (w 0x1aec03040b594d2 0x45c603875314e6 0x172c52789850a46 0x153c53480b50b86) (w 0x2d600381710b6a 0x15fc08c810d1f6d 0x2a1c2e88a4f00c2 0x2e605a80070376))))) (q (q (q (q (w 0x148c05c814f180d 0x16d42a785d1149e 0x1c0dd8a8702e2 0xada030c0b500c2) (w 0x261405cc57f0f92 0xee400380b500c2 0x8c0be4007800e 0x18646587df100e)) (q (w 0x23c011851918b9 0x8e07b8227008e 0x11e07b822700c1 0x3494048808309d1) (w 0xd1411a80ab042a 0x23e075812480c3 0x3d605d80b59a4a 0x335c0bd8dd914e5))) (q (q (w 0x25046738d790382 0x13e427f85031196 0x2aac2d388070836 0x1efc113834702fa) (w 0x261407b80bf1346 0x3aec0e740fd8022 0x26244a08d83047a 0x201c40c830509b6)) (q (w 0x28ec53f88cb118a 0x4361a7884d01ee 0x25046bc823d2049 0x1efc08686510a06) (w 0x247c42f80bf1346 0x28ec1138a7f00e2 0x1e92086c01101ee 0x33ec18386df1dba)))) (q (q (q (w 0x432088c7bf0c6e 0x261407e812d0262 0x15d466b8cd081fb 0x1b84096830705b2) (w 0x10ac2128aab17c2 0x214c08880fd0822 0x28ec53f800700e2 0x1efc1a78227068e)) (q (w 0x261407b80bf1346 0x2fe008874f0a46 0x51c36c823b060d 0x3f63a787bf068e) (w 0x33ec16c872f0ae9 0x4b42f983070f42 0x2aac66b8be10dc2 0x1efc208842b084a))) (q (q (w 0x436008874f0a46 0x194453984f91c19 0x28ec02382270046 0x293c2a7800714fe) (w 0x26141a380bf0047 0xd3c4c284cf0f7e 0x25945348a7b06c2 0xca40548512808f)) (q (w 0x1be466d8c950e2e 0x4b40d340bf853a 0x11e466d85750516 0x17cc1838af919f6) (w 0x2fc66b8be11af2 0x1d7c291874f021a 0x1efc1ce8a1f069e 0x89c0118011068e)))))) (q (q (q (q (q (w 0xe7450f80f714d2 0x25944c283470f7e 0x3dc534836d008e 0xd82011c965130a) (w 0x2e2c48a87e31c3a 0x3dc0118a8707ce 0x8e5348965130a 0x4b416c85910ad9)) (q (w 0x10941158aab0dc2 0x23dc07f89410822 0x33ec52783650882 0x2594283823516d2) (w 0x1efc203834714d2 0x11e008802310a2 0xec423580911541 0x39dc07e81d5035e))) (q (q (w 0x3fc52785f7172a 0x21443df840701d2 0x2fc023832c817f 0xd844b28a690046) (w 0x2fe5c48e1c808f 0x3f61a782331555 0x4362fa85e30025 0x365c44d87df2025)) (q (w 0x210c41f8ced155a 0x1dcc05f83df07ca 0x20c02d82d28223 0x8d467d8d770ada) (w 0x16e0088941084a 0x250457c850318a1 0x178c05280f48237 0x33ec030801317f6)))) (q (q (q (w 0x15407a411f846a 0x14fc07a41238bea 0x15b436e82770d12 0x24c0968a73061e) (w 0x109455580fd00b2 0x48c67d811f0822 0xd1c51d80070236 0x3d207ec011046a)) (q (w 0xc3c07ac0130bc6 0x47c21280931aba 0x3f411589410246 0x3f60088235068e) (w 0x842cf8b6d1461 0xf4c2b68d77025a 0x8d40038cfb00c2 0x1ab42df8ab6828f))) (q (q (w 0x12b40148d97146a 0x44408d8411028e 0x236c41488431476 0x20fc07e8a4f0fd6) (w 0xf7c53d8e0b07ca 0x29fc0038773017e 0xabc01f804c8223 0x24404180a903be)) (q (w 0x35dc5fd81a102ca 0x1841e980130ada 0x18611a834719f6 0x372409284cd0c45) (w 0x143c03f808304c6 0x18424e8177012a 0x3722030c235068e 0x357402d850f0dc6))))) (q (q (q (q (w 0x10ac21280590126 0x444115894100c2 0xdfc1a380fd0b22 0xf9441f83db046a) (w 0x2fc1ef8a7b1c16 0x259453480230ee6 0x29fc0238a87000e 0x3c9401c40598022)) (q (w 0x48c08f40398022 0x32427c85a680b7 0x6cc0488083025a 0x1d7c67d80131e6a) (w 0x5b41e240618022 0x1ffc3fe84591562 0x12b40148183146a 0xd1c527859100c2))) (q (q (w 0x2fc1f283df046a 0x8c08d84f70ee6 0x25945348047150e 0x3d2030c059000e) (w 0x19c030807f8246 0x2594003811b09ee 0x18602c8a690046 0xe1c344866110b1)) (q (w 0x134220828b0e16 0x32475a803f0416 0x20c0ef812d0182 0x3cd40d081b30122) (w 0x8d41a38cfb0026 0x19c03f8a4f0ebe 0x302a01fc01109ee 0x1bb453987ad122e)))) (q (q (q (w 0xafc26687130d12 0x181c104896b03ca 0x25406280831e6a 0x164401f850f02ee) (w 0x13dc033807f149e 0xd1c030822b1282 0x2fc1ed8235069e 0x2a1c53480230ee6)) (q (w 0x1640038965008e 0xf9441f403f8022 0x13fc6cc404d87be 0x1f440268bf11782) (w 0x1dcc1a78e0b109a 0x2c8c44d804c80b3 0x232c45f880702da 0x1dcc2818bc10ca2))) (q (q (w 0x13dc033807e80c3 0x16453d80611282 0x1fe51d8a7f000e 0x276c0498d5d11ed) (w 0x48c02d89fb084a 0x293c03f822b1282 0x3a407f80fb01da 0xd1c5348965007e)) (q (w 0x8c11a8047150e 0x2cac4d140238022 0x2a1c53489650046 0x39b2011c361008e) (w 0x3fc337800b0ffe 0x59c644400b844e 0x1efc4d1823d0562 0x1b244658a8711e2))))))) (q (q (q (q (q (q (w 0x60c30387ff100e 0x1c08d807b151a 0x3dc53482270046 0x261401fc01112ca) (w 0x268c1118c10808f 0xe1202dc0110a0e 0xa0c3c590130d76 0x201c5a98ab11196)) (q (w 0x60c30586150ffe 0x1fe3b9807b151a 0x20e6bc84290561 0x6fc67d85f500a9) (w 0x59c21481c3010e 0x8d429186bf003e 0x25041588091829e 0x2a1c51d807f0456))) (q (q (w 0x29a4011804700b6 0x1fa060c00712ca 0x2a1c06089a30446 0x259451d800700b6) (w 0x16e023802314d2 0x6c40e185e30169 0x35b427b8753054a 0x1644a080b594f6)) (q (w 0x28ec53f800700c2 0x141c54380ed01f6 0x13bc2ba40598022 0x17d467d8013042a) (w 0x230c1ed806f13b6 0x148c00386511782 0x59c35f876303d6 0x2444a04061943e)))) (q (q (q (w 0x287c21480610a06 0x1dcc11a80e900b2 0x1660088507150e 0x8ac4a086b50169) (w 0xf4235405980b2 0x3e467a8d3d172a 0x17dc3a787bf080e 0x107c547403d90a2)) (q (w 0x2b44634812f009a 0x364c46588bf100e 0x88c07d861911e2 0x1644d1803d150e) (w 0x3a451d8a7f000e 0x2594023805b14d2 0x1e2c543403d8046 0x994133871d070a))) (q (q (w 0x1c8438d84fb16fe 0x14d46ff83db0ca2 0x2c14558866f1196 0x201c22a845716a6) (w 0x35045468a350ffe 0x29cc03d80ff1476 0x101c04140478d76 0x115c1c240598f7e)) (q (w 0x1e2c1cc805b8a32 0x2ac446585350a76 0x1dcc3ff8807160a 0x14ec02d878a80c3) (w 0x16e5828ab10a6a 0xd40cf82df05c1 0x36d4019808903be 0x143c04a86db00a6))))) (q (q (q (q (w 0xce008834b02ee 0x1d8c00f901b0025 0x3fbc09680330562 0x17641f283db00c2) (w 0x268c4a08059150e 0x11c10c82230456 0x1c2c886bb14e6 0x3fc53480231476)) (q (w 0x26144b2803d149e 0x18541c2401f807e 0x367c3288ce9095e 0x2ac4465853b0f16) (w 0x1dcc3ff8807160a 0xb64178856a8047 0x2d146b9872f0e72 0x101c36c810b1672))) (q (q (w 0x3d5c33640358022 0x15dc19089230bce 0x2be4750403d84a2 0x174459403f9282) (w 0x11e02784370e82 0x1092027c01105c1 0x440db40598022 0x1860088cae80bb)) (q (w 0x3682037c01119ad 0x4451f40918022 0x3060088310816b 0x3cca064c0110225) (w 0x447cc40f58022 0x446008837881fb 0x2f82089c0111f9d 0x44283411b8022)))) (q (q (q (w 0x48e0088f34823f 0x42a097c01102c1 0x44494410b8022 0x53e0088cc0828f) (w 0x27ea0a9c0110759 0x4419941618022 0x5ae00883a882cb 0xbda0bbc0110711)) (q (w 0x44058417b8022 0x63600883508163 0xc92069c01101a5 0xecc52740118022) (w 0xf9c3b980be8347 0x2a1c003898501ee 0x6c64b2801f00d2 0x187c1c087d10099))) (q (q (w 0x201c3f1816d19ca 0x14ec44e889310c2 0x3fc3f0834f08b2 0x189c02d41b38ee6) (w 0x268c71d883b10b2 0x6cc539836900b2 0xf6c51d8a7f0ee6 0x293c07f87e107ca)) (q (w 0x1f841ed84410822 0x9341da8a4f01fe 0x1a454380070362 0x25941a3801f0f92) (w 0x123c32f405b86c2 0x1c62029c053018a 0x16a0d8c5110696 0x189c05141b38562)))))) (q (q (q (q (q (w 0x2341bd8385083e 0xc043c981950116 0x206c0e781d30506 0x1ff44098b531562) (w 0xf9c07b81790ffe 0x170404f408b8ee6 0x19d4045812d114e 0x2a1c51d8a7f000e)) (q (w 0x259402d807b00d2 0xedc4d181b30ec6 0x261401e89410432 0x7c3e483b5049a) (w 0xf602d86bb14e6 0x13c00982f50721 0x84420483cf0b52 0x10a40418669097e))) (q (q (w 0x268c288834b0c62 0x4b410c821b1282 0x1ffc7f78d4109b6 0x1c0dc83e70cde) (w 0x7c3e48069150e 0x1aec53980ff0366 0x16c4b2803d149e 0x23dc07080468107)) (q (w 0x59c0658237042a 0x6cc3e486310852 0x93402d86bb14e6 0x11e00f8083130a) (w 0x1f242208f0d01e9 0xa4c06f408b849a 0x28a45a18a7b0142 0xb7447b84d501c2)))) (q (q (q (w 0x22c1958091066a 0x1f2451d8a7f0686 0x375c05e408b8a32 0x1c845bf82650116) (w 0xa0c180853507b6 0x115c5a98b050cde 0x1ffc400845508b6 0x2dc110803f146a)) (q (w 0x1ec0348a87000e 0x1aec53980ff0366 0x16c4b2803d149e 0x268c00f8083130a) (w 0x994156403f808e 0x1c841778b7f01ea 0x2c14337853507b6 0x2152045c0ff16a6))) (q (q (w 0x1f8c3da82830de2 0x3845b18a7b113a 0x28ec53f800709aa 0x254029408d8ee6) (w 0xd2c288824d0db6 0x3d437682c280a7 0x2341ed82ef0f6a 0x14c05e824b1ea6)) (q (w 0x350409a81f103de 0x22c3ff891b1fde 0xfc4a085110696 0x1a454380070ee6) (w 0x3fc0d9801f0f92 0xf452786bb14e6 0x20c4c2805b12ca 0x56a00fc0471346))))) (q (q (q (q (w 0xf62bb85e9013e 0x293c6a0866f0ffd 0x11e576801e807f 0xb5a029c12f010d) (w 0x1ad4023405b8232 0x2384162408394f6 0x5c42a78a4f1b0e 0x446b64087803e)) (q (w 0x1efc04385310117 0xa9402d8052810f 0x153c0b88d8713fa 0x9ac5ce40538a46) (w 0x261400f805314e6 0x68c543834f14d2 0x20c0238087150e 0x6ba02dc985143e))) (q (q (w 0xe7c02d4087860e 0x2a442c5405b803e 0x293c4c283e7143e 0x1dcc12787c9076a) (w 0x7c02d81bb150e 0x16c1cf801e80b7 0x1cbc39c831880b7 0x1b645a28cfb11ee)) (q (w 0x101c4288b690216 0x28cc47b408d8f7e 0x2346b6409f99f6 0x23600f815700b6) (w 0x248415a82031651 0x21744308615106e 0xdc407980d9176a 0x1e2c368868904ca)))) (q (q (q (w 0x2ac410f878f0782 0x1dcc1a78ad916a6 0x2f3c1e68b288143 0x19cc05088591236) (w 0x55c04f40a18d22 0xdec6cb8ab4813f 0x1054421809f095a 0x38405084110836)) (q (w 0x1e428186bb14e6 0x1d7c53f8a3b0a9e 0x8c40f58a690106 0x2b64527801f00b6) (w 0x2a1c3b98047069e 0x362c19d4079800e 0x58402c819d0126 0x33ec47b809f0a52))) (q (q (w 0x27c0c58242813f 0x287a050c4f70696 0x2844a0839f00f2 0x20c00f857b011a) (w 0x348a050c05b008e 0x406c29181ed1d1a 0x1841e340bd8ebe 0x1f46da80c51b16)) (q (w 0x2d4121850f012a 0x13dc1a58081013e 0x2502040c1570462 0x23405e808100f2) (w 0x5c4050839f143e 0x55c023808300b6 0x1efc0454079803e 0x7c02d8083177e)))))))) (q (q (q (q (q (q (q (w 0x20c0298d6c8103 0x1e3a029c047003e 0x2c145588b6301e6 0x1dcc14784fb1236) (w 0xd3c5f48bd7155e 0x2045438a7f000e 0x14c527801f0cfe 0x29a402380791346)) (q (w 0x7e02d801f0172 0x347ed404782d2 0x101c005898080a7 0x292453b8fbf07b6) (w 0x35e449f400b801a 0x1fc3f0822b07b6 0x3fc0a3800b14fa 0x345248217015e))) (q (q (w 0x1ad41bf80050f8a 0x3f342a787c50f06 0x1ad4029400b801a 0x3f22005c00b00a7) (w 0x1c005800d0742 0x3f02003c01f008e 0x1c029800d18b2 0x7c1dc8047003e)) (q (w 0x2e0cf804e800f 0x7e15c825f11ed 0x20145ec81d1112d 0x11e42c885f16a6) (w 0x3a52029c0f701b9 0xa7c350405b84be 0x2a6c52e40798ce6 0x3dc1138611000e)))) (q (q (q (w 0x1a408f8a69130a 0x1fe4b2800714ba 0x74434b83531a85 0xd3c1c38d3b050a) (w 0x20658a8ab10ee6 0x28f461580a70015 0x2ac5788dc502ba 0x1ad41ce400b8a12)) (q (w 0x247c2688081143e 0x2f6443088070fc6 0x184406188a91142 0x2a1c4b28a7f1476) (w 0x297453d847300fe 0x3bc1b54081800e 0x2be420885b50a22 0x1d464580bf0da2))) (q (q (w 0x261407b83e7001e 0xd3c3e48a870ee6 0x29ec4b286b5068e 0x3872041c00714ba) (w 0x1ff45a986eb1f3e 0x3f9a045c17f0ffe 0x3ca2046c49d0a0a 0x1ad43e48fe7039a)) (q (w 0x2bfc0948a94812b 0x142c7ac88f7052e 0x2be404580e9012a 0x259435a834708e6) (w 0x17ac046800714ba 0x144404a409f8f92 0x29ec04185eb013e 0x287c7db839c8107))))) (q (q (q (q (w 0x2045348ae70106 0x29ec239807f03d6 0x92a03fc00714ba 0xa657c80291eb2) (w 0x2065918a8b1b95 0xe1c5dc851d008d 0x45430f8285143a 0x242c3fe884b117e)) (q (w 0xd3c3488b6b0c52 0x105420d86110ee6 0x7d458a4047840e 0x11d448f8c01050e) (w 0x1f444758bd9008a 0xa1441f8845126a 0x3b4456890b1096 0x106c20a804701f6))) (q (q (w 0x1a443b98611040e 0x29fc51d8a1f069e 0x29740258a8712ca 0x13441ab4047800e) (w 0x232c180811516f6 0x2ac45528ad10a4e 0x1ffc3fe880716a6 0x11c41ce807b02fe)) (q (w 0x20e30887730d22 0x201c0bf807b0739 0x28ec041855d1152 0x12c543896514fe) (w 0x20e0038a5d0c22 0x126c1438baf14e1 0x11d46188c2511c6 0xf04144409588e2)))) (q (q (q (w 0x124432284fb1b5e 0x2c086854508aa 0x247c2688b150dda 0x31a404a855d17b2) (w 0x22fc08a839d00f6 0x22b448587fd10ee 0x250407480fb0696 0x8d435f80810106)) (q (w 0x1dcc3088ebd130a 0x25940f58a7f1476 0x29740258a870d22 0x10a4003863d0b1e) (w 0x1c62023c07f008e 0x3c57c86d10a22 0x3e4b2834f00ea 0x5b418082851439))) (q (q (w 0x1ffc3fe8b531562 0x22c0d3817f08ea 0x3c4c285eb0052 0x1c3e48a5d14fe) (w 0x1dcc4b28a1f069e 0x12c5438691068e 0x25a007c00714ba 0x23da014c3470582)) (q (w 0x2341a1824b052e 0x7a2041c7c90bd6 0x142c0a9871905fe 0x20c7ac862d0646) (w 0x3dc4c285eb0052 0x2974025896501d2 0x3c1a387c9000e 0x179c698400f8562)))))) (q (q (q (q (q (w 0x19cc6a68c670d3e 0x156c3038a7308de 0x1c84564826504d6 0x2a1c4b2848b2062) (w 0x2d4c0038a5d0096 0x20e3fe8aa50ffe 0x53c04682710715 0x2b42f5834b0122)) (q (w 0x22e3b087c9000e 0x261407b808302fd 0x1d841ce807b0116 0x29a457387c9001e) (w 0x25940f5807f008e 0x1f241a38f9e801f 0x2b9c26e8e5f1546 0x282c42f885314d2))) (q (q (w 0x3fc53f8a1f1e7a 0x1c52e83a312ca 0x259407f8f4e808f 0x1fe0038a5d0746) (w 0x2a9429a89071525 0x3fbc3ff87fd160a 0x29a457387c9073a 0x3fc28b804700fe)) (q (w 0x7ac52e800f149e 0x1b2a007c965000e 0xd82023c3e70b96 0x29744b2800f027e) (w 0x15451e407f800e 0x156086833f11ee 0x83405482dd009d 0x43402a81a10302)))) (q (q (q (w 0x29ec35a807e80ab 0x12c0238a8680ff 0x11e4b2800714ba 0x2440cf8c2b0715) (w 0x20e11a84290696 0x256281822b1b49 0x10a402a86f70015 0x1d8404186bf046a)) (q (w 0xec60182868017 0x1d4c568829911c6 0x29cc45f80e91862 0x184435d8dcb012a) (w 0x1c52e8a3b0ee6 0x2c4a0896500f6 0x2a1c1ce8047130a 0x163c03f86910096))) (q (q (w 0x287c09e812d0c7a 0x29744b2800f027e 0x243426d400b800e 0x25040c785b5044a) (w 0x18cc25f8c2b0cd2 0x11e4b280f70a0a 0x2cc10a819b1eb1 0x9ac0b1842f14e6)) (q (w 0x2b1c5bc834d04ca 0x259407b8941044a 0x97c6b6405587ce 0x1540738eb11eb2) (w 0x26141f380470bce 0xe7403d8fb70116 0x2b9c03487c9150e 0x4b40f5800b14d2))))) (q (q (q (q (w 0x3c09f8a1f0852 0x2e0038a5d12ca 0xf941d784ff04c1 0x11c42ec8b0715a2) (w 0xacc11f86111126 0xe8c28b80ff0b86 0x8940d88940808f 0x1744659803f0da2)) (q (w 0x145c4b280ff07ce 0x1c52e8a4f0746 0x20c0c6403f8f92 0x29a43e4803f130a) (w 0x29cc3398cef008e 0x1a443b0839d0d76 0x10a40058a4f00fe 0x3c096813f143e))) (q (q (w 0x1c52e8a7f1476 0x632005c1eb12ca 0x268a007c7c92046 0x2974239800b15ae) (w 0x2a7c01fc361000e 0x2c4d1896514f6 0x287a02ac00714ba 0x2c4d189651656)) (q (w 0x1c52e804b150e 0x22b2025c39d00aa 0x2d4c5528ac907e2 0x12c63487ff0ffa) (w 0x4e451d80550d22 0x268c30989650446 0x12e0038a5d0016 0x29ea029c3e700a5)))) (q (q (q (w 0xc540cc403f807e 0x202c47286d70596 0x18744eb87b50282 0x207c5ec89210396) (w 0x35d442f88610ffa 0x14c20e8e3b08e2 0x18943b9813915ae 0xfc348836100a7)) (q (w 0x268c4b2800714ba 0x29a40348a870016 0x1ad4029403f8096 0x297400589a3143e) (w 0x1a45438965000e 0x15601f804b14d2 0x1fe53d86b5007d 0x297400588991345))) (q (q (w 0x29a40348a87000e 0x632041c9650096 0x19cc47c8cef071a 0x2a742378d6d0f92) (w 0x1ec0258a690272 0x1fc02a8965007e 0x268c3128083130a 0x22e0038a5d0016)) (q (w 0x3c38c86dd01e9 0x25042888d6d0f92 0x2c4d1808b0442 0x259401f804b14d2) (w 0x20c4c2807f00aa 0x14546a6801e8117 0x2b042378a4f14e6 0x189454e89c50d76))))))) (q (q (q (q (q (q (w 0xcd44a082dd0442 0x2614045834b0122 0x1fc34887610106 0x4e401f807b00aa) (w 0x1c52e800b1346 0x2e0258a6912ca 0x3e4a01fc4f30bcd 0x23843888719111a)) (q (w 0x15614f80fc8097 0x3b9203fcaed0015 0x46a041cb9709de 0x1c4402586f90a7e) (w 0x22e08586d90b12 0x25635a8a7b1ada 0x1efc03f80071c3e 0x297454383a31676))) (q (q (w 0x10cc6514097800e 0x1e3408a8102813f 0x286485884b117e 0xe0c14485c715b1) (w 0x149c304855d09be 0x106c20a80a1154a 0x2861a78773182e 0x287c35a86111476)) (q (w 0x1c52e800b073e 0x29ca04bc09700fe 0x1ad40788a7b0116 0x2cec70f88cb0fc6) (w 0x1c52e83a3150e 0x35e4577806e8117 0x14247c740a78696 0x387c0538059010e)))) (q (q (q (w 0x1b6402540878696 0xd2c043818b010a 0x184404586051282 0x2c11c839f143e) (w 0x47c4c2863d14ba 0x1efc0038a871c3e 0x5244d1807f025a 0x25c005839f143e)) (q (w 0x2160038a5d150e 0x22ac474891b050d 0x11c42a98eeb1092 0x106c1c1876c810f) (w 0xa4455d8bb504d2 0x28ec26a86f7110a 0x2974308834f14fe 0x22e53d8773000e))) (q (q (w 0x1d4c2338d530379 0xbe414b8eb2814f 0x2a63398753014e 0x20c27184390e2d) (w 0x21c05486f70116 0x171c0a786bb14e6 0x4b453f8a3b0b6a 0x5244d18239069e)) (q (w 0x140c0f380b70ee6 0x293c1148985022e 0x184435a8a7b02ea 0x2c1cf8a1f0c7a) (w 0x3982054c00714ba 0x297428180a91566 0xa1a054c773000e 0x3c4474884b15a2))))) (q (q (q (q (w 0xd3c23880871092 0x2940d0864c810f 0x29c17c81251d66 0x268c09680830116) (w 0x2c08b863d0292 0x29fc3088773010e 0x5d452787531476 0x19cc50f800714ba)) (q (w 0x27c02c408794f6 0x22c0438d6c8117 0x172c4c2811701d6 0x4b42da85b90b8e) (w 0x293c0a489a30472 0x1ad4054894102ea 0x2974005839f143e 0x34ec3e94087800e))) (q (q (w 0x21843f18ad11786 0x21c3c789151216 0x29fc51d86110ee6 0xe7c50f814b0286) (w 0x1fc0038a5d0016 0x395a042c085012e 0x21e0d7811b00b2 0x5d45278b3b0129)) (q (w 0x287c3df800714ba 0x2560058aed073e 0x23dc04c815102f5 0x2ec426a8639193a) (w 0x7a453f8a3b0822 0x13ec0168490812f 0x1cc134837108e2 0x132c3f1887b1686)))) (q (q (q (w 0x50c490891d051a 0x25c60b8a8f176a 0x28ec2da85b90b8e 0x1dcc1a7861114fe) (w 0x45c4ed83e507be 0xf6c00583e7130a 0x24244d18175149e 0xb60038a5d0c7a)) (q (w 0x140c7308629117d 0xa246d840738c22 0x208c039822d0c1e 0x305c53d841b1086) (w 0x1dcc3088a7f0d6a 0x3984579828680e7 0x25e30885030d6a 0x24c03e903f009d))) (q (q (w 0x49404b89410116 0x210c47587d70042 0x18f453f8a3b108a 0x5d452781170472) (w 0x1f652e839f143e 0x22e2688bb30389 0x18e464e805902f5 0x78c0cf807d09aa)) (q (w 0x276c31e89c103d2 0x5d45278239022e 0x8452e839f143e 0x28ec53f88430fae) (w 0x77402c820c80fb 0xd2c6ae80930156 0x43426a80971282 0x22c42288eb00fa)))))) (q (q (q (q (q (w 0x1cc09681430296 0xf7c1f28985005a 0x254543877307ce 0x5d44d18a4f0472) (w 0x2bb41cf8a1f1212 0xf6c005817114fe 0xb60038a5d010a 0x28dc3368b311b8d)) (q (w 0x1f60d080c080e7 0x3ac4161803f0061 0x2504376834b0a22 0xd6405187b514e6) (w 0x2d4c40f892101e2 0x216442f88610202 0x52420e8acb13c2 0xf9c3038f591346))) (q (q (w 0x2a0454383550ee6 0x28ec12780690f92 0x1fc0038a5d14fe 0x2c0168a690b0a) (w 0xfe50f8031930a 0x352433684310cf5 0x45c01b87c91502 0xfc12388750bd6)) (q (w 0x2c0168a690b0a 0x5bc2d5803a806f 0x2a046a4807311ee 0x17ac12385850f92) (w 0xdc01881171f76 0xb45348a1f000e 0x1f447b40318016 0x183453440379eb2)))) (q (q (q (w 0x1fc3e48d6d005a 0x53c01b802d14d2 0xd3c7008985011a 0x297400587c90746) (w 0xde0168a69000e 0xfe0488435184d 0x196401f85b71f6d 0x2c1238f530ca6)) (q (w 0x1fc70089850f92 0xe8c1a7802d14d2 0x62401b800714ba 0x3d6400a40378016) (w 0x91c7f285ef1ea6 0x540c38036802b 0x387c00582a30f92 0xb45348e01130a))) (q (q (w 0x293c1d18a1f069e 0x560038a5d0062 0x2e00a839f0015 0x34066813f1431) (w 0xb60b4800a802b 0xc6005800706ed 0x31a407d88ad0ff9 0x29dc50c801516d6)) (q (w 0x14016800b001a 0xb201bc0310c22 0x267a01bc0370d6a 0x1ad40e48e05023e) (w 0x3e7a01fc22302e2 0x1f1410380a10696 0x1450c8015127e 0x2bdc11582190c22))))) (q (q (q (q (w 0xc40038037007e 0x1ad4016800b001a 0x1ac50c4007805a 0x1ad4005800d14c6) (w 0xef41864037805a 0x267c4c08583205a 0x14c03a8a491d9a 0x543e1834f09ba)) (q (w 0x1ec53b8a631432 0xc4003803715ee 0x1ad4016800b001a 0x1e00583a1005a) (w 0x1c00586b50199 0x89c0384007805a 0x23ec28681968017 0x2a00ac0070ece))) (q (q (w 0x2722016c37f000a 0xfbc41782cb0536 0x7cc09888630f9e 0xb941bf80050832) (w 0xde50e83d68063 0x1dcc1ef816d009a 0xe04172802d0062 0x141a7861f06e2)) (q (w 0x218448188fb06fe 0x1d9c48287e3100e 0xdc41f402d800e 0x2a01bc37f000a) (w 0x240c1bf800501ee 0x1482005c0070ece 0x209416688ab0b2e 0x24cc53e403f84e6)))) (q (q (q (w 0x261c06b897a80a7 0x7dc0328a8280e3 0x187c1f2803680e7 0x1f8c40388611c3a) (w 0x1d64388a22806f 0x1f64b984db1261 0x1aac11785010921 0x2982042c82300ff)) (q (w 0x8ac1c08a6b074a 0x1dc26d81830062 0x187c70e834f10c2 0x1f8c59a8265100e) (w 0x2c08f89248117 0x23649d8943124e 0x1642f083e30fe1 0x1d3c11e8d79010e))) (q (q (w 0xb44ce40878f7e 0x1efc20980871336 0xb61ed8347074a 0x43401089c10249) (w 0x19c11e8031130e 0x297c4d2800b09ee 0x22c046802d14d6 0x2cd430f83db04ca)) (q (w 0xd3c3f188071c3a 0x64a016c8611c76 0x21c0378433053a 0xc61a387bf0826) (w 0x101c089900d065d 0x26644b4875f0bee 0x19e3a787bf0062 0x1c531801b14ad))))))))) (q (q (q (q (q (q (q (w 0x291400d8a4280df 0x8ac0c14087800e 0x1be408d408b80ee 0x23c427c85b50e2e) (w 0x1efc018899103f2 0x22c49883450e9e 0x240c4638905100e 0x29f2018c0070036)) (q (w 0x25d4037408b80d6 0x22c1984093800e 0x22e0038abf0126 0x241401680311429) (w 0x3702016c0070ece 0x181c6cc8575096e 0x372c328812d1136 0x1dc11585031646))) (q (q (w 0x25f408f899a8063 0x38ec033808d0062 0x21fc482880710c2 0x1c3b38903118e) (w 0x2892018c5230ebe 0x25dc77689730db2 0xb407d80f70062 0x1404580070f7e)) (q (w 0xc61918012805b 0xcbc086804f0136 0xf0c4d2898700cf 0x38ec00580e10ce6) (w 0xb45358a2113a2 0x1c3b3890510c2 0xb61ce808b0ebe 0x2c4cc811f12f5)))) (q (q (q (w 0x1d9c48288611c76 0x10c43ed400b800e 0x33bc08886f7009e 0x2c509876100f2) (w 0x1b641e1858908c2 0x297c52a874f0ce6 0x1c35b802d14a6 0xfac530400b8116)) (q (w 0xfac52a402d94d6 0x21c016801b14be 0x24143f186b70016 0x1c3b388fd160a) (w 0x1dfc069400b8116 0x36fc6c78dcf0e32 0x2eec2f485af007a 0xb612d874f0f7a))) (q (q (w 0x15dc3188c9304dd 0x1de17e8a20807b 0x274401e89a51c76 0x2414430802d14be) (w 0x72016c0070ece 0x25da00ec7bd06c6 0x1c00e806b073a 0x5b41df8ede803b)) (q (w 0xda438d81c7009e 0x9b41ed85370a76 0x2a8c619831b005e 0x201c47d86b70092) (w 0x2c1403a89050fc6 0x3fc003876711fa 0x1d7c339832f00ee 0x7452f8a5113a2))))) (q (q (q (q (w 0x1c045800b005a 0x46c29f81228017 0xcbc2c48043010e 0xfac03986071342) (w 0x19cc3a686d9074a 0x2b443d68e3b0ebe 0x29bc43087e3160a 0x29dc0fb8a591506)) (q (w 0x23f447d86c70d86 0x1adc3b3800b120a 0xa7c55c400b800e 0x153c02980151442) (w 0x76003876711f6 0x1f2420880b100e1 0x14c0cb8e5f01ee 0xb62a789ff000e))) (q (q (w 0x330c03180551349 0xc2c37686f70d36 0xb4510876100f2 0x241443089ff0786) (w 0x1d9c47d8ad1154a 0x153c029801d14d6 0x2c14a89d1000e 0x2e00386bd000e)) (q (w 0x180a00ec1cb1159 0x34fc14386d70c16 0xfa016c7732026 0x1f3407d80ed0c8a) (w 0x23f43b98e1d1786 0x240c46389050fc6 0x1c4b6834f0ece 0x220c24b8d1a807b)))) (q (q (q (w 0x3b401b403f9102 0x964455803f0006 0xf41ef804d059e 0x23f401588e3005a) (w 0x231c56889050fc6 0x5b44b6834f1206 0x1dcc003876711f6 0xf626c8286805b)) (q (w 0x286429886b70059 0x1c53b8a6300de 0x57c0924049800a 0x16d416086071d36) (w 0x260c4d0875f0a46 0x296467f8a6f1a72 0x2b4447e8ab1005a 0x38ec3f1888911f6))) (q (q (w 0x1c3b3890510c2 0xb600386b70a62 0x30cc2e1861f0639 0x201c016808701fe) (w 0x23f458289050fc6 0x25b402480050ece 0xf0c033402d800e 0x14e3af80e10ce6)) (q (w 0x2c7202ac6b7000d 0x25f4529804900a6 0xb44cd87e31112 0x1d9c48288611c76) (w 0x3cac1024063800e 0xb44197804f0db6 0x48c33983690822 0x28740108a61179e)))))) (q (q (q (q (q (w 0xc0430f803700aa 0x164404380ff0322 0x25f44cd875f00c6 0x5b40168a6514a6) (w 0x1d94444896d1c76 0x201c43088fb0ee6 0x23f458289050fc6 0x2c02480070ece)) (q (w 0x136418983828043 0x45458a8a8f0b72 0x1dcc30c88f103f2 0x23ec56888fd1562) (w 0x1c3b38903118e 0x26440298976805b 0x284c00d8005005a 0x841ea8a15000e))) (q (q (w 0xe7400580070092 0x3cb2010c0070d7a 0x187c016c441143a 0xde07f81910602) (w 0x1f241a383b51492 0x201c52b8981049a 0x21844b687e31112 0x1d9c47d816d120a)) (q (w 0xed2024c773000e 0x14e31e87c91d9a 0x2c40b0836900b1 0x1f244cb8a4700ab) (w 0x187c1ed802c80c7 0x1f241a38ecd0602 0x201c4bc810f1546 0x25b43f188890c7a)))) (q (q (q (w 0x5b448288611c76 0x1dcc003876711f6 0xdc031402d8016 0x1f8c40387c9068e) (w 0x24144308e3b12da 0x1c3b388fb02da 0x1adc016824d0ee6 0x38ec3f1888900a6)) (q (w 0x1d9c024890510c2 0xb60058021000e 0x345201bc2bd000d 0x37f43e483471d9a) (w 0x292c36189830322 0x38ec01b8053005a 0x1f8c430800b1112 0x18f40038767120a))) (q (q (w 0x1544bb402d8042 0xedc50883b312e6 0x286400580070f92 0x94403e40379322) (w 0x27dc0074049849a 0x802007c7c90e2e 0xecc4b9800f0a22 0x1241da8a1101fe)) (q (w 0x241440387c9068e 0x286401b80070ece 0x84005802d1426 0x8600386bd073a) (w 0x2ec4411806d00fd 0x1f5c81380510c42 0x29c4631801d03fe 0x5b453280fb01da))))) (q (q (q (q (w 0x65c4b6813f1cbe 0x21843b980151112 0x2ac448287e3100e 0x21fc47d8aa511fa) (w 0x5600387671206 0x41c2f180bb011d 0x20c09582a10576 0x1bb44988411025a)) (q (w 0x28446e58a8f003a 0x11c3088e49046a 0x286c1ea8a151322 0x201c00580151432) (w 0x231c47d8ad1120a 0x153c00387671206 0x7200ac0050042 0x201c47d81390c4a))) (q (q (w 0xb60038767120a 0x1dcc0ff80851761 0x2f9201bc00712da 0xdc68887c9068e) (w 0x188403690270432 0x74208883300a2 0x3ec0768a7118c6 0x65c09f8e5f02da)) (q (w 0x21843b987851112 0x2ac448287e3100e 0x21fc47d8aa511fa 0xb400387671206) (w 0xba4547401d8c7a 0xb9c1808cd91bfa 0x23f455889050fc6 0x1c3b388fb15a2)))) (q (q (q (w 0x142c14b8012806f 0x3c01485110a0a 0x3a407b89730bd6 0xd1c3e48785000e) (w 0x1f342da80e6801f 0x201c0dc83e700fa 0xa60038767120a 0x92c01c83c312ed)) (q (w 0x25cc2f580610686 0xc0c74b86070052 0x1f24120800f006e 0x286450d82451322) (w 0xb400a863d003a 0x23ec568800b000a 0x842a780070ece 0x1ac400386bd073a))) (q (q (w 0x1e540a6400b800e 0xc0008e19143a 0x1fdc414883104e6 0xc043b9816d009a) (w 0x1f8c1d28e1d12ce 0x241447d826510c2 0x257c4b087671666 0x2c4a8834f000e)) (q (w 0xe74003900b0d6e 0xe944b340038016 0x1c599896d04ca 0x2544001900b0016) (w 0x1c005895f073a 0x3e5e3825c8007 0xcbc6f285e10235 0x1d7c07086730db2))))))) (q (q (q (q (q (q (w 0x563df80110e9e 0x96445580d1007d 0x13c1df883f059e 0xba200ec5310786) (w 0x13c6fe8a8f077e 0x1f2405883690822 0x6c087846300c2 0xac471801d12ae)) (q (w 0x23ec3f18ad102da 0x25843b3890511fa 0xe744a8834f0006 0x1dcc3af8673065e) (w 0x25644af801512ce 0x402c35b800b000e 0x259a001c00b000e 0xc805801512da))) (q (q (w 0x25644af839d12a2 0x1242001c00b000e 0x38642a98551007a 0x401780271156) (w 0xc0441f825304b2 0x2b4447e834f1666 0x3bdc471890310fe 0x5b43f1802b105e)) (q (w 0x2414430877311f6 0x1242000c0070ece 0x27bc26c802f004a 0x18a4143883f1576) (w 0x2b4448287e31a76 0x23ec0b6890310fe 0x563b980070ece 0x25141ed85d30f99)))) (q (q (q (w 0x1f241a380b10882 0x355c6fe8d170822 0x184436b895b1df2 0x238c00080150c42) (w 0x402c35b816d0056 0x258412a8773121e 0x24143f184e712ce 0x2c3c3b388fb15a2)) (q (w 0x1c001800b12be 0x259c0038b0f12da 0x1ac4005800309ce 0x3841ba4001800e) (w 0x1c35e80008007 0x600386bd01ca 0x418f40078756 0x5600081848017))) (q (q (w 0x1d7c00180090749 0x52001c0010db2 0x3457b40098d7a 0x6e0048a8702d2) (w 0x2400d80031f6d 0xe00d9055002a 0x6e00082791f29 0x1b643df810b0095)) (q (w 0x861ca8a1e803b 0x2a1c034858f0039 0xe0018009000e 0xc00ec0011409) (w 0x9600081fa8007 0xc2013c35b1681 0x2cfa014c6330c5a 0xae00080250756))))) (q (q (q (q (w 0xb6000828117ed 0x69402782a70249 0x4341f081e30016 0x1554200812101b6) (w 0x1d7c0708673005a 0x1864040402f8002 0x9244d18941026e 0x1ad453d802f046a)) (q (w 0x26141a48a69002a 0xbe00080090056 0x492018c6b50029 0x3a6c2ba80c9004e) (w 0xa9401686351a4a 0x43af86730a46 0xc0dc837f02b2 0x29740188a7b005e))) (q (q (w 0x32465340278012 0x179c00f854714b6 0xc453d875f194a 0x148c0138a690aee) (w 0x4004840114ba 0x15c23e812a803f 0x142406340278112 0x268c04089410696)) (q (w 0x9c09f89090c22 0x29ec33986f7005a 0xec00980150d6a 0x18f42c782990802) (w 0xac0b8801f0a9e 0x9e00081210012 0x1c5c2d686f70025 0x2741a585110496)))) (q (q (q (w 0x36c12680e303d2 0x19cc2aa802d0f92 0x17ac00a86b514f6 0x240138a6900b6) (w 0xe6a009c0010242 0xd9a013c2270b96 0x6b451e804f0122 0x179c47b85b30356)) (q (w 0x1640148673005a 0x4399872f0aaa 0x28f423e8290805f 0x3bd41ec81a9070e) (w 0x16d4368843b0122 0x1bdc334870f0e2e 0x1cbc39a802f0a0a 0x1f24339802d027e))) (q (q (w 0x9c534802915ce 0x155448489a300b2 0x1ad453d8013130a 0xc0158015003e) (w 0x2a9c3ff8ab10012 0x23da016c0010ffa 0x13c2f38431001e 0xb416486f90dee)) (q (w 0x10043fe8aa7154a 0x268c01485550ce6 0x26140138a691212 0x5435a8a7b0026) (w 0x24001802b003e 0x5dc6bc400f8002 0x3c68089410a22 0x9c53487c9027e)))))) (q (q (q (q (q (w 0x155448489a300b2 0x1ad453d8013130a 0xc0158015003e 0x2a02007c0010012) (w 0x2424573800f04be 0x4c4c2802714d2 0x7c00a86b514f6 0xe00480030056)) (q (w 0x82007c0010729 0xe00080090006 0xa009c00d1f91 0x9d2001c001140a) (w 0x30d402f401f99d2 0x860008b051562 0x16d42e180f9150d 0x1e3a013c003149e))) (q (q (w 0x2ac4014c78b185e 0x4fc099402d8ffe 0xbe000877314fe 0x365c00f88dd0059) (w 0xe643b9864b2026 0x2b4435a8286803f 0x237447480291216 0x222016c7731092)) (q (w 0x31c2fd8c85023a 0x13e427f802d0b26 0x18f400186750c8e 0xb6000839902e2) (w 0x16246f480430245 0x1b447db80010802 0x332a01bc7730f16 0x11bc1c38a7b0516)))) (q (q (q (w 0x124439081730d6a 0x2c5c43d85330a76 0xdc48a891110c2 0x1ec0018a4f08ae) (w 0xe679d8b62806f 0x311c1c38281024d 0x11409d828f024a 0x21844038b170072)) (q (w 0x237401489151222 0x190c01b8d970936 0xcc67d802d0c16 0x7c11589410696) (w 0x102c2c8807b0732 0x268c11a802f14ba 0x100433a877311e2 0x6e453f81710c7a))) (q (q (w 0x2a1c06d8027002a 0x7e0008003149e 0x150454b8ad514f5 0x2ca46aa86ed070a) (w 0x1b4417589f9157a 0xbc3c5878f14ba 0x6e453f86750ee6 0x293c54380db004e)) (q (w 0x2ac446588610006 0x7c45f8ad11182 0xac0048a1f002a 0xd200fc001000a) (w 0xc70f87bf0b22 0xac0b8863d003e 0xfa400b401f8012 0x89c2e287ff0046))))) (q (q (q (q (w 0x447db8278802f 0x4001861b0f7e 0x5c6a080148023 0x89c33a8011150e) (w 0x5c40018a4f1e96 0x14015801f130a 0x2d943f240058012 0xc5c9401182fa)) (q (w 0x7400240178002 0xc59e8956800b 0x5c52786bd0002 0x41be40178006) (w 0x8e0008400803f 0x1972013c00100b9 0x42aa40298002 0xb600080da8057))) (q (q (w 0xfda017c00102c9 0x40b540338002 0x60008278806b 0x256c0118ea503ad) (w 0x2c4201bc0e5000a 0x256c01b8959019e 0x1ad400b800501ca 0x3a3c60e82aa802f)) (q (w 0x1af401240378d42 0x1c4af800d12ca 0x4145314007802e 0x140048a69001a) (w 0x642828034801b 0x43de801b0672 0x1b445e2801e802f 0x1cc439a86870082)))) (q (q (w 0x8200cc0030046 0x6e3b98ab1171e 0x14446bc802f01cd 0x8619e8588803f) (w 0x19b44b58561178d 0x42428584eb0686 0xdc37c804f0016 0x8c016824d1ea6)) (q (w 0x38401586730f92 0x9662c8a7b0ebe 0x1c1438480210211 0x9c02784410016) (w 0x1f2401181550d42 0x1d7c070802b0ce6 0x5cc5914f6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,15369281576),(1,1876181),(2,15369420897),(3,15369420824),(4,121),(5,4645228939357226892546438857687142),(6,15369765046),(7,183),(8,227806658931489783939156066324),(9,136901411913769),(10,40),(11,139103590686760),(12,14020638011032307998842),(13,15385615971956776730709),(14,249),(15,9445746397713991458961),(17,2007269),(18,567044548002977181941881421865),(20,1867817),(21,15504023725),(24,103),(25,1098981124422738068),(32,9003042556543971393685),(39,12483674284),(44,12819202207),(50,16980385847),(106,623989789773346274635218870297),(112,127008962699471),(162,1013427578130604118),(180,2039848),(236,27808430045344025523986452),(290,7896161326732369723446),(407,1108012517094187048),(467,3210116305033109938201),(477,10330361345906179227665),(683,116556286443604),(811,9150598488138068492316),(1279,138552828133500),(1368,3416445),(1395,1116981226327769118),(1516,3514711),(1553,113260906021007),(1580,136904567431383),(1698,140753461969041),(1722,15237433991081979469849),(1843,1540278906819698713),(1957,9150287705672744869909),(1962,633900261816938506417595457656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2628954 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x4200fc7c9003d 0x308c1128215025a 0x2c145801f1282 0x268c573863100b2) (w 0x26147a585d103b2 0x29ec01580e1004a 0x540b880050062 0x293c0328a87000e)) (q (w 0x3462c80030012 0x19406a81448013 0x14446a2400b8006 0xeec3da89410dda) (w 0x35d45ec87fd123e 0x1f2420e86251cce 0x3d544d14011827e 0xe9c32b824d0022))) (q (q (w 0x5c452e858d0a2e 0x1944ff87730f92 0x5400e80030aae 0x34004800b0062) (w 0x1ac450f4007800e 0x1c0028a1518b2 0x104019804e8013 0x2864339802b065e)) (q (w 0x17444b980190012 0x5c51087730036 0x23f455880230002 0x287c0018a110ece) (w 0x1c0028a1518b2 0x285462c8a1f0d7a 0x5a2000c007000a 0x41228a1f0026)))) (w 0x3c00280070006 0x150052 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h36 h44 h52 h58 h59 h63 h64 h92 h96 h100 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2628954 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z753,Z4042,Z753,Z753⟩,(R u96 Z1539 96),Z2379⟩,⟨⟨Z178,Z3661,Z178,Z178⟩,⟨Z929,Z4157,Z929,Z929⟩,(R Z1813 u100 100),(R Z2566 u58 58)⟩,⟨⟨Z476,Z3861,Z476,Z476⟩,Z1128,(R u36 Z2024 36),(R u120 Z2887 120)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3954,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1353,Z2259,(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z35,Z3467,Z35,Z35⟩,⟨Z782,Z4063,Z782,Z782⟩,(R Z1574 u32 32),(R u63 Z2399 63)⟩,⟨⟨Z305,Z3718,Z305,Z305⟩,Z972,(R u101 Z1891 101),(R Z2642 u116 116)⟩,⟨⟨Z504,Z3886,Z504,Z504⟩,(R u85 Z1168 85),Z2086,(R u57 Z2928 57)⟩,⟨⟨Z648,Z3975,Z648,Z648⟩,(R u96 (R u92 Z1427 92) 96),Z2299,Z3206⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3522,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z813 96),Z4100,(R u96 Z813 96),(R u96 Z813 96)⟩,(R u96 Z1656 96),Z2439⟩,⟨⟨Z400,Z3759,Z400,Z400⟩,(R Z1038 u116 116),(R u101 Z1932 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z525,Z3915,Z525,Z525⟩,(R u120 (R u96 Z1223 96) 120),Z2158,(R u121 Z2944 121)⟩,⟨⟨Z681,Z3999,Z681,Z681⟩,(R u21 Z1449 21),Z2340,(R u96 Z3306 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3579,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4133,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1755,Z2479⟩,⟨⟨(R u65 Z446 65),Z3818,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1972 37),(R u120 Z2794 120)⟩,⟨⟨Z554,Z3934,Z554,Z554⟩,(R u121 Z1280 121),Z2197,(R u121 Z3040 121)⟩,⟨⟨Z719,Z4021,Z719,Z719⟩,Z1510,Z2361,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3443,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z765,Z4047,Z765,Z765⟩,Z1544,Z2383⟩,⟨⟨(R Z191 u100 100),Z3668,(R Z191 u100 100),(R Z191 u100 100)⟩,Z934,(R u36 Z1825 36),(R Z2590 u116 116)⟩,⟨⟨Z481,Z3868,Z481,Z481⟩,(R u21 Z1133 21),(R u120 Z2047 120),(R u120 Z2895 120)⟩,⟨⟨(R u92 Z607 92),Z3961,(R u92 Z607 92),(R u92 Z607 92)⟩,(R (R Z1366 u28 28) u59 59),Z2268,Z3178⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3491,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z792,Z4084,Z792,Z792⟩,(R u96 Z1585 96),Z2404⟩,⟨⟨Z334,Z3724,Z334,Z334⟩,Z982,(R u101 Z1898 101),Z2646⟩,⟨⟨Z509,Z3898,Z509,Z509⟩,Z1180,(R u121 Z2102 121),(R u121 Z2932 121)⟩,⟨⟨Z656,Z3982,Z656,Z656⟩,(R u96 (R u92 Z1431 92) 96),(R u101 Z2311 101),Z3210⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3540,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 Z817 96),Z4117,(R u96 Z817 96),(R u96 Z817 96)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2457 u44 44)⟩,⟨⟨Z405,Z3763,Z405,Z405⟩,(R u21 Z1049 21),(R u101 Z1937 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z531,Z3920,Z531,Z531⟩,(R u120 Z1227 120),Z2167,(R u121 Z2975 121)⟩,⟨⟨Z690,Z4003,Z690,Z690⟩,(R u21 Z1461 21),Z2344,(R u120 (R u96 Z3310 96) 120)⟩⟩,⟨⟨⟨Z141,Z3606,Z141,Z141⟩,⟨Z897,Z4138,Z897,Z897⟩,(R Z1760 u100 100),Z2485⟩,⟨⟨Z459,Z3824,Z459,Z459⟩,(R u21 Z1084 21),(R u101 Z1988 101),Z2799⟩,⟨⟨Z558,Z3940,Z558,Z558⟩,Z1305,Z2211,(R u92 Z3088 92)⟩,⟨⟨Z723,Z4026,Z723,Z723⟩,Z1520,Z2367,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z773,Z4054,Z773,Z773⟩,Z1553,(R u63 Z2388 63)⟩,⟨⟨Z284,Z3703,Z284,Z284⟩,Z945,(R (R u36 Z1840 36) u44 44),Z2594⟩,⟨⟨Z492,Z3876,Z492,Z492⟩,(R u21 Z1143 21),(R u120 Z2057 120),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z619,Z3965,Z619,Z619⟩,(R u92 Z1375 92),(R Z2275 u100 100),(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3501,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z804,Z4088,Z804,Z804⟩,(R Z1605 u127 127),Z2415⟩,⟨⟨Z346,Z3742,Z346,Z346⟩,Z989,(R u37 Z1907 37),(R u52 (R u36 Z2655 36) 52)⟩,⟨⟨Z515,Z3902,Z515,Z515⟩,(R u120 Z1215 120),Z2117,(R u121 Z2936 121)⟩,⟨⟨(R Z666 u69 69),Z3986,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u92 Z1435 92),(R u101 Z2322 101),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3568,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z823 96),Z4122,(R u96 Z823 96),(R u96 Z823 96)⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u1 Z415 1),Z3769,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1060 85),(R u101 Z1941 101),Z2753⟩,⟨⟨Z539,Z3924,Z539,Z539⟩,(R u57 Z1242 57),Z2183,(R u121 Z2979 121)⟩,⟨⟨Z696,Z4008,Z696,Z696⟩,(R u85 Z1482 85),Z2348,Z3321⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3613,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z903,Z4143,Z903,Z903⟩,(R u36 Z1770 36),Z2511⟩,⟨⟨Z465,Z3835,Z465,Z465⟩,(R u85 Z1104 85),(R u101 Z1998 101),(R u63 Z2824 63)⟩,⟨⟨Z565,Z3944,Z565,Z565⟩,(R (R Z1312 u28 28) u58 58),Z2220,Z3105⟩,⟨⟨Z731,Z4031,Z731,Z731⟩,(R u96 Z1527 96),Z2371,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3458,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z777,Z4058,Z777,Z777⟩,Z1570,(R u63 Z2392 63)⟩,⟨⟨Z291,Z3712,Z291,Z291⟩,Z956,(R u37 Z1882 37),Z2613⟩,⟨⟨Z500,Z3881,Z500,Z500⟩,(R u85 Z1156 85),(R u57 Z2070 57),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R Z643 u5 5),Z3971,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u92 Z1423 92),(R u37 Z2285 37),Z3199⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3515,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z809 96),Z4093,(R u96 Z809 96),(R u96 Z809 96)⟩,(R u96 (R u92 Z1639 92) 96),(R Z2429 u127 127)⟩,⟨⟨Z366,Z3753,Z366,Z366⟩,(R u92 Z1020 92),(R u37 Z1911 37),(R u52 Z2662 52)⟩,⟨⟨Z519,Z3908,Z519,Z519⟩,(R u96 Z1219 96),(R Z2142 u58 58),(R u121 Z2940 121)⟩,⟨⟨Z671,Z3995,Z671,Z671⟩,(R u96 (R u92 Z1439 92) 96),Z2332,Z3302⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3574,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4127,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u36 Z1726 36),Z2472⟩,⟨⟨(R u65 Z434 65),Z3783,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1066 85),(R u37 Z1960 37),(R u120 Z2790 120)⟩,⟨⟨Z547,Z3930,Z547,Z547⟩,(R u121 Z1268 121),(R (R Z2193 u44 44) u59 59),(R u121 Z3027 121)⟩,⟨⟨Z701,Z4014,Z701,Z701⟩,Z1496,Z2354,Z3327⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3653,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z924,Z4149,Z924,Z924⟩,Z1808,Z2548⟩,⟨⟨Z472,Z3854,Z472,Z472⟩,(R u85 Z1109 85),Z2011,(R u120 Z2839 120)⟩,⟨⟨(R Z586 u28 28),Z3950,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u92 Z1325 92),Z2252,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z747,Z4037,Z747,Z747⟩,Z1533,Z2375,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3436,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z757,Z4043,Z757,Z757⟩,(R u96 Z1540 96),Z2380⟩,⟨⟨Z179,Z3663,Z179,Z179⟩,⟨Z930,Z4158,Z930,Z930⟩,(R Z1814 u100 100),Z2573⟩,⟨⟨Z478,Z3863,Z478,Z478⟩,Z1129,(R u36 Z2029 36),(R u120 Z2888 120)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z3955,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R Z1363 u28 28) u59 59),Z2261,(R Z3155 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3473,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z784,Z4081,Z784,Z784⟩,(R u96 Z1580 96),Z2400⟩,⟨⟨Z308,Z3719,Z308,Z308⟩,Z979,(R u101 Z1894 101),(R Z2643 u116 116)⟩,⟨⟨Z505,Z3895,Z505,Z505⟩,(R u85 Z1169 85),(R u121 Z2093 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z650,Z3978,Z650,Z650⟩,(R u92 Z1428 92),(R u101 Z2304 101),Z3207⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3524,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z814,Z4114,Z814,Z814⟩,Z1659,Z2444⟩,⟨⟨Z401,Z3760,Z401,Z401⟩,(R u21 Z1044 21),(R u101 Z1933 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z528,Z3916,Z528,Z528⟩,(R u120 Z1224 120),Z2164,(R u121 Z2945 121)⟩,⟨⟨Z683,Z4000,Z683,Z683⟩,(R u21 Z1452 21),Z2341,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3598,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4134,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1756,Z2482⟩,⟨⟨(R u65 Z449 65),Z3820,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1076,(R u101 Z1985 101),(R u120 Z2795 120)⟩,⟨⟨Z555,Z3935,Z555,Z555⟩,Z1282,Z2198,(R u121 Z3041 121)⟩,⟨⟨Z720,Z4023,Z720,Z720⟩,Z1517,Z2362,Z3339⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3445,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z767,Z4048,Z767,Z767⟩,Z1545,(R u63 Z2385 63)⟩,⟨⟨Z258,Z3670,Z258,Z258⟩,Z936,(R u52 (R u36 Z1828 36) 52),(R Z2591 u116 116)⟩,⟨⟨Z486,Z3873,Z486,Z486⟩,(R u21 Z1140 21),(R u120 Z2051 120),(R u120 Z2899 120)⟩,⟨⟨(R u92 Z611 92),Z3962,(R u92 Z611 92),(R u92 Z611 92)⟩,(R u92 Z1369 92),(R Z2271 u100 100),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z795,Z4085,Z795,Z795⟩,(R u96 Z1587 96),Z2409⟩,⟨⟨Z335,Z3735,Z335,Z335⟩,Z983,(R u101 (R Z1904 u69 69) 101),(R u52 Z2649 52)⟩,⟨⟨Z511,Z3899,Z511,Z511⟩,Z1182,(R u121 Z2106 121),(R u121 Z2933 121)⟩,⟨⟨Z657,Z3983,Z657,Z657⟩,(R u96 (R u92 Z1432 92) 96),(R u101 Z2316 101),(R u63 Z3227 63)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3563,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z818,Z4118,Z818,Z818⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z406,Z3764,Z406,Z406⟩,(R u21 Z1050 21),(R u101 Z1938 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z532,Z3921,Z532,Z532⟩,(R u120 (R u96 Z1228 96) 120),Z2168,(R u121 Z2976 121)⟩,⟨⟨Z692,Z4004,Z692,Z692⟩,(R u21 Z1467 21),Z2345,Z3317⟩⟩,⟨⟨⟨Z149,Z3608,Z149,Z149⟩,⟨Z898,Z4139,Z898,Z898⟩,(R Z1761 u100 100),Z2486⟩,⟨⟨Z460,Z3825,Z460,Z460⟩,(R u21 Z1085 21),(R u101 Z1995 101),Z2804⟩,⟨⟨Z559,Z3941,Z559,Z559⟩,(R Z1309 u28 28),Z2217,(R u92 Z3094 92)⟩,⟨⟨Z724,Z4027,Z724,Z724⟩,(R Z1521 u32 32),Z2368,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z774,Z4055,Z774,Z774⟩,Z1565,Z2389⟩,⟨⟨Z287,Z3707,Z287,Z287⟩,Z946,(R u37 Z1874 37),(R u52 Z2598 52)⟩,⟨⟨Z495,Z3878,Z495,Z495⟩,(R u21 Z1144 21),(R Z2059 u100 100),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z621,Z3967,Z621,Z621⟩,Z1393,Z2276,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z805,Z4089,Z805,Z805⟩,(R u96 (R u92 Z1633 92) 96),Z2417⟩,⟨⟨(R Z349 u69 69),Z3746,(R Z349 u69 69),(R Z349 u69 69)⟩,Z992,(R u37 Z1908 37),(R u52 Z2656 52)⟩,⟨⟨Z516,Z3904,Z516,Z516⟩,(R u96 Z1216 96),(R (R Z2138 u44 44) u58 58),(R u121 Z2937 121)⟩,⟨⟨(R Z668 u69 69),Z3990,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u92 Z1436 92),Z2325,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3569,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z830,Z4124,Z830,Z830⟩,(R u101 (R u65 Z1704 65) 101),Z2462⟩,⟨⟨(R u1 Z417 1),Z3773,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1062 85),Z1957,Z2770⟩,⟨⟨Z542,Z3926,Z542,Z542⟩,(R u57 Z1245 57),Z2185,(R u121 Z2980 121)⟩,⟨⟨Z697,Z4011,Z697,Z697⟩,(R u85 Z1487 85),Z2349,Z3322⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3620,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z906,Z4145,Z906,Z906⟩,(R u36 Z1773 36),(R u121 Z2516 121)⟩,⟨⟨Z469,Z3837,Z469,Z469⟩,(R u85 Z1106 85),(R u101 Z1999 101),(R u63 Z2826 63)⟩,⟨⟨Z566,Z3945,Z566,Z566⟩,(R (R Z1314 u28 28) u58 58),Z2221,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z734,Z4032,Z734,Z734⟩,(R u96 Z1529 96),Z2372,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3460,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z778,Z4059,Z778,Z778⟩,(R u63 Z1571 63),(R u63 Z2394 63)⟩,⟨⟨Z293,Z3713,Z293,Z293⟩,Z959,(R u37 (R Z1888 u5 5) 37),Z2636⟩,⟨⟨Z501,Z3882,Z501,Z501⟩,(R u85 Z1157 85),(R u57 Z2074 57),(R u57 Z2924 57)⟩,⟨⟨(R Z644 u5 5),Z3972,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u92 Z1424 92),(R u37 Z2287 37),Z3200⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3517,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z810,Z4097,Z810,Z810⟩,(R u96 (R u92 Z1643 92) 96),(R Z2432 u127 127)⟩,⟨⟨Z383,Z3755,Z383,Z383⟩,(R u92 Z1023 92),(R u37 Z1912 37),(R u52 (R u36 Z2663 36) 52)⟩,⟨⟨Z520,Z3909,Z520,Z520⟩,Z1220,(R (R Z2143 u44 44) u58 58),(R u121 Z2941 121)⟩,⟨⟨Z672,Z3996,Z672,Z672⟩,(R u92 Z1440 92),Z2333,(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4128,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u36 Z1727 36),Z2474⟩,⟨⟨(R u65 Z437 65),Z3810,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1068 85),(R u37 Z1961 37),(R u120 Z2791 120)⟩,⟨⟨Z548,Z3931,Z548,Z548⟩,(R u121 Z1271 121),(R (R Z2194 u44 44) u59 59),(R u121 Z3028 121)⟩,⟨⟨Z705,Z4017,Z705,Z705⟩,Z1500,Z2356,Z3328⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3654,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z925,Z4151,Z925,Z925⟩,Z1809,(R u52 Z2553 52)⟩,⟨⟨Z473,Z3858,Z473,Z473⟩,(R u85 Z1110 85),(R u36 Z2016 36),(R u120 Z2842 120)⟩,⟨⟨(R Z587 u44 44),Z3951,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u92 Z1328 92),Z2253,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z749,Z4039,Z749,Z749⟩,Z1536,Z2376,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3437,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z763,Z4044,Z763,Z763⟩,(R u96 Z1541 96),Z2381⟩,⟨⟨Z184,Z3665,Z184,Z184⟩,⟨Z931,Z4159,Z931,Z931⟩,(R u52 (R u36 Z1821 36) 52),(R Z2588 u116 116)⟩,⟨⟨Z479,Z3864,Z479,Z479⟩,(R u21 Z1130 21),(R u120 Z2045 120),(R u120 Z2889 120)⟩,⟨⟨(R u92 Z597 92),Z3958,(R u92 Z597 92),(R u92 Z597 92)⟩,(R (R Z1364 u28 28) u59 59),Z2262,Z3158⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z788,Z4082,Z788,Z788⟩,(R u96 Z1582 96),(R u63 Z2401 63)⟩,⟨⟨Z331,Z3721,Z331,Z331⟩,Z980,(R u101 Z1895 101),(R Z2644 u116 116)⟩,⟨⟨Z506,Z3896,Z506,Z506⟩,(R u85 Z1170 85),(R u121 Z2096 121),(R u121 Z2930 121)⟩,⟨⟨Z651,Z3979,Z651,Z651⟩,(R u92 Z1429 92),(R u101 Z2307 101),Z3208⟩⟩,⟨⟨⟨Z88,Z3525,Z88,Z88⟩,⟨(R u96 Z815 96),Z4115,(R u96 Z815 96),(R u96 Z815 96)⟩,(R u37 (R u1 Z1666 1) 37),Z2450⟩,⟨⟨Z403,Z3761,Z403,Z403⟩,(R u21 Z1045 21),(R u101 Z1934 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z529,Z3918,Z529,Z529⟩,(R u96 Z1225 96),Z2165,(R u121 Z2973 121)⟩,⟨⟨Z684,Z4001,Z684,Z684⟩,(R u21 Z1455 21),Z2342,(R u120 (R u96 Z3308 96) 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3602,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z883,Z4135,Z883,Z883⟩,Z1757,Z2483⟩,⟨⟨(R u65 Z450 65),Z3821,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1081 21),(R u101 Z1986 101),Z2796⟩,⟨⟨Z556,Z3937,Z556,Z556⟩,Z1288,Z2201,Z3052⟩,⟨⟨Z721,Z4024,Z721,Z721⟩,Z1518,Z2365,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3446,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z771,Z4051,Z771,Z771⟩,Z1546,Z2386⟩,⟨⟨Z262,Z3697,Z262,Z262⟩,Z941,(R u36 Z1831 36),Z2592⟩,⟨⟨Z489,Z3874,Z489,Z489⟩,(R u21 Z1141 21),Z2052,(R u120 Z2901 120)⟩,⟨⟨Z613,Z3963,Z613,Z613⟩,(R u92 Z1372 92),(R Z2273 u100 100),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z798 u32 32),Z4086,(R Z798 u32 32),(R Z798 u32 32)⟩,Z1591,Z2412⟩,⟨⟨Z343,Z3737,Z343,Z343⟩,Z985,Z1905,(R u52 (R u36 Z2650 36) 52)⟩,⟨⟨Z512,Z3900,Z512,Z512⟩,(R u96 Z1213 96),(R u121 Z2109 121),(R u121 Z2934 121)⟩,⟨⟨Z660,Z3984,Z660,Z660⟩,(R u96 (R u92 Z1433 92) 96),(R u101 Z2317 101),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3564,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z819 96),Z4119,(R u96 Z819 96),(R u96 Z819 96)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2459 u64 64)⟩,⟨⟨(R u1 Z408 1),Z3765,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1053 21),(R u101 Z1939 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z534,Z3922,Z534,Z534⟩,Z1235,Z2169,(R u121 Z2977 121)⟩,⟨⟨Z693,Z4006,Z693,Z693⟩,(R u85 Z1475 85),Z2346,Z3318⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3611,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z900,Z4141,Z900,Z900⟩,(R Z1762 u100 100),Z2487⟩,⟨⟨Z462,Z3830,Z462,Z462⟩,(R u21 Z1086 21),(R u101 Z1996 101),Z2806⟩,⟨⟨Z562,Z3942,Z562,Z562⟩,(R (R Z1310 u28 28) u58 58),Z2218,(R u92 Z3097 92)⟩,⟨⟨Z727,Z4028,Z727,Z727⟩,(R Z1522 u32 32),Z2369,Z3408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3454,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z775,Z4056,Z775,Z775⟩,(R u63 Z1566 63),(R u63 Z2390 63)⟩,⟨⟨Z288,Z3708,Z288,Z288⟩,Z953,(R u37 Z1875 37),(R u52 Z2604 52)⟩,⟨⟨Z496,Z3879,Z496,Z496⟩,(R u21 Z1145 21),Z2064,(R u120 Z2909 120)⟩,⟨⟨Z622,Z3968,Z622,Z622⟩,(R u96 (R u92 Z1421 92) 96),(R u37 Z2278 37),Z3193⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z806 96),Z4090,(R u96 Z806 96),(R u96 Z806 96)⟩,(R u96 (R u92 Z1637 92) 96),Z2421⟩,⟨⟨(R Z352 u69 69),Z3747,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1010 u28 28),(R u37 Z1909 37),(R u52 (R u36 Z2657 36) 52)⟩,⟨⟨Z517,Z3905,Z517,Z517⟩,(R u120 (R u96 Z1217 96) 120),(R (R Z2140 u44 44) u58 58),(R u121 Z2938 121)⟩,⟨⟨(R Z669 u69 69),Z3991,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u96 (R u92 Z1437 92) 96),Z2329,(R u63 (R Z3237 u59 59) 63)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3570,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4125,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1712,Z2466⟩,⟨⟨(R u1 Z420 1),Z3774,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1064 85),Z1958,Z2771⟩,⟨⟨Z543,Z3927,Z543,Z543⟩,(R u57 Z1248 57),Z2188,(R u121 Z2981 121)⟩,⟨⟨Z698,Z4012,Z698,Z698⟩,(R u85 Z1490 85),Z2351,Z3323⟩⟩,⟨⟨⟨Z158,Z3651,Z158,Z158⟩,⟨Z920,Z4146,Z920,Z920⟩,(R u36 Z1774 36),Z2541⟩,⟨⟨Z470,Z3840,Z470,Z470⟩,(R u85 Z1107 85),(R u101 Z2000 101),(R Z2829 u56 56)⟩,⟨⟨Z567,Z3947,Z567,Z567⟩,(R u92 Z1316 92),Z2222,(R u57 Z3111 57)⟩,⟨⟨Z740,Z4034,Z740,Z740⟩,(R u96 Z1530 96),Z2373,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3463,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z779,Z4060,Z779,Z779⟩,(R u63 Z1572 63),Z2395⟩,⟨⟨(R Z296 u69 69),Z3715,(R Z296 u69 69),(R Z296 u69 69)⟩,Z969,(R u101 Z1889 101),Z2639⟩,⟨⟨Z502,Z3883,Z502,Z502⟩,(R u85 Z1166 85),(R u57 Z2076 57),(R u57 Z2925 57)⟩,⟨⟨Z645,Z3973,Z645,Z645⟩,(R u96 (R u92 Z1425 92) 96),(R u37 Z2291 37),Z3204⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3519,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z811 96),Z4098,(R u96 Z811 96),(R u96 Z811 96)⟩,(R u96 (R u92 Z1644 92) 96),Z2435⟩,⟨⟨Z386,Z3756,Z386,Z386⟩,(R u92 Z1026 92),(R u37 Z1913 37),(R u52 (R u36 Z2667 36) 52)⟩,⟨⟨Z521,Z3910,Z521,Z521⟩,(R u120 Z1221 120),Z2145,(R u121 Z2942 121)⟩,⟨⟨Z674,Z3997,Z674,Z674⟩,(R u92 Z1444 92),Z2335,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3577,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4130,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1729,Z2475⟩,⟨⟨(R u65 Z440 65),Z3816,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1069 85),(R u37 Z1969 37),(R u120 Z2792 120)⟩,⟨⟨Z550,Z3932,Z550,Z550⟩,(R u121 Z1274 121),(R (R Z2195 u44 44) u59 59),(R u121 Z3029 121)⟩,⟨⟨Z706,Z4018,Z706,Z706⟩,Z1506,Z2358,Z3331⟩⟩,⟨⟨⟨Z172,Z3656,Z172,Z172⟩,⟨Z927,Z4152,Z927,Z927⟩,Z1810,(R u52 Z2557 52)⟩,⟨⟨Z474,Z3859,Z474,Z474⟩,(R u85 Z1111 85),Z2020,Z2851⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3952,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1339,Z2255,(R u121 Z3137 121)⟩,⟨⟨Z750,Z4040,Z750,Z750⟩,(R u96 Z1537 96),Z2377,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3439,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z764,Z4045,Z764,Z764⟩,(R u96 Z1542 96),Z2382⟩,⟨⟨(R Z189 u100 100),Z3666,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z932,Z4165,Z932,Z932⟩,(R u36 Z1822 36),(R Z2589 u116 116)⟩,⟨⟨Z480,Z3866,Z480,Z480⟩,(R u21 Z1131 21),Z2046,(R u120 Z2893 120)⟩,⟨⟨(R u92 Z601 92),Z3959,(R u92 Z601 92),(R u92 Z601 92)⟩,(R (R Z1365 u28 28) u59 59),Z2265,Z3166⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z790,Z4083,Z790,Z790⟩,(R u96 Z1584 96),(R u63 Z2402 63)⟩,⟨⟨Z332,Z3722,Z332,Z332⟩,Z981,(R u101 Z1896 101),(R Z2645 u116 116)⟩,⟨⟨Z508,Z3897,Z508,Z508⟩,(R u85 Z1171 85),(R u121 Z2100 121),(R u121 Z2931 121)⟩,⟨⟨Z654,Z3981,Z654,Z654⟩,(R u92 Z1430 92),(R u101 Z2310 101),Z3209⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3539,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z816,Z4116,Z816,Z816⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z404,Z3762,Z404,Z404⟩,(R u21 Z1046 21),(R u101 Z1936 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z530,Z3919,Z530,Z530⟩,(R u120 (R u96 Z1226 96) 120),Z2166,(R u121 Z2974 121)⟩,⟨⟨Z687,Z4002,Z687,Z687⟩,(R u21 Z1458 21),Z2343,(R u96 Z3309 96)⟩⟩,⟨⟨⟨Z139,Z3603,Z139,Z139⟩,⟨Z894,Z4136,Z894,Z894⟩,Z1758,Z2484⟩,⟨⟨Z455,Z3823,Z455,Z455⟩,(R u21 Z1083 21),(R u101 Z1987 101),Z2797⟩,⟨⟨Z557,Z3938,Z557,Z557⟩,Z1294,Z2205,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z722,Z4025,Z722,Z722⟩,Z1519,Z2366,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3447,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z772,Z4052,Z772,Z772⟩,Z1551,Z2387⟩,⟨⟨(R Z270 u5 5),Z3701,(R Z270 u5 5),(R Z270 u5 5)⟩,Z944,(R u52 (R u36 Z1837 36) 52),(R Z2593 u116 116)⟩,⟨⟨Z491,Z3875,Z491,Z491⟩,(R u21 Z1142 21),(R u120 Z2053 120),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z618,Z3964,Z618,Z618⟩,(R u92 Z1373 92),(R Z2274 u100 100),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z801 u32 32),Z4087,(R Z801 u32 32),(R Z801 u32 32)⟩,Z1596,Z2413⟩,⟨⟨Z344,Z3739,Z344,Z344⟩,Z988,(R u37 Z1906 37),(R u52 Z2651 52)⟩,⟨⟨Z513,Z3901,Z513,Z513⟩,Z1214,Z2112,(R u121 Z2935 121)⟩,⟨⟨(R Z665 u69 69),Z3985,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u92 Z1434 92),(R u101 Z2320 101),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3566,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z822 96),Z4121,(R u96 Z822 96),(R u96 Z822 96)⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u1 Z411 1),Z3767,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1940 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z538,Z3923,Z538,Z538⟩,(R u57 Z1239 57),Z2170,(R u121 Z2978 121)⟩,⟨⟨Z694,Z4007,Z694,Z694⟩,(R u85 Z1481 85),Z2347,Z3319⟩⟩,⟨⟨⟨Z155,Z3612,Z155,Z155⟩,⟨Z901,Z4142,Z901,Z901⟩,Z1765,Z2488⟩,⟨⟨Z463,Z3833,Z463,Z463⟩,(R u85 Z1103 85),(R u101 Z1997 101),(R u63 Z2823 63)⟩,⟨⟨Z564,Z3943,Z564,Z564⟩,(R (R Z1311 u28 28) u58 58),Z2219,(R Z3099 u116 116)⟩,⟨⟨Z730,Z4029,Z730,Z730⟩,(R Z1524 u32 32),Z2370,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z776,Z4057,Z776,Z776⟩,(R u63 Z1569 63),Z2391⟩,⟨⟨Z290,Z3710,Z290,Z290⟩,Z954,(R u37 Z1879 37),Z2607⟩,⟨⟨Z498,Z3880,Z498,Z498⟩,Z1154,(R u57 Z2067 57),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R Z642 u5 5),Z3970,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u92 Z1422 92),(R u37 Z2281 37),Z3197⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3512,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z807,Z4092,Z807,Z807⟩,(R u96 (R u92 Z1638 92) 96),Z2426⟩,⟨⟨Z353,Z3749,Z353,Z353⟩,(R u92 Z1017 92),(R u37 Z1910 37),(R u52 (R u36 Z2661 36) 52)⟩,⟨⟨Z518,Z3907,Z518,Z518⟩,(R u120 Z1218 120),(R (R Z2141 u44 44) u58 58),(R u121 Z2939 121)⟩,⟨⟨(R Z670 u69 69),Z3992,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u96 (R u92 Z1438 92) 96),Z2330,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4126,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u36 Z1723 36),Z2468⟩,⟨⟨Z429,Z3776,Z429,Z429⟩,(R u85 Z1065 85),(R u37 Z1959 37),(R Z2776 u56 56)⟩,⟨⟨Z545,Z3929,Z545,Z545⟩,(R u57 Z1251 57),(R (R Z2191 u44 44) u59 59),(R u121 Z2982 121)⟩,⟨⟨Z700,Z4013,Z700,Z700⟩,(R u85 Z1493 85),Z2353,Z3325⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3652,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z922,Z4148,Z922,Z922⟩,Z1791,Z2547⟩,⟨⟨Z471,Z3841,Z471,Z471⟩,(R u85 Z1108 85),Z2009,(R u120 Z2838 120)⟩,⟨⟨Z570,Z3948,Z570,Z570⟩,Z1319,Z2250,(R u57 Z3112 57)⟩,⟨⟨Z743,Z4036,Z743,Z743⟩,Z1532,Z2374,Z3425⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3465,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z781,Z4062,Z781,Z781⟩,(R u63 Z1573 63),(R u63 Z2398 63)⟩,⟨⟨(R Z298 u69 69),Z3716,(R Z298 u69 69),(R Z298 u69 69)⟩,Z971,(R u101 Z1890 101),(R Z2641 u116 116)⟩,⟨⟨Z503,Z3885,Z503,Z503⟩,(R u85 Z1167 85),(R u57 Z2080 57),(R u57 Z2927 57)⟩,⟨⟨Z647,Z3974,Z647,Z647⟩,(R u96 (R u92 Z1426 92) 96),(R u37 Z2296 37),Z3205⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3521,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z812,Z4099,Z812,Z812⟩,(R u96 (R u92 Z1645 92) 96),Z2437⟩,⟨⟨Z389,Z3758,Z389,Z389⟩,(R u92 Z1029 92),(R u37 Z1915 37),Z2700⟩,⟨⟨Z522,Z3911,Z522,Z522⟩,(R u96 Z1222 96),Z2154,(R u121 Z2943 121)⟩,⟨⟨Z677,Z3998,Z677,Z677⟩,Z1447,Z2339,(R u120 (R u96 Z3305 96) 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3578,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4131,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1732,Z2476⟩,⟨⟨(R u65 Z443 65),Z3817,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1073 85),(R u37 Z1970 37),(R u120 Z2793 120)⟩,⟨⟨Z551,Z3933,Z551,Z551⟩,(R u121 Z1277 121),(R Z2196 u59 59),(R u121 Z3039 121)⟩,⟨⟨Z718,Z4020,Z718,Z718⟩,Z1507,Z2359,Z3333⟩⟩,⟨⟨⟨Z173,Z3658,Z173,Z173⟩,⟨Z928,Z4156,Z928,Z928⟩,Z1811,Z2560⟩,⟨⟨Z475,Z3860,Z475,Z475⟩,(R u85 Z1112 85),(R u36 Z2022 36),(R Z2858 u127 127)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3953,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1341,Z2256,(R u121 Z3138 121)⟩,⟨⟨Z751,Z4041,Z751,Z751⟩,(R u96 Z1538 96),Z2378,Z3433⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
