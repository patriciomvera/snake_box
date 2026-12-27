import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2712966 : Store4 := (node (node (node (node (node (lf 57349) (lf 1384489) (lf 1679437) (lf 9445881521099734106334)) (node (lf 96217938927759) (lf 106114751783057) (lf 1761433) (lf 3326251)) (node (lf 118208171532423) (lf 136902151184553) (lf 8265145767599913156766) (lf 3539325)) (node (lf 35736342749209) (lf 34638307647519) (lf 663601) (lf 105565330604086))) (node (node (lf 10000343173) (lf 1433773) (lf 7449747535) (lf 1157564759124410592)) (node (lf 10403094675) (lf 12148170899) (lf 53332555816989) (lf 3375425)) (node (lf 6789122479188201341064) (lf 16845856923) (lf 1876069) (lf 136349106503696)) (node (lf 88521357598865) (lf 105015911309471) (lf 17114800375) (lf 1753174))) (node (node (lf 9597689991) (lf 15906218149) (lf 53331750395921) (lf 3547567)) (node (lf 99516071190675) (lf 828761849185206420) (lf 16980353181) (lf 3162451)) (node (lf 86322065875085) (lf 68723570810909) (lf 1108016365720617126) (lf 1277980)) (node (lf 55528894341157) (lf 1441187618913386528) (lf 8389615675) (lf 139653010145376))) (node (node (lf 92918464454791) (lf 11745419407) (lf 1810629) (lf 3391773)) (node (lf 30238650343447) (lf 9076626847213796245654) (lf 69825364418639) (lf 3342691)) (node (lf 88521357582479) (lf 139100905906333) (lf 139104127393965) (lf 126454441230366)) (node (lf 56628540153895) (lf 15369543813) (lf 141304224653533) (lf 56628540153895)))) (node (node (node (lf 1106053) (lf 101716168335525) (lf 100344827939109294114897932) (lf 9445881518900173848766)) (node (lf 927837191354310790) (lf 106114751733905) (lf 16711950489) (lf 3506485)) (node (lf 7896026205551422750854) (lf 9150418326558640242840) (lf 1585320401457348688) (lf 3441023)) (node (lf 35736342732825) (lf 96111964126363120197550110) (lf 1666398938913718322) (lf 125356540198966))) (node (node (lf 13221601413) (lf 1417261) (lf 14966989007) (lf 3162371)) (node (lf 12013756563) (lf 837769598330101906) (lf 12839366271999406604316) (lf 3522881)) (node (lf 10404369013426501148690) (lf 35738222026781) (lf 125909249589412) (lf 100065759117336)) (node (lf 123708011454623) (lf 140200551833775) (lf 17114783959) (lf 2031736))) (node (node (lf 10134610055) (lf 1433647) (lf 123159329751244) (lf 3178773)) (node (lf 86321931657349) (lf 1396149973036711974) (lf 53332690034775) (lf 3490135)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 843817) (lf 126454307012636)) (node (lf 125905692598437) (lf 141300197744801) (lf 16980599003) (lf 138555109113976))) (node (node (lf 92919001325701) (lf 8781505959783715618958) (lf 1761367) (lf 3522847)) (node (lf 47832447000599) (lf 136901614297269) (lf 123710025195679) (lf 3375481)) (node (lf 87421577519247) (lf 1564735) (lf 8523735143) (lf 100066832859176)) (node (lf 10847144907794660253702) (lf 56630687883271) (lf 1153060609606779068) (lf 10847144907794660253702)))) (node (node (node (lf 1089541) (lf 828759099802173604) (lf 15906480325) (lf 141304359002305)) (node (lf 6493974569610265067656) (lf 1466419) (lf 6376087635) (lf 3424567)) (node (lf 18143619751945) (lf 8254873627) (lf 17248821471) (lf 86871082516496)) (node (lf 35736342700049) (lf 106115691405471) (lf 2023603) (lf 1572928))) (node (node (lf 1105927) (lf 4094009381) (lf 16040714439) (lf 3252619)) (node (lf 29138736029715) (lf 1387141674136125460) (lf 14832853149) (lf 3293511)) (node (lf 102814874558611) (lf 35738221977645) (lf 61029808136231) (lf 123155503644696)) (node (lf 123705863938193) (lf 9371810785588751483038) (lf 16577650871) (lf 125358687682646))) (node (node (lf 13356032135) (lf 4228243495) (lf 5839151123) (lf 3211543)) (node (lf 10537312389) (lf 101717107957927) (lf 69825498701911) (lf 3293533)) (node (lf 8117414157133615890572) (lf 106115557138589) (lf 1941613) (lf 92369580261406)) (node (lf 125906229502117) (lf 9445602264933595545776) (lf 1144052860663316666) (lf 125906229502117))) (node (node (lf 95117487743109) (lf 4362477615) (lf 1540282755446259734) (lf 3211559)) (node (lf 84022336846697872777953286) (lf 101717107875993) (lf 140202699612375) (lf 3506553)) (node (lf 7010483411371519295630) (lf 35738356211759) (lf 140203773452463) (lf 105565196386356)) (node (lf 100616656707719) (lf 127008023044231) (lf 1720444884832075870) (lf 100616656707719)))) (node (node (node (lf 4630585349) (lf 828759099802157192) (lf 8707854109071898083468) (lf 141304224751841)) (node (lf 7674638256168252850312) (lf 3959873587) (lf 16846119067) (lf 3211583)) (node (lf 1261025489527668744) (lf 16845873339) (lf 9445746397716005126304) (lf 105562780467216)) (node (lf 88521357631641) (lf 140200686117047) (lf 1859795) (lf 126456722931776))) (node (node (lf 1543626759) (lf 12685025453) (lf 16040714383) (lf 3350935)) (node (lf 29138736029701) (lf 103915996995749) (lf 15101304989) (lf 3260747)) (node (lf 1286173) (lf 68723839311917) (lf 1108016365720846534) (lf 92369446043676)) (node (lf 1351717) (lf 35738356260897) (lf 140754200477880) (lf 125359358771296))) (node (node (lf 22541666164743) (lf 12819243183) (lf 1728659) (lf 3490073)) (node (lf 1237015) (lf 105015642841255) (lf 69825498701855) (lf 3490145)) (node (lf 86441664234464075638292494) (lf 139101174472861) (lf 68726792429645) (lf 1294366)) (node (lf 1026919682631049348) (lf 9445602263833815416992) (lf 1711436586065559612) (lf 1026919682631049348))) (node (node (lf 112711552966797) (lf 4362477609) (lf 122609976533143) (lf 3195179)) (node (lf 118209782161559) (lf 136902151184565) (lf 122609976598687) (lf 3375485)) (node (lf 1318945) (lf 69823350956079) (lf 7449976913) (lf 125356405981236)) (node (lf 127005338427527) (lf 1695949) (lf 141304358985919) (lf 127005338427527))))) (node (node (node (node (lf 155653) (lf 22542605918217) (lf 6241787981) (lf 9445881521099734106302)) (node (lf 96217938911367) (lf 106114751766697) (lf 2040033) (lf 3375413)) (node (lf 118209782210711) (lf 136901614182553) (lf 1843297) (lf 3359103)) (node (lf 53328528793625) (lf 69823216672815) (lf 1007699) (lf 1490998))) (node (node (lf 11074084997) (lf 1532077) (lf 6375989319) (lf 1157564759124213952)) (node (lf 12013707411) (lf 12550856883) (lf 68725987057741) (lf 3408193)) (node (lf 1269787) (lf 9224227824150620029082) (lf 130307497435301) (lf 85772107743256)) (node (lf 106113677910169) (lf 140200551866551) (lf 16712130791) (lf 1835104))) (node (node (lf 10134560903) (lf 15906349229) (lf 6510223377) (lf 3383707)) (node (lf 99516339626131) (lf 846776247694688404) (lf 139103053652125) (lf 3227987)) (node (lf 103914386186389) (lf 106115557187765) (lf 9076870067985174806694) (lf 117658213859356)) (node (lf 10773348923201055662084) (lf 106115691389105) (lf 8523833435) (lf 136354743648356))) (node (node (lf 92919001325703) (lf 16040452263) (lf 1810581) (lf 3490077)) (node (lf 47830836387863) (lf 9076653869361651826838) (lf 52232641437727) (lf 3285391)) (node (lf 105014166282391) (lf 7084401006900703232156) (lf 130307430383788) (lf 136350046027806)) (node (lf 30239724199943) (lf 125358017388676) (lf 141304224653501) (lf 30239724199943)))) (node (node (node (lf 1204357) (lf 101716705222823) (lf 14027432133) (lf 9408965512754617893054)) (node (lf 44533509398537) (lf 864788446912544936) (lf 136354475983000) (lf 3522869)) (node (lf 1253401) (lf 9150449853405299277976) (lf 1585320401457348640) (lf 3506559)) (node (lf 53328528777241) (lf 96114251527134608856825886) (lf 2056439) (lf 126456051843126))) (node (node (lf 11074183301) (lf 3288703013) (lf 16040730831) (lf 3187075)) (node (lf 7748434236364146507923) (lf 1482805) (lf 12839492374438441861148) (lf 3547567)) (node (lf 87421711769747) (lf 68723839311931) (lf 1062975421309026468) (lf 105563317338136)) (node (lf 88521223381137) (lf 140200551833759) (lf 17114783927) (lf 2064508))) (node (node (lf 11208351879) (lf 3288719399) (lf 114912791199888) (lf 3227925)) (node (lf 10537345173) (lf 1396149973036711958) (lf 69825498701915) (lf 3539287)) (node (lf 8117414157133615939732) (lf 139100906021045) (lf 991333) (lf 136349911810076)) (node (lf 99517145063557) (lf 141300197728417) (lf 16980598971) (lf 139654620758136))) (node (node (lf 92919001391241) (lf 1450033) (lf 1540282755446358086) (lf 3178789)) (node (lf 47832446984211) (lf 106115288719529) (lf 140202833862871) (lf 3408249)) (node (lf 105014032031895) (lf 35738356244535) (lf 8523735119) (lf 105564391079976)) (node (lf 100617059377319) (lf 1468229558850871302) (lf 1139548160517701820) (lf 100617059377319)))) (node (node (node (lf 872488965) (lf 792726454291169416) (lf 13758931085) (lf 141304358969569)) (node (lf 7674566190327676371080) (lf 3691421747) (lf 8255135771) (lf 3506487)) (node (lf 1261025489527685140) (lf 94905178124558541550665754) (lf 15101321377) (lf 92368640737296)) (node (lf 53328528744465) (lf 140200686117051) (lf 2056419) (lf 117660629778496))) (node (node (lf 1543577607) (lf 7315234853) (lf 13893165199) (lf 3260675)) (node (lf 29139004465171) (lf 1387137825643986964) (lf 139103053766813) (lf 3342663)) (node (lf 120409073901723) (lf 35738221977629) (lf 131407143526599) (lf 125354526933016)) (node (lf 123708011454621) (lf 9371806279240076607646) (lf 2039929) (lf 126458199326806))) (node (node (lf 7305658333200028598407) (lf 7449468967) (lf 1522266157846519826) (lf 3375385)) (node (lf 12147990677) (lf 105015777091751) (lf 53332690001951) (lf 3318163)) (node (lf 1302559) (lf 139101174472885) (lf 8389501029) (lf 98966650126366)) (node (lf 125905692565637) (lf 9445602264933595545760) (lf 2072701) (lf 125905692565637))) (node (node (lf 95118293082253) (lf 35737416605737) (lf 14967038151) (lf 3227943)) (node (lf 100615582834835) (lf 136901614297257) (lf 122610245099679) (lf 3539321)) (node (lf 8191210140627843104918) (lf 35738356211743) (lf 131407143362735) (lf 1474612)) (node (lf 127005875314855) (lf 117661570228358) (lf 1720444884832075838) (lf 127005875314855)))) (node (node (node (lf 2483134469) (lf 385069) (lf 1695823) (lf 141304224751809)) (node (lf 7674638256168252833928) (lf 3691405331) (lf 9224371956933029675162) (lf 3244351)) (node (lf 10805780631) (lf 12819325107) (lf 194620404039779) (lf 1179664)) (node (lf 88521357631633) (lf 106115691307167) (lf 1859763) (lf 136352327729216))) (node (node (lf 4764852231) (lf 15906250925) (lf 1712209) (lf 3416479)) (node (lf 29139004465157) (lf 103916265447573) (lf 139103322218653) (lf 3293515)) (node (lf 51129237069845) (lf 68723839311901) (lf 1108016365720846502) (lf 98966515908636)) (node (lf 29140078370853) (lf 1441187619047702576) (lf 2056315) (lf 126458870415456))) (node (node (lf 22541666164741) (lf 11879702671) (lf 14698602707) (lf 3522841)) (node (lf 30238247673875) (lf 7010591510958326464662) (lf 69825364451415) (lf 3514795)) (node (lf 86441664369572614550798358) (lf 103915996946589) (lf 139104127590605) (lf 117658348077086)) (node (lf 1368103) (lf 15369609413) (lf 1711436585126035516) (lf 1368103))) (node (node (lf 918828891648401540) (lf 4362477585) (lf 9076798001593970114710) (lf 3244331)) (node (lf 100615985488019) (lf 101716973658265) (lf 140202699579551) (lf 3391869)) (node (lf 18144022470681) (lf 69823350956063) (lf 7449976881) (lf 126455917625396)) (node (lf 127005875298439) (lf 1794253) (lf 141304358887647) (lf 127005875298439))))) (node (node (node (node (lf 155655) (lf 2751782921) (lf 7315529805) (lf 9445881521099733975230)) (node (lf 113811198828687) (lf 97318390276241) (lf 1843353) (lf 3391797)) (node (lf 118209782145159) (lf 7084382990303170461848) (lf 53332690051105) (lf 3383707)) (node (lf 53330676293663) (lf 69823216672799) (lf 1007667) (lf 117659958689846))) (node (node (lf 13221568645) (lf 1532079) (lf 7449731143) (lf 1157564758855778496)) (node (lf 14161191059) (lf 12282388627) (lf 53332555702301) (lf 3440961)) (node (lf 10404368998033204142098) (lf 1548349) (lf 129757741859012) (lf 86871619387416)) (node (lf 106113677910161) (lf 140200551866527) (lf 16712130743) (lf 1867876))) (node (node (lf 11208302727) (lf 15906218125) (lf 123709085573265) (lf 3178761)) (node (lf 10537312403) (lf 846777897163456660) (lf 9298167940976811278492) (lf 3359063)) (node (lf 103914386137229) (lf 106115557187741) (lf 843877) (lf 123155772080156)) (node (lf 99517413531813) (lf 106115691323553) (lf 8523833403) (lf 138553901154406))) (node (node (lf 84122371432581) (lf 16040583343) (lf 1613973) (lf 3522845)) (node (lf 30238247673863) (lf 9076653868811560468630) (lf 69825364418591) (lf 3391859)) (node (lf 122606352326807) (lf 9298023808194401697964) (lf 138554371571884) (lf 138549069316126)) (node (lf 56628540203047) (lf 1630279) (lf 1153060609606910172) (lf 56628540203047)))) (node (node (node (lf 1204359) (lf 101716168335497) (lf 15906513101) (lf 141304359002361)) (node (lf 97316510998665) (lf 797232803100295312) (lf 6376104027) (lf 3359031)) (node (lf 18143619768341) (lf 4228358203) (lf 1585320401457250336) (lf 3539327)) (node (lf 53328528777233) (lf 96114251522628260181950494) (lf 2023651) (lf 136351656640566))) (node (node (lf 13221798021) (lf 4094042157) (lf 14027448463) (lf 3195139)) (node (lf 1220629) (lf 33538661834773) (lf 12839492372788972978204) (lf 3227975)) (node (lf 102815008792731) (lf 33539064504349) (lf 129757741613220) (lf 1245208)) (node (lf 106113677893785) (lf 140200551768223) (lf 16577781975) (lf 2080894))) (node (node (lf 11208417415) (lf 4228259887) (lf 1728595) (lf 3277077)) (node (lf 12147957909) (lf 1396146124410372118) (lf 53332690034719) (lf 3178845)) (node (lf 8117414157133615939724) (lf 139100906021021) (lf 827433) (lf 138548935098396)) (node (lf 125906229469349) (lf 141300197695665) (lf 17114816731) (lf 139654889193596))) (node (node (lf 684626317392527492) (lf 35737416622121) (lf 1540282755446358038) (lf 3227941)) (node (lf 47832447049751) (lf 106115288719513) (lf 123710025097375) (lf 3424633)) (node (lf 122606218076311) (lf 35738356244511) (lf 8523735087) (lf 1376296)) (node (lf 96218610196615) (lf 127008023109831) (lf 1153060608667254972) (lf 96218610196615)))) (node (node (node (lf 1409359877) (lf 828755251310133384) (lf 15906611405) (lf 141304358969537)) (node (lf 7674638247921714299016) (lf 3959857203) (lf 14967087323) (lf 3522871)) (node (lf 1261021641035644936) (lf 12819341499) (lf 15101206689) (lf 98965710602256)) (node (lf 53330676293657) (lf 106115691372719) (lf 2056403) (lf 123158187999296))) (node (node (lf 2617319431) (lf 7315365933) (lf 16040845519) (lf 3293443)) (node (lf 15944596496389) (lf 11363464594523139899412) (lf 15101305037) (lf 3162443)) (node (lf 981886983818403986) (lf 68723839311925) (lf 127008828350631) (lf 126454038577176)) (node (lf 123708011454609) (lf 1581121) (lf 3080313) (lf 138552827412566))) (node (node (lf 1122313) (lf 7449600047) (lf 1761491) (lf 3408153)) (node (lf 12147925125) (lf 105015777091735) (lf 69825498701903) (lf 3375457)) (node (lf 52231030448159) (lf 106115557073053) (lf 8389501005) (lf 100066161770526)) (node (lf 125906229436549) (lf 9445602264933595480224) (lf 1711436586065690716) (lf 125906229436549))) (node (node (lf 112710479126669) (lf 35737416605713) (lf 14967038103) (lf 3309863)) (node (lf 100615985504407) (lf 136901614297241) (lf 140202699612319) (lf 3187075)) (node (lf 8191210140627843104910) (lf 69823350956087) (lf 131407076245678) (lf 117659824472116)) (node (lf 127004935774343) (lf 745551) (lf 1720444884831944766) (lf 127004935774343)))) (node (node (node (lf 2483200005) (lf 483373) (lf 5436465223) (lf 141304224555201)) (node (lf 1543675923) (lf 12282405043) (lf 1810525) (lf 3277119)) (node (lf 10268893321) (lf 16845889723) (lf 15504023779) (lf 117657408552976)) (node (lf 106113677910173) (lf 140200686117039) (lf 1728691) (lf 138551351017536))) (node (node (lf 2617434119) (lf 12684992677) (lf 6510223439) (lf 3449251)) (node (lf 10182728842672787832836) (lf 846777897163571364) (lf 16980353229) (lf 3342667)) (node (lf 85837127663781805736280084) (lf 33538661785629) (lf 1071983720075411622) (lf 100066027552796)) (node (lf 29139809902597) (lf 1441187619047702560) (lf 8523849851) (lf 136354475212896))) (node (node (lf 22541666230281) (lf 16040468655) (lf 1728709) (lf 3244315)) (node (lf 47830433718291) (lf 9076653869361651925158) (lf 52232909938719) (lf 3539297)) (node (lf 86441664369572614550798350) (lf 139100905971885) (lf 139104127590573) (lf 123155906297886)) (node (lf 30239724216359) (lf 13758931077) (lf 141304224768221) (lf 30239724216359))) (node (node (lf 918828892453707908) (lf 106114751783081) (lf 1843415) (lf 3260715)) (node (lf 118209782145171) (lf 136901614280873) (lf 140202699514015) (lf 3416479)) (node (lf 53328528793629) (lf 69823216705591) (lf 7449747505) (lf 136351522422836)) (node (lf 819750800968704134) (lf 1794255) (lf 141304358887615) (lf 819750800968704134))))) (node (node (node (node (lf 141838207991812) (lf 26940786647049) (lf 7315628109) (lf 9445881521099197104318)) (node (lf 927837190414786694) (lf 106114751766673) (lf 2039961) (lf 3424565)) (node (lf 7895918115861830975622) (lf 9150449853405433594008) (lf 53332555735073) (lf 3408255)) (node (lf 18143888220177) (lf 69823216607263) (lf 679987) (lf 123157516910646))) (node (node (lf 11074117765) (lf 12483674284) (lf 14027448519) (lf 1157563659344150720)) (node (lf 10403111059) (lf 12550824083) (lf 68725987057693) (lf 3506497)) (node (lf 10404369013426366930962) (lf 35738222026805) (lf 129757741858980) (lf 92369177608216)) (node (lf 123705863954577) (lf 105015642808479) (lf 17114783975) (lf 1884262))) (node (node (lf 13355786375) (lf 8707709976289488437388) (lf 123709085556881) (lf 3211529)) (node (lf 12147925139) (lf 1499191) (lf 1826911) (lf 3424599)) (node (lf 6936696433977169445004) (lf 139101174472891) (lf 991335) (lf 125354795368476)) (node (lf 95119098552453) (lf 141300197744817) (lf 17114833147) (lf 139653412798566))) (node (node (lf 92918464454789) (lf 16040452239) (lf 120960373522580) (lf 3359007)) (node (lf 47830433718279) (lf 101717107974313) (lf 69825364353055) (lf 3252619)) (node (lf 122606352326799) (lf 9298023808194401632412) (lf 1957999) (lf 139648580960286)) (node (lf 56628540137479) (lf 56630687948871) (lf 1153060609606910140) (lf 56628540137479)))) (node (node (node (lf 9798992004) (lf 6789194545579406164104) (lf 14832738501) (lf 141304359002337)) (node (lf 97317584773257) (lf 864788446912544912) (lf 6241869907) (lf 3408183)) (node (lf 13745439023113) (lf 4228341787) (lf 1585320401323032608) (lf 85771570872336)) (node (lf 53330676293661) (lf 106115691405495) (lf 2023635) (lf 139650191573046))) (node (node (lf 7231862348606289805445) (lf 7315267629) (lf 14966972615) (lf 3227907)) (node (lf 15944596496403) (lf 1387141674136125476) (lf 16980353243) (lf 3260743)) (node (lf 120407194837147) (lf 68723570860085) (lf 1892455) (lf 117657945423896)) (node (lf 106113677893777) (lf 7084410014100092207262) (lf 16577781943) (lf 123159664394326))) (node (node (lf 13355901063) (lf 7449485359) (lf 6107619411) (lf 3293461)) (node (lf 99516339626117) (lf 1396149973036613654) (lf 53332690001999) (lf 3277149)) (node (lf 8117414155484147122316) (lf 106115557138605) (lf 991273) (lf 139648446742556)) (node (lf 125905424130181) (lf 7121298999747529801888) (lf 17114816699) (lf 125905424130181))) (node (node (lf 86321394720901) (lf 35737416622097) (lf 1540278906820018198) (lf 3309861)) (node (lf 47832446984199) (lf 136902151184567) (lf 140202833862815) (lf 3449251)) (node (lf 122608365592731) (lf 69823350956091) (lf 140203773452495) (lf 123156577386536)) (node (lf 127005338443943) (lf 127007486173319) (lf 2089087) (lf 127005338443943)))) (node (node (node (lf 2483101701) (lf 828759099802173576) (lf 15906480269) (lf 141304358772929)) (node (lf 7674638256168252850316) (lf 3557187603) (lf 14967070875) (lf 3522875)) (node (lf 1261025489527685128) (lf 12685107355) (lf 17248821409) (lf 100065222246416)) (node (lf 53330676293649) (lf 106115691372703) (lf 2056371) (lf 125357211287616))) (node (node (lf 4764803079) (lf 11879686309) (lf 14966972559) (lf 3326211)) (node (lf 29139004497941) (lf 1387141674136010772) (lf 16980386013) (lf 3244363)) (node (lf 981886983952621714) (lf 35738221912093) (lf 131407143297191) (lf 86871887822876)) (node (lf 8265006124671624773784) (lf 35738356260913) (lf 17249018041) (lf 139652339056726))) (node (node (lf 13745036271623) (lf 11879702695) (lf 1794259) (lf 3424537)) (node (lf 6641530511650192507012) (lf 101717107859607) (lf 53332689936415) (lf 3408225)) (node (lf 34636696870935) (lf 139101174472877) (lf 8389500973) (lf 105563719991326)) (node (lf 810742502202318980) (lf 9445602264933327044768) (lf 1711436586065690684) (lf 810742502202318980))) (node (node (lf 95118293049477) (lf 4362477613) (lf 14430036119) (lf 3162411)) (node (lf 100615582834823) (lf 106115288703145) (lf 140202699579599) (lf 3219847)) (node (lf 8191210140627843072142) (lf 35738356146207) (lf 139654017433774) (lf 123157382692916)) (node (lf 127005875364007) (lf 181425459019852) (lf 1720444884026638398) (lf 127005875364007)))) (node (node (node (lf 9463472261) (lf 163831125229612) (lf 6376005711) (lf 141303956119745)) (node (lf 10134659219) (lf 12550840499) (lf 68725987057755) (lf 3309887)) (node (lf 10805780617) (lf 12550824091) (lf 15436906723) (lf 123154966773776)) (node (lf 123705863954589) (lf 140200686117023) (lf 1126035161941164210) (lf 139650862661696))) (node (node (lf 4765048839) (lf 11611185293) (lf 6510223437) (lf 3514795)) (node (lf 10182836931262867980292) (lf 846777897163571348) (lf 14832738461) (lf 3490125)) (node (lf 85837127663781805736230924) (lf 68723570810925) (lf 1108012517094375590) (lf 105563585773596)) (node (lf 55528894308389) (lf 1441187619047604256) (lf 8389615707) (lf 138553498501216))) (node (node (lf 9740061023700435124228) (lf 12819226791) (lf 14161584277) (lf 3277083)) (node (lf 17044108140551) (lf 9076653869361651925142) (lf 69825364451359) (lf 3162467)) (node (lf 88521357615255) (lf 139100905971869) (lf 130307497500845) (lf 125354929586206)) (node (lf 30239321546759) (lf 125907840311429) (lf 139105067180221) (lf 30239321546759))) (node (node (lf 87420906365063) (lf 97318524493969) (lf 2040023) (lf 3309867)) (node (lf 100615985488007) (lf 106115288604825) (lf 9371954918371161194702) (lf 3441021)) (node (lf 18144022437905) (lf 69823216705567) (lf 893009) (lf 139650057355316)) (node (lf 1035927981531652230) (lf 14631420108) (lf 140204578824383) (lf 1035927981531652230))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3e1f384cf08d5 0x1d2a3e8c5470f15 0xc9419985eb0982 0xb6c2c882e28fa7) (w 0xb8e22b850085b7 0xb123eac29d05bd 0x17d2067c0cf0396 0x1f661c287d78b7a)) (q (w 0x1f6e11e823f028d 0xe4e1c9839d044d 0x11c23eec5830be9 0x1f7e32986430d8a) (w 0x1f8e26987e1822e 0x11c23f2c41300f5 0x1c1436247e789a6 0x1fae382868c8fd3))) (q (q (w 0x44c16587ed8ca6 0x1bf437d47ef8526 0x17543f9c6d70fe3 0x16c00347f58a16) (w 0x77416447f780b2 0x19ec0e1821f0706 0x18bc31586310cd6 0x14ea0eec0070c52)) (q (w 0x1fee2c887f98b36 0x158a3fec5690be5 0x104416181cd038a 0x194a3ffc59d08be) (w 0xb2a400c46d0fd2 0x1a4c401c5f50b0a 0x1b2431e863f0e12 0x13a41ff48058d8e)))) (q (q (q (w 0x161c236480789da 0x202e14982ca9013 0x171c2f2480d81da 0x20463828702901f) (w 0x13942ec85f50df2 0x2dc15848138b7a 0x205e2c38333102b 0x206615282a30269)) (q (w 0x203a3f3c0e30fcd 0x18643ca481b8c1a 0x187c3ce46198c36 0x89a30cc6190f7e) (w 0x1ea21cdc3910736 0x2076396861f890e 0x1b5c330c6fd0cc1 0x1c0c38286e8903f))) (q (q (w 0x18442f448218b6a 0x1bf435148238b8e 0x1854306879c904b 0x1f3430d879e8f3b) (w 0x171c2f4479d8f3a 0x209e1a988228f9b 0x1c0c414c7050da9 0x1e8a416c50d1057)) (q (w 0x1bbc343482f890a 0x1f2c308879a8d0f 0x1a0a3cec79d0f92 0xeac16d47c98fd6) (w 0x16ac1d582de9063 0x1dac17887809067 0xbb417f87688ed7 0xbac395476b8ed6))))) (q (q (q (q (w 0x1c9e3b587290e4e 0x1b62394c8290d89 0x1dae353872b8db6 0x209434248298a1a) (w 0x124c1888128906b 0x124e2c185f08623 0x171c2f3483788d6 0x20ee1ba85f49073)) (q (w 0x1f3241ec7050d41 0x6b439b483f8c1e 0x3c632880f0835b 0x5c2328c7eb0d41) (w 0x71411348418332 0x211614182269087 0x198a423c2930565 0x18fc37846638c7e))) (q (q (w 0x1aea424c6d90b6a 0x87c1fb867f0da6 0x213615082be9097 0x17a2427c0c7001d) (w 0x18e4340485186a6 0x1bf43754681843e 0x21562da88538d0a 0x16ac16f4857908e)) (q (w 0x216e3ee846a90b3 0x17a242ec1f105b5 0x172c113485f86be 0x1ce4178873c90c3) (w 0x219611b822690c7 0x1a22433c6fd0d09 0x152c39948698db6 0x21ae095800e8e67)))) (q (q (q (w 0x21b60f985af0a81 0x89a437c1eb05b5 0x20f438148718746 0x21ce41a83c0907b) (w 0x168443ac60d0b71 0x21e617e85b890ef 0x1a9443dc6ef0dd9 0x21fe2e185f490fb)) (q (w 0x163e2c7859d05c1 0x87a440c5c90935 0x7d410b467f8cfe 0xa0c0e282189107) (w 0x221e3ee846c910b 0x4fa444c27d042d 0x16c4170488b894e 0x223e1f687a0911b))) (q (q (w 0x1bfa448c6510779 0xd042ec82b10d0e 0x1bfa343c0b7094e 0x35442748938dde) (w 0x225625385d8909f 0xb223d8c5270f61 0x95c1e7489786ea 0x209437d489984be)) (q (w 0x10bc24b84fe904b 0xac224bc17702e2 0x61439244ff8b0e 0x1c24364885a8e4b) (w 0x1a44349863d0c7e 0x18f61ba84d10592 0x1c24363c6ef0d8d 0x16142c3883b08d6)))))) (q (q (q (q (q (w 0x180231ec4d10c7a 0x1bbc348485b8b8e 0x17d416486918e12 0x19ec373862e9137) (w 0x9042b2489d800e 0x89a44fc5250a52 0xafc1aec34b06ba 0x228e3f985d89143)) (q (w 0x210c16048a58a1e 0x22a61f0889e914f 0xb02455c293055d 0x134423548ad853a) (w 0x4bc259849a915f 0x22c614f82268967 0xb22459c55b0a4d 0x66c0bb48b58526))) (q (q (w 0xd341b08226916f 0x22ee41585f49173 0x2aa31bc6390c6d 0x8f411346398542) (w 0x22fe151859e917b 0x1a4c364c6db0d91 0x2136061884c9183 0x22d2461c2a3044d)) (q (w 0x16f42ec48c586ea 0x13641c2889a918f 0x1fcc28748c98b7a 0x142c3b583bc8fe7) (w 0x64c04c87188ed7 0x23362a987889197 0x233e15888350779 0x142a451c8a30a15)))) (q (q (q (w 0x60c3f388d18e52 0x7f418083ae91a7 0x18242e7825f05a6 0x16e41f9842f0c02) (w 0x11cc30448d580a2 0x15442a987b088e7 0x1a8c31d86fb0bae 0x6543ba8335077a)) (q (w 0x7f43c982fd0412 0xda412f82d3073e 0x10bc30086090b76 0x11fc46a85b907e6) (w 0x22d446647b180a2 0x1bec2eb85510a4e 0x1a8c321863b0d1a 0x1dcc19a83bd0d42))) (q (q (w 0x65446548cd8f22 0x82c10688cd02f2 0xe7c0fe82fd0412 0x16ec1b4825f05a6) (w 0x109c21786010c12 0x1440ed83f30866 0x14d42dc87b108d2 0x1402105c5a30a6e)) (q (w 0x1824301842f0b9a 0x167c21782e2841b 0xebc18e831b0c02 0x97c16981fd0602) (w 0x11a410585b9041a 0x14428185a30f62 0x89a105c5350a6e 0x82c396420d8b9e))))) (q (q (q (q (w 0xf0441285d68417 0x230416642e3866a 0x3a414984710637 0xf9426887830f63) (w 0x1ec2460c7730f5a 0xbe446048cb89a2 0x1e0a466c1db05de 0x235e3c888d58c7a)) (q (w 0x143246cc1db07ca 0x1b642f885d70af2 0x18ec31f87030df6 0x1a8435186a70c86) (w 0x9e43b645798b7a 0x1dcc19a85790782 0x18fe2ab85d68af3 0x1e4426881950af1))) (q (q (w 0x1b6607187e28af3 0x15e23f1c26b0781 0x1e8446688d905d2 0x1ec43b845798f5a) (w 0x1eb426888d50f02 0x7cc17e8301119b 0x76c1f287a10af2 0x196e320865a8af3)) (q (w 0x82c396847f0af1 0xf5c1aa839a8417 0x14322bcc19d07b2 0x82c2dc48d58886) (w 0x18bc003420b8b46 0x95c1e848db8c62 0x4b40b948dd84be 0x23862a987a491bf)))) (q (q (q (w 0x44a471c05d022d 0x230c16f48e581b2 0xaf2474c1f711cf 0xc742cf48eb853a) (w 0x7dc11388e90546 0x1a563208694863b 0x33c476c2a1001d 0x7bc11340cf857e)) (q (w 0x23c6096814c91df 0x87a320c6410d15 0xba4456468b913a 0x23ce33d821e913b) (w 0x1e0a47ac5830ba9 0xfda47bc76d03e6 0xd0c11348f98d6e 0x1e0c464875891f7))) (q (q (w 0xd6c1a482269193 0x33e17e80cf0693 0xb1415f81cb11d9 0x23b641285da86b7) (w 0x229e2cb8319114d 0x173427a812f0935 0x23fe2af852691fb 0x240634286fd0ca9)) (q (w 0x1db4481c54d0f49 0x241e11e82be920b 0x186c484c3010b71 0x2a605482a89217) (w 0x1c6a486c5851075 0xba43ea490f8886 0x24462ae85268fab 0x244e0ca818b0e7d))))))) (q (q (q (q (q (q (w 0x1a48ac5850be9 0x142a314c62b0c52 0x364238462b8316 0x234e26988d2922f) (w 0xffa067c0cf03f9 0x1bbc32b4919825e 0x44c377c6a50caf 0x134446888ae9237)) (q (w 0x24762e3860291a3 0x223c48fc47f07e5 0x23643d6492180a2 0x7dc48e892111b3) (w 0x24862d1853704be 0xccc3ac88b70e81 0x9e41df83c106f6 0x10cc217876d0e36))) (q (q (w 0x110c3b983f3116f 0xba435086d50a1a 0x1440fe82d305ae 0xaca491c5a30b72) (w 0x2e40de81191202 0x18c431780070fee 0x6543b9821f0cf6 0x89c114876d0cf7)) (q (w 0x167c1b783790b96 0x161c22887dd01ce 0x1c0c2358471089a 0x134449186430d8a) (w 0xba4234853507ca 0x16e402881fd05a2 0x1eb439681950b46 0x24840fe82d3123a)))) (q (q (q (w 0x168c29b85b900a2 0x216c46649218f22 0x11a41f283f3085e 0x76c49081f305fa) (w 0x16e4396853700a2 0x11fc3d048cd8b46 0xb32466c8cd1243 0x23043d049238526)) (q (w 0x7f412f891d08fe 0x233448582f905de 0x1440ed85a30b72 0x1e82460c72d0a6e) (w 0x19ea466c47f09a2 0x1f742c3836f06f2 0x3743628703115e 0x110c45b470381ce))) (q (q (w 0x1b541df850d06d2 0x8a418e48b78d42 0x22bc238844d0e06 0xf9445b86430d8a) (w 0x9e43b981950a6a 0x19ea381c1f30eda 0xab41b783790662 0xefc1e080590162)) (q (w 0x194c35081170226 0x36423886c50c86 0x1dcc3b682790e06 0xfcc0f983e5032a) (w 0x186c3c842ad80a2 0x16dc23f87a1055a 0x1cb446088cd0b46 0x19ee2be850c855b))))) (q (q (q (q (w 0xf943c1863d0f41 0x1dc446587928c7b 0xab423f863d0f02 0x186c39681db07ca) (w 0x18343d642ad9182 0xab646082ad0c7b 0x7bc17e835d06b5 0x7f414e88a08e07)) (q (w 0x22840fb88d69143 0x247c1f687a10b6e 0x213c30d81db07ca 0x2304156863d00a2) (w 0x1c0c3b648a18402 0x144156884f1142 0x119c012800e855b 0xb0410c859d0542))) (q (q (w 0x213c1ad81c50472 0x72c22c800e8e07 0x22c442782c10b3e 0xff406784c50e06) (w 0x229c23f83f307f2 0x7cc0f782fd06b6 0x14442785350b46 0xd6e36a850a819f)) (q (w 0xab428180cf0ed9 0x11bc2c382cc8e07 0x17442db86089143 0xff415685370b46) (w 0x229e02883f3085e 0x1e82458c3e10a51 0xbe4453860b11b2 0x97c11285370b46)))) (q (q (q (w 0x1441f9842f03ee 0x22de46487ac914f 0xf2c09a81750f56 0xa84305862306a2) (w 0x140c16082910b2e 0xfcc21783fd109e 0xe1440948c18b72 0x223c3a08759094e)) (q (w 0x4d40ba87ab0f5a 0x116431183510796 0xff4192859f0c16 0xae42dc83f3085e) (w 0x97c0fb88a71182 0xab4281822504c2 0x76c02885370a6a 0x161c23741358b46))) (q (q (w 0x1a3436288a08573 0x1a3613c83c08797 0x3a41e586430d42 0x18543c887a1032a) (w 0x229c2dc81350ba2 0x1cb40ed85a307ca 0xc941128703055a 0x1e0c02883f307fa)) (q (w 0x223a09ac47f03ee 0x168c2db860911b2 0x1441f9842f0a6e 0x204e30586228e07) (w 0x1c0c2dc82bf0b2e 0xab442785370b46 0x4d40fb825f0a06 0x14423f83f3085e)))))) (q (q (q (q (q (w 0x13140ce88b68e07 0x1eac007802d08ce 0x1854148859d0542 0xf3c46e82bf058a) (w 0xfe41fe870305f2 0x7dc09a847f07e6 0x213c0ed825f04ae 0x4d628182ad00a2)) (q (w 0xf04377c6ef022d 0xc6418a88128e07 0xfcc21782270686 0x16e415f823d08fe) (w 0x7f4174829d113a 0x168c42780cf026a 0xab429b80510a06 0x62c253835a819f))) (q (q (w 0x204e05c8118826b 0x52a427c05107e5 0x223c427489d8256 0x76c396847f1196) (w 0x25a453c78307ca 0x16142ec48b780e6 0x18ec34286fb0562 0x232623f884e9183)) (q (w 0x9ac465c2190ed9 0xf0402a81b9040e 0x1a0c3508117055e 0x3a41e586430ca6) (w 0x1e8419a81950526 0x1cb40ed83e50b6e 0x81e3c188c907da 0x21a632c88690561)))) (q (q (q (w 0x81e15682070f55 0x5440a5806f10d5 0x1e42230c46508c2 0x18543d64207840e) (w 0x25a103c8a7040e 0x3c1138077050e 0x125c0ba80fb025a 0x1d043ac871b072e)) (q (w 0xfcc21784270866 0xe5c24b486b80a2 0x60c0c9886a914f 0x232628181790316) (w 0x233623887290a19 0x1eb4435844309a2 0x54c0fb83e5111e 0xfcc21988a701b2))) (q (q (w 0x1952435c50300a2 0xd04089813d0cc2 0x36443580b7094e 0xe5c0ba88a70246) (w 0xfcc21784330a06 0x234c3ac412380a2 0x44a330c3e5111e 0x18bc32987f70162)) (q (w 0x1adc36286310c86 0x1d641fb87e70db2 0x128c24f876d111e 0x18be20d83e50cc2) (w 0x223c318c0e30eb1 0x1a1c3a0462f8c5e 0x19862de88d10b0e 0x223c33084a70e81))))) (q (q (q (q (w 0x18bc091819d0f5a 0x185423f83f31192 0x7cc396805107ca 0x1eac3c8820703ee) (w 0xab43d54123855a 0x88c2fc85d08c5f 0x165c2ca831d05be 0x161c23787a0863b)) (q (w 0x18ec36286850562 0x44c32986550c86 0xf942db831d01b2 0xcd40ca85350b46) (w 0x18bc23f884f07fa 0x1cb415682070246 0x29c0a787408bf3 0x149c007823f047a))) (q (q (w 0x188c10688e107c2 0x165423385510a06 0xed42ec85d7093a 0x1f9c3d0414f8b76) (w 0x22a4482463b8eb2 0x1b1431d80fb001e 0xf940a786f90c86 0x16dc18e414f866a)) (q (w 0xff42fc80ad029e 0x1442d1884f07f2 0x7dc0f982ad0a6a 0x48c317872d040e) (w 0x227c482414f88fe 0x182c16c859f08ba 0xb661da85030c46 0x1bf418e865511c9)))) (q (q (q (w 0x129c2ec86fb0b6e 0xb642dd814f016e 0xab429b85350b46 0x65421783fd07f2) (w 0x18bc19a82070e5a 0x1164152859e829f 0x31409580aa85b3 0xc7622c82a50157)) (q (w 0x53e067814f0ee5 0x33c0a781230ee5 0x7cc10387728247 0x1eaa067c0cf0246) (w 0x247c15680cf0416 0x1122067c48700a2 0x6ac048809900ea 0x19603280928247))) (q (q (w 0x1752097c12f0295 0xc7c2cf414f8aa6 0x10bc1f942078642 0x155c19f85d68417) (w 0xc5e18b8364855b 0x1cfa190c0d908dd 0x160c23543658682 0x17e61a788fa88bb)) (q (w 0x82e239820b0c11 0x7f2239c4890f81 0x97c2dc82f50606 0xbd602884730416) (w 0x1824181c42f123d 0x11ce02881fd04be 0x15442a985270f71 0xf2c38286f90bae)))))))) (q (q (q (q (q (q (q (w 0x1ddc3ca80e9066a 0x120c39887870f5e 0x120c3df43cb87ca 0x16ec2e383cb0913) (w 0x194416743cb83b6 0xc0c300462f877e 0xc0443c80510796 0x14dc06784730412)) (q (w 0x82623f85a30a6a 0x168c10482d30415 0x168c2dc853700a2 0x82424187c08413) (w 0x168c29b80cf05ea 0x82e17485b88413 0x5dc0b984331231 0x184c3d142d3900e))) (q (q (w 0x82606782090f5a 0xf0217ac91b0781 0x17d2181c33b0312 0x2221e5c4e506f6) (w 0xa042fc447384c2 0xe4a29ac3d707a6 0x14de1e983d9050e 0x17c2300c0810131)) (q (w 0x88c1d846138ad2 0x147429f43b18442 0x24083463b8b46 0x1cc0a8400b8016) (w 0x97411c828c8c87 0x1c6a328c3d707a6 0xd54113405d80ba 0x1441704661868a)))) (q (q (q (w 0x10c42bb4685809e 0x1b1628e853a8d6f 0xf5c1ec83950cc1 0x1bee2a985d68db3) (w 0x159c3dcc3e50a85 0x1fde06c82e08f7f 0xe6a403c25707ad 0x213e1e983d9050e)) (q (w 0x1bb2435c08104d1 0x223e2ec86ed9126 0x89a449c7e90dd1 0x4b4191489f871e) (w 0x16ac1cc82dc914f 0x2346096814a9193 0x14fa432c25910c9 0x166c15e48d3808e))) (q (q (w 0x23662cd82c091af 0xb7231bc637000d 0x5da403c395100e 0xea443848dd8102) (w 0x2396112836690e3 0x17da47dc1d50581 0x241c160490b907a 0x1aa635586a8920f)) (q (w 0xa2a48cc36905b9 0xe6c1eb428b846e 0x13416e491f8352 0x249e12e820c924b) (w 0x24a61ab8347044d 0x19a2495c5970c05 0x16f41e546698d56 0x16d443e83be925b))))) (q (q (q (q (w 0x181c2c58608925f 0x182601487e48c0f 0x1f52239c04b08e5 0xc7c05447d58b4a) (w 0x82e2d2820a8153 0x23a218fc2f71109 0x67c16947e58b5e 0x213e0d2884e85a7)) (q (w 0x1a31ac635000d 0x18cc003462d8c5a 0x18ce33b821e800f 0x87a33bc679043d) (w 0x1a5c189421f8cfa 0x19e635a83f68627 0xfda33ec6b907ed 0x1af41fb46978d76))) (q (q (w 0x102635f840887ef 0x114a35ac6c308a5 0x1b8428d44538d82 0x146e36f851a8d73) (w 0x199a2c4c6e50b11 0x1bf42c446678e0a 0x196636d86588b13 0x1992204c6db0811)) (q (w 0x1aac18946658d56 0x18ce37a86328627 0x114a33cc6f50cf1 0x1bd428d44538dea) (w 0x18b637b862c8a37 0x192a33bc6f70ced 0x1b9c336464b8dce 0x19ce37386728cdb)))) (q (q (q (w 0x1ad2355c6e70d59 0x1b8c35746ad8dce 0x1e37180068d5f 0x19f210fc6e3043d) (w 0x1b4c327467d8dc6 0x1ac636986b08c9f 0x18d235ac6d30da1 0x1b4c34b46358da6)) (q (w 0x1aee3f282da8d2f 0x1a2a230c19b08c1 0xb2a35ec297052a 0x14fa35fc37301da) (w 0x1b0e0f986c18b5e 0x1b4638686950595 0x158c369c2430bd1 0xa3e12c828e8db7))) (q (q (w 0x216236fc3851019 0x9941d746e190e2 0xebe2e3885b0c0a 0x1de2371c1cb0581) (w 0x152c3d246e58a96 0x1b6e36d85e48dcf 0x1bd63ac83730f05 0x14ea37bc87d0b69)) (q (w 0x8e449346fd83e6 0xa04143889e8e0b 0xf5a3bcc3d907a6 0x8ec43047e5872a) (w 0x181242cc5ed0bd2 0xa0411348618b8e 0x36c46d4287850e 0x21fe265887e90fb)))))) (q (q (q (q (q (w 0x221621e843f07ed 0x229a266c4cd0a15 0x116c259489f853e 0xb2a22dc5c909e6) (w 0x23a606d84b38536 0x249e2a7854d0f85 0xb2a498c4cb0a15 0x172c2f449338b0e)) (q (w 0x1936003864c926b 0x17da498c4a11261 0x17a249bc38509b2 0x2bc31a4939882a) (w 0x24f60ef82cc9277 0x24249fc61110c1 0x250e03f894180e6 0x17d24a2c43f0a1d))) (q (q (w 0x39443e437f86fe 0x6bc0ce871090fb 0x252607082ca928f 0x1b5434a88111005) (w 0x16f437d48038dba 0xe2c10f869c9297 0x17624a7c30d129b 0x93c2f949518b82)) (q (w 0x93c2fb4953849a 0xe9c435424f849a 0x25561d5886090d7 0x255e126824b059d) (w 0x25424acc22d0bb5 0x193405f495b8656 0x193632d86f2817f 0x236c36780af0959)))) (q (q (q (w 0x17a24aec8f90cfa 0x119a4afc2c30b2e 0x10842f8496188aa 0xef24b1c4d50a1a) (w 0xdb41de496586de 0x7dc17249678656 0x2566117895892d3 0x17d2101c2030599)) (q (w 0x384166496b86d2 0x2596195896492db 0x9b613682730cfd 0xe32139c8110be9) (w 0x1aa41de438d8d3a 0x195c35283bc8d3b 0x242e48583be92df 0xb2a4b8c5cb0bd5))) (q (q (w 0x24363f58811121a 0x17c24b9c4bd07fd 0x11fc49349758ace 0x13542658696924f) (w 0x1eb427d875892ef 0x25ee306883892f3 0x143a4bec4270891 0x129c285497f8882)) (q (w 0x260e2cb82c09303 0xb2a4c2c3510589 0xf024c3c6a10fd6 0x23b619c855711da) (w 0x7f2486c3751219 0x262629f853904c6 0xdd448686a1077d 0x26360f0862e9317))))) (q (q (q (q (w 0x17c249cc93912f5 0x15a4415c50b1056 0x263e2de85f092f7 0x15da493c9270f41) (w 0xdcc16549918856 0x154109499381c2 0xdc40f282c8932b 0x21f40f382cc932f)) (q (w 0x266633f88f30c6a 0x266e0308067001d 0xf024cec8490a15 0x135c286427584ea) (w 0x14e4104853a89af 0x175a104c5a10bde 0x11e41f9499f866a 0x4da217c04f085e))) (q (q (w 0x129c3fa4479814e 0x148c23347f58316 0x26400f807c9343 0x16ac48e407d812e) (w 0x2696263846a9347 0x11b2469c04511a5 0x1ca423649a78b06 0x184448e49a98a16)) (q (w 0x26b62c189a89357 0x1fcc2ed49af9146 0x26c62d185b88fe7 0x26ce29c80cf0a75) (w 0x14924dac51d0a4d 0x3fc00749b78a3a 0x18ea4ddc0fb1373 0x24943ea49bd83f6)))) (q (q (q (w 0x2322492c29d0b4a 0x24ae0fb85711256 0x26fe1a282870af1 0x27061ac84c11045) (w 0x26ca45dc8bb0a15 0xf424e1c5a30a3a 0x26fc42749c58476 0x26fe2d08860909f)) (q (w 0x18124e3c0270121 0x5b40a449c98c2a 0x113c4d4416582ca 0x272e24f84c902db) (w 0x256619c89590781 0x16d24e6c0e908dd 0x1fac37448939126 0x274616585b5139f))) (q (q (w 0x14742cf49d38526 0x275e05b811293ab 0x20124ecc1950225 0x21424edc4d106ea) (w 0x99c0bb49dd8c36 0x278637485b493bf 0x16d243dc87b0b69 0x9040eb49e38de2)) (q (w 0x279e1ac85ec93cb 0x17aa4f4c3e108cd 0xd5c2f349eb8982 0x70a4f6c55d0b8e) (w 0xbe415f49ef8cda 0x2526149894893e3 0x6860d0806b0241 0xef24dfc60d137d))))))) (q (q (q (q (q (q (w 0x16f441d4987930e 0x27ce1c289489077 0x15da4fac4110ac5 0x14fc29c81f9086a) (w 0x27e6080847a93ef 0x8224fdc55f03ad 0xa4c15849fd8b26 0x280605682b093ff)) (q (w 0x2742501c19311a9 0xe6c1e749d18b0a 0x281e0c483bc940b 0x45c4f1c65913c5) (w 0x282e0c083bc9413 0x1bdc1e04a0d86e6 0x283e12285648def 0xeea508c51d0a51))) (q (q (w 0x16542f24a1386ea 0x18fe19c863e942b 0x285e14983750595 0x17da50cc2430ac9) (w 0xbe42dc4a1b905a 0x287e1498814943b 0x142a510c18f0779 0xccc1de4a2389a6)) (q (w 0x289e0f98214944b 0xb6a514c5b105c9 0x7cc1704a2b8732 0x28be14882b0945b) (w 0xb024e2c9c51071 0x14fa060c1cd0182 0xb92518c53b0d6e 0xafa519c5ab0756)))) (q (q (q (w 0x7344564a3585ce 0x11942944a3785ce 0x28e619a83bc88cb 0x227a51dc8090599) (w 0x9742bb43a5874a 0x73414f82bc913f 0x211613e8844947b 0x14e251fc5af05b9)) (q (w 0x12341fb4a418b4e 0x16bc45f4a43880e 0xdf41c1884a917f 0xb601681d6948b) (w 0x1c92523c51d0d85 0x22e44b84725832a 0x21c44d14971844e 0x3a440482ca9347))) (q (q (w 0x89a524c7e90fd6 0x17a42f28243062a 0x5ee0bd89d69497 0x225235ec6bd0561) (w 0x84a44ac5bd0682 0x293603381c7050a 0x19b4077893d0385 0x24f633f88f30c6a)) (q (w 0xcfc15782330bb5 0x201a527c7f110ce 0xfc23748078b2e 0x1ba434a87e9059a) (w 0xfaa528c0ef0de6 0x13444434a53883a 0x11b441087dc94ab 0x2086272837b1126))))) (q (q (q (q (w 0x44a105c60d0415 0x354371489392de 0x25be32681188dc7 0x41a410c0e31041) (w 0x1b8a52bc1f1014e 0x1b12371c2e7053a 0x124c23646c583ee 0x29660e889108927)) (q (w 0x11ea52dc1a307a5 0x1422299c59f0a66 0x13442f84a5d893a 0x185450e4a5f8b7a) (w 0x28160d18a0494c3 0x298e17b83431479 0x14ec532c43107e5 0x3dc031812094cf))) (q (q (w 0x29ae53386c294d3 0xc82536c1831445 0xa8c16e432187ca 0x105c122856294df) (w 0x29ce2ca846694e3 0xaba52dc2ff14b5 0x9fc3004a7590aa 0xef253cc06b14ef)) (q (w 0x100c2564a7b86f6 0x13440ca850a94fb 0x2a0607f817694ff 0x229a362c5af0d89) (w 0x1efc24948a78546 0x3642cd87bf88e2 0x13442d782db05ba 0x2a1620983e29507)))) (q (q (q (w 0x2492507c417141d 0x18444f642e985d2 0x27b62d08a60924b 0x27224d9c5a31365) (w 0xbec06049c98b42 0x29861788a688183 0x24aa49cc5c71271 0x9dc476492b8b5e)) (q (w 0x14ce2d6853291db 0x14f629e858d0a81 0x24e2060c2a10181 0xea449545418c1a) (w 0x24ae05a893a8753 0x17b44af85951341 0x34c1af84c10bd2 0x9044fa84669273))) (q (q (w 0x217c4af85ed0b2a 0x217e26080d306be 0x17b449dca7102a1 0x29a6307885a92bf) (w 0x2a1e2d282f30b71 0x28ea544c4110bd9 0x255251dc7eb0fd2 0x18c00749558b56)) (q (w 0x2a3607481149517 0x852547c0dd08d9 0xb32548c06303e2 0xf5a14dc0eb0536) (w 0x134c3db4a93908a 0x13443b34a9589b2 0x14f254aca950eb6 0x15c43054a978ae2)))))) (q (q (q (q (q (w 0x1ca639484709533 0x2a6e1cb82eb05b5 0x124624784910a11 0x28d2416c82d0c25) (w 0x223c2da4a35853a 0x9d60c88274911f 0x170e2e184db0be1 0x2a7607184e50925)) (q (w 0x137607184dd08d9 0xfaa54fc9d10be5 0x138442546b38d66 0x11141ff4aa189b6) (w 0x183c4aa4445888e 0x2a8e2cc8466888f 0x2a960718181022d 0x100e28684030a15))) (q (q (w 0x762505c37b1415 0x6144674aa78762 0x2aa61bd84d9122a 0x19d631a867503d1) (w 0x29f433ec67d0d9d 0x20d641a82ae9557 0x56c0ae80390c6d 0x29f405d813b0166)) (q (w 0x10841fb86790d9a 0x199c285850d0806 0xef4353872b0d42 0x21fc3eb85f7030a) (w 0xe6554837b09b2 0x1bf209dc7fb05c1 0x1a74386415b8a3a 0xe60c2837b0072)))) (q (q (q (w 0x57602f86290c89 0x199e0e186350cdd 0x9b234ec63707ed 0x9b61de83c106d6) (w 0x2a2237ec18f1301 0x8c108440f881e 0x165c2f24981842e 0x914121815094fb)) (q (w 0x19e436684a89513 0xac400e86668cf3 0x74c29646cd855e 0x3c631680f083a7) (w 0x2aa6110822506c5 0x14fa475c2e711d5 0x132447c4aad87e2 0x7ac4614aaf899e))) (q (q (w 0x182a461c2db0dc2 0x16bc5164ab190e2 0xa4c07482ca945b 0x1394071846c9567) (w 0x2ade0ed853a956b 0xfca55cc5af02b5 0x2b44234abb808e 0x2af61f2853c908f)) (q (w 0x1aae47c86ab07d5 0xb824fcc3f113f1 0x78445a4abf81f2 0x1ff62de87fc83c3) (w 0x28ea560c5571095 0x3a42384ac381d2 0x1ace31b86b2958b 0x252a563c5bd0ba9))))) (q (q (q (q (w 0xf9448b4ac9864a 0x16bc2a1891785ca 0xb342c389cc9597 0x149c0168524959b) (w 0x3260648120805b 0x2b3e03783e1005d 0x26aa568c0eb08d9 0x3a44c549ab8b4e)) (q (w 0x11c24c5c4d1032a 0xb22569c4d113b6 0x1ba434a8811122a 0x24cc4e64ad58de6) (w 0x1fa4379869501d2 0x36417249338dd2 0x6541df4ad786d2 0x2b6e07c82da95b3))) (q (q (w 0x175a448c8911565 0x1b442fb4add8b7a 0x3a41ba89db1012 0x2743664adf89a2) (w 0xa4c0f082b10596 0x231431f86fb03ce 0x190434a85bd066a 0x1ff438387f10e1a)) (q (w 0x120c31141e186ea 0x2024298889a83cf 0x2b7c26889db15a6 0xada31fc0e906ea) (w 0x202436847fd8372 0x20ec44dc8050da3 0x266241dc37501d2 0xac0eb49998162)))) (q (q (q (w 0x2b4e19282b08057 0xaba562c4d11589 0x3ec0554ae1852a 0x2212055c459054a) (w 0x2b8e285850d093e 0x2b962e0832f0bad 0x184a573c43d1095 0x221428646138b7a)) (q (w 0x28e60ca8a3895d3 0x2b32315c4a70c55 0x2b360748037006a 0x2bae0f486770ce1) (w 0x2bb61bc836f0cfd 0x2bbe30e84bb13cd 0x542578c1db059d 0x10844254af38052))) (q (q (w 0x32603480c88843 0x134c07688090d7d 0x25fe251897e95eb 0x2f257bc36b11e5) (w 0x84a314c6290c92 0x13bc2234af983b2 0x1d3c5198736888f 0x6cc3ae4afb8e7a)) (q (w 0x4b40b84afd833a 0x28ae1768a2a95ff 0x89a580c1fb0a7d 0xada1cac38f072a) (w 0xdfa581c1bb0662 0x6ec0ee437f8b8a 0x14a582c1bf0526 0xc342fa405380fe))))))))) (q (q (q (q (q (q (q (q (w 0x16ac1724b078b8a 0x1cf41ac87809613 0x2c364388b089617 0x24fa570c32f15c1) (w 0x1e5c587c5ab0732 0x15c453447898f12 0x3ac2594a698b4e 0x3c604e80f08967)) (q (w 0x19fa588c0ff05b5 0x2a242b14b1386e2 0x2c560a885eb082e 0xe4a58bc29314a1) (w 0x6a439b434f869e 0xe4a57ecafd0e8a 0x2c661e983d90506 0x2c6e1cd8845079d))) (q (q (w 0x6b258ec3931525 0x72410c41ad8346 0x2112502c2ff140a 0x2c7e1ec83d3071e) (w 0xd1c49488450fc9 0x57c52b47e5963e 0x89c151832305ba 0xaba0afc5ab1186)) (q (w 0xcc433f48c38b0a 0x230c2ec4a57864e 0x169c1d68a98963f 0x89c03b800e9533) (w 0x5440a5812d0256 0x2c860e68a1080ef 0x2c641a283551639 0x9fc04843458c2e)))) (q (q (q (w 0x5240a881691172 0x2040484b1980de 0x15e02b8116963b 0x5ea42ec0f710b9) (w 0x22e403b417b81c6 0x2c8e096822680ef 0x22e40a8814b00e6 0x2c9e33581c2964b)) (q (w 0x89a475c1cd11d5 0x57a1d0c3a70742 0xe641e8827d0506 0xf4611e85ec82bf) (w 0x1cda594c35d0bd1 0x7041574b2b81c6 0xa945164b2d8662 0x2cc614e8a2c965f))) (q (q (w 0x2cce1b88271125d 0x234645c88d1044d 0x12cc59ac25103d1 0x7cc51f4b378536) (w 0x52c0968b1a9673 0x2c42096c3cf0506 0xa0c1cd4b1b83e2 0x296e52d83d91677)) (q (w 0xd5c1a38845123d 0x2cf62b685f2923f 0x16bc52386b702b5 0x7bc0fa807682b7) (w 0x17cc2bd83ba80ef 0x175c1568aed167f 0x89a5a0c5bd066a 0xeea46fc3a111be))))) (q (q (q (q (w 0xe9c4ef495392a6 0x277e361853b0d6e 0x3a5a1c0d91465 0x299c29f4b4581f6) (w 0x2d1e35b853a94cf 0x283e2968a0f005d 0x1ada3e6c60d0f99 0xb6c3fd86c304ca)) (q (w 0x2d262d282e10b36 0xe925a5c1c91221 0x44a1d2c227041a 0x13d41ff4b4d81d2) (w 0x2d460c98720969f 0x89a4a1c0611285 0x24441134b538aba 0x95c1ae8a3d11ae))) (q (q (w 0xf3a10cc2150432 0x10442b24257835e 0x73410c4a3d8a4e 0x7bc13f82108433) (w 0x1684306887896ab 0xb1414f884296af 0xa144a14843857e 0x10f41f388cc9287)) (q (w 0x60c4d448cd899e 0x27742c585b896b3 0x155456049dd8c36 0x2d6e1cf89c89583) (w 0x17ca5acc4d316b1 0x9c41df4b5d84a6 0x2d862b783fe96bf 0x254a5a7c4fd169d)))) (q (q (q (w 0xf94235495386f2 0x2d962b3853c96c7 0x299a5b3c56f07e5 0x17f43fd4b6983e6) (w 0x2dae0f98a2d05b6 0x3a5b6c9010225 0x5ac0a54b6f8d0a 0x1a54559412d825a)) (q (w 0xb34128894e96e3 0x3a5bacab316e7 0xf1c5374b77854a 0xe9c17243c7908a) (w 0x2de60f9815b14df 0x26925b4c5a516d1 0x60408949a587ca 0x2df6263880896f7))) (q (q (w 0x2aba1a2c1b30689 0x26040ec4b7f8ce6 0x299e2d18a669703 0x1a725c1cafd07a5) (w 0x2d921f3c3e907ce 0xcc40e14b6587ca 0x2de25c2c2b10566 0xfcc2a14b798b5e)) (q (w 0x2c4e1b58b12970f 0x169c2b883ad1239 0xd1c1cd8a929713 0x68e0d18a5b06ae) (w 0x12ee25d88b9107d 0xada52dc27d10b1 0x25543e54a93802e 0x134c3b184c709a2)))))) (q (q (q (q (q (w 0x1f942e3815e9717 0x65c46a415f85d6 0x2dee0718b7a971b 0xf4a5c7c8b90bd1) (w 0x25d44d94b3b9676 0x247c59d83d89723 0x6f4582491f8352 0xc6e18d846c837b)) (q (w 0xe4a582c25910b1 0x2cee3028925924a 0x171c301843510c1 0x2e56076846c9727) (w 0x238a4c4ca651311 0x190415b48e38326 0x6f60de82b294cb 0x246614889191229))) (q (q (w 0x105424ac49507fd 0x15c449488391046 0x2e5e43089ab1726 0x1db25ccc267092d) (w 0x153c39c4b9b8a9e 0x2e7e1518a3e973b 0x26aa5d0c845042d 0x15c429d49ab8ae2)) (q (w 0x211447782109747 0x147453181cd1696 0x298e12e86c4908b 0x5dc0b884e91031) (w 0xd5c1c989aa82ef 0x2e6429f43939252 0xa8c16887fb044e 0x20662b185ea85a3)))) (q (q (q (w 0x2e8a4d5ca5b07a9 0x296e2d3822711de 0xaca09dc5af0275 0x229c1134b99922a) (w 0x20f641e8914914f 0x149a5d1c1890e89 0x2d92016c02d046e 0x9140a34ba583b6)) (q (w 0x268c2b888b8974f 0x25a61d089689753 0x2e462c985bb1721 0x24724d1c5711345) (w 0xe8435d45758aea 0xe842cd82d0923b 0x172c5a942d1923a 0x15741d088a6923b))) (q (q (w 0x130c2f248a78bd6 0x1a0457444c38ab6 0x2d4e20686da95d3 0x22e42f4891d0bd9) (w 0x15d65c98574923b 0x29ba5a9cb530bc9 0xf444884a6f83ee 0x8f429543d18aba)) (q (w 0x24461388a56847b 0xf025d5c5710d89 0x25a2414c1971052 0xf4448e82d185a2) (w 0x233a4b4c5af0a3a 0x16bc537483d907a 0x219c48a82b0919f 0xeec35086a31022))))) (q (q (q (q (w 0x20c1338b868777 0xbc442e4083810a 0x21761738b30810b 0x2772537c2f11521) (w 0x113c26e49dd85f2 0x2a462d58ab089bb 0x2daa1d2c3490749 0x18545434ab185e6)) (q (w 0x68e17f81a29663 0xf1a3f2c2eb0fc9 0x98404143c7879a 0x9860028b368107) (w 0x4b20afc61102bd 0xd7c426412d833a 0x148c12089f4879b 0x165c2f5859d08ce))) (q (q (w 0x34c16284c1057e 0x24e442f49f586be 0x24e60cd894290bf 0x211248fc61d123d) (w 0x38c5ac484585ee 0x229e45c88a69287 0x292a58cc19b1631 0x89a430c86114d2)) (q (w 0x16bc4ef4a6984ba 0x165c17249df83e6 0x15a43594b378b16 0x237446f4b598ad6) (w 0x77c35948dd8742 0x2eb60c48112970f 0x1a8c40888671731 0x20f41de4b998d42)))) (q (q (q (w 0x63c0ca8722907b 0x14742b782088e47 0x2ebe2b6890a8413 0x1fa432b8acd022d) (w 0x2ec635086a50fd6 0x2ece13b82710d01 0x1dba5dac35d1085 0x2e942fb4bb78a9e)) (q (w 0x1fa426888af15aa 0x14fa5dcc6e91022 0x166c16f4b6396c6 0xda42fb42df8b1a) (w 0x14f42cd856705ca 0x11b41f280d90a7e 0x16bc3f48811115e 0x1934089458d89a2))) (q (q (w 0x24d4113464d8b6a 0x164c2f4493586ba 0x2ef62a587469777 0x28fc2cd82a314b5) (w 0x56a5dfc1f310e2 0x151c3bd4bc184ca 0x87419386cc9787 0x2f162a387a6843b)) (q (w 0x2f1e5bd80e31001 0x1ea45e4c4830f45 0x200640081129797 0x2e6456c4bcd81b2) (w 0x3745b682b29733 0x21cc5814b6d852e 0x18d41bc8aed14ae 0x13440ca8b6d1732))))))) (q (q (q (q (q (q (w 0x19fa439c05b00b2 0x20025b6caed175e 0xeea400c45101ba 0x18d45768b6d064e) (w 0x16402d88730376 0x654268880104f2 0xc9c1988b6c8777 0x1f7e3ef81129003)) (q (w 0x1a5c529848f08d5 0x244440048738d62 0x123c073846c9003 0x1d02439c69710e6) (w 0x2ba25b6c5e90982 0x204436e8b030b86 0x1954329865b10ce 0x242c08c836f06f2))) (q (q (w 0x9e40ca84d10776 0xc941998b6c86df 0x2d3c0dc88b286f3 0x1d644338955056e) (w 0xbd41e080e30d46 0x1eb42e3860d06f2 0x159c13c878306de 0x2f2c28e81951386)) (q (w 0x25ca1b7c7a9120a 0xdbc3b64379895e 0x26c21b7c72d0ee6 0xbbc3c143bb85de) (w 0x22ce3c8861b1362 0x22ca4b9c61b0b71 0xbbc3ca436f86de 0x168c2dc84830f0e)))) (q (q (q (w 0x26c230cc5d30c32 0x13044f348b38c36 0x208e1c9882293cf 0x21621b7c36f0f51) (w 0x1932574c3d50502 0x1b4c4074b0381c6 0x18dc44246d38b8e 0x10f435988af089e)) (q (w 0xdba5b6c4d10a1a 0x15bc305436f8a9e 0x131c5d7c3ab1733 0x1cac53f850b0e9e) (w 0x1cfc1ff85b50de2 0x28943bf4bcf8b5e 0x28961b483ab0f3e 0x124a5e8c29105c9))) (q (q (w 0x2f4e268847116b2 0x2f421b7c36f0ed9 0x24a4158839503ee 0x2f562d7832506ae) (w 0x24461de8911077d 0x3440a84bd795da 0xc740078bd980de 0x2f7601b86b297b7)) (q (w 0xa5c404846f0846 0x2f7e19282b10b0e 0xf661e98b0507b1 0xf2e1e584e5134d) (w 0xac4582c36917a1 0x1d2c5c583330ed6 0x7cc2d78a870f36 0xbcc5588b488ed7))))) (q (q (q (q (w 0x2c141de4ab183e6 0x2ac43cd87d30562 0x2c160f985af0d52 0xffc3b18baf0f95) (w 0x142c26384d11562 0x17742f08b050dba 0x16bc06c80e30ed6 0x244c25e84af093a)) (q (w 0x2a1c5c545e18982 0x1f2c5128b988ed7 0x18f43a583ff0ec6 0x131c268876b0bba) (w 0x1a9c36e850b14da 0x178408986590cb6 0x130425784bd1226 0x14322eec5af093a))) (q (q (w 0x2004285840310e6 0xffc363872b0836 0x20f42b087090e16 0x1f2c0ca83a10bea) (w 0xda4179879b0ec6 0x3640718b37145a 0x16ec2cb81f30a5e 0x1efa2f0c5c70b92)) (q (w 0x44c32987e91022 0x2a1c3cd87cb032a 0x17a43b585c70bc2 0x7cc2d78bbb0bda) (w 0x2da402786c28bc3 0x260412081d88bdb 0x2b643c8463d8422 0x1efe08986590d4e)))) (q (q (q (w 0x1efc39281830ead 0x18f4135823b0742 0x14742f582dd06d2 0x3642f685930b36) (w 0x16bc23482f31562 0x23f45b0463d83e6 0x15843128b4f0c16 0x1efe52a87ca8ac3)) (q (w 0x9c41c6c21f0719 0x18f43d448018456 0x17761b785dd0bc2 0x28cc1b4883d0f95) (w 0x2f1c3b18bcd05ca 0x18f615882910b0e 0x18f241ec89f0425 0x1dac543879b032a))) (q (q (w 0x89a52ac1f30b5e 0x28fc18a825984b2 0x8442f682390b36 0x2c160f982f31562) (w 0x36417a88011125 0x134c3e587631466 0x18f4148829509a2 0xadc0f985af0562)) (q (w 0x2954582879b032a 0x177419282b70372 0x29da2eec36f08d2 0x90c11383630336) (w 0x1c8417282a314fa 0xf041de808b06d2 0x127421d85e1064a 0x14343b1805501b2)))))) (q (q (q (q (q (w 0x2dec08c81130a16 0x1dac543879b032a 0x16322f0c1f30b5e 0x1e741b484d10fba) (w 0x44c2cd819505ba 0xbcc55880d90bda 0x20440f985af08d2 0x90411d82128c7b)) (q (w 0x178431e87a88ed7 0x219c32c872b0d46 0x174c2ee86830d12 0x1e0c3b98bcb06de) (w 0x1b0c46786b68bbb 0x17a45dd85970a76 0x29aa2f0c1f30b5e 0x14ea31ec1f30b5e))) (q (q (w 0xa453946839322 0x34449d81510bd6 0x2c62400c4b7033e 0x186c543489381a2) (w 0x179c120821094ab 0xb6c2cb83c5072a 0x1f940f982eb145a 0x179e52a87a8878b)) (q (w 0x1e3452ac3011165 0x17761b785dd0bce 0x13043a28a7f0e9d 0x12744ce45e7893a) (w 0x2eb456b83bc933b 0x9ac4ca4a6b8312 0x19324cac3c10232 0x13fc2c64ad781b2)))) (q (q (q (w 0x16d437986e90c82 0x13fe3b887950f3e 0x6541dc85f30f81 0x99459b80d90226) (w 0x14ec36185670d6e 0x179c2f48bbb0b76 0x1bcc32d81f30b5e 0x1bc439586e91022)) (q (w 0x244c5e787368bcf 0x127426084af0e8a 0x171c41c85e9082a 0x196c5bd83330bce) (w 0x17822f3c5b50de6 0x2eec2e386c30642 0x1d143ae84c10bd2 0x6e45358995032a))) (q (q (w 0xac415b82910b0e 0x1aa40f985af0bce 0x2dec37487e90c82 0xc862da86f30cb6) (w 0x233c10980671375 0x1d7438f88b904fe 0x26540ca81910e8a 0xadc14881b914d6)) (q (w 0x2dec19083250562 0x1bcc354865b0c82 0xc860f985af0b6a 0x1b0c06c83e50fbd) (w 0x29fc24e8bbb0bc2 0x1d4c3bf84d11092 0x2d3a2f3c1951606 0x20e44aa85e9082a))))) (q (q (q (q (w 0x2c0c3a985e70b8e 0x9dc57645e7832a 0xf041de887315db 0x1bcc37486a90fd2) (w 0x1434201843d0b6a 0x14bc268884914fe 0x2b5c5194849832a 0x12f436982270546)) (q (w 0x2e2427e84f507fe 0xc94424877f12aa 0x65458187530bce 0xc860f983210eee) (w 0x14ec4428a5d1775 0x8c42b3856d0d02 0x160c22782b30be2 0x13442c68b070b0e))) (q (q (w 0x1e542d7879f09fe 0x1ba440886f30c82 0x1dc42da86f10e56 0x2e4c51287568adb) (w 0xffc536873f1226 0x127426084af0bcf 0x171c41c85e9082a 0x1e542d7856d0bde)) (q (w 0x1bc439586f30d52 0x12f42f344158b6a 0x17bc24e84c1095e 0x181406c8b7c8adb) (w 0x15b43698871161a 0x13fc15885c70522 0x1fa43958415064a 0x1ba437886a90c82)))) (q (q (q (w 0x1dc43ca85b50de6 0xc860f985af0642 0x29aa20ac7fd1329 0x17aa27fc333145e) (w 0x6e4109823b06f2 0x1fec1598a5b0ade 0x7cc148859b0546 0x1dac4f5456d8b8e)) (q (w 0x15b41728afb10e2 0x171c2f781f30b5e 0x15b419284148adb 0x44c08c80d900aa) (w 0x16bc0f984ff032a 0x36402a856c8bcf 0x234a3b5c1130232 0x28cc2b68bdb0b36))) (q (q (w 0x13043ae81f30b5e 0x19c58c48398e8a 0x20e4424c9bb01a2 0x1dac0bc81910e3e) (w 0x1dae3a284c10eba 0x2a6454b85871349 0x1dac19288b90562 0x13fc2f3875d0e8a)) (q (w 0x196c32087e916f6 0x16d437986e90d52 0x179e2e381f30b5e 0x1dae28e81cf1161) (w 0xa8c52d8b4b0dc9 0x1d4c56b8a330b36 0x179c3bb81951606 0xc840f985b30c4a)))))))) (q (q (q (q (q (q (q (w 0x245a2f3c36f0bba 0xda42b3853d0ff6 0x16342c187dd0be2 0x20443f485af09a2) (w 0x2d2c2a587888b1b 0xa8c3fd8a5b0bf6 0x1d5c06c8a330b36 0x1bcc32d8b030226)) (q (w 0x16d4374858d0f3e 0x266c2b6478983e6 0x13044248757063a 0x62c48987570e32) (w 0x19043c481830326 0x1ba42c6879f0de6 0x1d5a18ec1f30b6a 0x15b658181131686))) (q (q (w 0x22e42b8827f10d5 0x64c48987570e32 0xac4148856d0306 0x16343cf831d064a) (w 0x1bcc374865b0c82 0x179c3b887950b6a 0xdbc0f985dd0642 0x5bc2c989de863b)) (q (w 0x8fc120814d0bd6 0xefc135821303b2 0xb945bc83691002 0x5be0cf81f30b5e) (w 0x1b0c0dc84311079 0xa442cd87fb0566 0x5bc5de432183e6 0x15419084b716f2)))) (q (q (q (w 0x15ec255840882df 0x136c00c80130afa 0x1ad431a85f31542 0x2f5c1388585122a) (w 0x5bc0dc87670566 0xda41df826b0426 0xcc4193832105ca 0x39c02a8415064a)) (q (w 0x44c08c80d901ba 0x204437885030ba6 0x196c27f8b7b0dd2 0x16d437986410d52) (w 0x1a0a00cc5af03e6 0x8fc2f5809b0b26 0x7cc2d782130482 0x2de4373416f850a))) (q (q (w 0xc84469863c8483 0x904190c5af0b36 0x11a42da86f30c82 0x111420b80928483) (w 0x17ac09981690ac6 0x84a099c5cb0646 0x89c13f8081138e 0x20043878a4d0266)) (q (w 0x3fc0f9800f0ed6 0x71c513413381f6 0x3ec00782d50742 0x12dc099416981fe) (w 0x3c0088bdf02d2 0x3fc07d811500aa 0x1fa4297824101b2 0x1aa432d84ff0dd2))))) (q (q (q (q (w 0x190419085af03e6 0x4623485b50de6 0x1d7a099cbc11571 0x196c5bd81330a96) (w 0x24a120c5b50de6 0x50420681070092 0xc8c49d8563014e 0x5bc11389710b96)) (q (w 0x1262d781f305ca 0x8840a0c27f15f1 0x7cc172800b0092 0x13c1f940498b5e) (w 0x5be5238ab90862 0x1241b081411171 0x2c08a805502de 0x1c4412082e501b2))) (q (q (w 0x64419080110e6e 0x2dec234801902f2 0x1aa432d84ff096e 0x7cc2da86f30c82) (w 0x90c5d440118b5e 0x183c22385e50e6e 0x12dc008883f0b8e 0x196c3208b7b09fe)) (q (w 0x16bc2da86f30d52 0x50c233401183e6 0x99c16981710822 0x16743fd8a7d0d86) (w 0x22e41d088cf0b36 0x12dc0f9819f06c2 0x265415188bc8033 0x1cec554818914d6)))) (q (q (q (w 0x16bc2f083250032 0x12622384b703e6 0x15439d88930e29 0x4545d68191001e) (w 0x36456b80ff01f6 0x111c5bc86e48283 0x166c28889de8287 0x5be0cf84470286)) (q (w 0xe9c133851702ed 0x166c3fd86c30d6e 0x5bc0a1844703e6 0x1aa432d81410092) (w 0x4425b85b50de6 0x1d4c4f18b7a8093 0x1e5a008c0110092 0xc845bc80498a96))) (q (q (w 0x16d43798641088e 0x1dac024414188d2 0x50407f80fb001e 0x12ec36989a28093) (w 0x11c20a0c4b70c1e 0x2a742728567157a 0x5ec39f81410f3e 0x2044024875701c6)) (q (w 0x1bcc374865b0fd2 0x177400887710b6a 0x4618e836f03e6 0x12619483370cfd) (w 0x50e1de8aed0781 0x5be196833d0cfd 0x44c06c8bd50789 0x16d4379865b0c82)))))) (q (q (q (q (q (w 0x1d4a0b8c7e502f2 0xbac48f81711606 0x5de30e87e502f2 0x15419087f70229) (w 0x1bcc10b865b0c82 0x5c42da8611078e 0x5c617581f30b5e 0x27820afc39302bd)) (q (w 0x5c43bb877f0b1a 0x57c0bb81f308d2 0x17741b784690022 0x183c27788608023) (w 0x295a0afc5c70b4e 0x50e5eb81430436 0x443c141718c6a 0xa8c17240118e5a))) (q (q (w 0x7cc2c6417790e2 0x90614a82b08437 0xda42a1859b147d 0x124c3ee83e50ace) (w 0x1fa4408846d08e2 0x1ee423542678b5e 0xb4e2fb87dd0ace 0x16d42b38abd1265)) (q (w 0x2bc40748811153e 0x278416ac0e90fd6 0xc863b88375063b 0x2baa191c4510ce9) (w 0x9445668231061a 0x2acc1668a8d13fe 0x1a5432d86410fd2 0x215c2da86f30dd2)))) (q (q (q (w 0x124a186c0e90526 0xca65628a3b174a 0xa4c42b82030619 0x196c546877301d2) (w 0x14bc2da86f30d2a 0x31444e42038022 0xcf6241879a866f 0x28ec23683830645)) (q (w 0xc8e07487e91492 0x1f2a1b7cb650925 0x12dc241876302be 0xe4a1e2cb7b0727) (w 0xf1432987eb0d7e 0x84219ec293067a 0xe4e13583b70ffa 0x13d41ff8ad30a81))) (q (q (w 0x1f0430689bf1726 0xadc11583c0876f 0xedc3ae43c58662 0x27641018bca876f) (w 0x158a204c01101d2 0x158434b85210802 0x113422784cf170a 0x13044e684710bd2)) (q (w 0x7a43a58001007e 0x19cc19283330fa6 0x2c4c47983c10cda 0x171c2d383c50726) (w 0x1d8c3de87cb032a 0x804163852f060e 0x1a9c3f4865510ce 0xdac1b486bf0cb2))))) (q (q (q (q (w 0xb340ed8ab306e2 0x1fac50b833d0526 0x80c07484090ca6 0x285c3d640018022) (w 0x1abc36741e981d2 0x205c01f84ad14a6 0x142c201850d089e 0x26fc263846d08e2)) (q (w 0x168c1db819503d2 0x1afc1b4833d0002 0x1b7455982cd142e 0x196c43387eb0fd2) (w 0x174c20486550ca6 0xa4c10180e90a5e 0x204419440018022 0x7a626880e90fd2))) (q (q (w 0x26c2000c0010f21 0x18743d483298602 0xe4e5918174867b 0x1124215842904d2) (w 0xe6c048809900ea 0x3c0fa893900fe 0x13045ec83370512 0x1d2c390876306b2)) (q (w 0x5e40c581930306 0x3a408a811300aa 0x194a04cc33d0f7a 0xcf43de809903d2) (w 0x44c3f68ab28133 0x1ef45c9818b06d2 0x208c3a584b706f2 0x1e743e585a71382)))) (q (q (q (w 0x41da8a550132 0x4410180e90ba6 0xdcc0c088908003 0x600087728133) (w 0x285c19ec8770f59 0x1e8c4ec86530fd6 0xc143d4848301d2 0x80c0008011058e)) (q (w 0x11440de43058f22 0x77c268837d08da 0x1ea20dec293059a 0x80e24181df8406) (w 0x2421dbc4b71045 0x3c1cd807f048a 0xcdc5748bd90786 0xd64260884f13ce))) (q (q (w 0x186c02e87410eb2 0x5e40c5818300aa 0x3a402ec1150226 0x1fa40de8a48848b) (w 0x195432988670fd6 0x6f607484d1048a 0x1eb2122cb9306f1 0xda430d85a3172e)) (q (w 0x17432987eb1566 0x3a43b687a3037a 0xc140ef80110002 0x639687730406) (w 0x1ba440887dd1771 0xfc238401189a2 0x6f607782cd00bb 0x23cc31a867304c1))))))) (q (q (q (q (q (q (w 0x80e2608b8e83bf 0x102c21384450895 0xf0e2b98542860b 0x23bc1ff842b0a85) (w 0x14641b0840b060a 0x16542e4846712be 0x257c5a9834d0b26 0x16bc0cf84b70a32)) (q (w 0xc163c187410eb2 0x102639e8aa902b5 0x291c31e804f13bd 0x10c41ff44158a3a) (w 0x23bc1ed853f0a76 0x16542e585c908ce 0x1052214c51d0b16 0x1e0c3a08759033e))) (q (q (w 0x2b42348305860a 0x131c00080b70bde 0x11a4245442b89ca 0x2b2a215c42b088f) (w 0x164c2cb85bb12ea 0x2a8c1518aca8897 0xfe420883630aee 0x179436d82431552)) (q (w 0x12ae2f7844b0bd2 0xe9c2fa85bb1495 0x1fa440884ab06d2 0x20842da87370dd2) (w 0x1cf43a5873f03e6 0x20444b5844a874f 0xb92225c5bb0fd2 0x105c23381650b3a)))) (q (q (q (w 0x112c1d085e50822 0x257c37483ff06c2 0x16d42d784ed09d2 0x1e0c3ac88f70a26) (w 0x17bc23483050f52 0x2b425b8201016e 0x1ea4410879082cb 0x2b429083a702ca)) (q (w 0x5921d3c4b7016e 0x1f0c3cb87471042 0x10a42f44165816e 0x12dc28e83d10812) (w 0xf942b388368813 0x10a2255ca471572 0x10bc00c44bb896e 0xc143c18759148e))) (q (q (w 0x17a42f780b70812 0x11a428e83d10976 0x2b425b83a702ca 0x115c4d040198002) (w 0x97446983ff0426 0x2ae40ad863d0862 0x56e28e85af148e 0x56c3c688210f01)) (q (w 0x130c1a688ef0032 0x102425d85e90bca 0xe9c0b2851d07a2 0x2dc2f780ad08d2) (w 0x11c200cc4b70002 0x11345b1415b86de 0x1b6c20884671546 0x112c25584c10bca))))) (q (q (q (q (w 0x16d437487e91022 0x1ef43a285af03e6 0x2dc05680190f0e 0xffa00cc42b0002) (w 0x2e6c3d4416587b6 0x44402c8170860b 0xc12088c0b10172 0x7dc48e40198032)) (q (w 0xe9e281844686df 0x4340b840198032 0x5c605880b901ce 0x1b9a1e8c0b70e81) (w 0x67c2f78469082a 0x56a204c4c707a2 0x11c20adc1f3021a 0x5c431a8117006e))) (q (q (w 0x1fa432d80b10172 0x1ba437986a90286 0x1fa4408815b0b6a 0x10243c885b50dd2) (w 0x102602782da82b7 0x56c3c888210eb1 0x642f786250f06 0x6618287a90002)) (q (w 0x11c4249842517b9 0x134405880b9021e 0x38c2728266821f 0xbac3f28afd02b7) (w 0x157425d430583e6 0x2bbc0d985e912be 0x1e1c58584c1082b 0x2e6c1da83050e7a)))) (q (q (q (w 0xf62182c5b50dd2 0x2b418244258366 0xc1600c8001016e 0x2a0c13383971655) (w 0x39c0868b6c8857 0x1ba43f480b10172 0x12ae2da86f10e56 0x2ba2182c3a70609)) (q (w 0x5445448609072a 0x6cc24544bb86b2 0x17a42ca84670976 0x1d2c1ac84c113ce) (w 0x2b423483050f1a 0xc1600c8001016e 0x4b6175812d1535 0xbac096815b0eb9))) (q (q (w 0xd642608bb703e6 0x2dc05687870e8a 0x64182861d0002 0x10aa096c5b50dd2) (w 0x20443f481f305d6 0x2dc39e8b9d09a2 0x2a220adc5b50dd2 0x2a0c4f583950792)) (q (w 0x1fa40f982eb0896 0x13041ac84d11022 0x1c4c23087508857 0x11340c9818308ce) (w 0x2f4c23681170062 0x2e405684ab021e 0x1fa4379865b0162 0x13442da86e91022)))))) (q (q (q (q (q (w 0x14bc215854f0982 0xd642da86e9015a 0x1c5c23087548857 0x11340c9818308ce) (w 0x2f4c23681170062 0x130421584ab021e 0x2b4297815b06b2 0x1bcc32d80b10172)) (q (w 0x16d437488110fd2 0xc14000812d09a2 0x663b987a90032 0x2bbc2f484bb14e5) (w 0x13041ac861d0366 0x1a5450b8790821f 0x1ea407485b50de6 0x4b4190877c825b))) (q (q (w 0xd644d5412d8032 0x122c25b861d0e82 0x19d401a811702f2 0xb3432d84690402) (w 0xe0c1b4829301d2 0x56e37986951566 0x6ee0df81bb1279 0xc941ac82af0e72)) (q (w 0x18745c141bf8526 0xc8a182cbb70a06 0xc1426881bd0a9e 0xdf40ad8309037e) (w 0x2acc36f83690706 0x1ba434a86410fd2 0xa4c16385b50de6 0x6fe05880b9016e)))) (q (q (q (w 0x13041ac861d0829 0xc8c01f8ac4860b 0x134407487e91476 0x1a5438687be8643) (w 0x3a42f78ab3100a 0x2f645a8441589a2 0xc401a800f022e 0xc45ac442b8cea)) (q (w 0x17c42338029001e 0x1a542c1844d0e1a 0x10ac16687b10636 0x1d8c0ce833702a2) (w 0x194c20a8383070a 0x134414980e90642 0x14bc10083050f7a 0x109218dc4c106b2))) (q (q (w 0x111c190c3590c3a 0x1d2c260831b0612 0xb1c056852f037e 0x2e405b8019025a) (w 0xc8a00cc0010162 0x1fa40748a3b00ba 0x6600c877280bb 0x4b639e821b0e89)) (q (w 0x2a8c51f802502d1 0x26ec07f8a670b36 0x2ac417981f30eba 0x18643c383cb150e) (w 0x20443f4848308d2 0x159c47b853c837f 0x1344238849307ca 0x20443f48201037e))))) (q (q (q (w 0x86e5588a86837f 0x2b40df80d90f06 0x289c0058aa6837f 0x147402a8a3f02d2) (w 0x6542f681170b36 0xbcc3c881f30436 0x6452a85ef08d2 0x2f243c1821b01b2)) (q (w 0x6400081bf0ca6 0xc6e268835a837f 0x13043a28913025a 0x2dc24181bf093a) (w 0x4b600c8a550002 0x24120dfcbc90031 0x134424985671386 0x240a191c8110fd2))) (q (q (w 0x1d043ac84c1114e 0x2dc2c68b9103ee 0x1db407184d11022 0x4443b643238646) (w 0x194c3508195022e 0x1e42088c3230f22 0xc8c350811102e2 0x4b400c80010f06)) (q (w 0x186c1dd4111837e 0x13045c885e8825b 0xed4096873d1616 0x2f2440884d10c36) (w 0x12d816e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9335092931777203462164),(3,220453289377796),(5,963857191877664901),(8,113949781466451338357882935),(12,626472621802425019665935425561),(21,810742502202318997),(22,8707894651362471190696),(28,4685909879624235917343),(36,1819489987679600669),(41,59847953106111429574983815),(43,10330320810210796642311),(46,8376949633909195151582347344945156),(50,62870046267194771252543621),(59,5132021624519178293436285780730004),(62,515044718053547161499015979150),(65,74357461319992923332534415),(66,855784545856987271),(76,26296534923593984560586777),(84,100067639189659),(85,100615985537171),(95,1918587496001439842308),(96,1031423831812808851),(100,55616823422432118175875205),(103,1121523314164293729),(120,16321605477540953281576964),(135,9335065917328345768084),(136,42041521078739790372301717363298312217),(145,554659403773521579766935830664),(150,562188512039649017548747876868869274673173),(151,66499000599473590939918484),(153,9371986446865275478185),(154,15200680120022714261529),(157,8781690611767021191318),(160,9408979015306290061469),(161,14906410433261427138592),(167,1711436586065633372),(173,2311192615357281324841591133344330520018715666551704535044),(174,1475820599486753849348),(175,9408979015306290364575),(178,125908712800453),(180,69822513563232643100893320),(182,29319919527921814218211350),(183,1819487788119474205),(187,77078097640790622163222678),(189,10330568523584068886553),(208,55616823417926319323906193),(209,9445872482559229943961),(214,869283249036443676),(221,421964591512933802090932610025685459812356),(222,103374594981762691779411975),(223,626467481985997647438026563609),(233,1062975419295572101),(238,421971238504781358268365899946335844483076),(239,551308944065778174971501659423508327874564),(240,4686036001304858779701),(243,1157564759124418752),(244,124830113842983000930181145),(257,1153060609606402205),(259,1108009767241474203),(260,1148554809681158351),(261,1148557009911996597),(262,140204578291884),(268,9335083926778918805640),(269,1121523313090568342),(270,6247229765579793089887425762836486),(271,220455974060076),(286,8707894651363545030829),(288,1387141674538803220),(290,9445881522749001408702),(295,1720444882952527919),(299,58337681405931764137042065),(300,105015844151468),(304,93702598165064096694992915),(307,8377207150223629689048501349703702),(310,122113313990051685577596960),(313,1860056473280430142),(314,11806208974138261053457),(323,106115355779217),(325,864788446912512165),(327,864796143695265936),(333,1396163716931960851),(342,1711436586065240109),(348,1540278906014556182),(360,345767763238335145307299757450892049375382),(361,63477573991950504935607605853692813374),(362,1022608292601824830011570839577),(364,1126035161940942995),(365,855785096552431766),(367,1022421581367271574),(369,37783433354935644281241632),(372,1121500773102297223),(378,19647258394216945212899348),(385,11806479192864883712025),(386,76473081499803379486138516),(390,299612320325443395514253123604),(392,1270082716897075218),(393,130870721258093759498174490),(395,9298023808193998979227),(397,15200689127221835259936),(398,69820152100722944894230553),(399,869294245496037512),(400,9335065932172424052893),(404,1153058409308233897),(411,8117414157133750182035),(414,139104932528254),(418,9408852893623251181725),(420,103915996954781),(423,1148524020670898357),(430,139100905971886),(434,7084252354570109820981),(439,633901773195632533370693804189),(444,16980353230),(447,1720444882952609823),(454,38083487868852574695555102),(457,549702807839382181699443204238),(458,106115691372716),(461,106115691282591),(464,105015642783903),(466,9408654724793481027741),(467,136349643186263),(468,77380661335251488196714671),(471,5192928284428498061084938158391454),(472,1144019871287582878),(475,1148557008704381121),(481,74357461319989076585472166),(482,96725429056282854917668884),(483,77682560577619534850367654),(486,1139511872942481555),(488,85765463941141),(492,77380587498735597725876384),(499,31133160660864922755940356),(507,224306412503116),(513,1585320401457225760),(516,7342659926432953974919),(519,1153060606586691772),(528,33551012273072582468943916),(532,626473528497010444405973524628),(535,14966907031),(546,123709689569425),(549,1022614341068124937100999770199),(553,1751949738842415122),(557,1139531116677685405),(558,1540298698834763846),(562,125909249327253),(569,113260906135695),(572,981886983952621719),(580,138555176222816),(584,1585320401255948368),(585,115465033918161135642271766),(586,122610379243724),(587,5152286701149998147341654684778638),(601,1396163717401862163),(609,9445872513899338244253),(614,12986944727639021322271),(619,12986944721041146249247),(622,1540281106178498585),(653,213861857525859),(665,619042261483807790925434208406),(666,77378373754333815486283921),(667,77380661164111953577377937),(670,130857387475110),(672,1148557009912176828),(698,77380661434359820144066734),(700,9445602261634255151261),(708,1878068121400131634),(711,950360688727212182),(737,1720444884026613847),(758,75264155684703895750516887),(764,106115557138606),(768,62870636662092569238446216),(771,1153061708313116862),(777,1720444885033345118),(783,1253496),(788,1033125766064871882756),(789,12987070831177568067609),(790,216055242866692),(791,19647332212727234408218646),(792,86867257270295),(793,213858904293420),(794,222652312633348),(795,224851335888900),(796,7748447747163028619411),(797,1121523316177813670),(799,314473646016451012195346997273),(800,3547445),(801,66497856833787026402869393),(805,3252501),(806,544953148775776276),(807,3318037),(808,633897540553135672388972970128),(811,3449113),(812,3514649),(813,3547417),(816,106115557081245),(817,3514653),(818,3547421),(819,30224768984008543076139012),(820,3547423),(822,3252517),(825,3252519),(826,30829305680793252013326340),(827,216057927548972),(828,3542193746400837730332),(829,12987007780782785044512),(830,191870819483724),(831,222105241501740),(832,224854020571180),(834,9076694401758298259591),(835,37783433305389451108917273),(837,2140029502323630850052),(838,1441187618913329184),(840,3137847),(842,3547447),(843,222657145061452),(846,3320765255821304053764),(852,3547457),(853,3763541157889266212870),(854,1787978535861379090),(856,3318087),(857,3763487110841554223108),(858,3318109),(859,139654017376430),(860,224307217989731),(861,8523251547150365327510),(862,762589200042650530362150666244),(864,1040455772025577638),(865,1040455772025577641),(866,1071983720276615343),(867,3449175),(868,3514711),(870,6247229764068414440926157362839558),(872,115767265224433358701256726),(873,1153061709319733421),(876,77378373727311667630702749),(877,9445872513899271258316),(879,11437553330685045284895),(880,9408668240540568223894),(881,100617462030469),(883,1867897),(886,3121529),(887,1445673074249875464),(890,100066161860671),(891,544971293066657824),(893,1711436586065633340),(894,12987070831177568362525),(897,19647258394216945212899336),(898,1148555909729329329),(913,702645111263600673),(914,711652310518341665),(915,833201119059836952),(916,1589822351347335190),(917,3514721),(921,125354527105048),(949,127008962322565),(956,77378373745326616365760657),(996,2548021),(998,1148557009912299708),(999,12618036870511105556559),(1000,126456051998774),(1002,1121500773102297238),(1003,1720444885033271358),(1004,14093884498192558907423),(1005,6383316631413488566420),(1006,1720444882952806462),(1007,28412966809682178847457300),(1008,28412966809682178847457288),(1009,1441249191900184608),(1011,12618009843414641926169),(1012,3383639),(1013,3383607),(1015,18740379584583234373206036),(1016,3416445),(1017,37782916796576829731733536),(1018,37783433354953239218593817),(1020,1108016365720461478),(1021,130857387319462),(1023,8744707058774215925929),(1025,13023973324872827199510),(1026,12655038443398636167190),(1027,633901169285962898889598427296),(1028,1540282755446104086),(1029,1396149973036736534),(1030,11437373172956055117855),(1031,1153061709319864540),(1032,3383679),(1033,10330415389651463372805),(1034,11363464594523139842073),(1035,11363568183911840456729),(1036,76473782489603825087250604),(1037,1148557009912430812),(1038,983064),(1039,2892061),(1040,4686017978110256078873),(1041,1148557008704340161),(1042,3121473),(1043,1148557007965921461),(1044,29319919473864323226796049),(1045,38387896273767753061204000),(1046,38387896242242555669512224),(1047,1253472),(1048,9408668240539762811030),(1049,9408668240540568117398),(1050,1445688469291941924),(1053,38388006882169101775986713),(1056,57429843203460139597349006),(1057,6936804533563708219540),(1058,9335092958717990576297),(1059,1387190602537803812),(1061,3320765255823988736044),(1062,846777897163399315),(1064,9445872513898734166197),(1065,3088693),(1066,2531449),(1067,544965795038658580),(1068,9445872497403912134830),(1069,9445881522749001547998),(1070,1040432131384615062),(1071,140754468380829),(1073,6825997952930667626524),(1074,105015844151461),(1075,3416373),(1076,1265544484197122068),(1078,1071983718196240553),(1079,7010591510958125162646),(1080,140200551833772),(1082,1148557009912512696),(1083,140204713124024),(1084,1153058410314768553),(1085,3448953),(1086,1787959290313760772),(1087,1720444883154198590),(1088,9335052421375286984858),(1089,8523224521153614774407),(1090,224306882363473),(1091,115465033918152339079282710),(1092,7121271971001933283464),(1093,703187724824897537175839735820),(1094,7932928714643804045462),(1095,563017031751532604),(1096,215421214167891416914290016281),(1098,14020097521897922011165),(1099,11437553318590417354790),(1100,7121289990348647751840),(1101,115759333124481663594061846),(1103,139654017433777),(1104,103374594950228148538884118),(1105,37783433305411993916112928),(1106,37783433305410893599178784),(1108,1135033015347019909),(1109,1387141674270367780),(1110,828762948898160788),(1111,12618144956902162448454),(1112,125909249327237),(1113,1139547610426122424),(1114,1396149973036736550),(1115,62870636653085369849487502),(1116,139100905914525),(1117,38387896215219308503482400),(1119,9224412492627606724791),(1120,15385147558008749203476),(1121,1387176309222187044),(1122,11437553318590417379366),(1123,1711437685778513980),(1124,9408708773487305965734),(1125,828759099466383400),(1126,3800466176182080241686),(1128,626464157218722868461999202452),(1129,1108012517093875847),(1130,1585320401456857105),(1131,1022420481855627428),(1132,1022418282630906004),(1133,218254266122244),(1134,549700692145356836058130727057),(1135,549700692219197856098387468438),(1136,15301845101),(1137,10330613552982870114321),(1138,9298023808193663434908),(1139,74355948497810652302508182),(1140,1396149973036507155),(1141,1031427681043259561),(1142,563000535318634528),(1143,1040433780048076967),(1144,66497856896837421320347788),(1145,217707194990636),(1146,1711436585126035539),(1147,127004800630824),(1148,217709342736460),(1149,8449437547608159715461),(1150,9408830389920510238877),(1151,1031448573240516772),(1152,2531609),(1153,1867817),(1154,1867944),(1155,828761849185280148),(1156,1153058410314866857),(1157,38387453479834795660148768),(1158,15237582613718174720022),(1159,9664471121),(1160,14906410399176365350944),(1164,945860545741162898842087833651),(1165,1445673074249875476),(1168,2039894),(1169,1396146124611698710),(1170,1148557008569901247),(1171,15301525545),(1172,139101174472878),(1173,1823973793681547270),(1174,14093884498192089227295),(1175,544971293200875552),(1176,12987079838376621506589),(1178,9445872497403442348204),(1179,14093884489946423025695),(1183,9408979023552426025150),(1184,53199119357155448965939336),(1185,3579082729299630088217),(1186,1585320401323008032),(1187,869283249304879120),(1188,11437260579116945760281),(1189,1711437685778587708),(1190,38083524784860919274766366),(1191,38083524784862568542208030),(1192,1711436584052031547),(1193,115464222261428487545389103),(1194,9445881522747390484639),(1195,1396146124343336982),(1196,114859759342597481028755488),(1197,1711436584052072507),(1198,2515249074903823188992562502352900),(1199,633901773084911518938060529812),(1200,120960709066900),(1201,115465402853049207104331808),(1202,11806488233050628382752),(1203,11806479192865621934111),(1204,23386858736338801507992409703094841768152264843414),(1206,11437229051169768464409),(1207,1697874653382606856),(1209,1139547611432755384),(1211,1824027674583752780),(1212,122609975935006),(1213,38387896242242555669610528),(1214,123159329734855),(1215,12987070831176427241489),(1216,828759099802173573),(1217,1130504673687797908),(1218,7121271974300132548756),(1219,19647332235249081641074710),(1220,609138741169542762573115752582),(1221,38386973832963681350451225),(1222,255035295425001063863829135382),(1223,1720444885033402462),(1224,139654017458350),(1225,11437274089915626545177),(1227,11437445232199360462895),(1228,421967249968925371922678417641454482661380),(1230,995362044612689952),(1231,14020088513050138124341),(1233,77380661434351570652618924),(1235,1540298698834763798),(1236,29319919527919614859411478),(1238,37178048044889095121666070),(1239,309514329740872988338164072470),(1240,140754200355000),(1241,1121527164602957921),(1242,129757876101284),(1243,129757876101316),(1244,824246153117843588),(1246,9187519006128649724039),(1247,1148557009912316094),(1248,140204712665245),(1249,1121527164602982497),(1250,633902378470036933849577357485),(1252,9408965514402811355326),(1253,4612122917624860639254),(1254,12617964804669589348377),(1255,3088695),(1256,554009278781251606),(1257,544969643463712790),(1258,9224480049372071608498),(1259,10330415389651731947542),(1260,10330613566177009647636),(1261,103670074941846170930438166),(1262,1139547609687924917),(1265,2302073),(1266,1067452079008948356),(1267,1153060608667033757),(1268,1031445275040972933),(1269,1139548160517439645),(1270,140204444229813),(1271,14647165178680061501444),(1272,9187347846801680384148),(1273,11437553313092724842521),(1274,139100570427549),(1275,76775866384068991396659335),(1276,74357461301979076927676551),(1277,71637304344289428509073540),(1278,1148555910400819431),(1279,1387141674270367764),(1280,1387190602873348146),(1281,1585320401456799761),(1282,567034875600269069930091192456),(1283,11806208975238779346969),(1284,544953148775776264),(1285,11806488200064943775769),(1286,11806208974138932191257),(1287,76170776127303093832450181),(1288,127008962543780),(1289,11806488200064943972400),(1290,1153060608667254995),(1291,11437553318590417379350),(1292,138554371571901),(1293,38387453493361538668937248),(1294,1153058410314866869),(1295,11363464595622852796441),(1296,11806353092076257116189),(1297,12986944727638752886815),(1299,8523224525001905701000),(1300,7932955736241568268438),(1301,9408708772936409096342),(1302,8523224525002509721750),(1304,9372054001961546399910),(1306,846777347407683732),(1307,1031424932129874068),(1308,96718677692073663508422681),(1309,15237433991081509568534),(1310,9298190461722317652132),(1311,8523251547150365376678),(1312,1148548762367180998),(1313,1837528577726980174),(1314,38386715538020300621275180),(1315,1040457421293019305),(1316,15237433991081979469849),(1317,9445872513898734149806),(1319,15385147558008279416877),(1320,13909236889828251287559),(1322,1139547610426122409),(1323,1819489987679658030),(1324,1139536614974202029),(1325,9408879933363091505321),(1327,14093884498193632993367),(1328,6752269527285920596103),(1329,1040457420286337199),(1330,1950091627557322772),(1332,131404123218092),(1335,824251651548455047),(1336,15906668685),(1337,138003474841748),(1338,544968543817842724),(1339,62870599741582824055120008),(1340,62870599741582824055185553),(1341,11806488200064943783967),(1344,67102393575606632236302471),(1346,125357547167876),(1347,140754199961769),(1348,8744747577974843482260),(1349,761192459464155268),(1351,12617996332616565071891),(1352,9408965508355497320620),(1353,11363464594521126412293),(1354,1144031963700273247),(1356,9408965504507206557855),(1361,124809335308436),(1362,10330568530181138620424),(1364,864795044384989340),(1365,37480131907819716311875612),(1366,9076838540038265684103),(1367,1783478785128718412),(1369,11437373172956055117849),(1370,12618144951404268347417),(1371,1108016365720846375),(1372,1071983720276615337),(1373,117661570228361),(1375,74356870835014338048475289),(1376,4612176960270029504558),(1377,15237433991081509568537),(1378,103367843486942513972305945),(1379,1711437685778645084),(1380,1711471770773463141),(1382,103374594950219900188172295),(1383,69217054412140212074381445),(1384,12617996332616565317651),(1386,13909417040410885677094),(1388,11806353092076257017881),(1389,7932955736791659626649),(1390,1711437685778645052),(1391,38387453493357689371549721),(1392,1387177408666705956),(1393,15054128499941815599136),(1394,1711436585125765173),(1395,29319771904421380357472300),(1396,633901772789642017670159401105),(1397,30829748429675369062522886),(1401,66498188942734347585355909),(1402,103374594995273491332653087),(1403,14610114074992051601452),(1407,57430876234641815261855886),(1408,9076838540037124972679),(1411,1720444882952626235),(1412,9408695262138332397718),(1415,1148557008100139191),(1416,7010591510957521100935),(1417,1819489987813892140),(1418,626473226154834526316784754836),(1419,13909236889828251312135),(1421,7010591510957722427527),(1422,53199193144132843315757192),(1423,114859316620739711664037924),(1424,1040457421158785193),(1426,626464157218668824716580651153),(1427,14315123785353289572356),(1428,9445872513898734067886),(1430,11363649248705133297709),(1431,8523224525001905586323),(1432,1148554807130644649),(1433,544971292731105312),(1434,10847144917140509089798),(1435,1130507972356915350),(1436,8523251547150365376681),(1437,633902378470293669817414828225),(1438,1720444884831682607),(1439,945882908765622194161419010108),(1440,1000371018179327176932072103989),(1442,824246153117745284),(1443,76775866384068989785850022),(1445,1139536614974136489),(1446,10330568524683647590420),(1447,140202699489439),(1449,9445872513899271258321),(1450,8523224520603859189905),(1451,1148557009911980201),(1453,9408965514402811355295),(1454,14093884496541143916583),(1455,1441187619047596064),(1458,127004733988935),(1459,9408915964910768808070),(1461,77682892790150197620842646),(1463,74356280539203979342659716),(1464,15975272215088604815385),(1465,51510140578750918046434048998929317910),(1466,3456787022541827419344525176214846723932233750),(1467,100617327526020),(1469,10330568530181138620436),(1471,1328615222764298316),(1472,564556275143456272935235666085),(1475,252563344687385440337195581444),(1476,9445881522747994398879),(1478,1585320401457127441),(1481,9445881522749001294014),(1482,12617996332616565317663),(1485,1376377),(1487,8523251548799699968166),(1488,7121280983148990349448),(1489,8264843959344669401113),(1491,71635791567149200395419796),(1493,1148544913941913775),(1494,10330469431197724491796),(1496,97019507005258390101475335),(1497,224854490431537),(1498,9334881263145949929620),(1503,9408879910273145995433),(1505,126455917781044),(1506,1884281),(1508,2039904),(1516,8117414157133615865989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2712966,get4 s2712966 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2712966 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6bc0bc88d50e35 0xbbc1ac84c107b2 0x4b436a87830e82 0x186c05b8bc909a2) (w 0x44600080190222 0x285c4ed8691110d 0x1e42096c4d106ea 0x5c6074812d14aa)) (q (w 0x1fa451d8b871589 0x270a191c4d101d2 0x2a241cd83b304ca 0x1c6c0d78ae912be) (w 0x106c191865311c6 0x1724233840f07fe 0x279c2f485950b96 0x1db43a084c106b2))) (q (q (w 0x4b40b887910c36 0x17bc056852f037e 0x2c405c80b70032 0x44407482c70002) (w 0xedc3a240198ee6 0x43c3c741118e9e 0x43e08889c10f82 0xc82096c2930375)) (q (w 0x13043e083050612 0x1eb2088c1111382 0x5043c141718032 0x2e24101414182e2) (w 0x268c10141bb8b8e 0x6fe2e384c10da6 0x2dc3a081410f45 0x1bd45b841418002)))) (q (q (q (w 0x1e442da815f0de6 0xb1c26087ad0f52 0x1dbc13f826882bf 0x2c9409685710102) (w 0x6441dc871f055e 0xda44c9875d02f2 0x76c559837106d6 0x4b614980e9059a)) (q (w 0x18d433a8a5704d9 0xdc40968117159a 0x19043f48ab3059a 0x1ba435486950cb6) (w 0x1f043ca85b50de6 0x3a4149815f0f7a 0x2c405c852f0282 0x6405b87410982))) (q (q (w 0x442096c001015a 0x2b4096810f058e 0x6600080b70032 0x9a2087cacd0ce9) (w 0x7bc13f8081075a 0x4460cd8b250ae2 0xf4200cc3a70031 0xf42096c60d037e)) (q (w 0x1e520a0c60d0376 0x2663ae87870132 0x57e1fc83fb0a01 0x18344e185710405) (w 0x2640af86db0b8e 0x17a4192834d075e 0x5043a084c11382 0x5c42e3860d025a))))) (q (q (q (q (w 0x405b84690906 0x1dcc000c0190b46 0x9e413886748033 0x285c50988c501de) (w 0x119a04cc6950d52 0x4b6205840d142a 0x136c0a0c44f08d9 0x6ee00c872c82e3)) (q (w 0x1434498843d0d2d 0x50e0c781430806 0x2c920dfc45115a1 0x1144236426d8336) (w 0x22ba078c62901e2 0x1f742fb81db16ca 0x1fac3f48811112e 0x2072182c37509a2))) (q (q (w 0x130408843098b66 0x9e413d87128223 0xbc40798b2e8643 0xc8e24281ba81e7) (w 0x24a147c3b1051d 0x7404c435b80fe 0x190414989ff055e 0x26634a8a1701d6)) (q (w 0x257a075c3950d75 0x112a1d7c0cb0982 0x1d0426085e906de 0x2464500436f89a2) (w 0x3d42d781f30342 0x1c3c39b873d10c6 0x36406441a18e72 0xbc45308267001e)))) (q (q (q (w 0xb42064c8ef01e6 0x3243a888b901ea 0xd841a684690b5e 0x162c2c983c285a3) (w 0x4b45a9897d0246 0x9b453b827f0102 0x1d5438b88ef00d6 0xd341b082d10ed2)) (q (w 0x68406584c1075e 0x14bc04c8b8d0286 0xe428183b50c4a 0x1cac37986410d52) (w 0x16d437488110de2 0x3d44b4412389a2 0xd341b080c90ea2 0x1344281846906de))) (q (q (w 0x32626080cb0dd2 0x11244be85730a79 0x1ac1368a77025a 0x1da43aa871700ee) (w 0x68406584c10192 0x14bc04c8b8d0286 0x190435480390a06 0x2044378872b0de6)) (q (w 0x48c26885b50dd2 0x1de28183b50c4a 0x266089890113fd 0x44a064c38115d5) (w 0x3a40c580b710d2 0x202415841238526 0x195432988670fd2 0x2bd2096c0b70226)))))) (q (q (q (q (q (w 0x167a0a1c7eb0fd2 0xbbc43b41a188ae 0x119c05182a885a3 0xac23340a38b3e) (w 0x3a404c402b8a56 0x7e41f785428133 0x165c15e41f98ae6 0xd4c17b8851039a)) (q (w 0xd4e2a487a6869b 0x221a1b0c4a50a1d 0xe1407688050da2 0xebe0c28a2286df) (w 0x2d321d9c1430daa 0x3a43c143b78316 0xeee0df86288773 0x14e21e1c72b11a9))) (q (q (w 0x13941b743cb8b5e 0xef413b8b1287a3 0x10fc1b0440f8782 0x106e33e84ac882b) (w 0x2a02212c4c11629 0x1284285442b80fe 0x11344f444478992 0x68e0d187608897)) (q (w 0x143428584a11109 0x32c53c8b2488c3 0x2d7a252c71b0e82 0x1a5c207804906e2) (w 0x85c0f789288093 0x29c08444ab940a 0x2e543ac410983ea 0x6ac55584a5089e)))) (q (q (q (w 0x1d04221871b087a 0x142c201843b093a 0x6ae5cd85d30a1a 0x129603582890955) (w 0x236a255ca370f05 0xdac33b44ad806a 0x12620a80488977 0x18da274c0e913ad)) (q (w 0x2572276c0b90162 0x100c238841d0942 0xd8227fc50d0a16 0x17c27f8aaf0882) (w 0x2bc46d862d0c8e 0x111c0244361802a 0xd8422880be8093 0x11b42388015006e))) (q (q (w 0x208a1b0c1170226 0x1cd2220cbc5133a 0x24943af44478376 0x169c49f839f0a96) (w 0x110426384d30346 0x151c2238b9b0c22 0xdbe1b787588347 0x16d438d83c30de1)) (q (w 0xbfc373836f094a 0x1eb45e287831736 0xdbe2a381a3088e 0x68c1b784d10f59) (w 0x196c27441a38f22 0x16d42a386f30e92 0x644e08bc30fa2 0x56a1b7c1a30216))))) (q (q (q (q (w 0x16d405c80b70162 0x1e2c3bd830d0f8e 0x8042d9836f0a8e 0x68c08580191736) (w 0x56c2a3879882b7 0x56e0d1810b0032 0x1aa421e80490355 0x143437487e90de6)) (q (w 0x56c2da86f10e56 0x102c29241a38f06 0x23420d5c449081a 0x1d0406581990982) (w 0x171c3ac80491532 0x1b9c28e8b4b0f06 0x68c26384cf09a6 0x1bcc37886a90e56))) (q (q (w 0x2f140ad8b9b0b6a 0x16d2024c547088e 0xc143d640118022 0x1e0c2da86e90526) (w 0x1dcc5e2804902b6 0xb3408781168093 0xdc434a865b0fd2 0x2e405886f30dd2)) (q (w 0xa4c18685b513a6 0x151c3c5877b01d2 0x56c024810b0032 0xd8200ccb9b0402) (w 0x7a440188050ca6 0x12607484d106ea 0x43e5e288450f21 0x56e00c8b9b0dce)))) (q (q (q (w 0xbec0608a8b0431 0x1ffc2cf40c18e5a 0x169c52d834b053e 0x1243d681998b8e) (w 0x1dac52c85270182 0x7345e28b210a3a 0x2e6c10085d30dce 0x640ad87830556)) (q (w 0x1c6c25287588033 0x12617f817d031a 0x4845028109042d 0x156c03d806b0512) (w 0x10a40a8814b13d6 0x1d0426080cb06b2 0x2d2c3c882ff0092 0x43c28e876b0376))) (q (q (w 0x2e6c2348bc50dce 0x1d62024c01902f2 0x1dca035c71b0222 0x18942f4832500ee) (w 0x32c214806b0f5a 0x2d2c06087410982 0x16cc373851d0ed6 0xed40bc82010a06)) (q (w 0x2f140c28197031e 0x2e6c00c8049032a 0x1ccc3b580c080d7 0x6545e2806b0376) (w 0x665cd80190092 0xadc14b80e70ccd 0x2dc1588113078a 0x190432d86a90666))))))) (q (q (q (q (q (q (w 0x462024c5b50de6 0xccc05b80491526 0x16d437986410cb6 0x2e841c78b9e8093) (w 0x214438813280d7 0xfcc027885d0376 0x291c28e84311696 0x645e286e71572)) (q (w 0xaa00cc4691736 0x115c47e402b847a 0x2c6c5a2886e80ef 0x1d6417386e3126a) (w 0x1e0c3ac83a10f06 0x39c1f48470810b 0x4262288a8e8183 0xd32024c1890091))) (q (q (w 0xa5410e410f8c3a 0x56e25587728223 0x1ba20bec37505a9 0x274314418d84e6) (w 0x17ac29182c28347 0x6600c87a28433 0x87600c83231789 0x234c3fd825d0425)) (q (w 0xa7c00788ef044e 0x1d02109c5910542 0xc941af86a1140e 0x56c10c837502fa) (w 0x1cb43b582130852 0x43c1558791090a 0x149c0cc87ad096e 0x2c845a58019039a)))) (q (q (q (w 0x1b9c28e8b9b043a 0x9ac17a415b978a 0xaec042821101d2 0x62405683250bc6) (w 0x2d32042c0d30e82 0x23ac3c1817d0ca6 0x1d040fa8189010a 0x2b406380d3001e)) (q (w 0x6643d6882102b6 0x149c242872d0f22 0x8740e68b21021e 0x12dc5cd876b1696) (w 0x2f14373851d0032 0x18fc4ed89a68033 0x1c3a042c4d101d2 0x17d2087c18f032e))) (q (q (w 0x23ea0adc5c506fa 0xd04451419981aa 0x8660c58213894e 0x210421b8041010d) (w 0x7f2043c11d02e6 0x14629d853900a2 0x85a0b9c47d0f41 0x2cf20fec98100da)) (q (w 0x12c403b421d870e 0x8f61a0812280ef 0x9762b783ed1481 0x44a139c341143d) (w 0x18dc15dc117002a 0x1a943f5865711d2 0x22c28642d58d42 0x292432986d5022e))))) (q (q (q (q (w 0x12b408b408b81d2 0x196c47482cf0576 0xfdc4bf86dd0d2a 0x23cc340808b099e) (w 0xefc19c832b04de 0x22e07489cb077a 0x45c4bf80350d39 0x23a416784cf0576)) (q (w 0x1fac52486570e56 0x22c35086a50d4e 0x3c2045c0e91396 0x236445840f18776) (w 0x273c4ab426f83aa 0x1a2a182c92f0b6a 0xaec08b8299006a 0x196c18282cb059e))) (q (q (w 0x16d4379869511d2 0xe61998038860b 0x7dc35d82650275 0x27c08343238442) (w 0xd361798a268697 0x8545378069001d 0xd7e07982f103e6 0x210a1b0c33514e9)) (q (w 0x15d21b7c2f70bf2 0x19e21c3c5a10c1a 0x6441e0438f880e 0x1ad425443c384f6) (w 0x101e08188dc87d3 0x14fc29c82630aed 0xf5c38283d28817 0x1cc0a344298c0e)))) (q (q (q (w 0xcfc0e088c2886f 0x16144474441855a 0x115e2c1846e888f 0xd9a0d0c5cd0341) (w 0xd9e18a8221073a 0xe762ed88250d19 0x121643387f1163d 0x6fe1308b7f037d)) (q (w 0x143a252c0611105 0x10b404844ab8946 0x10b60d780918136 0x3a44558901022d) (w 0x12de1408660895b 0xffa27fc0b10ce9 0x10b625f84b1085a 0x140625f84b107fd))) (q (q (w 0x8d611a822f0ded 0x51a288c51d0d81 0x11c2053c09f014e 0x108c355415582aa) (w 0x148e14983608a33 0x5260a4831702a1 0x59218bcb730595 0xff426244f389e6)) (q (w 0x26b441544c587f2 0x286c2c0890a8a57 0x33c55d88888a73 0x17ec20586230aee) (w 0x33e21a85a30b6e 0x4ea29ec6510c05 0xc8e23b83230d6e 0x1f5a06bc00901ad)))))) (q (q (q (q (q (w 0x158626880e91136 0x12de36c84b70ef1 0x81c2cf84990ba1 0x158e4b785b48933) (w 0x17ca045c1950115 0x1f3c425456d86ea 0x16d44e8818c8af7 0x17da0c6c38501c2)) (q (w 0x2e4a2bec4d906f6 0x2cea2c0c5a9124a 0x16022c5c6110b52 0x60c28645818c22) (w 0x13640c6458d89b2 0x101e0cd8406831b 0x16c415280fd05c1 0x212c19c83888b2b))) (q (q (w 0x17d44c78255160e 0x172634b869f0b7a 0x23c206bc00d01ad 0xa0614082870cc2) (w 0x216a2e5c3e112c1 0x171c3028a4b04ca 0x84e2de82128bbb 0x9622f0c2650aed)) (q (w 0x215a12cc3150472 0x178e40980b9002e 0x66c143839115fd 0x1cbc05b8742850f) (w 0xdb431943918eea 0xb5c31c436d86ee 0xb9215fc29d057e 0x16bc0fb86c504ca)))) (q (q (q (w 0x8345a386c085af 0x147414e84590b3e 0xdde11182250b5e 0xc641bb80c7057d) (w 0x16bc22c859f040e 0xb0a103c29d0a3a 0x149c12182bf818e 0x14740fb822703a2)) (q (w 0x178218cc207053a 0x294172859f0bfe 0x1b04218829d013e 0x16bc28e83190a76) (w 0x149c12182c2814b 0x3f41f942c383a2 0x294161822705ae 0xc64360853b0862))) (q (q (w 0x14742d7800d040e 0x22c400740a5853a 0x7ec0eac00f03aa 0x16bc052851d0a76) (w 0xb0c22f8528840f 0x17fc438859f03a2 0x13c16b82e50d6e 0x14740ea81fb0d82)) (q (w 0x81c2d780a5053a 0x16bc1f88b00814b 0x756377868c83a3 0x81e2e883fd0aed) (w 0x6862b781a107fd 0xb0e00781fb0a21 0x157c16bc1650a49 0x180c1518571044e))))) (q (q (q (q (w 0xe6430b8b3705ca 0x89a172c51d0b5e 0x28445d581c902ee 0x145420c41778b5e) (w 0x35c0158079029a 0x21c423381370abe 0xb6c2c788310546 0x12d40bb830b0d0a)) (q (w 0x29428e85af02ca 0x7ec1ff804f05ca 0xae00782c30906 0x59450889e5136d) (w 0xac245821b00f3 0xb0c02783f1014a 0x27ec508402b801e 0x35e28e816505ae))) (q (q (w 0x4de20b8413136d 0x204437986a9167d 0xcd42de899f0dd2 0x21920bbc6eb0fe2) (w 0x101442542c38546 0xf041de85db049a 0x2282172c95912b6 0x1bcc34a8037006a)) (q (w 0xb32185c6e90fd2 0x263a18cc2cb166a 0x9ba12ac7d704aa 0x344567426f81aa) (w 0xa060d7828086ef 0x26c049825b0111 0xe541758b388113 0xc1619c830484b7)))) (q (q (q (w 0x22aa209c33904e9 0x190419f8add0466 0x105e37587f10de6 0x176220cc22111c9) (w 0x53a22cc5bf091a 0xd0440a414f8b7a 0x122e2a287a488bf 0x3a44e6851908d9)) (q (w 0x105e20b85b4891b 0x1bda25acaa30a51 0x14c42494515866a 0x85c18f88ee8a33) (w 0xc8c55d431f85ee 0x1fec3618ba10862 0x2cc4179859b0546 0x13c24b432383e6))) (q (q (w 0x10c4041826507e6 0x201c14640838d6e 0xf5c1e982390a7a 0x13d430242398732) (w 0xcc185428d8b9a 0x18dc55784608617 0x223224bc0bf11b6 0xd5c4e244f5853a)) (q (w 0x1ae0f9806a86af 0x13241fb88850955 0x952255cae3099e 0x134441d452589a2) (w 0xcac14c89868a7b 0x1cac16a84aa8533 0x18bc35381e305ab 0x654074827115b2)))))))) (q (q (q (q (q (q (q (w 0x3a416a86a68b3f 0x17460748bb085ab 0x1fac3f482b90595 0x134c39483ae8573) (w 0xebe1ba8a208597 0x74a2f2c1c906bd 0xa1411d806d004a 0x7242f28211144e)) (q (w 0x7cc523804f177e 0x89c10688be804b 0xb96172850e83a7 0xf9a2f2c4a70676) (w 0x10142ea45e78576 0x179a202c4a30a12 0x60c3f380e30212 0x38c23845e789a6))) (q (q (w 0xd1425b82388bd7 0xdc431942398c2e 0x12de0c785e4868b 0x283407081810609) (w 0x7fe02281fe860b 0x100c286822d0841 0x15f4127887f06fe 0x1aa4408872b14f6)) (q (w 0x24bc37986e90de2 0x1dca0c2c37b030a 0x1aa4182422d8bf2 0x1812127c5b50de6) (w 0xb12182c5a70b9a 0x2bda210c8d708ca 0x193c05e84b306e2 0x740e1866f0cda)))) (q (q (q (w 0x3c60de80f08afb 0xa0633082811639 0x1e82097c4b1025d 0x59450844b18032) (w 0x28b401281328bcb 0x2b12012c1f3147e 0x31400741338a62 0x160c45d40c581a2)) (q (w 0x211a2f9c4d11352 0x1a443ec45f58372 0x129c22345fb93e6 0x1aca223c45f0682) (w 0x100c20e80370bce 0x134c4e587e70a1a 0x1bc439586e90fd2 0x1bcc32d82bb022e))) (q (q (w 0x214c22346098306 0x3f400744478b6a 0x10c16d40fd820a 0x16f4447460f808a) (w 0x2b7411982b68c33 0x643d94233867e 0x19dc34c83888c3b 0x189630a85768713)) (q (w 0x75c28e8a3d1421 0x15dc21c88b683af 0x2e9a2bbc2211322 0x90e3ed85270486) (w 0x10260fd84091379 0x18a628e81d10f41 0x117c3ac80770e81 0x1a8c3f488670fce))))) (q (q (q (q (w 0xcd40ca868d0d42 0xac405886cc8c5b 0x18b6316876c8c5f 0x1e210dc5ed0435) (w 0xb6410385cd0412 0x88c110851d0b46 0x1eaa03cc0a503ae 0xfec0d082910c5a)) (q (w 0x18a41f286b70056 0x1e400789bd07de 0xc2408581d70442 0x2943b985a30436) (w 0xae23f851d1366 0x20d2103c5b70c09 0xcd417183c10b0a 0xc8439681950f56))) (q (q (w 0x28440e781b90aa2 0x26dc24380a50ee6 0x20ca148c02b07be 0x11cc0b08167040e) (w 0x1674148809b012a 0x74c10688710516 0xfcc29f840b03ee 0x157c0e7802308fe)) (q (w 0xf7c0d589b71422 0x14742d183f9026e 0xac00483b50a06 0xae015851d1152) (w 0xac04ac1bb0f41 0x1e0c243847f014a 0x1e4007402b8f22 0x1adc1fc89bd1152)))) (q (q (q (w 0x185430d851d0c4a 0xfca03cc2ef1362 0x15cc132863b0812 0xbbc23f807903ee) (w 0xbbc191802480f3 0x14744d9802b00f2 0x6ec31140258f06 0x945e4402b8f5e)) (q (w 0x1b0c23b821a804b 0x17f416e80798b36 0x7cc17985a316d6 0x1e416d40a5950e) (w 0x7cc17985a305ba 0x4de48d8ad880f3 0x20620b0c0950c45 0x2ed415e8463046e))) (q (q (w 0x964241862302c2 0x7cc17985a3078e 0x164c2f083f9150e 0x99435b86c30b36) (w 0x11fc01280a500f2 0x8fc1e4809682c3 0xc5442141678762 0x27c0b3822703b2)) (q (w 0x10c036800f01f6 0x5844c08211042e 0x10e44c88a8703e6 0x1b0c2cd8a2d0bc2) (w 0x29403c82650d6e 0x192021c2f3004a 0x85c007828f004e 0x46c08e80f700d6)))))) (q (q (q (q (q (w 0x10c1af80f301ea 0x10e4361859b145a 0x9942f086b71322 0x1e40f982f3014a) (w 0x9c049828e8087 0x4745b7806b042e 0xd7c07980f50236 0xe4409b402783e6)) (q (w 0x6ec39280658e5e 0xda424186230056 0x2a1c1e3826b00f2 0x79a035c5a303e6) (w 0x29c03587930376 0x7641a6808f011a 0xa3c1d8809f146a 0xf1c06c800b020e))) (q (q (w 0x9642d181f3150e 0x43c032406b80f2 0x120c311802b0376 0x7c48381470f22) (w 0xe845b7802100ce 0x3ec0b5816302d2 0x9ac1e3825900d6 0x3641b48a8703e6)) (q (w 0xfcc2138433004e 0xbcc03c804f08ee 0xf340f3401f8b46 0x188a015c2f300fa) (w 0xac28b81b7079a 0x3ec0b3825b03b2 0x260410881fd001e 0xbcc2d18027003e)))) (q (q (q (w 0xfe403c8a8703e6 0x11dc1f98433084e 0xa14036401f809e 0x7cc179834d0422) (w 0x45c2428654804f 0xae3988489066a 0x1963d082cb0eb1 0x1e4403281b90055)) (q (w 0x1f6c10b817900aa 0x12742628027046e 0x3c1f180f308ce 0xfe41f281f305e6) (w 0x71c1af402787e6 0x9c3b9400b8016 0x2c007809f120e 0x120c1d183ab08f2))) (q (q (w 0x7c5988a9110ee 0x166406c83f307fa 0x10bc02784770b26 0x21b429d813b0ff6) (w 0xbcc0f980790086 0x3a005c0250b46 0x2d5200fcbd9066e 0xd5433081ef1702)) (q (w 0x188c14484a5003e 0x185419440278b6e 0x2e00587828057 0x8e2021c3390d01) (w 0x9448140658366 0x12aa005c00b0eda 0xe641ab40258c6e 0x1b61cb8b1080d7))))) (q (q (q (q (w 0xafa03cc0950f55 0x13240a0407d8542 0x23e17c8984811b 0x24e0f7827d0421) (w 0x1dcc047c0d3011d 0xf6c50c8420812b 0x27e28e85271422 0x12aa052c9fd0c15)) (q (w 0xf0411580a78d02 0x219c39586a1055e 0x65434786930fd6 0x290c2ec40f3866a) (w 0x1fa422b8681133e 0x194c11584cf0fe2 0x12b438187e10caa 0x19d401a803f022e))) (q (q (w 0xdc41b580f3059a 0x65407483351122 0x1eac05c80b10526 0xaac000852f0402) (w 0x3ce3c8800b0216 0x168c2b784fd0149 0x100403b83fe814b 0x132440b86970e9a)) (q (w 0xfc3ef89cd099e 0x19dc05286710632 0x80429787651626 0x42c1558001032a) (w 0x50c3f4865510ce 0xdc41b48293059a 0x194c3f58ab306d6 0x29600580e913b2)))) (q (q (q (w 0x294083c33513fd 0x196443386a7078a 0x3a407989d90caa 0x1e440ca87ad0016) (w 0x196c36e80a6814b 0x1a9c1de836b06e2 0x73404f40a78cb2 0x654053800a813f)) (q (w 0x29e00580e913b2 0x12ac34083710b3d 0x29c19580f3832a 0x3a44ec865b0dba) (w 0x9dc17a40a78016 0x2c07480a70672 0x6fc31b40a7832a 0x1cac2ed84ab0946))) (q (q (w 0x543f587e90fe2 0x1a8435186a70ba2 0x9dc2ab83c10e06 0x3a4100852f0672) (w 0x3ca087c1950016 0x174416a872b06d6 0xa6208dc1950d4e 0x12cc0ae411d86d6)) (q (w 0x45c56682bb0116 0x1fa436e86950cb6 0x65408e80f30daa 0x77c589408b81d2) (w 0xaec566808b06e2 0x1a5432d87e9022e 0x47407986dd0daa 0x80408780e9032a))))))) (q (q (q (q (q (q (w 0x1eac053852f0016 0x1e44052877316ae 0x22e3d6802b0f5a 0x2f2052c27b1051) (w 0x7431a40a784c2 0xac45968b1301de 0x22d4166829b055e 0x43e14986950c82)) (q (w 0x14d209bc373130d 0x35a09dc537069e 0x6ea06bc1a107f6 0x5062d1861b143a) (w 0x1dca016c23b0059 0x15343b640cd819a 0x5862ad82d682bb 0x5d20b1c60d0bb9))) (q (q (w 0x10da0b3c081075a 0x4ac0b383a50692 0x1fa424640c38186 0xe7422886a10946) (w 0xce42ab86370d1a 0x272c08e80f30956 0x16402d80e9032a 0x2fc102829a82cf)) (q (w 0x1a5432d830313b2 0x1640b386dd0d52 0x16613c80e900b6 0x196c19c86dd01e5) (w 0x47402c811703aa 0xdd42f94059832a 0x3ce0f4831a80b7 0x59e47087f50e81)))) (q (q (q (w 0x16e074819500b5 0x5a62b784f710b5 0x1420b5c5a310f1 0x14ea028c53b1132) (w 0x3a0bac53f0106 0x28c406a80c703ea 0x24c2fc88d706de 0x166c469831e8127)) (q (w 0x27c4007822504fa 0xd44069884d06de 0xbe401580930396 0x29a4028402b8b46) (w 0x27c411b859b053e 0x168c1a8808f079e 0x14617c800b058e 0x5b2047c0d30ee5))) (q (q (w 0x27a049c4c90942 0x1db204fc77305fa 0x1643b640d5924e 0x1dcc29789ed0f22) (w 0x2c18480e91792 0x34c02840598f5a 0x1e443ac8741033a 0x7a436a862b0ee6)) (q (w 0x14f41e8856106d2 0xc245e4805909a2 0xac3b940518016 0x13442de862302ce) (w 0x21e4045809f0bde 0x1dcc18485a300a2 0x24845e485d30a06 0x150425783fe8057))))) (q (q (q (q (w 0x2e24104835d1652 0x1dcc2e38759120a 0x22c3c883b30f5a 0x2c18489211792) (w 0x1dcc3d6860d13da 0x1e42028c02b0f56 0x1eac028805b0282 0xc24085800b1242)) (q (w 0x22ca028c02b1792 0x1e4202cc77305f2 0x1b5433d405b95be 0x1e4448681951316) (w 0x248407484d100b6 0x2f24184800b00b2 0x1b6c234815e80b3 0x2e242b889c301aa))) (q (q (w 0x171c0b585dd1652 0x1eac02c87ad0c1a 0x140c0158051093a 0xae2d187731792) (w 0x18342a084950bd1 0x449040518b8e 0xc24085802b0556 0x1661bc88228003)) (q (w 0x1c32f83110d0d 0x38406d80e50026 0x464089888b027a 0x129c34486590cc6) (w 0x2c149845f0682 0xc240c5802b016e 0x27e43e880a80b7 0x1fac166825115d5)))) (q (q (q (w 0x2c43f781130ca6 0x1c6a069c293000a 0x1d641948947004e 0x16c3a083d11406) (w 0x13442f780010556 0x7a436a853d0f22 0x2c01589210116 0x1274013c3090f46)) (q (w 0x120c3d1808b01e6 0x148449083090016 0x46c34640d582ba 0x10c406b40f3866a) (w 0xaa4110863b1462 0x400481d70446 0x2624006802b0556 0x168c28e892108d2))) (q (q (w 0x2502006c00b058e 0x1964471871b035e 0x76c02582cd0d26 0xb40798791001a) (w 0x2446981d70452 0x16c4e187411312 0x168c10084830f46 0xac14982ab058e)) (q (w 0x248407484690002 0x1e9428e800b0612 0xab4573402d81aa 0x1be436a84030a1a) (w 0x13442b0838306fa 0x272c04585bd03d2 0xb43b684830f46 0xc2449080e90056)))))) (q (q (q (q (q (w 0xa1c4a0402d8016 0x234c03f804d03ae 0x1c6c4c4800d0012 0x270c3a087910eb2) (w 0x62c0ca81830326 0x1e9428e84830f46 0xb1c2d182010a9a 0xc24005802b0556)) (q (w 0x5e449084690002 0x10e41c94009805a 0xda4067857703de 0xa240ba80830816) (w 0x1c6c2f785611212 0x270c3a087910eb2 0x6540c181930116 0x2c2d185030316))) (q (q (w 0x248423480010612 0xb45e4851d02f2 0x53a006c0090eda 0x9c0f4849d0df2) (w 0x1e9424187a30116 0x2c004876d001a 0x43d589210612 0x2617e87728003)) (q (w 0x1dca005c36b0689 0x62c295400d86a2 0x23e2013c4d101d2 0x294446d86cd0ab2) (w 0x160c2df80b30176 0x293c44789ff0bb6 0x1bcc32082930682 0x1172015c6eb0fe2)))) (q (q (q (w 0xd04015888f083a 0x1822016c6e90fd2 0x1fa408485b501c6 0x1722025c5b50dd2) (w 0x9ca026c7d7148a 0x61202dc9490f92 0x134c025407f89b2 0x20e1b9824e8097)) (q (w 0x161c14a824d0af5 0xf1424f8a390782 0x23043f486a70562 0x1954329865910ce) (w 0x1dca045c195066a 0x128c46040b38faa 0x1fca045c6550116 0x1dca05dc43f0aaa))) (q (q (w 0x127c45140cf8542 0x252c31740d58b7e 0x16f4156832f052a 0x62405b83c481af) (w 0x267c11588c281e7 0x46e19882350782 0x39406d80130c69 0x103c0898119027e)) (q (w 0x624354865b0cca 0xc3c0ab838c8027 0xc0c1de8bad04e2 0x196c35488ed0026) (w 0xcec0c48665027a 0x5060e287728027 0x1dca0a7c2c10ee5 0xb143b941578686))))) (q (q (q (q (w 0x31e063877282bb 0x1dca0afc2f70ee5 0xb9c3b9416785f6 0x5b614e877282d7) (w 0x1dca0bac2ab06c5 0xaac1834185839a 0x6ae1a487728343 0x1dca054c2ab0151)) (q (w 0x23643b941b786ba 0x6fe41387728377 0x1dca0e2c2e90ee5 0x217c3b941cb915a) (w 0x7561558aa8839b 0x1dca0ebc3a50ee5 0x27743b941d991d6 0x79e4fa877283bf))) (q (q (w 0x1dca051c2ab0145 0x82c3b941e984de 0x526155814883fb 0x1dca0ccc1990ee5) (w 0x260c3b9420189ea 0x81e2108772840b 0x1e203ec07d0ee5 0x4ec3b940798556)) (q (w 0x30e06187728277 0xae253802b0b69 0xac267802d0a11 0x129c2da86f10e56) (w 0x6ac32181d68057 0x6ae0dd8528805b 0x2ea021c32b0085 0x100c47c40bb8946)))) (q (q (q (w 0x43605c810d11b6 0x1aa0ebc591029d 0x258c425406b8c22 0x82e0058b268413) (w 0x2302106c07f0b69 0x1bfa10dc341094e 0x172111cac710f6 0x3a45618ac50a32)) (q (w 0x2e440887e909a2 0x1fa44088492846b 0x8e626e85e6846f 0x196439582bb0049) (w 0x155447a8942847f 0x30411f424f8946 0x207c09e423f8d92 0x1344249413d8a16))) (q (q (w 0x106a12dc8110fd2 0x1b24201870b0b86 0x8dc23689a90daa 0x99646684d10ad2) (w 0x8de2688569046d 0x822135c62107a5 0x128c24f822f12ca 0x267c0ca89530dee)) (q (w 0x1aa42de8335118e 0x1cac37488110de6 0xdfa104c5b50de2 0x16840b1422f89b2) (w 0x8ae11588aa82c7 0x78e1c181e31169 0xf645a803d1015 0xffa137c2ff0ed9))))))))) (q (q (q (q (q (q (q (q (w 0xf4575427b8ab6 0x19c41b884ba850f 0x1404e83191016 0x7542f440058526) (w 0x22d204ec5c70aea 0xe0c3f5881116ba 0x5de0bb85b483ab 0x14fa0ecc1d90ed9)) (q (w 0x5d2145c53b16ce 0x89402883ff0986 0x2e4c4df828d0442 0x16842e38001070e) (w 0x3ec1a540518c1a 0x2ce0e280b3001e 0x1fc437986a905c9 0x3ee378872b0dd6))) (q (q (w 0x1db2006c00d02b9 0x18c3b64175830a 0x185421489c880c7 0x71610a876c830b) (w 0x1af210ac2ed15b5 0x19041de80f3049a 0x1bdc37980330d52 0xccc2da85630c9a)) (q (w 0x740d14033816e 0x68e4e9803d01e7 0x8963918ba30e61 0x1d0a098c131001d) (w 0x169c0b4428d8032 0xa3e2e3858a82d3 0x10b200fc19b003d 0x169c145429180de)))) (q (q (q (w 0x21e08f80868517 0x29208fc1a50501 0x66c01640a58886 0xa06141876c805b) (w 0x1db2141c2850ed9 0x5043b641c7838e 0x9f613e876c8283 0x1db2142c2890ed9)) (q (w 0xc043b6428985e6 0xa6e175876c8533 0x1db20afc15f0ed9 0x1a43b6427f84fe) (w 0x19e033876c80d3 0x1db2030c0610ed9 0x5ac3b6429d85e2 0x7ae0f5876c82d7))) (q (q (w 0x1db20f6c1ed0ed9 0x7d43b641ef83de 0x7ce0f9876c83eb 0x1db20e4c1c90ed9) (w 0x7c43b641cf839e 0x59e0b3876c83e3 0x1db2004c0090ed9 0x83c3b642118422)) (q (w 0x85e10b876c841f 0x22a069c0db01a5 0x127c266408b866a 0xa7e0ba852881b7) (w 0xa862d781f30a7d 0xe5c0f9829b05b5 0xf3c0f586608553 0xa6c081839705b6))))) (q (q (q (q (w 0x16d437682088557 0x8ce11983888413 0x1bac3f8845901f5 0x1bc4395850f083e) (w 0x45400b82b281f7 0x165400742bd8172 0x2afa15fc29d00d2 0x26a160c5b1053a)) (q (w 0xb16038828300ce 0x158c379801714c9 0x2dc19985b50066 0x34423340178312) (w 0x2322019c45507ba 0x1aea165c1f30536 0xe5414d83f3009e 0x8425a42d58542))) (q (q (w 0x10404b40218046 0x23c00640238136 0x7ec0988226801b 0x18c4396404183ee) (w 0xf8403980408263 0x150c38d81510296 0x14740bf80ad08ce 0x16bc0d98159022a)) (q (w 0x1d0401d80370f4a 0x1e0c3d387a30f22 0x236c2a58325093a 0xaf41278add0baa) (w 0x11344258ac107ca 0x17ac0848809024e 0x38c0bd8ab509ba 0x1b7c32086690cb6)))) (q (q (q (w 0x24b43f486f30d2a 0x263c2b585670c26 0x95410f865f11e6 0x1bac3f885bd055a) (w 0x1ba440884e506fe 0xee3ac872d0b6a 0xec020c0190f55 0xda42cd82d28077)) (q (w 0x99c06c82db05c2 0x20443f485af03e6 0x1e44176854f022b 0x16d43748811125a) (w 0x1eac1e8878309ca 0x2f1401d87590032 0x49e0e782108077 0xaca0acc1c7041d))) (q (q (w 0x28aa0bfc0b1052e 0x22c207bc0f703e2 0x26320d9c51d039e 0x7cc15f41f784f2) (w 0xb84161821683f7 0x7ac113421f85b6 0x1b8443882a305b6 0xa940f8800e849f)) (q (w 0x72a133c8331062 0x1a40ac41cb82ea 0xa940e9800f0502 0x3dc0f9859b0b3a) (w 0x253207bc26f0596 0x5662a9844115ca 0x11b2120c32f0481 0x1fe213cc46f0846)))))) (q (q (q (q (q (w 0x3dc16581f30ae2 0x7cc28840f78b4e 0xace063800e852f 0x84210fc21f0389) (w 0x232a15fc2dd04b2 0x7b402282270282 0x13c413d880e808b 0x5062c0828f06f2)) (q (w 0x2c3c0358475049d 0xd1c051406b8536 0x1b6c40785e90822 0x162051c5c7037e) (w 0x6d409d405982d2 0x89c0e488fe8277 0x181c2e783ff0ae2 0x5a628e8605060a))) (q (q (w 0x1814140851307ad 0xea42cb82a3044e 0xe642d3829b0596 0x1160228210836b) (w 0x7b62ae81c90a4d 0x18e0318069001d 0x18d44884069854a 0x7c40828200849f)) (q (w 0x2ecc1fb410582d6 0x93e474824e8403 0x135a032c29b00c9 0x1414527427b887a) (w 0x1bcc32086a90236 0x15f407886eb0fe2 0xa4c37487e90d2a 0x19040838523003a)))) (q (q (q (w 0x95a078c5b50de6 0x62c20a4257850a 0x91c2068448851f 0x91e039809b0122) (w 0x3e414e81fb043d 0x7ee28e81d103e6 0x66c03982830135 0x18408080528137)) (q (w 0x1922029c3f103ea 0x1a5405e81a30016 0x1400e85b50de6 0x98446d40058382) (w 0x13c10f400b8ce6 0x1474288828b008e 0x2baa023c1f30b4e 0x43c5728583162e))) (q (q (w 0x19042a984410df6 0x16d437587f10de6 0xa4c1b0820b066a 0x20413f8268809f) (w 0x2f62b881ef075a 0x2a080c4111431 0x45c15d88f30616 0x6442098b33023a)) (q (w 0x1bcc32d86950d52 0x2512005c0e90b6a 0xcbc4a8410f8946 0x184033800e823b) (w 0x6464b3820080c3 0xcec37e84a701f5 0xdda07dc6f10e56 0x3ea0d1c7a5039e))))) (q (q (q (q (w 0x1bec08840fb831e 0x22040b083fe8223 0x171c1bc89d50152 0x8ec10841618a3a) (w 0xa9c11381c90a4e 0x17fc0d0800f13aa 0x14ec24083f10ae2 0x22d406c81db08f6)) (q (w 0x16cc37986951016 0x14740d984550b52 0x189c0b485b506d2 0x1b9c28e825d02c2) (w 0x11542d485b30f06 0x184402c4161978a 0x25842fa852880b3 0x2a44ea416982ca))) (q (q (w 0x16a40b485cd0936 0x1d020b4c51d08aa 0x1eac0b482730a02 0x9743c1816100b2) (w 0x1b9c240872d0a3a 0x58623e8855178a 0x11ec58483f116ed 0x5a60f985a901fa)) (q (w 0x3c2ff82a50a65 0x3f40b481d10a76 0x7cc37381b30a3a 0x2f1422a85a902c2) (w 0x1d6404187aa81fb 0x7d455640838f06 0x17344ea80cf001e 0x147412e852902ca)))) (q (q (q (w 0x3f437381b302ea 0x3f622a85a9178a 0x3f20b0c87d1245 0x147c05140fd8a9e) (w 0x12f430880590282 0x258202cc4550b52 0x2b437380a382ca 0x12f407089e30226)) (q (w 0x3f427b84f107fe 0x14a40e481d28283 0x1b9c5d5851d02ca 0x2c406f810c82cb) (w 0x37e0c18119022e 0xd92086c4810e59 0x5040414119866a 0x11545e281650f06))) (q (q (w 0x25e427d84f109ee 0x1e4408680fd0bde 0x1ac02c41418a9e 0x154011808880b3) (w 0x1d0406f81af00ea 0x1643d5844701b6 0x13ec487827b050a 0x50427b84f107fe)) (q (w 0x1bcc32d85ef12f2 0x1bc4395850d0876 0x16d407e84c7021a 0x60c4bc40238a9e) (w 0x5d42f240598bde 0x13dc2788bc50dce 0x3f408680590046 0x3f427587a30a9e))))))) (q (q (q (q (q (q (w 0x11ec21a85428047 0x7cc160858f0b36 0xfb42d6829d01f2 0x1ae0e1817e80b3) (w 0xe142b38ab715a9 0x1ba440884d9126e 0x22623f87a880eb 0x266206fc0e1026d)) (q (w 0x41c1b58277003a 0x28e41e089971156 0xcd435486950c82 0xa4c06f40e18526) (w 0x3f61d088e681bf 0x3f2086c4f909e5 0xb7c16d81ed03d6 0x5340508150826f))) (q (q (w 0x724123807300c2 0x6bc1428257072a 0x3142e5800e80e7 0x3c57989608143) (w 0x7440504141818a 0x6cc007414d8a3a 0x11542d689f902cb 0x1bc033811e82d3)) (q (w 0xaaa033c19d17b2 0x16b44fc411f833a 0x40c14086ba82ff 0x63e14d811f072e) (w 0xfb4007889f024d 0xa840e885950a76 0x49e2d8851d03e6 0x40c140827d01f9)))) (q (q (q (w 0x3f614d85b1023e 0x47e2de84d912f5 0xdd450b80e5049d 0x7061cd83d28343) (w 0x7020e4c263041d 0x7062bc819d0502 0x74614c86150b71 0x1e0a0e9c00106a5)) (q (w 0xa64144879103c2 0xeba0edc0010f4e 0x7fc46541eb8666 0x11f43d141ef8422) (w 0x2a6054849883eb 0x14ec110857305a9 0x14742d781f31462 0x1f5c12a838883ff))) (q (q (w 0x136c3f4881109ba 0x3a41498b748403 0x22e04581128417 0x4b60ca83330259) (w 0x88628e81f30a75 0x22a02bc19300ad 0x9f4330408b832a 0x89a0c9c5790382)) (q (w 0x29cc21241c18502 0xa60a881b30052 0x87a08ac29d0229 0x16bc0f982e100d2) (w 0x13041364069853a 0xbc1ee8448843f 0xb1403881c70122 0x15443f9402f8506))))) (q (q (q (q (w 0x246140856480e3 0x89e1a084a71149 0x8de11b83b90e59 0x8ee17785a512e5) (w 0x15141b481370f49 0x15a42a482890a72 0x409680d90f4e 0x1e4439684d10b4a)) (q (w 0x1d0410987ac848f 0x2243d084d10f56 0x194c27442138f5a 0x1cb40c582370f06) (w 0x43d3823b046f 0xe412387588477 0x62c11b823b0f22 0x1e843a087a70e5a))) (q (q (w 0x1eb43d480010112 0x1cb201cc2130f46 0x1e8c3a080390316 0x91404e40398c3e) (w 0x5bc091409d8756 0xb3420a81e50d2e 0x24c46687eb0dba 0x13a407486530cb6)) (q (w 0x1d62049c18b0526 0x48e26384d312aa 0x48c096809d0261 0x24c3c182d10f22) (w 0x43d3872d0e82 0x1e8401c860d0b42 0x1e8c30f87a90112 0x1e8411e872c8127)))) (q (q (q (w 0x1eac3a080890c3e 0x243c113409d8126 0x2d6c0c285bb034a 0x12da091c3ab05de) (w 0x4c35186d70e02 0x1d6409187910436 0x131c26484cf09a6 0x62c05b84a70bde)) (q (w 0x4fc00d80068027 0x1904332865f056a 0x37407380e30252 0x4f436e85850b82) (w 0x18ac06a8219135e 0x1cb405b818b0026 0xd0404487a10f52 0x2743c1861f094e))) (q (q (w 0x24c01c87ab0e82 0x1e3d484830f46 0x1ea2009c0890f41 0x43d3401b83a6) (w 0x16ec487882c8073 0xf642f48179035e 0x13441ac84c10c36 0x1eb43d087a30f56)) (q (w 0x24e3c880390532 0x24c3c889c10f55 0x6c04487a9000e 0x314225800e8127) (w 0x4dc06c80ff04ca 0xda41bd87590156 0x15a426081390a72 0x2143c184d1032a)))))) (q (q (q (q (q (w 0x169414485450f4a 0xe43d180850f06 0x9fc45c8858813b 0x29c45a9809681bb) (w 0x1440cd80dd0102 0x261c3ac871b06d2 0xc9426380df014a 0x206c14980e90406)) (q (w 0x171c30687cd02c6 0x13041da87ad0f06 0x1ea43d08007013a 0x14604981950112) (w 0x169414488750f59 0x1e84049809d00a2 0x1e8c3d480070112 0x1bc017814880a3))) (q (q (w 0x1443d5402f81a2 0x1ea4241801b103a 0xf840108a0e80a3 0x1b2010c0d1039e) (w 0x1b6055800f03e2 0xa1403380610521 0xe601c87a880cf 0x2b1415e808d07cd)) (q (w 0x1344084829301d2 0x2ac033806c8103 0x175c192807280cf 0x151424e857f0f4a) (w 0x1d640c1811f0b1a 0x1c6c040878300ce 0x1b1c39584051406 0x1c2c32d86410fe2)))) (q (q (q (w 0xa6438687070e12 0x16f4268879114be 0x1ea401c87a30ad2 0x19e0288013000e) (w 0x1eb4036c5a103a1 0x19e3c887a900ce 0x26420785d109d9 0x26e41334073866a)) (q (w 0x1274038852c8103 0x8601081cf07c2 0x243c2a280610345 0x151401087a480e3) (w 0xa24055808100e2 0x1a5c1fb80730f06 0xcd42e980070f52 0x133c264819500a2))) (q (q (w 0x134c3ac84d10f5a 0x65405d80130072 0x860288067066a 0x188c3c185a50b71) (w 0x174c2f781e103b6 0x3040124071876a 0x1b2c36e80b90162 0x65419a80e10132)) (q (w 0xe342e08110804b 0x8e4084824d04ee 0x1fa451c83c10182 0x1aa432d86410fe2) (w 0x2ec36e86d70daa 0x1ce0128335032a 0x2ac0408061005d 0x1442e980070336))))) (q (q (q (q (w 0xf02003c7a90512 0x2c411f86a70322 0x1c3ac81310116 0x1434285843d093a) (w 0x1eb4012878300e6 0x35401c871b00e2 0x4c05d8021014a 0xcd41da810b0f52)) (q (w 0x1e8c033819500a2 0x1ea4241881d0036 0x96c0998a3a800f 0x1eea009c4d10fd2) (w 0x8d4186401b8906 0x8600385b50dd2 0xcdc05181f90141 0x14740f684c111a2))) (q (q (w 0xf52012c5ad025e 0xe6c25f807b050a 0x2a4121814b028e 0x11542d680250c42) (w 0x14740d980070b66 0x23cc5758160805f 0xa60148a848073 0x202c092887d0cb9)) (q (w 0x56c1be83130996 0x740c686950b8a 0xac405880b71156 0x14600382930c82) (w 0x146c2c4849108a5 0x17c2033c1c30cd6 0x882038c56b09aa 0x40c15440738b5e)))) (q (q (q (w 0x7fc14d812680f7 0x22e30e87c48103 0x27a049c28d0e99 0x47452788f3129a) (w 0x68204bc2930fe2 0x31204cc0070bc6 0x1ec39b409d86b6 0x6d203dc7490e7a)) (q (w 0x16ac032409f8c2e 0xa8c13e81c080cb 0xa6c1cb82dd079e 0x80407380d68143) (w 0x16f415687e902e2 0x1d2402487988147 0x1243cb40a5800e 0x154405289b50e8e))) (q (q (w 0x16140dc86fb0bae 0x1c08c82b1056e 0xeac215801e814b 0x7e0d884b909de) (w 0x3a00bc017000d 0x1bc4dc40a982fe 0x111404d814911be 0x13bc0cf80bd00c2)) (q (w 0x1e14011878e80df 0x2c428380668137 0x27fc45586190172 0x1bcc32086eb0b7a) (w 0xa4c2da86f10e56 0x472033c007082e 0xb2205dcae5071e 0x1e4a05ec94f15d6)))))))) (q (q (q (q (q (q (w 0x1f02060c79f0046 0x142062c7af0046 0x8ac5094051865e 0xcb415840d18662) (w 0x25dc23040d5852a 0xa3c06a86810cfe 0x231206bc0b70316 0x77206ec375050e)) (q (w 0x215c2f180d303c6 0x2dc0c580d701aa 0x1bcc320865b0d2a 0x1c2da86f10e56) (w 0xfc44fb40d38526 0x67419b814102d2 0x34c3a083590982 0x14743c180750eb2))) (q (q (w 0x8c3c886e70102 0x1c2a585ad0b6a 0x53203ac7a70f56 0x26437387830156) (w 0x1bcc32d86950d52 0x1d6426080070b6a 0x1fc0ca87ab0e82 0x1c2da8075002e)) (q (w 0x1eb203ac1f50f4e 0x1d4003807f8046 0x1e404540758f42 0x1c03a846900f3) (w 0x215c11889fe80eb 0x1c2da8853000e 0x54401280288117 0x1d642338359033a)))) (q (q (q (w 0x27cc22a84c10f22 0x1a54320874101a2 0x1bcc05680b70d52 0x8c3d685b50116) (w 0x2043734025800e 0x22e3c187910053 0x3a04cc0070046 0xffc15284bd0066)) (q (w 0xe8422d84f91452 0x1d6402984070206 0x9d450587410e36 0x1aa404c8331002e) (w 0x1eb411485b50de6 0x23dc3c180070046 0x5e03a87a7004a 0x1eaa012c07b0e7d))) (q (q (w 0x5e0038079002e 0x5c019c54f000d 0x14e2a38006802f 0x9fc3004017802e) (w 0x1474232802e80eb 0x63c0ce80070dce 0x215c4ff81b9064a 0x1d043ac818f0f06)) (q (w 0x140c3d087a70f22 0x1bcc32085ef088e 0xbe00b80070b6a 0x19a012c0250e85) (w 0x18841ea83251296 0x17bc28185d30b66 0x1c2da86eb0fe2 0x1c6c01a8285022e))))) (q (q (q (q (w 0x39402b83691246 0x1d6401c819d007a 0x1a5422387910e82 0x204402884170cb6) (w 0x1ba42de81d50de6 0xbc05c80070b6a 0x3f43c1402f802e 0x943d087910eb2)) (q (w 0x5c0038447005e 0x43c06d884a804b 0x8bc13d821d055a 0x1fc42de80250306) (w 0x1cac37488110dd6 0x1c00b85b50de2 0xbe1208232804b 0x23e44a589ef15c1))) (q (q (w 0x1c4051804d0712 0x1cac2de8405055a 0x1f5c01780b90de2 0x1ba4408852509a2) (w 0x1bcc32086eb0fe2 0x12c01080070b6a 0x8240038017004a 0x1e82010c007002e)) (q (w 0x84003802580fe 0x1c2d983a68043 0x1e8a010c0530042 0x1e92017c02102e6) (w 0x16bc04080a11592 0xec47b87830352 0x17bc00387a70f22 0x1bac3f887a30097)))) (q (q (q (w 0x136003830d0b6a 0x1e443d6809f0f05 0x134028c7a30f4e 0x592026c007061a) (w 0xec3a086e7066e 0x127419280070f4e 0x45c1118add02f2 0x138401a80311582)) (q (w 0x1740b889230072 0x2acc07481d506fa 0x1fa4379865b0d2a 0x1fc42de82ad0dd2) (w 0x12c00385b50dd6 0x16d437587f10f46 0x13405b80b9000e 0xc600b8021005e))) (q (q (w 0x70c2aa83e90cdd 0xab410588ab0bae 0x25c528848f0b06 0x248c128867502b2) (w 0x1a541498ab301d2 0x1bac3f886f30c82 0xc402880070b6a 0x13405880b70172)) (q (w 0xc600b8021005e 0x1eb43c180650e81 0x14c01840358f22 0x1ab4001806a8063) (w 0x23cc35c866d0b12 0x87405d854b0d02 0x219c3f8870d055a 0x1a3c34a84df09ce)))))) (q (q (q (q (q (w 0xe144f985fb00b6 0xe2de80070526 0x17bc003808b0f4d 0xc401080170006) (w 0x5cc062400380a6 0xe0018021000e 0xe600381530075 0x196c0bd80350f45)) (q (w 0xe400385b50de6 0xfc0aa8116806b 0xc3201cc0e3159a 0xe42a3800709fe) (w 0x2acc4b682bd0702 0x1a5407180350526 0x196c37487e90c82 0xc00385b50de6))) (q (q (w 0x267a001c0210062 0x11c422b84e31582 0xdb4322805f006e 0x145408d83bd04e2) (w 0x2dec07184dd002a 0x196c552818112ce 0x1fc437487e90c82 0x1bcc35483c30dd6)) (q (w 0x5619a80070b6a 0x5c423580e707d5 0x12a41fa84db089e 0x1242aa86b10d6a) (w 0x18644a58add1682 0x1fa437986a9066a 0x1bac3f886e91022 0x272018c0070b6a)))) (q (q (q (w 0x184222806f028a 0x67c05584b9003e 0x1d043c1871b00ee 0x174c3d387ad0eb2) (w 0x1bcc35483c3076a 0x1c00a83350b6a 0x4e405b80a4802b 0x1bcc32083b5002a)) (q (w 0x1c2da86eb0fe2 0x1c2a380310f46 0xab42c18a50802b 0x1bac3f8804f0cea) (w 0x151c1b880070526 0x41c49182bd0162 0x541498ab301d2 0x1bcc320865b0d2a))) (q (q (w 0x8400180070b6a 0x1c2a7802f002e 0x1b9c00340038e5a 0x5e4178002802b) (w 0x83c1f881c7001d 0x178403182810796 0x8542ca80eb0b36 0x7cc07c80590582)) (q (w 0xc13780070046 0x8614e8046803f 0x10c455d8a63042d 0x7cc03982971462) (w 0x8428e829d0b5e 0x1d6c07a80688047 0x1c0018785041a 0x7ec011402f8902))))) (q (q (q (w 0xc003809b0b5e 0x5c0018015005e 0x1e0c0118002805f 0x5600a802f08d2) (w 0xc085802b01e1 0x1c2da86e90286 0x148c0158107000a 0x190434a80030216)) (q (w 0x1c00b85b50de6 0x1c29780190f56 0x160038025002a 0x42c15780f30561) (w 0x32c10f40238006 0xc00380930e3a 0x65c24087b5152a 0x92c12983bf0bee))) (q (q (w 0x8c19380dd0492 0x7ac0688897007a 0x1aa434a86411022 0x16d44e986f30dd2) (w 0xa4c29780170006 0x541ba85ef000e 0xdd40038177000a 0xdd40088015000a)) (w 0x540038017000a 0xb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,1245237),(2,126997955518504),(3,983093),(4,136901613223976),(5,2535600812776784291426016449208337),(6,869295894159401012),(9,1022576859644963047723443101718),(11,786485),(12,16979533911),(13,136904633532512),(15,8523364142088850939944),(16,77077544427636638394556456),(17,93089501958333561519136774),(18,8456708182),(19,314470019017608721424500105241),(20,9371986427073528799272),(21,309521583406448604964677025821),(22,631415917375805841116434145332),(25,434217),(29,711638568233787445),(32,8322490455),(33,1842040971433844782),(34,56221839806623085169639464),(48,80274080735272),(49,84122438541352),(54,140204444229672),(58,62870599701049876713373736),(59,140202430685341),(62,103365100068916),(65,9297978755151334744089),(66,38387195238940657437827097),(67,470469809068369506084565680265),(68,1761400),(70,1540284404982276118),(71,10537312308),(72,9298226478424440315944),(74,1121502421094473780),(77,819724409534857270),(83,421998989709006407024954881336051130081284),(84,69823657405502941157277828),(89,616558824106055749874933071924),(94,28317999309079592234534086296053131912219776499718),(95,1918587496001439842308),(96,864760405808562240),(97,631416521322206814367086944308),(99,10000425012),(100,2068961777548874065597864459100166),(102,10268876852),(103,12013690932),(123,9408879915220948164648),(125,1697925785505505309),(128,138554371514557),(130,968374534258720808),(134,1031446924644360351),(135,1585335794821341216),(138,1022608294668004303447496777768),(142,1711436584052023349),(154,15200680120022714261529),(157,77380661308229890432180276),(167,828760198978109492),(171,106115557187636),(174,846777896022474804),(175,106115287646248),(179,101715093651496),(180,69823915691447919261663272),(181,101717106917416),(182,12282388532),(185,1843286),(186,125905154768936),(190,1022608292601824830011772166169),(198,4686017983607143129113),(201,9445602261633114284072),(204,1031425481684066356),(213,8449491592452016078900),(214,869283249036443676),(219,139100905914420),(221,1022418281489924148),(222,103374594981762691779411975),(223,1148557007965921332),(226,828753601908244520),(228,72240106916522970995294248),(229,8449437548705657290792),(230,140754468184116),(233,2039849),(235,1112490274037334068),(236,1031427681042202664),(239,1139547609687924788),(243,139100570230836),(244,125906430500916),(247,69520023849412203543560232),(248,100616522227752),(251,31132238211059699708854294),(254,1148557009911996468),(258,1130504672546816052),(259,1031427681110229044),(264,828759099600830504),(274,1008892088639037473),(278,106115557081140),(290,9445881522749001408702),(299,58337681405931762861875240),(300,12819341489),(309,5152356036068989946092376001282208),(311,106115288473640),(316,1540278906820091926),(318,106114751782952),(327,1585320400315981849),(335,1031448572635545640),(345,81922609938484),(348,15237402456538739040278),(349,1261025489527685125),(351,609123627862609962203474067496),(388,2039832),(395,6287858957366981611589452087672854),(398,69820152100722944894230553),(414,139104932528254),(435,9408974489714014150812),(444,16980353230),(475,84628386433217747979804692),(477,6936816843472422781061918690951172),(488,69824827285535),(519,14906410399176231149600),(524,1135012671898640540),(546,123709689569425),(581,1867879),(587,58487999423692390964632989722426261508),(597,15054128499941815541792),(600,16980295801),(694,14093884496544365289527),(775,855785096552194183),(783,1253496),(800,3547445),(805,3252501),(812,3514649),(813,3547417),(825,3252519),(842,3547447),(843,222657145061452),(852,3547457),(883,1867897),(890,100066161860671),(915,833201119059836952),(917,3514721),(1003,1720444885033271358),(1009,1441249191900184608),(1012,3383639),(1016,3416445),(1029,1396149973036736534),(1030,11437373172956055117855),(1032,3383679),(1037,1148557009912430812),(1098,14020097521897922011165),(1168,2039894),(1169,1396146124611698710),(1170,1148557008569901247),(1173,1823973793681547270),(1242,129757876101284),(1247,1148557009912316094),(1258,9224480049372071608498),(1260,10330613566177009647636),(1284,544953148775776264),(1292,138554371571901),(1367,1783478785128718412),(1382,103374594950219900188172295),(1433,544971292731105312),(1446,10330568524683647590420),(1447,140202699489439),(1481,9445881522749001294014),(1494,10330469431197724491796),(1506,1884281),(1508,2039904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2712966 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x4600184810f41 0x29a00ac0070082 0x8a017c64b0ce6 0xeea011c29301de) (w 0x1a54001810b037a 0xabc00e86e90fd2 0x1bcc32082930562 0x472018c0070b6a)) (q (w 0x134c557838b0946 0x202c49182510062 0x74017869b0046 0xc08582af0562) (w 0x1bcc32086950526 0xac2da86eb0fe2 0x248a00ec017000e 0x1a54076880d0192))) (q (q (w 0x8e00385b50de6 0x21a017c0050f21 0x6f401140358256 0x1bcc34a829309a6) (w 0x5c2da86e90fd2 0xd40314023800e 0x32c1cf812104ae 0x9243d687410eb2)) (q (w 0xc5c06c80ef017a 0x1a541498023035a 0x5c01585b50de6 0x74197833f064a) (w 0x14bc0028011000e 0xc017826f002a 0x1e0401086e68023 0xc00280110f3e)))) (q (q (q (w 0x1eb200ac00708d2 0x4400a878301ee 0x7c3db40158006 0x5404d80c101ee) (w 0x1400180070022 0xda4192826a8023 0xac3eb8031035a 0x13442f785030b66)) (q (w 0x16d4374881107a2 0x1eac001826f000e 0x5c00880050f22 0xea00ac0070032) (w 0xa4003873d0326 0x17bc28185b30c42 0x5c00880070032 0x42c00280150e4e))) (q (q (w 0x1e0a002c02f0006 0x1444a86f9022a 0x5400b801109a2 0x1c00c87ab0006) (w 0x2f1400184810f42 0x1eaa001c033000e 0x1630f84810962 0x177c4ea40078e5a)) (q (w 0x4340b480cf00fa 0x16b428e89b50a52 0x1e8c0c68759178a 0x64012845502ea) (w 0x1c3d5847d0006 0x72c0cc82b2800f 0xc0b6816b020a 0x643d080070f06))))) (q (q (q (q (w 0x43405440078f56 0x1a008c45507c2 0x5604480078a9e 0xc24003c0070f51) (w 0x6dc12f82be802f 0x5b40ec81cb0166 0xc00481750b4a 0x1e4424e81de8033)) (q (w 0x15a43c18085004e 0x43d387a30e82 0x79c0f480190006 0x1e8400b80050012) (w 0x1eac0038483002a 0x1600381d30006 0x6600180090679 0x2d3c1bc855b1035))) (q (q (w 0xda437a89bf1726 0x18342d082c703ee 0x6fc4928244803b 0x1d040c5801d0f22) (w 0x1eb42d0860d039a 0x66001801901d2 0xc3d681fd0f05 0x2f2400c87a6803b)) (q (w 0x5c0028001003a 0x5400387a10f56 0x26d40808528800b 0xc0ba80050ba6) (w 0x6ec0ae8bc5000f 0xc0b380cd02ea 0x1cb430f854f0f52 0xb40308074802b)))) (q (q (q (w 0x13bc04784b90186 0x4200bc003034e 0x1c3ac829f00fa 0x1e8c3d3818d0a3a) (w 0xc0ba85470f42 0x31c0a74011804a 0x57c0064019819e 0x460088014801b)) (q (w 0x103a006c0030019 0x9e425586970086 0xaec56680bf08a2 0x2764599810f1412) (w 0x1a54354819501f6 0x1bc439586f30cb6 0x16d437487e9011a 0x143c8800301d2))) (q (q (w 0x5d40068740803b 0x2b3424b401f8006 0xedc05a8a09015e 0x196c34a818b051e) (w 0x1cac37487e90de6 0xc07485b50de2 0x8400f801c8043 0x463d180150022)) (q (w 0xae416785310f4d 0x16f41ba856d02fa 0x2044379869501d2 0x5a00ec5b50dd2) (w 0x2a00bc077088a 0x1d0400b871b0a8e 0x1eb42e982c70106 0x2824566892a8017)))))) (q (q (q (q (w 0xcec0c48bad081e 0x1a5435480e90016 0x1ba43f486f30cb6 0x140b9801d0b6a) (w 0xda404883ce8017 0xc74003829f0822 0x151c3d3851d136a 0x1e443ac815f0352)) (q (w 0xf4400581750ba6 0x1e0018173000a 0xd9c301827d0391 0x57410281d7045a) (w 0x2d3450480ad00aa 0x4ec3a0871b030e 0x1e4430b815f001a 0x1c00180e90f5a))) (q (q (w 0x16d4379865b0016 0x142e9801102e6 0x1e0018175002a 0x1ea2005c0030031) (w 0x1e0c3d4854f000e 0x71412c860e800f 0xc0f8816b0422 0x7640058199001e)) (q (w 0xc0b6817502d6 0x1ea4003854f001b 0xf6c50c8526800f 0x142e981ab0376) (w 0x248400340118006 0x8b413e8044802b 0xc24003401782ae 0x89404780108033)))) (q (q (q (w 0x1c0048175090e 0x1a9c3f1401d8006 0x44c20c865903de 0x3a400880ad011e) (w 0x5400080050ba6 0x120c00e8019064a 0x241da8175040e 0x463c18003000e)) (q (w 0x4600881d3000d 0x1d0400984d10269 0x1e4403680950f5a 0x640748011000a) (w 0xc0038175002a 0x152400380010f4e 0x1600380010f4e 0x120c00780170f29))) (q (q (w 0x24005820703d2 0x1524001800702ea 0x1400d8011000a 0xe3c180070002) (w 0x1c00181d30019 0x163d486e70007 0x14000848b0f4d 0x6)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h44 h52 h56 h58 h59 h64 h100 h106 h108 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2712966 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z989,Z1905,Z3258⟩,⟨Z334,Z1216,(R u108 (R u106 Z2253 106) 108),Z3525⟩,⟨Z556,Z1438,Z2430,Z3879⟩,⟨Z783,Z1570,(R u56 (R u52 Z2878 52) 56),Z4050⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1060 85),(R u37 Z1961 37),(R Z3311 u120 120)⟩,⟨(R u65 Z437 65),(R u121 Z1271 121),Z2333,Z3614⟩,⟨Z612,(R u85 Z1493 85),Z2541,Z3915⟩,⟨Z808,Z1591,(R u121 Z3026 121),(R (R Z4104 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1109 85),Z2026,Z3339⟩,⟨Z488,(R Z1338 u122 122),(R u106 Z2374 106),Z3697⟩,⟨Z702,Z1519,(R Z2645 u116 116),(R (R Z3949 u36 36) u100 100)⟩,⟨Z901,(R (R Z1632 u28 28) u64 64),(R u57 Z3112 57),Z4140⟩⟩,⟨⟨Z173,(R u85 Z1167 85),(R u108 (R u106 Z2154 106) 108),Z3452⟩,⟨Z518,Z1391,Z2399,Z3774⟩,⟨Z755,Z1546,Z2799,Z3974⟩,⟨Z945,(R u106 Z1758 106),Z3198,Z945⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1017,Z1931,Z3262⟩,⟨(R Z352 u69 69),Z1225,(R u108 Z2268 108),Z3569⟩,⟨Z564,Z1444,(R (R Z2456 u44 44) u64 64),Z3883⟩,⟨Z789,Z1574,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4057⟩⟩,⟨⟨(R u65 Z68 65),Z1076,(R u101 Z1986 101),Z3317⟩,⟨(R u65 Z449 65),(R Z1282 u81 81),(R Z2351 u42 42),Z3619⟩,⟨(R Z644 u5 5),Z1503,(R (R Z2591 u116 116) u122 122),Z3924⟩,⟨Z813,Z1597,(R u121 Z3037 121),(R (R Z4111 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z125 65),Z1129,(R (R Z2058 u100 100) u120 120),Z3412⟩,⟨Z496,(R (R Z1363 u28 28) u59 59),Z2383,Z3722⟩,⟨Z719,Z1532,(R u56 (R u52 Z2654 52) 56),Z3954⟩,⟨Z922,Z1642,(R u121 Z3137 121),Z4165⟩⟩,⟨⟨Z181,Z1180,Z2170,Z3467⟩,⟨Z522,Z1424,Z2412,Z3858⟩,⟨Z761,Z1553,(R u56 Z2811 56),Z4018⟩,⟨(R Z959 u17 17),Z1785,(R Z3207 u122 122),(R Z959 u17 17)⟩⟩⟩,⟨⟨⟨Z35,(R Z1037 u116 116),(R u101 Z1937 101),Z3294⟩,⟨Z400,Z1235,(R u37 Z2287 37),Z3575⟩,⟨Z576,(R u21 Z1467 21),(R u108 Z2467 108),Z3897⟩,⟨Z794,Z1582,(R u121 Z2938 121),(R (R Z4067 u36 36) u100 100)⟩⟩,⟨⟨Z88,(R u21 Z1081 21),(R u101 Z1996 101),Z3322⟩,⟨Z462,(R (R Z1311 u28 28) u58 58),(R u106 Z2362 106),Z3649⟩,⟨Z650,Z1511,Z2613,Z3931⟩,⟨Z818,Z1603,(R u121 Z3041 121),Z4125⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1140 21),(R u57 Z2080 57),Z3424⟩,⟨(R u106 Z503 106),Z1369,Z2388,Z3747⟩,⟨Z723,Z1538,Z2753,Z3963⟩,⟨Z927,Z1654,(R Z3155 u117 117),Z927⟩⟩,⟨⟨Z285,(R u56 Z1191 56),(R (R Z2195 u44 44) u59 59),Z3500⟩,⟨Z533,Z1428,Z2420,Z3863⟩,⟨Z771,Z1558,Z2850,Z4035⟩,⟨Z970,Z1811,(R (R Z3232 u59 59) u64 64),Z970⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1041 u116 116),Z1957,Z3302⟩,⟨Z404,(R u57 Z1248 57),(R u101 Z2322 101),Z3608⟩,⟨(R (R Z591 u28 28) u44 44),(R u85 Z1482 85),Z2485,Z3903⟩,⟨Z804,Z1586,(R u121 Z2942 121),Z4072⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1104 85),(R u101 Z2000 101),Z3328⟩,⟨Z473,Z1319,(R u106 Z2368 106),Z3666⟩,⟨Z671,Z1515,(R Z2641 u116 116),Z3943⟩,⟨Z883,Z1609,(R (R Z3100 u116 116) u122 122),Z4133⟩⟩,⟨⟨Z149,(R u85 Z1157 85),(R u121 (R u106 Z2100 106) 121),Z3437⟩,⟨Z512,Z1378,Z2392,Z3762⟩,⟨Z746,Z1542,Z2770,(R (R Z3969 u36 36) u100 100)⟩,⟨(R Z934 u81 81),Z1658,(R (R Z3181 u58 58) u64 64),(R Z934 u81 81)⟩⟩,⟨⟨Z293,(R u56 Z1200 56),Z2214,Z3519⟩,⟨Z548,Z1433,Z2426,Z3873⟩,⟨Z777,Z1562,(R u56 Z2862 56),Z4042⟩,⟨Z981,(R u101 Z1889 101),Z3241,Z981⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z992,(R u37 Z1907 37),Z3259⟩,⟨Z343,Z1219,(R u108 (R u106 Z2261 106) 108),Z3563⟩,⟨Z557,Z1440,Z2435,Z3880⟩,⟨Z784,Z1571,(R u57 Z2924 57),(R (R Z4053 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1062 85),(R u37 Z1969 37),(R Z3314 u120 120)⟩,⟨(R u65 Z440 65),(R u121 Z1274 121),Z2343,Z3615⟩,⟨Z618,Z1496,Z2586,Z3918⟩,⟨Z809,Z1592,(R u121 Z3027 121),(R (R Z4105 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1111 85),(R u56 Z2031 56),Z3341⟩,⟨Z491,(R Z1339 u122 122),Z2375,Z3701⟩,⟨Z703,Z1527,Z2646,Z3951⟩,⟨(R Z906 u17 17),Z1637,(R u57 Z3117 57),Z4145⟩⟩,⟨⟨Z175,(R u85 Z1168 85),(R u108 (R u106 Z2156 106) 108),Z3456⟩,⟨Z519,Z1392,Z2400,Z3823⟩,⟨Z756,Z1547,(R (R Z2802 u117 117) u120 120),Z3978⟩,⟨Z953,(R (R Z1761 u97 97) u100 100),Z3199,Z953⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1020,(R u101 Z1932 101),Z3263⟩,⟨Z372,(R Z1230 u120 120),(R u108 (R Z2274 u100 100) 108),Z3570⟩,⟨Z565,Z1446,(R (R Z2458 u44 44) u64 64),Z3885⟩,⟨Z790,Z1577,(R u121 Z2935 121),Z4058⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1077 21),(R u101 Z1987 101),Z3318⟩,⟨Z455,Z1288,(R Z2352 u42 42),Z3620⟩,⟨Z645,Z1504,(R Z2592 u122 122),Z3925⟩,⟨Z814,Z1598,(R u121 Z3038 121),(R (R Z4112 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1130 21),(R (R Z2060 u100 100) u120 120),Z3415⟩,⟨(R u106 Z498 106),(R (R Z1364 u28 28) u59 59),Z2385,Z3724⟩,⟨Z720,Z1533,(R u56 (R u52 Z2658 52) 56),Z3958⟩,⟨Z923,Z1648,(R u121 Z3138 121),Z4166⟩⟩,⟨⟨Z184,Z1182,(R (R Z2191 u44 44) u59 59),Z3488⟩,⟨Z528,Z1425,Z2414,Z3859⟩,⟨Z762,Z1554,(R u56 Z2814 56),Z4019⟩,⟨Z967,(R (R Z1788 u33 33) u36 36),(R Z3209 u122 122),Z967⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1038 u116 116),(R u101 Z1938 101),Z3296⟩,⟨Z401,(R u57 Z1239 57),(R u37 Z2296 37),Z3578⟩,⟨(R (R Z588 u28 28) u44 44),Z1470,(R u108 Z2468 108),Z3900⟩,⟨Z795,Z1583,(R u121 Z2939 121),Z4069⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1083 21),(R u101 Z1997 101),Z3323⟩,⟨Z465,(R (R Z1312 u28 28) u58 58),Z2365,Z3651⟩,⟨Z660,Z1512,Z2632,Z3932⟩,⟨Z819,Z1605,Z3052,Z4126⟩⟩,⟨⟨Z139,(R u21 Z1142 21),(R (R Z2086 u33 33) u42 42),Z3432⟩,⟨(R u106 Z504 106),Z1372,Z2389,Z3756⟩,⟨Z724,Z1539,(R u56 Z2764 56),Z3964⟩,⟨Z928,Z1655,Z3158,Z928⟩⟩,⟨⟨Z287,Z1193,(R u108 Z2201 108),Z3501⟩,⟨Z541,Z1429,Z2421,Z3864⟩,⟨Z773,Z1559,Z2851,(R (R Z4038 u36 36) u100 100)⟩,⟨Z971,(R (R Z1813 u97 97) u100 100),(R (R Z3233 u59 59) u64 64),Z971⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u21 Z1044 21),Z1958,Z3303⟩,⟨Z405,(R u57 Z1251 57),Z2325,Z3609⟩,⟨(R u108 Z598 108),(R u85 Z1484 85),(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z3906 u36 36) u100 100)⟩,⟨Z805,Z1587,(R u121 Z2943 121),Z4076⟩⟩,⟨⟨(R u1 Z101 1),(R u85 Z1106 85),Z2011,Z3331⟩,⟨Z476,Z1326,Z2371,Z3668⟩,⟨Z678,Z1516,(R Z2642 u116 116),Z3944⟩,⟨Z894,(R (R Z1628 u28 28) u64 64),Z3105,Z4134⟩⟩,⟨⟨Z155,(R u85 Z1158 85),(R u121 Z2102 121),Z3439⟩,⟨Z515,Z1388,Z2394,Z3763⟩,⟨Z747,Z1543,Z2796,Z3971⟩,⟨Z936,(R u106 Z1755 106),(R (R Z3184 u58 58) u64 64),Z936⟩⟩,⟨⟨(R Z296 u69 69),(R u56 Z1202 56),Z2222,Z3521⟩,⟨Z550,Z1434,Z2427,Z3874⟩,⟨Z778,Z1563,(R u56 Z2863 56),Z4043⟩,⟨Z982,(R u101 Z1891 101),Z3245,Z982⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u52 Z999 52),(R u37 Z1908 37),Z3260⟩,⟨Z346,Z1220,(R u108 (R u106 Z2262 106) 108),Z3564⟩,⟨Z558,Z1441,Z2439,Z3881⟩,⟨Z787,Z1572,(R u57 Z2925 57),Z4055⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1066 85),(R u37 Z1970 37),(R Z3315 u120 120)⟩,⟨(R u65 Z441 65),(R u121 Z1277 121),Z2344,Z3616⟩,⟨(R Z640 u5 5),Z1500,(R (R Z2588 u116 116) u122 122),Z3919⟩,⟨Z811,Z1595,(R u121 Z3029 121),(R (R Z4106 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1112 85),Z2046,Z3351⟩,⟨(R u106 Z492 106),(R Z1340 u122 122),Z2379,Z3716⟩,⟨Z714,Z1529,(R u56 (R u52 Z2648 52) 56),Z3952⟩,⟨Z920,Z1640,(R u57 Z3118 57),Z4152⟩⟩,⟨⟨Z178,(R u85 Z1170 85),(R u108 (R u106 Z2158 106) 108),Z3458⟩,⟨Z520,Z1393,Z2401,Z3835⟩,⟨Z757,Z1548,(R (R Z2803 u117 117) u120 120),Z3979⟩,⟨Z954,Z1765,(R Z3205 u122 122),Z954⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1023,(R u101 Z1934 101),Z3291⟩,⟨Z391,(R Z1231 u120 120),(R u37 Z2278 37),Z3572⟩,⟨Z566,(R u21 Z1449 21),(R (R Z2460 u44 44) u64 64),Z3886⟩,⟨Z792,Z1579,(R u121 Z2936 121),Z4062⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1078 21),(R u101 Z1988 101),Z3319⟩,⟨Z459,Z1294,(R Z2354 u42 42),Z3645⟩,⟨Z647,Z1506,(R (R Z2593 u116 116) u122 122),(R (R Z3928 u36 36) u100 100)⟩,⟨Z815,Z1599,(R u121 Z3039 121),(R (R Z4113 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1131 21),Z2064,Z3417⟩,⟨(R u106 Z501 106),(R (R Z1365 u28 28) u59 59),Z2386,Z3742⟩,⟨Z721,Z1536,(R u56 (R u52 Z2660 52) 56),Z3959⟩,⟨Z924,Z1650,(R u121 Z3143 121),Z4167⟩⟩,⟨⟨(R Z189 u100 100),Z1187,(R (R Z2193 u44 44) u59 59),Z3491⟩,⟨Z531,Z1426,Z2417,Z3860⟩,⟨Z763,Z1556,(R u56 Z2815 56),(R (R Z4022 u36 36) u100 100)⟩,⟨Z968,Z1808,(R Z3210 u122 122),Z968⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1039 u116 116),(R u101 Z1939 101),Z3297⟩,⟨Z402,(R u57 Z1242 57),(R u101 Z2304 101),Z3579⟩,⟨(R (R Z589 u28 28) u44 44),(R u85 Z1475 85),(R u108 Z2479 108),Z3901⟩,⟨Z796,Z1584,(R u121 Z2940 121),Z4070⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1085 21),(R u101 Z1998 101),Z3325⟩,⟨Z470,(R Z1313 u58 58),(R u106 Z2366 106),Z3661⟩,⟨(R Z669 u69 69),Z1513,Z2636,Z3933⟩,⟨Z823,Z1606,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4131⟩⟩,⟨⟨Z141,(R u21 Z1144 21),(R u121 (R u106 Z2093 106) 121),Z3433⟩,⟨(R u106 Z505 106),Z1373,Z2390,Z3758⟩,⟨Z734,Z1540,(R u56 Z2767 56),Z3965⟩,⟨Z929,Z1656,(R (R Z3179 u58 58) u64 64),Z929⟩⟩,⟨⟨Z288,Z1196,(R u108 Z2203 108),Z3505⟩,⟨Z544,Z1430,Z2424,Z3866⟩,⟨Z774,Z1560,(R (R Z2855 u117 117) u120 120),Z4040⟩,⟨Z972,(R u37 Z1879 37),(R (R Z3234 u59 59) u64 64),Z972⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1046 21),(R u37 Z1959 37),Z3306⟩,⟨(R u1 Z408 1),(R u121 Z1265 121),Z2329,Z3610⟩,⟨(R u108 Z600 108),(R u85 Z1488 85),(R u121 Z2516 121),Z3908⟩,⟨Z806,Z1588,(R u121 Z2944 121),Z4077⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1107 85),(R u56 Z2019 56),Z3333⟩,⟨(R Z481 u42 42),(R Z1336 u122 122),(R u106 Z2372 106),Z3670⟩,⟨Z694,Z1517,(R Z2643 u116 116),Z3945⟩,⟨Z897,(R (R Z1629 u28 28) u64 64),(R u57 Z3106 57),Z4138⟩⟩,⟨⟨Z158,(R u85 Z1159 85),(R u108 (R u106 Z2145 106) 108),Z3445⟩,⟨Z516,Z1389,Z2395,Z3764⟩,⟨Z748,Z1544,Z2797,Z3972⟩,⟨Z941,(R u106 Z1756 106),Z3187,Z941⟩⟩,⟨⟨(R Z298 u69 69),Z1213,(R u108 (R u106 Z2250 106) 108),Z3522⟩,⟨Z554,Z1435,Z2428,Z3875⟩,⟨Z781,Z1566,(R u56 Z2869 56),Z4047⟩,⟨(R Z983 u81 81),(R u101 Z1895 101),Z3246,(R Z983 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1001,(R u37 Z1913 37),Z3261⟩,⟨(R Z349 u69 69),Z1222,(R u108 (R u106 Z2265 106) 108),Z3566⟩,⟨Z560,Z1443,Z2450,Z3882⟩,⟨Z788,Z1573,(R u57 Z2928 57),Z4056⟩⟩,⟨⟨(R u65 Z67 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1985 101),(R Z3316 u120 120)⟩,⟨(R u65 Z443 65),(R u121 Z1280 121),Z2345,Z3618⟩,⟨(R Z643 u5 5),Z1501,(R (R Z2589 u116 116) u122 122),Z3922⟩,⟨Z812,Z1596,(R u121 Z3036 121),(R (R Z4107 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z118 65),Z1128,Z2052,Z3352⟩,⟨(R u106 Z495 106),Z1341,Z2382,Z3719⟩,⟨Z718,Z1530,(R u56 (R u52 Z2652 52) 56),Z3953⟩,⟨Z921,Z1641,(R u121 Z3132 121),Z4153⟩⟩,⟨⟨Z179,(R u85 Z1171 85),(R (R u106 Z2168 106) u122 122),Z3460⟩,⟨Z521,Z1422,Z2402,Z3854⟩,⟨Z759,Z1550,Z2806,Z3980⟩,⟨Z956,Z1782,(R Z3206 u122 122),Z956⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1036,(R u101 Z1936 101),Z3293⟩,⟨Z396,(R Z1232 u120 120),(R u37 Z2281 37),Z3574⟩,⟨Z567,(R u21 Z1461 21),(R (R Z2461 u44 44) u64 64),Z3896⟩,⟨Z793,Z1580,(R u121 Z2937 121),Z4064⟩⟩,⟨⟨Z87,(R u21 Z1080 21),(R u101 Z1995 101),Z3321⟩,⟨Z460,(R (R Z1310 u28 28) u58 58),(R u106 Z2361 106),Z3647⟩,⟨Z648,Z1507,Z2594,Z3930⟩,⟨Z817,Z1600,(R u121 Z3040 121),Z4124⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1133 21),(R u57 Z2076 57),Z3418⟩,⟨Z502,(R (R Z1366 u28 28) u59 59),Z2387,Z3746⟩,⟨Z722,Z1537,(R u56 (R u52 Z2665 52) 56),Z3960⟩,⟨Z925,Z1653,(R u121 Z3144 121),Z925⟩⟩,⟨⟨Z284,Z1190,(R (R Z2194 u44 44) u59 59),Z3495⟩,⟨Z532,Z1427,Z2418,Z3861⟩,⟨Z766,Z1557,Z2849,Z4025⟩,⟨Z969,Z1810,Z3211,Z969⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1040 u116 116),(R u101 Z1941 101),Z3300⟩,⟨Z403,(R u57 Z1245 57),(R u101 Z2317 101),Z3596⟩,⟨(R (R Z590 u28 28) u44 44),(R u85 Z1481 85),(R u108 Z2480 108),Z3902⟩,⟨Z797,Z1585,(R u121 Z2941 121),Z4071⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1103 85),(R u101 Z1999 101),Z3327⟩,⟨Z471,(R (R Z1314 u28 28) u58 58),(R u106 Z2367 106),Z3665⟩,⟨(R Z670 u69 69),Z1514,Z2639,Z3940⟩,⟨Z826,Z1608,(R u108 Z3097 108),Z4132⟩⟩,⟨⟨Z146,(R u85 Z1156 85),(R u121 (R u106 Z2096 106) 121),Z3434⟩,⟨Z506,Z1375,Z2391,Z3759⟩,⟨Z736,Z1541,(R u56 Z2768 56),Z3966⟩,⟨(R Z930 u81 81),Z1657,(R (R Z3180 u58 58) u64 64),(R Z930 u81 81)⟩⟩,⟨⟨Z290,(R u56 Z1197 56),(R u108 Z2205 108),Z3517⟩,⟨Z546,Z1431,Z2425,Z3868⟩,⟨Z775,Z1561,(R (R Z2856 u117 117) u120 120),Z4041⟩,⟨Z980,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3236 u59 59) u64 64),Z980⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1960 37),Z3309⟩,⟨(R u65 Z434 65),(R u121 Z1268 121),Z2332,Z3611⟩,⟨(R u108 Z609 108),(R u85 Z1490 85),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3909⟩,⟨Z807,Z1589,(R (R u121 Z2945 121) u122 122),Z4078⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1108 85),(R u56 Z2025 56),Z3337⟩,⟨(R Z484 u42 42),(R Z1337 u122 122),(R u106 Z2373 106),Z3677⟩,⟨Z697,Z1518,(R Z2644 u116 116),Z3946⟩,⟨Z898,(R (R Z1631 u28 28) u64 64),(R u57 Z3111 57),Z4139⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1166 85),(R u106 Z2152 106),Z3446⟩,⟨Z517,Z1390,Z2398,Z3765⟩,⟨Z751,Z1545,Z2798,Z3973⟩,⟨Z944,Z1757,Z3193,Z944⟩⟩,⟨⟨Z331,Z1214,(R u108 (R u106 Z2252 106) 108),Z3524⟩,⟨Z555,Z1437,Z2429,Z3876⟩,⟨Z782,Z1569,(R u56 (R u52 Z2871 52) 56),Z4049⟩,⟨(R Z988 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3252,(R Z988 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
