import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2675589 : Store4 := (node (node (node (node (node (lf 57349) (lf 106114751783057) (lf 14967070875) (lf 3260715)) (node (lf 12013723795) (lf 33539064504349) (lf 127008828350631) (lf 3244397)) (node (lf 8117288054694580748428) (lf 9445602264933595480224) (lf 1153054011731837104) (lf 105564391079976)) (node (lf 127005875314855) (lf 8781650092566125265038) (lf 141304224768221) (lf 127005875314855))) (node (node (lf 13221666949) (lf 3959857203) (lf 105181121517887267174711324) (lf 3309887)) (node (lf 99516339626117) (lf 139100906021021) (lf 8120999977) (lf 3539321)) (node (lf 1318945) (lf 56630687883271) (lf 2023651) (lf 131953610063926)) (node (lf 163831125229612) (lf 16175079633) (lf 141304224751809) (lf 163831125229612))) (node (node (lf 13356032135) (lf 11363464594523139899412) (lf 1008928926708973726) (lf 3195211)) (node (lf 100615985488019) (lf 35738356211743) (lf 139104396091565) (lf 85771570872336)) (node (lf 123708011454621) (lf 114362498449544) (lf 16443547861) (lf 125358687682646)) (node (lf 15906349229) (lf 1531274456545771588) (lf 3252619) (lf 15906349229))) (node (node (lf 96217938927759) (lf 1107989974220161190) (lf 59930162520133) (lf 3539287)) (node (lf 102815008792731) (lf 105015642808479) (lf 131407143362735) (lf 1966192)) (node (lf 125906229502117) (lf 15906480325) (lf 1007707) (lf 125906229502117)) (node (lf 16040583343) (lf 9076798001593970114710) (lf 3244315) (lf 16040583343)))) (node (node (node (lf 1106053) (lf 97318390276241) (lf 53332555817045) (lf 3391797)) (node (lf 1220629) (lf 68723839311925) (lf 1071983720075411622) (lf 3285391)) (node (lf 8117414157133615890572) (lf 55531042086981) (lf 1153054011597390000) (lf 125355600674856)) (node (lf 819750800968704134) (lf 62128917192781) (lf 9445872513900345131228) (lf 819750800968704134))) (node (node (lf 1543577607) (lf 12282405043) (lf 139103053766813) (lf 3440961)) (node (lf 954848892909928580) (lf 106115557073053) (lf 1621361844068073512) (lf 3391869)) (node (lf 53328528793617) (lf 13893165191) (lf 2056403) (lf 117660629778496)) (node (lf 1417261) (lf 6107603027) (lf 141303956250849) (lf 1417261))) (node (node (lf 9731907719) (lf 1098981675319574692) (lf 193520556802128) (lf 3342667)) (node (lf 118208171532423) (lf 4228341815) (lf 1080994217999302828) (lf 126453501706256)) (node (lf 29139809902597) (lf 181425459019852) (lf 16712130743) (lf 138552827412566)) (node (lf 3288719399) (lf 14832804051) (lf 3350935) (lf 3288719399))) (node (node (lf 6493974569610265067656) (lf 9076653868811560468630) (lf 130307497435301) (lf 3293533)) (node (lf 981886983952621714) (lf 35738356260897) (lf 1974385) (lf 92369446043676)) (node (lf 1026915284316102788) (lf 8707854109071898083468) (lf 16980598971) (lf 1026915284316102788)) (node (lf 35737416622121) (lf 2040023) (lf 3178785) (lf 35737416622121)))) (node (node (node (lf 1089541) (lf 132503030833297) (lf 53332555767885) (lf 3522869)) (node (lf 46731190509573) (lf 68723570810925) (lf 7584145509) (lf 3359091)) (node (lf 10551816850933027127318) (lf 15369674949) (lf 679987) (lf 125356405981236)) (node (lf 10920688686960707141640) (lf 16174948559) (lf 9335178535360133824700) (lf 10920688686960707141640))) (node (node (lf 4765048839) (lf 12282388627) (lf 121510330736797) (lf 3178821)) (node (lf 1237015) (lf 139100905971885) (lf 68727060930605) (lf 3359103)) (node (lf 53330676293661) (lf 14027382981) (lf 1728691) (lf 136352327729216)) (node (lf 7315234853) (lf 14698586323) (lf 1157563659344281824) (lf 7315234853))) (node (node (lf 11342585993) (lf 1098981675319459988) (lf 1585320401323032608) (lf 3424597)) (node (lf 963870386419851410) (lf 4228243487) (lf 7584211023) (lf 1474612)) (node (lf 10773348923201055662084) (lf 14631420108) (lf 2039929) (lf 126459138850916)) (node (lf 7449468967) (lf 121510330671253) (lf 3547567) (lf 7449468967))) (node (node (lf 7674638256168252833928) (lf 12819341499) (lf 1099004218327990436) (lf 3440993)) (node (lf 51129505521685) (lf 1441187618913386528) (lf 7583965233) (lf 123155772080156)) (node (lf 30239321546759) (lf 7449731143) (lf 68727731888189) (lf 30239321546759)) (node (lf 35737416605713) (lf 2040033) (lf 3309861) (lf 35737416605713)))) (node (node (node (lf 10000343173) (lf 132504104607889) (lf 68725987057693) (lf 3506487)) (node (lf 10182981046450943836164) (lf 106115557187741) (lf 7584145449) (lf 3408249)) (node (lf 8191075032088930599054) (lf 125908377182341) (lf 2007267) (lf 117659958689846)) (node (lf 92919873962120) (lf 16174948557) (lf 25636585534) (lf 92919873962120))) (node (node (lf 10134610055) (lf 33538661720085) (lf 8265136760400524181660) (lf 3227975)) (node (lf 47832447049751) (lf 9298023808194401697964) (lf 139104396091621) (lf 3473791)) (node (lf 106113677910173) (lf 1630345) (lf 16712114357) (lf 126458065109076)) (node (lf 15906250925) (lf 14698569875) (lf 3162371) (lf 15906250925))) (node (node (lf 95118293049477) (lf 1396149973036711958) (lf 194620404039779) (lf 3408215)) (node (lf 10404368998033204142098) (lf 106115691372719) (lf 13503521126143398363182) (lf 1753174)) (node (lf 99517145063557) (lf 7315497029) (lf 2056315) (lf 138553901154406)) (node (lf 16040468655) (lf 188022327492630) (lf 3211543) (lf 16040468655))) (node (node (lf 10134659219) (lf 16845889723) (lf 7449927751) (lf 3342691)) (node (lf 121506840682645) (lf 141300197744801) (lf 141303419363505) (lf 100066161770526)) (node (lf 100617059377319) (lf 16040714439) (lf 1711436586065559612) (lf 100617059377319)) (node (lf 62126769446929) (lf 12765696388745191374874) (lf 3375401) (lf 62126769446929))))) (node (node (node (node (lf 155653) (lf 132504104607919) (lf 14698569883) (lf 3309867)) (node (lf 14161207443) (lf 68723570860085) (lf 131407143297191) (lf 3309933)) (node (lf 8117414157133615939732) (lf 1153027620231053472) (lf 1085498367919390896) (lf 116559507521576)) (node (lf 127004935774343) (lf 1712209) (lf 141304224653533) (lf 127004935774343))) (node (node (lf 13221798021) (lf 3557187603) (lf 139103322218715) (lf 3350935)) (node (lf 117108525670533) (lf 106115557138605) (lf 8121098281) (lf 3187075)) (node (lf 35736342749213) (lf 1468229558850871302) (lf 2023635) (lf 136351656640566)) (node (lf 1433773) (lf 16174948497) (lf 141304224686305) (lf 1433773))) (node (node (lf 7305658333200028598407) (lf 1387141674136010772) (lf 1008928926440472734) (lf 3244363)) (node (lf 118208171532435) (lf 4362592311) (lf 139104127590605) (lf 86871082516496)) (node (lf 1008894837821505680) (lf 647245) (lf 16443547829) (lf 126458199326806)) (node (lf 15906218125) (lf 1531274456545771540) (lf 3260675) (lf 15906218125))) (node (node (lf 113810124972175) (lf 1107989974220161174) (lf 7315693637) (lf 3391835)) (node (lf 120407194837147) (lf 864796144299327662) (lf 131957436235982) (lf 2031736)) (node (lf 125905692565637) (lf 15906611405) (lf 1007675) (lf 125905692565637)) (node (lf 16040452239) (lf 1761493) (lf 3277083) (lf 16040452239)))) (node (node (node (lf 1204357) (lf 132503030833321) (lf 68725987057755) (lf 3424565)) (node (lf 29139004465171) (lf 68723839311917) (lf 1108012517094375590) (lf 3342703)) (node (lf 1302559) (lf 55531042021381) (lf 1007715) (lf 126455112319016)) (node (lf 1035923583082487942) (lf 53331750395921) (lf 9445872513900345131196) (lf 1035923583082487942))) (node (node (lf 1543626759) (lf 12550840499) (lf 139103322218701) (lf 3506497)) (node (lf 954862087519248530) (lf 139101174472877) (lf 1941613) (lf 3416479)) (node (lf 53330676293663) (lf 15503909063) (lf 2056371) (lf 125357211287616)) (node (lf 3288703013) (lf 5704933395) (lf 141303956250817) (lf 3288703013))) (node (node (lf 11342520455) (lf 1098981675319574676) (lf 193520556802080) (lf 3178833)) (node (lf 118209782210711) (lf 4228341791) (lf 1135039063399170220) (lf 1277980)) (node (lf 55528894308389) (lf 1695949) (lf 16577781975) (lf 125359358771296)) (node (lf 4228259887) (lf 14295916693) (lf 3416479) (lf 4228259887))) (node (node (lf 7674638247921714299016) (lf 4228358203) (lf 1099008066820260036) (lf 3318163)) (node (lf 1286173) (lf 1441187619047702576) (lf 62129856946257) (lf 100066027552796)) (node (lf 1026919682631049348) (lf 1695823) (lf 16846119099) (lf 1026919682631049348)) (node (lf 35737416622097) (lf 1843413) (lf 3244321) (lf 35737416622097)))) (node (node (node (lf 2483200005) (lf 106114751733905) (lf 68725987057749) (lf 3359031)) (node (lf 46732801187861) (lf 68723570810909) (lf 8121016421) (lf 3391859)) (node (lf 10551816850933027127310) (lf 14295801989) (lf 1666398938913718322) (lf 126455917625396)) (node (lf 92919941079177) (lf 14027448465) (lf 9445872510601273245884) (lf 92919941079177))) (node (node (lf 9597689991) (lf 12550824083) (lf 139103053717661) (lf 3227973)) (node (lf 30238650327059) (lf 139100905971869) (lf 68726792429645) (lf 3383707)) (node (lf 53330676293649) (lf 1630405) (lf 9224480056518695862450) (lf 117661971955796)) (node (lf 7315365933) (lf 14295916691) (lf 1157563659344150720) (lf 7315365933))) (node (node (lf 86321394720901) (lf 1499191) (lf 15101304993) (lf 3490133)) (node (lf 963870385950048390) (lf 96111964126363120197550110) (lf 7584210991) (lf 1490998)) (node (lf 99517413531813) (lf 6241787981) (lf 3080313) (lf 131956697071716)) (node (lf 7449600047) (lf 9003002017000365523092) (lf 3383707) (lf 7449600047))) (node (node (lf 1204243) (lf 12685107355) (lf 9003074083391570215076) (lf 3473761)) (node (lf 51131384569877) (lf 141300197744829) (lf 13577312605488510795824) (lf 126454307012636)) (node (lf 56628540153895) (lf 14966989007) (lf 68726792364093) (lf 56628540153895)) (node (lf 62126769446957) (lf 136354475983060) (lf 3211559) (lf 62126769446957)))) (node (node (node (lf 11074084997) (lf 8855301943827497320592) (lf 68725718556749) (lf 3522871)) (node (lf 99516339626131) (lf 139101174472891) (lf 8121016361) (lf 3424633)) (node (lf 8191210140627843104918) (lf 1026937276964839556) (lf 2007251) (lf 123157516910646)) (node (lf 96768366002312) (lf 14027432081) (lf 25636487230) (lf 96768366002312))) (node (node (lf 11208351879) (lf 1387141674136125476) (lf 122610245099679) (lf 3293511)) (node (lf 47832446984199) (lf 1564735) (lf 132507057823949) (lf 3506559)) (node (lf 123705863954589) (lf 1712325) (lf 16980549861) (lf 131955623329876)) (node (lf 12684992677) (lf 981902380739747986) (lf 3187075) (lf 12684992677))) (node (node (lf 918828891648401540) (lf 1396146124410372118) (lf 15504023779) (lf 3424599)) (node (lf 10404369013426501156891) (lf 106115691372703) (lf 132507192058063) (lf 1835104)) (node (lf 125906229469349) (lf 7315628109) (lf 1024123) (lf 125906229469349)) (node (lf 12819226791) (lf 1540278906820018198) (lf 3277079) (lf 12819226791))) (node (node (lf 10403094675) (lf 9224227824150620029082) (lf 6912794663) (lf 3457383)) (node (lf 121506840682637) (lf 869299194305052832) (lf 141303419347153) (lf 116558836432926)) (node (lf 96218610196615) (lf 13893165199) (lf 14020088513050138345532) (lf 96218610196615)) (node (lf 106114751783081) (lf 14967087323) (lf 3522857) (lf 106114751783081))))) (node (node (node (node (lf 155655) (lf 132503030849681) (lf 9224371956933029675162) (lf 3326251)) (node (lf 14161240211) (lf 35738221977645) (lf 1108016365720846534) (lf 3211631)) (node (lf 8117414157133615939724) (lf 1153027620096835744) (lf 9445818464107209818288) (lf 117659019165736)) (node (lf 127005875364007) (lf 62128917192783) (lf 141304224653501) (lf 127005875364007))) (node (node (lf 7231862348606289805445) (lf 3959873587) (lf 139103053766869) (lf 3375425)) (node (lf 117110136348821) (lf 106115557138589) (lf 1621357445350457384) (lf 3219847)) (node (lf 53328528793629) (lf 14430101703) (lf 2023603) (lf 138550679928886)) (node (lf 1532077) (lf 1728595) (lf 141304224686273) (lf 1532077))) (node (node (lf 22541129293831) (lf 103915996881045) (lf 1843297) (lf 3260747)) (node (lf 118209782145171) (lf 4362592303) (lf 139104127590573) (lf 92368640737296)) (node (lf 1351717) (lf 745549) (lf 16443416757) (lf 131955757547606)) (node (lf 8707709976289488437388) (lf 1531270608053633044) (lf 3293443) (lf 8707709976289488437388))) (node (node (lf 96217938911367) (lf 1107986125593821334) (lf 6778560549) (lf 3178845)) (node (lf 120407060603027) (lf 864796144299262110) (lf 131957436039342) (lf 2064508)) (node (lf 125906229436549) (lf 14832738445) (lf 8255135803) (lf 125906229436549)) (node (lf 8781505959783715618958) (lf 16711868629) (lf 3326235) (lf 8781505959783715618958)))) (node (node (node (lf 1204359) (lf 106114751766673) (lf 53332555816989) (lf 3473717)) (node (lf 46732801122323) (lf 68723839311901) (lf 1108016365720617126) (lf 3457393)) (node (lf 34636831121435) (lf 1459221259950268420) (lf 1007699) (lf 100067638165556)) (node (lf 1384489) (lf 62128917192721) (lf 9445872513900345000124) (lf 1384489))) (node (node (lf 2617434119) (lf 12148170899) (lf 139103322218653) (lf 3522881)) (node (lf 954862087049461892) (lf 139101174472861) (lf 68727060930661) (lf 3441021)) (node (lf 35736342732817) (lf 15503777927) (lf 1859795) (lf 126456722931776)) (node (lf 4094042157) (lf 6107619411) (lf 141303956119745) (lf 4094042157))) (node (node (lf 9731907717) (lf 1098977826827436180) (lf 1585320401323032608) (lf 3375445)) (node (lf 118209782145159) (lf 4228309039) (lf 1957999) (lf 1294366)) (node (lf 55528894341157) (lf 1794253) (lf 16577781943) (lf 126458870415456)) (node (lf 7449485359) (lf 14832803989) (lf 3449251) (lf 7449485359))) (node (node (lf 7674638256168252850316) (lf 8254890043) (lf 1099008066820260004) (lf 3375457)) (node (lf 51129237069845) (lf 1441187619047702560) (lf 7584211025) (lf 116558702215196)) (node (lf 1368103) (lf 5436465223) (lf 138555311210682) (lf 1368103)) (node (lf 62126769446959) (lf 16711950549) (lf 3178789) (lf 62126769446959)))) (node (node (node (lf 4630683653) (lf 132504104607913) (lf 53332555767837) (lf 3408183)) (node (lf 46732801122309) (lf 95509714816837451367415836) (lf 6913040425) (lf 3252619)) (node (lf 88521357582479) (lf 15369543813) (lf 2023669) (lf 131953475846196)) (node (lf 96768366002340) (lf 132506252353743) (lf 25636585582) (lf 96768366002340))) (node (node (lf 10134560903) (lf 1482805) (lf 139103053652125) (lf 3293509)) (node (lf 47832446984211) (lf 139100905906333) (lf 13429734148748914294828) (lf 3408255)) (node (lf 10625612834976808796176) (lf 1712327) (lf 16980582645) (lf 123159530176596)) (node (lf 11879686309) (lf 14698602707) (lf 1157563658807279808) (lf 11879686309))) (node (node (lf 95118293082253) (lf 34638307680279) (lf 1859683) (lf 3539285)) (node (lf 963870386419851398) (lf 106115691405495) (lf 7449927759) (lf 1572928)) (node (lf 95119098552453) (lf 7315529805) (lf 17249018101) (lf 136354743648356)) (node (lf 11879702695) (lf 1761367) (lf 3391763) (lf 11879702695))) (node (node (lf 1543675923) (lf 16845873339) (lf 1099008066820014244) (lf 3490145)) (node (lf 121506840682651) (lf 106115691323553) (lf 141303419363565) (lf 131951865233436)) (node (lf 56628540203047) (lf 16040730831) (lf 1711436586065690716) (lf 56628540203047)) (node (lf 35737416572945) (lf 1794139) (lf 3227943) (lf 35737416572945)))) (node (node (node (lf 11074117765) (lf 1466419) (lf 68725718556701) (lf 3391803)) (node (lf 117108525670547) (lf 103916399665309) (lf 8121098341) (lf 3449251)) (node (lf 8191210140627843104910) (lf 1630279) (lf 2007219) (lf 125356540198966)) (node (lf 96768365985928) (lf 132506252353741) (lf 141304224751857) (lf 96768365985928))) (node (node (lf 11208417415) (lf 1387141674136125460) (lf 122609976598687) (lf 3342663)) (node (lf 10256632915856606773254) (lf 4362592315) (lf 132507057823917) (lf 3539327)) (node (lf 106113677910161) (lf 1613961) (lf 16980549845) (lf 136353669906516)) (node (lf 11611185293) (lf 1744981) (lf 3195139) (lf 11611185293))) (node (node (lf 87420906365063) (lf 100617327796375) (lf 15436906723) (lf 3473751)) (node (lf 10404369013426366930962) (lf 106115691307167) (lf 132507192058031) (lf 1867876)) (node (lf 125905424130181) (lf 15906513101) (lf 8389615707) (lf 125905424130181)) (node (lf 11745419407) (lf 188022327394326) (lf 3326231) (lf 11745419407))) (node (node (lf 14161191059) (lf 1548349) (lf 61029808136231) (lf 3342697)) (node (lf 121506572181645) (lf 1153027620231151792) (lf 132507057660081) (lf 98967321215016)) (node (lf 127005338443943) (lf 16040845519) (lf 1711436585126035516) (lf 127005338443943)) (node (lf 97318524493969) (lf 14832853147) (lf 3162411) (lf 97318524493969))))) (node (node (node (node (lf 141838207991812) (lf 106114751766697) (lf 1810525) (lf 3375413)) (node (lf 7748434236364146507923) (lf 35738221977629) (lf 1108016365720846502) (lf 3244399)) (node (lf 8117414155484147122316) (lf 1613893) (lf 1153054011731607728) (lf 123156577386536)) (node (lf 127005875298439) (lf 53331750412305) (lf 139104127525053) (lf 127005875298439))) (node (node (lf 1105927) (lf 3691405331) (lf 121510733455517) (lf 3408193)) (node (lf 117110136283269) (lf 139101174472885) (lf 1621361843396968488) (lf 3375485)) (node (lf 35736342749201) (lf 15503843527) (lf 2056419) (lf 116561118134336)) (node (lf 12483674284) (lf 5839167571) (lf 141304224555201) (lf 12483674284))) (node (node (lf 92918464454791) (lf 846776247694688404) (lf 53332555735073) (lf 3293515)) (node (lf 100615985488007) (lf 4362592287) (lf 139104127393965) (lf 100065222246416)) (node (lf 29140078370853) (lf 745551) (lf 16712130791) (lf 136353804124246)) (node (lf 1433647) (lf 1531274456545656852) (lf 3326211) (lf 1433647))) (node (node (lf 927828394321764486) (lf 1107989974220062870) (lf 59930162274341) (lf 3277149)) (node (lf 102815008776339) (lf 1581121) (lf 131407076245678) (lf 86871887822876)) (node (lf 810742502202318980) (lf 15906480269) (lf 16980599003) (lf 810742502202318980)) (node (lf 1450033) (lf 1843415) (lf 3359007) (lf 1450033)))) (node (node (node (lf 9798992004) (lf 132504104607917) (lf 68725718605909) (lf 3506485)) (node (lf 29139004465157) (lf 33538661785629) (lf 9076870067985174806694) (lf 3482023)) (node (lf 34636831121431) (lf 15369609413) (lf 1007667) (lf 123157382692916)) (node (lf 26940786663461) (lf 12396716465226540220432) (lf 9445872513899808129212) (lf 26940786663461))) (node (node (lf 4764917767) (lf 12550856883) (lf 139103053717709) (lf 3547567)) (node (lf 954862087519248516) (lf 103915996946589) (lf 68727060930637) (lf 3506557)) (node (lf 53328528777233) (lf 1035945575865442438) (lf 1859763) (lf 131954281152576)) (node (lf 4094009381) (lf 5839151123) (lf 141303419248833) (lf 4094009381))) (node (node (lf 11342520453) (lf 9002857884217955877012) (lf 193520556703776) (lf 3391829)) (node (lf 963857191810515078) (lf 4228309023) (lf 7584211047) (lf 1376296)) (node (lf 55528894275589) (lf 1794255) (lf 16577650871) (lf 131956428636256)) (node (lf 4228243495) (lf 14295802005) (lf 3514795) (lf 4228243495))) (node (node (lf 7674638256168252850312) (lf 94905178124558541550665754) (lf 1062975421309026468) (lf 3408225)) (node (lf 33537319477269) (lf 1441187619047604256) (lf 62129856716849) (lf 117658213859356)) (node (lf 30239724216359) (lf 7449747535) (lf 2072701) (lf 30239724216359)) (node (lf 35737416605737) (lf 2040021) (lf 3227941) (lf 35737416605737)))) (node (node (node (lf 4630814725) (lf 132503030800529) (lf 68725987057741) (lf 3424567)) (node (lf 10182836931262867980292) (lf 106115557187765) (lf 8121098343) (lf 3375481)) (node (lf 7010483411371519295630) (lf 125908377247941) (lf 2056437) (lf 105565330604086)) (node (lf 792726454291169416) (lf 132505178595473) (lf 210014909087806) (lf 792726454291169416))) (node (node (lf 11208302727) (lf 33538661834773) (lf 9298167940976811344076) (lf 3211591)) (node (lf 47830836371463) (lf 7084401006900703232156) (lf 13429788191944442740780) (lf 3441023)) (node (lf 88521357631633) (lf 14027382921) (lf 16712114405) (lf 125358553464916)) (node (lf 12685025453) (lf 14430134419) (lf 1157561459784024256) (lf 12685025453))) (node (node (lf 112710479126669) (lf 1396149973036711974) (lf 6913040483) (lf 3359063)) (node (lf 10404224882845128286226) (lf 106115691405471) (lf 7449927727) (lf 1736788)) (node (lf 125905692598437) (lf 6241755205) (lf 140754200477940) (lf 131956831289446)) (node (lf 12819243183) (lf 188022327492678) (lf 3178773) (lf 12819243183))) (node (node (lf 82814444134824463330082835) (lf 12819325083) (lf 1892455) (lf 3514795)) (node (lf 121506572230797) (lf 141300197744817) (lf 132507192107217) (lf 98966650126366)) (node (lf 10847144907794660253702) (lf 14966972615) (lf 1711436586065690684) (lf 10847144907794660253702)) (node (lf 62126769446953) (lf 6241869907) (lf 3309863) (lf 62126769446953)))) (node (node (node (lf 11074183301) (lf 3691421747) (lf 105181121531399715726917660) (lf 3277117)) (node (lf 117110136283283) (lf 139100906021045) (lf 7584129065) (lf 3506553)) (node (lf 8191210140627843072142) (lf 56630687948871) (lf 2056439) (lf 126456051843126)) (node (lf 385069) (lf 132505178579089) (lf 141304224751841) (lf 385069))) (node (node (lf 13355901063) (lf 1387137825643986964) (lf 1008928926708973774) (lf 3162443)) (node (lf 10256777031044682629126) (lf 35738356211759) (lf 139104396091597) (lf 1179664)) (node (lf 123708011454623) (lf 1712265) (lf 16980549813) (lf 138552693194836)) (node (lf 15906218149) (lf 51132995510293) (lf 3227907) (lf 15906218149))) (node (node (lf 113809185431687) (lf 855784546461073558) (lf 1876069) (lf 3490135)) (node (lf 87421711769747) (lf 105015911309471) (lf 132507191861423) (lf 1884262)) (node (lf 99517413499013) (lf 14832738501) (lf 8389615675) (lf 99517413499013)) (node (lf 16040452263) (lf 14430036119) (lf 3162395) (lf 16040452263))) (node (node (lf 10403111059) (lf 35738222026805) (lf 13208364209366475784230) (lf 3178861)) (node (lf 6936696433977169445004) (lf 1153027620231151776) (lf 1153054011731837136) (lf 100066832859176)) (node (lf 100616656707719) (lf 16040714383) (lf 141304224768237) (lf 100616656707719)) (node (lf 132503030849705) (lf 14967070931) (lf 3244331) (lf 132503030849705))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d6e38f84970e41 0x97e12f852504cd 0x91e123851d04a1 0x57e050815f055e) (w 0x91a133c22904c5 0x16623aec0a102b2 0x1d86167875f8ab6 0x3fa3b1c3a707b1)) (q (w 0xf023b2c1bb037a 0x16623b3c5750a1a 0x145c2c747698a1a 0x1acc32b458f8b26) (w 0x184e35986128b27 0x19bc3b5c6ab0d51 0x112c3b7c5750edb 0x11bc28c84748ee3))) (q (q (w 0xb340b7825688df 0x17b42ff81510342 0x16e42df85bb0b82 0xfec1a84475800e) (w 0xfee07f810306ca 0x1dce292852f090d 0x18642cc850f04b1 0x197c2e685cf0d6e)) (q (w 0x14441ec47758cb6 0x1de610f82588eef 0xe9c1e1477b8172 0x1dfe35986b08efb) (w 0x15e42cc87818d4e 0x1dd41ec47838ab6 0x166a3c2c3a70172 0x69a3c3c5d30d62)))) (q (q (q (w 0x1b5a16bc2d705ba 0x1e2637182dd87de 0x1b8c3c5c3f10db5 0x1ac435986968f1b) (w 0x1acc326478f8aa6 0x1aac31347918cae 0x1e5635286408f27 0x19b23cbc3eb0dad)) (q (w 0x1e6e35887998d66 0x1a44289479d889e 0x1a7430546918ba6 0x1e861f186d68f3f) (w 0x19bc3d1c6ab0c9d 0x173434d85528f4b 0xf5c3cc86568f4f 0x1e1e3c3866c8f33))) (q (q (w 0x18ac3d4c6770ce9 0x1eb63c986088f57 0x19423d7c55b0b29 0x183c11f47b18d3a) (w 0x16523d9c6530b9e 0x19bc22847b58a1a 0x19c23dbc64f0b96 0x1e742cc46718f4e)) (q (w 0x1ee616185988f3b 0x1acc31247bb8ab6 0x1efe34c85528f7b 0x1f0e32787c18b96) (w 0xbbc3e2c7a70c51 0x174c31282ee8f8f 0x176405e47c98d62 0x1f3630986248f97))))) (q (q (q (q (w 0x69a3e7c5250495 0x1f0430447d1840e 0xc123e0c21f047e 0x87c11f47d3842a) (w 0x1f5e28785948fab 0x113a3ecc4b90b1d 0x19ac32347db8ce2 0x1f760d083490c06)) (q (w 0x92a3efc17f04c9 0x1f8e04f87e1845a 0x16323f2c21505f9 0x1fa629f87e7854e) (w 0x18160d085c90c09 0x16323f5c76907ad 0x69a3f6c2b30a7e 0x133c2cd47ef8ad2))) (q (q (w 0x17762e485dc8fe3 0x18223f9c1b5034d 0x12fc2c747f58d56 0x19dc30747f7886a) (w 0x1ecc1e247f98ca6 0x1b723fec21f0ff7 0x200637087ff893a 0x1232401c231001d)) (q (w 0x92a402c1810a9a 0x5e412f48078566 0x1ef63de86b09013 0xf1a405c7c90b35) (w 0x19dc329480d8f6e 0x204620986e4901f 0x1a6a409c2150339 0x1a62314c6290d3a)))) (q (q (q (w 0xe9c2a983c50f46 0x205e2b08598902b 0xd4240cc50f0b31 0x14441e2481b8852) (w 0x180e30181a0903b 0x139a40fc1830335 0x125c370482186f2 0xcb440182649047)) (q (w 0x1012401c1810a9a 0x166a072c3b901ca 0x82c28443b9899a 0x1da41ec48258982) (w 0x174c32b86b1104f 0x992414c44f0cda 0x14fc403482b8a9e 0x8540cd48078452))) (q (q (w 0x20be3e682ec905b 0x1ab23cfc79f0d59 0xb0c17648318d3a 0x18242e586271067) (w 0x15e241ac21f047a 0x156c2bc48378832 0x20ee09082f09073 0x15da226c12f0899)) (q (w 0x1ac43af483d8ab6 0x95a358c6a70ba6 0x20bc12b483f8586 0x1e4c354482f8586) (w 0x100421f479385da 0x45e08f811706ee 0x14ca420c31108e1 0x195c1eb456b8ad6)))))) (q (q (q (q (q (w 0x8f2422c5d31087 0x1a9c41c48478a22 0x1b32421c8430ba6 0x1e5434248498256) (w 0x1faa342c4d90692 0x17342e786b70cbe 0xb0c12b86170c32 0x1fae34e865a8f2b)) (q (w 0x21361eb884b8d6e 0x1e5428785110f72 0x1adc34e86168f2b 0x213e2cc82570c2f) (w 0x17fc428c6950b7d 0x6fc2654853800e 0x69a42ac46b08e2 0x92c42bc29f0562))) (q (q (w 0x1c428864290b3 0x1dbc22448518692 0x172c35485788edf 0x1db63b6857890b7) (w 0x87c11d485d88a2 0x218634a864290bf 0x1012422c8450c99 0x11aa202c0e30852)) (q (w 0x87c12b48638986 0xa8415a81a690cb 0x206e21a881a90cf 0x3c263802106d1) (w 0x38403d8351034e 0x219c084810501c6 0x159c072407b9036 0x15c0298351001e)))) (q (q (q (w 0x166203dc81b00f6 0xb1c3ce40e58f36 0x46413b82e2820b 0x17242e34119823e) (w 0xb8e0dd81a684ef 0x99c126824b05be 0x8bc29943698452 0x1aec3d484488b8f)) (q (w 0x11aa3cec7610b93 0x1a9a434c3c1060e 0xa24421486b8b26 0x16d2421c5ab0daa) (w 0x21ac2ba486d888a 0x1b84256855b07ae 0x1b4436e84131086 0x14d429c85370dca))) (q (q (w 0x13ac2ca4843874e 0x1a9c35b84490aea 0x196c2e985cd0cda 0x156c20983d70cae) (w 0x21ae1d385a10dca 0x186432fc6770cbd 0x1b84435886c8cef 0xfbc36b832b0db2)) (q (w 0x1fc069486d863a 0x76c0c28117023a 0x1b2c366807b03ba 0x484098812b0d7e) (w 0x11242258383071a 0x1f8203dc041088a 0xc743ca41dd8136 0xaec2ac85988f2b))))) (q (q (q (q (w 0x1e403e82630a66 0x21408147e18462 0xbbc2ac81210a66 0x304366486f8b32) (w 0x21bc15d82c704c6 0x1b723f0c2310fc2 0x18943f0486f893e 0x173435b86570ba6)) (q (w 0x1b4c1d383d70cb6 0x21ba3f0c1f710ce 0x21c6010801f08e2 0xd4408384030a65) (w 0x11ac261801d0afe 0x8bc0d3410788e2 0x11ac26281070aff 0x219c438849f0dba))) (q (q (w 0x21ce0508806820f 0x1f840078333020d 0x1b4c0c081850d9e 0x101c20a86cb0f2a) (w 0x195c2e9866d00f6 0x21ac36a886d07ae 0x1204020816d0dc2 0x1b6442183a7064e)) (q (w 0x151c1f786d70656 0xba43af407b863a 0x1a9c35b844b0af2 0x196c2e985cd0cda) (w 0x104c083c3d70cae 0x167436a86e50ab6 0x1b641d3807b0b56 0xfbc36b831d0656)))) (q (q (q (w 0x156c1d3810680f7 0xcac36c41078826 0x1b5437281070fc3 0x1b5c18e85ab0b3a) (w 0x156c2ba484387de 0x21d6161886490db 0xfec369818510cd 0x48409886cb0f2a)) (q (w 0x19b41e1844b0112 0xf5c32b85d30c9a 0x5b4222843f0802 0x1b541d3807b06ee) (w 0x1b8419586d910d6 0xc741f786d71086 0x1b6443584450b6a 0x1b5c42186e10656))) (q (q (w 0x921fdc31d07de 0x1640df83390666 0x3c0d3859110e2 0x8c411786cf10ce) (w 0x1b4c2998181030a 0x10fc3ca83ff0ace 0x168436a832b0db2 0x104c36586e50a6a)) (q (w 0x1b841fd8407082a 0x151c03d83771086 0x1204020816d088a 0xf0a02cc3ef0dae) (w 0x1b3203dc4150126 0x151c2ab43778272 0x144a1ffc05907f7 0xf0c1e0823708c2))))))) (q (q (q (q (q (q (w 0x104c2ad85790aea 0x14d429b86e50dba 0x174c353864d07fe 0x19642e586930cae) (w 0x1b5c1d3831d07ae 0x14e42ab43ff87de 0x151c1ff86d10803 0xb5417f405980b2)) (q (w 0x16602c87e087ff 0x10fe22587ab05d9 0xf5a230c7990895 0x1eb41764481874e) (w 0x1db422545d3847a 0x1ae02a806a8f2b 0xb5a33bc67704b5 0x4e418283030552))) (q (q (w 0x1eae1c6844e8f33 0xf1c3d6c7b10d59 0x11c425583070aea 0x14341e147e188da) (w 0x173c35686530af2 0x182e305860f0b9a 0x16fe2e085bf000d 0x14442e686510785)) (q (w 0x182c2bc823d0d5a 0x173629b846a8b83 0x19461d388450785 0x194e11f85110785) (w 0x15d208dc0e10235 0x15aa421c3c108c6 0x1814345456b876a 0x211625585028d17)))) (q (q (q (w 0x98a435c3590ae9 0x21de0c288718afe 0x92243cc089078d 0x17442fd487b8452) (w 0x186e2e8861a8bf7 0x184243ec17d034d 0x214c0d045d18ba2 0x214e0b0887a8c23)) (q (w 0x21fe0a2830708e1 0x2206287860b0479 0xf0a2ffc5ff0341 0x15d2441c5750f5a) (w 0xd22442c3c30a1a 0xa5c0d346438c86 0xabc14e81a6910f 0xf042868578853b))) (q (q (w 0x22262e5864f0d52 0x2032346c68f0d19 0x7c125480d882a 0x22360dd824a9117) (w 0xf1a447c50f0f71 0x11b2327c5cb0c9e 0x10441e04891898a 0x16ec2dc80069127)) (q (w 0x16ee20a86508b73 0x112a44ac4150785 0xaec2cc4897882a 0xf7244dc2631133) (w 0x1aa441c489d8162 0x20cc313889f8b96 0x136415e868a9067 0x22862ca859903a6))))) (q (q (q (q (w 0x6260c4822910b1 0x112a18cc31908e1 0x15d22e7c5cf0cea 0x40a33ac5cb0d52) (w 0x143c2bc485981be 0x172c30486a9047a 0x177e35185de8b97 0x21a304c21100d9)) (q (w 0xecc118809d01be 0x1c5c0c087008d53 0x20ce14688329147 0x8f22bdc55b0af5) (w 0x24c2dd48a58a1e 0x17e635985f88b77 0x1ea3c2c2cf0f09 0x1ede1d384150f6e))) (q (q (w 0x1362453c4ad0ae9 0xdbc0e9868b8d16 0x1d7c0d984eb0506 0x15d42bc84490b2a) (w 0x1a74353866d0d6e 0x120432b865b0d66 0xae232dc4130ab6 0x7d417842b984e6)) (q (w 0x22a628683d68d3b 0x14ca443c2a3110d 0xb1c2cc48ab876e 0x1eb63d68578915b) (w 0x922457c41d0ef9 0x6e42c5852b036a 0x1eb63d683c29163 0x18403748b3883a)))) (q (q (q (w 0x22de2678594916b 0xb9245cc41d0785 0x122a45dc1a3034a 0x33a45ec54708b6) (w 0x21ea45fc00b0012 0x195a445c2291116 0x1e441e145f98bf2 0xaa40d346578ec6)) (q (w 0x5a412447918532 0x992460c1a50456 0x1392461c03f0082 0x135c3ee48c586f2) (w 0x116c24348c789aa 0xc1416c87909193 0x1e441ff48cb8606 0x232c1078203034e))) (q (q (w 0x19ee347867a87ff 0x1a3e149841d0f05 0x2336266831d091d 0x92a467c06103c9) (w 0x2242c688d18a56 0x234e1e083c5080e 0xb5416c820f034d 0x98246ac2ff060a)) (q (w 0x20c434d48d7830a 0x164c34b469b8af2 0x236616a81a69063 0x1d8a13dc0e104f5) (w 0x6c12348db9096 0x133424240198032 0x237e070810291bb 0x91a470c4b90b15)))))) (q (q (q (q (q (w 0x75c3f948e38112 0x2e446d87608fe7 0x94411587f291b7 0x922128c3050496) (w 0x9323f9c5190a5e 0x141a472c5190a5e 0x9dc00348e78742 0xc0c0f0850484ef)) (q (w 0x152c24548e98406 0x80c44348eb88b6 0x23be0c3826491db 0xc1418182d9110d) (w 0xb9613882e491e3 0x932479c41d0af1 0x98247ac54302ca 0x76c13248f783be))) (q (q (w 0x69c47cc22904ce 0x99a47dc51f0ad2 0x23e417248fd8a9a 0x223412642e584ce) (w 0x18b6317862c911b 0xf62317c2bb04c1 0xda4172484b9096 0xb96114824b11f2)) (q (w 0xee01b803b00d1 0x34606a800d01a1 0x35609f82d70605 0x23fe00680090151) (w 0x11aa480c03d04c1 0x69a481c4bb061e 0x2372482c2ab0536 0x24c45c4907863a)))) (q (q (q (w 0x242622d84849173 0x22b232bc3a70cad 0x218431948ad8ab6 0x1f22319c30d0692) (w 0x23523e4c8ad058e 0xc12430c8f111da 0x11ca478c2a3041e 0xbfa239c5890a4e)) (q (w 0x21ea128c2a704a2 0x1524133490b8a72 0x243e2a48400921b 0x210240fc04b103d) (w 0x14ec44848418a82 0xc662a083189123 0x22c2239c53b08e5 0x153443b48b18562))) (q (q (w 0x62629f818890ef 0x234a1b4c8f906d1 0x171400348d38a7e 0x16f62de80068b8b) (w 0x1da003c5c3000d 0x17f40d040778baa 0x68630081a08b87 0xd22137c61d04dd)) (q (w 0x19041a445d58c7e 0x180632283488bfb 0xd2230ec6470691 0x198c1fc43498c92) (w 0x116633c845887f3 0x179a289c6930a25 0x1aac03b45e78d66 0x9be355826e80ef))))) (q (q (q (q (w 0x144a1fcc6ab07f1 0x1a8c2e145138d56 0x175635185d48b87 0x17f22dec6a50b79) (w 0x1a542f745fd8d4a 0x17d634a85f48bdf 0x1a31cc6950c71 0x1a240d040078d12)) (q (w 0x180634486008343 0x18ea31ac66b0c69 0x19ac334463b8cd6 0x171633585c48c7f) (w 0x179230ec66b0c39 0x14e444545e58c46 0x190629f88b08c47 0x412322c87704bd))) (q (q (w 0x88430841058256 0x90c11e81490446 0xb0405c82588447 0x19262a6848a8c8f) (w 0x186c12c46638302 0xada335c6bd0cd3 0x162428485690416 0x19e629d84b90b1e)) (q (w 0x932344c2cf0ef5 0xbb2349c15b045a 0xa1c16385530c52 0x124c24e87568c53) (w 0x1a8e3ba87628d2b 0x2362352c181090d 0xc1417f8201041a 0x1ace16c83028d57)))) (q (q (q (w 0x153c066803b04c9 0x123c266859690ef 0x922445c5270ab2 0x230411588b1803e) (w 0x19040eb81a71183 0x946128830505fe 0x23661d583a910a1 0x9241b181bf0991)) (q (w 0x147c292858b0b1a 0x16340dc87ee9223 0x22042e047ef8b1e 0xa9c29f82508b83) (w 0x7c0df816884a3 0x163429582490496 0x230412548818b1e 0x8040d348c18456))) (q (q (w 0xe241a44913841a 0x13bc2cd4915870a 0x10ec1da840489df 0x30c04343b58ace) (w 0x37c11680c3876e 0xd641e340df8136 0x10163cd844a86b3 0x96221dc409102e)) (q (w 0xb6c1314917844e 0x246e20483c09233 0x132248ec4090895 0xf0a48fc58b06c6) (w 0x19b43d1877f0ed2 0x1632490c44b0cde 0x68430f49238ad2 0x10342254295852a)))))))) (q (q (q (q (q (q (q (w 0x187e0da8168881b 0x95a492c2cf0b35 0x13403849278a1e 0x154034404d80a6) (w 0xb2c2cc492980ba 0x24ae3b5886c8597 0x165a496c4ad10d9 0x166a497c1cb039a)) (q (w 0x24ba0e6c1cb039a 0x7260e581c9124e 0x72e1c785d50c95 0x233a1c7c2290495) (w 0x77c42b464b85c2 0x14fc153838e919f 0x14fc153887a924f 0x24c626082d6925f))) (q (q (w 0xaf4499c5630b31 0x24de1958484926b 0x165249cc3a30681 0x3a49dc44f06de) (w 0x32c134493d8046 0x187434184b4927f 0x154c2e7869e9283 0xc0449885088b9f)) (q (w 0x13740c284869287 0x251e31682ec928b 0xf024a4c9350fb9 0x223c12c494b8752) (w 0x250a447c6130efe 0x169410c83a3027a 0x253626685949287 0x122c24281df034d)))) (q (q (q (w 0x163426085270ad2 0x1e4c41c494f8b1e 0x25462b4858a8f27 0x1d7a0e5c36f0395) (w 0x188c0b44405880a 0x12324a9c53910f6 0x156c3ca495589ba 0x246e1d4891a92af)) (q (w 0x1fda4acc6bd0b35 0x112a4adc59d0566 0x1064225495d8826 0x83c10181a692bf) (w 0x258e07c80a892c3 0x25961f0852d0915 0x223a192c32506a1 0xb1c405488f8586))) (q (q (w 0x25a63d283c292cf 0x22c4125496b8896 0x224e3d188929163 0x112c3cdc79b0b29) (w 0x25be2ad84cf12db 0x139246bc2e111ad 0x18d4341497186ea 0x5431ac4b5061a)) (q (w 0x1d9a341c3c30366 0x1dac3d184b30612 0xafc0ba82568967 0x1d9e1448576857f) (w 0x1a7a4b9c0830775 0x4c444b49758f52 0x25de2d18588912f 0x1aca4bcc4b90b11))))) (q (q (q (q (w 0x235414d890512c2 0x25f635d859a92f7 0x11ba477c54d11dd 0x164c1ec497f8956) (w 0x260e225866d1303 0x216e2ad885b0d69 0x1e0e20c82930f05 0x1040ef84830315)) (q (w 0x25ee2d2897a8907 0x1fc24c2c2bb1241 0x14344c14987858e 0x239423849898f2a) (w 0x16e4318830c9317 0x121402c8486861b 0x18c632f897c80b3 0x11b24bec12b089d))) (q (q (w 0x116c2e6498d88b6 0x1840ea8068931f 0x1a60f088f680c3 0x243247bc1871179) (w 0x240611485491202 0x26024c8c59d0aad 0x113c082866d0a1a 0xf601e818a820b)) (q (w 0x162072c0e50895 0x16524c0c54708b6 0x14d42ab499389a2 0x265e1d08508932b) (w 0x23d24ccc2af10a5 0x1e3c2cb499b8142 0x20c42a9499d8ab6 0x267e3e183c09063)))) (q (q (q (w 0x26862a986130d2d 0x144a4d1c21f0479 0x8b449e45138ab6 0x144a49ec2470496) (w 0x24f41e94513843e 0x26961618774927b 0x8f23f3c5a10fcd 0x4944c149a78ff2)) (q (w 0x1a5c2a949a98172 0x26b619384849357 0x116c49bc54b126d 0x227e44f8698935f) (w 0x1a4a4d8c0930479 0x20c41ed46938a86 0x26ce0df81669063 0x154a4dac2ad0b1d))) (q (q (w 0x25fc2be489f913e 0x19a6334866092ff 0x11ba4dbc45b1081 0x13bc22749b98622) (w 0x18b433686bb05de 0x120433085930cbe 0x26ee28f855689df 0x92a4dec1f505dd)) (q (w 0xdf427249bf8a72 0x270e25c846c9383 0x26724bcc53b12f1 0x85428449c5899e) (w 0x27260ec84fe938f 0x272e2ad878f0f71 0x25423e2c7c505e1 0x70c26549518972)))))) (q (q (q (q (q (w 0x273e22d8470939b 0xbaa470c53b11c1 0xcac24649d18586 0x1a3427949d38a96) (w 0x256630d895893ab 0xe7e1cf805700e1 0x275e26f83910a0d 0x276628483750a01)) (q (w 0x11aa4edc4ab09fd 0x277e18889dd88b6 0x14024f0c14508dd 0x60c0cc49e389be) (w 0x279e29b899093cb 0x14b423889b308d5 0x6040cc451b8a36 0x116c0ae84709367))) (q (q (w 0x264629a899093d3 0x18a24f5c18104c9 0x101c2c846298246 0x8a42a1824c93db) (w 0x27c60de816693df 0x6624f9c15b13dd 0x1ddc12d49f5809e 0xb0c2ad884e93ef)) (q (w 0x27ee0ec84e493f3 0x27f60ad822b0491 0x1f424ffc31f0901 0x7fc28047d183f6) (w 0x28062c7886709ba 0x20c2501c54d04c1 0xf4418d4831874e 0x15342e340218042)))) (q (q (q (w 0xb2416687dc87a3 0x104c2ad87708b8f 0x281e0118166940b 0x25b2504c45b0cc5) (w 0x9da505c4130ab6 0x2222506c08d012a 0x9c40d34a0f8826 0x28462c685890382)) (q (w 0x20de2ad8293106d 0x162a509c2910af1 0x285628c8527055a 0xa4411d81b10af9) (w 0xf6a50bc76b0fea 0x186c2c9825b0062 0x286605d86a10d2e 0x209a50dc36d0645))) (q (q (w 0x197c3b14a1d8586 0x1dec05c86198c32 0x106414687948ef7 0x1f7e06687de943f) (w 0x23aa464c1851191 0x18e434348eb8656 0x288626687ae8d0f 0x288e20a81251241)) (q (w 0xf623dac7b507b1 0x58444846778cee 0x289e0a98194944b 0x2312514c1d90ee5) (w 0x156c45b4a2b83b2 0x1df6209877c945b 0x27f24aac17d12a9 0xf4a517c543052e))))) (q (q (q (q (w 0x122a518c5410622 0x672519c183065a 0xd742354a3582aa 0x28e61178260946f) (w 0x155a51dc5370aad 0x10cc2c64a3d8a92 0x22d60fe88b4947f 0x1082520c2c705d9)) (q (w 0xdb4454442186a6 0x153446448a99276 0x290e117827a9193 0x14bc1ee88cd0f69) (w 0x153412f82610162 0x14241ba84e6919b 0xe7428443758a02 0xab43fb4a45897e))) (q (q (w 0xd9e1b389cc8fef 0x1fda010c35f0041 0x151c02c47f78b4a 0x235e2a688d680b3) (w 0x25424ccc5431331 0x14e43f349518a76 0x1f7e2a787de8fcf 0x1f3a4e6c54313f9)) (q (w 0x106c25947cf8a2a 0x244628a89108967 0x259a440c53f1101 0x151449e49678256) (w 0x222e28f888a927b 0x2ae055800b015d 0x2be220834f0885 0x110624485210919)))) (q (q (q (w 0x110e24d84a10ea1 0x24ba244c14b0f81 0x344b1448d82a6 0x10441a449638012) (w 0x53c11f49fd8812 0x159c21487ec948f 0x292e1b0858e9493 0x27de309859313ed)) (q (w 0x293626082b10b1d 0xc341a4840f0781 0x89c12d4a4f84ee 0x21ac1e04227816a) (w 0x106e3b587a30836 0x25e2dc85d7012d 0x21ae05c82cf104d 0x1b0e361812f0dcd))) (q (q (w 0x1b0c09281290d81 0x1b0e10f89f88d83 0x25e05a80bb012d 0x154a373c50d1325) (w 0xb405f469b8d36 0x165205fc25904ae 0x18f419149f98ac2 0x146429683d294a3)) (q (w 0x113c1a9844a94a7 0x1cfc2ce873a86a7 0x206409585d294ab 0x17dc0bb45d3858e) (w 0xac13b4a578b8a 0x3b404581110226 0xac08940ed811e 0x23450680dd0222))))))) (q (q (q (q (q (q (w 0x179433280ed0842 0xd4c1b783490baa 0x18942f3844b089e 0x1d0a015c62b0f52) (w 0x264206ec741136e 0x1b4c37280ed8a92 0x174c01582ec8223 0x1d7c40b85990ac6)) (q (w 0xae163859b0256 0x1a92089c77304c9 0x251c35e442188b6 0x4ac163802b0ba7) (w 0x6fc0da85028057 0x5442e285f08bab 0x179e204896a8bcb 0x17c625f839909fd))) (q (q (w 0x1d4017836d10a1 0x1d8c22480150612 0x1ea41e183c107ae 0x1adc35d87a30fd6) (w 0x257a315c3a70d6a 0x8b400746658262 0x1b32352c2490032 0x12e42844947824a)) (q (w 0xd7c525495f8742 0x292e0a5823e86bf 0x66c52cc04f001d 0x6c0ca4a5b903e) (w 0x7040844a5d8336 0x4c2f24a5f8386 0x1f2a2f2c23b047a 0x5e42bf47cb8b7a)))) (q (q (q (w 0x15fe2a4825f04c6 0x27aa530c2871361 0x1e8c32949eb8a9a 0x194e35086990ba2) (w 0x1d7a531c54d0841 0x18e41914a658576 0x5cc43246398c86 0x12c625887dc8c87)) (q (w 0xf6130803d04c5 0x2942533c7d70479 0xc7444e4a5184ee 0x1534247889d84d2) (w 0x11b4503846a891f 0x29ae05a83d894d3 0x25e1e08015012d 0x186c3bf881904ad))) (q (q (w 0x982536c6a10d2e 0x74c3ee4a6f8452 0x29ce28e826094e3 0x17fa53ac2770c79) (w 0x103c2ba45ef8bde 0x5cc3614a778aba 0x29e620588c68d87 0x19aa53dc1450485)) (q (w 0x213445b466b8eee 0x886110823a909b 0xf5a26ac4d50b29 0x113a373c36d0dce) (w 0xc1c40a48b7922a 0xb1415e860294fb 0x29fe1d3841a857b 0x16fa540c36f0fb9))))) (q (q (q (q (w 0x63c11d4a838176 0x186c2e882eb10ca 0x1c2ed418f8c5a 0xb0c3214007817e) (w 0x26f609989bc8bb7 0x2a16530851100f5 0xbaa543c0950b7d 0x286a077c7c701de)) (q (w 0x2ec13b4a7594ea 0x2a2e15e859a9513 0xf5c546c3710f5d 0x1804333841e951f) (w 0xdec02e832e8c03 0xfca1bdc34100de 0xf5a333c3410742 0x157434d4a919436))) (q (q (w 0x7c0544a93881e 0x1652054c927125e 0x206254ac5910ab2 0xee42204a9785d2) (w 0x9b613686909533 0x18cc2ee80030179 0x2f6204835713fa 0x122a2eec3711529)) (q (w 0x156444d4a9b830e 0xb640d3489b8a3e 0x2a7e1318a9d85aa 0x2a860a382850485) (w 0xb2a551c1d10bfd 0x15841a442cb8ac6 0x15862cd859906e2 0x11d2499c2c91265)))) (q (q (q (w 0xc0223ac21f028e 0x52c23a4aa58432 0x2a9e02e804288eb 0x9ae2b1826b0b31) (w 0x11ba1adc35b096d 0xa0c11044b78972 0x17fc2b286908443 0xf141ab830c8acb)) (q (w 0x29ec2394aa98786 0x29ee25c87d904fa 0x11aa00ec01d13e1 0x2d448b49f18a4e) (w 0x2aae00a8a50922f 0x3ce07980f105d9 0x1f2a112c22504d9 0x4fc366426d80ea))) (q (q (w 0x31c12f4aad8db6 0x81426e864a955f 0x87c50c464b830a 0x262a559ca0d1563) (w 0x221a4c5c15b0a86 0x12f42364ab582f2 0x12f42374ab782ae 0x1f4417d4ab982ae)) (q (w 0xb543e84abb85ae 0x1aca55ec30505fe 0x2af414d89050fa2 0x2ace1d38ab28d67) (w 0x8ea2bec2890af9 0x6ac1754abf8a1e 0x180a2f2c23b0bca 0x15e2560c27f050a)))))) (q (q (q (q (q (w 0x13142c54abf957e 0x1b2c04986d09587 0xe4c1938340958b 0x2b2610b819a958f) (w 0x2b2e2a1815b139d 0x2b360ff820b034d 0x3840d34acf832e 0x219c084810300aa)) (q (w 0x150c0ad887a95a3 0xb8416f81a695a7 0x9b604a826c85bf 0x162c28481d910ad) (w 0x14fc25f83990be2 0x17c60a9887a897f 0x10e0bd80650085 0x1c408481fd10cd))) (q (q (w 0x3a032c39b00ae 0x1b2c56ac09b0142 0xfe62ae83f895af 0x8ea2aec04b0681) (w 0x139256cc285029a 0x8a44f54adb86d6 0x219c46f81a695bb 0x198a56fc1c711bf)) (q (w 0x5da570c9eb0a5e 0x73e1138917039e 0x2aea113c1811405 0x2b8e0818abb81c2) (w 0xbec1b2821300b5 0x2aec16b8ae301fe 0xd960bf8aae80b7 0x14fc15388d10fd1)))) (q (q (q (w 0x2abe566819a91a3 0x56c51787d10339 0x2b8e10382d69577 0xaac14d87d101a9) (w 0x2b9e0e8817695cb 0x1bca574c0c1001d 0x10823acc759100e 0x10862a68a09118a)) (q (w 0x27ac19c822f155d 0x69a557c18115c2 0x27c208dc2df0236 0x1b744bc84b90a76) (w 0x652575c6e50dc2 0x2b82576ca5d02d6 0x2b9c2cd48039006 0x25841804ae790ca))) (q (q (w 0x232c0fd879095df 0xc1c1a04abd957a 0x961b3802495e3 0x97c579c1e11189) (w 0x60457089eb0ee6 0x223454f82e495c3 0xd5c3004af58452 0xb7c14e85f08c03)) (q (w 0x10544b445f185c2 0x22ca4b4c3a7112e 0x2312459c55b051a 0x1dcc33181e1155e) (w 0x1524132852f04be 0x2bde0ab8890955f 0x121a564c0511591 0x4ac4c14af989ba))))) (q (q (q (q (w 0x7fc0bd819a95f7 0x7fc26f850495fb 0x1d8a2c3c8570b0e 0x11c49449a5934a) (w 0x24a62d18978808f 0x47a57fc4c5034d 0x22440d34b0183ae 0x75442b89cd0fe6)) (q (w 0x27360ad8199033a 0x2c0e0be81fd0329 0x6524f2c04b13c9 0x16442b88cf03b2) (w 0xd02582c8e5048e 0x27ec4b8834b0636 0x207c196844103b2 0x15724fdc04b0306))) (q (q (w 0xd4456b83290722 0x256c52487cf0636 0xacc3ae859d1322 0x54c0d3455d8d96) (w 0x2c1e12582470456 0x27ea023c209008d 0x1f9a584c5471322 0x1f9e29c85a11376)) (q (w 0x10fa258c4af0961 0xb0c09686db082a 0x9f41538ad70daa 0x3c35286bf0d26) (w 0x165a096c15b0da6 0xe542c3443f83a2 0x12ec187846e8b0f 0xcbc02889388b2f)))) (q (q (q (w 0x10e416b834f0286 0xd8c26089630042 0x162c3e788e101f2 0x147c153830505fa) (w 0x264436a82150fce 0x1ff2010c53907f6 0x1334220432f829e 0x57418a846e8873)) (q (w 0x18b42e885e48fcf 0xc5401287e692c7 0xb7c2bf402582ba 0x145429084708aff) (w 0x230e461800e8fcf 0x29824ddc09312d1 0x1fe610f807b0ff2 0x1dea530c9630d79))) (q (q (w 0x134452842c18582 0x1ebc27588828ef7 0x112420983a70ab6 0x19343d1877f0cde) (w 0x2c2e20983a70786 0x28e63e882f71471 0x1e0641c87810f75 0x9a2548ca910891)) (q (w 0x1e942244b0d85c2 0x5144d947a58786 0x2c4629b8a3c961f 0x60433183390335) (w 0xc8418f88509627 0x10e618e843890a3 0x298c21081e104bd 0x5c1e24b158302))))))))) (q (q (q (q (q (q (q (q (w 0x1fd43d1823f1552 0x186630c86469553 0x7e609981f905dd 0x18ca30cc0b90c31) (w 0xf0c00186338822 0x2c5e3d18aa9078a 0x102406d85df0bd9 0x1dc142827f02a2)) (q (w 0x8fc1e18003016a 0x1fd43d18aa9047a 0xe1d387f9043e 0xcba03bc06300dd) (w 0x431940db8616 0x8240fe81a68003 0x177e0f985fe865f 0x15922f6c6690ec5))) (q (q (w 0x2b64548845702ea 0x17442c9866f04ae 0x195432687a30c36 0x11f45734565843e) (w 0x164c3bf84810b36 0x18ca334c8750c67 0x186c2de88750be6 0x1ff432a864d029e)) (q (w 0x2ec16183a7078a 0xf0a319c9a5016a 0x53c30845658aca 0x18142f388b6829f) (w 0x1fe61d3828505d2 0x2a2a0a8c5ef02a1 0x180420f84d10c7e 0x19621a8064883f)))) (q (q (q (w 0x14ec49485271385 0x17be13e8108886b 0x156413e8a610f71 0xb0c10f89790fb2) (w 0x219c56689e28c03 0x2b344ec42a18542 0xa8625c82a112a2 0x14bc1178af9034d)) (q (w 0x18fe2a682df04d2 0x159c1ca839d06a1 0xbf21cec9290cf2 0x19e610a84c1153a) (w 0x259a3d5c1330f55 0x171430184d303da 0xac05b828504fe 0x263c0b58b02816f))) (q (q (w 0x161415a886700a6 0xd4407181030202 0x2b1c40d813700ca 0x1ad41dc40e380a2) (w 0xee636e8aa91302 0x1ff60a28307139d 0x2554494c867129d 0xa8440d8600929f)) (q (w 0x180613b84588543 0x1d3a494c42d1251 0x15941a44a6187e2 0x16fc184863713fa) (w 0x36c31985bd04ee 0x2d405d82c3074e 0x219c2c64349934a 0x2e442589248acb))))) (q (q (q (q (w 0x2a2e16b82fe9097 0x133c42586cd0272 0x212e15688e10dc2 0x21c1a0804b14b1) (w 0x78407a80f91042 0xbf4182850701a2 0x34610a83910f32 0x1e6407ccae305fd)) (q (w 0x3e418248218272 0x52423a40f9827e 0x147c561884a827f 0xab429a86dd0aae) (w 0x186c112813e88eb 0xf0a09fc6550c9a 0x203c03d42258f66 0x524300813e8f67))) (q (q (w 0x19542e8823d047e 0xfec36f413f843e 0xdf41bf81188c03 0x45c45e484b89c2) (w 0x77c0f0811783c6 0xbc3bd41e389ca 0xa9c3e784008ef7 0x114c4404a598da2)) (q (w 0x1fba128c2a704a2 0x212c0f14453880e 0x15a448f87ee83c7 0xc044898201041a) (w 0x83613e82428403 0x1aac181829b1225 0x17b23f7c2db027a 0x136c22045ed859e)))) (q (q (q (w 0x16842ab484b864e 0x46a2abc6d50a6a 0x61408b411b86fa 0x45c08d84e4822f) (w 0x18bc40c411785be 0x14445a411b843a 0x22062a386de8c5f 0x206c1e0830701a1)) (q (w 0x1b2c156858d080e 0x3461d383d500f6 0x22d62c5893105f9 0x9040e3814d029d) (w 0x2b1445a827d120a 0x2e405a86cd0f32 0xf5c1ec85630642 0x19342e885930d22))) (q (q (w 0x1b8410a80d10caa 0x14d41d38235043e 0x151c29285230a3e 0x1b3c369849108ae) (w 0x15242d08881092a 0x8436840d18aae 0x124436780d10dc2 0xef42228881092a)) (q (w 0x1e342d0855707aa 0xa9c50340218aa2 0x23842e6846d0556 0x14d436e86e10972) (w 0x12642d085210a3e 0x84c35f40d1831a 0x53e090812f0606 0x25ac03d808914b1)))))) (q (q (q (q (q (w 0x53c225866f0f46 0x10544d486cd05ae 0x1b7457b84750d96 0x152429083a70da6) (w 0x220406886cf0b42 0x15443c680210aae 0x136c28340218daa 0x53e26d84fe81a3)) (q (w 0x9ee180827b12c1 0x19da22bc0b90bd9 0x115a0b8c0bb02e2 0x7542204475843e) (w 0x13b44fc86388aaf 0x19bc22483890dce 0x1e8c01785930efe 0x1ec2dd86570c9a))) (q (q (w 0x16ee20a83a70126 0x17b618a816508e1 0x1b8a33bc9fb001d 0x136c1a840218042) (w 0x1b9e47085010ace 0xc3c50382ab041e 0x116c25c846d08d6 0x128c36e86e10a76)) (q (w 0x1402107c6cf0942 0xb5c2cd84c1099a 0xab409c83010576 0x1e8c3bf807b0d96) (w 0xe9c2a986990d2e 0x247e23a86cc9103 0xc0c15586d305ae 0x1b32498c30512f6)))) (q (q (q (w 0x2092440c4751102 0xaec54e88290706 0x8c44f582610162 0x1b4c2a6818114b6) (w 0x85449881211102 0x19e423a86d29053 0x265c47384dd120a 0x24c441486db155a)) (q (w 0x7ec17e4829842a 0x11d43698421153a 0xab441088818d9a 0x3e607c88809043) (w 0x1b4c54e82311405 0x21f43668a5b08ea 0x3e414d8ae50fa2 0x208436585bb0db6))) (q (q (w 0x127436e845b15ee 0x1b7c10788290dc2 0x18f207cc021046a 0xe9c1e18a91141a) (w 0xc3c4ec83509043 0x20a6235856712c2 0x1d2a3e1c7c300f5 0x270a3a5c7070942)) (q (w 0x8bc50148818a76 0x270e3e8819a9353 0x23844a885271051 0x1b72414c4b90a76) (w 0x1b3c41489d98942 0x1c4425086fc940f 0x29661b88aaa8e23 0x1e8c3bf859b11a6))))) (q (q (q (q (w 0x19bc336802f00ea 0x260c225846112d6 0x281c01048d3874e 0x2aae25186e0940f) (w 0x128c37e4aad8d9e 0x281c5564ac38e2a 0x13742804a078042 0x2b0c48284b912c2)) (q (w 0x281c14d82a70e22 0x2342388c0f90042 0x234c203841515ae 0x15a421187e891a3) (w 0x136c26e81a706a2 0xe8452288e7104a 0x48440f88d10db6 0x85417e82bb0fa6))) (q (q (w 0x1f4e38880f90da2 0x2bdc3e8887d0329 0x1fa622d8a2f02b6 0x843e986d11002) (w 0x1b42388c71101f2 0x3e438887d3854e 0xbc53a40f98dbe 0x1d8c22480750122)) (q (w 0x164c3d483c307ae 0x1a6434b869f0f46 0x82388c415074e 0x234607c85a5155a) (w 0x22405680731551 0x2864366869900b6 0xef410f84750aa6 0x296a02dc6d1074e)))) (q (q (q (w 0x2a741308a390102 0x2b62a6818115c2 0x16a469c31513d1 0x2b4369847506ee) (w 0x1b6c36885bb0d96 0x2bdc370849d0b4e 0x200429d88d308b6 0x234401080f90b4a)) (q (w 0x169401088010fd2 0x1b4202dc8d101f2 0x1b8436d86cb0b76 0x1b7c02d82ad054e) (w 0x16e07c85a70b4a 0x239a056c66f0891 0x20a436e40f989ba 0x169437043778dc2))) (q (q (w 0x8424b849306ee 0xe0c3db45bb80b6 0x265c28481210db6 0x1b2c3e884b91262) (w 0xa6c36786e10dba 0x125c24d85bb055a 0x1b4402d80210926 0x1d3a3dbc5bb054e)) (q (w 0x169c37a87150f86 0x8424b87b70b4a 0xe9c2dd82ad054e 0x149c434402180b6) (w 0x12e43ec88e1080e 0x2a74501405b8a76 0x16ee1148181091a 0x2a7237ac21d11ad))))))) (q (q (q (q (q (q (w 0xb5c57747b7891a 0x1f0423288148f87 0x21a60bc8aec8fd3 0x1d463a984970ea1) (w 0x1b9a3a9c95112c1 0x11ac0dd81b506be 0x12e422d846d14d2 0x1cac397872d0a76)) (q (w 0x63425084a30936 0x20543fe87c086bf 0x8601086d48dcf 0x342397c30f10c5) (w 0xe4427f40d18722 0x69c1a884dd0ffb 0x12e447089510ace 0x1404198855690c7))) (q (q (w 0x218c42b84dd09fe 0x116c512846b061e 0x12e429f849b0e5a 0x155e203899e8663) (w 0x218e13480b11061 0x1632468c56107ad 0xfec37148d38852 0x265e1c8814e9263)) (q (w 0x163c4f4c4c1034d 0x16342938569128a 0x44e2a68112940f 0x181c2c9877f11a1) (w 0xe9c06d823f04ee 0xb0c35180b5043e 0x24c42ce86e281b7 0x24c626d89ac91a3)))) (q (q (q (w 0x14024d6c5350dc5 0x26b44684a1983aa 0x26b652181a691a3 0x2862521c4950dbd) (w 0x290c36e4a1983be 0x2062468c8d11487 0xb0c41782ed0f7a 0x29a40dd846c8f7b)) (q (w 0x14ec28f852111c2 0x23444f3859d0972 0x23461d3896a905f 0x29d653481b508d9) (w 0x10a62b384290b21 0x1b8a21cc16d0871 0x1102417c6cf105e 0xc7441f84cd02da))) (q (q (w 0x1dfc1eb88190b36 0x1954326861b0b26 0x25140d3483f8586 0x47a561c5270ad2) (w 0x2a84111411f85be 0x2b8e2938a6895b3 0x19343bf8a9712d5 0x1b82326c3a70786)) (q (w 0x2a5e36e849f893e 0x1744121864d0449 0x8961d383c30caa 0x2a5a0e1c1c301fd) (w 0xbc3b1464d905e 0xbc2e8822295cb 0x194432b8655028e 0x88e1d383c3044a))))) (q (q (q (q (w 0x1912326c64d0d9d 0xe1c227465185be 0x17145604ae78fba 0xd0c23280da95db) (w 0xd0e2b48afe81b7 0x164426282df1359 0xf0c00083c488cb 0x1b7a000c7a3162e)) (q (w 0x26b626684cf1302 0x1b7a571cae30b11 0x1b841fd8aef8932 0x2bfe41786cf0a6a) (w 0x17141ec82bd0c61 0x23404a83a704da 0xf5c2fc81908c63 0xa6017802d0052))) (q (q (w 0x1aec2fcc7d70475 0x51c330865f0ba2 0xe9c136863107b2 0x20ec08b47d78056) (w 0x51433088910c5a 0x2c4017802907ae 0x260422d844507aa 0xc5457481169077)) (q (w 0x8ec0a284711122 0xbc42ca81210a1e 0x197c31685d10d76 0x260441d83d90cc2) (w 0x9c24c86df08b6 0x2b144d686cd0fae 0x14d41d383d504a6 0x8401581f7088a)))) (q (q (q (w 0x190c30b87f0804f 0x12ac4c786de822f 0xc1c05e84f313fe 0xf143b18447888e) (w 0x1e8c3f5868d0786 0x166c35a86b70d72 0x259c22f83a71016 0xd6c4ea44f3935a)) (q (w 0x25ac33f89150ce6 0x170c30287f90bce 0x15bc1d382c505d2 0xd6e010827f050a) (w 0x1adc3f58ae507ad 0x26b41d3859b09e6 0xf1422382f089e7 0x1a3440786270ec6))) (q (q (w 0x183430787f50b26 0x259c1d38ad90c0e 0x13cc1628223135a 0x299a111c45f03ee) (w 0x198432f85d10d76 0x126436f883b07b2 0x1b34279835b0446 0xe9c36589ad12ce)) (q (w 0x117c37081f71376 0x78c4c042238042 0x88e11186d286b7 0x134430289fd0785) (w 0xa1413f816f027e 0x1ad417588750b36 0x2d455486270c2a 0xb0c4d28171022e)))))) (q (q (q (q (q (w 0x1b840fb8223043e 0x4fe22f8021074e 0x1b3a0b7c605116d 0x4fe2cf86db027e) (w 0x27e416282e902dd 0x197c33686bb0b36 0x18c401483d90b26 0x8e4142827f12ce)) (q (w 0x7dc1d38027135a 0xd6a013c2530042 0x1b3405886df0242 0x18644d281171016) (w 0xb9c1ea86d3135a 0x842cf823703ee 0x166c3f8877a8053 0x164c3bf83d70ec6))) (q (q (w 0xe9c01482eb0c4a 0x840fb808d012a 0xb0c3694029804e 0x1b3c01380210052) (w 0x2bfc3c6813f0dc2 0x9e368882f0c9a 0x219c2c683430b1d 0x45e2038a108053)) (q (w 0x2b0209fc1851619 0x2dc082416f83da 0x51c11d40b78256 0x13bc483880a820b) (w 0x4fe2a6813e828f 0x21604284030775 0x2b1a0f6c5a31489 0x150c2f6422380a2)))) (q (q (q (w 0x8e62d1895e846f 0x25921a1c54d1289 0x13c01244038a96 0xa629d8028804b) (w 0x226a223c5a50cf1 0x140e744ef8a56 0x73e2d38250800b 0x161a032c05100c9)) (q (w 0xcc41af42518b46 0xd7e29d84648663 0x293a232c5a31251 0xacc0ee44f391b2) (w 0x2bf426441dd8a7e 0x8ac0d38361067a 0x24f400481bf02d2 0x164429883d308d2))) (q (q (w 0x14fc219824b0a56 0x2615980a5048e 0xd7a023c137008d 0x151c4c8416990ce) (w 0x10543f686ca86bf 0x31c45d4361880e 0x2b5c0c3890104ca 0x1b2c159880712a6)) (q (w 0x8a42a482e712d2 0xf4403e800e88d3 0x233c0d386230ad2 0x231447b88bd0312) (w 0x116c4c08a2500d2 0x1524010853508d2 0x9c3c6835f0452 0x11a624c86e08313))))) (q (q (q (q (w 0x290c36f854913ce 0x151c4f341898312 0x13fc0ec81a68993 0x29241a845878a12) (w 0xdac24f859d12b6 0x1b2c185827713fa 0xe9c4b483c3078a 0x7dc0a3449f8042)) (q (w 0x13240f186e10242 0x127c36e845b1302 0x2e405d80b50d9a 0x1b6c4d2883f0162) (w 0xe9c1ea854707e2 0x51e01082c305ce 0x9c0c486d31486 0xe44512858683c7))) (q (q (w 0x162c4a883510a4e 0x14d4159895b1492 0x1e3224fc4b90b3a 0x78c24f86cb12d2) (w 0x1b7a0f1c0270042 0x1b4c0a381e308d2 0x51e36780270312 0x1dfc13b85610901)) (q (w 0x189405d80b50b26 0x62616182eb0d46 0x16342c7856913d1 0x69a234c86703c7) (w 0x5a4293856915ee 0x127e0ae89f482d3 0x1afc11f8051161d 0x19b435d87ab0236)))) (q (q (q (w 0x19842c9865f0ba2 0x60457080b10ec6 0x824035411b8dc2 0x15fc19d833d00c6) (w 0x4cc058846f0d7e 0x8944b58657028a 0xe9c203881b0b06 0x26ec29a86cb147a)) (q (w 0x127c007406b8042 0x5e42bf83650182 0x1ac0b481a305c2 0x124436e89bb0d96) (w 0x1b84010811b0dbe 0x25f2035c54901da 0x259c35d84f10f52 0x133c03586cd130e))) (q (q (w 0x3b4370811b0dbe 0x1afa035c0210a92 0x19b400f87ab01c6 0x3c2c989f50046) (w 0x2c406080c70ec6 0x1b84010818115c2 0x1ac369402381da 0x1ae0a3878d0da2)) (q (w 0x2ec1a480db0c65 0x167415040db934a 0x1b7a071c6dd031a 0xee443283d708f6) (w 0x36c00186150cb2 0x115c161818d074e 0x269405a80bb043e 0x51c035878d0042)))))))) (q (q (q (q (q (q (q (w 0x27ec067406b8da2 0x2b8443981dd0be2 0x113c276859a81b7 0x164c32f866d0d76) (w 0x98405882bb0ec6 0x46e114818115c2 0x56c2c2833d08dd 0x982104cad3139a)) (q (w 0x1b7c365818101b6 0x82436e849112d2 0x15241148a3d0dc2 0xef42b786d30222) (w 0x843c6853507aa 0x157206dc14700d6 0x44637083bd12d2 0x144025804f0259))) (q (q (w 0x14d4088812d939a 0x19da088c021088a 0x1b2c15981dd0eba 0x1b7424889690dbe) (w 0x44409684e9077a 0x1e3401084450a6a 0x51c03580db04a6 0x149c2c8406b8dc6)) (q (w 0xc1c4f8859081b7 0x58447d4111880e 0x8a429f88e10492 0x13442678a50825b) (w 0x82634384d8828f 0x8fa112c5590f71 0x241c2cd41498292 0x1b2c20a89828543)))) (q (q (q (w 0xcee0448807074e 0xcec1a4c1310d95 0x2bd440380b10db6 0x14d403580890a92) (w 0x1ef219dc0270042 0x180436581730262 0xacc36986db0d9e 0x2244c887cf04fa)) (q (w 0x5ce2ce80210a6a 0xd96370886f0d9d 0x202c090835b15dd 0x7dc17383d5135a) (w 0x269405882c30dc2 0xd9436987850d9a 0x1b6c01081730d9e 0x1b8c03580270676))) (q (q (w 0x2c0408c402787e2 0x9e01386e282e7 0x62431383091125 0x62616183a705d6) (w 0xb0c26b8959057d 0xafe1d1862e83ef 0x364313856304dd 0x7c421d82ed0bfe)) (q (w 0xdea06cc5e10266 0x144032804d0636 0x36435f83a3026e 0x7dc560818903ce) (w 0xf5437084a908ee 0x3ac0c68089077a 0xb0c36e810b158a 0x283433e821f004e))))) (q (q (q (q (w 0x1b4404a85c50b7e 0x844d280750176 0x1802032c06b0da6 0x28f436e80650922) (w 0x124436f40658a6a 0x2b1401386d30046 0x1d6035859d0dc2 0xc745288adb0881)) (q (w 0x1fac43283d702da 0x166c35e86b70c36 0x177a06cc1c709a6 0x2b0442781890ac6) (w 0x17142fb80d902ee 0x269436f80bb0b7e 0x23404a821f0922 0x1b8403a82c30da2))) (q (q (w 0x6341d380650b3a 0x8403586dd0db6 0x2b044b14065804e 0x129c3f881f70d7a) (w 0x1714071867d0dc2 0xb0c4d280bb141a 0x2b14013818d043e 0x1b440358095011a)) (q (w 0x36619087ca80eb 0x38e1d383d70ec6 0x9840cd822f065d 0x101c1c4844882ef) (w 0x5e423f816910a2 0xaec028817702da 0x1fc44fc86bf0a16 0x19b435d87ab0b2a)))) (q (q (q (w 0x19742c9865f0cf6 0x1b8436f89ad01c6 0x152451e80ed0046 0x23404a80750da6) (w 0x1ac56285350da2 0x9c22f810b0042 0x202a011c6db00ca 0x2dc16384f109da)) (q (w 0xb0436980ed0dc2 0x2124368808d012a 0x1b6c01186cd0042 0x1b4a011c3f100d6) (w 0x144364406581da 0x66c3d587f10236 0x75c33686bb1092 0x164c32f82bb05c2))) (q (q (w 0x2c40bc83d904c2 0x8a417288570db6 0x14d41d38549071e 0x84173806b0112) (w 0x1b8436980270046 0x18ac2cd406580ca 0x4c423083f508f2 0x15741b086df06a2)) (q (w 0x1b6c36e89d70586 0xa7c42b815b159a 0x14943e784bf049a 0x16744c8835f0a3e) (w 0x22429a83a7077a 0x9c011802100d6 0x51c2cd407580ca 0x260c230877f0176)))))) (q (q (q (q (q (w 0x225c09884150cda 0x1cc0ee86cb0122 0x1ce01082c3074e 0x1cc0ad8b09001d) (w 0xef436f8b0502b2 0x9c011806b0112 0x19403a86e10db6 0xc54025800e80cb)) (q (w 0x1ce4c58693139a 0x19403984910db9 0x1ac04480750dc2 0x1b8c1f880270046) (w 0x9e161859a8047 0x1792032c857160d 0x185430987f50c4a 0x87c52b8ac110ea))) (q (q (w 0x1c2a035c5c50586 0x1ce22187090926 0xe9c40a81110785 0x8c2a986990f46) (w 0x1c1c24d874c80eb 0x2de24d86de8123 0x276436740e38d9e 0x4461ea83f281db)) (q (w 0x141c18e81d710c5 0x15340c284dd0882 0x5a607680228237 0x166c13682e91149) (w 0xdc44be844f0b2a 0x1dfc35085d106da 0xf5c017869f0f52 0x154c34b859307b2)))) (q (q (q (w 0x102431c4177874e 0xf6401788210822 0xf5c0bb8189874e 0x164c34c87a3074e) (w 0x154c34f87a90d2e 0x29b421c859a838f 0x1a5c3bf859307ae 0x1c740fbc2c303e3)) (q (w 0x2a541b888a084df 0x156401083a707ae 0x1cbc1a842c18b22 0xba622d853b1262) (w 0x12e429d85570b21 0x143c13680008613 0x27e42cd8595058e 0x5dc3b1802f08f2))) (q (q (w 0x164c34c83a707ae 0x62a986970efe 0x15641848a5900e9 0x1ee405a82b30b36) (w 0x14ec38f86f30586 0x1a7c3d488970972 0xf641eb802f0efe 0x842a986970b26)) (q (w 0x90a197c023074e 0x24c143881510fe 0xcee2a986a10ba2 0x4421adc4a30e41) (w 0x4460118551077a 0x289442b8ac30611 0x12e429d846b060e 0xd7e22d83430a9a))))) (q (q (q (q (w 0x13a40d481bb0581 0x11dc34b877f0b26 0xc1c1e08407131a 0x12e429d845b08d6) (w 0x1a643d183a702d2 0x17720d4c0230aa6 0xbc37586390566 0x1c4448d841107b2)) (q (w 0x1dfc2c983d703ee 0xf0420384770d2e 0x154c34c87a3074e 0xba2160c0230042) (w 0x1bc415984290f9e 0xb0438d82c301e6 0x1e8c1e086a10c5a 0x205404485530d32))) (q (q (w 0x29a41af846b060e 0x12e429d845b0352 0xe9c011802102d2 0x11e40c4871281e7) (w 0x14bc131418986e2 0x6ec18441a98a42 0x11ac2368a69060e 0x12e429d84ef0352)) (q (w 0xb062a986970efe 0xb0c38f849b0dfd 0x6242cd82bb0582 0x1ea434c87a302d2) (w 0x2c43bf83d70d3e 0x164c079809107b2 0xe9c01085530d2e 0x91403a42c18046)))) (q (q (q (w 0x11ac2908af50112 0x5a425c853b096e 0x1a5c2c983d90162 0xb0401183a70aa6) (w 0x1d6424d86e885d3 0x205418480890566 0x15bc27782e9060e 0x1ea444b877f02d2)) (q (w 0x2441ec80b10d3e 0x154c34b859301e6 0xb0401183a70042 0x11e401386fe85d3) (w 0xb04174832f0936 0x1dfc079809107ae 0xe9c2a986970b26 0x9e0b480230042))) (q (q (w 0x116c4c681bb14d1 0xf408e86f881e7 0xaec163812104e6 0x148429781a706fa) (w 0xdfc17587c513a2 0x29d40db81d909ce 0xe8411c84ff03ce 0x168c25c853b01e6)) (q (w 0x9f42a986a10c5a 0xe844e4823883b3 0x1e8c02d81d910ae 0x9c2d185530d32) (w 0x841d381690972 0x7dc0e340278046 0x2ab202dc553074e 0xf5a013c023004e))))))) (q (q (q (q (q (q (w 0x20c20b4c2c70542 0x18fc33180b1063a 0xaec2cd41d98302 0x110429784cd04d2) (w 0xf6418e80b10916 0x15342c9877f07ae 0xa861d389ab04e7 0x7442cd42c18302)) (q (w 0x2ac448b809514ae 0x1c6c16188750fd2 0x186c23b83a700b6 0x154c34b877f0d42) (w 0xbae0fb870c85d3 0x154c17582e904dd 0x9c0c682c1074e 0x29f2137c0230042))) (q (q (w 0x13c2328667158a 0x20c4007811b063a 0x30406385190a5e 0x209431f81d90162) (w 0x15441de83d50742 0x9c0c0854d0b46 0x2b7a08dc26f0046 0x295c21681d98276)) (q (w 0x245c0448095158a 0xb0c43a87e91562 0x9c0c683a70da6 0x842a986a10c36) (w 0x9c1d088250046 0x46c13784770b46 0x253a08dc6dd0da2 0xf5c28c842d063a)))) (q (q (q (w 0x1b3431481690d96 0x164c2d18027074e 0x842a986970efe 0x9bc368854d0046) (w 0x247c36941698236 0x1c343c286f684df 0x46e08d816904de 0x46c0b4c4930dbd)) (q (w 0x1c6a08dc6dd0046 0x129402d867d1566 0x1f2a160c55308ee 0x7dc1eb83d9005e) (w 0x9ca174c6970b26 0x205434b82c10302 0x1b440c683a70aa6 0x9c274845f0042))) (q (q (w 0x12e422d846b060e 0xb06011811b0a76 0x168c25c842d1401 0xd441d0814e8613) (w 0xc241ce84230856 0x8417382c10b46 0x53e08d84b9004e 0x9b41e180bd0789)) (q (w 0x6242cd40bd805e 0x5dc1ec80bd058e 0x1e8c22f83a707ae 0x1a5c3bf85930d32) (w 0x842a9869f0f52 0x51425b40bd8046 0xf1413e83070486 0x12e429d83a700ea))))) (q (q (q (q (w 0x1a643d186a10ba2 0xf5a03ac0230aa6 0x2f436d417788f2 0x74452b418984a6) (w 0xb0c43a859b08f6 0xf5c05e888f005e 0x186c013818d074e 0x1a5c3bf85930d42)) (q (w 0x2f601180210aa6 0x2ac40ba8aed12c5 0x1c6c1618875043e 0x2540c480bd0e9a) (w 0x1a8430d8075011a 0x9c0c683a70aa6 0x840a7811b08be 0x8e205ec6d10046))) (q (q (w 0x1b2c216802903fe 0x2ac42f2414f8b46 0x174431682c3043e 0x5d636985530d42) (w 0x9c03a8093029d 0x1d636880bd0236 0x1b72032c53f00c9 0x2b5c40340bd82d2)) (q (w 0xa84011411b8d96 0x1b4a0a7c0270302 0x841d3855303ee 0x62644b86ca82d3) (w 0xf0a11cc69f0f52 0x1dfc4aa888b022e 0x1a6434b831d0f46 0x14fc1d385531062)))) (q (q (q (w 0x153401181110b46 0x280c15d8add0162 0x9c03a81810452 0x2244aa8064822f) (w 0x2c44188117063a 0x9c03a8add0a9a 0x248c0d341178046 0x2f2150c53f10ae)) (q (w 0x3e208bc023022e 0x293407cc2a103fe 0x1a643d183c3080e 0x1d401383a70aa6) (w 0xa8601181110b46 0x1b2c06881e701dd 0x108c215842d06a2 0x154c350862d0b46))) (q (q (w 0xb0c1d0882501f2 0x1d401382a10da6 0x45c01081110b46 0x3be01180bd0046) (w 0x149c470825106a1 0x10d444084230856 0x4442d180ef02b6 0x1d4203ac02700ea)) (q (w 0x14642c640ef8d2a 0x1d440040f98a4e 0x2ac400141118046 0x154c30c87e90d32) (w 0x1082001c21f074e 0x40e3411783c2 0x71e41186de8003 0x94c088845f0001)))))) (q (q (q (q (q (w 0x1c4a000c0230042 0x4128c715092e 0x60118075029e 0x94e3a684970e9d) (w 0x8c03a814f0002 0x11dc02d80208003 0xe9c175405b8046 0x8c01080010aa6)) (q (w 0x1ac269859a8543 0x1dfc013818d0586 0x117c558874f0d2e 0x8403a85530222) (w 0x23404a83a70046 0xa8402d871b0dce 0x4088853b08ee 0xb0c334405b8046))) (q (q (w 0x23404a85bd0be6 0x2ac4350861b0006 0x94c1d385530d2e 0x402d82510eb6) (w 0x9c0c680230042 0x1d4370400180ea 0xc24b86de8007 0x16e011814f0007)) (q (w 0xbc15e863b0645 0xd1c3b183d71032 0x90c11f8285083e 0x1c841ab89cf028a) (w 0x205437383c3060e 0x111403a83a70ade 0x1e8c35085d10002 0x1a5c3bf85930d32)))) (q (q (q (w 0x16c19d84770aa6 0x84088845b0a76 0x764137414f8046 0x2b14558842d00d6) (w 0x117c0c683a70da6 0x8402d85530002 0x9c22d8af708ee 0x23404480230222)) (q (w 0x71c368814f012a 0x2b2a000c02300ea 0x444000802314fa 0xe0118003004e) (w 0x404489f302d1 0xc0118111004e 0x603a8023038e 0x187450d83f707ad))) (q (q (w 0x10bc1a840038c76 0x43c44021884a 0x9e0248aa68047 0x1b2a02dc5a107f5) (w 0xbfc35f82ad025e 0x1ae09082db0fde 0x1b2c35f82ad0d55 0x1ac36681250252)) (q (w 0x10cc4da406b8242 0x4462a68a0680eb 0xf5c1d682771229 0x53e227838514a2) (w 0x116c2b483c907a1 0x14f418082011226 0x11a4101830082d3 0x22a422741d9855a))))) (q (q (q (w 0x2a441d689148403 0xcb401342518892 0x8741344027830e 0x290432886cc84a7) (w 0x16342c4827d0382 0x26340a586dc84df 0x164413e81bb0486 0xdbc4a442a18982)) (q (w 0xbbc40b859b03d2 0x16dc15086450576 0x113c1a9840704de 0x11142a884ef0896) (w 0x2a8400086d70a7a 0x28fc36541e98daa 0x7a60f486ce84df 0x4240518027001d))) (w 0x15421982b50d52 0x4cc32886cb0d7e 0x7a409088490262 0x9e36a80010dae)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(1,8215222671296837608235124740685830),(2,93702598165064096694992915),(3,6287759921559154487902266057605124),(4,139102516584605),(12,103366240837765),(14,98967322140813),(16,139103053717710),(17,16979525719),(18,9298240002965606924421),(19,2341916613347631906001857355462252253583378843999360426004),(20,9445872502353861918877),(21,436884902009806879),(29,6494006103054195196039),(30,74357424264358147099312296),(33,59848285192545700758487175),(35,6383334645262242160775),(38,7674638256169058181253),(44,1121527164602957921),(45,1139547611298848961),(48,52896666541324006669254792),(50,1139510223205376148),(52,1108016912255041711),(53,9445872482560168960033),(57,126459139391609),(58,9445872506201683009693),(59,62871780364728738858016904),(61,12544222866021097578525),(66,117661972979867),(72,1035951070872805472),(75,56494056017969720086927536568496480277),(84,76472380379407893694480530),(85,116560313417877),(86,228704928890960),(87,123160269340830),(91,15436029993),(94,15436906617),(95,767606847874518221259964399634),(97,7932901679850289528979),(104,1153054011261837488),(106,9445746381770133438623),(108,255041944849045824154621853700),(109,9335151509363719110844),(110,7896165820435117408342),(111,968373436358566035),(113,15436415097),(114,549492487027671072),(118,15302197369),(119,131956832239737),(121,73753182900152591254454440),(124,1153060608063275196),(130,11363464594523139973161),(131,4612122915425703477313),(136,633901773675301928532467744951),(137,1071983717189468310),(139,72544367761002404471300265),(140,549703412597448901392638066830),(141,1139511323186479132),(143,67102135271650004401569934),(150,633901773564567397252698906774),(159,8523220018653901873302),(163,4169464099250867585028),(164,11363433067675876753413),(167,58492968678426027345008796844060360708),(168,30225285519868054475153412),(175,99517413433477),(180,2854839791048769409241396382315415102081466513),(183,14905478154053432549425),(184,3210102794234831904775),(185,549703412597462412191520178318),(186,30242391323283182979894376456209629202),(187,1540292102368976978),(196,1585352837251637313),(199,1072075721353374567144484126761),(208,220455974060076),(212,124807321936022),(225,71635791567149200395419796),(227,16108011641),(228,1720545485649223727),(229,4132570621553037377552),(230,25635987503),(231,9335079445720085209256),(236,5192923329948073348983536592617629),(238,139100368904339),(241,77380587606848379209351342),(246,1139543211977056432),(248,13909885410925183746103),(251,13909885410925183770679),(252,11806425167262682431505),(256,115465403821309382422552608),(260,12064675088394053337134),(262,1387212592636002324),(263,77380587548275193089949817),(272,1387177408666705956),(273,1040445326530781329),(274,210023565762615),(275,1040435979809603753),(283,125909249466501),(284,1697942827935899713),(291,103366241058964),(296,67797768040060713401005670968328904710),(297,9076653868810755031091),(303,104465886920854),(307,1107989974220185750),(309,25636085819),(310,25691666153878105062809606),(311,77380587633871625771253788),(313,15238051037014466945106),(315,224851335888900),(317,42540367064263657467487033707698839709),(330,37478951172067865758367772),(334,103915996954781),(348,9298023808193998979227),(350,222105711403052),(351,8892118866382264983697),(357,25636069407),(363,106115691282591),(366,2039892),(367,105015642783903),(369,103916332499109),(370,74357940782199410422628500),(372,933476608297362271839826624516),(390,3689691126247949647876),(396,1031448573777313925),(402,119861197504711),(408,633901773564567399447560454185),(417,1085494518957400239),(420,85768417058849),(425,193520556679200),(428,12544276913065118244884),(429,1080963974247661609),(435,138554573168781),(436,74357940741665912788271252),(442,9445818463007295275182),(443,9445872482560504627300),(445,4665484110048072876624641868832904),(455,1098981675453816980),(463,72845344589573134576918664),(474,1139531116677685405),(508,15385147558010829815834),(509,140754200461543),(511,9445818439364641030301),(512,140754200477877),(513,8523395679381877997718),(514,563003285909782560),(518,1585320401255530525),(525,15385147574503101579341),(528,8855477612800871088297),(532,9335151509363181977757),(540,127001042673703),(543,1720442132025958439),(544,130857387475110),(547,76473450488728050480898217),(550,12986944727638283100177),(553,77380587606819239265419357),(556,224307217989731),(560,3579082729299630407712),(564,77380587606848379209236637),(567,129757741613220),(569,77380587570812985120686244),(570,391859900516835359),(576,188022327517254),(577,131404995559591),(580,4464566959640202780692),(582,9334921796642577686697),(583,6937173413731375992851509940633687),(600,37783101318059662709833774),(601,1878069770868924493),(603,1139543212245418148),(618,210014909030479),(631,210023566729366),(633,6896328780477671077391603794493444),(649,15385147561308760498229),(653,8449559153044570308740),(690,77380587633871626240901277),(693,74357940935341591244529842),(701,1711436585126035516),(702,14020088505352482988085),(711,1153060608667254972),(713,3383639),(715,132506520756388),(732,213856219611140),(733,9335092938926110187689),(734,216055242866692),(736,4612100396326377136148),(737,213858904293420),(738,222652312633348),(739,3320765255824324354092),(740,210562987032656),(741,15385147558008749203476),(742,1121526064957112516),(743,66526963793952),(744,3547445),(745,1724914395572043808),(746,1085498366040055973),(749,11437445232199360487465),(759,8117288054694178029629),(762,3252519),(764,14094699641476494041124),(765,3547433),(766,216060075294796),(767,217707194990636),(769,222105241501740),(772,72845455256526777146785932),(773,11400650838089163833364),(776,2140029502323630850052),(777,3383607),(779,3137847),(781,3547447),(782,222657145061452),(783,1026918033095172228),(785,1121499673590669445),(790,3547457),(794,33853944789819434383802372),(796,3763541157889266212870),(800,1153060604975915181),(802,1040435979809554582),(803,11437373174605322534943),(804,1040455772025577638),(805,8892371075658985758865),(807,1878051627853185044),(809,13909259409475521249300),(811,414379000178327572),(813,37782695435645196773670965),(817,1040455772025577641),(818,1585335794821242909),(821,14131746239366994255894),(824,2891897),(826,1878069772278399068),(833,56494461720635688689786308427396980797),(834,33854018585810625662386222),(836,1396163716932083743),(837,33854018585804027250196524),(839,562996686826676253),(840,1860053722890649650),(845,563017031751532604),(846,11806208974137992675345),(850,9002857884217016131718),(856,25569501246),(857,9445872482560169549984),(864,711654512695975969),(865,4612149924926826389545),(890,1040432130981879859),(919,1139544861513105613),(933,1026943871618064480),(937,77380587593330981445533873),(943,25636610110),(944,210015109963807),(945,188022327517206),(946,6383316631413488566420),(947,14020088513050138124341),(948,25636266046),(949,3416445),(950,1589839396126556220),(951,4612235516962065317968),(952,4612235516962065317920),(953,130857387319462),(954,188570405363734),(955,188022327238678),(956,1396149973036736534),(958,12544348973408069525524),(959,3383679),(960,563000535318757431),(961,563003283896442909),(963,23690330174),(964,983124),(965,2039904),(966,983136),(967,3137657),(968,106115557081245),(969,4612100385331395133472),(970,4612235510914415558688),(971,1843284),(972,1153027619291390109),(973,23690428526),(974,4612122918174146879519),(975,3121461),(976,1761364),(977,3416405),(978,3579082728200118861844),(979,3448953),(980,3514721),(982,37783433282889047305846804),(983,25636610158),(984,3449173),(985,15827743311141397766173),(986,1720563081526566934),(987,9334921801040758481065),(989,210015110045751),(991,3407993),(992,544965795038658580),(993,633898145016036473604085645471),(994,544971293066657824),(995,544971293200875552),(996,562985690770702367),(998,2629943),(999,135802303979668),(1000,106115355779241),(1001,139101174472756),(1002,1387138925356941332),(1004,9445872508951536042172),(1005,66526963695648),(1006,3320765255823988736044),(1007,968374537145360519),(1008,4949474988139360190908788021829652),(1009,1098995419684708499),(1010,9445818439365111021737),(1011,135805055565988),(1013,3449175),(1016,210014305050686),(1017,124807187701924),(1018,3416373),(1019,1139543210634780829),(1021,25692699239112873404039188),(1022,1153054011731837135),(1023,15301812337),(1024,16107995257),(1025,1040432130579153028),(1026,1071983718196240553),(1028,855784546259771542),(1030,29319587432472643843104788),(1032,138544975421525),(1033,1085473624411111560),(1034,544983389372448788),(1035,25636331582),(1036,25636094003),(1037,139103053660317),(1038,1531270607113969684),(1039,127005405552775),(1041,16107118695),(1043,1720563079982858262),(1044,9445872508951535820988),(1045,968374537145335958),(1046,1085473624411127944),(1049,4612100385330925142045),(1050,2398346975800010735636),(1051,1711436584387518493),(1052,208915598639164),(1054,208915598770236),(1056,125909249728676),(1057,940937193163791765516623454290),(1058,1085498366040080493),(1059,1387154318989631508),(1060,86867928686625),(1061,132506654990502),(1062,4501514517373711433798),(1065,9003042535651304448173),(1066,76171329727819428086251716),(1067,139100905971886),(1068,66497856775239681491239059),(1069,210564866080828),(1070,37783433305410893599178784),(1071,1387141674270367780),(1072,9445818439364641202336),(1074,1396149973036736550),(1075,139100905914525),(1076,68915524037109542349537449),(1077,1720563079982800927),(1078,208915598770268),(1080,9076653868811292082326),(1082,1396151622304178214),(1083,532369531816794499237045960839),(1084,1531305793096949828),(1085,1098981675453816996),(1086,1040433780048076967),(1088,1139543212245663908),(1089,37783433354950489835978772),(1090,114860497212369227316109332),(1091,106115557138606),(1092,15385147558010427047996),(1094,1098977826827509908),(1098,12544222866021097381908),(1099,1585320400853147677),(1100,25637150842),(1102,846825343151766333608108015703),(1103,68727597662268),(1105,8523260544995784310824),(1107,14020088513050473963612),(1109,75566940623001156840734867),(1110,210015110045727),(1111,12544348967910376710164),(1112,1098981675319574661),(1113,4612068869480053448724),(1114,5192923331761572853445514652680351),(1116,12544348966810663952413),(1117,105565935476894),(1119,117658348609669),(1120,9003038032051945513128),(1121,9076694401208206639236),(1122,131957435981998),(1123,4095641104608263618604),(1124,1071983720276615343),(1125,9445602261084499345565),(1126,115465034386579483327250519),(1127,1139542110049312935),(1128,3579082729299831422996),(1129,77380587633871626173907101),(1130,9445818439364976763040),(1131,1040432131183337631),(1133,562997787881824287),(1134,1108012517094375535),(1135,626464157218722868461999202452),(1136,9445872513900143747260),(1137,103366241058837),(1138,124806717800596),(1139,1153054011731746992),(1140,77380144848943669407244448),(1141,127008962699430),(1142,1085473625753428145),(1143,1040432131183132807),(1144,9445818439364506919072),(1145,14020088513048594579485),(1146,1031423832416747653),(1148,1107986125795221654),(1149,9335183005420965167254),(1150,1040435979809628310),(1151,116558702747783),(1152,1121500773102297223),(1153,1099010815599329485),(1154,139101174472878),(1156,1108016365720871110),(1157,1121499673590669476),(1158,1121500773102297238),(1159,140754199961781),(1160,77380587620358628872519861),(1163,1396163717401862163),(1164,9076667379610442522774),(1166,1585320401255964704),(1168,3579082728198776291348),(1170,210014103330847),(1171,1139516820879220884),(1173,229256563884124),(1174,1711436585461653596),(1175,1139516820879220900),(1176,1108018014988288207),(1177,25636069431),(1178,25636118587),(1179,130857387704535),(1180,1085476375001964680),(1181,14094897806459651350560),(1183,74356870862035935812698271),(1184,33853944789827131569438764),(1185,9335137974922719256721),(1187,86867928424477),(1188,115455736538452910642937900),(1189,1531274456948449348),(1190,25637544058),(1195,563003285909766176),(1198,1585335794821406752),(1200,132504104681649),(1205,3579082728200118468628),(1206,549499634189041696),(1207,4612194981816639914016),(1208,131957436063918),(1209,981902380739747991),(1210,3088737),(1211,76473782561672966145056988),(1212,9445872513900143747292),(1213,1139543209829392544),(1214,1585320400517603359),(1215,114856402354971225879183420),(1216,1121527164602982497),(1217,3579082729299630096406),(1218,7047093135904143048724),(1220,37782510945686459863269398),(1223,1121526065091354820),(1225,210014909112399),(1226,140754468937974),(1227,1153054011597578447),(1228,1031424932129906845),(1229,1031423832416821381),(1230,68727597809726),(1231,544986138151632964),(1232,2547833),(1233,1387141674270367764),(1234,391859901187940374),(1235,1535760461839351828),(1236,1040435980078080166),(1237,3375225),(1239,130857387729111),(1240,11363577188362316300317),(1241,1040432130579267720),(1243,127008962683044),(1244,129757741752484),(1246,11806353092076256960529),(1247,1121499673456427156),(1248,131957436178606),(1249,869296994006646920),(1250,563016481458937918),(1251,9445818463005819019433),(1253,68727597441079),(1257,130857387614374),(1259,1153054009650970799),(1260,15301812265),(1261,1153054011731607661),(1262,1099008066954502340),(1263,1099008066954502357),(1264,129757741613093),(1265,9445818463005751771311),(1266,127004935749767),(1269,1040432131183288470),(1270,9335178535360133562461),(1271,1031424932129833108),(1273,1031424932129874068),(1274,92919873962117),(1275,1860034478551121942),(1281,1040435979809603750),(1282,563009333559468064),(1284,1040457421293019305),(1285,563010433071095840),(1286,1842018980395655174),(1287,15385147560759206117436),(1289,14020088513049064284205),(1290,9445872506202622533789),(1291,15385147558008279416877),(1292,1153054011597119655),(1293,1468229559052197894),(1294,14094852751219776479254),(1295,4612235510912603389981),(1296,25637544061),(1297,3579051190354920579092),(1298,1139536614974202029),(1299,815248301188522150),(1300,1040429932092973222),(1301,131957435982001),(1302,210015110439015),(1303,1031430430090764457),(1304,1031445275242807444),(1305,1108012517094137991),(1306,792728653515522181),(1307,9003042556543770403012),(1308,77682560577619534850367654),(1309,140754200477925),(1310,140754200461495),(1312,1441187618913255455),(1315,11363649242107861958661),(1316,1153060607526084765),(1317,11363649242107862130708),(1321,1022438075987951764),(1322,9482747966750479745108),(1323,30829305680793252013326340),(1325,1040428282288586898),(1326,96768366002309),(1327,8744747577974843482260),(1328,136905304703072),(1329,1071983720276615337),(1330,25637150845),(1332,73753182891143742128226472),(1333,1540278906819895315),(1334,207262103035942),(1335,1107989974220185766),(1336,33551012259561783922475052),(1337,1108020211259728038),(1338,73753182891143742128267432),(1339,1711436585126027349),(1340,309518561313305554164793163820),(1341,6247616059698279057990599152410644),(1342,887275652884635668),(1343,15385147574503235821645),(1344,33551012273072582468943916),(1345,14647106637931078631428),(1346,102770058298488782395449373),(1347,14647097629632178044934),(1348,15089828495700107870212),(1349,9445602263833009979551),(1350,210015110160455),(1351,14094852772111974023247),(1353,563016479982395452),(1355,16107995177),(1356,1720502064537452606),(1357,9076838540037124972679),(1358,106115691372716),(1359,9076667379610442629270),(1360,11363487112520941248532),(1361,1783486479226732583),(1362,77380144655278989489995921),(1364,8458012418423302814398211323740166),(1365,16107118633),(1366,16107503737),(1367,9187518980837935988886),(1368,13909236889828251312135),(1369,123626574292487310632460309),(1370,7121294493398921978023),(1371,9003096601389706879145),(1372,1085493417432424617),(1373,1031430429688012936),(1374,9445602261084029583517),(1375,114859316620739711664037924),(1376,1819489987679658030),(1378,98966516178965),(1380,132502493905041),(1381,1040457421158785193),(1382,132503634845865),(1383,8892168405978568753288),(1384,626464157218668824716580651153),(1385,1031427681043259561),(1386,99516339626118),(1387,99515802632220),(1390,1040432131384615062),(1393,5192923329947888922090038879420584),(1395,7139648368056644460665193273491473),(1396,824246153117745284),(1397,9445723865417773875300),(1400,114362497957957),(1401,131957435982015),(1402,9076897063191639670932),(1403,1139536614974136489),(1404,9076883578784056729766),(1405,29319845718422571964424214),(1411,9002857884217687482516),(1413,4612194978517433884692),(1416,140754200338615),(1417,1040455771018887337),(1418,8855477612800871047318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675589,get4 s2675589 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675589 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeb43b4837114e1 0xd4c1ec83dd0f6a 0x1bd411e41e9926a 0x28c084827d10ce) (w 0x1afc007843300a6 0x4cc06380c10d96 0x7a409088490262 0x1b5455080270162)) (q (w 0x174431686d10dae 0x1a5c3bf85930d42 0x1b3c2a9869f0f52 0x61412940278002) (w 0xaac482823d153a 0x2ab20f4c54d04fa 0x169455642538222 0x112c20382530543))) (q (q (w 0x1a7c3d486d70a7a 0x1a842e8802703d2 0xad636880010aa6 0x1b3435f82db1549) (w 0x10cc3658125025e 0x446090853d0222 0x1afc36682db02d1 0x1124365838d024a)) (q (w 0x14f412984070866 0x7a408886e10242 0xad415080010dae 0x1a842e886d10162) (w 0x9c2a9869f0f52 0x1ed2013c6d30046 0x52c36e845b11ba 0xf743bb831d047e)))) (q (q (q (w 0x17442c9877f004e 0x154c2a686a10d2e 0x8c36886cf0da6 0xbb40b782ee8047) (w 0x10ac1a84027857a 0x43cb41118846 0x8e01181698db6 0x5aa0b7c181155d)) (q (w 0x7a60ca8a5d037e 0x1422129c1d7034d 0xaf2150c215088e 0x57418c41f383e6) (w 0x1dcc44e42b588b6 0x165415d84cd0882 0x9ce139850d0ed2 0xb063bf85930a9a))) (q (q (w 0x26ca175c5530d2e 0x30400782df02aa 0x45c5314309818e 0xbb40f982f0822f) (w 0xbae0c082ea83e7 0x9c0f9819f1581 0x67e0c082c0804f 0x8c2a986970da6)) (q (w 0x7ce1f786e28047 0x8e00086d70046 0x2162178c4390f69 0x1da40fb432f813a) (w 0x154c34b877f0586 0x21f4263835083ef 0x13342428487064e 0x15642b485670b2a))))) (q (q (q (q (w 0x16342c780f90a3e 0x84c028807681f3 0x48409783830d7e 0x112c22486cb06a2) (w 0x101c2198425085e 0x436b853d01f2 0x26dc36e40f98db6 0x1dfc3b481f08677)) (q (w 0xc41ee41f18d2e 0x12018c0bb04b6 0x180c2ff85c50bea 0xc424481f1059a) (w 0x9ac4db86dd148e 0x164c3bf89a3035e 0x1a8434b861b0ba2 0x1b8c3e08553028a))) (q (q (w 0x87c00086d708ee 0x9ba002c0230da2 0xb72011c27d050e 0x8a002c0050002) (w 0x10cc2b240238a7a 0x253424741af8a7a 0x2264293852b0ab2 0x96e2ac85930efe)) (q (w 0x11a2137c31706a1 0xb840d74317830a 0x1dfc2c9825b119a 0x304189800e84b7) (w 0x6bc29484ef07a6 0x14f412d8187030a 0x2620d7c77f0866 0x8ea04cc5b90bae)))) (q (q (q (w 0x8e01180990026 0x1b5c0028089035d 0xe1430e41af8002 0x9c1a9844f081a) (w 0xc401140278262 0x87c1618917044a 0x9c36581af0da6 0x17442c9877f0f52)) (q (w 0x1a5c34f862d0c36 0xb9c2a985b70d42 0x1b8c00086d7000a 0x1b840b484450da2) (w 0x5140a5833a8047 0x1a5c0cf8aac804f 0x29aa0d7c6e30aa6 0x2c40214225875e))) (q (q (w 0x13340de87b511be 0x60c0258441032e 0x40c07081090fa2 0x2ab41968139055a) (w 0xcbc04c8011001e 0x1b2c2198139055a 0x436b80050112 0x154c34b877f0b26)) (q (w 0x18dc07882508087 0x23c2de8277029e 0x1ea401882250086 0x1a5c34f861b0b26) (w 0x1b4c10f85530d42 0x11dc01186d5035e 0x1b440b486e10dc6 0x26843444023800a)))))) (q (q (q (q (q (w 0x8c36681af0da6 0x2b42011c6d10dc6 0x1140014043826e 0x1f140c883871582) (w 0x112c1a9844f058a 0x1afc09989bd03ea 0xc5c2d286d50086 0x18b429e84770866)) (q (w 0x1ea42c986a10bf6 0x67c36780270d3e 0x6140b680010dae 0xe2a986970582) (w 0xa1c17485110475 0x83a022c6a10ba2 0x22c02240f18b4a 0x42c00186cb011e))) (q (q (w 0x67c36780270112 0x436b85530d2e 0x166c40b81ca8007 0xb1c4be8353137a) (w 0x1b5400186cd1092 0x67c3d486cf01e2 0x1a5c34f862d0efe 0x1b8c00285530d42)) (q (w 0x2b3a001c4e90da2 0x5142838441066e 0x241411d887d09ba 0x3e413e82ab0536) (w 0x112a002c5a5042a 0xbf4090820308a6 0x9c11d827d05fe 0x1b542d280050d9e)))) (q (q (q (w 0x1b340f882bb0586 0x17443bf87a90d12 0x1a8434b869f0c36 0xc369821f0aa6) (w 0x14f40b484450046 0x1b4437180010dae 0x1912001c00105ba 0x13043e14005953a)) (q (w 0x8e2c6858f0ad2 0x8a013c4b901e5 0x8e29e84330272 0x14ac022c1530491) (w 0x8543f288b505ae 0x6dc282408b854e 0x2e4366408f8982 0x3ce28883d681e3))) (q (q (w 0x24207cc42506a1 0x22453d414f804e 0x78a0b4c53d07a6 0x278c4824191920a) (w 0x5e44824197842a 0xd442b38976835f 0x7b428483950222 0x44629d84b9042a)) (q (w 0x8a0e5c2c90c05 0x19ac4134023855a 0x2e616780b90eea 0x7441b882090645) (w 0x206412b83d708fa 0xb0c05d87690b36 0x184c2c9877f143a 0x2b8a0f1c9ab0177))))) (q (q (q (q (w 0x7b63ec82ab054e 0x14220f8c4b90a7a 0x4bc3628219072e 0x7c420380210b9e) (w 0x12e438080750dd2 0x23a448241f181da 0x1d4c28241f58242 0x23842ac8595099a)) (q (w 0x7d636a84b903ea 0x7d20f6c4b903d9 0x1ea422584490706 0x154c34b869f0efe) (w 0x7c419881ed080e 0x14120f6c0ed0a7a 0x113c3e2838303ce 0x7d61cb86be83e3))) (q (q (w 0xadc01482050d7d 0x4cc0fa808f0a0a 0x9bc2ca84cd03e2 0x17443bf87a902d2) (w 0x154c35086970d3e 0x14a425c82e7046a 0x25e42b385690ab2 0xf4a047c7d904fa)) (q (w 0xc4429e8473048a 0x14a425c86fd02d3 0x7c604787d912f2 0x14f4013849b0e25) (w 0x5a40f8808f0fb2 0x12e44bc87d90a52 0x1ea41a4844a811f 0x10cc20385530d3e)))) (q (q (q (w 0x23e07681ed011e 0x23c29e8235029d 0x5a438741ed81da 0x12e44bc852903da) (w 0x1ff20b4c08f01da 0x840a7885709be 0x3b425c853d02d2 0x265c048414f811e)) (q (w 0x23c0a787d90042 0x1afa010c0ed0972 0x1b82047c6cb025e 0x8636784a30042) (w 0x2a22048c1871405 0x164c100412f844a 0x1a7c3d486970efe 0xbc31c414f8aa6))) (q (q (w 0x1cb20b4c3d707b2 0x14f42d284b913be 0x84367849b155a 0x1b7a0f6c0ed088a) (w 0x126c188846b08b6 0x3b425c853d0d9e 0x111401085510b6e 0x642010c1ed05ce)) (q (w 0xe0c203850709ba 0x7b62d2844f0896 0x271a009c0130131 0x2d454140998b4a) (w 0x1de1c9807683e3 0x250a045c5a50115 0x8c04782bf120a 0xd02011c1210b4a))))))) (q (q (q (q (q (q (w 0x16943f241f58622 0x20b2100c2a70f6e 0xe6407c42059432 0xc4404c819715d6) (w 0x169405e83770972 0x124c24b84770ade 0x3e641186d50042 0x3e40cbc0030dbd)) (q (w 0x125c0f186d281f3 0x2ec38f40f981f2 0x3e607c81968177 0x12da05dc0bb0d2d) (w 0x8436e815b0622 0x1b4a0cbc0f90926 0x19b42c9877f10d6 0x22c10a86cd03da))) (q (q (w 0x8429e86df0daa 0x154a045c19701f2 0x65c0fb84e90176 0x26da045c6d30116) (w 0x26dc0e340bb82b6 0x22c010880102b6 0x124c395408b81f2 0xe8c36040f98e5a)) (q (w 0x8c2d2809900ea 0x8405e84b90daa 0x1b2a03ac0030116 0x2436a8023128e) (w 0x26010808b00ea 0x1b4c00484e903c5 0xc05d88008013 0x260108009038e)))) (q (q (q (w 0x2a7413081af1051 0x148429786d50b4a 0x12e41888ab908d6 0x24010853d017a) (w 0xc10086d48047 0x8e01080090046 0x140c0d584cd0bf1 0x18741c181e7057a)) (q (w 0x113c1a987c505da 0x4c4143840d029e 0x1ea435085d10c5a 0x154c34b877f0d3e) (w 0x22410640758da2 0x149c29e8a530b22 0x22c21986ca8117 0x1b442a986a10ba2))) (q (q (w 0x12dc235814500ea 0x12e4011853d0622 0x5e40ca4023817a 0x2b4c14f8857159a) (w 0x8405e802302b6 0x8400482eb0012 0xb544d44023838e 0xbac01040759386)) (q (w 0x3a004c0230012 0x2436d4021814e 0x14b42918a328013 0x6042a68a6e8047) (w 0x261f580088117 0x23d2021c64b0085 0x1e9c35640a7814e 0x53e26d89088177))))) (q (q (q (q (w 0x1e520cbc8470785 0x1d9a0d5c4190526 0x269c45c41af8956 0x125c39c41e38126) (w 0x8261f3873283db 0x9a2106c4a30e89 0xaac2c740418082 0x1454539420f8982)) (q (w 0x94624d87428433 0x2439c849b0e05 0x1c1212dc0030002 0x14d451e425184a2) (w 0x9de1f8873c84df 0x128413b429b8002 0x1acc1f587030e6e 0x126c14d42b78b4e))) (q (q (w 0x1ce42d386b30e06 0x2a7417f429b8006 0xaf649782a702c2 0xadc15e83eb0535) (w 0x244454f429b8b4e 0x8a41538201091a 0x249c0548079039e 0xfac14d81410b4e)) (q (w 0x8062d3826e839f 0x1ce410084930e79 0xfac39b81cf0006 0x7b42dd8002839f) (w 0x2c44088873d0e76 0x4460e783eb0b4e 0xfac088825b04ed 0x80624c873883db)))) (q (q (q (w 0x58409680050e76 0x2a449782a700f2 0x44438181ed124e 0xa6c0a083eb039e) (w 0x128439e40058b4e 0x141f582088153 0x4461f386d8800b 0x53a002c0050002)) (q (w 0x412096c54b064e 0x31404341058522 0x722043c3b70462 0x16ac430414f8f1e) (w 0x19140f081128393 0xaa0e7c1a3030a 0x1e406741ed8512 0x143c0d7846e819f))) (q (q (w 0xa24121823d028a 0x23404a8006835f 0x2345434007843e 0x2341d583c28413) (w 0x9be1a7856c84b7 0x221213bc92b0d31 0x154c34c87a30ed6 0xd9c2f785768537)) (q (w 0x77c27242b78956 0x1f2215ec48b090a 0x28dc42a42bf824e 0x59c00d83408583) (w 0x215423581bf06ba 0x143c28887ac837f 0x1a72120c60b0482 0x1dac55f42c58266)))))) (q (q (q (q (q (w 0xa4c0f142c98fea 0x19603285b483c7 0xb861258a29160d 0xba62a485ab1475) (w 0x3fa175c45b0c91 0x3a203fc07900fe 0xae4084431387fa 0x1dac0d741018202)) (q (w 0xae635086990ba2 0x1e4a18bc67108a1 0x7840d34331858e 0x73c46281128677) (w 0x70419d411387be 0x73e13885090a0e 0x112219dc41311a1 0xfea1a3c4130eda))) (q (q (w 0x24143a943578a6e 0x12ec4ee435d8406 0x32c2a783e086bf 0xd96338844886c3) (w 0x11321b3c4bd13b9 0x2414414436d871a 0x13d42c643778b4a 0xb1c2cd43858b22)) (q (w 0xd762d2835c872b 0x976298825d07c1 0xcac22d81df0915 0xe7627184e50a96) (w 0x153c11880c504c9 0x12c19481f4818b 0xecc04e83d28743 0x30a1d7c5410622)))) (q (q (q (w 0xa2c16940c381ce 0x1ebc0e9826b0fba 0x1874310855b0b32 0x40e3c8810281cf) (w 0x6aa135c2c31379 0x1dfc3d741ab8ab6 0x9c40db825285a7 0xee60988a1e84a7)) (q (w 0x1e241d384131085 0x1dac3d1855b0926 0xcb454d43d18d6a 0x78413443d38a9a) (w 0x7862a681851192 0x23f21efc271071d 0x150c03e83df0106 0xe3c03c88fc87bf))) (q (q (w 0xf7c299827504f2 0x150c114845b0a9a 0x9bc19982bc84eb 0x12f4127807d0a66) (w 0x2894238846d0382 0x15340c281a702c2 0x9d42a1822908b6 0x8a403c826484df)) (q (w 0x93a13cc54d04de 0x150c0b0846d0382 0x1cbc2b3835087bf 0xd34199885487eb) (w 0x20c29983f50ada 0xf7c0d38af903c2 0x1924243837904f2 0x116c2a6827504de))))) (q (q (q (q (w 0x3a041c5430452 0x8dc461848b030e 0x20c114845b0a9a 0x61e13b85528107) (w 0x9be2b6834f09c9 0x150c54e888710a5 0x9de06688ee84eb 0x9e636b80010db1)) (q (w 0xcce39e80010e8d 0xd361d4840f07f1 0xd9a010c09f0041 0x1eba1b3c5410622) (w 0x4721bcc75f03a6 0x14d402d40e181c2 0x4762a287e280b7 0x1cba061c2330185))) (q (q (w 0xa8c02242338a76 0xfd62a48918808b 0x9d21fbc54f127d 0x1694414427585b2) (w 0x9e29d802687f3 0x73a0c8c5a50321 0x68c43441cf84a6 0xa862d282a08347)) (q (w 0x239a0ecc5a503b1 0x21f40ef81c70b5e 0x28bc3e882a3110e 0x2a743e88a2683bf) (w 0xff60c0808b05aa 0x2244b88af11029 0x122a204c00f0096 0x102417087cf0a32)))) (q (q (q (w 0x270c22081fb052e 0x3bc1968183103e 0x3be007804b1576 0x9243e881df0329) (w 0x20042a1815b145e 0x2002077c0ef045a 0x3be077804f1576 0x87c55880b51551)) (q (w 0xe9c0588b150da6 0x71c22f85530d32 0x164c40086d10ec6 0x3bc04485530d2e) (w 0x77e00086e4816b 0x5142b882b708dd 0x1b4c0a087c11346 0x22bc40086cb0da2))) (q (q (w 0xf0c183840703be 0x1fd405a8001078a 0xe9c077876b0f46 0x2acc22c85128283) (w 0x125c24e83a70da2 0x1b4c37285530dc2 0x3be07780010282 0xf4c00780811405)) (q (w 0x116c58a8181022e 0x125c36e80250dbe 0x2d407786e1093a 0x20655687bf0002) (w 0x2d62a98a7d0571 0x15f416484ab13c1 0xa243b58307077e 0x4040dd810881df)))))))) (q (q (q (q (q (q (q (w 0x2d436a401d803a 0x2c40f08420816b 0xc7400783db0462 0x5d422d8a0907a6) (w 0x23401286d50512 0x164c1d380b50112 0x77c0c685530d2e 0x117c0008081155a)) (q (w 0x1b32012c801038e 0x87452f86470276 0x101c20e83df0d96 0x20541e084cb0112) (w 0x11b4183830f0da6 0x150c0ad8acb0106 0x1b540e386d108b6 0x1e8c350861b074e))) (q (q (w 0x77c00085530d32 0x20040128081155a 0x20654e8226804b 0x277205ac2150329) (w 0xc3c1af41018956 0x29dc341894a8277 0xe9c1a2840f1526 0x154c34c876b0f46)) (q (w 0x5d644486988283 0x5a40bbc1770f5d 0x29fc2c9877f151e 0x156c0a086990d2e) (w 0x9427483a70aa6 0x5da0f0c1df08be 0x118c4a54177874e 0x1e8c2078a770282)))) (q (q (q (w 0x5062a986990ed6 0x5a214bc1e10179 0x1b74259814108ee 0x2a3c274869903c2) (w 0x1b942c98025052e 0x154c34b877f0002 0x29fc0b44025874e 0x6c442f41e1951e)) (q (w 0x1a842e88291107a 0x1a6a14bc6990ed6 0x439b42b78826 0x982170c7410573) (w 0xc54238430f953a 0x40048738868b 0xdbe1b787ae86bf 0x69a1dfc2970aa5))) (q (q (w 0xf160d48809156e 0x89a1edc263045e 0x2c45f80d30612 0x28bc3e881948017) (w 0x13c51a40d382b6 0x8bc3e88b1287bf 0x10dc081422f8a5e 0x40e1a5834f09c2)) (q (w 0xc2c2c9812f0ec5 0x283452587fb0c0e 0x52c10f83a702e2 0x10262138a30825f) (w 0x112a206c2291055 0x1d2207c97b0242 0x1a401e40758302 0x107e1d383c0807b))))) (q (q (q (q (w 0x5544fa44238826 0x109602a860882ab 0x105c22483550ae9 0xe8c02881f48857) (w 0x10b651089ae83eb 0xeae28883ab017d 0x21b2217c0150619 0xc0a21ac4cd13b6)) (q (w 0xbfe2d582ff11da 0x14fc1ae88c112c1 0x2a021aec215054e 0xb2c1a9844f035a) (w 0x29041ca81cd102e 0x1a7c316877f0f52 0x4ac3e386a10d2e 0x221c368412b858e))) (q (q (w 0xae600482b8839b 0x45e0c081171405 0x1b820b4ca8f02d1 0xd7418241c98392) (w 0x236c36642a7854e 0x1b9436987890db2 0xbfc16b83e9054e 0x1b842d588f10aa2)) (q (w 0xb8a0e4c6d10392 0xcfc416881303b6 0xc0c1828271039e 0x9ea0e7c5ab042a) (w 0x284a0edc51d0a2e 0x522082c1050f3e 0x195c32a81f10ba2 0x5c420982090efa)))) (q (q (q (w 0x12d20a4c21f074e 0x104c3d2888306aa 0x29fc1aa80ac83e3 0x13ca056c413096a) (w 0x1ab41c3838b0f62 0x28142ba876f026a 0x7c40468095015a 0x5c40a485eb0d02)) (q (w 0x78c2ad8475020a 0x1b94209821f074e 0xef41f486d904f2 0xba436986cf05ce) (w 0x1b840e781c90dba 0x1122056c5510f12 0xc8c50d83710f36 0x5c431e84950cb6))) (q (q (w 0x104c1d3821f025e 0x9f412041058ab6 0x1b4c1ff88d5158a 0x9e43728413020a) (w 0xb741de83e90db2 0x73c36780ad0296 0x1b842d581c9046a 0x231c34540ad8f16)) (q (w 0xdd419f8204820b 0x1842097c2150a12 0xa4414181d3005e 0x260c046809501ca) (w 0x11842ad89571416 0x52620983a70676 0x1e3436c82790dca 0x15441f786d707d2)))))) (q (q (q (q (q (w 0x1b620b8c0ad0242 0x9f44df41c987d2 0x104c19d89570112 0x9e43c685250dca) (w 0xfbc20086d90dae 0x1b442d5855107d2 0x1b84056812102e2 0x5c2338634815b)) (q (w 0x1e8c3e0829b078e 0x173a0b8c5530d32 0x2ad406941cf882a 0x10f41b040d395a6) (w 0x78e01286d883a7 0x8161f381f18dae 0xd412f424187d6 0xfac0f84271806e))) (q (q (w 0x20f40d8824284f7 0xff405e41b18522 0x34c07142a781da 0x1b4415386d10106) (w 0x104c20c86ec81a7 0xb8e2038a30854f 0x103a17fc3e30db1 0x1d2c203855312ea)) (q (w 0x1b8416c83770482 0x169454e84c10b1e 0x28540a143038dc2 0x1d40c083370c92) (w 0x1acc15083750746 0x2a744b084c10606 0xb5437085a50482 0xb6448282d905b6)))) (q (q (q (w 0x50e1af874280eb 0x16943f283f901d9 0x19a150c6e100ea 0x9a408a80390746) (w 0x34429781e50a0e 0x15341a184dd030a 0x80c2d2897b0073 0xa84482807500e6)) (q (w 0x14bc01e40678dc2 0x9c53485010a42 0x8d4033853b0972 0xaac03a85a501a6) (w 0x1b8415089050406 0xe425c812e804f 0x80c01386b30346 0x34c11a82a1120a))) (q (q (w 0x9e03a86e10b4a 0x139201cc41714f1 0x7040e1403d8b56 0x2c4a033c76508da) (w 0x1ce22d8b1109f2 0x173423683cf0039 0x1afc2558407026e 0x1b2c16287670af2)) (q (w 0x1ad41dc862d0ed6 0x7b43d786cd0d7a 0xb9c29b86cf0ab6 0x7636b86d10512) (w 0x164266885b0f5d 0x20c368828908b6 0x20c266801d0826 0x1b9422d805900e6))))) (q (q (q (q (w 0x1ce2658a68803b 0x111400e85b506ad 0xfa413c401d85ce 0x44a00ec01d00eb) (w 0x7436941138906 0xba436a401d87de 0x1b5208ac01d0da6 0x8bc08b401d803a)) (q (w 0x1b643608148822f 0xcf4081806f0f12 0x98c1fa82f905ee 0xeec4b9808500fa) (w 0x694137853307d2 0xd3c1bf807310aa 0x1a401e89710696 0x20c36885470aa2))) (q (q (w 0x16408b83ef088a 0xd5c2d086e508b6 0xc740df403d8a6e 0x3c32d8315068a) (w 0x116c23b83d30db2 0x14dc37280830da2 0x8c41ab85a1022e 0xdf412e4073807a)) (q (w 0x1cc089848b057a 0x45c1f7803d0dae 0x151c02c8115003a 0x763c586d308b6) (w 0x198c2438a2b1625 0x2ba201ec1810a8e 0x5540da88bb13ca 0x1ce29782270302)))) (q (q (q (w 0x86c45f831b0445 0x60451c807305be 0x1a411384e50696 0x1940b540738a5e) (w 0x1e1c22540658102 0x20636082a700fb 0x20439a868f0de1 0xbe403f86d10dca)) (q (w 0x6f40dd815300b6 0x30403c80651176 0x66c40f8051001e 0x1a40398a5d032a) (w 0x151c1f78181099a 0xfa40b78a3d07e2 0xf429782270576 0x6d40eb806480d3))) (q (q (w 0x3c4d9819b00f2 0x201419683390016 0xf4297822700d2 0x28f41f883e902de) (w 0x2bcc243403d8302 0xf428c82190cc6 0xf600e81810a8e 0x1960db81bb0329)) (q (w 0x51a01ec03d0da5 0x12043d78763005e 0x1ce090844e80d3 0xf4367801d152d) (w 0x20618980fe807b 0x82c4d9800b02d5 0x27ac01f832b0672 0x146428e848b1626))))))) (q (q (q (q (q (q (w 0x742a38181147a 0x2e01e86d3121e 0x1ebc14482c90d69 0x1e2436a814b0826) (w 0x154405686cf0dba 0x243c36884e9003a 0x164266800b0da6 0x14d4372878b0a32)) (q (w 0x1b52005c3fb007a 0x7601e800b0b56 0x156c00e83b90f15 0xf4005859d0dca) (w 0xb944778ad680b3 0x151c02c82290b56 0x216369803d0016 0x195c00780a10ddd))) (q (q (w 0x104c058808900f2 0x235c424895c8207 0x255a089c6af0f52 0x20e4089829d0692) (w 0x104c114824b04fa 0x24442489848227 0x44c0448103018e 0x21436b82290826)) (q (w 0xfa41f786e500b2 0x2c2ce86d30f16 0x9b202cc01d007a 0x41c1e183d9005e) (w 0x1b6420981ed074e 0x1a9c35685930f62 0xa2436b84130af2 0x1e2c1f486e50ab6)))) (q (q (q (w 0x7401e800b0b3a 0x15541f780590da2 0x1df4372400b8016 0x107c3c4401d8002) (w 0xc1c2ca86b50f46 0x1b744c0898f099a 0x154425584ad0ae6 0x54034402f8ab6)) (q (w 0x1dfc3d882250782 0x15d435386ad0b26 0x1b5c1d384131616 0xf62ad800b07de) (w 0x13ac169402f805e 0xbc2bc83470d4e 0xbe2ad80ad007a 0x1df2003c02d000d))) (q (q (w 0xa243d189a5012e 0xe9c3dd87810d6a 0xa343c0403d8826 0x964003825680b3) (w 0x87c0c74007843e 0x16e02d86d480d3 0x1b94209802f0da9 0x1e240e4878b00b6)) (q (w 0xf436b402f8aa2 0x1e2c005813107de 0xf43c5405b805e 0x104c419800b005e) (w 0xb74005802f0f16 0x29d2005c6d900b6 0xfa4005402f8372 0x16e098880c8017))))) (q (q (q (q (w 0x1b92042c4330ddd 0x2e1f780750016 0x1d639380010e51 0x1b42048c4910159) (w 0x17245164097854a 0x58415182488207 0x45645886d08227 0x1f7208bc8e30da1)) (q (w 0xb44086836f069a 0x112c224842b0366 0x156c436875f0d36 0x1ea434c876b0826) (w 0x1a5c3bf82cb0d3e 0x171c073410d8aa6 0x133442240e78ebe 0x29605286d0825f))) (q (q (w 0x1702077c0ef141d 0x243436841318512 0x52e11686d0828f 0x83a0aac6230da1) (w 0x11f41eb416b8b4a 0x1b420b7c59b0ed2 0x54c3684185855e 0x63e12486d082a7)) (q (w 0x1b420d1c24d0da1 0x99c368415f82be 0x6d612586d08367 0x1b420dbc2a30da1) (w 0x91c36841b9849e 0x28605086d08377 0x1b4204dc09b0da1 0x14e4368409f813e)))) (q (q (q (w 0x70629f86d0837f 0x1b420e1c5450da1 0x56436841c98a86 0x75e11486d082b3) (w 0x1b420f2c22b0da1 0x56c36841ed853e 0x5860b086d082b7 0x59a0b2c1650da1)) (q (w 0x9143684167846a 0x83e15986d08407 0x1b4210cc2b10da1 0x242c368421b90f6) (w 0x89e1b486d08447 0x1b42114c29d0da1 0x190436840198032 0x8b644686d08457))) (q (q (w 0x1b42117c8570da1 0x23e4368424585ca 0x92647a86d0848f 0x1b42125c7f30da1) (w 0x37c368424d91ca 0x93e49386d081bf 0x1b4212bc92f0da1 0x233c368425d871e)) (q (w 0x9b648086d084cf 0x1b42137c9990da1 0x8d428d428d9336 0xa7e4f986d0853b) (w 0x1b42151c9ef0da1 0x8d405542a59492 0xaae35286d08157 0x1b42157c8fb0da1)))))) (q (q (q (q (q (w 0x8d456242b195ea 0xaf656b86d08567 0x1b42168cadd0da1 0x2b4c36842d39596) (w 0x7760ee86d085cb 0x1b4211bc2370da1 0x114368411b8236 0x7a611a81e8808b)) (q (w 0xa045c08b0da1 0x4743684003846a 0x9d613a86d0823b 0x1b42010c0210da1) (w 0x29c368430395aa 0x20e04186d0814f 0xba189c40d0da1 0x44c368402f846a))) (q (q (w 0xc2c40e8a468227 0xecc011800e846b 0x1cf400587388047 0xc5610f89b08617) (w 0x618580010e85 0xf72191c50d0771 0x1dfc2c989f705e2 0x3c032801885e3)) (q (w 0x30406382df0612 0x660c082d10116 0x135420b840b1281 0x1962ad85790aee) (w 0x23ca045c7d307f1 0xd640b843098526 0x4220b8c7a30536 0x2060d282a90102)))) (q (q (q (w 0x65e3fa87a3032d 0xa2414380850e91 0x6960ad846e810b 0x104c098828901dd) (w 0x4ae095855281df 0x1a6a022c1c30089 0x214394429b8832 0xa4c20c85ca810b)) (q (w 0xe441d042a98f7e 0xecc1a8829d001e 0x126c382429d8622 0xec40528408866f) (w 0x19219cc351011e 0x156c26a81b101ce 0xec40948a310112 0x1b7c35f84170816))) (q (q (w 0x1dac3bf86e506a2 0x1a8434c86970ba2 0x13a422f83390aa6 0xe641c88365080e) (w 0xe0c3ed83830746 0x2419b814280cb 0x1961f18065066f 0x28c419c801f02cd)) (q (w 0x1a643b5886d080e 0x121429185530fb6 0x12ac25c84f70dca 0x116c4db89dd06ce) (w 0xe0c188854100ca 0xcd41c883990746 0x2243e088a280cb 0x101c13e8a31060a))))) (q (q (q (q (w 0x156c436883d0ece 0x1b9403989b7028a 0x1a6434f876b0f52 0x13ec01184410aa6) (w 0x12ac25c84fd09ee 0x150416989dd056a 0x63419a83830622 0xc1436a402380ca)) (q (w 0xe0c338844f0242 0x156c3b384fb09fa 0x56c255883d04fa 0x6c215ac0bb00ca) (w 0x109c01c8a530112 0x1b7c36584490f5e 0x17443bf87a90442 0x154c35086970d3e))) (q (q (w 0x11ac1a880bb106e 0xe641c18541056a 0x51401183110722 0xb8a011c06502b6) (w 0x6bc01cc2c90112 0x90a05dc3110512 0x13f40ce40398072 0x19419f802308de)) (q (w 0x2436c40238622 0x8e1f180230dca 0x1b6a032c3b106a1 0xe2011c3eb0046) (w 0x154c35086990ba2 0xfac36d40398512 0xdc01a8268835f 0xfc02040358682)))) (q (q (q (w 0x12f40b0846e807f 0x22411f80a48083 0x51412a83a51462 0x126c4db82f102d2) (w 0x1dfc365875f01c6 0x105c20585d10b26 0x1a8434b84070832 0x1b943678553030e)) (q (w 0x5a625c84ab035e 0x28c404487c10149 0x1a140a2836b00ca 0xf8c274845f01ba) (w 0x1ebc3af82cd0936 0x1bbc2a986970efe 0x101c20c84170816 0x5a43a48705030e))) (q (q (w 0x12ec25581af07c6 0xcb41a041698972 0x20f413e82fa8363 0x1b2c10a82d70272) (w 0x106436686d50ed6 0x2e42a981870d32 0x272c0b484bd0956 0x12e437281af05fe)) (q (w 0x1d2404c80848173 0x21400486e4810b 0x135421580e6810b 0x1a4436c86df075a) (w 0x2142ad83bf0ec2 0x1dfc3d48a310476 0x1a7c04485d10ed6 0x1f0435086990d2e))))))))) (q (q (q (q (q (q (q (q (w 0xf8c0d2821f0aa6 0x14b44ee81af0046 0x5142a0846b08aa 0x38c18880b908de) (w 0xc442a080b913ba 0x2661d8829c810b 0x51405cc76b12fd 0x154c01c82890d32)) (q (w 0x1b941e484070622 0xe61f186d90012 0x156c4b6812f0ee1 0x64c1bd808e81cf) (w 0x97c36682990fce 0x2c408783db078a 0x1ebc36f847907ba 0x164c3bf819f0ebe))) (q (q (w 0xbec13e85790d4e 0x2a742ad80e70242 0x1b9401c86d5042a 0x150436c86d30012) (w 0x2140d7802307c6 0xe61888ab9080e 0x39e01c89b701c5 0x38a087c4ab030d)) (q (w 0x59c00d8341064e 0x109c1a88a210baa 0x1dfc14986cb0862 0x154c34c86970592) (w 0x101c01183110dca 0x39e07381450072 0x12e400489dd04a1 0xf8c188854101ce)))) (q (q (q (w 0x40438f40398072 0x39e37f849b030e 0x1c94073810f0349 0xc442a087190012) (w 0xe4203808507c6 0x13fc3bf8a2081cf 0x61c2a984ab0d2e 0xcdc2d986e5080e)) (q (w 0x39c04180d3053e 0x8c1f583ef07c6 0x1b4a01cc039079a 0xfc01a4085810a) (w 0x1b940d586ca806b 0x164c079823e807f 0x154c35086970ba2 0x3ce36c831d01cf))) (q (q (w 0x97c16f86c1007d 0x3cc1a081f50326 0x2240118079013a 0x6bc25c814507c6) (w 0xc4423584bd02ce 0x15040428841003e 0xfe420801f001e 0x1dac05d882d0e51)) (q (w 0x1a8434c87490ba2 0xd0418e855301ce 0x59c01f817f0096 0x51400f84b9097a) (w 0xc442a0884108d6 0xf2c04480850046 0x2c40d4401f87c6 0xbfc2cc87770576))))) (q (q (q (q (w 0x164c3bf823f0a1e 0x154c35086970ba2 0x51400f8089010a 0x3c15d8034807f) (w 0x1b2c3bf809d0b32 0x2242a982a90d2e 0x8c2ad852f0a42 0x12dc372801f010a)) (q (w 0x7e0d78311007e 0x7c05182a90d95 0x12dc04481af0dca 0x94200fc311007e) (w 0x154c34b859307ae 0x24c400d8341063a 0xe94032809902ba 0x28c442089030a46))) (q (q (w 0xc442a0801f14a6 0x7e01c802307c6 0xe04266899d0dc9 0xb7c1a080af0066) (w 0x3c01a83290576 0x148c1d980650972 0x28c42358903046e 0x8c1f5854114a6)) (q (w 0x75c18880410072 0xfe1f18085003e 0x12dc235820301b5 0xe418885410972) (w 0x1b2a01cc03f003e 0x11ac25581870832 0xd401040418a42 0x1a5c3bf8a650082)))) (q (q (q (w 0xc4401185410aa6 0x6bc01f80a503ae 0xe43728085003e 0x1a5c3bf8a64803f) (w 0x7c3c440238aa6 0x5840dc4035877a 0xfe205844a8073 0x10645682c70ba5)) (q (w 0x1de2032c2871069 0xeaa016c865005a 0xea42fe85d90b8e 0xf601e81de80f3) (w 0x8d2042c8790371 0xfc43714099812a 0x1b6413c8009013b 0xacc36b40a387ce))) (q (q (w 0x1dfc21f8864815f 0x22aa05dc2cd0c26 0x11740a9800f055e 0x8bc172821b022a) (w 0x75c3ef89eb0382 0x1b32073c54f048e 0x2f4209801915f6 0x77c01283a70db6)) (q (w 0x71c041880081e7 0x47452d410f89d2 0xafc02081e704fa 0x3cc35f86d7024e) (w 0x6405886cd1592 0x20c07682d10302 0x2f200cc6e10daa 0x64370801f803e)))))) (q (q (q (q (q (w 0x9f415b40418dca 0x38c05e86db05ca 0x6402086d7004a 0x66372855b021e) (w 0xf5400c800904f1 0x10600482fe8033 0x11b2071c3bd0f12 0xbe42938109037a)) (q (w 0x131429d858f0b22 0x55c22d818a81e7 0xedc06281c50a66 0x3a407b800d0462) (w 0x4a42e7400d8a9e 0x3407f80550d7e 0x168417b82f90dc6 0x1b3400286db0b02))) (q (q (w 0x101c262853b0852 0xb64482827901e6 0x3616d82d5153a 0x1b82033c0fb00cd) (w 0xdcc1be84990a0a 0x33413b83e10dbe 0x58c367800f1186 0x20417a81c502ae)) (q (w 0x3cc40d808700ce 0x285416d82790a9e 0x342c5852b0a52 0x241429d8a9d098a) (w 0xbc182406785b2 0x285403380f5157a 0xb6448280f3001a 0x9d454e84c50a76)))) (q (q (q (w 0x1b2c1598a22801b 0x1b6c15d86d7001a 0x9d416d86cd000a 0x2bdc556400d81c6) (w 0x55c556402f8a4e 0xbc2c880fd038a 0x168417b85a50dc6 0x131429d82d9120a)) (q (w 0x392017c00d153a 0x156400286db00d6 0xbc014858b080e 0x14ec16c89050576) (w 0x163a002ca9d098a 0xa605584c5079a 0xa42d080410dc5 0x9d400680050156))) (q (q (w 0x1616c8905153a 0x16842d288010dc5 0x13a4150400d800a 0x265437140299002) (w 0xa613c854f0052 0x1b743c4849d004d 0x140068029077a 0x112002c2d9120a)) (q (w 0x7a4284400d83ae 0x200405e83830302 0x1d7c35d87a900e6 0x343c186cb1196) (w 0x1b6c54e82d50fa2 0x1437282bb0482 0x1d7a006c6e301da 0x1b7c36c86db07a2))))) (q (q (q (q (w 0x3400583e507da 0x1b7400286e50576 0x1b2c0de807e801b 0x200c3c18a5b016a) (w 0xf7c06981810db6 0x200407680bd07d6 0x1b941de82dd0dc6 0x3417982f705f2)) (q (w 0x360028a9d0576 0x1b8421084a30d9d 0xa600586e3006a 0xd41de81c70f11) (w 0x3616c800d0052 0xba4014c10d0dc5 0x43436b402f8dae 0x1b3400286e5001a))) (q (q (w 0xc84186404185b6 0x1204211808d012a 0x12bc1f486d9003a 0x1e8c3b587eb0aea) (w 0x1b7c3f886b50d6e 0x1b8402086e30016 0x1b3415d8413005e 0x3436b855b05b6)) (q (w 0x9d422f80050dca 0xfc410286e2803b 0x76006801d0db6 0x1b7400580910dbd) (w 0xbc12086e2805f 0x156c35888a6805f 0x4941ff86ca8083 0x1b842d580e50242)))) (q (q (q (w 0x1b6c20980410052 0x1b5c00e86dd005e 0x14372855b001a 0x1615d82db0d9a) (w 0x1b3a006c477003d 0xefc0e5401f85ca 0x19d434c4029859a 0xbe4cf85530a1a)) (q (w 0x51c00780c1019d 0x5d42a9404184da 0x19e0cb8698808b 0x6ea035c19d0d9d) (w 0x1f4c0da4073812e 0x14bc0da407f8382 0x56c36740818a32 0x24621181de810f))) (q (q (w 0x2ae14984190af5 0x1b3a05ac1990d9d 0x13744e940c5905a 0x1b2c09186cc81a7) (w 0x3a642486da81c7 0xac2079c3490db5 0x6207ac1bf0a92 0x1b6207bc6d905ce)) (q (w 0xf9c07b40198032 0x3ee09986da81ef 0x1b9410885b70455 0x75c007802310ee) (w 0xb7c0af80550aa2 0x153c06580df0366 0x1afc074812105ce 0xb9c00c80f701f6))))))) (q (q (q (q (q (q (w 0xec30f822281ef 0x8a41378055008e 0x91c16f80a1057a 0x15240a380f504ca) (w 0x3ac09081d70dc6 0x3ec35f80e901ee 0x6c03082608077 0x68c02982df0452)) (q (w 0x6fc2a4822d036a 0x75c37182bd001e 0xec06380c101d6 0x48407480fb0d7e) (w 0x6e07b809d01ee 0x39c10d816101d9 0x8c37281c1045e 0x32c12381b305be))) (q (q (w 0x38c17380190a9e 0xfc407940198036 0x6600d80190dc6 0x6e49d803f1291) (w 0x1afa000c1430001 0x41c0ef403b81f6 0x11e19d81de807f 0x77a029c1c90225)) (q (w 0x25740ef40558cb6 0x38e0eb830e80c3 0x77a073c14103bd 0x4e40ed40e98292) (w 0x3ce09281ce81db 0xc2435783a70f65 0x1b3a07ac1df0ab6 0x82c36740f7840e)))) (q (q (q (w 0x3f60a986ce81f7 0x1b3a07fc1fb0d9d 0x85436741078426 0x43e10b86ce8213) (w 0x1b3a089c1ff0d9d 0x144367411583fa 0x12e02586ce80a3 0x1b3a091c1590d9d)) (q (w 0x5ec367412782f2 0x4ce0be86ce825f 0x1b3a0a0c1830d9d 0x55c36741438302) (w 0x54e0ae86ce8293 0x1b3a027c04f0d9d 0x654367415782fe 0x56e0cd86ce82b3))) (q (q (w 0x6ca0aec18d0315 0xb5c076415f84ea 0x58e0a1848a81db 0x58a0b3c0511271) (w 0x16401e41638a9a 0xbec0938790807b 0x16606582db04be 0x5a62b382ad11a5)) (q (w 0x1b20bac00b0dbd 0x1ca019c0710066 0x2436b406d814a 0x50c13940718dca) (w 0x1ce3bf85930a9a 0x5e619681410881 0x54e22d81530631 0xa8a07dc0fb00d5))))) (q (q (q (q (w 0x543ea417b810e 0x94c0ac4015802e 0x49c071417d84c2 0x1aa071c1b7039a) (w 0x4bc01b81a701fa 0x5fe0998af8806f 0x5620c0c08708dd 0x5242364037806e)) (q (w 0x86a0c1c53b098a 0x334189418b81fa 0x8640c540cd82ae 0x48c0dc418b8382) (w 0x964181800f043a 0x63606f80b10192 0x1bc02b805f06a1 0x18c1a840338066))) (q (q (w 0x87c50b817080af 0x3ea02fc5530d32 0x14bc04240fb81fa 0x724237846d060e) (w 0x5c624b8744810b 0x11434c83070171 0x14403540458aa6 0x64e36380b9820e)) (q (w 0x11c42558307005d 0x116c04381c908da 0x44c099815a805f 0xa0c2af82b682b7) (w 0x65e06586d2832b 0xe60e481850071 0x1f120c2c1e50ad5 0x19920ccc1ef0516)))) (q (q (q (w 0xa6a0cdc69f0f52 0x15c037419d8526 0xd4202bc137073e 0x43c1cf8057072e) (w 0x1be06586cc80af 0x17641e380150b79 0x87c01680bf000e 0x10f408f401584b6)) (q (w 0x32c1cb8063084a 0x4dc02b40bf826e 0xbb43e6800680af 0x1e41a82c30056) (w 0x36e26180db0465 0xfda087c4b90a05 0x47e0a181630a5e 0xd420cfc2df10e1))) (q (q (w 0x69625c813b0852 0x97c0c18127033d 0xb5c0ec41a98352 0x1b5a0d5c16b0272) (w 0x3b40d541b39022 0x162076c16b055a 0x3fc0cf40598272 0x153c02c80cb01ee)) (q (w 0xa3c140815080b3 0x24c18a823f0176 0x3dc5454093843e 0x6a207bc7990272) (w 0x1920a8c0cb05be 0x19605786cb0692 0x21320b5c3e90dc5 0x3fc3c8419f863e)))))) (q (q (q (q (q (w 0xd4207bc79901ee 0x9e439f40ff8726 0x5ac0d5c6d903be 0x12c00741b783e6) (w 0x3840d3404f809e 0x1dac49684f281c3 0x1ad41c483210f46 0x23404a8103109a)) (q (w 0x133c585819f0f5e 0x5d420983a70ab6 0x1b6c36c87890dc6 0xf5a081c1b702d6) (w 0x1b8206cc3d901b2 0x217a081c09d0206 0x4e10f823d0026 0x1b520cfc0350db9))) (q (q (w 0x1b8c00586df0d86 0x1ec41838090836f 0xc7401d86ad02ce 0x104c01f80e91072) (w 0x2b436a82890db6 0x77c371810309d2 0xfc40b586d90f12 0x25406c403f8dc6)) (q (w 0x3bc0988659011a 0xe9c20981b70056 0x1b74144800b0dbe 0x1b643c481df007e) (w 0x13a405686d502d6 0x27436d86e30206 0x25424a803e812b 0x2e371800b0dbe)))) (q (q (q (w 0x38201fc0a30dc9 0xebc007409585ae 0x14402b409d82a6 0x14bc09f89c08147) (w 0x192406584410806 0x252065c32b0286 0x60c099837f087a 0x23ac4d7839d0272)) (q (w 0x5b454c409588b6 0x1a8430d82c310ea 0x3fa06cc6970efe 0x4b40d240e18736) (w 0xc940e940e98a76 0x22042cb852d06a2 0x3c024803281df 0xd41064033809a))) (q (q (w 0xce070803281ff 0x2c2ad82b70f41 0x412070c3e70db6 0x1ebc1a68135070e) (w 0x170c2f4844b0892 0x6842f180d70856 0x1dac3bf80bb0f52 0x23434c86970d3e)) (q (w 0x164369805f0aa6 0xa0c148855b0d9a 0xa4c36582890daa 0xbfc2b781b30dae) (w 0x1b641f386db01c2 0xbfc36b810d0016 0x2c36c83e70db6 0x1054033855280b3))))) (q (q (q (q (w 0xf8c02fc6d7015e 0x19e36d800b0d96 0x2f2046c32b023d 0x153c15d808d0352) (w 0x18b436982ed032e 0x154c01d86a1000e 0xf8c1da86d70146 0x2c01586cd00ce)) (q (w 0x1641f386db0dca 0x17a003c6d90dc2 0xf9c36d86cb05fe 0x3dc015c00b0db2) (w 0x1b9400386d50b4a 0x1e82033c6e100b2 0x2c365808d81e6 0x6444eb835081c3))) (q (q (w 0x169429e843302d2 0x53455140f38fee 0x217c16589250412 0x17443bf802d1346) (w 0x1a8434b8a6d0c36 0x1b7407986d70aa6 0xb3c07082ad07f2 0x9c36980670d9a)) (q (w 0x2c00386d50212 0x1641f386db0dca 0x1ea003c6d90dc2 0xe2c30d87a300f2) (w 0xc5c3508699070e 0xbfc36b84150aa6 0x42c4a186bf011e 0x1b8414783e70db6)))) (q (q (q (w 0x1b5401386d304fa 0x1b9400386cb050e 0x19e00586d900b2 0x1b2c033808d0d99) (w 0x1b641f386db0016 0x146440d838480cf 0x58c42589d30a4e 0x2a03cc32b0286)) (q (w 0x5240a8407b817a 0x153c03c807b01de 0x2b9a03cc3b50da6 0x54177841103d6) (w 0xec48e80790586 0x1c13e828504fe 0x28c35f86d70216 0x174430d862d076a))) (q (q (w 0x1ea434c87a30d42 0x19c1f185530d3e 0x1641f386db0dca 0x1e600586d90dc2) (w 0xc0420382bb0029 0x169409c80ed0da6 0x1e436a8109004e 0x1a6430d85d10f46)) (q (w 0x1c13e85530d42 0x19c1f186d70216 0x1b6437080590dca 0x4ac00540158016) (w 0x295a03cc3e70db6 0x249405981d10926 0x1dfc01687790132 0x29b430d85d10f46)))))))) (q (q (q (q (q (q (w 0xb3c35086990d2e 0x1b4c36e86d70aa6 0x42401383f901e6 0x5436680790daa) (w 0x1b94003827d00ce 0x2c36c86e100b2 0x1b2c02f800a800f 0xb600282fa802b)) (q (w 0xb4369849d0125 0x5c35f8107027a 0x22541e3836d0a1a 0x1a7c2e887a30f52) (w 0x194c35086990d2e 0x1b5c05784150aa6 0x1b5401f86db05fe 0xac13e8293050e))) (q (q (w 0x5e36580070016 0x1b34088808d0db5 0x1b64365800b002e 0x1b6406581c6802f) (w 0xae00384e90016 0x12c42f180d70699 0x2ec4c9825b0342 0x104c0ca829710da)) (q (w 0x1a643b587a30ab6 0x2c2a986970efe 0x1b5404a8800805b 0x1b942a9832b01b2) (w 0x1b5c01586d3005a 0x44436d84e907c6 0x1c00b80eb0216 0xd4200bc00b0db2)))) (q (q (q (w 0xae29d881b01b6 0x1c2748017038d 0xbac40040178016 0x1c27486d30286) (w 0xfe36c832b0016 0x5b4492861710c9 0xb3c4d788eb099a 0x1c274803f1002)) (q (w 0x2c36c80170d9a 0x1c274800b038e 0x5e1ea827a800f 0xfe36d800b000e) (w 0x9f40788139065d 0x3c36b8013080e 0xdbc00880550892 0x1b5434585c5151a))) (q (q (w 0xbc401889330052 0x87c4e58225052e 0x13340bc80730da6 0x1b2c1bc87af0b32) (w 0x17442c9877f0f52 0x1a5c34f819d0c36 0x156c01f85530d42 0x1b9423b84e90016)) (q (w 0x77a001c0070006 0x3436b401182ee 0x164c00186df0022 0x1c2a986970efe) (w 0x12c0d840038016 0xd8c05586cb013a 0x11ac42a82c10956 0xc22d83110a82))))) (q (q (q (q (w 0xfc2a986990ed6 0xc400856f0016 0x1cc369400d8016 0x1b5c07a810d005a) (w 0x1a5c00186e1001a 0x2c003803f0aa6 0x3451686de801b 0x2c2a986970efe)) (q (w 0x1c2001c0030dc2 0x1c001800d83be 0x2c25080038016 0x461f386da800f) (w 0x4e00589d90005 0x7c400184a1033d 0x2aac36d800b0022 0x10a008c00b0006))) (q (q (w 0x1afc04480bf1036 0x4400182c50486 0x2c24d80028053 0xb421686de805b) (w 0x4c2a986970efe 0xa2016c00b0db2 0x51431680e904fa 0x4ac36683b501de)) (q (w 0x1a643d18a850d96 0x154c35085d10dae 0x2dc008800b006a 0x1b8400980270daa) (w 0x1b9400586d90006 0x9f40744027805a 0xb0c2ed80690dbe 0x154c350861b00ca)))) (q (q (q (w 0x2c0018011006a 0x9f415680148053 0x1b4c01486d507f2 0xd401686e5004e) (w 0x1b8400886d90026 0x156c24d81e08023 0x67c36b80e7074e 0x1a5c2c9877f000e)) (q (w 0x4400685530d32 0x128c00580030dc2 0x5ba001c00b0006 0x1a5c53685930efe) (w 0x69c0018184800f 0x37400481708017 0xf8c043845f006a 0x3fc00186e50012))) (q (q (w 0x1b8c372800907c6 0x554020401187de 0xc3e9824f04ea 0x1b8c4e586d48027) (w 0x27144db86de802b 0x1b5416180350dc2 0xc04380110dc6 0x12ac125846c804f)) (q (w 0x227c0c3802984fa 0x6bc00181c90832 0x9c03686e30d96 0x9e0018011010e) (w 0x9c37180351555 0x52c04f81a2804f 0xc6001806c805b 0xe452984310995)))))) (q (q (q (q (q (w 0x14bc008856f014a 0xc01640398006 0x1c5c1b68192805b 0xe4375819b0832) (w 0xc444dc87211082 0x1ea40438011006a 0x1c6c2a980030d3e 0xd41ad4011804e)) (q (w 0x461f580270022 0x56405a825304e1 0x29c007802782ae 0x724043801f005a) (w 0x1d5a016c00303ae 0xb4251849b006a 0x1b8c00180110106 0x27b4042401187de))) (q (q (w 0xbb2016c0030392 0xb413e820f0692 0xc25c88810a4e 0xaf41c1805a805b) (w 0x564133810f0dae 0x7b40448113006e 0x92c1268307045e 0x4425c88810302)) (q (w 0x11201ac003010e 0x1b5c0d981870052 0x21c00881c90dc6 0xa600180350dca) (w 0x10f403181150231 0x4dc0c6802b0066 0x72410783b501be 0xb0c17380030da6)))) (q (q (q (w 0xce350861b0da6 0x6cc01789c50dbd 0x1afc0c480330dca 0x1a7c31687a903f2) (w 0x154c16186cd0d42 0x1b4c36b86e10256 0x4436c80290dc6 0x10d44ce40298006)) (q (w 0x111437285b30826 0x1dc21e8172805f 0xac064805d0092 0xed409b820f001e) (w 0xb40b2800303ba 0xb0c17383a3005e 0x18b409586cd0da6 0x1a643b587a30d42))) (q (q (w 0x1b8c00886d70aa6 0x9ac35f82390006 0x1b642a986a10c5a 0x4437186d30dae) (w 0x2aac014402b8052 0x1b52014c6e30056 0xb6001802b8116 0x9f404b808f0f29)) (q (w 0x2e4035804b0556 0x156c0d986d50212 0x440e4802d0dca 0x2a016c003010e) (w 0x26bc09d835109ba 0x72422d854b025a 0x2140b080b70006 0x9f434c84ab0f46))))) (q (q (w 0x6cc15b8553030e 0x44372855b0dae 0xb4001802b0006 0x9f408b87e08017) (w 0x23c0e3885d08b6 0x156c3ce86cd01ee 0x72437285b10366 0xe3400886d7088a)) (w 0x1b8404380b90d7e 0x2b8006 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139537163924963430),(1,53),(2,12953575607),(3,1697913690206486583),(4,139102516093015),(5,8892362086048292675648),(6,8322490455),(8,1876181),(9,9335174023512692629687),(10,136352327770167),(11,15100485719),(12,100609676443681),(13,63477776516432103956999991083997167648),(14,125907034955959),(15,1031427681042202664),(16,117107988676660),(17,12818817145),(18,123703179010133),(19,851280945893924904),(20,9150616484936673837121),(21,5111781310923705150375821792698408),(24,117110941712541),(29,123154966519841),(30,37782510945686461541261367),(35,436896998315261972),(37,9195020328),(38,7674638256169058181253),(39,9799016488),(40,9731907624),(41,1031430429486719028),(43,72845824128356207287140392),(48,1585320400987529248),(53,96768030212136),(55,118209782145054),(58,1139528367697559616),(62,495449291499225120),(63,1139516820543406132),(64,124807187431476),(65,127008962437172),(67,125905154768936),(71,85771571437601),(72,1531277205459083332),(75,106115556941876),(77,86321663205428),(80,86321663090740),(82,117108525670452),(84,1117009262599110697),(86,16711688304),(90,91270472073256),(92,106113879121960),(94,15436906617),(97,968376734893375635),(98,1085473624209555496),(102,968374534258720808),(103,963857191810539654),(104,1153054011261837488),(105,1085494518219137190),(106,9445746381770133438623),(111,968361341596360756),(113,9076667382909312073768),(114,549492487027671072),(123,1153027618150522920),(124,1035953271506673728),(125,1085462627079323688),(126,95118829191208),(128,1099005318040944749),(132,132504104607784),(141,1139511320031690780),(142,117110606028852),(145,90718635196456),(147,100617059360808),(149,66526963572767),(151,96218475716648),(153,127005338427432),(160,127004801294376),(161,127005875298344),(163,1121500773102043188),(165,12013690932),(167,1396182408629723183),(172,96768164659240),(173,1085494515534463016),(174,1035923583015108649),(175,9076829514694921470004),(179,1085476375001964584),(186,2039910),(189,1031424929914322984),(190,74355911599816155940028456),(191,9076883578784056729640),(193,1139536614974136360),(195,68727597793372),(197,1139511322648936488),(199,1098981675118133300),(204,4612230989719447871520),(205,1697925785505505309),(213,14363033724),(217,138552692973661),(218,1098981675118002228),(221,103365100077108),(223,16712114228),(224,16980549684),(225,16443416628),(228,16443547700),(230,106115557081140),(235,12282388532),(239,8322211925),(241,123709420413013),(242,12550823988),(248,123709421158521),(251,1040398040215068727),(256,1035944470111748137),(274,188022327271443),(275,74357940741653817556369460),(279,139100905914420),(283,125909249073204),(290,74357940782199408342237236),(291,1107986125392363572),(292,1031422181135917108),(293,124807187562548),(299,1139516820879081524),(302,1098981675453546548),(310,1121500773101920308),(311,1031424931592904756),(326,1031422181739896884),(330,37478951172067865758367772),(338,1153060607525888052),(339,954848891298914397),(341,9002857874869355331636),(348,1139536058171293783),(350,81922609283100),(363,106115691282591),(366,2039892),(367,105015642783903),(368,1139536064413335652),(372,1121528813735911607),(389,116556286443604),(401,563003285305827357),(408,4612100385331260686367),(409,1139547059529613432),(444,25636610095),(463,72845344589573134576918664),(474,1139531116677685405),(476,563017030140698653),(488,14130768967046565470295),(514,563003285909782560),(525,15385147574503101579341),(533,14021110831815758454861),(535,3689691126248151072774),(781,3547447),(790,3547457),(807,1878051627853185044),(811,414379000178327572),(943,25636610110),(949,3416445),(952,4612235516962065317920),(959,3383679),(965,2039904),(966,983136),(970,4612235510914415558688),(974,4612122918174146879519),(976,1761364),(977,3416405),(980,3514721),(989,210015110045751),(995,544971293200875552),(1001,139101174472756),(1013,3449175),(1019,1139543210634780829),(1023,15301812337),(1024,16107995257),(1062,4501514517373711433798),(1099,1585320400853147677),(1110,210015110045727),(1113,4612068869480053448724),(1151,116558702747783),(1168,3579082728198776291348),(1174,1711436585461653596),(1177,25636069431),(1179,130857387704535),(1195,563003285909766176),(1205,3579082728200118468628),(1207,4612194981816639914016),(1217,3579082729299630096406),(1220,37782510945686459863269398),(1231,544986138151632964),(1253,68727597441079),(1260,15301812265),(1302,210015110439015),(1309,140754200477925),(1322,9482747966750479745108),(1328,136905304703072),(1413,4612194978517433884692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2675589 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x3c0d3812f0169 0x7940c18237009e 0x1f4c0c7824b0296 0xc04381c90056) (w 0x1b6400586d30057 0x1b8425180290daa 0x1b8c01486d90016 0x1b4c4e5800c8017)) (q (w 0x104c01e40298016 0x1cf4391802d83be 0xa600580110052 0x255a017c3070201) (w 0xaac13e8097011e 0x42405c806b0096 0x104c36a81c9010e 0xce00180110dae))) (q (q (w 0x267c0c3802f0dbd 0xe9c0e480330936 0x4436b800d0826 0x128c015402f8006) (w 0x2c36a802f0dc2 0x2e37180290da6 0x1b5a014c0c3001d 0xb4369402b8022)) (q (w 0x2c1f486d90daa 0xbe005802b015a 0xc840488225085d 0x21343d1841b0fd6) (w 0x28b458586b50d6e 0x1b640ef83a70ab6 0xac0ba845f07d2 0x2e369802f0016)))) (q (q (q (w 0x6d2017c1df0db1 0xc0dd40338006 0xde00180a4806b 0x70201cc003037d) (w 0xc0e1403d8006 0x10600181c8807f 0x792021c00303ad 0xc3e940458006)) (q (w 0x15600181468093 0x73202cc003044d 0xc117405b8006 0x17e001824680bb) (w 0x37a031c0030491 0xc12b40658006 0x1a6001825c80cf 0x9b2035c0030529))) (q (q (w 0xc137406d8006 0x1ce001828c80e3 0xaaa03bc0030549 0xc15e40798006) (w 0x216001811a80f7 0x912045c0030239 0xc010408d8006 0x20e00180828043)) (q (w 0x14a048c0030135 0xc04b40538006 0x25600180a08127 0x57a043c003010d) (w 0xc03f40978006 0x206001808080ff 0x6204cc0030245 0xc07e40198006))))) (q (q (q (q (w 0x7e001801e8137 0x62a04ec00302f5 0xc07d409f8006 0x28e00180cc8143) (w 0x1b6a001c00301c5 0x25400740a58016 0x29e0498032812b 0x7c2055c3e70149)) (q (w 0x29605580a50022 0x2e052800b0f19 0x77c36c854f02f9 0x1b9402e81270056) (w 0x2c00f80870086 0x98c198806e80bb 0x9f402186e30046 0x2c2a78019003e))) (q (q (w 0x28c03d841d07d2 0x174015800b013a 0x9c459807a814b 0xac05286d9074e) (w 0x274044801f010e 0x562013c05d0016 0x176084805b024e 0x153c001c0030da9)) (q (w 0x1ee013800b003e 0x7c043805d0da9 0x17637080270016 0x2c008806700e9) (w 0x19e03d8027010e 0x22436c8b0b0db5 0x1b9402e800b013a 0x176015807b00ce)))) (q (q (q (w 0x1ec02e81e30dc5 0x1524001405d8056 0x2c00f802700ba 0x20c36f849b0007) (w 0x23fa00fc6e30016 0x17c16f815d00e2 0x1761f4801e804f 0x1b94000849b0665)) (q (w 0x2c00180830022 0x18436b400180ba 0x4445686bb0f52 0x1b6c00586d90032) (w 0x2622000c00100ba 0xcc046827d0162 0xe9c209896b0112 0x42a486d703be))) (q (q (w 0x10c00880410db6 0x17436c801905ce 0x9437140018016 0x402e86d90056) (w 0x941f88000804b 0x22413e80328003 0x9940138058804b 0x10c008804100aa)) (q (w 0x2c2a480030106 0xae02e86d8804f 0x11c20980250f29 0x156c00580430082) (w 0xc8c4c1402583be 0x3c03986ed054e 0x2c406380c10e6a 0x28ec0138a550b52)))))) (q (q (q (q (q (w 0x10c008873b0df6 0x152401580010032 0x1b6a000c00b003e 0x6451d85a9004a) (w 0x4005801f0a92 0x9453040278056 0x2c00f8019004e 0x802000c02b0002)) (q (w 0xc00580830022 0x943c540018002 0x640158001003e 0x1b82000c6d50016) (w 0x2c00f800105d2 0x6cc092896e804b 0x5d436686db0d96 0x1b406780690126))) (q (q (w 0x1042a48097003a 0x2c00986e5004a 0xac1ea8001003e 0x9600f83f10022) (w 0x1b5c36d81b30cad 0xf5400980b10022 0x3c03180890056 0x152404b80250182)) (q (w 0x10c000801d00da 0x352008c00b003e 0x14c01280110b5a 0x1524130815d03aa) (w 0x1b400180830086 0x2c00f8001003a 0xe07c87308003 0x1aa005c7a10db1)))) (q (q (q (w 0xbb40a781ad1266 0x1dfc3af86e48023 0x1f1a009c5530d2e 0xed402b803b0022) (w 0x18b43658065009e 0x1a5c3bf86a10c36 0x225c2b782c30aa6 0x1a7c3d486e10026)) (q (w 0x154c09582c30d9a 0x1b4c00089d90016 0x1b8c00087ff0db6 0x8c131400b8daa) (w 0x21409586e500de 0x46051854f0086 0x1b94131809f05bd 0x154c0cd806f0d9a))) (q (q (w 0x153c02180110256 0x4e00086dc8023 0x2c008801d8942 0x1b6437186d50db6) (w 0x4e416b82fa8017 0x169417e40118126 0xd200fc0490212 0x84007c00f0132)) (q (w 0x4bc06240218116 0x22c00740258096 0xfc01b80a6801f 0x34403b8350804f) (w 0x2f408485a50fee 0xae00086cb1002 0x1440b3839f0635 0x42419586bf009a))))) (q (q (q (q (w 0x2f409081290706 0x6cc202879d1002 0xef4365802b0dca 0x24da015c001059e) (w 0x1b94266807f0a5e 0x101403e80bd0112 0xac20a81251242 0x42015c001059e)) (q (w 0x13c2d881090142 0x312008c06501ee 0x69a01dc04b0282 0x26c04c817f0052) (w 0xa62a580350102 0x193a01ac13301a5 0x112c3b8866f08c6 0x436e855b0112))) (q (q (w 0x14405082d6807f 0xfc090808f05f6 0xec01a805b0052 0x4440080bd0212) (w 0x41de86e50366 0x26c03c80a08023 0xf400f803b05ae 0x4440080bd0092)) (q (w 0x2c3d0802b0d9a 0x50c05e40118002 0x10c2a7800504c2 0x252002c0010da6) (w 0x44002401f8122 0x1b6400e86db0016 0x11401281a6800b 0x24c013800f0136)))) (q (q (q (w 0x1b8a005c0370062 0xca002c3e9000a 0xaec13e806d003e 0x156c01c80e50f2a) (w 0x1436c400f8086 0xae44e586e4800b 0x4600087550e56 0x1d42a982c3000d)) (q (w 0x1e00283d50e7a 0x1c004c0090dc5 0x1e00286e503be 0x7600283d10f75) (w 0x7400084770005 0xe0028011000e 0x1cf403a81f70e71 0xc004800507aa))) (q (q (w 0x5400281df0dca 0x1400686e28007 0x424986dc800f 0x10c0118260801b) (w 0x1b7c36981430a9a 0xc00386e3001a 0xb72006c3ef0007 0x141ea8003005e)) (q (w 0x5601686d68023 0x7600680050daa 0x1b4c00c800f0d95 0x1b5c209855b0772) (w 0x7400686d5001f 0x1b92001c0030022 0xb82004c0050012 0x77c00486e50152))))))) (q (q (q (q (w 0x4002800307aa 0x364e586d28013 0x1dfc1bc81990035 0x1a7c3d4842b0d2e) (w 0x154c34c876b0ab6 0x4400c800c8023 0x1cac2508730801b 0x3600686e28023)) (q (w 0x2400680010021 0x261f780038006 0x3a006c3d50355 0xc004800d002a) (w 0x23a001c6d5000a 0x16c4ab815b00a2 0x2f401d802104fa 0x400586cb0832))) (q (q (w 0xc00386e30dc2 0x1c4ec86e2800f 0x141ea83f30002 0x1b8a001c003015a) (w 0x1e0018013093a 0x1244185400987de 0x141ea802f0e6e 0x2400385510006)) (q (w 0x28b40ba40058002 0x1a9c24e877f0dc6 0x15bc36e81b3125a 0xc00480050002) (w 0x1b641f380018db6 0xc00b80008007 0x83f10dc6 0x0)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h12 h28 h44 h47 h52 h58 h59 h63 h64 h76 h92 h100 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2675589 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1216,(R u101 Z2317 101),Z3522⟩,⟨(R u65 Z446 65),Z1506,Z2636,Z3813⟩,⟨Z719,Z1656,(R Z2907 u116 116),Z4019⟩,⟨Z971,Z2009,Z3187,Z971⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1242 57),Z2354,Z3611⟩,⟨Z502,Z1536,(R u52 Z2662 52),Z3864⟩,⟨Z777,Z1785,(R u121 Z2936 121),Z4061⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u100 Z2054 100),Z3303,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1313 u58 58),(R Z2431 u127 127),Z3663⟩,⟨Z550,Z1559,Z2794,Z3896⟩,⟨Z819,(R (R u100 Z1867 100) u116 116),(R u121 Z2980 121),Z4125⟩,⟨(R u85 Z1111 85),(R (R Z2138 u44 44) u58 58),Z3322,(R u85 Z1111 85)⟩⟩,⟨⟨Z334,(R Z1389 u92 92),Z2547,Z3724⟩,⟨Z647,Z1596,Z2851,(R (R Z3936 u12 12) u76 76)⟩,⟨Z927,(R u101 Z1937 101),(R u63 (R u57 Z3117 57) 63),Z927⟩,⟨(R u85 Z1170 85),Z2222,Z3445,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1220,Z2330,Z3564⟩,⟨Z459,Z1513,(R Z2643 u116 116),Z3823⟩,⟨Z723,Z1729,(R Z2911 u116 116),Z4026⟩,⟨(R Z983 u81 81),Z2025,Z3205,(R Z983 u81 81)⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1265 121),Z2365,Z3616⟩,⟨(R Z507 u76 76),Z1540,(R u52 (R Z2672 u36 36) 52),Z3874⟩,⟨Z786,(R u100 Z1798 100),(R u121 Z2940 121),Z4069⟩,⟨Z1076,(R u57 Z2070 57),Z3307,Z1076⟩⟩,⟨⟨(R u100 Z174 100),(R Z1336 u92 92),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3670⟩,⟨Z556,(R u63 Z1566 63),(R Z2802 u117 117),Z3911⟩,⟨Z897,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3029 121),Z4131⟩,⟨(R u21 Z1130 21),(R u108 Z2144 108),Z3328,(R u21 Z1130 21)⟩⟩,⟨⟨Z400,Z1393,Z2586,Z3747⟩,⟨(R Z670 u69 69),Z1609,Z2859,Z3943⟩,⟨(R Z932 u81 81),Z1957,(R u121 Z3138 121),(R Z932 u81 81)⟩,⟨Z1187,(R u108 (R u100 Z2257 100) 108),Z3469,Z1187⟩⟩⟩,⟨⟨⟨Z35,Z1224,Z2340,Z3570⟩,⟨Z477,Z1518,(R u52 Z2648 52),Z3833⟩,⟨(R Z747 u47 47),(R u100 Z1752 100),(R u57 Z2928 57),Z4042⟩,⟨(R Z1010 u28 28),(R u100 Z2043 100),Z3209,(R Z1010 u28 28)⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1277 121),Z2373,Z3632⟩,⟨Z512,Z1544,Z2768,Z3880⟩,⟨Z793,(R u100 Z1845 100),(R u121 Z2944 121),Z4076⟩,⟨(R u21 Z1083 21),(R u121 Z2096 121),(R Z3311 u127 127),(R u21 Z1083 21)⟩⟩,⟨⟨(R u100 Z186 100),(R Z1340 u92 92),(R (R Z2461 u44 44) u64 64),Z3710⟩,⟨(R Z561 u76 76),(R u63 Z1573 63),(R u63 Z2814 63),(R (R Z3923 u12 12) u76 76)⟩,⟨(R Z906 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3052,Z4141⟩,⟨(R u21 Z1142 21),Z2161,Z3339,(R u21 Z1142 21)⟩⟩,⟨⟨Z405,(R u85 Z1475 85),(R Z2591 u116 116),Z3760⟩,⟨Z684,(R (R Z1632 u28 28) u64 64),(R u52 Z2878 52),Z3952⟩,⟨Z944,(R u37 Z1970 37),Z3168,Z944⟩,⟨Z1196,(R u108 (R u100 Z2266 100) 108),Z3495,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1228,Z2345,Z3578⟩,⟨(R Z481 u12 12),Z1529,(R u52 Z2654 52),Z3859⟩,⟨Z772,Z1758,(R u121 Z2932 121),Z4055⟩,⟨(R (R Z1039 u92 92) u116 116),(R u100 Z2049 100),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),(R (R Z1039 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z125 65),Z1305,Z2377,Z3645⟩,⟨Z531,Z1548,Z2790,Z3884⟩,⟨Z806,(R u108 (R u100 Z1853 100) 108),(R u121 Z2976 121),Z4117⟩,⟨(R u85 Z1106 85),(R u121 Z2109 121),Z3317,(R u85 Z1106 85)⟩⟩,⟨⟨Z290,(R (R Z1364 u28 28) u59 59),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3718⟩,⟨(R Z640 u5 5),Z1584,(R Z2829 u53 53),(R (R Z3930 u12 12) u76 76)⟩,⟨Z923,(R u37 Z1911 37),Z3105,Z4152⟩,⟨(R u85 Z1159 85),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3424,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z434 65),(R u85 Z1488 85),(R u52 Z2600 52),Z3774⟩,⟨Z710,Z1642,Z2894,Z3965⟩,⟨Z967,(R u101 Z1996 101),(R (R Z3181 u58 58) u64 64),Z967⟩,⟨Z1202,(R Z2299 u47 47),Z3508,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1217,(R u101 Z2320 101),Z3524⟩,⟨(R u65 Z447 65),Z1507,Z2639,Z3816⟩,⟨Z720,(R Z1657 u92 92),(R Z2908 u116 116),Z4023⟩,⟨Z972,Z2011,Z3198,Z972⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1245 57),Z2358,Z3613⟩,⟨Z503,Z1537,(R u52 Z2665 52),Z3866⟩,⟨Z780,(R (R Z1788 u33 33) u36 36),(R u121 Z2937 121),Z4062⟩,⟨(R u85 Z1060 85),(R u100 Z2056 100),Z3304,(R u85 Z1060 85)⟩⟩,⟨⟨Z139,(R (R Z1314 u28 28) u58 58),(R Z2433 u127 127),Z3665⟩,⟨Z551,(R u63 Z1560 63),Z2796,Z3897⟩,⟨(R Z825 u76 76),(R u37 Z1873 37),(R u121 Z2981 121),Z4126⟩,⟨(R u85 Z1112 85),(R (R Z2140 u44 44) u58 58),Z3323,(R u85 Z1112 85)⟩⟩,⟨⟨Z335,(R Z1390 u92 92),(R u52 Z2553 52),Z3735⟩,⟨Z648,(R Z1601 u127 127),(R (R Z2853 u117 117) u127 127),(R (R Z3937 u12 12) u76 76)⟩,⟨Z928,(R u101 Z1939 101),(R u63 (R u57 Z3118 57) 63),Z928⟩,⟨(R u85 Z1171 85),(R u108 (R u100 Z2251 100) 108),Z3446,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1221,Z2332,Z3566⟩,⟨Z465,Z1515,(R Z2644 u116 116),Z3825⟩,⟨Z724,Z1732,(R u57 Z2923 57),Z4027⟩,⟨(R Z985 u81 81),Z2026,Z3206,(R Z985 u81 81)⟩⟩,⟨⟨(R u1 Z99 1),(R u121 Z1268 121),Z2369,Z3618⟩,⟨(R Z508 u76 76),Z1541,Z2753,Z3875⟩,⟨Z787,(R u100 Z1799 100),(R u121 Z2941 121),Z4071⟩,⟨(R u21 Z1077 21),(R u57 Z2074 57),Z3308,(R u21 Z1077 21)⟩⟩,⟨⟨(R u100 Z177 100),(R Z1337 u92 92),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3689⟩,⟨Z557,(R u63 Z1569 63),(R Z2803 u117 117),(R (R Z3918 u12 12) u76 76)⟩,⟨Z898,(R u101 Z1889 101),(R u121 Z3039 121),Z4133⟩,⟨(R u21 Z1131 21),(R u108 Z2147 108),Z3331,(R u21 Z1131 21)⟩⟩,⟨⟨Z402,(R u21 Z1449 21),(R Z2588 u116 116),Z3756⟩,⟨Z671,(R (R Z1628 u28 28) u64 64),Z2862,Z3945⟩,⟨(R Z934 u81 81),Z1958,(R u121 Z3150 121),(R Z934 u81 81)⟩,⟨Z1190,(R u108 (R u100 Z2260 100) 108),Z3471,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1225,Z2341,Z3572⟩,⟨Z478,Z1519,(R u52 Z2649 52),Z3835⟩,⟨(R Z748 u47 47),(R u100 Z1753 100),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4043⟩,⟨Z1018,(R u100 Z2044 100),Z3210,Z1018⟩⟩,⟨⟨(R u65 Z115 65),(R u121 Z1280 121),Z2374,Z3635⟩,⟨Z524,Z1545,Z2770,Z3881⟩,⟨Z797,(R u108 (R u100 Z1846 100) 108),(R u121 Z2945 121),Z4114⟩,⟨(R u21 Z1085 21),(R u121 Z2100 121),(R Z3313 u127 127),(R u21 Z1085 21)⟩⟩,⟨⟨Z284,Z1341,(R u108 Z2474 108),Z3713⟩,⟨(R Z562 u76 76),Z1574,(R u63 Z2815 63),(R (R Z3924 u12 12) u76 76)⟩,⟨Z920,(R u37 Z1907 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4144⟩,⟨(R u21 Z1144 21),Z2168,Z3341,(R u21 Z1144 21)⟩⟩,⟨⟨Z406,(R u85 Z1481 85),Z2592,Z3761⟩,⟨Z690,Z1636,(R Z2883 u64 64),Z3954⟩,⟨Z945,(R u101 Z1986 101),Z3178,Z945⟩,⟨Z1197,(R u108 (R Z2272 u76 76) 108),Z3500,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1232,Z2346,Z3579⟩,⟨Z491,Z1530,(R u52 Z2656 52),Z3860⟩,⟨Z773,(R Z1763 u97 97),(R u121 Z2933 121),Z4056⟩,⟨(R (R Z1040 u92 92) u116 116),(R u100 Z2050 100),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),(R (R Z1040 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1310 u28 28) u58 58),Z2421,Z3649⟩,⟨Z532,Z1553,Z2791,Z3885⟩,⟨Z807,(R u108 (R u100 Z1855 100) 108),(R u121 Z2977 121),Z4120⟩,⟨(R u85 Z1107 85),(R Z2112 u97 97),Z3318,(R u85 Z1107 85)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1365 u28 28) u59 59),(R u121 Z2516 121),Z3719⟩,⟨(R Z642 u5 5),Z1585,Z2838,(R (R Z3931 u12 12) u76 76)⟩,⟨Z924,(R u37 Z1913 37),(R u63 (R u57 Z3106 57) 63),Z924⟩,⟨(R u85 Z1166 85),(R (R Z2194 u44 44) u59 59),Z3427,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z437 65),Z1496,(R u52 Z2604 52),Z3789⟩,⟨Z712,(R Z1653 u92 92),Z2899,Z3970⟩,⟨Z968,(R u101 Z1997 101),(R Z3182 u64 64),Z968⟩,⟨Z1213,(R u101 Z2304 101),Z3515,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1218,Z2325,Z3525⟩,⟨(R u65 Z450 65),Z1511,(R Z2641 u116 116),Z3820⟩,⟨Z721,(R Z1658 u92 92),Z2909,Z4024⟩,⟨Z980,Z2019,Z3199,Z980⟩⟩,⟨⟨Z87,(R u57 Z1248 57),Z2361,Z3614⟩,⟨Z504,Z1538,(R u52 (R Z2670 u36 36) 52),Z3868⟩,⟨Z781,(R u100 Z1796 100),(R u121 Z2938 121),Z4063⟩,⟨(R u85 Z1062 85),Z2064,Z3305,(R u85 Z1062 85)⟩⟩,⟨⟨Z147,Z1331,Z2435,Z3666⟩,⟨Z554,(R u63 Z1562 63),Z2797,Z3900⟩,⟨Z883,(R u37 Z1875 37),(R u121 Z2982 121),Z4129⟩,⟨Z1128,(R (R Z2141 u44 44) u58 58),Z3325,Z1128⟩⟩,⟨⟨Z343,(R Z1391 u92 92),(R u52 Z2557 52),Z3742⟩,⟨Z651,(R Z1603 u127 127),(R (R Z2856 u117 117) u127 127),(R (R Z3938 u12 12) u76 76)⟩,⟨Z929,(R u101 Z1940 101),(R u57 Z3124 57),Z929⟩,⟨Z1180,(R u108 Z2252 108),Z3449,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1222,Z2333,Z3568⟩,⟨Z469,Z1516,(R Z2645 u116 116),Z3829⟩,⟨Z727,(R (R Z1735 u33 33) u36 36),(R u57 Z2924 57),Z4034⟩,⟨Z989,Z2031,Z3207,Z989⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1271 121),Z2371,Z3619⟩,⟨(R Z509 u76 76),Z1542,Z2764,Z3876⟩,⟨Z791,(R u100 Z1801 100),(R u121 Z2942 121),Z4072⟩,⟨(R u21 Z1078 21),(R u57 Z2076 57),Z3309,(R u21 Z1078 21)⟩⟩,⟨⟨(R u100 Z180 100),(R Z1338 u92 92),(R (R Z2459 u47 47) u64 64),Z3707⟩,⟨Z558,(R u63 Z1571 63),Z2806,(R (R Z3919 u12 12) u76 76)⟩,⟨Z901,(R u101 Z1891 101),(R u121 Z3040 121),Z4134⟩,⟨(R u21 Z1133 21),(R u108 Z2156 108),Z3333,(R u21 Z1133 21)⟩⟩,⟨⟨Z403,(R u21 Z1456 21),(R Z2589 u116 116),Z3758⟩,⟨Z678,(R (R Z1629 u28 28) u64 64),(R u52 Z2865 52),Z3950⟩,⟨Z936,(R u37 Z1959 37),(R (R Z3155 u117 117) u127 127),Z936⟩,⟨Z1191,(R u108 Z2261 108),Z3488,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1226,Z2342,Z3574⟩,⟨Z479,Z1525,(R u52 Z2651 52),Z3854⟩,⟨Z755,(R u100 Z1754 100),(R u121 Z2930 121),Z4046⟩,⟨(R (R Z1037 u92 92) u116 116),Z2045,(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),(R (R Z1037 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z116 65),Z1288,Z2375,Z3639⟩,⟨Z528,Z1546,(R Z2776 u53 53),Z3882⟩,⟨(R Z798 u12 12),(R u108 (R u100 Z1849 100) 108),(R u121 Z2973 121),Z4115⟩,⟨(R u85 Z1103 85),(R u121 Z2102 121),(R Z3314 u127 127),(R u85 Z1103 85)⟩⟩,⟨⟨Z287,Z1353,Z2488,Z3715⟩,⟨(R Z563 u76 76),Z1580,(R u63 Z2823 63),(R (R Z3925 u12 12) u76 76)⟩,⟨Z921,(R u37 Z1908 37),(R u108 Z3090 108),Z4145⟩,⟨(R u85 Z1156 85),Z2170,Z3403,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z408 1),(R u85 Z1482 85),(R Z2593 u116 116),Z3762⟩,⟨Z701,Z1640,Z2887,Z3957⟩,⟨Z954,(R u101 Z1987 101),(R (R Z3179 u58 58) u64 64),Z954⟩,⟨Z1199,Z2276,Z3501,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1235,Z2348,Z3591⟩,⟨Z492,Z1532,(R u52 Z2658 52),Z3861⟩,⟨Z774,Z1765,(R u121 Z2934 121),Z4057⟩,⟨(R (R Z1041 u92 92) u116 116),Z2051,Z3301,(R (R Z1041 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1311 u28 28) u58 58),Z2426,Z3651⟩,⟨(R Z533 u12 12),(R u63 Z1557 63),Z2792,Z3886⟩,⟨Z811,(R u108 (R u100 Z1859 100) 108),(R u121 Z2978 121),Z4121⟩,⟨(R u85 Z1108 85),Z2117,Z3319,(R u85 Z1108 85)⟩⟩,⟨⟨Z331,Z1381,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3721⟩,⟨(R Z643 u5 5),Z1587,Z2839,(R (R Z3932 u12 12) u76 76)⟩,⟨Z925,(R u101 Z1934 101),(R u57 Z3111 57),Z925⟩,⟨(R u85 Z1167 85),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3430,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z441 65),Z1500,Z2613,Z3800⟩,⟨Z715,(R Z1654 u92 92),Z2901,Z4017⟩,⟨Z969,(R u101 Z1998 101),(R (R Z3184 u58 58) u64 64),Z969⟩,⟨Z1214,(R u101 Z2311 101),Z3517,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1219,Z2329,Z3563⟩,⟨Z455,Z1512,(R Z2642 u116 116),Z3821⟩,⟨Z722,Z1712,(R Z2910 u116 116),Z4025⟩,⟨Z982,Z2020,Z3204,Z982⟩⟩,⟨⟨Z88,(R u57 Z1251 57),Z2362,Z3615⟩,⟨Z505,Z1539,(R u52 (R Z2671 u36 36) 52),Z3873⟩,⟨Z785,(R u100 Z1797 100),(R u121 Z2939 121),Z4068⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 Z2067 57),Z3306,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z173,(R Z1335 u92 92),Z2450,Z3668⟩,⟨Z555,(R u63 Z1563 63),Z2799,Z3902⟩,⟨Z894,(R u37 Z1879 37),(R u121 Z3027 121),Z4130⟩,⟨Z1129,(R (R Z2143 u44 44) u58 58),Z3327,Z1129⟩⟩,⟨⟨(R Z348 u69 69),(R Z1392 u92 92),Z2560,Z3746⟩,⟨Z656,Z1606,(R (R Z2858 u117 117) u127 127),Z3940⟩,⟨(R Z930 u81 81),(R u101 Z1941 101),(R u121 Z3137 121),(R Z930 u81 81)⟩,⟨Z1182,(R u108 (R u100 Z2254 100) 108),Z3460,Z1182⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1223,Z2335,Z3569⟩,⟨Z476,Z1517,Z2646,Z3830⟩,⟨Z730,(R u100 Z1750 100),(R u57 Z2925 57),Z4041⟩,⟨Z990,(R Z2034 u36 36),Z3208,Z990⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1274 121),Z2372,Z3620⟩,⟨(R Z511 u76 76),Z1543,Z2767,Z3878⟩,⟨Z792,(R Z1817 u97 97),(R u121 Z2943 121),Z4075⟩,⟨(R u21 Z1081 21),(R u57 Z2080 57),Z3310,(R u21 Z1081 21)⟩⟩,⟨⟨(R u100 Z183 100),Z1339,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3708⟩,⟨(R Z560 u76 76),(R u63 Z1572 63),(R u63 Z2811 63),(R (R Z3922 u12 12) u76 76)⟩,⟨Z903,(R u101 Z1895 101),(R u121 Z3041 121),Z4137⟩,⟨(R u21 Z1140 21),(R u108 Z2158 108),Z3337,(R u21 Z1140 21)⟩⟩,⟨⟨Z404,Z1470,(R Z2590 u116 116),Z3759⟩,⟨Z683,(R (R Z1631 u28 28) u64 64),Z2869,Z3951⟩,⟨Z941,(R u37 Z1961 37),Z3158,Z941⟩,⟨Z1193,(R u108 (R u100 Z2263 100) 108),Z3491,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1227,Z2343,Z3575⟩,⟨(R Z480 u12 12),Z1527,(R u52 Z2652 52),Z3858⟩,⟨Z771,Z1755,(R u121 Z2931 121),Z4050⟩,⟨(R Z1038 u116 116),Z2047,(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z1038 u116 116)⟩⟩,⟨⟨(R u65 Z117 65),Z1294,Z2376,Z3644⟩,⟨Z530,Z1547,(R Z2778 u53 53),Z3883⟩,⟨Z805,(R u100 Z1851 100),(R u121 Z2974 121),Z4116⟩,⟨(R u85 Z1104 85),(R u121 Z2106 121),(R Z3315 u127 127),(R u85 Z1104 85)⟩⟩,⟨⟨Z288,(R (R Z1363 u28 28) u59 59),(R u57 Z2490 57),Z3716⟩,⟨(R Z639 u5 5),Z1582,(R u63 Z2824 63),(R (R Z3929 u12 12) u76 76)⟩,⟨Z922,(R u37 Z1910 37),(R (R Z3100 u92 92) u116 116),Z4150⟩,⟨(R u85 Z1157 85),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3412,(R u85 Z1157 85)⟩⟩,⟨⟨Z429,(R u85 Z1487 85),Z2594,Z3763⟩,⟨Z706,Z1641,Z2888,Z3964⟩,⟨(R Z959 u17 17),(R u101 Z1995 101),(R (R Z3180 u58 58) u64 64),(R Z959 u17 17)⟩,⟨Z1200,(R u37 Z2281 37),Z3505,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 Z1239 57),Z2353,Z3602⟩,⟨Z495,Z1533,(R u52 Z2660 52),Z3863⟩,⟨Z775,Z1782,(R u121 Z2935 121),Z4058⟩,⟨(R u21 Z1044 21),Z2053,Z3302,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1312 u28 28) u58 58),(R Z2429 u127 127),Z3661⟩,⟨(R Z534 u12 12),Z1558,Z2793,(R (R Z3895 u12 12) u76 76)⟩,⟨Z813,(R u108 (R u100 Z1862 100) 108),(R u121 Z2979 121),Z4122⟩,⟨(R u85 Z1109 85),Z2135,Z3321,(R u85 Z1109 85)⟩⟩,⟨⟨Z333,(R Z1388 u92 92),Z2541,Z3722⟩,⟨Z645,Z1591,Z2842,(R (R Z3933 u12 12) u76 76)⟩,⟨Z926,(R u101 Z1936 101),(R u57 Z3112 57),Z926⟩,⟨(R u85 Z1168 85),(R u108 Z2205 108),Z3441,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z443 65),Z1501,(R Z2620 u59 59),Z3810⟩,⟨Z718,(R Z1655 u92 92),(R Z2906 u116 116),Z4018⟩,⟨Z970,(R u101 Z2000 101),Z3186,Z970⟩,⟨Z1215,(R u101 Z2313 101),Z3521,Z1215⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
