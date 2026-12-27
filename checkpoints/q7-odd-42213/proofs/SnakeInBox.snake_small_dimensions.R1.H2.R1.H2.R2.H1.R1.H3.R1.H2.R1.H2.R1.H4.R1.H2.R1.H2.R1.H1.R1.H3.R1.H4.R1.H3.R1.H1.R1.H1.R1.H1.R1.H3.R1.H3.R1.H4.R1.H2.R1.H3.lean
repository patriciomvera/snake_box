import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s2695527 : Store4 := (node (node (node (node (node (lf 57349) (lf 792726454291169416) (lf 14430134419) (lf 3424567)) (node (lf 1155085) (lf 132503030833297) (lf 122609976598687) (lf 138548129792016)) (node (lf 17044108140551) (lf 12550824091) (lf 8855504637150434525356) (lf 1925283)) (node (lf 7010483411371519295630) (lf 118211393151111) (lf 25636356158) (lf 131955757547606))) (node (node (lf 1409392645) (lf 1417261) (lf 1540282755446259734) (lf 3244363)) (node (lf 10035389073414974177288) (lf 103915996995749) (lf 129757741859012) (lf 131951596797976)) (node (lf 118208171532435) (lf 139100906021021) (lf 1974385) (lf 15771959336)) (node (lf 1368227) (lf 1695939) (lf 3293443) (lf 15435915366))) (node (node (lf 2617319431) (lf 3288719375) (lf 1810525) (lf 3514795)) (node (lf 12013723795) (lf 105015777091735) (lf 7584145509) (lf 10603487262)) (node (lf 1269787) (lf 4228309039) (lf 2056403) (lf 12214362166)) (node (lf 125906229436549) (lf 8707854109071898083468) (lf 3424537) (lf 125906229436549))) (node (node (lf 1677795333) (lf 1450033) (lf 16980353181) (lf 3441023)) (node (lf 10537312403) (lf 136901614280873) (lf 925737) (lf 12214255651)) (node (lf 10478164998020038557708) (lf 581699) (lf 16980598971) (lf 15302418532)) (node (lf 127004935774343) (lf 7584096337) (lf 3522857) (lf 127004935774343)))) (node (node (node (lf 1106053) (lf 385069) (lf 1728661) (lf 3277117)) (node (lf 112710479126669) (lf 1080961229026328720) (lf 193520556818524) (lf 10939990040)) (node (lf 47830433718279) (lf 4094124085) (lf 7584211047) (lf 16644333688)) (node (lf 8191210140077751713934) (lf 1035941177349128326) (lf 141304224686305) (lf 126458870415456))) (node (node (lf 9463472261) (lf 11879686309) (lf 1843415) (lf 3359063)) (node (lf 6493974569610265067656) (lf 846777897163571364) (lf 129757741613220) (lf 10469269532)) (node (lf 118209782210711) (lf 139100905906333) (lf 132507192107217) (lf 100067638165556)) (node (lf 29140078370853) (lf 1053962173398220994) (lf 3514795) (lf 138553901154406))) (node (node (lf 11208302727) (lf 7449600047) (lf 53332555702301) (lf 3285391)) (node (lf 15944596496403) (lf 855785096552530086) (lf 7584145449) (lf 13087522846)) (node (lf 102815008792731) (lf 105015642808479) (lf 1728691) (lf 125356540198966)) (node (lf 1368103) (lf 14966989007) (lf 3293467) (lf 1368103))) (node (node (lf 2751668233) (lf 3288703017) (lf 53332690034775) (lf 86871082516496)) (node (lf 10537345173) (lf 1116994424628740264) (lf 1941739) (lf 1335363)) (node (lf 6936696433977169445004) (lf 1859779) (lf 1711436585126035516) (lf 1925187)) (node (lf 6715398561535624495238) (lf 132506252353743) (lf 3260715) (lf 6715398561535624495238)))) (node (node (node (lf 1204359) (lf 1532077) (lf 1613973) (lf 3440961)) (node (lf 1171471) (lf 12550856883) (lf 141302345490641) (lf 10201096216)) (node (lf 47832446984199) (lf 4094074909) (lf 7449731119) (lf 100066832859176)) (node (lf 88521357598865) (lf 581641) (lf 141303889133792) (lf 136354475212896))) (node (node (lf 11074117765) (lf 15906218149) (lf 2040033) (lf 3277149)) (node (lf 7674638256168252833928) (lf 846777897163456660) (lf 61029808136231) (lf 117658213859356)) (node (lf 153933305790484) (lf 1564735) (lf 132507057660081) (lf 123157382692916)) (node (lf 99517413531813) (lf 6241755205) (lf 3211535) (lf 16644923512))) (node (node (lf 13355901063) (lf 16040468655) (lf 14832853149) (lf 3252619)) (node (lf 29138736029701) (lf 855784546461073558) (lf 8121098341) (lf 126454441230366)) (node (lf 120407194820755) (lf 105015575691422) (lf 991285) (lf 131953610063926)) (node (lf 56628540137479) (lf 16040714439) (lf 3440925) (lf 56628540137479))) (node (node (lf 84122371432581) (lf 7583703081) (lf 53332690001951) (lf 100065222246416)) (node (lf 10537312389) (lf 4228358203) (lf 1941613) (lf 15033172003)) (node (lf 8117414155484147122316) (lf 15369543813) (lf 141304224522429) (lf 16644595832)) (node (lf 3288670217) (lf 123709085556881) (lf 3211569) (lf 3288670217)))) (node (node (node (lf 1597587) (lf 1925295) (lf 188022797295686) (lf 3375433)) (node (lf 113810124972175) (lf 1482805) (lf 15504023779) (lf 125354526933016)) (node (lf 87421443301511) (lf 8389107741) (lf 132507191861423) (lf 123156577386536)) (node (lf 1008894837687255184) (lf 12175328519692063703106) (lf 3219847) (lf 15772450916))) (node (node (lf 7231862348606289805445) (lf 8707709976289488437388) (lf 1794139) (lf 3375457)) (node (lf 1812127763) (lf 170427993604118) (lf 130857387704486) (lf 15771861020)) (node (lf 10805780631) (lf 4228309023) (lf 9445818464107209818288) (lf 15772057652)) (node (lf 125906229469349) (lf 14832738501) (lf 3326229) (lf 138554572243056))) (node (node (lf 22541666164743) (lf 12819226767) (lf 123709890863261) (lf 3391869)) (node (lf 86321931657363) (lf 101717107875993) (lf 8120999977) (lf 11274616867)) (node (lf 1286173) (lf 175926021685296) (lf 2039929) (lf 14362894422)) (node (lf 96218610196615) (lf 8781650092566125265038) (lf 3211559) (lf 96218610196615))) (node (node (lf 684626317392527492) (lf 132503030849705) (lf 6376054815) (lf 125353990062096)) (node (lf 1237015) (lf 12685107355) (lf 139104396091597) (lf 15435874339)) (node (lf 10551960982613777399822) (lf 6912925767) (lf 1139548160517701820) (lf 125358687682646)) (node (lf 101716705222823) (lf 1761491) (lf 3424565) (lf 101716705222823))))) (node (node (node (node (lf 286725) (lf 828755251310133384) (lf 14698569875) (lf 3473719)) (node (lf 9887797121270329483268) (lf 132503030800529) (lf 1008928926708973774) (lf 85772107743256)) (node (lf 30238650343447) (lf 16845856923) (lf 9298240007368015970476) (lf 16107044899)) (node (lf 8191075032088930599054) (lf 127007486173319) (lf 210014103650366) (lf 136353804124246))) (node (node (lf 2483134469) (lf 3288703013) (lf 14967038151) (lf 3260747)) (node (lf 10035389090457605734408) (lf 103916265447589) (lf 129757741858980) (lf 136349643374616)) (node (lf 118209782145171) (lf 103915996946589) (lf 62129856716849) (lf 131952670539816)) (node (lf 1466531) (lf 1794255) (lf 3326211) (lf 15772467302))) (node (node (lf 2617434119) (lf 7449485359) (lf 68725987057755) (lf 3539297)) (node (lf 14161207443) (lf 101717107859607) (lf 843877) (lf 10940039198)) (node (lf 10404369013426366930962) (lf 4228309023) (lf 2056371) (lf 13087719478)) (node (lf 6641602578041397330052) (lf 1695823) (lf 3473689) (lf 6641602578041397330052))) (node (node (lf 22541666230281) (lf 3288719401) (lf 139103053652125) (lf 3506559)) (node (lf 12147925139) (lf 136901614280857) (lf 991273) (lf 12215148598)) (node (lf 88521223397525) (lf 1614019) (lf 16846119099) (lf 15435874371)) (node (lf 127005875364007) (lf 6510223377) (lf 3162411) (lf 127005875364007)))) (node (node (node (lf 1204357) (lf 10994736881380318609442) (lf 14161584277) (lf 3350935)) (node (lf 95118293049477) (lf 12282405043) (lf 193520556818512) (lf 92369177608216)) (node (lf 47832447000599) (lf 4094124061) (lf 7584210991) (lf 16912449571)) (node (lf 88521357631641) (lf 1035945575395639430) (lf 141303956250849) (lf 15033262176))) (node (node (lf 10000343173) (lf 12685025453) (lf 2040023) (lf 3424599)) (node (lf 7674566190327676371080) (lf 846777897163571348) (lf 1892455) (lf 92369446043676)) (node (lf 118209782145159) (lf 851282596235411612) (lf 132507192107185) (lf 12080144436)) (node (lf 55528894308389) (lf 1679437) (lf 3547567) (lf 16107044971))) (node (node (lf 13355786375) (lf 11879702695) (lf 68725987057693) (lf 3342703)) (node (lf 29138736029715) (lf 855785096552530070) (lf 991335) (lf 117658348077086)) (node (lf 120407194837147) (lf 105015844192430) (lf 137454121795762) (lf 126456051843126)) (node (lf 30239724216359) (lf 16040730831) (lf 3326235) (lf 30239724216359))) (node (node (lf 84122371432583) (lf 3288702993) (lf 6510338139) (lf 10939924496)) (node (lf 10268876933) (lf 1116994424628740248) (lf 1958123) (lf 1597603)) (node (lf 8117288054694580748428) (lf 1613893) (lf 139105067180221) (lf 16107044931)) (node (lf 8486285992611741450374) (lf 123709085573265) (lf 3309867) (lf 8486285992611741450374)))) (node (node (node (lf 1335431) (lf 1925293) (lf 14832672917) (lf 3506497)) (node (lf 9961593105864873598982) (lf 12282388627) (lf 17248821457) (lf 13087473688)) (node (lf 84023517546408279781031942) (lf 8389107765) (lf 110620845065368920025317422) (lf 11274838056)) (node (lf 123705863954577) (lf 663561) (lf 3162371) (lf 138553498501216))) (node (node (lf 13221601413) (lf 12684992653) (lf 1843353) (lf 3293533)) (node (lf 1204243) (lf 1499191) (lf 127008828350631) (lf 123155772080156)) (node (lf 1261021641035644936) (lf 4228341815) (lf 1153054011731837136) (lf 125356405981236)) (node (lf 95119098552453) (lf 14027432133) (lf 3522833) (lf 16912449643))) (node (node (lf 13356032135) (lf 12819226791) (lf 139103053766813) (lf 3449251)) (node (lf 29139004465157) (lf 101717107974313) (lf 925797) (lf 131951999451166)) (node (lf 120409073901723) (lf 175926021685296) (lf 1024101) (lf 136351656640566)) (node (lf 88859811084653856798556166) (lf 13893165199) (lf 3522845) (lf 88859811084653856798556166))) (node (node (lf 92918464454789) (lf 7583703057) (lf 6510338127) (lf 13087408144)) (node (lf 12147990677) (lf 4228341787) (lf 139104396091621) (lf 15033720928)) (node (lf 8117414157133615890572) (lf 1026932878448541828) (lf 1153060609606910172) (lf 16912449603)) (node (lf 10920688686960707141640) (lf 132505178579089) (lf 3244337) (lf 10920688686960707141640)))) (node (node (node (lf 873787397950718084) (lf 1532067) (lf 188022797295638) (lf 3424585)) (node (lf 113811198713999) (lf 33538661720085) (lf 8634112179769926238370) (lf 126454038577176)) (node (lf 100615985504407) (lf 95509714816837451367415836) (lf 131407143362735) (lf 125355600674856)) (node (lf 1335331) (lf 1695949) (lf 3227907) (lf 131956697071716))) (node (node (lf 1105927) (lf 1433647) (lf 6241869851) (lf 3408225)) (node (lf 10134659219) (lf 1396149973036613654) (lf 127008761233574) (lf 131951865233436)) (node (lf 10268893321) (lf 516151) (lf 1153054011731607728) (lf 131953475846196)) (node (lf 125905424130181) (lf 15906480325) (lf 3277079) (lf 138555109113976))) (node (node (lf 1677795335) (lf 16040583343) (lf 139103322218653) (lf 3416479)) (node (lf 99516071190675) (lf 136901614297257) (lf 827433) (lf 11275624488)) (node (lf 51131384569877) (lf 21475344432) (lf 17249018041) (lf 15033172035)) (node (lf 127005338443943) (lf 1712209) (lf 3309863) (lf 127005338443943))) (node (node (lf 756688309476966532) (lf 132503030849681) (lf 123710025195679) (lf 126453501706256)) (node (lf 17044108140563) (lf 16845873339) (lf 139104396091565) (lf 15436374118)) (node (lf 10551960982613777367054) (lf 5839052807) (lf 1153060608667254972) (lf 126458199326806)) (node (lf 101716168335497) (lf 1794259) (lf 3506485) (lf 101716168335497))))) (node (node (node (node (lf 286739) (lf 828759099802173576) (lf 1810643) (lf 3506487)) (node (lf 86321394720901) (lf 797232803100295312) (lf 1843297) (lf 86871619387416)) (node (lf 47830836387863) (lf 9224227824150620029082) (lf 9298226494919463764140) (lf 16107462768)) (node (lf 8191210140627843104918) (lf 127008023044231) (lf 141304224751857) (lf 138552827412566))) (node (node (lf 2483200005) (lf 4094042157) (lf 14430036119) (lf 3293515)) (node (lf 97316510998665) (lf 101716973625493) (lf 125909249589412) (lf 138548666662936)) (node (lf 100615985488007) (lf 139100905971885) (lf 13577312605488510795824) (lf 136350717116456)) (node (lf 1859747) (lf 1925327) (lf 3350935) (lf 131956831289446))) (node (node (lf 4764917767) (lf 4228243495) (lf 53332555816989) (lf 3342697)) (node (lf 7748434236364146507923) (lf 105015642841255) (lf 8121098343) (lf 92369580261406)) (node (lf 10404369013426501148690) (lf 4228243487) (lf 1859795) (lf 117659958689846)) (node (lf 8412490009117514285188) (lf 7449747535) (lf 3490073) (lf 8412490009117514285188))) (node (node (lf 1677860873) (lf 3288719377) (lf 9298167940976811278492) (lf 3539327)) (node (lf 86321931657349) (lf 136901614182553) (lf 13282196226605658701864) (lf 548899)) (node (lf 121506840682651) (lf 1630403) (lf 1135045110511911098) (lf 15436636262)) (node (lf 127005338427527) (lf 7583965201) (lf 3195179) (lf 127005338427527)))) (node (node (node (lf 1335429) (lf 1433773) (lf 1810629) (lf 3375425)) (node (lf 112711552966797) (lf 12550840499) (lf 193520556802128) (lf 98966247473176)) (node (lf 47832446984211) (lf 8389107771) (lf 7449927759) (lf 16912769148)) (node (lf 88521357631633) (lf 663623) (lf 141304157634784) (lf 15772418144))) (node (node (lf 11074084997) (lf 15906250925) (lf 1761433) (lf 3490135)) (node (lf 7674638256168252850316) (lf 828761849185206420) (lf 7449927751) (lf 98966515908636)) (node (lf 7895918115861830975622) (lf 1135011022429913260) (lf 141303419363505) (lf 13087703092)) (node (lf 55528894341157) (lf 6241787981) (lf 3383707) (lf 16108052592))) (node (node (lf 13355835527) (lf 12819243183) (lf 12839492372788972978204) (lf 3457393)) (node (lf 15944596496389) (lf 828762948696850582) (lf 8121016361) (lf 123155906297886)) (node (lf 102814874558611) (lf 105015844192414) (lf 1024121) (lf 12214689846)) (node (lf 30239321546759) (lf 14027448463) (lf 3375389) (lf 30239321546759))) (node (node (lf 92918464454791) (lf 7583703085) (lf 53332690001999) (lf 92368640737296)) (node (lf 12147957909) (lf 1116994424628641944) (lf 1925347) (lf 14362001443)) (node (lf 8117414157133615939732) (lf 15369609413) (lf 141304224653533) (lf 16107724912)) (node (lf 8486322024707295297670) (lf 132505178595473) (lf 3326251) (lf 8486322024707295297670)))) (node (node (node (lf 1597575) (lf 1433763) (lf 120960373522580) (lf 3522881)) (node (lf 87420906365063) (lf 12550824083) (lf 17248821409) (lf 117657945423896)) (node (lf 87421443301523) (lf 4094009373) (lf 132507192058063) (lf 13087604776)) (node (lf 88521223381137) (lf 1477224662940811272) (lf 3187075) (lf 126459138850916))) (node (node (lf 11074183301) (lf 15906349229) (lf 2039961) (lf 3342685)) (node (lf 1543675923) (lf 170428463505446) (lf 131407143297191) (lf 125354795368476)) (node (lf 153933305790472) (lf 516155) (lf 1153054011731837104) (lf 126455917625396)) (node (lf 125905692598437) (lf 15906513101) (lf 3178773) (lf 16913358972))) (node (node (lf 7305658333200028598407) (lf 11745419407) (lf 15101305037) (lf 3187075)) (node (lf 10182728842672787832836) (lf 101717107974297) (lf 7584129065) (lf 136350046027806)) (node (lf 981886983818403986) (lf 175926021685296) (lf 1024053) (lf 138550679928886)) (node (lf 88859811120685952352403462) (lf 16040845519) (lf 3490079) (lf 88859811120685952352403462))) (node (node (lf 92919001325701) (lf 91882494582086001678942224) (lf 6510338079) (lf 117657408552976)) (node (lf 12147925125) (lf 12819341499) (lf 132507057823949) (lf 15301640227)) (node (lf 1302559) (lf 1630279) (lf 1153060609606910140) (lf 16913031292)) (node (lf 97318121824421) (lf 132506252353681) (lf 3375413) (lf 97318121824421)))) (node (node (node (lf 1089541) (lf 1925307) (lf 188022327394326) (lf 3539273)) (node (lf 113810124955783) (lf 1387141674136010772) (lf 1876069) (lf 10201423896)) (node (lf 100615582834823) (lf 103916399665309) (lf 1080995317913600174) (lf 126455112319016)) (node (lf 319523) (lf 1679555) (lf 3252619) (lf 136354743648356))) (node (node (lf 1006706695) (lf 3288719399) (lf 14967070875) (lf 3440993)) (node (lf 10403094675) (lf 101717107957927) (lf 130857387475110) (lf 136349911810076)) (node (lf 12416393367) (lf 516143) (lf 1153054011597390000) (lf 136351522422836)) (node (lf 125906229502117) (lf 13758931085) (lf 3375385) (lf 125906229502117))) (node (node (lf 13745036271621) (lf 16040452239) (lf 16980353229) (lf 3359103)) (node (lf 10268876947) (lf 136901614297241) (lf 991345) (lf 12080021539)) (node (lf 10478020865789331144716) (lf 21475328048) (lf 17181909176) (lf 15033983072)) (node (lf 100616656707719) (lf 6510223439) (lf 3326247) (lf 100616656707719))) (node (node (lf 756688309946753158) (lf 97318390276241) (lf 123710025097375) (lf 131951059927056)) (node (lf 30238247673875) (lf 12819325083) (lf 139104127590605) (lf 876579)) (node (lf 105014166282391) (lf 56630687883271) (lf 25636487262) (lf 14362173526)) (node (lf 6789194545579406164104) (lf 1728659) (lf 3522869) (lf 6789194545579406164104))))) (node (node (node (node (lf 9518817198302440767492) (lf 828759099802157192) (lf 1728709) (lf 3522871)) (node (lf 95118293082253) (lf 1080961229026328744) (lf 1585320401457348688) (lf 10200834072)) (node (lf 30238247673863) (lf 1548349) (lf 1957999) (lf 16643981347)) (node (lf 8191210140627843072142) (lf 963883583311200390) (lf 141304224751841) (lf 125359358771296))) (node (node (lf 4630683653) (lf 7315267629) (lf 999917328870719638) (lf 3342667)) (node (lf 97317584773257) (lf 103915996881045) (lf 1062975421309026468) (lf 86871887822876)) (node (lf 118208171532423) (lf 139100905971869) (lf 141303419363565) (lf 138549740404776)) (node (lf 1351717) (lf 1794243) (lf 3449251) (lf 136354877866086))) (node (node (lf 10134560903) (lf 7449468967) (lf 68725987057741) (lf 3211631)) (node (lf 1220629) (lf 105015642742935) (lf 925799) (lf 98966650126366)) (node (lf 87421711769747) (lf 105015911309471) (lf 1859763) (lf 123157516910646)) (node (lf 8412526040113556504708) (lf 14027448519) (lf 3522841) (lf 8412526040113556504708))) (node (node (lf 2751602697) (lf 7583703087) (lf 1826911) (lf 85771570872336)) (node (lf 99516339658901) (lf 833265998702641304) (lf 909419) (lf 1597475)) (node (lf 103914386186389) (lf 1728707) (lf 2072701) (lf 876611)) (node (lf 127005875298439) (lf 62128917192721) (lf 3244331) (lf 127005875298439)))) (node (node (node (lf 1597573) (lf 1417379) (lf 1810581) (lf 3408193)) (node (lf 918828892453707908) (lf 12148170899) (lf 17248821471) (lf 100065759117336)) (node (lf 47832447049751) (lf 4094074925) (lf 7449927727) (lf 98967321215016)) (node (lf 123705863954589) (lf 5436399625) (lf 141304157569248) (lf 131956428636256))) (node (node (lf 13221568645) (lf 12684992677) (lf 16711950551) (lf 3539287)) (node (lf 7674638256168252850312) (lf 846776247694688404) (lf 6912794663) (lf 100066027552796)) (node (lf 1253401) (lf 1135011022429847708) (lf 141303419347121) (lf 117659824472116)) (node (lf 55528894275589) (lf 5436448781) (lf 3293453) (lf 16643981419))) (node (node (lf 11208417415) (lf 11879702671) (lf 16980353243) (lf 3482023)) (node (lf 29139004497941) (lf 855785096552431766) (lf 843817) (lf 125354929586206)) (node (lf 120407060603027) (lf 105015844126878) (lf 991333) (lf 15772074038)) (node (lf 56628540153895) (lf 14966972615) (lf 3391773) (lf 56628540153895))) (node (node (lf 92919001325703) (lf 3288670225) (lf 6510338135) (lf 98965710602256)) (node (lf 99516339626117) (lf 1116994424494424216) (lf 2056427) (lf 14362632278)) (node (lf 8117414157133615939724) (lf 13758931077) (lf 141304224653501) (lf 16643981379)) (node (lf 1384489) (lf 132506252353741) (lf 3178801) (lf 1384489)))) (node (node (node (lf 1335443) (lf 1532079) (lf 1761367) (lf 3547567)) (node (lf 96217938927759) (lf 6863008549520194945170) (lf 9445746397716005126304) (lf 123155503644696)) (node (lf 100615582834835) (lf 8389107757) (lf 132507192058031) (lf 117659019165736)) (node (lf 1008894837821505688) (lf 647245) (lf 3195139) (lf 15301697636))) (node (node (lf 13221798021) (lf 15906218125) (lf 136354475983000) (lf 3318163)) (node (lf 1812111379) (lf 170428463505430) (lf 130857387704518) (lf 126454307012636)) (node (lf 153933305774088) (lf 4228309039) (lf 1085498367919390896) (lf 12080472116)) (node (lf 99517145063557) (lf 14027432077) (lf 3277077) (lf 136355548954736))) (node (node (lf 1122313) (lf 16040452263) (lf 16980386013) (lf 3219847)) (node (lf 10182836931262867980292) (lf 136901614297269) (lf 991333) (lf 138549069316126)) (node (lf 981886983952621714) (lf 21475344444) (lf 827445) (lf 14362001475)) (node (lf 100617059377319) (lf 16040714383) (lf 3522847) (lf 100617059377319))) (node (node (lf 92919001391241) (lf 97318524493969) (lf 6376087639) (lf 123154966773776)) (node (lf 6641530511650192507012) (lf 12685107379) (lf 132507057823917) (lf 15302156388)) (node (lf 10551960982613777399830) (lf 5839118407) (lf 1153060609606779068) (lf 123159664394326)) (node (lf 101716168335525) (lf 1080987069898670284) (lf 3391797) (lf 101716168335525)))) (node (node (node (lf 1409359877) (lf 1053944579064430754) (lf 1540282755446259734) (lf 3195211)) (node (lf 113811198828687) (lf 103916265447603) (lf 130307497435301) (lf 15771828248)) (node (lf 100615985488019) (lf 139100906021045) (lf 1076488969238724782) (lf 11275165736)) (node (lf 1351843) (lf 1794253) (lf 3260675) (lf 138553766936676))) (node (node (lf 1543577607) (lf 4228259887) (lf 9224371956933029675162) (lf 3490145)) (node (lf 10403111059) (lf 105015777091751) (lf 1071983720075411622) (lf 138548935098396)) (node (lf 6789122479188201341064) (lf 516127) (lf 2056419) (lf 138550545711156)) (node (lf 125905692565637) (lf 15906480269) (lf 3408153) (lf 125905692565637))) (node (node (lf 22541666164741) (lf 8781505959783715618958) (lf 14832738461) (lf 3383707)) (node (lf 99516339626131) (lf 101716973658265) (lf 8121098281) (lf 12080930868)) (node (lf 10478164998020038606868) (lf 1597507) (lf 16980599003) (lf 15301640259)) (node (lf 127005875314855) (lf 6510223437) (lf 3457321) (lf 127005875314855))) (node (node (lf 756688309946753156) (lf 132503030833321) (lf 122610245099679) (lf 136349106503696)) (node (lf 47830433718291) (lf 16845889723) (lf 139104127590573) (lf 1925155)) (node (lf 105014032031895) (lf 127008023109831) (lf 25636487230) (lf 15772336214)) (node (lf 828759099802173604) (lf 14698602707) (lf 3359031) (lf 828759099802173604))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10623dec33906ad 0x118435e47bf86f2 0x1f0618383110af2 0x1f0e2e086530c79) (w 0xa2c16547c58912 0x3bc0db82b08f8f 0x61c02883d88f93 0x934128815708fa)) (q (w 0x18a420f4157842e 0x4d43e5c5bd0b5a 0x18a23e7c4710f9b 0x197c2ff47d18cbe) (w 0xadc3eac5bd0fa7 0x196c32c47d78262 0xef41dc81708cb3 0x1f662a384b882e3))) (q (q (w 0x15fa3edc10b0261 0x1f442de47dd8a12 0x4d43f0c41b0fbf 0x169c33085808fc7) (w 0x11ec1d447e58c56 0x43c15b47e788fa 0x1fae32f865c8fd3 0x43c23c87e50835)) (q (w 0xa4c14881548fdb 0x1cfc279873282ab 0x196c2e747ef8e76 0x183a31dc63b0b9f) (w 0x197c31c47f18cb6 0x122c3fac65d0fe7 0xb7c17187248fef 0x17e632985f88ff3)))) (q (q (q (w 0x18a23fdc4f30941 0x1ff620c87f38fe6 0x18fa3ffc1df0975 0x200e30988018c82) (w 0x1fc42fb48058916 0x198a1a9c29d06a6 0xb9439e47f18b52 0x87a3fcc7f90e1e)) (q (w 0x67c0d881b90f32 0x202619d8580900f 0x183232fc65f0c19 0xd6c15a880b8fa6) (w 0x203e0c58180901b 0x60a408c1b1043d 0x3b438748138316 0x205e076873c902b))) (q (q (w 0x122a40cc4f30af5 0x18dc312481b8c72 0x207610583990bd6 0xaaa40fc1dd0599) (w 0x208e0718821851e 0x17b2412c0e30035 0xb3a2f6c20b0b4a 0xc9c2bb482783ba)) (q (w 0x20ae2b0821e9053 0x20b6245880306b5 0x20be38782d90e51 0x20bc16f82d50e21) (w 0x20c6114821e905f 0x6a419c65b0bed 0x6a3b8c7090ee2 0x77c25e4835828e))))) (q (q (q (q (w 0x20e619382aa906f 0x197241dc1d7059d 0xb842ae483d8cbe 0x67c0d08202907f) (w 0x210e27985329083 0x82a422c55f087d 0x78410245eb8bd6 0x13ec13f853c908f)) (q (w 0x1b0c364801a9093 0x20e614588388d93 0x2092405c80b06ad 0x14dc2c7482581ea) (w 0x9841ae484b8a0a 0x213e2a98698909b 0x214634682d70d1d 0x214416e82e30e51))) (q (q (w 0x21462aa86a485c7 0xad2406c33b1019 0x18341ab48538676 0xcec40582b490ab) (w 0x10f621e848290af 0x120e0c38181079e 0x1a6242cc5630a95 0x18b420c485b8aae)) (q (w 0x11bc15a86050b52 0x194c315485d8676 0x1064430c66110bf 0x1a0c188835c90c7) (w 0xd6a432c187031a 0x21943428867867e 0x16b4314841890cb 0xa14432860d10d3)))) (q (q (q (w 0x14ec2998261045a 0x194c30d486588de 0x21ae27086a08c37 0x78c15f868b10ca) (w 0xb8c34782c305b6 0x1802432c1c910ba 0x21b633086018ca6 0x2192437c581056a)) (q (w 0x104415848658ab6 0x6e425184a50ade 0x21ce192821e90e3 0xdd40ef885d0d1d) (w 0xc7c43948758392 0x1a2a43bc2ab10e7 0x10ac34a887509c2 0xe64221848890eb))) (q (q (w 0x144c32385990c3e 0x19842c0857d067a 0x11bc348869d0c7a 0x169c31584188b33) (w 0x21ee1ef859910f3 0x18f42cc8447090d 0x11bc1ba887908de 0xf0c1ba887b0d4a)) (q (w 0x11bc0298365070e 0x1a842c286a50d2a 0x21942ae84ab10ea 0xe1c1e983c7079e) (w 0x12d4215869506ca 0xab22ccc37500a6 0xa2c15648119022 0x21d6237841890cb)))))) (q (q (q (q (q (w 0x81a43cc60d06b5 0x114c21f487b80e6 0xa3410f487d8296 0x220619d835a90ff) (w 0x152a441c4fd0945 0x87a442c2950ac2 0x1602190c3210652 0x11d424588878fea)) (q (w 0xd2a445c33f1113 0x22360c3818305fa 0x3122d1c5a50b45 0x8bc10f45a5851e) (w 0x1f1c15682ab068e 0x37c00d488f8516 0x224e148854a9123 0x18b20dfc1bf0949))) (q (q (w 0x37c41048958c82 0x225e148821e9043 0x122a44cc33b10dd 0x200c1ab489b87c2) (w 0x122244fc489113b 0xf8424648a18ffa 0x14ec11685329147 0x229e3f98488914b)) (q (w 0x2ba454c5550e5d 0x181415c48ab831a 0x107c2d4c62d0b52 0x7a416b88a8915b) (w 0x22a60d0853b03f2 0xb84397831310ad 0x7240d0874503d2 0x22c62708716915f)))) (q (q (q (w 0x22a43c088af03be 0x1c5c27087809153 0x76c459c53b115f 0xe1c1e388a90496) (w 0x22a625a805306ca 0x1c42456c10b1159 0x21743a848b589c2 0xe1c1e3853b116f)) (q (w 0x22d245cc37506ca 0x7a412588b910ba 0x14c0e481a106ea 0x1ff63fe848a9173) (w 0x22f61ba88bb87c2 0x4143e748bf88de 0x19f4452821e8f9f 0x14ea460c18d0292))) (q (q (w 0x1ab435d8313109a 0x12241f1844b1182 0x21a430686390916 0xe941e383cf0312) (w 0x120c1ba8365070e 0x1a43e7484d890a 0x1554461c70f0d8e 0x23141e9884c918b)) (q (w 0xb0c16b88bf070e 0x11bc45c81e3057e 0x14c0d0837506ca 0x1ca2426c4b51152) (w 0x77c170885d0aaa 0x7241ba88a9109a 0x171e2d585c6909b 0x10ac42648a9826e))))) (q (q (q (q (w 0x3e409a484d8b32 0x231e1f3848a918b 0x1a426c84d0ab9 0x4da2cec59d0b36) (w 0x13843cd47c58f8a 0x5240c248c98e36 0x18e03181349197 0x192a466c3ff10b1)) (q (w 0x3e409848cf8bda 0x234e1ed853691a3 0x6840f188970595 0x235e14582a891ab) (w 0x181a2f0c5ab0bc1 0xa3c00d46078b56 0x1f2615587c911b3 0x17f246dc1db043d))) (q (q (w 0xb5c43245ab8b56 0x179e2f3820a8bfb 0xe6246ec4db0f35 0xc7410f48df8c42) (w 0xb843e483238646 0xaac0db88d88f93 0xbec40848d98562 0x1c8a408c4ef0a86)) (q (w 0x1932470c3e100d2 0x1584449464d8c9e 0x92c0fc821f03d2 0x224e0d0853b114a) (w 0x16fa471c14b087d 0xaaa2fbc5f70cb6 0xb403d465b806a 0x239611782aa80f7)))) (q (q (q (w 0x18e42d685ff10a5 0x2140b948e78916 0x23ae16b88d691d3 0x19b2476c61106b5) (w 0x1232477c06900ca 0x23ce09b88f18f86 0x128a47ac2d70f8d 0x40c15d48f789fe)) (q (w 0x1f563ea813491f3 0x164c00348fb8576 0x138439345938b2a 0x42c2d4841c8b2b) (w 0x224247ec7550b53 0xc8c47582ab006a 0x177a448c28b05ae 0x1fc42be45df8c9e))) (q (q (w 0x78c448462d8c5a 0x1f240f4464f8342 0x41c09a47c98342 0x23fe0a583a89123) (w 0x18442e0c6530b81 0x24061ad81310ca7 0xaea481c0571189 0x11bc45049058672)) (q (w 0x24261b28386920f 0x22ce1e3837f1165 0x22cc485c42b1211 0x22e2486c4b500a6) (w 0x78c48688b9882e 0x243625a824b03b6 0xbe4487c2350655 0x10142bb85730642))))))) (q (q (q (q (q (q (w 0xcd446749118a96 0x15f42c082490a26 0xf8c46086ba919f 0x18e409b848b019e) (w 0x233c32e85ad0b7a 0x24442b0821f0442 0x1f3c36981870312 0x1cec391846f00d2)) (q (w 0xf3c29d87ab0e06 0xe941e183d3078e 0x12ac1ba8365070e 0xb0c16b84170966) (w 0x24340f482bf057a 0x12d42ae80530342 0x18e444d465d8b32 0x233e03081369183))) (q (q (w 0x22fc32e491381a2 0x23dc2ab88c88cbb 0x2326143873b0452 0x1f3c48ac5570d9d) (w 0xd4a48bc8c300d2 0x62448b4353819e 0x224c27985411222 0xaf416188c90a66)) (q (w 0x23260d081e9057e 0xc1c2d6860d06b9 0x101443a85770c52 0x232439188930a82) (w 0xe941e983c7079e 0x105c1ba8365070e 0x18a2464c26100a6 0x232232fc35d0cbe)))) (q (q (q (w 0x7a416b85990966 0x157402981a1121a 0x197645f865d096a 0xd9429d83c7070d) (w 0x1d4423788ac9193 0x22fc20b88c906ea 0x72432e81df03f2 0x15742cc84b500a6)) (q (w 0x1ac445586ca8cbb 0x9cc18884750cea 0xf84406885711ce 0x1d1439783d3078e) (w 0x14c0e4842b1212 0x7e417081df0cba 0x1e020fdc55d03f6 0x7e40fd842b1192))) (q (q (w 0x19742ae84b500a6 0x1ac419f835283f3 0xc1c19081ab0d96 0x24442bb87790312) (w 0x14cc2a0840509e6 0x138413087811126 0xf4c1e383cf1166 0x1c5c484877f0e5e)) (q (w 0xb0c15f82bd0856 0x19740fc81e905ae 0x12d402981a1121a 0x7e62ae85990966) (w 0x7ee2d6862910e9 0x2ba1a9c37510e9 0x16f40c6888d1206 0x9cc2d686b10cea))))) (q (q (q (q (w 0x76c2ff831104c2 0x22c415a8857101a 0x1b2c1e983c70676 0xe1c39787450f02) (w 0x119c02981c906ca 0x1614215847508de 0x16b621588ae880b 0x1614237840503be)) (q (w 0x21d43ef8134880b 0x87c1a388d501f2 0x5ca2ffc1e30342 0x19f41908087031a) (w 0x33c1f184410d76 0x4dc2458489018e 0x17fc0fd85bd0c72 0x1cec03487cf0da6))) (q (q (w 0xe9445788bd0e46 0xd942ad842b070e 0x161402981a106ea 0x77c2cc81f9080a) (w 0x22a431741fb83c6 0x1dfa2ffc875019e 0x122a314c74f10ba 0x155c3a445238a46)) (q (w 0x1d1445d87508cbb 0xf843c0467586ea 0xdd433a885d11ce 0x72420281fb0856) (w 0x7ee0fc85850b32 0x76c170887311b1 0x138445b44058342 0x19d60e4837503c6)))) (q (q (q (w 0x6840f4828b10ed 0x22bc2ad867510ef 0x20942c2890b06fe 0x7ec1b281a100a6) (w 0x1eb233ac1ef03f2 0x7e42c2867509c2 0x22bc23787fc8ceb 0x1c8c48583e106fe)) (q (w 0x18a2449c05306ea 0x224c0ef84050856 0x16140fd88250cea 0x6841ba836503f2) (w 0x6a0fcc0530392 0x15241478415005e 0x6c411582ad040e 0x6a0fdc82511b2))) (q (q (w 0xab42a581b707fa 0x11940fd887f104a 0xe6c1d183a50f92 0x2364408842b070e) (w 0x12cc0ef81db05c2 0xd940d08053104a 0x1aac225890683f7 0xdd41b281e90c9e)) (q (w 0x101639080530342 0x18ac2d386611011 0x18a6237841f0b4f 0x1c5c388810b06ea) (w 0x193e31c84888c57 0x1c5c20281e30c55 0x7ec39385990856 0x1592202c1f9090a)))))) (q (q (q (q (q (w 0xd941c383a303f2 0xdc4252462b80a6 0x163c45c88ae8ceb 0x6c33a85050a6e) (w 0xa8c315854b07fa 0x68425984b5053e 0x83424281f903f6 0xe6c0f1824b042e)) (q (w 0x8641b28387078e 0x19d4425429f80a6 0x1214156828f0036 0xe1c1e3839b104a) (w 0x212a315c55d06ca 0xff43e4c01b0382 0xe1c1e3839b0a96 0x18ac150855d06ca))) (q (q (w 0x83410c824b053e 0x12d425981f9090a 0x4d214fc1a100a6 0x159414f462b80d2) (w 0xe1c1d1821703f2 0x10ac029821906ca 0x156c45c88b2853f 0x14c1b28387096a)) (q (w 0xac414787c89023 0x12d4408855d0556 0x7e40fd81a1104a 0x78c125820d090a) (w 0xe1c1e3839b053e 0x14c10c83650856 0xd743298134853f 0x141429b826100d2)))) (q (q (q (w 0xff407c801b0382 0xbd42a588f50b1e 0xe941e3821f05f6 0x10ac18383870736) (w 0x17f42ae82ab045e 0xa7c0f482d70516 0xd9441281fb080a 0x12d402981a1090a)) (q (w 0x7ee0fc85990966 0x1d5214fc0d1026d 0x51c0b644058aaa 0x20460fc84048f93) (w 0x155421585a90f09 0x7e42cc81c906ea 0x21441a45a99022 0x1044206817302da))) (q (q (w 0x107c3f9848a9023 0x20d614080ac904b 0x105426d83710f3d 0x55400d816502c6) (w 0x120c0c485490526 0x55624283650596 0x6c26d81bf0f3d 0x87c2a583fd080e)) (q (w 0x55416283470aca 0x1ed402981a106ca 0x1b5c3e680f90ab6 0xf3c03487cf08de) (w 0x12cc1ba83a307a6 0x77c393859903c6 0xe1c0fc87850b52 0x1554215805306ca))))) (q (q (q (q (w 0x58e237871682ab 0x5961fe82930a95 0x3120dfc443120d 0xe1e07082c5828e) (w 0x6c259c3fd0526 0x19442cd8007003a 0x111c35683990c42 0x4240df89070896)) (q (w 0x1ca43e680f901fe 0x230c034885d08de 0x1b7439587370e1e 0x7240aa872f0e7e) (w 0x14c1b283750342 0xf0c0fd81f90b32 0x2174394415586fe 0x5540ef85a90e5e))) (q (q (w 0xdfc0fd83750392 0x6fe16d859482ab 0x16563c281c911f9 0x61c0c685ff0d7d) (w 0x22943e782850dae 0x1c9c3dc80690a76 0x78c15f82c3037e 0x1cfc3c2859505b6)) (q (w 0xdfc0aa884d0aba 0xdd41e783c707a6 0x7ec0fc8599096a 0x1cca0aac0531216) (w 0x10d40aa41bf8aa6 0x7e603880aa82ab 0x2bc05483b707ed 0xafe2c2853a83f7)))) (q (q (q (w 0x5b21dbc3430fd9 0xcfc2c043cf8296 0xc0c180854a8b2b 0xbe617c832c8603) (w 0x18fc320861306b9 0x9bc1ae4303891a 0x1666117832e865b 0x15722cdc46f1011)) (q (w 0xf4c47f45a985ae 0xd943f38187030a 0x165623c85948bff 0xcec08187d511f1) (w 0xde423c841e8c43 0x194604b80ae8c7f 0x1602284c5090af9 0xd3a3eac5c50fe2))) (q (q (w 0x1f9e10682118422 0x4b23f6c4990975 0xcba3f8c00b0012 0x196c475484b85ea) (w 0x48c3b8465b8516 0x14402982cc909b 0x224e1e8851c90ff 0x2296286850f1039)) (q (w 0x12fa454c4990971 0x1662455c50706ea 0x166615682ab05ea 0xb2212fc09704bd) (w 0x52418248ad83c6 0x22ce430841a915f 0x15d245bc14902d9 0xde43c048b989e6)))))))) (q (q (q (q (q (q (q (w 0x20c612688309177 0xaa245ec04b0975 0x151c15648bf8a8e 0x168e2d180069187) (w 0x61a464c1e70599 0xbd41a748d9812e 0x239e10b832e869f 0xb3247cc1c10559)) (q (w 0x23f614587c704a6 0xd3a47fc83d0b05 0xab21a7c7c711fa 0x185c30a47c791ca) (w 0x239633283590c2b 0xd241678255030d 0x24360188172920f 0x244623c88b30b29))) (q (q (w 0xaac47e888f069d 0x13c164434f8516 0x246624c84b6922f 0x129a2ebc6170bad) (w 0xa5a48dc5730a7e 0x13bc2b242978346 0x147e275851e8acb 0x126a1c4c3650711)) (q (w 0xd8c1b9449b86d2 0x7a60d081e886e7 0x7aa0f6c1a103d9 0xd941c541eb8342) (w 0x1476275851c8717 0x140a280c4e90a01 0x13a4282450389d2 0x7160cf81c48a0b)))) (q (q (q (w 0x71a0e1c19f0385 0x67c41841c7833e 0x224e27588929063 0x74a0eac19d03a9) (w 0x139c28941d3833a 0x196e16b865a8a27 0x241231fc1050c7d 0x63c2ff4905821e)) (q (w 0x229627388a48bff 0x223a0abc24f02ad 0xd8c408424f91fa 0x16862d080069023) (w 0x1a2cbc597000d 0x178c10540078b3e 0x178e2f2820a8b3f 0xe62105c5e90415))) (q (q (w 0x188c1cc45e58c3e 0x187e31283988bd3 0x17121ccc6270731 0x19042ea45c58c82) (w 0x174e30b85d28bab 0x167a2d9c6170b65 0x195c2cb459f8caa 0x178e32b85e28b2f)) (q (w 0x1a2f2c6570bc9 0x192410540078c92 0x17a632485e88417 0x17222d7c6370b5d) (w 0x18dc31945c98c6e 0x168631b85a08c2f 0x172a30fc6370c3d 0x182c2ee45cb8c16))))) (q (q (q (q (w 0x16e630585b88bbb 0x6a1d0c3a10035 0xd8c00d436786ce 0x182e373801a86c7) (w 0x6a1afc35f0035 0xda400d436586ca 0xe761ce801a86d3 0x6a1d3c3a70035)) (q (w 0x1d8400d46238e2a 0x189e3ba801a8c4b 0x6a319c76d0035 0x1d0c00d46378eb2) (w 0x19263b2801a8c83 0x6a32ac6930035 0x1cb400d46578eba 0x6e339801a8d27))) (q (q (w 0xea200cc0190751 0x3c1d446738dd6 0x5600a83a8801f 0x126a1d4c7010ce5) (w 0x66c305449b834a 0xd7e374835e8c17 0x188a1b4c1a506d1 0x1bdc31246238db6)) (q (w 0x189e38686268c4b 0x18da319c7050c65 0x1b8c32046378dde 0x192637d86488c83) (w 0x195a32ac6890ca9 0x1b7c34946578de6 0x6e335801a8ce7 0x55a335c8d5059d)))) (q (q (q (w 0x63440841578022 0x5400c87708d27 0xd8a373c7b1001e 0x1dc2375c11d022e) (w 0x1fa2380c11d022e 0x181c15b47158672 0xcaa3a1c6650e5b 0x15cc29e856104fe)) (q (w 0xcba3acc4f30af6 0xab4251828d09ee 0x1d760dc88c30562 0x1d8628082350aed) (w 0x1cd2144c24d0511 0x6dc156476586f2 0x1d223bac28b0edb 0x1d842b947e989ae))) (q (q (w 0x15342a7879e8ec3 0x153c2a887329023 0x235626b8732911f 0x247612682590151) (w 0x140248fc0350551 0x154c3c249218462 0x249623384269247 0x15ec2bb822d1055)) (q (w 0xd411881c49057 0x15dc2a182a90556 0x3f42ce49278af6 0x24ae23585809253) (w 0xd72496c0cd026d 0xffc43e492f84e2 0x31243ec55f08fe 0xa3c498c4010242)))))) (q (q (q (q (q (w 0x16ea499c0df028e 0x1222089c113000e 0x3f415b45bb8fea 0x137c26a879c926b) (w 0x24de235848889ab 0x182249cc5610aed 0x16da105c31b0416 0x111449b4007800e)) (q (w 0x16de1de808e8637 0x18261dd803706e5 0x1b9a49bc54f0ef1 0x219a49dc48108fe) (w 0x11d424586430c2a 0x24fe06485a0927b 0x250604a80870151 0x1602494c1071251))) (q (q (w 0xcc1b949438fd6 0x3cc0b98415077a 0x251e18c86bc928b 0x252609081270ee1) (w 0x1e72426c12b1099 0x90c2bf494b8aa6 0x90c2c1494d847e 0x144c2be494f847e)) (q (w 0x254e2cf85ee92a3 0xaea12fc34904bd 0x35a4aac23f047a 0x1a409b4007800e) (w 0x17ce2ce85f292af 0x11324acc3dd11bd 0x17a42ce86310192 0x150c2bb495b91be)))) (q (q (q (w 0x139c2be495d855e 0x258619a858092bf 0x15f24b1c3f90829 0xf16239848b078a) (w 0x1a4b2c33506ad 0xdc1b140b5816a 0x224602c889092cf 0x189a4b4c36b12c5)) (q (w 0x3cc20a496b81ea 0x67c4b3496d87f2 0x25be09482d092cf 0x2b24b8c4730b01) (w 0xf624b9c09907da 0x2641f6851506fe 0x192c28949758902 0x25e63e1813492ef))) (q (q (w 0x17aa4b2c30d12c9 0x12e24bdc26304d2 0x18da4bec51703c6 0x1dfc00c800f002a) (w 0x250e4a1860c92ff 0xd5a4c0c7f51011 0x250c1ab49838c2a 0x20724c3c30b130b)) (q (w 0x136c3ce496192c2 0xd5a4c5c4e31313 0x20224c6c5c10c22 0x194c09b498f8fd6) (w 0x264e3f585829323 0x1b9a47fc8ff06b5 0x15e2229c46308a6 0x250c1ad44638ac2))))) (q (q (q (q (w 0x26563e982b69287 0x15f24cbc55f0dcd 0x95c10f49998a0e 0x14fc2b084bb096e) (w 0x266e2bd857709f6 0xfb4232818d0155 0x16024cec3a30132 0x196c0e245bb8b76)) (q (w 0x12f24cfc2d711ae 0x1f5409a49a18a2e 0x262e215898a8fab 0xdca4d1c01512cd) (w 0xcec15b49a5801e 0x26a623a8580934f 0x187a4d5c6070569 0x237a4d6c47308d6))) (q (q (w 0x12f24d7c47308d6 0x18e24d8c51506fe 0x200c24449939326 0x237627088dc9367) (w 0xaa24dac44b0911 0x122a4dbc1a3033e 0x18324dcc1370f86 0x38c1b249bb932a)) (q (w 0x26fe4c785bc937b 0x12ec25b825703d1 0x270e2a987b49383 0x126a476c5c111d9) (w 0x263c43c449b89da 0x247c15548798676 0x1fd63fa857c923f 0x2240b949c58912)))) (q (q (q (w 0x248e4918778938f 0xaaa4e4c3491159 0x1de24e5c0f30646 0x2a24e6c98b09b6) (w 0xf2c28e49cf812a 0x40c19c82b693a3 0x27561dd837293a7 0x5ea4ebc3750729)) (q (w 0x9d24ecc1030672 0x74415c495392a6 0x17ac2f385a11252 0x9ae135835c83a3) (w 0x122a4edc2ff0ac9 0xa404749dd87c6 0xd424efc0ad015e 0x15ca1a6c34d042e))) (q (q (w 0x13cc2b943518b12 0x278e1e3890893c3 0x106a45ec0491179 0x279624487f38fe6) (w 0x1efa4f3c3791141 0x132c38e49e98fa2 0x27b646184a493d7 0x27be15687c70389)) (q (w 0x1c3a4f8c3fb0829 0x6f425149f38aa2 0x137439149f589ee 0x12dc0aa84b893ef) (w 0x27ee238848a93f3 0x106a4fec4990945 0x16e41cc49ff8fa2 0x394038813e8b73))))))) (q (q (q (q (q (q (w 0x280e24c84a09403 0x281608f81250c45 0x281e07a80e30c45 0x245e145891711e9) (w 0x27e2504c5850ab9 0x4242d14a0b8932 0x28361cc841b01fe 0x7aa507c7d10839)) (q (w 0x11a44f24a118496 0x42c20e4a138886 0x285e24c854a942b 0xac4155828f12cd) (w 0x286e06781309433 0x169a50cca190829 0x141c50545a788de 0x1cb6396862e943b))) (q (q (w 0x279250fc25d030d 0x15443954a2188e2 0x289619d83569447 0x289e2c483f5092d) (w 0xd8443a846f0fc9 0x28a62a6877286c3 0x1c4a515c42d0ead 0x127c20a4a2d89c6)) (q (w 0x28c62308578945f 0x1264519c4cb0ec5 0x13743b584f30946 0x153c3af8a2d0372) (w 0x1d5a514ca231452 0x1d5e19d83610856 0x1d6a516c5570e55 0x1dbc3a084310eae)))) (q (q (q (w 0x1f7c09847419452 0xce42dd4757883a 0x28d621a876e9453 0xd6a51bc9bb06ad) (w 0xcec2bf4a3984de 0x108608584209477 0x5dc2eac5d50c09 0x5de08189d30672)) (q (w 0x128a4e9c127084d 0x181c4d34a3d89e6 0x290615184a2947f 0x2172521c0650269) (w 0xe04213485d839e 0x1d6e219875a8703 0x215a522c4990949 0x269a523c4b90392))) (q (q (w 0x8d42814a498216 0x293606e835e9497 0x160a292c64d0a49 0x3ac526464d8fee) (w 0x293e20882ac949b 0x29461f980890161 0x1d9e3b386e512a5 0x14d24a9c54f0edd)) (q (w 0xc4442a4a538a32 0x295e16a8a2294ab 0x23e252cc1df0405 0x154439580eb0516) (w 0x45c1af813d0e82 0x4f651a8741023a 0xcc43ad83611455 0x1d0409e87690cd6))))) (q (q (q (q (w 0x126425084a50462 0x10d43b7874114ae 0xd7e2c48818827b 0x4f651a813d1465) (w 0x4f43af843512a5 0xd860ef82cc827b 0xd3a3adc0ed0559 0x3b43ad80370dd6)) (q (w 0xa2c09e87690dd2 0x288c3a082d50e82 0xb54076834e92a7 0x1da437485510e56) (w 0x28b23b4ca350e82 0x1d7c4a9876f0bfa 0x1bac4b38a4d06e2 0x1ba43b4811d022e))) (q (q (w 0xab209ec13d0e82 0xaaa06dc1b901b6 0x198c2ca46e985a6 0x6e4432475f912a) (w 0x1044252476985a6 0x288e128851c92a7 0x28ae0dc828d0551 0xc8428b82790a69)) (q (w 0x9e41024a2d8af6 0xdc0e14a3383b6 0x2936250822f146b 0x20642b9853f0946) (w 0x1ffa52bc58509e6 0x3cc1564a5b8932 0x118a52ec28b05ae 0x1952231c21f0642)))) (q (q (q (w 0x1a7c00780150032 0x132c26e87a48d3f 0x298608582b694bf 0xbd410f4a638fa6) (w 0x33c23086ba94cb 0x6cc13e820094cf 0x11bc20d4a6980e6 0x1bfc0cd834e94d7)) (q (w 0x29be2aa86dc94db 0x1834538c7eb0b29 0x31c07c8a6c94e7 0x29b616b8137026a) (w 0x190c245838d0831 0x29d62de85c70fa2 0x29b6237806914da 0x4c41e285b901ad))) (q (q (w 0x22542e386390cc6 0x111c225862f0fa2 0x1400189e50836 0x284c23786fd0dca) (w 0xb22001c2990e16 0x142419886f903be 0x122c31c87eb0b02 0x282436c870307c2)) (q (w 0x11bc16b828b14da 0xc644e586a8800b 0x1604332861506ae 0x3e447a88fd0662) (w 0x66c002870b0006 0x11bc16b828b0dfe 0x164c681308007 0x1bc421580030dd9)))))) (q (q (q (q (q (w 0xde43e740038862 0x11d424440d780d2 0xc21a86868337 0x16e607a876c8007) (w 0x1c1a354c12b103d 0x153c37a46e58a9a 0x16e430546fd8ed2 0xb340ee80e30dff)) (q (w 0x80a3b6c2d30516 0x1b023e7c1b70056 0x4ac09286ed1222 0xb4c16387cf0c16) (w 0x1bfa163c0bb01f2 0x2ec16382c9009e 0xb1e169828b0eda 0x1bf2305c1051221))) (q (q (w 0xb1e0018707058e 0x1b62360c1e31151 0x1c1c16386fd89c6 0x11bc2be40038006) (w 0x1bfe27989fc858f 0x1bd437c876d8372 0x137438184d70996 0x10c438346fd8dfa)) (q (w 0x42c15c481f8dfa 0x244621586ec9153 0xbb24c6c1bd11ed 0x1bf438342ed83de) (w 0x21bc23789108dfb 0x1bc400186e1033a 0xc370833b103e 0x21b42bf46fd8dfa)))) (q (q (q (w 0xdd4492481f8676 0x6760ce88a890db 0x15f42848a1d0df1 0x181444a8a6a9153) (w 0x1a1c0cec10b033a 0x1bb421886f1086a 0x1b9400186e10856 0x1232001c6fd0e16)) (q (w 0x76c4d046e587c6 0x1bf607c84268ddb 0x12e4492c3d11211 0x284e0018a6e9343) (w 0x29b61df82370a01 0x13cc537c40d1405 0x1c0c37c8a7794ae 0x136c27084cf0dea))) (q (q (w 0x1b8416d86d90006 0x157421a8687033a 0x10c43788a130e16 0x1a1e2a08414833b) (w 0x1b6600185570db9 0x1c0c36c88a90de9 0x1c2c0ce846f0b0a 0x1fac21886f11426)) (q (w 0x1c0c1f0848b0c72 0x1c2c0ce846f0b0a 0x67621886f11426 0x42c2d3c5a714d5) (w 0x1b8613b86508db3 0x1132378c33f06ad 0xa4445746f5875a 0x1c0e2a887068df3))))) (q (q (q (q (w 0x244400186dd033a 0x14f41e5851e833b 0xfbc29e43cb8a6a 0x141c469470789f2) (w 0x1b740ce87028e17 0x4f434840038006 0x67616b8916827b 0x36a348c2d30ee9)) (q (w 0xe8c0ab40db85be 0xe8e1cd899c82af 0x1f603e800900fd 0x5ba03fc28f01b5) (w 0x24fa06dc3b9077a 0x28ba1dec003019a 0x15dc2bd895d0a82 0x1b76079832708c2))) (q (q (w 0x1052381c0191345 0x25742bd85410c12 0x118407983271052 0x1dd627189ea8c13) (w 0x15ec414ca6d02e5 0x22be16d855c9153 0x234e27d82810a79 0xaaa488c3bb0af5)) (q (w 0x285248bc927081e 0x1f8409847df8fbe 0x9d43b385f2927f 0xbc415a45f38006) (w 0x13ec192857a85e3 0x267607f841a8ecf 0x268e03781dd0405 0x26f24f5c3790839)))) (q (q (q (w 0x11bc36549bd81ea 0x135c3cd4a1388ea 0x11e420d4a2f89ba 0x116c2bc410f821e) (w 0xfbc22c849694db 0x1fde3fb850888b3 0xd52374c28b0dd1 0x29924ddc33b1376)) (q (w 0x5ac0b682590466 0x15f2119c1851026 0x151420a425988ee 0x204e08281348a8b) (w 0x299624583ad0911 0x164a452c0031149 0xc2cb45938006 0x168e00185a28b2f))) (q (q (w 0x16822cec0030b39 0xc2f545a18006 0x17b600185ec8bd7 0x167a2f3c0030bcd) (w 0xc2f1459f8006 0x44e00181128bc7 0x20724b0c00312c1 0xc4bd481d8006)) (q (w 0x82e001820a92f7 0x1a4adc00312b5 0xc05a40078006 0x24a60018928816b) (w 0x28320e8c00303a1 0x10b43c140038006 0x10d434a4a0d8d46 0x28365068a798856))))))))) (q (q (q (q (q (q (q (q (w 0x1a8253dc7e7038d 0x16144574a7d886a 0x26a619f89a894ff 0x74a540ca650731) (w 0x18c2541c5a10bb6 0x18c637a85e98bd2 0x12e237ac7d90599 0x1992542c49903be)) (q (w 0xcfc4d489839306 0x8c411485369353 0x3c00a8656950f 0x25ea544c78d0032) (w 0x2a2e1ab835d0666 0x7fa488c3b91221 0x15ca546c205005a 0x8d40b94a8f8a86))) (q (q (w 0x68446d4237846e 0x23f2548c4bd11b7 0x41449f4a9385aa 0x83410b832a952b) (w 0x2a6616988d6952f 0x2a6e0f083850975 0xb3c16581d7112d 0xb4c2dc489785b6)) (q (w 0x13a427785748b73 0x2a7e0258908953b 0x12da204c4090a95 0x13ac029c4b900a6) (w 0xe144e94aa189da 0x2a8e1ba84bc93a7 0x1ae63da8a310d71 0x28d62518a350941)))) (q (q (q (w 0x2a9627684e90426 0x1e342c583f50a65 0x13b427484eb13f2 0x1ec42718720954f) (w 0x84c1428287154e 0x1d7c20f42138432 0xa1e2378878850b 0x128a3afcaa50f31)) (q (w 0x87410c8799100e 0x1ce410ec4ed09d2 0x84c403c5510a9e 0x13ac4fc87b10427) (w 0x242243cc4ed0f1a 0x1ec455084b7085e 0x13b41d284eb0426 0xde4507421390f2))) (q (q (w 0xc4418986b8874b 0x10be27484ef060e 0x1ec235cc28b0591 0x17b243cc8070862) (w 0x197a507c309061e 0x3e439c841f085e 0x98416482cf0516 0xd6c4f4860c885f)) (q (w 0x1d3c16d842f0662 0x1dfc2378379050e 0x98443c878d0856 0x201c3d882130f46) (w 0x197e2aa87b4885f 0x1e8a3ccc5570f31 0x1c841098807899e 0x2a962ab873890f3))))) (q (q (q (q (w 0x21e23bfc42b0efd 0xc5c40e442f885e 0x4143e64aa7861a 0x13a40fa84a29553) (w 0x1e8a555c42f09da 0x17f2556c2130996 0x13bc0f6828b0812 0x7d410984ed0432)) (q (w 0x7d62178aad0f62 0x1d3c0e482611019 0x7d621781f503ba 0x7d439c8aab0f31) (w 0x16a455241f590f2 0x84e2d482db0ebe 0x102625c8aa103d1 0x7d429a88a30f59))) (q (q (w 0x1e32217c4e909d6 0x184c400842f08ae 0x110454e830706ae 0xcec27784e90ae6) (w 0x10be3da82130e9e 0x13b410c84eb0811 0x10264058a608433 0x10bc17085550e71)) (q (w 0x86426487a2885f 0x1eb4109842f0e42 0x13a427581f50a6a 0x42c45982c683eb) (w 0x7d42ae421388de 0x86607682aa83eb 0x10be23783e10fed 0x13b427589f90f46)))) (q (q (q (w 0x161c3c685850f5a 0x197c0fac77f03ea 0x7d44e144c98e72 0x1e344fc880683eb) (w 0x1c8427684eb0862 0x7d626481f5043a 0x11bc31484b110dd 0x12c6085833b0426)) (q (w 0xd72264c9b306b9 0x1d0c40444e99322 0xcec276c10b09d7 0xde4431850889df) (w 0x13602683888c53 0x1c82210c46f0841 0x14342be421d843a 0x47c1c3465f88e6))) (q (q (w 0x17c21c3c3fd0526 0x9d4030805b0b2e 0x1c8619a857e8be3 0x1d0e07f81090b45) (w 0x1ce40fa85510f61 0x1d3e02889088e73 0x17623afc8011135 0x17aa3bfc1d30bc6)) (q (w 0x26b43c6c33d066a 0x138c26b821c8f33 0x7d639c81f50f62 0xa7210ec3110539) (w 0x20e20d6c30f035a 0x12ea073c0e705aa 0xc3c14e473983ce 0x25402a41a98352)))))) (q (q (q (q (q (w 0x68c0d082c88f47 0x20e041815c8f5b 0xd5a3d8c53f0941 0x1fbc50147b582b6) (w 0x87a3f7c7330e6a 0x7d4335421f83ea 0x93e0fa824e8cd7 0xc8a190c1f50641)) (q (w 0x7d42ff432383ea 0x1fde0fa88768bff 0x21ca403c1f51061 0x7d41a7480b83ea) (w 0x3e0fa800e869f 0x52406c1f51055 0x7d400c401583ea 0x20ae0fa899a8033))) (q (q (w 0x272a418c1f51349 0x7d4516483983ea 0x118e0fa846290c7 0x1c0a119c1f50465) (w 0x7d444b470383ea 0x21de0fa8a9090e7 0x17aa0fac1f511b5 0x643204879866e)) (q (w 0x145c12f4897801e 0x192212fc1e304f6 0x22ce0078019002a 0x27b246dc3750839) (w 0x13dc251499b8372 0x67c15649a5836a 0x13dc25449b38346 0x6431149c3836a)))) (q (q (q (w 0x21401c49cb801e 0xc2418785ea8073 0x28b618c86aa93db 0x199a530c4f30951) (w 0x19a2333c18b0322 0x199e33386a7032a 0x2a2334c1b91489 0x47441346a7812e)) (q (w 0x9e413f821e904f 0x21c0a4821e9523 0x2a76190817302da 0x87a54cc1b91531) (w 0x1c3a1a3c349068e 0x39e38886ab01ce 0x15ea11bc2370af1 0x51c119422f845e))) (q (q (w 0x19e403f801a8467 0x6e037807700ea 0x272a550c29306c1 0x5444b49cb802a) (w 0x2a961458360912f 0x22de19088b7043d 0x2aae1b085470ffd 0x8ca122c24503a5)) (q (w 0x49432b4233822a 0x5c1194aad823e 0x2abe1a4883a8467 0x2a12558c1e10405) (w 0x12f2559ca5b1126 0xfa424b4ab58a52 0x232c10f4ab78b12 0xc8411b48cb868e))))) (q (q (q (q (w 0x151c1688349068e 0xd2450f42378a7e 0x287e3ff84b91126 0x1bee0d183610df5) (w 0x1ec64f084f30f61 0x2ae6092811f0ee1 0x12e24d0c9a10975 0x4242d04abb9126)) (q (w 0x1f9619887e4957b 0x9fc55fca9f0409 0x96c44983d1043e 0x151c16787d90ffe) (w 0x1cd2560c2cd0522 0x1426284857d143a 0x12e250ec1b511ed 0xfc43734ac38a2e))) (q (q (w 0x11f43734ac587d6 0x2b2623e8ab6958f 0x27824a0c06d1281 0x13fc10f4acb8b12) (w 0x22fc47b821e959b 0x81c125880b1456 0x4543204a2b8406 0x6e44208a2a822b)) (q (w 0x76c13b81fe9083 0x2b3e19e85809457 0xac414681b1043d 0x2b4e1918ad18556) (w 0x2b5632b803b0b41 0x28524a0c27d1281 0x240e34ad786ea 0x2b6e45e89a095b3)))) (q (q (q (w 0x1e9a56ec14b0dcd 0x23b409a4adf897a 0x2b86032827311db 0x2b5a571c26706b5) (w 0x42c3eb4ad78fa2 0xe961d285bc8faf 0x28f403a806f06d1 0x2b960dc807f1082)) (q (w 0x2b9e10f81f51585 0x2afa396c72d13d5 0xa443ec83d11522 0x27ae0ef83611556) (w 0x4ca555c06f0c65 0x77c560413380b6 0x2bae0ef89a095d3 0x452439c34710e5))) (q (q (w 0x21fc1b241158232 0x2bbe1f486e695db 0x2bc6032827309d1 0xd5a579c34905a1) (w 0x52c0b549919322 0x2bd644987fe8297 0xf9c402827306b5 0x2bde2d0878c87cf)) (q (w 0x12fa57cc26d06b9 0xccc43c4afb9212 0x2b2c29f8a3c90f3 0x2bfe23c8a9495fb) (w 0x151c1488ac3043d 0x1c0a580c34705a2 0x1ec42af83e907de 0x1c0e5658afd0eb2))))))) (q (q (q (q (q (q (w 0x20aa574c2db15d1 0x4c2581c6ed0642 0xc842bb4b05820a 0x2c260c680a8960f) (w 0x2c2e0cf8a3d0e09 0x1a7a4ccc99913f1 0x223234fc21f0a36 0x223628d83d507ae)) (q (w 0x1fb2492c9251381 0xa72586c3750392 0x9742414b0f860e 0x1e7426987b68907) (w 0x13e02784ba9623 0x1b6c26c8a3d0ded 0x1aea589c19f034a 0x12ea58ac6ab09be))) (q (q (w 0x41436a4abb9576 0x87c24184ba962f 0xaf614882bd0fb2 0x1c12241c5010af1) (w 0x137e26f81ef1626 0x14f22fbc5f70539 0xea410f4b1389f2 0x15844fc85170a2a)) (q (w 0x13e427d853f0abe 0x2c6e27d821e9633 0x14fc2b0897d0af6 0x9ec3284b1d8aee) (w 0x2c0409289088ca3 0x63c0f18ac9097a 0x92c29a4b1f8642 0x1be637c821e9643)))) (q (q (q (w 0x70a590c2571641 0x8a42514b238012 0xde442e4a35946a 0x141c0e484bc90bb) (w 0x21d42c1837510a6 0x87a592c7d10fd6 0x2c9e29f856112fa 0xc841948517163d)) (q (w 0x2ca61a38186963f 0x8724ccc53f1331 0xd1c335421d8b56 0xd1c2a382bc9657) (w 0x16844f642bd9656 0x8ec40e41cb8396 0x2b32597c3c3165b 0xd1c37c4acd8ac2))) (q (q (w 0x1e3237cc57909fe 0x16409a4b318c3e 0x2cd603489b89667 0x15ea59bc3b50ec1) (w 0x2b361908577159a 0x2cd259bcb370ae5 0x78c5794b3987c2 0x13a603484e895e7)) (q (w 0x12e425b81e71211 0x8bc47b4b3b8a3a 0x99c4f6422f89fe 0x2cfe53185bc967b) (w 0x204a5a0c45b1599 0xd723f0c1050fc2 0x3944744813900a 0x23a6035877081cb))))) (q (q (q (q (w 0x16e22dbc0330b6d 0xb6441345b98516 0x2a961698aa4904f 0x268a08ac11b0229) (w 0x162438349a385b2 0x2c2e0d28b0a8e0f 0x2b4a3f7c5670fdd 0xb7c5724ad39366)) (q (w 0x2b464db8ad095cb 0xd3a127c9b3049d 0xc9c41049b39366 0x286400489d49043) (w 0x15e42a48415093e 0xac423082ab0a86 0x18224eac32701e6 0x6344a046098dba))) (q (q (w 0x36606c82328dbb 0x1be2119c1051441 0x69411b46f98642 0x13cc52088b8846f) (w 0x1f5e19d87d69173 0x1a6c4a0c42f0d41 0x288626787a49433 0x1fd42454b4389c2)) (q (w 0x15ec2b08b1a8feb 0x87a58dc3210aee 0x1be429f8561143a 0x2d1e0dc8a3c968b) (w 0x287a5a4c065026d 0x150c1684a1f83be 0x2b1e23d8ac69697 0x61c0c2809f15b9)))) (q (q (q (w 0x2d2c53684fd158e 0x63c5a281d70692 0xc1c18886bd08b6 0xf443a7409f8e12) (w 0x6165428a5b13d6 0x202a3a7c9570e49 0x236446549579526 0x73c42b48cb868e)) (q (w 0x1fce3f9848a91b3 0x125a4f5c97b03e5 0x142c47f4add87d6 0x63c56384968a17) (w 0x2d364058ad0968b 0x1b3a5a7c51b1211 0x1c6a26cc6c509b2 0x27da5a8c4e309ae))) (q (q (w 0x137c36d49f789c6 0x2d4e2a382ca89bf 0x293624c8a4d13f9 0x160a0a9c153087d) (w 0x151c28382d10662 0xdd407c84bb097a 0x1f443f588750836 0xb640c24b5588de)) (q (w 0x13cc22d8862830b 0x116e2c485211616 0x87a123c2471505 0x1e5249cc80b1272) (w 0x21da5abc4d70996 0x85c28b8a33153e 0x28ce26b86f690ef 0x5400c800f06d1)))))) (q (q (q (q (q (w 0x2d6e29f857696b3 0x1e725aec25b1565 0x136c3994b5f8aae 0xe441c987fc96c3) (w 0x29d409b439188de 0x1c3a1c8c46f0722 0x20cc58747fd80d2 0x1e742df8b1d0356)) (q (w 0x10c43a784570e4a 0x29d62ab87868e9f 0x10c4398474f8e9e 0x1d3c5b1c73d161f) (w 0x16142c487908e9f 0x1b7a3a7c3910e9e 0x1d3e3a786f70aae 0x1d3c5b2c85b0d19))) (q (q (w 0x1d4c1738a088e9f 0x142c2f5474f8e9e 0x3fc49f450b8f1a 0xc24187850a96cf) (w 0xb161fe82c48a17 0x142a3e5c7cb0261 0x2ce43cd450b967a 0xd5a59cc46f0aae)) (q (w 0x1842d0850b0f1a 0x4c409b81ad0212 0x190c30a85c70b56 0x105c0b18b670916) (w 0x1c8c1f0871f0e26 0x1e3a0d6cb390e36 0x1e1a59cc7b70862 0x155c5b4c79d0862)))) (q (q (q (w 0x2db6218871896d7 0x11bc59a4b6f8e4a 0x6b439d870f07c2 0x6b45b18b6b035b) (w 0x2cc20d6cb650e9e 0x2cd42c18a6507ba 0x16f43f5846f04b2 0x1a409b85c70c86)) (q (w 0x16fc41981a904b3 0x1dac3d58069026e 0x29dc2708a0b0a0e 0x29dc2708b388e9f) (w 0x2cd23a7c1ad0e9e 0x28d423782590e16 0x1dbc3d7849909e6 0x1c2e27087b684b3))) (q (q (w 0x16fc41981a904b2 0xd7a12cc069026e 0x2722598c4f3149a 0x3c420a88b70a92) (w 0x1c245958ab906e2 0x115c598870a96c7 0x6b43a782590f22 0x105c0b187f484b3)) (q (w 0x113c22e89ca8e9f 0x1c8c1f0874e8feb 0x2dbc4fc8a770a0e 0x6b424c82590e4a) (w 0x29dc270873a84b3 0x6b412c873d0e1e 0x1a2c53b886a84b3 0x6b60d682590d46))))) (q (q (q (q (w 0x122c12cc7c30261 0x2d9623881050e9f 0x1ca25b7c5170a75 0x155c3124b718aa2) (w 0x68c0d082cc96e7 0x27cc27181ac96eb 0x154434641ad835a 0xd5c59e835a96ef)) (q (w 0x27ca5bcc78d167b 0x2dd459549f389c6 0x214078817296eb 0x11f404c818696f7) (w 0x61c1e480ae96fb 0x1bec5604b7f8132 0x1bee0ef84ab05b6 0x2e0657580510ffd))) (q (q (w 0x7fc5468231038d 0x2e0c13089009707 0x12642bc82c90662 0x3e45c0853f0a8e) (w 0x77c20b82db0df6 0x141c3168418970b 0x1e7452d8a8506ea 0x2792316c46f115e)) (q (w 0x3e42208b8788de 0x2e1620b86fb170a 0x41436a8b010b21 0x1d5c38481df01f2) (w 0x126452d8a1d06ea 0x155c3168b850f3a 0x288c100462d835a 0x2a1451e83d1153e)))) (q (q (q (w 0x155c3ce849914b6 0x69c0ef8417115e 0x93410f4757853a 0x69416482f5049b) (w 0x7fc5c0822b0a8e 0x2e160ef82db0df6 0x2e142ab89fd0f39 0xa740d387570ade)) (q (w 0x6b420b862d060e 0x105c46886fa8c5b 0x18b42fd85c5086e 0x2e0a316c1ad082e) (w 0x1acc1ad8a3104c2 0x142e283110c26 0x29a41a347578262 0x1d5a5c4c6f3155a))) (q (q (w 0x1fc43f381c7170a 0xcc457086771712 0x14fc2a384990592 0x2ce45608b8101f2) (w 0x1e443798a7f05b6 0x6b40ef84170c5a 0xf84237874e8c5b 0xb6c39d8ac101f2)) (q (w 0x1cf436f873114fe 0x6b40ef84170c5a 0x1d3e23787f28c5b 0x20ac2068a610cb9) (w 0x142c57c47578dc6 0x18430a85a116f2 0xf8424589b90c86 0x168c0d787488a17)))))))) (q (q (q (q (q (q (q (w 0xf7422083990eb2 0x122c244831b07b6 0x1d34394874114ca 0x1842f941af8d5e) (w 0x4dc4a78223066a 0x1fac1ae83571692 0x190c31c86150b8e 0x142c3a881ef035e)) (q (w 0x6be3a087290e9a 0xc6c03083dd0005 0x200409b8a650916 0x17d42fd87d10b8a) (w 0xc8435781af053a 0x142c3a88757060e 0x1b8c394874108de 0x7dc08480ff0e9a))) (q (q (w 0x1d5e2ae81db02aa 0xa0c29e8b190aed 0x122433883db0882 0x1aba3acc9dd0916) (w 0x80423081a7043a 0x19c402b85770506 0x1fac5a481371332 0x1d6432186390b8e)) (q (w 0x218c279865c843b 0x1b8c14e81af08c2 0x1ca43a6850b0ea2 0xe3c20c41af8e82) (w 0x171440081370916 0x6bc2fa85fb0fa2 0x142c3a8821d060e 0x3fc084875708de)))) (q (q (q (w 0x6be3a687290e82 0x16f410ec7d114d5 0x142a0d7c1af0262 0x1d443a687410212) (w 0x11bc49f846f16ce 0x1ca43a381af0b0a 0x6be0d6862d0ea6 0x265a285c587115d)) (q (w 0x21242b9870707d2 0x2c74580823504fe 0x18b6285870903be 0x12e43ff8af31125) (w 0x77c2bb8b5b0a86 0x220c5638a1e8cbb 0x155c0d38b690932 0x1b5407c8485053a))) (q (q (w 0x2bda338c50b020a 0xd741ab806104da 0x20cc2e2860f026e 0xfc43b047578bf6) (w 0x287c24b853f0932 0x1d5c33843f18326 0x42407f876f0f5e 0x1edc578867f0326)) (q (w 0x19c628581050daa 0x115c316865d060e 0x41436a80f90e7a 0x1c0c5af462d8a16) (w 0x1c2420b8b1d163e 0x1d5e285873d08ae 0x19fc1f88467127d 0x115c32e830715e2))))) (q (q (q (q (w 0x1e721f8c50b0f6e 0x2bac24c865d89a6 0x1edc1f88759824a 0x18b428584170eae) (w 0xfc62858aff0daa 0x2baa316ca730de1 0x77c00480f1046e 0x1cf404f865c846f)) (q (w 0x2cea04fc50b0f6e 0x2df424885470dc2 0x1b41a388cb05a2 0x12cc11b87710dba) (w 0x162422b870903be 0x27c33842378326 0x142c39e858901f2 0x126441487c08923))) (q (q (w 0x63c57580f10a7e 0x27c35e81251572 0x115c285873d0622 0xb442a38a1e813f) (w 0x1449f833108ce 0x2bc433f819303be 0x1628585890f6e 0x1b8428e89090979)) (q (w 0x15e428084930736 0x29a4039853f0932 0x140928ab915d6 0x27c578867f0326) (w 0x115c0ef84170922 0x1628585890f6e 0x8dc54b8ab316bd 0x1edc578867f082e)))) (q (q (q (w 0x14183873d0b12 0x1edc20b87590a16 0x1a1a002c50b0b12 0x20a40b985790066) (w 0xce22b818f01e2 0xfc40028aff0da9 0x10c43a940058a16 0x160d681af000a)) (q (w 0x1cc204fc26d0f19 0x19d20d7c5510722 0x1211bc4990376 0x2bd425c41af835e) (w 0xda41b287fe8723 0x69410a839087e3 0x6cc52c439183be 0x47c1f882c1068e))) (q (q (w 0x2d745424491824a 0x2d241fa866e8967 0x1b7c0ef8b011092 0x1052280c8d10b12) (w 0x17fc0c083bb02ce 0x1f6454787ff04ba 0xd1c57985470a92 0x77c0c783290642)) (q (w 0x137439d416788ae 0x17fa280c5010bff 0x1f4420e80f91602 0x28741ba85010b7a) (w 0x77c447849914b6 0x296a20ec5510dbe 0x16f439987d111b6 0x1b1c0828b050a9e)))))) (q (q (q (q (q (w 0x6b40028551083a 0xc542f541af835e 0x27c1ae441d8616 0x8244f6409f86ae) (w 0x168404fcb79013e 0x140d78b708a03 0x1d3a0d7cb77000b 0x1a5c07c85eb87c2)) (q (w 0x29fc28586a10df6 0x1434781af0d46 0x1f5c002c417035a 0x6be07087c8835b) (w 0xd72285c10b13fd 0x88e187829d0446 0x1a8a285c46f0a15 0x6b4338c68d0aa2))) (q (q (w 0xd4e1a987ec8dbb 0x198442f85570d32 0x199430388530392 0x1b7421886970b36) (w 0x1600281ad0d1a 0x1aba0d6c461160d 0x6840ef81db1636 0x80454f84bc8dbb)) (q (w 0x125c55b85310a52 0x4c54887068a53 0x105428a89091062 0x15842af84b90976) (w 0x14c622b853f0a82 0x2adc2948ad91211 0x2422294c497156a 0x2a5c55946e1802a)))) (q (q (q (w 0x2ae40b347578d5e 0x1d4c36a8709046e 0x2bac0288a1e82cf 0x59a3acc49914b6) (w 0xf4437041678aa2 0x7d41b684bb0972 0x15042b0855f082a 0x4944f146e18932)) (q (w 0x9e428b8b010a76 0x2c745818b1b0652 0x1e4229dc46103be 0x15443ce47618aa2) (w 0x1d5c37085768f93 0x1d5e22b8499045e 0x8bc37081670aed 0x1f243ab84570932))) (q (q (w 0x1406380cf0aae 0x115c3704167882e 0x59e30581668eaf 0x225a3e4c5510d79) (w 0x14a423d83a90a76 0x15dc194818f1592 0x115c298857309f2 0xc1c3168417122a)) (q (w 0x105c22b85310aee 0x59c36e87c908b6 0x1406780c708ae 0x11ee20b843682cf) (w 0x1f220b3c1670ec1 0x150c4e44529819e 0x22a424b8321166e 0x1d4c38486d5031e))))) (q (q (q (q (w 0x2d8a24bc45713e6 0x1b545a0818f041a 0x125c2a887530e12 0x119c22b80c70a52) (w 0x64c513449788f2 0x145c3ec89c88a53 0x1c2436a8b1b03c6 0x125c3e485510ea6)) (q (w 0xbbc00280cf08f2 0x2c5435e449788ae 0x27cc5af4531819e 0x5400c83628fe7) (w 0x20ae1b8836d0752 0x212622b818f16c5 0x212444bc7e10da9 0x1c945a08069041a))) (q (q (w 0x1fcc2a887530e12 0xd9c20a45318a62 0x5400788310032 0x78c58d47f38752) (w 0x151c0928afa9063 0x63c4e48b751592 0x212628b81e3041a 0x1c9458d8069112e)) (q (w 0x105c2a887530e12 0x125c29887c908ae 0x125e00280cf05de 0x32c06880590a01) (w 0x59c24b843680b3 0x121423d4167882e 0x14c60ef8b54892f 0x59a3e4c2791705)))) (q (q (q (w 0x2af409a4167892e 0x18342de8059013e 0x20c244bc0cb01a2 0x42428048318342) (w 0x1a1a454c0cb01a2 0x5cc0468a6d06e6 0xc8445b80331052 0x1d6432e4033831e)) (q (w 0x119c23c86d5031e 0x33c35e87b7082e 0x2d7c2478758811b 0x33c35e8417031e) (w 0x16c1bd87cc8cbb 0x1684539809e86f7 0x197436a810506f6 0x1ebc3b787b7011a))) (q (q (w 0x32c06885510ea6 0x2360b38591000a 0x1f640928b4f0975 0x78c4e489070a8e) (w 0x79c09280548cbb 0xd8c03e8383013a 0x105404580871056 0x15042af8173035e)) (q (w 0x1f637c8321116e 0x49420a837106c5 0x272448385490526 0x1974019407d80fa) (w 0xce247818f00fa 0x41423c89ff112d 0x31c20b80330daa 0x1c243b787af08ae))))))) (q (q (q (q (q (q (w 0x1edc39280cf0d7a 0x23417785510ea6 0xce00281670b22 0x59c01985890ec1) (w 0x1f624284368067 0x27fa019c4970065 0x16cc321408b88f2 0x17fc39e408d8146)) (q (w 0x1c0c447409d8066 0x1cf404e89f308ae 0xbbc42440a38066 0x28c04e8b1b0a76) (w 0x1ca436f841708ae 0x28e019860b0d8e 0xcc05184970e61 0x28e0848b328067))) (q (q (w 0x11ea0b3c10906f5 0xce019809d0b12 0x11842af83fb11c5 0x146c5518a14813b) (w 0x25c05680890dce 0x126450e88b704ee 0x63c230870916be 0x1b54233809d158a)) (q (w 0x199430288950b2a 0x19fc35e89a70c0e 0xcec3db810b15c2 0x63c54e81db0f22) (w 0x1edc570867f0f22 0x19942ca86d50676 0x118408589a70c0e 0x225420d87090d7a)))) (q (q (q (w 0x29ac08589a70c0a 0x15444d38605112a 0x7340e540ad8216 0x183414d805903e6) (w 0x180c3e989bb0bbe 0x1edc39289a704e2 0x31c05685510f5e 0x33c15987410216)) (q (w 0x1f2202cc0cb01a2 0x116c58d886303b6 0x42c53540ad8b12 0x7365778b448397) (w 0x1e440568b3116bd 0x269c30288950396 0x154438486bd08c2 0x16608580cf00b2))) (q (q (w 0x1cc422b87571595 0x287430288950396 0x105c44782b70932 0x17fc4f9833b0216) (w 0x31c17580590e7a 0xce01982b3000a 0x16635785310d65 0x1514164802f0921)) (q (w 0x2ab409289a10a8e 0x1bec16d81df0d9a 0x105c3a386f30b2a 0x1f4453587eb0862) (w 0x2b63af8612805f 0x1d1c3a888a908de 0x3e437d87410e9a 0x10c40638417005e))))) (q (q (q (q (w 0x2e0424c8b6a805f 0x10c42ac87470df6 0x29643f88a7a83e7 0x126402b82c90922) (w 0x1bec5c081350a8e 0x105c16d81df0722 0x226c3a8429b8066 0x1bec07c829a85d7)) (q (w 0x18e40f9846f05d6 0x1420b802f0b7a 0x11bc327402f8066 0x1184359805903e7) (w 0x2448540598882 0xafc2a283c706e6 0x9e456184f909e6 0x218c58185170537))) (q (q (w 0x1b7437186af1636 0x1640178585115e 0x1406780c70862 0x13843c7402f8066) (w 0x138438c40598862 0x10c402c8718857f 0x2daa02cc02f0066 0xcc2ac805914ee)) (q (w 0x2b44544059805e 0x2b623787130e46 0x2d544cc81e30df1 0x1aec53386d311ba) (w 0x11bc06784e10e0a 0x257c05681050fd6 0x2b610e846f0fd6 0x16f409a88e10915)))) (q (q (q (w 0x876056846f0c72 0x2a7410682bd15e5 0x1aec369867d031a 0x11041f183e10e0a) (w 0x3e408284890916 0x105c0568639043a 0x11bc24280cf018e 0x2b445a8750815b)) (q (w 0x1640178033000a 0x1aac26d86b4815b 0x26640d081e3035a 0x11bc06787eb16aa) (w 0x8ec3318950835b 0x165c58d88950c8e 0x1c4c36d86ab083e 0x1a41c7837b07ba))) (q (q (w 0x11bc06580d1019e 0x122c09a84410a42 0x87623784ab0912 0xaf641888d31601) (w 0x1b6c355866d0d8a 0x1b3c15e867885d7 0xbac26d86f70d6a 0xf6c07c810513ba)) (q (w 0x1224245821d0882 0x29dc0d685bd0c72 0x2b4504858505ce 0x33c019805908de) (w 0x2b52017c02f000a 0xc1c4f68b7b035e 0x8ec204818d0f16 0x2b8433b818d153a)))))) (q (q (q (q (q (w 0x1d0406580d1018e 0x1acc23086f30566 0x225408786cd019e 0x42c19d89a70c0a) (w 0x10c43c78005005e 0x148c14340598066 0x162056c46f0426 0x166017810b0b4e)) (q (w 0x218c58181db0535 0x16142308b1b0a2e 0x1bcc0d6c2e7021f 0x169c2188a090d66) (w 0x33c01980c700b2 0xbc08582b3000a 0x1bec270870e805f 0x1cc420b85eb01f2))) (q (q (w 0x18e405640598862 0x16439480ad8a16 0x2d8202cc4310e62 0x43c10ec70f14ee) (w 0x16439d80c70dbe 0x43e0178033000a 0xd741ab833512f5 0x1ca4457821c850f)) (q (w 0xcc02c873b0b0a 0xf744ad4059805e 0x122c2448a650636 0x42c285837b0c72) (w 0x43c35680cd00b2 0x11bc39587370ace 0x1401984310e62 0x6b4504402f805e)))) (q (q (q (w 0x16623b841a8067 0x4f42c985b501a9 0x63454e40d5803e 0x122c18d8958821f) (w 0xbc33841ad94ca 0x1bec07c874e843b 0x10c434b83e1082e 0xa6c435868a8537)) (q (w 0xa6e017821d0d42 0xcec23787d31649 0xf84237881b057b 0x1a3c35084310d2e) (w 0xa6e10e802f0536 0x1a3453f8a7710b5 0xbae10e829b005e 0x1a0c19d82bd14a9))) (q (q (w 0xa6c175868f0066 0x10c434b86890d1a 0xbc00280c7043a 0xf841388812800b) (w 0x87645584188067 0xa6e00284330ec1 0x2a82045c08b0c19 0x243a175c2d9022e)) (q (w 0xb442bb85730522 0xf5c02a42ef9696 0x160a1bdc383097e 0x10cc002421d843a) (w 0xa2214dc29b0e62 0x25405542898fce 0xe462f68976871f 0xa6e00284350535))))) (q (q (q (q (w 0x24fa22dc0cf1529 0x10f40c344bf819e 0x60604b8b7f0302 0x19fa0c3c7d30e29) (w 0x2dc0bb443d80ca 0x148e2fb8136816f 0x20aa29dc311019e 0x15ce4f087b10abe)) (q (w 0x1034415855f13c1 0x13cc5058a030a2a 0x165621a868a8b27 0xac42a189210ae9) (w 0x16d62a787868aeb 0x154439845df8f22 0x113c22e8a888bd7 0x2a44529821e8bef))) (q (q (w 0x13cc29f8561143a 0x180e0678b488bff 0x15ca1c5c38b07b1 0x2ec07b43d98bfe) (w 0x6ae0d5853a8c9f 0x206452b853f1481 0x14ee27989e11412 0x2c121d4c3a906cd)) (q (w 0x12f219cc339167e 0x4d40e485bd15ae 0x24e232ec10b11f6 0x11e455446718ece) (w 0x1b7614182048cfb 0x1bde106827b13bd 0x1232381c41d1515 0xd6a38ac3df0892)))) (q (q (q (w 0x1c0c19b826384c6 0x98e19e82628e07 0x1d3e2448331110d 0xa9e48d82a70829) (w 0x1c623abc1870c71 0x26dc36f475989c6 0xb5408d834e8ebf 0x9b443c476181da)) (q (w 0x1132136c35d06ae 0x1ac09f45e98bd2 0x11844148a3080d7 0x1d0e02f87428f17) (w 0xa7a3d8c05f1259 0x1fac1e2405f80be 0xc54134835c853f 0x15f42838536878b))) (q (q (w 0x1f262798499146a 0x9262be82490a25 0x20243e4829901cd 0x156424b45138e3a) (w 0x9ee13d8180892f 0xa2c15586eb12ad 0x1c3c40a882f0e22 0x15f63628551076e)) (q (w 0x272428b8a470e21 0x293415182a11016 0x13cc24c89fd060e 0x1bdc543821e8dd7) (w 0x20ac04c83ed0a2a 0x1bac2bc85610abe 0x12841b689fd0322 0x2caa375c4f30932)))))))))) (q (q (q (q (w 0xaf43888115105e 0x18e42a889f3131a 0x1bac33641158932 0x1224245844107c6) (w 0x12841b8857d022a 0x13cc26f87750932 0x39a2bec4e316a2 0x39e0ac83b70aa2)) (q (w 0xe3420c88610a25 0x1b1408a848b07b6 0x12ac0ac84df01ce 0x1dd424c84a106e2) (w 0x138c5a884f30afa 0x58a073c49713ee 0x39e20b80e709c6 0x2b8a08ac3450b05))) (q (q (w 0xcde136841d066e 0x9b21a2c54f0d9d 0x42c50d426d883a 0x34406585a28833) (w 0x144e2a78698892f 0x1d422bec0050d35 0xecc25046eb89ba 0xe3443a43b3876a)) (q (w 0x18e4330848b10be 0x1cd423782bd1012 0xe3626585510e52 0x1a6c572854f0f29) (w 0x8141f1801a8def 0xb7c31c81c90916 0x153c34c82bd10de 0x11bc19d894304c2)))) (w 0x39c37b876d01ce 0xdc4cb071a 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,56826646987983072070380302455355416580),(2,1139537711398584407),(3,19949194611137382822494212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,626470504374194032224074391576),(23,9335092931777203462169),(25,508960090515537961),(28,59243416400319521383055493),(38,126457663250575),(39,1040455772025315463),(41,130857387704455),(44,188022595969046),(47,1261037035473543173),(49,1261030437330010129),(53,55616491349509745386070151),(61,756695457309204614),(62,136353804386401),(63,1031423831812808851),(65,47193029724323313617874886896212115460),(69,176477454983190),(70,13023761630398553096200),(78,1139532766213562525),(79,1819630178902294581),(81,1261055727171215367),(86,508960090045734937),(90,19949194611138482535448580),(91,3468235600881009205267),(106,1033125766064871907334),(107,3800466176179530096665),(108,67103500276667713489936531),(109,7564052382712339865754),(114,66497856775238581711151237),(115,1139503072822435927),(135,626464157218677831915835392145),(137,212945636025492529259076435972),(138,1720435537103675423),(153,1261021641035644935),(158,548888),(165,66499000473372251483439244),(169,75566055071195379099197599),(170,1121523314164293729),(171,557135889458790364289495687303),(177,963862685744357416),(178,137454121574547),(179,51682885181447),(184,7564052382712138514580),(187,423368603623178265),(192,37222724788103240020365959704943403144),(194,596756922851208694032105750681),(195,227054990057503),(205,193520556802079),(206,1121500773102297223),(212,1387137825308483604),(213,3726481016211514793992),(214,119696643127111072944242717),(215,8117414157133750182035),(223,125356406186036),(225,810742502202318980),(226,1026915284316102788),(227,1026919682631049348),(229,1540284404713578521),(230,42540326499454122677642869551572164728),(232,421967749342159459622661945971799740268548),(233,10847144907794660253702),(234,10847144912193109417990),(244,819750800968704134),(245,1035923583082487942),(246,1035927981531652230),(249,226505905635415),(250,1040433780048076967),(252,62870046267194771252543621),(253,594278926303732231058777817224),(261,307041168527758110209454997532),(264,105015038812318),(265,495449291163623449),(268,846777897163571353),(270,945889561695021247652740915262),(271,102266259734690),(273,1441321209106374676),(279,9445872502354264948909),(281,436899747228540953),(283,127008962322565),(290,10847144917140509089798),(291,274853518764904977228000968708),(292,115465919294318281243607103),(294,860289795288826018),(295,6789226077373397647508),(300,194065480204308),(303,8892371075658985758865),(305,21475221545),(309,175925887344657),(310,122113314206249756458860573),(317,40047537162667575893057693577821429896),(322,423386198426509334),(323,1819630178432155689),(324,1080968925808935056),(331,837769598330101906),(333,1139537711398125655),(335,227072774250575),(339,5192923327529778987905855465693365),(351,123156577525856),(354,6567757048903082606739),(355,210014103674967),(369,1121498015665127448),(373,1040432130579177619),(374,1116994424628510761),(375,5192923322692636696759908521181334),(376,1396149423549374502),(380,1135011022027194523),(384,124258908332187),(385,436899746759016496),(397,193520556793885),(400,1139514621251829917),(401,851279847053607069),(406,175925887311889),(411,14906410425567597223965),(412,391843406231576596),(418,125354929758238),(419,860288145685758111),(422,12819284126),(423,6789226077373598974100),(424,9335178533710866424028),(425,12618613403836478136407),(431,9335137994716412084412),(432,8523224525002509721750),(433,887298196832829572),(434,896305396087570564),(435,950348591616016516),(436,124804368744580),(441,125358017388676),(445,69823804943402543954854023),(448,8191322758109539254407),(451,100615985537171),(452,126457663250566),(453,589328980125787105439928926342),(454,819754096348897367),(455,62870046294216368882516103),(456,277332120402588641210264829996),(460,15053020595190753755202),(462,923326993851793540),(464,932334193106534532),(465,5111763974927156791759565879345288),(466,154488296628246),(467,986377388634980484),(468,65894242622850078675615876),(473,125909249695949),(475,5838921759),(478,14942159953224739758086),(482,175924880678941),(485,9445818463007295275182),(487,66499000599473590939918484),(492,633901773933556344464889684130),(499,508960090515554321),(504,69822218352273219801628804),(514,138550679355445),(516,391847256468676633),(524,10330568524685056909337),(526,1819512527667970077),(528,12618009843414642122777),(535,62129319977047),(542,1116971880478351369),(553,9335169515514481582200),(556,77380144799411770892746909),(557,3468379728164115685401),(561,76473265944715673285705885),(573,136354475475031),(577,626473226597592430477972045996),(584,571986031110001813932322513032),(587,15089733919008555704326),(589,15436906723),(600,463924093772029977),(601,8855477612801408032937),(607,3468379728163981434902),(612,436900847075950640),(618,136354743590953),(620,1026913084621398046),(623,139099496538233),(628,270242368672964628),(629,51681207705622),(630,423386197889835033),(631,51682885427225),(640,792315781208054499549722492932),(641,1135039063399170220),(642,1135037413527748780),(644,945861454095721036509874995252),(645,1860039978256883737),(649,125354527105048),(654,131957436039342),(655,131407076245678),(657,2213847999418284015624),(658,15680241429891399680048),(660,76473450434700800018342033),(664,15238051037014668353623),(669,77380587629366377950445736),(674,124809335308436),(690,138555311210682),(697,9445872508951536042190),(698,42540427909027166961358010368744906900),(702,9334863232799689334808),(713,77380587629366378084737121),(714,136900472274968),(715,1769950938648330244),(716,76169374120719644240347284),(717,210013231177783),(718,1787965337157812228),(719,1751958533056086060),(720,1823994134176776196),(721,1842008532686258180),(722,7748447747163028619411),(723,53332152868886),(724,140754199961781),(725,3547445),(726,136905305161814),(727,3318029),(729,3547409),(730,125359358943328),(731,108313439338637),(732,100617462030469),(733,53332622934078),(736,3449113),(738,3514649),(739,3547417),(740,3318043),(741,3350811),(743,3416349),(745,3547421),(746,2547999),(747,3547423),(750,3350823),(751,136354744500320),(752,3547433),(753,1769972931565568044),(754,14499618272979467206722),(755,1783483730447679532),(756,307041169708493860410606764060),(757,123157382897760),(758,1842030525603495980),(760,18610530701354691351287750754771795977),(761,18610368442077862137924355328336510980),(763,1139533865859792992),(764,3449141),(766,1121496924677243028),(767,633901773933556344464017268898),(768,3449143),(769,1261037034668236817),(771,3547447),(772,140754468380829),(773,5838725145),(778,3547457),(779,3318109),(781,3449161),(783,14942340130748496445506),(784,247718872306884616),(785,756685010740740136),(786,1026900988382969956),(787,1134987379439861884),(788,62129319952471),(789,153934379556886),(790,5838962719),(792,2515281262251981717995589676318748),(793,1080944183911415920),(795,963850593599782998),(797,2892061),(799,1540287703248265241),(800,819735405523927094),(804,1035908187637710950),(806,495449291633590334),(807,6641530511650326749316),(808,72845455265533977341075592),(809,2629913),(810,684627416702812184),(811,1008886589873487968),(812,3416445),(813,1121499673590669445),(814,71939609054679745840750600),(815,210013633912911),(819,725163654659670032),(820,1040457421158785193),(821,8523251547150365327510),(824,77380587593326032837787810),(825,810728206269186100),(826,125909249327237),(830,391851652568784904),(835,138003474841748),(840,824258248953725061),(841,59546533321462762991394950),(847,4848067889464883355353859535077400),(851,53199193144132843315757192),(852,7932928714643804070023),(860,855785096552554662),(864,1071983720276615343),(868,711649014467035166),(876,53332152868889),(878,8892159398779313856648),(880,5132071145447509560596825059434644),(882,193520556802065),(883,1117012568181407864),(884,846777347407683732),(885,131953610137654),(886,1085494517078286505),(888,21475328031),(890,8781690611767021191318),(892,5132068668962635871980456785469597),(893,9187518997881305768086),(894,999917328870719511),(895,1139543212379906212),(896,9150409303414520447096),(897,14906410421715883859997),(899,1139543211977056432),(901,136355548954665),(906,193520556679197),(912,25636487227),(918,463918594536169494),(924,1040455772025577607),(928,1491011),(929,123615875086324775648419849),(935,105009870782556),(939,194069641224223),(940,123156577591392),(941,828761849185206425),(942,623994626029900987564490457236),(943,103366442377268),(944,824258248484053145),(946,1035926876180766772),(947,9445872508950931742893),(948,1031424932129874068),(950,9335137995816191828137),(952,1116972980930379896),(954,15436415097),(959,262474118076930293647676858374),(965,626473226597592412882832957588),(966,222108462866476),(972,32040113316021723254480940),(977,59847953106111429574983815),(982,104465954168995),(984,1261030437598470149),(986,1441203012210237461),(990,175925887426591),(991,188023401332823),(992,76473782579684608089497653),(993,2892057),(994,3579091739243838603272),(995,828761849185280148),(997,3468379737509561810964),(998,3468379737509561810952),(999,6789217063577542893701),(1000,3383639),(1001,3383607),(1002,423372451511189512),(1003,47832447000596),(1004,130857387319462),(1005,1261055728110739476),(1006,210014305050686),(1007,1265559328744988697),(1008,423386195809214472),(1009,423386195406536712),(1010,23019905118),(1011,12819210398),(1012,125356540370998),(1013,3383679),(1014,127008962560166),(1015,76471790025011701868167220),(1016,963857191877664901),(1017,8412706209390170570900),(1018,1139532215585407016),(1019,626453277144609765429198618758),(1020,833250051756556328),(1021,1139543212245663940),(1022,810740295393288201),(1023,1040455772025577641),(1024,3514721),(1025,2892097),(1026,176478126587984),(1027,105015844151461),(1028,25636356151),(1029,1139514621721690274),(1030,77380587498732848208527522),(1031,57429843203460139597349006),(1032,16913301625),(1034,756688860037414952),(1035,1116976830227611700),(1036,9445872508951536042172),(1038,262470492037476332793191841836),(1039,20871757879),(1040,1139511872942481555),(1041,103366442524819),(1042,3579091736498750930966),(1043,855784545856987271),(1045,125908712800453),(1046,436900846270660656),(1049,3416373),(1050,72845455256526777146785932),(1051,1071983718196240553),(1052,6789217068525882196125),(1053,7010591510958125162646),(1054,3137857),(1055,140754199945385),(1056,9335083926778918805640),(1057,9445872508952140095696),(1058,9335052421375286984858),(1059,8523224521153614774407),(1061,1135012122142802076),(1062,9150553435095270719608),(1063,125354527137816),(1064,138548666081304),(1065,20804198438),(1066,27649359932),(1067,4026982438),(1068,1017933926403367090),(1069,125354526547992),(1070,463924093772029993),(1071,3449175),(1072,3137879),(1074,828762948898160788),(1075,21475229727),(1076,227055460081734),(1077,131951596216344),(1078,968389378672681031),(1079,51681207705638),(1080,77682818994189793339285673),(1081,75262384554053699334561942),(1082,188022998622278),(1083,596756922297770343573958787241),(1084,1819512527802261548),(1085,6789194545579271790725),(1086,1139531116677685405),(1087,896317493198864519),(1088,21475287088),(1089,1139536614974398628),(1090,1139534964633067667),(1091,23690199102),(1092,53331683164191),(1093,6510215199),(1094,72241841050081336164081814),(1095,15302295673),(1096,1261038134985170951),(1097,131957435981998),(1098,3514711),(1100,6308683814),(1101,193521630584926),(1102,23689936956),(1103,436900847075967036),(1104,436900847076171846),(1105,193521630584924),(1106,33551491928950896100589612),(1107,188572754493532),(1110,8523251547150365376687),(1111,140754199961769),(1112,117659019386966),(1113,1035947774888738918),(1115,5131994375935777747448446611333268),(1116,633901773896662856317873365173),(1117,1080981565830127687),(1118,127008760733831),(1119,1022420481855627428),(1120,226506979418206),(1121,1022418282630906004),(1122,153941761531912),(1123,1585329197751713809),(1124,8523224525002509566087),(1125,4503148070054836992469201363058833),(1126,1017933926738911410),(1127,153933305774085),(1130,125356406153268),(1131,846777897297813668),(1132,56628875812905),(1134,16107995177),(1135,14610298737421724516418),(1138,210560637960240),(1139,1135011021691650204),(1140,74959046177398833338679416),(1141,1121499673590669476),(1142,279249566853939208),(1143,92368640614409),(1144,154487894016080),(1145,3579082725447514095624),(1146,1121500773102297238),(1147,1139536614974136484),(1148,8449437547608159715461),(1149,2287643984011888607240),(1150,828762948898250902),(1151,60479448268848),(1152,279249566853939220),(1153,153941762449433),(1154,1396163716931960863),(1156,117661570228358),(1158,66497856797758229383905413),(1160,1153060606586691772),(1161,153935184863237),(1163,633901773084767401552370876584),(1164,130857387729094),(1166,7047444454062500708488),(1167,846777897163571333),(1169,138553767673942),(1170,72241841135667322746634374),(1171,633901773084911518939671339176),(1172,14647012062339038109700),(1173,210013231210558),(1175,175929444237353),(1176,7932901679850289528979),(1177,968373436358566035),(1178,1396149973036507155),(1179,125358687854678),(1181,9150589481488032718968),(1182,53331683049503),(1183,423386195406536724),(1184,8855121759155304194072),(1186,68916889231285583149793437),(1187,1116978477884440637),(1188,9150553421901131186296),(1189,136354743689336),(1190,25635987503),(1191,210013029539887),(1193,125909249327253),(1194,1396146124343336982),(1198,77380587498732848476881044),(1200,7748142940296344128765738736795692),(1201,120960709066900),(1202,21475860539),(1203,108312969494662),(1204,120960708673605),(1205,9297974246605583335548),(1206,990910128676315293),(1207,7932955736241568268447),(1208,210013231112254),(1209,72845418376549429549342860),(1210,8892371093253319286929),(1212,194065480204296),(1213,1819512527466668073),(1214,1085494518957400239),(1215,981902380337037398),(1216,23690199095),(1217,25703202876),(1218,6308741180),(1219,51681207738397),(1220,136354743648297),(1221,15302582313),(1222,1139536614974202029),(1223,27716730935),(1224,279256163923689480),(1225,194071185047614),(1226,227053312335894),(1229,8449491592453157101716),(1230,1540282755445891091),(1231,75264044833085625088704680),(1232,1040455773099180166),(1233,824251651548455047),(1234,1085493419445690537),(1235,20804198422),(1236,6510051359),(1237,238048428613670),(1238,14942340134597927993410),(1239,14610298741271156064322),(1240,1085494518219399334),(1241,828762948898046100),(1242,1585335794821480477),(1244,3579091732646768836616),(1246,896315842521899142),(1247,18858360887),(1248,8523413684433464918150),(1249,1085493417432424617),(1250,60479649857628),(1251,66498484090639526938181777),(1252,8523224525002509770911),(1253,981897982156013608),(1254,15301525545),(1255,53198639737299335484866695),(1256,131957436063918),(1257,8523395679382683246727),(1258,139100570427549),(1259,1477290084553752584),(1260,10551960978765486694414),(1261,138555311210687),(1262,193520556818449),(1263,515044718053547161499015979150),(1264,9445872513900143747292),(1266,436900847076171798),(1267,463924094242095191),(1268,227056064118871),(1269,1000345016164209719624771862536),(1270,1819512527668027438),(1271,68915560935102388437680260),(1272,120960977502356),(1274,1085493419445756077),(1275,16107503737),(1276,1121527164602957921),(1277,1585320400987488287),(1278,129757876101284),(1279,227055460081686),(1280,55616491367525793297211525),(1281,129757876101316),(1282,6752265023136403062824),(1283,815243901531111464),(1284,139104932995256),(1285,1121527164602982497),(1286,8053768216),(1287,1842030525804879918),(1288,1035925232349929606),(1289,117658348167263),(1290,1540278906014588953),(1291,1126026915805282482),(1292,8855473066864273973272),(1294,1139536614974136489),(1296,131956831289385),(1297,131957436039345),(1298,21475328055),(1300,436900847075909663),(1301,8523224520603859189905),(1302,756690507694317608),(1303,16107995257),(1304,1139548160517439645),(1305,15302156409),(1307,34088887443478),(1308,175926021529617),(1309,25636487223),(1310,1139543212245663908),(1311,29058588694),(1313,153933305790481),(1314,127008962543780),(1316,170430141227033),(1317,1135039063399170237),(1319,887310293809905828),(1320,72845344589573134576918664),(1324,8523224525001905701000),(1325,1040457421293019305),(1326,1121496924677243037),(1327,16108011641),(1328,1139543212245418148),(1329,1860034479021023257),(1330,193520556818509),(1333,188022998622230),(1335,129757876101341),(1336,27716673567),(1338,125359358738485),(1340,16710811672),(1342,136905304703000),(1343,1139547611097129129),(1344,1010265461440143036158426333250),(1345,252559716987521837668862312452),(1346,1071983720276615337),(1348,1008926177124515936),(1350,828759099802173573),(1352,1085469776657326242),(1353,824258249356419222),(1356,1031427681043259561),(1357,1040455773166313607),(1359,117661570228361),(1362,1040432131384615062),(1363,309517049676330112222436499502),(1365,72541784865505680842326128),(1366,8264965591174996852832),(1367,6789226074075533926550),(1368,8523224517304988532871),(1372,9150409306713055330424),(1373,1080990919329956006),(1375,64685132304258521911074982),(1377,1085494518957334694),(1379,9150598493085333971064),(1381,9335178533710396661980),(1382,77380587539282836839481501),(1383,25636356143),(1384,6936804533563708219540),(1385,6789217066326523355284),(1389,1040455773099180169),(1390,77379554490089513927573649),(1391,9150657026134043983974),(1392,508940844431228945),(1394,9335137994713458876569),(1395,72846304045459243500118178),(1396,75264155630643656852258966),(1398,60150848751903525773131908),(1400,508939744919584785),(1406,9335137994716412084388),(1408,596756921153919078720158818454),(1410,1261055726500126740),(1412,53198602834803988945272968),(1413,139103590178928),(1414,127008961519655),(1415,136901278040116),(1416,136355549839480),(1417,9445872508950126633136),(1419,9150296695277598482455),(1421,77380587593326032367927453),(1424,1153054011597119655),(1425,810742502202318983),(1427,76473819441644813566705826),(1428,549700692145365843807275499662),(1430,433311053604868139712348897324),(1431,512560070679870683213390626860),(1434,3579091732647842619412),(1438,14906410425567597281333),(1441,16108011561),(1442,5192910944804508034723052925460600),(1443,9335137994716478873769),(1444,153933305774097),(1445,1130507972356915350),(1446,76471347307691621823561876),(1448,15302197369),(1449,1022421581367271574),(1451,15436906617),(1452,124809201172684),(1453,1153060608063275196),(1455,136354743648309),(1458,3579060207449779937300),(1459,423386195406520339),(1462,136900472733736),(1463,9445818460257039810735),(1465,1026900988382969909),(1472,8523413693229625057431),(1475,53332488675350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695527,get4 s2695527 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695527 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c3478ae50fd1 0x1d2200dc38d01ce 0x1b643a5854f0eda 0xe3407384cb0036) (w 0x1fc55588408037 0xaf626e86a105be 0x28bc52f82370db2 0xe3400d86eb01ce)) (q (w 0xe3626b86b48037 0x1bde338827916dd 0x1db458581850009 0x1f262658734830b) (w 0x1f22409c4cb0d35 0x75c0ff481b8aa2 0x2a6418f880b1522 0x2c2c40d82d30372))) (q (q (w 0x148400d80e716ae 0x28cc08e83f09037 0x16e4552843705d6 0x12142ac8417111e) (w 0x614073801b1036 0x39c20b85211036 0x16e652f81858036 0x209a40dc185145d)) (q (w 0x14455280050966 0x2a1452d83d11212 0x6c0c285b91036 0x16d400dc41701ce) (w 0x61600d85ea81cf 0x1072259c5a10839 0x10cc07345b5877a 0xef413645b98a26)))) (q (q (q (w 0xf6456545eb8262 0x16242908b0b08ae 0x165c1de88ce87b3 0x297a2cbc5d90bb6) (w 0x132c3c48b5707b2 0xa6a2ecc01b0eea 0x168214dc5d90036 0x15e240dc3bd119e)) (q (w 0x153c31248278776 0x86c10b86709053 0x2a7c1518200905f 0x145c1f484bd10ee) (w 0x7d433886f71522 0x1bde2c48767105e 0x1bdc28b8b5b0971 0xb4c35c46f78ce2))) (q (q (w 0x28cc37b46b983be 0xbc3b3882f03ea 0x16245a885b9025e 0x115c2ec8417145e) (w 0x127c15740e781ce 0x6c3ac45b98af2 0x1db426e878e8def 0x39c00d86f7030a)) (q (w 0x2c84561401b8bb2 0x27dc2c4849909e6 0xa6c07385d91016 0xd7c4fb41858036) (w 0x39c00d8457030a 0x944100418589be 0x87c45e87d906bf 0xcec20444df83ea))))) (q (q (q (q (w 0x1bac18382bd0813 0xa3426f83628def 0x1bdc2dc44df851e 0x115c20b87690dc2) (w 0x19a426f801b07b2 0x8dc50e829b0372 0x17640738499030a 0x128c2b5854a8b73)) (q (w 0x28740dc866909be 0x1f5c15e46e18932 0x1b8454c86eb018e 0x8dc1ec85b90816) (w 0x6c0c2829b0cd2 0x2c2a00dc5d901ce 0x6e073801b09ba 0x17ba073c4cf0e1d))) (q (q (w 0x16f20c2c2750b3e 0x10c45af427593d2 0xaf62ca87248537 0x6c1ecc4c30f39) (w 0x133c261871a8817 0x167e07c87e28b2b 0x1c742dcc4db0f29 0x23141a745958b2a)) (q (w 0x26e432180c70b8e 0x11bc3f1434f8916 0x6c4c487248bb3 0x1b863ab89fa8bdf) (w 0xd5a12fc25f021d 0x1d8436a46f7883a 0x1c2419d833f0ea6 0xf8c48e867e8eaf)))) (q (q (q (w 0x1d8626d86988eb3 0x1d843b3c0690bb1 0x42c26d87488ed3 0x1d863b487610faf) (w 0x1da62c280050b52 0x1da415e86d90e21 0x10d400285a90036 0x19c215ec5850b2a)) (q (w 0x197428a85170bee 0x1a5c3a380690676 0x16a415e86f30e32 0x16142ca8435000a) (w 0x10d400242bd8bde 0x1da64c0848a8bef 0x1f8e2ca85f70bdd 0x20be38d84d30e45))) (q (q (w 0xa2c48b83070065 0x11bc019483188de 0x1a43eb85d89083 0x10d441788410d42) (w 0x117420785748bb3 0x1b4a2bac927122e 0x202c03489c90fc2 0x20bc41887050d42)) (q (w 0x1764145843508de 0x17662ca8575060e 0xb5c3ebc761105d 0xaf43f184350bb2) (w 0x42c47645d98bde 0x3e404547e18676 0xd744e488fd0d9a 0xa2c2ba83071016)))))) (q (q (q (q (q (w 0x1a43f0874705ae 0x9c437980050d2e 0x176421a87190f1e 0x22e15e85950bde) (w 0x15d63c384db0e31 0x38c50387670ca9 0x78c40587f70cb6 0x6743d682c901f2)) (q (w 0x1416b828b0596 0x196e19d87108bb3 0x196a3d6c55b13a9 0x165419885d90ec2) (w 0x267413384b28bb3 0x18543e8835b06ae 0x16c03086430c72 0x58c1f0834f0916))) (q (q (w 0x1b6c39186ab0d16 0x105c46e871f0e26 0x1eb42ec87d705ae 0x15d421a8595000a) (w 0x10c42f7808b057a 0xb4c0ff408b8bde 0xd3e07a88f8857b 0x1eaa259c5151231)) (q (w 0x137438f87a10eda 0x164a2bac4e30996 0x10ac39745938b0a 0x1e4c2c587b88b2b) (w 0x17be14582cc8bb3 0x1454212887f1211 0x196e25c84bb059a 0x1bba1a5c25b0695)))) (q (q (q (w 0x1e410247618036 0x541c44079951a 0x48c1b1476d878e 0x7c09847ad8256) (w 0xcec51b401f826a 0x27642ea89048faf 0x4d4003803d0082 0xce42de80b7003e)) (q (w 0xf60858471030e 0x19d2020c5550f75 0xe620c3c1c11186 0x8f415a43398886) (w 0x1f862a686268bab 0x1bd23f1c3111351 0x8340f1866b04b6 0x1fde18989a88cd7))) (q (q (w 0x18e2142c4710509 0x2ec096447193d2 0x1efe23b87be905f 0x4dc07c80c7049d) (w 0xb6c52c424f826a 0x2a3413f83469063 0x268c03a83f09083 0xbac16c81df0406)) (q (w 0x33c1d281309093 0x14162828536874b 0x15c417a88070b1e 0x107c39782ab055a) (w 0x284c24486390fa2 0x156c16484410fce 0xb042ae45719416 0x284c3fe87cc8583))))) (q (q (q (q (w 0xb0416482d705c6 0x55406080f906ea 0xb06457811f0566 0xb043fec9cd0e2d) (w 0x3e41ba8571115e 0x55406083c70862 0xf445058373082a 0x144484839b0016)) (q (w 0x2e08f80c30176 0x3060d081a50975 0x1ca434686210d8d 0x55600d872e8187) (w 0xb0634484350e11 0x6940d080131341 0x6c2a6870c8ae3 0x6940cf84a28c43))) (q (q (w 0xb0631082c090c7 0x3400b842d0c6d 0x13cc25346218026 0x1882253c1a5033e) (w 0xe22160c6890582 0x10ac31b4621878e 0x21fe26e87708d13 0x5c00684c70c91)) (q (w 0x68425c488f8026 0x224c0604897834a 0x854290888f112e 0xab4079832e8183) (w 0x67c0d1820f0ebe 0x232a107c6df0436 0x15343b8421b8252 0x1d7e215887e865f)))) (q (q (q (w 0x1472300c601056d 0x21fe25d84b704ae 0x1dc4447c01b0fc1 0xda4290887e912f) (w 0x22a606083a106ca 0x1924218842f1511 0xe843af897f1152 0x225c06083a7073a)) (q (w 0xe841ce875f12fe 0x1a923afc0c1074e 0x209a44bc01b0a9a 0x18da1dcc53f0772) (w 0x9b2413c06f00ea 0x211a136c0fd1036 0x111c246484780da 0xdfc25948a987be))) (q (q (w 0x8a411883ca9157 0xf340544231841a 0x13d425043cb8162 0x11b41ee8824879b) (w 0x87c17f82d0916b 0x25f4149816503be 0x150c06241658246 0x16c0218134818b)) (q (w 0x13e02789c08a87 0x231622f8451001d 0x2fe05d80bf02d1 0x5ca06cc18b01b1) (w 0x20aa0b5c16b05f2 0xdc401c42f988fe 0x16dc1df84a89197 0x153439f408f811e))))))) (q (q (q (q (q (q (w 0x27120aac155077f 0x17dc39a45b788de 0x23464c7860c919f 0x15643fc84b10d19) (w 0x10bc46747f983de 0x234e39f8a090e76 0x233e39f80e7119d 0x17dc39487f90e69)) (q (w 0x1cfc46988cf05b6 0x25cc28f45f78b2a 0x233e1f98b128ff3 0x234e1f188f11691) (w 0x109433588930de9 0x236e00480f68cd7 0x6fc2fbc5f7161d 0x14242698732837f))) (q (q (w 0x13b2284c6390fd6 0x5240b444ed88de 0x238e472858091c3 0x239641584f51405) (w 0x193212cc2590919 0x11d41a180c30726 0x1b1c39481c90a0e 0x48409187ed096e)) (q (w 0x1f52061c499084a 0xb42090c3430206 0x25f414981650422 0x5d4090872903be) (w 0x31421f41218dbe 0x1034415847f02a2 0xefa062c3f90822 0x1b1c06282118fde)))) (q (q (q (w 0x8dc33988ab0242 0x1a3424c873b1536 0xe4c3b44121885a 0x30c26584d70242) (w 0x19cc4d281650e52 0x138c3878a9b046e 0x1f2424c84dd0e76 0x11d421686df11aa)) (q (w 0x135c10880c50d8e 0x19cc06188ab0996 0x138c3878a9b046e 0x1f2424c84dd0e76) (w 0x1cc2061c42d11aa 0x109a061c0c30852 0x16c2ce40c58252 0x8409b412180c2))) (q (q (w 0x122a010c05d0142 0x9242c0405d88ea 0x5960c6821a8143 0x84623983dd090d) (w 0x86e14981230599 0x236a124c4750b75 0x11440a543bf8022 0x10fe4d781ac8297)) (q (w 0x1cf20a8c1511261 0x258a061c42b0186 0x153c39e448786e2 0x160619d8a3889af) (w 0x28723e4c25b0a39 0xb9435247d58932 0x8ac12647ef8e4e 0x7f60fe822b85ea))))) (q (q (q (q (w 0x77c16987cf0bf9 0x33c358424d836e 0x235639787cf8d2a 0x141244bc8970d45) (w 0x1bb443b839b078e 0x27e42a3883904f2 0x1672282c2e10856 0x216243bc0fb0202)) (q (w 0xb0c2d244038806 0xb42161c28b0556 0x16960f186c104b6 0xf44360c1231211) (w 0x4425d84b905a2 0xa2c1fe854b05fe 0x38c16148598932 0x152c18082fb10b2))) (q (q (w 0xb0e145849907fa 0x8d442cc0e3055d 0x78c10f81bd0946 0xb0c00b828b0932) (w 0x128c27b87c891b7 0xb44166821f054a 0x5c14580bb0b4a 0x12e425d83d10586)) (q (w 0xaba152c49911b6 0x8d60de84a3046a 0x8d410f86c10b49 0x12ec25c83d1054a) (w 0x4400b82c311b6 0x1c1211ac28b0932 0xa960cf80c10dfe 0x1b5a161c32f0c4d)))) (q (q (q (w 0xa94386432f8c16 0x20ac1e68014854b 0xb4417f854b07f6 0xa2c25a890900a2) (w 0x12644be89f5043e 0xb0a168c5150ae2 0xd8a161c1e70382 0xb0a25ac4a50cea)) (q (w 0x12d427985270b52 0x8d416884bb03ce 0x259c25085710932 0xb4425d81e7096a) (w 0xb0e2b882350932 0x79c1b281c10969 0x8d424c84b9096e 0x1d7c31942d18ae2))) (q (q (w 0x1b0625a81c10c67 0x12ec02885a51125 0xa2c24c86c103ce 0xb0c1688571046a) (w 0x138c3b842c385a2 0x128425b85270b52 0x7044b3862306ca 0x8d425a86c10372)) (q (w 0xaf431142d18932 0x14ac2d4870909c6 0x1c1443184b90a4e 0x340cf81a10182) (w 0x67e24c823505a2 0xb0c0cf83850e71 0x304382419f8932 0xaf62a687b8846b)))))) (q (q (q (q (q (w 0xaf2161c27109d1 0x153439342bd8036 0x85c28e42d18036 0x13a609588c8896b) (w 0x1e12295c82b0941 0xa4440345a58aaa 0x1ec4051859c8c47 0x1ae08c806a8e0b)) (q (w 0x46615b82450571 0x8d2060c0c11615 0x6540724245894e 0x61e07a818681cb) (w 0x232a060c0c10bfd 0x139c1c842b981e2 0x129e1bb88b48723 0x18c2153c2a70af5))) (q (q (w 0xd042ea43ad875a 0x68e0d184de8683 0x1d2a26fc4cb0f51 0xc5c13544e78996) (w 0x1bb41698ad284d7 0x175626586b68af7 0x1c9a2ffc4dd0f71 0x11dc050463189c6)) (q (w 0x239a376c64b0732 0xe0c259470d841a 0x12ce24c83cd002a 0x1ce619d89831475) (w 0x179a3afc5530e91 0x269410f48078242 0x20ee5a9883b116b 0x22d62a382911169)))) (q (q (q (w 0x20ea465c3211461 0x1cb241dc2cb0522 0xc1c51b472d8676 0x239e16b89b291b7) (w 0x154440881b90e7d 0x196e0ef865a8e7f 0x16f42e38643053d 0x23c648489c091db)) (q (w 0x204247cc5ff0f75 0x1eec16f88f90eba 0x18c23aec631086a 0x23e621a87bb05be) (w 0x18c621a86310f75 0x10d43dd80ed0eb9 0xab40c381a28ebb 0x1cfc26f8499148a))) (q (q (w 0x18c4569820d1022 0x10d43dd80ed0eba 0x11bc4f441a391f2 0x1cfe30a8a388c63) (w 0x25b2035c19100d5 0x1a43e2475d88c2 0x4c43a181368f8b 0x23e62378ace8e87)) (q (w 0x1ccc2a985f709ad 0x92619f824889af 0x160633286150b01 0x23e2399c73f0c85) (w 0xa7a39fc263107a 0xa7e30686131002 0xc0e18c844b0605 0x226a2c0c5810b35))))) (q (q (q (q (w 0x10c4398846f0a12 0x940ea89ea8a13 0x1b643a1873f12ca 0x2ba2012c0010bba) (w 0x484012870f1702 0xe6430f88df0006 0x20044ce848b07ba 0x18542e385e110be)) (q (w 0x19843318443088e 0x141c16389c50cca 0x1b64237872913f2 0x1cac39b86df0e5e) (w 0x10c4398868d0bee 0x135a001c42b0956 0xe21a80030932 0x112c33983870d59))) (q (q (w 0xb341b885bb03ba 0x20ec45a89c30662 0x1cc436f8aaf10e6 0x75616d85f70862) (w 0x6ec337828310f5 0x47c412867307c6 0x11bc0ea80f9024a 0x75616d84310e62)) (q (w 0x75436381050509 0x1424394873b01ce 0x10d434687650962 0xc39a84310e62) (w 0x20d2001c595037e 0xf7424540e7810e 0x1cf40618154837f 0x41420f40038006)))) (q (q (q (w 0x55602481ec8187 0x132099c1070265 0x158c182404d87a6 0x7b62c4884283ab) (w 0xa142c54f0f05 0x38c4b543058aae 0x142624c89f489af 0x165645f89530561)) (q (w 0x55e1f58157015d 0x228a1e7c451079d 0xb543ad43eb913a 0x38431945f78516) (w 0x24a44d740e181e2 0xd0c23a84ea8cdf 0x284435346738206 0x11c167468d83d6))) (q (q (w 0x68c35246ad8092 0x1b7e53285e88d8f 0x1dda387c01b0ef5 0x6c3bc47298036) (w 0x101620280028e57 0xb1a397c5550005 0x11bc24586390fd6 0x1d441f089f90a0e)) (q (w 0x126421587450b26 0x1cd621887468e63 0x6e439747318e62 0x1d542c785270946) (w 0x1cd44fc84850e62 0x1cc420247378932 0x1cdc41f872e880b 0x16da39bc7310eaa)))))))) (q (q (q (q (q (q (q (w 0x126439a89f90a0e 0xe622dbc42b0e8a 0xf74003861f004a 0x23c401d848b026e) (w 0x267427087510a2a 0x171c2f0885f1002 0x199433086630c2a 0x1d1403482c708de)) (q (w 0x111c21a842b0d1e 0x12ac2db844b0886 0x1cc43aa874d0e82 0x126439a89f90a0e) (w 0x101414c87370e22 0x1c8413185ec804b 0x1fac30986ed0352 0x171447683df1066))) (q (q (w 0x4dc59a85bf0b7a 0xa1a0d4c46f00d2 0x1bb2143c26313da 0xa7c3f5880114ca) (w 0x168c143860d0c26 0x6a406880cb0b42 0x10ac3c2846f02ce 0x141c25587b30ee6)) (q (w 0xc24c89f90a42 0x196a0d4c727033e 0x1a940d482db116a 0x12644be82a5086a) (w 0xa960cf872e8353 0x6a2163c4030031 0x13843dc41a9854a 0x1a920d4c7270352)))) (q (q (q (w 0x2e0437d4403886a 0x10142aa81a8880b 0x10ac24c819f0006 0x296c33584048353) (w 0x22c424c82db03be 0x67c0d480050f02 0x164c01284350856 0x1e4a0d4c0250352)) (q (w 0x6a415285a38862 0x10c43bb42a5804a 0x10ac1528435000a 0x9601281a9033e) (w 0x10120d4c5550b45 0xb3c2a387ff084a 0xa960ef82db0592 0x10163bc84d30f01))) (q (q (w 0x120a2dbc58f000a 0x2d34154840f0452 0x10c411a858f0b6e 0x151c21582350456) (w 0xe6c44987ff0a7e 0xb6c152825b0f92 0x2b42114c025115e 0x1f9c10f81c705ea)) (q (w 0x11c1f8811f0176 0x8a454681ff040a 0x151c1b081df046a 0xa9412d88930ffe) (w 0x7e2114c2db004a 0x8141f882890062 0x46c09c813b023a 0xd84114884905d6))))) (q (q (q (q (w 0x27441eb87ff0a8e 0x8d412d87c91126 0x7e615281df05b6 0x81401880ab0511) (w 0x46c09c813b15da 0x77c11a884905d6 0x1a5446a89008157 0x4ee218858f000a)) (q (w 0x22bc13082a50662 0x20c405380a5017e 0x1f9c05d86e9038e 0x3e43f8812d0512) (w 0x29615282350456 0xa43e381690275 0x12441a38aed0056 0x29408f817f02fa))) (q (q (w 0x22bc11a82610456 0xf4c05580f90662 0x1442128909078e 0x163a014c2db054a) (w 0xb6c4ef88210862 0x65c410858e814b 0x1f9c0e380a5092a 0x7fc03c8365023e)) (q (w 0x8d40558029151a 0xa9445781df05b6 0x24241e983c70736 0x1bd43ec8051084a) (w 0xb6c0ef81f9106e 0x229c20f4029804a 0x1e6012875e80a3 0x1d4401284d30e91)))) (q (q (q (w 0x10ac3a240298052 0x29e4ce8704814b 0x267a055c3170bd9 0x232409287e71096) (w 0x2fe14582d7033a 0x1de2096c5530d69 0x5a6002813b8aae 0x5f62aa80050d49)) (q (w 0x109a0bfc2d70609 0x1c9a0cbc37f0902 0x105c53c41f98aa6 0x1c6c04581f88453) (w 0x9421588dd0e2e 0x154c3c340298052 0xaa60128a748513 0x20dc37480bb15d9))) (q (q (w 0x1ae4145852d0456 0x154c2ec40bb954a 0xc16b85a91412 0x943a387870552) (w 0xaa621880290a42 0x12175c5170a09 0x94045843505c2 0x1e43aa80291412)) (q (w 0xd8603289b880f3 0x5a203cc0790149 0xb742d48003004a 0x1e7a052c0790aba) (w 0x16a40528025060a 0xc2aa80790856 0x1fc2052c0790b52 0x20e44d989ef1392)))))) (q (q (q (q (q (w 0x196a0b4c28b01e6 0xa2c12684e906d2 0xb6c0ef821b0052 0x10ac3fe421b80f2) (w 0x15ec2cc42dd804a 0x11c1f880e30016 0x86c37780bb040a 0xa2c12686b9154a)) (q (w 0x2942c282a90006 0x1e40ef82db0052 0xa9442083f08017 0x2ba4365811f024a) (w 0x77c16d80290dde 0x2c3fb842b00f2 0x1e12005c2dd0552 0x161400580478856))) (q (q (w 0x1b72005c029014a 0x18e44ee86811206 0x77c2988ae90b7a 0x100c2b8846f05b6) (w 0x161403c800b082e 0x2ee1548029014a 0x2fc26b859f1365 0x15c4237802502d2)) (q (w 0x1c9c03482a9086a 0x2c20b84030176 0xa4052858500f2 0x1614012879f060a) (w 0x1e7c0bf8029014a 0x2942c28079004a 0x2fe2aa80bb8052 0x297441c81b105d5)))) (q (q (q (w 0x1614154802502d2 0xb5c1458571014a 0x23d2014c02900f2 0x16ec19889e501f2) (w 0x10d4014812d0896 0x11bc05d80bf0006 0xaa4012800b082e 0xa3c42c400b80f2)) (q (w 0xa6234841a804b 0xd7203cc5270945 0x19643098569044e 0x29618b85bf0b8a) (w 0x2ee225831907d5 0x1da205fc1b90b29 0x2c096c3e108de 0x10c434b842b0d2a))) (q (q (w 0x28242a986c682d3 0x292a0b4c1690d42 0xdb425185270ade 0x282c33481b9017e) (w 0x15740b486990932 0xa0b4c4310d2e 0x10ac34a816902fa 0x5f60028a7882d3)) (q (w 0xb940be85550fdd 0x5f60f782e10006 0x5a60be843502d1 0x285a0bec7eb1475) (w 0x12e20bfc561052a 0x86e0fa821f06be 0x89e21a84310d2d 0xd4a126c4751451))))) (q (q (q (q (w 0x198442f886f0392 0x1a6419d859b08de 0x89c00586950aa6 0xf843704295886a) (w 0x8a61148294854b 0x1a9434588b910d5 0x157417384990452 0xa560b4800b0566)) (q (w 0xa542af85610d3d 0x26341138a0b0582 0x2c159855d05ce 0x126411486a502d2) (w 0x280c1518910844f 0xb9c11384fd1106 0x5a400582b30aba 0x89e24c82290d4a))) (q (q (w 0xfec50b82a10af1 0x21aa14ac55f089e 0x1a6435282270b0a 0x10d411481690d16) (w 0xa8623086b0844f 0x10d4352808b1419 0x127411481690ab2 0xc6439c4169844e)) (q (w 0x8a600783a8844f 0x1c9a154c2890b45 0x142c0f942dd945a 0x145441584b283e7) (w 0x89e11386b085cb 0x1de4173c0690cb9 0x273438d43058e36 0x24e2d88092862f)))) (q (q (q (w 0x28521a9c1030269 0x181c42f82bb161a 0xcec51d86650cc2 0xaee00581690216) (w 0x2a1afc6fd11f5 0x1ddc38c82e70676 0x10c400581690856 0x141c15d828885cf)) (q (w 0x10c4215877705ce 0x2b9c17b8a4e8513 0x142405f86690372 0x159c15440bf8932) (w 0x1bcc17080bf0862 0x1e3c14480030862 0x29bc29d40bf8862 0x1614170808b09e6))) (q (q (w 0x1e3c05f85a31412 0x10c421587770006 0xc17082be817f 0x2fa144c0bf0862) (w 0x21c2154c431057e 0x78455d42bb8932 0x3d407188bf0c66 0xb9e5158b4d1016)) (q (w 0x9dc48080c71699 0x236c41142f784c2 0x6dc17b88470c66 0xcec570867705ce) (w 0x1bcc00182890552 0x10c421587770216 0x2fc290800b02d2 0xc2c7883e8513))))))) (q (q (q (q (q (q (w 0xa2405f85210862 0x2fe05f8431057e 0x2c0b4810b14d6 0x1b6405f42898fa2) (w 0x1822154c00b02d2 0x75215fc9d50ab6 0x87c1fd828d0602 0x249428b82e50646)) (q (w 0x1ff424c85091416 0x2c159842b0dde 0x16b415480bf0006 0x85417541d58552) (w 0xc1708a09041a 0x2b4a10ac0bf03aa 0xb8410a82a981e6 0x282a10ac1d50006))) (q (q (w 0x2fc24c81b900f2 0x85403cc003107e 0xc9c2c7421583aa 0xe14410863285cb) (w 0x12ec1028a9f0b1e 0x76c128851b151a 0xaaa128c0f315a6 0x151c07982e585ca)) (q (w 0x20fc170848504a2 0x2fc10a81d50006 0xb9e079800284a3 0xb964fc854705ca) (w 0xb8405f848504a2 0x8540ea8003107e 0x6943e3850483ab 0x2fc4fc82e70a8e)))) (q (q (q (w 0x1e400182e11412 0x69428b82a8834b 0xaa20d2c00305c2 0x20fc0d282e504b6) (w 0x2fc242800305c2 0x1a40fc41a583aa 0xafc3fe83050cba 0x2fc0018a0b0856)) (q (w 0x5a40d281d50662 0x84c3fe41f98016 0x5a40d280bf0856 0x16b2109c5070016) (w 0x63447788fb0216 0xf5402781c90306 0x224c55d82fd07ae 0x12641a6834b0f92))) (q (q (w 0xcc40fc825b0426 0xacc0b481a503aa 0x5c41e6404f8016 0x60e00a822882e3) (w 0x23bc09b41f9858e 0x5c406d80c7031a 0x285c1fd81f9079a 0xacc1a681690932)) (q (w 0xa340d2804f0016 0xbf417f82f50006 0x154c18b40db83aa 0x19942e380db02e3) (w 0x141c28a834b1476 0x694027800b0566 0x282c0b8404f83aa 0x11c05f81a5009e))))) (q (q (q (q (w 0xcc42768003057e 0x2fc0b4800b03aa 0x5a4531800a808f 0x42c31585bd0676) (w 0x482027c00b02d2 0x16f43ed81350192 0xacc3a088df0512 0x1c7c00581690216)) (q (w 0x279206dc0470d56 0x4620b8c469088a 0x4d4064805b0b2e 0x190c30385c70fb6) (w 0x129c0b880db0e2a 0x12ac085804f0d56 0x11c00582b30e82 0x1e12027c0bf02d2))) (q (q (w 0x141c3c08593044e 0x1ff438b8a0b09c2 0x11c05f800b009e 0x1b64491404f8856) (w 0x2c03c8a090856 0xc17080bf02d2 0x1ed40984079809e 0x142c0f9860d0b7a)) (q (w 0x36e202833b0216 0x36c35880ad0d75 0x2fc02380790856 0x163c15d800b02d2) (w 0x20fc17080bf090a 0x11e03c804f0006 0x4ea027c9930911 0x5a40978299005e)))) (q (q (q (w 0x2c8c0f44079808e 0x1574056c7ed03ee 0x13fc2b683d10a36 0x11745018a4512fe) (w 0x2c159840d089e 0xbc21887771416 0x5a409780470532 0x146c05640bf80f2)) (q (w 0xa6400582b307a2 0x8dc47840ad808e 0x285a004c4990012 0x25fa06dc3fb0abe) (w 0xa5c06d852b09fa 0x2684008851d042e 0x2b400481c303ee 0x2c159855d045e))) (q (q (w 0x4bc0238299005e 0x2afa004c49902d2 0x1474511887f04ae 0xe841fe817e8023) (w 0x146c3f6821f03c2 0x1f540dd801107a2 0x242ad84e10e2e 0x1e0450584990dde)) (q (w 0x1e421887770b26 0x4bc0238299005e 0x22c2004c0bf02d2 0x87c0bf836303c2) (w 0x1bbc1e8851b0fda 0x1ddc2c987811416 0x11c14c802f0862 0x23dc33a8169025e)))))) (q (q (q (q (q (w 0x2452284070932 0xbc458401180f2 0x5a409780470532 0x7d456d821a815b) (w 0x23dc00880ad096a 0x282c2c987810012 0x1e424c84310eee 0x11c14c802f0dde)) (q (w 0x262158169025e 0x172008c5110c99 0xbe23a8343110e 0x24023842b0b49) (w 0x242d385a280bb 0x2c0b4805d0216 0xa004c0470aaa 0x155440a400b85c2))) (q (q (w 0x21434682c8808f 0x494502834700f6 0x1b6c2fe89b30f8e 0x1760c6828b0012) (w 0x1e61ff847f02a5 0x1a2a03dc2fb0ac9 0x2b606388150fb6 0x2d4205fc91f0005)) (q (w 0x28206dc7751156 0x1fca08cc5e50c8e 0x258c243836f0296 0x54e0c688c5010a) (w 0x159c16e831305cd 0x13cc4158a0282d3 0x20040b189b482ff 0x11b44da41a58c26)))) (q (q (q (w 0x171c052881d0c86 0x42c19980ad02e2 0xcc411f819d0e22 0x112c0d2835706ba) (w 0x3cc503868b0d56 0x1c7c3898169102a 0x1c42052c0030e2e 0x2b607c810b11ce)) (q (w 0x1c9a0b8c46d037d 0x23d40014047808e 0x12341d780a4834b 0x5a4225855502c2) (w 0x190c2df85cf018e 0xc07986ab0b8e 0x111c3a740f38aaa 0x155400180a511ea))) (q (q (w 0x3e4085871102c6 0x31c38b80f30262 0x1c9c023868b0856 0x2961478002808f) (w 0x3ce00489e70e39 0xa2c15583070c59 0x112c01e871105ae 0xc21a868b0466)) (q (w 0xf636285550e26 0x1720b0c9e910a9 0x1f3438888ef05ae 0x1c741bc816309de) (w 0x2b434587170012 0x155400184350d16 0x11c2158717007a 0xf6393844b0d56))))) (q (q (q (q (w 0x10ac38b816301e5 0x33c111403d807a 0x1760d88002808f 0xa056c2ad0005) (w 0xb5c00140f38556 0x3b6076800282d3 0xa0d8c2af0005 0xa6407b41d58562)) (q (w 0x3be077800281ef 0xa06fc0df0005 0x3d400140e381c6 0x7a616f800281eb) (w 0xa0dbc1b70005 0xb5400141f385a6 0x7e6145800283eb 0xa109c2990655))) (q (q (w 0xc740014215851a 0x89e18f80028437 0xa0dcc1b90005 0x70400141bd837a) (w 0x8a614c82e88383 0x71a0e1c2990385 0xa8c00141c78532 0x8ce1938002845f)) (q (w 0xa11bc3250005 0x235c0014251907e 0xa26475800284af 0xa145c3230005) (w 0x1f1c001428d8b52 0xa5e4058002851f 0xa151c9b30005 0x230c00142a991fa)))) (q (q (q (w 0xab649980028557 0xa157c6910005 0x257400142b1928a 0xafe41c80028577) (w 0xa0cec19d0005 0x1fc00142c790ca 0xb4e52e800280ff 0xa16ac6090005)) (q (w 0x2a4c00142d7937a 0xb7e552800285bb 0xa170c99b0005 0x275400142e59532) (w 0xbae4c6800285d3 0xbba17acb470005 0xa642be42ef8532 0xa9e153800285ef))) (q (q (w 0xa17dc6710005 0x1d5c001424f849e 0x61e0c3800285fb 0x1217fc5750005) (w 0xa6432740058532 0x86610c80028603 0xa0b5c29902d5 0x1b0400143059046)) (q (w 0xa6614c83be862f 0xa18ec34f0005 0x17bc001419f833e 0x68e0d18002863f) (w 0xa191c75d0005 0x1b1c00143258bee 0xcae2ca8002864f 0xa012c0250005))))))))) (q (q (q (q (q (q (q (q (w 0x1424001433389ae 0xe14a80028687 0x6c214ac3f30161 0x12921a5c2150436) (w 0xc34055434d8556 0x1f442e080a68157 0x1e32053c60d0c22 0x237c0538357078a)) (q (w 0x1124222846f0c3e 0x16741de8b66869f 0xcd43c685e70146 0xd5c1e282630f62) (w 0x11bc1a7829f11da 0xc6c53289608147 0x171c47687eb0c86 0xd3e13183c50b7a))) (q (q (w 0x1c121b2c0c916cd 0x1dbc3d780a7069e 0x153c3b840a786ca 0xea628986a2869f) (w 0x11621d7c5530f75 0x299446f43bd831e 0xac21dfc0d10b3a 0xb9c230878b0a82)) (q (w 0xa843c243c58466 0x1e0a150c3130622 0x29416243cd886a 0xf4e27183cc858b) (w 0x1dea170c37105c1 0xb8431b8ab10996 0x1c5c0dc807f104e 0x1fe07683cd07a6)))) (q (q (q (w 0x11945ac84f30a55 0xf4e2a6879285c3 0x60e1fe83fb0305 0x12a21e9c72907a5) (w 0x2b7a0dec4f7037a 0x57a0e7c1c9039e 0xa721ebc4890c76 0x173c419815d0046)) (q (w 0x36c47289ca8047 0x1dfa06dc77516a2 0x36c4fb415d83a2 0x74622f89c681b7) (w 0x36e16880db0e2d 0x13cc001c0030dfd 0x1c9c5a8877501b6 0x137439185510a9a))) (q (q (w 0x36c215872481b7 0x36c218872485a3 0xcc404c818887d7 0x227c07c81410cda) (w 0x1fd436283d711a6 0x33c188893f0882 0x1614146853b0fc6 0x12c421787110e46)) (q (w 0x1c7421a868b0116 0x1c9401e87170012 0x1c64168816301b6 0x14ec045414187d6) (w 0x24217871c82c7 0xb4438b80db0e4a 0x1c8a1ebc3eb0e32 0xb4438b83d702c6))))) (q (q (q (q (w 0xf40a086ab08c2 0x36c39283eb0e32 0x161421787228283 0xfac38c803d0282) (w 0x36c39280090e3a 0x14ca0a0c2d10e2e 0x14ec3fa83c907aa 0x1c8c2c2814109e6)) (q (w 0x22c06d872507ae 0x2db20a0c2d10e2e 0x36c3928141007a 0x36e2c2853a807b) (w 0x50615a8043056d 0x22ca0b1c47d15b9 0x1a8a168c6e70012 0x10c421986950036))) (q (q (w 0x253402d85b487ab 0x1f6c09a83571102 0x181c2e2860d0cca 0xacc3a086050fa6) (w 0xf5e15b833b0216 0x42c3d786bd0676 0x1de21f5c2d50036 0x10c41f58285850a)) (q (w 0xf5c35e43d587aa 0x1b5433f8193078a 0x42c19d83b715c2 0x6c35187af0f6e) (w 0x16242c38433050a 0x154414d83c587aa 0x13e429c429b878a 0xf56085872c878b)))) (q (q (q (w 0x22a1ebc4330f21 0x2a6c01e43eb80ee 0xa1a1f9c4db07e3 0x1dc2143c05f0b42) (w 0x2a401e807300da 0x54a054c26104e2 0x7f4164415381e2 0xffe172803c83fb)) (q (w 0x1dea022c0450225 0x101e0048405899e 0x1c540308929087d 0x171440081370262) (w 0xf42c28250881f 0x1a1a212c4070837 0x8c40e38035006e 0xc1c15088190aee))) (q (q (w 0x71e21285850012 0x15ca118c13b0849 0x8c4060c9e10182 0x101c01e85850463) (w 0x20cc3078a248543 0xa8423087cf053a 0x1d140d38425038e 0xf34203803d14fe)) (q (w 0x103453041c78ab2 0x161412881c70276 0x16141188407007a 0x1dea09dc407007a) (w 0x4ec3c08009098e 0x18cc08f882e8277 0xf208fc19d034a 0x115c49b80c109c6)))))) (q (q (q (q (q (w 0x81c01e40c18b12 0x6e60dc803c833b 0x1b5435e844b0499 0x1bc01e41c78ea6) (w 0x80e101803c80df 0xd7419a82690bd9 0x81e1318a0f06ae 0x8c626384dd0f4d)) (q (w 0xac14b81d703f9 0x7cc0fc82af017e 0x1534351402b836e 0x9462a6832683fb) (w 0x37e0a380df02d9 0x133426c819f0da1 0x67c36742a1807a 0xabe26284d10da2))) (q (q (w 0xabe157842b0da9 0x10c4368842f0d99 0x1b2c00d86d50012 0x2822157c6d7055e) (w 0xa8436a440782d2 0x1b5c15786d3080e 0x126c442821e8543 0xa5c12b82e500ba)) (q (w 0x48c20082a905be 0x7cc354802b0d92 0x1b5400d86cb0542 0x1b0c15786d3080e) (w 0x20a2015c1f90dae 0x6c3a242a185ea 0x223c2188708855f 0xb7e1b184290c6e)))) (q (q (q (w 0x1922172c42b0e11 0xd3c31280090986 0x28f43f042f58c4a 0xbd4319836912ce) (w 0x19242588688869f 0x14bc0ff44018012 0x100437188af05b6 0xb0432484cf007a)) (q (w 0x218c1a787090012 0xb7c32b83630342 0x686319896705ea 0xb7e0d082451315) (w 0x684122808b0c6d 0xb7e313803d05be 0x189c0d082451051 0xa6c32b42e585ca))) (q (q (w 0x29fc32486410962 0x18dc3b087090012 0x18cc16082df05ca 0x91631381a1048a) (w 0x10d431b801b0ee1 0x1902160c627085a 0xb7e3198a7f0962 0xb7c04582e101b5)) (q (w 0xb0432a84310cae 0x1b9c2c282d505a2 0xe741d083a70036 0x22e3138633048a) (w 0x18cc04587fb16e5 0x22e31381a106d2 0xda427182a10079 0x189c319842b0ee2))))) (q (q (q (q (w 0x18ca045c08b0c6e 0x2dcc0d083690ff6 0x1e2045c6270116 0x65450040798ac6) (w 0x6861cd88e481b7 0xbf20b1c19302c5 0x8d418b42458012 0x26e04d8156846b)) (q (w 0xf2011c0d30045 0x9fc01e40d384fa 0x6ce0d9803c82af 0xf202ec05d0079) (w 0xa0c01e427d85b6 0x9e613c803c84ff 0xf213bc2770079 0x1d401e407780ee))) (q (q (w 0x1ce039803c80eb 0xf2036c06d0079 0xb6401e41b7836e 0x7ce0f9803c8507) (w 0xf20ebc1d70079 0x76c01e41d983b2 0x7860f0803c83b7 0xf20efc1df0079)) (q (w 0x6ec01e41b5836a 0x7de0fb803c8377 0xf20eec1dd0079 0x2c01e41e983d2) (w 0x7fe0ff803c8017 0xf2102c2050079 0x7bc0f5403d8402 0x7160f781c483d7)))) (q (q (q (w 0x8a20e1c1ef0385 0x153404541ef83de 0x8a60dc84a48403 0x1dc2150c5550115) (w 0xbd2160c2010856 0xb4604585550372 0xb660fc81f50431 0x1dc2160c2c10c6d)) (q (w 0x1922100c201086a 0x80432a80090962 0xb6c218865685b7 0xa240f582d085b7) (w 0x159403d82c9042e 0xd9c1d3854b13b6 0x19040fc8169041e 0x22c2b3836905b6))) (q (q (w 0xb0415087710012 0x22e045854d00f7 0xf20f5c94d0309 0x22a107c157036a) (w 0x9fc14a421783ba 0x1ebc00487a08513 0x1e0c1bc80c2852b 0xdbc07884148187)) (q (w 0x3c61cd845307f2 0xb0627a836d0951 0x138c16085510371 0xb4415e878085a3) (w 0x6e215ec42909ba 0x129427084fd0082 0x68424c87b70942 0x10c415e836d073e))))))) (q (q (q (q (q (q (w 0x97412d818885a3 0x14f428f80bd091e 0x9fc07b83010a6e 0x2d2436a867f0112) (w 0xa742fd85c5160a 0xfbc351839b0626 0x15141a887bb018e 0x6ec0dc852b0a7e)) (q (w 0xb0427a83c1034e 0x8c426787b707de 0xaf43c182d10f4e 0xdb4214839f0736) (w 0x2f6218843308aa 0x22a07bcb170f99 0x78c0f3821f029a 0x62600d86a4829b))) (q (q (w 0xb3419885470439 0x77c4ff80f9059e 0xc920f1c7eb0fa2 0x6ec33a41e7836e) (w 0x188c10241bb8932 0x87a10ec2cf059a 0x55c0ce425b83ae 0x47408b807a84bb)) (q (w 0x4760dc82c6822f 0x10d43c8841707a5 0xb4603689ce857b 0x1e2450484c70f1d) (w 0x87410142db8012 0xb2411581fe85bf 0xcf4287857e85c3 0xb6e13e82da85cb)))) (q (q (q (w 0x67217ac4cb0f11 0x764024821f00ba 0xbf60ed8ac28093 0x12a2180c0370385) (w 0x1240ff43178372 0x54007808a8093 0x13dc4fe400f8032 0x6d42514015836a)) (q (w 0x1d4150401989fe 0x6cc10b406f80de 0xa4c0374075843a 0x87602e8256842f) (w 0xc7a12bc5a11679 0x4ae0f981dd0256 0x8760f982370439 0xe6211bc2bd0eed))) (q (q (w 0x24d412b4293941e 0x1fa12bc2b30e82 0x264007407f83d2 0x17602e825c8543) (w 0x5c00680130115 0x8e41da83f6801b 0x4e04380b10796 0x81200bc2370d2d)) (q (w 0x292a058c27903b6 0x24340d842058776 0x85446640ef81de 0x49e09383808473) (w 0x18ca12ec0650be1 0x3a18fc06d00e6 0x224168434f889e 0x54e0a9800f0116))))) (q (q (q (q (w 0x54a1a8c1b90079 0x15441284363831a 0x9b613685ea84a3 0x802044c0890511) (w 0x20ac4b140eb81d6 0x5e405c81428403 0xa84057414382f6 0x3a0bcc18d14a2)) (q (w 0x9fc528817907da 0x39c2408b2882f3 0x63409483ed0132 0x81c1cc4099801a) (w 0x2072073c46b07be 0x96a08ac8a5022a 0xb2c16782210522 0x18542d5822282f7))) (q (q (w 0x5e60c681788447 0x8f44d5425b80ae 0x14442c188ff0cca 0x19fa144c33b08e6) (w 0x96e5a4813704b6 0x199412085d70285 0x824287811511fe 0xf74286864c822b)) (q (w 0x14fc00c414388e6 0x1e74279857908c6 0x2b32104c00d0642 0x3a120c00d0b22) (w 0x14d429f85190766 0x3442f942a18a7a 0x122c507889c86d3 0x11cc1ee82890c6a)))) (q (q (q (w 0xa2619d85e9089a 0xc3c184823d06d1 0xd5c1ad825b13ba 0x18542e388010daa) (w 0x198c0bb80fd020e 0x10ec275886f0cca 0x148421c846b1256 0x88458041778676)) (q (w 0xd5c36a878d0252 0x88600687af1352 0xc3c507878d0021 0x612008c1df0442) (w 0xd6c4ee830f0612 0x198c30a880106ae 0x616235892b0cca 0xe1c13f809906c5))) (q (q (w 0x88612183908133 0x24f4326830f0612 0x1b5423a833f1352 0x18e43f5865e86c7) (w 0xda61ee84730916 0x18541b480110f4d 0x18d430b848b0c86 0x11343a9847307ba)) (q (w 0x1dbc3d782890bd2 0x184430d83948023 0xcec42b8357095e 0x128401b89488513) (w 0x1f0429f8427147a 0xfb43b6843d0512 0x13cc13c85190a6e 0x1e9c261879d0412)))))) (q (q (q (q (q (w 0x24ec21686a307f2 0xd7a01bc87d0dce 0xdfc4d8843d0392 0x24ec373803712ea) (w 0xcec44486d510fa 0xde21686a307f2 0x109c28c83c70a6d 0x21f4094893b0dce)) (q (w 0x13cc13c888b0daa 0xfe4261879d0412 0x1b9c43e83628513 0xa243d381df1362) (w 0xec41ef80370ea6 0x110429083970756 0x14ac1cd8288806f 0x25bc33f854707c6))) (q (q (w 0xcc419f86d50132 0x13cc11d81d7030a 0x1ebc261879d0412 0x2d2a0c2c4390a42) (w 0x26a43e08b270fce 0x232a104c00d02ea 0x22c10683f30a7e 0x82436a83871602)) (q (w 0x3c40d0884d0f3a 0x77c4d886e709f2 0x5dc3a981850f4e 0x110401b80110872) (w 0x10b435181590ace 0x108c4224011801a 0x38403d8201029e 0x76c25d837f070a)))) (q (q (q (w 0x8c40dd84990482 0xfe400887b71622 0x4621584850882 0xde512840f0c25) (w 0x9fc0ab81991651 0x13cc29b40e1801a 0xe2431083d116be 0x1f8c36a8753018a)) (q (w 0x84c2bc40f18d7a 0x804107855f00f2 0x7740258b5f09e6 0x3840788299024e) (w 0x3140948485009a 0xc4406780370ea6 0x1b541fc87af0ede 0x2d7a026c6bd0fc6))) (q (q (w 0x560ef8b01002a 0x206c2d780b90105 0x174c111809f0262 0x16c03086150b8e) (w 0x2bc424589b90c86 0x1e61f08311019e 0xd1c4b781f70595 0xb0429581b50a8e)) (q (w 0x120427c85570f3a 0x34094893b08fe 0x20c00a804c8107 0x33c01b87530252) (w 0x1ebc20b8a0d085a 0x1f8c36a83110ede 0xbba00ac00d0d7a 0x1d4c4a4834703be))))) (q (q (q (q (w 0x16443f180370daa 0x2c440dd84990032 0x105c50680cf0462 0xc443b787af090a) (w 0x5400687b70d7a 0x2892008c0110882 0x4200ac31111a2 0x4621580410856)) (q (w 0x34198817b0f19 0x87c14882ca809b 0x1b9a041c00d068e 0x1e72062c8ab0342) (w 0xec03d84db090e 0x4dc06380cb0226 0x105c2e0805f0c56 0xbe202fc0690ede))) (q (q (w 0x25ec49e40e18902 0x17a422683dd0c2e 0x24f4270822081e3 0xcfc1cb83df0c9a) (w 0x1e7406287b6824f 0x21f40a7c4db09c2 0x10e40a741578daa 0xc3c184812701e2)) (q (w 0x1ebc2aa84751352 0x55c00887a70ede 0x15543dd80110f4e 0x171c14340f18d7a) (w 0x133c00841278c2a 0x24bc3db40f181e2 0x1e742e286ff0c26 0x148c0d58137034e)))) (q (q (q (w 0x53e067831100d2 0x53c0abc4cf0f4d 0x15543dd801101e2 0x3c620b8a0c8023) (w 0x1282008c42b0022 0x278429f8a3d0602 0x4a0a7c58509e6 0x51c18f808b006a)) (q (w 0x634087816f05a2 0x21c0698329041a 0x75c0414035801a 0x665a982cf0032) (w 0x440a3c4290f21 0x1b404540118856 0x3c609780f082df 0xd82044c0770111))) (q (q (w 0x13cc150417787c6 0x9dc353417b93c2 0x66601786d4830b 0x22a0bdc55f02f5) (w 0x6861fc89d30376 0x6ae09089290269 0x7de22f8451001d 0x19fc21e83e311e5)) (q (w 0x8264b986e68403 0x1842d088791679 0x88c09b813301fa 0x171c30a83e104b2) (w 0x95a07ec8a30c86 0x34419d89a7020e 0x228c32186150c0e 0x1dbc3c887b701fa)))))))) (q (q (q (q (q (q (q (w 0x3f635180110f5e 0x8fc17980b9100d 0x57c1ae8259026e 0xc440678357008e) (w 0x9dc190880c8267 0xd40b2848102a6 0x340c6846110fa 0x2cc07d86d50082)) (q (w 0x1ebc04f85910b42 0x228c32186150ede 0x18400887910f6e 0x80412c8137007e) (w 0x16ac2e981330d7a 0x228c32186150b8e 0x1dbc3c887b707c2 0x1ea01ac0110f5e))) (q (q (w 0xe1c3ce82310376 0x4d408086d509a6 0x32c280803b00b6 0x1af43a9803501a2) (w 0x171c2d585d30266 0xf8445186430c2a 0x1ebc3b787910f6e 0xd635180fd0022)) (q (w 0xc443b787af006d 0xee35186bd019e 0xd5c24487150f31 0x20cc3098643008e) (w 0xc442df85c50b8e 0xd7419a81ea80f7 0x17e4307804706ae 0x17342e885cf0fd6)))) (q (q (q (w 0x18408980b902be 0x1ec0988137007e 0x33c46983110fc6 0x1dbc3d78011082e) (w 0x1a8c35e803b0a42 0xa4a01dc0350f22 0x1234108823d07be 0x214c49583571102)) (q (w 0x1f4c3f586130c86 0xcec2de85c50b8e 0x20041ef848c807f 0x227c4948613135e) (w 0x2ce19d8a3706ae 0x11ac1ef8b2d021d 0x122424682110cfe 0x343b787af0dca))) (q (q (w 0x2534083815c8173 0x1fac44089a710a6 0x190c31c86150c0e 0x2cc18783090172) (w 0x96c06380d10196 0x15543dd846110fa 0x4412686d5007e 0x3f63c8876f0f5e)) (q (w 0x97204cc87d0131 0x4c409b824301f6 0x190c30a85c706b6 0x11d40cd830f009e) (w 0x10207dc9a9067e 0x80407d86d50132 0x3ee290876f0022 0x186c52180450729))))) (q (q (q (q (w 0xf8c321863d0b8e 0x26433f843d0dca 0x1d4c3b7841702ea 0x179c43b8134808b) (w 0x171c433824304ba 0xc2402786430c2a 0xcfc23a819b061e 0x25a402240999352)) (q (w 0x26436a804108c2 0x3ec06380d10196 0x1e443b787af0022 0xec07e87530a42) (w 0x4da01ac6a3006a 0x1ebc008806900f6 0x33c3c880350ede 0x39a01dc6bd0d46))) (q (q (w 0x190c022c48d07ba 0x4dc2e285c70c26 0x4404cc0690f8a 0x1e44351876f0f5e) (w 0x25e40cd40e7806a 0x184c40080b881f7 0x2244143830f0612 0x1dbc3d7803f0166)) (q (w 0x18f40228488807f 0x1d4c1c3805f0c22 0x1ebc0088461007e 0xfe02081750ede) (w 0x3ec3218101024d 0x1a401f86d50336 0x32c3b787af0022 0xec07380c701a2)))) (q (q (q (w 0x4601a87910d46 0xc8201ac00d043d 0x34145403b801a 0x1060068692807f) (w 0xd9a022c00d052d 0x3415f405f801a 0x39e00684628173 0xd1a07dc00d05ad)) (q (w 0x3458d40fd801a 0x44e00686f88203 0x43a093c00d116d 0x3417d410f801a) (w 0x54e006825e8267 0x8aa0aec00d0f59 0x34024415f801a 0x536006814c8093))) (q (q (w 0x42006c00d05c1 0x1dc2008c0f10852 0xd2035c06b01b6 0x3c60c2803b11c2) (w 0xec06981b30025 0x4e042818501e2 0x1ea2008c42b0021 0xc44512403b8aaa)) (q (w 0x7fc0aa819c81a7 0x1eec002823081e3 0x155400887830f6e 0xe6c1f48b4482ab) (w 0x48423881ac82cb 0x33c2378275026e 0x10f20cdc3a501fe 0x10da0d9c05702f2)))))) (q (q (q (q (q (w 0x51401141eb8022 0x11dc19a85c90b42 0x20cc30980470f1a 0x42407f85bf0b8a) (w 0x33c1d286031322 0x1e9c3d7876f0622 0x10f40ba8783000a 0x115c23385290cfe)) (q (w 0x1a8c0aa81eb0022 0x2741de81cc8047 0x162422b80230d7a 0x8e233815503d6) (w 0x1b52023c29b0ea5 0x1e0c3dd802308f2 0x21a42de40238022 0x147c1e28ac6828b))) (q (q (w 0x58c13f85290ca2 0x19fc02b819307ea 0x33c0a28603026e 0x162422b86a30d7a) (w 0x1e9c1bc815503d6 0x443c187bb000a 0x27437341638046 0x9e43838175958e)) (q (w 0x115c0b1810102ca 0x1eec0aa81eb0b12 0x8ec4f686f082c7 0x32c08086150b42) (w 0x1f2c35e862f00c2 0x116c06181670f9a 0x1dbc0b186d5020a 0x162422b86a30f5e)))) (q (q (q (w 0x1e9c1bc815503d6 0x443c187bb000a 0x51409b40618046 0x443c186bd019e) (w 0x2f41ec40c38d46 0x162422b816502ea 0x18403480c301ee 0x143d383790046)) (q (w 0x440aa87830f76 0x162aa81eb0d46 0x23b41d687d100b1 0x2d945828b870b7a) (w 0xa45404023820a 0xdf43e88643092e 0x1f342de85c711da 0x194c0314029826a))) (q (q (w 0x1c0409f4059865a 0x4fa030c07701ca 0x1bc09f406381d2 0x30e0c0810e817b) (w 0x18ca069c80501a5 0xf1c1e487a301b2 0x9dc0ed80af03f6 0x25c0c880770026)) (q (w 0x118407484e1021e 0x3e433f80d30d7a 0x169c1f387a70daa 0x1421783e1054a) (w 0x1e0c3dd833b08de 0x4e24287b70022 0x277200ac46f0029 0x3541ca40d3913a))))) (q (q (q (q (w 0x27a42fa8619053a 0x191427240d586f2 0x35444c81d30bba 0xdcc24e803d034e) (w 0xf6c1fd841506d6 0x19440bc8253010a 0x1dc061823b030a 0x19fc13f810f0112)) (q (w 0xcec237812f01a6 0x43407c80130a42 0x3a423085a70222 0x5435e818b0f76) (w 0x1e0c24283b70daa 0x1dfa044c0050022 0x27a41ad885304ca 0x190c31c86150c0e))) (q (q (w 0x1bc0bc867f13ba 0xc3c18481af079e 0xcec2378089060e 0x11842d381110026) (w 0x1af40c587bb01d2 0xedc36a87af002a 0x1be00280110f06 0xfac10681c30dfd)) (q (w 0x4fc230810f01b6 0x2772044c18b01d2 0x1e9c044867f0e66 0x1af4037885d03de) (w 0xedc07c86d5002a 0x1e0c23780050b4e 0x443dd833b0566 0x78a009c5550026)))) (q (q (q (w 0x18e4019806f8506 0xf8423783110916 0x1dc08d80628113 0x27ec33f86670daa) (w 0xa0c0378639118e 0x10bc3d383e108de 0x22438586bd0f06 0x143db842f0f4e)) (q (w 0x443c180130ea6 0x1be237816080c7 0x77c166821705bd 0x37407540898506) (w 0x2bc09f80950187 0x19fc1ed819100ee 0xd644ee848b04c2 0x11bc4f4860d0c72))) (q (q (w 0x1dc061813e815f 0x18e44ee867f0322 0xcc416781dd13d2 0x46c04487a7015e) (w 0x11bc18887e30daa 0x1d4c14180110f06 0x2f203bc0050026 0xa0c08d818b070e)) (q (w 0x654030408981d2 0x18e423089dd0cfe 0x26a453887bb060e 0x3a404486d50fee) (w 0xa0c008878308de 0x1af400280130ea6 0x18c43c1406180ee 0x5c41cc40778022))))))) (q (q (q (w 0x18e410387150636 0x200c19640898c1a 0x5c408c40af93ba 0x1fac23787150636) (w 0xddc43a40bd8112 0x81c325846f0142 0x190c30a87d10fd6 0x14840448077017a)) (q (w 0x1843b787af00c6 0x23a203bc0110f06 0xe8c0fb407180e2 0xa0452882088113) (w 0x14074814b02d6 0x2f61a4827a8143 0x282061c461021d 0x203a044c4850112))) (q (w 0x3f401a80950292 0x22404280870ee2 0xe1c03880bd0186 0x19fc333811b01d2) (w 0x144d480af0daa 0x1e0c009875308de 0x18403184850022 0x42c0770d7a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,76473450484245344326213684),(2,136349643374645),(3,19949194611137382822494212),(4,2040039),(5,136901613223976),(6,57128534202866953104949288),(7,14631420108),(8,14429388853),(9,1116958684795559989),(10,436896996302168093),(11,123159664394264),(12,626466877892166867576260050984),(13,16979533911),(15,153933305790469),(16,84634842762101855451463685),(17,2515281263460796789565940438343700),(18,103365100068916),(20,144296839352550129878503938221975074414600),(21,824245601549320222),(23,53331683106847),(25,508960090515537961),(26,12483674284),(27,262472607214866736981920129044),(28,59243416400319521383055493),(29,138553900974133),(30,792724804889280552),(31,103915527053364),(32,7268863929193220677766),(34,139100905914420),(35,76473708702630279699153016),(36,56221839806623085169639464),(38,122108297007137874055258152),(39,495449291633688638),(40,3579091739247999762454),(41,130857387704455),(44,270238519308501009),(46,8892159400976323084328),(47,116008275722372),(48,1116958684795543592),(49,1117024657037074485),(53,41209800226411852443926134648843935864),(54,79723788034088),(55,463924093772087356),(56,9150274191577006022776),(57,79723788017704),(58,455617249196583936362812604456),(59,1116958684795543581),(60,2292174757820886714374792012865561),(61,695754342191686219919249350681),(62,136353804386401),(63,8449572640197643239464),(65,6789226073525979439254),(66,1116958684795600949),(69,9798992004),(70,13023761630398553096200),(71,8449383495065305981060),(73,14462598659850004193286),(76,262472608174124449313874714644),(77,557135586046667267725002342535),(78,1139532766213562525),(79,1819630178902294581),(81,2150175606465433765491256347303961),(82,12013690932),(83,8052730667180552387098780100698137),(84,5030433766649328198130347639971889),(85,1842040974185308206),(86,828760198978109492),(88,8892371076208741384232),(89,262472608174124453163104935940),(90,19949194611138482535448580),(91,3468235600881009205267),(92,828760199649271860),(93,563012082338349085),(94,40047537162665460272873367976765694088),(95,846777896961876020),(96,9335137992516649820246),(98,74962293187207959471120504),(107,3800466176179530096665),(111,66497856775239681491230772),(112,1031446924644360351),(113,10000425012),(114,8117414155484079988869),(115,9335115471767049961629),(118,10268876852),(119,66497856856305024539598900),(120,69520023849412203543560232),(121,846777896961998900),(122,10000310324),(125,109411407282228),(126,105015642783903),(128,9445872508950931685533),(137,626473226191728011716364329117),(138,25760148437664641482353572224914576208329173098524),(139,824242854582845560),(142,8449437548705657290792),(143,5050914267212664854467792319053876),(144,1787965337627672585),(147,626464157218722868461999202452),(149,968374534258720808),(150,62128917241911),(153,9445872508950931685428),(157,139104932773974),(158,548888),(160,170428463505415),(161,56631359037502),(163,136353871233120),(166,69822218365786768201179268),(167,626472924403035518565576253481),(168,8080642276071874658451),(169,5132046386646391644934576515743889),(171,136354877866025),(174,968382234062151812),(175,12819341489),(176,463922444504645692),(179,51682885181447),(180,136901614297140),(183,657605269384101928),(187,436900842579329041),(188,72845824128356207287140392),(189,633901773933556344464889741487),(190,27716862007),(191,9335137995816192131278),(193,14161658060),(195,125906430500916),(196,684615321202122776),(203,8523364151436311257238),(204,9150296695278270021687),(205,262474421747415894734537990169),(206,828759099466383400),(207,127008962437172),(208,69823915691447919261663272),(209,138548733771828),(210,1121500773102043188),(212,138555175993397),(213,119996218070701036592578564),(214,119696643127111072944242717),(215,8117414157133750182035),(216,846774597487591476),(217,5030634334696873759175264235102217),(218,125905692565544),(219,90718635196456),(220,125905154768936),(221,127008962027560),(222,1085493417432424500),(223,193520556818511),(224,125905155432500),(225,774709854475821097),(226,1026915284114505769),(227,74960116142604350529667169),(229,1540284404713578521),(231,74962182358064795186700327),(232,7564011834922329342097),(233,10847144907794660253702),(234,846777896022474804),(235,100617059360808),(236,96218475716648),(237,127005338427432),(238,100616522227752),(240,127004801294376),(241,124830114099735459160317992),(243,824242853374230568),(244,101715093651496),(246,9335137999664482885840),(249,101717106917416),(250,101717107744820),(251,14832746653),(252,12282388532),(254,136349643415576),(255,828759099600830504),(257,828753601908244520),(258,1135039063399112893),(261,307041168527758110209454997532),(266,12550823988),(268,846777896962039860),(269,103916399468596),(270,1139511322648936488),(272,33854018585804027250221100),(275,139100906020916),(276,1031448572635545640),(279,103916265316404),(280,16644882545),(281,139100905775156),(282,8855468603949865549876),(283,123159664861280),(284,1017933926738911284),(290,1040415634615689268),(291,274853518764904977228000968708),(292,6510313503),(294,53332488413215),(295,84631596599089313817501704),(296,16912424984),(302,2271793298505211346592743012057097),(305,21475221545),(309,175930249420817),(310,53174799185892145231804658441785647110),(314,154488296685655),(316,132503030849576),(318,136901614297128),(319,132503030603816),(322,136354744418390),(326,140754199961652),(327,828760199582089268),(330,8053940326),(333,1139536065151549495),(335,21542740047),(337,828762946817654836),(339,633901773380099974109601497140),(340,828762948495392820),(341,1022418281489924148),(342,968361341596360756),(343,1139528365683712054),(344,68916889231285581740482612),(348,8449347462419258081413),(349,77380587498732847335899188),(350,123155570753623),(353,508939745993367572),(354,5866771763054439981108),(355,828762947757178932),(361,1121496923536334900),(362,140754468184116),(364,103366375186484),(365,9335174020761832390696),(366,824254949345116212),(369,1121498015665127448),(370,25636429871),(371,10537312308),(372,139100570230836),(373,1139536614974136372),(374,1116994424628510761),(376,1396149423549374502),(378,126458870571104),(379,9334737104521325355032),(382,1085494518957334568),(383,1139536607927164980),(385,563003285104361501),(386,103366442246196),(395,1062975419294580776),(397,193520556793885),(398,1031425481684066356),(399,1080944184649654312),(401,1139528916379344948),(402,100616321048628),(403,138546787024920),(405,1031427681110229044),(407,1134993975838171161),(409,1134989028707237940),(411,14906410425567597223965),(412,1010196854899879905402200621122),(416,170427993694255),(417,1085494519158644788),(418,125354929758238),(421,842263300809064500),(422,8449491592452016078900),(423,139103053660364),(424,8449401510561984184360),(425,1261038134314082312),(434,423386195674996755),(436,6913007695),(441,125358017388676),(445,69823804943402543954854023),(451,100615985537171),(453,589328980125787105439928926342),(454,125354795540508),(455,62870046294216368882516103),(456,33854018585804027250196524),(466,3800421121490753363990),(468,136354743910424),(470,307041169708493862060008423452),(471,138555109081189),(475,5838921759),(476,1139535514053419196),(479,3925075450783760369066426662858031348259635206),(486,117658012811350),(487,8080520668986331078804),(490,56630687752217),(491,136349710483552),(501,9335079406134445023319),(504,1040455773166034984),(505,1040455773166035045),(511,1031427681042202664),(513,138555176222744),(514,126458199195689),(516,47832782790681),(517,1139547060468244567),(519,1062184593820041681650153889812),(524,10330568524685056909337),(525,1139547611096055848),(526,1819512527667970077),(528,12618009843414642122777),(535,62129319977047),(542,1116971880478351369),(543,119696643127111071736283165),(573,136354475475031),(595,53332153065494),(600,463924093772029977),(607,3468379728163981434902),(612,436900847075950640),(618,136354743590953),(623,138553901154425),(627,126456051998774),(629,51681207705622),(630,436896996771946521),(641,1135039063399170220),(645,1860039978256883737),(658,15680241429891399680048),(673,153934245339143),(674,124809335308436),(704,436896996302069777),(717,210013231177783),(720,1823994134176776196),(721,138555176222816),(722,138552827101237),(729,3547409),(732,126459138850857),(733,53332622934078),(736,3449113),(738,3514649),(739,3547417),(741,3350811),(746,126454307168284),(751,136354744500320),(753,1769972931565568044),(755,1783483730447679532),(767,138554572243065),(768,231451358846998),(771,3547447),(773,5838725145),(778,3547457),(781,3449161),(783,14942340130748496445506),(788,62129319952471),(789,153934379556886),(799,1540287703248265241),(806,495449291633590334),(808,72845455265533977341075592),(814,71939609054679745840750600),(823,2150175607069490846926199471661060),(825,53330005188633),(826,125909249327237),(830,391851652568784904),(854,855785096552194183),(876,53332152868889),(879,58488547095799759462933123253595029532),(883,1117012568181407864),(885,131953610137654),(891,14906410421716353663005),(895,1139543212379906212),(896,9150409303414520447096),(897,14906410421715883859997),(898,983009019209995691254937231378),(901,136355548954665),(902,138551150108828),(903,1139537163924217958),(906,193520556679197),(917,1139536064412590180),(928,1491011),(940,5030510527697029477226265910714449),(947,436896995362414614),(948,53332622835767),(952,1116972980930379896),(959,262474118076930293647676858374),(986,1441203012210237461),(990,175925887426591),(991,188023401308247),(993,2892057),(997,3468379737509561810964),(998,3468379737509561810952),(1000,3383639),(1001,3383607),(1003,4026982422),(1004,130857387319462),(1006,210014305050686),(1007,1265559328744988697),(1010,23019905118),(1012,125356540370998),(1013,3383679),(1016,963857191877664901),(1020,4888652519338559649412119413268620),(1024,3514721),(1028,25636356151),(1032,16913301625),(1033,126454038732824),(1035,1116976830227611700),(1037,122414069709916001290829830),(1039,20871757879),(1042,3579091736498750930966),(1045,125908712800453),(1046,436900846270660656),(1062,9150553435095270719608),(1063,125354527137816),(1064,138548666081304),(1065,20804198438),(1069,125354526547992),(1070,463924093772029993),(1072,3137879),(1078,968389378672681031),(1086,1139531116677685405),(1088,21475287088),(1092,53331683164191),(1093,6510215199),(1094,72241841050081336164081814),(1098,3514711),(1099,136349643104280),(1103,436900847075967036),(1104,436900847076171846),(1108,193522435891277),(1109,1085494519158989007),(1110,8523251547150365376687),(1117,1080981565830127687),(1118,127008760733831),(1120,226506979418206),(1127,9445872508949925068945),(1132,56628875812905),(1135,14610298737421724516418),(1137,51681207746608),(1147,1139536614974136484),(1152,279249566853939220),(1161,153935184863237),(1172,14647012062339038109700),(1173,210013231210558),(1178,1396149973036507155),(1179,125358687854678),(1182,53331683049503),(1184,8855121759155304194072),(1187,1116978477884440637),(1188,9150553421901131186296),(1189,136354743689336),(1190,25635987503),(1191,210013029539887),(1194,1396146124343336982),(1202,21475860539),(1203,108312969494662),(1208,210013231112254),(1218,6308741180),(1219,51681207738397),(1223,27716730935),(1224,279256163923689480),(1226,227053312335894),(1230,1540282755445891091),(1236,6510051359),(1238,14942340134597927993410),(1239,14610298741271156064322),(1242,1585335794821480477),(1247,18858360887),(1252,8523224525002509770911),(1254,15301525545),(1257,8523395679382683246727),(1259,1477290084553752584),(1262,193520556818449),(1264,9445872513900143747292),(1268,227056064118871),(1270,1819512527668027438),(1272,120960977502356),(1278,129757876101284),(1279,227055460081686),(1281,129757876101316),(1284,139104932995256),(1286,8053768216),(1290,1540278906014588953),(1291,1126026915805282482),(1292,8855473066864273973272),(1296,131956831289385),(1304,1139548160517439645),(1307,34088887443478),(1309,25636487223),(1310,1139543212245663908),(1311,29058588694),(1313,153933305790481),(1316,170430141227033),(1317,1135039063399170237),(1327,16108011641),(1330,193520556818509),(1340,16710811672),(1342,136905304703000),(1345,252559716987521837668862312452),(1363,309517049676330112222436499502),(1366,8264965591174996852832),(1372,9150409306713055330424),(1377,1085494518957334694),(1381,9335178533710396661980),(1392,508940844431228945),(1406,9335137994716412084388),(1412,53198602834803988945272968),(1424,1153054011597119655),(1431,512560070679870683213390626860),(1441,16108011561),(1444,153933305774097),(1451,15436906617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695527 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xf8c4ee826f0119 0x5cc33f808100ce 0x24f2033c18b02a6 0x17a040c3e304de) (w 0x15141fe818306f6 0x1bfc1f58373082a 0x1c0404381c3029a 0x744072816d02e6)) (q (w 0x1b54040867f032a 0x4c3a9846f00ce 0x1e0c183806100c6 0xc4c3dd80e908c2) (w 0x1dc35e8011010a 0x4e0308157000a 0x1202fc44b1141 0x1600987910866))) (q (q (w 0x1e143dc842f0f51 0x10bc35b40138012 0xf543a340618d76 0x4a033c78900c7) (w 0x206c02640778aaa 0x9f4224807b113e 0x1e843d2803300f2 0xce18880090ec6)) (q (w 0x10bc3b587ab0335 0x42407f80f90066 0xb6a019c46f097e 0x286203cc3110586) (w 0x10643a580090066 0xbdc24586430b8e 0x11bc004842f07c2 0xce00280110276)))) (q (q (q (w 0x1dac3d5819b0d41 0x4ec00480330f4a 0x4ec03080050022 0xce00280090022) (w 0x1d1a03dc7df0831 0xde4067807b00f2 0x243c480170f1e 0x1acc00280110276)) (q (w 0x4403b80338066 0x1401981a9000a 0xcc21a80048067 0x4409d85a48067) (w 0xf3434a4077800a 0x1ee218800480f3 0x4ec3c240338066 0x267448985a08103))) (q (q (w 0x18542e387d1013e 0x59c24586430c72 0x1e843b183e108de 0x10d434d40858012) (w 0x2160048789010a 0x21421782db00c5 0x18e00880050102 0x214031842f0b45)) (q (w 0x18e00880050102 0x14040842f0109 0x13840088063002e 0x21636f848880c7) (w 0x22600484b10f49 0x11bc3e683931049 0x23dc29f8112811b 0x6407e8349036a))))) (q (q (q (q (w 0x130c3cd401984fa 0x3e408286d30032 0x243d288bb011a 0xcc23080890ea2) (w 0x44040878f0f72 0x288200cc00500c6 0x6403180050012 0x10c4002806314fa)) (q (w 0x4940454019800a 0x662aa80188067 0x20a031c27d0ab9 0x9fc0ce80bd00ea) (w 0x1d4039816e80eb 0x14641f6838a80eb 0x5e4007809700da 0x9fc467809d0202))) (q (q (w 0x19dc23385a308c2 0x107c2aa86b30d9a 0xde41d2863f1486 0x171408580190022) (w 0x22540e580090f12 0x1403b8a490c0a 0x1940bc86808113 0x5ec4f0408d80ae)) (q (w 0x9e42ab8749012f 0x66c35784610202 0x243a587410032 0x1dc3a380050e9a) (w 0x1ec2aa80890eaa 0x168a03dc00500c6 0x1554044c7550db2 0x1dc00c807b0b0a)))) (q (q (q (w 0xe1c03a409d800a 0x3e434086d7031a 0x1ecc3e581770046 0x8e35f846f0ee6) (w 0x209404684390759 0x1ecc253802900a2 0x1afc1bc846f0ee6 0x253c43087be8053)) (q (w 0x18e44f6835b077e 0x27a40a181610c1a 0x3442d080f9009a 0x13623781670196) (w 0x8c0268029065d 0x1ecc3b983790336 0x2400885a30f52 0x6403d858b0b0a))) (q (q (w 0x1404e827d00ee 0x133c3a540238aaa 0x262026c6d90053 0x14606783110146) (w 0x404106814f0b71 0x1adc00c858508c2 0x8c3b187a100a2 0xec002800900ee)) (q (w 0x1e2201dc0050012 0x14004803b0862 0x14d2011c023099e 0xa0427b80870ff2) (w 0x25c42d403b841a 0x1a0c230810104f2 0x8c0028019086a 0x18c347801510a2)))))) (q (q (q (q (q (w 0x8c03c8005086a 0x8c20140158022 0x155400c80050b0a 0x133c34d4015802a) (w 0x5401180050012 0x5a00ac005086a 0x4401180150862 0x1d042074005800a)) (q (w 0x5043bf40118566 0x162a88004802b 0x22a00cc70f0f51 0x4840d6402393a6) (w 0x18e00d879280a3 0x187a03ac2af0ea9 0x1c5418d89ad037e 0x1ee455817e80ef))) (q (q (w 0xce2043c45d069d 0x744007408d888e 0xaac51e4097879e 0x26600281b903d2) (w 0x68c00d84e300fd 0x28c204ec005085a 0x8da04fc0050466 0x76c3ec40a18866)) (q (w 0xcec32687a70a0e 0x1141f0846f085e 0x1edc3a983d7000a 0xb1c05681d5086a) (w 0x3b40dc81e90132 0x14c4b34099800a 0x39c0c580df0a2e 0x2be00284610466)))) (q (q (q (w 0x190c1c8861504c5 0x12241e183150616 0x1104043889f009e 0x11bc1838984809f) (w 0xc2c59740878676 0xd42248445062a 0x15842dd89850dce 0x13c04385790abe)) (q (w 0x280c1b680af0d7a 0x1b5424c83430dfe 0x11bc097813d0f4e 0xedc19d84f30a42) (w 0x1404c885d052a 0x140cf8156809f 0x26421a804f0ea6 0x1e9c122882c809f))) (q (q (w 0x1edc13883e1085e 0x14027846f0132 0x27405083cd086a 0x13e00281a3085a) (w 0xd404cc0050471 0x22ac17e82291056 0x27600284990686 0x286271878509be)) (q (w 0x17fa057c19f09bd 0xdd425b40a18142 0x207c44a8507142a 0x6424c82b70c0a) (w 0x42c19d84170996 0x6602786a50142 0x105c00c80af00e9 0x204a00cc0050142))))) (q (q (q (q (w 0x28600d8695013a 0x6405084dd0d41 0x104c0d840a1809e 0x942b58a16815f) (w 0x3840d080bd814a 0x15e2061c9fd094a 0x74a057c005015e 0x1dc15a85db0a86)) (q (w 0xbfc3e985c11002 0x184c2ea82f50996 0xcec1ab860d0c22 0x10a400282b30e82) (w 0x8ec183809f013a 0x14fc2a380af008a 0x6e42798317147a 0x1405e40cb800a))) (q (q (w 0x2f41f88234817b 0x6e452f849913fa 0x64065800507f2 0x57415440a18142) (w 0xd4205ec00503e6 0x1413c81d900da 0x11405e84e680db 0x14fc2a38371015e)) (q (w 0x13cc04e8a3d062e 0x22a05ec0050372 0x4ac08e831d01c6 0x32e00281f903e6) (w 0x6405080bd0dd6 0x13c06084368143 0x6400d85590142 0x6c26e8780817b)))) (q (q (q (w 0x660508019017a 0x14279800300f5 0xdc407080228007 0x138c00c402387f2) (w 0x6421587ba8033 0x105c00c8a0c80f7 0x1c540d588de8143 0x1fac2e088011256)) (q (w 0x184430980c9019a 0xc1c1ab80370c1a 0x50c04f80af0d7a 0x28f43d3853f0a8e) (w 0xcec279809d062e 0x1d040dc87af0f6e 0x10ac3a980050196 0x10ac11880af8196))) (q (q (w 0x2f600c807b0142 0x1b5405e84990185 0x6e41fc833b1112 0x2bc1f080cb0ea6) (w 0x64215807b0142 0x642158147000a 0x1ec00181568143 0x6438580a10032)) (q (w 0x1dc2001c42b0142 0x89c07182790092 0xffc08e831d008a 0x1d4c3db81f903e6) (w 0x140dc84b1085e 0x28628588c080f7 0x67c37f87530f6e 0x6e4237807b0f4e))))))) (q (q (q (q (q (q (w 0x6e457e407b800a 0x131c3d340af800a 0x2f622b80af0f6e 0x25c093831f0135) (w 0x8cc0d7804102da 0x106002819308ae 0xc7c3b88493071d 0x2bc0dc80250576)) (q (w 0x26e002819308ae 0x23c04d83070fad 0x6e422b80af0082 0x8a40cf87530376) (w 0x106002849905d6 0x23c3b880950151 0x31c17380e31202 0xbac0dd81b90082))) (q (q (w 0x2b8433f81930932 0x1edc0cf87530676 0x1b540028457015e 0x67c3a9810b076e) (w 0x1a8c03d8791017a 0x1eec0018783009e 0x1f2020c0050032 0x7b203dc003009e)) (q (w 0xa9c41583e90a32 0x2b2c09985410abe 0x1e4422b84f30b12 0x1400c87bb00f6) (w 0x6600c80410e16 0x47400681dd0665 0x2c0dc81f907fe 0xc0408089000a)))) (q (q (q (w 0x10600c804f0d4a 0x20c03dc4110379 0x3e415482a300fb 0x1a406b87cd0dae) (w 0x5a4237804106f2 0xc04084b10eaa 0x1a942d180090f52 0x4c0028019009e)) (q (w 0x10600c85a30006 0x2504041c0050835 0x2434d8431002e 0x5c42e82e28113) (w 0x1a6c2c284310aba 0x22600280890012 0x1a84004842f0d35 0x5c02780810112))) (q (q (w 0xc02080190862 0x114129800c8113 0x7e41ff811d023e 0x36002800b0372) (w 0x1f443e6863900a1 0x1eac3a884210216 0xd943a0862906f2 0x2843d2405188de)) (q (w 0x11bc03080510e96 0xba40c3800d00ce 0x24027800b0106 0x10c400180810112) (w 0x3600280410032 0x13e08589bf0c55 0x134028c4cf0f11 0x10c40048585051a))))) (q (q (q (q (w 0x245a14061800a 0x224006806100cf 0x10400c80030102 0x14005855c8007) (w 0x1403f8694801b 0x6421681fc8033 0x21c0ea40198006 0x140dc80ed03d2)) (q (w 0x10600c800303fa 0x10400b843303f9 0x6600c84170006 0xa020c31911b1) (w 0x15341e640618a9a 0xb1203fc003085a 0x70415c4083800a 0x73c4294087800a))) (q (q (w 0xacc04b888d0706 0x12f41ed89d68113 0x79432881f106d6 0xfc1aa84a50a2e) (w 0xcec0448307045e 0x22c03584990322 0x3b40418071010e 0x1e9c35e870b000a)) (q (w 0x186c400885d136a 0x19fc07c86150c0e 0x199433086630daa 0x166c2a6858109d6) (w 0xc1db846f0676 0x1ac21982bc80d7 0xc0fe801900fe 0x1ae05281508033)))) (q (q (q (w 0x159c4fe82050949 0x1c600281b90006 0x1fe00281c10ce9 0x22c1b880730071) (w 0x63401d803500da 0x6e417382ad0696 0x38c0564039800a 0x22a4553403b814a)) (q (w 0x24a036c92b06ae 0x9ac01082650bc6 0x18542d9888112ca 0xe542568a3a80e7) (w 0x9c039861d0cca 0x10f41f18b49016a 0x41c36a80390cfe 0x1ebc15987410206))) (q (q (w 0xc04e87a706d2 0x1403086bd0032 0xe4c01c8198804f 0x2740308019087a) (w 0x6401381348073 0x9e03086bd0072 0x184c32182e500d9 0x16f42e285c70fd6)) (q (w 0x334059403986d2 0x9c2258319006e 0x159c19d858d0072 0x643d782b30e82) (w 0x1e44001809d0f4e 0x9e03087b700c2 0x8c424c80230451 0x1b5405d86bd055a)))))) (q (q (q (q (q (w 0xf84001802f0676 0x140308791004e 0x8e03087830852 0x8c013c12f08f5) (w 0x1401d402f8032 0xc1c1e781b2806f 0x18342de8357026a 0xcec36a8995031e)) (q (w 0x14173810b076e 0xe44a38a368073 0x6401180030216 0xbe030802f0676) (w 0x1e9c01183d50031 0x141c292403980c2 0x12f42e183e504e6 0xc7c02581350cfe))) (q (q (w 0x8d40f0803d00ae 0xeec2818025045a 0x27f4038822909e2 0xc2b380390932) (w 0x8c00c810b0372 0x14030802f0f6e 0x1dc424f80368047 0x145c56180531642)) (q (w 0x61c04c89f1006a 0x22ac1a180c503ee 0x163426787a70932 0x10a417380030ace) (w 0x8c15982ed00c2 0x1af40028019025e 0x1384011402580c2 0x9603080250f6e)))) (q (q (q (w 0x8c01280410005 0x3ec035808a805f 0x11fc4a489d3084e 0x12641fc80c500fe) (w 0xacc0e3870b000a 0x9400181590046 0x1843c1802f0f4e 0x960308783028e)) (q (w 0x19742de850702f9 0x1a419d810b026a 0x6401284cf0f4e 0x1ab200cc0610046) (w 0x7cc0ff820302be 0x1dc4011c00503ba 0x7cc1ff8037063a 0x643a981f90372))) (q (q (w 0x2aa012c00500c2 0x23418685cb022a 0x9244d484470886 0x92017c475067e) (w 0x1d4c0cf87a7099e 0x6600280610032 0x10ac00c402594f2 0x85429780488073)) (q (w 0xaac056800d0946 0x26bc0908991018e 0x1f4c40089351152 0x26141ab860d0c26) (w 0x22c001877d0676 0x640058037030e 0x128a006c0050372 0xd34155836d1496))))) (q (q (q (q (w 0xee00280030ace 0x1c34181826101e1 0xf8401d82e70d62 0xcac183800d0f02) (w 0xc2b381b90016 0x1ddc3a287410012 0x9401c80190862 0xe43bd84cf000a)) (q (w 0x1ba006c0190012 0x6e419583070676 0x10d4004869b0016 0x642188417002e) (w 0x10d4006868f000a 0x9e402440258032 0xe6002803f0436 0x9418384090019))) (q (q (w 0x6400581b90656 0xe43574025800a 0x10bc237875100be 0x943a5874706f2) (w 0xcac0c384310116 0xc0dc800b006e 0x1400c8009001a 0x1a6c42e8016804b)) (q (w 0x2421a8431082e 0xe6012800d0032 0xe4276843100a1 0x3400c80090676) (w 0x24014400d804a 0x3600c800d004a 0xb9c1c380330545 0x17c01786830d0a)))) (q (q (q (w 0x1a6c1bc846f06d2 0xc09e8a790d3a 0x7e418e84350012 0x14006801902d2) (w 0xdc011808a8007 0x7e418e81b907fe 0x8e002801902d2 0x1b42012c00d099e)) (q (w 0x41415482a300fa 0x1014012876701f2 0x5a421580090006 0x1400680190046) (w 0x34011801900ce 0xa8c03d80fc8007 0x19f43668aad034a 0x5c3c4806906f2))) (q (q (w 0x24218842b0eee 0x640b481f9063a 0x14001800d0046 0x34011801900ce) (w 0x200403b87028007 0x14056400d8c2a 0x6600280f2802f 0x752011c0050361)) (q (w 0x141734025800a 0xce00280e2805f 0x7e201bc00501e9 0x1410a4039800a) (w 0xf600282328077 0xa3201fc005102d 0x141474041800a 0x11600280448093)))))))) (q (q (q (q (q (q (q (w 0xac2025c0050559 0x141054051800a 0x1e002800680a7 0x2fa02bc0050171) (w 0x141694061800a 0x1b600282d480d7 0xb72037c0050545 0x140994071800a)) (q (w 0x1ee002824e80e7 0x86203ec0050489 0x14182407f800a 0x21e00283228107) (w 0xc9a044c0050649 0x140fa408d800a 0x24e0028168811f 0x7a2005c0050015))) (q (q (w 0x140154095800a 0x25e00281b68057 0xb6204cc00503e5 0x1410e409b800a) (w 0x176002805c813b 0x79a050c0050255 0x1407740a5800a 0x2a62d187ba800b)) (q (w 0xea203cc93700f1 0xc03c8003085a 0x2ae2a6894a80f3 0x19cc3f440ad8006) (w 0x2be00183450006 0x56c05b805b000d 0x9341a9801f0262 0x263c30685bd0f7a)))) (q (q (q (w 0x1d4c36a810308ea 0x177c03c8741015e 0xc40840078006 0xe1445e8054803f) (w 0x3c04580910772 0x2a0c0cb801d0042 0xad407c81070392 0x171c2d98a3f126a)) (q (w 0x86132833b0c0e 0x274c2a389670045 0xdd42338507096e 0x19941ca89dd1476) (w 0xdac1fc861d0c86 0x84440405587c6 0xf8c03280550c2a 0x153c33c8b570996))) (q (q (w 0x21f40438051031a 0xbc0258461007a 0x8600183f9139a 0xcec1a080150569) (w 0x19944b88220802b 0xc2c00a8607103e 0xcec4408357044a 0x56001854f0f2e)) (q (w 0x28ec0668043048d 0x4449a82b5056e 0x183430987d30fd6 0x12ac2a78797002a) (w 0x7c0108b57071a 0x1fa400189cd0676 0x252a00ac0030e82 0x4494401f8006))))) (q (q (q (q (w 0x9742f3881b026a 0x171c49a894d083a 0xc2c44082250c0e 0x1072000c33b06ae) (w 0x2552010c077129a 0x1ed420e84890cde 0x4403b8715019a 0xee41f940439002)) (q (w 0x65c00e800f0116 0xbc407c81071506 0x1543038a3f126a 0x63433f826500a6) (w 0x21f404380510366 0x564017804b08c2 0x8943dd87af07f2 0x1e7426187a7060e))) (q (q (w 0x198a007c0030676 0x220430380010086 0x82000c33b06ae 0x1af400086430cca) (w 0x1ebc4408357001e 0x600f833b0f6e 0x1c5406681ab087d 0xe52007c8010022)) (q (w 0x3e41f189dd10da 0xdac0c681350cfe 0x21f404380510366 0x3c35e8461007a) (w 0x186c2e08801126a 0x183430886130fa6 0xcec00f87bb0002 0x543a987af0f6e)))) (q (q (q (w 0x1e44e6874107f2 0xc1428003000e 0xf423080508003 0x42ef40078006) (w 0x18404540018006 0x26a41a240118106 0x2640508011060e 0x560018039139a)) (q (w 0x1bc01980370115 0x4a44e680990142 0x5a00ac0150006 0x1ba00bc037012e) (w 0x5c426808b0066 0x544e680990142 0x600180010072 0x75c0ee80450021))) (q (q (w 0xe404e80fd059e 0x414240118132 0x48c03740018006 0x28400b808b0066) (w 0x177a00ac0390132 0x1374000c0030002 0x9b43e18076803b 0x24d4007401f866e)) (q (w 0x184430987d30b82 0x41c300400f8c1a 0x99c03b801f0c7a 0xcec0078881066e) (w 0x1af403683ae801f 0x1ebc3ce8a0d001e 0x14842c8801d0ea6 0x177c00180010e82)))))) (q (q (q (q (q (w 0x273400a40018006 0xc14280030002 0xdc04b80248003 0x2007c0830116) (w 0x154c04040158856 0x400a80030ef2 0x1e7400d82508003 0x25444b40158006)) (q (w 0x42618014803b 0x1fa00fc0010962 0x17402280350076 0xf8c3b440218162) (w 0x1e9c01083eb0cfe 0x7400f846f0036 0x6c35180030002 0x1eda00ec001011a))) (q (q (w 0x4046801d0036 0x1b6400080150aa6 0x6c04640158002 0x45c0388044803b) (w 0x1a8c3a980a50136 0x54000808d003a 0x1140074015815a 0x3e04c81d703ba)) (q (w 0x5600080270029 0x243cf84c30f51 0x760058a090006 0x743cd84c30f49) (w 0x7600180150012 0x540018435109d 0x7e00086d9003a 0x75c20f87e50591)))) (q (q (q (w 0x1bc1bc805701f2 0xbc3ca87490072 0x2423785530006 0xde402f40218016) (w 0x154c00187950d6a 0x242378021004b 0x7c00e80150002 0x1427d81c4802b)) (q (w 0x15042a4809f0046 0xc01e8461000e 0x3433140058316 0x1435e88090cca) (w 0x1ebc23783b70daa 0x400d803f0f6e 0x1e001840a800b 0x1b5409c87591115))) (q (q (w 0x1e9c4e48071115a 0x714018802d000e 0x26c0448049008a 0x143a98039011e) (w 0x23400d86a3007e 0xc0008015027a 0x21438288de800b 0x20443dd400794ca)) (q (w 0x28c264400d8006 0x762378269062a 0x7e19e83350bcd 0x1704400892b000d) (w 0x1844309829f0fd6 0x261c2f382630c1a 0x7c00e846f06ca 0x1dbc23780a7003a))))) (q (q (q (q (w 0x9c00040078f5e 0x1a6a002c0ad000a 0x2421a86990986 0x13a00ec003000a) (w 0x1ea00fc00108de 0x24c034802b04ea 0x11bc3d4875501ae 0x10401440218012)) (q (w 0x8403380090b0a 0x54000801d003e 0x11bc012401f800a 0x2c24267867a8043) (w 0xcc4164824b04aa 0x1fc4018802d00b2 0xc1c0e280f9130a 0x15c00c804900de))) (q (q (w 0x24c010802f00d6 0x74097804d0072 0x54000846f082e 0xc00f80050012) (w 0x560c486a2800b 0x1200cc0750ea5 0x1e7a00ec001025a 0x7e001879d0e56)) (q (w 0x13043d381e31181 0x11bc04c800d0036 0x7400c801f000a 0x238a010c001082e) (w 0xc1c21787a700fa 0x54046809b0036 0x1af2011c27108de 0x3400d806d000e)))) (q (q (q (w 0x14842c880210046 0x105c00e8019000a 0x1e52003c0ad0002 0x360018009085e) (w 0xf8407e888b0055 0xe4007809d0592 0x10bc00580090e96 0x7429084170026)) (q (w 0x19c0008005000e 0x2e00380050a42 0x1c00585530019 0x1e1a002c001000a) (w 0x1e4400487890986 0xc002800100c6 0xc00287870aa6 0x421487788003))) (q (q (w 0x10c400f40058006 0x15340008005082e 0x1e2188000800b 0x1600180050f3a) (w 0x10a4000400b8a9e 0x3409d8782801b 0x2c00084850152 0x12006c0050aa6)) (q (w 0x10cc000400f8aa6 0x6600586a30027 0x6e0018099008d 0x105c00d800f0f75) (w 0x6e0058001001a 0x1bda008cab90021 0x59c30685bd1036 0x41419f89ff06ca))))))) (q (q (q (w 0x5c00886d508f2 0x1af414d87530072 0x115c039806d0476 0x424280a90b12) (w 0xc3b787af082e 0x64005801b001e 0x136c002400f801a 0x160008431001e)) (q (w 0x10c4002800b0f6d 0x292434c40058002 0x1f7433286070026 0x1d24004833b0f2a) (w 0x2c00680050f3a 0x10c402340098006 0x2c00684170002 0x154c004400f8006))) (q (q (w 0x4242800f0152 0x182c00640098016 0x26400b80110daa 0x4c00a80090072) (w 0x2c00084850152 0xc00284d5001a 0x380030156 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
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
  intro h16 h28 h32 h36 h44 h52 h58 h63 h64 h106 h108 h123 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695527 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1038 u116 116),(R u121 Z2106 121),Z3575⟩,⟨Z247,Z1224,Z2426,Z3916⟩,⟨Z517,(R u85 Z1490 85),Z2802,Z4008⟩,⟨Z771,Z1809,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4129⟩⟩,⟨⟨(R u1 Z40 1),Z1076,(R (R Z2196 u41 41) u59 59),Z3665⟩,⟨(R Z375 u16 16),Z1319,(R (R Z2588 u116 116) u122 122),Z3936⟩,⟨Z551,Z1536,Z2859,Z4029⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1894 101),Z3325,Z4148⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1132 21),Z2329,Z3763⟩,⟨(R u65 Z446 65),Z1373,(R u52 Z2648 52),Z3961⟩,⟨Z618,(R u63 Z1571 63),(R u121 Z2940 121),Z4051⟩,⟨Z929,Z1957,Z3434,Z929⟩⟩,⟨⟨(R u36 Z156 36),Z1182,(R u106 Z2374 106),Z3883⟩,⟨(R u106 Z492 106),Z1435,(R u52 (R u36 Z2666 36) 52),Z3985⟩,⟨(R Z697 u16 16),(R u37 (R u1 Z1672 1) 37),(R u121 Z3138 121),Z4088⟩,⟨Z972,(R u36 Z2028 36),Z3515,Z972⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1044 21),(R u108 (R u106 Z2147 106) 108),Z3602⟩,⟨Z288,(R Z1232 u96 96),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3921⟩,⟨Z521,(R u32 Z1501 32),(R u63 Z2811 63),Z4012⟩,⟨Z776,(R Z1814 u100 100),Z3304,Z4134⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1103 85),(R u108 (R u106 Z2250 106) 108),Z3716⟩,⟨Z400,(R Z1336 u122 122),(R (R Z2593 u116 116) u122 122),Z3941⟩,⟨Z557,Z1546,Z2888,Z4034⟩,⟨Z894,(R u101 (R Z1904 u69 69) 101),Z3337,Z4152⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1144 21),Z2344,Z3823⟩,⟨Z460,(R Z1389 u123 123),(R u52 Z2654 52),Z3968⟩,⟨Z647,Z1596,(R u121 Z2944 121),Z4057⟩,⟨Z936,(R u101 Z1986 101),Z3447,Z936⟩⟩,⟨⟨(R u36 Z161 36),(R u32 Z1193 32),Z2383,Z3897⟩,⟨(R u106 Z498 106),(R Z1442 u96 96),(R u101 (R u85 Z2736 85) 101),Z3991⟩,⟨Z718,(R u101 (R u65 Z1704 65) 101),(R (R Z3182 u61 61) u64 64),Z4092⟩,⟨Z983,Z2045,Z3522,Z983⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1062 85),(R u108 (R u106 Z2158 106) 108),Z3616⟩,⟨Z300,(R u121 Z1274 121),Z2469,Z3926⟩,⟨Z532,(R u32 Z1512 32),(R u63 Z2826 63),Z4018⟩,⟨Z808,(R u52 (R u36 Z1828 36) 52),(R (R Z3315 u96 96) u127 127),Z4138⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1109 85),(R u108 (R u106 Z2261 106) 108),Z3746⟩,⟨Z405,(R Z1340 u122 122),Z2613,Z3951⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1553,Z2901,Z4041⟩,⟨Z920,(R u37 Z1910 37),Z3384,Z4157⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1159 85),(R u106 Z2362 106),Z3854⟩,⟨Z473,(R Z1393 u123 123),(R u52 Z2658 52),Z3974⟩,⟨Z657,(R (R Z1604 u96 96) u127 127),(R u58 (R u57 Z2950 57) 58),Z4061⟩,⟨Z956,(R u101 Z1996 101),Z3454,Z956⟩⟩,⟨⟨Z178,(R u32 Z1200 32),Z2389,Z3902⟩,⟨(R u106 Z503 106),(R u21 Z1449 21),Z2753,Z3999⟩,⟨Z722,(R u106 Z1758 106),Z3200,Z4098⟩,⟨(R u52 Z1008 52),Z2052,Z3546,(R u52 Z1008 52)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1068 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3652⟩,⟨Z335,Z1288,(R u121 Z2516 121),Z3932⟩,⟨Z543,(R u32 Z1516 32),Z2842,Z4025⟩,⟨(R Z829 u96 96),(R u37 (R Z1888 u5 5) 37),Z3320,Z4143⟩⟩,⟨⟨Z87,Z1128,Z2276,Z3758⟩,⟨(R u1 Z417 1),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z2642 u116 116) u123 123),Z3956⟩,⟨(R u108 Z598 108),(R u32 Z1559 32),Z2909,Z4045⟩,⟨Z924,(R u101 Z1936 101),Z3420,Z4163⟩⟩,⟨⟨Z149,(R u85 Z1169 85),Z2370,Z3874⟩,⟨Z486,Z1428,(R u52 Z2662 52),Z3981⟩,⟨Z671,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z3052,Z4084⟩,⟨Z968,Z2009,Z3500,Z968⟩⟩,⟨⟨(R Z189 u100 100),Z1215,(R u63 Z2401 63),Z3910⟩,⟨Z512,(R u85 Z1481 85),Z2793,Z4003⟩,⟨(R Z748 u16 16),(R u36 Z1773 36),(R Z3209 u122 122),Z4125⟩,⟨Z1020,(R u121 (R u106 Z2093 106) 121),Z3566,Z1020⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z1039 u116 116),(R u121 Z2109 121),Z3577⟩,⟨(R Z270 u5 5),Z1227,(R Z2429 u127 127),Z3918⟩,⟨Z518,(R u85 Z1493 85),Z2803,Z4009⟩,⟨Z772,Z1810,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4130⟩⟩,⟨⟨(R u1 Z41 1),(R u21 Z1077 21),(R u108 Z2201 108),Z3666⟩,⟨(R Z379 u16 16),Z1325,(R (R Z2589 u116 116) u122 122),Z3937⟩,⟨Z554,Z1543,Z2869,Z4030⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1895 101),Z3327,Z4149⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1133 21),Z2332,Z3764⟩,⟨(R u65 Z447 65),Z1375,(R u52 (R u36 Z2650 36) 52),Z3962⟩,⟨(R Z643 u5 5),(R u63 Z1572 63),(R u121 Z2941 121),Z4052⟩,⟨Z930,Z1958,Z3436,Z930⟩⟩,⟨⟨Z158,(R u32 Z1187 32),Z2375,Z3885⟩,⟨(R u106 Z495 106),Z1436,(R u52 (R u36 Z2667 36) 52),Z3986⟩,⟨Z698,(R u101 (R u65 Z1692 65) 101),(R u121 Z3150 121),Z4089⟩,⟨Z980,(R u36 Z2029 36),Z3517,Z980⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 (R Z1059 u5 5) 21),(R u106 Z2152 106),Z3613⟩,⟨Z290,(R u121 Z1265 121),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3922⟩,⟨Z522,(R u32 Z1503 32),(R u63 Z2815 63),Z4013⟩,⟨Z804,(R Z1815 u100 100),Z3307,Z4135⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1104 85),(R u108 (R u106 Z2252 106) 108),Z3719⟩,⟨Z401,(R Z1337 u122 122),Z2594,Z3943⟩,⟨Z558,(R Z1547 u96 96),Z2889,Z4036⟩,⟨Z898,Z1905,Z3339,Z4154⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1156 85),Z2345,Z3825⟩,⟨Z462,(R Z1390 u123 123),(R u52 (R u36 Z2655 36) 52),Z3971⟩,⟨Z648,(R (R Z1601 u96 96) u127 127),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4058⟩,⟨Z941,(R u101 Z1987 101),Z3449,Z941⟩⟩,⟨⟨Z172,(R u32 Z1196 32),(R u63 Z2385 63),Z3899⟩,⟨(R u106 Z500 106),(R Z1443 u96 96),(R u101 (R u85 Z2742 85) 101),Z3992⟩,⟨Z719,Z1712,Z3193,Z4095⟩,⟨Z985,Z2046,Z3524,Z985⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1064 85),(R u106 Z2161 106),Z3618⟩,⟨(R Z326 u5 5),(R u121 Z1277 121),(R u108 Z2478 108),Z3927⟩,⟨Z538,(R u32 Z1513 32),Z2829,Z4020⟩,⟨Z812,(R u52 (R u36 Z1837 36) 52),Z3317,Z4139⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1110 85),(R u108 (R u106 Z2262 106) 108),Z3747⟩,⟨Z406,Z1341,Z2636,Z3952⟩,⟨(R (R Z589 u28 28) u44 44),(R u32 Z1554 32),(R Z2906 u116 116),Z4042⟩,⟨Z921,(R u101 Z1932 101),Z3399,Z4158⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1166 85),Z2365,Z3861⟩,⟨Z476,Z1422,(R u52 (R u36 Z2659 36) 52),Z3977⟩,⟨Z660,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u58 (R u57 Z2951 57) 58),Z4062⟩,⟨Z959,(R u101 Z1997 101),Z3458,Z959⟩⟩,⟨⟨Z179,(R u32 Z1202 32),(R u63 Z2390 63),Z3905⟩,⟨(R u106 Z504 106),(R u21 Z1461 21),Z2790,Z4000⟩,⟨Z723,(R Z1761 u100 100),(R Z3205 u122 122),Z4099⟩,⟨(R Z1010 u28 28),Z2053,Z3547,(R Z1010 u28 28)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1069 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3654⟩,⟨Z336,Z1305,Z2537,Z3933⟩,⟨Z544,Z1525,Z2851,Z4026⟩,⟨Z830,(R u101 Z1889 101),Z3321,Z4144⟩⟩,⟨⟨Z88,Z1129,(R u37 Z2285 37),Z3759⟩,⟨(R u65 Z434 65),(R (R Z1366 u28 28) u59 59),(R (R Z2644 u116 116) u123 123),Z3957⟩,⟨(R u108 Z600 108),(R u63 (R u32 Z1560 32) 63),(R Z2910 u116 116),Z4046⟩,⟨Z925,(R u101 Z1937 101),Z3427,Z4165⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1170 85),Z2371,Z3875⟩,⟨Z488,Z1429,(R u52 (R u36 Z2663 36) 52),Z3982⟩,⟨Z690,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u108 Z3097 108),Z4085⟩,⟨Z969,Z2011,Z3505,Z969⟩⟩,⟨⟨(R Z191 u100 100),Z1218,Z2412,Z3911⟩,⟨Z513,(R u85 Z1482 85),Z2794,Z4004⟩,⟨(R Z749 u16 16),(R u36 Z1774 36),(R Z3210 u122 122),Z4126⟩,⟨Z1023,(R u121 (R u106 Z2096 106) 121),Z3569,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1040 u116 116),(R u108 (R u106 Z2144 106) 108),Z3578⟩,⟨Z284,(R Z1229 u96 96),Z2435,Z3919⟩,⟨Z519,Z1496,Z2804,Z4010⟩,⟨Z773,Z1811,Z3301,Z4131⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1078 21),(R u108 Z2205 108),Z3668⟩,⟨Z391,Z1328,(R (R Z2591 u116 116) u122 122),Z3938⟩,⟨Z555,Z1544,(R Z2883 u64 64),Z4031⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1896 101),Z3328,Z4150⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1140 21),Z2333,Z3800⟩,⟨Z455,Z1378,(R u52 Z2652 52),Z3963⟩,⟨(R Z644 u5 5),(R u63 Z1573 63),(R u121 Z2942 121),Z4055⟩,⟨Z932,(R u37 Z1961 37),Z3437,Z932⟩⟩,⟨⟨(R u36 Z159 36),(R u32 Z1190 32),Z2379,Z3886⟩,⟨Z496,Z1440,(R u52 Z2669 52),Z3989⟩,⟨Z701,(R u101 (R u65 Z1698 65) 101),(R Z3155 u127 127),Z4090⟩,⟨Z981,(R u36 Z2030 36),Z3519,Z981⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1060 85),(R u108 (R u106 Z2154 106) 108),Z3614⟩,⟨Z293,(R u121 Z1268 121),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3923⟩,⟨Z528,(R u32 Z1504 32),(R u63 Z2823 63),Z4014⟩,⟨Z805,(R u52 (R u36 Z1824 36) 52),(R (R Z3313 u96 96) u127 127),Z4136⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1106 85),(R u108 (R u106 Z2253 106) 108),Z3722⟩,⟨Z403,(R Z1338 u122 122),(R u52 Z2600 52),Z3944⟩,⟨Z560,(R Z1548 u96 96),Z2894,Z4037⟩,⟨Z901,(R u37 Z1907 37),Z3341,Z4155⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1157 85),(R Z2354 u42 42),Z3829⟩,⟨Z470,(R Z1391 u123 123),(R u52 Z2656 52),Z3972⟩,⟨Z650,(R (R Z1602 u96 96) u127 127),(R u58 (R u57 Z2947 57) 58),Z4059⟩,⟨Z944,(R u101 Z1988 101),Z3451,Z944⟩⟩,⟨⟨Z173,(R u32 Z1197 32),Z2387,Z3900⟩,⟨(R u106 Z501 106),(R Z1445 u96 96),(R u101 (R u85 Z2745 85) 101),Z3997⟩,⟨Z720,(R u106 Z1755 106),Z3198,Z4096⟩,⟨Z988,Z2047,Z3525,Z988⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1065 85),(R (R u106 Z2168 106) u122 122),Z3619⟩,⟨Z331,(R u121 Z1280 121),(R u108 Z2480 108),Z3930⟩,⟨Z539,(R u32 Z1514 32),Z2838,Z4021⟩,⟨Z814,(R (R u36 Z1840 36) u44 44),Z3318,Z4141⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1111 85),(R u108 (R u106 Z2265 106) 108),Z3749⟩,⟨(R u1 Z408 1),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2639,Z3953⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u63 (R u32 Z1557 32) 63),(R Z2907 u116 116),Z4043⟩,⟨Z922,(R u101 Z1934 101),Z3412,Z4159⟩⟩,⟨⟨Z139,(R u85 Z1167 85),(R u106 Z2366 106),Z3866⟩,⟨(R Z481 u42 42),Z1423,(R u52 Z2660 52),Z3978⟩,⟨(R Z669 u69 69),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u58 (R u57 Z2953 57) 58),Z4063⟩,⟨Z962,(R u101 Z1998 101),Z3465,Z962⟩⟩,⟨⟨Z181,Z1205,(R u63 Z2392 63),Z3908⟩,⟨(R u106 Z505 106),(R u85 Z1475 85),Z2791,Z4001⟩,⟨Z724,Z1765,(R Z3206 u122 122),Z4100⟩,⟨Z1016,Z2057,Z3563,Z1016⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1073 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3660⟩,⟨Z344,(R (R Z1309 u25 25) u28 28),Z2541,Z3934⟩,⟨Z546,Z1532,(R Z2856 u127 127),Z4027⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1890 101),Z3322,Z4145⟩⟩,⟨⟨(R u1 Z89 1),(R u21 Z1130 21),(R u101 Z2317 101),Z3760⟩,⟨(R u65 Z437 65),Z1369,(R (R Z2645 u116 116) u123 123),Z3958⟩,⟨(R u108 Z601 108),(R u63 (R u32 Z1562 32) 63),(R Z2911 u116 116),Z4047⟩,⟨Z927,(R u101 Z1938 101),Z3432,Z927⟩⟩,⟨⟨Z152,(R u85 Z1171 85),(R u106 Z2372 106),Z3880⟩,⟨(R u106 Z489 106),Z1430,(R u52 (R u36 Z2664 36) 52),Z3983⟩,⟨(R Z692 u16 16),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4086⟩,⟨Z970,(R u36 Z2016 36),Z3506,Z970⟩⟩,⟨⟨(R Z192 u100 100),Z1220,Z2417,Z3914⟩,⟨Z515,(R u85 Z1487 85),Z2796,Z4005⟩,⟨Z756,Z1785,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4127⟩,⟨Z1036,(R u121 (R u106 Z2100 106) 121),Z3570,Z1036⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1041 u116 116),(R u108 (R u106 Z2145 106) 108),Z3579⟩,⟨Z287,(R Z1230 u96 96),(R (R Z2456 u44 44) u64 64),Z3920⟩,⟨Z520,Z1500,Z2806,Z4011⟩,⟨Z775,(R Z1813 u100 100),Z3302,Z4133⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1080 21),(R Z2222 u123 123),Z3670⟩,⟨Z396,Z1331,(R Z2592 u122 122),Z3940⟩,⟨Z556,Z1545,Z2887,Z4032⟩,⟨Z883,(R u101 Z1898 101),Z3333,Z4151⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1142 21),Z2343,Z3820⟩,⟨Z459,Z1384,(R u52 (R u36 Z2653 36) 52),Z3964⟩,⟨Z645,Z1591,(R u121 Z2943 121),Z4056⟩,⟨Z934,(R u101 Z1985 101),Z3439,Z934⟩⟩,⟨⟨(R u36 Z160 36),(R u32 Z1191 32),Z2382,Z3896⟩,⟨Z497,(R Z1441 u96 96),(R u37 (R u21 Z2716 21) 37),Z3990⟩,⟨Z703,(R u101 (R u65 Z1703 65) 101),Z3158,Z4091⟩,⟨Z982,Z2031,Z3521,Z982⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1061 85),(R u108 (R u106 Z2156 106) 108),Z3615⟩,⟨(R Z298 u69 69),(R u121 Z1271 121),(R u108 Z2467 108),Z3924⟩,⟨Z531,(R u32 Z1511 32),(R u63 Z2824 63),Z4017⟩,⟨Z807,(R u36 Z1825 36),(R (R Z3314 u96 96) u127 127),Z4137⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1107 85),(R u108 Z2255 108),Z3724⟩,⟨Z404,(R Z1339 u122 122),(R u52 Z2604 52),Z3945⟩,⟨Z565,(R Z1550 u96 96),Z2900,Z4040⟩,⟨Z903,(R u37 Z1909 37),Z3378,Z4156⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1158 85),(R u106 Z2361 106),Z3830⟩,⟨Z471,(R Z1392 u123 123),(R u52 (R u36 Z2657 36) 52),Z3973⟩,⟨Z651,(R (R Z1603 u96 96) u127 127),(R u58 (R u57 Z2948 57) 58),Z4060⟩,⟨Z945,(R u101 Z1995 101),Z3452,Z945⟩⟩,⟨⟨Z175,(R u32 Z1199 32),(R u63 Z2388 63),Z3901⟩,⟨Z502,(R Z1446 u96 96),(R u101 (R u85 Z2746 85) 101),Z3998⟩,⟨Z721,(R u106 Z1756 106),Z3199,Z4097⟩,⟨Z989,Z2051,Z3545,Z989⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1066 85),Z2170,Z3620⟩,⟨Z334,Z1282,Z2485,Z3931⟩,⟨Z541,(R u32 Z1515 32),Z2839,Z4024⟩,⟨(R Z826 u96 96),(R u37 Z1873 37),Z3319,Z4142⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1112 85),(R u108 (R Z2274 u100 100) 108),Z3756⟩,⟨(R u1 Z411 1),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z2641 u116 116) u123 123),Z3954⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u32 Z1558 32),(R Z2908 u116 116),Z4044⟩,⟨Z923,(R u101 Z1935 101),Z3417,Z4162⟩⟩,⟨⟨Z141,(R u85 Z1168 85),(R u106 Z2367 106),Z3868⟩,⟨(R Z484 u42 42),Z1424,(R u52 (R u36 Z2661 36) 52),Z3979⟩,⟨(R Z670 u69 69),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u58 (R u57 Z2955 57) 58),Z4083⟩,⟨Z967,(R u101 Z2000 101),Z3467,Z967⟩⟩,⟨⟨Z184,Z1214,(R u63 Z2394 63),Z3909⟩,⟨Z506,(R u85 Z1478 85),Z2792,Z4002⟩,⟨(R Z747 u16 16),(R u36 Z1770 36),(R Z3207 u122 122),Z4124⟩,⟨Z1017,(R Z2058 u100 100),Z3564,Z1017⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 (R Z1075 u69 69) 85),(R (R Z2195 u44 44) u59 59),Z3663⟩,⟨Z346,Z1315,Z2586,Z3935⟩,⟨Z550,Z1533,(R Z2858 u127 127),Z4028⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1891 101),Z3323,Z4146⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1131 21),Z2325,Z3762⟩,⟨(R u65 Z443 65),Z1372,(R Z2646 u123 123),Z3959⟩,⟨Z612,(R u63 (R u32 Z1563 32) 63),(R u121 Z2939 121),Z4048⟩,⟨Z928,(R u101 Z1941 101),Z3433,Z928⟩⟩,⟨⟨Z155,Z1180,(R u106 Z2373 106),Z3881⟩,⟨Z491,Z1434,(R u52 Z2665 52),Z3984⟩,⟨(R Z694 u16 16),Z1659,(R u121 Z3137 121),Z4087⟩,⟨Z971,(R u36 Z2022 36),Z3512,Z971⟩⟩,⟨⟨(R Z193 u100 100),Z1221,Z2421,Z3915⟩,⟨Z516,(R u85 Z1488 85),Z2797,Z4006⟩,⟨Z762,Z1808,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4128⟩,⟨(R Z1037 u116 116),(R u121 Z2102 121),Z3572,(R Z1037 u116 116)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
