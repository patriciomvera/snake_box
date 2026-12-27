import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2715732 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 55530505183301) (lf 1126034062429536434) (lf 125358687682646)) (node (lf 99516339658901) (lf 62128917192781) (lf 141303956250849) (lf 99516339658901)) (node (lf 1351717) (lf 139103322218701) (lf 3178833) (lf 1351717)) (node (lf 12148170899) (lf 136904835899593) (lf 116557896908816) (lf 12148170899))) (node (node (lf 1543577607) (lf 47834058006599) (lf 16712106216) (lf 2064508)) (node (lf 10330320810210796666888) (lf 14295916691) (lf 3547567) (lf 10330320810210796666888)) (node (lf 15637717129) (lf 52232641437727) (lf 3408225) (lf 15637717129)) (node (lf 1556646) (lf 132507057823917) (lf 139648178307096) (lf 1556646))) (node (node (lf 87420906365063) (lf 1044949476249731208) (lf 1711436586065690684) (lf 87420906365063)) (node (lf 8117414157133615939732) (lf 1540282755446358086) (lf 3522847) (lf 8117414157133615939732)) (node (lf 12685025453) (lf 1585320401457348688) (lf 3285391) (lf 12685025453)) (node (lf 4094074909) (lf 131957436039342) (lf 117658348077086) (lf 4094074909))) (node (node (lf 46731190509587) (lf 15906480325) (lf 1720444884026638398) (lf 46731190509587)) (node (lf 2214846481) (lf 53332555816989) (lf 3522881) (lf 2214846481)) (node (lf 16040452239) (lf 13134568226422340206660) (lf 3375485) (lf 16040452239)) (node (lf 8523341883) (lf 1007715) (lf 116561655005256) (lf 8523341883)))) (node (node (node (lf 9798992004) (lf 55531042086981) (lf 16712114357) (lf 139652339056726)) (node (lf 117110136316053) (lf 62128917192721) (lf 3162371) (lf 117110136316053)) (node (lf 12148121765) (lf 9298154428528259072156) (lf 3473749) (lf 12148121765)) (node (lf 4094074901) (lf 16712081641) (lf 136349106503696) (lf 4094074901))) (node (node (lf 11208351879) (lf 118210990497927) (lf 8389615707) (lf 139654083887216)) (node (lf 10738671752) (lf 51132995510293) (lf 3178773) (lf 10738671752)) (node (lf 127555161342088) (lf 140202833862863) (lf 3514795) (lf 127555161342088)) (node (lf 8120606745) (lf 139104127590605) (lf 116558702215196) (lf 8120606745))) (node (node (lf 927837191354310790) (lf 1794253) (lf 141304224653501) (lf 927837191354310790)) (node (lf 86441664369572614550798350) (lf 14899929298) (lf 3326251) (lf 86441664369572614550798350)) (node (lf 15906349229) (lf 1585320401323032608) (lf 3482023) (lf 15906349229)) (node (lf 68723570810925) (lf 62129856946225) (lf 131951999451166) (lf 68723570810925))) (node (node (lf 29139004465157) (lf 7449747535) (lf 1153061709118423230) (lf 29139004465157)) (node (lf 6509830173) (lf 68725987057749) (lf 3342661) (lf 6509830173)) (node (lf 3288702993) (lf 9003074085041039229124) (lf 3473789) (lf 3288702993)) (node (lf 12819325087) (lf 811059) (lf 1638472) (lf 12819325087)))) (node (node (node (lf 2483134469) (lf 125907840344261) (lf 16443547861) (lf 139653010145376)) (node (lf 6641530511650192507012) (lf 132506252353737) (lf 3252619) (lf 6641530511650192507012)) (node (lf 99517413499013) (lf 69825498701911) (lf 3408215) (lf 99517413499013)) (node (lf 846776247694688404) (lf 1941613) (lf 109961363914776) (lf 846776247694688404))) (node (node (lf 40133852274697) (lf 1646665) (lf 17114833147) (lf 40133852274697)) (node (lf 120407194837147) (lf 12544200348022960848916) (lf 3277079) (lf 120407194837147)) (node (lf 1532077) (lf 122609976598687) (lf 3375461) (lf 1532077)) (node (lf 12819325083) (lf 1135037413527748780) (lf 1277980) (lf 12819325083))) (node (node (lf 1543675923) (lf 6241787981) (lf 9445872513900345000124) (lf 1543675923)) (node (lf 999887088878043278) (lf 6376104027) (lf 3424565) (lf 999887088878043278)) (node (lf 7449468943) (lf 1153045214564843680) (lf 3408249) (lf 7449468943)) (node (lf 139100906021021) (lf 13577312605488510992432) (lf 109963242962996) (lf 139100906021021))) (node (node (lf 83417800140907063963435012) (lf 14966972615) (lf 141304359002353) (lf 83417800140907063963435012)) (node (lf 88521357631641) (lf 51132995575837) (lf 3424585) (lf 88521357631641)) (node (lf 16174686383) (lf 1908841) (lf 3383707) (lf 16174686383)) (node (lf 17114325151) (lf 2007267) (lf 117661971955796) (lf 17114325151)))) (node (node (node (lf 13221568645) (lf 954875284611965060) (lf 25233924200) (lf 138553766936676)) (node (lf 47830836371463) (lf 6107619411) (lf 3350935) (lf 47830836371463)) (node (lf 11745419399) (lf 69825498701855) (lf 3178845) (lf 11745419399)) (node (lf 1098981675319459988) (lf 68726792429645) (lf 1245208) (lf 1098981675319459988))) (node (node (lf 10268844169) (lf 12101532530700077023240) (lf 17114816699) (lf 10268844169)) (node (lf 1286173) (lf 1098999269653364884) (lf 3293467) (lf 1286173)) (node (lf 3288703013) (lf 8265145767599913156766) (lf 3506533) (lf 3288703013)) (node (lf 8389107771) (lf 1648379043718479918) (lf 139648446742556) (lf 8389107771))) (node (node (lf 14161191059) (lf 7315496973) (lf 2089087) (lf 14161191059)) (node (lf 1318945) (lf 14967070875) (lf 3375425) (lf 1318945)) (node (lf 11745419407) (lf 59930162520133) (lf 3506553) (lf 11745419407)) (node (lf 139100905906333) (lf 8892402629997261095088) (lf 1474612) (lf 139100905906333))) (node (node (lf 99516339626131) (lf 1712209) (lf 141304358904033) (lf 99516339626131)) (node (lf 88521223381137) (lf 139103322218715) (lf 3244363) (lf 88521223381137)) (node (lf 1080961229026328720) (lf 66528037642313) (lf 3539327) (lf 1080961229026328720)) (node (lf 516129) (lf 2056371) (lf 131955623329876) (lf 516129))))) (node (node (node (node (lf 1106053) (lf 55531042054213) (lf 16980582645) (lf 1753174)) (node (lf 117108525703317) (lf 62128917192777) (lf 1157564759124345056) (lf 117108525703317)) (node (lf 55528894341157) (lf 139103053717709) (lf 3375445) (lf 55528894341157)) (node (lf 1532083) (lf 16712016101) (lf 125353990062096) (lf 1532083))) (node (node (lf 1543626759) (lf 47833655336967) (lf 17181909224) (lf 2080894)) (node (lf 87971199090824) (lf 14698602707) (lf 3383707) (lf 87971199090824)) (node (lf 96768164659336) (lf 69825364418591) (lf 3440993) (lf 96768164659336)) (node (lf 12752142502) (lf 139104396091597) (lf 86871887822876) (lf 12752142502))) (node (node (lf 96217938927759) (lf 745549) (lf 1711436586065559612) (lf 96217938927759)) (node (lf 8117414157133615890572) (lf 1540282755446358038) (lf 3309861) (lf 8117414157133615890572)) (node (lf 15906250925) (lf 1585320401457348640) (lf 3375473) (lf 15906250925)) (node (lf 8389107765) (lf 139654017433774) (lf 123155906297886) (lf 8389107765))) (node (node (lf 46732801122323) (lf 15906611405) (lf 141304358756543) (lf 46732801122323)) (node (lf 53328528793617) (lf 68725718605909) (lf 3547567) (lf 53328528793617)) (node (lf 1450033) (lf 13134568226422340206628) (lf 3391869) (lf 1450033)) (node (lf 8523341871) (lf 1007699) (lf 117661166649416) (lf 8523341871)))) (node (node (node (lf 1089541) (lf 55531042021381) (lf 16980549861) (lf 125359358771296)) (node (lf 99516339626117) (lf 101553901283135817486237712) (lf 3187075) (lf 99516339626117)) (node (lf 15369347237) (lf 1826911) (lf 3490133) (lf 15369347237)) (node (lf 3557072917) (lf 16175145161) (lf 85772107743256) (lf 3557072917))) (node (node (lf 13356032135) (lf 118211393151111) (lf 8389615675) (lf 138555109113976)) (node (lf 87971199090824) (lf 1531274456545771588) (lf 3326229) (lf 87971199090824)) (node (lf 127555161325704) (lf 140202699612375) (lf 3539297) (lf 127555161325704)) (node (lf 991257) (lf 139104127590573) (lf 117658213859356) (lf 991257))) (node (node (lf 6493974569610265067656) (lf 1794255) (lf 139104127525053) (lf 6493974569610265067656)) (node (lf 86441664369572614550765582) (lf 14430126278) (lf 3195187) (lf 86441664369572614550765582)) (node (lf 15906218125) (lf 141302345490653) (lf 3359091) (lf 15906218125)) (node (lf 68723570810909) (lf 62129856716849) (lf 136350046027806) (lf 68723570810909))) (node (node (lf 46731190509573) (lf 7449731143) (lf 1153061708313116862) (lf 46731190509573)) (node (lf 2214797329) (lf 53332555767837) (lf 3227975) (lf 2214797329)) (node (lf 7583703085) (lf 9003074085041039229092) (lf 3506557) (lf 7583703085)) (node (lf 17114325179) (lf 679987) (lf 131954818023496) (lf 17114325179)))) (node (node (node (lf 2483200005) (lf 125908377215173) (lf 16443547829) (lf 1867876)) (node (lf 7822122132367603810436) (lf 1728595) (lf 3293443) (lf 7822122132367603810436)) (node (lf 125906229436549) (lf 53332690001951) (lf 3424599) (lf 125906229436549)) (node (lf 1098981675319574692) (lf 68727060930661) (lf 116558433779736) (lf 1098981675319574692))) (node (node (lf 9731907719) (lf 44535120453701) (lf 16980599003) (lf 9731907719)) (node (lf 102814874558611) (lf 1531274456545656852) (lf 3293463) (lf 102814874558611)) (node (lf 1532079) (lf 140202699579551) (lf 3391845) (lf 1532079)) (node (lf 16845889723) (lf 1957999) (lf 131951865233436) (lf 16845889723))) (node (node (lf 3422724115) (lf 6241755205) (lf 9445872513899808129212) (lf 3422724115)) (node (lf 999903581619609754) (lf 8255152219) (lf 3506485) (lf 999903581619609754)) (node (lf 11879702695) (lf 23757357155) (lf 3424633) (lf 11879702695)) (node (lf 103915996946589) (lf 13577312605488242360368) (lf 116560312827956) (lf 103915996946589))) (node (node (lf 86321931657363) (lf 16040714439) (lf 141304359002337) (lf 86321931657363)) (node (lf 88521357631633) (lf 68725718556701) (lf 3490121) (lf 88521357631633)) (node (lf 11879686289) (lf 66528037642341) (lf 3408255) (lf 11879686289)) (node (lf 1144019321196232862) (lf 2007251) (lf 123159530176596) (lf 1144019321196232862)))) (node (node (node (lf 11074183301) (lf 1026932878649892996) (lf 140754200461544) (lf 139653278580836)) (node (lf 10256524826167014998022) (lf 5839151123) (lf 3416479) (lf 10256524826167014998022)) (node (lf 1368199) (lf 69825364451415) (lf 3277149) (lf 1368199)) (node (lf 12752142502) (lf 13429734148748914294828) (lf 131951596797976) (lf 12752142502))) (node (node (lf 13490135177) (lf 12101532530700077006856) (lf 2072701) (lf 13490135177)) (node (lf 51129237069845) (lf 1098995421161226388) (lf 3326235) (lf 51129237069845)) (node (lf 3020201997) (lf 9371954918371161129118) (lf 3309933) (lf 3020201997)) (node (lf 68723570860085) (lf 140203907735759) (lf 98966650126366) (lf 68723570860085))) (node (node (lf 945853788618653843) (lf 14027432133) (lf 1720444884832075870) (lf 945853788618653843)) (node (lf 2214846493) (lf 9224371956933029675162) (lf 3408193) (lf 2214846493)) (node (lf 16040452263) (lf 59930162520101) (lf 3539321) (lf 16040452263)) (node (lf 851282596235411612) (lf 9445818464107209818288) (lf 131953475846196) (lf 851282596235411612))) (node (node (lf 117108525670547) (lf 53331750412361) (lf 141304224751857) (lf 117108525670547)) (node (lf 123705863938201) (lf 139103053766869) (lf 3260747) (lf 123705863938201)) (node (lf 1378133375302656018) (lf 136905372803301) (lf 83572547584016) (lf 1378133375302656018)) (node (lf 1441185969645944864) (lf 1859795) (lf 136353669906516) (lf 1441185969645944864))))) (node (node (node (node (lf 1204357) (lf 46734143692805) (lf 16712114405) (lf 131955757547606)) (node (lf 99516071190661) (lf 53331750363153) (lf 1157564758855909600) (lf 99516071190661)) (node (lf 55528894275589) (lf 139103053717661) (lf 3391829) (lf 55528894275589)) (node (lf 1466515) (lf 15638241481) (lf 1179664) (lf 1466515))) (node (node (lf 4764917767) (lf 1468216364308684806) (lf 2056315) (lf 136355548954736)) (node (lf 10738671764) (lf 14430134419) (lf 3178765) (lf 10738671764)) (node (lf 127555161342116) (lf 123710025162959) (lf 3473761) (lf 127555161342116)) (node (lf 434201) (lf 139104396091565) (lf 98966515908636) (lf 434201))) (node (node (lf 113810124972175) (lf 181425459019852) (lf 14020088513050138345532) (lf 113810124972175)) (node (lf 1302559) (lf 1540278906820018198) (lf 3244331) (lf 1302559)) (node (lf 12684992677) (lf 12986944728738600452128) (lf 3408241) (lf 12684992677)) (node (lf 8389107757) (lf 1974385) (lf 125354929586206) (lf 8389107757))) (node (node (lf 46731190542357) (lf 15906480269) (lf 1153061709118554334) (lf 46731190542357)) (node (lf 6509830175) (lf 51133398294557) (lf 3178821) (lf 6509830175)) (node (lf 3288719377) (lf 13134550210374361710628) (lf 3416479) (lf 3288719377)) (node (lf 8523341855) (lf 1007667) (lf 123158724870216) (lf 8523341855)))) (node (node (node (lf 872488965) (lf 11953940561512800755716) (lf 16980549845) (lf 1835104)) (node (lf 117110136348821) (lf 132506252353743) (lf 3195139) (lf 117110136348821)) (node (lf 12148056197) (lf 53332690034775) (lf 3539285) (lf 12148056197)) (node (lf 11363464594523139899412) (lf 16712016073) (lf 86871619387416) (lf 11363464594523139899412))) (node (node (lf 1122313) (lf 113263121064070) (lf 8523833435) (lf 139654620758136)) (node (lf 10404369013426366930962) (lf 1531274456545771540) (lf 3211543) (lf 10404369013426366930962)) (node (lf 163831125229612) (lf 122610245099679) (lf 3309923) (lf 163831125229612)) (node (lf 12819341499) (lf 139104127393965) (lf 123155772080156) (lf 12819341499))) (node (node (lf 7674638256168252850312) (lf 14631420108) (lf 9445872513900345131228) (lf 7674638256168252850312)) (node (lf 122608365609119) (lf 14899929286) (lf 3309875) (lf 122608365609119)) (node (lf 7449485359) (lf 141302345490593) (lf 3252619) (lf 7449485359)) (node (lf 103916399665309) (lf 62129722499121) (lf 138549069316126) (lf 103916399665309))) (node (node (lf 46732801187861) (lf 14027448519) (lf 1148555359906676926) (lf 46732801187861)) (node (lf 6509830169) (lf 68725987057693) (lf 3342663) (lf 6509830169)) (node (lf 7583703057) (lf 8707908163813707907236) (lf 3539325) (lf 7583703057)) (node (lf 12819226783) (lf 1666398938913718322) (lf 138551887888456) (lf 12819226783)))) (node (node (node (lf 4630683653) (lf 125908377247941) (lf 16443416757) (lf 131956697071716)) (node (lf 47830836387863) (lf 5839167571) (lf 3318163) (lf 47830836387863)) (node (lf 1026919682631049348) (lf 69825498701903) (lf 3490135) (lf 1026919682631049348)) (node (lf 1098981675319574676) (lf 62129722662989) (lf 123155503644696) (lf 1098981675319574676))) (node (node (lf 10268778631) (lf 12101532530700077023300) (lf 16980598971) (lf 10268778631)) (node (lf 981886983952629915) (lf 1098999269653364932) (lf 3326231) (lf 981886983952629915)) (node (lf 12483674284) (lf 140202699514015) (lf 3424613) (lf 12483674284)) (node (lf 1548349) (lf 69826572574799) (lf 136349911810076) (lf 1548349))) (node (node (lf 10403094675) (lf 7315497029) (lf 9335178535360133824700) (lf 10403094675)) (node (lf 999903581619609742) (lf 14967070931) (lf 3522869) (lf 999903581619609742)) (node (lf 12819243183) (lf 1868003) (lf 3449251) (lf 12819243183)) (node (lf 139100905971885) (lf 13577312604388730732592) (lf 123157382692916) (lf 139100905971885))) (node (node (lf 99516071190675) (lf 16040845519) (lf 141304358969585) (lf 99516071190675)) (node (lf 88521357598865) (lf 105181121531399715726917660) (lf 3162443) (lf 88521357598865)) (node (lf 16174686381) (lf 62129454227529) (lf 3441023) (lf 16174686381)) (node (lf 516157) (lf 2007219) (lf 125358553464916) (lf 516157)))) (node (node (node (lf 13221666949) (lf 1026937276964839556) (lf 140754200461544) (lf 1966192)) (node (lf 1253401) (lf 14430150867) (lf 3449251) (lf 1253401)) (node (lf 11208532105) (lf 52232909938719) (lf 3318163) (lf 11208532105)) (node (lf 1556658) (lf 13429788191944442740780) (lf 136349643374616) (lf 1556658))) (node (node (lf 9887797121270329483268) (lf 1044945627757707400) (lf 68727732019293) (lf 9887797121270329483268)) (node (lf 85837127663781805736230924) (lf 1098999269653250196) (lf 3522845) (lf 85837127663781805736230924)) (node (lf 7315234853) (lf 9371950412022486253726) (lf 3211631) (lf 7315234853)) (node (lf 68723570860061) (lf 140203907735727) (lf 109961766567966) (lf 68723570860061))) (node (node (lf 1220629) (lf 14832771277) (lf 1720444884832075838) (lf 1220629)) (node (lf 53328528793629) (lf 1810525) (lf 3473729) (lf 53328528793629)) (node (lf 12819226767) (lf 55531981545509) (lf 3187075) (lf 12819226767)) (node (lf 1135011022429847708) (lf 9445818464106941382832) (lf 138550545711156) (lf 1135011022429847708))) (node (node (lf 117110136283283) (lf 62127843434569) (lf 141304224751841) (lf 117110136283283)) (node (lf 123705863905425) (lf 139103053766813) (lf 3293515) (lf 123705863905425)) (node (lf 1482931) (lf 132506789388489) (lf 85771570872336) (lf 1482931)) (node (lf 1613893) (lf 1859763) (lf 138552693194836) (lf 1613893))))) (node (node (node (node (lf 1204359) (lf 55530236715013) (lf 16712114389) (lf 138552827412566)) (node (lf 117108257235077) (lf 62127843385361) (lf 1157563659344281824) (lf 117108257235077)) (node (lf 1315079681447600132) (lf 139103053652125) (lf 3424597) (lf 1315079681447600132)) (node (lf 1482805) (lf 136905372803273) (lf 131951059927056) (lf 1482805))) (node (node (lf 11208302727) (lf 118211393167559) (lf 8523849851) (lf 138554572243056)) (node (lf 10268868744) (lf 1744981) (lf 3326221) (lf 10268868744)) (node (lf 127554490237064) (lf 140202833862871) (lf 3490145) (lf 127554490237064)) (node (lf 991285) (lf 132507057627309) (lf 109961632350236) (lf 991285))) (node (node (lf 927837190414786694) (lf 1695949) (lf 1711436585126035516) (lf 927837190414786694)) (node (lf 86441664369572614550798358) (lf 1540282755446259734) (lf 3309867) (lf 86441664369572614550798358)) (node (lf 12684992653) (lf 1585320401457250336) (lf 3457393) (lf 12684992653)) (node (lf 8389107741) (lf 62129856946257) (lf 1294366) (lf 8389107741))) (node (node (lf 46732801155093) (lf 5436465223) (lf 1153061709118554302) (lf 46732801155093)) (node (lf 2214830105) (lf 53332555767885) (lf 3227973) (lf 2214830105)) (node (lf 7583703087) (lf 13134568226422339960868) (lf 3441021) (lf 7583703087)) (node (lf 69823216705567) (lf 811091) (lf 125357748158536) (lf 69823216705567)))) (node (node (node (lf 1409359877) (lf 117111747322053) (lf 16980549813) (lf 138553498501216)) (node (lf 117110136283269) (lf 132505178579145) (lf 3227907) (lf 117110136283269)) (node (lf 15369412773) (lf 69825498701915) (lf 3359063) (lf 15369412773)) (node (lf 103915996881045) (lf 1117024664621449416) (lf 98966247473176) (lf 103915996881045))) (node (node (lf 40133315338247) (lf 117661570228358) (lf 8523833403) (lf 139654889193596)) (node (lf 87421711769747) (lf 1531270608053633044) (lf 3227927) (lf 87421711769747)) (node (lf 1433773) (lf 140202699579599) (lf 3342691) (lf 1433773)) (node (lf 12685107379) (lf 1080994217999302828) (lf 125354795368476) (lf 12685107379))) (node (node (lf 1204243) (lf 5436448837) (lf 9445872513900345131196) (lf 1204243)) (node (lf 855771900802187406) (lf 122060220809414) (lf 3391797) (lf 855771900802187406)) (node (lf 7449600047) (lf 1153045214564942032) (lf 3375481) (lf 7449600047)) (node (lf 139100906021045) (lf 13577312605488510992464) (lf 139648580960286) (lf 139100906021045))) (node (node (lf 46732801122309) (lf 14966989007) (lf 141304359002361) (lf 46732801122309)) (node (lf 6509830161) (lf 68725718556749) (lf 3408201) (lf 6509830161)) (node (lf 11879702673) (lf 9003074085041038983332) (lf 3359103) (lf 11879702673)) (node (lf 17114325167) (lf 2056437) (lf 139651399532616) (lf 17114325167)))) (node (node (node (lf 10000343173) (lf 117111747289221) (lf 2039929) (lf 136354743648356)) (node (lf 47830836371475) (lf 6107603027) (lf 3326211) (lf 47830836371475)) (node (lf 1433767) (lf 53332689936415) (lf 3539287) (lf 1433767)) (node (lf 1098977826827436180) (lf 68727060930637) (lf 125354526933016) (lf 1098977826827436180))) (node (node (lf 10268778629) (lf 12101532526851584983048) (lf 17114816731) (lf 10268778629)) (node (lf 981886983818403986) (lf 990909030104334484) (lf 3408153) (lf 981886983818403986)) (node (lf 1417261) (lf 9371954918371161194702) (lf 3457381) (lf 1417261)) (node (lf 4094124085) (lf 69826572574767) (lf 138548935098396) (lf 4094124085))) (node (node (lf 12013707411) (lf 7315628109) (lf 9445872510601273245884) (lf 12013707411)) (node (lf 999903581552459918) (lf 16846151899) (lf 3350935) (lf 999903581552459918)) (node (lf 12819226791) (lf 1876069) (lf 3473785) (lf 12819226791)) (node (lf 139100905971869) (lf 9445818464107210014928) (lf 125356405981236) (lf 139100905971869))) (node (node (lf 117108257235091) (lf 16040714383) (lf 141304358969569) (lf 117108257235091)) (node (lf 123705863954585) (lf 105181121517887267174711324) (lf 3195211) (lf 123705863954585)) (node (lf 16174686353) (lf 66527500738633) (lf 3506559) (lf 16174686353)) (node (lf 4228358177) (lf 2056419) (lf 1736788) (lf 4228358177)))) (node (node (node (lf 13221798021) (lf 1630279) (lf 17181909236) (lf 2031736)) (node (lf 18143619768341) (lf 14698586323) (lf 3514795) (lf 18143619768341)) (node (lf 15637733513) (lf 69825364418639) (lf 3375457) (lf 15637733513)) (node (lf 1458342) (lf 139104396091621) (lf 138548666662936) (lf 1458342))) (node (node (lf 95118293082253) (lf 1044949476249747592) (lf 1711436586065690716) (lf 95118293082253)) (node (lf 8117288054694580748428) (lf 1761367) (lf 3359007) (lf 8117288054694580748428)) (node (lf 7315234829) (lf 1843297) (lf 3260783) (lf 7315234829)) (node (lf 4094074925) (lf 132507191861423) (lf 116558836432926) (lf 4094074925))) (node (node (lf 29139004465171) (lf 14832738501) (lf 1720444884831944766) (lf 29139004465171)) (node (lf 2214846489) (lf 53332555817045) (lf 3506497) (lf 2214846489)) (node (lf 16040583343) (lf 59930162274341) (lf 3219847) (lf 16040583343)) (node (lf 1564735) (lf 9445818463007429755056) (lf 139650057355316) (lf 1564735))) (node (node (lf 86321931657349) (lf 62128917192783) (lf 141304224686305) (lf 86321931657349)) (node (lf 1008894837821505680) (lf 139103322218709) (lf 3342667) (lf 1008894837821505680)) (node (lf 12550840499) (lf 16175145189) (lf 98965710602256) (lf 12550840499)) (node (lf 46734412161093) (lf 1728691) (lf 139652204838996) (lf 46734412161093))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6460c883f50331 0x446045811103a6 0x6420ccc17d0339 0x117a318c08b021a) (w 0xa541614633884e 0x18de1f1845e8c6b 0x114a31cc5650a65 0x143a229c45707de)) (q (w 0x15942b144578ae2 0x68a31ec5210c77 0x7bc23381a382b6 0xdb41f8836e8c7f) (w 0x11e0b0804686db 0xade15e83f3056d 0x103415ec4310899 0x19062b8856e86df))) (q (q (w 0x191622f86438ac2 0x191e21383230886 0xaf6201846f0579 0x153a324c0f70151) (w 0xae2325c56f0ae2 0x15c4281464d8112 0x152c1f6464f8a1e 0x10c422843ed8946)) (q (w 0x19462b8851e8a97 0x194e1a3856f8ade 0x108a32ac4070835 0x754228465788ee) (w 0x68232cc4730862 0x11d420f465b83e2 0x197e1c684228cbb 0x672330c3e706c9)))) (q (q (q (w 0x1594282466383e2 0x143a333c5210ccb 0x14841a446518ca2 0x19ae282849b0cd3) (w 0x149a336c6510581 0x109c22d45278a52 0x19c6201841e8cdf 0x117a339c5550a0d)) (q (w 0x83c15a46758ca6 0x19e6218844e8cef 0x26a326c4150c99 0x2242d4467b895a) (w 0x3c4068467d8b4a 0x19fe1c6842081a3 0x12ca340c3e106c9 0x2240534495892a))) (q (q (w 0x100c20685fa8967 0x177c04485fe8d07 0x176c04485f88d0b 0x131c28e84fc8d0f) (w 0x67a344c12d048a 0x6040ca468b8236 0x8a4004468d80fa 0x1a4608481908d1f)) (q (w 0x132609684990991 0x1a4e21083f30595 0x68234ac29d0571 0x153425746978236) (w 0x20404185d2895f 0x103415c45d38cfa 0x5f40ca467d860a 0x8f412d823e8d33))))) (q (q (q (q (w 0x12d624c84b48d37 0x1422267c565099d 0xb2a2b2c5370a92 0x75c0ca469d8452) (w 0x1a8608b81a08d3f 0xaca0f5c1eb0269 0x14a428546a38cd6 0x3ec07885c28d4b)) (q (w 0x1a9e2aa85528b87 0x117a354c6650aa1 0xffc0cf46ab885a 0x131e263812c8d5b) (w 0x1062357c2730785 0x5d409546b18d52 0xe940ba83de8d67 0x5f4207869e8d6b))) (q (q (w 0x1ade2aa85668d3f 0x108235cc2ed0885 0x17405346bb880e 0x1afe03f80aa8d7b) (w 0x163216cc2d9066d 0x1554289433781ca 0x13c2361c5750d83 0x8e4278c5230aaa)) (q (w 0x10c42324239868e 0x1b1e2a6848e8d8b 0x4d2262c001098a 0x13e2364c1cf03aa) (w 0x1b1e12280010d8e 0xd24365c63d0885 0x1b3e2a684f88d9b 0x65a368c3e106c5)))) (q (q (q (w 0xc4416046d382fa 0x2c417e82da8dab 0xbf61d483688163 0x7460e881d90269) (w 0x19d21b4c56f08bd 0x125a1d4c1e50632 0x157427a44978932 0xd8224cc245094a)) (q (w 0x14cc15584a587ce 0x4d2299c49b0a0a 0x65c0ca81e9028a 0x158233ac17d0332) (w 0x14a428a46d788ae 0x1b6603c869e8a2b 0x1a7a36dc1830269 0x7dc31946dd8116))) (q (q (w 0x15842ba83430886 0x144c251849d0a3e 0x109c14a82c10a1e 0x109c21f41f785d2) (w 0xbac03682ac8947 0x144e21384428a1f 0xd0a36fc63d0691 0x1b2c1a1466d8cda)) (q (w 0xf740a183d68d97 0xf7632883428287 0x50e1eb81430761 0x13ca1d8c4390269) (w 0xa241a343d78a52 0x194610182aa89e7 0xab2370c6730acd 0x142c371c44307c6)))))) (q (q (q (q (q (w 0x134c24e849f0ace 0x123c000449f89a2 0x141c156448f8922 0xe4c2f54491893a) (w 0x95421f449d8bce 0x141e0be819289a3 0x1352372c2030bd5 0x131409644a18942)) (q (w 0x13162788348825b 0xd8226ac6e10559 0x13e412246e787c2 0x74c0e6813489f3) (w 0x1ba61f18442839b 0x126c28285630556 0x14162a485468937 0xdd411a45258a4a))) (q (q (w 0x6c0ca45478406 0x158e0a281948037 0xdaa375c47b0839 0xf9422f46ed8756) (w 0x12de33284b68ddf 0x122624584890001 0x7da245c2eb0685 0x12dc15641f78622)) (q (w 0xc441ee86d4896f 0x1b56218846687bb 0x672378c1f108d9 0x61420046f387ea) (w 0x14e41b346f58542 0x2cc0f945298a52 0xc1415c40b3815e 0xbac335850e8def)))) (q (q (q (w 0x3d4054450f852a 0x72c06e86ca8df3 0x1bee1c9843e81bb 0xb0237ec29d0591) (w 0x101421046ff8d82 0x1c0e01d80aa8e03 0xb22382c16d03f5 0x1024210470787e6)) (q (w 0x1c2e2b586fa8e13 0xaaa0a2c14503b9 0x1c3610184470dc2 0x117a387c0f10e05) (w 0x122388c32303ca 0x102420f404982b2 0x1c5617982ac8e27 0x7ca38bc407083d))) (q (q (w 0x14d238cc12f0262 0xd9c220871b8d6e 0x6e00d85068e3b 0x193c156471f82fa) (w 0x12dc050464f8c6a 0x12de26a84428143 0xac0cf44d585e6 0x1c8e08081908e43)) (q (w 0xac4222c6e10889 0x14d62aa85348563 0x11022aac56506c1 0x77c31945658726) (w 0xe4c38e47258616 0xc8c2e6471d8406 0x142a393c6070c5e 0x14da285c3930a52))))) (q (q (q (q (w 0x5c05245298a92 0x6b40a240178152 0x154a0a2c197032a 0x14de20c84430d6e) (w 0x115c2a74549884e 0x192e32584188aa7 0xa5420c85530585 0x192e32586328aa7)) (q (w 0xab235bc05d0e45 0x113a354c4190d52 0xa543014729873e 0xff40c9472b8bee) (w 0x125c00043f187e2 0x7ce0d681f2892f 0x7aa323c1e50c8d 0xbcc22141eb83de))) (q (q (w 0x104c08981968e5b 0x18fe218863e8227 0x5f40cc8157033d 0x1cbe21a813502af) (w 0x7ce0cc815703e5 0x1cc614a86b10e29 0x10622b1c563032d 0x6d439147338aa2)) (q (w 0x71c17986468e47 0x138627184e08e6b 0x35239bc1e503f5 0x5660f681a102b2) (w 0x66239cc28707a9 0x1b0c161473b83d6 0x1b0e21383230e22 0x6540ab867503e5)))) (q (q (q (w 0x18fc36441f382fa 0x164200463f82fa 0x142e28582ae8ceb 0x193a39ec06d0e29) (w 0xc8c37f464f852a 0x138c26046ff8aea 0x1cfe21387108983 0x1d062f681c70b4d)) (q (w 0x83412286cf09cd 0x1b3e0be866289cf 0x1d0e2f682030c31 0x122023c277008d) (w 0x102428340298052 0x1b4e20486d28093 0x1bb232cc40f0cb1 0xbb406e46ed8816))) (q (q (w 0x1c761ba871c81bb 0x2249c4930001 0x132c0bd4001891a 0x5ee266817a891b) (w 0x912265c4f50489 0x13ec12244cd89ee 0x13de27e824489eb 0xd4a122c4ff0489)) (q (w 0x14b41a944fb8a5e 0x12fe2b884be86a7 0x132a25ec4e30979 0x157c00044cb8aba) (w 0x12362af848c8003 0x13aa266c55f0999 0x150429f44e38a9a 0x13d62a084f489d7))))))) (q (q (q (q (q (q (w 0x124a25cc51d0971 0x147427b44938a3a 0x12ee26b84ba89ef 0x129a255c4d70955) (w 0x102438f44a789ae 0xea607283a889af 0xa441be82130481 0x13f60a4845086fb)) (q (w 0x5540bc44ff875e 0x158c0ee819482f3 0x65a0eec3f90872 0x67221cc10f0302) (w 0xe4c39c451d83d6 0xe2c11f452d82da 0x88c247452f8522 0xa6e16182c70536))) (q (q (w 0xb1e30d82030bdd 0x5f429fc10d032d 0xddc2f44541881e 0x7761f781dc8a9b) (w 0x221b9c3730c39 0x13fc226455d8236 0xca4146834e89ff 0xad413084fe8653)) (q (w 0xd8c1f0843e89ff 0xaca1b1c6390c76 0x131411d455f80ca 0x6440808364898b) (w 0xacc155805d07ce 0x11a2159c6650c72 0xc3c35545718862 0x9fc14082448d57)))) (q (q (q (w 0xcb415180b08e3f 0xa9402d40b18866 0x14ec1ce47398302 0x15bc1a1439d89ee) (w 0x98e13183ae8e8b 0x199432086370559 0x18de1a185210a3e 0x11423a3c32b0499)) (q (w 0xc0c33b4749886a 0xcc4196824c8cef 0x10401f804a8663 0x1060f3845e807f) (w 0x110a025c4270ac9 0x6f60de81e78856 0xa2e14584cb0a01 0x15c2215c4710d89))) (q (q (w 0x6e40f3450183e2 0x93c373843e83cf 0xccc2e6424f8732 0x10bc22f43338c5e) (w 0x95c1b0474b83c2 0x1d360f885cc84af 0x10f621e835b07d9 0x117a373c6e70881)) (q (w 0xe9433c474f83be 0x4b233cc40f03aa 0x11c433c4751838a 0xd1c278823a8ea7) (w 0x1d560f5846889e3 0x19e621884710cf2 0xb3214bc2970555 0x1c6c1b047578662))))) (q (q (q (q (w 0xaec12f821a8e37 0x16002807d0572 0x1b2a12fc7450c65 0xc3c27b42bb884e) (w 0xbb41a1430f862a 0xacc0da849a8e8b 0xba41c985328567 0x89e113824c8eb3)) (q (w 0x1a6e34d821d0479 0xd0c333c6670559 0x1d760af83c08eb7 0x15be1a1856f08b5) (w 0xdba0a1c3bb0285 0x6523afc3a30606 0x106a3b0c08d039a 0x45c0cd441b88ea))) (q (q (w 0x41e09e81068ec7 0x106209ec3e30a6d 0xd02291c5230d4e 0x20434f45378506) (w 0x122e074848a8d4f 0x19c23b2c3c108cd 0x11dc20f476788fa 0x1aa614a86a88ed3)) (q (w 0x11323b5c2ff056d 0xacc399476d873e 0x20405242b38406 0x1dc61c986e68edf) (w 0xac61f083e70561 0x107a399c6390e65 0x115c1614773880a 0x29a3bac51f0587)))) (q (q (q (w 0x1dc2013c19f004e 0x1c6c22347718386 0xd0a38dc1c30726 0x148c1a347758eea) (w 0x72c1f186ca8eef 0xd0c29086650e7a 0xa0c3bb477985d2 0x11ec20f477786f2)) (q (w 0x1ab4165477b8806 0x1dfe23a84228efb 0x1c02253c4a70079 0x9c411643818702) (w 0xa9416582c90f03 0x1e1607a80a48f07 0xd223c3c2030d45 0xf8c3ba47898a46))) (q (q (w 0x364052478b8d96 0x1b7e36f84468f1b 0x672023c04708d9 0x10bc344478f8306) (w 0x118422f826b076e 0x1e4622b86410582 0x652023c3f9008d 0x3a42874793882a)) (q (w 0x39418983468f2b 0x56e0ad81a08f2f 0xaca3ccc54f0831 0xdec20e42b386ee) (w 0x57c0d1437788ea 0xdee14e82ca8347 0xea428f83e30585 0x80c2af42c3868e)))))) (q (q (q (q (q (w 0xda61b483428753 0xec22afc29d0569 0x7ac23584690346 0xf7e14883de8763) (w 0xae2235c555055d 0x1e6e20382b5003a 0x122a3cec0370d7d 0xec053448b8622)) (q (w 0xb2413882ca8f3f 0x1e8e19782c88f43 0xdda3d2c0e50685 0x3ec0524377880a) (w 0x8ae11582cc880b 0x1196232875d08d1 0x19da3aec38d0d75 0x1e9e14e8677881a))) (q (q (w 0x1bde20680830ded 0x102c3b647a9853a 0x1ce603a87388edb 0xf4a394c40b0e51) (w 0xb22143c16d050e 0xe2421142a38546 0x11823d5c48107a7 0x1ac415546538ca6)) (q (w 0x1ebe109855e8f5b 0x10e620980750871 0x9023d8c185033d 0x11c422647b38522) (w 0x1ed62058431073e 0x1ede201846f083d 0x2a2375c4030dd5 0x10540cb47b9819a)))) (q (q (q (w 0x92419d47bb8112 0x5f420981968677 0x1efe01d80a88f7b 0x50a3dec10f0f79) (w 0x50e23c8247051a 0x1f0603a80850011 0x1f0e039807f0011 0x5fe087817f0325)) (q (w 0x15ba0c9c4030841 0xcda2b7c2e9084e 0x1bc24b433781da 0xba424d47c580c6) (w 0xde61bc861c8f8f 0x4d23e4c1eb0da9 0x11340a487cb835a 0x10443d747cd88a2))) (q (q (w 0x109c0e586b88823 0xa1407183468d73 0x58413b83c081c7 0xbb40e386ca82c3) (w 0x44e04281128f5f 0x14fa0d9c1b30ce9 0x150229fc415011e 0xfcc02d4541810a)) (q (w 0x1f3e0aa81248ceb 0xd223e8c0850321 0xd405147d3850a 0x9940a583ae8fab) (w 0x99612882f68297 0x1a5217bc3890841 0x11e41944695880e 0x1e8e14e87a28653))))) (q (q (q (q (w 0x14b20bfc41302fd 0x10c40ee452d86ea 0x1620a800483bb 0x1d823c1c0070f05) (w 0xc441614761882a 0x1615080048587 0x1a6a127c251049d 0x91234dc23d003a)) (q (w 0x30a3ebc2df05ce 0x1002061c4530296 0xe2420e414b86aa 0xa0c1c986de8fb3) (w 0x1f6e21884008dbf 0xe961d281d508a5 0x18bc3eec6cf0b99 0x46c09347df8bba))) (q (q (w 0x3c405b47e1806a 0xaaa05bc0d501ae 0x18ec33282ef09a2 0x110c00a875081af) (w 0x18ec33282ad0556 0x1224254807089a3 0x1d4603a80a48953 0x1f8e18c83130c11)) (q (w 0x1f8c2e083110b9d 0x1f8e18987768b83 0x110a368c6d10ac9 0x51c3e547e5838a) (w 0x34405f80c102ba 0xc6c22d40bf81a6 0x9441a140c1885a 0x14f41dc40d1868e)))) (q (q (q (w 0x3441e58269099a 0xd12069c14d068e 0xf2c1da84c90fae 0x4a20a3c14d02d6) (w 0x184a0aec0350236 0x100c31043458706 0x34c0fd445b8842 0x134c267852709b6)) (q (w 0xc64355846101ca 0x8041b040d383ca 0xf241a285e90d12 0x10bc1f086ab076a) (w 0x794230814d08be 0x8061c683710632 0xf2618c863308b5 0x1aec2fe847b0bf1))) (q (q (w 0x7941e444cd8846 0x133e1da861c8793 0x148431c82010c39 0xe24267868901a2) (w 0x11840a681390792 0x34c0c6842f0d56 0xc6422f86ef01ca 0xe541ea413983ca)) (q (w 0x17a408182830d12 0x133c30e83b7068a 0x11841b88389071a 0x34c0c6842f0d56) (w 0x141418c845f0dde 0x79409c81fb09ba 0xc64319845b01ca 0x64c31340d383ca)))))))) (q (q (q (q (q (q (q (w 0x4e614185e88207 0x34e0d380d30c3d 0x31c0648023092d 0x17e03480bb00be) (w 0x2b406380230191 0x99403187c50047 0x132c25d851900be 0xd1c0688269048a)) (q (w 0x149c26c84bf0686 0x69c30f405f89be 0x18cc100845a80d3 0x1872056c1e50632) (w 0x5a434440bb8712 0x2ec1e440c78516 0x12e401184928193 0x5ac29584c70982))) (q (q (w 0x18c03780c9028e 0x10bc35580e500da 0x794230814d08be 0x18e405640238632) (w 0xf2c0b583470a42 0xc640f2846101ca 0x2b405d84cc815b 0x39402f81fb0046)) (q (w 0x10bc355863308c2 0x34c0f2831908be 0xa0c2f1402380d2 0xe3401d812a80bf) (w 0xd1c141861c80d3 0xe242bb85270632 0xe342f480e50046 0xba40c9859e815b)))) (q (q (q (w 0x69405686bb0b26 0x8c2bb85270686 0xf6205dc31901ca 0x7c10e86af04c2) (w 0x8fc2018483022e 0x19fc21181290482 0x1aec1c0803b00d2 0x40c3758620803f)) (q (w 0xd1c13c801f0272 0x2ec18c85770a4e 0x13840fd8163015a 0x3940f280230af2) (w 0xa2034c459067e 0x3e4094804d04ee 0x17e42c083d90072 0x17841c883cd050a))) (q (q (w 0x37417484410b52 0x9e400f8069084e 0xd0c19f8459068e 0x15dc29381fb02c6) (w 0x31418c85730c76 0x138405680bb0d76 0x3940f280230af2 0x8e1e183d8803f)) (q (w 0x7e0d3801f0c3d 0x10d40cf81170269 0xe0c380402987f2 0xc3416f875a80d3) (w 0x2401a80a8815b 0x3a43a240bb8f3a 0xc7c11082c08193 0x6000867a81a7))))) (q (q (q (q (w 0x376097813303b5 0x1b6a081c0510951 0x6840ce8133822e 0x684099851c8273) (w 0x51e0f5846c8267 0x1e920a6c1ff0d8d 0x138c112416385d2 0x154004416989f2)) (q (w 0xec324401d803a 0xae015822c80ab 0xfd40ce84630591 0x1b84328416b87e6) (w 0xaba132c43f0403 0xba415942698406 0xd94083836084ef 0x80c1718296820f))) (q (q (w 0xc360098364852f 0x27e2a9809f0d51 0xe060f181e1098d 0x86206bc29501ad) (w 0xdc05140198032 0xe5610186608433 0x1cb21e1c0250205 0x95c15543c9838e)) (q (w 0x146c17a42098412 0xb7c27c425789ea 0xb04068834304ce 0x89217ac295068e) (w 0x125c2768245052e 0x109c06b8244844b 0x5a214bc31b063e 0x190433783cb84d6)))) (q (q (q (w 0x1b3c2de43cd804a 0x81411086c687ab 0x116e36785c88883 0x1096212874f0339) (w 0x1ac17282f10d8d 0x99c13583ce85e3 0x12e60ff82448953 0x912020c42f0081)) (q (w 0x118422f826b085a 0x10b41358256885f 0x13ea22fc45f08c2 0x13e225dc497044a) (w 0xaaa25fc2ef05c6 0x541e144b98972 0x199422b82ab0582 0x10642a985510a9e))) (q (q (w 0x39400043c3852a 0x7fc1118440898f 0xb1404c87c48997 0xa540ff84cb048a) (w 0x7fe190831d00c6 0x16a18ec0f70b45 0x3dc052405b8166 0xbc603082f08167)) (q (w 0xc86128800f0475 0x16e2266c0510001 0x1a22267c5a30d9e 0x18ec0f387e501ae) (w 0xd8c391844689a7 0x13660d1814686c7 0x6441f781d3039a 0x16b40be8081032e)))))) (q (q (q (q (q (w 0xfbe2ca85d50c22 0x1b2226dc2f1055d 0x158c0ca81470346 0x18440be84310347) (w 0x2cc39344dd881e 0x1d5226fc59f0c1e 0x138e23984310cb2 0x10642a8863b06c5)) (q (w 0x17435443638726 0x13d638185ec89db 0x13ee01d838b0f65 0x7c433183f908d1) (w 0x1e1402380d48a33 0x11e3ea81f10cc6 0x18fc34c451b81e2 0x42439d453d881e))) (q (q (w 0x17622c0c1910af3 0x1b3c2e34611834e 0x70c22346338626 0x188c31986108c93) (w 0x6440a483de8c67 0x11e41d8810902ea 0xd8c2c8859b0716 0x16542d085970ca2)) (q (w 0xc2c0d587bd02fa 0x1994354805d0c66 0x52614a84190aa2 0x5241b1c79f0bd1) (w 0x154433282950ca2 0x184c354805d0832 0x526354805d0f7a 0x163a1d8c0fb0e05)))) (q (q (q (w 0x5242ec43df8356 0x13b43cf4149834e 0xec29746618e86 0x167c33087ac8a5f) (w 0x52414a83570356 0x186427687bc86af 0x17b21abc14906ae 0x11c38185cd03fe)) (q (w 0x1b42cf85b701f6 0xab4155805d00ce 0x15442a7866508ae 0x183c1ab84190bba) (w 0xa5431981490c5e 0x1740d140478616 0x103c2d084310d52 0x11c18581ab02fa))) (q (q (w 0x169c07b87028293 0x10c426c41a38b46 0xd5e0f681a083ff 0x1b2408b81ff0b82) (w 0x1aa402e81950ac6 0x5f4207830b057e 0x11ce239853c89b3 0xb1a26ec4ed09ba)) (q (w 0x1ef435882ab0f3e 0x136426e84ed052a 0x11e023830b0292 0x19e2eb80670b2d) (w 0x5262e1831d0b59 0x1b22023c0470c21 0x46c0cd42c783fe 0x141c08481eb0012))))) (q (q (q (q (w 0x5f40eb86d90dba 0x6ac2c5431d881e 0xc4c3ee831d09b3 0x137602382eb05d2) (w 0x137426786a70fbd 0x11c18982e905d6 0x68e0d185ac89bb 0x1652276c39306cd)) (q (w 0x170626e853d8356 0x103c28381d5058d 0x15e41f782f30c1e 0x11c18585c1013a) (w 0x4ca163c17d09ba 0x7ac3b1413383d6 0x5f42c081d3039a 0xfbe345800883a7))) (q (q (w 0x74c26ec0790116 0x11c17984d902fa 0x7ac0e6869089b3 0x2040e9457983de) (w 0x13642e0c5b10b03 0x188226cc04705e6 0xb7416384d909c6 0x11e2ec830b008e)) (q (w 0xb1e0b881750269 0x136606a816108d9 0x5841e0824b016d 0x11e0d38046816f) (w 0x141a0b0c43d0dcd 0x4d221ec413021e 0x188a271c1ed03d2 0x1efc2f74047808e)))) (q (q (q (w 0x9404f84c68b87 0xaac1608343002a 0x14433284570a4e 0x1aa42a8854f0ab2) (w 0x27e14a84190aa6 0x163c2cf831d0b15 0x27c17482eb0356 0x1bc266409f808e)) (q (w 0x27e0d3809e898f 0xab41a180e90785 0x1e341a144cd852a 0x1aa42ac805d0a4e) (w 0x9d419c458f8832 0x29219cc5710daa 0xef41ed463380e6 0x9740e786c9058e))) (q (q (w 0x10c41d1844d089e 0x69c266425d881e 0x156429385510cca 0x16042ee44cd8832) (w 0xe2c35a45818b6e 0x38c2ed85d108e2 0x16ec2bf82790512 0x36407880f9068e)) (q (w 0xeac10585d681c7 0x25c22a82f5091e 0x67c2dd83f501ca 0xabc004811b0cb6) (w 0x29402e807f00e6 0xc7409981d901c6 0x10c414a82c1004a 0x754084850681c7))))))) (q (q (q (q (q (q (w 0x169413cc73b081e 0x1544332858101c6 0x153c22b85590a4e 0xba416e85530832) (w 0x27c04e84cd05d6 0xcd43b2409f808e 0x7c4331851907f2 0xbd607784f281c7)) (q (w 0x182a04fc1a7013d 0x2fa18ec5d50f7a 0x74c2d140bf815e 0x1742a983c3012a) (w 0x1942cc43358d52 0x1aa40be8663066a 0x2542cf4335808e 0x22c004438b8b9a))) (q (q (w 0x14662c584f380f2 0x222c0c58b0af2 0x168c088857900f2 0x67c08d8581012a) (w 0x5f409986630332 0xe2a2c0c55305e6 0x5f409986630cb2 0xb7429e85530b02)) (q (w 0xf7c04f8047066a 0xab402e8362866b 0x10642a88665052a 0x110c12a84290882) (w 0x1441e181c7088e 0x199404e82ad0556 0xb0401285510c76 0xa5420c854f08ae)))) (q (q (q (w 0x5f434542558aa6 0x1d4042800906c7 0xf0e17985c08717 0xdc2c184390011) (w 0x9521efc0350072 0x183a12ac5d90786 0x19442e2427984f2 0x11cc31043c38b7a)) (q (w 0x11c04f825504f2 0x11e19a838b066a 0xa5411084cb09b5 0x11c2ec409f85ca) (w 0x3ec07e857c808f 0x9e63df85ec84ab 0x163a023c1a7008d 0x11c31142e585d2))) (q (q (w 0xcd608b8356808f 0x18417884970971 0x554350435780d6 0x46636481190246) (w 0x1d8a0a6c2050299 0x18c408881cd09c6 0x14c0bd415582fa 0x79c251835907da)) (q (w 0x109c00a82a909ce 0x6ac2cc405389ee 0x188434f85b082f7 0xe6c1db845c83cf) (w 0x134c25182030702 0xa5415480530fca 0x13dc29d86410c76 0x22029c42701ae))))) (q (q (q (q (w 0x13c2d885c702aa 0x171c05f800881af 0x35c038800b0b62 0x52404e830b0faa) (w 0xb7417983110646 0x153c14a80530556 0x12ac18f831b0cca 0x10642a8817b052e)) (q (w 0x524052400b808e 0xc44005873100a7 0x2e0bd80470646 0xf5c11d802d0145) (w 0x68a038c4190ab2 0x94403884f50d4e 0x8da038c14904ae 0x115c11182c50042))) (q (q (w 0x862ac83d70a9e 0x1a840f6879f0b79 0x2fe20786990d92 0xbc401080d789be) (w 0xa5415f82a900e2 0xc8c188841908b2 0x274023831f0636 0x1a62010c00b02f6)) (q (w 0x3dc0ac81558d92 0xc743a185c5081e 0x56611882030f7a 0x5ec19183110616) (w 0x199401082ab0016 0xa5402384190aa2 0xc4422c82bf01ae 0x5ec04e80470646)))) (q (q (q (w 0x138c0d040218016 0xabc0ac80d68347 0xa5415f800b0042 0x10642a8866508b2) (w 0x11c19183110616 0x16c2005c17b013a 0x50427140218e62 0xd434b811b0246)) (q (w 0x1864004810f087a 0x141c08484e281af 0x240acc6c90d2e 0x35c207808500ea) (w 0x35e19a8075010a 0x43c21e80350231 0x35c2e685c50012 0x80c06bc08500ea))) (q (q (w 0x199414a805d055e 0x9e208cc4190aa2 0x56211bc60f01ee 0x2434b81ed081e) (w 0x4640acc5c7046e 0x20403a80850042 0xc8c188800b00ba 0x179a005c17b008e)) (q (w 0x1efc2d341198f3e 0x12fc26842518292 0x192c04d81e3095e 0x1d2c2a8873f084e) (w 0xa5416080250c82 0x154c20c854f08ae 0xf1c1b34257808e 0x10bc0a783530772)))))) (q (q (q (q (q (w 0x90c16980c107da 0x1c411d848d09d6 0x12c425a84950556 0x1ac0078013095a) (w 0x1994000809b040a 0x15641eb85510c72 0xb0401286410e96 0x34c2a9805104ae)) (q (w 0x10642a78457052a 0x1c6005809d008e 0xaac081832108bd 0x794216814d06ae) (w 0x154433280710e22 0x942ac83d70c82 0x154c02882570582 0x153c22b829501a6))) (q (q (w 0x2c04e80470832 0x1c4434083de80e3 0x4c278809b050a 0x12d405380d9001e) (w 0x1f5c05281030552 0x144038848b099a 0x149c32085510c72 0x154c16080250ab2)) (q (w 0xa54069809d0016 0x11c20c854f08ae 0x1f5401b8008801f 0x1712009c0f70146) (w 0x402780130f7a 0x27c22f4013813a 0x1c639f81e5012e 0x4e012831d0026)))) (q (q (q (w 0x8cc009878d068d 0xabc12982050406 0x1544332800f0d52 0xb042ac85270c82) (w 0x10642a78457052a 0x3e023800b0aa6 0x80c040802101ad 0x199414a805d055e)) (q (w 0x190403884190aa2 0x153c22b82c1004a 0xa5415782530aa6 0x1aa420c85510cca) (w 0x35a009c04700ba 0x8cc00982e50f2e 0x3c02e82af0406 0x156429385510cca))) (q (q (w 0x115c14a800b0582 0x14a007c4190a9e 0xb04012800100d6 0x10642a78457052a) (w 0x4e2a98051013a 0xc32010c7bd0231 0x8241228497002a 0x10b4230826b0042)) (q (w 0x4c38881e507c2 0x19042a886390cca 0x115c14a82c1004a 0x14400784190a9e) (w 0x4e023800b0aa6 0x3641a3826702d1 0xb9c00ac2df014a 0x15642938013099a))))) (q (q (q (q (w 0x115c14a82c1004a 0x2c2a984190a9e 0xf32009c00f013a 0x8dc2e6405185c6) (w 0x125c2174053817e 0x14402981e5012e 0x9432080210416 0x94c22b82950582)) (q (w 0x1aa41578253002a 0x149c2a886650026 0xa5416080250ab2 0x154c20c854f08ae) (w 0x4e00780470016 0x5612882f302b1 0x79421683cb08c1 0x9432080150e22))) (q (q (w 0x153c22b82950582 0x94c02385530832 0x5424585b0802b 0x1d404286a9055e) (w 0x3c009805d0102 0x156429385510cca 0x11c20c82950016 0x2e0d385d902f6)) (q (w 0x4d2007c3b707a1 0x2041d840138f1e 0xbcc0e58444802b 0x74c31640218e7a) (w 0x6540ab81cc808f 0x2c0be80470812 0x146005861e808f 0x158c39d805d03e5)))) (q (q (q (w 0x2c0be861f0812 0x3943ba405380ba 0x14e02985d880e3 0xa5424582eb0ccd) (w 0x109c0e384d48137 0x46c27981f2813f 0x10240be8459033e 0x137402340bf80a2)) (q (w 0x1f62023c17d017e 0x27c2d840bf8902 0x1002060c621052a 0x4241aa80590e5e) (w 0x135c024843d0126 0x7cc3e080c10d92 0x11640ab819f0236 0x10240be8053054e))) (q (q (w 0x1262049c04700a2 0x4fc162803d0442 0x110c22382590852 0x12f422b856b017a) (w 0x143428186a50062 0x39c17987150142 0xa542cc85b10bd2 0x65436481448063)) (q (w 0xe340068030807b 0xb425e812b017a 0xbcc38a80a10a1a 0x171c2d880e7012a) (w 0x7c431082950b32 0xc603a800d8c46 0xc41f780850019 0x6b436481350282))))))))) (q (q (q (q (q (q (q (q (w 0x55c01e81b5031e 0x360be84090332 0xd5409a81b30011 0x135c024843d0212) (w 0x67c08d803d001a 0x11c049819902ae 0x5f402980510812 0xc6237854a801b)) (q (w 0x1cfa01ec0f10fa9 0x342ec40478dfe 0x14e1c4877e801b 0x1c2049c0ef0fa5) (w 0x19d40ca40718626 0x2560c08079015e 0x112c0b883bf07b5 0xa0c33540a18d92))) (q (q (w 0xd400440af8ca2 0xfe019803e8183 0xdaa069c47f0ed9 0x4d206bc39f06fe) (w 0x1bb409a41038756 0x9c4124833c8233 0x14bc148834f043a 0x87209fc47f09f6)) (q (w 0x4fe27d813f0602 0x1b240bf83f10231 0x466093812b02a6 0x3020a2c2010885) (w 0x7340c8414d806e 0x3a405741538102 0x43c08c40af85d6 0xfe0b9803e8233)))) (q (q (q (w 0x197a0acc4090cfd 0x1554155416988fa 0x1a941f0870a82e3 0x5fe1c982ab02e2) (w 0x462050c28d0141 0x63e21c837f029a 0x9320b8c20302e1 0x16720d9c2f90602)) (q (w 0x18c25d41d3834a 0xabc1b084a90446 0x19cc29a8505058a 0x15842b3856908ae) (w 0x80c38e8565020a 0xa541c9870d05de 0x12a41118224820b 0x115c3528545058a))) (q (q (w 0x1bc29885390c72 0xf84235836100c6 0x80c38682ef020a 0x2a2082c393052a) (w 0x1922100c03b01f6 0x1cf417986a50ad6 0x1b420285b2840b 0x1cc060420980ba)) (q (w 0x2cc10ec0a90183 0x88e07d879d0443 0x19943df86e5055d 0x88c2e487110ae6) (w 0x82404f85b301f6 0xf0a104c629052a 0xcfc0a487030166 0x16e407d85c28447))))) (q (q (q (q (w 0xaa41118711044b 0x1740c5871d09da 0x190414a8393040a 0x159c29a86730ac2) (w 0x9420c5c1c30aca 0x2a400b80a50182 0x81419f873f0292 0x80c1128295001a)) (q (w 0xe4c102818b055e 0x19cc2b08641052a 0x340e185650ace 0x3e0b3800e802f) (w 0x5e00680170411 0x80c052805d08d5 0x8142dc80fb0b86 0xf8421386290726))) (q (q (w 0x5e0068295002e 0x34060c1a50b31 0x11dc00b80c08293 0x144310800d0902) (w 0x19c20285ae8317 0x19e0c3805d00da 0x3ec3ce82210b89 0xb0422085e68413)) (q (w 0x199436087bf055e 0x15cc2ba82ef05c6 0x191c19180970132 0x3ec10487110d86) (w 0xa5404f85af084e 0x27c0d28596813f 0x11dc30d80670386 0x6940064209801a)))) (q (q (q (w 0x62c10486188443 0x18cc05d418b80a2 0x4e627181388177 0x62e02880690315) (w 0xc4428986d70c69 0x1834311820985d2 0x131c24842238386 0x7c28980250ace)) (q (w 0xba40e1829503ee 0x88c306862303ef 0x822111c09d001a 0x62c11141f783ee) (w 0x34082861c8413 0x88e07880a8820b 0x196c102811f0b4e 0x11d41c685bd093a))) (q (q (w 0x198c1fa867e844b 0x17a2119c5c90bd6 0x1742d885c70e1e 0x19242b38673055a) (w 0x4141198393040a 0x11d400681c300e2 0x41614a860d05d2 0x11d4101817f0c39)) (q (w 0x58a11bc29505d2 0x127418986490c7a 0x11d414a838d044a 0x87c34d422585d2) (w 0xc4c07280a70cda 0x8ce2f582330076 0x16c211dc3130f49 0xb0418585c70a36)))))) (q (q (q (q (q (w 0x18c11d8001004a 0x19cc29382ad00ba 0x15842b3856b08ae 0x5fc10286490416) (w 0x8dc11282330726 0x3414a82a7020a 0x18341748475013a 0x13bc2a340018c26)) (q (w 0x62c0008208813b 0x6942ca400180a2 0x62e0e181f6820b 0x1a22000c0010291) (w 0x1c84004415182a2 0x826036809a83ef 0x14403480010c41 0x896078879c8003))) (q (q (w 0x8320bfc20302fd 0x1f141cb839309d2 0x1f1c156864900de 0x148404c86650c76) (w 0xa54189816300e2 0x38a038c2e90386 0x142071c133025e 0x5c0a442338f56)) (q (w 0x186c033809e802f 0x340e180170b2e 0x402887730466 0x29407d85b0802f) (w 0x1664006806d00ba 0x15ac3b8861c80cf 0xabc28486a50a52 0x67a04fc2950406)))) (q (q (q (w 0x52607d80a9023e 0x27e211809f0689 0x127410281490b4d 0x1da421183f5013e) (w 0x27e3b9865f052a 0xfa4294856b02c1 0x11ac28185090d4a 0xe4c10182af0a16)) (q (w 0x166c2c8859702fe 0x197c14a8067013e 0x14400681c30ee6 0x188411980170002) (w 0x198a00bc00d034a 0xf4c028406787ea 0xba40bf409f8002 0x17220a4c60d0c3a))) (q (q (w 0xa540a441618626 0x16f407185ee8293 0x17ac2f280710316 0x27c000800d0292) (w 0x184c02880010cbe 0x5c00080510ee6 0x48a000c6210442 0xe40d1810b02e6)) (q (w 0x1c60c4801e802f 0x102c06983f701ad 0x423e860c813f 0x11bc31140d380a2) (w 0x34c00080510622 0x5263c2858481c7 0xbd42e3805d0b32 0x11ec0c4801f0c3a))))) (q (q (q (q (w 0x34069800100a2 0x38c31a84570a3e 0x52428f82f482ff 0x131c01282c108ae) (w 0x171c02e8295018a 0x11ec30e80710b32 0x38c069800100a2 0x1872038c17f001a)) (q (w 0x5fe000805108f6 0x32c230827f02a1 0x7941618041037e 0x572020c0e5003e) (w 0x80c0b98009068a 0x17a42c2822500e6 0x171c0a481390b62 0x10420185990cfe))) (q (q (w 0x4028817f05ea 0x193c16f82e705d6 0x147c28b84c101a6 0xabc28a857708ae) (w 0x38c31a85110cca 0x106038800d052a 0x13c405684cb0471 0x2401680ef009e)) (q (w 0x1e1401e80a30b0a 0x17a407180d3052a 0x3c400084030cfe 0xa0c10e8051044a) (w 0x16c42f480f1044a 0x4201867f01a6 0x34069820900a2 0x82c1ce800e805b)))) (q (q (q (w 0x1c7c13f84970992 0x147c2a182af068e 0x6dc17387910a06 0x25c0568637037e) (w 0x39400f81e50132 0x421d800d052a 0x171a01ec0e301a6 0x187401e8599005a)) (q (w 0x1c4000805108f6 0x423786230082 0x19c400681a500a2 0x1142000c0510002) (w 0x14941a3400d83a2 0x9d42b8402d879e 0x109201ec43108ce 0xdc40c9404187f2))) (q (q (w 0x1461db8688809f 0x1762038c5210681 0x84417e40a38352 0x34e1e086d48197) (w 0x114422984350205 0xf406940e383a2 0x34e0d681da807b 0x74409a83ad08a5)) (q (w 0x4e27180128207 0x44a09cc1f109b1 0x102c06b411382fa 0x526238825c81af) (w 0x7fa071c40b01c5 0xa640564151825e 0x28623f80a0815b 0xc140ca83ff0571))))))) (q (q (q (q (q (q (w 0x2360eb808d081e 0xfa0aec47d0e2d 0x26c2d8403f81e6 0xdc4000409b8c1a) (w 0x100c23e841c81e7 0x626201867e82ff 0x3ce30f80f30325 0x62e2cc80650b61)) (q (w 0x1b2416381170251 0x64e2078699039e 0x3ca0d4c3fd0339 0xb5412641d78c22) (w 0x19e40a487c904ea 0x188c3ed875308e2 0x526207817d06aa 0x75a0aac40f02a9))) (q (q (w 0x1a9c04d41498292 0x26e07981ab0b32 0x68c01c80ff0149 0x65c0c9811d0316) (w 0x26c02e869f0ac6 0x75c207837102fa 0x26e079800b0292 0x26c21e81570d91)) (q (w 0x1d2409a409b83ae 0x3ca052c40f0d92 0x153430940ff82f6 0x47402a813e823b) (w 0x52422c80ff0a82 0x3cc00582a7057e 0x93207fc09b03ae 0xc041fb87290142)))) (q (q (q (w 0x43c04f80d705f2 0x75c04d847f01fe 0x27e1b986128137 0x286079800b0136) (w 0x29408b87cf0335 0x43c1b684490896 0x35e21e81d502fa 0x6ac2f4803b0b31)) (q (w 0x75c05083710232 0x3cc04d800b06f2 0x1ec150867c8137 0x10c427e836e80f7) (w 0x9bc02640a1881a 0x932022c04501aa 0x32026c2fb0606 0x932006c40d060a))) (q (q (w 0x26414d40f3842a 0x1c640bc40ff891e 0xbec14f82b48233 0xb6406a413f881a) (w 0x10e0218045019e 0xd540ed81af0801 0xbec14f87b50142 0x34218840d0672)) (q (w 0x1b5417d83bd08a2 0x7ac218840d0672 0xffc29f821a801b 0xbfc32680890ed6) (w 0x33e1bc85e8808b 0x3fa052c3a50149 0x176a04bc29b012e 0x28400640d588b6))))) (q (q (q (q (w 0x1742006c5df08e2 0x2240c940a187aa 0x176c343815481ff 0x15f43c285a28293) (w 0x21c03b855c82f3 0x168c2be8179002e 0xec1c28240802f 0x1c44311418b8426)) (q (w 0x81c1b283e10e76 0x40427c80970c26 0x5f43dd85630e66 0x115c32085d90112) (w 0x9ec06881a7081a 0x3204bc799068e 0x10ec320871103ce 0x31416e833f057e))) (q (q (w 0xb8416985d30f32 0xd0c0d3809b012e 0x45c1c78128801b 0x161c0a4803902de) (w 0x171a04bc4170136 0x55409781170346 0x25c00685d90112 0x8c41a38283050a)) (q (w 0x15fa006c523034e 0x23604685bb0f0a 0x3bc0d385d302f2 0x26c00680e501d2) (w 0x69c0c785d8801b 0x176c34387bc812f 0x26c0d380970eee 0x3160728097801a)))) (q (q (q (w 0x69c2e9808d002d 0x25c06280e901de 0x362f4809b001a 0x5e01d84b30c21) (w 0x2240aa400d801a 0x3d409c408d8b76 0x16ea04bc30b0b0a 0x31623885010cf2)) (q (w 0x16ec046817d02a1 0x14141438096811b 0x106437885570766 0x10c418980d50616) (w 0xc4c0d3808d018a 0xc44311800d0616 0x69c0464097801a 0x23600683130616))) (q (q (w 0x2da062c1a70189 0x67435086f50306 0x3140f886f10352 0xc2c2068431011a) (w 0x32a046c00d0626 0x69c34240c587f6 0x2342f7803b014e 0x26c0068311012e)) (q (w 0x19da006c1ab0b32 0x8f4136824d018a 0x103401d818b027e 0x27c06785990426) (w 0x3fc308408d86e2 0x3408e83710076 0x45c092409782f6 0x10f40e786c9058e)))))) (q (q (q (q (q (w 0xdc404b8611021e 0x35c0514097801a 0x27c067808d0426 0x3604b800d06e2) (w 0xffc10b80270011 0x193402280050ed6 0x8c40d385d90112 0x34306859905fe)) (q (w 0x1400b85e8800b 0xffc3dd40058b32 0x69c2ec810f0c9a 0x183417f8599000a) (w 0xf02002c1ab001a 0x80c3ac400d84e6 0xac0d0401786ea 0xc9c3838768804f))) (q (q (w 0x23614982ce808b 0x25e17681cb0d95 0x22051c2ed0dbd 0x10e408781130fc2) (w 0xa2a065c11d018b 0x652068c16502ce 0x61c0da81c70ba6 0x35e0e0801e81ab)) (q (w 0x164a07fc1c3003d 0x96c0114125834a 0xcbc3a34023848e 0xadc16e84468253) (w 0x1bf43c082ca8273 0xd7c09c413f853a 0x5c038413983fa 0x272038c28305d2)))) (q (q (q (w 0x48a00bc283002e 0xf840b8409d8236 0x54621f814987c6 0xaca0aac0890f25) (w 0xfac25b416585e6 0x59e24f818d07ca 0x199431c83950555 0x5c619682a282df)) (q (w 0x173a0bcc483083d 0xe1c375418b8476 0x64e18882ba831f 0x2420cac14904c9) (w 0x1b841d440038006 0xba414a875a8347 0xb2416b8400835f 0x4a4164405780ae))) (q (q (w 0x75e1ff82ce839f 0x73e14e87a7039d 0x10aa0edc2470675 0x1aea0f3c3bb065e) (w 0x101c17b41fd8706 0x816015819e83ff 0xb6a001c0070005 0x1192003c2b5003a)) (q (w 0x11c43af401d886e 0x1f340af86c4840f 0x11c40afc43108d2 0x109c04b4209881a) (w 0x18e431d86e6812f 0xca41be83088417 0x8bc123824b0286 0x9a20a1c291047e))))) (q (q (q (q (w 0x19941018393094a 0x3a43d742118c72 0x8560e385a88427 0x5f42b1851d03e5) (w 0x87623b8712842f 0x40a110c4150d19 0x9840114103860e 0x5be101816e8047)) (q (w 0x1762063c0d1018d 0x69c0bd83710196 0x188c1b181428197 0x87c2e38621008e) (w 0x176404f80150a5e 0xec0d38371052a 0x2c04d80cb00aa 0x3142ec4015857e))) (q (q (w 0x2c0d38371002a 0x110a00ac1ab0b32 0x17d2023c42905a2 0x27e30080558136) (w 0x17da062c4270df5 0x9a2065c09b000a 0x1d40fb40d1852a 0x9920a1c17d010a)) (q (w 0xda20fbc39905de 0x8960f280e50632 0x28e07481c70145 0x1152117c3250599) (w 0xdc053423387ea 0x92c00e4087810e 0x8de17585fc803b 0x15211cc3f3042d)))) (q (q (q (w 0x7742ec4005800a 0x76195801c80ab 0x6ba0eec2e90559 0x94096423d8622) (w 0xda40e481bb029e 0x15bc3ba806300de 0x8f41ee84270326 0x9617482950622)) (q (w 0x1762096c32b0545 0x6642ec414f86c6 0x6ee00a85f68333 0xbb42d441c98c06) (w 0x32c301423d85d2 0x1600286008197 0x54211fc7790b71 0xdd40ca41518dc2))) (q (q (w 0xc2c04641958726 0x5c0388195043e 0x714264401785d2 0xbcc0a883a880e3) (w 0x18ec368408d8726 0x157a0a8c3930c72 0xd7415841c5880e 0x158425083ed031a)) (q (w 0x1b40e584430ada 0x524010418d85e6 0x861ba839305e6 0x5261c982030415) (w 0x14d41b083e70329 0x4e40a841958ace 0x4e631d83930416 0x17620a8c46f02bd)))))))) (q (q (q (q (q (q (q (w 0x654062415f8ede 0x12a411a40c58726 0x6562a284ef04fa 0x1ada105c3b50ca5) (w 0x52410884ed036a 0x8461ba82030c72 0x31610183750189 0x1782046c3750119)) (q (w 0x11438b85e30002 0x195c1c6837108ee 0x6943df85988003 0x197c384834d0bb2) (w 0x176210fc5e9071a 0x9060d2823582b2 0x5662ec81590bd1 0xd3c1a880fb0611))) (q (q (w 0x17a2121c24b048e 0x5b439b42478eba 0x3f407b85850b8e 0x15b427087bf01b2) (w 0x8042d882f30a26 0x16642fb81590386 0xe34123817f0c42 0x1c1c33f40fd8bd2)) (q (w 0x16cc2e487350c0a 0x1d742fc80fb01ee 0x1efc0b486210f56 0x166a0acc5e9043e) (w 0x188c07e81590f56 0x9042f440018002 0x1c15c40fd8002 0x1e21982fb081a)))) (q (q (q (w 0x176200dc01b0bb1 0x6042ec40818102 0x14342b686e282b3 0x5a425e80bc82d3) (w 0x4242ec40bd85e6 0x5a60cb85d88213 0x1762088c1110bb1 0x6442ec40898112)) (q (w 0x2460c3809082db 0x1762045c08b0bb1 0x1d42ec407980f2 0x1f603e85d880eb) (w 0x1762042c0850bb1 0x10242ec408f811e 0x60620785d882ff 0x17620c8c4150bb1))) (q (q (w 0x4342ec41978826 0x5f60be85d8821b 0x452087c10f0bb1 0x7542ec4115830e) (w 0x80632685d883ab 0x176210fc5070bb1 0x7342ec40498092 0x90636985d8839b)) (q (w 0x1762123c7090bb1 0x1b242ec42498d9e 0x7ce0f985d88497 0x1762128c63f0bb1) (w 0x55c2ec42538e76 0x95e3b085d882af 0x176212cc7390bb1 0x1f042ec425b8e26))))) (q (q (q (q (w 0x9863de85d884bb 0x1762132c7510bb1 0x61c06e41138226 0x99e13b85d881bb) (w 0x1762134c5190bb1 0x10f42ec4095812a 0x9b62bc85d884d7 0x1762137c4cf0bb1)) (q (w 0x5542ec415382a6 0x34e0c380d282ab 0x1762052c0a50bb1 0x8842ec40d581aa) (w 0x87610e85d88443 0x176210bc2170bb1 0x61c001427389e6 0x61e3e885d88007))) (q (q (w 0x17620a1c1430bb1 0x8e42ec416582ca 0x84610885d88473 0x9d62fb809b0c05) (w 0x3f213bc7670c41 0x9b40cc40fd8462 0x1c60dc807084f3 0xc20dcc09b0c41)) (q (w 0x1a2c12e40318806 0x9f610b827b82fa 0x27a02fc05f0f11 0x8e4100409f82ba) (w 0x37422842018112 0x61a01ec431007a 0x98c22840dd821a 0x190c39f4187889e)))) (q (q (q (w 0x8dc2db42638096 0x5640b44237847a 0x19442f7415980ea 0x1ac409e861b0bfe) (w 0xa14351413d8a92 0x13fc226423d8406 0xa1e041840484ff 0xa2e0e582ed088d)) (q (w 0xa743d38007044d 0x57c13740078452 0x92419b415f88b2 0x36407480e502be) (w 0x162c134827882bf 0x5cc084809c844f 0x46c019819b03d6 0x36c070857b044e))) (q (q (w 0xce0be82490b1a 0x21606c80850431 0x36404282650011 0xce0198085829e) (w 0x39c06f82490b45 0x1e400440338066 0x94c136811b0222 0x5f40198199033e)) (q (w 0x2760bf81f28067 0x5ea01fc03f09c5 0x1e42ae40db810a 0x1e604e819f0116) (w 0xcc0be80eb0b12 0x46c134408b81b6 0x2762ce809d033e 0x214019817d0116)))))) (q (q (q (q (q (w 0x272045c0db0172 0x2e4042803302fa 0x5f403c409d81b6 0x25400440338066) (w 0x7b427181cd0222 0xfc0cc40798332 0x37c01985cb00f2 0xce06d808b013a)) (q (w 0x92c01fc109043d 0x216042859880f3 0xcc04280e70b61 0x21620181508067) (w 0x352045c1af0371 0x16402b40958386 0x1661ba814880af 0x16a012c0250371))) (q (q (w 0x103413f405b830a 0x3560be8154813b 0x157206dc7b10011 0x101c0d481a10dea) (w 0x386174864881bf 0x1f0c114811b0ef9 0x832073c03b014e 0x36a075c3970726)) (q (w 0x36e01b8035023e 0xa741bd87a1004d 0x44616383d8804f 0x6841fa8463083d) (w 0xb2c116802b0e42 0x5263d0811f8592 0x67c34982710055 0x6440f9402b8592)))) (q (q (q (w 0x5561c486b282a3 0x55409381170025 0x56400441278712 0xd601a80370242) (w 0x94a090c27b04c1 0xa3412141558212 0x36e06d80a882e7 0x6040ab807904a5)) (q (w 0x6040ea803e80f3 0x121c0d38078807f 0x9ac0c3419b882e 0x10c40c08251007e) (w 0x4aa0c3c1a70336 0x2401b80dd0282 0x54c1c780b504b2 0x9f40988109032e))) (q (q (w 0x9241298157029e 0x66c20b801d006f 0x17c302401d834e 0x16fa005c00b05d2) (w 0x17842fc85f10fc6 0x924019860d0016 0x69c0c38621003a 0x184a005c17b019e)) (q (w 0x1884133827d032e 0x31a00ec1a700f2 0x11c0fd824f062e 0x149c2f381bd0192) (w 0x1d0427086390c76 0x15640ef81970b4e 0x4240a9855b0aa2 0x10643c4819d04fa))))) (q (q (q (q (w 0x2840be825302ae 0x1e431082e9003a 0x2e00583c5034e 0x2e00581a702bd) (w 0x2c08e81a70241 0x16b2005c5f702f6 0x182c084816502a6 0x1884090825302ae)) (q (w 0x17940bd81a700f2 0xda005c00b0be6 0x180c20b817b025a 0x17dc0d3800b002a) (w 0xde1d1824c803b 0xb340b983ff0409 0x1e431040478592 0x11e4023405f834e))) (q (q (w 0x10ec0058327003a 0x54301817b00be 0x1afa005c5f70016 0x1e7a00ec009029a) (w 0x2c0bd814f04ba 0x1ba40ee400b834e 0x11e17486650c76 0x4bc0f7815b028d)) (q (w 0x11b400681d680bf 0x6741fc805f033a 0x1e608a8122801b 0x1a5c0ce81850039) (w 0x764018861e803b 0x1e2050c2dd0266 0x1a5c08d81190e32 0x3e4078807f0f86)))) (q (q (q (w 0x10840a680db014e 0x168420180690f06 0x1e60d280a10c5a 0x2408d86ad0291) (w 0x1e0c0a680a700fe 0x1e4315862f0b3e 0x3203cc2e9034a 0x36317874d0666)) (q (w 0x1a2418783b50059 0x115409b83910702 0x60c08b81d1026a 0x77c0ce81a107f2) (w 0x82a016c1e303c2 0x8ac3e140a1862a 0x40c0618331049a 0x7b40f481d101c6))) (q (q (w 0x7605880f1003a 0x3c4058c14d0151 0x8c42cc80b58f06 0x142061c5c7034a) (w 0x6fc0db80518142 0xc6400f80e50ca6 0xa0c17382df0186 0x2840fc802c8143)) (q (w 0xb9c16f82dd0806 0x144329402d8506 0x3940df81b703ca 0x742e58319003e) (w 0xa0c016859d090a 0xb9c16f833f05ba 0x694118807908b2 0x39c2ce401d8c3a))))))) (q (q (q (q (q (q (w 0x740d285e90312 0x7e1fc8232803b 0x7600e877b0c3d 0x7600e804f0c3d) (w 0xb610482070251 0x30200ec01d0bed 0x9a00ec01d0f52 0x534164804f8f72)) (q (w 0x35c2e5829d00ee 0x18b414e82b903a6 0x1d5a028c5b5005a 0x1443d38331000e) (w 0xb431680d70b96 0x118c01340078b6a 0x1e84079809d005b 0x73c218812d0592))) (q (q (w 0x1c316829d056a 0xcc43d3804e800f 0x172c03b814d0dfa 0x1c15c81d301ae) (w 0x17ec14e86830b6a 0x7416e85b505d6 0x2141958036800f 0x16c201bc1e7057a)) (q (w 0xeb4069405185d6 0xc42378129007a 0xc620182bd010a 0xf600e80510bed) (w 0x15a018c0370061 0x104401bc24d06aa 0x24409f87a10f4e 0x76a028c29d0006)))) (q (q (q (w 0x1d740a6821b009e 0xc4028806900ee 0x1bf40e286950f36 0x1c201803d053a) (w 0x1e19f82dd003a 0x17ec09f872106f5 0x20c15c83f501ce 0x17ec14e85b50b3a)) (q (w 0x18ac17482ed034a 0x120a00ec2dd000e 0xe3432a820f0252 0x1c5c01684828063) (w 0xb7437e81c50062 0xba42fb402d867e 0x1c00e802d0063 0x19fc0b58422805b))) (q (q (w 0xb4310403d871a 0x1dfc2ff402d800e 0x74016838903fe 0x2d42c9404f85d2) (w 0x7fc11b85bf034a 0x74003804f01fe 0x88a028c2e9005a 0x16fc0d285930076)) (q (w 0x13c07f86bb046e 0xe2400382e900a2 0xaa00ec01d005a 0xe2421083f307ea) (w 0xe9c35781108057 0x7b40f484e3051e 0x1e840b8819d049a 0x19fc1f983f50596))))) (q (q (q (q (w 0x74310402d8712 0x20c2cc4007800e 0x1c306401d8b62 0x1efc3c180b0809f) (w 0x13e02780c101f6 0x1e84208820f006d 0x101c0018091027e 0xa740e286950f36)) (q (w 0x9dc0824003824a 0x14617985b0806f 0x1c16e8003006e 0xd340584003809e) (w 0x1bf434a871700ee 0x15e30685f7006f 0x18343b380510c41 0xb74027800300ae))) (q (q (w 0x1c640694003800e 0xe001861e800f 0x532018c0310c41 0x3c405d404f80ee) (w 0x15e0d2859080a3 0x17da03bc3750c25 0x1e63118613018a 0x76c00383af003d)) (q (w 0x334390804d0e32 0x1bf4054837b0f42 0xa7437b8027027e 0x3043c1814d00d2) (w 0x80c30940078c3e 0x29c06c805d0d46 0x53403485f70152 0xc00fc2830f06)))) (q (q (q (w 0x1c30e861f0182 0xb24066819c800f 0x18a407f85c90152 0xfcc1fa801f0c4e) (w 0x1c241841f0e2e 0x3043c1814d0006 0x47a003c60d0c3e 0x148200fc29d0f46)) (q (w 0x36402e8349008e 0x17d40e180a9014e 0x1af435140278c32 0x5c101800d01ca) (w 0x1a414180270bee 0x1edc22c8783029a 0x1c306801f0c3a 0x1e060861f0006))) (q (q (w 0x1c5c01b834b0df9 0x17412a80aa801b 0xf9c158852d031a 0xe4c38d854507d2) (w 0x184c213820300b2 0x70c03b86230bee 0x1e0c0a680690c3a 0x11400687670c42)) (q (w 0x30430f8003000e 0x120c32f40078bd2 0x1c0c4861e801b 0x3630f8007001a) (w 0x340d282310001 0x1c01e80070c3e 0x8c00c40078c3e 0xe84085812b06da)))))) (q (q (q (q (q (w 0x16c2006c12f02ea 0x1a3a00bc5c701ae 0x35c2db807300fe 0xb434980a70b9a) (w 0xec1c3818f0c5e 0x1bcc39282c88033 0xfcc28985610c82 0x640e183870842)) (q (w 0x1f0c11f401f8056 0xb2405380d90616 0x6400f869d0152 0x1d7421083f30bee) (w 0x6601583870076 0x6400fc7ab0c19 0x187c00380c100a6 0x18f429b40038006))) (q (q (w 0x10a003c2ed0d72 0x139407540198072 0x18ec24d848901c2 0x1484031806f0132) (w 0x3940b1808b0f16 0x8e0dc81c305d2 0x3dc059804f0151 0xae07d80ba804f)) (q (w 0xb60e582ed0d99 0x18242d580070bc5 0x25c31140078c0a 0xa0c01640378b62) (w 0x109c30285ab0bc6 0x182430380070622 0xc4401b8620800f 0x1e3118003000e)))) (q (q (q (w 0x1040ef808701bd 0x161427086410e0a 0xd1c07a852b0a3e 0x3641418275002e) (w 0x18342d881c10622 0x187c06080030c06 0x1c31185e90c3a 0x1aea00bc0d90c1a)) (q (w 0xc30f827501b6 0x18342d880e9000e 0x17da003c0170182 0x1c237809b0e2e) (w 0x5e30f80030c06 0x184a016c0030c05 0x1e5405185f703fa 0x187c01682830c42))) (q (q (w 0x17c05b4037802e 0xfe40c1818508da 0x187201cc66303e2 0xe42d14037806e) (w 0x16c201ec30b0626 0xe42de4037806e 0x127201cc30b0626 0x148431d828b00d2)) (q (w 0x187c07482ed0686 0x17b42d380570072 0x1c00180370bc6 0x17da003c60d002e) (w 0x187c0dc80178eba 0x129a01bc02d000e 0xa0438f80110276 0x2b405e81670512))))) (q (q (w 0xbb40e5806d0a1e 0x198c0b04011802e 0xfd4241806d0116 0x1d7433f865f0bf2) (w 0xb4003861f0022 0x4607480370876 0x5e0dc875d0b51 0xf433180230b45)) (q (w 0x19fc2fb848307ea 0x5c21d875d0cbe 0x8c430f81a50b16 0x16cc00185ab000e) (w 0x3c60d0022 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,136904297742360),(1,14429388853),(2,1139536064412590180),(3,1080987066341195829),(5,17114497145),(6,76775681921133502457774253),(7,13577375657532561621039),(9,11678351519),(10,123703179010133),(12,42207532655818064223487422742966509713),(13,1098981675117879348),(14,117107987808280),(15,16712081504),(16,309519165702374335941498544157),(18,4685909891720541544480),(19,123709353615513),(20,16980598956),(21,15100780697),(24,138552692973661),(25,426017),(26,1099006412451815476),(31,16979959860),(35,15385147560759206051860),(36,136901815468084),(37,14020097521898996146236),(40,10671595673),(42,1148555904158957620),(45,76774538038323107482206355),(51,17114767519),(52,2040037),(56,224858516987950),(58,84122639949876),(59,125351909728329),(60,76775202215658412212715593),(61,139102516387987),(62,117107988783156),(64,86321931657268),(68,117108257234996),(70,37783101282028116576018457),(71,117107988668468),(73,1585320401322975249),(74,9002812832824961957949),(79,9335174022963675185252),(82,9445872508950931685428),(87,34155881083312062117519389),(88,10738671762),(89,123705729687700),(95,136905574195425),(96,1245237),(101,16980295801),(104,12544240881519320178708),(106,117110606078004),(110,103364361756724),(126,16711950537),(127,572025878662783007),(131,881501563393400308432514744324),(132,11611185204),(134,11074052148),(135,15369281588),(137,125904350126132),(142,125357748330601),(147,1121528809373556872),(156,1032506373524700886170258415676),(158,5152296604065886121309266762235964),(161,109411675840564),(162,309521885785499995704404811836),(165,1126034062563754162),(166,10268852361),(167,1105972),(168,139652272128052),(170,17114112052),(171,1433652),(172,1098968479300739124),(174,139104932864213),(178,37783396429933295929032733),(179,37782326446705681499455508),(180,1098976176620339252),(182,103365100077108),(183,126034354072506568654004260),(188,9372081033456123773152),(189,1245305),(190,1466420),(191,16712114228),(192,16980549684),(197,106394843783714828693766231),(200,16443416628),(201,38388006895682650913603616),(202,125732454690528032190963780),(203,16443547700),(204,1556532),(209,115153910974974218081640473),(217,139103322218702),(220,8322211925),(221,123709286195287),(228,123709421158521),(230,103915527053364),(249,139654352502836),(251,37783433323421443952320585),(256,120960574496820),(264,126035128889805807785943092),(265,563017030140936221),(266,954848891298807869),(267,16375775284),(270,140204444491828),(272,117110606028852),(274,572024229395660831),(279,123709488226502),(282,16711753780),(283,1135023664799686749),(284,14161182772),(285,1585320401323089951),(286,250093207781356225952315768849),(288,136900204724276),(290,224306412503116),(291,16712007732),(293,139100905914420),(299,959364588843016244),(300,968358592548855860),(301,17181909044),(302,84122639843380),(303,38388006895683750760792096),(305,38388006967745192753856543),(306,87971199082548),(313,86321663098932),(315,16711950460),(323,123709353599129),(443,140204444623077),(484,1711436586065502237),(525,1148554810553671912),(585,222652312633348),(610,257520848017045989605989679112),(625,12819202207),(649,1711437685778513980),(659,3514721),(665,126034501659974905484714052),(796,3416421),(797,3416445),(802,1715941285204574270),(803,4686035995259021262879),(804,1711436585126035509),(814,140204444647665),(815,17181909193),(818,3416405),(820,1873550777474744352),(825,3449173),(837,1458311),(861,16712007893),(862,10268770325),(879,309519165702428384634585186336),(890,1126034062429560979),(892,87421443252360),(906,12544348966810663755796),(908,139650795937950),(910,309521886228262385869476298788),(917,14363033683),(942,16711852233),(945,12752142511),(947,16980582625),(948,140204444647649),(957,16980582641),(963,250093207781356229803358027796),(971,1585320400987488287),(981,16712081633),(987,17114833145),(995,15385147560759206117436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2715732,get4 s2715732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2715732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x18840dc815d0bed 0x4630f80030c06 0x1da42e382630c45 0x1a43098407004e) (w 0x17dc3958020802f 0x16640348613002e 0xc30181c10c3e 0x1c008861f0002)) (q (w 0x62d8861d034a 0x7403d814d014d 0x2e431081a50b32 0x6e42fb40078002) (w 0x1c00186030023 0x5e02885c6800f 0x4e430940218b32 0x1484210806906e2))) (q (q (w 0x2e400e80210f2e 0x17a414181c3080e 0x1c30180010c3e 0x1d7400181a50c1a) (w 0x166200ec61d0c3e 0x7400081a5050e 0x8ec00b401d8bee 0xe4c324856b0a4e)) (q (w 0x166417480690c26 0x180c00e861f0002 0x1c0d280030c1a 0xac2cc40078c3a) (w 0x60008007034a 0x41c486bb0bed 0x5dc00c40078c3e 0x171c2c2801309c6)))) (q (q (q (w 0x9407f80d901de 0xa9c1bb800d0c46 0xc30180070372 0x41c4833f0462) (w 0x3630f81a50b32 0x8ec20d80670b8d 0x1f1c21385210c46 0x343098203028a)) (q (w 0x41c482e9052a 0x1c0dc81c30c3e 0x187c00f80030c06 0x7e4322400d8002) (w 0x109c18880250a26 0x1c0dc81c305d2 0x4e30680030c06 0x40429081270315))) (q (q (w 0x70c1748167008e 0x342f7803b0372 0x304000860d0c3e 0x1af40018603000e) (w 0x30400685ef0076 0x197c2f440038026 0x40018475001a 0x430f87ab0c3e)) (q (w 0xe06586208003 0x542000c1a70001 0x171a003c0010112 0x6e4301400d844a) (w 0x5e00081688027 0x5b200cc0010331 0x403a401d8002 0x86000807c803f))))) (q (q (q (q (w 0x5fa011c001011d 0x40c040258002 0xb600081908057 0x5f201bc001032d) (w 0x402440398002 0x10600081cc807b 0x92a021c0010481 0x40ab40458002)) (q (w 0x1260008054808f 0x6a026c00104ad 0x412c401b8002 0x146000825a809f) (w 0x44a029c00104c9 0x40f940558002 0x16600080a480af 0x88202fc001048d))) (q (q (w 0x410b40638002 0x1b6000810680cf 0x592037c0010285 0x411c40738002) (w 0x1ee000825c80eb 0x20203ec0010439 0x4044407f8002 0x20e00082728103)) (q (w 0x43a042c0010421 0x408640878002 0xce00080328113 0x422045c0010401) (w 0x40ac408f8002 0xd600080348123 0x37204bc00101a9 0x401f40998002)))) (q (q (q (w 0x26e0008154807f 0x53a04ec0010469 0x24400440018002 0x1664043803700aa) (w 0xde30f81ab0002 0x187a02ac0470089 0x1a401b40878356 0x1c541f183c8806f)) (q (w 0x22034c6650c76 0x13c00080918132 0x1c6409a81ad0362 0x22050c019008e) (w 0x19c010c0210046 0x5a051c02d0002 0x5e01680230112 0x1b2052c0a30bed))) (q (q (w 0x14cc249835b0986 0x184017863902de 0x8f4262852100d6 0x3a417582850126) (w 0x104048402f8406 0x11c03f807500b6 0x422c817b0032 0xec03d80a680b7)) (q (w 0x23c09a403b8002 0x7c027801d0362 0x4f200fc0990012 0x6d40228621046e) (w 0x11c01d811d003e 0x402d817b0032 0x29401b82a708b2 0x16b40398620809f)))))) (q (q (q (q (q (w 0x7c2f28041008a 0x6430580010076 0x6ac01b8595008e 0x180c30f80a5009e) (w 0x8c044801c809f 0x15a00ec0630012 0x8e01280010106 0x144a02dc04f08b2)) (q (w 0xe2402f40618346 0x82035c04f00c7 0x142036c19f0236 0x116403580738906) (w 0xbcc030406b809e 0xdc3094061838e 0xf8c37c800c80eb 0x2bc17580350b0a))) (q (q (w 0x17dc02f8375005e 0x16642f4861d0b62 0x1d43bd809d004a 0x16c027806b0146) (w 0xbe04e85e8801b 0x17dc17580650f0d 0x187401782830b62 0x1d43bd800d01da)) (q (w 0x16c027806b0146 0xafc001400d8c1a 0x17ec02a80968007 0x18840dc80030b3a) (w 0x11c026402f801a 0xc4410985b10072 0x7d40c94035884e 0x10ec188803104be)))) (q (q (q (w 0x3401780350066 0x46c022801c805f 0x21c017401d822e 0xc63bd8620805f) (w 0x7601c801d033d 0xc601780310c4e 0xc4310877b0bf1 0xbc00682bf0026)) (q (w 0x10ec03181788027 0x116401780250026 0x185c00286188027 0x740394005806e) (w 0x4c01783c508b2 0x74008800c803b 0x120c028802e801b 0x4c1e2800d0876))) (q (q (w 0x15a006c60d08b2 0x4601c802d00da 0x164037822f0365 0xac22c804700ae) (w 0x18040bd800d08fe 0x4e01b86150c32 0x3400980bf0c2d 0xdc30c802b0c2a)) (q (w 0xafc04f80048027 0xdc00686190026 0x4e3d58616800b 0x10409e82f30b5d) (w 0xec00f811d036a 0x17d402380190002 0x185c01b8459000e 0x185400685970f56))))) (q (q (q (q (w 0x6ac01b8601000a 0xdc30a800d0026 0xb7432385c4800f 0x22c05981c70033) (w 0x165c04082870b5e 0x3400a85f5000a 0x4c0d58037000e 0x1601b800d0c2a)) (q (w 0x1e07b80530161 0x2415280290295 0xe4000803f0036 0x1662000c0370056) (w 0x2009c4590142 0x4a000c62100aa 0x1c0bd4013810e 0x180c009861f001a))) (q (q (w 0x282009c00d0f56 0x3422c8007800e 0x166a00dc0130c0a 0x76009801b0356) (w 0x28c2d980610bf1 0x17ac00d859b0046 0x18943b3809d0c42 0x3422c8013003a)) (q (w 0x1740684005800a 0x6e22c80108027 0x187c00681bb0009 0x187400687ab0036) (w 0x11640038598800b 0x180a003c603001a 0x2342d840018002 0x8c03a85e90bee)))) (q (q (q (w 0x1164043809d0146 0x60038001000a 0x6404540038006 0x17d40168027012a) (w 0x340018001002a 0x1e01b803902f6 0x9c04a82630b8d 0x400a8005005a)) (q (w 0x1c01c817b001a 0x415f81c90006 0x32001c61f001a 0x32003c00304ee) (w 0x10a006c00301fa 0x159c08086730026 0x3c038804b0e3a 0xb8c0ca8545048a))) (q (q (w 0x80c04281f700ee 0x184c2f480790726 0x14003842708b2 0x6c00685f7052a) (w 0x601b80010006 0xe00480490de9 0xb42cc808100cd 0x140058622800b)) (q (w 0x7bc3b140058002 0x8400140078072 0x6ac0024003805a 0x1343458002800b) (w 0xe0038039002e 0x19a2002c0050c3d 0x16bc14182e900d2 0xdc2f386150c16))))))) (q (q (q (w 0x10404d803c8013 0x12003c007000a 0x17fa005c5e9013a 0x1b7a006c0010022) (w 0x17e42fa8215046e 0x197400180070bfa 0xd54012800d0f6e 0xdc0058033000a)) (q (w 0x600086228007 0x4012865d0c39 0x174033400d800a 0xd2429080850012) (w 0x8dc310800d0506 0x43db865d000e 0x2c1188003054e 0x140198025067e))) (w 0x403e860c8007 0x50006 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h51 h58 h59 h64 h75 h81 h91 h96 h108 h115 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4003 u51 51) u115 115)
  have u84 := (R (R (R Z4027 u20 20) u51 51) u115 115)
  have u32 := (R (R (R Z4072 u51 51) u96 96) u115 115)
  have u33 := (R (R Z4089 u51 51) u115 115)
  have u97 := (R (R Z4090 u51 51) u115 115)
  have u53 := (R (R Z4148 u51 51) u115 115)
  have u117 := (R (R Z4149 u51 51) u115 115)
  have good : Claims4 f s2715732 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1724,(R (R u121 Z2945 121) u123 123),Z4125⟩,⟨Z497,Z2025,Z3307,Z497⟩,⟨Z883,Z2369,Z3689,Z883⟩,⟨(R u121 Z1271 121),Z2687,Z3907,(R u121 Z1271 121)⟩⟩,⟨⟨(R u1 Z90 1),Z1770,(R (R (R Z3102 u92 92) u108 108) u123 123),(R (R Z4152 u51 51) u115 115)⟩,⟨(R Z587 u44 44),(R u121 Z2100 121),Z3339,(R Z587 u44 44)⟩,⟨(R u84 Z1031 84),Z2400,Z3759,(R u84 Z1031 84)⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2792,Z3939,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨Z331,(R Z1870 u108 108),(R (R Z3180 u58 58) u64 64),Z331⟩,⟨Z720,(R (R Z2191 u44 44) u59 59),Z3467,Z720⟩,⟨(R u85 Z1104 85),(R (R Z2456 u44 44) u64 64),Z3823,(R u85 Z1104 85)⟩,⟨(R u32 Z1512 32),(R (R Z2855 u115 115) u117 117),Z3971,(R u32 Z1512 32)⟩⟩,⟨⟨Z466,(R u101 Z1937 101),(R (R Z3236 u59 59) u64 64),Z466⟩,⟨(R u32 Z785 32),Z2333,Z3619,(R u32 Z785 32)⟩,⟨(R u85 Z1171 85),(R Z2562 u58 58),Z3873,(R u85 Z1171 85)⟩,⟨(R u32 Z1557 32),(R u57 Z2923 57),Z4103,(R u32 Z1557 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1729,(R u121 Z2976 121),Z4132⟩,⟨Z501,Z2031,Z3317,Z501⟩,⟨(R u84 Z920 84),Z2380,Z3712,(R u84 Z920 84)⟩,⟨(R u28 Z1300 28),(R u84 Z2691 84),Z3915,(R u28 Z1300 28)⟩⟩,⟨⟨(R u65 Z126 65),Z1800,(R u57 Z3111 57),Z4164⟩,⟨(R (R (R Z616 u75 75) u92 92) u108 108),Z2135,Z3412,(R (R (R Z616 u75 75) u92 92) u108 108)⟩,⟨(R (R u84 Z1040 84) u92 92),Z2416,Z3763,(R (R u84 Z1040 84) u92 92)⟩,⟨(R u28 Z1410 28),Z2796,Z3950,(R u28 Z1410 28)⟩⟩,⟨⟨(R Z352 u69 69),(R u101 Z1891 101),Z3199,(R Z352 u69 69)⟩,⟨Z748,(R (R (R Z2219 u75 75) u108 108) u123 123),Z3525,Z748⟩,⟨(R u85 Z1111 85),(R (R Z2461 u44 44) u64 64),Z3830,(R u85 Z1111 85)⟩,⟨Z1518,Z2863,Z3977,Z1518⟩⟩,⟨⟨Z476,(R u37 Z1961 37),(R Z3260 u123 123),Z476⟩,⟨(R u32 Z793 32),Z2341,Z3641,(R u32 Z793 32)⟩,⟨(R u32 Z1196 32),Z2588,Z3877,(R u32 Z1196 32)⟩,⟨(R u91 Z1591 91),(R u57 Z2927 57),(R (R Z4107 u51 51) u115 115),(R u91 Z1591 91)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1750,(R u121 Z2980 121),Z4140⟩,⟨Z506,Z2054,Z3322,Z506⟩,⟨Z926,Z2388,Z3718,Z926⟩,⟨(R Z1335 u92 92),Z2753,Z3928,(R Z1335 u92 92)⟩⟩,⟨⟨Z159,Z1818,(R u121 Z3132 121),Z159⟩,⟨Z648,(R Z2142 u58 58),Z3427,Z648⟩,⟨(R u85 Z1062 85),Z2426,Z3775,(R u85 Z1062 85)⟩,⟨(R u85 Z1487 85),(R Z2804 u117 117),(R (R Z3954 u51 51) u115 115),(R u85 Z1487 85)⟩⟩,⟨⟨(R u1 Z408 1),(R u37 Z1907 37),Z3207,(R u1 Z408 1)⟩,⟨(R Z772 u75 75),(R u37 Z2278 37),Z3566,(R Z772 u75 75)⟩,⟨(R u21 Z1145 21),(R Z2486 u108 108),Z3859,(R u21 Z1145 21)⟩,⟨Z1536,(R Z2881 u64 64),Z4038,Z1536⟩⟩,⟨⟨Z480,(R u101 Z1995 101),Z3292,Z480⟩,⟨Z804,Z2347,Z3654,Z804⟩,⟨(R u84 Z1215 84),Z2647,Z3881,(R u84 Z1215 84)⟩,⟨(R u91 Z1598 91),(R u121 Z2932 121),Z4114,(R u91 Z1598 91)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1760 u97 97),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4146⟩,⟨Z530,(R u57 Z2076 57),Z3328,Z530⟩,⟨(R u84 Z968 84),Z2392,Z3742,(R u84 Z968 84)⟩,⟨(R Z1340 u92 92),Z2770,(R (R Z3933 u51 51) u115 115),(R Z1340 u92 92)⟩⟩,⟨⟨(R u84 Z184 84),(R Z1843 u44 44),(R u121 Z3144 121),(R u84 Z184 84)⟩,⟨Z671,(R Z2166 u108 108),Z3447,Z671⟩,⟨(R u21 Z1077 21),Z2430,Z3782,(R u21 Z1077 21)⟩,⟨(R u32 Z1504 32),(R (R Z2829 u51 51) u53 53),Z3960,(R u32 Z1504 32)⟩⟩,⟨⟨(R u65 Z441 65),(R u37 Z1915 37),Z3211,(R u65 Z441 65)⟩,⟨Z777,(R u101 Z2317 101),Z3614,Z777⟩,⟨(R u85 Z1167 85),Z2547,Z3863,(R u85 Z1167 85)⟩,⟨Z1546,Z2908,(R (R Z4043 u51 51) u115 115),Z1546⟩⟩,⟨⟨Z491,Z2011,Z3298,Z491⟩,⟨Z814,Z2358,Z3665,Z814⟩,⟨(R Z1232 u96 96),Z2664,Z3886,(R Z1232 u96 96)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R u121 Z2941 121),Z4120,(R u32 (R u28 Z1612 28) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1726,(R u121 Z2973 121),(R (R Z4126 u51 51) u115 115)⟩,⟨Z498,Z2028,(R Z3314 u96 96),Z498⟩,⟨Z901,Z2372,Z3707,Z901⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u84 Z2688 84),Z3910,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u1 Z99 1),Z1774,(R (R (R Z3103 u92 92) u108 108) u123 123),(R (R Z4153 u51 51) u115 115)⟩,⟨(R (R Z612 u75 75) u92 92),(R u121 Z2102 121),Z3341,(R (R Z612 u75 75) u92 92)⟩,⟨(R (R u84 Z1036 84) u92 92),Z2401,Z3760,(R (R u84 Z1036 84) u92 92)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2793,Z3940,(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩⟩,⟨⟨Z334,(R u37 Z1875 37),(R (R Z3181 u58 58) u64 64),Z334⟩,⟨Z723,(R (R Z2193 u44 44) u59 59),Z3495,Z723⟩,⟨(R u85 Z1106 85),(R (R Z2458 u44 44) u64 64),Z3826,(R u85 Z1106 85)⟩,⟨(R u32 Z1513 32),(R (R Z2858 u115 115) u117 117),Z3972,(R u32 Z1513 32)⟩⟩,⟨⟨Z469,(R u101 Z1939 101),Z3247,Z469⟩,⟨Z786,Z2335,Z3620,Z786⟩,⟨Z1182,(R Z2563 u58 58),Z3874,Z1182⟩,⟨(R u32 Z1562 32),(R u57 Z2924 57),Z4104,(R u32 Z1562 32)⟩⟩⟩,⟨⟨⟨Z35,Z1732,(R u121 Z2977 121),Z4133⟩,⟨Z502,Z2034,Z3318,Z502⟩,⟨(R u84 Z922 84),Z2382,Z3713,(R u84 Z922 84)⟩,⟨(R u28 Z1302 28),(R u84 Z2692 84),Z3918,(R u28 Z1302 28)⟩⟩,⟨⟨(R u65 Z130 65),Z1809,(R u57 Z3112 57),Z4165⟩,⟨(R (R Z617 u92 92) u108 108),(R (R Z2138 u44 44) u58 58),Z3420,(R (R Z617 u92 92) u108 108)⟩,⟨(R (R u84 Z1041 84) u92 92),Z2420,Z3764,(R (R u84 Z1041 84) u92 92)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z2797,Z3951,(R u32 (R u28 Z1413 28) 32)⟩⟩,⟨⟨Z400,(R u101 Z1895 101),Z3204,Z400⟩,⟨Z749,(R (R (R Z2220 u75 75) u108 108) u123 123),Z3555,Z749⟩,⟨(R u85 Z1112 85),Z2464,Z3833,(R u85 Z1112 85)⟩,⟨Z1519,Z2869,Z3978,Z1519⟩⟩,⟨⟨Z477,(R u37 Z1970 37),(R Z3262 u123 123),Z477⟩,⟨(R u32 Z794 32),Z2342,Z3645,(R u32 Z794 32)⟩,⟨(R u32 Z1197 32),Z2589,Z3878,(R u32 Z1197 32)⟩,⟨(R u91 Z1592 91),(R u57 Z2928 57),Z4110,(R u91 Z1592 91)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1752,(R u121 Z2981 121),(R (R Z4141 u51 51) u115 115)⟩,⟨Z507,Z2064,Z3325,Z507⟩,⟨Z929,Z2389,Z3719,Z929⟩,⟨(R Z1336 u92 92),Z2764,Z3929,(R Z1336 u92 92)⟩⟩,⟨⟨(R u84 Z173 84),Z1819,(R u121 Z3137 121),(R u84 Z173 84)⟩,⟨Z650,(R (R Z2143 u44 44) u58 58),Z3428,Z650⟩,⟨(R u85 Z1066 85),Z2427,Z3776,(R u85 Z1066 85)⟩,⟨(R u85 Z1488 85),Z2806,Z3957,(R u85 Z1488 85)⟩⟩,⟨⟨(R u1 Z414 1),(R u37 Z1910 37),Z3208,(R u1 Z414 1)⟩,⟨(R Z773 u75 75),(R u37 Z2284 37),Z3569,(R Z773 u75 75)⟩,⟨(R u85 Z1156 85),(R (R (R (R Z2511 u17 17) u33 33) u51 51) u53 53),Z3860,(R u85 Z1156 85)⟩,⟨Z1543,(R Z2884 u64 64),Z4039,Z1543⟩⟩,⟨⟨Z486,(R u101 Z1996 101),Z3293,Z486⟩,⟨Z805,Z2348,Z3658,Z805⟩,⟨(R u84 Z1220 84),Z2658,Z3882,(R u84 Z1220 84)⟩,⟨(R Z1603 u96 96),(R u121 Z2933 121),Z4115,(R Z1603 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1761 u97 97),(R (R Z3099 u108 108) u123 123),Z4147⟩,⟨(R Z533 u27 27),(R u57 Z2080 57),Z3331,(R Z533 u27 27)⟩,⟨(R u91 (R u84 Z970 84) 91),Z2394,Z3746,(R u91 (R u84 Z970 84) 91)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z2776 u53 53),Z3936,(R (R (R u91 Z1389 91) u92 92) u123 123)⟩⟩,⟨⟨(R u84 Z187 84),(R Z1844 u44 44),Z3158,(R u84 Z187 84)⟩,⟨Z678,(R Z2167 u108 108),Z3449,Z678⟩,⟨(R u21 Z1082 21),Z2432,Z3816,(R u21 Z1082 21)⟩,⟨Z1507,Z2840,Z3964,Z1507⟩⟩,⟨⟨(R Z455 u75 75),(R u101 Z1932 101),(R (R Z3232 u59 59) u64 64),(R Z455 u75 75)⟩,⟨(R u32 Z780 32),Z2325,Z3615,(R u32 Z780 32)⟩,⟨(R u85 Z1168 85),Z2548,Z3864,(R u85 Z1168 85)⟩,⟨(R Z1547 u96 96),Z2909,Z4046,(R Z1547 u96 96)⟩⟩,⟨⟨Z492,Z2016,Z3301,Z492⟩,⟨Z816,Z2361,Z3666,Z816⟩,⟨(R (R Z1256 u17 17) u27 27),Z2684,Z3895,(R (R Z1256 u17 17) u27 27)⟩,⟨(R (R u32 Z1630 32) u64 64),(R u121 Z2942 121),Z4121,(R (R u32 Z1630 32) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1727,(R u121 Z2974 121),Z4129⟩,⟨Z499,Z2029,(R Z3315 u96 96),Z499⟩,⟨Z903,Z2374,Z3708,Z903⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u84 Z2689 84),(R (R Z3911 u51 51) u115 115),(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1788 u33 33) u51 51),Z3105,Z4162⟩,⟨(R (R (R Z614 u75 75) u92 92) u108 108),(R u121 Z2106 121),Z3372,(R (R (R Z614 u75 75) u92 92) u108 108)⟩,⟨(R (R u84 Z1037 84) u92 92),Z2413,Z3761,(R (R u84 Z1037 84) u92 92)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z2794,Z3944,(R u32 (R u28 Z1406 28) 32)⟩⟩,⟨⟨Z335,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3183 u58 58),Z335⟩,⟨Z724,(R (R Z2194 u44 44) u59 59),Z3521,Z724⟩,⟨(R u85 Z1107 85),(R Z2459 u64 64),Z3827,(R u85 Z1107 85)⟩,⟨(R u32 Z1515 32),Z2859,Z3973,(R u32 Z1515 32)⟩⟩,⟨⟨Z472,(R u101 Z1941 101),(R Z3258 u123 123),Z472⟩,⟨(R u32 Z787 32),Z2336,Z3632,(R u32 Z787 32)⟩,⟨(R u32 Z1190 32),(R Z2565 u58 58),Z3875,(R u32 Z1190 32)⟩,⟨(R u32 Z1563 32),(R u57 Z2925 57),Z4105,(R u32 Z1563 32)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1735 u33 33),(R u121 Z2978 121),(R (R Z4134 u51 51) u115 115)⟩,⟨Z504,Z2045,Z3319,Z504⟩,⟨(R u84 Z923 84),Z2383,Z3715,(R u84 Z923 84)⟩,⟨(R Z1313 u58 58),(R u84 Z2693 84),Z3919,(R Z1313 u58 58)⟩⟩,⟨⟨Z141,(R (R Z1814 u97 97) u115 115),(R u57 Z3117 57),Z4166⟩,⟨(R Z643 u5 5),(R (R Z2140 u44 44) u58 58),Z3424,(R Z643 u5 5)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2421,Z3773,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u85 Z1475 85),Z2799,Z3952,(R u85 Z1475 85)⟩⟩,⟨⟨Z404,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3205,Z404⟩,⟨Z760,(R (R (R Z2221 u75 75) u108 108) u123 123),Z3560,Z760⟩,⟨(R u21 Z1133 21),Z2471,Z3854,(R u21 Z1133 21)⟩,⟨Z1532,Z2875,Z3979,Z1532⟩⟩,⟨⟨Z478,(R u101 Z1985 101),(R Z3263 u123 123),Z478⟩,⟨(R u32 Z796 32),Z2345,Z3651,(R u32 Z796 32)⟩,⟨(R u32 Z1202 32),Z2590,Z3879,(R u32 Z1202 32)⟩,⟨(R u91 Z1596 91),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4112,(R u91 Z1596 91)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1755,(R u121 Z2982 121),Z4144⟩,⟨Z519,(R u57 Z2067 57),Z3326,Z519⟩,⟨(R Z934 u81 81),Z2390,Z3722,(R Z934 u81 81)⟩,⟨(R Z1337 u92 92),Z2765,Z3931,(R Z1337 u92 92)⟩⟩,⟨⟨(R u84 Z175 84),(R Z1839 u44 44),(R u121 Z3138 121),(R u84 Z175 84)⟩,⟨(R Z668 u69 69),(R Z2164 u108 108),Z3430,(R Z668 u69 69)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2428,Z3778,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1500,Z2814,Z3958,Z1500⟩⟩,⟨⟨(R u65 Z437 65),(R u37 Z1911 37),Z3209,(R u65 Z437 65)⟩,⟨(R Z775 u75 75),(R u101 Z2313 101),Z3570,(R Z775 u75 75)⟩,⟨(R u85 Z1157 85),(R (R (R (R Z2537 u81 81) u97 97) u115 115) u117 117),Z3861,(R u85 Z1157 85)⟩,⟨Z1544,(R Z2885 u64 64),Z4041,Z1544⟩⟩,⟨⟨Z488,(R u101 Z1998 101),Z3295,Z488⟩,⟨Z808,Z2353,Z3661,Z808⟩,⟨(R u84 Z1221 84),Z2659,Z3883,(R u84 Z1221 84)⟩,⟨(R u32 (R u28 Z1607 28) 32),(R u121 Z2934 121),Z4116,(R u32 (R u28 Z1607 28) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1763 u97 97),(R (R Z3100 u92 92) u123 123),(R (R Z4150 u51 51) u115 115)⟩,⟨Z565,(R u121 Z2093 121),Z3333,Z565⟩,⟨(R u84 Z1018 84),Z2395,Z3756,(R u84 Z1018 84)⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R Z2778 u53 53),Z3937,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨(R Z270 u5 5),(R Z1868 u108 108),Z3166,(R Z270 u5 5)⟩,⟨Z697,(R Z2169 u108 108),Z3458,Z697⟩,⟨(R u21 Z1083 21),Z2434,Z3820,(R u21 Z1083 21)⟩,⟨Z1510,Z2841,Z3969,Z1510⟩⟩,⟨⟨Z459,(R u101 Z1933 101),(R (R Z3233 u59 59) u64 64),Z459⟩,⟨Z781,Z2329,Z3617,Z781⟩,⟨(R u85 Z1169 85),Z2551,Z3866,(R u85 Z1169 85)⟩,⟨(R Z1550 u96 96),Z2910,Z4048,(R Z1550 u96 96)⟩⟩,⟨⟨Z495,Z2017,Z3302,Z495⟩,⟨Z821,Z2365,Z3668,Z821⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2685,Z3896,(R u121 (R u91 Z1265 91) 121)⟩,⟨Z1712,(R u121 Z2943 121),Z4122,Z1712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1728,(R u121 Z2975 121),Z4131⟩,⟨Z500,Z2030,(R Z3316 u96 96),Z500⟩,⟨(R (R Z904 u17 17) u20 20),Z2375,Z3710,(R (R Z904 u17 17) u20 20)⟩,⟨Z1288,Z2690,Z3914,Z1288⟩⟩,⟨⟨(R u65 Z117 65),Z1796,(R u57 Z3106 57),Z4163⟩,⟨(R (R (R Z615 u75 75) u92 92) u108 108),Z2117,Z3380,(R (R (R Z615 u75 75) u92 92) u108 108)⟩,⟨(R (R u84 Z1039 84) u92 92),Z2414,Z3762,(R (R u84 Z1039 84) u92 92)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z2795,Z3949,(R u32 (R u28 Z1407 28) 32)⟩⟩,⟨⟨(R Z349 u69 69),(R u101 Z1889 101),(R (R Z3184 u58 58) u64 64),(R Z349 u69 69)⟩,⟨Z747,(R (R Z2195 u44 44) u59 59),Z3524,Z747⟩,⟨(R u85 Z1110 85),(R (R Z2460 u44 44) u64 64),Z3829,(R u85 Z1110 85)⟩,⟨(R u32 Z1516 32),Z2862,(R (R Z3974 u51 51) u115 115),(R u32 Z1516 32)⟩⟩,⟨⟨Z475,(R u37 Z1959 37),(R Z3259 u123 123),Z475⟩,⟨(R u32 Z789 32),Z2340,Z3635,(R u32 Z789 32)⟩,⟨(R u32 Z1191 32),(R Z2567 u58 58),Z3876,(R u32 Z1191 32)⟩,⟨Z1569,(R u57 Z2926 57),Z4106,Z1569⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1749,(R u121 Z2979 121),Z4139⟩,⟨Z505,Z2049,Z3321,Z505⟩,⟨(R u84 Z924 84),Z2385,Z3716,(R u84 Z924 84)⟩,⟨Z1331,(R Z2694 u115 115),Z3923,Z1331⟩⟩,⟨⟨Z148,(R (R Z1817 u97 97) u115 115),(R u57 Z3118 57),Z4167⟩,⟨Z645,(R (R Z2141 u44 44) u58 58),Z3425,Z645⟩,⟨(R u85 Z1060 85),Z2425,Z3774,(R u85 Z1060 85)⟩,⟨(R u85 Z1478 85),(R Z2802 u117 117),Z3953,(R u85 Z1478 85)⟩⟩,⟨⟨Z406,(R u37 Z1906 37),Z3206,Z406⟩,⟨(R Z771 u75 75),(R (R Z2222 u75 75) u123 123),Z3564,(R Z771 u75 75)⟩,⟨(R u21 Z1144 21),(R Z2482 u108 108),Z3858,(R u21 Z1144 21)⟩,⟨Z1533,(R Z2880 u64 64),Z3980,Z1533⟩⟩,⟨⟨Z479,(R u101 Z1986 101),Z3291,Z479⟩,⟨(R u32 Z797 32),Z2346,Z3653,(R u32 Z797 32)⟩,⟨(R u84 Z1214 84),Z2593,Z3880,(R u84 Z1214 84)⟩,⟨(R u91 Z1597 91),(R u121 Z2931 121),Z4113,(R u91 Z1597 91)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1756,Z3052,Z4145⟩,⟨Z525,(R u57 Z2070 57),Z3327,Z525⟩,⟨(R u91 (R u84 Z967 84) 91),Z2391,Z3724,(R u91 (R u84 Z967 84) 91)⟩,⟨(R Z1338 u92 92),Z2767,Z3932,(R Z1338 u92 92)⟩⟩,⟨⟨(R u84 Z181 84),(R Z1842 u44 44),(R u121 Z3143 121),(R u84 Z181 84)⟩,⟨(R Z669 u69 69),(R Z2165 u108 108),Z3433,(R Z669 u69 69)⟩,⟨Z1076,Z2429,Z3780,Z1076⟩,⟨(R u32 Z1501 32),Z2815,Z3959,(R u32 Z1501 32)⟩⟩,⟨⟨(R u65 Z440 65),(R u37 Z1913 37),Z3210,(R u65 Z440 65)⟩,⟨(R Z776 u75 75),(R u101 Z2316 101),Z3613,(R Z776 u75 75)⟩,⟨(R u85 Z1166 85),Z2541,Z3862,(R u85 Z1166 85)⟩,⟨Z1545,Z2906,Z4042,Z1545⟩⟩,⟨⟨Z489,(R u101 Z2000 101),Z3296,Z489⟩,⟨Z810,Z2354,Z3663,Z810⟩,⟨(R u84 Z1227 84),Z2661,Z3885,(R u84 Z1227 84)⟩,⟨(R u32 Z1609 32),(R u121 Z2939 121),(R (R Z4117 u51 51) u115 115),(R u32 Z1609 32)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1765,(R (R (R Z3101 u92 92) u108 108) u123 123),(R (R Z4151 u51 51) u115 115)⟩,⟨Z566,(R u121 Z2096 121),Z3337,Z566⟩,⟨(R u84 Z1025 84),Z2399,Z3758,(R u84 Z1025 84)⟩,⟨(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2790,Z3938,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨Z287,(R Z1869 u108 108),(R (R Z3179 u58 58) u64 64),Z287⟩,⟨Z719,Z2170,Z3460,Z719⟩,⟨(R u21 Z1086 21),Z2435,Z3822,(R u21 Z1086 21)⟩,⟨(R u32 Z1511 32),Z2842,Z3970,(R u32 Z1511 32)⟩⟩,⟨⟨Z465,(R u101 Z1936 101),(R (R Z3234 u59 59) u64 64),Z465⟩,⟨(R u32 Z783 32),Z2330,Z3618,(R u32 Z783 32)⟩,⟨(R u85 Z1170 85),Z2560,Z3868,(R u85 Z1170 85)⟩,⟨Z1553,Z2911,Z4049,Z1553⟩⟩,⟨⟨Z496,Z2019,Z3304,Z496⟩,⟨(R Z827 u96 96),Z2367,Z3670,(R Z827 u96 96)⟩,⟨(R u121 Z1268 121),(R u84 Z2686 84),Z3901,(R u121 Z1268 121)⟩,⟨Z1723,(R u121 Z2944 121),Z4123,Z1723⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
