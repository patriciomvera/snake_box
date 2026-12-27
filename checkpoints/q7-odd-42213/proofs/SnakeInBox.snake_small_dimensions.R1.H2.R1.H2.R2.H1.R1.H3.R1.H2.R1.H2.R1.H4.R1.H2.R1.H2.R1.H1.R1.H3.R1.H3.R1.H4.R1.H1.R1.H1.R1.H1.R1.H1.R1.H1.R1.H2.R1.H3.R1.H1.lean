import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2743073 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138549740404776) (lf 57349) (lf 57349)) (lf 3288719399) (lf 6376005711) (lf 139104396091565)) (node (lf 112711552966797) (lf 1499191) (lf 14698602707) (lf 2023603)) (node (lf 102265051635858) (lf 139100905971869) (lf 9298167940976811278492) (lf 140203773386943)) (node (lf 30239321546759) (lf 56629748359175) (lf 1062977070778040484) (lf 3293511))) (node (node (node (lf 11074084997) (lf 138550679928886) (lf 11074084997) (lf 11074084997)) (lf 16040452239) (lf 14966972559) (lf 69826438291503)) (node (lf 7674638256168252850312) (lf 9076626847213796245654) (lf 47834259308566) (lf 16577781943)) (node (lf 121506840682645) (lf 140200551866551) (lf 8523604055) (lf 17249067233)) (node (lf 127005338427527) (lf 963883583378350214) (lf 9076870068535266394310) (lf 3309933))) (node (node (node (lf 10134560903) (lf 126458870415456) (lf 10134560903) (lf 10134560903)) (lf 11879686289) (lf 53331750363153) (lf 1144046262788145326)) (node (lf 12013756563) (lf 12819341499) (lf 16846135515) (lf 16980599003)) (node (lf 53328528777233) (lf 17248526513) (lf 53332555735073) (lf 3252619)) (node (lf 128105521160329) (lf 936859236700815496) (lf 136905372803301) (lf 1277980))) (node (node (node (lf 92918464454791) (lf 138555109113976) (lf 92918464454791) (lf 92918464454791)) (lf 12550856883) (lf 132506252353737) (lf 9445818464107210014928)) (node (lf 47832446984211) (lf 11658617006051033448476) (lf 15101305051) (lf 139104127525053)) (node (lf 99517413531813) (lf 13758963909) (lf 6913040483) (lf 3244331)) (node (lf 7315267629) (lf 7315497029) (lf 1941613) (lf 109961632350236)))) (node (node (node (node (lf 1204357) (lf 125356405981236) (lf 1204357) (lf 1204357)) (lf 3154436111) (lf 5302181903) (lf 130307497500845)) (node (lf 1140973575) (lf 30239925518358) (lf 14832672917) (lf 1859795)) (node (lf 1286173) (lf 4228341815) (lf 6510338139) (lf 9445881521099197104318)) (node (lf 56628540137479) (lf 12027736546106405347334) (lf 1892455) (lf 3244363))) (node (node (node (lf 13221601413) (lf 125357748158536) (lf 13221601413) (lf 13221601413)) (lf 62125695688745) (lf 53331750412361) (lf 140203907735783)) (node (lf 1812111379) (lf 101717107974313) (lf 122609976533143) (lf 1153058410315186360)) (node (lf 8117414157133615939724) (lf 12819341489) (lf 123710025162959) (lf 141304224686305)) (node (lf 1035927981531652230) (lf 1646665) (lf 9076870068535266164902) (lf 3285391))) (node (node (node (lf 11208351879) (lf 139653010145376) (lf 11208351879) (lf 11208351879)) (lf 16174686377) (lf 123709085573321) (lf 62129856716849)) (node (lf 29139004465157) (lf 16845889723) (lf 16846119067) (lf 16846119099)) (node (lf 123156108116112) (lf 855787295642878112) (lf 436900847076114464) (lf 3178761)) (node (lf 8560118009301034123400) (lf 1044949476249731208) (lf 136904835899561) (lf 1638472))) (node (node (lf 110510650499205) (lf 33538661720085) (lf 8855446076609906966728) (lf 9445818464106941382832)) (node (lf 47832446984199) (lf 16980091067) (lf 14832853149) (lf 1139548160517701820)) (node (lf 125906229469349) (lf 13490495621) (lf 1876069) (lf 3178801)) (node (lf 3984766962290204639244) (lf 14832771277) (lf 68727060930637) (lf 126454307012636)))) (node (node (node (node (lf 1409359877) (lf 139650057355316) (lf 1409359877) (lf 1409359877)) (lf 4058562945784431820814) (lf 14027448519) (lf 1135037413527748780)) (node (lf 95667176464518) (lf 105015777091751) (lf 120960373522580) (lf 17114800375)) (node (lf 33537319477269) (lf 69823216672815) (lf 69825498701903) (lf 141304359002353)) (node (lf 100617059377319) (lf 113812943986823) (lf 60480052543526) (lf 3178833))) (node (node (node (lf 1105927) (lf 138551887888456) (lf 1105927) (lf 1105927)) (lf 11215841098488869093392) (lf 62127843434513) (lf 140203907735727)) (node (lf 5570224147) (lf 136901614297257) (lf 1108007568553951382) (lf 2056315)) (node (lf 4228128791) (lf 12819308705) (lf 140202699579599) (lf 17249018097)) (node (lf 26940786663433) (lf 43985364631620) (lf 128108608659657) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 139653278580836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3691421747) (lf 123709085573265) (lf 62129789599792)) (node (lf 99516339626117) (lf 1548349) (lf 53332555816989) (lf 68726792364093)) (node (lf 29139809902597) (lf 1153025970560958624) (lf 123710025113761) (lf 3227941)) (node (lf 163831125229612) (lf 1794253) (lf 132506789159081) (lf 1884262))) (node (node (lf 900799099506311300) (lf 270245118056103956) (lf 1728595) (lf 1007667)) (node (lf 117657878806662) (lf 12685058221) (lf 15101304989) (lf 69827176546398)) (node (lf 125906229436549) (lf 15369543813) (lf 59380406698020) (lf 3277117)) (node (lf 12684992677) (lf 15906480325) (lf 68726792429613) (lf 98967321215016)))) (node (node (node (node (lf 4630683653) (lf 125356540198966) (lf 4630683653) (lf 4630683653)) (lf 12819226791) (lf 14966972615) (lf 62129856897071)) (node (lf 26940249612297) (lf 105015642742935) (lf 47834326425623) (lf 17114783975)) (node (lf 51131384569877) (lf 17114325179) (lf 6376087639) (lf 141304358969569)) (node (lf 127005875314855) (lf 127008023109831) (lf 128108608413863) (lf 3318163))) (node (node (node (lf 2617434119) (lf 126458199326806) (lf 2617434119) (lf 2617434119)) (lf 11879702673) (lf 62128917192781) (lf 131407143362735)) (node (lf 14161191059) (lf 1116994424628740264) (lf 1794139) (lf 8523833435)) (node (lf 423355958903881742) (lf 17248542881) (lf 1144037465621446862) (lf 3162371)) (node (lf 26391030841352) (lf 43985364615176) (lf 132506789404841) (lf 92368640737296))) (node (node (node (lf 40134925950981) (lf 139653412798566) (lf 40134925950981) (lf 40134925950981)) (lf 3691405331) (lf 114912724066449) (lf 132507192107185)) (node (lf 810733704834072708) (lf 33538661785629) (lf 68725987057693) (lf 563017030879117372)) (node (lf 55528894341157) (lf 42336097181701) (lf 9445746397716005126304) (lf 3309863)) (node (lf 12483674284) (lf 5436448837) (lf 8855486620552901755048) (lf 2080894))) (node (node (lf 24740957888517) (lf 846777897163571348) (lf 1522266157846519826) (lf 67076786634802)) (node (lf 3959660571) (lf 16980091053) (lf 16980353229) (lf 141304358985951)) (node (lf 1026919682631049348) (lf 56630151028807) (lf 130307766132901) (lf 3293509)) (node (lf 15906349229) (lf 15906480269) (lf 139104396091621) (lf 123156577386536))))) (node (node (node (node (node (lf 155655) (lf 139649252048936) (lf 155655) (lf 155655)) (lf 4228259887) (lf 7449747535) (lf 132507057627309)) (node (lf 918820095555379332) (lf 34638307581975) (lf 14430134419) (lf 2056419)) (node (lf 119857237680274) (lf 139100905906333) (lf 1826911) (lf 9445881521099734106334)) (node (lf 56628540153895) (lf 56630687948871) (lf 1044961022799544484) (lf 3342663))) (node (node (node (lf 13221568645) (lf 139650191573046) (lf 13221568645) (lf 13221568645)) (lf 8781505959783715618958) (lf 16040714383) (lf 13503521126143398363182)) (node (lf 7674638256168252833928) (lf 9076653869361651826838) (lf 51682885550102) (lf 16577650871)) (node (lf 6936696433977169445004) (lf 140200551833775) (lf 8523604047) (lf 141304224751857)) (node (lf 127005875298439) (lf 1035941177416278150) (lf 9076870068535266394278) (lf 3342701))) (node (node (node (lf 11208302727) (lf 131956428636256) (lf 11208302727) (lf 11208302727)) (lf 16174686381) (lf 62127843385361) (lf 1144045712428351662)) (node (lf 7748434236364146507923) (lf 12685107379) (lf 14832853147) (lf 16980598971)) (node (lf 10805813393) (lf 12416589985) (lf 53332622934096) (lf 3293443)) (node (lf 6789194545579406164104) (lf 8560226109437932765320) (lf 132506789388489) (lf 1376296))) (node (node (node (lf 110510650499207) (lf 139654620758136) (lf 110510650499207) (lf 110510650499207)) (lf 12282388627) (lf 123709085524113) (lf 9445818464107210014896)) (node (lf 3691175943) (lf 11658900734477227884572) (lf 139103322218715) (lf 1153060609606910172)) (node (lf 95119098552453) (lf 125907840344261) (lf 194620404039779) (lf 3260715)) (node (lf 4094009381) (lf 7315628109) (lf 68727060930661) (lf 117658213859356)))) (node (node (node (node (lf 1204359) (lf 126455917625396) (lf 1204359) (lf 1204359)) (lf 7449468967) (lf 7449862223) (lf 1135039063399366860)) (node (lf 5301739535) (lf 34088551759894) (lf 14765670596) (lf 1859763)) (node (lf 18143888236565) (lf 69823216705591) (lf 53332690001999) (lf 9445881518900173848766)) (node (lf 10846928735012546469894) (lf 12027736550504854511622) (lf 61029808365607) (lf 3260747))) (node (node (node (lf 11074183301) (lf 126457259802696) (lf 11074183301) (lf 11074183301)) (lf 62125695688721) (lf 62127843434569) (lf 132507192058063)) (node (lf 3422724115) (lf 136901614297269) (lf 135804653068439) (lf 140754200477880)) (node (lf 8117414157133615890572) (lf 12819341473) (lf 140202833862871) (lf 17249050865)) (node (lf 1384489) (lf 44535120453701) (lf 9076870067985174806694) (lf 3309935))) (node (node (node (lf 11208417415) (lf 126459138850916) (lf 11208417415) (lf 11208417415)) (lf 16174686353) (lf 132505178595529) (lf 62129722499121)) (node (lf 1243008891726479364) (lf 12550824091) (lf 9224371956933029675162) (lf 1144052860663316666)) (node (lf 1351717) (lf 1153025970829459632) (lf 53332622835744) (lf 3211529)) (node (lf 8560118009301034107016) (lf 745551) (lf 128108474212521) (lf 1753174))) (node (node (lf 110512261111941) (lf 32988906012708) (lf 8855446076609906966672) (lf 9445818463007429755056)) (node (lf 118209782145171) (lf 103916399665309) (lf 139103053766813) (lf 1153060608667254972)) (node (lf 125905424130181) (lf 125907571875973) (lf 55531981545509) (lf 3211569)) (node (lf 11879686309) (lf 15906513101) (lf 68727060930605) (lf 131951865233436)))) (node (node (node (node (lf 2483101701) (lf 109963377180726) (lf 2483101701) (lf 2483101701)) (lf 11879702695) (lf 14966989007) (lf 1957999)) (node (lf 113259362508934) (lf 105015777091735) (lf 14765555860) (lf 16712130791)) (node (lf 51129505521685) (lf 8523341879) (lf 6510338127) (lf 141304359002337)) (node (lf 96218610196615) (lf 127008023060679) (lf 56631426072614) (lf 3227987))) (node (node (node (lf 1543577607) (lf 139651399532616) (lf 1543577607) (lf 1543577607)) (lf 11216124826914795126800) (lf 53331750395977) (lf 132507191861423)) (node (lf 10134659219) (lf 12416622761) (lf 1108003719927611542) (lf 8523849851)) (node (lf 6375612439) (lf 17248542905) (lf 1008928926708973774) (lf 17249018081)) (node (lf 26940786647049) (lf 360328107062231048) (lf 128108608659625) (lf 3219847))) (node (node (node (lf 1122313) (lf 131956831289446) (lf 1122313) (lf 1122313)) (lf 3959857203) (lf 132505178595473) (lf 62129655382064)) (node (lf 10537312389) (lf 33539064504349) (lf 68725718605853) (lf 68727664902236)) (node (lf 55528894308389) (lf 1153024871049330848) (lf 1153045214564942032) (lf 3309861)) (node (lf 1433773) (lf 1794255) (lf 136904835670185) (lf 1966192))) (node (node (lf 900812293645844612) (lf 32988905898004) (lf 6107619411) (lf 811091)) (node (lf 117659959222418) (lf 12685058205) (lf 139103322218701) (lf 69827176546366)) (node (lf 810742502202318980) (lf 1026932878649892996) (lf 55531914428452) (lf 3350935)) (node (lf 11611185293) (lf 13758931085) (lf 68726792233005) (lf 100066832859176)))) (node (node (node (node (lf 4630814725) (lf 126456051843126) (lf 4630814725) (lf 4630814725)) (lf 11745419407) (lf 16040714439) (lf 69826572574799)) (node (lf 6493974569610265067656) (lf 7010591510958326464662) (lf 52232641372183) (lf 17114783959)) (node (lf 2213753419977885646860) (lf 12819292335) (lf 8523604059) (lf 17249067257)) (node (lf 127004935774343) (lf 118211393151111) (lf 131407143526599) (lf 3309923))) (node (node (node (lf 4764917767) (lf 138552827412566) (lf 4764917767) (lf 4764917767)) (lf 16174686383) (lf 53331750395921) (lf 140203773255855)) (node (lf 10403111059) (lf 4228358203) (lf 6376104027) (lf 8523833403)) (node (lf 1318945) (lf 12685090977) (lf 1144036915530088654) (lf 3187075)) (node (lf 26391030824968) (lf 128107132035271) (lf 136904835915977) (lf 98965710602256))) (node (node (node (lf 40134926016521) (lf 136355548954736) (lf 40134926016521) (lf 40134926016521)) (lf 12282405043) (lf 132506252353741) (lf 132507057856689)) (node (lf 1237015) (lf 68723570810925) (lf 68725718491165) (lf 68726725247036)) (node (lf 55528894275589) (lf 55530236715013) (lf 1153045214564843680) (lf 3326247)) (node (lf 1417261) (lf 6241787981) (lf 9150634525732254580904) (lf 92369446043676))) (node (node (lf 86321394720901) (lf 828761849185206420) (lf 1761491) (lf 2056439)) (node (lf 6107144219) (lf 16980091037) (lf 14832738461) (lf 141304358756543)) (node (lf 1368103) (lf 43435608825863) (lf 128108474179749) (lf 3342661)) (node (lf 15906218125) (lf 8707854109071898083468) (lf 132507057823949) (lf 125355600674856))))) (node (node (node (node (node (lf 141838207991812) (lf 109963242962996) (lf 141838207991812) (lf 141838207991812)) (lf 7449485359) (lf 6375989319) (lf 139104127590605)) (node (lf 918828891648401540) (lf 34088551858214) (lf 14698569875) (lf 2056403)) (node (lf 119859250954395) (lf 9298010295745849426076) (lf 53332690034775) (lf 9445881521099734106302)) (node (lf 56627600613383) (lf 56630687883271) (lf 1062975421309026468) (lf 3162443))) (node (node (node (lf 10000375941) (lf 117661166649416) (lf 10000375941) (lf 10000375941)) (lf 1450033) (lf 8781650092566125265038) (lf 13503584177088541343790)) (node (lf 1204243) (lf 9076653868811560468630) (lf 122609976631447) (lf 2039929)) (node (lf 8117288054694580748428) (lf 1144019321196298414) (lf 123710025195735) (lf 141304224751841)) (node (lf 819750800968704134) (lf 1035945575462789254) (lf 8781695141208057757862) (lf 3211631))) (node (node (node (lf 13355786375) (lf 136354475212896) (lf 13355786375) (lf 13355786375)) (lf 132503030833297) (lf 62128917192721) (lf 1974385)) (node (lf 1220629) (lf 12685107355) (lf 16846151899) (lf 17114816731)) (node (lf 15100813469) (lf 17248493745) (lf 436900847076114464) (lf 3326211)) (node (lf 8560118009301034123428) (lf 1044945627757707400) (lf 132506789388457) (lf 1474612))) (node (node (node (lf 110512261111943) (lf 139654889193596) (lf 110512261111943) (lf 110512261111943)) (lf 837769598330101906) (lf 132505178546321) (lf 8892402629997261095088)) (node (lf 5838659591) (lf 12685107381) (lf 123709890977949) (lf 1153060609606910140)) (node (lf 125905692598437) (lf 112713432342661) (lf 15504023779) (lf 3309867)) (node (lf 7315234853) (lf 3984911095072614285324) (lf 62129722662989) (lf 123155772080156)))) (node (node (node (node (lf 9798992004) (lf 131953475846196) (lf 9798992004) (lf 9798992004)) (lf 4228243471) (lf 7449731087) (lf 1080994217999302828)) (node (lf 96216999387271) (lf 101717107957927) (lf 14765670548) (lf 1728691)) (node (lf 33537319477275) (lf 8523341883) (lf 69825498701911) (lf 9408965512754617893054)) (node (lf 10847144907794660253702) (lf 118211393167559) (lf 61029808136231) (lf 3293515))) (node (node (node (lf 13221666949) (lf 131954818023496) (lf 13221666949) (lf 13221666949)) (lf 62125695672361) (lf 62128917192783) (lf 132507192058031)) (node (lf 5570207763) (lf 12416639145) (lf 1108007568553951430) (lf 136905708339384)) (node (lf 2214813719) (lf 17248542909) (lf 140202833862863) (lf 17249050849)) (node (lf 26940786663461) (lf 44535120453641) (lf 132506789404901) (lf 3342703))) (node (node (node (lf 13355901063) (lf 131956697071716) (lf 13355901063) (lf 13355901063)) (lf 8855234388183685070992) (lf 114912858284177) (lf 62129789829200)) (node (lf 10537312403) (lf 16845856923) (lf 1810525) (lf 2072701)) (node (lf 29140078370853) (lf 1153025970829459616) (lf 53332488618016) (lf 3178773)) (node (lf 385069) (lf 181425459019852) (lf 136905372803273) (lf 1835104))) (node (node (lf 110512261177481) (lf 32988906012692) (lf 8855446076609906933904) (lf 1007715)) (node (lf 118209782145159) (lf 139100906021045) (lf 15101305037) (lf 2089087)) (node (lf 125906229502117) (lf 15369609413) (lf 59930162274341) (lf 3326257)) (node (lf 12685025453) (lf 14027432077) (lf 62129722466349) (lf 136349911810076)))) (node (node (node (node (lf 4630585349) (lf 117659958689846) (lf 4630585349) (lf 4630585349)) (lf 12819243183) (lf 16040730831) (lf 69826572574823)) (node (lf 113261375783055) (lf 135802505339063) (lf 1761367) (lf 16712130775)) (node (lf 33537319477261) (lf 8523341871) (lf 8523620447) (lf 17249067261)) (node (lf 127005338443943) (lf 118210990497927) (lf 60480052314150) (lf 3178845))) (node (node (node (lf 2617319431) (lf 123159664394326) (lf 2617319431) (lf 2617319431)) (lf 11879702697) (lf 62127843418185) (lf 140203773452495)) (node (lf 10403094675) (lf 16711622837) (lf 1108007568553853078) (lf 8389615707)) (node (lf 6375858209) (lf 12819243169) (lf 1144037465621479638) (lf 17248952545)) (node (lf 26391030841380) (lf 40136872591368) (lf 136905372803303) (lf 1179664))) (node (node (node (lf 22541129293831) (lf 136354877866086) (lf 22541129293831) (lf 22541129293831)) (lf 3557187603) (lf 123709085556937) (lf 132507192107241)) (node (lf 12147990677) (lf 68723570860085) (lf 68725987057741) (lf 68727664902204)) (node (lf 55528088969221) (lf 1613893) (lf 1013431976714698912) (lf 3211559)) (node (lf 1532077) (lf 14631420108) (lf 9150666052579048063176) (lf 2031736))) (node (node (lf 24740957921293) (lf 101716973625493) (lf 5839151123) (lf 811059)) (node (lf 117659959222406) (lf 16980091061) (lf 123709890863261) (lf 69827176415294)) (node (lf 1026915284316102788) (lf 1630279) (lf 59380406452260) (lf 3178821)) (node (lf 15906218149) (lf 15906611405) (lf 13429734148748914294828) (lf 109962437656616)))) (node (node (node (node (lf 9463472261) (lf 131953610063926) (lf 9463472261) (lf 9463472261)) (lf 16040452263) (lf 13893165199) (lf 69826572574767)) (node (lf 7674638247921714299016) (lf 9076653869361651925158) (lf 51682885648454) (lf 17114783927)) (node (lf 3394471143134332141588) (lf 17114325175) (lf 69825364418639) (lf 141304358904033)) (node (lf 100617059360903) (lf 127007486173319) (lf 127008828350631) (lf 3342691))) (node (node (node (lf 4765048839) (lf 139652339056726) (lf 4765048839) (lf 4765048839)) (lf 11879686313) (lf 62127843418129) (lf 1144046262788341966)) (node (lf 12013723795) (lf 4094124083) (lf 4501428942933745877018) (lf 8255135803)) (node (lf 6509830173) (lf 17248526521) (lf 1843297) (lf 3195139)) (node (lf 97318121808009) (lf 114912455614601) (lf 136904835915945) (lf 125353990062096))) (node (node (node (lf 9740061023700435124228) (lf 138554572243056) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12550840499) (lf 123709085556881) (lf 141303419347153)) (node (lf 3691175955) (lf 68723570810909) (lf 12839366271999406604316) (lf 139105067180253)) (node (lf 10773132750418941878276) (lf 1459208065542299652) (lf 1153045214430625952) (lf 3162411)) (node (lf 3288703013) (lf 7315529805) (lf 9150666052579047833768) (lf 98966515908636))) (node (node (lf 95118293082253) (lf 846776247694688404) (lf 1794259) (lf 2023651)) (node (lf 102814874558611) (lf 103915996946589) (lf 16980353181) (lf 140204578824383)) (node (lf 30239724216359) (lf 56630687899719) (lf 130307497435301) (lf 3211591)) (node (lf 8707709976289488437388) (lf 1695823) (lf 132507057823917) (lf 126455112319016))))) (node (node (node (node (node (lf 1106053) (lf 123157382692916) (lf 1106053) (lf 1106053)) (lf 4228243495) (lf 7449731143) (lf 139104127590573)) (node (lf 918828892453707908) (lf 34088551858198) (lf 14161584277) (lf 2056371)) (node (lf 119859250946194) (lf 1564735) (lf 69825498701915) (lf 9445881521099733975230)) (node (lf 56628540203047) (lf 12027664488512367419398) (lf 1062977070777794724) (lf 3195211))) (node (node (node (lf 11074117765) (lf 123158724870216) (lf 11074117765) (lf 11074117765)) (lf 26941189333009) (lf 1712209) (lf 13503584176538181550126)) (node (lf 1543675923) (lf 12416639157) (lf 135804653068487) (lf 140754200477928)) (node (lf 8117414157133615939732) (lf 12819341497) (lf 140202833862875) (lf 17249050873)) (node (lf 1035923583082487942) (lf 1035945575865442438) (lf 9076843046387410583718) (lf 3244399))) (node (node (node (lf 10134610055) (lf 138553498501216) (lf 10134610055) (lf 10134610055)) (lf 11879653521) (lf 101553901350691461298487312) (lf 62129856946257)) (node (lf 29139004465171) (lf 16845873339) (lf 14967070875) (lf 17114816699)) (node (lf 15100813457) (lf 17248493729) (lf 53332622934048) (lf 3350935)) (node (lf 8560118005452542083208) (lf 1044949476249747592) (lf 136904835899593) (lf 1490998))) (node (node (lf 92918464454789) (lf 1482805) (lf 132506252353681) (lf 9445818464107209818288)) (node (lf 5838921751) (lf 12685107357) (lf 16980353243) (lf 1153060609606779068)) (node (lf 99517145063557) (lf 15369576645) (lf 15436906723) (lf 3326251)) (node (lf 7315365933) (lf 14027432133) (lf 62129722662957) (lf 125354795368476)))) (node (node (node (node (lf 1089541) (lf 136351522422836) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 4058707078566841466894) (lf 1135039063399170220)) (node (lf 113811198713999) (lf 101717107957911) (lf 14094467220) (lf 1126035161941164210)) (node (lf 51129237069845) (lf 4228309039) (lf 6510338135) (lf 141304359002361)) (node (lf 10847144912193109417990) (lf 127007486189767) (lf 60480052543558) (lf 3342667))) (node (node (node (lf 13221798021) (lf 136352864600136) (lf 13221798021) (lf 13221798021)) (lf 62125695639569) (lf 53331750412305) (lf 140203907735759)) (node (lf 3422740499) (lf 16711622839) (lf 999917328870719638) (lf 140754200363192)) (node (lf 4228128795) (lf 12819308721) (lf 140202699612375) (lf 141303956250849)) (node (lf 22542605918217) (lf 44535120437257) (lf 136904835916005) (lf 3252619))) (node (node (node (lf 13356032135) (lf 138553766936676) (lf 13356032135) (lf 13356032135)) (lf 1466419) (lf 132506252353743) (lf 62129789829168)) (node (lf 12147925139) (lf 9224227824150620029082) (lf 68725987057755) (lf 68727732019261)) (node (lf 55528357437477) (lf 1153025970829394080) (lf 123710025212065) (lf 3227925)) (node (lf 483373) (lf 1695949) (lf 136905372803241) (lf 1867876))) (node (node (lf 756683911430455428) (lf 29140413874196) (lf 8855446076609772716176) (lf 1007699)) (node (lf 100065692762246) (lf 139100906021021) (lf 16980386013) (lf 69826438225983)) (node (lf 125905692565637) (lf 13758931077) (lf 59380406698052) (lf 3178813)) (node (lf 15906250925) (lf 14832738501) (lf 68726792429645) (lf 139648446742556)))) (node (node (node (node (lf 2483200005) (lf 123157516910646) (lf 2483200005) (lf 2483200005)) (lf 16040468655) (lf 14027448463) (lf 62129856897103)) (node (lf 113261375774854) (lf 101717107859607) (lf 52232641470487) (lf 16712130743)) (node (lf 51131384602653) (lf 12819325111) (lf 69825364451415) (lf 141304358969585)) (node (lf 100616656707719) (lf 127007083520135) (lf 131407277777095) (lf 3277149))) (node (node (node (lf 4764803079) (lf 125358687682646) (lf 4764803079) (lf 4764803079)) (lf 132503030849705) (lf 44535388905489) (lf 140203773452463)) (node (lf 12013707411) (lf 16711622825) (lf 9076798001593970114710) (lf 8389615675)) (node (lf 4228079639) (lf 17248542897) (lf 1144037465621479630) (lf 9482770506747171700960)) (node (lf 22542538801160) (lf 43985364631560) (lf 132506789404873) (lf 85771570872336))) (node (node (node (lf 40134925950983) (lf 138553901154406) (lf 40134925950983) (lf 40134925950983)) (lf 3959873587) (lf 132505178579145) (lf 132507192107217)) (node (lf 12147925125) (lf 68723570860061) (lf 53332555702301) (lf 68727664771132)) (node (lf 29140078338053) (lf 55530505183301) (lf 1153045214564941984) (lf 3227943)) (node (lf 1532079) (lf 1679437) (lf 9150666052579048063144) (lf 2064508))) (node (node (lf 42333143965709) (lf 846777897163571364) (lf 6107586579) (lf 679987)) (node (lf 1269787) (lf 12684992669) (lf 139103322218653) (lf 69826371108926)) (node (lf 1026919682362613892) (lf 47834058006599) (lf 130307766132933) (lf 3227973)) (node (lf 12684992653) (lf 14832738445) (lf 13429788193594314162220) (lf 117659019165736)))) (node (node (node (node (lf 10000343173) (lf 136351656640566) (lf 10000343173) (lf 10000343173)) (lf 16040583343) (lf 16040845519) (lf 69826438291535)) (node (lf 7674638256168252850316) (lf 9076653869361651925142) (lf 51682885648406) (lf 16577781975)) (node (lf 88521223397525) (lf 17114325167) (lf 6376054863) (lf 17249067249)) (node (lf 127005875364007) (lf 127008023044231) (lf 131407143297191) (lf 3178861))) (node (node (node (lf 9597689991) (lf 125359358771296) (lf 9597689991) (lf 9597689991)) (lf 132503030833321) (lf 62128917192777) (lf 1080995317645164718)) (node (lf 14161207443) (lf 4501284810151336230938) (lf 14967087323) (lf 17114833147)) (node (lf 6509830161) (lf 12685025441) (lf 53332689952801) (lf 3227907)) (node (lf 101716168319113) (lf 1044949476249747652) (lf 128108608430249) (lf 139647641436176))) (node (node (node (lf 9740205138888510980100) (lf 139654083887216) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12148170899) (lf 132505178579089) (lf 132507057660081)) (node (lf 5838659603) (lf 68723570745373) (lf 12839492372788972978204) (lf 139105067180221)) (node (lf 10773348923201055662084) (lf 1459221259950268420) (lf 1859683) (lf 3195179)) (node (lf 4094042157) (lf 6241755205) (lf 9150666052578913616040) (lf 100066027552796))) (node (node (lf 112710479126669) (lf 846777897163456660) (lf 1728659) (lf 2023635)) (node (lf 120407060603027) (lf 139100905971885) (lf 139103053652125) (lf 140204310388927)) (node (lf 56628003282983) (lf 47833655336967) (lf 1062977070778040516) (lf 3227975)) (node (lf 1433647) (lf 5436465223) (lf 139104396091597) (lf 131952670539816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa8a433c37d0939 0xa7a14dc29b0d02 0x1acc37a42a384b6 0x762435c31310d3) (w 0x1bd218cc319063e 0xfcc042486d8cde 0x1a6c29884ac810b 0x164c33a828890df)) (q (w 0x21ce1be84a290e3 0x168a43ac51510d5 0x1bca43bc6810d16 0x1a1438148798c2a) (w 0xb41b9487b8cfe 0x1b8c245848d0bf2 0x40243ec47d0d82 0x41a08fc11f016a))) (q (q (w 0x496092812b058a 0x21fe37a8671050d 0x32440c677093d 0x12340168883819a) (w 0x1a1424648858916 0xa1a444c6e3110f 0x2236073888b84a2 0x12c2447c6bf0dc5)) (q (w 0x1a7c1d148918d36 0x1b5a449c4af0962 0x6fc13c48958d66 0x19fc25a489784fa) (w 0x14a41c684af895e 0x22661b4848e896b 0x1c54447489b81ae 0x1f3a44ec7d90fae)))) (q (q (q (w 0x1ccc423489f8bf2 0x15842c748a18e4e 0x1afc38a86e69147 0x1c6c3938864914b) (w 0x1f4c44f889c914f 0x1ecc3c3489d8fae 0x22a635f86e6913f 0x1f64455c2f51149)) (q (w 0x1c3c35348ad8fae 0x218438a8862915f 0x174c35748b1914e 0x1f3c2e387d49167) (w 0xab43e148b58f92 0x169a45cc7c7116f 0x1f0c1c9869f0332 0x1f1c3e887cb0f92))) (q (q (w 0x1f443e487c30b7e 0x22f61c984b29177 0x22fe3e182b70fa9 0x1274460c66f0de1) (w 0x231615987c29187 0x1b92463c3610915 0x1c4c45448c98d7e 0x232e2e686ae9153)) (q (w 0x762466c68104f1 0x82414248cf847a 0xd842494209841a 0x2346230855c841b) (w 0x1baa469c25104dd 0x1e643c648d58bf2 0x235e0e883cd0eca 0x1aaa46cc0b70019))))) (q (q (q (q (w 0x20bc41288db8d2a 0x23760cb82a0904b 0x237e067825f04f1 0x230a470c0cf0019) (w 0xd2a204c409081a 0xe54006440d8492 0x239617a86e691c7 0x1d9e0e887470ecd)) (q (w 0xa7a473c47b0919 0x98c14f48e98d3a 0x23b633a857291d7 0x762477c3010dcd) (w 0x13f424648f18d86 0x13a427d83d491e7 0xf141f383c691eb 0x23e60f581d891ef))) (q (q (w 0x13fe27f85ff0dd5 0x13ec47dc0cd0925 0x64414d48fd86c2 0xc8619081d891ff) (w 0x1baa480c5e30f9d 0x1ae437a49038bc2 0x1d963b281d0920b 0x22a2483c6910d55)) (q (w 0x185437b490989de 0x243620d86429217 0x12fc487c3ef07a9 0x121407f84ca9223) (w 0x180411f866a81ff 0x2456436849e9227 0x72248bc6a30541 0x99248cc5d10492)))) (q (q (q (w 0xadc15a81a503ae 0x136416e86d69237 0x247e47a8884923b 0xb74490c25104d9) (w 0x238606b88e09247 0x1a3a492c4d90dad 0x34c24949278982 0xf5400684fb06c2)) (q (w 0x24a648f847d08fe 0x1b5a495c4fb0419 0x11ec258492d899a 0x123c488848c925f) (w 0x131437c86ca9223 0x244444946f983ae 0x1a4c45f86ac9127 0x54c13549118d4a))) (q (q (w 0x24ce1b385829263 0x24d60a581530f9e 0x9ca49bc6c90d1d 0xb741354939818a) (w 0x22fc3e28251126a 0x1c9c3eb493b8d4a 0x1f6249dc93b127b 0x1b5a49fc50d0e1a)) (q (w 0xad435649418ce2 0x251615787c69287 0x24ee35386ad1276 0x24ea4a3c3070509) (w 0xe3c49487c11286 0x16742cc804f0d26 0x123401688d89253 0x1a3c39385010916)))))) (q (q (q (q (q (w 0x24fa49dc1090a7a 0x24fe142849d060e 0x1f644a1c50d0939 0x24fa148c2910e1a) (w 0x11c414887c704a2 0x13c0bd83751276 0x24f2148c6a70d5a 0x10fc2a5493b85ba)) (q (w 0x24fe39386a6927b 0x1f5a4a4c50f0939 0xa44358893f124a 0x12541d083d30832) (w 0xa46353893b009e 0xb4492c0b30019 0x1314245848d0962 0x224a49dc47b0982))) (q (q (w 0xa3448d80bd016e 0xf5449d868f051b 0xa443e5839908f6 0x24a42ce859f009e) (w 0x1f142cc86930d5a 0xa3623d828c8523 0xabc0d287270df1 0x1be60d586a70d5a)) (q (w 0x1c6c449c1d70d95 0x12c414b81a50e4e 0x6ac146868f0df2 0xf441d0891108f6) (w 0x16740278291079e 0x1a4c35686a71252 0x227c3d2428d8b32 0x49a148c623079a)))) (q (q (q (w 0x11fc00680d3020e 0x13342a1459d910a 0xe643e5850d0b3a 0x11ec48f459d87a6) (w 0x167237cc04f0742 0x75c3ec87d3087e 0x1c6c3988347067a 0x1ab43e4804f034a)) (q (w 0x1be42cc86930d4e 0x6ac494828d0f82 0x166434986ad055e 0x1a4c35686a5117e) (w 0x1a4c35682b50b32 0x944142428d8b32 0x167635f8702867b 0x1ed237cc8750f8d))) (q (q (w 0x1ebc39f488580b6 0x183a44fc0050ec2 0x24462bf858303ea 0x6d248dc2ff03b1) (w 0x1334248491f82a6 0xbb6176891a9253 0x244248dc4d50a85 0x178c329493b86e2)) (q (w 0x253621f83b09297 0x1e224a7c25104d5 0x19b42b849518f5e 0x255612d827a92a7) (w 0x7624abc6050afd 0x1d12177c2ef0606 0x97c06143038e8e 0x1d1e130868e8e8b))))) (q (q (q (q (w 0x7624acc6b10de9 0xc4c37a495b84c2 0x257e18b834c92bb 0x258640c85e31039) (w 0x258e33481ef0cc1 0x7624b2c6610c22 0x10fc1db49678d8e 0x25ae128828892d3)) (q (w 0x124b6c4450a95 0xd2a39fc7410e7e 0x18423a0c2190426 0x25be331866907d6) (w 0x24da4b8c2d10dad 0xf8436949378902 0x67c4ad829e92e7 0x25de12d827692eb))) (q (q (w 0x1b4a44fc89f03a1 0xaac4aa49798bc2 0x1d863b081d092f7 0x15ba4bec6750509) (w 0x1e241e6497f8cda 0x260617281d88f13 0xbae17e82eb03b1 0x1c324c1c5e30db5)) (q (w 0x1a1c13e49858a06 0x26263048580930f 0x9e24c5c02b04f1 0x304132498d83e2) (w 0x99615589768183 0x16024c7c2ab0545 0x19c437a49918c0e 0x1cec39c80049327)))) (q (q (q (w 0x1cee06d84a28e73 0xb3a4c2c6b11309 0x1afc382499584c2 0x314266848c932f) (w 0x266e1b885829333 0x9b24cec6770941 0x14342a1499f9282 0x268e359891c9343)) (q (w 0x124a122c245013d 0x145443449a586e2 0x26a60628490934f 0x143440149ab84da) (w 0x98c34747f78fee 0xfb423449ad88fe 0x23ca4d7c0a10136 0x4f42a349b188fe))) (q (q (w 0x26d62f186d29367 0xb3616682cb0d1d 0x26de2f582db0da9 0x12724dcc0e70945) (w 0xbc44c049bb8cde 0x26f634986a69303 0xf224dfc3550925 0x11ec24749c18042)) (q (w 0x271633a85709387 0xfac33149c784de 0x19cc2c749c98cd2 0x26024e6c4a11397) (w 0x273e1a8834d0472 0x1a04372857904ed 0x15e635786ab0cf6 0xd341a982410631))))))) (q (q (q (q (q (q (w 0x274e30a86f093a3 0x275607c80fb11ad 0x275e121865503f9 0x3c24ecc7330d55) (w 0x4aa4edc009000e 0x18dc0ec49dd80fa 0x85c0f6824c93bf 0x12b24f0c351069a)) (q (w 0x262c13249e38a52 0x1494256426584b6 0x120c259498b8902 0x279e35180eb13cb) (w 0x1c1a4f4c47b0965 0x27ae351831d0a56 0x27b617382f703b1 0x1ab24f7c5610b21))) (q (q (w 0x5d413b49f18b8e 0xd4a4f9c1d504ba 0x13c15049f5828a 0x52c13f49f7809a) (w 0x27ee20d864093f3 0x27f630f862111ad 0x168a4ffc6730b25 0x16ec3564a018aca)) (q (w 0x28160c185949407 0x21aa503c61513dd 0x8ec1a84a098a42 0xd4c18d89ec9417) (w 0x27b44af4a0d86a2 0x2834121823b03b2 0x283e336858e92bf 0x1b62508c4550ab9)))) (q (q (q (w 0x178437246d98be2 0x285635986f09427 0x156a36cc2df0db1 0x155a50bc44f0a52) (w 0x1b52272c52509ca 0xdd42d54a198bc6 0x21a250ec6131437 0x16641504a1f860e)) (q (w 0x13342494a218966 0x1a4c2d786ac9447 0x289e2da86ae944b 0x762514c21306a1) (w 0xd4c18b831b0486 0x67c14e4a2b869a 0x28be4ff84a0945b 0x28c639684ef0dcd))) (q (q (w 0x1baa519c31703b1 0xc7414e4a3589de 0xd542b94a378d3a 0x7c010827e9473) (w 0x27ae39089ea9477 0x21a251ec5f90dc9 0x85447c4a3f8a42 0x290602285a691f3)) (q (w 0x9da521c6151429 0x1a2c13d4a458d16 0x292610b8704948f 0x292e2e184610cd1) (w 0x12ba181c3030009 0x1acc3694a4d8a4a 0x294602d83b8949f 0x294e16883070699))))) (q (q (q (q (w 0x28a618d8a290539 0x260252ac1a30541 0x8bc3df4a578636 0xdf42504a5990be) (w 0x29761be859494b7 0x9ea190c3230641 0x87414e432382e2 0x28b63508a2c94bf)) (q (w 0xf1a530c6a10545 0x263413d4a63872e 0x29962958890931b 0x299e0bd83070535) (w 0x27e2534c6150c9d 0xc1c14e49f985a2 0x29b6221865294d7 0x164a537c0270255))) (q (q (w 0x29ce1be8a718ac2 0x29d62f086b10dd1 0x29de3da822f0fa5 0x29e618e869d0545) (w 0x5d253dc9670e09 0x29f613d848f06ce 0x29fe23085b7078d 0x12602180490135)) (q (w 0x3ce07a800b01e5 0x123207ac04b0539 0xd8c2bf4a8189de 0x85c4b34a838bf6) (w 0xbe417481d8950b 0x74c0eb8304950f 0x2a1c10b89969513 0x2a3634387049517)))) (q (q (q (w 0x1bca547c5650b41 0xe5c53f4a918d66 0x1c1c318896694ff 0x25443bb4a938e16) (w 0x90c1a94951879a 0x1a0c2c24a9585e2 0x19ec3854a978dc6 0x7cc0ba47098e12)) (q (w 0xa4042470b804e 0x263e34b898e810b 0x30254cc6950d4d 0x1a5435640c18596) (w 0x29e61538a788597 0x25d2132c2ab04c9 0x147420449758d42 0x2a6e26c89b28813))) (q (q (w 0x121a0c3411515 0x1cf400247438e86 0x1cf63ae81d0800b 0x7423aec75f03a1) (w 0x1e141e641d18ec6 0x1d8e3c383cc8ebf 0xf323c2c78b0799 0x1e3c1e647878f1a)) (q (w 0x11e63c98478879b 0x158a3c5c79d0ac5 0x1ec439e45638f36 0x1d7e3d8875e8e7b) (w 0x1d72002c7b30009 0x1ecc3b1475d8f66 0x1d3e3d7874e8ec7 0x1d5a3a8c7af0ea1)))))) (q (q (q (q (q (w 0x1ebc3bb47578f5e 0x1dfe3d7877e8eef 0x74223cc7af08f1 0x1ea43c241d18f52) (w 0x1de63cc87788f0b 0x1d0a3c0c7990f01 0x1e643c347438f32 0x1d6e3b9875a8f0f)) (q (w 0xa6a3b6c7730ed9 0xf4443e477392ea 0xd0619483408f1b 0x16123c7c153138d) (w 0x133434486db0bc2 0x15d23c9c493091e 0x23b4135479982a6 0x14b41ea479b82a6))) (q (q (w 0x11fc1b4800c8f3b 0x1ea6277848d0926 0x54412a8253113d 0xf223d7c27304da) (w 0x1ec623085c306ce 0x170c230836b0791 0x21f64e2826a8f67 0x664476c6a10b4d)) (q (w 0x1e76293879c92eb 0x18344e2c1f90dcd 0x124c1f88685138f 0x2a2e2778889091a) (w 0x23a254ec3131119 0x17441e34a9f8642 0xdf44054aa188c2 0xdfc39f4aa3900a)))) (q (q (q (w 0x2a9624f84a308ea 0xd5c03b843707c9 0x1e1a21bc5ef09b6 0x202a553c51f0a32) (w 0x9ea554c80d0c2a 0x271c3714aab82ce 0x2ab62278552938f 0xfc44e34aaf8a5a)) (q (w 0x7b45424ab18916 0xd0418f8350950b 0x9045194341950e 0x28ce1a9834d0472) (w 0x8e4559c31b06a1 0x124255aca33150e 0xd041a64ab786aa 0x286433889308683))) (q (q (w 0x2aee01582769573 0x1b4a4f9c9f304ba 0xee255ec5710cda 0x10e42a64abf887e) (w 0xfd40fa860c9583 0x1a0437286e704ee 0x7bc4784ac38cf6 0x227a478c6eb0dce)) (q (w 0x1c1a562c17f030a 0x7d40ba4ac78d7e 0x1a1c13b82790056 0x6d2564c6eb0dce) (w 0x9e2565c14b02f6 0x7624f9c25d13e6 0x2412566c2410472 0x10e41e649058a0e))))) (q (q (q (q (w 0x1a142594acf885a 0x2b4e0c189ee95a3 0x134456ac5090a8d 0x2b6612c828695af) (w 0x2b1a56dc5070a8d 0xa9c4bb4add8d36 0x2b8633b828695bf 0x1b9a571c0530375)) (q (w 0x134456d4ae58d86 0x2b9e1f9808695b7 0x1bda574c1830b25 0xf02575c3130a2a) (w 0x3542464aed8722 0x1b9a578c4fd15df 0xe344374af387ea 0x2bde27383d495eb))) (q (q (w 0x123257cc4f9118d 0x18542c74afb81ae 0x29d43784afd8ac2 0x2bfe338828494eb) (w 0x2b1a580c1810511 0xc3437a4b038e2a 0x24a60628928960b 0x2862583c5e30add)) (q (w 0x1dbc1704b098d66 0xd2418e873685c3 0x1ad45674b0b86a6 0x2c3e062848c961b) (w 0x12441f9802906e5 0x19e21f9c0d50256 0x1adc36b4b1184ae 0x1c3258ac2d71627)))) (q (q (q (w 0x5fc2c84b178d36 0x8143794b198c32 0x1c544644b1b8406 0x1d7c3cf85f6963b) (w 0x2c6a590c1e1163f 0x2bfe101820115fe 0x8cc591c73d0ed1 0x2c9e00c8574964b)) (q (w 0x12b23c8c75f0f21 0x17da594c69f0726 0xc0c3bd4b2b83c2 0x9e2596c01906ba) (w 0x2a4a597c25b054e 0xa9c18e834b05e2 0x80c1424b318e3e 0x2cd60ef86da9667))) (q (q (w 0x27ba59bc03b0b25 0x15c259cc2050402 0x102c2c74b3b8ac2 0x2cba59fc405167b) (w 0xe459b4b4185ea 0x2d0e1ec835c966f 0x15ba5a2c6290cd1 0x5545934b478ac2)) (q (w 0x2d262148788964f 0x2d2e15382f512ed 0x2d361ef83e30ae9 0xa725a7c2a70545) (w 0x1a1c3734b51854e 0xf8c5904b5384fa 0x1e8e3b387a29643 0x1cac42f4b2b9656)))))))) (q (q (q (q (q (q (q (w 0x1c7c4324b558e2a 0x1c225aacb5510ba 0xe4c2d04b578c52 0x2d6e2b08b3696b3) (w 0x1b8a5aec47b0921 0x100c3784b5f8bc2 0x1b525b0c5110a96 0x1b525b1c5f103be)) (q (w 0x10a41db4b6592fe 0x2da6017800c96cf 0x2d8e2f8895316c5 0x6da5b5c60102e9) (w 0x78459a4b6d802e 0x2dbe23d88bc966b 0x21a25b8c6a3169d 0x3542484b738a06))) (q (q (w 0xc1c37a4b7588f6 0x2de628184ae96ef 0x2de25bdc14b0ae9 0x188a5bcc0db06ea) (w 0x1aec3794b7d8f4e 0x123c1f7850096ff 0x2e0e30088c89703 0x1e842fa42ff85fe)) (q (w 0x1eb43114b858f0e 0x18b40cf85a2970f 0x2e2e38882fe9713 0xc7459882431525) (w 0x152a598c71f0d3a 0x17bc3694b8d8852 0x2e46341870c971f 0x97c067898d14f9)))) (q (q (q (w 0x3b42594a7d9136 0x1ba25c9c6a3072a 0xc645494b958d86 0xc6453d4a938e3e) (w 0x29ee38f82430476 0x15ca5cbc6850915 0x3545974b998ac2 0x18a44e44b9b85e6)) (q (w 0x1c7c3148a7b0b6e 0x2ca623d8b28973b 0xf1a5cfc6130de1 0x115c1ea4ba18726) (w 0xfbc1b94ba38896 0x1b925d2c48d091e 0x18043724ba78d86 0x2eae0ec82ed1753))) (q (q (w 0x2eb6256804d01dd 0x151a5d7c5150a8d 0x13642a34bb1899a 0x1234487848e9767) (w 0x14442838786921f 0x14442838788976b 0x2ee638788c8976f 0x152a5ddc6270c9d)) (q (w 0x10ec2a64bbd8a06 0x90c11d81d88877 0xbfe17f8318977f 0xd4a5e0c4cd149d) (w 0xe341ea4bc38496 0x2f1e435884e978b 0x226a5e4c3d90add 0xd941e44bcb88f6))))) (q (q (q (q (w 0x2f3e35a86d2979b 0x169c2d0821d0349 0xf1c01183be97a3 0x2f56067848e97a7) (w 0x9e25ebc4450ca5 0x87c31f4abb9576 0x2b7656e859d17b3 0xf02579caf31771)) (q (w 0x2eb44484bdb8082 0x12bc06d828a97bb 0x2f861688a1297bf 0x193a365c4c10d95) (w 0x2f8e2b889ef035a 0x2f961ca80ed095d 0x25925f3c4830019 0x1fc0954be98c5e))) (q (q (w 0x2fb6318870497d7 0x2fbe2ff84f9111d 0x2fc634887170d4d 0x1b9455d8b6b04ed) (w 0x2f8a5b5c67b0d02 0x152a5f1c5610c2a 0x2fce21483b1080a 0xdca59ec3791679)) (q (w 0x2cfc2a54bf587e2 0x2fde01e8386967f 0x163a5fcc1890511 0x2cfc5fdc40307fe) (w 0x2ff63d28624967f 0x12b25ffc5130a95 0x184c2c84c018a5e 0x1b5c358866d0e1a)))) (q (q (q (w 0x301633786d69807 0x165c603c41b0745 0x302627083d48b2f 0x30362458c0b89da) (w 0x13420c84a90741 0x304639886ae981f 0x15f42484c138b9a 0x28400e80868afb)) (q (w 0x36c14d4c15813e 0x306630a864c982f 0x241a60dc7250d55 0x10641d34c1d8e32) (w 0x30862f1864e983f 0x1b8a611c69d132d 0x13bc2494c258e52 0x30a62fc86e2984f))) (q (q (w 0xd0618e869d0681 0xba45438bbf1565 0x15dc4e34c2b9456 0x29563508a54985b) (w 0x29ee34c862914f5 0x2902617c2d11259 0x17ec3354a418086 0x241e38d89069863)) (q (w 0x2c72619c5e10add 0x18c4543834b0cb2 0x1c541a04659932e 0x30d638a89968683) (w 0x1aaa615c72b1855 0x11142a64c378e4e 0x12c420c83a29873 0xde42c74c3b8966)))))) (q (q (q (q (q (w 0xc641a64c3d8c2e 0x2dac5614c3f952a 0x9ec4c6817496d7 0x107620e80969883) (w 0xa72621c2410691 0x27fc4334c4590ee 0x36c14d817b13ff 0x21a4623c873060e)) (q (w 0x5b42c04c4986fa 0x1a4c3544c4b8bfa 0x313e2f18a4e989b 0x31462d0828d0b45) (w 0x1602629c50f0a95 0x17043544c558aca 0x16bc2b2857e98af 0x316e5b4849098b3))) (q (q (w 0x263a52fc21f14bd 0x3d612d869701ea 0x69a4c7ca8d146d 0x13f44524a8d8096) (w 0x8943274c5d85f6 0x16bc2b28c5098bf 0x1c9c46d4c618d26 0x1026204840e98c7)) (q (w 0x2c1a632c61b06ee 0x11ec2454b078ac2 0x31a63488ac698cf 0x122a635c71b0e0d) (w 0x84c0d34c6d86ce 0x19aa638c29b18df 0x51c55a4c7388c2 0x31d607689e8956b)))) (q (q (q (w 0x11242a983470aa9 0x11842ad45558a52 0x31e62b2868e98ef 0x31ee245802d0919) (w 0x9fc13c825f16d1 0x2da606a82f30922 0x1c2263ec2510cf1 0x4fc4b64c7f8c62)) (q (w 0x320e28789b29903 0x154a642c0bb01dd 0xda42494c8788c2 0xe3c2d04c8981a6) (w 0x1a6431487029917 0x323e34f8b58991b 0x18bc648c52d0e11 0x32560a98b989927))) (q (q (w 0x5ca64bc69f0965 0xbec3754c9983ea 0x22f634f88bc9937 0x123a64ec2fb0dcd) (w 0x13f43744c9f86ce 0x1afc17c86e49943 0xd9c2c34ca38c0e 0x12c420c84b2994b)) (q (w 0x32a634a84b0994f 0x9e25f8c5cd17e1 0x13f44734cab856a 0x31a63878c68995b) (w 0x32be24683ef091d 0x21ba5c0cb810919 0x14c46544cb18732 0x32d6309858e9967))))) (q (q (q (q (w 0x1a9a65bc4f10aad 0x26f265cc6930b6a 0x11ec2564cbb8b5e 0x12b402684b0997b) (w 0x33061f8860c997f 0x330e34a847b197d 0x5ca662c5f90b01 0x140c2a946098c12)) (q (w 0x15dc3534cc7884e 0x33264448c270cfe 0x332e2fc85ff06e5 0x1c1a666c4270761) (w 0x1e4a5ecc70317b2 0x9ac136814b018a 0x333e23d8af88f27 0x1b9a668c44b0791))) (q (q (w 0x109c2a14cd38d0a 0x19ec3428cbe99ab 0x3366278855899af 0x124a66dc2490cd5) (w 0x11fc2464cdd86ce 0x2e9e2fc8ba699bf 0x2392670c47f193d 0x10543844ce38e5a)) (q (w 0x32fc0064ce58826 0x33a634286e299cf 0x33ae1f383eb0916 0x32fa676c1f90c1d) (w 0x16f43564cef8902 0x33ae1f48cea8b7b 0x28a678c4cd0a99 0x112c3344cf380fe)))) (q (q (q (w 0x170c1b383be99eb 0x198a67bc38d0896 0x104c1e04cf98c66 0x33f61d184ac99f7) (w 0x2bd267fcce50ccd 0xd9c6334af588f6 0x340e18382a49a03 0x15fa682c4810961)) (q (w 0x32642bf4d078d12 0x34263448c998b06 0x2352685c4610791 0x1c443714d0d8e52) (w 0x1aaa687c6bf0bf2 0x1c8c3544d118e1e 0x3456277848a9a27 0x345e2778713111d))) (q (q (w 0x14da68cc1990541 0x16d46894d1b87a2 0x1bee37d85369a3b 0xf0268fc757031d) (w 0x113c5f44d2180d2 0xa225f4c71d079e 0xe7c5f34d239102 0x2f9e34f84af0962)) (q (w 0x233a692c2170c81 0x1a8414e48cf846a 0x106c02283a69a4f 0x1682694c3bf0792) (w 0x12ec1e64d2b8d32 0x1a7c5b74d2d87c6 0x1d1e350874696df 0x34be31486990b51))))))) (q (q (q (q (q (q (w 0x34c6185831111ad 0x7c4699c02f02e5 0x34de2c08d358afe 0x163c2c9820b0315) (w 0x34ee2b289749a73 0x10d436983df0761 0x1cac3754d3d8bd2 0xbbc5ca4d3f85f6)) (q (w 0x33c3a24b9583b2 0x11541ea4d4188fe 0xc846114d438892 0x351644082869847) (w 0x1b8c0fc82c103b1 0xc0c69642c18dce 0x1b5c13686d5002e 0x740e14d2d84d6))) (q (q (w 0x7c0e1401d804e 0x12046004d478056 0xb6c36b4c018d36 0x110409f854a9a93) (w 0x34ee2d98d3a9a97 0x353634182fb0dc9 0x57a463c4ed118d 0x1d0c3a880e91602)) (q (w 0x1b6a6a7c7650ec2 0x108c31f4d5183ca 0x35441354d538442 0x1a1c5144d5185b6) (w 0xa2401e84a09453 0xffc1c44d5581d2 0x2aae06b8aaa9aaf 0x29e246ec0ed11b9)))) (q (q (q (w 0x2af26acca370096 0x28e42484d5b8bc6 0x65c05d80f09473 0x2aaa167c29d059e) (w 0x127a555c2a904b6 0x67c5004d5d8a06 0x67c18d829c9403 0x17842b84d5f8d42)) (q (w 0x2306460849e9ac3 0x327a6b1c68d04f5 0x1a644cb4d6588f6 0x15945ac4d678c52) (w 0x35a61f083b096b3 0x184c6b5c5030e11 0x35be38b86a89adb 0x1c346b8c685096d))) (q (q (w 0x35d638d88da9ae7 0x35de359850d13a5 0x35e6359850d0de1 0x29f26bdc4d90a99) (w 0x18a44b74a7d88fe 0xc645054d7d8e3e 0x282e61f8a951302 0x124261fc6130c99)) (q (w 0x18bc67a4d7f86ce 0x360638d86a699eb 0x58c0e54d838d22 0x361e1f5857e9b0b) (w 0x240a6c4c2610539 0x7ec306490385a2 0x1a142484d8b87f2 0x26fe06289be9b1b))))) (q (q (q (q (w 0x2a026c7c631150d 0x104c2ae4cd399a6 0x364e1ed84de9b23 0x2d841ff866f1285) (w 0x28063508a0096c3 0x1a2c2518a1d1181 0x1a8414d829d01b6 0x7bc3064d958a1a)) (q (w 0x17fc22d866a9b2f 0x366e233855a9b33 0x13fa6cec47b1501 0xaac07a44ff85f6) (w 0x32a623d8ca881eb 0x359a651c7151945 0x1a446884d678e22 0x13fe39584fe9a23))) (q (q (w 0x3142557c71d155d 0x1a4c5014c518d26 0x32ce23d8cb29407 0x31d2635c69118d5) (w 0x1a8c46e4c758d46 0x1e36273878c91bb 0x2e72579c6bf15e5 0xf6c5c74b9d8d32)) (q (w 0x2b7634d8adc971f 0xbfa505c71f1415 0x1cb455a42ff8e3e 0x28863508a20956b) (w 0x31925b1c1dd16c5 0x1c5432c4c658a3a 0x11bc1e7846c8cb3 0x14d41e9853888db)))) (q (q (q (w 0x169433e85a888df 0x14e63878af28a6b 0x27922d2c42b18c9 0x54c46945a98166) (w 0x2bce0b08b4a93cb 0x1bac5a986850af9 0x221c477457d8dce 0x1f22443c4fd01aa)) (q (w 0x362c0954885910a 0x29c59b889e91df 0x9bc13582030576 0x94419e8289036a) (w 0x77c1354c658306 0x60c1288c65036a 0x3194008826e98cb 0x15840c181b704a2))) (q (q (w 0x1ddc1ae4c6582a6 0x18926cfc7891b17 0x1e9e3d387610bce 0x16726d0c15b04dd) (w 0x60c1444da38e26 0x369e1f886ea9b4b 0x348a6d4c18314e5 0x118c2ae4dab8306)) (q (w 0xaec15e828488c7 0x25f64be85909b5b 0xdca101c2050406 0x163a2bdc02f0af6) (w 0x36c62b08daf86fa 0x12741d88471156d 0x13c40a2855c9b67 0x12326dac73508c2)))))) (q (q (q (q (q (w 0x9641444db791c2 0x13645d74db981c2 0x36f61be83b09b77 0x136422081410a99) (w 0x370609e893c9b7f 0x370e28a850f1079 0x127a6e2c4d90db5 0x14d26e3c5710ce6)) (q (w 0x178c59d4dc98c6e 0x37366e185469b97 0x148448ac3131229 0x254c50c4dcf81ce) (w 0x178c2ba49538bc6 0x4f409f87b69ba3 0x1a644ef85aa8f6f 0x36466c8855693bf))) (q (q (w 0x374e100820b0ca1 0x37560208045095d 0x15c41f085e711ad 0xe4c4c54dd78ae6) (w 0x39c145498b8d3e 0xda46904dd98626 0x1ae428b86f09a43 0x1e0e3c183889bb7)) (q (w 0x377628b851d11ad 0x151a6efc6890921 0x14ca6f0c54b07b6 0x10a446b4de3897e) (w 0x235c1ab856e9bcb 0x1d0c3ac818c9bcf 0x37ae3c287969bd3 0x12fc29b4d939b26)))) (q (q (q (w 0x37be25984191bdb 0x127a5acc5b116b1 0x16cc2d14df181ca 0x19926f9c5650332) (w 0x1d220f5c1f503d6 0x1d0c3a946658e72 0x1d5c0c5474982be 0x10fc328418b8ec2)) (q (w 0x37d618183cc8ea7 0x9dc51d825f0019 0x27d64f689f49477 0x37de3e188c50819) (w 0x15126fcc4ef0f99 0x153c3ba87cd1686 0xe1438487390a06 0x2b4c2c98a730c26))) (q (q (w 0x133434d87cb1b72 0x37ee0c1813b0ac2 0x37f625f841f07a9 0x22ac1fa8a93186a) (w 0x2e2c17f82f5163a 0x196c32f83be9717 0x37ec1ba87c9069e 0x12242b7859314e6)) (q (w 0x2cec0a5815504fa 0x1a6c3e387cb0306 0x15845c586810d3a 0xbfc6b38df70fa2) (w 0x2c742f088ab0e2a 0xf5217fc7cf05ea 0x30d45638635097e 0x22ac1fa87150d32))))) (q (q (q (q (w 0x2b1a32dc2f5163a 0xfd438a8c351bfa 0x197e17a8b1d1156 0x1afc38a8a3d05fd) (w 0x50c1a742ff85ea 0xa2433a85909717 0x1f4c2f08c5e9bef 0x19d424d828898bf)) (q (w 0x60c2c885950a8e 0xd2c1a788c50276 0x184c27787cd18be 0xbd458e84cd0e2a) (w 0x1a6c3e5869d0f8e 0x1f4432f82ff1156 0x26cc3e042ff8cb6 0x1f3432fcc5d0cb7))) (q (q (w 0x140c25f83d50a5a 0x133438a82ff0e12 0xbd458e88ab07ea 0x317e62e87c085ff) (w 0x22ac266850f0cbd 0xf5232fc8ab1bf2 0x1a6c2ce84bf0a62 0x37e432f87ca9bf3)) (q (w 0x2c7445583f50e2a 0x97c5ee4df985ea 0x197c3e582770d1a 0x7d46fc86ff0e02) (w 0xc6418e82f5163a 0x2b4c3e8465f85fe 0x231427383d50c6a 0x1f3c6fc86130cbe)))) (q (q (q (w 0xc7418c87c71946 0x22ac58e83f505fe 0x22343e342ff85ea 0x1f2232fc307063a) (w 0xc4419e46ff90e6 0x3ac2584701830e 0x369a5eec4830d46 0x54c13743ef87de)) (q (w 0x22fc4f287c69b4f 0x30d26fcc7d5055e 0x840e24d8f9b1e 0x1a1c3714dfb8392) (w 0x7ec0fc812a9bfb 0x1d7c3ca84dc9bff 0x9b400b87489c03 0x7bc1a7474984d6))) (q (q (w 0x100432641ef83f2 0x25da701c61b0de2 0xe7c2d349778552 0x142c28287889c0b) (w 0x2a7c0c8895a9c0f 0x1a8468c4e098536 0x382e00f83c09a33 0x21e2706c3690926)) (q (w 0x5ec50d48798d66 0x38460bd85a29c1f 0xe826f9c6a11be5 0x3144694e13808a) (w 0x385e2d685a29c2b 0x38662d1804f0b41 0x386e3c4877f0711 0x387612881830509))))))))) (q (q (q (q (q (q (q (q (w 0x27c270fc1830371 0x11ec67e4e218d2a 0x389634a8cc31c47 0x25aa713c5eb11ad) (w 0x1a443824e298306 0xc4c1454e2b8e36 0x38be1ba8afc9c5b 0xa7a718c183123d)) (q (w 0x290a546c29d151a 0x11143284e338a2a 0x38de0a3855c9c6b 0x1e0a71cc6990e09) (w 0xdd439d47838606 0x1a842d58e3b854a 0x1604699857e9c7b 0x390606289c29c7f))) (q (q (w 0x1612721c4750cf1 0x38424f4e4586e2 0x392634c8c349c8f 0xb601680b50019) (w 0x345205ac9930509 0x11ec63d4e4b88f6 0x79c2b84e4d89de 0x83c46b4e4f83c6)) (q (w 0x394e43688669ca3 0x17a4ffc37d13fd 0x3a4517405f8cca 0x60c4ff4665870a) (w 0x39563a88760945f 0x39c439415d82ba 0x396634082769caf 0x1eb260bc307182d)))) (q (q (q (w 0x13c1d14e5b8ece 0x397e30c88d69cbb 0x178c730c1531675 0x399635986d49cc7) (w 0x27f2733c7430eb1 0x52c1394e69899e 0x39b61be8afc9cd7 0x36ba737c1ad0b21)) (q (w 0x2682738c8670ce6 0xd6c2b94e73887e 0x39de39f8e7582aa 0x39e62f385e511ad) (w 0x161273dc18314b9 0xac0b94e7d8296 0x31262868c489cff 0x1bc2740c25304d5))) (q (q (w 0x1272741c5110c3e 0x3a161be84730a2e 0x29c2223c791088d 0x2cea3c8c185070a) (w 0x1cfa538c9ef035a 0x1b4a743c7610302 0x1b52744c6b50976 0x235c745c6b705aa)) (q (w 0x3a3e30e87609d1b 0xe82748c1df11ad 0x7843264e93809a 0xd5c1d84e958ca2) (w 0x3a663ae87549d2f 0x17a436983db0c99 0x3a6674c818c9d37 0x326a74ece9b11ad))))) (q (q (q (q (w 0x269274fc72d09ee 0x119c33349a581a6 0x3a8e33685909d43 0x152a752c61513a6) (w 0x4f42a54ea78f6e 0x3aae26788d69d53 0x1cfa21dc4d50875 0x1d340654ead81d2)) (q (w 0x624332474d8e72 0x81c10785908ccb 0x3ac60f386529d5f 0x6e2759c43f0a85) (w 0x3ad61c48037007a 0x127475bc4071429 0x355c24e4eb98a3a 0x3aee2f886d49aaf))) (q (q (w 0x6dc0dd8201031d 0x3afe01e81b69d7b 0x3b0617a872d1591 0x3b0e37486b10de1) (w 0x1dc2762c6b70da9 0x77c0e8c2e303a2 0x16dc23083be8ee3 0x3b2612b87649d8f)) (q (w 0x235a765c52707a9 0x1d82766c38302fe 0xbfc3ec4d1f9a3e 0x3b463e287d71d9f) (w 0x299e7528a671215 0x762769c1a30b4d 0xa7c76ac3170636 0x2d4c2f08b7a9daf)))) (q (q (q (w 0x445b64b538dd6 0x4400b81ba96db 0x34be2db8d2e96f7 0x193276cc7551d79) (w 0x2c1276dc3ff080e 0x1ae41e64b058d76 0x3b7637b86f5080e 0x1f1a76fc1e10375)) (q (w 0x1bd2770c7c51682 0x34aa771c6bb0576 0x3b962d686290aca 0xa922b1c7870ac5) (w 0xbec3ef4ee78d3a 0x1a7418e89969dd3 0x8b411487609dd7 0x3a0616a8e809ddb))) (q (q (w 0x3bbe3eb8a871149 0x1f42778c6710da5 0x39ac54b4d2f9a5e 0x2a5e2fc88d505a2) (w 0x6da735c0371d7d 0x39ac25080390066 0x39ae2fc8d3e8067 0x2c0e34e831d1605)) (q (w 0x3afe38a872d1091 0x3bce0a682d904e5 0x128277ac2550605 0x18a471c4ef781c2) (w 0x15943148e169df3 0xc743834e178d32 0x15c1da4efb8d3a 0x1a0c2bf4efd86fe)))))) (q (q (q (q (q (w 0x1a6431b8da29dff 0x3c0e2d6857e9e03 0x5ca56cc0e115b1 0x1ac43814f058c0e) (w 0x3c0e2b28f029e0f 0x194a784c2a70f8d 0x3c2e32686270452 0x1b6a588c6b71621)) (q (w 0x2a424fccabd13f2 0xb82786c20b040e 0x2cc43e342e18e7a 0x3c4618488d69e1f) (w 0x3c4e390871f1085 0x27e26cdc1471b35 0xbc418c49f98bc6 0xd4c11e83189e2b))) (q (q (w 0x1dc1f24f17869a 0xc64467835080ef 0xd3418b88ce9e33 0x233c5594f1b86a6) (w 0x2ace78d82e9150e 0x38240ec8261059d 0x2cdc69c42cf8d3a 0x3c7e338826a9e3b)) (q (w 0x13cc1ea4f218dae 0x18dc31a82c11e47 0x1afc34c8da3158e 0xdfc2504da38e26) (w 0x1f403f860c9e4b 0x1c22793c12b0dd2 0x3a47924f298c26 0x3cb62e88c729e57)))) (q (q (q (w 0x3c5c17382f71e31 0x8fc0ec42e78e42 0x2ce446b4f17846e 0x3cbe58187d69e33) (w 0x3947924f318f8e 0x200458187f29e67 0x25de0b489769e6b 0xd2c11a823d059d)) (q (w 0x107c29942cf863a 0x382279bcac7132e 0x7c43754e098642 0x1342df83a69e73) (w 0x14b42a883c10792 0x3cee35a84bc8aa3 0x3cf623085d10cd1 0x25d279fc6190ca1))) (q (q (w 0x6324bacd190d16 0x3d066dc8ad9040e 0xa727a1cee10fad 0x34a479e4f458d16) (w 0x5e27a3c2490ba2 0x3d260e181c90b8a 0x9aa7a5c61d0de5 0x1cd44af4f4d83ca)) (q (w 0x3d3e30e864e92bf 0x3bfa4bac5b912e9 0x3bfe61485c50bf2 0x3d466fd81790389) (w 0xec27a9c44b0c85 0x2efc1a74f5587b6 0x283411a89ec9eaf 0x27ec2d14f1b9e36))))) (q (q (q (q (w 0x11541b283c09eb3 0x2ebe09e8bae86cb 0x3d6e12d898d1dad 0x83c7aec1e705c1) (w 0x3d861838a3e9ebf 0x168a7b1ce130391 0x18cc3334f658c5a 0x3da61ee83b09ecf)) (q (w 0x7627b5c7291851 0x50c1a44f6d8c0e 0x25fe4bf89b49edf 0x16f27a7cb1b1e9d) (w 0x77432745bd8d26 0x3dce0c385909ee3 0x17a47134f758c32 0x13d627a83d49c4f))) (q (q (w 0x1bca7bbc2fb0fb9 0x374c6f44f798416 0x194c201864e9ef7 0x3c6e0a28f1a9efb) (w 0x3dfe2fd83630b0d 0x27b417b863112dd 0x3c8e2718f229f03 0x21dc20d8f171ec5)) (q (w 0x66468c897504c2 0xf2420883a692eb 0x184c29a4d19878a 0x3d8e31a83a09e2f) (w 0x327c1c67d0b05 0x17243564f8593ee 0x3e2656785429f0f 0x384a3d1c7a30be9)))) (q (q (q (w 0x355c2a14e138836 0x3e2e22d855c9aaf 0x3c6a7c6c4570cd5 0x5141734f1b855a) (w 0xe141c18df485cf 0x3c5e1ba8f169f1f 0x211272ace5502bd 0x1b34458872d0a1a)) (q (w 0x3e4e0f181d09f23 0x9243008ed50695 0x1afc1674f95855a 0x138c16042cf855a) (w 0x1afc5638da31e02 0x3c060a585829b47 0x1e6210ac21511e1 0x299a7cbc6eb0bc2))) (q (q (w 0x206a533c49f01b6 0x31363548c4d0d2e 0x20627ccc44114a1 0xc627cdc8130b8e) (w 0x3e763838ca39946 0x2a1c18c86370e09 0x1afc17c82fb0fd2 0x1c1420f8ac69f3f)) (q (w 0x376c7c74fa18d7e 0x16ec3534fa39286 0xad417a8b6a9f4b 0x1d045464fa78e4e) (w 0x3bcc3d74fa9853a 0x3eb632c85d89f57 0x3ebe13989030f1d 0x18fa7d8c5c70d4d))))))) (q (q (q (q (q (q (w 0x180418c4fb3843a 0x93c53589929f6b 0xbe417a8d3294d7 0x2322699c57f0b02) (w 0x19a26b3cd671f6a 0x3c142c14fb58c56 0x5c42c14f058afe 0x12c2d3436b86d6)) (q (w 0xf54225866a9f6f 0x1b045df83631f73 0x9846934fbb8afe 0x3efe46781c89f7b) (w 0x28f45d386831f75 0x18dc7244fbb8bf2 0x2b1c25f8f369c93 0x2b1e34c8ca3114a))) (q (q (w 0x14d27accf590b4d 0x3b546934fc1871e 0xacc12d819915e6 0xbe418c8e489f87) (w 0x170c7dd4e49950e 0x3f1602983c09f77 0x1c2579caf31da9 0x6447a84fc78082)) (q (w 0x2e9c5df4f51855a 0x255e1b18956974f 0x7627dac44b1f69 0x1a0c3618c510c5a) (w 0x18040ec4fc98c02 0x1b0c5c486eb1f97 0x322a7e6c6e70d06 0x34dc51e4c8b8c56)))) (q (q (q (w 0x1c8c2fc867b0cfa 0x13ac3744d378b82 0x5ec78b44eb8d82 0x1b0c5c481d89e2f) (w 0x16b462a4fcf8d06 0x3f4631f899698ab 0x103a7d2c6931f49 0x1b0c7b6408b8116)) (q (w 0x1b8c3418e3e881f 0x399e733818e9fa7 0x1baa7eac3eb138d 0x103e17786e7081e) (w 0x1b8a7e8cfa11fa1 0x3ce44c84fd59faa 0x7c42c249918c0e 0x3ce602b896883e3))) (q (q (w 0x397a7ebc6371401 0x5341354e5f8c2e 0xa60148ae69fb3 0x2d62573c6951835) (w 0x170c7bf4b598d3e 0x36663948d989837 0x322a5c4c6a11711 0x7845954c8b8b6e)) (q (w 0x257e0a2895e9657 0x3e7a559c2ad1565 0x14546404f7f8e2a 0x3e7e2da8fc89903) (w 0x80a7cac72b1f29 0xc7a04203830e 0xb3e38a82ce8007 0x368a4bac5b912e9))))) (q (q (q (q (w 0x1c7c7c04da38d32 0x3e06346848c9e83 0xc0406a84fd04f2 0x7e4465860c8603) (w 0x15dc63d83730dce 0x19fc24583f10d5e 0x1aac33d84ef0dc6 0x1c4c6d148cb8e4a)) (q (w 0x368e17d8f408e27 0x3e9268ec6931a39 0x17346894f418e4a 0x10d402c8df49a27) (w 0x1bac3618fca9beb 0x3f2e1778fc98dce 0x3f6e22586330cd1 0xd4a7eec3071c39))) (q (q (w 0xa926cbc6e51b2e 0x3a4a7efc67b0d0e 0x37cc69d89750836 0xec46fa83b492eb) (w 0x3a4e72d86269beb 0x1bda457c691115d 0x14344a180b51e2e 0x159469a8c549fc3)) (q (w 0xa9418386f69a6b 0x169c29a868b0c26 0x250c24f837501b6 0x7627f1c50d0d42) (w 0x1b9a176c2ed15ca 0x54c7d74ae58d06 0x3f962f0878e9f5f 0x63a7f3c7250d4d)))) (q (q (q (w 0x3fae0dd8fe9806a 0x309a7f6c6c1138d 0xd9c4998f050056 0x3432613c5650b62) (w 0x3fbe2d685f91a6a 0x3fc627384f907a9 0x24fa4d8c0cd1361 0x30da2ddc6930b76)) (q (w 0xc747d04ff3855e 0x143458187d89feb 0xbec5194ff78a06 0x4f409f87c10f6a) (w 0x13f464d4ff98276 0x3fee72488a49937 0x29ba7fec62d0cd1 0xd9c4998f050056))) (q (q (w 0x3ffe2b284fd0b62 0x266c800c02b0925 0xcfc7fe500386e2 0x23442db8fcd150e) (w 0x1cb427786a108c2 0xd3c11c88f09ffb 0x1a842db8fcc91e3 0x1afc4e2888ea00b)) (q (w 0x11cc1818ace938b 0x152c21687831286 0x8ec1a747838a1a 0x152a7e5c2fb1f96) (w 0x11cc567500796c2 0xa926abc5431aae 0x54c3e75009849e 0x17843c787cea017)))))) (q (q (q (q (q (w 0x40363e186eb11aa 0x9b476a819f2011 0x1a8416882f9150e 0x403e0cf81d8a013) (w 0xc1c3e782a50c0e 0x1b0c2f086f50f1e 0x1b9c37586870d62 0x3b0a808c6a10f86)) (q (w 0x1e0a809c5e10c8e 0x3c33b82550066 0x16c449a8f0504de 0x1e3c3e7856506ce) (w 0x1f4c49e87c92026 0x3fec3ec90110e56 0x3fdc2a3854b099a 0x1f142c487c32012))) (q (q (w 0x3c1609e87c0926b 0x4036806901589fa 0x40247fb90152021 0x405e7fa8ff0a023) (w 0x1a8480887d9114a 0x83c39e5011a012 0xb8c4c98ec30ede 0x9bc2f085e71dc6)) (q (w 0x1b340a9878f04e6 0x1bdc50e8942a033 0x340d1813110da 0x1f3c2b289a51362) (w 0x1a843e181092032 0x1f1406d90091fee 0x1f4c80a8f050fb2 0x24d4808872b0e2a)))) (q (q (q (w 0x24d63e387c501b6 0x23044368ee31ca1 0x13341ff8ffb0fb2 0x11cc2a38de10a96) (w 0x1d4c3e44a1d893e 0xd3c2d88613044a 0xa4c3e985a70b56 0x3fe48069011052e)) (q (w 0x394609d85650d42 0x1d842d88aa50f91 0x3b8c309820f0b42 0x1c543ec88c110da) (w 0x1f3c2b28a1d1ca2 0x5340a8815305a2 0x22041ba826f04da 0x3fdc49a849f0946))) (q (q (w 0x1f143e187c70d42 0x1ca43888848926b 0x39460a88ebc943b 0x403603d80d30255) (w 0x40462b285b11265 0xd4a80ac0d90919 0x38f210ac34d042a 0xf540cf86390a42)) (q (w 0x181c3028ed503b2 0x1b0c360878f0f9e 0x2b9437385e10d0e 0x1cb43e187c5146a) (w 0x1f342778ffb0fb2 0x309c79287c8a033 0x19dc0a98fab0f9e 0x9cc3e080db03fe))))) (q (q (q (q (w 0xbec8048a8704da 0x1f1c3e6901905a2 0x24d649a87c50f86 0x19aa613cf9f0dcd) (w 0x2a1a792c2491f2a 0x9244ba82f91ea2 0x1a841568ffd1f9a 0x38ea4bac72d09de)) (q (w 0xc1c309853510ee 0x3f8c337886d0de2 0x122a71dc6a10a1a 0x10d41f24f9587e2) (w 0x12f21f2c5e506ae 0x3e7e28b84730d72 0x3eae16982d90ec9 0xb3a7e6c3e706e5))) (q (q (w 0x542b94fe39c92 0x3ff613082a48ae7 0x349a804c25304d9 0x184c18385ab0d16) (w 0x128c460886d06ea 0x148480cc6a1093e 0x1f6415681992037 0x127280ec4951fc6)) (q (w 0x1bdc43686131436 0xa84183868b0a42 0x1f6480e80db0536 0x1a8424a82ad1fc6) (w 0x24d649a87c70332 0x1f1278bcf171181 0x3fec3ec8fe3953a 0x24d280ec93509de)))) (q (q (q (w 0x3e847f84fe39fc6 0x1a6480fc65f1ff6 0x3f8e3e28fe30fb2 0x2bfc30e8dd30421) (w 0x1dbc39e83110412 0x39cc49e811705c6 0xb8e2868ee3087e 0x1dbe286886d1fc1)) (q (w 0x3a4144803d0945 0x1d0c3ab80029fc3 0x1dbc18887650ec2 0x3f844f287c30b7e) (w 0x1f2480887cf1b42 0x1f642868ee305c6 0x3f8c39587150fa6 0x234c0a5892103c6))) (q (q (w 0x1624366901d0f9a 0xe49a87c504a2 0x1a1c3588b9f1c79 0xb8e3588b770d06) (w 0x37cc1ba86131185 0x54c43e476f9a76 0x230e06d901890fb 0x38ea49ac36d07a9)) (q (w 0x2e7e2dc8b778332 0x2304552840716f9 0xc1c76e4b7d8946 0x8560a282149a77) (w 0x23c26f9c0051db1 0x4ac6ff80851daa 0x1dd41af408585f6 0x1b9c0428d8c9bff)))))))) (q (q (q (q (q (q (q (w 0xbec39681451d3e 0x67c171408589fa 0x1f44778f27172a 0x2e560a1812b1ffe) (w 0x230424f820f10d9 0x5346a74b7d96fa 0x1cb410a4d4f82a6 0xbec669421585f6)) (q (w 0x34fa669c4ef0e56 0x1c8c27e82fb184e 0x353e1288d4e984f 0x14ca71ec3071119) (w 0x127a299c3cf07a2 0x1a245204e9f88e6 0x16dc2468a7f0cfe 0x3a3a53fc7c90f52))) (q (q (w 0x10d432986510bda 0x2a922f6c7891dda 0x271a747c73f01ca 0x1f0c0cc876f05c6) (w 0x16943c485ed07ae 0x5340da42e38fa6 0x63c3b988b91dda 0xc1c3b0875503b6)) (q (w 0x1bd430e800501b6 0x1ae46ed8f33093e 0x31c74782e308e6 0x1cb404287c10192) (w 0x162454e8b050f8e 0x13bc3e28003018a 0x2a2a042c7d30a42 0x2143e48cdd0e5a)))) (q (q (q (w 0x2162778003018a 0xb8e3a6801704d5 0xa23b7c5b912e9 0x11f461284910c02) (w 0x284210853b0d82 0x51c12585590146 0x13bc029888508ce 0x3946f940298e52)) (q (w 0x1f3c0a9802916fa 0xa043b787c31fde 0x13bc0628589092a 0x1f6404286450a42) (w 0xc3e080c70192 0x2df2014c3a90f8a 0x162401487c701ce 0x1f6404286450a42))) (q (q (w 0x1f1400187c10192 0x13bc0428cd314fe 0x1f6400180c50f9a 0x29c008874c8053) (w 0x11c41aa849f157e 0x36cc246849306fe 0x24f473984cd0226 0x14e28680c5087e)) (q (w 0x6da042c5bf16ed 0xf401b8d7f2016 0x1dbe24f84a308e2 0x52c0a990110f9d) (w 0x29fe23a8e4692eb 0x31427e82fb1729 0x3943b74b778006 0x4f42a38783099a))))) (q (q (q (q (w 0x2ddc3e080c9018e 0x2143e18c810f6a 0x1f1400180c50b12 0x14c3e487d30a1a) (w 0xc3ec80290fa6 0x21654e87c680a7 0x14e3e287d900a6 0x10cc3ad8d3b0549)) (q (w 0x2db41dc8ebd02f6 0x29c3a680170022 0x250c799849f01b6 0x124c346847106aa) (w 0x3143e084fd11e6 0x2d223b7c2810a1a 0x1e0e6f0854b15b6 0x324063813d1d1e))) (q (q (w 0x1a8428685890ede 0x13e47da83d48edf 0x6d4802822509ce 0x25d42db872b150e) (w 0x5ec0cf87c50f86 0x1dbc3e485b71c76 0x1f140018b9f0f86 0x1f640148053010a)) (q (w 0x373c3ec40038f8a 0x14e2dd87c88053 0xcf2042c2af1a39 0x3fea2ddc31102fa) (w 0x1dbe34c8715202e 0x407a5a4c4d711ad 0x1f145bbc6990e2a 0x22344114b7d8006)))) (q (q (q (w 0x2c060748b00972b 0x1e6a5cfc0c51f5d 0x116c1ea4cd385a2 0x15746c8878d1a3b) (w 0x178443e48d191a2 0x34ee61486e3107e 0x1e6c6f9c0c5156d 0x26fc1394e479f5e)) (q (w 0x2e1a4dfc1530f36 0x3243a14b878ece 0xdcc68a4e73818e 0x39ce7398faa9d7b) (w 0x3d9a76cc2511261 0x3b7654386e1067e 0x3fd203ac07503d1 0x341c64f41e98d3a))) (q (q (w 0x341e2fc83670b86 0x271a6d0c0c91b41 0xc742998f3709ce 0x3c9e35f869d1606) (w 0x3cce13982551659 0x3f8e273847d0915 0x3a626b3ce491acd 0x3f867f08fef861e)) (q (w 0x128c2a283ab0f91 0x339433485d10ade 0xf542b083190c5e 0x139c3e785e10c02) (w 0x229451e8b1d099a 0x9243e88bef0d7e 0x1b8467f83d48757 0x2484062848d09ce)))))) (q (q (q (q (q (w 0xc643188d8f0cfe 0xeac16882f9150e 0x1f0a1d5cbef0492 0x4f407383ab1b56) (w 0x31743e887c10a1e 0xf5427388a48757 0x1b86318862f150e 0x1f1a4ffcd6b13fd)) (q (w 0xc646c78ce58d3a 0x339479b4cff85f2 0x2c7427386010632 0x14f424a8cff114a) (w 0x33966b383ab8756 0x33fe2fc85ad1a69 0xa722a2c4cd0a89 0x36aa69ac67f0d1a))) (q (q (w 0x19cc24e4d6b81ce 0x33d667a83d49b57 0x3a5a6f9cdf30f31 0x19cc51c4e978866) (w 0x1b347684a3988e2 0x924159834a9feb 0xacc0b082769fff 0x74c0ea8324a00b)) (q (w 0xbe418c8d8e864b 0xc643008bb89b1f 0x199a5dcc6911b1e 0x405e209860103da) (w 0x1f4280cc5c71b05 0x1bfe3e380e70dfe 0x3c402080870139 0xa6c0a4826313b6)))) (q (q (q (w 0x14cc1578341146e 0x406423486ff18d2 0x3f446a9821d042e 0x139c7fd89c5138e) (w 0x3cdc7d085030a66 0x14f424a8c691c56 0x21e3488c5d0d7e 0x21a10bc4450f79)) (q (w 0x21c18e87c71c7a 0x1bfe30283d4810f 0x31ec3decbf50915 0x178459d4c698dc6) (w 0x60c6ec87d89fa3 0x1f1c34987d10f86 0x2a743ec4dd98d2e 0x407e73087cea03b))) (q (q (w 0x408614e817b14e5 0x13e41ea84531db9 0x17848108dfd09ce 0x30ac0a9832b1676) (w 0x114c65a86669bfb 0x1bac27384f907aa 0x37f41a58ed50c02 0x5243e4824b06fa)) (q (w 0x15841578c2b1a26 0x1f0c29e87cf0f8e 0x1f42689cdd9203a 0x407468987c7010a) (w 0x3b541578fa8810b 0x17343534d138f8e 0x18043438d129bfb 0x309c17d8d3f0dce))))) (q (q (q (q (w 0x376480e808509fa 0x309e3418a3c810b 0x2142e08d370d4d 0x344e1008b24810b) (w 0x9447308be11261 0x227e0ac889e97c3 0x31a264ec4fd1939 0x24d2634c67b0cfe)) (q (w 0x34de6148eff0d82 0x60c144867714b5 0x1aac2bc8fa69a7f 0x21026ecc2f5056a) (w 0x201c3fc883f1cc2 0x391c3428d3a900f 0x3b761aa87989a77 0x3bfe34285e10922))) (q (q (w 0x34ec16886e70dd6 0x39ca69dcfaf018a 0x9442dd88d31602 0x19d46b08c249f4f) (w 0x13bc72389310d0a 0x3bfc373501d82a6 0x31480e82d1146a 0x234277fc4ef1f5e)) (q (w 0x1f3a468c4ef0676 0x2a5a80ec7c31dfe 0x199a54bc491018a 0x39fc2485023883e) (w 0x18cc5434e7f8b0a 0xba45df844f0cce 0x2a1c5df8f66a04b 0x405c2ce4f6785d2)))) (q (q (q (w 0x308e317869d1846 0x245280bc5271919 0x373c784491581ce 0x2d4a813c4ef1d82) (w 0x239434282f5156e 0x3f265438fc896a7 0x2a1a814cff11a6d 0x324267cc24919f2)) (q (w 0x116c333502b863e 0x1f446d887c8a05b 0x276c7e38f48a05f 0x3d440c888ff0ba2) (w 0x9241568ab51daa 0x373c3e34fc783a6 0x13bc7e48fc72063 0x2fbc7655033892a))) (q (q (w 0x1c2471e87c6a06b 0x22a43178c230a5a 0x3af2611c7c50fb2 0x37d271ec4ef18f6) (w 0x36e40628617156e 0x60c5808921140a 0x39c255bc37d04a2 0xa2275ec5030c26)) (q (w 0x40de0c1825101ce 0x1f0a6b6cd6d1399 0x2ddc3e8501fa03e 0x345c2f0901f16ef) (w 0x40e637686cd1da2 0x15a437686cd1139 0x2adc5bb489d89de 0x1b343e18f310f92))))))) (q (q (q (q (q (q (w 0x3b4427788a905a2 0x12e437686cd113a 0x1bfc23e8c6d0a4e 0x40aa44ec4ef1a2e) (w 0x1b347778ab78c76 0xe742d54b7789de 0x30d21cec6390342 0x2cb433f8db10c26)) (q (w 0x199406280c70922 0x104078502b9242 0x38244d685d50aa2 0x22e4559869d1ea2) (w 0x6ac36687c71e62 0x271c1f888ab138a 0x233c5438d170d7e 0x3fec2b388a905d2))) (q (q (w 0x40ac2b7455189de 0x1f442a8902b8ac2 0x3b443e08ffb0632 0x1bb424a86cd0f9e) (w 0xb442f08c5d138a 0x271c1f883d71152 0x154668b86bf09de 0x1c2430980e71399)) (q (w 0x1f2418f87d106fa 0x1b3477787131e62 0x1bfc23e852718da 0x1c4e2778d170aa2) (w 0x22a64e683071e51 0x362777c4490aa5 0x183451a4f318166 0x271c34382f5200a)))) (q (q (q (w 0x11542a9500589de 0x40ee15786aa88ab 0xadc459503d8d2e 0x40fe3428e3c9167) (w 0x234451a86e70bfe 0xcec2ae48d189de 0x410e3738fd52083 0x122c675904107dd)) (q (w 0x234482186851c7a 0x1a1468a48d189de 0x410e3218666a083 0x40fa822c8d11195) (w 0x3f562778fd519d6 0x2a027f3c67b1fcd 0x4102664c4ef1992 0x13bc51a86e70aee))) (q (q (w 0x1bfc6748d14a07f 0x3f9a674c4ef126a 0x345627786e7207e 0x2cec1ab8e4f163d) (w 0x15840a98c951262 0x40fe28184a29fcf 0x41066b383ab0ff1 0x411e6b383ab1081)) (q (w 0x219c1058b3d0f4d 0x2cb439f8db114e6 0x19dc05582530032 0x2c74168893104e6) (w 0x32542b883e10bc2 0x1bb42b081530f22 0x2ac1d5883e8157 0x3fd46b39041208e))))) (q (q (q (q (w 0x1dc45bd40ab8dda 0x3e9c7718a7f0e9a 0x944580850d0b76 0x11cc30f8fe68ee3) (w 0x1e9e4338db10cee 0x1dd47d78b7b06b9 0x2cfc3af84cd1642 0x1f8409e8adb0a8e)) (q (w 0x158436687a71936 0x54c59d83e10bc2 0x370c3e187d9192a 0x1f423f0c645092a) (w 0x1f863f082670006 0x145c1e68ef51fcd 0x1e443d383e106b6 0xff44208807192a))) (q (q (w 0x34ec7f8884916fa 0x1b343f087f9104e 0x2ae13380ab0c8a 0x1f3a3d3c0031095) (w 0x35c3de40ab8156 0x23945a986eb0d0a 0x221c32d84cd05ea 0x2ac7fa850d0f8a)) (q (w 0x1ef6266865a8157 0x1532055c0ab0f99 0x1f8621984d789ae 0x3e5a055c0ab0f9d) (w 0x37842a38b2d099a 0x201e5be87d08ff3 0x29c3fc8b2d19a5 0x31451c849f0066)))) (q (q (q (w 0x37842a384cd1f5e 0x33943ec47f982a6 0x1dc44984a399fea 0x54c366825113ca) (w 0x4f47e587c08ee3 0x4ec7e487c70636 0x133427e865a9643 0x14343fc8b21165b)) (q (w 0x2b223b8c7710752 0x13343e282f51e12 0x1f023fcc50d0a8e 0x3d0c3e28b2181aa) (w 0x1dc43fc86cd027a 0x2ac51c8dcf0f86 0x1dc628689148157 0x2ae3e680ab0f9d))) (q (q (w 0x33323fcc5b71f69 0x24d44198f6706fa 0x39fc42c835506ce 0x1b0417c82f519fe) (w 0x30a446a86830d0a 0x151a51cc5f91a1e 0x28e459ec4cd0a1e 0x232467f83aa96a7)) (q (w 0x4f43f74cd38bf2 0x28e427e8cd31a1f 0x28e67678ff516a6 0x3d9c21384531d4d) (w 0x17e454b89351936 0x30a446a86c10d0a 0x333254bca390a1a 0xd5433388051546)))))) (q (q (q (q (q (w 0x3f4c73f8bbf0b86 0x17e417a82f919fe 0x1b0c342868311aa 0x1bc43098a971852) (w 0x28e42868c290d62 0x139c7b383d4900b 0x2e9c3334a9789f2 0x28f435886f10c26)) (q (w 0x150c21385f9152e 0x28e42868805099a 0x23543418d32900b 0x2aa51cc5f91852) (w 0x2542055c7cd100a 0x151c2a58b4309a2 0x56c79a8503127a 0x2cec8158b3f0ade))) (q (q (w 0x3fec3ed87fd0ac2 0x200c3f882fb0632 0xb4436687fb0ffe 0x18341f883d70bc2) (w 0x21f43e747fb83f2 0x28f62f0880585a2 0x30d454bc67f0915 0x193a551c8110632)) (q (w 0x202c551861314e2 0x203440488111ff6 0xfc42f087fb147a 0x1f6a3fdc1f90c1a) (w 0x1f72405c2fb027a 0x28f4538c2fb027a 0x6d23fdc7fb1016 0x2cec51ec1bb1fd2)))) (q (q (q (w 0x2c143b3814f045a 0x1e1c1e68759122a 0x2a1c3ee81ff15b6 0x2014406880905f6) (w 0x17842a58b610f86 0x14340fc860d07ae 0x4f43f347fb8ff6 0x29c4168887d05f6)) (q (w 0x1fee2f087fb1016 0x21444018e471021 0x16840d083a09013 0x21f657c85df0b46) (w 0xf544e98a870ffa 0x2132538c4950ffe 0xb444028e470c8e 0x1f3a402c50d0a96))) (q (q (w 0x2a1a551c2d11c8e 0x2a8c1ea8aa910fa 0x1434378861314e2 0x1a1435886c11012) (w 0x223c371867b0d06 0xb4435284950ff6 0x16823fdc0ab05ea 0x3054208844d0bbe)) (q (w 0x1ff243ecacd011e 0x14343ff89d30006 0x2cfe0018aa894e3 0x14343788a71100a) (w 0x1afc16886851012 0x20161e789c70d62 0x1f740a0887d0f75 0x2aa464d82f9150e))))) (q (q (q (q (w 0x29c4402813b1546 0x202428686f10c26 0x1a0c33d82d10d4a 0x1afc36186b10d0a) (w 0xbd41e789c70dbe 0x26ca36fc0ab0ff6 0xc7c31d87090a06 0x2b340478c148fbb)) (q (w 0x50421387b9011f 0x1fdc2a385430276 0xba417c8a870fba 0x133424a8ff10fb6) (w 0x1c223dcc4f909fa 0xbe454383190c76 0x94c0ff8dd68fbb 0x54c4988a870cea))) (q (q (w 0x1f74428881110be 0x142c28282d107aa 0x30523fbc5030a1a 0x1f7421087b7159a) (w 0x343c17c82e90276 0x4c4440442187aa 0x2a1a3fdc9311326 0x23e17c82e9011e)) (q (w 0x109c40684450f76 0x213404782168f77 0x10841ea87bb0ff6 0x151c2a1813b084e) (w 0x1ee417a82d10fee 0x133427e84e709f2 0x320a047c0ab0dbe 0x317445287db099a)))) (q (q (q (w 0x10866f98fae842f 0x21442f086851da2 0x1b3445286eb0dce 0x7bc18e82b88dbf) (w 0x1afc4648d970c1a 0x143c2a38d0f0276 0x13e427e84cd0d4a 0x1b7e76787c30dbe)) (q (w 0x1bb442689d30f4d 0x1e9e37386b10a1a 0x1bb43d38421167d 0x1bc434286eb0bc2) (w 0x108637386b10a1a 0x2b2428689151e11 0x23c36f87c30842 0x1b7c2868b2d0156))) (q (q (w 0x2d0a047c0ab011e 0x19cc2b8856f02aa 0x1ddc3bf8eb51286 0x24f456d86490f12) (w 0x2f8c286854b1bc2 0x1b7e80f87d08843 0x1fcc33f89a91241 0x12423d3ceeb132e)) (q (w 0x8c423e81dd1272 0x184c31d864f07aa 0x2b3c1b3876d0f4e 0x24f426884450fea) (w 0x7fc65185470a96 0x77644786050bc2 0x9ac0638f710e91 0x94449086650c26)))))))))) (q (q (q (q (q (q (w 0x7742818f350e12 0x1ff43dc888f0bc2 0x328c72487db0fe2 0x200c54382fb05ea) (w 0xb442b486cd0ffe 0x18ee05587d283bb 0x248458080c90605 0x265a3b6ca7f04a2)) (q (w 0x204c18c8367152e 0x184c7758acf0eda 0x24f42a582d10c9e 0x134444785e1138a) (w 0x1db456747a78a8e 0x9b40628d7e8edb 0x11f446b82530f92 0xb443e381e90dfe))) (q (q (w 0x1db4114822d111e 0x24f46f082d10f4e 0x151c268854b085a 0x1d323d3c6cd1da2) (w 0x24841358b0102a2 0x3ddc1688a7f04a2 0x12e41ea81e91dd2 0x151c36687a71b26)) (q (w 0x18142a5842d1bc2 0x1e9e3ec82f5111e 0x2c040c18db90e99 0x1a643f447b984a2) (w 0x1ee23ddc2fb1efe 0x1ee60c1892116da 0x1e9a3edc2f51eed 0x23c0ee863b0a1e)))) (q (q (q (w 0x1ee43dd41dd8156 0x140c3ee83d48f4f 0x12542a38dc30a8e 0x77426684e709f2) (w 0x1d923dcc80b03bb 0x19b435e8e1d1d5e 0x1db423984bd1aae 0x42c0898543087e)) (q (w 0xc0c3a1814d1242 0x54453f80050efa 0x42e1288b0104d6 0x1c2235ec2d10f4d) (w 0x184c10286271fba 0x14fc3d5864d0ca6 0x42c3a185030a16 0x5445808921018e))) (q (q (w 0xb443d3825104d6 0x1272085c88f0bc2 0x19dc44087af0076 0x194c1368ef3040a) (w 0x196c2a081130c9a 0x196a089c88f0bc2 0x3bac309864d0a82 0x178416881131dd2)) (q (w 0x42c28782fb111e 0x44e09e87da8217 0xbec687410b8216 0x4f435e410b8216) (w 0x3fc40f48ee88a83 0x343c0898541027a 0x18ec0ee810b09fa 0x85c401410b8f72))))) (q (q (q (q (w 0x1fa429f8d6a8227 0x3e8411286990ca6 0x7a465187df069e 0x23242f0813d1fe2) (w 0x4ec35f86e709fa 0x143c6b5885283bb 0xf540f48ac7103a 0x18140558113092a)) (q (w 0x1b9c273808f1192 0x1b9a10bc10b0d7e 0x14fe08586bf167a 0x42c08981dd042d) (w 0x1b9a0eec53f011e 0x13341b38217972e 0x143c49e85471066 0x29645eb87be8a7f))) (q (q (w 0x14fc42f454190be 0xc1c76a8b948a7f 0x1784303854111e2 0x13f468745418dd6) (w 0x343a2a0c13b0a82 0x14fc2a08811110e 0x2ac085811303ba 0x37c439f410b811e)) (q (w 0x9ac06480c70cee 0x1e2446b814d1de6 0x1fac5438adb03fe 0x14346f082fb05a2) (w 0x31c01a805e8227 0x3bcc0dd81b50192 0x2b6c46b814d045a 0x2c142a58b611bc2)))) (q (q (q (w 0x1f04286896d127a 0x44c17d8a8703fe 0x14342a58b61160a 0xd617a87c30f8a) (w 0x2d7a02fc2fb1e09 0x17c01a41138d62 0x299a01ac0ab0216 0x219a02fc9d30cde)) (q (w 0x349a0eec9d30cde 0x274c3e8453f8346 0x2cb42a0c6e70d62 0x189e28686ed0006) (w 0xe76006839d07a9 0xbb424680cf01ae 0x181433d86850d82 0x1b9c57285410c0e))) (q (q (w 0x1f4c313850d0dd6 0x23c08580350156 0xbb60c18ea4811f 0x189c44387bd011d) (w 0x42c28680ab0fa6 0x29a201ac7cd006a 0x2302047c9d30226 0x185457e8a670932)) (q (w 0x1c2c4c38ca08217 0x3541a3812b11de 0x10e426b41138602 0x2a9406f8e8e868f) (w 0x137e6f584de89af 0x14f42a0c72b0069 0x24c4799879a8c4f 0x1c546e1463b82a6)))))) (q (q (q (q (w 0xaec76646bd892a 0x3a9448585e70c76 0x2b6c5f18afd0f22 0x4f43e88de1127a) (w 0x99c00187d30fb2 0x8a411688d68bcf 0x1084378864f0d76 0x2b6c2668b612026)) (q (w 0x10866f085470a96 0x1082385c1550369 0x3fd43e282f5027a 0x1f3c3e987150bce) (w 0x179e38a87d88843 0x228a210c6bd0841 0xd23b6c6170706 0x1f4a3c8c53d0bce))) (q (q (w 0x13f408947a78c4e 0x29d45f1411385f6 0x44c00187d10c2a 0x1c543e084fd05f6) (w 0x1f0c21087910f4e 0x1f3c313853d006a 0x44e29e80350d7a 0x1086378820f0c45)) (q (w 0x29a45bd81e70235 0x3e8c3b2822d00f2 0x19bc35d80df026e 0x242c4e988c102fe) (w 0x10b43c386151d4a 0x1e62a384d10a96 0x127424f803b1c35 0x6d414187c68077)))) (q (w 0x2df413a814b14c2 0x1f243e88d7f2022 0x192475a84a301b6 0x11c443686f1060e) (w 0x1d8c01d877d0cde 0x10fc21685e700f2 0x152c3e984cd09a2 0x3cc6bd0a8e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1144053409076641879),(2,216055242866692),(14,6789194545579405975685),(20,17046364215),(22,108312298430598),(25,391858250309730311),(26,9445872499601592754263),(29,252568181091784311385539313736),(36,6494006103054195196039),(41,139104932913224),(47,55617339782623201728381015),(58,32643210955081356404826129),(59,32644391690834856225513489),(60,42706581408500579728867735189340815389),(66,42540448223629559860024322122297565237),(67,633902378470289162910393098293),(69,4058707078566841466897),(71,633901772789344737757850484784),(85,9445872508951200071767),(90,572008833883758630),(96,100067639189659),(121,14362787991),(122,1121500773102297223),(127,9224371956933029240979),(133,455617247499249268559367094359),(137,9335079414379171291223),(143,102265387180181),(146,66498963579883003948712076),(174,17531343052985563626119172),(197,17531416839961858464342022),(232,4575067281746162974748),(238,4685981958111276752969),(244,1153061709319626935),(245,8892402627796626940069),(247,1153051809486839968),(248,8707894651363545030829),(257,56628540219439),(260,30239925592079),(262,120960038019220),(266,1139534415548317853),(267,1153060607593316540),(290,72845455256526777146785932),(306,1121499673590669445),(326,1121523314164293729),(328,33854018585810625662386222),(333,855785096552431766),(337,9076653869361651949718),(352,9445872513898734149806),(357,136904768676024),(358,1108009767241474203),(359,9408979005957958197417),(368,2250764014361342476316),(369,18135842874286626773811206),(371,1148541612387016861),(373,103915996954781),(374,4685981958111276490793),(375,139100905914525),(383,17114833077),(384,139100570427549),(385,224851335888900),(396,17114325164),(400,140200551833772),(401,8449437547608159715461),(402,139650796011693),(414,34088551882790),(416,1148557005549920416),(419,508960089374457885),(434,8301958181607116439685),(437,8560320698774204096645),(462,609136323133400058282623778948),(469,633902378470253128615815995445),(486,224306412503116),(498,4169419074803425943564),(503,1153060606586691772),(505,564567156582745544208336289949),(516,38387453479846891496267846),(518,9445818437715709329577),(519,9445872502353861918877),(526,109413085077638),(528,906210496653181138927253831743),(539,4612140924325849178129),(541,563003284902903825),(547,33853465129440271045066768),(554,9445746397716005101769),(561,9445746396615218036881),(566,1080987069898621072),(567,139653010940118),(572,1787978535861379090),(599,122060220711062),(602,1013428127551529110),(619,1787980734951661572),(623,4575211414528572620828),(626,9445746396066401747101),(629,1139540462795194525),(634,1013431426824650909),(639,139104395829405),(665,123160269340877),(666,1071984270166769830),(668,1148557009912176828),(671,8523251547150365376647),(672,9335137991963806998615),(674,995348850271715360),(680,5192928284428571929145820115705943),(682,8302025743298712903865),(689,3763586205431351590988),(697,454917440850173957),(700,77380587629359778128920757),(701,1049450876786745509),(702,77380587539282837779161236),(715,1076488417469587590),(718,9445881522749001547998),(722,572019280922140745),(724,1108003719121903763),(733,571987392802971689),(734,136904701313193),(755,17249050750),(758,980486898678163469707078221865),(772,71637304344289428509073540),(787,9335137961174327107671),(797,30528181174660752589791238),(812,9408979023553701068984),(813,85768417296476),(815,140200551047221),(818,56630687752199),(862,1157564198965469271),(869,1144052860663341242),(876,4612235513113438691357),(879,1035953269895954485),(880,1148557009375584460),(892,100064081977441),(893,9482635382813418438847),(895,1139541013222342862),(896,572013781216305199),(900,1153061708313116862),(901,454889953395261445),(905,5192928284428571929144169573195863),(924,213856219611140),(925,83019436843078),(926,213858904293420),(927,218254266122244),(928,1153024871049322663),(929,222652312633348),(930,7748447747163028619411),(931,9224412492627606724791),(932,247606143699950350403966746630),(934,126112335646474244),(935,3252501),(936,3252517),(937,508967237542551600),(939,3252519),(941,3350823),(942,216057927548972),(943,213861052039244),(944,217707194990636),(945,216060075294796),(946,222105241501740),(947,224854020571180),(950,508963389520404559),(951,140204712976567),(952,69825498636343),(953,8523251547150365327510),(955,3252549),(956,3318085),(959,3252551),(960,3318087),(961,119688342051743856322674717),(962,220458121805900),(963,222657145061452),(964,217709342736460),(965,224307217989731),(966,1153060609002791112),(967,486444288650321940),(968,9334809175311784878167),(969,8449491560009442959410),(972,486444289657053225),(973,454900949786730537),(974,140202833862860),(977,33853944789819433645621292),(979,9334809172562401828951),(980,1139534414272954502),(984,1085493419378811016),(985,8892362091551219843205),(987,85771571437601),(1005,139100904914972),(1008,436891499951816733),(1020,9445818460256972906672),(1027,139100301344855),(1042,9445633786827888050248),(1075,463922444504809545),(1076,69827377741886),(1077,69827377741879),(1079,1148536116574019782),(1080,463909248217432086),(1081,463922444504735766),(1082,69827377766455),(1083,1071984270166614182),(1084,572025879736934462),(1085,1153061708313116883),(1087,572008833883758614),(1089,86321663099012),(1090,109960826789897),(1091,140754468380829),(1092,1153060608667254932),(1093,34088551882774),(1094,47832917008437),(1095,1153061709319864540),(1096,1148539965200285846),(1097,1144052860663316655),(1098,69827377725500),(1099,6936791021115222950025),(1100,115462211010693),(1101,115462211281029),(1102,77078356084381930472407127),(1103,250081419315593285390900969476),(1104,141303955292256),(1105,60480052568134),(1107,141303955308668),(1108,633902377325933420680353144854),(1109,140204712886453),(1110,120958426792060),(1111,140204713124072),(1112,141295700902008),(1113,140754200109225),(1114,128101158518856),(1115,12416639016),(1116,12415582248),(1117,8338387735762541396008),(1118,1040449725517078678),(1119,12416122920),(1120,572017632124526614),(1121,571983915489803971482922762327),(1122,12416622632),(1123,123709152665801),(1125,139104932864184),(1126,1112492474403037332),(1127,12483698857),(1128,9445872501804441862329),(1129,30240126828564),(1130,9445872508951536042172),(1131,3320765255823988736044),(1132,98416291004548),(1133,140754200223928),(1134,7932928714643804070023),(1135,103366442524819),(1136,12147925126),(1137,968384434159108228),(1138,1153060609606779061),(1139,14765711508),(1140,9408695262688423854230),(1141,9076653869361651695763),(1142,8560329705973257527462),(1144,77380587498733948458238097),(1145,139102315061396),(1146,14832746653),(1147,1044947826982305928),(1148,105015844151461),(1149,120959433678995),(1150,112713432014995),(1151,7010591510958125162646),(1152,125352715100269),(1153,1153060607592603709),(1154,69825498669118),(1155,17114800312),(1156,140204712927420),(1157,572019281996005438),(1158,1144045712428294318),(1159,119860861976724),(1160,76171182117838041390874820),(1161,77380587593332631719485609),(1162,69825297309751),(1163,7932928714643804045462),(1164,8892235968219517862024),(1165,563003286044147789),(1166,563017030140600349),(1167,454892702644117542),(1168,32989040254996),(1169,562980193548083220),(1170,83023128215684),(1171,9076816019291618558130),(1172,115461875015701),(1173,112713432014996),(1174,121504424476732),(1175,135254830145686),(1176,454896551270432809),(1177,1044961022799585444),(1178,125908712800453),(1179,9076816018191838306482),(1181,76171182117838041390874757),(1182,508960090515644448),(1183,139104933036264),(1184,68725651243059),(1185,572010484829143110),(1186,16711622710),(1187,105007051849766),(1188,53332153090118),(1189,563012082606932016),(1190,508960089106333764),(1191,32989040255012),(1192,178676679950412),(1193,563012082606768164),(1194,828762948898160788),(1195,9335097462319832735945),(1196,137997232881726),(1197,100617327853740),(1198,69827176415287),(1199,1085491217603944605),(1200,8855464076159572877366),(1201,9445818464106941382829),(1202,633901471333153050184327495884),(1203,140204578291884),(1204,508960089106333704),(1205,30240126844950),(1207,633901471333153050184327233708),(1208,103912238432348),(1209,563017029805252677),(1210,1040442018398281765),(1211,1031427681043259561),(1212,130300517498972),(1213,1121496924677243028),(1214,495452588020785190),(1215,4612194984565687418948),(1216,12685058222),(1217,563012082607030332),(1218,9408947493954839863391),(1220,8560320698774472466596),(1221,1040455223679312073),(1222,828761849185280148),(1223,633902378211985178800606863526),(1224,77380587552798587014054061),(1225,69825297104947),(1226,9224227824150620070042),(1227,9445881522749001547966),(1228,14093623317),(1229,1044961022799282309),(1230,47833453846550),(1231,563000534983155732),(1232,572010485164728400),(1233,572025878662783005),(1234,125908846616709),(1235,69827377766462),(1237,8117513256110117003314),(1238,1126035161940942995),(1239,4868332964281059952614886513688712),(1240,16979828883),(1242,563017031214735452),(1243,563017031214342189),(1244,51682885550135),(1245,67626274054214),(1246,140754200363239),(1247,990847447385677865),(1248,8560226109437798293637),(1249,14430011540),(1251,77380587633869427754893516),(1252,9445818464106941358256),(1253,60480052420678),(1254,495452589698629654),(1255,9445588750835708592273),(1256,9445881487010712256657),(1257,572024230469492830),(1258,2878034374362090676251),(1259,72846599224890719823233164),(1260,136905708282040),(1261,14362534021),(1262,66497856833787026402869393),(1263,77077544414117043620905126),(1264,633897844481691030827545395344),(1265,9076811512392852299974),(1266,454893802491289620),(1267,118210789040275),(1268,135254360244374),(1269,1148555359034204343),(1270,12685000861),(1271,60480052568102),(1272,1121531562515046584),(1273,8412562077158187901096),(1274,9445746376822331130013),(1275,9076694401758298259591),(1276,55617266090229096805867612),(1277,1144046262788087982),(1278,38387490413869084560539692),(1279,633902377916621053003873984550),(1280,8781695141208258961583),(1281,136904701452472),(1282,495452588557656105),(1283,572019281996062758),(1284,69827377684535),(1285,1148550408480137376),(1286,9445561728687853011101),(1287,67627347927110),(1288,9445746396615486808224),(1289,1153060609606516845),(1290,69827377872990),(1291,9445818456958974943392),(1292,563017031214735420),(1293,9076870067985174544455),(1294,1157564208629399648),(1295,105011884302430),(1296,576949881706115761722038304918),(1297,13154549853),(1298,136904701681848),(1299,1153058409979633848),(1300,77380513828847945061359776),(1301,9445818436615929258144),(1302,8523251547150365376687),(1303,3800452665382795665449),(1304,139104999973052),(1305,9445579743636588069009),(1306,1153060608667295932),(1307,1148519072331612326),(1308,77380587593332633129156776),(1309,6936804533563036868742),(1310,88859811120687052333850660),(1311,69827377684542),(1312,9076843046387410083975),(1313,572025879736934494),(1314,1022420481855627428),(1315,1022418282630906004),(1316,77380661420849018577494191),(1317,77380144857962415681773744),(1318,1013430327111630998),(1319,69827377856604),(1320,360328106927792145),(1321,1153022670414536765),(1322,8523224525002509566087),(1323,105016045527221),(1325,463918595878494230),(1326,495452589698654246),(1327,9076874545743393079471),(1329,8560329696077853819015),(1330,1148541614467727510),(1332,572019282331623472),(1333,74355727132368819156926515),(1334,508966136420106257),(1335,66497856797758229383905413),(1337,463926292795432998),(1338,76472675504764283819761758),(1339,131951059410985),(1340,140200014946454),(1341,140203907670193),(1342,905324692319305875),(1343,51682885427219),(1344,139103322128532),(1345,8892375604550803497161),(1346,1148555909729329329),(1347,16980091054),(1348,1135011022027219100),(1349,9445872508401713160340),(1350,609136019573626447386241253544),(1351,9076870068535266418886),(1352,69827377872958),(1353,1148553161084747948),(1354,9445818434416704594080),(1356,140754200363223),(1357,68725987065885),(1358,69824827285557),(1359,9408668240540568223894),(1360,8892344063958369771656),(1363,222657480679500),(1365,100617462030469),(1366,9445818456959444811983),(1367,1148550411231920335),(1368,633901773896658357116427010258),(1369,1153060605110067360),(1370,1139534413132390545),(1371,1153061707440578735),(1372,4612194980714644938793),(1373,846777897163571333),(1374,563009333827960868),(1375,508960089106317320),(1376,508960090381459488),(1377,633901773785977887723682726069),(1378,31131979875570177766735876),(1380,633901773084911518939671339176),(1381,91820294275113),(1383,1837530776884428881),(1384,1130538760830238870),(1385,495452590638030889),(1386,53332488708128),(1387,53332421115933),(1388,47832917008403),(1389,572010485097168925),(1390,633902378470248625024578281678),(1391,103366375415972),(1392,45633893752854),(1393,75319768064036),(1395,1139547610023649464),(1396,463924642386993193),(1397,69826371133495),(1398,7674777890300112208007),(1399,120960373399709),(1400,139102315258013),(1401,1139515721367593129),(1402,140202162643145),(1403,139103053660364),(1404,139102315454665),(1405,120960373399685),(1406,572019281996062790),(1407,69822679752751),(1408,391843407506776071),(1409,140204712902839),(1410,8523595835),(1411,563012082741321796),(1412,572025879736918076),(1413,5111781310923520660451726948958368),(1414,15053106181727964635217),(1415,14765670421),(1416,563003834994483255),(1417,68725651243067),(1418,68725651234845),(1419,9408965508355497582782),(1420,508963389318750249),(1421,69827176046639),(1422,140204713017532),(1423,37480832969667857997201452),(1424,12147925020),(1425,167679415926828),(1426,4132331908230449299472),(1427,486444287844851717),(1428,127008492937417),(1429,37480832969660160073408558),(1431,103366375415956),(1432,1148550411030290613),(1433,247725470584791078),(1434,68725651152941),(1435,56631425687559),(1436,56631627227183),(1437,59380540940324),(1440,139100503318676),(1442,77380661380308928101482672),(1443,59380540940356),(1444,240188478467435059386320781341),(1445,139100503318692),(1446,55531578957860),(1447,1107989974220185750),(1448,9076653868811761893542),(1450,141295700902000),(1451,9445881516150925017278),(1452,1071983720276877513),(1453,56631627014151),(1454,120960709066900),(1457,68726255132717),(1458,563009333827764284),(1459,436892599463755784),(1460,8117513249521168261254),(1461,633901773785923822537653264552),(1462,22542538678277),(1463,127008023060630),(1464,968378385771700374),(1465,122604070346814),(1466,990910128676315293),(1467,1153061709319774415),(1468,118203875909655),(1469,26391030702085),(1470,139103724535895),(1471,69826370846779),(1472,9298167939327006572692),(1473,9445881522748665594029),(1474,33853944789827131569438764),(1475,33854018585804027250196524),(1476,8892375605650314944687),(1477,9445588753034396278929),(1478,436900846203641888),(1479,563017030409265229),(1480,9408947493957323702462),(1481,968389382095954055),(1484,56631627382820),(1485,12282405021),(1486,1148550411634450633),(1487,77380587498711402630520873),(1488,8560329699926614810760),(1489,132505782591689),(1490,1026936177184374916),(1491,9445872508951535780017),(1492,9445872513900143411373),(1493,77380587633869974691815598),(1494,74357129229057802105970834),(1495,69825498677277),(1496,121502545199136),(1497,563003286043754525),(1498,1824027674583752780),(1499,1783495277937418316),(1500,1148557009912471743),(1501,906210194089666827543604756526),(1502,122602056712224),(1503,16174760113),(1504,121504558719084),(1505,9445818436615929069713),(1506,981902929958609095),(1507,9298185903690354507831),(1508,486444291670548557),(1509,118210990350469),(1510,8560226111637156855941),(1511,68726725247067),(1512,609136625549358428175966994566),(1513,1044949476249747589),(1514,115461875736723),(1516,633902378359595187678180262094),(1517,7674750867053080666247),(1518,122060220588179),(1519,8191322751502737924134),(1520,633901773896041289189075361833),(1522,999917328266616967),(1523,1040453574142902404),(1524,77078319244940828349309135),(1525,66498484090639526938181777),(1526,77380661420849022000152751),(1527,1153061709319905485),(1528,140204444623049),(1529,436892599463739424),(1530,1067478469435760772),(1531,12027664488512367419431),(1532,463901001544548359),(1533,56631426162767),(1534,14462814868921438027822),(1535,53331683303456),(1536,140202431144134),(1537,5172623582532897679568312717508646),(1538,68725651431484),(1539,1076486768202145926),(1540,123709890871500),(1541,15101305038),(1542,123709152673988),(1543,122608969900183),(1544,136905372795064),(1545,136905372541112),(1547,828762947890700311),(1548,572019282331623504),(1549,1085493418036633764),(1550,140204444491960),(1551,1035950524204638342),(1552,563012083211083824),(1553,5192923329040788688469901915963479),(1554,9335178533710866424028),(1555,9445872508951536099516),(1556,9445872513900143747292),(1557,1139543209225412768),(1558,5192923331761425261500518847054021),(1559,121508719468666),(1560,77380144830940816776732848),(1561,130298906689604),(1563,139104933036216),(1564,508960090381090833),(1565,74357424376962982666748038),(1566,508963389319012425),(1567,131399223705680),(1568,68915560935102388437680260),(1569,7010609525906256167057),(1570,609138438975003851867372839078),(1571,455617246613719975830416310335),(1572,455617247499303311754627047497),(1573,8892375604550803300525),(1574,9445854489602203369526),(1575,572025879736918108),(1576,9187550532977523703905),(1577,53332153073696),(1578,1085497268072390820),(1579,9445854497302611009720),(1580,1121526065091354820),(1581,8117513239073593114758),(1582,17114833053),(1583,17114832924),(1584,1121527164602982497),(1585,139104932782264),(1586,463926290647785513),(1587,14765711556),(1588,9445872512250003816648),(1589,1148555360644874430),(1590,125908847050953),(1591,1035925232349929606),(1592,569509848836932696514374058118),(1593,77380144848956865694474416),(1594,118210789040263),(1595,9445818456959444656288),(1596,9224480049372071608498),(1597,14765670533),(1598,549493036112338997),(1599,9445881516150320775343),(1600,69826572460049),(1601,53332488675357),(1602,100065961238662),(1603,9445818456959444811977),(1604,120959769223301),(1605,9076883578784056991945),(1606,9445881521099398504670),(1607,8781695141208057897161),(1608,9445881514501254799550),(1609,9445881516150522241214),(1610,463926291520200745),(1611,1040449725517054102),(1612,70126147164355531113824388),(1613,140754468831389),(1614,140754468946077),(1615,125908175888532),(1616,1139548160517439645),(1617,140204712960191),(1618,1062977070777835684),(1619,1108003719927685270),(1620,136904097587350),(1621,1121499673456427156),(1622,139102650605716),(1623,14094540948),(1624,1148544913002610895),(1625,1148554808607236246),(1626,131398552535110),(1627,1153045214564450461),(1628,140754200436967),(1629,140754200355045),(1630,135254830145734),(1631,1108007568553951367),(1632,1080994217999245484),(1633,136904097587335),(1634,9335137996365948010660),(1635,1153045214429700177),(1636,9445872513349582594196),(1637,9335137999112780685444),(1639,139102650998985),(1640,8892375592454497796232),(1642,114905475432540),(1643,138003609215111),(1644,9445746397715199426717),(1645,9445818463007429755049),(1646,125908846977172),(1647,14765162643),(1648,125907571474579),(1649,1139548159779504309),(1650,77380661434357062438674485),(1651,9076798001593969688708),(1652,9445872502354197823694),(1653,140754468610253),(1654,1135039063399170237),(1655,1108007568822427783),(1656,121502545084448),(1657,62871706577752443885592712),(1658,633902378027490731860252238000),(1659,1085493418707771593),(1660,633901773564598946640956989609),(1661,8228180212511533465736),(1662,609136020754357694537387278470),(1664,125908847091913),(1665,9076622340864584368191),(1666,1108007568822427798),(1667,1139543212245459092),(1668,70126147096801536703266948),(1669,8892375602350102446216),(1670,9335137994716412084412),(1672,140204713124024),(1673,4132331908230315040784),(1674,9445872513349582594236),(1675,140204713017569),(1676,70126184003803232857030790),(1677,1144037465621381325),(1678,1085491219885859022),(1679,30829748465705265861550086),(1680,936859236700397701),(1681,423386197419933718),(1682,1144046262788145329),(1683,8523251547150365376678),(1684,72241878047169870420320452),(1685,9408911461862038323398),(1686,2535603286540910613948541442342918),(1687,9408924955616275120230),(1688,38386715538020300621275180),(1690,950363987329343654),(1691,77380587593330983257620649),(1692,88859848212345678522023942),(1694,4612235519709502054470),(1695,3800421132487614603286),(1696,99516138307731),(1697,123709689569481),(1698,423386197889835030),(1699,6789194545579406041221),(1700,563017029805056045),(1701,53332622778385),(1702,1153060608667312285),(1703,1764713253186938012756388855562244),(1704,563000534513369133),(1705,131957436235919),(1706,391858251249369095),(1708,9408668240540769599623),(1709,563012082607030308),(1710,122601385639958),(1711,1040432681274720431),(1712,130298906689572),(1713,950360688592978068),(1714,125908511432852),(1716,490936345016475718),(1717,463922444504588329),(1718,633902376145341804362129260566),(1719,9408961009155191931064),(1720,9261373532570748764310),(1721,631423777755100336306609701014),(1722,140204444410040),(1723,4686036006804967399511),(1724,572025879535558743),(1725,563003285104230429),(1726,631425591254555267487008948396),(1727,1031445275041407124),(1728,140204444664040),(1729,17114800360),(1730,70124486732196270763475077),(1731,8560320698774741164228),(1732,9076653871010986516646),(1733,1787970838340345860),(1734,138003474841748),(1735,1148557009711145149),(1736,1153045214430617760),(1737,37480131907819716311875612),(1738,571985728915503451014106456151),(1740,9335137996365679403184),(1741,1153054010859307153),(1742,139103322169492),(1743,3320765255824928448516),(1744,454892702778236933),(1745,77077913376036608451936413),(1746,463901001544704022),(1747,454892702778335252),(1748,3800484190580187258921),(1749,54432134520902),(1750,33539064520742),(1751,495452590436966473),(1752,495452590638293065),(1753,66496380738436621734060102),(1754,132506252288157),(1755,120960373399686),(1756,47832447107091),(1757,572025878662610973),(1758,463918595744276548),(1759,563003284634443793),(1760,508960090515644445),(1761,139652338819167),(1762,563009333559263261),(1763,3984951635166512840726),(1764,9408884439712303276198),(1765,563012082741321764),(1766,1144031959606591520),(1767,8523538487),(1768,563012082606833700),(1769,62127776063527),(1770,122060220211335),(1771,279804977871408416812245041188),(1772,1153060609539350696),(1773,69826371084375),(1774,38386900045993434027507756),(1775,124809335308436),(1776,53332622811168),(1777,1008928926910300366),(1778,240187571441019956135555612716),(1779,2190750330704319398414422263578668),(1780,30829305680793252013326340),(1782,1144037465621504206),(1783,628947897160025248592247275670),(1786,2292135137996457148764911801876486),(1787,495452587550883862),(1788,833231908539637780),(1789,8560118009301034123397),(1790,1153058410315260105),(1791,1747451636101980164),(1792,3542193746400837730332),(1793,572024230469533775),(1794,74357498236005668642668679),(1795,1783478785128718412),(1796,9408668240540165546134),(1797,7674750867053080649861),(1798,990906280721301637),(1799,9076870067985173766183),(1800,9076870068535266394151),(1801,1076477972109123721),(1802,81917307691044),(1803,1148550411634647206),(1804,9076870068535266394247),(1805,30830929165428868883472390),(1806,463904850171043881),(1807,463901001410486280),(1808,1121522215726686392),(1809,74357424408490929240473734),(1810,9187514498681872695496),(1811,37783101318059662709833774),(1812,463901001746030614),(1813,1148555360645005502),(1814,69822679662614),(1815,896286152419237989),(1816,3800484172986658979881),(1817,572025879736934497),(1818,508967237542346769),(1819,1153045214430625937),(1820,9445881521099197178046),(1821,70126220757660545743331415),(1822,9335079445721226248392),(1823,71335183677961894102401192),(1824,14430011413),(1825,549493036447842323),(1826,1062975421308764293),(1828,140204712976573),(1829,139103322169540),(1830,139103322169477),(1831,55531914371117),(1832,727939572700690847966047551493),(1833,4685936917166730846270),(1834,30225285519868054475153412),(1835,463922444504735799),(1836,1112492474403037348),(1837,201764276387884),(1838,1035941177416278183),(1839,34156250045217882449068076),(1840,486445391383273513),(1841,4612194981816908029993),(1842,69827377856572),(1843,30829600855720029130375172),(1844,2576175538225075449395465706487852),(1845,1139543212245614749),(1846,4685981958111746515017),(1847,4058747620857078947877),(1848,495452590168531017),(1849,2250741493063529701382),(1850,454917443333464069),(1851,119989614280447733327347718),(1852,34156176249234388490338350),(1853,4058747614811375722537),(1854,1062975421309026341),(1855,4787215711312213245700121644335272),(1856,68723436593188),(1857,572024229798355023),(1858,572013783632502857),(1859,143617668984422448746939432964),(1860,68726725271643),(1861,68726724976693),(1862,309517654139239919536151314476),(1864,27203708975711765798461486),(1865,38085258954455229361668140),(1866,62129789599789),(1867,454916893846347846),(1868,30829748429675369062522886),(1869,563017031214809165),(1870,2535603291982257528956823393386540),(1871,51683154124822),(1872,77380144857966263972266129),(1873,67627347927078),(1874,572019281996005414),(1876,53332622835741),(1877,309514329703916443748513726508),(1878,14647106637931078631428),(1879,56631426015279),(1880,508950742452011053),(1881,508960090515800137),(1883,572025878461669447),(1884,572025877991931983),(1885,563017030409093165),(1886,1076482913400971337),(1887,141304223744096),(1888,76472970819353781642633384),(1889,76473265944723366846775390),(1890,68726724984891),(1891,8892371098750475092164),(1892,1819484489450373164),(1893,1148541615004565708),(1894,2089311044680134223620899460161575),(1896,8456732724),(1897,74357498236005667501957255),(1898,12819292332),(1899,9076626847213796294806),(1900,454896551404675113),(1901,62129655373895),(1902,887268506998317097),(1903,490917101146767368),(1904,139098153467956),(1905,69825297096763),(1906,1148550411634647238),(1907,9408695262138332397718),(1908,1139514621787815964),(1910,1783487578738401321),(1911,9445746397716005118153),(1912,68726725247027),(1913,238715522013962260),(1915,391858252256043027),(1916,9445881521099398504638),(1917,1153061709118423223),(1918,391853304319385607),(1919,77380587593328776247156777),(1920,1044961022799544357),(1921,1085497268072390852),(1922,10469777441),(1923,9445881518900173848699),(1924,12416622646),(1925,906210194089666827543739220009),(1926,69827377356839),(1927,1148550411030274102),(1928,27203708975712865108738092),(1929,141304357847136),(1930,140200551882933),(1931,574473998380395573308752715798),(1932,255046176790498861839869681708),(1933,1153045211947278493),(1934,88859848212345678522023959),(1935,67623992074276),(1936,563000534983155748),(1937,139103322218702),(1938,633901773564580919047032856745),(1939,633902378470248623925200863415),(1940,1153061707239112815),(1941,391858252457369607),(1942,77380144848953015792959657),(1943,140202632208508),(1944,810733704968315012),(1947,633902378470275643323539177662),(1948,4169401049959085973511),(1949,4612109407376003186714),(1950,77380144857960215047700649),(1951,508963388110798895),(1952,1139547610426384585),(1953,81372182396980),(1954,9076820505846466666662),(1955,5192893615155299808382027507990697),(1956,4888516330822665503396764843049092),(1957,572024230469156911),(1958,490925348289396781),(1959,572024230469533743),(1960,574473093752453557095543177385),(1961,76775681952659249403863214),(1962,418877101442646084),(1963,9445818437715709345952),(1964,628947897750361596845895303334),(1965,9076626847213997441172),(1966,4021664959535279095836),(1967,33551713168274343802077212),(1968,105011884302423),(1969,77077839584549018143350918),(1970,74357830281905344559308966),(1972,490934695480574020),(1973,9335178533710396661980),(1974,1139541013222080686),(1975,7010609525906457469073),(1977,495452590436704303),(1978,508963389318815791),(1980,572024227046481959),(1981,279805279438555332391464910852),(1982,62129655373872),(1984,14765416596),(1985,1112516666678870180),(1986,74356280539203979342659716),(1987,1121531562514907305),(1988,15053052124237509918810),(1989,9445818456959310471328),(1990,77380144848956864352297136),(1991,31133160660864922755940356),(1992,9482766000939929952343),(1993,4575067281746162917404),(1994,130306893562061),(1996,436889300593090577),(1997,9187527987482803634230),(1998,77380661434362020241383646),(1999,572007736318550042),(2000,9445881522749001294014),(2002,140754200355017),(2004,5192905994554401272992831171346600),(2005,1819487788119474205),(2006,42374274424410845065354960686156284072),(2007,77380587498685011130130452),(2008,1153058410315161801),(2009,1080995317645164711),(2011,74357498236005667501695111),(2012,633898146602654639921045250224),(2013,9445872508951535886524),(2014,8523251548799699968166),(2015,8560127020898335375496),(2016,8781695141206782714022),(2017,1139537711600148649),(2018,936859236700815369),(2019,5132046385739881887289125861974185),(2020,1153060609002799278),(2022,1026935627428962436),(2023,626473529050466816413817823404),(2024,130299040931876),(2026,77380587588826834210005192),(2027,9408884439714383716527),(2028,270245118056177705),(2029,77380144830928721678827695),(2031,1130507972356915350),(2032,16949563708181030193928527322701692967),(2033,16980336836),(2034,1067408640581115924),(2037,727939572700668332718904631332),(2038,77380587588826833874542796),(2039,252558810735946541210676813830),(2040,16980353230),(2041,139104933036215),(2043,1139511317549015127),(2044,9445872477612366635041),(2045,140204712976604),(2046,9076653871010919268502),(2047,9445818437715709305001),(2048,120959433744517),(2049,1044961022799741061),(2050,633901773527669425848026833065),(2051,4685909895568966672416),(2052,32989308690452),(2053,125347882672165),(2054,8117414157133615865989),(2055,1040433780786299047),(2056,127008962584740),(2058,8117513247320467193988),(2059,77380661420846272550281435),(2060,140204444524745),(2061,69822255308813959751720982),(2062,77380587593330433837039669),(2064,4989943235330579381096770515427401),(2065,77380144848951916751347888),(2066,77380587593334831883870397),(2067,76472970819332340091707479),(2068,9445872508951535927465),(2070,77380144857966263972503728),(2071,1035937872840794199),(2072,12214853719),(2073,5192923329040899391437498164961367),(2074,77380661434357071029723342),(2075,463918594066391081),(2076,9408979013657022496855),(2077,140754200477879),(2078,17181909175),(2079,122601385541654),(2081,5192925804921273132636621099106478),(2082,9445872513349515485384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743073,get4 s2743073 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743073 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x46e2a5843f0fa5 0x2b8c1e146238c4e 0xd9c80885b10296 0x274c32487c90fa2) (w 0x12741ba86230fa6 0x364c23986b91bb6 0x152c21385e7200e 0x189c03c86cd0a8e)) (q (w 0x14f401a81130f86 0x1e629e80350d7a 0xd403c86bd1bc1 0x15942ee40798a7a) (w 0x17840a585850b0e 0x294432981bb06aa 0x44e1d4822f00b6 0x185448581311181))) (q (q (w 0x1f1c5cd80030fa2 0x1e9c3c889150f82 0x14f401a8715027a 0x125438a8dc300f2) (w 0x128a03cc53d006a 0x219c1be86731e3a 0xeae39583aa8263 0x1bda2f3c6151bb5)) (q (w 0xb8c4904623862a 0x1d5c741878885c7 0x219c098866f08e6 0x1af63958cda8c4f) (w 0x34da3c8c0c91241 0x198c213841519e2 0x171439582490d7a 0x38475646bd8bf2)))) (q (q (q (w 0x1d8c1058bfc8f4f 0xd7a3d5cdb114e6 0x1ebe1db83b1002a 0x1ee63d787771c0d) (w 0x1d2c00284751ded 0xec41db801500ba 0x2482002c37d0cca 0x1a0c2d5405d818e)) (q (w 0x2d5467287d28e97 0x1e423ddc6ed0d9a 0xffc46b8f8f05b2 0xc3c18487d109a2) (w 0x26e432d8a7f0a96 0xd1c084850f111a 0x1e463dd826716fa 0x127c1ff847309bd))) (q (q (w 0x26e42a585471bc2 0x1b343c8850f01ce 0x1eee1f184de8f23 0x1e443dec13d18bd) (w 0x1e4637686cd1da2 0x1f62171c25105c5 0x35fa3b8c7910ee2 0x98c4ed87c901b2)) (q (w 0x11f452f8e09127a 0xbe454387d31e4e 0xeac79b89971bc6 0x7a41678ed10276) (w 0x1c5462e82ff063a 0x2c0c34e83410ede 0x14f424a86cd0dda 0x3d420f4cff700f2))))) (q (q (q (q (w 0x9242e88fc91226 0x1f4a167c6bd0e56 0x1f24167834180be 0x378421384cd0c4e) (w 0xc3e8854b0a8e 0x7a43ec8ff704ce 0x1f1c03c81ab1172 0x24643e942cf8ee2)) (q (w 0x104439810b0f92 0x1f3c0cb829b01b6 0x33c3e88977001a 0x3f0c17a8af31556) (w 0x1f647fb87c51dc2 0x1e40d588b903d2 0xd02085c7710f8e 0xc09d87d11856))) (q (q (w 0x1f640858267059e 0x6ac45c8ff703d2 0xe3b887c700f2 0x1e62e583670785) (w 0xbd4579872b1ffd 0xfac1f3857e8217 0x3efc18b8fbc83d3 0x1f3c77f87c4859f)) (q (w 0x22b21a0c72b0f86 0x13bc3668341204e 0x1f3a055c72b0156 0x14ea1a0c7d11b52) (w 0x22ac11d86c11fb6 0x24d473f43ab91ca 0x1ca451a82f9204a 0x309434286c10d06)))) (q (q (q (w 0x150427780ab0bf2 0x17e43948a3505ea 0x39fa055c5410156 0x14840ee41f183e2) (w 0x209c01a8ebf0a83 0xc42088430006 0x39b43e740358156 0x1f2481c87d90fa6)) (q (w 0x189e01a80ab100e 0x1f6235ecb771139 0x1f2435e87d30a82 0xd40558627100e) (w 0xd3a313c0350e5a 0x89453b8307028e 0x22b430a8a690de6 0x1ac436687d30f86))) (q (q (w 0x338c17a8a350bc2 0x2ac01a862709de 0xd601a872d0fa2 0x23a313c0030f99) (w 0x13bc81c87d90a42 0x29dc0a384628edf 0x1cb43e984ef0ede 0x2ac01a86270f86)) (q (w 0x23c663865088c7 0x1141df408f8c2a 0x39bc047476f8792 0x1854139826d0cea) (w 0x4dc1ed811c8ee3 0x127424f86bb1d9a 0x4ec75289d31216 0x109c2a9855d0a06)))))) (q (q (q (q (q (w 0x8b430a8ddb0c9a 0x1f643b887db011e 0x1b8c16885e10d7a 0x11c43428367042e) (w 0x13bc66e80c518da 0x189c231872d0fa6 0x1f4401a80ab0f86 0x62c0ac8dd6806b)) (q (w 0x242c5828385040e 0x2a7457e89ef1bb6 0x23e2b086150a42 0x2fbc32f8ecb0e11) (w 0x1f142778c230fb2 0x12547e387c71b9e 0x22b2055c4ef1f92 0x184c055810b2062))) (q (q (w 0x13bc36687c91b62 0x1f62055c7cf0e56 0xeac7ed90352066 0x92405585d1190e) (w 0xd424a872b1f92 0x23a055c62709de 0x1f4c3e781ab0eda 0x1a9439685510fb2)) (q (w 0xbd41b08216811f 0x40bc04787c5200a 0x1cb42a887d90c2a 0x13bc05587cf0fa6) (w 0x23e01a86a50c4e 0x34da055cae114b5 0x17142778d0d19f2 0x33e458e411d8bf2)))) (q (q (q (w 0x171408e88492052 0x1c4a09bca1d0bf2 0x189c3ec86a516ee 0x23c0018ebf026e) (w 0xa0c2ca4003806a 0x1cac08e4137939a 0xe161898002823b 0x1f4c3e3852100bd)) (q (w 0xc0d583851172 0xd40478627023a 0x1f4c290890a870b 0xd4313811d070a) (w 0xf22001c003011e 0xc3e84035837e 0x23e18b89948007 0xa208ecb7d0005))) (q (q (w 0x47431384ef1156 0xe147848ec0870b 0xe16313811d09de 0x1b344568fc32061) (w 0x47431384ef0006 0x29c3a64385870a 0x13bc17a857c8757 0x1cb41c28627023a)) (q (w 0xe740ec43db8c4e 0x1b0c36086050c0e 0xbd467186eb0cf6 0xf6c06780d70e5a) (w 0x189c08e84ef0aca 0x3912001c003070a 0x3e440ee411d82e2 0x22c4417885510b6))))) (q (q (q (q (w 0xe16393872b0d9a 0xe7642c8e6110a1 0xd063e183410f91 0x17640428bb90cb1) (w 0xf6e15786970d52 0x265a231c0030fa9 0x2fbc34886e11772 0xc1c28463010e)) (q (w 0xabc7d686a8810f 0x211440b8691063a 0xd040018385010e 0x77628681dc810f) (w 0x1aa22a8c81d1046 0x17642a88697055e 0xc1c28463010a 0x15463e680870682))) (q (q (w 0x21415785d91899 0x154442a88411036 0xd040018385010e 0x209c1ed8812810b) (w 0xc1c28085105e 0x4072042c7c50682 0x31a435340878e52 0x21c2ec87d50e4a)) (q (w 0x21e04284ef0006 0x203c1a0c7252089 0x2160018085010e 0xe140428dd908c5) (w 0xc1c69340858006 0x1c9c6ec8b7c810f 0x24ba042c08508c6 0xabc48343858a56)))) (q (q (q (w 0x154606b832287b7 0x2a3a2bece5d0535 0x104c70546058c56 0x19661578c108c4f) (w 0xf3c22b864303d5 0x5f474341eb83a6 0x1e24269874c8d7b 0x3e415f46e18e7e)) (q (w 0x1c4e2af858081f3 0x1dc65fd84011b55 0xe8a3c8c18713dd 0xb1408f47bf997e) (w 0x1b0423e8a810996 0x155c36086e709c6 0xbe4375411f89c6 0x149408f44e38c02))) (q (q (w 0x1f763e5872d0fb7 0x1f523f4c5271df5 0x40f43ea47eb9196 0x1f743f8c0030e5a) (w 0xa7433d8a308fbb 0xd2c5d3824d0e82 0xbd4396816d1daa 0xa9c55a8b4b04b6)) (q (w 0x1fcc2778ec08fe7 0x2dbc5fa47f3854e 0xbe40d38e4b146a 0x3ac76b82a103a6) (w 0x2c004872d0d46 0x1fde3f887cb04c6 0x2a023fdc38d0959 0x1ff623d8e4d01b2))))))) (q (q (q (q (q (q (w 0x1fdc27782150f96 0x3210ac7f30fe2 0x333c5c98bc513ce 0x1cb423d8e4d11a2) (w 0x1fc410a87cb0fba 0x1fce2948eee842b 0x33a42948bdd19cd 0x1f2c351847b1c9a)) (q (w 0x8543fbc72d0fba 0x1fc43fb42158fe2 0x1fc63f887ca8fef 0xbd408583ef2009) (w 0xfbc1ea47ff8e5a 0x2f7414f85290656 0x2acc3fe826301d6 0x1a8c72587ff1e36))) (q (q (w 0x1f7439687f70fe2 0x2a1a10ac215055a 0xcae156832b11fe 0x38fa3eec41b0ccd) (w 0x1fea3f8c58103e6 0x2f4c00647f78a52 0xe345f28bdd0ff7 0x16aa3fec5290892)) (q (w 0xf523ffc565201e 0x13bc3f948058822 0x1fce39687db07aa 0x1b8c404c67b15a1) (w 0x1fce66787f29017 0x1bda406c00701dd 0x34aa407c5110c36 0x32408c6350732)))) (q (q (q (w 0x2136076882f81d6 0x216e2f585e30e91 0x21b6772804f1c2d 0x32ba43ec2db1fb1) (w 0x291c4cd48818d1a 0x133c1e6489d82e2 0x22ae06a88e6914b 0x120c13180eb0185)) (q (w 0x1a0434684ac8187 0x44e22181128d03 0x2efa221c5af0b05 0x2a341a888ad84c2) (w 0x23be35a8e269193 0x23fe26c8b150dae 0x70a477c6b711dd 0x397c326491382c6))) (q (q (w 0x5144f6834c922b 0x25b6398903c9273 0x261e298852f07a9 0x1d824cac5c11931) (w 0x27fa4cbc3870efe 0x26a61be85950c26 0x3d524d9c5f918a9 0x192c3d749c587be)) (q (w 0x133436d464b8bc6 0x15b61aa856d0926 0x16524ffc40511ad 0x153250ec1890702) (w 0x12da09ac543026a 0x13b45084a318746 0x291e18988789423 0x185443c8c171399))))) (q (q (q (q (w 0x29661bb84a294a3 0x8c2530c2dd1571 0xc2c5bf4a679646 0x16445fb858e94d3) (w 0x2a3e2678bce94e3 0x12c254bc7331165 0x14a465e4aa381de 0x14942708556954b)) (q (w 0xf4c2928e229553 0x2b1e2f08a4e956b 0x22aa566c50310d5 0xc7438448ab89e2) (w 0x1a6c1d18aa30836 0xa1a551c7210a56 0x12ba568c2510626 0x2a141a64ae181b6))) (q (q (w 0x288a542c70906a2 0x171c4884a23818a 0x2b96278848a95c7 0x2bce222822f0ca5) (w 0x26dc16d81591e3d 0x281e0bd8a06963b 0xb5c16f8f4f11ad 0x177a591c4db09a6)) (q (w 0x2cb62d585a10332 0x2cf621f85050a85 0x32fa59fc529197d 0x19bc2504b438a4a) (w 0x1a3c26483d49697 0xc8a5a9c5650732 0xb32191c25b054e 0x24425aacd4108fe)))) (q (q (q (w 0xb7c36a4b5f9b0e 0x38da5b0c7671c4e 0x35625bbc73508ce 0x28625bfc25b054e) (w 0x1acc5278e031646 0x15ec2474a198bc6 0x24c22bdc27f195e 0x332454549419282)) (q (w 0xfc461686a69517 0x124c444867f0d0a 0xddc3c34889891a 0x10cc26a854c9647) (w 0x18161cc86048867 0x40025cac7332079 0xd9c6844b97805e 0x28c20b809a9773))) (q (q (w 0xabc3988c56882f 0x17ec2bf4bd78d2e 0x2f9611c89ec97c7 0x1aaa5dccbb9193d) (w 0xac2474bf7856e 0x2ff623d8bfb805e 0x20124adc95b1dad 0x155c2ad84e109da)) (q (w 0x12fc20c8934900b 0x1a7c23d8be70966 0x168420f84ac8833 0x3edc5e845a18d3e) (w 0x1a7c1cc89e297a3 0x2f9e09e854c93c7 0x222a608c4ed1f15 0x15944764c15860e)))))) (q (q (q (q (q (w 0x2cc05d8122982f 0x4ac26181069847 0x2f5623f8bd4984b 0xf0a616c2d50d79) (w 0x1b6a61ac39700c6 0xd7a626c2df0bd6 0x1cb446843d987b2 0x31562928d0491a3)) (q (w 0x1232221c5650885 0x1cc454c4c5789d2 0x11fc067848c98bf 0x326617a8cec98d3) (w 0x2d1246cc02b11b1 0x180c7c64cc78e3a 0xf3c1e985009993 0x11ae209846a999b))) (q (q (w 0x114622e845107a9 0x19f4463836715c5 0x88404b445d8cfe 0x27864f087048443) (w 0x3e82571c4ed07a9 0x1ae44e94ca39946 0x1df43bf8763176e 0x334e00380d8976f)) (q (w 0x326a66dcf311749 0x13f42458c7b17ea 0x2f0a671c72708f6 0x113c68e4bc38286) (w 0x2b9e4688ae699cb 0x155c2ae852519c9 0x339450b8ae299cb 0x290a672cce509c2)))) (q (q (q (w 0x13743694ce78a42 0xc541868b611c4e 0x1e161e687850f2e 0x8ec32147978d66) (w 0xe7c63a4cf98cc2 0x343e12b86bc99ff 0x386a456c8ad0695 0x17043534d2b9db6)) (q (w 0x1cc465c4d338e62 0x33e667c866a9973 0x29c269bc43f0c99 0x8b43294bb7976e) (w 0x355e28688689a77 0x28365068be51465 0x3ff25f2c4571861 0x2e9a618c6a3062e))) (q (q (w 0x1a3a5d3c23b150e 0x2dc2588d59898a 0x2f434740b78166 0x123424784c10832) (w 0x159434f847b016e 0x106634f8604817b 0x1e32302c5fb1e05 0x33bc1d1478d8e56)) (q (w 0x108c1104cef9802 0x3b9443683a08443 0x359e38f8c8c8847 0x2a4265accb50e19) (w 0x4fc2a64d878626 0x21ee43d886e9b27 0x32f26cbc4150822 0x36c62088dab8d2a))))) (q (q (q (q (w 0x38926e1c7770f5d 0x2fe26ebc3d30a4a 0x2a1c7dd4b37966e 0x1cac5d34bf98e56) (w 0x328e34d8ca2974f 0x378e38a869b1f39 0x333c1b38bc5077d 0x37c638a8ca29bd7)) (q (w 0x163a6f9cff11a01 0x8742d34e0786ea 0x1a7c1c985650b62 0x346a31ec63d0c82) (w 0x310c3b94d1b879e 0x2e2e1258b8a9887 0x1bd220cc5ad0831 0x101c1d844218842))) (q (q (w 0x382628884290de2 0xe2a388c71117dd 0xe2e1d883b9006e 0xaec3698f5f1429) (w 0x2fbe3598869112a 0x2e0a705c69b1525 0x1cac34d8e0b1b1e 0x325e1cf8c969707)) (q (w 0x1a8c13180eb0541 0x386e3958fc89b1f 0x1e6032839100f1 0x3a8247dc36711f5) (w 0x235a711c24b0e6a 0x14546e04e378a12 0x391668d83729b83 0x32a2723cc7b0916)))) (q (q (q (w 0x15d2492ccc3124a 0x3abc379457583c6 0x334e0058cd29987 0xb6245802d0995) (w 0x2d725ecc6c517b1 0x1c7c5ab4e6d86e2 0xb0410f859c96af 0x239a160c6bf0e0e)) (q (w 0x39be23d8c7b124a 0x1902214c42917fd 0x21345b74e7f843e 0x1a1c14e4e8786d2) (w 0x216a747c69d0e1a 0x1b5c36d866d166e 0xb741288921018e 0x1dc61ff877090b7))) (q (q (w 0x2cde23984751be9 0x1084771820f1cb5 0x1acc28b8ddb10d2 0x376e00a835c8843) (w 0x396e35083971da5 0x1d12242c485124d 0xa5e12d8279052e 0x67c500821f0549)) (q (w 0x2a0c1d047458d42 0x106c4fd80eb07aa 0x2c47685a3054a 0x1a3c4b382c90d92) (w 0x1a842b2825b08fe 0xa5a364c1d503ae 0xb3416386c9019e 0x1594350847f0d1e)))))))) (q (q (q (q (q (q (q (w 0x33c13e429784b6 0x5b42c081f9059b 0x96c2b2819f03b2 0x17f473f46c9852e) (w 0x76413a86fd0b02 0x1d1415282a10d1e 0xa5c12d80b30172 0x1b242d188ed0836)) (q (w 0x9f213ac6a10aca 0x249e0b6858103f2 0x255e4ab86c107a9 0x1a3c4ab86cb1b6d) (w 0x1d1407580bf0742 0x9d449381d91fae 0x1b2447685a30836 0x1594350800b052e))) (q (q (w 0x2f8c1ea40bf84b6 0xb24347847d126a 0x167c1d0804d054a 0x2e2462581d904b6) (w 0x9d631586a10aca 0xa5e0d181710019 0xa5c164c99b0019 0x9d42d382978346)) (q (w 0x9d63508565017e 0xb2600681710591 0x2fc2b282970b45 0x121c2c142978d42) (w 0xc84347816d124e 0x1d1415289fb0dfa 0xb240d188ed009a 0x1a8405f825b0aca)))) (q (q (q (w 0xdac0064487852e 0xa5c24382751cb6 0xb2213ac0bf0aca 0x3b4a05fc565017e) (w 0x2fc14bc6a1073e 0xa8205fc56504ea 0x1a8415389f701e2 0x295c693427584b6)) (q (w 0x96c153827511be 0xf5205fc0bf0b32 0x39b408e84c107ea 0x124427d8104823b) (w 0x2d545a984c906da 0x47400680eb1a82 0xe6423d88e10d1e 0x159435080bf073e))) (q (q (w 0x297c3ff40bf84b6 0x2cbc4c682e51302 0x2fc12d86a1054e 0x13e43744105819e) (w 0x26040b68ade823b 0x16ac10f816d9daa 0x2fc2b286a10346 0x1a840d1825b16a2)) (q (w 0x3406b8322817f 0x295205fc105017e 0x143c54d410581da 0xc8e49a857e84eb) (w 0x123c24584e919a5 0x1824221448788fa 0x16bc2b289350646 0x132644989fa8887))))) (q (q (q (q (w 0xf222ccc26111f1 0x3d722cfc36108ae 0x19dc79545ab8576 0xe1634d83848c13) (w 0x151c2a584cf1bc9 0x19b465a46c99bc2 0xd647b446cb8d62 0x1d944e28743149e)) (q (w 0xa121acc62113fa 0x125c12b8b110b16 0x2b64055851706b2 0x2ae332837d10d2) (w 0x29fc433847306b1 0x1994055830b0dde 0xf746b440ab86fa 0x28521acc9c5149e))) (q (q (w 0x2ada24bc869041e 0x1a5c7f9458b8e42 0x115627684548ddf 0x227237ec7251a29) (w 0x1b143f4474581ae 0x12062408b428fd3 0x2a2a3ffc5c317c9 0x14c46cb48938e4a)) (q (w 0x5b618d816c913b 0x168247cc72b1f75 0x14c443d45a18732 0x249e2098db090f7) (w 0x3d424abc67b1f9d 0x1cac51c49f783a6 0x28063958f2493f7 0x2cb232dc50f0cb5)))) (q (q (q (w 0x2a8c1d24a398d42 0x44e0d58112874b 0x71252bc461198d 0x1812541c249055a) (w 0x1b1480b460586c6 0x17847324a8b8e3a 0x2ade1908d889547 0x331a56cccf50fb1)) (q (w 0x84c2d14b2d94f6 0x84e34c868312ce 0x19e2597c44f0849 0x7944a745638ac6) (w 0x293a5a1c2db1cca 0x1acc7138b6109ba 0x13763af8795079a 0x1a8c00580eb1461))) (q (q (w 0xa9c76a829c8f2b 0x2cce59981b49463 0x83c3238403170d 0x21a450a854313fa) (w 0xaf415d82868c8f 0x1a6c2958cbe857b 0x2d4e3948a3496a3 0x32725aac0cd19bd)) (q (w 0x101475b4b618d82 0x100c2008a1497c7 0x100e6ef85828803 0x314a177c2ef1941) (w 0x16525f2c445027e 0x9b2103c207041e 0x294e128828714a6 0x156a65ac89d0ab5)))))) (q (q (q (q (q (w 0x40f266fc55707d2 0x13c46444cf59142 0x35061aa8c949a2b 0x31b26b4c18310e1) (w 0x36126c4c47d09c2 0x5ac0e54d8580d6 0x1d0654487409b2f 0x7b44f08a290499)) (q (w 0x7b618e8351069a 0x234a126c1510605 0x2d121a6c94f1ce6 0x311c72949e18e3e) (w 0x245a514c37d0a1a 0xc4c43f491784b6 0x2d1627e8b7490ff 0x244a167c199059d))) (q (q (w 0x244e18b8ed5119e 0x7ee0fd83f90c21 0xfe62f88e4f1cc9 0x151c44a810d17dd) (w 0x43628684cf1f3e 0x364a5f7c50d092d 0x2b2c2d14445888a 0x2b2e2d885652022)) (q (w 0x3742623c71d190d 0xddc5b34d9386aa 0x26764ce828696cf 0x2a326d8c36f0925) (w 0x1ac5e64a5f94be 0x379600f89c2979b 0x1a2468480211265 0x3a8633a8ae89cff)))) (q (q (q (w 0x3a9e31f89670e19 0x1acc52785ab0dad 0x91603e82448b57 0x1d1a756c7210fd1) (w 0x2b1a3a3c1d912ce 0xf743694ac7899a 0x35fa1eec4d50a86 0x1cac7ab4eb588fe)) (q (w 0x365e0358d969d6f 0x1c841738a0d03d9 0xb9e28a8d4a83db 0x8c275fc5eb1a75) (w 0x142c2a142318132 0x10c0d44ec1885a 0x2f661e98bd88353 0x193432881e114cd))) (q (q (w 0x2e9c4f98bbe94cf 0x2b224f9c24905ea 0x5f45994ac991aa 0x2e9e4c087c49667) (w 0x2cb2765cd8d1939 0x3d1a596c4610b6e 0xbd43e24ecd88c2 0x25ce1ef89729d9f)) (q (w 0x2cfe2408b3f07a9 0x312a769c0191b3d 0x1c1a625c5650b5a 0xafa770c6990d8a) (w 0xafe35d82570616 0x762304c6091601 0x325c00642c7858e 0x3bae2768db09dc7))))) (q (q (q (q (w 0xea687c2591a1d 0xd4a01dc50d1d72 0x1f2275cc2f513e6 0x3bd615a8eef9826) (w 0x220a77bc7c50fa6 0x34c44c4eff81a6 0x22ce39888b29133 0x327c499802b1329)) (q (w 0x3d4a4cac5cd06ce 0xcbc331866b043e 0x3c6e1688930843f 0x894168821f069d) (w 0x39847188ed90bc2 0x1cc47d28d830fa2 0x1f1c60988b30f86 0x265210fc5cd0cb2))) (q (q (w 0x1f3c699867d0cfe 0x1f244598ef704ce 0x87c3e446598fa6 0x87e3e98ef70cb2) (w 0x19663358f530cc5 0x304e2e68d830fb1 0xb540ff8ddd12b9 0x17c42f78ed90cb2)) (q (w 0x26543e78e610bc2 0x37f43e8867d0cfe 0x99c39886b31f4a 0x304c37687c30b9a) (w 0x3bbc1a182af0f8e 0x257610f87c91166 0x1f3c33d8a131cc1 0x1f5c40388f91bfa)))) (q (q (q (w 0x1f0c133873112ba 0x1f244598eef0676 0x2a643e5421f843e 0x1cc43e485cd043e) (w 0x87c77a87c4843f 0x52c70a421f8fa6 0x21a41ee8d308b9b 0x842459c6b31686)) (q (w 0x82431081870406 0x2bfc108495d8622 0x14bc07f88e2932b 0xb5458940ff8d8a) (w 0x2bfe0a28cb69427 0x124a589c4cd1281 0x304e26686d11dba 0x8323a5c74b0e19))) (q (q (w 0xe441df420d89da 0x2aae55587c48723 0x1f1265bc4730979 0x9547214d83854e) (w 0x13c02183c09bbb 0x385602683c0809f 0x365c5e68d850c21 0xab412485d118e6)) (q (w 0x2f362308735042a 0x2dc414d874112b5 0x2a323a0ced50d46 0xb0e54483050586) (w 0x3baa182c8ad1f51 0x12a41ea8365003e 0x257c3a085290a4a 0x18421b2c2150e6a))))))) (q (q (q (q (q (q (w 0x96c161474187ea 0x31cc33385b714be 0x118439a8215067e 0x16dc1c98bd2915b) (w 0x1ff43218668951b 0x243455247fd88c2 0x14a4212490d8c86 0x13842a94d85871a)) (q (w 0x180c6c283d50a4a 0xc6c048890d0cce 0x51c19a8ed5063a 0x1a8c0038a2b060a) (w 0x2f342308a8d0e6a 0x365e48686669457 0x3b5418d832903f2 0xca635184610e6a))) (q (q (w 0x232611d833f1191 0x199c45681d31219 0x1cd41a886a308c2 0x1d041b28c86915b) (w 0xd9610a873503f2 0x1cd419488c91159 0x297a456c95f0d46 0x14ac4f587090d0e)) (q (w 0x2552464c6a3063a 0xb0c0b887b3003e 0xc1445681f906ca 0x23244af86a3042a) (w 0x1cd45e68461151a 0xb0c1948a2a8587 0x2a345e687351192 0xfd433342c388c2)))) (q (q (q (w 0x31542ae864307aa 0xc6c1978331096a 0x2a3435187350526 0x3614604432988c2) (w 0xfd40f781470122 0x24600382150e82 0x3992197c2dd0f81 0x129463d436585ba)) (q (w 0xf5430181d91862 0x24464385550a4a 0xb0c19487350caa 0x170c5e68007034e) (w 0x1ff46cb8461151a 0x118454686a30e6a 0x285c27a855c8123 0x129639a814509ca))) (q (q (w 0x1cd42a784551811 0x155623d88c689eb 0x13d4643852507aa 0x11842528a89069e) (w 0x1cd415382150122 0x2a92048c2c30652 0x14945714329871a 0x2441a1855b0aba)) (q (w 0x1a8c23083290586 0x11541ea40918e6a 0xca4048852b0fd2 0x3322048c7350d46) (w 0x2e741d342c38486 0x11542768e0d0a76 0x118439a83cf07a2 0xf52194c091000e))))) (q (q (q (q (w 0x1cd418e87e91926 0x7c2db8d0a894b 0x13847068493074e 0xda4003846107aa) (w 0xe3e1c78ec689eb 0xcd619a834318e1 0x17843eb8a4f0fb1 0x13344ed83350cce)) (q (w 0x307c20d855b190e 0x129400384610e6a 0x13d41c78bcd042a 0x275465b433586d2) (w 0xc3418a85ef11ae 0x1acc4348a4f0db2 0x1f043e787d90a42 0x133410a87d70f96))) (q (q (w 0xcd45e98e0d0b86 0x118468a84f507fa 0x12fc2ae4335894a 0xca419a43438ab6) (w 0xa6a048c7d30122 0x1f3a194c0430082 0x235c33085f10b86 0x285426d84d30c26)) (q (w 0x178418a830d0dae 0xcd63598e6510d2 0x2efc182867b011d 0x2e1c1a581030b12) (w 0x1f1450a82a714fa 0xaec16882df05ba 0x21a419a8307062a 0x8543eb87c10a42)))) (q (q (q (w 0xff46da84610e6a 0x2d1c3e743358fb2 0x17843e8835506ce 0x3cf479687f91a52) (w 0xf5419a82490ba2 0xcd625284610e6a 0x7d432181991505 0x3cf4796861103a6)) (q (w 0x1cd410a82490ba2 0x2c56f9014871f 0x321e3c3c700de 0xe5c2cd84f5935a) (w 0x18440fa81f9078e 0x321c262847d1b6a 0xe3c10a89650d42 0x13845bb83d31b12))) (q (q (w 0x2efa1c7c4610e6a 0xe3c639833f011e 0x13142308343094a 0x1cd42708c87098e) (w 0x33e40e986108687 0x8544b283430c86 0xf4c25284610e6a 0x2e3c03b43439b12)) (q (w 0x27f426d89730bde 0x158418683f9142a 0x1ed43e886b310d2 0x1f5c3ec87c10f9e) (w 0x2ddc28183430b6e 0x12e42708d89190e 0x1cd410a84a5066a 0x184c54840779b6a)))))) (q (q (q (q (q (w 0x1f4c03b87ca866b 0x31545e240778122 0xd0e35180eb13ce 0x3b424084b507a9) (w 0xd0c006438f8d46 0x1de0488077071e 0xc6c5df86032085 0xe3e1e783171daa)) (q (w 0x3cc429d8b7f01e1 0x36d422a820d0166 0xf1e1e883cf0e6a 0x231a240cb310f89) (w 0x14ec53c80d908fe 0xf1c6da8455041a 0x1dc1e783d10aaa 0x1f243e987350122))) (q (q (w 0x304455483d480ef 0x48e61281228123 0x2e6c3e2420d85ee 0x11565d587c4878f) (w 0x180417c8bb10dd5 0xbd456442f98e56 0x129639582a70216 0x9ca206c2ad0819)) (q (w 0x79616d8e6503ca 0x1316186831511ad 0x131e3e28b9b0f81 0x43452783dd0c8d) (w 0x1acc44a82df05ae 0x3ac7ad410d89b2 0x2f2c5c9800d11c2 0x4343e586a308f6)))) (q (q (q (w 0x1f1415384c70a2a 0x1dc3e687c90fae 0x3ffc53d8c6e898f 0x1a4417453b8696) (w 0x7ec308809d0a66 0x119433486670b86 0x18c410d80698292 0xbcc1788981067e)) (q (w 0x29e45bf8a370a76 0xc747898a0b1662 0x27612d82a71092 0x282c598806914f1) (w 0xbc417982a70e3e 0x86c0ce82e5177e 0x1d72034c981043a 0x18943d287630be6))) (q (q (w 0x1ad42c88593080e 0x1b6c36b8b150cda 0x21943f7885909b2 0x3b540ff8a2d00d2) (w 0x96c153817b1302 0xbc417982d1013a 0x1a8c641883c80d3 0x21943f78a3109b2)) (q (w 0xbcc1788069146e 0x1a604e825b054e 0x1c7c5bf853b146d 0x131c03487d9063a) (w 0xa9c3e480770fa6 0xe3a034c7c504b6 0xc7422b8cc90b6e 0xf04031800c813b))))) (q (q (q (q (w 0x237c0a48f8508ca 0x23e4090848916d6 0x2d0475c84a51576 0x1a4395810b05ea) (w 0x1f4c3e282a704b6 0x5da034c7c900ee 0x94247410b97f6 0x363c3e5402586d2)) (q (w 0x1f2a090c1a7001a 0x373441a417781da 0x107c0908177125e 0x20c23286670c86) (w 0x16dc08581fd004a 0x2efc76a809d0636 0x4ec342867b062e 0xc6c5fc8c2b1f72))) (q (q (w 0x133418b8bbf013a 0x13f400186e50d82 0x1cac76a86010dd6 0x20e5e284b2804b) (w 0xc01282930f96 0x19ec18b8bbf013a 0x180437286c10d0a 0x99c03b872b1daa)) (q (w 0x963e987c900d2 0xef44768d4d0291 0x196423282cf0332 0xab42e88ab31402) (w 0x3b545df8601004a 0x1f4c39587c900ee 0xc6c543831b062e 0x27600f800c804b)))) (q (q (q (w 0x1b0c36e8bbf0ccd 0xa3c256868f083e 0x3fc42258ca7071a 0x1a8c395847b1c36) (w 0x23e42b386a3060a 0x1f243958025081a 0xc3e5410b8fa6 0x40a085c10b0243)) (q (w 0x130c5b784fd0176 0x2df40478e1b0f96 0x2ea40ec408f84ce 0xf52047c72b011e) (w 0x1b044ab8c8b0586 0x16dc350808f0d06 0x1f2439580690216 0x1194049408f8fa6))) (q (q (w 0x88c33482a5008e 0x18b40cf87f90d16 0x24e2db86a11712 0x2bda05dc6df00d1) (w 0x199c31987cb199e 0x119400180bb0bc2 0x10343e4823b0126 0x2ee3e9872b004a)) (q (w 0x1dc05d84fd0291 0x9404781d71d6e 0x2ee3e987c911f2 0x2ec37585e10dbd) (w 0x23e4047823b0126 0x1cac03487c9081a 0x24a047c0250fa6 0x1b7c049c23b0e56))))))))) (q (q (q (q (q (q (q (q (w 0x6140da40bb950e 0xf84129863b1656 0x1f440a9879b1262 0x24c05d87c30f9e) (w 0xb4401286cd0f92 0x1f4c0478a8703fe 0x2bdc4fd402580d2 0x942e187ff1fb6)) (q (w 0x2a1c11d872b0f92 0x341a012c7d3011e 0x6444fb8dfb1e62 0xab42e88ab30656) (w 0xbec543823b004a 0x1a413387c9011e 0x376a012c7d30e56 0x23e59d8b9907c2))) (q (q (w 0x2892049c4d51cd1 0x35e441140bb856e 0x184c4108cbb0e36 0x205c2d7856518a2) (w 0x40e65d8733102a 0x42e1cf8bd1192d 0xf5449a8bd50885 0x42c2d0800d017a)) (q (w 0x15942d780bb08f6 0x2ff44cd40bb8d26 0x40c2d785650176 0x2ec3938cba8177) (w 0xdc41fa8c588177 0x16bc2b290031276 0x40e20a8468817b 0x2132085c2af1449)))) (q (q (q (w 0x2f40b9417786e2 0x3b8205ecc5903ea 0x42c05d419d8a4e 0x1f1c15885bc8177) (w 0x75e7238e6e8217 0x2af43c780c51825 0xfb408141fb82a6 0x86e0fd8ab88207)) (q (w 0x88e31a839910f5 0x1f1c34982af13b1 0x7b60a281ec851f 0x3802152c5e30435) (w 0x2c4c4df42a7969a 0xb3e4268ee2855b 0x213416782631441 0x9b433886d485cb))) (q (q (w 0x133428a854285eb 0x200c172843f18f6 0x35d423d82cb0fea 0x1f4c3e3810b1406) (w 0x12fc37d4305928a 0xb941468c7b0536 0xb2c65484b3194e 0x1f1c349847b11b6)) (q (w 0x25ea146c945051e 0x54c55e42e591c2 0x31ec26682e50f8a 0x1f3c2f1847b17fa) (w 0xb9463187d685cb 0x2ec14680ed109a 0xc144a287d30f8e 0x9946af8980851b))))) (q (q (q (q (w 0xa943eb426584b6 0xc163e5808505cb 0xc12195c13b18a5 0x1f4c05d810b051a) (w 0x251450180bb0f9e 0x3d2182c10b0f86 0x1f64006850d143e 0x9943eb8c41019e)) (q (w 0x1f2c501808504b6 0xa3418283db0f8a 0x1f1c08580bb128a 0x4aa05dc28f0f9a) (w 0x191410f40f585d6 0x2ec1578a268217 0xe6429a42658f8e 0x1cc4132428d8c56))) (q (q (w 0x3144f240bb8176 0xa3e0fc861084cb 0x3a7a166c25f0599 0xb746e242eb8a0a) (w 0xe3e15b85bc860b 0x1f121f0c5e312fd 0x23d46d8421b8436 0xdfc25143ed87aa)) (q (w 0x34c00640e981d2 0x22fa1bfccad1362 0x26dc74644078d4a 0x1f3439986a6881b) (w 0xe3c15287c28887 0x1a4c35582b50f8a 0x1f342d787cf0e66 0x1a4c22185b50fa6)))) (q (q (q (w 0x110c2d78340894b 0x12943eb87cd1e82 0x343c14543418d26 0x18d46484443850e) (w 0x12ce7278de6894b 0x130e2778fd50ab9 0x273a263c2db1859 0x1032282c9d11e2a)) (q (w 0x35e430d861d0d66 0x32ac346857a881b 0x10343e282f301aa 0x136426784d50f82) (w 0x1f642f1850d0a86 0x1ab448387d70f9e 0xd043498c37144a 0xb92206ccb90fa6))) (q (q (w 0x103415a87c516fa 0x1f4c21f838f0f86 0xb961d483411972 0x1f3c65d871b0051) (w 0x123205dc0bb05ca 0x11ec26684d91642 0x313c3ec42e58f96 0x1f4c15a82e5120e)) (q (w 0x178c10d80bb0682 0x86e1c787c30fa6 0x75a172c0db194d 0x14f437685150a8a) (w 0x2bda0ebc47b0682 0x39247fd85391962 0x1f0409e81d70fb2 0x1f2c1d4847b19c6)))))) (q (q (q (q (q (w 0x15a41a0843f0176 0x75e3e9821b0fae 0x74c23d85a10c81 0x1c6c32685e11c7e) (w 0x10fc05d87cb137a 0x184c2d78565071e 0x1f4c0eb87cf18c2 0xad4165421b8682)) (q (w 0x16bc05d87cb0436 0x317a0ebc1d70f9e 0x2ec3e581d70b6a 0x4042029c0530177) (w 0xa943e78367017a 0x1f5c50182b50f8a 0x1f2410f864500a6 0x14e1c787c30176))) (q (q (w 0x254a05dc47d18ad 0x2f62f18b650ada 0x1d320ebca4114c5 0x1c3c160421b89b2) (w 0xad615a87c48583 0x2bec06b8b971ac5 0xe3e62787d68683 0x1f12206c4cf0dad)) (q (w 0x3fc47fd453381aa 0x36c44542238446 0x14ee1d4821e8a73 0x1b522a2c75f1bfd) (w 0x2fda2b6c2db1e9a 0x232a2bdc6910e32 0x2824409459b856e 0x1f5c3998b95104a)))) (q (q (q (w 0x20cc35282b71196 0x47a15bca970af6 0x350c1e4411f8e4a 0x2d1a2bdc3671b12) (w 0x16be40d881912c2 0x306a2dac13f0a91 0xd622b8363006a 0x3a0c62784d5176d)) (q (w 0x16f630a86b30ac2 0x1232300c69b17b1 0x184636084e7005a 0x2032179c2f30f89) (w 0xc4c48540098012 0x18ae1e88fec8c4b 0x19062f185e90f5d 0x2baa315c4e70c55))) (q (q (w 0x24d463346478c2a 0x19666518ff10cab 0x271a349c6b113a5 0x106c2ce46dd98da) (w 0x167634d853110de 0x1cfc3a485ef0f11 0x1ad406380c91aaa 0x1b5c49086db0cde)) (q (w 0x1b7e12882dd1aa2 0x1b7c36b83ff1375 0x1ac44bc43ff85ba 0x33ca37dc7030cce) (w 0x222a3a4c1430496 0x150c2a681350266 0x1fa655d87c48f67 0x31f23fac685091d))))) (q (q (q (q (w 0x23143e247fd88e6 0x200e0628b5c8fff 0x1f12406c5b714ad 0x13644cf48259156) (w 0xf4c2978cee905f 0x97e12f87c490df 0x3d243dc6770ad9 0x2c6c32840d581aa)) (q (w 0x1cac27140f58c3a 0x137421f8ebe89c7 0x10d41dc44dd91ae 0x2bc25048ab92e6) (w 0x1cfc1038b370ac6 0x3a6c61083ad075e 0x2c6c7a580f50bda 0x15c2d286b30c3a))) (q (q (w 0x1e2c6ee40af80b2 0x34ec17087670f32 0x3a6c21a84db0c2a 0x17b426e873f12e6) (w 0x2bc7138e65149e 0x16402b85a50d66 0x3afc26b8760815f 0x145c24e8497075a)) (q (w 0x2be02c80af08e6 0x2992108c2090421 0x1f121d6c0b90166 0x5843e242fd85fa) (w 0x9de13b87c482c3 0x1f1213dc27b0f89 0x9e43e242a38546 0xaae15587c484f3)))) (q (q (q (w 0x1f12178c2f10f89 0x9fc3e2427d84fa 0x36613380d884ff 0x1f12068c0d10f89) (w 0x35c3e240cf819e 0xace15987c481af 0x1f120b3c1670f89 0xaa43e243af912e)) (q (w 0x96e12d87c48553 0x1f1212ec25d0f89 0x5c43e2416982d2 0xae613382b882e3) (w 0x5e20b9c26702e5 0x99c060417984ce 0x13762bc87c48183 0x1f1228bca950f89))) (q (q (w 0x26343e2456394f2 0x225e52287c48af3 0x1f12456c2671511 0x2b0c3e248c595e2) (w 0x23b65a787c49193 0x1f12486cb710f89 0x2b7c3e2494596ea 0xfce1f987c492ab)) (q (w 0x1f1244dc89b0f89 0x23943e249579416 0x25965b487c491cb 0x1f124bcc2671a11) (w 0x36dc3e2497b9796 0x221e44387c492ff 0x1f12470c8e10f89 0xbfc3e249819476))))))) (q (q (q (q (q (q (w 0x263672c87c485ff 0x1f124d6c9f90f89 0x3c3c3e249bb9e12 0x26fe1338f48937b) (w 0x1f124bbc9770f89 0xc043e248cd919a 0xdae1b587c48603 0x201a4e3cdd90f89)) (q (w 0x99c0f8480784ce 0x1d163a287c483e3 0x2df23f8c2670fe1 0x99c79849cf84ce) (w 0x275663487c493a3 0x1f124eccc990f89 0x237c3e249f797aa 0x27e61338cda91bf))) (q (q (w 0x1f124fdcb7f0f89 0x5b43e240bf817e 0xb2616487c482db 0x334a243c267090d) (w 0x15443e24a0184ce 0x280e51887c48aa3 0x1f1248bc9170f89 0x99c73f4a0b968a)) (q (w 0xb3616687c49443 0x2ee24f9c9f30f89 0x312c3e2426784ce 0x141628287c4944b) (w 0x1f121a0c3410f89 0x3543e24a2795de 0x158430a8a7081ab 0x148c28d84c48f8b)))) (q (q (q (w 0x19143528112898b 0x6e470783b69457 0x28c60a68272945b 0x3a4251dc2d11241) (w 0x193c74482bb1636 0x28545488e651c06 0x1e5a522c6b31d36 0x1b7a3cbc51b0a46)) (q (w 0xffc2a146df89b2 0xffe26c86df0a16 0x293c3e084cd16a9 0x33843e785e306ca) (w 0x1f4c00587a90fae 0x2f044ea46df8fb2 0x1f3c3e985e30dbe 0x1ea43eb87d919c2))) (q (q (w 0x398415a46df8016 0x1f0c02987d1183a 0x3ec43e783a9056e 0x1a3a3d4c6910e32) (w 0x327a52bc6c704ba 0x11447082c90d12 0xb264fb83bf0792 0x1a1c1308f6d05dd)) (q (w 0x297e2868ea485df 0x272531c1591b95 0x15ec66e847f1402 0x178c522457b98da) (w 0x31ec0064a658c2a 0x29c623d8b9308f6 0x29c653885550685 0x149453cc735190d))))) (q (q (q (q (w 0x2164390860094fb 0x36c53e888b0626 0x11ec59f8d0512fe 0x29c44c5881b0a4a) (w 0x15bc2918e788c03 0x19d412b89931e96 0x212c42982870ce2 0x12bc06d8a790626)) (q (w 0x21641aa802d072a 0x19ec34d848b091a 0x262c292881b0c02 0x29c4680847b0972) (w 0x2a443f988568973 0x11c6c283130c26 0x206c24680b3001a 0x278c1c688591c1a))) (q (q (w 0x11ec57a84b50892 0x12e41ea444994e2 0x112623d88c70892 0x3ba25ccbdb13d1) (w 0xf522b7c92f0166 0x31ec4e884b5005a 0xb62aa847b0cf6 0x1f12300c50314f1)) (q (w 0x2d1c2f287630efa 0x21923e2c5230a36 0x2a0e3e28a7d960e 0x2a0c4288a47109d) (w 0xea424a87f30fa6 0x20643e2881c9507 0x345a88a831046 0x122c4ea83550c02)))) (q (q (q (w 0x11ec1d4849512f6 0x18062248a711a02 0x1804500802d0add 0x20a2b7ca710a06) (w 0x20e59f80ef18aa 0xe5425a8a4d07a9 0x18963128a7c8c03 0x18963128bc710a1)) (q (w 0x162431285af1041 0x20822d7c3550fa6 0x189652186f70626 0xb1466086e90b5d) (w 0x1f62080c10103aa 0x184c3f987d30c4a 0x132c1ea8d431b0a 0x12ac0238a790202))) (q (q (w 0x31ec245800d0c02 0x11ec041867b0d36 0x15542248a711a02 0xb468241018ade) (w 0x2cc25a83d50a4a 0x4042aa800b13aa 0x1f1c56887d8805b 0x1804162c0db0203)) (q (w 0xb4412869b0aaa 0x334644800d14e2 0xb40668083005a 0x12342aa8a7108f6) (w 0xb744cf402d88f6 0x1cd41248f2c8107 0x1a0455083af051e 0x2bd429480db0202)))))) (q (q (q (q (q (w 0x12d40598d65178a 0x13b41a184e107aa 0x1f62147c02d09de 0xa3c3e181831c5a) (w 0xf5425a8af501b6 0xa3e01684ed09c2 0xd54166814b1731 0x206441086b312e2)) (q (w 0x1334080828f1046 0x36c57a834309de 0x12d4059848f1aca 0xb427684e107aa) (w 0xf544f187d108f6 0x11ec01684ed09c2 0x212c62788528203 0x242a147c85710b2))) (q (q (w 0xd0e42e83130f8a 0xebe4288a7d10bd 0x206440e8b071041 0x2cc08086de8893) (w 0x13841ea8af5096a 0x272080c02d09da 0x327c04ec3c11baa 0x272255c47b06ce)) (q (w 0x361c427409d8912 0x2d1c2f187d28aab 0x11241d785550686 0x12ac57a83a9092a) (w 0xa3c23d848f06aa 0x340238d850c26 0x12ac04e848f06d2 0x14a44f187f70d46)))) (q (q (q (w 0x350c5e28af5096a 0x13bc266847b07aa 0x40401684ed09c2 0x36141898334851f) (w 0x123c1b4800d008e 0x215c42c881b013a 0x1184080802d09de 0x278c25a8af5051e)) (q (w 0x1fdc351838d0a52 0x2b4c400409d88f6 0x163a19ac5551b0e 0x1b641868315132e) (w 0x20842b086b31522 0x1f6419a88190fbe 0xc40208aa10752 0x13bc266849501de))) (q (q (w 0xff4080802d09e2 0x12d41478cf715ea 0x11ec3fb86a3071a 0x11c0774031813a) (w 0x4040188613165e 0xa3c1c68529096a 0xf5423d87f70d46 0xb601684e109da)) (q (w 0xc66918f170945 0x57204ecea10509 0x2af41f08b150036 0xce438641018bc6) (w 0x34c4548415d8e06 0x1b142978702851f 0x78473243358d36 0x7860a682db036a))))) (q (q (q (q (w 0x2d4c7268ccb1c95 0x16345ef4343805a 0x14ac65a43af86ea 0x2760c1809c87c3) (w 0x2741838f291409 0x8360ea820c87fb 0x11260c080e30511 0x15fa255c14d1dbd)) (q (w 0xd8e1b185fb0b86 0x123c01581f502e5 0x19f433f8f830afe 0x15561f185f4896b) (w 0x15be38f823b0695 0x16be2e18ba30791 0xcf22fac9a30fc5 0x3952107c20b041e))) (q (q (w 0x354436d86b70bc6 0x83c32846018dae 0xd7c55f46258452 0x3a2c0a985548d03) (w 0x24722aac1cf1d02 0xb444a746d98d62 0xfa61f485008dbf 0x20ba3e2c2291e7d)) (q (w 0x13445a447f785ba 0x20062268aec89a3 0x1fb443089a310c5 0x1edc2a647ed908a) (w 0x1184232881d8f9a 0x170c1b383bf084e 0x1fdc3ef482f899a 0x31e435088d31042)))) (q (q (q (w 0x130464f80c511b2 0x18140a5850108fa 0xc66683a72022 0x130629e882f092a) (w 0x37ca302c0c50fed 0x18143eb884599ee 0x13043e58d650f82 0x19a2302c7cd0983)) (q (w 0xf540de841b0e6a 0x15fc01081f502e6 0x170c1b3867d1f06 0x1ec42768d8908c2) (w 0x214e39a8ecc837b 0x51c64f801f00dd 0x307c429855b1442 0x1ec423085c306ce))) (q (q (w 0x322c1ea406f8e6a 0x13b40de806f0aca 0x1be41786051b12 0x1ac00f8a21193d) (w 0xb43e641bd86ce 0x1fb2037c4c100de 0x195c32e8a99066a 0xac2d783c90b0e)) (q (w 0x35942e18367003e 0x22443f644c1805a 0x359426089d1124a 0x5ca260c47b005a) (w 0x2fc435681eb006a 0x843ea8c1b0b86 0x14041f48c1b0792 0x211426084bf094e)))))))) (q (q (q (q (q (q (q (w 0x170c1b3802d0726 0x1f5201ac06f105e 0x12d46fe406f80de 0xd9c1d482b70e5e) (w 0x1c8c33041eb8b86 0x106c0f58ccd0bf2 0x14c68c83a7077a 0xd9c417803500de)) (q (w 0x1ec428040358b86 0x99c344806506c6 0x28042438c9f1a0e 0x170c1b38035000e) (w 0x11fc80180d8800f 0x1c24584930d12 0xf52003c5c306ce 0x341b1806519a2))) (q (q (w 0x2d54344847d12f2 0x170c1b3848b134a 0x112c03c4035800e 0x11fc1ea8979001a) (w 0xe42037c5c306ce 0x327a03cc3d50896 0x13a403c806f1106 0x170c003803509f6)) (q (w 0x6f42d7406f86ce 0x1c01a84e900de 0x32003c5c306ce 0x2ec344807906d6) (w 0x170c299892b193e 0xd61b3800713ee 0xd9c00389f70019 0x1e422b876e80df)))) (q (q (q (w 0xdac344889a80f3 0xd9c03c806e8177 0x1be2e180070176 0x362401a84271039) (w 0x343b78465099a 0x122c4fb85c30176 0x1bc23e8367000e 0xd609f87b4800f)) (q (w 0x1a3a037c1210fad 0xe5c1e1407984be 0x6f600187d68177 0x377a0f5c67d1721) (w 0x1c7c5f64267899a 0xdae3fb87c086c7 0x218a1c8c3210e09 0x18c40043bd9b9e))) (q (q (w 0x5b46c1829a80c7 0x11f6426890c8897 0x3202fc50d00bd 0x121e6b2897b019e) (w 0x185c1c189cb0939 0x185446044a78a16 0x143408644b58a1a 0x130638e8c92821b)) (q (w 0x2faa2d7c5151609 0x50c80645c389f6 0x2eba302c4fd05f6 0x1a441604657899a) (w 0xf601e818a8583 0x3a8a32ec77d0715 0x3d630a80f51ba6 0x198628d85230799))))) (q (q (q (q (w 0x80658d82011d45 0x12da347c0531bad 0x1c8e351848301d6 0x1df619e80391115) (w 0x1ba232ec7630cb9 0x1ec6358866d1866 0x1ea22bac1e70ae9 0x4843ea8d170bc2)) (q (w 0x3872090c7d9005a 0x1fb63e887a98626 0x14c15b87c3138e 0x1cb43e580030faa) (w 0x48601681210752 0x1bf215bc9d1095d 0x232c4688d910676 0xada3fbc4ef0e5a))) (q (q (w 0x2bfc2a9848d0822 0x1f2c2948e4d08f6 0x13bc3fb87d50006 0x7c215bc1210e5a) (w 0x1a0c34286c1126a 0x2142fc8d0d1ed6 0xadc09087cb09de 0x1c443ce8c7e83e3)) (q (w 0x386c1de872d0632 0x13bc27181f10b36 0x165c40541f18f96 0x33ac2ff8d990cce) (w 0x8ec1ea8a0113a2 0x386c3ed8a8105f6 0x3c8c726847b0686 0x7c415b81210e5a)))) (q (q (q (w 0x176c3168a8683e3 0x157419f8d990cce 0x1cb42ff86eb08b6 0x1cb404844f389e6) (w 0x199c10e89be8123 0x3f345fa81d900e2 0xcfc5008e3d09e6 0x2ddc17482fb0676)) (q (w 0x24454087db19d2 0x392c726847b0686 0x13bc00184e30f96 0x48439681f10d4a) (w 0x28ec1f74091856e 0x2a043ed80c507aa 0xadc3968e4b08f6 0x85a0f8c0030f96))) (q (q (w 0x85e39684ef07de 0x232c19d8ce90985 0xf4410b87d50e5a 0x7c404882b70242) (w 0x85e0f887d48123 0x39c3e48873100d 0xf5410b811f0a06 0xadc09087cb0122)) (q (w 0x33a446887ea8123 0x1cb40f880910fb6 0x1f2a048c2b70242 0x24415988cb08c6) (w 0x21437e83bc823f 0x48408f87cb0006 0x2160488ecf1212 0xfbc4ea8b3f0019)))))) (q (q (q (q (q (w 0x1a140428e4b1c9a 0x1cb427788e50cf6 0x1092042c0911d9e 0x1df474c411f8c26) (w 0x7c6184888c8243 0x85e1888f790679 0x370a10ec1070251 0x1022159c789088e)) (q (w 0xade200861f0a3a 0x1f845da8b8d0799 0xba63b2876715b6 0x1a146bf8dc10f91) (w 0x2a1c70d86e90fa6 0x1f3428a813d1762 0xce4093433f842a 0x13f4275840f020e))) (q (q (w 0x1f6418b833f0f82 0x181c18d8a87063a 0xd449e43439daa 0x1f243e9812b00fa) (w 0x326c6bf8e1b0672 0xd0c3e0847f09fa 0x145418d8a87067e 0xc743ec82150f9a)) (q (w 0x1fc219fced50c0e 0x4140948d010bba 0x41c34187cb11ba 0x32841778003001a) (w 0x13ac06984fd019a 0x1c9c19c872b0faa 0xc6c54383170666 0xcfc76a860702da)))) (q (q (q (w 0x41e76a86071936 0x27440018ca70f95 0x1614377802b0faa 0x1b0427c848907aa) (w 0x1bac33d86830d0a 0x2742177c6070dca 0x2f1465384ad0c4e 0xd9c6808fe31fe2)) (q (w 0x1f24351847b199e 0x1f4c0018dc10f96 0xbbc393872b0faa 0x5b419f81070f82) (w 0x2a1c18e87d91daa 0x41e10a87cd0636 0x104c1b48de50781 0x2f1465384ad109a))) (q (q (w 0x3fc43e08dc10f92 0x1f4c27e84f909ce 0xc3e5847b0d46 0x363c50387d085df) (w 0x122c63d800d1d0e 0x1ec219cc47b1726 0x1bd42a184df06ae 0x10fc6e08905101e)) (q (w 0x1f2c17783390f92 0x1f4c28a86cd0006 0x1c9c39587d505df 0xc6c54383070666) (w 0xc743ec82150f9a 0xbba199c1070f9e 0x145437787d505f2 0x3fe43e782150f9a))))) (q (q (q (q (w 0xbbe10a87cd0fb2 0x1ac43368d610dc9 0x360c45c81530dea 0x1f3428a828105de) (w 0xccc3e787d9042a 0xc741838a87020e 0x1f2a083ced50636 0x21a42818521125e)) (q (w 0x1f641838293052a 0xa4e08387d7063a 0xa563518b73125d 0x1f5c18e8a1f0fb1) (w 0x24b424942ef820e 0x2aac6a3802305ba 0x1acc18b88cf1226 0x1f5c18e87d90526))) (q (q (w 0x2b1c33342f9820e 0x1384245431b8aa6 0x113c1d983d506aa 0x221418d842708b6) (w 0x184c3e98bbf1b36 0xbe43e18a911432 0x32f457f83750f82 0xa6400682ef0a06)) (q (w 0x1f2414a80eb01da 0xc1c351847b005a 0xc743ec87cf062e 0x1f2a14ac1070fae) (w 0x1f641838295147e 0xa5608387d7063a 0xa5414cc9a70f99 0x1f5c18e87d9060e)))) (q (q (q (w 0x28fc3ec4295820e 0x29943e942ef8fae 0x1f444d387cd0e6a 0x1f5c3e78295060e) (w 0xbe618e87d9020e 0x74775860b03f9 0x363c16781631a8e 0x1f0200ec47b0332)) (q (w 0x286426681fb12ca 0x743e18a4f1cca 0x1cd43e98cff0bc6 0x1f5c3e789a70f9a) (w 0xbbc3e582f908f6 0xa4c14a832d066e 0xc743ec8ed5060e 0x269c3ec401d820e))) (q (q (w 0x24bc0bb8c0c8527 0x14843e5847b13c6 0x1a843ec88690a06 0x32f20bbc2930f9a) (w 0x113c351847b0f7e 0x140c29086670f96 0x1c54888690c26 0x1f6439a8bbf0bfa)) (q (w 0xa4c43c87d28527 0x1f5c00e81770fa2 0xc1c18b8ed5020e 0x1f5a00ec31d0fb2) (w 0xc1c00e87d90532 0x24ba00ec107063a 0x266436b4107909a 0xa4e4bb87c282ef))))))) (q (q (q (q (q (w 0xa5636484291c6d 0x1f4c3da8a771c69 0x168431e8c8e8533 0xbe6745876485df) (w 0xc5e2d18f630b4d 0xc6e04282151029 0x1f0a196cba30781 0xbcc13f41cb8396)) (q (w 0x5b60b6847c8667 0xd4a0b4c1690f85 0x9ea11dc7350476 0x11ac1e0433784be) (w 0x1c3219cc4a91a36 0x1a1c13c433f980e 0x764524834a8687 0x364c24843b38632))) (q (q (w 0x3e1c3e143bd899a 0x1b6c76088fe87a3 0x10046d943ef89b2 0x2a1463544098a3a) (w 0x2ac4371440f8e36 0x111e28e8f10884b 0x270a0bbc1771241 0x71c3e1437186e2)) (q (w 0x118e48c87c2838f 0x10ac1ec84991be9 0x131c312877512d6 0x5440a98d4f0e72) (w 0x11cc23a82511602 0x2c8c1da43d985aa 0x1d9402c80191156 0xf644698b330e9a)))) (q (q (q (w 0x11d423982e305aa 0x94443e8b010cde 0x19e435a878685c7 0x37443c58377086a) (w 0x640c183b50772 0x3c2a1dac05916da 0x1ad43678787086a 0x3a2415343b98d66)) (q (w 0x19e43c585e3136a 0x128452d84050772 0xed439f87a714fe 0x1d843b287670f5a) (w 0x234c599894f1d02 0xa9e128887d1602 0x108c53d84110cd1 0x16b438f8ee50c52))) (q (q (w 0x20443418d66876b 0x348a1dcc3d50a62 0x19d472743d981ce 0x10167c981d104de) (w 0x11ec66786111789 0x90c0fe446b872a 0x54c7f5891e88ff 0x10fc2f18c188933)) (q (w 0x12a62f48c188943 0x48a1d5c0170755 0x75417e807d1846 0x17bc4b98b468247) (w 0xbf61bb840883ab 0x217c4288b0710b1 0xc40a440990ca 0x131e3518d028987))))) (q (q (q (q (w 0x36226fc4fd1d95 0x123e247848b09fa 0x3892271c5d10f85 0x34c1f644eb80a6) (w 0x13ce34d886e87db 0x15ba2cbc45f0e91 0xc7c1b1456f863e 0x166e0168ab486c7)) (q (w 0x283222ec00708b9 0x1afc6f145d18286 0x17f612d8a028bb7 0xe422ffc4830f29) (w 0x18843c843918d3a 0x182e0298a388c0f 0x80205bc0b9016d 0x1a6418b40b9840a))) (q (q (w 0x8161c182b68403 0x192a15bc1511a9d 0xb457343178bd2 0xf2e1e584208c23) (w 0xd0a0fdc1fb0559 0xb1e3438579058e 0x1f0a210c5cf0f85 0x8fc3e1423d847a)) (q (w 0x58e0b187c2847f 0x1f0a0b0c1610f85 0x91c3e14235846a 0x92612487c2848f) (w 0x1f0a2e4c5c90f85 0x17143e145cf8ba6 0x16ce2d987c28b8b 0x1f0a2e5c5cb0f85)))) (q (q (q (w 0x16fc3e145b98b72 0xac615887c28b7f 0x1f0a11bc2370f85 0x19c3e1406d80da) (w 0x18603087c280cf 0x1f0a032c0650f85 0xaa43e1416782ce 0x7060e087c28553)) (q (w 0x1f0a0c8c1910f85 0x6543e141938326 0x66e0cd87c2832b 0x1f0a0ccc1990f85) (w 0x5ac3e1416582ca 0x1ae03587c282d7 0x1f0a0dfc1bf0f85 0x7143e14197832e))) (w 0x70e0e187c2838b 0xe4c1c90f85 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979533911),(2,31133049948873632766033936),(3,16175112393),(4,12215050373),(14,1564855),(18,9372085500763611988040),(20,17046364215),(22,15101255881),(24,70126220505419381507285014),(25,391858250309730311),(26,9664471073),(29,2576175535504770962805170025103432),(30,21460573363691889757585447),(36,6494006103054195196039),(39,936859236566360199),(41,2040039),(46,270246217769000979),(47,55617339782623201728405591),(48,79723788034088),(49,932355636938809479),(50,110510113611816),(51,79723788017704),(52,100612830724148),(53,110510113595432),(54,110510650499112),(55,14362312825),(58,32643210955081356404826129),(59,123707339964488),(60,9224480046622016954420),(65,563000534513197076),(66,16980385847),(67,8523224525002509697087),(69,4058707078566841466897),(71,11953954086055577944073),(72,139103320858677),(73,314474553005990655443782287404),(78,463909248687333417),(85,314474553005990649944881946668),(87,314474553079705560948094083081),(90,572008833883758630),(91,9076816018191837995155),(92,69825900978223),(93,70126220870269782511911047),(94,666601471911698492),(95,127008962437172),(96,100067571884085),(97,968374535534575763),(103,10000425012),(104,86321663090740),(106,8117351106738832638004),(107,10000310324),(108,702643465285042229),(116,423386198628032519),(121,14362787991),(122,572019281995890735),(124,4501284810151336230941),(127,631415919036265033522105000068),(128,2535581005434108679326955175477277),(129,8855513638850856026253),(130,8523364137141049639047),(131,1108007568553730180),(133,16712081480),(134,4686035998007800266781),(137,74962256284648831390654481),(141,1080917243191697440),(142,1139548160517578940),(143,8191291231262276173935),(144,2068959301668795535373010177687591),(145,52291945363584463420923956),(146,66498963579883003948712076),(152,88859848194340627136561192),(154,53332488618047),(155,4058747614811174461495),(174,9408965512754617893025),(176,95118829191208),(177,95118829854760),(178,125905692565544),(179,90718635196456),(180,125905154768936),(181,125905155432488),(182,1031442524449833012),(184,125905155432500),(185,774711505958502453),(187,7748195527985669267509),(188,1026915284114505781),(197,17531416839961858464342022),(200,100617059360808),(201,96218475716648),(202,127005338427432),(203,100616522227752),(204,127005875298344),(205,127004801294376),(206,9445881510652964200638),(212,1035927981531652233),(222,8322490455),(223,101715899654184),(224,128105520898088),(225,6789194543930004275240),(226,8560118009300832780328),(227,8560118003803140194344),(228,8560118009300832550952),(229,8560118009300698333224),(232,4575067281746162974748),(234,563017030543646797),(235,74357498236005668173193351),(238,4685981958111478079561),(240,4686035973815725793318),(242,572025875709927444),(244,1044961022799651021),(245,1148548762098712766),(246,77078097879504492963487901),(247,1153051809486839968),(248,47832715681845),(253,563009333827641385),(256,631419546256495281921452195974),(257,56628540219439),(258,572025879065714767),(259,56629546967087),(260,30239925592079),(262,6383294111765480226956),(263,61026586763311),(264,33247747683392912806502438),(265,77078282337941882249027756),(266,16980385975),(267,572024226576769071),(269,37782510950153772788137988),(270,544759510679549847462585974924),(271,16711024712),(272,16040190086),(273,1153061709319823575),(280,91880170278820815613206537),(282,11879702568),(283,132503030849576),(285,8892344056810604716192),(286,11879686184),(287,132503030833192),(290,72845455256526777952116878),(291,11879456808),(292,16174686248),(294,15089675365617135403014),(301,12282388532),(302,12550823988),(303,12013690932),(306,671091873506828329),(307,124807724302429),(314,68725987008541),(315,846777896962129972),(316,846777896961998900),(317,828760198978109492),(318,846774597487591476),(319,846777896022474804),(326,8892375605649576943782),(327,314474552969038610054706028588),(328,33854018585810625662386222),(329,1031427681042202664),(330,309514329076704617347842146336),(331,8560329705974398378119),(332,1080943082788888617),(333,855785096552431766),(337,9076653869361651695668),(338,563012082606710825),(339,170159960753236441971460861319158127951900),(340,101717106917416),(341,136901614297140),(342,563005482785480745),(344,136901614297128),(345,2271877492634384599543997157392400),(346,16711622708),(347,215419098289421144135301373970),(348,1116994424628641845),(350,33539064520726),(351,571990141984759834),(352,1148557009912316124),(353,9445818460806594502829),(354,139650191777845),(355,1130504673217904692),(356,8560320688878599569460),(357,136904768676024),(358,103365100068916),(359,8523364151434700537988),(368,2250764014361342476316),(369,2535581001202536363862966873169948),(370,1108003719927685143),(371,69825498521617),(372,314466089123098113413566693405),(373,53332421566486),(374,4685981958111276490793),(375,5152326320672602235073673263988937),(376,12684992564),(377,12684861492),(378,563009331076177940),(380,14905532220887924064300),(382,66496380887076300628025417),(383,17114832948),(384,139100570230836),(385,224851335888900),(386,563009333559205917),(395,97927603583770076715204657),(396,17114325164),(397,139103322161238),(400,140200551833772),(401,8707908163813708087502),(402,139650796011693),(404,855785096552194183),(405,88517196308560),(406,8892312538760978399368),(407,85770296074293),(409,828752501926953012),(410,1153061708313092311),(411,828752501322965044),(412,42207857199140498512896783217989910664),(414,34088551882790),(415,5172633493308243056726681073467526),(416,120958628175924),(417,1130506872912248884),(419,508960089374457885),(422,2029380564179484909574),(428,572025877320769606),(433,1148555360443703471),(434,572025879400980509),(437,702630267856527380),(440,125908510998661),(447,139102650605702),(450,140202833797270),(453,98531217821736868141146180),(455,1134976932669857884),(456,9445881521099196784812),(462,76775276074692850508800041),(466,631418941572152480431663628422),(469,166648580919173126),(470,1148541614467227795),(471,67103315588519802555580471),(473,633902378359595159087924838572),(474,9408924972111030304968),(476,77077913376038259665854668),(478,63474066329025932306391076),(483,12282208308),(485,314474553042879636692636508204),(486,224306412503116),(488,1121531562514907176),(492,51682885427238),(493,17114800311),(494,563017030140936269),(496,9445881507353758130336),(498,4169419074803425943564),(500,9298167940976811319452),(502,119860593139845),(503,37783101264014816705888285),(505,564567156582745544206926979124),(508,572025878931587117),(510,77380661294669605875671081),(511,37782510923150869070675997),(512,69827377635407),(513,8560320695475333529748),(514,307039657370483592472742297620),(515,16711622696),(516,76776087785532471915823172),(518,563017030140911676),(519,9408960995957629452448),(523,7637744768020833730696),(524,1085494519158989007),(526,109413085077638),(528,136905372803112),(529,77077913371533560258347208),(530,77380587633869427754893522),(532,53331616145440),(537,563003284903239712),(539,4612140924325849178129),(541,563003284902903825),(545,2287643987311497232388),(546,62128917282833),(547,2576101255475267383199723627593772),(548,30239925542919),(549,1031424931123085364),(552,123709689569425),(554,77380587633869974691758132),(558,9298280545261885071561),(561,8892235968219316289576),(565,1139532765945471175),(566,1080987069898621072),(567,139653010940118),(572,1787978535861379090),(574,968378385771298868),(575,8892393596405767504012),(576,1148550411030290484),(578,9076816019291618295955),(579,1031442525657808948),(583,9334998364980719419445),(587,69827377741871),(588,727939574434689301094127222825),(592,38388006967746293205311561),(594,9445881510652964102334),(595,508963389251969103),(596,4686036006804967260237),(597,490921499461754888),(599,122060220711062),(601,2190750330704319398414422465003566),(602,4685981958111478079510),(604,74356870943110626052440199),(608,1148550411231813822),(609,1139528365683712054),(610,572009384579162156),(611,7932924208294592167999),(612,76776087835077566113988807),(616,29319882571365127322697757),(619,1787980734951661572),(622,77380587629359778128920628),(623,1153060605982384276),(625,132506789158952),(626,9445746396066401747101),(629,1121518367436030152),(633,1148544363515273416),(634,9224480046620204908676),(639,139104395829405),(642,9445881484810078265396),(651,9445818434416167616564),(665,10537312308),(666,1071984270166769830),(668,83017289097269),(669,16711753840),(671,8523251547150365376647),(672,572019281995948105),(674,3689754181594427990020),(680,1031425481684066356),(682,110016861775403971802210345),(689,140200014692404),(694,563017027187785773),(695,1148550408748597423),(697,454917440850173957),(698,55529901105197),(700,828760199582089268),(701,70126147159865127035174965),(702,569514685130579030131716055190),(709,140202833731759),(715,1085480220675416200),(716,860288146155643045),(717,9076834035889151336582),(718,9445881522746920943823),(719,1085495067304075400),(720,8560329705974398599375),(722,572019280922140745),(724,1108003719121903763),(725,38388006873148707509223452),(727,8523620411),(729,128108608659496),(730,436900847076114449),(732,132506789404712),(733,571987392802971689),(734,314474553079777633937912414280),(735,128108608430120),(737,7564011834922329342097),(738,132506789388328),(740,136904835899432),(741,128108474212392),(742,90719708962869),(743,136904835670056),(744,1153022671958810769),(749,1148557008570138839),(755,572019281995980887),(758,980486898678163469707078221865),(762,64683287305559536889937973),(766,1107986125191168052),(767,69521425950597087592112275),(768,20771479574223626224264158461368246276),(770,139098758193285),(771,572013784303329327),(772,391853303446970375),(773,594283158466672309414565298359),(776,1139547610225058007),(785,69826371108911),(786,4169324478868675223593),(789,1153060608935755995),(797,30528181174660752589791238),(798,76775645059170552631640265),(800,97927603583770077184991302),(803,572019281996030007),(810,1031445275578392782),(811,121504558489629),(812,9445881522747860533463),(813,85768417280087),(814,252566972018359216770139103300),(815,140200551047221),(816,224308895670348),(818,56630687752199),(832,802219301301116237100924076036),(839,1121520016971981000),(841,1130473333042503774),(862,17531453724441157293981700),(869,77078097798420454123036742),(876,1130472232456724509),(878,633901773896658347769370083529),(879,103907540246564),(880,309513120224685469469543284740),(887,16980582583),(892,100064081977441),(893,42540468488705584999568901700238418012),(894,1139547610292166844),(895,1139541013222342862),(896,572013781216305199),(900,1153061708313116862),(901,454889953395261445),(904,140204713058509),(905,1062977070777532515),(913,999917328065290387),(924,213856219611140),(925,83019436843078),(926,213858904293420),(927,218254266122244),(928,1135037413527888044),(929,222652312633348),(930,1044961019980455988),(931,77077544414123640489361580),(933,631423777755140872551546732710),(934,126112335646474244),(935,3252501),(936,3252517),(937,508967237542551600),(939,3252519),(941,3350823),(942,216057927548972),(943,213861052039244),(944,217707194990636),(945,216060075294796),(946,222105241501740),(947,224854020571180),(950,508963389520404559),(951,1044949476249731207),(952,56630687965263),(953,8523251547150365327510),(955,3252549),(956,3318085),(958,34088551882759),(959,3252551),(960,3318087),(961,119688342051743856322674717),(962,2576175541549990383711921367515199),(963,222657145061452),(964,217709342736460),(965,224307217989731),(966,139104395944136),(967,486444288650321940),(969,8449491560009442959410),(971,38388006967742444511789119),(972,486444289657053225),(973,454900949786730537),(974,140202833862860),(977,33853944789819433645621292),(980,572013781216305193),(981,2555860939762476901350322098241609),(983,11953940563712092479558),(984,9335043396577402855492),(985,436899746758975541),(987,85771571437601),(988,247617327813474940895273492550),(989,4575283473772683313180),(990,140204711878689),(994,508963388110790697),(1006,77380144848943670346965168),(1008,436891499951816733),(1012,846777896961876020),(1014,1035897736974999593),(1017,139103322169545),(1018,16845930644),(1020,9445818460256972906672),(1021,8560226109437932355718),(1022,4501446956782230888501),(1023,12415565864),(1025,120960709066773),(1026,1153045214564769952),(1027,139095066730549),(1028,138003139313814),(1030,9408924972110761762992),(1031,572019281593229374),(1032,9408884439714182652111),(1042,123709487816756),(1062,118209782145156),(1069,309519165776192822588979085341),(1075,463922444504809545),(1076,69827377741886),(1077,69827377741879),(1078,1148550411634647175),(1080,463909248217432086),(1081,463922444504735766),(1082,69827377766455),(1083,1071984270166614182),(1084,572025879736934462),(1085,563017029201076269),(1086,562979093835259945),(1087,69825297047574),(1088,13758783636),(1089,86321663099012),(1090,109960826789897),(1091,140754468184116),(1092,9445872513350320750740),(1093,34088551882774),(1094,47832917008437),(1095,1153061709319864540),(1097,1139547611030364308),(1098,69827377725500),(1099,1022420481855488052),(1100,115462211084421),(1102,1153061706769506511),(1103,250081419315593285390900969476),(1104,141303955292256),(1105,60480052568134),(1106,15053106167432971141196),(1107,141303955308668),(1108,633902377325933420680353144854),(1110,1135011021691519029),(1111,140204713124072),(1112,141295700902008),(1113,314474552489441285133971152949),(1114,128101158518856),(1115,12416639016),(1116,12415582248),(1117,8338387735762541396008),(1118,1040449725517078678),(1119,12416122920),(1121,571983915489803971482922762327),(1122,139102315061300),(1123,123709152665801),(1124,633901773785977887723682725940),(1125,139104932864184),(1126,1112492474402766900),(1128,1139536065151434937),(1129,30240126828564),(1130,9445872508951536042172),(1131,3320765255823988736044),(1133,140754200223928),(1135,103366442246196),(1136,10000318516),(1137,968384434159108228),(1138,1153060609606778932),(1139,14765711508),(1140,9408695262688423854230),(1141,9076653869361651695763),(1142,1107989974219931700),(1143,4612240023311276949550),(1144,77380587498733948458238097),(1145,139102315061396),(1146,14832746653),(1147,1044947826982305928),(1148,1139543212245459132),(1149,1031445274437066899),(1150,112713432014995),(1152,125352715100269),(1153,1153060607592603709),(1154,69825498669118),(1155,17114800312),(1157,572019281996005438),(1159,119860861976724),(1160,76171182117838041390874820),(1162,279807093676060184251115978796),(1163,7932928714642998607924),(1165,563003286044147789),(1166,563017030140600349),(1167,454892702644117542),(1168,32989040254996),(1169,562980193548083220),(1170,1121518367435563140),(1171,136903627776207),(1172,115461875015701),(1173,112713432014996),(1175,135254830145686),(1176,454896551270432809),(1177,1044961022799585444),(1178,125908712800453),(1179,9076816018191838306482),(1180,9445746380121402884253),(1181,76171182117838041390874757),(1182,508960090515644448),(1183,139104933036264),(1184,4612140932571314167849),(1185,572010484829143110),(1186,990910128676118580),(1187,105007051849766),(1188,53332153090118),(1189,563012082606932016),(1190,508960089106333764),(1191,32989040255012),(1192,178676679950412),(1193,563012082606768164),(1194,103366375276596),(1195,1148550408479965236),(1196,137997232881726),(1197,9076626847213527859350),(1198,572013781216280623),(1199,1085491217603944605),(1200,8855464076159572877366),(1201,9445818464106941382829),(1203,140204578291884),(1204,508960089106333704),(1205,30240126844950),(1206,16712081591),(1207,633901471333153050184327233708),(1209,68727664648261),(1210,1040442018398281765),(1213,118210989957172),(1214,495452588020785190),(1215,120960373014580),(1216,6936804524215376068660),(1217,563012082607030332),(1218,9408947493954839863391),(1219,140202699579596),(1220,8560320698774472466596),(1221,1040455223679312073),(1222,1112492474402897972),(1223,633902378211985178800606863526),(1224,77380587552798587014054061),(1225,69825297104947),(1226,38387453335714109019439118),(1229,1044961022799282309),(1230,391851654649405462),(1231,563000534983155732),(1232,572010485164728400),(1233,572025878662783005),(1235,69827377766462),(1236,77380661150554418940813350),(1237,8117513256110117003314),(1238,55616048501530842670792756),(1239,4868332964281059952614886513688712),(1240,16979828883),(1241,1139543212379906212),(1242,563017031214735452),(1243,563017031214342189),(1244,51682885550135),(1245,12415582260),(1246,1148550411029233716),(1248,8560226109437798293637),(1249,14430011540),(1250,51132458672198),(1252,9445818464106941358256),(1254,495452589698629654),(1255,139103723774005),(1256,702644564997996597),(1257,572024230469492830),(1258,14765154356),(1259,72846599224890719823233164),(1260,1080994216388567092),(1261,14362534021),(1262,66497856833787026402869393),(1263,77077544414117043620905126),(1264,9408924972660920287408),(1265,1040455223410835663),(1266,454893802491289620),(1267,118210789040275),(1268,135254360244374),(1269,1148555359034204343),(1270,12685000861),(1271,60480052568102),(1272,1121531562515046584),(1273,1139543209225363508),(1274,9445746376822331130013),(1275,13154541620),(1276,68916520251350518485516341),(1277,140200014569524),(1278,38387490413869084560539692),(1279,28715308972093318854197292),(1280,85771907293237),(1282,495452588557656105),(1284,69827377684535),(1285,1139528916379344948),(1287,67627347927110),(1288,1153045213423935648),(1289,68725651234869),(1290,69827377872990),(1291,9445818456958974943392),(1292,572025879736918045),(1293,9076870067985174544455),(1294,495452588758982663),(1297,13154099221),(1298,1085494519158644788),(1299,120960373202996),(1300,55617339782617703767531593),(1301,8449153783441192722449),(1302,4990062091780815136696132941717512),(1303,3800452665382795665449),(1304,270245117720600596),(1305,9445579743636588069009),(1306,1153060608667295932),(1307,1148519072331612326),(1310,88859811120687052333850660),(1311,69827377684542),(1312,9076843046387410083975),(1313,572025879736934494),(1314,572025879736991852),(1315,572025879736934455),(1317,77380144857962415681773744),(1319,69827377856604),(1320,3732416503301393357200823033716806),(1321,77378041577761572802183188),(1322,8523224525002509566087),(1323,9408947487359112798260),(1324,423386199030833174),(1325,463918595878494230),(1326,495452589698654246),(1327,4685981958111478079526),(1328,4612194980714175078429),(1329,4612194981816908029997),(1331,34156213048129349400985616),(1332,69826370822199),(1333,74355727132368819156926515),(1334,508966136420106257),(1335,66497856797758229383905413),(1337,463926292795432998),(1338,76472675504764283819761758),(1339,131951059410985),(1341,140203907670193),(1343,51682885427219),(1347,16980091054),(1349,1148550411634614491),(1351,68726725288027),(1352,69827377872958),(1353,1148553161084747948),(1356,140754200363223),(1357,68725987065885),(1358,69824827285557),(1359,9408668240540568223894),(1361,130300651741244),(1363,222657480679500),(1366,9445818456959444811983),(1367,1148550411231920335),(1371,77078097640791172657283238),(1372,4612194980714644938793),(1374,563009333827960868),(1375,508960089106317320),(1376,508960090381459488),(1378,31131979875570177766735876),(1381,74357719596936201484238889),(1382,122604070346807),(1383,1837530776884428881),(1386,53332488708128),(1387,53332421115933),(1388,633898146455017629239802724478),(1389,572010485097168925),(1390,633902378470248625024578281678),(1392,122060220710935),(1393,123709890969806),(1394,123709152592029),(1396,463924642386993193),(1397,69826371133495),(1401,508966138030661649),(1402,140202162643145),(1403,139103053660364),(1404,139102315454665),(1406,572019281996062790),(1408,391843407506776071),(1409,140204712902839),(1410,8523595835),(1411,563012082741321796),(1412,572025879736918076),(1413,5111781310923520660451726948958368),(1414,15053106181727964635217),(1415,14765670421),(1416,563003834994483255),(1418,68725651234845),(1419,9408965508355497582782),(1420,508963389318750249),(1421,69827176046639),(1422,563012082606710829),(1423,37480832969667857997201452),(1426,4132331908230449299472),(1427,486444287844851717),(1428,127008492937417),(1430,1148550411634614473),(1433,247725470450524196),(1434,68725651152941),(1436,56631627227183),(1437,59380540940324),(1438,4169401060405856100425),(1441,572025875844210733),(1445,67625804152854),(1446,55531578957860),(1448,1148541614467727495),(1451,1148550411634589886),(1452,1071983720276877513),(1453,56631627014151),(1454,120960709066900),(1455,76171182117838041390915780),(1456,140754468692125),(1457,68726255132717),(1459,436896997912944648),(1463,127008023060630),(1468,118203875909655),(1469,26391030702085),(1472,9298167939327006572692),(1473,1148557009375445207),(1474,33853944789827131569438764),(1475,33854018585804027250196524),(1476,8892375605650314944687),(1477,9445818437715709108369),(1478,436900846203641888),(1481,968389382095954055),(1482,16711950519),(1486,1148550411634450633),(1487,77380587498711402630520873),(1488,8560329699926614810760),(1490,1026936177184374916),(1491,12685000756),(1494,74357129229057802105970834),(1495,69825498677277),(1497,563003286043754525),(1498,1824027674583752780),(1501,906210194089666827543604756526),(1502,122602056712224),(1503,16174760113),(1505,9445818436615929045137),(1506,981902929958609095),(1508,486444291670548557),(1511,68726725247067),(1515,136905372770487),(1517,7674750867053080666247),(1518,122060220588179),(1520,633901773896041289189075361833),(1521,69827377619015),(1522,62128917241873),(1523,53332488618013),(1524,77078319244940828349309135),(1527,572025878663061551),(1529,436892599463739424),(1535,53331683303456),(1536,140202431144134),(1537,5172623582532897679568312717508646),(1538,68725651431484),(1539,1076486768202145926),(1540,123709890871500),(1541,15101305038),(1542,123709152673988),(1543,122608969900183),(1546,105007051874326),(1547,8560329707622524969126),(1550,140204444491960),(1552,563012083211083824),(1555,9445872508951536099516),(1556,9445872513900143747292),(1559,121508719468666),(1562,70126220870269782511984775),(1563,139104933036216),(1564,508960090381090833),(1565,74357424376962982666748038),(1566,508963389319012425),(1567,131399223705680),(1569,571985729063081916551474102417),(1570,609138438975003851867372839078),(1571,9408924968812025708745),(1572,455617247499303311754627047497),(1574,563012082002665501),(1575,572025879736918108),(1581,8117513239073593114758),(1582,17114833053),(1583,136905372795095),(1585,139104932782264),(1586,463926290647785513),(1587,14765711556),(1594,118210789040263),(1595,9445818456959444656288),(1596,9224480049372071608498),(1597,14765670533),(1600,69826572460049),(1601,53332488675357),(1602,100065961238662),(1604,120959769223301),(1606,9445881521099398504670),(1610,463926291520200745),(1613,140754468831389),(1614,140754468946077),(1615,125908175888532),(1618,1062977070777835684),(1619,1108003719927685270),(1620,136904097587350),(1623,14094540948),(1625,1148554808607236246),(1630,135254830145734),(1631,1108007568553951367),(1633,4686022494356817854511),(1634,9335137996365948010660),(1635,77077913376038260135559344),(1636,77380144830927622167199917),(1638,1135030266232430748),(1639,139102650998985),(1642,114905475432540),(1643,138003609215111),(1644,9445746397715199426717),(1647,1153045214564819104),(1649,9335174022963003981981),(1650,1153054010859249824),(1651,572025879736934487),(1654,1135039063399170237),(1656,121502545084448),(1658,136901479596128),(1661,8228180212511533465736),(1662,609136020754357694537387278470),(1664,125908847091913),(1672,140204713124024),(1673,4132331908230315040784),(1678,1085491219885859022),(1679,30829748465705265861550086),(1680,936859236700397701),(1681,423386197419933718),(1682,1144046262788145329),(1683,8523251547150365376678),(1684,72241878047169870420320452),(1685,279807093639166693904405291014),(1686,2535603286540910613948541442342918),(1687,9408924955616275120230),(1689,136905708413157),(1690,950363987329343654),(1691,508967238280945737),(1692,88859848212345678522023942),(1694,4612235519709502054470),(1695,3800421132487614603286),(1696,887265758219247657),(1697,123709689569481),(1698,423386197889835030),(1700,563017029805056045),(1701,53332622778385),(1704,563000534513369133),(1705,131957436235919),(1707,572025878663061566),(1708,9076816020391130185906),(1709,563012082607030308),(1710,122601385639958),(1711,1040432681274720431),(1714,125908511432852),(1715,1148555360108077278),(1716,463909248217456662),(1717,463922444504588329),(1718,633902376145341804362129260566),(1719,9408961009155191931064),(1720,9261373532570748764310),(1721,631423777755100336306609701014),(1722,140204444410040),(1723,4686036006804967399511),(1724,572025879535558743),(1725,563003285104230429),(1726,631425591254555267487008948396),(1728,140204444664040),(1729,12416639028),(1732,125909182669001),(1733,1787970838340345860),(1734,138003474841748),(1735,968375087236694163),(1736,1153045214430617760),(1737,887277853652852772),(1738,571985728915503451014106456151),(1742,139103322169492),(1743,3320765255824928448516),(1744,454892702778236933),(1745,77077913376036608451936413),(1746,463901001544704022),(1747,454892702778335252),(1748,3800484190580187258921),(1749,136904097587398),(1750,33539064520742),(1751,495452590436966473),(1754,132506252288157),(1756,47832447107091),(1757,572025878662610973),(1758,463918595744276548),(1759,563003284634443793),(1760,572019281593180189),(1763,3984951635166512840726),(1764,9408884439712303276198),(1766,1144031959606591520),(1767,8523538487),(1768,563012082606833700),(1769,62127776063527),(1773,1459208065542299657),(1775,124809335308436),(1776,53332622811168),(1778,118210654445701),(1780,30829305680793252013326340),(1781,76473118411319672397496521),(1782,1144037465621504206),(1783,628947897160025248592247275670),(1784,1148557008570081487),(1787,495452587550883862),(1788,833231908539637780),(1793,572024230469533775),(1794,74357498236005668642668679),(1795,109408789782626),(1796,4686022487208381456452),(1797,1148550411030552748),(1799,9076870067985173766183),(1800,9076870068535266394151),(1801,1076477972109123721),(1802,7674750865950549016711),(1803,1148550411634647206),(1804,9076870068535266394247),(1805,139104395952302),(1806,463904850171043881),(1807,463901001410486280),(1808,1121522215726686392),(1809,1085498367919530129),(1811,37783101318059662709833774),(1812,463901001746030614),(1813,1148555360645005502),(1815,896286152419237989),(1816,3800484172986658979881),(1817,572025879736934497),(1820,9445881521099197178046),(1821,70126220757660545743331415),(1824,14430011413),(1826,76775202269755489650253956),(1832,727939572700690847966047551493),(1833,4685936917166730846270),(1835,463922444504735799),(1837,8560329705973458854023),(1838,1035941177416278183),(1839,34156250045217882449068076),(1840,486445391383273513),(1841,4612194981816908029993),(1842,69827377856572),(1843,30829600855720029130375172),(1845,1139543212245614749),(1846,1031445275376517253),(1847,136904097628375),(1848,495452590168531017),(1849,2250741493063529701382),(1850,454917443333464069),(1851,119989614280447733327347718),(1853,4058747614811375722537),(1854,1062975421309026341),(1856,68723436593188),(1857,572024229798355023),(1858,572013783632502857),(1859,1040449724913066167),(1861,68726724976693),(1863,77077802650515278864507046),(1865,38085258954455229361668140),(1866,62129789599789),(1867,454916893846347846),(1868,30829748429675369062522886),(1869,563017031214809165),(1870,2535603291982257528956823393386540),(1875,5172623587974540044265836049186988),(1876,53332622835741),(1877,309514329703916443748513726508),(1878,140202833830071),(1879,56631426015279),(1880,508950742452011053),(1881,508960090515800137),(1882,1031445274436993171),(1885,563017030409093165),(1886,1076482913400971337),(1887,563012081197359145),(1888,508960090381541455),(1889,76473265944723366846775390),(1890,68726724984891),(1892,1819484489450373164),(1895,16980090932),(1896,8456732724),(1897,3320765255824928448533),(1898,12819292332),(1899,9076626847213796294806),(1900,454896551404675113),(1901,62129655373895),(1904,9445881510652762874046),(1907,9408695262138332397718),(1908,1139514621787815964),(1910,1783487578738401321),(1912,68726725247027),(1913,238715522013962260),(1916,9445881521099398504638),(1917,1153061709118423223),(1918,391853304319385607),(1919,10537312390),(1920,1044961022799544357),(1921,1085497268072390852),(1922,10469777441),(1923,9445881518900173848699),(1925,906210194089666827543739220009),(1926,69827377356839),(1928,27203708975712865108738092),(1929,141304357847136),(1932,255046176790498861839869681708),(1933,851235858467405865),(1936,563000534983155748),(1937,139103322218702),(1943,140202632208508),(1948,4169401049959085973511),(1949,4612109407376003186714),(1953,81372182396980),(1954,9076820505846466666662),(1964,628947897750361596845895303334),(1968,105011884302423),(1970,74357830281905344559308966),(1975,7010609525906457469073),(1977,495452590436704303),(1978,508963389318815791),(1981,279805279438555332391464910852),(1982,62129655373872),(1984,14765416596),(1986,74356280539203979342659716),(1988,15053052124237509918810),(1990,77380144848956864352297136),(1993,4575067281746162917404),(1994,130306893562061),(1996,436889300593090577),(1997,9187527987482803634230),(2005,1819487788119474205),(2007,77380587498685011130130452),(2008,1153058410315161801),(2009,1080995317645164711),(2016,8781695141206782714022),(2018,936859236700815369),(2022,1026935627428962436),(2024,130299040931876),(2027,9408884439714383716527),(2029,77380144830928721678827695),(2031,1130507972356915350),(2032,16949563708181030193928527322701692967),(2033,16980336836),(2034,1067408640581115924),(2039,252558810735946541210676813830),(2040,16980353230),(2044,9445872477612366635041),(2052,32989308690452),(2053,125347882672165),(2054,8117414157133615865989),(2056,127008962584740),(2060,140204444524745),(2061,69822255308813959751720982),(2064,4989943235330579381096770515427401),(2065,77380144848951916751347888),(2070,77380144857966263972503728),(2075,463918594066391081),(2077,140754200477879),(2078,17181909175),(2079,122601385541654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743073 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69a0d2c1ab0349 0x6ac0ba41a78356 0x5ce0d5817282eb 0x17722e9c1ab0bbd) (w 0x6ac2ec45dd8356 0x175e0d585d68bb3 0xae2039c1ab00e5 0x2c10e41ab8356)) (q (w 0xae619c846e843b 0x3992089c6450225 0x2b5219cc2db0956 0x5a42c1446f899e) (w 0x160c0fa81728957 0x9240e445df8afe 0x169e0cc85a68c4f 0x330a2c1c5cd0b05))) (q (q (w 0x1a744c745cd8c42 0x2b410d8c048c5b 0x86e1078f72815b 0x192e790892904e5) (w 0x1b5426686711355 0x52c2c285e10db6 0x8640d2464b8c96 0x1b262e284aa834b)) (q (w 0x317a2d3c6a10b4d 0x22dc14d46cf8842 0x1b442b846e38332 0x9bc13986750dcb) (w 0x6dc5b18d128dd7 0x6444f6472d8376 0x1e4645b83508e93 0x19dc01947958492)))) (q (q (q (w 0x35ba019c26b0c76 0x1cbc46d463b8d22 0x6fc6c7800c8cef 0x22dc31341bf8042) (w 0x349c0b18ed48c4f 0xd2a3d3c8b7038e 0x14c3e847ad8ffe 0x8fc11b81d88f7f)) (q (w 0x66445b8a36846f 0x31dc34783d48f87 0x1f6e3978cdf142e 0x17ee2fd836d0b0d) (w 0x22dc1d0804d0ee5 0x19aa1d0c5a71daa 0x1dce12487350b8a 0x86010801f0805))) (q (q (w 0xfe051803f013d 0xfec0f9802702e5 0x14cc19940278b0a 0xfee00f80728667) (w 0x1f1c39080290f95 0x100e6ef85848053 0x68c0ec80fd0019 0x290c3eb40fd833e)) (q (w 0xb5469645858fa6 0x40578e508fd7 0xa6c06d901a815f 0x135c05788b70332) (w 0x1d5c3e387c90fa2 0x125c4db83070ec2 0x2a743598a3f1486 0x2be0de8521160a))))) (q (q (q (q (w 0x135c00080591ca1 0x5ac0e247f18eae 0x200615287ce8fef 0x21e45218e9b0f2d) (w 0x12ba3cbc6b30c2a 0x36c281866d1c0e 0xc4c445890b0de6 0x3b414d480b8c2a)) (q (w 0x329c2be4815832e 0x15f6351847b13d2 0x1fea40ec2150f8d 0x159431e841503ae) (w 0xe4c34f8b590b62 0x2e4c441849283af 0xc743c8463d88f6 0x98c6ac8bc48f23))) (q (q (w 0x12c400689e90ace 0xda41b0884d1d0e 0x1fee23d8b930d46 0x3fa417c8f51911) (w 0x2bd44178c0109d2 0x21162038d7481ff 0x2c5a111c7150445 0x2ba43098675128e)) (q (w 0x14d2429c183140a 0x2f242ec3970336 0x266a42fc921018a 0x218e2d9856502d6) (w 0x26d223ec31d08f9 0x340441f486f8d96 0x28041d14883899a 0x2742448c3cf195e)))) (q (q (q (w 0xad4483489b98f6 0xb2433e8b5e9157 0x19f61b385c713e2 0x23062468c2f04f1) (w 0x233e2e784070d59 0xabc4b685d90595 0x16c59242cb80a6 0x38c473081b703ce)) (q (w 0x23660c181531db2 0x5e40ec82610f4d 0x7240e3823d046a 0x320bcc5bf0332) (w 0x1ab23d3cf8518ea 0x23fe15888dd8b9e 0x30ea344c6890bbd 0x1144f4490788f6))) (q (q (w 0x24360118de49213 0x37ba484c0411211 0x270c63389250166 0x69a059c69508f6) (w 0x3ac6c7829f0432 0x16640e4421984c6 0x762150c29b0542 0xc84130829b0322)) (q (w 0x8fc0e54599953e 0x6642dc81c8847f 0x3084105891e9227 0x64469420b8452) (w 0xb8c15349198036 0x248416a82b6854f 0xb54804492591a6 0x3a0412683cc9253)))))) (q (q (q (q (q (w 0x1932126ce270bd2 0xd7a496cebf1d26 0x1e240008efd0eee 0x62f185e9049a) (w 0x305a126c69d156d 0x71a4a3c1990b66 0x108431d41c78542 0x18ee34b88fe8543)) (q (w 0x171c1b386890915 0x285475789fe8d13 0x15844fe86f31146 0x5642b846f38d66) (w 0x10443ee48a38be2 0x114c81184b68823 0x15459244118822 0x31c35e891f036e))) (q (q (w 0x2ccc16c82d3069a 0x368476c81531b4e 0x12c0d3405584a2 0x2efc121824d12b6) (w 0xc741a5856f0492 0x93649a8b5c834f 0xbc45d381910bf9 0x69e45b81a6869b)) (q (w 0x2052229c1610631 0x189a2b7c31d116e 0x17f603284e3032e 0x19a235ec50f07b1) (w 0x9da3eec62f113a 0x382c34382f102c2 0x1a6c317853102ba 0x18b244ec7ff12ae)))) (q (q (q (w 0x9fa316c6310322 0x114e3ff87ad08a6 0x11540c989090385 0x35c343825d001a) (w 0xb344c6827f04ee 0x11561248ecf0ffe 0x6562dc81951ec9 0x223a47fc4e31f19)) (q (w 0x176c7f8852f0dfe 0x60c4be45db9be2 0x223e2948aac8dff 0xc4c04e83af0dfd) (w 0x24266138cc4875f 0xbe4c8802f02e5 0x1a6c2958b5119f9 0x84e4b1821282e7))) (q (q (w 0x7624adc629198e 0xd3c3638637047a 0x14124b2c7070e12 0x5944c44505828e) (w 0x1b1c1ea863703b2 0x15943838ee10e12 0x162c163815c82cb 0x2d4420d88e1100a)) (q (w 0x1a6c23d8cbd02e6 0x106c0b9415d8a56 0x14ac23d8cbd0e12 0x12346578c08858f) (w 0x6741ea458b91c2 0x28044404805894a 0x1a1c13189eb01e2 0x6643e181ed0536))))) (q (q (q (q (w 0xc744028699116e 0x1c60c980709103 0x25b63e88e7b0f91 0x27844e4844f07a9) (w 0x18a454585b90492 0x116c7ca866692e3 0x1b1c1ea8bbf09da 0x2a2c77c84a50d0a)) (q (w 0x58476a445b8c52 0x9241a687ad12aa 0x155c2708d4292ef 0x155e508879d0ab6) (w 0xf522adce290fa1 0x1c1c4eb86c507ee 0x1a1438243f78e12 0x149c1ea88c70cfe))) (q (q (w 0x26a3cec4c10e12 0x194411280a10206 0x245a04dc6131aa6 0x286154819701da) (w 0x1752081c1df1d61 0x65e0e181c902d2 0x1a1466b8c070959 0xaa634d87070e12)) (q (w 0x21c22eac17b14b9 0x231e1c080e30312 0xc740d3862d13d9 0x1c7c45c87c70f82) (w 0x245e40e87d68c5b 0x2c5a0f6c8b703d9 0x8d43a989670c26 0xd261a48225047a)))) (q (q (q (w 0x2afc009801111a5 0x24a43b040119232 0x3740c3873f0e9a 0xc64445833d03b6) (w 0x1b4448a4013860e 0x2ffa48ac4cf09aa 0x58411f442d885a 0x24661238f6e847f)) (q (w 0x1b448c87490391 0x72a3a4c8b7048e 0x1ed24bcc24700da 0x24e23dbc7b71872) (w 0x24e60a28351046a 0x1e24169805d0e7d 0x10b41a38ad711ae 0x178c182405d827a))) (q (q (w 0x292c2328148868f 0x2e9c318896f0cd2 0xbcc767871f12ae 0xfac234446585e2) (w 0x1f4051841703fa 0x256c4088d1c8147 0x1c742958c8d0d06 0x10fc7bd41fd9516)) (q (w 0xcd41dc43eb8022 0x27aa1dcc6290e3e 0x32234c7c30d0e 0xee2318c06500d6) (w 0x1c7c31485b91392 0x29fc6f443b98492 0x143c1ec830f01d2 0x1340e34811911a))))))) (q (q (q (q (q (q (w 0x16cc60b8201008a 0x1360cc86990aca 0x1c1a0b2c5b302c9 0xc1c06d83751ae2) (w 0x1a6c70e8e2907fa 0x8061c08f38838f 0x12bc342837510a5 0x38a406d869b0962)) (q (w 0x15c1bd83b68703 0xc3c108437b8856 0x9440be820f0452 0x4d4099828a8423) (w 0x389c77843fd8a86 0x4cc6e9828704ae 0xff409a85090a26 0x29bc13e41338a86))) (q (q (w 0xc3c3b040d181a2 0xf5209ac4430612 0x24da1f0ccdf07c2 0x28ac48043fd84ba) (w 0xa52117c22f14da 0x135456045138866 0xeac0d7896a8d0b 0x1b445168921129e)) (q (w 0x10fc3a986530c26 0x235c76d8968835f 0x234c49486d10366 0x133c128887d1242) (w 0x1ddc34041b389aa 0x3744b581350362 0x15940d781b30e9a 0x1124008805d0ad2)))) (q (q (q (w 0x1354108825110fa 0x3b6a09ac43f0f66 0x253c1c487b30da2 0xadc171877f159e) (w 0x29fc24f87610ece 0x9d41758e291372 0x39c287821103e2 0x6be128887d1602)) (q (w 0x25ac1a781ad0dbd 0x89444680e7060e 0x9640538288835b 0x20342db82128367) (w 0x118438e86291df2 0xdd406d8d728427 0x1bfc04e828b0c26 0x69212cc69b0306))) (q (q (w 0x21f20d2ce1710da 0x79c36942b784a2 0x54c01942e38dae 0x32f465f833e8067) (w 0x47219fc47b0d36 0x3141f8892105a2 0x47627c8caf0916 0xcfc1c4c0db1829)) (q (w 0x1a6c08e89870962 0x12c208ec6bf08f6 0x11ec34d82a90712 0x184033800c867f) (w 0x261c23584ac8713 0x11ae23d869b199e 0x238c00680650781 0x122c4fb88f507d2))))) (q (q (q (q (w 0xf541b0847b12f6 0x397402584b68963 0x1f5c38a8adc8b6f 0x208438a859c8d03) (w 0x4743eb459d88f6 0x245208ec6810b3a 0x200c2cec9211252 0x25343658355136e)) (q (w 0x1a06266843f0d36 0x16341848e950ecd 0x36c4b5888b030e 0xdd41bc84b7079a) (w 0x133c26c80130d02 0x1a6c46387b309aa 0x1f4421f801108f6 0x1f1c3e487d30f9a))) (q (q (w 0xcfc3e34013823a 0x4e0098721023b 0x228c61e8e8b1e31 0x1f3c2b085e31296) (w 0x13643e080d31cda 0x10fc26684d5099e 0x27b40c88e8e867f 0xd243e080670136)) (q (w 0x111409d813d0f6a 0x17fc006833f0a9a 0x1f5c2b788b7063a 0x1f3421f87d11606) (w 0x26e00987c90fa6 0x122c3fa80d30a01 0xd54343829f109a 0xdd420d894d162e)))) (q (q (q (w 0xf4c1e7847b0d36 0x19c03d84168693 0x4f43da87c1048e 0xcfc2a684450276) (w 0x26c1a48723001a 0x22dc18e87cd087e 0x1f5c3e987c90ade 0x1ee00987d11606)) (q (w 0xc7403d8721058d 0x3a9a009c69b0026 0x1ee11e82350632 0xe8c72e8045032d) (w 0x16dc0208196808b 0x1f3a04dc045096e 0xb440a5816912a6 0x8d612f88df04f6))) (q (q (w 0x12dc04d88e101de 0x1a6c352807b008a 0x1ffc3768ed108f6 0x11b408f40458fa6) (w 0x65c11282470ea6 0x12dc02580470082 0x11ec34d86a50736 0x26b43e7409b8ffe)) (q (w 0x33343e08e6d09b2 0x8d400681670666 0x1f34022809b11c2 0x1f4c3e487ff05fe) (w 0x11637680131da2 0x11f204dc72102b9 0x11412d834d0fd2 0x1a6c00987ff0136)))))) (q (q (q (q (q (w 0x11c02089ae8027 0x11e23587d6808b 0x23f41ea409b8026 0x47e57a80ff01de) (w 0x1f443e084d910b5 0x26c08f87d30f8e 0x1a6c497847b197e 0x217c441409b8026)) (q (w 0x211c3f282dd10b6 0x47c04d8841102e 0x1a6c65f892f08d6 0x4c01687d308f6) (w 0x1f3c2e581c88137 0x1364601886f02f6 0x1f5c3e887c105ba 0x12b41ba807b08d6))) (q (q (w 0x1f3445b831d08f6 0x20bc01687d300d6 0x1a6c497809b109a 0x1e203dc01315ea) (w 0x121c47186c50ace 0x12b403d897b0962 0xb457a846b197e 0x4e23d869b0026)) (q (w 0x31e419180c10995 0x178c3e785b30aca 0x76c74c40798bc2 0xc1c18c833d0efa) (w 0x1934309820f0e1a 0x13343d9407b9d16 0x11ec34d807b00f2 0x2ca43e4843f0b12)))) (q (q (q (w 0x24d42c18b5c80f3 0x8c41db407b8b66 0x102c76d876b127a 0x19341078e930eba) (w 0x10fc2f1894b1d16 0xc8c1fa807a8137 0xf5404d87cf0b66 0x1a0c35886c5136e)) (q (w 0x1f5c2c486ed00f2 0x4c59487c90446 0x5ec3a540798fa6 0x36c445896b060e) (w 0x1a6c31a8399096e 0xdbc6c6407b88f6 0x1f1c03d8078823f 0x154a03cc7cd0026))) (q (q (w 0x20142768c0d07ce 0x1f1c44583070e42 0x36c009847b13c6 0x3203cc079070a) (w 0x12dc773839f04c6 0x5760cc869b109a 0x1f4c3eb89830f9d 0x52458582d1032f)) (q (w 0x8c5ae84cd11ea 0x58c0e18389003e 0x18d431b8747047a 0x363c747868b10c6) (w 0x22dc11187c302ba 0x66423d86a5063a 0x31ea00fc0790026 0x11a400f415d9816))))) (q (q (q (q (w 0x1f3a00fc01300f2 0x52c0b48b5d1b26 0x1ffc199853311ea 0x13645f340798fa6) (w 0x58e3e9843f0f82 0x7c3e486ed1da2 0x1c320e4c0131652 0x5841a186350632)) (q (w 0xccc179853300f2 0x1ffc76887cd0392 0x7c009869b0dda 0x2d444f1858a8393) (w 0x66c702422588f6 0x7c11281c88463 0x23f45e240138026 0x2bd441780ff11c6))) (q (q (w 0x4c38f811c803f 0xc1c44587c681ff 0x36c5e286c50e0e 0x138c4978cc9095a) (w 0x92438f8a9301fe 0x3fe009847b0d36 0x3fc08ec3b90025 0x7262428b8081ff)) (q (w 0x238400f897f04be 0x32fc256856711c6 0x11ec34d800712f6 0x16dc0e142259706) (w 0x3438180610c5e 0x9dc0a480d70d0e 0x145c46f84530666 0x2a4c3ff82f102c2)))) (q (q (q (w 0x11ec34d82490e3e 0x47407f8013044a 0x4760698e6c81ff 0x4c112cb830fad) (w 0x18b436c8efa846b 0x3a2a13bc2810e3e 0x8d217fc1cf170a 0x3fc009869b04ee)) (q (w 0x1c7c3c842358f9a 0x4c1dc823484ef 0x3fe00980ff0902 0x171411ac00913f1) (w 0x13c436382370fba 0x5cc3178aaf0e06 0x1a6c1c2802d08f6 0x16e40fe42378e3a))) (q (q (w 0xb1c18e823683fb 0xb40fe869b0e3a 0xb40fe8173113a 0x4e23d801301fe) (w 0x4c3e383810fa1 0x3fc11187d681ff 0x184c70c800c82e7 0x1934806855f014a)) (q (w 0x50c16885710e9a 0x2ae40a989e50bc6 0x13342e987cf0f82 0x11243d9813500ba) (w 0x4415b82510d4a 0x8bc3da843f0c4a 0x1f240098b290d36 0x3fc59487c702e6)))))))) (q (q (q (q (q (q (q (w 0x3cbc02ec7cd0fa6 0x1784389867881ff 0xb540a58151015a 0x24a435b82531d16) (w 0x1b2c69e40ad9d02 0x30fc0f541358f5e 0x13ec284893b1c4e 0x4f43e080d31cda)) (q (w 0x150c21f86cd0a26 0xde425b884d067e 0x1d9c3bd813506ea 0x8043e287cf015a) (w 0x1a942ee87d11cc6 0x10fc75f847b0d36 0x192a09ac0130f92 0x178c36887cf0aca))) (q (q (w 0x1e941c58f0b06aa 0x10b43c487630efe 0x10fc342854d08de 0x3bfc5ae41738b12) (w 0xe644a688f506aa 0x1a6c25b8375073e 0xdc440041eb88f6 0x3b44268eff03fb)) (q (w 0x5cc09e87c103d6 0x4c24a847b0dda 0x3fc18e81350f92 0x7f209ac7d300ba) (w 0xb7426c899f018a 0x213400f87d30f82 0x1a6c09a892f095a 0x3fc02e801308f6)))) (q (q (q (w 0x3fe112805d8f9a 0x31427d83e716b9 0x180c4f287c10cce 0x1ac41ea87cf123a) (w 0x359c03d8335034a 0x90c3e8862916ae 0x1f1c38f8a93038e 0x3fc02e80130d36)) (q (w 0x3a0411388d680f7 0x52c214846f0376 0x11fc09d88850f6a 0xbdc040834f1716) (w 0x76c38f891d0f82 0x1f2430183d70486 0x1ac4362862f07aa 0x2a4c18e8efb0e12))) (q (q (w 0x4c34d80ff0e3e 0x267a040c07b00ba 0x13342cf83f705a2 0x24345e280c50056) (w 0x3bec36287f518f6 0x1f5c38f8a93063a 0x12b45ee800d06d2 0x1ec0408af5197e)) (q (w 0x1745c1847b0d36 0x1bb4768402b8f9a 0xc2412c405d8056 0x2fcc18c807b91ae) (w 0x2514095835500fa 0x1f0417985330286 0x153425d84cd09b2 0x8bc3da8685127a))))) (q (q (q (q (w 0x4c21f87c51d7e 0xc641bc807a8103 0x4ac1aa807d129a 0x133426784d5128a) (w 0x10fc3e28ebf0266 0x14cc179813b0026 0x204009822f0f6a 0x197203dc0811e0a)) (q (w 0x1f044a2835517e6 0x153425d84cd09b2 0x10fc24a8685127a 0x277c0d08c848103) (w 0x295c1ba81d9096e 0xd542b2807d129a 0x49c4a283f30256 0x11ec34d8133099a))) (q (q (w 0xbcc299813b087e 0x2043e8822f0f6a 0x3c1400987c700f6 0x1f1c3e9807b0102) (w 0x1ee3e4802b00ba 0xdd40a18123096d 0xd547cc83b10f6a 0x1a6c2a684cd128a)) (q (w 0x206299801308f6 0x91425b803f0839 0x1ed40a1812300fa 0x14cc04084270882) (w 0x2a4c12181d308f6 0x1bfc3e840818d36 0xc3c37d86130c52 0x2c542a68295084e)))) (q (q (q (w 0x10cc04087c109b2 0x2a4c12181db0e3e 0x20600989bd0d36 0xb341ea81f50821) (w 0x83409185c309d2 0x1f0403e853301aa 0x4ec09f813d0f6a 0x74c38f847b0102)) (q (w 0x1a6c54982f10486 0x1f2403d805d0056 0x97c2b381c880f7 0x121c00f88e112fe) (w 0x25ec65f84ad11c6 0x20623d869b1652 0xa044de83c702c5 0x174366808100f6))) (q (q (w 0x1b3404087c90056 0xae3e6802b00ba 0xf5465783ad01dd 0x1c84163819d094a) (w 0x1a6c3e3888b060e 0x36c23d8b51005a 0x1f4202ec02b070a 0xe1406d87c71ad2)) (q (w 0x32bc1ea89e306ea 0x174470848d09c2 0x11ec34d8cbd16a2 0x572009c0130056) (w 0x3ac00687d113c6 0x17623d8b51070a 0xb402e85890749 0xe14075869b197a)))))) (q (q (q (q (q (w 0x4c015847b16a2 0x1c542ed84248027 0x11ec35f871109f2 0x14c429783d50fae) (w 0x31e43e7402b8026 0x304363809b0fa2 0x4a410e82db122a 0x3144f689211252)) (q (w 0x1240288125011a 0x10fc376800b00c2 0x1d82024c247099a 0x7fc0658e8b0e9e) (w 0x2942f18b1d1242 0x4943e782d113da 0xf5403f824d0b86 0x1f0400985310a5e))) (q (q (w 0x1241cf87d080bb 0x24a402282db122a 0x1740628eff1242 0x1f04123807f0022) (w 0x4fc09e84cd0f6a 0x10fc49e81330276 0x1a6c3e387cd0fa6 0xf54295850308f6)) (q (w 0xea400985310a5e 0x7041a840458056 0x88404b8669063e 0x165c0a1803f013e) (w 0x352c3da845f00fe 0x1f02024c71f0492 0x3c14281854709b2 0x14c429783d50092)))) (q (q (q (w 0x11401580130a06 0x4c29587cc808b 0x363a022c04500bb 0x246409289ed0322) (w 0x4ec09f87b500fe 0x23d477f893d116e 0x14c429783d50a06 0xc743e9856f0026)) (q (w 0x2a6c3e04061808a 0xac009850300c2 0x186009852b0f9a 0x1ee42688eb0019) (w 0x17409d8bb30c59 0x18412483b904ee 0x140c34d80450502 0x1f02022c02b0026))) (q (q (w 0x1f4c49e813d00f2 0x4c298802b0a06 0x1243e0405d808a 0x255c09d854709b2) (w 0xf54015850300ba 0x1ffc00985310a5e 0x4c29587cd008a 0x4c281811a808b)) (q (w 0x1243de87d68093 0x23d4297865480bb 0x14c4024813d0f82 0x3142e140618026) (w 0x54c55c86eb05a2 0x150c3da80610f9e 0x1f4c3e0843f1a96 0x174024813b027a))))) (q (q (q (q (w 0x14c429783d50a06 0x170a024c0450026 0x1ed43e0853305e6 0x24f4117813b027a) (w 0x140c3768ed10fa6 0x14bc1ea8049008a 0x1f5a024c0130a62 0x14c429783d50e22)) (q (w 0xd8a02ec0490026 0x25c03983fb023e 0x1fc030c09f007e 0x1ed412585970286) (w 0x109c22084cd0f82 0x1a6c2a585471766 0x14c429783d50a06 0x11402483a90026))) (q (q (w 0x13ec030405d80ba 0x117c125859700fe 0x352c09e87b50f82 0x140c34d805d0276) (w 0xf5402480450752 0x1f3400985310a5e 0x1f22022c0130a56 0x1f1a024c7d7199e)) (q (w 0xfa41e4405d9242 0x1522030cd010b96 0x16fc21387d10b3a 0x248447b83c105b6) (w 0x31477f87c700ca 0xfb4495801f0c7a 0xd843e9850309f6 0xf54022802b0f92)))) (q (q (q (w 0x1e600985310a5e 0x217c0628c9f0f9d 0xd1c3e7407f9242 0xc7403d806b00c2) (w 0x1fc45c87c70ade 0x1a6c03c87c105ba 0x1f4c366852b08f6 0x11401587c906c2)) (q (w 0x4c298852f07aa 0x9dc16e805c80c3 0x124c0a487c1018a 0xefc3a0806d003e) (w 0xb0c00388ff0b3e 0x1f24271836108ae 0x1b34030871f0492 0x14bc1ea852b0056))) (q (q (w 0xae02280130a62 0x359427d80c506d5 0xac15287cf1a02 0x14c429783d50092) (w 0x1f4c02287c90026 0x13ec1f6863c80bb 0xab43e382dd0f82 0x1c3e887cf18ca)) (q (w 0x124015805d173a 0xf5402287c906c2 0xae00985310a5e 0x27a41e080410019) (w 0x116400f88fd07da 0x4f41b087b50f82 0x1a6c01587c9027e 0x4c298852f07aa))))))) (q (q (q (q (q (q (w 0xfa425c401f808a 0x122c29988e111c6 0x333c1b08caf13ee 0x1a6c00f87c912f6) (w 0x14bc1ea852b08f6 0x1f3402280130a62 0x24f2009c0130a56 0x3e4c490401f976a)) (q (w 0xbec5c5402b91a6 0x246401a40418e56 0xd645c87c7003a 0xb4417d88950fad) (w 0x1e2c2b5838a808b 0x1d6c33c826f0f02 0x63405880a70eb2 0x1aec534861507d6))) (q (q (w 0x2a1a02ecdd304a2 0x384405a40618322 0x145457583130c26 0x1e653a8d3680db) (w 0x1fe12784c71325 0x20635182190019 0x3a0c30f8379141d 0x27f431188d6811b)) (q (w 0x15c0c281b6812f 0x1f5c73587ce8137 0x1ed400e8040814b 0x8a43a940418fae) (w 0xd7c70440c18c3a 0x1e840a88b850ef2 0xb542aa8e811262 0x1acc0e782531d16)))) (q (q (q (w 0xf52065c4cf09aa 0x198c341863303d2 0x159c05b40d58cd6 0x333c68080b787aa) (w 0x280406c8907194e 0x1602077c47b13a2 0x172435440ff8b66 0x239c63d80ee8237)) (q (w 0x47e34a805308f6 0x1a54029800b0431 0x34041b080b68017 0x274406c8907194e) (w 0x319c4738c7b1402 0x2de34a805308f6 0x226c24640d9899a 0x87c1d48e448247))) (q (q (w 0x11ec6338c7b1a66 0x19143768695099a 0x4a620386ae824b 0x35209ac7310842) (w 0x39ba06acc290bf2 0x212a092c4cd024a 0x87c26689d31f5e 0x1ac42bb8ce30752)) (q (w 0x326c64e84071532 0x140c0628c370e4e 0x39bc63388e7023e 0x50e34a8053099a) (w 0x54673089031db1 0x50c02985850fa1 0x13347378503024a 0x50e25087ce824b))))) (q (q (q (q (w 0xe720aec2db1461 0x317464d85e10aee 0x14c633811f1532 0x58e36688b1099a) (w 0x22c40b1840711b5 0x3ecc38241638d9a 0x5ce474829b0d0e 0x61638d86952075)) (q (w 0xd5409a83d10811 0x1a540298c67108a 0x27943e7419d880e 0x31481e89350f8e) (w 0x67438d852f0a62 0x1f647378c6711ce 0x49609284cd02c6 0x122c63d8e8701dd))) (q (q (w 0x3be351847b11ce 0x1f5206ac6c101a9 0x3dc09c4125824a 0x21410a881e81ef) (w 0x149429486548273 0x3469287f682c7 0xa5c6c785a30732 0x1a8c2b281990b4e)) (q (w 0x22dc4af419d8b66 0x7060a28ce48343 0x319a06cc0d90fa9 0x157427283d507ce) (w 0x1ccc06c81451b22 0x36609284cd0faa 0xc441048dd31329 0x14d43098aea824b)))) (q (q (q (w 0xa6c030834a838f 0xb6c3b04061916e 0xe3419641c985aa 0x20bc035836907a6) (w 0x27c1108e22839f 0x3b540fb81f9007e 0x119c0a38a3306a2 0x37439f403f8e6a)) (q (w 0x2e40dc409f81c6 0x1c6c08d40b982fe 0x313c42540e3880e 0x33346f684ea8237) (w 0x50c3eb41b9816e 0xf443e887d30fb2 0x1a540298407186e 0x21143ea41438faa))) (q (q (w 0x1c3c32c41438286 0x1f1a0f5c4f303d3 0x14c3e886ef0f52 0x7d40f587d883eb) (w 0x176449f41eb80a6 0x7ae029869503d6 0x6e20fac0530fd9 0x15f4426837101a6)) (q (w 0x1f1c029801d055e 0x7ac29e87d903ea 0x319c27d889081a7 0x27a4659893507aa) (w 0x14c279847b0d2a 0x1f4471487c68373 0xf6c0dc80db00a6 0x398c3e740d381a6)))))) (q (q (q (q (q (w 0x7ac3eb80d303eb 0x50c3e980530fa2 0x101c63140d38faa 0x14c323882a8287) (w 0x1f520f5c7d5105a 0x101c1e841438286 0x50c41885bd1052 0x20ac34a84951066)) (q (w 0x34c41687d500a6 0x7aa0a1c7d5108a 0x1bbc40941eb81a6 0x7ae3ea80d303d6) (w 0x13cc45781e90bb1 0x1f5402981eb1066 0x20c20f4c14301a6 0x14c415882d1c66))) (q (q (w 0x38a440941eb9066 0x36c029882b030a 0x36020c2c1eb0372 0x1a5402981850bb2) (w 0x34c0a181e903d6 0xac41e840d38faa 0x14a457181628287 0x1f5c16e8894830b)) (q (w 0x39bc27884ef0f82 0xe3a0c2c7cd030a 0x1a3c0c287cf0c22 0x3643e987cd0fb2) (w 0x1f320c2c7d501a6 0xcc41f040d381a6 0x14ac38c82a911b6 0x614069805309e6)))) (q (q (q (w 0x1a5446740d38faa 0x6e62de8818830b 0x37ac5e284131b55 0xd9c6808fe31fe2) (w 0x34a0f4c47b15f2 0x1f620c2c7d5030a 0x1f5402987d10f52 0x249c3b741eb830a)) (q (w 0x12a20fbc8f51dfe 0x7e62838bb5159e 0x7f634a87331f61 0xabc42b8e210235) (w 0x14c42c881b0dde 0x7a415788208237 0x20620f4ce210b8e 0x123a104c84f0dde))) (q (q (w 0x246a0847b0166 0x1c9c31583d5194e 0x2ce23d853d0d2a 0x24341b48d210571) (w 0x329c6d5884d0826 0x2dc2738ff1178a 0x2be40598b9306fe 0x2ce23d853d0d2a)) (q (w 0xfa41dd84bf1b55 0x83471783c0841b 0x31ec486889906d2 0x2e4c356800b001a) (w 0x1a540598821055e 0x82423d853d0fa6 0x2ce3e9811b03d2 0x2cc43286ef1045))))) (q (q (q (q (w 0x35942e381f68167 0x1f7a0f4cd0106ce 0x388415781e91346 0x226404187e683d3) (w 0x26d4157800b001a 0x20e23d8b930d66 0x27a413184851789 0x32bc1b4884d001a)) (q (w 0x20c06289c311ce 0x7a42b381b91726 0x46c24a869500a6 0x46e23d83a90fa6) (w 0x214444c8a610fdd 0xabc5c98e210102 0x14c23d811b1046 0x205a040c0b30fa6))) (q (q (w 0x228481e87d70fe6 0x258436940b38102 0x388208dc81703fa 0x1fec72041b9855e) (w 0x1f4c08d81b90106 0xb442440838d66 0x7ac04080b30106 0x61406987d501b2)) (q (w 0x1f3c73180468103 0x14c3e8871b1f62 0x61404087d30d2a 0x1b3c023c7d501a6) (w 0x6a40e540818faa 0xb941444083838a 0x47c3c684f907aa 0x11c34a884f19c6)))) (q (q (q (w 0x2ce3ea847b04a2 0x13e42ad82e507a9 0x2cc3eb81510f1a 0x11c398869500a6) (w 0x2040c187d508f6 0x34e43a88508167 0x3b6416a860711b1 0x1efc05980d30fb2)) (q (w 0x1f542e08645043e 0x1f1a059c081008e 0x1f542e080810596 0x1cc454c80b3008e) (w 0x32a2059c7d5008e 0x51405b854f046a 0x1f3423d873119ca 0x2cc54c85c10596))) (q (q (w 0x20402387d50e62 0x243c0048cb28103 0x14c279847b174a 0x3146fc87ce8013) (w 0x35d469983db0012 0x1f5402380810d2a 0xaa419886768013 0x1c5c029852b0fb6)) (q (w 0x11c322853a8103 0x2942004c0090faa 0x11e1be86150baa 0x168c0e986390741) (w 0x16cc35081991eb2 0xb7458440b38aca 0x186c28e8a14816f 0x6e00d8d9e81a7))))))))) (q (q (q (q (q (q (q (q (w 0x2594384863713d9 0x36634c8721028a 0x5e2026c8b70099 0x1f0c13188b70c62) (w 0x47e1758f888237 0x178407fc56501fd 0x6642d985a282f3 0x3d142d341858aca)) (q (w 0x1a8445b81990b72 0x27f416d8eba8353 0x6e63598d790b5e 0x1944320861712a1) (w 0xc9c4ee41e98ca6 0x126c3dc41eb8632 0x7f608181d083ef 0xc62106c7210aad))) (q (q (w 0x3ec79d4215847a 0x18d47e040fb8a32 0x4e609c88608433 0x72c2c0823d0c1d) (w 0x9ac739826e843b 0x88e0ee87c88443 0x2102112c5f51079 0x209c42482278a82)) (q (w 0x89441d42359086 0x1f2c0ee8806844b 0x20b211bc7d30012 0x8dc029882b0446) (w 0x1f643ea80090f96 0x14c00487cb046a 0x7743ec42238faa 0x8943e887d30f92)))) (q (q (q (w 0x88c3ea80530012 0x20d402982268447 0x88c42188271092 0xb02111c7d50012) (w 0x10fc5de843f19e2 0x89611187d50fa6 0x892113c73b02e5 0x1f343e487c1027a)) (q (w 0x8d600487ca844b 0x1b6c75985e903ed 0x260c0cb80e31b4a 0x1a443eb82dd09b2) (w 0x14c3e8843f04a2 0x89411a82230faa 0x89a0cbc7c70fa6 0x1a1c77d8e2b083e))) (q (q (w 0x35ec3eb41f7a042 0x140c2074227887e 0xabc26c831d1d66 0x1f4c113813b0fae) (w 0x8940cb87d50446 0x88e31f8390832f 0x65e3e481970f81 0xdf4348805303ed)) (q (w 0x7de157831d0e36 0x1f620cbc1970f99 0x2be436e42258a1a 0x89e353867b0cfe) (w 0x242a11bc7bf0fa9 0x229c25a8a5f0506 0x1f542e788bf0d5e 0xbb43ec4243846e))))) (q (q (q (q (w 0x1f1c11282370486 0x8963e98197046a 0x22bc2e78be10f9d 0x1c6c3eb8fb10d7e) (w 0x1f1c3ea86910f7e 0x274a112c197044a 0x90e6d382378ce2 0x8de0a9823704d5)) (q (w 0xb4c16c8ac513dd 0x90c06380c9046e 0x27c410486150a1a 0x1efc15787d30fb2) (w 0x1f5431d86970502 0xabc68887d6846f 0x65c11287d5046e 0x35dc3ec4225846a))) (q (q (w 0x22fc46e42378f7e 0x406455c87ce8487 0x1f4c11b86910486 0x8940cb82dd0faa) (w 0x173c0944197846a 0x1f340cb87c08253 0x89620388ca832f 0x1f3a11ac53d19e9)) (q (w 0x1abc3ec85c915fa 0x1f2c1be88bf183a 0x40dc3ea87bf0012 0x243e587c90e66) (w 0x65c3e387d50f7e 0x185409b8878846f 0x1f4c5ca8236826f 0x50a11bc1970faa)))) (q (q (q (w 0x3f9451a41438d2e 0x1c94048833b1f36 0x3ebc10440919196 0x157404882810413) (w 0x171c2e7862b1a86 0x13bc4498227018a 0x1f543eb87250752 0x4a2048c237032e)) (q (w 0x9163ea82438e66 0x398c3e7845d1f61 0x9143df86cd0e66 0x65c11b87d30faa) (w 0x15043e540918122 0x1c9c34986e6832f 0x20c428682fb09fa 0x1f643e58197104e))) (q (q (w 0x31743eb41978f7e 0x243ea8091032e 0x13f43938226832f 0x208211bc05310ae) (w 0x228439388a70c8e 0x173c11b863b0252 0x3f8c03183d48253 0x244094819680c7)) (q (w 0x99442541298faa 0x1bbc2e388891036 0x215c11b84fd0e4e 0x8de3ea809100a6) (w 0x89c3e381511169 0x1f5c27e87270dde 0xea40948091046e 0x4a63e987d5032e)))))) (q (q (q (q (q (w 0x1a220a8c44d07a9 0x1bf446841979912 0x1f5c46582351dd2 0x89c0cb8208844f) (w 0x13dc0848225010a 0x224c06287250122 0x4263ea81290fae 0x243e5850f0f99)) (q (w 0x7dc72b87c68253 0x1f6434880e30f9e 0x1f2402987d103ba 0x243e687cb0faa) (w 0x290c3ec40e38252 0x1efc46e869103ef 0x1f5408480e3117e 0x352c3da40e38252))) (q (q (w 0x40dc3e382af0ba2 0x1c6c28780530fa2 0x14c3e881dd0fb2 0x1f343e580910f92) (w 0x4a63ea80e30012 0x14343ec901903e9 0x40640fb42098f7e 0x8243df8e630f9e)) (q (w 0x1f343e580e30252 0x1f4c3ea81090012 0x4a62e486ae81c7 0x19fc5728c7b1f99) (w 0x1ccc203855d0d56 0x101c09484f1028a 0x1f5404880e30e66 0x7de81b87be8253)))) (q (q (q (w 0x7dc104cb950f8d 0x1f5400481290f96 0x65c0fa412981c6 0x1f5408487bf0486) (w 0x4a404880e309e2 0xac435440918fa6 0x1a0c66240e38d2e 0x35461441099852)) (q (w 0x205c46587d681ab 0x18bc4b183208253 0x38c3e341978982 0x1f2c3ec8a9d0e62) (w 0x1f5404884210012 0x7d673a8ac481c7 0x9845df8f1b0695 0x2f5c3e79021049e))) (q (q (w 0x1cc434b82af003a 0x1f543df80910f8e 0x1efc81b80090f96 0x2600487cb0faa) (w 0x22fc15040e381c6 0x896454899c83ef 0x1f5404881f701c5 0x42c04840098012)) (q (w 0x1c3e740918faa 0x2404840e38f92 0x157c780826a8013 0x1dbc1d340918cea) (w 0x3fc4246410b877e 0x1f5c2d985650b42 0x1f2c23d87d10f9e 0x7de128826d018a))))) (q (q (q (q (w 0x1f643e781791cc9 0x52c0fb81798fa2 0x5e40de41f7929e 0x244a7814b03ee) (w 0x2a415f8e9882f3 0xdc10b874d0366 0xd5455f894d0f62 0x1f0417d84fd0922)) (q (w 0x1f5c3e5847b1b82 0x5e40ac8b09037a 0x3143e987cd0fb2 0x9444a7826d002e) (w 0x4442a640378012 0x1a7c03640a98232 0x15942d981bd0f96 0x1f643e887cf10ea))) (q (q (w 0x7a036c0090f9a 0xf945da401f8fc2 0x7c08b81151d66 0x9441078124803f) (w 0x7e00f8faa822b 0x13542678e030f0d 0xb5462785e30eca 0x1df402e41178d66)) (q (w 0xaec15e8dad101e 0x7c08b81bd03a2 0x10fc081806d022a 0xdc3e987cd0fb2) (w 0x80c3a940378012 0xbec761405d841e 0x1f043eb8bb509fa 0x57c0638b090bca)))) (q (q (q (w 0x1784128894f04da 0x45c00f840480db 0x44128826f02be 0x290a00fc7610ea2) (w 0x2a40e8410383f2 0x1934008806d003e 0x3a543b087510eca 0x1cfc0818a69087e)) (q (w 0x29a43b087650ece 0x185402e8e95143a 0x1f343ec843f0022 0x1bc200fc0370fa6) (w 0x61201bc61b0a22 0x22dc0ce405d8d42 0x181439b406d8166 0x37043da87c10ba2))) (q (q (w 0x36543e5884d1902 0x1a9445c801d0dc6 0x243ec87cd0fa6 0x1f4400f87c70332) (w 0x32042d78a66803f 0x10fc00f80f50c2a 0x7e3e987cd0fb2 0x17b2054c5151279)) (q (w 0x21fc482880f013e 0x2ce28a83130b5e 0x762081c7c70022 0x68c36180730146) (w 0x1fc0a58c79033e 0x1a7c1368273049e 0x9cc805884d08f6 0x159407e8a1a80e7))))))) (q (q (q (q (q (q (w 0xd541b9807d129a 0x2d742e1812b024e 0x184c0fe8073018a 0x310c4788079068a) (w 0x133430282fb109a 0x7475987b50f82 0x14546408dc10b5e 0x1a7c054813b0206)) (q (w 0xea43eb88070f96 0x1f343ec80c1087e 0x1ce3e887d3003e 0x16bc759891b1d55) (w 0x1acc4db80370a2a 0x1f64060843f00e6 0xde3e9801f0f9a 0x274c75986b90f75))) (q (q (w 0x34dc04685151b82 0x1f4c3ec80370c2a 0x2b43b240738f9a 0x12a452187cf176a) (w 0x177474a80730942 0xdc2c482010c2a 0x1f343ec843f0182 0xea4352801f0fa6)) (q (w 0x288c509401f8012 0x35b443940379252 0x44408407386fa 0x182c6078e8e8023) (w 0x1a2c2f1864d0c26 0x1343e186e30f9e 0x443e388b90332 0x1f343e9843f0cbe)))) (q (q (q (w 0x7c00987cb037a 0x463e880090752 0x1ce2026c4cf1679 0x128c02c877501be) (w 0xddc1bd8b670f5e 0x3acc3f884d50f12 0x13415281af0a1e 0x4c3e5843f037a)) (q (w 0x1f343e980110012 0x2d8c17c4011803e 0x15143bb8b39062e 0x543c4878703d2) (w 0x140c54015876e 0x2642c980390362 0x19b45a58619166a 0x34f4509864d0ca6))) (q (q (w 0x5426a85e90d0a 0x129c1be8dbd076e 0x10fc0de804d0022 0x4c3e987cd0f96) (w 0x20ea008c009003e 0xf42c840158636 0x1c84440401f8b1e 0x14b44b382228073)) (q (w 0xd3c66c82410472 0x1a740f6403d88a2 0x235c1038a9080f3 0x3a141ac81e513fa) (w 0x1f6494837d040a 0x245c042c0850fad 0xcf43be818c8133 0x85c0e487570626))))) (q (q (q (q (w 0x4404c86b31242 0x313c2668c7a8147 0x1b8c69a87cf109a 0x22e400e819900da) (w 0x1bb404c87d30f8e 0xea43e580a300db 0xea405780110fa2 0x3fba051c7d30012)) (q (w 0x140c446896b01d2 0x1f0432f80d901ce 0x248416e82d505b6 0x4c01c87cb0f8e) (w 0x1f4400480a30fb2 0x5da051c0110132 0x1acc3e082dd08f6 0x2a600480130fb2))) (q (q (w 0x148c06e87eb1d31 0x21ac143833d0efa 0x26dc12882170626 0x4c3ec86b300da) (w 0x1f4c00483a90f96 0x1b600880990fa2 0xea403680af0fa5 0x39c24f40ad8012)) (q (w 0x594248850308e2 0x13b4252869906da 0x39c6ae40c1900a 0x1ac4337870701bb) (w 0x19cc06e40e98e42 0x9a43e0857101b2 0x178c07486d505ba 0x1f1c32f80c10f9e)))) (q (q (q (w 0x1f6434c80390e42 0x28c062806d015a 0x1f443e980110132 0x28e04c801080db) (w 0x2b674d89b70989 0x28c52186b310f2 0x1f2c00987d90c2a 0x30603687d30012)) (q (w 0x4dc3e388b9008d 0x1b43e981bd06fa 0x1ca023c0c10012 0x1c8406cc65f01ce) (w 0x1f64060806d0022 0x14b477d40dd808e 0x36c47481730d0e 0x4445c872100e6))) (q (q (w 0x304036801d0b12 0x11c3ec87c70d3a 0x2b3465f404781ba 0x248c3e0848d1dfe) (w 0x1a7c00480130fb2 0x26423d89e31816 0x11ec4f18c0b161e 0x1b63e580110fa2)) (q (w 0x302c0b18c7b020d 0x11ec15289e30f9e 0x1b43e3869f0fa6 0x11c00887cb0146) (w 0x9a4153406d8fa2 0x2a9c26b40c185ba 0x294c0d683d716f6 0xc1c0148147100a)))))) (q (q (q (q (q (w 0x84444687610eca 0x6ac15b80e703e2 0x125400886a50f8e 0x2bc3ec822f0f6a) (w 0x1f4c02387d10752 0x2403688070fae 0x259c3098e388053 0x9c2f081ef0c9e)) (q (w 0x82c3e7856506da 0x24a4776876103fe 0x3bb432740dd82ba 0x178471c8e8b0c26) (w 0x15941b680271b1a 0x2ae410581c8804f 0x37406280270f9e 0x13b42ac85030fe2))) (q (q (w 0x51c756880508a2 0x8bc3da80110e42 0x1f441d480af0fb2 0x7414087d3008e) (w 0x201c3eb80090052 0x2b4521402780da 0xa6359861510f2 0x1f4c3e580130fb2)) (q (w 0x1b60518009004e 0x249443380c11a59 0x36e430b866d0ce6 0x60c4b68ae9040e) (w 0x14f41288e1d0c12 0x162402383a90022 0x1b41be87d30146 0x29c00040ad804e)))) (q (q (q (w 0x21e452289cd040e 0x1694742807d0c2a 0x3ab401e407d86fa 0xb743e08721028e) (w 0x1b5201ec01d05a2 0x147c36580018002 0x29e1be85030a32 0x19bc23986170001)) (q (w 0x605388671ce2 0x430c817f14b9 0xf4390807301be 0x7403e87d90d3a) (w 0x44c3da80ad0f8e 0x28c73187cf00da 0x4435280270b12 0x600480470fa6))) (q (q (w 0x6fc14b868b0209 0x92445b8627038a 0x38ea008c1990b72 0x17c473240278332) (w 0x32c509403d85b6 0x1b639a81c0808f 0x10547f880d50c85 0x17142fc86630cd6)) (q (w 0x28e2e2890880fb 0x2a42030ced500c1 0x2082053c621062a 0x2e343c340ad8986) (w 0x2be3f08adb176a 0xae0158765027a 0x139c0bd828d07a9 0xc4470d828509f2))))) (q (q (q (q (w 0x16bc01540c183fe 0x9442dc87d70182 0x4400987d90f8e 0x1f6443a80090002) (w 0x443e380090026 0xae00087d10f96 0x32e03689230f81 0x1f1c01587cd0132)) (q (w 0x43e887cb0022 0x24840f188d28057 0x443e3802b01ab 0xae3e587d10002) (w 0x37619184e71c35 0x10642b285f9032a 0xa1206fc69f0b72 0x16bc12883130242))) (q (q (w 0x1f5c04c87cd0182 0x1f643e382510b72 0x43e880110026 0x1f6443a80c18012) (w 0x443e380090026 0x3a600087d10f96 0x3a43e6806d0151 0x1f2c00887c70182)) (q (w 0x137a054c0010fa2 0xb642ba87c106aa 0x37c3e78159129e 0x1f645a187d70e56) (w 0x400887c70026 0x1f2c3e880a90012 0x1f5a015c02b018a 0x2a601588071412)))) (q (q (q (w 0x349c0d48e1310ed 0x22e40cc801d1226 0x2a412485b90f8e 0xea400087d1092a) (w 0xcac3e640a98056 0x35f44b8842703de 0x1c7c4f0865f0cc6 0x201c2dc8629076a)) (q (w 0x43e884950492 0x1f62015c02b0752 0x1f3a015c02b0152 0xac2c4800100fa) (w 0x163474b80968153 0x145419e89050c3e 0x2a42d7831315d6 0x43eb872b0492))) (q (q (w 0x1f6404c802b0f9a 0x25e00487cb0026 0x16bc3e081ff05d1 0x3fe41a582fb150e) (w 0x25c3e388b9003a 0x1f5c04c872b0f9a 0x243e580130fb2 0x1f6204bc0010492)) (q (w 0x243e5801310ea 0x30606580008153 0x32406388c70e85 0x1d94000806d0f82) (w 0x2400987d90e02 0x1df408783aa8197 0xb5474082bf050e 0x304065830b1426)))))))) (q (q (q (q (q (w 0x4c3ec80a90f9a 0xac12880970f96 0x11401a40a98012 0xc5450a85130126) (w 0x1f042d789a70a2a 0xac00987d91346 0x190c81640458012 0x13342f0888f07aa)) (q (w 0x22b444a8e650b36 0x1cd43e0834b05ba 0x162402287cd0342 0x2400987d90056) (w 0x1a8c36680010492 0x1f1c00e88b9102a 0x1163e580970152 0x198c543863315ed))) (q (q (w 0x17e405185fb0212 0x52c0ac87cf0b8a 0x25e000872b0492 0x79c03e8b3b0f9d) (w 0xac2c48001129e 0x11400487cb0026 0x70c0628c5a80fb 0x29ac03384cd04e2)) (q (w 0x14540a481910a8e 0x3416882fb150e 0x20547fc834b01d6 0x7435180610f2a) (w 0x25c03e87c71172 0x26439587cd08f6 0x1f2c00987d90fae 0x92402281db0012)))) (q (q (q (w 0x98c76b40618002 0x228a033c6a301d6 0x2a8c2c3407d8ac2 0x17140b581cb0046) (w 0x19c006807d0f9e 0x1f1c45c801d102a 0x92403082db1686 0x4c3ec802b0002)) (q (w 0x1140ed80090f96 0x814055828e8047 0x116742837d06b2 0x1d5402285210261) (w 0x8141ac8e850ec6 0xac01181bd06fa 0x36401140458012 0x186000871f0056))) (q (q (w 0x5ec382861314b9 0x36c474829b0d0e 0x22e400e869d00e6 0x1f6438f80610f8e) (w 0xac0118001008a 0x1f342138772808b 0x17843ba8a290f5e 0x1d7c3e388b90f9e)) (q (w 0xf41ac8e851cca 0xdf400082051686 0xac0de804505b6 0x219a030c0230012) (w 0x19bc3708daf0816 0x15b40ab89c50cda 0x3544a780e11aa2 0xb6c1be82510cca))))) (q (q (q (q (w 0x1f1c45c859880cf 0xc6403980db00ce 0x76c03087d90e3e 0xac0de8001008a) (w 0x250a011c0230012 0x1f3a015c6b310f6 0x253c76c814b1366 0x372022c0230002)) (q (w 0x15942d685f91712 0x2ebc3e040618832 0x2d7426f8067899a 0x1e6c1398355018a) (w 0x1f1c03087cf02a6 0x1cac00987d9008a 0x11600480230002 0x3c0c46a836d15ed))) (q (q (w 0x742030c4190bf2 0x19142dd80550b5e 0x2643e680230002 0x7fc0578faa812f) (w 0x1cac7d78e1b0222 0x1f3c00987d90cae 0x8c02282d100c2 0x28e000872b0012)) (q (w 0x28c3e082e70081 0x1843e780970f8e 0x1cac3e6804505a2 0x4c3ec80010132) (w 0xba030c7d70012 0x26cc2fc8f031e46 0x1ca420c85650b5a 0x13bc5cf8d9c805f)))) (q (q (q (w 0x4394802f0f9e 0x38245c3402f8046 0x177c18a8a1506aa 0x4742d789a70a2a) (w 0x10642b285ad11ea 0x1f0435980010c8a 0x8c3e880611346 0x25e00480130fb2)) (q (w 0x1acc58d8f0d123d 0x12646a58b248147 0x28c3ae87550a2a 0x1f3c0a98e8110ea) (w 0x1f640008645012e 0x1f4403080230026 0x58c49740978012 0x11ec0368c0b0246))) (w 0x1a7c3e784190002 0x25c3e680010fa2 0x153 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16106725429),(1,16979533911),(2,31133049948873632766033936),(3,16175112393),(4,983093),(5,9187446923794593243177),(8,1085494518219202600),(9,17114521721),(10,123709420437590),(13,3320765255824928448549),(14,1564855),(15,272377942098461814094416937000),(16,8560320695475333308549),(17,4899381288),(18,9372085500763611988040),(19,70126220757639103253241896),(20,572025879736934453),(21,38388006895679900993626157),(22,15101255881),(23,9335092956520442830901),(24,70126220505419381507285014),(25,30528587021051370249035817),(26,6936682890186226728993),(27,107760528613429),(28,77077876478043211734360104),(29,2576175535504770962805170025103432),(30,572025878931218477),(31,8892344054611514359953),(32,1085468126047338512),(34,76473081454714600211054645),(35,314474553042857108797015892009),(36,118211258318920),(38,4612194978517702336585),(39,936859236566360199),(41,2040039),(42,4132525566313430851613),(46,1071983720276615208),(47,55617339782623201728405591),(48,8523364104148317806636),(49,9334971346135089815687),(50,110510113611816),(51,121506504892513),(52,100612830724148),(53,110510113595432),(54,132506252402845),(55,14362312825),(56,60452748093337568881442856),(57,77380661150554418940813334),(58,32643210955081356404826129),(59,123707339964488),(60,9408920465209780576296),(61,74356870862036485903794308),(62,563006585048571949),(63,64986515060297305875529779),(64,9408961006405338980552),(65,574473698252265859756737200168),(66,15100510263),(67,8523224525002509697087),(69,4058707078566841466897),(70,572013784035090505),(71,11953954086055577944073),(72,8560320682274683584565),(73,314474553005990655443782287404),(75,7932559372188312313900),(76,1843324),(77,463910896545333255),(78,463909248687333417),(79,218256749289476),(80,968374534258720808),(81,4686036000204541780009),(82,1085488467012452452),(83,69827377815599),(84,7932559373837579755564),(86,963870384137904182),(87,14942434710188626018333),(89,38387564173814434376261636),(90,572008833883758630),(91,4686036006804832821277),(92,572013780679335944),(93,70126220870269782511911047),(94,666601471911698492),(95,127008962437172),(97,968374535534575763),(103,10000425012),(104,66497856856305024539598900),(105,572025879736803407),(107,10000310324),(113,16174055496),(119,76472675626402160588324917),(121,14362787991),(122,572019281995890735),(123,698109621436596238),(124,4501284810151336230941),(125,4612100399626724196381),(127,1062976521021718568),(128,2535581005434108679326955175477277),(133,70126184003807081819349188),(134,4686035998007800266781),(137,9150616447001911697425),(139,2576175538829464572208891725987884),(141,77077544423125891940786216),(143,123314603001753681254866966),(145,990907377212645429),(148,9187307311102673289270),(153,37783101264017566827208737),(154,16712081448),(156,136354542354552),(161,136904567087144),(168,981899631423725713),(174,562979093499682836),(176,95118829191208),(177,1031448024693047511),(179,90718635196456),(180,125905154768936),(182,1031442524449833012),(184,125905155432500),(186,1026915284114505769),(201,96218475716648),(202,9076883578784056729640),(203,633902378027490735708811419831),(204,127005875298344),(205,127004801294376),(210,77077913371533558714646569),(211,633902378211998711589989965864),(213,1116994424627699753),(215,37783101264014816370401321),(220,2576175535807150023188263989772341),(222,8322490455),(225,6789194543930004275240),(226,8560118009300832780328),(227,70126220825214540153888823),(228,1783494176009527342),(229,8560118009300698333224),(231,8892299027959344308264),(234,563017030543646797),(235,76775645023141755612635282),(238,4685981958111478079561),(240,4686035973815725793318),(245,631415918003112234862741979281),(248,47832715681845),(250,2089338282685433766908243275472914),(253,563009333827641385),(258,572025879065714767),(260,16711950390),(261,4612194980714175127593),(262,140202833682592),(265,9408924972110761763006),(266,140200551784488),(268,9408884439712907468966),(269,463924641380343855),(270,41875550220003123967808211619362701352),(271,16711024712),(272,1955580077085764591622),(274,633902377325933420680353079318),(280,74357498236005668642414632),(285,8892344056810604716192),(286,11879686184),(287,72846340749789057327202344),(292,16174686248),(301,12282388532),(302,12550823988),(307,124807724302429),(314,68725987008541),(316,846777896961998900),(317,828760198978109492),(318,846774597487591476),(319,846777896022474804),(328,33854018585810625662386222),(329,1031427681042202664),(332,1080943082788888617),(337,9076653869361651695668),(338,563012082606710825),(341,136901614297140),(342,563005482785480745),(345,2271877492634384599543997157392400),(346,16711622708),(347,562980193548214313),(348,5152326318254455321821949025452168),(354,139650191777845),(356,8560320688878599569460),(359,8523364151434700537988),(368,2250764014361342476316),(369,68727664771117),(373,53332421566486),(374,4685981958111276490793),(375,5152326320672602235073673263988937),(376,12684992564),(377,12684861492),(378,563009331076177940),(382,66496380887076300628025417),(383,309518863434048459936100737077),(384,139100570230836),(385,224851335888900),(386,563009333559205917),(396,17114325164),(402,139650796011693),(404,855785096552194183),(405,88517196308560),(407,85770296074293),(409,101166076895284),(411,828752501322965044),(412,4686035973815725793288),(416,120958628175924),(422,1107989424463314984),(428,572025877320769606),(434,572025879400980509),(471,8191322712472826601513),(473,633902378359595159087924838572),(474,9408924972111030304968),(478,63474066329025932306391076),(483,12282208308),(485,314474553042879636692636508204),(486,224306412503116),(492,51682885427238),(493,17114800311),(494,563017030140936269),(503,37783101264014816705888285),(505,564567156582745544206926979124),(508,572025878931587117),(510,9076816018191838306356),(511,37782510923150869070675997),(512,69827377635407),(513,8707894648065009942676),(515,16711622696),(518,563017030140911676),(524,1085494519158989007),(528,136905372803112),(529,77077913371533560258347208),(532,53331616145440),(539,4612140924325849178129),(541,563003284902903825),(545,2287643987311497232388),(547,2576101255475267383199723627593772),(549,1031424931123085364),(554,77380587593323282916868136),(557,9445881516150925041854),(561,8892235968219316289576),(562,631422266376370299248861118516),(567,68725987041312),(572,1787978535861379090),(579,1031442525657808948),(587,69827377741871),(594,9445881510652964102334),(595,508963389251969103),(597,8560320698773867495464),(599,122060220711062),(601,2190750330704319398414422465003566),(608,1148550411231813822),(612,76776087835077566113988807),(616,29319882571365127322697757),(622,77380587629359778128920628),(625,132506789158952),(634,9224480046620204908676),(639,139104395829405),(642,9445881507351677247540),(649,37782510860102123085201440),(665,10537312308),(666,1071984270166769830),(668,83017289097269),(669,16711753840),(671,8523251547150365376647),(680,1031425481684066356),(689,140200014692404),(694,563017027187785773),(697,454917440850173957),(700,828760199582089268),(701,70126147159865127035174965),(709,1013425378704801844),(724,1108003719121903763),(725,38388006873148707509223452),(727,8523620411),(729,128108608659496),(730,436900847076114449),(732,132506789404712),(735,128108608430120),(737,7564011834922329342097),(738,132506789388328),(741,128108474212392),(742,572024229798363183),(747,9150666052579048063017),(751,70126147164355527891656745),(755,572019281995980887),(766,1085478023396909096),(768,20771479574223626224264158461368246276),(772,391853303446970375),(792,110510717607976),(803,572019281996030007),(811,121504558489629),(813,85768417280087),(815,140200551047221),(816,224308895670348),(830,76171514195260163503882292),(834,563012082338471968),(862,53332152868902),(868,8892362092100639424552),(880,309513120224685469469543284740),(882,4612140935872063709220),(885,4612140933120600080404),(889,314474552710833739215743172652),(892,100064081977441),(900,1153061708313116862),(901,454889953395261445),(918,309518863470797812551794163720),(924,213856219611140),(926,213858904293420),(927,218254266122244),(929,222652312633348),(930,1044961019980455988),(931,77077544414123640489361580),(932,70125113984550668424323112),(942,216057927548972),(944,217707194990636),(945,216060075294796),(946,222105241501740),(947,224854020571180),(950,508963389520404559),(951,1044949476249731207),(952,56630687965263),(955,3252549),(960,3318087),(961,119688342051743856322674717),(962,2576175541549990383711921367515199),(963,222657145061452),(964,217709342736460),(967,486444288650321940),(969,8449491560009442959410),(971,572025879736934496),(972,486444289657053225),(974,77380661380312226233655486),(977,33853944789819433645621292),(979,74356870835014338048311428),(981,2555860939762476901350322098241609),(982,9445588753034395418664),(987,702640714291093596),(991,2039910),(1012,846777896961876020),(1016,982955222269371850474635305001),(1020,9445818460256972906672),(1022,4501446956782230888501),(1023,12415565864),(1026,9445881510652964077758),(1028,138003139313814),(1029,7932671970977102880821),(1038,16980385846),(1042,123709487816756),(1062,118209782145156),(1069,309519165776192822588979085341),(1070,8781695141206379520040),(1071,4612194980714644955189),(1073,127008962027560),(1075,463922444504809545),(1076,69827377741886),(1077,69827377741879),(1080,463909248217432086),(1081,463922444504735766),(1082,69827377766455),(1084,572025879736934462),(1086,562979093835259945),(1087,69825297047574),(1090,109960826789897),(1091,140754468184116),(1093,34088551882774),(1094,47832917008437),(1098,69827377725500),(1099,1022420481855488052),(1100,115462211084421),(1103,250081419315593285390900969476),(1105,563005485335617581),(1106,15053106167432971141196),(1109,17114800180),(1113,314474552489441285133971152949),(1115,12416639016),(1116,12415582248),(1117,8338387735762541396008),(1118,1040449725517078678),(1120,63475394733309262709080116),(1121,571983915489803971482922762327),(1122,139102315061300),(1124,633901773785977887723682725940),(1126,1112492474402766900),(1129,30240126828564),(1130,9445872508951536042172),(1131,3320765255823988736044),(1135,103366442246196),(1136,10000318516),(1137,968384434159108228),(1138,1153060609606778932),(1142,1107989974219931700),(1143,4612240023311276949550),(1145,139102315061396),(1148,1139543212245459132),(1149,1031445274437066899),(1154,69825498669118),(1157,572019281996005438),(1158,14429528197),(1160,76171182117838041390874820),(1167,454892702644117542),(1168,32989040254996),(1172,68723436593172),(1174,20937876514619975096159613612529664041),(1175,135254830145686),(1177,1044961022799585444),(1178,125908712800453),(1180,9445746380121402744872),(1182,508960090515644448),(1184,4612140932571314167849),(1187,1040457421293019176),(1188,53332153090118),(1189,563012082606932016),(1191,32989040255012),(1194,103366375276596),(1196,137997232881726),(1198,572013781216280623),(1199,1085491217603944605),(1207,633901471333153050184327233708),(1208,9445881516150925041704),(1209,68727664648261),(1210,1040442018398281765),(1211,9445840983751056064552),(1212,8560194574892410216488),(1213,118210989957172),(1216,6936804524215376068660),(1218,9408947493954839863391),(1221,1040455223679312073),(1222,1112492474402897972),(1229,1044961022799282309),(1230,391851654649405462),(1232,572010485164728400),(1233,572025878662783005),(1235,69827377766462),(1236,77380661150554418940813350),(1238,55616048501530842670792756),(1240,16979828883),(1242,563017031214735452),(1243,563017031214342189),(1244,51682885550135),(1245,12415582260),(1248,8560226109437798293637),(1255,139103723774005),(1258,14765154356),(1260,1080994216388567092),(1261,14362534021),(1265,1040455223410835663),(1267,118210789040275),(1268,135254360244374),(1271,60480052568102),(1273,1139543209225363508),(1274,9445746376822331130013),(1275,13154541620),(1277,140200014569524),(1282,495452588557656105),(1284,69827377684535),(1285,1139528916379344948),(1289,68725651234869),(1290,69827377872990),(1292,572025879736918045),(1298,1085494519158644788),(1299,120960373202996),(1303,3800452665382795665449),(1307,1148519072331612326),(1310,88859811120687052333850660),(1311,69827377684542),(1312,9076843046387410083975),(1313,572025879736934494),(1314,572025879736991852),(1315,572025879736934455),(1319,69827377856604),(1322,8523224525002509566087),(1324,423386199030833174),(1325,463918595878494230),(1329,4612194981816908029997),(1331,34156213048129349400985616),(1332,69826370822199),(1334,508966136420106257),(1337,463926292795432998),(1339,131951059410985),(1341,140203907670193),(1343,51682885427219),(1351,68726725288027),(1352,69827377872958),(1363,222657480679500),(1372,4612194980714644938793),(1374,563009333827960868),(1375,508960089106317320),(1381,74357719596936201484238889),(1388,633898146455017629239802724478),(1392,122060220710935),(1397,69826371133495),(1401,508966138030661649),(1406,572019281996062790),(1410,8523595835),(1411,563012082741321796),(1414,15053106181727964635217),(1416,563003834994483255),(1418,68725651234845),(1420,508963389318750249),(1421,69827176046639),(1422,563012082606710829),(1423,37480832969667857997201452),(1426,4132331908230449299472),(1427,486444287844851717),(1428,127008492937417),(1430,1148550411634614473),(1437,59380540940324),(1441,572025875844210733),(1445,67625804152854),(1446,55531578957860),(1453,56631627014151),(1455,76171182117838041390915780),(1456,140754468692125),(1457,68726255132717),(1463,127008023060630),(1468,118203875909655),(1475,33854018585804027250196524),(1477,9445818437715709108369),(1481,968389382095954055),(1482,16711950519),(1486,1148550411634450633),(1488,8560329699926614810760),(1490,1026936177184374916),(1491,12685000756),(1494,74357129229057802105970834),(1495,69825498677277),(1501,906210194089666827543604756526),(1505,9445818436615929045137),(1506,981902929958609095),(1508,486444291670548557),(1511,68726725247067),(1515,136905372770487),(1517,7674750867053080666247),(1521,69827377619015),(1522,62128917241873),(1524,77078319244940828349309135),(1527,572025878663061551),(1541,15101305038),(1550,140204444491960),(1562,70126220870269782511984775),(1563,139104933036216),(1570,609138438975003851867372839078),(1571,9408924968812025708745),(1572,455617247499303311754627047497),(1574,563012082002665501),(1582,17114833053),(1586,463926290647785513),(1601,53332488675357),(1606,9445881521099398504670),(1610,463926291520200745),(1613,140754468831389),(1618,1062977070777835684),(1619,1108003719927685270),(1631,1108007568553951367),(1639,139102650998985),(1642,114905475432540),(1650,1153054010859249824),(1651,572025879736934487),(1654,1135039063399170237),(1661,8228180212511533465736),(1679,30829748465705265861550086),(1680,936859236700397701),(1681,423386197419933718),(1684,72241878047169870420320452),(1685,279807093639166693904405291014),(1687,9408924955616275120230),(1689,136905708413157),(1692,88859848212345678522023942),(1695,3800421132487614603286),(1697,123709689569481),(1698,423386197889835030),(1700,563017029805056045),(1701,53332622778385),(1707,572025878663061566),(1709,563012082607030308),(1711,1040432681274720431),(1714,125908511432852),(1717,463922444504588329),(1722,140204444410040),(1723,4686036006804967399511),(1724,572025879535558743),(1729,12416639028),(1732,125909182669001),(1733,1787970838340345860),(1743,3320765255824928448516),(1744,454892702778236933),(1745,77077913376036608451936413),(1747,454892702778335252),(1748,3800484190580187258921),(1754,132506252288157),(1757,572025878662610973),(1759,563003284634443793),(1760,572019281593180189),(1763,3984951635166512840726),(1764,9408884439712303276198),(1766,1144031959606591520),(1767,8523538487),(1768,563012082606833700),(1773,1459208065542299657),(1776,53332622811168),(1787,495452587550883862),(1799,9076870067985173766183),(1802,7674750865950549016711),(1805,139104395952302),(1807,463901001410486280),(1811,37783101318059662709833774),(1812,463901001746030614),(1833,4685936917166730846270),(1837,8560329705973458854023),(1839,34156250045217882449068076),(1841,4612194981816908029993),(1842,69827377856572),(1843,30829600855720029130375172),(1851,119989614280447733327347718),(1854,1062975421309026341),(1856,68723436593188),(1858,572013783632502857),(1859,1040449724913066167),(1861,68726724976693),(1866,62129789599789),(1869,563017031214809165),(1870,2535603291982257528956823393386540),(1876,53332622835741),(1878,140202833830071),(1879,56631426015279),(1881,508960090515800137),(1882,1031445274436993171),(1886,1076482913400971337),(1887,563012081197359145),(1888,508960090381541455),(1890,68726724984891),(1892,1819484489450373164),(1895,16980090932),(1896,8456732724),(1897,3320765255824928448533),(1907,9408695262138332397718),(1913,238715522013962260),(1916,9445881521099398504638),(1917,1153061709118423223),(1923,9445881518900173848699),(1928,27203708975712865108738092),(1929,141304357847136),(1936,563000534983155748),(1953,81372182396980),(1968,105011884302423),(1978,508963389318815791),(1982,62129655373872),(1984,14765416596),(2018,936859236700815369),(2024,130299040931876),(2027,9408884439714383716527),(2029,77380144830928721678827695),(2031,1130507972356915350),(2032,16949563708181030193928527322701692967),(2033,16980336836),(2040,16980353230),(2056,127008962584740),(2064,4989943235330579381096770515427401),(2078,17181909175),(2079,122601385541654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743073 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b4055c32f0559 0x2a4060c0230002 0x25c3e687d100c2 0x16bc2688bae80c3) (w 0x1f0432b8e1b03fe 0x42fc872b1936 0x4c3ec8061011a 0x88204bc0090f96)) (q (w 0x1f0439c85cd04aa 0x2c7c64d879f0d72 0xd5c1ad85e10bee 0x32542b0809b1676) (w 0x23404b87cf02a6 0x191404c872b0f9a 0x8c00987d90002 0x1f5c3e580610012))) (q (q (w 0x11dc0fa891e812f 0x293c25e87a30ce6 0x4bc59287870126 0x352c3b28a1507ba) (w 0x29c4d385150a26 0x4322808d008e 0x25c35980610046 0x243e580130fb2)) (q (w 0x94c18680f8811b 0x29c44a83e30f46 0x3043e082dd06ca 0x191404687cd00da) (w 0x25c35980610002 0x243e580130fb2 0x2f0c02081aa80c3 0x6ec3e0805b110a)))) (q (q (q (w 0x11416881df05b2 0x1a9401787cd0e56 0x243e580010752 0x1f5c0118061029a) (w 0x145409e8782805f 0x3bcc06480c70e7e 0x1f64030814d0136 0x1f2c00480230026)) (q (w 0x326c7e880a48083 0x1f3402087c109fa 0x53400080990e56 0x1f443eb802300c2) (w 0x187c50a402f805e 0x1d6433086e1031e 0x1b543a183030be6 0x15c02c82551a92))) (q (q (w 0x21f40f086b305b6 0xbc0ae8339056e 0x4c3ec8061039a 0xbe00480230f96) (w 0xc5418687f10ec1 0x6f451f85211412 0x1060048023005e 0x17843688cd50ccd)) (q (w 0x6f400081fb055a 0x1160048023005e 0x140c022845b0f99 0x197c53d87090f9e) (w 0xea431483b50e3e 0x11601784950002 0x95402b80591ccd 0x73419c82b703c2))))) (q (q (q (q (w 0x1f6435980410ada 0x8c01781bd008a 0x692020c7d10012 0x16b422784a5032e) (w 0x1d92022c71d0846 0x235a023cbef008e 0xacc17f805b0172 0x3a04379405786b2)) (q (w 0x1e1c023805702a6 0xdf4742820506b2 0x3bec75e8704808f 0x60c3e3869d1fbe) (w 0x1cc06d89a902f6 0xbc000871f0cbe 0xaca02bc0410046 0x1f419c802b00b6))) (q (q (w 0x3a141028359008e 0x15c3ec402b86fa 0xbc0de80410056 0x2400086450046) (w 0x5600a88348003 0x8e2f28bc90c99 0xae43188fb0019 0x542017c9e703ad)) (q (w 0x26c4006404188b2 0x11e23d88991726 0xe1a02bc0030029 0x1e0400f8d390c3e) (w 0x16e3ae87550eca 0x2292030c5cb1949 0x52c030406d89aa 0x142c3b8854a80c3)))) (q (q (q (w 0x2360a2820c80e7 0x42c293836107a9 0x311c5f48c0a812f 0xba04dc4e3000e) (w 0x82c08b402f8726 0x29635989b71572 0x13340a585e10805 0x29e5098e811d16)) (q (w 0x15942d889c10bbd 0xf7c6c540a9a022 0x21f433889b68173 0x25045a680328183) (w 0xb43e4403382a6 0x4437c40cb8002 0x1f3400480130fb2 0xc3420686f28023))) (q (q (w 0x1f473288690bde 0x145435980110fa2 0x2400987d90f9a 0x32c3e9800101c6) (w 0x33407b80c280fb 0x343da8b5b0112 0xc542fe874900b6 0x21a43e38035060e)) (q (w 0x443e8856110d6 0x1f240e780e309c6 0x1f643e685150002 0xb4400487cb0026) (w 0xb743e082d505b6 0x1f4c3e580cb00fa 0x1fe47f881228023 0x11ec00087c916de)))))) (q (q (q (q (q (w 0x253c2d7889e806b 0x32406381870312 0xd43e88921016a 0x145400087c101c6) (w 0x2400987d90626 0x386c7ed83d480b7 0x13fc39584fd16c2 0x1cac3e3805b00fb)) (q (w 0x240098249004a 0x1f5c00087c909c6 0x1f4c00880cb0f9a 0x27c3b0405b8f96) (w 0x2d40c3888b1b42 0x145418980350fa2 0x23e43e387cf04a2 0xb6412480250e56))) (q (q (w 0x43e487c105a6 0x1f5c00480130fb2 0x1f4c00880cb0f9a 0xd602d82d10f96) (w 0x1f5c01a824900f9 0x1f243e984e30022 0x32c3e540118002 0x172c2b282ee806b)) (q (w 0x2dc01487cf0fa2 0x43e480110c8a 0x2400987d908f6 0xae202dc7cb0f82) (w 0x329c1e084ad0082 0x3fc40358369178a 0x3bc5c9807b09ce 0x1914351801d116e)))) (q (q (q (w 0x1f5c23d87c90022 0x4c01a805b0092 0xd600087cb0012 0x1263e383130a71) (w 0x16e00480130589 0x16c5b7880b0fa1 0x43e480350f8e 0x1f2c00987d90022)) (q (w 0x12445e40358012 0x2e84318848313ce 0x16fc4c583931a86 0x1f2400480130fb2) (w 0x262024c7cb0002 0x1f6402487d10052 0x4400487cb0026 0x1bdc45c80868093))) (q (q (w 0x66434585350c26 0x1f3428a87c71176 0x2400987d90092 0x1f2c1c985bf0b12) (w 0x71a035c0010f92 0x1ac18980b502f6 0x43e485bf0726 0x1f6402487cd0a2a)) (q (w 0x1ae00487cb0026 0x1f5c18980470f8d 0x1ac3e880291216 0x1f2402487cd0a2a) (w 0x1f2c00987d90002 0x4601a80110012 0x1f3450480770f8d 0x273c3eb86450002))))) (q (q (q (q (w 0x39c01840358022 0xd428680270f8e 0x4400087c909c6 0x3be43628ad88063) (w 0x1c7c124865f173a 0x138c00880310fb2 0x1da018c0010f92 0x28243e340358002)) (q (w 0x6f43228035008f 0x25a01ac0090f9a 0xd43ec809b17d2 0x1f342308003000e) (w 0x138c00884950012 0xd601880010f92 0x1ed409f846f0371 0x741ee87c10e92))) (q (q (w 0x38c0de86b31346 0x1f4400087c909c6 0x4428680090062 0x1ff44594049806a) (w 0x1acc10285610f8e 0x14340de80e30092 0xd401887d10002 0xc12024c0090022)) (q (w 0x109c3e0866b0bc2 0xd440d3832b1b46 0x7438f8249116e 0xd401884e30d3a) (w 0x6f400087c9000e 0x4400480490fb2 0x10ec03988d680d7 0x1ed409d81f108de)))) (q (q (q (w 0x197c6d18b8b069e 0x86c3e0871f0492 0x228c03587c707fe 0x38c00381bd0ac2) (w 0x1f4401a80490fb2 0x43e484e30062 0x13d2018c0090022 0x218c6c48e5b0992)) (q (w 0x16fc2b2805d128e 0x22e462240358d42 0x1f3c2f18a450c26 0xa0400186ed006a) (w 0x2400881bd003a 0x1f242df80310fa6 0xd60cc86a10002 0xc401a80390fb1))) (q (q (w 0x157c757801e806b 0x172c1b3857f006e 0x29142f085e30f9e 0x21e43598615136e) (w 0x6f400087c90fa6 0xc401a87d10502 0xbd200fc0090022 0xe62f180bd018a)) (q (w 0x15ec694854f0e11 0xb7401c87cf06ce 0x83403c8d430f82 0x1f2424a87211d5a) (w 0x1f4c0de801d0002 0x240088031006a 0x1f0201ac01f0fb2 0x1f3c01c82dd00f2))))))) (q (q (q (q (q (q (w 0x7c3ec80350b96 0x43e480310fa6 0x7e0088009037a 0x13b43b7802b0af5) (w 0xd9c6c489111a86 0x2400880030aca 0xd600087c90b7e 0x83401cca090fb1)) (q (w 0x217c16e87c1028a 0xc43e980350f9e 0x240de80010f92 0xd600f87c70022) (w 0x2d0c4ae8e9b088d 0x1acc30a8a430bce 0x2412881bd10f2 0x13342bd87ce8093))) (q (q (w 0x1f0416e885b10be 0x43e4820d028a 0x2402487d9037a 0x7c3e380350fa2) (w 0x4401887d30f9a 0xb7404687c080bb 0x1742e587cf10be 0xd43e880490fb2)) (q (w 0x1f340de801f0f8e 0x2400880010f92 0x2ea00fc0310fa6 0xc143e0802b00ca) (w 0x24445af85e107ea 0xc42b283670afe 0x1f242df86cd003e 0x46c3ec402b8002)))) (q (q (q (w 0x43e485bf004e 0x9e00f802b0022 0x143c1ec8fe11119 0x3a2c01387c704a2) (w 0xac3e785e3163a 0x4400f80310fa6 0x184c4c240278b12 0x10e401189730a86)) (q (w 0x2a3c0ad8d9f09aa 0x15842f18b070ae2 0x8e34e801d0002 0xc1479085e100c1) (w 0x1ed2015c2dd09b2 0xac3e0874917ca 0x7401187cf0b96 0x1f6425380010f92))) (q (q (w 0x7c01387d11aee 0x8e00880310fa6 0x1a1426a84390265 0x3dd47458a8f11ae) (w 0x129c2b08a630bc6 0x99c300402b8fa6 0x52c00b8f751266 0x24844a78091018a)) (q (w 0x1f241b385cb04a2 0x1f1c01587cf0002 0x9c3e8801f0046 0x5e01887d30022) (w 0x61c2c6866f1d39 0xf644dc82eb093e 0xb6c16a80e70a1e 0x129c01187c7002e))))) (q (q (q (q (w 0xc43e980270fa2 0x440de8011003e 0x32c3e640118012 0x38c6da80aa802f) (w 0x5c3e581bd0022 0x1f3400087c90012 0x350c1b380a8803f 0x1f4c15287cf1b12)) (q (w 0x1f2c0de8011003e 0x43e48009002e 0xa43e940238f9a 0x5c3e581bd003e) (w 0x9e01187d10012 0x397c21883830115 0xf8c2698aa71c4e 0x8c3e886d70daa))) (q (q (w 0x1f0416e81470f6a 0x9c3ec820d028a 0x1f3c1b380370eca 0x1f3400087c9054a) (w 0x6f400f87d30182 0x2400880170f96 0x1e4c33886751632 0x8340a287c105ba)) (q (w 0x1f3c1b380270fb2 0x4400f87d3054a 0x2400b87cb037a 0x1f4400087c90f9a) (w 0x16d411940178046 0x1da45c38a3d0802 0x28c3ae87550e7a 0x28540a98e81007a)))) (q (q (q (w 0x7e00880170a2a 0x369c0bd80eb00fd 0x3c00c81b7001a 0x7c64a835d1bb6) (w 0x2e4c2f786d10a2a 0x1f2423d82ad03f6 0x1d9c3bd80170002 0xf40a98e810146)) (q (w 0x4c3ec80110f9e 0x5c37c82810012 0x243e580130fb2 0x240098024801f) (w 0x1543e040198002 0x1f1c46980c511e6 0x440a9847b0032 0x1f2c3e7800f0fae))) (q (q (w 0x1f4c00087c9000e 0x7c33986e4800f 0xb6c0a983cb0076 0x14341ee80010066) (w 0x6f435980170022 0x3732007c009000e 0x23c049872d027e 0x35e40e48777001e)) (q (w 0x3a0424a86ed17de 0x5c01982db02a6 0x1c0de80010022 0x3b4c3cc400f8012) (w 0x152c36886eb085e 0x4fc21d846f0a8e 0x1c7c5c587b50a1e 0xa0400e800f0fb2)))))) (q (q (q (q (q (w 0x1f0416881530fa6 0x4400b803305ba 0x2400381bd0002 0x1c7c53d834a801f) (w 0x1f4450487d90cbe 0x3c3e381ab18ca 0x4352803305a2 0x4400381bd0fa6)) (q (w 0x43e980e30012 0x401787c8800f 0x2400380130c8a 0x3c01487d0801f) (w 0x4400380a50f9e 0x2400987d9002e 0x4c3ec80170df2 0x243467d40198012))) (q (q (w 0x279c1678fe30a6e 0xe4c23d8e871652 0x5c29e80010f92 0x643eb80090026) (w 0x3f8c02083be803f 0x18541aa83750532 0x1f442eb8c9515fa 0x1f2435287cf003e)) (q (w 0x1f6432280170002 0x4400480070026 0x3200fc0190fae 0x2f142d480411a42) (w 0x35941b38fe300c6 0x1f4430a8299199e 0x1f24351801f001e 0x1f6432280170002)))) (q (q (q (w 0x4400480070026 0x3e3e580190fae 0x43e4805b16dd 0x165200cc00f0f96) (w 0x38a430a82ed16f2 0x1f1c00c87d10306 0x1f2c00987d9001e 0x3e0088009000e)) (q (w 0x1b456586491341 0x35e43e787670c26 0x5c05280d317de 0x1f244ba8e810182) (w 0x6f400880070002 0x2e200cc009001e 0x356c0e4878f164e 0x2ae42f18dd10416))) (q (q (w 0x1c00781bd0002 0x252200fc0110012 0x1d1c1e1847106ea 0x2d7c0b783f50042) (w 0x3f5c488857f0bbe 0x16c42b283672022 0x643ec801f0f9e 0x43e486a112ea)) (q (w 0x1c36680170c8a 0x2400781bd0022 0x24a406280a68033 0x240078367037a) (w 0x12f200fc0010f92 0x235c08f8473025a 0x8628785470ece 0x1d9c46b806d179d))))) (q (q (q (q (w 0x193c32682290872 0x7c00b84a70182 0x6f40038e630f9e 0x8e0088009001e) (w 0x1b43698b0d0a85 0x30401186190ece 0x398c3e7801f094e 0x6f400380190fa2)) (q (w 0x3c28780110012 0x1b40104023802e 0x862f4876711de 0x5fc2af8e7d0369) (w 0x178401082291632 0x1f3c1b3801f0046 0x643e88e63094e 0x30400b80010f92))) (q (q (w 0x4400781bd000e 0x6bc3e340018012 0x5c00881bd0002 0x60048007001e) (w 0x8142f88e8511ad 0x133c17e8290800f 0x5040574009899a 0x76400083fc801f)) (q (w 0x10640ca86c9126a 0x434f8565144a 0x16c45af82c88023 0x5e000856506ce) (w 0x3200cc3370019 0x33b410e88df1482 0x3fc43184ab07e2 0x5a434f85650b66)))) (q (q (q (w 0xa4a00fc0010ffe 0x2012010c6a3069a 0x8e27885c303d6 0x172c1ca80650789) (w 0x960008367090e 0x1f2c0b4872b08a9 0x299a013c0010006 0x29a474a8765001e)) (q (w 0x3e21f861501ea 0x3c3e885b30461 0x225c4c688e10f82 0x1ffc3e6827f0602) (w 0x9c3e980991d9e 0x1f2400987d902d2 0x1f5c00187cb004a 0x843e3400f8002))) (q (q (w 0x1f5c00187cb001e 0x191c3e8400f8002 0x1f4c3e680cf03ae 0x1f24071802d1aca) (w 0x400985690fb2 0x1f1c5c984868043 0x9e000847b0f92 0x9a014c0d702d9)) (q (w 0x19c46a40218042 0x1f643958ecf110e 0x2ca013c0010026 0xae1aa8abf00b2) (w 0x282c3e085151d51 0x9c3e9843f0056 0x9e00080130fb2 0x9c3e380291e85)))))))) (q (q (q (q (q (q (q (w 0x400780210fae 0x3c04c87cc801f 0x2c3d3400f80de 0x3e00787d48017) (w 0x3b3c15a872709b9 0x3e00087d7001e 0x3c010c4d9175d 0x72c0a38070804f)) (q (w 0x33943a281c50106 0x442e282490e6a 0x43ff802502d2 0x7c3cb87d08023) (w 0x9c3e680110fa6 0x1f2c3ff83330f82 0x5a4140800f0d9a 0x408640118002))) (q (q (w 0x36246a182c8803f 0x9600083670b96 0x8744c68a411301 0x3fc25583f113b2) (w 0x42013c5650b66 0xc1c04e40119b9e 0x3c43a87cc8053 0x106465f858a8057)) (q (w 0x140c1d787d10d3e 0x11ec007802b10d6 0xa22015c0010f96 0x140c1ba867515c2) (w 0x18541768a050b22 0x21d4007402f8306 0x27545d6892e8063 0x1f344f18c0b02c6)))) (q (q (q (w 0xbc3e8869f0062 0x1f2c23d802b0fa6 0x22015c0010502 0xf743e085ab0a66) (w 0x355c0868bef1af2 0x2600086b30a1a 0x3c0088a090055 0x10c47080188023)) (q (w 0x9243a281c50396 0x6600081690b8a 0x5a400786cd004d 0x28ba013c0010032) (w 0xddc788402b8a1e 0x128c6a2817d09aa 0x39c2878d231d66 0xbe21f8ebf009a))) (q (q (w 0xc632982291259 0xce4ce8e0f0515 0xd600081711335 0x25e43e084d90f6d) (w 0x172c3e987ff0666 0x3c2b487c901c6 0x1201bc00102d2 0x1f443e0843f1b7e)) (q (w 0x6401383330fa6 0x3c3e680370ffe 0x443ec80130f96 0x1600081690faa) (w 0x89200cc0250f91 0x1f44073837d207e 0x643ff80270e42 0x1f6400987cb000a))))) (q (q (q (q (w 0x1600087d50022 0x4c3e581830d79 0x60469540198fb2 0x143c35e82eb0946) (w 0x3ad4006402581ce 0x2bcc3da8c3511c2 0x15fc48885e107ea 0x15942d8803516be)) (q (w 0xd9c3e980190fa2 0x1b342b487c901c6 0x1f5400887cd000a 0x1f4200cc001001e) (w 0x4c3e5802b076a 0x1f4a013c3a90fb2 0x1f3400c8027005e 0x1f6400987cb001e))) (q (q (w 0x6600287d50022 0x29dc1ba8fc51c3d 0x834073814710e2 0x36243e88d430306) (w 0x1f240718367002e 0x1f2c00786cd0ad2 0x26a200bc7d90026 0x1f440c1837d0052)) (q (w 0xea43e580450e3a 0x1f2c0738d3e804f 0xbcc01140298026 0x1c8428281470a66) (w 0x146478840238002 0x128c18789730a3e 0x39c4ce83b11696 0x136c58a80308057)))) (q (q (q (w 0x5f4764402f8bd2 0x1d9a018c28b050e 0x1e1c0188309061e 0x134c07d4031879a) (w 0xbc018403588e6 0x39c75f802b06ee 0x8b42f58bba8057 0x1d8c01887a5039a)) (q (w 0xd401584350856 0x8c3e0802b81ce 0x44c3da80290fa2 0x6400b80270fa6) (w 0x1f6400987cb000a 0x16008800f0faa 0x1f2c008c4d90cb5 0xcca00bc7c10026))) (q (q (w 0x293a00cc0010ffe 0x9e2f4802389b6 0xa600087210a09 0xa8a017c0011375) (w 0xbc2a8801d109a 0x1f2c3e3825b0d46 0x1f1a01bc0050002 0x3854225403b800a)) (q (w 0x1544006804f0652 0x41e3403d9376 0x10400887c08083 0xec3e6800f0023) (w 0x350c01e4043806e 0x741b38d8913ee 0xf6000825b0f92 0x164c339852110cd)))))) (q (q (q (q (q (w 0x158c22587d902f6 0x405f87d106fa 0x28dc29087d8808b 0x19cc2c9817b1376) (w 0x11406d887314b6 0x10c01e87d106fa 0x1401d80bf04b6 0x1e12002c001006e)) (q (w 0x9c3598a3f006a 0xde34a8d32804f 0x22aa01dca470f7d 0xec3ec403d8002) (w 0x1f1c01b87d3007a 0xde3e58005001e 0xee00084f1144d 0x1400786cd0cf9))) (q (q (w 0x22ac01c40438002 0xdc0008005001e 0x145eb800f8f8e 0x1f2c0058142806f) (w 0xaac12d85510d2e 0x2e0078001000a 0x1415580430f91 0x5ec4d440398002)) (q (w 0x743ec829d0e36 0x1a5c3df87d303ba 0xe400282ab04b6 0x3c01b800b0002) (w 0x2c10487cc8017 0x16002800f0502 0x9e2005c00104f5 0x415a400f8002)))) (q (q (q (w 0xe60008d82806f 0x9f2021c00105e1 0x413f40458002 0x13600085328093) (w 0x972027c00104b5 0x476740558002 0x16e00087fe80b3 0x158a02ec001174d)) (q (w 0x42bc40618002 0x19e00088c480c7 0x23b2035c0011191 0x44aa406d8002) (w 0x1c600083f280df 0x2392039c0010fd1 0x44bd40798002 0x1f6000898c80f7))) (q (q (w 0x3b4203fc0011359 0x47a140878002 0x22e00088cc8113 0x2092046c00105c1) (w 0x44ea408f8002 0x24e00088de8123 0x238204bc00113f5 0x4034409b8002)) (q (w 0x27600089f280d3 0xd02051c0010601 0x417940a58002 0x2a60008100814f) (w 0x582055c00102cd 0x43d640af8002 0x2de00084648167 0x230205cc001047d))))) (q (q (q (q (w 0x44bb40bb8002 0x28600080a0817b 0x34205fc0010699 0x27c22140018002) (w 0x3e053800e813f 0x51449c821506a5 0x32060c721014e 0x1f5a039c09300e6)) (q (w 0x28c3e380c390ea 0x1832051c05b0082 0x16403c86e90e56 0x33ec7f840c5800a) (w 0x1f405780c50912 0x27a425788090116 0x16404988e30c62 0x118a03ec07b00b6))) (q (q (w 0x2bc0e1408b80b6 0x312063c05b047a 0x31c28a84cd12b2 0x3403e804b0a8e) (w 0x24c03d8ccf0c62 0xc4c28a805b00b2 0x28c3e0813d0f8e 0x1ac4266807880f7)) (q (w 0x1f4c39586f5175e 0x4f403d87c9127a 0x28c3e085150626 0x2ac02440798f8e) (w 0x24c04d8049801a 0x1ec050807880f7 0x1e602d87d700b2 0x1f603281930115)))) (q (q (q (w 0x28c3e0802100f1 0x1e605780828043 0x3a024c0930091 0x843e6400f809a) (w 0x30c23d80668043 0x10a414840678f82 0x2dbc3e48de11b82 0x36c0c1817d0fa2)) (q (w 0x2bac43f8905016a 0x19c28a813d0626 0x26c6dd808880cf 0xa7c3e0813d01da) (w 0x13c351801d0082 0x8403387c7005e 0x762010c7cb0f9a 0x124057805500fa))) (q (q (w 0x13400c80a7001e 0xc1c729404980b6 0x18e031817480cf 0x207a03ec1bd0fa9) (w 0x1f40104083815a 0x2263468ba480fb 0x1f1c0348c490011 0x3c05580888013)) (q (w 0x1402d8019009a 0x22e6e780208113 0x1f4045802f0011 0x19c1a540098042) (w 0xdc2868059013a 0x1e2033c7310f7e 0x924210896f03a6 0x1f5c6bc86131b52))))))) (q (q (q (q (q (q (w 0xdc029828100ce 0x1439887cf0f7e 0x1a5c00e902080cf 0x1f3c03387c7009e) (w 0x87c01b87bf0fa6 0x260048021000a 0x143452a81a31185 0x2152033c039009e)) (q (w 0xc039806700be 0x13c01c87d700b2 0x8424a808b0106 0x1ac61b405f8012) (w 0x19143eb80590e4e 0x2402f8005006e 0x1f0402080468013 0x1f340048021003e))) (q (q (w 0x53c5a682e28013 0x1f3a00fc7610f12 0x2c423c4021800a 0x1e2412b8b11050e) (w 0x15840ea83f90de6 0x21a428d85230d66 0xc9405940598626 0x1643e840438086)) (q (w 0x2a44309896f0b72 0x10c18980990d9a 0x2439a82810492 0x27a021c0050dda) (w 0x7340be8b1b0e16 0xc4c01082910f12 0x19e04787c080bf 0x242f78a4f09b6)))) (q (q (q (w 0x146c02c805e80d7 0xc4c4358a910a46 0x1f4c021806b0d66 0x843e580090132) (w 0x11ec04d80ba8087 0x7414e806d0096 0x1f1c017804f0d46 0x2404c86b30086)) (q (w 0x8ec4fa40438f96 0x16c39a8145014e 0xe44af404b8492 0x17e397903c80b3) (w 0x1a035c0850011 0x1ed473287d1086e 0x2f401f82d10d42 0xc1c3e3834b00ee))) (q (q (w 0x28fc5048b05092e 0x12c12487c10a42 0x2401081bd0e6a 0x1e3ea805b0086) (w 0x14f401fc0570fad 0x4e4004404b892a 0x1b6346807080af 0x10c038c04b0011)) (q (w 0x8e2f7802280ef 0x1e603b80470085 0x1f62b083f90de5 0x347c0aa8573036d) (w 0x3941fc87650e86 0x1274251867308ea 0xd403e829117c6 0x148424b8b05142a))))) (q (q (q (q (w 0x8402180230502 0x2403c80590f82 0x5d2003c077000e 0x4ac000804503e6) (w 0x1f52000c005009a 0x18c0054007800e 0x4d4003400b800a 0x14ec53987c88047)) (q (w 0x1efc0c180430042 0x17c3e38023000e 0x4e2003c009000e 0x1b400740238096) (w 0x10e00280a709e2 0x2072003c0070fa5 0x11600487d700d6 0x840048a1900cd))) (q (q (w 0x2172025c007008a 0x16c03d80430b7e 0x1a3401d4043828a 0x1f8c0a280430002) (w 0x184c30a8a191072 0x399452284cd05a2 0x20dc2f18009149e 0x1402280070096)) (q (w 0xea021c0710077 0x2022c043008e 0x602681451f02 0x1043f380d3004d) (w 0xec00480070a7a 0x9e00280450086 0x2864020c0410f81 0x10c0038027008a)))) (q (q (q (w 0x10e504803a804f 0x605384f10001 0x4a2021c04300d5 0x14c01b881b19ce) (w 0x2429e8043103e 0xde013803b000e 0x1ea021c02700ad 0x339c01d4045817e)) (q (w 0x14fa003c0070086 0x357c02e80731ec2 0x10c01b804f0072 0x9c00388550076) (w 0x1c5ca8008800f 0x4c3ec4007806e 0x1f62004c0070f96 0x6c59d4027800e))) (q (q (w 0x6e2f18b070eda 0x2cc03280b90631 0x1f2427180b700f6 0xde124871f00b6) (w 0x9a01dc0490111 0x371a01bc7d3006e 0x64073814b0a1e 0x1f3c3e385e3002e)) (q (w 0x10e00280030fae 0x1a340a583bd00fd 0x16c0078019009a 0x9c0218008808f) (w 0x5a021c7d5006e 0x1f2c00187d70112 0x5e1d480270026 0x6434380af0765)))))) (q (q (q (q (q (w 0x6602d800f014e 0x5e02180170fa9 0x10e3d5851f10e5 0x9c060803b1085) (w 0x10dc021403b80b6 0x1ed43e880e7006a 0x1c3e787c70f82 0x1f340148971000a)) (q (w 0x3c4c02d80130f96 0x1f5c01d87d3004e 0x4c3e58003006e 0xde3ea8017004e) (w 0x20fa01dcc4d0151 0x317406087d7008e 0x10e002805b004e 0x52023c0170f99))) (q (q (w 0x136c01d40158046 0xd42b0801b1eea 0x26d431a8f068047 0x1a642668c0b0a9e) (w 0x1446e48094806b 0x340cd83970432 0xd405280910c62 0x1f2401187d10b7e)) (q (w 0x8e35a89b4801b 0x1f0410680f30019 0x8439080130f92 0x1f1c02d80290012) (w 0x5c0218047002a 0x360138013006e 0x296200ac2d71d89 0x39c00a88d70a3e)))) (q (q (q (w 0x2d8c115803b09a6 0xa43da8a6d086e 0x178c3e387cd0f82 0xfc02d80090042) (w 0x9c009800d0086 0x8a006c037002e 0x343ea401789a6 0x1a7404b8044801b)) (q (w 0x36013800d116e 0x101c00780550031 0x3e006871b0d22 0x101c6ba8c830f95) (w 0x3c3e084d9001a 0x1f340138007010e 0x101c60e8026801f 0x34ba006c00d001e))) (q (q (w 0x128c6b5817b06ea 0x24073850f0d7a 0x1f4c3ea87c9001a 0x87c3e387cd004e) (w 0xc1c3ce400f80d2 0x60c6fb828b0c26 0x1f1c59687d101ce 0x3401687cb0e3a)) (q (w 0xd845ed80f08033 0x5ec1ba83d51dce 0x15844f7858f0a4e 0x1f4430980910aa6) (w 0x1304109879d1816 0x1c7400c804f003a 0x1f3c3e9802d08c2 0x1400780270f92))))) (q (q (q (q (w 0x19cc73b801e801f 0x29fc18483770cde 0xbac6a284a3093e 0x1af4073850f02fa) (w 0xc3eb800d0c12 0x4c3e687cb0033 0x7600287cf0f8e 0x3c00e803d0fa9)) (q (w 0x443eb401d804e 0x4c3e687cb0006 0x40f2008c01d004e 0x7400887d50e2e) (w 0x26c0054011804e 0x2e030809713b6 0xca008c0110fa5 0x32343848683060e))) (q (q (w 0x1f5200ec6290d32 0x9c3e580090102 0x3514281801c8013 0x1f4422d830701ce) (w 0x24006871d1b52 0x9c3e783a90f8e 0xe40054009800a 0x13c1ed87d50026)) (q (w 0x4400780270012 0x92004c7d3001a 0x178c3e68a8f0036 0x4c3e580030fae) (w 0x1f1c3e78009004e 0x3e002800d0faa 0x8b411486b70119 0x13544a589b50db6)))) (q (q (q (w 0x1f5c2f1800f0872 0x1f3c00487cd0006 0x1f5401380130f96 0x1f5c13a8005001a) (w 0x9c00987cb0006 0x1ba007c7cd0faa 0x2af436d814b05a2 0x178c007804109b2)) (q (w 0x243e680030fae 0x9c00987cb0f9e 0x1f3a007c0050faa 0x4c3e587cd0032) (w 0x1400780270faa 0x3b0433684b28023 0x136400a83ef136a 0x8a400887c70082))) (q (q (w 0x2a3c007843f1296 0xc3eb85e30f9a 0x1f5401380130f96 0x1400687cf0012) (w 0x46000800c801f 0xc40a782df00e9 0x1ed47be8653087a 0x51c073801714ee)) (q (w 0x1f2400887c1041a 0xc3eb85e30c8a 0x9c00987cb001e 0x343e787d50012) (w 0x43e04011800a 0x446d4802b001a 0x1f2c00780030fae 0x1f5400480270026))))))))) (q (w 0x14003800d0f9e 0x9c017800a8003 0x400687c7009e 0xf401387d50026) (w 0x4e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h12 h28 h44 h52 h58 h59 h64 h76 h79 h96 h106 h108 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3919 u12 12) u76 76) u79 79)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743073 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4032,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1130 21),(R u37 Z1960 37),Z2794⟩,⟨Z293,Z1341,(R u121 Z2102 121),(R u121 Z2938 121)⟩,⟨(R (R Z665 u69 69) u79 79),Z1545,Z2379,Z3257⟩,⟨Z944,Z1775,(R Z2589 u122 122),Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4063,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1171 85),(R u101 Z1999 101),Z2824⟩,⟨Z404,Z1391,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3040 121)⟩,⟨Z710,Z1592,(R u15 Z2401 15),(R u96 Z3300 96)⟩,⟨Z981,(R Z1813 u97 97),Z2641,Z3816⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4134,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 Z1222 96),Z2029,(R Z2856 u117 117)⟩,⟨(R u65 Z449 65),(R u85 Z1475 85),(R u101 Z2310 101),(R u121 Z3137 121)⟩,⟨Z792,(R u96 Z1647 96),Z2450,Z3322⟩,⟨Z1035,(R Z1866 u108 108),Z2684,(R (R Z3918 u12 12) u76 76)⟩⟩,⟨⟨⟨Z173,Z4165,Z173,Z173⟩,(R u121 Z1274 121),Z2054,Z2906⟩,⟨Z528,(R Z1521 u32 32),(R u106 Z2356 106),Z3204⟩,⟨Z920,(R u106 Z1749 106),(R u57 Z2490 57),Z3521⟩,⟨(R u21 Z1080 21),(R u37 Z1911 37),Z2753,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4042,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1141 21),(R u37 Z1971 37),Z2798⟩,⟨(R u15 Z305 15),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u106 Z2161 106),(R u121 Z2942 121)⟩,⟨Z671,(R u15 Z1565 15),(R u15 Z2386 15),Z3261⟩,⟨Z956,(R Z1788 u33 33),Z2594,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4106,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1189,Z2016,Z2837⟩,⟨(R u1 Z411 1),Z1422,Z2214,(R Z3100 u122 122)⟩,⟨Z721,(R u96 Z1634 96),Z2413,Z3304⟩,⟨(R Z988 u81 81),Z1818,Z2645,Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4140,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1226 96),Z2042,Z2869⟩,⟨Z476,(R u85 Z1488 85),(R u101 Z2322 101),(R u121 Z3150 121)⟩,⟨(R (R Z825 u76 76) u79 79),(R u96 Z1653 96),(R (R Z2459 u64 64) u176 176),Z3351⟩,⟨Z1040,(R Z1870 u108 108),Z2688,(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨Z180,Z1305,Z2058,Z2910⟩,⟨Z532,(R u96 Z1530 96),(R u106 Z2362 106),(R Z3209 u122 122)⟩,⟨Z924,(R u106 Z1753 106),Z2541,Z3545⟩,⟨(R Z1102 u150 150),(R u101 Z1933 101),Z2767,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4049,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1154 u151 151),(R u101 Z1985 101),(R Z2804 u117 117)⟩,⟨(R (R Z347 u69 69) u79 79),Z1372,(R (R u106 Z2168 106) u122 122),(R u121 Z3026 121)⟩,⟨Z683,Z1571,Z2390,Z3292⟩,⟨Z967,Z1798,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3689⟩⟩,⟨⟨⟨Z88,Z4112,Z88,Z88⟩,(R Z1203 u32 32),Z2021,Z2841⟩,⟨(R u1 Z421 1),Z1429,(R Z2219 u108 108),Z3105⟩,⟨(R u15 Z730 15),(R u96 Z1638 96),Z2425,(R u96 Z3308 96)⟩,⟨Z995,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2676,Z3866⟩⟩,⟨⟨⟨Z139,Z4147,Z139,Z139⟩,(R u57 Z1239 57),Z2046,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z502,Z1500,Z2333,Z3178⟩,⟨Z897,(R u96 Z1657 96),Z2470,Z3491⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1891 101),Z2692,(R (R Z3933 u12 12) u76 76)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z1313 u58 58) u154 154),Z2064,(R u57 Z2925 57)⟩,⟨(R (R Z560 u76 76) u79 79),(R u96 Z1537 96),(R u106 Z2368 106),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z929,(R u106 Z1758 106),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3602⟩,⟨(R u85 Z1107 85),(R u101 Z1937 101),Z2771,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4057,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1166 85),(R u101 Z1995 101),Z2813⟩,⟨Z370,Z1384,Z2185,(R u121 Z3036 121)⟩,⟨Z690,(R u96 Z1583 96),(R u15 Z2395 15),Z3296⟩,⟨Z971,Z1808,Z2630,Z3756⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4126,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u96 Z1216 96),Z2025,Z2851⟩,⟨(R u65 Z441 65),(R Z1444 u76 76),Z2276,(R u57 Z3117 57)⟩,⟨(R (R u15 Z746 15) u143 143),(R u96 Z1642 96),(R Z2433 u79 79),Z3317⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2680,Z3900⟩⟩,⟨⟨⟨Z157,Z4153,Z157,Z157⟩,(R u57 Z1251 57),Z2050,Z2889⟩,⟨(R Z506 u76 76),Z1517,Z2345,(R (R Z3183 u58 58) u190 190)⟩,⟨Z901,Z1725,Z2485,Z3505⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1906 37),Z2696,(R (R Z3939 u12 12) u76 76)⟩⟩,⟨⟨Z264,(R Z1337 u122 122),(R (R Z2086 u33 33) u42 42),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u15 Z621 15),(R u96 Z1541 96),(R u106 Z2372 106),Z3240⟩,⟨(R Z934 u81 81),Z1771,Z2580,Z3639⟩,⟨(R u85 Z1111 85),(R u101 Z1941 101),Z2790,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4033,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1131 21),(R u37 Z1961 37),Z2795⟩,⟨(R Z295 u69 69),Z1358,(R u121 Z2106 121),(R u121 Z2939 121)⟩,⟨(R (R Z666 u69 69) u79 79),Z1546,Z2382,Z3258⟩,⟨Z945,Z1782,(R Z2591 u122 122),Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4064,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1180,(R u101 Z2000 101),(R Z2829 u53 53)⟩,⟨Z405,Z1392,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3041 121)⟩,⟨Z718,Z1597,(R u15 Z2402 15),Z3301⟩,⟨Z982,(R Z1814 u97 97),Z2642,Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4137,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1223 96),Z2030,(R Z2858 u117 117)⟩,⟨Z455,(R u85 Z1478 85),(R u101 Z2311 101),(R u121 Z3138 121)⟩,⟨(R u96 Z817 96),(R u96 Z1649 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3325⟩,⟨Z1036,Z1867,Z2685,(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨⟨Z174,Z4166,Z174,Z174⟩,(R u121 Z1277 121),Z2055,Z2907⟩,⟨(R u15 Z529 15),(R Z1524 u32 32),Z2358,(R Z3205 u122 122)⟩,⟨Z921,Z1750,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3522⟩,⟨(R u21 Z1081 21),(R u37 Z1913 37),Z2764,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4043,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1142 21),(R u37 Z1972 37),(R Z2800 u117 117)⟩,⟨(R u15 Z309 15),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z2943 121)⟩,⟨Z672,Z1566,Z2387,Z3262⟩,⟨(R Z957 u17 17),(R Z1791 u33 33),Z2607,Z3666⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4107,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1192,Z2017,Z2838⟩,⟨(R u1 Z414 1),Z1424,Z2215,(R (R Z3101 u108 108) u122 122)⟩,⟨Z723,(R u96 Z1635 96),Z2414,(R u96 Z3305 96)⟩,⟨Z989,Z1819,Z2646,Z3824⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4141,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1228 96),Z2043,Z2875⟩,⟨(R (R Z481 u12 12) u42 42),(R u85 Z1490 85),Z2325,(R Z3155 u117 117)⟩,⟨Z883,(R u96 Z1654 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3352⟩,⟨Z1041,(R u37 Z1879 37),Z2689,(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨Z183,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2061,Z2911⟩,⟨Z554,Z1532,Z2365,(R Z3210 u122 122)⟩,⟨Z925,Z1754,Z2551,Z3546⟩,⟨(R u85 Z1103 85),(R u101 Z1934 101),Z2768,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4053,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1156 85),(R u101 Z1986 101),Z2806⟩,⟨(R (R Z348 u69 69) u79 79),Z1373,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u121 Z3027 121)⟩,⟨Z684,(R u15 Z1572 15),(R u15 Z2391 15),Z3293⟩,⟨Z968,Z1799,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3701⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4113,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1206 u32 32),Z2022,Z2842⟩,⟨(R u65 Z434 65),(R u96 Z1431 96),(R Z2220 u108 108),(R u57 Z3106 57)⟩,⟨(R u15 Z731 15),(R u96 Z1639 96),(R Z2430 u79 79),(R u96 Z3309 96)⟩,⟨Z1001,(R (R Z1841 u52 52) u164 164),Z2677,Z3868⟩⟩,⟨⟨⟨Z141,Z4150,Z141,Z141⟩,(R u57 Z1242 57),Z2047,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u106 Z503 106),Z1506,Z2339,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z898,(R u96 Z1658 96),(R Z2482 u108 108),Z3495⟩,⟨(R u85 Z1060 85),(R u101 Z1895 101),Z2693,(R (R Z3936 u12 12) u76 76)⟩⟩,⟨⟨(R Z191 u76 76),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 Z2076 57),(R u57 Z2926 57)⟩,⟨(R (R Z561 u76 76) u79 79),(R u96 Z1538 96),Z2369,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z930 u81 81),(R Z1761 u97 97),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3613⟩,⟨(R u85 Z1108 85),(R u101 Z1938 101),Z2773,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4058,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1167 85),(R u101 Z1996 101),Z2814⟩,⟨Z400,Z1388,Z2188,(R u121 Z3037 121)⟩,⟨(R Z692 u142 142),(R u96 Z1584 96),(R u15 Z2398 15),(R u96 Z3297 96)⟩,⟨Z972,Z1809,Z2632,Z3773⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4131,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u96 Z1217 96),Z2026,Z2852⟩,⟨(R u65 Z443 65),(R u21 Z1449 21),(R u37 Z2278 37),(R u57 Z3118 57)⟩,⟨Z777,(R u96 Z1644 96),(R Z2434 u79 79),Z3318⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1850,Z2681,Z3901⟩⟩,⟨⟨⟨Z160,Z4162,Z160,Z160⟩,(R u121 Z1265 121),Z2051,Z2898⟩,⟨Z512,Z1518,Z2349,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z903,Z1728,(R Z2486 u108 108),Z3506⟩,⟨Z1076,(R u37 Z1907 37),Z2697,Z3943⟩⟩,⟨⟨Z284,(R Z1338 u122 122),(R u121 (R u106 Z2093 106) 121),(R u121 Z2935 121)⟩,⟨(R u15 Z622 15),(R u96 Z1542 96),(R u106 Z2373 106),Z3247⟩,⟨Z936,Z1772,Z2583,Z3641⟩,⟨(R u85 Z1112 85),Z1957,Z2791,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4038,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1133 21),(R u37 Z1969 37),Z2796⟩,⟨(R Z296 u69 69),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2109 121),(R u121 Z2940 121)⟩,⟨(R (R Z668 u69 69) u79 79),Z1551,Z2383,Z3259⟩,⟨Z946,Z1785,(R Z2592 u122 122),Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4104,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1182,Z2009,(R Z2830 u53 53)⟩,⟨Z406,Z1393,Z2209,Z3052⟩,⟨Z719,(R Z1605 u79 79),Z2409,Z3302⟩,⟨(R Z983 u81 81),(R Z1815 u97 97),Z2643,Z3820⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4138,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1224,Z2031,Z2859⟩,⟨Z459,(R u85 Z1481 85),(R u101 Z2316 101),(R u121 Z3143 121)⟩,⟨(R u96 Z819 96),(R u96 Z1650 96),(R (R Z2457 u44 44) u176 176),Z3327⟩,⟨Z1037,(R Z1868 u108 108),Z2686,(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨⟨Z177,Z4167,Z177,Z177⟩,(R Z1282 u81 81),Z2056,Z2908⟩,⟨(R u15 Z530 15),(R u96 Z1527 96),Z2359,(R Z3206 u122 122)⟩,⟨Z922,Z1751,(R u121 Z2516 121),Z3524⟩,⟨(R u21 Z1083 21),(R Z1931 u166 166),Z2765,Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4046,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1143 21),(R u37 Z1974 37),(R Z2802 u117 117)⟩,⟨Z332,Z1369,(R (R (R u106 Z2166 106) u108 108) u122 122),(R u121 Z2944 121)⟩,⟨Z674,(R u15 Z1569 15),Z2388,Z3263⟩,⟨(R Z959 u17 17),Z1796,Z2613,Z3668⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4110,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1195,Z2019,Z2839⟩,⟨(R u1 Z415 1),(R u96 Z1425 96),(R Z2217 u108 108),(R (R Z3102 u108 108) u122 122)⟩,⟨(R u15 Z725 15),(R u96 Z1636 96),Z2416,(R u96 Z3306 96)⟩,⟨Z990,Z1825,Z2674,Z3825⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4144,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1231,Z2044,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u106 Z492 106),(R u85 Z1493 85),Z2329,Z3158⟩,⟨Z894,(R u96 Z1655 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3412⟩,⟨(R u21 Z1044 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2690,(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨Z186,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2062,(R u57 Z2923 57)⟩,⟨Z558,Z1533,(R u106 Z2366 106),Z3211⟩,⟨Z927,(R u106 Z1755 106),Z2560,Z3551⟩,⟨(R u85 Z1104 85),(R u101 Z1935 101),Z2769,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4055,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1157 85),(R u101 Z1987 101),Z2811⟩,⟨(R (R Z350 u69 69) u79 79),Z1374,Z2170,(R u121 Z3028 121)⟩,⟨Z685,(R u15 Z1573 15),(R u15 Z2392 15),(R u96 Z3294 96)⟩,⟨Z969,Z1800,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3742⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4124,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u96 Z1213 96),Z2023,Z2849⟩,⟨(R u65 Z437 65),(R u96 Z1433 96),(R Z2221 u108 108),(R u57 Z3111 57)⟩,⟨(R u15 Z734 15),(R u96 Z1640 96),(R Z2431 u79 79),(R u96 Z3310 96)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2678,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨Z147,Z4151,Z147,Z147⟩,(R u57 Z1245 57),Z2048,Z2886⟩,⟨(R u106 Z504 106),Z1507,Z2343,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z899,Z1712,(R Z2483 u108 108),Z3500⟩,⟨(R u85 Z1062 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2694,(R (R Z3937 u12 12) u76 76)⟩⟩,⟨⟨Z261,Z1328,(R u57 Z2080 57),(R u57 Z2927 57)⟩,⟨(R (R Z563 u76 76) u79 79),(R u96 Z1539 96),Z2370,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z932 u81 81),Z1765,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3632⟩,⟨(R u85 Z1109 85),(R u101 Z1939 101),(R Z2776 u53 53),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4061,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1168 85),(R u101 Z1997 101),Z2815⟩,⟨Z402,Z1389,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3038 121)⟩,⟨(R Z694 u142 142),(R u96 Z1586 96),Z2399,Z3298⟩,⟨Z979,Z1810,Z2636,Z3774⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4132,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z1219 96),Z2027,(R Z2853 u117 117)⟩,⟨(R u65 Z446 65),(R u21 Z1452 21),(R Z2299 u173 173),(R u57 Z3124 57)⟩,⟨(R u15 Z781 15),(R u96 Z1645 96),Z2435,Z3319⟩,⟨Z1027,Z1851,Z2682,Z3910⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4163,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u121 Z1268 121),Z2052,Z2899⟩,⟨(R u15 Z524 15),Z1519,(R Z2351 u42 42),Z3192⟩,⟨(R Z904 u17 17),(R (R Z1734 u33 33) u42 42),(R Z2487 u108 108),Z3517⟩,⟨(R u21 Z1077 21),(R u37 Z1908 37),Z2698,Z3944⟩⟩,⟨⟨Z287,(R Z1339 u122 122),(R u121 (R u106 Z2096 106) 121),(R u121 Z2936 121)⟩,⟨Z650,Z1543,(R u106 Z2374 106),Z3252⟩,⟨Z941,Z1773,Z2586,Z3644⟩,⟨Z1128,Z1958,Z2792,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4041,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1140 21),(R u37 Z1970 37),Z2797⟩,⟨(R Z298 u69 69),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u106 Z2152 106),(R u121 Z2941 121)⟩,⟨(R (R Z670 u69 69) u79 79),Z1553,Z2385,Z3260⟩,⟨Z954,(R Z1787 u33 33),(R Z2593 u122 122),Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4105,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1188,Z2011,(R Z2832 u53 53)⟩,⟨(R u1 Z408 1),(R u96 Z1421 96),Z2213,(R (R Z3099 u108 108) u122 122)⟩,⟨Z720,(R u96 Z1633 96),Z2411,(R u96 Z3303 96)⟩,⟨(R Z985 u81 81),(R Z1817 u97 97),Z2644,Z3821⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4139,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u96 Z1225 96),Z2035,Z2862⟩,⟨Z465,(R u85 Z1482 85),(R u101 Z2317 101),(R u121 Z3144 121)⟩,⟨(R u96 Z823 96),(R u96 Z1651 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3328⟩,⟨Z1039,(R Z1869 u108 108),Z2687,(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨Z179,Z1288,Z2057,Z2909⟩,⟨(R u15 Z531 15),(R u96 Z1529 96),(R u106 Z2361 106),(R Z3207 u122 122)⟩,⟨Z923,(R u106 Z1752 106),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3525⟩,⟨(R u21 Z1085 21),(R u101 Z1932 101),Z2766,Z3953⟩⟩⟩,⟨⟨⟨⟨Z35,Z4047,Z35,Z35⟩,(R u21 Z1144 21),(R Z1983 u167 167),(R Z2803 u117 117)⟩,⟨Z336,Z1370,(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨Z678,(R u15 Z1570 15),(R u15 Z2389 15),Z3291⟩,⟨(R Z962 u17 17),Z1797,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3670⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4111,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1201,Z2020,Z2840⟩,⟨(R u1 Z420 1),(R u96 Z1427 96),(R Z2218 u108 108),(R (R Z3104 u108 108) u122 122)⟩,⟨(R u15 Z727 15),(R u96 Z1637 96),Z2420,Z3307⟩,⟨Z992,Z1831,Z2675,Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4146,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1235,Z2045,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u106 Z495 106),Z1496,Z2332,Z3167⟩,⟨Z896,(R u96 Z1656 96),Z2465,Z3415⟩,⟨(R u21 Z1046 21),(R u101 Z1889 101),Z2691,(R (R Z3932 u12 12) u76 76)⟩⟩,⟨⟨(R Z188 u76 76),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2063,(R u57 Z2924 57)⟩,⟨(R (R Z559 u76 76) u79 79),Z1536,(R u106 Z2367 106),Z3231⟩,⟨Z928,(R u106 Z1756 106),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3598⟩,⟨(R u85 Z1106 85),(R u101 Z1936 101),Z2770,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4056,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1159 85),(R u101 Z1988 101),Z2812⟩,⟨(R (R Z352 u69 69) u79 79),Z1375,Z2183,(R u121 Z3029 121)⟩,⟨Z687,(R u96 Z1580 96),Z2394,Z3295⟩,⟨Z970,Z1801,Z2626,Z3746⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4125,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1215,Z2024,Z2850⟩,⟨(R u65 Z440 65),(R u96 Z1438 96),Z2222,(R u57 Z3112 57)⟩,⟨(R u15 Z736 15),(R u96 Z1641 96),(R Z2432 u79 79),Z3311⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2679,Z3896⟩⟩,⟨⟨⟨Z151,Z4152,Z151,Z151⟩,(R u57 Z1248 57),Z2049,Z2888⟩,⟨(R u106 Z505 106),Z1510,Z2344,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z900,Z1724,(R Z2484 u108 108),Z3501⟩,⟨(R u85 Z1066 85),Z1905,Z2695,(R (R Z3938 u12 12) u76 76)⟩⟩,⟨⟨Z262,(R Z1336 u122 122),(R u57 Z2083 57),(R u57 Z2928 57)⟩,⟨Z618,(R u96 Z1540 96),Z2371,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z933 u81 81),Z1770,Z2579,Z3635⟩,⟨(R u85 Z1110 85),(R u101 Z1940 101),(R Z2777 u53 53),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4062,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1170 85),(R u101 Z1998 101),Z2823⟩,⟨Z403,Z1390,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3039 121)⟩,⟨Z698,(R u96 Z1588 96),(R u15 Z2400 15),(R u96 Z3299 96)⟩,⟨Z980,Z1811,Z2639,Z3810⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4133,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1221,Z2028,(R Z2855 u117 117)⟩,⟨(R u65 Z447 65),(R Z1470 u157 157),(R u101 Z2304 101),(R u121 Z3132 121)⟩,⟨(R u15 Z786 15),(R u96 Z1646 96),Z2444,Z3321⟩,⟨Z1029,(R Z1865 u108 108),Z2683,Z3917⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4164,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u121 Z1271 121),Z2053,Z2901⟩,⟨(R u15 Z525 15),Z1520,(R Z2354 u42 42),Z3193⟩,⟨(R Z906 u17 17),(R (R Z1737 u33 33) u42 42),Z2488,Z3519⟩,⟨(R u21 Z1078 21),(R u37 Z1910 37),Z2699,Z3945⟩⟩,⟨⟨Z288,(R Z1340 u122 122),(R u121 (R u106 Z2100 106) 121),(R u121 Z2937 121)⟩,⟨Z651,Z1544,Z2375,Z3255⟩,⟨Z943,Z1774,(R Z2588 u122 122),Z3645⟩,⟨Z1129,(R u37 Z1959 37),Z2793,Z4030⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
