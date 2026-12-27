import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2712254 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 57349) (lf 57349)) (node (lf 10847144907794593103878) (lf 126458870415456) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 56629748359175) (lf 130307497681093)) (node (node (lf 95118293082253) (lf 3473779) (lf 95118293082253) (lf 95118293082253)) (lf 16040468655) (lf 5167947789) (lf 16980484301)) (node (node (lf 47832446984211) (lf 116558836432926) (lf 47832446984211) (lf 47832446984211)) (lf 12282405033) (lf 186923151433810) (lf 16712130743)) (node (node (lf 52231030431767) (lf 136351656640566) (lf 52231030431767) (lf 52231030431767)) (lf 69823216607263) (lf 68725987057749) (lf 3326217))) (node (node (node (lf 11074084997) (lf 3277139) (lf 11074084997) (lf 11074084997)) (node (lf 11879653541) (lf 16643981419) (lf 11879653541) (lf 11879653541)) (lf 8486466157489704943750) (lf 128108608413863)) (node (node (lf 113811198828687) (lf 3539325) (lf 113811198828687) (lf 113811198828687)) (lf 11879702673) (lf 16040730831) (lf 131407143362735)) (node (node (lf 963870386419851398) (lf 14362001443) (lf 963870386419851398) (lf 963870386419851398)) (lf 8254890043) (lf 1540282755446259734) (lf 16846119099)) (node (node (lf 1318945) (lf 13422362691) (lf 1318945) (lf 1318945)) (lf 4362575905) (lf 69825364451415) (lf 3375389))) (node (node (node (lf 4764917767) (lf 3318163) (lf 4764917767) (lf 4764917767)) (lf 128655344124076) (lf 119311039013061) (lf 136904835916005)) (node (node (lf 1204243) (lf 116557896908816) (lf 1204243) (lf 1204243)) (lf 92484965266054652776169490) (lf 14027448521) (lf 811059)) (node (node (lf 120407060603027) (lf 15033761888) (lf 120407060603027) (lf 120407060603027)) (lf 35738221977645) (lf 119311441764553) (lf 8523735135)) (node (node (lf 106113677910173) (lf 16912449603) (lf 106113677910173) (lf 106113677910173)) (lf 1630403) (lf 1008928926708908190) (lf 3326247))) (node (node (node (lf 4899086345) (lf 3457383) (lf 4899086345) (lf 4899086345)) (lf 15906218125) (lf 876635) (lf 16712016041)) (node (node (lf 117110136283269) (lf 109961632350236) (lf 117110136283269) (lf 117110136283269)) (lf 12685058213) (lf 5839167571) (lf 1859763)) (node (node (lf 10478164982626875817996) (lf 125356405981236) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 139100905971869) (lf 8255152219) (lf 1729451534465105984)) (node (node (lf 55528894275589) (lf 125358553464916) (lf 55528894275589) (lf 55528894275589)) (lf 117111478853765) (lf 1013431976446263456) (lf 3359031)))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 138553498501216) (lf 127005875314855) (lf 127005875314855)) (lf 118211393167559) (lf 9003074085041039229092)) (node (node (lf 918828892453732493) (lf 3375481) (lf 918828892453732493) (lf 918828892453732493)) (lf 12819226767) (lf 15906513101) (lf 139104127590573)) (node (node (lf 84023517546408279781031942) (lf 126454441230366) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16711606441) (lf 119311307415701) (lf 1117028512710705334)) (node (node (lf 86441664369572064459407374) (lf 13087801408) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 106115691372719) (lf 68725718556749) (lf 3457297))) (node (node (node (lf 13221601413) (lf 3473749) (lf 13221601413) (lf 13221601413)) (node (lf 11879653513) (lf 1032299) (lf 11879653513) (lf 11879653513)) (lf 44535120437257) (lf 9076870068535266394278)) (node (node (lf 26939175837705) (lf 3506559) (lf 26939175837705) (lf 26939175837705)) (lf 12953460909) (lf 13893165199) (lf 15906709681)) (node (node (lf 153933775552520) (lf 1925155) (lf 153933775552520) (lf 153933775552520)) (lf 12685107355) (lf 122610110881943) (lf 8389500989)) (node (node (lf 4362346527) (lf 14362001475) (lf 4362346527) (lf 4362346527)) (lf 12953575601) (lf 69825364418591) (lf 3522845))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (lf 4094009381) (lf 128106595131529) (lf 15638257865)) (node (node (lf 10134659219) (lf 126453501706256) (lf 10134659219) (lf 10134659219)) (lf 12282388627) (lf 123709085556937) (lf 2056437)) (node (node (lf 120409073901723) (lf 1925288) (lf 120409073901723) (lf 120409073901723)) (lf 68723570810925) (lf 136903762043081) (lf 14093884496544365527102)) (node (node (lf 123708011454623) (lf 116561655005256) (lf 123708011454623) (lf 123708011454623)) (lf 46734412161093) (lf 53332690051105) (lf 3260715))) (node (node (node (lf 110512261111943) (lf 3211625) (lf 110512261111943) (lf 110512261111943)) (lf 4228259887) (lf 1794253) (lf 909419)) (node (node (lf 954862087519248516) (lf 125354795368476) (lf 954862087519248516) (lf 954862087519248516)) (lf 1499191) (lf 5839151123) (lf 16712114405)) (node (node (lf 103914654638235) (lf 138550545711156) (lf 103914654638235) (lf 103914654638235)) (lf 35738356244535) (lf 8255135771) (lf 3227907)) (node (node (lf 125906229469349) (lf 136353669906516) (lf 125906229469349) (lf 125906229469349)) (lf 125907840311429) (lf 106993846205060452603936802) (lf 3506487)))) (node (node (node (node (lf 1597587) (lf 3490121) (lf 1597587) (lf 1597587)) (node (lf 127005875298439) (lf 15772450916) (lf 127005875298439) (lf 127005875298439)) (lf 118210990497927) (lf 9003074085041038983332)) (node (node (lf 87420906365063) (lf 3506553) (lf 87420906365063) (lf 87420906365063)) (lf 1450033) (lf 1062963875027648652) (lf 69826438291535)) (node (node (lf 100615985488007) (lf 10604232734) (lf 100615985488007) (lf 100615985488007)) (lf 16711688361) (lf 9002984002601856041108) (lf 16712114393)) (node (node (lf 122606352326799) (lf 123158187999296) (lf 122606352326799) (lf 122606352326799)) (lf 105015642808479) (lf 1826911) (lf 3375385))) (node (node (node (lf 7231862348606289805445) (lf 3408215) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 483373) (lf 16912466044) (lf 483373) (lf 483373)) (lf 12101532526851584983048) (lf 9076870067985174806694)) (node (node (lf 97317584773261) (lf 3309953) (lf 97317584773261) (lf 97317584773261)) (lf 11879653521) (lf 8781650092566125265038) (lf 1071986469257216176)) (node (node (lf 32437673631771) (lf 12080971828) (lf 32437673631771) (lf 32437673631771)) (lf 16845889723) (lf 135804653068439) (lf 139105067180221)) (node (node (lf 4362346525) (lf 15301640259) (lf 4362346525) (lf 4362346525)) (lf 12953460897) (lf 123710025195735) (lf 3211553))) (node (node (node (lf 13355901063) (lf 3375461) (lf 13355901063) (lf 13355901063)) (lf 7315234829) (lf 8560262138234951729288) (lf 128108608430249)) (node (node (lf 10403111059) (lf 138548129792016) (lf 10403111059) (lf 10403111059)) (lf 1387141674136125476) (lf 123709085556881) (lf 2056439)) (node (node (lf 981886983952629915) (lf 100067638165556) (lf 981886983952629915) (lf 981886983952629915)) (lf 139101174472891) (lf 136904298930377) (lf 8523817057)) (node (node (lf 123708011454609) (lf 126457259802696) (lf 123708011454609) (lf 123708011454609)) (lf 55530236715013) (lf 12986944728738600452128) (lf 3211569))) (node (node (node (lf 900812294115631238) (lf 3162479) (lf 900812294115631238) (lf 900812294115631238)) (lf 3154436111) (lf 1053962173398220994) (lf 1958123)) (node (node (lf 5838659603) (lf 10470015004) (lf 5838659603) (lf 5838659603)) (lf 1396146124410372118) (lf 14295916691) (lf 16980549845)) (node (node (lf 846764701413228692) (lf 13087719478) (lf 846764701413228692) (lf 846764701413228692)) (lf 69823350956087) (lf 14698569883) (lf 3326211)) (node (node (lf 810742502202318980) (lf 125358687682646) (lf 810742502202318980) (lf 810742502202318980)) (lf 8412634141899923931268) (lf 57731139264549) (lf 3277119)))) (node (node (node (node (lf 2483101701) (lf 3260747) (lf 2483101701) (lf 2483101701)) (node (lf 92919941079177) (lf 15772467302) (lf 92919941079177) (lf 92919941079177)) (lf 127008023044231) (lf 13208364209916567371846)) (node (node (lf 113810124972175) (lf 3219847) (lf 113810124972175) (lf 113810124972175)) (lf 97318524493969) (lf 6375989319) (lf 13503584176538449985582)) (node (node (lf 819742003734659206) (lf 12885426211) (lf 819742003734659206) (lf 819742003734659206)) (lf 136352328220840) (lf 52232641372183) (lf 8523833403)) (node (node (lf 8191210140627843104918) (lf 15772155968) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1581121) (lf 69825498701911) (lf 3522841))) (node (node (node (lf 2617319431) (lf 3178845) (lf 2617319431) (lf 2617319431)) (lf 1433773) (lf 119310502125765) (lf 66527500755017)) (node (node (lf 7674638247921714299016) (lf 100065222246416) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691421747) (lf 53331750395921) (lf 1007715)) (node (node (lf 10404369013426501148690) (lf 1597608) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1548349) (lf 9076770979996205891734) (lf 139105000128700)) (node (node (lf 6509830161) (lf 876611) (lf 6509830161) (lf 6509830161)) (lf 581699) (lf 123710025097375) (lf 3162407))) (node (node (node (lf 1140924423) (lf 3539301) (lf 1140924423) (lf 1140924423)) (lf 12684992677) (lf 745549) (lf 136904835899593)) (node (node (lf 117108525670547) (lf 98966515908636) (lf 117108525670547) (lf 117108525670547)) (lf 169328817643556) (lf 14027399313) (lf 2056419)) (node (node (lf 51129505521691) (lf 109963242962996) (lf 51129505521691) (lf 51129505521691)) (lf 106115557073053) (lf 1117015867454570696) (lf 8389599297)) (node (node (lf 417827) (lf 138551887888456) (lf 417827) (lf 417827)) (lf 117111747322053) (lf 123709958062288) (lf 3424565))) (node (node (node (lf 24740957921293) (lf 3342703) (lf 24740957921293) (lf 24740957921293)) (lf 7449468943) (lf 7315529805) (lf 13429788191944845393964)) (node (node (lf 3691175943) (lf 105563719991326) (lf 3691175943) (lf 3691175943)) (lf 12819292327) (lf 8043744303020015894674) (lf 16443416757)) (node (node (lf 1302559) (lf 123157516910646) (lf 1302559) (lf 1302559)) (lf 69823216705591) (lf 53332555816989) (lf 3514795)) (node (node (lf 1368103) (lf 136353804124246) (lf 1368103) (lf 1368103)) (lf 47834058006599) (lf 13134568226422340206628) (lf 3506497))))) (node (node (node (node (node (lf 548869) (lf 3260741) (lf 548869) (lf 548869)) (node (lf 100617059377319) (lf 15033262176) (lf 100617059377319) (lf 100617059377319)) (lf 56630687948871) (lf 128108474179749)) (node (node (lf 112710479126669) (lf 3506547) (lf 112710479126669) (lf 112710479126669)) (lf 12819226791) (lf 7315628109) (lf 16980484269)) (node (node (lf 47830836371463) (lf 117658348077086) (lf 47830836371463) (lf 47830836371463)) (lf 16711606453) (lf 186922681647172) (lf 16577781975)) (node (node (lf 86441664369572614550798358) (lf 138550679928886) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 96114251527134608856825886) (lf 53332555767837) (lf 3178765))) (node (node (node (lf 13221568645) (lf 3375445) (lf 13221568645) (lf 13221568645)) (node (lf 11342749833) (lf 16644923512) (lf 11342749833) (lf 11342749833)) (lf 1646665) (lf 127008828350631)) (node (node (lf 783713206245908614) (lf 3359103) (lf 783713206245908614) (lf 783713206245908614)) (lf 106114751766697) (lf 14027448463) (lf 1076488969238724782)) (node (node (lf 2214780937) (lf 15033172003) (lf 2214780937) (lf 2214780937)) (lf 4228341787) (lf 12617996332616565440534) (lf 2072701)) (node (node (lf 2214846493) (lf 13423370312) (lf 2214846493) (lf 2214846493)) (lf 11806208975238779502624) (lf 52232909938719) (lf 3391773))) (node (node (node (lf 4765048839) (lf 3342687) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 114912455598217) (lf 128108608659657)) (node (node (lf 1812127763) (lf 117657408552976) (lf 1812127763) (lf 1812127763)) (lf 12282405043) (lf 15101206735) (lf 679987)) (node (node (lf 120409073885339) (lf 15302197348) (lf 120409073885339) (lf 120409073885339)) (lf 35738221977629) (lf 136903762043093) (lf 8523735103)) (node (node (lf 123705863954589) (lf 16913031292) (lf 123705863954589) (lf 123705863954589)) (lf 1728707) (lf 1004422578034032798) (lf 3162411))) (node (node (node (lf 9740205138888510980100) (lf 3506535) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8707709976289488437388) (lf 12175328519692063703106) (lf 15638012073)) (node (node (lf 810733704834072708) (lf 116558702215196) (lf 810733704834072708) (lf 810733704834072708)) (lf 12685058197) (lf 6107603027) (lf 1728691)) (node (node (lf 10478164998020239958042) (lf 126455917625396) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 139100905906333) (lf 6241869851) (lf 3162371)) (node (node (lf 10773132750418740527108) (lf 126458065109076) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 125907571875973) (lf 123709555343520) (lf 3408183)))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 1597573) (lf 1597573)) (node (lf 127004935774343) (lf 15033417824) (lf 127004935774343) (lf 127004935774343)) (lf 127007486189767) (lf 8707908163813707907236)) (node (node (lf 918828892453707908) (lf 3408249) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040583343) (lf 15906480325) (lf 139104127393965)) (node (node (lf 100615985488019) (lf 10604077086) (lf 100615985488019) (lf 100615985488019)) (lf 12953493673) (lf 1098997070630109380) (lf 2039929)) (node (node (lf 88521357615255) (lf 109964048269376) (lf 88521357615255) (lf 88521357615255)) (lf 106115691372703) (lf 51132995575837) (lf 3391763))) (node (node (node (lf 11074183301) (lf 3490133) (lf 11074183301) (lf 11074183301)) (node (lf 15637815465) (lf 1925246) (lf 15637815465) (lf 15637815465)) (lf 57729259970569) (lf 8781695141208057757862)) (node (node (lf 44531361882121) (lf 3539327) (lf 44531361882121) (lf 44531361882121)) (lf 11879686289) (lf 16040845519) (lf 15906513073)) (node (node (lf 18790744072) (lf 16643981347) (lf 18790744072) (lf 18790744072)) (lf 16845873339) (lf 119311441649815) (lf 8389369917)) (node (node (lf 6509830175) (lf 14362894422) (lf 6509830175) (lf 6509830175)) (lf 12953559217) (lf 69825364353055) (lf 3408159))) (node (node (node (lf 11208351879) (lf 3539297) (lf 11208351879) (lf 11208351879)) (lf 3020201997) (lf 8560262142083443769540) (lf 15638257833)) (node (node (lf 10403094675) (lf 9664552976) (lf 10403094675) (lf 10403094675)) (lf 12550824083) (lf 14027432137) (lf 2007267)) (node (node (lf 120409073868947) (lf 16644374648) (lf 120409073868947) (lf 120409073868947)) (lf 68723570810909) (lf 123709622493385) (lf 8523849849)) (node (node (lf 106113677893777) (lf 117661166649416) (lf 106113677893777) (lf 106113677893777)) (lf 55530505183301) (lf 6510338129) (lf 3309867))) (node (node (node (lf 92918464454789) (lf 3178861) (lf 92918464454789) (lf 92918464454789)) (lf 3288719375) (lf 1695939) (lf 876643)) (node (node (lf 1237015) (lf 126454307012636) (lf 1237015) (lf 1237015)) (lf 34638307581975) (lf 102157552558725185994768402) (lf 16712114389)) (node (node (lf 103914386186389) (lf 12080627764) (lf 103914386186389) (lf 103914386186389)) (lf 69823350956091) (lf 14967070931) (lf 3252619)) (node (node (lf 125905424130181) (lf 138552693194836) (lf 125905424130181) (lf 125905424130181)) (lf 125908377182341) (lf 15504023779) (lf 3522871)))) (node (node (node (node (lf 106662426886276) (lf 3162443) (lf 106662426886276) (lf 106662426886276)) (node (lf 819750800968704134) (lf 136354743648356) (lf 819750800968704134) (lf 819750800968704134)) (lf 127007083520135) (lf 1892455)) (node (node (lf 96216999387271) (lf 3539321) (lf 96216999387271) (lf 96216999387271)) (lf 35737416622097) (lf 1695823) (lf 69826438291503)) (node (node (lf 118208171532423) (lf 1376291) (lf 118208171532423) (lf 118208171532423)) (lf 105565331554472) (lf 1098995421161226388) (lf 1121531563521933528)) (node (node (lf 87421577519247) (lf 125357211287616) (lf 87421577519247) (lf 87421577519247)) (lf 864796144299327662) (lf 53332690034775) (lf 3408153))) (node (node (node (lf 1105927) (lf 3473751) (lf 1105927) (lf 1105927)) (lf 483375) (lf 12101532530700077023240) (lf 1908841)) (node (node (lf 97317584773257) (lf 86871082516496) (lf 97317584773257) (lf 97317584773257)) (lf 12953460881) (lf 1712209) (lf 130857723101360)) (node (node (lf 50029859676187) (lf 12215189558) (lf 50029859676187) (lf 50029859676187)) (lf 12550824091) (lf 9076798002144061571270) (lf 139104664527037)) (node (node (lf 6509830173) (lf 15302418532) (lf 6509830173) (lf 6509830173)) (lf 869299194305052832) (lf 123710025195679) (lf 3178789))) (node (node (node (lf 13356032135) (lf 3391845) (lf 13356032135) (lf 13356032135)) (lf 11879686309) (lf 8560262142083443769480) (lf 16712016101)) (node (node (lf 12013756563) (lf 9664708624) (lf 12013756563) (lf 12013756563)) (lf 1387141674136125476) (lf 14027432081) (lf 2023651)) (node (node (lf 981886983818403986) (lf 105565196386356) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100906021045) (lf 1008925627905638600) (lf 8523817025)) (node (node (lf 864779649745649808) (lf 13422649416) (lf 864779649745649808) (lf 864779649745649808)) (lf 55531042086981) (lf 123710025179345) (lf 3277107))) (node (node (node (lf 900812294115631236) (lf 3211631) (lf 900812294115631236) (lf 900812294115631236)) (lf 7449468967) (lf 1679437) (lf 1925347)) (node (node (lf 2080563207) (lf 11275583518) (lf 2080563207) (lf 2080563207)) (lf 1396149973036613654) (lf 14698602707) (lf 16980549813)) (node (node (lf 846764701413228684) (lf 109963377180726) (lf 846764701413228684) (lf 846764701413228684)) (lf 69823350956079) (lf 16846119067) (lf 3350935)) (node (node (lf 1026919682631073957) (lf 126458199326806) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 8412670170696942895236) (lf 55531981545509) (lf 3350935)))) (node (node (node (node (lf 4630585349) (lf 3293515) (lf 4630585349) (lf 4630585349)) (node (lf 11879653543) (lf 136354877866086) (lf 11879653543) (lf 11879653543)) (lf 7896134315035445444742) (lf 13208364209916567371814)) (node (node (lf 113811198713999) (lf 3342715) (lf 113811198713999) (lf 113811198713999)) (lf 11879702697) (lf 7449862223) (lf 16040911055)) (node (node (lf 963857191810515078) (lf 548899) (lf 963857191810515078) (lf 963857191810515078)) (lf 1531963) (lf 1540282755446358086) (lf 114248139091603012690067514)) (node (node (lf 8191210140627843104910) (lf 136352327729216) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35738356260897) (lf 53332690001951) (lf 3244315))) (node (node (node (lf 4764803079) (lf 3277149) (lf 4764803079) (lf 4764803079)) (lf 1532077) (lf 119311039013063) (lf 66527500738633)) (node (node (lf 7674638256168252850316) (lf 105562780467216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3959857203) (lf 53331750363153) (lf 1007699)) (node (node (lf 87421711769747) (lf 13423149128) (lf 87421711769747) (lf 87421711769747)) (lf 35738222026805) (lf 9076798002144061472918) (lf 139105000063164)) (node (node (lf 6510092321) (lf 1925187) (lf 6510092321) (lf 6510092321)) (lf 680003) (lf 122610245099679) (lf 3211559))) (node (node (node (lf 4899020807) (lf 3359079) (lf 4899020807) (lf 4899020807)) (lf 11611185293) (lf 647235) (lf 136904835899561)) (node (node (lf 117110136283283) (lf 100066027552796) (lf 117110136283283) (lf 117110136283283)) (lf 12685058227) (lf 15101206673) (lf 2056403)) (node (node (lf 51131384569883) (lf 116560312827956) (lf 51131384569883) (lf 51131384569883)) (lf 139101174472877) (lf 1117015867454554312) (lf 8389402689)) (node (node (lf 811043) (lf 13422805064) (lf 811043) (lf 811043)) (lf 125907840344261) (lf 1013431976446263456) (lf 3473717))) (node (node (node (lf 42333143965709) (lf 3482023) (lf 42333143965709) (lf 42333143965709)) (lf 91277957943850287122137102) (lf 5436448781) (lf 16980484325)) (node (node (lf 5838659591) (lf 10603749406) (lf 5838659591) (lf 5838659591)) (lf 12282290327) (lf 1744981) (lf 9298276040562678857908)) (node (node (lf 18144022454295) (lf 125356540198966) (lf 18144022454295) (lf 18144022454295)) (lf 34638307647519) (lf 68725718605909) (lf 3547567)) (node (node (lf 56628540203047) (lf 138552827412566) (lf 56628540203047) (lf 56628540203047)) (lf 56630151028807) (lf 13134550210374361710628) (lf 3522881))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3227975) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 96218610196615) (lf 15772418144) (lf 96218610196615) (lf 96218610196615)) (lf 56630687883271) (lf 130307497435301)) (node (node (lf 774704907479523460) (lf 3539315) (lf 774704907479523460) (lf 774704907479523460)) (lf 11745419407) (lf 7315496973) (lf 15906480301)) (node (node (lf 47832447049751) (lf 123155906297886) (lf 47832447049751) (lf 47832447049751)) (lf 12953510057) (lf 1531274456545771588) (lf 16577781943)) (node (node (lf 86441664369572614550798350) (lf 12214845494) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 106115691405495) (lf 53332555702301) (lf 3244301))) (node (node (node (lf 10000375941) (lf 3391829) (lf 10000375941) (lf 10000375941)) (node (lf 15637749925) (lf 16912449643) (lf 15637749925) (lf 15637749925)) (lf 40136939708425) (lf 131407143297191)) (node (node (lf 927837190414786694) (lf 3383707) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879686313) (lf 14966972615) (lf 16040960209)) (node (node (lf 18790744086) (lf 15301640227) (lf 18790744086) (lf 18790744086)) (lf 8254873627) (lf 119311441748167) (lf 8389615725)) (node (node (lf 53328528793629) (lf 14227767363) (lf 53328528793629) (lf 53328528793629)) (lf 12953575613) (lf 69825364418639) (lf 3440925))) (node (node (node (lf 10134560903) (lf 3408225) (lf 10134560903) (lf 10134560903)) (lf 3288702989) (lf 128107668906181) (lf 128108608659625)) (node (node (lf 5570256915) (lf 123154966773776) (lf 5570256915) (lf 5570256915)) (lf 12148170899) (lf 123709085573265) (lf 1666398938913718322)) (node (node (lf 102815008776339) (lf 15436415078) (lf 102815008776339) (lf 102815008776339)) (lf 68723839311925) (lf 123709622509769) (lf 8523604031)) (node (node (lf 106113677910161) (lf 1032259) (lf 106113677910161) (lf 106113677910161)) (lf 1859779) (lf 1843297) (lf 3195179))) (node (node (node (lf 92918464454791) (lf 3539303) (lf 92918464454791) (lf 92918464454791)) (lf 1433647) (lf 1695949) (lf 136904835670185)) (node (node (lf 954862087519248530) (lf 117658213859356) (lf 954862087519248530) (lf 954862087519248530)) (lf 12148056213) (lf 5704933395) (lf 9224480056518695862450)) (node (node (lf 10478164998020038606860) (lf 12080472116) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 7084401006900703232156) (lf 6376087635) (lf 3187075)) (node (node (lf 10773348923200854310916) (lf 14227955796) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 125908377247941) (lf 1859683) (lf 3424567)))) (node (node (node (node (lf 1204359) (lf 3408201) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 126459138850916) (lf 127005875364007) (lf 127005875364007)) (lf 113812943986823) (lf 9003056068993060733092)) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (lf 16040452239) (lf 13758931085) (lf 9298226494919463764140)) (node (node (lf 118208171532435) (lf 136350046027806) (lf 118208171532435) (lf 118208171532435)) (lf 16711688373) (lf 972894631594852500) (lf 25233924200)) (node (node (lf 88521357615247) (lf 116561118134336) (lf 88521357615247) (lf 88521357615247)) (lf 106115691307167) (lf 68725718556701) (lf 3490067))) (node (node (node (lf 13221666949) (lf 3539285) (lf 13221666949) (lf 13221666949)) (node (lf 15637749897) (lf 138555109113976) (lf 15637749897) (lf 15637749897)) (lf 12101532530700077023300) (lf 9076843046387410583718)) (node (node (lf 82209907356971112272592904) (lf 3178881) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 106114751733905) (lf 14966972559) (lf 130857723298000)) (node (node (lf 1269787) (lf 16912449571) (lf 1269787) (lf 1269787)) (lf 12819325107) (lf 135804250415255) (lf 68726792364093)) (node (node (lf 53330676293663) (lf 15033172035) (lf 53330676293663) (lf 53330676293663)) (lf 12953559201) (lf 105785658228184424664121374) (lf 3490079))) (node (node (node (lf 13355835527) (lf 3228003) (lf 13355835527) (lf 13355835527)) (lf 7315234853) (lf 7969930299079227113608) (lf 136904835915977)) (node (node (lf 12013707411) (lf 15771762704) (lf 12013707411) (lf 12013707411)) (lf 837769598330101906) (lf 114912724066449) (lf 2007251)) (node (node (lf 837756402579759250) (lf 16912810108) (lf 837756402579759250) (lf 837756402579759250)) (lf 95509714830349899919622172) (lf 136904298930389) (lf 8523849825)) (node (node (lf 123705863938193) (lf 123158724870216) (lf 123705863938193) (lf 123705863938193)) (lf 55531042054213) (lf 6510338081) (lf 3326251))) (node (node (node (lf 110512261111941) (lf 3244397) (lf 110512261111941) (lf 110512261111941)) (lf 7449485359) (lf 1794255) (lf 1007723)) (node (node (lf 2080563219) (lf 136349911810076) (lf 2080563219) (lf 2080563219)) (lf 1396149973036711974) (lf 14430150867) (lf 16712114357)) (node (node (lf 103914654638229) (lf 105565330604086) (lf 103914654638229) (lf 103914654638229)) (lf 35738356211759) (lf 16846151899) (lf 3260675)) (node (node (lf 125906229502117) (lf 14228111444) (lf 125906229502117) (lf 125906229502117)) (lf 8412670172896167502018) (lf 1053968771944571074) (lf 3178813)))) (node (node (node (node (lf 1089541) (lf 3195211) (lf 1089541) (lf 1089541)) (node (lf 1035923583082487942) (lf 138553766936676) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 127008023109831) (lf 57731273482279)) (node (node (lf 113809185431687) (lf 3162491) (lf 113809185431687) (lf 113809185431687)) (lf 1369121227842879504) (lf 5436465223) (lf 69826438094895)) (node (node (lf 118209782210711) (lf 12080021539) (lf 118209782210711) (lf 118209782210711)) (lf 136352328237236) (lf 1098997070629994644) (lf 2056315)) (node (node (lf 122606218076311) (lf 126456722931776) (lf 122606218076311) (lf 122606218076311)) (lf 864796144299262110) (lf 69825498701915) (lf 3473689))) (node (node (node (lf 1006706695) (lf 3490135) (lf 1006706695) (lf 1006706695)) (lf 876603) (lf 12101532530700077006856) (lf 66527500755045)) (node (node (lf 6493974569610265067656) (lf 11275468816) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7084346957107568115856) (lf 53331750412305) (lf 130857454665904)) (node (node (lf 10404369013426501156891) (lf 12886278208) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 16845856923) (lf 8191327264458147414166) (lf 139105000128748)) (node (node (lf 53330676293661) (lf 15435874371) (lf 53330676293661) (lf 53330676293661)) (lf 1597507) (lf 123710025162959) (lf 3195173))) (node (node (node (lf 7305658333200028598407) (lf 3457381) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685025453) (lf 8560262142083443753096) (lf 15638241481)) (node (node (lf 14161240211) (lf 86871887822876) (lf 14161240211) (lf 14161240211)) (lf 169328817643570) (lf 15101206729) (lf 2023635)) (node (node (lf 981886983952621714) (lf 12080144436) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100906021021) (lf 1117015867454570708) (lf 8523620417)) (node (node (lf 303139) (lf 15772221512) (lf 303139) (lf 303139)) (lf 55531042021381) (lf 123710025179297) (lf 3375413))) (node (node (node (lf 1155085) (lf 3244399) (lf 1155085) (lf 1155085)) (lf 4228243471) (lf 5436448837) (lf 2056427)) (node (node (lf 3691241495) (lf 98966650126366) (lf 3691241495) (lf 3691241495)) (lf 11437260579116744491030) (lf 14430134419) (lf 16443547861)) (node (node (lf 846763051944411276) (lf 116560447045686) (lf 846763051944411276) (lf 846763051944411276)) (lf 69823350956063) (lf 1126021967331868826) (lf 3416479)) (node (node (lf 1026915284316102788) (lf 14362173526) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 8412670172895966150788) (lf 57731139018789) (lf 3375425)))) (node (node (node (node (lf 4630814725) (lf 3342667) (lf 4630814725) (lf 4630814725)) (node (lf 11342766217) (lf 138553901154406) (lf 11342766217) (lf 11342766217)) (lf 8486430125394151096454) (lf 13208337187768711561254)) (node (node (lf 96217938911367) (lf 3416479) (lf 96217938911367) (lf 96217938911367)) (lf 106114751783057) (lf 14027448519) (lf 16040911023)) (node (node (lf 963870386419851410) (lf 1597475) (lf 963870386419851410) (lf 963870386419851410)) (lf 4228358203) (lf 1540282755446358038) (lf 16980599003)) (node (node (lf 8191210140627843072142) (lf 138551351017536) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 4362592317) (lf 69825498701903) (lf 3277083))) (node (node (node (lf 2617368583) (lf 3342685) (lf 2617368583) (lf 2617368583)) (lf 1532079) (lf 114912455614601) (lf 1621353597059760200)) (node (node (lf 7674638256168252850312) (lf 9664225296) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3557187603) (lf 12396644407632502292496) (lf 1007667)) (node (node (lf 102815008792731) (lf 14228455508) (lf 102815008792731) (lf 102815008792731)) (lf 33539064504349) (lf 9076798001593970114710) (lf 139104597409980)) (node (node (lf 87046201075363972919820304) (lf 16643981379) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 811075) (lf 122609976598687) (lf 3227943))) (node (node (node (lf 1140924421) (lf 3408231) (lf 1140924421) (lf 1140924421)) (lf 15906218149) (lf 745551) (lf 128108474212521)) (node (node (lf 117108525670533) (lf 105563585773596) (lf 117108525670533) (lf 117108525670533)) (lf 12148170917) (lf 8265082710607389065360) (lf 2056371)) (node (node (lf 51131384602653) (lf 117659824472116) (lf 51131384602653) (lf 51131384602653)) (lf 139101174472861) (lf 1794139) (lf 8120967233)) (node (node (lf 1351717) (lf 117661971955796) (lf 1351717) (lf 1351717)) (lf 112713432342661) (lf 123709958062240) (lf 3506485))) (node (node (node (lf 9887797121270329483268) (lf 3359091) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879702695) (lf 6241755205) (lf 15906676941)) (node (node (lf 5838921751) (lf 13087522846) (lf 5838921751) (lf 5838921751)) (lf 9076653868811560468630) (lf 51132995625029) (lf 16712130791)) (node (node (lf 34636831121435) (lf 126456051843126) (lf 34636831121435) (lf 34636831121435)) (lf 69823216672815) (lf 51133398294557) (lf 3383707)) (node (node (lf 56628540137479) (lf 14362329174) (lf 56628540137479) (lf 56628540137479)) (lf 56630687899719) (lf 13134568224772871192612) (lf 3547567))))) (node (node (node (node (node (lf 1106053) (lf 3293511) (lf 1106053) (lf 1106053)) (node (lf 127005338443943) (lf 136354475212896) (lf 127005338443943) (lf 127005338443943)) (lf 98531217785703672605851654) (lf 9003074085041039229124)) (node (node (lf 918828891648401540) (lf 3252619) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452263) (lf 14027432133) (lf 139104127590605)) (node (node (lf 47832446984199) (lf 125354929586206) (lf 47832446984199) (lf 47832446984199)) (lf 16711688375) (lf 186923151433796) (lf 16577650871)) (node (node (lf 86441664369572614550765582) (lf 12885450816) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115691405471) (lf 68725987057693) (lf 3293455))) (node (node (node (lf 11074117765) (lf 3424597) (lf 11074117765) (lf 11074117765)) (node (lf 128104447385737) (lf 16913358972) (lf 128104447385737) (lf 128104447385737)) (lf 57729259986953) (lf 9076870068535266394310)) (node (node (lf 927837191354310790) (lf 3441023) (lf 927837191354310790) (lf 927837191354310790)) (lf 106114751766673) (lf 16040714439) (lf 15906709713)) (node (node (lf 18790662152) (lf 15435874339) (lf 18790662152) (lf 18790662152)) (lf 12819341499) (lf 122610110881991) (lf 8389615677)) (node (node (lf 2214846481) (lf 14228676692) (lf 2214846481) (lf 2214846481)) (lf 106115691421857) (lf 52232641437727) (lf 3490077))) (node (node (node (lf 11208302727) (lf 3490145) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 119310502109321) (lf 16712016103)) (node (node (lf 10109185075051814371347) (lf 125353990062096) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 12550856883) (lf 14027448465) (lf 2023669)) (node (node (lf 120407194820755) (lf 1376363) (lf 120407194820755) (lf 120407194820755)) (lf 33538661785629) (lf 136904298930391) (lf 69827243532351)) (node (node (lf 123705863954577) (lf 1597566) (lf 123705863954577) (lf 123705863954577)) (lf 1613893) (lf 6510338141) (lf 3244331))) (node (node (node (lf 110510650499207) (lf 3178857) (lf 110510650499207) (lf 110510650499207)) (lf 3288719399) (lf 1679555) (lf 893035)) (node (node (lf 954862087049461892) (lf 123155772080156) (lf 954862087049461892) (lf 954862087049461892)) (lf 9002857884217955877012) (lf 6107619411) (lf 16980582645)) (node (node (lf 10478164998020239958028) (lf 136351522422836) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 1564735) (lf 6376087579) (lf 3195139)) (node (node (lf 125905692598437) (lf 15772319828) (lf 125905692598437) (lf 125905692598437)) (lf 117111747289221) (lf 6913040483) (lf 3473719)))) (node (node (node (node (lf 1597575) (lf 3457353) (lf 1597575) (lf 1597575)) (node (lf 127005338427527) (lf 15301697636) (lf 127005338427527) (lf 127005338427527)) (lf 127008023060679) (lf 9003074083391570215076)) (node (node (lf 9961593105864873598982) (lf 3473785) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 8781505959783715618958) (lf 15906480269) (lf 1957999)) (node (node (lf 118209782145171) (lf 138549069316126) (lf 118209782145171) (lf 118209782145171)) (lf 16711590057) (lf 1098997070630109332) (lf 16712130777)) (node (node (lf 105014166282395) (lf 117660629778496) (lf 105014166282395) (lf 105014166282395)) (lf 105015911309471) (lf 105181121531399715726917660) (lf 3277079))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 8560081976655523119240) (lf 16644030584) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12101424440460528091144) (lf 9076870068535266164902)) (node (node (lf 88520417992845) (lf 3244417) (lf 88520417992845) (lf 88520417992845)) (lf 12953460905) (lf 16040714383) (lf 130857723297968)) (node (node (lf 17044376608787) (lf 1032227) (lf 17044376608787) (lf 17044376608787)) (lf 12819325083) (lf 122609976533143) (lf 14020088513050138345532)) (node (node (lf 2214830097) (lf 15033983072) (lf 2214830097) (lf 2214830097)) (lf 106115557105825) (lf 105785658223678075989245982) (lf 3522847))) (node (node (node (lf 11208417415) (lf 3342691) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 8560226109437932765320) (lf 136904835915945)) (node (node (lf 14161191059) (lf 136349106503696) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 15101206733) (lf 2007219)) (node (node (lf 981871590655615122) (lf 1376382) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557187741) (lf 136903762026697) (lf 8523849793)) (node (node (lf 123708011454621) (lf 125357748158536) (lf 123708011454621) (lf 123708011454621)) (lf 46734143692805) (lf 6510321697) (lf 3457327))) (node (node (node (lf 110512261177481) (lf 3342701) (lf 110512261177481) (lf 110512261177481)) (lf 4228243495) (lf 1794243) (lf 1941739)) (node (node (lf 3691175955) (lf 138548935098396) (lf 3691175955) (lf 3691175955)) (lf 1396149973036711958) (lf 14698586323) (lf 16980549861)) (node (node (lf 103914654638221) (lf 12214362166) (lf 103914654638221) (lf 103914654638221)) (lf 35738356211743) (lf 14967070875) (lf 3293443)) (node (node (lf 125906229436549) (lf 123159664394326) (lf 125906229436549) (lf 125906229436549)) (lf 7822338331541218279556) (lf 1876069) (lf 3277117)))) (node (node (node (node (lf 872488965) (lf 3244363) (lf 872488965) (lf 872488965)) (node (lf 11342766245) (lf 15301853284) (lf 11342766245) (lf 11342766245)) (lf 118211393151111) (lf 57731273252903)) (node (node (lf 96217938927759) (lf 3187075) (lf 96217938927759) (lf 96217938927759)) (lf 106114751783081) (lf 7449747535) (lf 13503516619794991923246)) (node (node (lf 118209782145159) (lf 12214255651) (lf 118209782145159) (lf 118209782145159)) (lf 136351657132200) (lf 1761367) (lf 8523849851)) (node (node (lf 8191075032088930599054) (lf 12885778496) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 860289795624386718) (lf 53332690001999) (lf 3490073))) (node (node (node (lf 1543577607) (lf 3539287) (lf 1543577607) (lf 1543577607)) (lf 10994736881380318609442) (lf 114912455614661) (lf 57731273498697)) (node (node (lf 7674566190327676371080) (lf 98965710602256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 53331750395977) (lf 129757943038128)) (node (node (lf 10404369013426366930962) (lf 1376323) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9224227824150620029082) (lf 9076798002144061571222) (lf 1139548161054703804)) (node (node (lf 4362346513) (lf 15436636262) (lf 4362346513) (lf 4362346513)) (lf 565315) (lf 123710025162911) (lf 3309861))) (node (node (node (lf 1122313) (lf 3506533) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 630851) (lf 15638241449)) (node (node (lf 7748434236364146507923) (lf 11275567132) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 169328347856932) (lf 123709085524113) (lf 2023603)) (node (node (lf 1286173) (lf 13087703092) (lf 1286173) (lf 1286173)) (lf 139101174472885) (lf 1117012018962530504) (lf 8389599329)) (node (node (lf 319523) (lf 136352864600136) (lf 319523) (lf 319523)) (lf 97926681079912863791333380) (lf 123709622460577) (lf 3391797))) (node (node (node (lf 15944059559941) (lf 3285391) (lf 15944059559941) (lf 15944059559941)) (lf 7449600047) (lf 6241787981) (lf 1941613)) (node (node (lf 5838725143) (lf 100066161770526) (lf 5838725143) (lf 5838725143)) (lf 12282388647) (lf 14698569875) (lf 16443547829)) (node (node (lf 846764701413179532) (lf 117659958689846) (lf 846764701413179532) (lf 846764701413179532)) (lf 34638576148511) (lf 53332555817045) (lf 3482023)) (node (node (lf 1026919682631049348) (lf 15772336214) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1630279) (lf 13134568226422340206660) (lf 3408193)))) (node (node (node (node (lf 10000343173) (lf 3293521) (lf 10000343173) (lf 10000343173)) (node (lf 15637749927) (lf 15436071014) (lf 15637749927) (lf 15637749927)) (lf 8486466154191170060422) (lf 13208364209916567142438)) (node (node (lf 113810124955783) (lf 3441021) (lf 113810124955783) (lf 113810124955783)) (lf 12953460911) (lf 14966989007) (lf 16040714415)) (node (node (lf 963870385950048390) (lf 13422362659) (lf 963870385950048390) (lf 963870385950048390)) (lf 4094124083) (lf 1540278906820018198) (lf 16980598971)) (node (node (lf 8191210140077751713934) (lf 12885934144) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 4362592289) (lf 69825498701855) (lf 3326235))) (node (node (node (lf 2617434119) (lf 3211615) (lf 2617434119) (lf 2617434119)) (lf 1925295) (lf 119310502125705) (lf 15638257893)) (node (node (lf 7674638256168252833928) (lf 109960827043856) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691405331) (lf 123709085573321) (lf 811091)) (node (node (lf 120407194837147) (lf 14362673238) (lf 120407194837147) (lf 120407194837147)) (lf 68723570860085) (lf 123709622509781) (lf 8523833439)) (node (node (lf 88521357631633) (lf 16644595832) (lf 88521357631633) (lf 88521357631633)) (lf 1614019) (lf 1008928926708973774) (lf 3309863))) (node (node (node (lf 4899020805) (lf 3424615) (lf 4899020805) (lf 4899020805)) (lf 15906349229) (lf 745539) (lf 16712016073)) (node (node (lf 117110136348821) (lf 10469531676) (lf 117110136348821) (lf 117110136348821)) (lf 12148170901) (lf 1728595) (lf 1859795)) (node (node (lf 10478020867438799962124) (lf 123157382692916) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 139100905971885) (lf 6376104027) (lf 1729451534465302624)) (node (node (lf 55528894341157) (lf 123159530176596) (lf 55528894341157) (lf 55528894341157)) (lf 125908377215173) (lf 123709957996704) (lf 3522869))) (node (node (node (lf 86321394720901) (lf 3391859) (lf 86321394720901) (lf 86321394720901)) (lf 11879702671) (lf 7315497029) (lf 15906676909)) (node (node (lf 47830836371475) (lf 109961766567966) (lf 47830836371475) (lf 47830836371475)) (lf 12953510069) (lf 1531274456545771588) (lf 16712130775)) (node (node (lf 52231030448159) (lf 12214689846) (lf 52231030448159) (lf 52231030448159)) (lf 69823216672799) (lf 53332555767885) (lf 3227913)) (node (node (lf 10846928735012479320070) (lf 125359358771296) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 47833655336967) (lf 13134568226422339960868) (lf 3178821))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x146a38dc66d0e35 0x138428e4a3387fa 0x28de328844e946b 0x148251cc89d10a5) (w 0x28ee3c8877d105e 0x12340434a3d8252 0x1cf4364873a947f 0x1cf62cd85208e77)) (q (w 0x20ba520c2b905a9 0x29164058a43914a 0x1e44523c8a50fc1 0x494525c2ef1493) (w 0x1b2c3084a4d8572 0x1ecc0f2460b8c16 0x184600287630eca 0x18a2527c28d0149))) (q (q (w 0x49236bc6d70dc2 0x25405c4a5181fa 0xfc204ac4710116 0x142c287867b005a) (w 0x13bc378871d0e6a 0x2956521879094a7 0x1840948a578a3a 0x296e361851c94b3)) (q (w 0x143628a86cd0a19 0x1bc439a86db0a1d 0x297615c82ee8a2b 0x13842804a5f820a) (w 0x228e45288a294c3 0x14ea531c1050a3d 0x102429ac5350daa 0xf84288453b8b6a)))) (q (q (q (w 0xd0c16a4a6581c2 0x1cf2534c6c314cf 0x19ec4b0473d81ee 0x19ec4f04a6b92d2) (w 0x1bcc5164a6d93d6 0x1b4439a4a6f8dda 0x26740e4890e94e3 0xe341204a739412)) (q (w 0x179c30c4a75870e 0x262c2a7898c94ef 0x22743d14a799336 0x20bc45288228f47) (w 0x24340e4899a94f7 0x22343d24a7d940e 0xb440b38a7f8fb2 0x2a0644e87f685a3))) (q (q (w 0x140a541c4d50bb1 0x138428d8a8594f6 0x1df443e86c4950f 0x2a26373871290fb) (w 0x1c4a545c6eb0e25 0x1f62546c6fd0c9a 0x21ec41947d9911a 0x291c3ea4a8f90c2)) (q (w 0x2a4e44e88249523 0x24d44cd865b1325 0x262c32e8992952b 0x21244234a97926a) (w 0xe8c54087d6908f 0x15a419281389503 0x15a62078538864b 0x1e94413c88d104d))))) (q (q (q (q (w 0x14da54cc1670a0a 0xf642854a9b8b6e 0x2a7e2088534953b 0x27fa02ac20b00a9) (w 0x158c2e84aa18c6a 0xa8c1204aa38ace 0x9d413882ec954b 0x2a9e1ec850c84e3)) (q (w 0xb5a554c4d50bc5 0x1b9c4b44aab8572 0x19ec39d4aad8dda 0x1e9e3bc87a6955f) (w 0x2ac637386f113d1 0x1ce439d86f114d9 0x1f2c420881a9567 0x4a55ac23708c6))) (q (q (w 0x1bc439c4ab781b6 0x2aee1ab87389573 0xce439c4abd8de6 0x1f32560c15f157f) (w 0x14e23e6c2370ee6 0x22744454ac38d9a 0x13b42874ac58fae 0x2b2636085fa958f)) (q (w 0xd84565c6f30e71 0x2b3e38f8240959b 0x114a568c6f10a1d 0x1f5a569c451090e) (w 0x26fc0094ad5913a 0x2b5e340873a937f 0x20ac56cc8490fb9 0x2b7628182d715b7)))) (q (q (q (w 0x2b7e42a887b1051 0x18ba570c5fb0a06 0x20aa571c2090e0a 0x19dc39d4ae59092) (w 0x2ba6549888a95cf 0x229442d4aeb8a06 0x229633d86ac90b7 0x57a576c71d0ae9)) (q (w 0x140a577c7dd0f4e 0x1f2c11b4af18d86 0x2bce09f81968f97 0x1ab257ac4a70d45) (w 0x1b3c39a4af78916 0x13dc0a0857495f3 0x2bee15786b48283 0x2bf634182a50d6d))) (q (q (w 0x1f8a57fc6d10e71 0xae43eb82ef0eea 0x23f40094b019556 0x2c0e2c3816691fb) (w 0xc34109823d0599 0xdc41794b058622 0x2c263ec889e960f 0x11c255bc0e1156d)) (q (w 0x2adc28784ef154e 0x2c2e1b882ec956f 0x1fac291877b106d 0x2c3e1ef860c961b) (w 0x2ada588c7210dc9 0xb5255bc6eb0a9e 0x153c3894b138d86 0x2c5e37e8712962b)))))) (q (q (q (q (q (w 0x229c3f2c88d0fc9 0x2c6e44387689633 0x90258ec0050f8e 0x205a58fc35306be) (w 0x2c6e23180051636 0x205a590c2b905a5 0x166428d4b23910e 0x2c9e09f8574964b)) (q (w 0xbb2594c6870c11 0xd8c1204b2b8572 0xcbc1c94b2d86aa 0x1dc21c9c19d032e) (w 0xb1406b47718ee6 0x1dce35f85f6858b 0x1dd4412885309fe 0x2cbe16386e490a7))) (q (q (w 0x1fa441ac8491069 0xb7417b83129663 0x2cd61b88b2a9667 0x15ac59bc71d0dc9) (w 0x160c28045bf8b7e 0x11c434582409673 0x1cec39c871d0e3e 0x10ec35a4b3b965a)) (q (w 0x264c1e6898a967b 0x2d0633e8606967f 0x11c25a1c3390765 0x1ad4357849d0d0a) (w 0x95c3564b458782 0x150c3894b478d6a 0x2cc42904b498dd6 0x1ab45a3868c9697)))) (q (q (q (w 0x9f410d8212969b 0x2d4659882f0969f 0x2d4e07e82b90a42 0x127435a4b558b32) (w 0x2cf659e841b16af 0x84c13e8b598782 0x21244084b5b80a6 0x1d343ad899e9023)) (q (w 0x1e663bd879896bb 0x209c44f4b5f8256 0x2d861888b5c913f 0x1da63b587690009) (w 0x4aa3b5c6e90c0d 0xc1c4c24b638f26 0x2d865b0894e96cb 0xa0e141827d0765))) (q (q (w 0x2d825b3c4b30d59 0x12243464b618e9a 0x253a5b4c6af0d6a 0x121c1f74b6b8e9a) (w 0x13cc5884b6d805e 0x25641e6896096df 0x25ec1e6897296e3 0x1fae3bd87ea96e7)) (q (w 0x1f7a5bac2070481 0x1f7e555877b8ef6 0x273a5bbc2ad017d 0x8da5bcc3d5079e) (w 0x1f1c11b4b1d963a 0x2dee36082ec8f8f 0x118a5bec1a10255 0x1c7c5974817902e))))) (q (q (q (q (w 0x9f410d82410426 0x4aa5bfc6b5168e 0x1dde40787770f2a 0x2cec5c0c207129d) (w 0x28c451588f10dce 0x2e0e20a85830782 0x141a5c2c0570255 0x29023bac775104a)) (q (w 0x25ac4cf88258686 0x8241878311130a 0x20ac3bc87dd129e 0x2e0459d88f10a0e) (w 0x1b9c5158a17079a 0x2e0c51884150782 0x18223bcc40f13b6 0x2e06374882b8cf6))) (q (q (w 0x1f5e3eb889d0f25 0x2dfc33d8b6d0ed5 0x1c4c2928a2b1702 0xf043bc86e91462) (w 0x189431080530dfa 0x1de620784fb0c46 0x1cec170825903e1 0x2cca5b6c76b005e)) (q (w 0x28e44064b33842e 0x2e0e3438b6c9703 0x1cec170825903e5 0x11c45c18681170f) (w 0x2ccc372871d0cea 0x1b9c10b83c10732 0x7cc11c82129707 0x2e2610b830d060e)))) (q (q (q (w 0x2db610b8b6d170d 0x2e1e10b8b891269 0x2ccc0f880091609 0x1c7437282f705ba) (w 0x9745c3868708e2 0xf045c18b6d0cde 0x1494373821700a6 0x188c31086fd0e26)) (q (w 0xb5a16ec6e7082a 0xdfc5264b0595e2 0x2bc0184b3381ea 0x4c072819f0332) (w 0x52437282cb065a 0x11c412088f90e3a 0x1a0c33d8b3307da 0x1abc0d9848909ba))) (q (q (w 0x86c10e88dd16fe 0x2cec293852b0a4a 0xf044cc896d0e26 0x1b9c27d80530b8a) (w 0x82410382dd0eaa 0x103c20a8b610ef2 0x1bf431086250c46 0xb763aa8952815f)) (q (w 0xc3c5b08779015e 0x21ec40740af8622 0xb32407c795065b 0x6ac5994b6d81a6) (w 0x2e1e03088b49707 0x140a5c4c6890c11 0x1cea5c5c60d078e 0x9043408b4504aa))))))) (q (q (q (q (q (q (w 0x2d1638e871f08e2 0x19d45a24b8d8dca 0x1b9c1e082f70dca 0x188c31286210dfa) (w 0x1c4a5a2c20d082a 0x2d143738b8f8a4a 0x15d25a2c6210dfa 0x84c11e830d16da)) (q (w 0x23725c8c71d00a6 0x1ce25c9c1bb0366 0x1b945c8831305b6 0x1abc34084710e3a) (w 0x189437e83c10a4e 0x9f411f86e7082a 0x2bc5a280530426 0x4a2057c6210c46))) (q (q (w 0x2bc38942db9492 0x2e3c37386210dfa 0x2be31086fd0dce 0x140c293ca930f25) (w 0x1d943b180049493 0x1d963aa87788ec7 0x26743bcc3111299 0x2d840578765168b)) (q (w 0x1d960dd8124815f 0x1df43c8830d133a 0x260c07e851f105e 0x27ec18184e107ee) (w 0x290c3ea4b8f815e 0x2d4c2cc8a309723 0xfdc4a682091306 0x25a405789fb03f2)))) (q (q (q (w 0x295428f4b53971e 0x138407e8b8f94a2 0x2e5e5a8851e972b 0x4925ccc0fd0572) (w 0xb5a5cdc5010a4e 0x2d4a5cec1d503b2 0xdbc1794b5396c2 0x2e865a786b4973f)) (q (w 0x154c21d862500a6 0x1bf45a986e70e26 0x171427d80af0c42 0x2c962708b249747) (w 0x1d544fe873d1221 0x39401880b10332 0x7cc2b884f70026 0x19ec59d8b7f08e2))) (q (q (w 0x1ab415a866f0d02 0xbdc2df86b5168e 0x824106830305f2 0xfdc1e080eb1746) (w 0x10ec311862500a6 0x154c2058439087e 0x1bf45a986e70e26 0x171427d80af0c42)) (q (w 0x24fa058c82f0732 0x2c1c4bb42b58412 0x7e41fb8b25056a 0x27f4270851e856b) (w 0x1f8441780b1056a 0x23c2058c0af07ee 0x28ac2708b3b1672 0x2e84373820d13fa))))) (q (q (q (q (w 0x189402983c10eaa 0x1c4c2a9840b0876 0x188437e8b530dce 0x208c2e284fb015e) (w 0x2e82058c0b10efa 0xc344cf42b585d2 0x27f42708b9912d6 0xc1c4bb443f83f2)) (q (w 0x2d944cf45bf931e 0x2ce446e443f887e 0x26644b6820d1676 0x3dc47b4b078dce) (w 0x6840e081251677 0x2ce446d835d0506 0x2c1c18883070426 0x20bc3be87911046))) (q (q (w 0xf042df84e1164a 0x10fe1fb8053087e 0x16fe1ae81c10505 0x102c05882b5087d) (w 0x1b9c38985530876 0x1bf427d80af16a6 0x189431080530b8a 0x26342a18b5a815f)) (q (w 0xad62a7841a8163 0x27b221dc3c113ba 0x10ec5a4843f8eaa 0x2bc312805316ae) (w 0x188437e86e70e26 0x10ec28b8b3c8877 0x9f4103820d0162 0x2bc31280530782)))) (q (q (q (w 0x1b9c31086fd0e26 0x10ee5ac87128163 0x17c095482f8a2e 0x2c963aa894e960f) (w 0x1b9c4174b3d926a 0x18940298b3d0436 0x2772417c6210dfa 0x26325a3c40f0a9e)) (q (w 0x2d645a48b53887e 0x2bc31280530436 0x1b9c31086fd0e26 0x10542928b8c96b3) (w 0x17141e089e70aa6 0xbdc31186250c42 0x24fa17bc0530426 0x2d1c5ac82f70a86))) (q (q (w 0x1c4c05780b1105e 0x2c637386210dfa 0xbc217bc6e70875 0x150c17b443b8572) (w 0x2d3c49e86e70e26 0x1bf40588311060e 0x2bc312862100a6 0xf042058ab68163)) (q (w 0x1b0c17842f780a6 0xfac30645258a3e 0x188437e8b488c47 0x18943108b56905f) (w 0x9f402983c10836 0x8fe11f82f7105e 0xc3c11f83030425 0x2d844f5423f80a6)))))) (q (q (q (q (q (w 0x2c4057823f05ef 0x1df43f082f0847f 0x2c405782f68efb 0x27ec5aa8982815f) (w 0x1e5c56c82d485ef 0x203e40781288fc3 0x253a417c3eb0a19 0x24d255bc93f0b32)) (q (w 0x28c256cc96d0412 0x253217bc1f905ee 0x2d844b482f70612 0x8fc05883f7082a) (w 0x1c4c5a482b48163 0x2c411fc6eb0782 0x188402986fd015e 0x2c62768536815f))) (q (q (w 0xad619a83330dc9 0x147a17bc2850149 0x2cc428f462181d6 0x2a4416a42f585ea) (w 0x2d1e0d88b949663 0xbd61bf810505e9 0x2d3e35a84890d5d 0x154a5aac285014d)) (q (w 0x1d225abc4150816 0x148235cc6190d72 0x18625acc3fd0b52 0x29825adc51f0d7e) (w 0x25c05e4b618b1a 0x2dfe2c6850096cb 0xe52446c88d114d 0x18b25c6c2390476)))) (q (q (q (w 0x2e6637e86410bd6 0x14ca5d0c80d0869 0x16c42994ba38b6a 0x13d429c4ba589e6) (w 0x14e25d3c707021e 0x14025d4c53d0baa 0x9025d5ca3514f6 0x140a1a7c34f06b2)) (q (w 0x2e042184bad967e 0x1a443498ab4975f 0x2ece26a84549763 0x18a2522ca450861) (w 0x29ec28f4bb58bd6 0x29ee27083fd14c2 0x1cba5dbc4c90bc5 0x212442b489f913e))) (q (q (w 0x2b7e56f85f69773 0x218242fc88d10bd 0x16dc2f0486190f6 0x130c2da85e0911b) (w 0x2ef626785e29777 0x1d225dfc5b10bb9 0x2b6c2824bc18d7a 0x215643d88548a0b)) (q (w 0x2f0e0fc83f70c59 0x2c25e2c13d066d 0x19ec39b40b18a7e 0x2f263a589ea978f) (w 0x6725e5c0490c59 0x8c3064bcd813a 0x195426a86b4979f 0x2f4e247808a97a3))))) (q (q (q (q (w 0x14d23b8c7710009 0x1c0c3164bd58b62 0x26125ebc5eb0c7e 0x130c35a4bd98e96) (w 0x2f762f3861a97b7 0x1fea5efc32b0dc9 0x179c30e47fb8ffa 0x114a5f1c3fd17c3)) (q (w 0x1e5a5f2c4d50c92 0x3408e4bb99772 0x1094281411d8242 0x19f41ed86068243) (w 0xd6c1a8824097cf 0x2fae2f5862697d3 0x1eba5d5c4e11755 0x104c5f247af8ffa))) (q (q (w 0x118c591880097cb 0x1b64307480187ae 0x28525f6c7351647 0x293a5f7c9d9079a) (w 0xa451f4a4f895e 0x2d560258b54947f 0x1a8a025c04b05ed 0xf0421042f78ce2)) (q (w 0x10761e0841c8843 0x106a1e2c3c50bd9 0xefc1f6441b8782 0x13e61e184f887db) (w 0xfba1fac3bf07e9 0xefc1f843ef877e 0xfce1df83f287e3 0x107a29dc5450a75)))) (q (q (q (w 0x19bc346441f8782 0x1a363388af48bdb 0x2db2351c6ff1691 0x199c33c4af58666) (w 0x7fe0eb81fe8cf3 0xb02100c1d70401 0xeec27542c183b2 0xf5e1db83d689d7)) (q (w 0x78a203c3b9080d 0x19a434c41e383aa 0x1a5e33486968d33 0x7922f4c66b0bd1) (w 0x1bbc59441e583aa 0x2c3e37a8b0e9653 0x188a5a4c6ef1711 0x18dc5f146238dea))) (q (q (w 0x2d6607b8b5896db 0x2fb25c4c105173d 0x1c8c5594b9f8dde 0x294e2378a529567) (w 0x252334c6691761 0x7543084095801e 0x1dbe3b780048c23 0x123b3c7670009)) (q (w 0x1e2c06340058eda 0x31e3c680c68edb 0x8da3c5c7c3046d 0x1f2411b478d8f8a) (w 0x9ee3e7827a846f 0x118a160c7d30581 0x205423147c39026 0x1f2640c84628f8b)))))))) (q (q (q (q (q (q (q (w 0x118a3e7c81b08c5 0x20842754463903a 0x1f4e42685e889d7 0x1b122f4c84f0bd1) (w 0x2214362481390fe 0x206644186c4902b 0x1c6a362c8810d89 0x225438d481b9136)) (q (w 0x1db644e876c8e37 0x1e22409c89d1025 0x21ec13d478990f6 0x1e5e424879684f7) (w 0x31a3d6c8490f59 0x1ff43d440c79092 0x1ee644b87b88f53 0x1e2a3fec89710e1))) (q (q (w 0x225c3e1478b912e 0x1c6e44b871a8f87 0x1d9a3dac8990f69 0x22643c647679132) (w 0x1f1644c87c48f1b 0x1ef23bfc8870efd 0x221c40247bd910e 0x1f4e44387d2900b)) (q (w 0x12401c8771005 0x21dc11b400590ee 0x1f2643b87c8846f 0x201a3c3c8410f0d) (w 0x210440f48079082 0x1dbe420876e903b 0x1e7a3e7c8410f9d 0x1fcc3e0479f8fe6)))) (q (q (q (w 0x1e063f987808f83 0x4a235c46b0025 0xefc00943c38786 0x1fce48e8012877f) (w 0x4a1dac3b50025 0x119c00943c18782 0x11be237801288cf 0x4a40fc9390025)) (q (w 0x268c00948219366 0x21264d380129083 0x4a426c9890025 0x271c009484f9386) (w 0x21de4d5801290e3 0x4a43dc9710025 0x26bc009487f936e 0x4e4ab80129103))) (q (q (w 0x11c2008c01108e1 0x3c238400b8016 0x11c60ed85e8801f 0x294a0edc1db0fa5) (w 0x1c04a45e988d2 0x13c41f083c2812b 0x1f4e378850f0a1a 0x220e1a1834511dd)) (q (w 0x221615e82bb1639 0x135432a83df08a9 0x3c00889be910f 0x18b244aca230016) (w 0x226610488978e0a 0xd9244dc7eb05dd 0x1cd435b871f054a 0x195c377867b0e76))))) (q (q (q (q (w 0x19f426786ac913b 0x24e61bf8a5e923b 0x1c324abcac505a9 0x198c229497195d6) (w 0xff44b1498989aa 0xffc3b449a392b2 0x269e28e852109d2 0x26ae2d385a30f9d)) (q (w 0x26be50b83cd13b5 0x26ce1ba836f1309 0x26de4ed863b142d 0x270e483863b11fd) (w 0x271e4bd863b12e5 0x294e4f0863b1391 0x1d64562c7531461 0x2ec626185d8963b))) (q (q (w 0x2f8e4ac863b12c1 0x2fb650a863b13b1 0x2fc61ea80771531 0x297a5f9c3c70bed) (w 0x2fd61b782b91662 0x2fde27284e31635 0x10d25fcc74d145d 0x149c28347778eee)) (q (w 0x160c5fec12b17f7 0x2a4c57882d497ff 0x95c5674c0195aa 0x902567c73b0e72) (w 0x1da214ec2a7053a 0x1b6c29c42a781de 0x16ec2798b269807 0x143c74c058e3a)))) (q (q (q (w 0x3bc09241098212 0x301e15f82ee8f1f 0x742834c0981de 0x26141c589109817) (w 0x303e0768124981b 0x1404608c6c305dd 0x1e4c3c88a93148e 0x1ce2609c0f5024a)) (q (w 0x12340454c158e3e 0x306607a8128982f 0x306e06d80e10769 0x225260ec0e10a1d) (w 0x213260fc5bd0b76 0x3086005800f0022 0x21c2611c07f017d 0x3096515800b001e))) (q (q (w 0xbba153c0f9054d 0x44c54f4c2781ea 0x30a63d78182953f 0xc741c182370fe1) (w 0x1fc637c8a648707 0x29960868113137d 0x13fe1dd83b709fd 0x30ae3e1886b0cf1)) (q (w 0x91e333824708f2 0xeca615c6671855 0x105c0074c2d94ea 0x1c0c2078532882f) (w 0x19c41438b1e985f 0x30ce020861c9863 0x17e461ac855111d 0x2fda61bc5e70e1a)))))) (q (q (q (q (q (w 0x13fc280850707a6 0x30ee24d86189873 0x224a01fc03f1865 0x1c325afc70d16be) (w 0x22443864c339116 0x224a61fc797187b 0x310638681290f32 0x234c48881c51859)) (q (w 0x179c2fb4c2d9456 0x31162418c2a9887 0x1ce2623c68314e9 0x17da624c2e70dba) (w 0x1bcc6244c4b8906 0x313661f81249893 0x189a627c7990249 0x13b42894c51881e))) (q (q (w 0x315626c844e98a7 0xefa62bc6770e69 0x12ec21a4c59805e 0x317610682fc98b7) (w 0x208262fc751142d 0x20860058011001e 0x318627685410ad1 0x267a631c7970249)) (q (w 0x1d444f64c658ea2 0x31a614f824098cf 0x31ae17e80530a79 0x3192610c9991841) (w 0x11e44294c658eba 0x19ac2fb447588ea 0x3d417844798cce 0x1c34430888e90a7)))) (q (q (q (w 0x1a6c20a84b098db 0x31be2de8099098e 0x98a638c0110781 0x2f12040c0810d06) (w 0x311c35b4c738e3e 0x8343144c478766 0x3c43b4c758d3a 0x31de4fb80110016)) (q (w 0x2e263cc75113f9 0x45c29c4c7b814e 0x28ba63ec7070822 0x32064cd8c7f8eaa) (w 0x320e5328c1f0a69 0x1cea642c71d0e71 0xb6c1794c878d06 0x322e38e88949913))) (q (q (w 0x323615981c50765 0xacc26c81c5188d 0x15042768c2e988f 0x189c1438240985f) (w 0x1a0c36c871f0c5a 0x114a647c73b0e72 0x324e3248c91881e 0x1af464ac68f0e91)) (q (w 0x32663a68a2c992f 0x276a64dcad71129 0x36c2874c9d8eaa 0x328638f8736993f) (w 0x2612651c69d0c5d 0x1d344cf4ca58eaa 0x32a60078c58994f 0x25b2655c00b07e1))))) (q (q (q (q (w 0x1fac4324cad994a 0x16742ca8816995f 0x32c654985028b2b 0x309651580111849) (w 0x142a659c6df0a79 0x143a65ac4ed0a86 0x2b5a65bc4ed0a86 0x16f46104cb986c2)) (q (w 0xaa46344cbb8b76 0x32f63a689ea98d3 0x32fe07583f70a79 0x330629e86df0c59) (w 0x31c6204841118e1 0x1152661c0db0781 0xfd42284cc587ba 0xa1c1094cc795a6))) (q (q (w 0xf12664c62d0c4e 0x8c22543c58ce6 0xfd4225467388a6 0x333652382f29997) (w 0x1132667c0db0a21 0x45c29a4cd1808a 0x13d41e14cd38822 0x335e3d4816299ab)) (q (w 0x2ee15080970175 0x143a66cc75513f9 0x1b5466dc73905c6 0x240a66ec7130da2) (w 0x18462d4cdf81ea 0x3d41b782ee98b7 0xfc2671c6c319c3 0x7741174ce58916)))) (q (q (q (w 0x33a61fb842e99cf 0x33ae1b681fb05d9 0xa9c676c1fd05e1 0x33be3e587c70ede) (w 0x125e24b84950c31 0xee41db842d1341 0x33ce12681e299e3 0x55267ac3d50a0d)) (q (w 0x12fc2f04cf781a2 0x29267dc5b919f3 0xa260cc81970512 0x108267ec46d0b66) (w 0x1bac2884cff894a 0x34062c8851a8a23 0x340e377867b0e69 0xf342184d058e3a))) (q (q (w 0x2f2e0238bca9a0f 0x207a684c67d0d6d 0x129420e4d0b8016 0x13d429c8d0d8a6e) (w 0x3c6854d0f8dfe 0x18e44a24d0b8022 0x1ffc1eb4d119276 0x7b430447ff8ec6)) (q (w 0x19ec4a14d138cfe 0x189c05786289a2b 0x34662f586089a2f 0x346e32085eb0ed5) (w 0x141a68ec4ed0a71 0xff42904d1f879a 0x19042f58d169a43 0x9346154d238dfa))))))) (q (q (q (q (q (q (w 0x3c407d87709857 0x349640b8463134e 0x349e2908a8f0c31 0x2b82694c4ed0a15) (w 0x9c05a4d2b879a 0x152c1ef850a816b 0x34be29f8ac69a5b 0x2d6e521885b16b5)) (q (w 0x140a698c4d50d6d 0x12fc2ec4adf95be 0x13542f04d338b6a 0x140269bc5451a6b) (w 0x147a69cc55f0aca 0x18445e4d3b81fa 0x12cc26d842f117b 0x4a2217c3b70772))) (q (q (w 0x291c44448bd917a 0x318e63187dc9a7b 0xd0c0d88d3f85aa 0xae408c813f11be) (w 0x15bc29b80eb12de 0x204a6a0c6ff0ae2 0x1ce44e04d438e2e 0x290419c83451a8b)) (q (w 0x2694281882d0ef6 0xedc1dd85430e22 0x14dc0688d408e23 0x15c42b9896f0e22) (w 0x143a388c6ff0ade 0x1bac6a0c50b005a 0x352618889369a8f 0x1c463888d4b930e)))) (q (q (q (w 0x24da6a6c6590e25 0x1c446a7c955061e 0x2ffe0d98bfe8e23 0x160c6a8cbfb0249) (w 0x1d3c4e24d538366 0x355e3a689c49aab 0x13fa6acc755130d 0x29044aa44ff8b02)) (q (w 0x1b9c39c830d0672 0x35760dd8a509ab7 0x13fc4e08d5b130e 0x20dc3bd87990ae6) (w 0xeec69d88311526 0x357227fc9a90772 0x356e69d88370f32 0x4926aec3b90776))) (q (q (w 0x1ce41ae88df0366 0x3f42b98d5d130e 0xeec69d88370f32 0x27126aec6eb0772) (w 0xef415c88130e2e 0xee41dd8d3b1062 0x26946ae89c11a9e 0x269227fc9a909fe)) (q (w 0x6842ee854d0a06 0x2a4c27f89ad024a 0x34ec41b88310f32 0x15bc1db83bb0772) (w 0x141a27fc9a901fa 0x198449b4d5d8b06 0x25bc38884fe9abf 0xeec1dc8d3a89ff))))) (q (q (q (q (w 0x1e640d88a508e23 0x25526b0c711106e 0xeec2814d63861a 0x20c45498d65876e) (w 0xb526b3c9a50e22 0x1d444e24d6995b6 0x35b641185029ad7 0x27046b7c74b1389)) (q (w 0x35bc55e89c09ae3 0x1c9c16a4d738ae6 0x35de444870c9aeb 0x35bc4de4d799486) (w 0x15142ec4d7b89fe 0x18ec4d08d7d89aa 0x26a439c86ef1362 0x2904388870d0672))) (q (q (w 0x2a4c3bd8a431116 0xeec281882d1046 0xb40714d7f876e 0x15c4287850b0196) (w 0x360e69d89a89b03 0x1f545218d810a7e 0x1ce419c835d05aa 0x27046bf89a50de2)) (q (w 0x15cc1dd83b91af6 0x35cc4aa82b90ade 0x35ce27f89bd12de 0x35ee06e83e10a19) (w 0x360629b86c70a1d 0x1ce46c2c33905a9 0x26b26c4c9c11b0f 0x26f46b98d8b9ad6)))) (q (q (q (w 0x18ec2fb4d7389fe 0xedc33b867b1362 0x1d4c4e24d8d877a 0x364626d85de9b1f) (w 0x26f26c9c4d51341 0x261c27f8d959b1e 0xee453144ff9ae6 0x102c3134a638776)) (q (w 0x365e050819c9ae7 0x414614cc29106d 0x32aa531ca630b36 0x16dc2ee4d9987d6) (w 0x31463818c509b37 0xeec1dc8c290a45 0x350e15c8d429853 0x3676008800b0769))) (q (q (w 0x141416a4d9f8986 0x2f1e3778bc68a0b 0x30d42fd4da19362 0x1c0c29c4da38e1a) (w 0x369e51c8c329b4b 0x1cea6d4c25d03e1 0x4ec46f4dab86ba 0x15a638185689b5b)) (q (w 0x367a6d7c35d0e71 0x18142894d9f899e 0x36ce6bc8d3a9b63 0x365a6dac30b126d) (w 0x1bc46b84d978b72 0x26b26dbc0cb01ca 0x1d44005844f0986 0x26d438d8ad7081e)))))) (q (q (q (q (q (w 0x18ec31a87ed1342 0xc841a689a90c66 0xb5469d85f703be 0x290c43e88550bfa) (w 0x208c41486770ef6 0x140c391873b105a 0x55c06e89a50df6 0xeec4dd83b91b6e)) (q (w 0x1c2c22f83bd076e 0xb44d889550572 0x117e6db816b003e 0xb5438a87271a89) (w 0x20b4411877b10fa 0x5ac06e89a50a06 0x5ae1de83b70776 0xca419a8d6f1a89))) (q (q (w 0x255415c816b02a6 0x25bc1cc845f0196 0x36d427f80cb076a 0x3440ca811882d7) (w 0x26d42a08c2f0ad2 0x13b431d86351342 0x117e1ae8d70832b 0x26844d4863b1b65)) (q (w 0x268237dc54b0a7e 0x26b42a588511b1a 0x1c543a8850f10fa 0x1ce439d89c50db6) (w 0x117c6b789c10de2 0x1bea22fc3bd0776 0x362237dc3bb0772 0x363436d88590ef6)))) (q (q (q (w 0x1f4c28a850f1342 0x1bc439182b90df6 0x360a37dc9b11b16 0x215439285f7032a) (w 0x1f543ed8a4310fa 0x1bec4e0834b05aa 0xeec1dc845f11be 0x25bc15c83bd076e)) (q (w 0x5ac4d88db512aa 0x6563398cca82d7 0x34c426a85450d02 0xabc2078d8b08bf) (w 0x18d44e089a1136a 0x26a449b86330c76 0x2904388870d0e4e 0x1dec521887d1116))) (q (q (w 0x140c41688231526 0xeec4d8816b134a 0x25bc15c83bd076e 0x420b5cdb512aa) (w 0x2841468657123a 0x16dc0e4819d062e 0x54c0a880d114ea 0xca41ae835b17d2)) (q (w 0x27143a589c1155e 0x26b46da870b1376 0x1bee27f816b1ad6 0x27043778abf1481) (w 0x1dec40987151aea 0x26a469d88371062 0xef41dd83b90df6 0x36d44aa896f0572))))) (q (q (q (q (w 0x3741da416b82d6 0x10bc6c946fb8196 0x1c6e6c78986885f 0x1c6a392c89b106d) (w 0x36b447d416b82d6 0x6a407a8a4c8fdb 0x14fc568489b86de 0x332e3bd82d4923b)) (q (w 0x36626a2c7551389 0x1f4c28685b90912 0x70c37d85dd0bc6 0x1cd4194815502a6) (w 0x15346a386db0e72 0x1bee1da86e71376 0x1bec6bacd451359 0x35166a289868df7))) (q (q (w 0xef41dd871510f9 0x290419c87391b13 0x140c41688230ef6 0xae437383b70776) (w 0x16e4244800a9b27 0x2b942814d998bc6 0xedc1dd8a410fba 0xca40a9836112aa)) (q (w 0x36642ee4dad8672 0x36d654287109b33 0x70c6cc85471352 0x1cec39c871f02aa) (w 0x1b9c1db83bb1376 0xcd439c4d999b5a 0x26b46d68d9902a6 0x25bc37d89a51a8a)))) (q (q (q (w 0x5ac4de86e709fe 0x35b219ac987076a 0xae41db83bb1b12 0x17826a2c9a50df7) (w 0x1dec42c4d6d898a 0x36b652a81249b33 0x5ac4de8d490669 0x14dc2528538866b)) (q (w 0xeec1dc851e9b6f 0x1bfc2a185369b73 0x36f637387389b77 0x6b60d681b50fd9) (w 0xee42a68b471349 0x21f43ea82d4836b 0x16a40d48c288fdb 0x237c09d88fb020a))) (q (q (w 0x35861b8812d1ac2 0x14dc2da8ad70021 0x26ec6b089a90a8e 0x26b26b0c0d101aa) (w 0x35864e28d610eaa 0x3f40d98dad0a45 0x36b62cc83bb0772 0x35126dfc54d1a89)) (q (w 0x36b44d68dbf0a1e 0x1b9c1868955138a 0x2a6e2a38a9a9a8b 0x1b9c37d8cb71349) (w 0x35446f8d451352 0x35844c3830d12aa 0x309a37dc0cb0da2 0x204c3f14d458572))))))))) (q (q (q (q (q (q (q (q (w 0xae41de83bb1a8a 0x36fe3f58a5e9b5b 0x4ec47d837f1b59 0x261c18689550df6) (w 0x1b4438a89c51ac2 0xeec28246fb9b7a 0x2a6c6ba4505876e 0x1b9c65b4d6182a2)) (q (w 0x358637f8d609aeb 0x29040c187ad0fb9 0x25541b780f50352 0x358409d836111f6) (w 0x35409685370b22 0x1bfc194833901a2 0xd846c989549ac3 0x160c66b882c9b27))) (q (q (w 0x6b46c988df1aba 0x151c2a189ad134a 0xce409683b71ac2 0x2d1e5a388de835b) (w 0x1dec520895506c2 0xce41dc8711106e 0x1b9c0da850e99af 0x35863cc8764836b)) (q (w 0x237c0da8d5b1359 0x335c4d283bb0772 0x153453189ac836b 0x23ec287836f0352) (w 0x335c4d281b50276 0x1b9c09681ad1352 0x2e3a09dc0d50196 0x3f41dd83b90366)))) (q (q (q (w 0x1b9c2a6850e835b 0x1c446008830836b 0x6b44d681b5134a 0x160c28241ad876e) (w 0x14146ba89a48a0b 0x26a437f8a9b135a 0x5444aa82b9035a 0x261c1ae835711be)) (q (w 0x1bec19c83290276 0xcd406580d501a2 0x5ac4de84ff12de 0x6b6148822e8277) (w 0x4ec4e08d571359 0x103c3268ad28523 0x14164dd8d9e866b 0x204a37dc74f130d))) (q (q (w 0x191c38948df8572 0xc3437d4a638dfa 0x190458b46fb92aa 0x335e07e8522971f) (w 0xeec1dc85471b05 0xeec1dc8cd69aaf 0x356e1bf8d4499af 0x335c4d485b711f6)) (q (w 0x206440a88350fd6 0x1c5c1de83bb0572 0x360e37d8d758b22 0x20626c9c1cf0bbd) (w 0x1c5c1de83bb0572 0x176237dc8350df6 0x1bec6ab8d830a0a 0xa4427f813b1382))))) (q (q (q (q (w 0x4ee0b589bd12de 0x15344d48db51349 0x5ae1db83bb0a8e 0x1c4a148c6eb196d) (w 0x4ec4e244ff8ca6 0x14cc02885368277 0xc446ac89ac8df7 0x1b9c37f87130a8e)) (q (w 0x13b42a186fa996f 0xd145204d578dfe 0x367e3d687e89b07 0x1c4a6aacd551a95) (w 0x27126d6c6e70dfe 0x35544e08937196e 0x2b5c1f74cb79abe 0x127c279800e9aab))) (q (q (w 0x114c56985390a6a 0x11c02786ff0a92 0x2b4e089853c808f 0x357e37f85470e25) (w 0x261a6dac1c30bb9 0x6840e78c2906de 0x2f2c6634c29820a 0x1c4c36586eb0dd2)) (q (w 0x1bf4003864d0826 0x37066b389a89b7b 0x370e4d6854d1acd 0x182266ec6e719b9) (w 0x371e39b8dc585c2 0xc345668b47130d 0x1b9c1dc87130da2 0x37262c885d8968f)))) (q (q (q (w 0xfc46e5c48b0e69 0x1a041f84dcd8da2 0x133c0074dcf8cf6 0x17742f1856f093e) (w 0x374e03081289ba3 0x37440d081c71179 0x3f469d88370f32 0x22f61dd89bb0772)) (q (w 0x16442b78c29029d 0x1762614c8fb025a 0x20cc1968c29085e 0xee445e8dd11a76) (w 0x26b400683bb1376 0x2a0a45ec9a91b86 0x344dd8dd11852 0x22f44d08dc3135a))) (q (q (w 0x35d42f04c299352 0x261c0e48d6309aa 0x33744d24d638e9e 0x1c425a3c65f168e) (w 0x3f417787e9106a 0xdc44b789550572 0x30a46b189c1168e 0x26b46e188bd1342)) (q (w 0x25bc09d8cb71352 0x33762b785dc968f 0x72467d8bb7001e 0x33ec5a3898699f7) (w 0x22f44d08c291376 0x32dc4d489ad1b86 0x22f64e2896f0276 0x2d1e4e28d491ab1)))))) (q (q (q (q (q (w 0x1bc454e48bd917a 0x32de27685411853 0x26ec53a8bcd0481 0x1c7c2b98152979b) (w 0x35261a582d499f7 0x26f26acc4c108a9 0x36526b1c8bd1ad6 0x332c41b4d6b917a)) (q (w 0x6740758db91997 0xe3404e856f0392 0x2fa415c8153029a 0x1ce44aa83390652) (w 0x1bc46b589871576 0x358c4d6896f1376 0x359c09d800d19f6 0x2bec49b409d92de))) (q (q (w 0x17dc00786330956 0x2b5c2ef89b10ade 0xedc4dd842f155e 0x1cec33b81cf077a) (w 0xcb46c7898706ba 0x34ec41888331472 0x4ec1dd83b9013a 0x26b44b788bd137a)) (q (w 0x122420b409d9ac6 0x16dc08985df0a7a 0x1b6c38f857302aa 0x3a0aac00d0da2) (w 0x5dc2b785b5091e 0x1bc44d280e71afe 0x554566873912aa 0x26ec0e7835d0e76)))) (q (q (q (w 0x53a073c007001a 0xeca0aac56f0b6e 0xcbc2ef873b0d56 0x53c0a981c90652) (w 0x1bcc6bf8954829f 0x14fc39c8417934a 0x5245e685dd06b6 0x105a2b9c1130392)) (q (w 0x53419487390de2 0x55467d814f0ae6 0x26a438d80e7001a 0x4ec45e89bd013a) (w 0x2766b189ad12de 0x39e0c18d9f05dd 0x352209dc5b7153d 0x2746b8414f8572))) (q (q (w 0x370204ec8bd137a 0x5564b785450a96 0x1ada20bcd651349 0x24dc6c68573855e) (w 0x10be217870d0c66 0x2a4c19688551116 0x10ba45ec9a11052 0x290c51c832d1112)) (q (w 0x26a469d88311066 0xee445e84170a7e 0x5544d0896f0776 0x5566b88d8f130e) (w 0x49220bc759130d 0x10be1db83bb1492 0x261a20bc1c9082d 0x19ec4e087590616))))) (q (q (q (q (w 0x1bdc49b81e90c12 0x14160078504917b 0x270433d87350e3a 0x178c26784c31ade) (w 0x18e44b84a499376 0x2baa54fc3b70776 0x23ea55dc3b70776 0x10bc4d480f50b6e)) (q (w 0x268426a85d9172a 0x17ac4da83b9153e 0x1bdc52481a1117a 0x313a217c96f02aa) (w 0x1c3447d889301ea 0x18e439a89c1082e 0x34b428589a10c02 0x29240d0842f134a))) (q (q (w 0x1b6436f85eb136a 0x1bdc0aa896f117a 0x105c32b8936882f 0x26a46bc8710882f) (w 0x18d449b89890822 0x1762217cbe5136a 0x1c6a300c421094a 0x339c2fe471b855e)) (q (w 0x34c435a86770c4a 0x198c26a83bd076e 0x10bc4c4871b0c02 0x1c444188a390a2e) (w 0x902217c93709aa 0xa9414d878b0636 0x9cc0f186b10f66 0x187433b824d0d1e)))) (q (q (q (w 0x216c2fd85f70c32 0x1c3444588891472 0x26d431a89370cc6 0xee421789a91926) (w 0xc4dc891b1376 0x135416783bd076e 0x17f6278850e885f 0x1ada300c6f91836)) (q (w 0x18041fa848b0e36 0x8c26a8069076a 0x105c4d8842f0892 0x10be49b896f02aa) (w 0x103c4d480fd1479 0x176431a8591136a 0x18044d28abb0e1a 0x15c034806d076a))) (q (q (w 0x24dc33184550896 0x13542f181a1085e 0x26c40aa896f0772 0x18425e43b5882e) (w 0x115c22d87b7103a 0x10c412681e30b8a 0x20442fd85f719e2 0x1c3444588911472)) (q (w 0x26c41da89a10c76 0xedc00183b9082e 0x3672001c2cf077a 0x19ec65041e3801e) (w 0x130c4dd8504876b 0x78e4dd81e2882f 0x176a217c5eb0c19 0x16c457644498b72))))))) (q (q (q (q (q (q (w 0x116e574870c88af 0x2eda25ec63b1b41 0x112c09583f50342 0x324c207805700da) (w 0x20b43cc8d3b1352 0xedc1dd83b90a06 0x18d44da8633134a 0x13545e389b1126e)) (q (w 0x1c346c484bd1342 0x208c5498a431116 0xae41db83bb0a06 0x55400189a512aa) (w 0x35a428144bd92de 0x18061db83bb0a0b 0x25bc15c84bd0672 0x12f64d2800312aa))) (q (q (w 0x1804411872710f9 0xeec25e89c10a06 0x25bc15c83bd076e 0x12f64d2800312aa) (w 0x18062d885b503c5 0x26a419c8ccb0e21 0x1bc438e84570e72 0x13bc4e2874b1382)) (q (w 0x25544b782b9013a 0x24da38dc4bd0006 0xa7c34f86b50cc6 0x2fa41f8841703c6) (w 0x1cd439c867b0916 0x12ac35a481d9376 0x122c20b81e30bb2 0x1c3419c86330e76)))) (q (q (q (w 0x31a43ea888905aa 0x142c40e871f1b12 0x1bc415c89bb1a82 0xa3c0fc82f4903b) (w 0x16e425683a711f6 0xa7c34f85e30bb2 0x1a045f4841703c6 0x13b439a87391352)) (q (w 0x261c378881d0db6 0xee43a587531382 0x271415c83bb1376 0xc4aa81550e36) (w 0xf02001c4bd12de 0x2c3449c41558df6 0x1b6c39a42f5820a 0x122425ec50b074f))) (q (q (w 0x1c4a38dc6f1090e 0x1c9240ec6ff0cc2 0x22f615c8cd701fa 0x22f44d4881d0625) (w 0xb3c1cc89c506e2 0x16444b78003137a 0x26f437385d91a96 0x35d44e2481d8006)) (q (w 0x20742ec89c112de 0x207600189bd1a9e 0x21f245ec37105dd 0xbd447d491b8e2e) (w 0xeec1dc85b3138a 0x3d416d42f58b22 0x24e6366857491f7 0x15d420b49a18d92))))) (q (q (q (q (w 0xbd44aa49b1813a 0x18044d482f5861e 0x19844d087128c03 0x180400189bd013a) (w 0x24dc00189bd12de 0x207204ec81d082e 0x27436a86d11362 0x127c17a81e2882f)) (q (w 0x27437f89a9082e 0xc4de896f126e 0x27640e84cf103a 0x26f404e816b12dd) (w 0x11c31640038006 0x193420786ff1992 0xc5a389ac808f 0x20e04180be813b))) (q (q (w 0x149c093416b89a6 0x26f40018d8a83c7 0x12843574003813a 0xf7c225409d8d6e) (w 0x105e34f86ae85eb 0x34a2300c41d0a65 0x13cc29b481d87be 0x18346d4860692df)) (q (w 0xbf24d0c6cd0dbe 0x9cc34c49a98e0e 0x26d6378850a9363 0x18224ddc4690b81) (w 0x51419b4a498cfe 0x2aee07e896c953f 0x112c339848b07e9 0x2bae52d82f095d3)))) (q (q (q (w 0x3c00580111091 0x106466a4aed93ce 0x2bee38185350a6e 0x15620c809100a9) (w 0x1aba552c2971549 0x1cec596869d0536 0x129c0248420961b 0x106a5a3c44b08aa)) (q (w 0x2f36314862b0e06 0x2cba5f2c70318c1 0xdf455a4b2f8e0a 0x15345454c1b86f2) (w 0x313e01781f09517 0x1b64304876b04b2 0x318633d8aaf0e6a 0x7fa650c36111b9))) (q (q (w 0x187630c861d04e6 0xb12665c5eb1131 0x115a66ac4f101b6 0x1324007445789e6) (w 0x296c1774cd7897e 0x290c52380fd19cf 0x33416f82cc99e3 0x33ee0d1812485bf)) (q (w 0x2072442c88505a9 0x1914665481d8dea 0x1fa441a8a349997 0x2db454785209a53) (w 0x1e5c0954d4b87fa 0x358e3a5892a9a9f 0x24aa6b2c3cd0bf5 0x8345da4d678ea2)))))) (q (q (q (q (q (w 0x35ae3a9892e976b 0x116c2804d6f9232 0x35d65238d769ae3 0x2c00780110fe5) (w 0x35de26d85e28fe7 0x35ac48c830b1225 0x35fe07e82f09ad7 0x35ac495830f1225)) (q (w 0x2d465a8851c9ad7 0x1526c4c1ed1691 0x122c1f7405580ca 0x7640eb8d7e9b17) (w 0x29862c08a609aff 0x2f32651c2071945 0x4aa5e6c62b093a 0x129c20d4d8d835e))) (q (q (w 0x365644c8d8f8c52 0x7646b582d71229 0x73c2f14d9d83aa 0x244a6cfc4d50a96) (w 0xfdc3104da18612 0x2aac5488d7e8c43 0x36a66b5891503aa 0x35ba6dcc5510e25)) (q (w 0x291c6bf8917060a 0xce45734d6f9226 0x35be6b7892a9aff 0x24546b787d51739) (w 0x368448b4d6f9ad6 0x1cea6b7cd6f1b52 0x2b546194da18672 0xa6614c8b649867)))) (q (q (q (w 0x178a6d4c49f0bc5 0x370e26a8dc18a96 0x24ba5dac7051769 0x245c3ea8a47166a) (w 0x24540eb8309173a 0x1a8a0ebc9131ad6 0xc4448c49178cc2 0x1fca0ebc91303ae)) (q (w 0x128417b47f39252 0xfba489c6af0d6e 0x133c35b4b35805e 0x1a7c1204b9d8d02) (w 0x130c35b86b50d06 0x24646348b9d0fe6 0x75c49589290ea6 0x359a3f9c71d0e3e))) (q (q (w 0x15c5be491983ae 0x151426a8c930bc6 0x18ec31a891f124e 0x35bc4908d03124a) (w 0x248c3f987dd0f2e 0x2b54445870d1232 0x24540ea81d905ae 0x24bc0eb892b1ad6)) (q (w 0x766276891c83ab 0x75c4958c331b39 0x2b5a0eac1d50c66 0x75449647f386ba) (w 0x7540eb8d6283ab 0xef40ed41d5925e 0x76e1de847083af 0x4ea1dec4ed1b75))))) (q (q (q (q (w 0x150440e413b8a8a 0x20762a5888688e3 0x2f72443c63517c1 0x1bf468b49158c6a) (w 0x247637a8d2c9233 0x2a6a19ac5490669 0x1bbc1da491f8dfe 0x248637c8c1c876b)) (q (w 0x328a02ac11300a9 0x152c3e949238c96 0x249631a8c368fa7 0x343a493c6f9193d) (w 0x15146994929801a 0x24b63748c609257 0x1ca497c64b1619 0x3a2038c071000e))) (q (q (w 0x18ba039c0e50012 0x249a072c62b0da6 0x11dc23a40e989e2 0x11de329892c88eb) (w 0x18ae2bb857f08c5 0x1cec62486db1b61 0x18be06f83610e72 0x1a7c493c0111951)) (q (w 0x89411084410d6a 0xbc24581f507e2 0x97428785130482 0x19d436d871f0e3a) (w 0xd845668c490e76 0x222a0fac6f101be 0x1c32496c70d1802 0x78416b495792ae)))) (q (q (q (w 0x1ffe0ea87fe9537 0x2c3634182ab0d6d 0x24d25bec71d1599 0x1b643044be1861e) (w 0x122c39d4c1d978e 0x291c5218aea986f 0x13a4078851e95d7 0x36642fd4c4987fa)) (q (w 0x13542ab4c6185ae 0x28d2649c5dd0bbe 0x29ea52ac12514aa 0x2dec30d4a7b81fa) (w 0x1862134c26d04d2 0x327e2f38b7b87fa 0x27fa651c0fd024d 0x28444104c5f98be))) (q (q (w 0x1a0c1af873a9043 0x13542a585d886bf 0x7fe01c81fe9953 0x2c6a687c0f10a39) (w 0x28d428d80f10806 0x20fc2d64b1b83aa 0x27145148d178f8a 0x358e1fe851e9a5b)) (q (w 0x32be5b68caf05e1 0x28d2661c0e11985 0xfc42894d679af2 0x167c2cd89fc9ad7) (w 0x240c2cc89108b37 0x1d44518459b8b36 0x2fe45164d6f8eae 0x36663a58a0a9af3)))))))) (q (q (q (q (q (q (q (w 0x177a6cecda90bb9 0x14fc4da4da9899e 0x11402485349b63 0x16dc0868afa9b77) (w 0x103c5d24dd18012 0x168c28e4dd58e06 0x20242034dd781ee 0x16842d28ab49bb3)) (q (w 0xaec16a4ddb83aa 0x1344262800a9bbb 0x1b2c36f85129bbf 0x3dc0d481289bc3) (w 0x19a60ea86689bc7 0x123b1c1d50ec5 0x7543b3400583aa 0x2fde0ea8bf68ecf))) (q (q (w 0x1da23b8c1d50ee1 0x7543b7476983aa 0x1f2e0ea87ca8edf 0x1f1a3e6c1d50f99) (w 0x7543c547c783aa 0x1e360ea878c8f17 0x269a11bc1d5046d 0x75461c49a783aa)) (q (w 0x4260ea81089873 0xe0a55ac1d51569 0x754153438383aa 0x33be0ea8cee854f) (w 0x306a692c1d51a49 0x7544424c1b83aa 0x1dbc3df820083ab 0x25ec31a897c910b)))) (q (q (q (w 0x2b8e3258ae29bcb 0x17ac10486450c51 0x97412986b09bcf 0x34ae2f38d2a84a7) (w 0x22026f4c0fd14a9 0x2814008800b001e 0x1a0426586ac9bd7 0x37be3b884629bdb)) (q (w 0x14da6f8c1cb0765 0x37ce27a8707021e 0x13546fac67b0d6d 0x2be636e8af89bef) (w 0x23526fcc1a31665 0x3926fdc1a7035e 0x2ebc2fb4dfd96ea 0x2bec20e8534975f))) (q (q (w 0x97c12b83b29bff 0x6a407b8a5484af 0x8e411e83649c03 0x82c20c862c9c07) (w 0x164c40b420b8e06 0xf246f74e058b2e 0x143400f844c9c0f 0x384289401f87c2)) (q (w 0x3f41774e098df2 0x3dc28e4e0b8572 0x13846b84e0d8b52 0x38463a58a269c1f) (w 0x379a709c1f90c51 0x12420d4de78e0a 0x205c40284069c2b 0x2b4e20c8ad29c2f))))) (q (q (q (q (w 0x49a70cc0f50249 0x13b43004e1b8f32 0x2dea70ec6ff1aae 0x1e5c67d4e1f8d82) (w 0x2522711c7dd1c43 0x7442f14e25855e 0x38a607e8aea9c4f 0x3762715c0fd0a41)) (q (w 0x7743044dd98ee2 0x19d437387349c5b 0x313c30346758cde 0x1341c94e2f8c12) (w 0x32c1e0439380a2 0x1d4c5154e31805a 0x140a719ce251332 0x38de2708e35879a))) (q (q (w 0x38e62be858b102d 0x3f4608cc111a75 0x222452188930fd6 0x36c62768db09c77) (w 0x38f637884ed1a81 0x38fe3dd82490f19 0x39060b9802502e1 0x26643a78675144d)) (q (w 0x28ac7198a231c4a 0x180637d86008ceb 0x10724ccc54b1311 0x19c43574a2780a6) (w 0xb62712c6750cde 0x2e042164e3383ba 0x13420e4b818bee 0x389433089489c87)))) (q (q (q (w 0x391619c89569c4b 0x28ac71287511445 0x192c4a44a05940a 0x19d433786710d5e) (w 0x279c6d88e109c8f 0xf1c7128a23079a 0x25224f3c3fd13ee 0x10d44f38a110cae)) (q (w 0x1c3444888110866 0x12cc35786331456 0x1847128a231432 0x13544ea84db119a) (w 0x19d433786710d66 0x19c601581f08cdf 0x19be723866f1409 0x17da33ac5991c55))) (q (q (w 0x3002466c5fb19e6 0x14fc2ed4949879a 0x169423149d58b6e 0x16c3b387d093cf) (w 0x1dc214ac29500be 0x2ad23e8c0f101f6 0xe429249f78afe 0x155a292c0fd0076)) (q (w 0x28162ef85dd09ae 0x4d2508c0430ee1 0x1e343dd4a198646 0x1f2a515c2011447) (w 0x20ba1b5c37306d6 0x136c359482f81ba 0x9bc13b861a99e7 0x91e12385f684ef)))))) (q (q (q (q (q (w 0x313230dc1f7045d 0x147a708c1a901ee 0x38963e88771080a 0x177a715c3610e71) (w 0xb0443e4e478342 0x30ea11ac66d046a 0x287a160cb1b0806 0x16e46854c3b8ea6)) (q (w 0xd845be8c9315ae 0x18a685c66f0386 0x1d4c4a74e49836e 0x8d416088169c97) (w 0x290c27080050ed2 0x20ec2c7423590b6 0x20f42c742c18f92 0x147c28d87d11a72))) (q (q (w 0x11f41db88891486 0x2a4c27085010a06 0x13542aa47c99116 0x101a2aac451089e) (w 0x202441e858f08ba 0x4ac07d87d10362 0xfdc2aa8057024e 0x71c2f148098a2e)) (q (w 0x3c407d82349c9b 0x22240d8857d189a 0x1404281847d076e 0x1c344458a9309c2) (w 0x118c3c08062846b 0x342c3ac894c9c9f 0x23cc28b84fb0e16 0x179c11a88d71c22)))) (q (q (q (w 0x2a4c270850307aa 0x2504167870d1116 0x118c2d2894e846b 0x147c28d87d11a72) (w 0xedc1e384fb1012 0x1384280850308fa 0x251449d8649128e 0x224c3cc870b0eb2)) (q (w 0x222c54988891486 0xf541e682350e1a 0x222c54984e10a06 0x393a11ac75d0e1a) (w 0xf341ea81b70a4a 0x29446518d3908fa 0x126438885010a06 0x3f451a84e11a76))) (q (q (w 0x2a4c4448a43128e 0x224c3f587991116 0x308211ac2350e1a 0x1c466498ad70b72) (w 0x267a650c3571941 0x12643e14d0b8e96 0x34e42c787c91072 0x1384280850308fa)) (q (w 0x18aa3e4c88b1526 0x17242cb8c4d0fa2 0x222c54984e10a02 0x364445d4e4f8e1a) (w 0x394e17f89329ca3 0x31a11ac235126a 0xafc0d781a71432 0x1e043b880631812))))) (q (q (q (q (w 0xf5429284630f3e 0x328c69c847d079a 0x1264280850314a2 0x3f451a84e11a76) (w 0x2a4c5218235018f 0x222444887eb0f32 0x251c38688931116 0x19546fa4235926e)) (q (w 0x28663a5899c8f3f 0x39560e081cf1209 0x126400d84251001 0x4aa400c51f024e) (w 0x1e6472785c90036 0x138428185011126 0x1726386888b1526 0x2002727c0fd1ca5))) (q (q (w 0x140c23e8a351a72 0x393c400c4e10a02 0x251c49b8e4b126a 0x2a4c4498799046a) (w 0x1c344448a431116 0x20fc3a985ac846b 0x1fba2d6c4990ece 0xb621a6c34d046e)) (q (w 0x8d418c47ef82ba 0x1d444b5483f8e16 0x395e1ae83b29c9f 0x1f443ff83f908c5) (w 0x39661dc80fb01e2 0x396e1a081df05b1 0xecc15b8c7318d1 0x25342f3835d10fa)))) (q (q (q (w 0x15f42bd8dd911ae 0x140449b845d0ac2 0x3c44448a430a36 0x20fc1c581c901f6) (w 0x3dc47980fd1266 0x140c1e683d51ace 0x1c344458a9309c2 0x19246234c738cde)) (q (w 0x77c3e5826517d2 0x57445a82d91bba 0xf3449d8947035e 0x19242aa4dd98cde) (w 0x376409580571cbb 0x25143a5894d0b1e 0x145c27d8c731636 0x251c449877b0f32))) (q (q (w 0xfdc280847d078e 0x23cc4448a430a36 0x1dbc4a0883f01ee 0xf3449d80fb01e2) (w 0x140c1ea87d1107a 0x222c54984e11262 0x1c2c11a8d670e1a 0x36aa41ec94f126e)) (q (w 0x235c4a68c738cf6 0x251c72c857d0af6 0xbf26ecc94308fa 0xecc3688acf0506) (w 0x396633786ef0e72 0xce472c872b1299 0x7416b82d9056e 0xe2c41e89431bb2))))))) (q (q (q (q (q (q (w 0x24cc479883f0392 0x146c07580fd01ee 0x290c449877b1ace 0x24c428085031112) (w 0x1c344458a9309c2 0x392241ec941046a 0x246c3e44dd98076 0x101c0d782bd0bce)) (q (w 0x313401d80630ee2 0x1f44402851f024e 0x169423188170f02 0x222452188930f32) (w 0xf5469c850108fa 0x2a4c2708503079a 0x253c402c70d1116 0x8d44988947126e))) (q (q (w 0x7246494235907a 0x200407b88f31237 0x20f42c8883f046a 0x1e6428b84fb1282) (w 0x24dc4448a431126 0x1c344458a93128e 0x1d444a742358e16 0x254a11ac235107b)) (q (w 0x1354225483f8ea6 0x37ba72cc6491c93 0x18b272fc3cf07f2 0x19ac43e4e618422) (w 0x1d4c50c4e638cda 0x399e19c8aae9ccb 0x292734c74b12d1 0x130c26d84cf001e)))) (q (q (q (w 0x29633785df033a 0x1f0c40183f907ad 0x11f42c788391076 0x236c1ae896c87af) (w 0x16242bd88168b1f 0x140c23e87fe8af7 0xc8440d47c38a02 0x16cc61243218ac2)) (q (w 0x23e13a808e9007 0xce413ace33173d 0x285c40dc67b155e 0x20ee6c888c69073) (w 0x38ce1e483ff1cbd 0x282a72fc71d1849 0x1b643034e6b8eba 0x39be36986069cdb))) (q (q (w 0x181a738c74710f9 0x4046034e738c7e 0x301e15f8e710203 0x1bbc738c5eb1ce5) (w 0x39ce4b0896314d6 0x252120c66f0481 0x19bc53a40958cde 0x2da63378b6894eb)) (q (w 0xd3a596c66f1659 0x19bc5a6434f8cde 0x2fa63378be8969b 0x2a58fc66f163d) (w 0x19bc567400b8cde 0xa76337829c959f 0x42007c66f001d 0x19bc62340118cde))))) (q (q (q (q (w 0x323e3378c8e988f 0x31a2655c66f1955 0x19bc6384c698cde 0x11e337804698e3) (w 0x24ba552c66f1549 0x19bc66b492f8cde 0x377e3378dde99af 0x37f2493c66f124d)) (q (w 0x19bc5ba4dfd8cde 0x2dd600580128cdf 0x21ea73ac37d1bb5 0x364273bc00b0022) (w 0x364445c4e79838e 0x39f6008884e9cf7 0x132425f8cd70016 0x132425f8c249cff))) (q (q (w 0x44007887e9d03 0x1d5c518487f8016 0x3a16180896c9d07 0x198c743c68f0d69) (w 0xc2c11a4e8989aa 0x72446a4e8b9d0a 0x2dd246ace5511ce 0x29225bac011001e)) (q (w 0x207a72ac65703ce 0x253a40fc00b0022 0xfc30e4e8d8616 0x3a3e01d851e8c3b) (w 0x147a748c3010469 0x4145c481011422 0x40668b846306de 0x10ba508c06f089d)))) (q (q (q (w 0x3c73e442f8c8a 0xd043e54b898016 0x26c44434e7d8676 0x19ec305488794ee) (w 0x147a749c6571363 0x179c2fd4e9587fe 0x3a560838e949d2f 0x36ca74cc6631a61)) (q (w 0x31c4004db389c2 0x1fac3cc8a931486 0x224c44588891122 0x10ba74dc1050e1a) (w 0x345a74ec6f703d2 0x157c2c085891d36 0x3a6e6d984991c1e 0x383c2af8e111a2d))) (q (q (w 0xf5401d80629d3f 0x147c09381a7079a 0x1dfc07b81251002 0x16042af857b1a2e) (w 0x18e27085030b12 0x1dfe14d82a50481 0x2002750c663045e 0x33ea063c0c701fa)) (q (w 0x4f41204ea381ee 0x70c0e788f89d4b 0x3aa60e488f69d4f 0x3dc755c1a31899) (w 0xe441c782409d5b 0xe463ac899e871f 0x253c757c3051309 0x3ace6658a1e9d63)))))) (q (q (q (q (q (w 0x271474d8eb10721 0x3ad6182899e9d37 0x261275bc985129e 0xf5441c4eb99d22) (w 0x1dec74d8a310f92 0xf1c4e285c91126 0x222c54984e10a06 0x2a403e47c98e1a)) (q (w 0xd9c0af83a30496 0x1e143cd82fd0272 0x287c3b487050412 0x4ac16c86190036) (w 0xd0c15b86c10576 0x3c43e48a670362 0x126c28f80eb01f6 0x140c23e8e9f0932))) (q (q (w 0x172475c896b1c22 0x1ea45498a4310b6 0x22243fd87990ef6 0x3adc38688931116) (w 0x253c707855f09c2 0x31a125c985138a 0x1fac3cc8a931486 0x224c44588891122)) (q (w 0x92c4e2855f8e1a 0x254418289528497 0x7458d45c99d16 0x20e615783b28f93) (w 0x19441ea8b1b1329 0x2a5e4c584e1152e 0x21f2707c0fd1acd 0xc863b885f30642)))) (q (q (q (w 0x1cdc35b8281163d 0x1bcc34084cb1bda 0xb5454d83209d17 0x1cea190c50305ae) (w 0x198c35a4e9b84b2 0xc144c84e9f89aa 0xc8400e87c29d6f 0xc86281850105ae)) (q (w 0x39da40fc00f103d 0xe141204eb9801e 0x92c7078eae870b 0x23c275dc99f129e) (w 0x6c58d4ebd8b06 0x1404095847d0afa 0x6840e188f10a06 0x25aa58dc9c509c2))) (q (q (w 0x92c70789851d22 0x197450888d29d7f 0xf540958a17036e 0x26ba508c3c70036) (w 0xfdc21183fd1d66 0x16e456b8c249d67 0x1f2c13285df165a 0x28443e1876f1cb6)) (q (w 0x23c4160855d1d02 0x1714518847d07ee 0x3acc19082bb13b6 0x253c70789850a06) (w 0x2c6c28d840301e2 0x35c44e287591cd6 0x24443bd8ebf09c2 0x2a4c4448a4301ee))))) (q (q (q (q (w 0x1c3444987991116 0x92c75d8d6701f6 0x15f43e482d88643 0x3ec4e283210686) (w 0x224c3bd824b1ace 0x35c423e88891486 0x2a4c2708ebf0a06 0xc8675d870d1116)) (q (w 0x194450b83d51011 0x276c1908a1f1996 0xf1c73585c51d66 0x35c43ac850308fa) (w 0x2a4c521851b07ee 0x224c44588890f32 0x13ec70789850e1a 0x253c125870b09c2))) (q (q (w 0x802125cebb138a 0x1d2c125432184de 0x1f2675489788f87 0x157e17480030abd) (w 0xe122e4c2350b92 0x1d444c843858712 0x28463a8895e9013 0x258453586570d5d)) (q (w 0x332e1e78e069637 0x381e28183cd1001 0x3aa62d985b916e9 0x172612587530b91) (w 0x3924b8c4e112e1 0x130c2ef4eb38d4a 0x743f7812a9d77 0x201440087d10036)))) (q (q (q (w 0x11f423185990b92 0xedc12585a50b42 0x2a4c449877b0f32 0x1c344448a431116) (w 0x16842cc847d0582 0x25c41db824b0b4a 0x17262708d710f86 0x39b23f7c75112f1)) (q (w 0x340c32b867b0dde 0x1d4c7328bad100b 0x2e741408dec9cdb 0x1c446108ebf965a) (w 0x23e464985b30b72 0x262c07b8ea70cc6 0x1c4628b899d11ba 0x1bc09581af1175))) (q (q (w 0x262c54b855500ae 0xf1c385851709f6 0x138428d83f7076e 0x138428d8041060a) (w 0xc1422d8e6c8083 0x92c1e384e10846 0x1e64521804088b7 0x1c342be88931112)) (q (w 0x11f438584fb0e22 0x1d4c22d8d67060a 0x25c43e185c90496 0x1d4c3a88eb68083) (w 0x39da020c24b0082 0x15542d985b900d2 0xabc3318c93173a 0x20144b68b730392)))))))))) (q (q (q (q (w 0x1c2c28b84fb0ea6 0x260c4b883c70496 0x359c07b88f70f86 0x2224521851b07ee) (w 0x172427080410e1a 0x10612580410fde 0x35c2125c4c105ed 0x792020c4e10082)) (q (w 0x10411a445b8492 0x8d663483b28083 0x25fa020c55f0081 0x157e02089651d22) (w 0x3844292801b0b59 0xafc3ae8503024e 0x1e6454988131486 0x222407e8db30fd6))) (q (q (w 0x1c344cb88931116 0x118433684e10616 0x25944a389b90cd6 0x157c707855f0082) (w 0x1c34731888888c3 0x1d4c514455f8572 0xd2c44f45ad8082 0x265a2e4cb7f0b1a)) (q (w 0x157c4bf83050b5a 0x1384020894708c2 0x44408589be8083 0x193c6c7862c88c3) (w 0x29dc5478d628abf 0x16b621189631346 0x2a62388c47d0581 0x1ee2c583d300f6)))) (w 0x18a23e1c1e71691 0x78c28147ef8d3a 0x227e4188d3a83c7 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,1805979735667294212),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,810728206269186100),(15,7969952820925856006277),(31,13208337187768711176199),(32,66527433515093),(35,75264155684704446714396840),(37,113260906021007),(42,8523364128893101547655),(49,3813890259493284779112083537060754488296063042),(56,109962438246537),(57,116560313417877),(61,250089580634926464646756147217),(64,76471494859125663271723153),(65,62871706577752443885592712),(71,9961593115210722435078),(74,4422080338314117699579800034803847),(78,129757943029936),(82,557140121105045931358617329814),(87,1121523314164293729),(88,9076811516241478590614),(90,53198824209243672341971077),(93,7674633752569565028492),(99,71286788699943491351484474932228276279),(114,1071984270166769830),(115,232751467765222564116929134614),(116,118761551470739),(128,2096685880954920583305993931601397669610406822692258242564),(132,212945636025492529259076435972),(142,117659959279767),(144,12544168821175697858569),(157,1013428127148531847),(160,1126021967331434643),(167,1387177408398270493),(170,609133602681357536394053042308),(181,7563957791726800871560),(202,574473094970082798742581878982),(214,8560050449808729636913),(218,9335174021313602404500),(234,6247244621162532862840330510188548),(235,218259904036963),(236,1139534415213011092),(237,224307217989731),(241,382851052866813960),(242,1315106069726666756),(250,1139536064345972893),(255,1324087980348203017),(256,1324114368627269638),(261,8560329705974398263431),(282,869299194305134752),(283,1806001728584532012),(287,75264709114047156589224070),(288,12483674284),(291,484582695638971730457588180224453869322289),(293,1076486768806142126),(297,1071984268623061157),(299,1067459227310989472),(308,886458763716739078921877053478),(312,1396146124410445839),(314,93096623225803162780139573),(315,13208337187768711503919),(317,128452426897000134244352014),(321,869298093920936096),(324,549707643026093256057979797638),(328,136903627808916),(330,180759194819677270513513791497),(332,62870599741582824055120008),(334,106115355779217),(339,1787965339640979460),(346,9076897086833086128283),(352,2515281263158786803703400460992540),(354,7748447747163028619411),(360,227799103071384261606997467148),(365,170976205783048),(366,864790093025255476),(367,102266796662933),(378,70126147119328882568274118),(379,131407076245678),(400,1324114369768120326),(402,1270082716897075218),(406,3481929),(410,9187518998432538239112),(422,307041168638452088749129302044),(423,106115557081245),(431,16980025517),(437,14905541226988472623148),(449,311992928795602618697247981598),(450,106115691372716),(455,105015642783903),(456,105561573007481),(457,549705528586604144961552375943),(467,139104597410003),(474,139103590383803),(478,1121518367436087446),(479,108311694327940),(480,109411205955716),(481,116008275722372),(482,15436906723),(491,1382790498649770401601173323471359296974061572),(502,1026937276964864197),(503,954875284611965060),(504,1026932878649892996),(505,1026937276696404100),(506,1026937276964839556),(515,12027736546106405347334),(523,1062977069301235887),(525,963883583378350214),(526,1035941177416278150),(527,1035945575462789254),(528,1035945575865442438),(535,9003051565391419875492),(541,1396146124611698710),(543,116554742792257),(548,8302007725051912388767),(555,1139534415481462938),(557,1315106070867517444),(559,5132024102819174754963721633185968),(560,9150409306713055330424),(561,15053020595190753755202),(563,112709740839044),(565,113809252466820),(567,120406322233476),(568,125908511531209),(570,15385052987366054699085),(571,1139547610291798184),(572,1603340298196131908),(587,13208337187768711651407),(606,9335151509362980856004),(629,14757800630218742456338),(636,981902380739747986),(639,1121531563521908952),(642,3136315825087490465842),(646,118761551593620),(648,9187451443338951557268),(650,1139540462594072724),(658,12618969110134265028615),(659,2793753),(666,999917878962077846),(669,1013428127551529110),(682,614088385079247602024996962440),(687,5050929127632399317604550258770054),(692,8523368657784919367830),(697,1062977069368484009),(701,119688268305299409180672066),(711,9334903781686459678748),(714,119688342092277903713206338),(717,117658348167263),(726,38218955984923233087388565466427850774),(735,9334921792243591536797),(740,37783433354946641343717405),(756,1139531116745236680),(758,1135037413527748780),(766,1098997070629601427),(768,609136020754362200886062203080),(773,1062977070777794724),(776,30225580658762184805892100),(781,4706083583113257583045430704406660),(782,886453928013460644046087569431),(784,1540340484101824594),(785,8560320698775009263749),(789,123314344747336099095494722),(791,9335151505514488570013),(820,314470321470415540720478142508),(823,1040433780048076967),(824,810742502202318997),(825,8560262142083443769477),(826,12618144956902162350135),(828,1639378441399271468),(838,131407076188334),(843,1648378493358686254),(844,1648386740299874350),(849,136904768676053),(860,7748766872050519959116362566647870),(866,1909593318791725106),(875,1071984270166614182),(893,9076798002144061571207),(904,2515281263158786803703399991230492),(909,1139529467276435661),(914,1544768760739938326),(925,16980476092),(926,1540284404713701407),(945,1751936540138848260),(946,153938137980950),(947,1769950938648330244),(948,1787965337157812228),(949,9187541525778134745284),(950,15384953880132746133523),(951,1823994134176776196),(952,1842008532686258180),(953,13134568226422340083780),(954,229254349103172),(955,3837283095438514454536),(956,138555176788092),(957,3547445),(958,1860016886029533206),(959,12483698857),(960,3350793),(963,3318031),(964,3481873),(965,1751958533056086060),(966,1769972931565568044),(967,153935319138323),(971,3514649),(972,3547417),(975,1139536613766406320),(977,3416349),(979,3514653),(980,3547421),(982,3514655),(983,3547423),(986,3219749),(988,3186983),(990,3252519),(992,3350823),(993,9335097462319832473769),(994,14499618272979467206722),(995,1783483730447679532),(996,7121262956101197283358),(997,1819512527466643500),(998,1842030525603495980),(999,14942340130748496445506),(1000,1842020080779714564),(1001,9335065928324669931654),(1003,2531609),(1004,3449141),(1007,238047958835236),(1008,154485410668594),(1010,3449143),(1013,3547447),(1014,4501446951832616607794),(1015,9076843046387410395302),(1016,7969952822025367494789),(1017,139101979811997),(1021,3547457),(1022,3187055),(1023,247610980104290664207699984388),(1024,6937425968304303876752357196316694),(1025,8302039249149591019646),(1026,139103590449321),(1027,3318087),(1028,1008911878171074624),(1031,180871810433032),(1032,3514697),(1033,1878068121400131634),(1034,1945622115810689074),(1035,14610298737421724516418),(1036,1927607717301207090),(1037,1387247788820561973),(1038,1031448024021803144),(1039,119860593524904),(1040,1026940575633997924),(1042,1387144423049437213),(1043,3449173),(1045,9335151507164830122148),(1047,1031443076219117701),(1050,3514711),(1052,869299194304995488),(1053,8412728729584242819088),(1054,11275280481),(1055,864790093025452084),(1056,900800198816596040),(1059,3514721),(1060,954843394345042004),(1062,864771401797632064),(1063,1134987379439861884),(1065,1396146124410372127),(1066,3481957),(1069,3383655),(1071,3137895),(1072,3481959),(1080,80273342496894),(1083,963850593599782998),(1085,819735405523927094),(1086,1860053722890649650),(1087,1035947774888738918),(1088,1008886589873487968),(1089,1134992872366907445),(1090,30830043577577798159613956),(1091,7424248318090267605799171332358214),(1094,8302007728900270194847),(1098,1117012568181407864),(1099,8560329705973257527462),(1100,8560329705973257527465),(1101,35737819324447),(1102,76473007636265341965115548),(1103,1873545279245434935),(1105,3383679),(1106,1139541563179573456),(1118,11437553318590417354774),(1126,881501563393400308432514744324),(1130,869283245211238428),(1135,15385134050509878386741),(1149,1400649722829725704),(1150,711649014467035166),(1161,1062977070844739758),(1162,13208413752811003355174),(1163,136903627808937),(1164,9187550532977523703905),(1165,74961702850856957379092639),(1166,1031448024021876937),(1167,9187491976835109216406),(1168,972894631594729605),(1169,1108012515215138985),(1170,544994935452770340),(1171,981897982156251301),(1172,75264118746180302954217619),(1173,123709488226505),(1174,4464580486932766097461),(1175,1139540463600345245),(1180,1126034611916988570),(1188,15385039467770274086965),(1195,544992733543440434),(1207,9076798003793396162710),(1220,8302007721203017785480),(1228,8301994210404135673992),(1232,70126147096801536703266948),(1233,8486403092793753395252),(1235,983027757818548728225922727940),(1236,7932955736241568268438),(1237,122407650373614628820762655),(1239,1026930674659663941),(1240,1139538264443093156),(1241,100059920719903),(1242,1139529467276443844),(1243,1026930674659958889),(1245,1008928925903593630),(1247,1116972980930379896),(1249,8412616104406569263134),(1251,8412616117600708796470),(1258,8302003224201131196575),(1267,1010197459362780703868869771330),(1275,17614238568165740802326436309092384812),(1282,74961702850856957378822289),(1288,1008905281101307956),(1292,1135012667737448512),(1297,1328620168083259436),(1299,1035941177416278183),(1301,32040297616812779986280454),(1305,12618036868861838114889),(1306,1540282755446382614),(1307,69823140833611887920095368),(1308,3416421),(1309,1265563178176659478),(1310,3468379737510031573000),(1311,108313439240333),(1312,169328817659957),(1313,3383639),(1314,12654934849062871531528),(1315,3383607),(1316,9003056068993060544676),(1317,1265545583842967574),(1318,279253417023766550),(1319,131401304367238),(1320,153937466810400),(1321,8412670170691841892436),(1322,423386199433150486),(1323,1265563178176757782),(1324,28412966863747914834034705),(1325,1540282755446104086),(1326,1396149973036736534),(1327,11437373172956055117855),(1328,1531292599292977237),(1329,136905574113496),(1330,9150553421901131186296),(1331,1387144422915194909),(1332,1387154319325175837),(1333,1067452076055625780),(1334,1067469668241670228),(1335,134702322122872),(1336,139104798802156),(1337,9297884160865784561694),(1338,106115691282591),(1339,13208364209916567396422),(1340,8006751685094735937600),(1341,3800443658184346378295),(1342,9150310206077084893214),(1343,2531613),(1344,11400380605617169367072),(1345,123709958062281),(1346,188571949088836),(1347,423386199433461828),(1348,1139547611433074904),(1349,1121531562716569813),(1350,1121530463137759433),(1352,2548021),(1353,3416405),(1354,1049444274347475008),(1356,227806659927749087301925576716),(1357,1387164214124494853),(1358,9002984002601856114889),(1359,75564874335441879278280851),(1360,8412724170455587283040),(1361,12986944727088527310875),(1362,106115355779241),(1363,972894631259349140),(1364,123709555286176),(1365,169328482099236),(1366,136905640345652),(1367,16980418748),(1368,139104663568468),(1369,1139548157295493204),(1370,262470492037476332793191841836),(1371,117659019255903),(1372,139104999874748),(1373,864791189852258327),(1374,139104999710901),(1375,139105000128573),(1376,703226416096657554195989348364),(1377,9076901584935490994326),(1378,138546787590209),(1379,1098997070764351636),(1380,13134550210372348305444),(1381,139104999669941),(1382,139104999612573),(1383,1139544858761240750),(1384,1139529467276443796),(1385,74357461301979076927676551),(1386,3416373),(1387,16980222140),(1388,1040437078246555702),(1389,2793781),(1390,3136315825087020679204),(1391,32644834507279763442909252),(1392,31435797993682746101760036),(1393,1071983718196240553),(1394,3514709),(1395,16980082797),(1396,586853704731496090487578239174),(1397,15237433991081509568534),(1398,981901280825409620),(1399,11400358071124277542924),(1400,186922681532467),(1401,67103463383179566070808718),(1402,100067639189659),(1403,1071984268623323333),(1404,16980476083),(1405,8523395679932774531204),(1406,1139538263033618601),(1407,139104798802108),(1408,279253417023799318),(1409,85838345315539250143535116),(1410,12545173125541533229092),(1411,153936527097861),(1412,3121461),(1413,11437553318590417354790),(1414,1139538263033618577),(1415,8560320698775009566884),(1416,74357940935341590908985522),(1417,169330361204789),(1418,9187586568371679437001),(1419,1121530463204991192),(1420,3137847),(1421,71937727887663422805671988),(1422,16912425025),(1423,139100905971886),(1424,1387141674270367780),(1425,9261364533069014925476),(1426,11275083841),(1427,9224371956382669463709),(1428,9335097462319832735908),(1429,1396149973036736550),(1430,139100905914525),(1431,75566866777478066511241399),(1432,170978085085234),(1433,571987392802848799),(1434,954875284611965093),(1435,76473634987712128990462130),(1436,1531277205324840989),(1437,819741999438938135),(1438,12886278241),(1439,8412616123095850721344),(1440,9003056068993060806852),(1441,869299193499615293),(1442,138555176222784),(1443,591805464962424588981524570308),(1444,9335097462319832473764),(1445,1400671166997774358),(1446,9298230997419579539660),(1447,130857454641328),(1448,28412966863738020437475350),(1449,116561118240852),(1450,113260906135695),(1451,8523404687681584226503),(1452,12618144960200697258015),(1453,124825649627337670324174870),(1454,12885925985),(1455,66527433064456),(1456,1531292598621872157),(1457,27917549576),(1458,62870636662092569238446216),(1459,130857723297873),(1460,9298230997419579277484),(1461,11275313249),(1462,13208332683068834390054),(1463,74357940935341591244529842),(1464,8412616116498780954676),(1465,8412616117598292582454),(1466,981897982156111924),(1467,62871263824369476659413128),(1468,1026930671908069381),(1469,108202919607636519910301769),(1470,139102919237789),(1471,1531292598487629853),(1472,267426484283635819374929559620),(1473,572010482681421855),(1474,18791604256),(1475,92368641007625),(1476,1135026966690889852),(1477,841872979749375778082781831250),(1478,105565935476894),(1479,1121530463137865944),(1480,2810165),(1481,105563586043937),(1482,391859901523484704),(1483,26297162157928486757777430),(1484,1121523316177813670),(1485,414377900465455126),(1486,1139538264174731440),(1487,1139540463466348708),(1488,15348159487672958091272),(1489,74357239914028594649227462),(1490,9076811514592278274246),(1491,972895730301067411),(1492,74357239909522245437104278),(1493,423388948346871830),(1494,102767107283366575700852800),(1495,267426484283635815526437519368),(1496,123709958062287),(1497,8560302678878136598664),(1498,8781695141208258961583),(1499,1013428677173125280),(1500,2924825),(1501,1013428677844263072),(1502,123709555318944),(1503,1013430327178879136),(1504,14093884489946221756467),(1505,9076843046387409543207),(1506,75564874335441879278280861),(1507,139105000005820),(1508,1135023662853726292),(1509,9076843046387410083975),(1510,589329584920792349826102902918),(1511,73753035317191151377784965),(1512,1071982620496699568),(1513,1067447680156934276),(1514,8302021240249378193558),(1515,1040457422433992870),(1516,100063947726902),(1517,1071984269764190384),(1518,13208364209916567396390),(1519,74357940935336641697374386),(1520,136902084042816),(1521,8412616116501197168692),(1522,1040449725718405270),(1523,9003056068993060806857),(1524,139101174472878),(1525,9076870068535266418886),(1526,9298185943824139755625),(1527,9298185943824139460677),(1528,2048751176628746425861783922286597),(1529,13134969048988400787554),(1530,3210026235790281318431),(1531,262468981064678267941168398340),(1532,136347831435361),(1533,154487558414404),(1534,414377899525931016),(1535,436895897662758920),(1536,1878047778421571637),(1537,9261373529272213880982),(1538,1139531116677685405),(1539,8377402727519507583353374466564115),(1540,170428463505427),(1541,1531274456545402885),(1542,869299739899117598),(1543,153933775626259),(1544,103374594950228149008785430),(1545,3394583749619435700255),(1546,139104597016763),(1547,887303695062114436),(1548,1261038134381240328),(1549,2576128490155799620174094440783916),(1550,76473561164710336339083428),(1551,9150589481488032718968),(1552,981897982156210240),(1553,62870636594536924620849285),(1554,119860593524862),(1555,1396149973036711967),(1556,9335025395928628043977),(1557,37480722203628425615786021),(1558,58337607564905673344139280),(1559,1040453574143418569),(1560,1139542110049312935),(1561,20737630312),(1562,3088741),(1563,139101979844796),(1564,841831266974935055394060419076),(1565,126451958202433),(1566,28723585128),(1567,18858582120),(1568,544992731664138248),(1569,13134568226422474448964),(1570,37480722217145821701881900),(1571,76473118285205137123434641),(1572,1540287703248609299),(1573,107598235323386772811522116),(1574,66527433064470),(1575,887308094182588581),(1576,8781695141208057897161),(1577,1098996520874180756),(1578,8560194582591139094664),(1579,139105000128621),(1580,108312969494662),(1581,12101532540045925842961),(1582,74357461157846294518423702),(1583,125359358943332),(1584,31435797993673398306619428),(1585,20736901142),(1586,12885893217),(1587,116556353511508),(1588,12953534641),(1589,4990022472863264925714901640593543),(1590,24093073512),(1591,1040449725315408017),(1592,8043748802220925706372),(1593,139103590424733),(1594,9076843046387410460847),(1595,981902380337037398),(1596,117655865139286),(1597,4219251282054889266484086431613062),(1598,7969961829224622252167),(1599,136347495702593),(1600,136352327729249),(1601,614083549412826601206813065336),(1602,139104597270716),(1603,16980082861),(1604,2287643984012358369288),(1605,9335183041156771053688),(1606,869299194304913553),(1607,76473634987715428330553532),(1608,70126220906306276918108296),(1609,9150598492536249680032),(1610,14094388902452215398462),(1611,14094388902450336088115),(1612,1135043454063018081),(1613,9335169513865214394488),(1614,109957672927297),(1615,108202919607636520111628361),(1616,1139514621720789020),(1617,153937466810376),(1618,100062068219958),(1619,105561505669184),(1620,123709958037705),(1621,8412697195593711812805),(1622,105565330874422),(1623,255046176679795867854066466838),(1624,229253879316548),(1625,9076820523440733208726),(1626,1121530462063993028),(1627,1139528917520589001),(1628,139101979713693),(1629,8228216242957416915008),(1630,1135023662853529684),(1631,9076798001593969074199),(1632,609136625549340423124380074134),(1633,959376134184804486),(1634,70125667467949770584162437),(1635,574473094970082794893887996036),(1636,609136625549358428175966994566),(1637,2150158272886700121074969509773318),(1638,1860020734655774742),(1639,73752444949314404689027219),(1640,65289669010057028514799751),(1641,8191327264457543311495),(1642,959366236768223379),(1643,1013429776953188487),(1644,117654254436417),(1645,76473782561659220706082997),(1646,1013430327178428571),(1647,963857187447693335),(1648,1396151622304153631),(1649,1396161518579933215),(1650,1067478469435760772),(1651,103374594981762692249214998),(1652,12101960372664677203976),(1653,11437445232199360462895),(1654,11437445226701466550279),(1655,421967749342159459622661963987299036446724),(1656,1860038328989499447),(1657,1071986468787191953),(1658,1531279404817883141),(1659,981886983952621719),(1660,8302034751047723458720),(1661,153933708501014),(1662,557139212270719285252192338054),(1663,1035950524204638342),(1664,1540353673946349638),(1665,16980590821),(1666,16980418779),(1667,99135754586077220420763656),(1668,1044961021591658672),(1669,105561505865792),(1670,4990042280206309504225034221305990),(1671,1540282755446358035),(1672,1035937876733272169),(1673,9003056068993060610221),(1674,139104127090788),(1675,2555846082366163931527589801771038),(1676,9003074085041173471396),(1677,1121526065091354820),(1678,9076770979996407218326),(1679,1531279404817883209),(1680,12618036868861838041110),(1681,1121527164602982497),(1682,56826646987983072070380302455825514500),(1683,272378244514564324466885181462),(1684,1400671166997897238),(1685,31435871794169839822118948),(1686,38084705520614419095715870),(1687,1099002018566676628),(1688,1062977070509400240),(1689,1013428677844263113),(1690,1013431976446206112),(1691,1013431976379097248),(1692,186923352809557),(1693,1540278906820018231),(1694,3088695),(1695,270245118056071190),(1696,1098997070630109317),(1697,126035202730823648683679797),(1698,1396149973036736543),(1699,1121515068766961797),(1700,1387177408264028189),(1701,31133566520765789206003734),(1702,9187586568371478134985),(1703,28789964808),(1704,414377899525931030),(1705,436895897662758934),(1706,9335007374382420426884),(1707,1121518367436087431),(1708,8560262141533687939208),(1709,1396185707164639263),(1710,1531277205324726301),(1711,1121530463204942039),(1712,238050777505814),(1713,12618036865013211799574),(1714,107598235323386772274618404),(1716,187470759501874),(1717,604183655802242451499356684420),(1718,8302034751047723122833),(1719,16912425057),(1721,74357719601440902302261449),(1722,20871848040),(1723,123709554950289),(1724,138555109081185),(1725,972894630990553221),(1726,123709958054089),(1727,16979435581),(1728,67103352950442793689596052),(1729,1387177409069375541),(1730,169337474687026),(1731,11364333897566136999986),(1732,9335097462319832539309),(1733,1067469673342738564),(1734,153933574184968),(1736,123709957603473),(1737,1013431975909269661),(1738,40878466961410820634091620507504132230),(1739,68009715161149554038136982),(1740,123153691910240),(1741,1013428677843878047),(1742,123709555335328),(1743,1013427027637182621),(1744,16980475965),(1745,4464580495730872451108),(1746,8523368657784919343254),(1747,23958855784),(1748,123709957972128),(1749,139104060186781),(1750,1139547610493419735),(1751,1139548161054351517),(1752,1139534415213011140),(1754,1013431976445862045),(1755,9076770979996205965462),(1756,9187586568371679535305),(1757,999917878961578119),(1758,1121523315305422983),(1759,15975272215088604815391),(1760,1013427028107010208),(1761,123709353959584),(1762,73753182904656193364926645),(1763,626473226745202418463415222453),(1764,123709555343455),(1765,1139548161054449861),(1766,76473671881201374646018180),(1767,1139541011276013700),(1768,8523409190731656716435),(1769,1261048029985816593),(1770,8523409192380991725769),(1771,1540281106178916383),(1772,79791760745503449591914500),(1773,2576128491667288936085707345477676),(1774,169328817692725),(1775,1013429776952729733),(1776,124808865546388),(1777,1261055728781877256),(1778,8486529194685113376822),(1779,1071983720276615337),(1780,423386199433338912),(1781,1008926177124515936),(1782,1139541563179376841),(1783,262470492037476332790507159556),(1784,7121298999746992775313),(1785,999917878961954963),(1786,1139538264443191472),(1787,9335097462319765594288),(1788,571987392802840605),(1789,86871887847441),(1790,71939646596761015184359593),(1791,549710667369995835210221011076),(1792,423386199433420831),(1793,864795044384989340),(1794,119687567288493311217205314),(1795,56831393532348856878730955387725955094),(1796,959382182505652357),(1797,1396163717401862197),(1798,1540300897388216351),(1800,544992735355478047),(1801,9076870068535266394151),(1802,963883583378350217),(1803,2150187984958800258232302042628102),(1804,153935319138335),(1805,29058318344),(1806,616563660990074482535658275016),(1807,108202919607636519171989555),(1808,235847324770326),(1809,169876627103766),(1810,1012738319093439253098075930628),(1811,1013428677374386321),(1812,1860038328989442086),(1813,1139548161054253213),(1814,9003074085041039228965),(1815,604186074354943536044875022504),(1816,896324638145159302),(1817,2150158273491421285300415744196626),(1818,1531279404348096585),(1819,1531279404482338889),(1820,119687567270473414545522717),(1821,1697904892972613687),(1822,1139529467410686085),(1823,10884056418588134064165),(1824,846764701413228677),(1825,1035941177416278159),(1826,851246857006260274),(1827,123709957996577),(1828,8560302678878136615108),(1829,11275280449),(1830,1013428677374107793),(1831,98964167467060),(1832,8302034737850428686352),(1833,106115020161078),(1834,1099004218327802025),(1835,9334921800490532733085),(1836,8523409190730717511876),(1837,1387164214929825837),(1838,614088082847792698367703285896),(1839,1139548708260118654),(1840,74357498236005667501957255),(1841,227056332455986),(1842,138551351042169),(1843,16980418621),(1844,1135006070667681844),(1845,123153759019073),(1847,9113790580479540109508),(1848,1099008066954502340),(1849,76471790025018298937933876),(1850,21103644603738430964414117323737587756),(1852,123709957595281),(1853,8302034732352870465552),(1854,14905446628856040955950),(1855,9298172442926567202940),(1856,1013429776953188478),(1857,138546921807969),(1858,864790645599371318),(1859,127557308907631),(1860,1013420428889497711),(1861,9335178528760983527605),(1862,12953493630),(1863,12617964804666367746055),(1865,1139536612960837796),(1866,12617964804669790674951),(1867,13134550211474074664996),(1868,1062973220607885481),(1869,139104060022949),(1870,1040457421158785193),(1871,1071980419862626473),(1872,7416428880081804624008),(1873,153937466613789),(1874,783720903834050715),(1875,1013398437381013534),(1876,8302039248048468779060),(1877,544992731597086742),(1878,544992735355199517),(1879,106114214510646),(1880,12953042998),(1881,8744801653059497803942),(1882,100616656371776),(1884,981897982156128310),(1885,123709957988512),(1886,702630817612669013),(1887,76473118393298126122754205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2712254,get4 s2712254 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2712254 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29424b8c1cd1aed 0x149e27085030a4e 0x326a4dcc2ad119d 0x2252547c71d0b72) (w 0x2a3c6494a978b72 0x28b41b08a6f1c56 0xf4c1604a8f8386 0x359e2dc8eba9937)) (q (w 0x2e6a6b8c69f0d65 0x2a3c6c7c8ed0362 0x1e5c41a88009b67 0x383e3f187e91526) (w 0x38ae33d86570c11 0x358a736c6890481 0x10b44058a4301fa 0x1822405c4e107fa))) (q (q (w 0x1a3c5b34e779b16 0x2d9e1fe8c9f085a 0x34ea748c7e305dd 0x20d409281271bb2) (w 0x20da6ecc0fd0f2e 0x6c42934eb79c36 0x18240168d8a9d83 0x1fa46044d8b8c1a)) (q (w 0x2e6a761c7711bb2 0x1c0fb4ec58b02 0x268c5228d629d8f 0x254a764c95912c6) (w 0x3a7a765c8d906ba 0x1dfc12088950d3e 0x1cec38f871d0d02 0x198c26a8afd0e72)))) (q (q (q (w 0x10c3f482f29d9b 0x6c45ca8dd91d86 0xf5423182c10f02 0xb0607e84e107a6) (w 0x29623c0c5911bd1 0x8ac05e4dd9836e 0xffc522422b845a 0x7346c8422d9d2a)) (q (w 0x3b0e0f583ee948b 0x7e41fb8b991345 0x1fac52182f31a76 0xbce07e882d1046) (w 0x1ae24d1c74f1335 0x20cc41a88611152 0x100c2d286910a36 0x3b3e18089808d73))) (q (q (w 0x149a768c30f0082 0x16941604ed38342 0x6c46f48ec10afa 0x145c27d8a8f11da) (w 0xdc450382e90006 0x138428b84fb1b66 0x3b326d9c0fd140e 0x3b565168a6f06c2)) (q (w 0xf5416087450201 0x363c760857d0b16 0x3f4174800309c2 0x291c6f48b950932) (w 0x6c452887911486 0xf34760410191da 0x28ba080c8ed0202 0xc2c4cd8d8f8e9e))))) (q (q (q (q (w 0x29644674ed78082 0x24340d081cd0b52 0x2b5c44a8a8f1b3a 0x275c516836116fa) (w 0x38aa52cc5170aae 0xff40f48a1b0bd6 0x4040d88b951426 0x138427d8a5911da)) (q (w 0x28b453780fd140e 0x3b0252cca2f13ae 0x284c0f48e93078e 0x281c76a88ed0202) (w 0x266c76b8a59145a 0x4060208ed10616 0x40252cc30b1335 0x10452c804118fe))) (q (q (w 0x16841604101861e 0x6c47608de91736 0x296618889528583 0x25ac02089670e9e) (w 0x22da768c10112d2 0x18425986b50562 0x16b4764880b0d1e 0x259c33084e112c6)) (q (w 0x16b64ac80fd0082 0xfdc25985e51701 0x1a7449186b50fde 0xd54596877f0cde) (w 0x1fba405c6fd0cc2 0x1c7c337c2410cde 0x202c39c8ec98db2 0x1bf449786770d06)))) (q (q (q (w 0x2dc476088d90b5a 0x254433086e712c2 0x256402089670612 0xac46ec88b68b5b) (w 0x202e34787411636 0x1fac4308e1f05dd 0x20ce6b188371066 0x8840f58b9d07dd)) (q (w 0x258c73985eb1c56 0x16b42f7880b1066 0x1b9c39184e112b2 0xdc407e84fb0cc2) (w 0x1044b3830912a2 0xfdc7448d268b5b 0xd5457485910efe 0x135439c87350bb2))) (q (q (w 0x1b9c2a887130da2 0xb0446c480b8cc2 0x25544b085e71016 0x108c2e280fd0e46) (w 0x1c4c37e89630d72 0x198437385ad0aa2 0xc244a8837109f6 0x40402089671da2)) (q (w 0x88469842c189c2 0x1b4c160867b1c56 0x1b9c2d685510e26 0x3b4402089670cc2) (w 0xb06080896b0202 0x257c2d6c75512d5 0x259c52c81010582 0x358a080c0410202)))))) (q (q (q (q (q (w 0xf34160c4e1150a 0x169401d8e168d73 0x20c40938a350a3e 0x49a405c4e10f26) (w 0x255607d883380b6 0x202c51a8e2513cd 0x132444a480b89c2 0x169466549e7897e)) (q (w 0x1e5c5728800950b 0x20063ea87dd1486 0x8242af4b1b9482 0x2c6e07e8b1a9bb3) (w 0x7e41048b6d1435 0x387e3a78a0a96db 0x18a739cc6305b1 0xe45cb40638932))) (q (q (w 0x299a116c3ff045a 0x396c55a4e8995b6 0x3b461b4836d15aa 0x33aa76ac1f905e1) (w 0x1fac7054ed78fd6 0x3b6e2f985029db3 0x9bc1c14edd9556 0x3b863a78a2c9dbf)) (q (w 0x3a2615c8e8916fd 0x36742d984cf1129 0x363a771c5e30bba 0x1044cd8a2d0082) (w 0x3b960e48ee29b1f 0x2954773c1a7119d 0x23b40e785e309b6 0x3dc2d48bab0b1a)))) (q (q (q (w 0x1045178ee5121a 0x13ec28b84230aae 0x16340d18b9a9dcb 0x3bae19c8a409dd3) (w 0x3b945fccbf9140d 0x3b745094ee58082 0x19f43bd8a931026 0x28d444a88371062)) (q (w 0x13842c885b30b72 0x260464980fd0572 0x73c28b84fb060a 0x28bc38b85c911da) (w 0x260276ec4e10cee 0x1d241bf8eed860a 0x16a451a88351152 0x1c5c76e890d01ee))) (q (q (w 0x3a7c698868f145e 0x1ada76ec663055e 0x3b745fc4eef8996 0x28b477289d7145a) (w 0x363e0808d8f0082 0x2e6c416817f1b7d 0x3dc27085011756 0x37663808dd89b7f)) (q (w 0x363a76ec74f1315 0x39d451a4ee58612 0x290c19f83491c16 0x20b441185050fd6) (w 0xae42708bad167e 0xfdc6804e7581fa 0x1fbc2af862d0726 0xe4e37e86610a2e))))) (q (q (q (q (w 0x6f441b80611c35 0x376c3d88a55146a 0xcfc1a4837d0f1a 0x20047078a411c16) (w 0x16242c68e750bde 0x7e41c941bd8846 0x290c43e82f10bca 0x265441688230fd6)) (q (w 0xae40de8a7b0a02 0x108c3a7896d1576 0xc0bc85c509c2 0x3b940808d8f0e2e) (w 0xe4e2a88aa8837b 0x6f43a7878d9316 0x34e469641bd9b1e 0x2b9469d8a350932))) (q (q (w 0x1f7440083d31486 0x3f452085050faa 0x267c4c283450572 0x5e47728003037a) (w 0x6f62e2810109c2 0xdfc52f85a91a51 0x25b447c87b181fa 0xd145fa4d018e9e)) (q (w 0x34044cf89851222 0x4040de8d019dca 0x14141e68800837b 0x154469a4d299482) (w 0x28d403185009a5b 0x290c3cb8ae51a76 0x34a2031c7d50fba 0x34a607e82b909c2)))) (q (q (q (w 0x261269ac1a90249 0x1d3c4784ddb8e9e 0x13847728ddb1d12 0x376e0de81c30202) (w 0x294470dc30912d9 0x23745bf882d0f32 0x363c27081c31bb6 0x40468081bd0342)) (q (w 0x34065748d30837b 0x29446edc7d71481 0x15c1fb844e9ceb 0x34ec26d83c717de) (w 0x17bc4688503024e 0x6dc5498797106a 0x29343f187e91c1e 0x260c07e83711c16))) (q (q (w 0x19842708a310612 0x26740808d8f1382 0x2f0c69d41bd837a 0x18a744ca4305e2) (w 0x3b62031c0fd09c2 0x140c293882d0736 0x3bc627083cd1a52 0xdbe0d4836f1499)) (q (w 0x29025b3c66116cd 0x1d6c4bc874f00c6 0xc0de8101068a 0x17345d540639dca) (w 0x26442c080fd1d8a 0x1384772806312da 0x1d545184063837a 0x3bce18489829d8b))))))) (q (q (q (q (q (q (w 0xf4c24c85931da1 0x2e546f48a4d0f26 0x260c07e8a510a4e 0x6ec08089c11dca) (w 0x6f40318a09133a 0xcec1b689f69da3 0x2e6c24c85930682 0x2e546f48b1b149a)) (q (w 0x3b44184898301fa 0x28244e0899d0376 0x40427081bd00c6 0x1ef470240639b1e) (w 0x157e37e855e837b 0x18a2c9c4c305ed 0x37ba031cd8f0622 0x14024fbc4050806))) (q (q (w 0x2a4c53385031936 0x741eb4c9b95aa 0xb5c28185010a3e 0x2b54549883514ce) (w 0x138417787e30fd2 0x1c9451a43d78572 0x20c474781268e4b 0x3a426c7c0fb0f26)) (q (w 0x16942d083711936 0x2e5a64dc2b909c2 0x22f2702c1fd080a 0x1a0c12048bd8572) (w 0xf5a748c73b1d1f 0x38aa1ebc5a106e2 0x3b463778d030db2 0x105a14bc297159d)))) (q (q (q (w 0x3b961aa8b2d0efe 0x3b941da877f0139 0x37d204ec6570cf6 0x3afc56b4df5855e) (w 0x155c2d98663112a 0x70c6b38ee31926 0x18c28b84fb1d7f 0x3802771c041140e)) (q (w 0x169c3884ee58b52 0x140c7008ef58b46 0x4945cd87931526 0x3b8c48680f70352) (w 0x18c39184e102ae 0xe8a771c041137a 0x37741b587cd0526 0x1e5c56a87f91cb6))) (q (q (w 0xa4e0d883430f26 0x494095805d0fa1 0x1ec23187cf0526 0x16940d8834309c2) (w 0x71c5024ef78b42 0x13ec2c88ef7119e 0x3bde47689bd0a2e 0x3be6382820905f9)) (q (w 0x37b457e82f7071e 0x2be42ab8e030cc6 0x133c34085e30e76 0x324c6b385b3112a) (w 0x2d8a77dc51709f6 0xd0c1e68c0100c2 0x1740954efd8362 0x118c3e787d10526))))) (q (q (q (q (w 0x13840d8834300f6 0x1b5402582fc80f7 0xb1c1948575033e 0x524120429386ca) (w 0x1b3c17e85750406 0xa4c39c86c70d9a 0xbda149c38f0e3a 0x2e7457c829b1df2)) (q (w 0x37b633186811bda 0x37b444a85b30525 0x13543318afd071e 0x2a41b583a28527) (w 0x1ea40958e5b02ce 0x1dbc3fd87990ef6 0xd0c2808bf1105a 0x124c03d40a98362))) (q (q (w 0x275c054857d0526 0x3bec0e388cf1dfa 0x295407580f101f6 0xb3c2708a2f1dee) (w 0x281c1cc89bd00c6 0x3b8c47681b10202 0x3b9451742938082 0x1041498bf1921a)) (q (w 0x37b63f782408527 0xe3c17e86e1058e 0x1d541494ef98e0a 0x10451780411302) (w 0x130c26789268527 0x3b4444e88050e3a 0xe641678eff9a06 0x3b8c50380631426)))) (q (q (q (w 0xa4e02081010526 0xa4a771c599145d 0x1c42149c04118fe 0x2e545cd855d0932) (w 0x12fc0db88950a4e 0x177c2ab88cf0992 0x13ec2c88db5140a 0x26f439184e10a2e)) (q (w 0x281c0e1815701fa 0x3c063bd8a4098ff 0x28d4392839b106e 0x3c0e07e82b91bd2) (w 0x6c453387d714a1 0x31fc4864f058572 0x23b478180fd06de 0xd045204c7f9e0a))) (q (q (w 0xda41b68ad50f9a 0x29345cd87930c56 0x6ec3b283698b2e 0x3f47818c7f06db) (w 0x26f403184e10526 0x266a149c1010082 0x165e0208293060a 0x4fc3e6c9390e71)) (q (w 0x290249cc71d06ba 0x345c60d8f07868e 0x1e4c23e849915aa 0x149c5ca8a4d1736) (w 0x24e447681af14a2 0x132425f88950aba 0x28142ef8557119e 0x138428b84fb0bba)))))) (q (q (q (q (q (w 0x5e42c880fd137a 0x2d0a23eca070392 0x3b9c293455d86ce 0x55c0e78ef5140a) (w 0x281c4de851709f6 0x3c1c3e549398b22 0x26ac1bb837b15aa 0x33ec2c58a4d0f26)) (q (w 0x36fc49c88ed0346 0x26f4391847d121a 0x9241a6447d81fa 0x9bc0ae831d069b) (w 0x1dec1788a411556 0x2eac39288370fd6 0x3f423e8de9146a 0x1c8c2cb89810572))) (q (q (w 0xa4c4cd810100c6 0x6cc5cd45978082 0x26e41d949398b06 0x1c940d081b906ce) (w 0x23b41ae8ee31bd2 0x260415c80fd1272 0xa4c4cd8597060a 0x18c080804109c2)) (q (w 0x1e4c3888cb08b2f 0xf5a49cc1251736 0x26e607e83d79936 0x622502c4bb0865) (w 0x2cb46474137826e 0x25f25a1c9230313 0x68473d4c9b8612 0x345e093812500c2)))) (q (q (q (w 0x140c1e3881b16e5 0x22e26dfcad51526 0x10c40308e7b9cf2 0x345c07885191996) (w 0x36fc3c9880d1b1e 0xc24001897911ee 0x1644031859709c2 0x108c2d085a50b52)) (q (w 0xc240014d178202 0x4044dc8d169dcf 0x18c2cb8ee70e46 0x141419c8c8e9a2f) (w 0x162c09c81629deb 0x1ea477a82bb1a4a 0xfdc7198503105a 0x1e741a1851b07f2))) (q (q (w 0x6c4095805f000a 0x28d40788d8f0f26 0x108c7818dbf1062 0x1d454c42bb89c2) (w 0x2fc15d857d084a 0x22e40e382b109b6 0x6c4095805700c2 0x248c0c488db0686)) (q (w 0x1e4c418851b07ee 0x1bf44bc88f71b7e 0x13843308c9b0612 0x3c0c2118ee70dce) (w 0x20c41848dbe8313 0x3b940c483fd0a36 0x13842118d171e06 0xaee2cb80630202))))) (q (q (q (q (w 0xfd246dc4d51b91 0x88c1148e2b173a 0x13544c486730896 0x25e46dc89729a2f) (w 0x198464d83090dfa 0x236e2a888da9937 0x11545a382290d69 0x20c45498503078e)) (q (w 0x345c1fb88db0a36 0x13542a887130da6 0x184c4bc89730cc2 0x138428b84fb1936) (w 0x3c0a46dc3090dce 0x40415d88db1372 0x18c2cb8ee70e46 0x1e4409242bb8eaa))) (q (q (w 0x326e18489849373 0x1dbc42e87bf0c39 0x78465880f101f6 0x34ac1e685e70d72) (w 0x326a692c3fd09c2 0x34d2695c5970576 0x19dc5b34d3581ee 0x32c456f880d10ba)) (q (w 0x2d9e27085e7079a 0x1b6430683c70a4d 0x382c39c81dd0736 0x383c19c865b1556) (w 0x3bc46948a171002 0x1b9c6da855113b6 0x3c0c2c882e90006 0xdbc4888f0511e2)))) (q (q (q (w 0x13841b6436f81fa 0x3f478182e90006 0xdb41b78a0a86db 0x40415d8d2b06df) (w 0x32c2031c59700c6 0x12dc0de42bb879a 0x21742168a330c3a 0x6f615d880d1062)) (q (w 0x37a415dc5cf1755 0x3baa695c5991963 0x20dc39c8dc98ef6 0x267a77ac4e10a3a) (w 0xc4455d896d1a56 0x301c4054f078612 0xf4c1ea8a471486 0x290428287d515aa))) (q (q (w 0x202e2d082b909c2 0x1ce40d083391ce9 0x1b4477a85910bba 0x1b9c33285510e26) (w 0x1b640ee8b8a980f 0x20c439c8aab1526 0x358c4c98a951002 0xce437384e116ce)) (q (w 0x2aec603898b1a52 0x261c78389910e16 0x404188830912da 0xdf471f8200952b) (w 0x382c1788aab06f2 0x8b441687eb0ef6 0x13842f783cd175a 0x261c4c58d290572)))))))) (q (q (q (q (q (q (q (w 0x157c00383ee96cf 0x7740fc842f1652 0x383c2f58aab05e2 0x193c5b389931002) (w 0x13ec6038a95132a 0x3c1c4c886e70a2e 0x25b415c8abb130e 0x267c08083110612)) (q (w 0x41c702455f8622 0x129424e85de952b 0x2d9e5f089529653 0x2e2e2cc80fd1961) (w 0xc1c2af8cb19266 0x140c2f989429c0b 0x20643bd8a931556 0x1c5441b8831106a))) (q (q (w 0x3f415c8ef5146a 0xa741d945f389c2 0x166415d8a549c7f 0x3c1e53a83b28577) (w 0x288a784c30d1261 0xde41be820103be 0x1dec70582f11556 0x140c116882d0fd6)) (q (w 0xae407e84e1079a 0x19ec7168aaa845b 0x250c511c8010bd6 0x154407e893b045a) (w 0x191c38989411266 0x8b600186130dce 0x76a716ceb71469 0x19346dc41db8f82)))) (q (q (q (w 0x8b6183822c8f83 0x177275bceb71ac5 0x16442d488f30392 0x154438986590be6) (w 0xd9c71f45f38dce 0x68470588b50e3e 0xce470780610e72 0x34a435c8eb7172a)) (q (w 0x3f42f9893b07fa 0xc4a289411266 0x8b611686e709c2 0x8b22f9c3b71995) (w 0xa0c3f7422d860e 0x38141168f088507 0x2afc405422d8abe 0x3f477a85e70d72))) (q (q (w 0x2afc58d480b8dce 0x1b9c49989451016 0xc37e86d10abe 0x1772116c22d0e02) (w 0x1c92405cbb71d52 0x3c2255fc5a906fe 0x24ca116c55f045a 0x8b44a74ccb860e)) (q (w 0x1a1c39a422d8abe 0x36e632c8db89a53 0x8b62af822d1269 0x157e50783cd15bd) (w 0x2b7e4cb8311128d 0x1a6c072422d845a 0xc1c1888cb09c0b 0x3082658c311129e))))) (q (q (q (q (w 0x2f141204e3f990a 0x3c266588934978b 0x3c241848abb0575 0x17d428142bb9962) (w 0x20c43bd8a931556 0x138407e8a35106e 0x386e70d89349e13 0x267a14cc06f0531)) (q (w 0x34ea15dccb10576 0x1e645218127084e 0x140c658c82d1046 0x154407e893b079a) (w 0x3c2e27089411266 0x24cc4a180fd1445 0x1c4c4988f0b128a 0xc1c0018311061a))) (q (q (w 0x8b431986e70576 0x25042a8893a9447 0x185446f4f0b8c6e 0x361c17888310e2a) (w 0x24ec70788011ac6 0x24cc2a882b901fa 0x288c78589411262 0xc44186871309c2)) (q (w 0x1b9c15d83070006 0x49a511c22d0c66 0x32c45d64f0b8fae 0x24d4184896d1576) (w 0x32c64c584e10bde 0x254c4b68e671635 0x264c49a830f0612 0x261c4c885511962)))) (q (q (q (w 0x1b9c15d87131446 0x29d215dc22d0c66 0xc444a24a238d06 0x399e15d8cb18dfa) (w 0x34b4786c1c911e5 0x2e2c2c885a91282 0x24cc498893b1e12 0x1c041868311129e)) (q (w 0xaec1168e670c6e 0x185446f889e9717 0x382c17887470c2e 0x3f415c8ef51c1e) (w 0xc444a789331262 0x1b4437384e1061a 0x2e2c65887010006 0x264230ac2bb045a))) (q (q (w 0xc3c4a98c071a56 0x8b431b898b126a 0x3f437e8995133e 0xaec380861512da) (w 0xae44008d86845b 0x8b449a830f12a6 0x3f400186d10dce 0xaec380861512da)) (q (w 0xbc430b8d3a845b 0xae446f87e31062 0x8b215dc0fd09c2 0x1a6c35a422d95be) (w 0x1d1e0828abe8c2b 0x313c1f7835b186d 0x18fc3038609005e 0x20062f586ef0cf6)))))) (q (q (q (q (q (w 0x227e1f181ef0c19 0xeca55fc1ef1aa9 0xa5c1d94adf97d2 0x1a0c69842978dde) (w 0x2e2e48389ff14ea 0xf6c49384c10d6d 0x1824303871d18d2 0x1ad426a8940980f)) (q (w 0x1a745f44c4f8c66 0x20ae377882a9963 0x31a434e8751189d 0xed436c8c06989f) (w 0x301e33d86ef178e 0x18243038357157d 0x1bbc2f5867b1002 0x20063198d111286))) (q (q (w 0x19ec0f58d550c0d 0x2afe37785eb1c56 0x10ba695c633136e 0x250a1f1c3e303d6) (w 0x241a217c93b180e 0x25026aac8ff180e 0x37de49d89431bee 0x11f6510859908f9)) (q (w 0x284c0d08367052d 0x11f47848de90e4a 0xc144c080fd0572 0x8b414bca210b2e) (w 0x399e116894b145e 0x252a77ac5911925 0x399c4b38f0f8616 0x3c2458d4e67845a)))) (q (q (q (w 0x26f4182898108fa 0x252c23eca210b2e 0xce41ab8967145e 0x284a2cbc22d1cce) (w 0x19546034e678dde 0x1e7a788ca13180f 0xce423e479f89aa 0x28bc116835712ce)) (q (w 0x301c4bd447d845a 0x301c4ff4f1392e6 0x246c6aa4f15939a 0x8d653a82349aab) (w 0x207c38f856f066d 0xecc20582b718d2 0x17d41c2844f05ae 0x140c3418681078e))) (q (q (w 0x1dec549873b1926 0x20dc41881a100ae 0x13ec51a8a551c5a 0x135431984e10a2e) (w 0x3c244998635128a 0x1a0440f42b78082 0x52439d8d671e2f 0x31a438f82c7066e)) (q (w 0x23cc0e4838b0766 0x3c2449982b701ee 0x18cc49d842f1282 0x325c74f42b78082) (w 0xd9c2fa897905ae 0x22a41d98503060a 0x20d40d0877b1526 0x28d452a88371062))))) (q (q (q (q (w 0x10478482af09c2 0x135457e8a74992f 0x1f244bc88f70766 0x3dc1828f19855e) (w 0x1047848633192e 0x325c18289c6992f 0x325e02085ef1e12 0x37a45c581a10765)) (q (w 0x301c1828f130f62 0x2e2e15780410c66 0x2e2c4e88abf139d 0x10431984fb192e) (w 0x2c0078840992f 0x3c4e26188418022 0x18d45c58aaf139d 0xade02082b7192e))) (q (q (w 0xecc1b38bc10e49 0x20d44548de90342 0x1a3c4a880fd146a 0x257c1578e9f060a) (w 0x1d4415b893112b2 0x102c38e8f16856f 0xf1c72e8abd0e76 0x2a4c651850300ae)) (q (w 0x28d441b88310f32 0x138428b84fb01fa 0x10bc31a89451ca6 0xadc02086331276) (w 0x287a15bc2b70616 0x3c24757442f8c6a 0x276a392c04112d6 0x1c945c5ca17180e)))) (q (q (q (w 0x2902392c94f0616 0x1c9222dcaab08b6 0x17c440942b7856e 0x1cfc7058b010fc6) (w 0x138415c80fd0e8a 0x246c4af45f18082 0x16a427d85f111ea 0x145c15b85910b32)) (q (w 0x13540e485de8e4b 0x246e49d894111e6 0x2f062cc85a90b22 0x2f041828f1912e5) (w 0x16a402086330e4a 0x3c52392c2b70b32 0xc2c48d4bc19aaa 0x1c942cc85a90b22))) (q (q (w 0x18cc28b84fb1782 0x16642d485910082 0x1ecc22d4725856e 0x2f0646f89649237) (w 0x8b42cb8725129d 0x171c2e68b9a992f 0x3c1a2e3c0fd09c2 0x244426a81c915fa)) (q (w 0x173615789db1416 0x26ac64983d31da5 0x145c27d8a291416 0x173417480030b22) (w 0x1c8c2e387611162 0x8b439282b70c66 0x3abc2cb8041192e 0x325c11685970e4a))))))) (q (q (q (q (q (q (w 0x8b43928b8a856f 0x251215bc597056e 0x171e31a893b189e 0x257c2e6c69d1d3d) (w 0x1d44392c95912c6 0x22c602086351e12 0x271c4bc85cd12f9 0x18d445887511357)) (q (w 0x22c602085ef060a 0x17bc4d585f10e49 0x22c42cc80410c6a 0x1042e38aa5060a) (w 0x1d446348df68b8f 0x257a392c0410c66 0x25644b088b18f3e 0x1d4441b877b1482))) (q (q (w 0x25ea627c0fd146a 0x1e7c4bc4c97860a 0x1d446aac30512e6 0x2582627cc4f192e) (w 0xba40018a0f1636 0x28043cf89d09bef 0x2c6c33582ba9ca7 0xaee17480030082)) (q (w 0x394c15d88b112b1 0x37dc33d86af0d3a 0x166402086330e7e 0xaec6aa8c968577) (w 0x1c945528c4f0b32 0xd4419c8be90b8e 0x2b9406342bb86ae 0x291c5218e630f2e)))) (q (q (q (w 0xae452087d50fba 0xc4b580c789c2 0x3ac419c835705d2 0xade2cb82b70576) (w 0x252c116847d052d 0x2a1a14bc22d12ce 0x104716842b084e 0x19ac40942bb81fa)) (q (w 0x1cfc70587e31c1e 0x138415c82bb0e8a 0xc07e80410c76 0x32c435742bb85d2) (w 0xabc2e3cabf08fb 0x1c8c5f1896314d6 0x19ec2e347258c66 0xc14157897b12fa))) (q (q (w 0x10431984fb0b8f 0x10431d88010c72 0x1c9415d84fb0846 0x10431d86391002) (w 0xadc21184fb052e 0xaee1da8c68852f 0x8b44a5830b052d 0x13ec18588009163)) (q (w 0x22c4020863b0846 0x287a14bc2b7052e 0x18ec40086391a56 0x108c14b85970082) (w 0x31a14bc4fb056e 0x171c063c2e90006 0x18cc39282970672 0x108c31d88010c72))))) (q (q (q (q (w 0x13ec2cb8041056e 0x10431d88010616 0x13ec15b84230b2e 0x1042f88f08852f) (w 0x323c2058e3e856f 0x266c020863315ae 0x165e14b8705045a 0x30840a581490235)) (q (w 0xd9c34082fd066e 0xb5c35e87490e76 0x20dc41a877b1152 0x904543851b0bea) (w 0x1a3c34d83f70826 0x1b3c314862d0fde 0x145c2cb86c90d96 0x2654382863309c2))) (q (q (w 0xadc4b680410c6a 0x46e11682971336 0x1f32205c40b1c09 0x1a040c58c210e3a) (w 0x3be4205873b1926 0x46c2c885a911f2 0x1d444c884d515fa 0x265415b896d15b2)) (q (w 0x18cc28b84fb0c6a 0x266c020893512a6 0x46e14b898b045a 0x1dfc3a8879f1321) (w 0x24d408d8993076a 0xa5c116899b1316 0x264c55f89948237 0x46c211863b0c72)))) (q (q (q (w 0x10449a863309f6 0x46e14b822d1336 0x300415bc5f505b1 0x165e41b88310ef6) (w 0x3ac07b8ef911f1 0x1a042ba8c208b8f 0x1b7c12087350652 0x226449186d90d96)) (q (w 0x147c51a83f70b22 0x135457e85970b8e 0x1c1420587511322 0x2654063896d15b2) (w 0x254c31984e10c6a 0x8b44cd8041126a 0xa5c4c5811b0672 0x171e15886b68237))) (q (q (w 0x340a2f8c0eb033d 0x1e7c392c77f0e3e 0xa5c4cd87511322 0x262c08d8993045a) (w 0x227208dc297126a 0x7ac1f78487125e 0x1bbc2f58e2b0c0e 0x18e44c989950cf6)) (q (w 0x24d431984230c76 0x1f3408d899e8f9b 0x13ec116899b0082 0x130430a411b852e) (w 0x1f3634086b68c2b 0x1dfc30a8c210996 0x2654565871d0e3e 0x46c31989350c6a)))))) (q (q (q (q (q (w 0x266c020863b1316 0x202244ec297045a 0x2c7c34e829b1d3e 0x262c49a811b113a) (w 0x10431a89950c76 0x267c14b822d1336 0x110c7504809852e 0x262c35786b71862)) (q (w 0x2c7c1a986390536 0x1b642f58bc7132a 0x24d40f48e930c12 0x18cc40489930cf6) (w 0x8b414b899b0082 0x1d5408dc11b0de6 0x246434e8240845b 0xa5e34186d90e3e))) (q (q (w 0x3a421a9c69b1849 0x1ce436c871f18ea 0x227632489d69013 0x1c7439a48a98c8e) (w 0x2a1e1508b649163 0x39477c81110835 0x2cb40e1820d1ace 0x1b240a18574957f)) (q (w 0x1a6c6b94acb8d9a 0x2d961168a2e9637 0x3092618c27d0d5d 0xa1c6184c4f8d02) (w 0x325e0d888e69863 0x32c671786d91a05 0xc4a695cb250235 0xe642a887130e02)))) (q (q (q (w 0x355632f86e70236 0x24ec6aa8d2b1281 0x154c3894d2b9296 0xfdc5c04d558e02) (w 0x9026b9c4b30cee 0x1b6438f8df798ea 0xd8c34e8abe9c0b 0x3ec5424abf965a)) (q (w 0x38cc270851f0a36 0x182461b8b34950b 0x1b9c5e386d90ed6 0x287a3b5c6530cf6) (w 0x179c0de4e2b8eaa 0x191c4a283fd0d72 0x13ec2e28d550c66 0x1b9c21184e10a2e))) (q (q (w 0xba41e68937128e 0xe8c1368748837b 0x71c6c8836b0b22 0x78445a876f03aa) (w 0x3bf40d886bd057a 0xce446b850505b2 0x108c28b8809157e 0x228c3fd8937128e)) (q (w 0x23cc3bd8e5b1046 0x1e6469a894f1b1e 0x140c549811b105a 0x3492136c4e1079a) (w 0x191c136436b8c6e 0x6f44a0836b128a 0x24dc37382e90e02 0x6f47788932837b))))) (q (q (q (q (w 0x24dc4a389310236 0x6f423b8942837b 0x2d9450341bd9a56 0xdae31f8d1884db) (w 0x1f020dec1bd1295 0x16cc40f45058dfa 0x70c6da8bb71b3a 0x1fee2dc85d88f83)) (q (w 0x1c7c7364abf897e 0x34660dd8de896cb 0x2cb439c8b650e75 0xc9e193836496cb) (w 0x2d263448e9b1691 0x35606a857109f1 0xcde1638b2f066e 0x375260bc029182d))) (q (q (w 0x14fc71e4d258a8a 0x102e324840a9a57 0x18ba5c7c6e9171d 0x70c4ea462f8dee) (w 0x35563748db893ab 0x31d244fc6f7113d 0x192458d4c758e0a 0x34a63778d289637)) (q (w 0x375a5fbc3bb17ed 0xedc3ff4d8f89ce 0x36e62a18e1c8fff 0xa5a660c7031981) (w 0x1bbc5b242978c8e 0x37561dc8e1696cb 0x27da1dbc3b70e21 0x1e7c22f47118772)))) (q (q (q (w 0x9a60fd826888bf 0x7d24fbc64b1685 0x18dc64f41f58c5e 0x2d0e3318d168c5f) (w 0x1e02282c6e70a09 0x1e062f185d90342 0x176264fc67b1b8d 0xfdc0ca4d178b66)) (q (w 0x6c45ca8e8b193e 0x1c4c46b86d10da6 0x25042a884d50f82 0x197c18189330eaa) (w 0x3b9447986e709f6 0x253c0de893b0236 0x1dac170836a8f83 0xc0c4994c9f8cf6))) (q (q (w 0x25042cc8d189b8f 0x207a68cc11b1b8e 0x235c65c8b7d1ace 0xf342938ec10342) (w 0x327c4a14dd78236 0x13ec77288f31bae 0x371c211811b0dce 0x345439d4c9f9a32)) (q (w 0x235c54983611c6a 0x2e5469d81b11062 0xff408d8dc709c2 0x253c3e08c9f128a) (w 0x326e64d87c1837a 0x46c514836f12d5 0x3a3a1b7c7c11936 0x326e39c873b0e3e))))))))) (q (q (q (q (q (q (q (q (w 0x1a7c35a4c9f965a 0x1c7475c4d158982 0x236a68cc73915ae 0x236e1b787c1045a) (w 0x1fac336866b1029 0xae47818e0b07ae 0xba4001837109c2 0x33321ebc0fd0eaa)) (q (w 0x29445ca87910c2e 0x4044b1880b0342 0x256447a85050aa2 0x3b941eb895f12ca) (w 0xdc439180fd0eaa 0x1f041b788db0236 0x157a405c7c1061e 0x157e03186670cd6))) (q (q (w 0x34ec213847900c5 0x208c4148a4310aa 0x13841e68e3503c6 0x18409541e381fa) (w 0x39ec46dc1b70ccf 0x154c2e281890b22 0x25f447b86fd0e26 0x13ec1848ee512a2)) (q (w 0x18dc21186e70a2e 0x20b43cc811b00c6 0x1ada0c4c4e11c6a 0x136c2e34ccd8536) (w 0x1e4c46d88b90b8f 0x25e42118dbf0cf6 0xc244a8897b045a 0x6260c4811b09c2)))) (q (q (q (w 0x6260c4830912fd 0x1384319865b0abd 0x157e4978efe845b 0x138475b842b0a05) (w 0x29ac2af465b81fa 0x196c4b189610e46 0x4044b0895f05e6 0x78c1b882dd12ca)) (q (w 0x1384391818907ae 0x46c11684230732 0xc3c3e0880b06de 0x62613681018f82) (w 0x29541f18ef71425 0x23b407584610362 0x3b944868ebf1df2 0x2bf428b84fb145e))) (q (q (w 0x824149863309aa 0x288408d8c7f1302 0x78e08081890b8a 0x233c054857d00f5) (w 0x3ec2018efb038e 0x295428d80eb01e2 0x26f42708ef70b2e 0x31fc4c082930732)) (q (w 0x6c450d85c51442 0x243475f88ed0686 0x13ec28b81bd1dca 0x1ee08089670236) (w 0x3afc03d8eff1425 0x145c27d8ee5121a 0x6f40c4811b0732 0x78c03dca2f0202))))) (q (q (q (q (w 0x2a60808967037a 0x23b407581b114a9 0x243475f8ef91dee 0x13ec1048a2f1dca) (w 0x260414986330a2e 0x1714510811b18fe 0x1bbc509807b0202 0x18cc26a8afd0152)) (q (w 0x624510811b0526 0x1ee0808967037a 0x2a636886dd05f9 0x3be20f1c5b3152d) (w 0x2c340d88a5501d6 0x233c4768ef709b6 0x1e6410488db1d7e 0x38d431b882d1436))) (q (q (w 0x18cc270851709f6 0x28bc510811b0526 0x3afc77f422d8202 0x13ec0c4822d1426) (w 0x6f44b383990a2e 0x40403d89d70236 0x28841b68c7e80f7 0x2fc20dec11b0202)) (q (w 0x6f44c0811b00f6 0x2a3a03dc10112ce 0x4044a541bd8e46 0x8b4180807a845b) (w 0x23b2116c1011302 0x6a40d8890d037a 0x90436c8d88837b 0xa0458f83b5178e)))) (q (q (q (w 0x1e7c33d86550d5a 0x145c0de8de884db 0x1d54503807b09f6 0x404116811b145e) (w 0x28843918db28527 0x3b94486842300f6 0x28bc116811b0eaa 0x135413642dd8202)) (q (w 0x28bc3aa8a0700f6 0x40416e8a130236 0x132425f800a84db 0x3024542852685bb) (w 0x29443c88a471486 0x145c14981bd0b42 0x1ec4de8a2109f6 0x28bc08d822d06e2))) (q (q (w 0x624080826d13ae 0x4063cb8a5080f7 0x1e420c4c1b10249 0x70c2ef41bd8efa) (w 0x9b626285de845b 0x374a149c4d90531 0x1a0449742998f32 0x1ec735811a85e7)) (q (w 0x250c31a894486db 0x46c3a9836c86df 0x18ec4a143b580f6 0x46a1f1c93b07af) (w 0x3092230c07b1c96 0x1366368871d1636 0x10de21b848707dd 0x1fba293c5b30bb9)))))) (q (q (q (q (q (w 0xe84092455f8da2 0x20dc2cb87990b43 0x196e0a485748b2f 0x90436f83dd184a) (w 0xfdc491862d0aaa 0x165c28e851f0b22 0x42c088887100da 0x3be4702840b01d6)) (q (w 0x13ec28b87050412 0x2bf408d870b09c2 0x104319846109aa 0xe84526410b80f6) (w 0x44607e80c7073a 0x46c085839d930a 0xd0c15b85028217 0x1e4c49c8ad51526))) (q (q (w 0x138407b8d350352 0x244470085a70b46 0x27144db896b0216 0x1043918a171452) (w 0xdb403d811b0eba 0xade2178a168217 0xdb64b0863512c5 0xada1d0caa11401)) (q (w 0x1d4c03d80410216 0x25aa085c07b0236 0x19ec49743dd8ea6 0x46c1cc83b51dfe) (w 0x257a205c10b08c2 0x2d9477f442f8eba 0xe644ed879f0536 0xed450f86390236)))) (q (q (q (w 0x104230810b0816 0x1ec08d875300f6 0x2c7c60a82408217 0x18d44e8440b8de6) (w 0x18e450645978c76 0x17322cbc597139e 0x135457e840b0536 0x1ec0208633136e)) (q (w 0x1d4c1da810b08c2 0x10415b807b0236 0x1ec08d875300f6 0x46c0f48ed08237) (w 0x1ce2085c4610216 0x295a08dc6d90d96 0x4921dacd3501ee 0x13a407885a394ae))) (q (q (w 0x169e51d812481e3 0x396c16c81e103a9 0x27a428289de8dbb 0x3642788ad08efb) (w 0xa0e08d82828f83 0x1432405c69d0d69 0xfac31189398056 0x2edc0f185dc92cb)) (q (w 0x28ee5038a7d121a 0xd7464f829f0765 0x295e26b8e4c94ab 0x4fc0c98ddf016d) (w 0x16e404c819c8327 0x17ac3218b0e94d7 0x37640288898950b 0xa5c39c48998c9e))))) (q (q (q (q (w 0x1c746148894852f 0x130c6454a8f8db6 0xa9457e8735173a 0x1c144048ef904be) (w 0x365254bc3090412 0x279a550c2090e0a 0x1b46a0845509de 0x7ac31149e787c2)) (q (w 0x16cc6494b0d8bd6 0x202a5f8caed161f 0x202e64f82b109b6 0x64e03f81c30325) (w 0x1f2a60ace7d0db9 0x2b2263fc33d068e 0x2b260f08a9b07a2 0x30a2645c48707e1))) (q (q (w 0x11521d3c681074e 0x13a44424d3589ae 0x36ce06c89be9b2b 0x2bac28e837d1b29) (w 0xba40018a4319e2 0x3a940cd4d9581fa 0x127e250849f051e 0x36fe37e864d1629)) (q (w 0x3926e3c0430a41 0x1aac352822f1c2a 0x375e32585df1d76 0x106a6eccea711b9) (w 0x3acc75d8dd71d8e 0x1b5a700c64b0bbe 0xefa36bcaf90d4e 0xfac1f2800f0022)))) (q (q (q (w 0x441e1851287cb 0xfae007800b1956 0x385e02d83ff1479 0x387638e84ef164d) (w 0x2bac6ca80430ce9 0x38b62cc80fd1486 0x3f45758dc71b29 0x1c11f4dc79486)) (q (w 0x1ad46f0849d07e2 0xa6c3f786810cf6 0x1bf449789f7040e 0x1a74531854f0c8e) (w 0x36aa11fc6e7193e 0xa5e373835d052e 0x1e5c719c1b71ba5 0x22f440587e91182))) (q (q (w 0x38f6174898d0626 0x38f41ae81cf0505 0x277c3be89c9193e 0x192c405428391c6) (w 0x202e030894f11a6 0x2cea71ec2b919c1 0xe3452a4b3b81fa 0x40c4d34e3f993e)) (q (w 0x1dbc63f41038ed2 0x121c250800e9c9b 0x1c7c34182349ca7 0x26d211ac7390e76) (w 0x1bbc1b54e5b87e2 0x39ae11a890c9cbb 0x39b637884ef0a15 0x3b7a73dc3470705))))))) (q (q (q (q (q (q (w 0x290470582f1068e 0x1e4c3c88ad5148e 0x39f607e82b9024a 0xed43c98ad514d1) (w 0x376c0924e8b9d46 0x3132749c3391d23 0x33c44dc4e9b8356 0x26e61bf81050356)) (q (w 0x3a965178599121a 0xae407e81b31a7d 0xce41ae88ed1d4f 0x12e404780ac9d67) (w 0x2ad43c3805d00ee 0x100c2738c7f19de 0x148428e837d03fa 0x290c6788aeb0f12))) (q (q (w 0x4943c88795148e 0x3a9c1a3833d01e2 0x7040e288ed119e 0x166451089bd0342) (w 0x8d407e81790572 0xb3c18b40778de2 0x3a947598076811f 0xb5203bca1b145e)) (q (w 0x1e4456a8a4314b6 0x3dc67d80ad8f26 0x12e6182894a8807 0x2602056c0ad0249) (w 0x1de03b87878972 0x1e261828ea71301 0xce41ae88ed1296 0x3bb42cc89b89d4b)))) (q (q (q (w 0x26e64a58a2f121a 0x2bac000837d1455 0x4943c88e2d19e2 0x1e240d98347067a) (w 0x3f430985991442 0x8d23c4c3051302 0x252a759c6f10382 0x26e475988ed0f12)) (q (w 0x1de51780771d4a 0x6943c4c0f70159 0x166c19c835d11e2 0x2e2a0d2c9110a2e) (w 0x3a6a4dcc6350c72 0x6944dc83051676 0x1d4450f894f1222 0x6963a881a49373))) (q (q (w 0xfdc39c86d1191d 0x3a8c3c88a430e7a 0x157a39ec64b0de2 0x327c39c811b040e) (w 0x1bc4325873d11e2 0x24444dc81a5129e 0x39f475741a58ea2 0xd742afc8f10366)) (q (w 0x1cf60bc8a290732 0xe6439e8eb30abd 0x6944a781791452 0x320203bc0770ea2) (w 0x1de03b81a598ca 0x4147058e210fd1 0x1cf619c87888abf 0xdfc0828b4b14bd))))) (q (q (q (q (w 0x2b619c80ac8f13 0x25aa220c4410d69 0x26e63a880771d1a 0x22243f58a4319cd) (w 0x6925a5c70d1126 0x198c22049b99372 0x1106289850f0ab2 0x2e2e467806113ad)) (q (w 0x69204ac0490129 0x1dc4dc89671e1e 0x144c0048ce480ef 0x1aca16fc2df059a) (w 0x235a4dcc68304aa 0x38c2894c659d4e 0x44005800f0786 0x3206378868707ca))) (q (q (w 0x1cd46a38ce50a15 0xff43c44c8f8de2 0x339e4a788f31276 0x388619c835d18c9) (w 0x1ce22afc37f0abd 0x157c46b40ad815a 0x345273ec94f11e6 0x207c64f8ce70cbe)) (q (w 0x1c7c38e8c69128a 0x39f414b87f30e72 0x145c2cd86f11c42 0x197c58a4ce79996) (w 0x9bc6778e2c9c43 0x291c5758cf11536 0x4943c9879115aa 0xd1c19e80fd01e2)))) (q (q (q (w 0x235c4a18c650366 0x145c4a78ab7128e 0x2ade17480030572 0x1bc455b81c11c7d) (w 0x24c423b8ce71996 0x1d544c94ab780ee 0x2652665ca1718cb 0x2adc59e4ce79c56)) (q (w 0x38b62d68952956f 0x276c15c80fd195d 0x1bc46d74e7d930a 0x14846b088369b5f) (w 0x1d926b0c3fd01fa 0x1b761a186dd0fae 0x1b4436a870f191d 0x203e40784328e1f))) (q (q (w 0x7dc0df80970169 0x15c030822f11a6 0x327c11c829b101e 0x172c2cd86dd11e2) (w 0x7e40fe81fb1ac2 0x276c73e863707fa 0x332c77386610a2e 0x3f44cf81bb1452)) (q (w 0x2adc1848311195a 0x2b205ac6f100ee 0xd0c75340ad8de2 0x3f40dd80ac8b97) (w 0xd0c3f087648dbb 0x345461247e18572 0x23c464f8e1d0536 0x1b742c8859b0fc2)))))) (q (q (q (q (q (w 0x388436886d51852 0x267c07e80b50a9e 0xc2465686610a2e 0x1dc55b83110de2) (w 0x20dc3a18ed8816b 0x18dc1fe86751a4e 0x1b7607e85990bce 0x33c454d837d19dd)) (q (w 0x1e4c3c88ad5148e 0x4940788347067a 0xae446e8b931d4e 0x3c607e89970b32) (w 0x7dc1028069045d 0x351c11c829b109a 0x1b540788c9f0f82 0x1b7453c898b0e26))) (q (q (w 0x42c66580b50eaa 0x32b477386610e16 0x2adc37883090622 0x397c68140b580ee) (w 0x1abc35b84d30942 0x28f403088d30562 0x3c607e81bb0cf6 0x27470e83e51009)) (q (w 0x16442cd85cb11e2 0x3c628b83fd01e2 0x166e1ef8e6f1c41 0x3c64cf80f113b5) (w 0xf922e5cb930249 0x1b7668188050e3a 0x20dc3cc85cb013a 0x262c07e83fd0cea)))) (q (q (q (w 0x19ec2cd80f10eaa 0xc446568661016a 0x1dc55b86f10612 0x7dc024822e813b) (w 0x8e414d82070782 0x327c4fb80dd01b2 0x1f8447880b5847e 0x1bc41848cad0cc2)) (q (w 0xf92078c99f0dfa 0x348c68d869b1a0a 0x3f4078423f8cf6 0x339c11f8309195a) (w 0x1dc55b8311013a 0x365456a8a9a81e3 0x172c70b87930f22 0x2d42cc82b91726))) (q (q (w 0x3c43aa898b1576 0x1bf46df823f1996 0x32b4330809d19ce 0x2adc37883090622) (w 0x2adc1888e2d00ee 0x3b54316409d80ee 0x3c61868be0816b 0x27403b894f0eaa)) (q (w 0x166c187809c8b37 0x370c672407780ee 0x1ce44da8d41075a 0x1bc436886d50e6a) (w 0x166e00880e2813b 0x7522e5c0771281 0x9940ef81d592aa 0x8d419c8be905b2))))) (q (q (q (q (w 0x3ab44798ac90392 0x19d631d8947126e 0x73c64f838914a9 0x1dec51c867511ae) (w 0x1c34449888b0f32 0x152c18b893b0c76 0x207a1c4c94b0de2 0x178c6ce85e9099e)) (q (w 0x20241b746759b86 0x23cc07b8c4d0c66 0x19d40d081c9075a 0x252c4a18389013a) (w 0x166a18bc3170de2 0x17a426783eb0016 0xeb46e185e31b3a 0x172a1c4c6f106ba))) (q (q (w 0x100a18bc931062e 0x12ac35944038b52 0x183c33885128b37 0x2fa46348d708c1f) (w 0xf94261867186a2 0x1b6436d871d0c1e 0x250439d873506b6 0x1dc37883170cf6)) (q (w 0x183e6ba8b2a862f 0x313218bc3170631 0xdfc5a5431981fa 0x20262d481050fc3) (w 0x24144628a751919 0x282a4aac1a3035e 0x2d2e4c88ab78ea6 0x359a3f0c5a90fc1)))) (q (q (q (w 0x18cc3f088f30392 0x3f4261869f0d6a 0x207c499840b18d2 0x2af438e871f06be) (w 0x23f40e482348fc3 0x2e4e007800b0022 0x370c5f0c1a11899 0x16a40d185a2991f)) (q (w 0xbfc3f0894e8b47 0xc5c1ab873b0d02 0x29f473543178b96 0xc5c4a547e18732) (w 0x2842dc819e862f 0x253c3a98934833f 0x24c05c4317862e 0x78c0e982a100ce))) (q (q (w 0x1bc42858c171852 0xc5c4a5406789aa 0x168e07b85a2862f 0x152c6e180671951) (w 0x326e5f48c9a80cf 0x111414383e10c35 0x144c2208559088e 0x25e21f0c2390a1e)) (q (w 0x80c1d089570572 0x29d4050828f040e 0x37ac34f8403120a 0x1cd447383390d02) (w 0x1b6c2778daf0e72 0xabc28b8a0b07c2 0x257c3788c9b0472 0xa4c46243e1940e)))))))) (q (q (q (q (q (q (w 0x18ec0d081af139a 0xa4e15c89571d22 0x18cc31d8d151399 0x1a0438e8c4d1bd6) (w 0xce439d873912aa 0x3f42af89050526 0xa4e64d8239055e 0xa4c220c30512f1)) (q (w 0xa4e4af8a0b13fe 0x81431987ef0741 0x1b4444089791012 0x36408d8305120a) (w 0xd747598daf01ba 0xf84505829311ce 0xc2c3788c9b140e 0x114a06ec077062e))) (q (q (w 0x3745a542058982 0x90206ec077140e 0x1c7c3e1877f082e 0xa4e32b867b0db2) (w 0xf86157841717d1 0x1b741498bc71696 0x281c06e867b0cae 0x1ce206ec31700ee)) (q (w 0x255a20bc6f11c8a 0x1fcc4788ead1cf6 0x382c20b871d184a 0xe6438688930fd6) (w 0x26da20bc2b91452 0x3aba222c2b70b9a 0x1bc464d8265082e 0x1cec38e8c4e882f)))) (q (q (q (w 0x105c4b58357157a 0x1bc464d82af088a 0x111e636862e882f 0x192c50b89db143e) (w 0x1a6474f86b50c66 0x105c24984c30d3e 0x1c8c3b088ad0ffa 0x994157839900ee)) (q (w 0x361a20bc6f11936 0x38a289c6f10e3a 0x2c0088b9306ba 0x1aca2acc6f107d6) (w 0x144c2ac8681099e 0xb7a289c2af1d3e 0xb3400680cd0fa6 0x1c7427787350dca))) (q (q (w 0x3f464742cd8de2 0x361439d42df8ab2 0x1c2416682df0d02 0x1dec289869d078a) (w 0x202415c870d1126 0x1bc464d823d0a2e 0x6bc6e942df85d2 0x8ac5ce8ea88a27)) (q (w 0x22dc26d8d91012e 0x370c46c89590a26 0x1e640e4838d14aa 0x1c34404889311ea) (w 0x1bc464d82af01fa 0x346216fc2df0457 0x2b240ea45598b1e 0x25ca0eac2d903be))))) (q (q (q (q (w 0x8d419c81d51b86 0x156475688f70f92 0x222c3cc877b1472 0xc4bf870d1126) (w 0x1bc464d82650732 0xc1416f895112f6 0x1ce41d2828e83ab 0x39438e841b009a)) (q (w 0x165c420869d040e 0x23aa11ac633055e 0x72434e89090abe 0x8d46e18d9f1d3e) (w 0x1bc428b863b0c6a 0x8d61578633173a 0x6840d785b31075 0xce42018e91120e))) (q (q (w 0x1c746d78ab311d2 0x42c11a882101fa 0x8d61578633173a 0xb7e5f185cd06d9) (w 0x8d46f286131355 0x1dc18281d505be 0x105c3788c9b055e 0xc5c185831701ba)) (q (w 0x23fc5bd890883ab 0xa3c28e80a10d7e 0xd9c3a2874303f2 0x290c42d8e0b05e2) (w 0x224c44480fd0fd6 0x8ac404870d0572 0x1ad432586331d3e 0x326c34f82af0986)))) (q (q (q (w 0x1f246b3422b8de2 0x22245218b5911ee 0x8ac4b9897d0e1a 0x18cc20b8077060a) (w 0x3a7c26186b50c96 0xabc3788c9b0d3e 0x37418b81d50616 0x8ae2d4878883ab)) (q (w 0x233c3ee87970a25 0x23b4147809705aa 0x1f8471f838d0672 0x7e41158a7d121a) (w 0x326c1cc8caf07fa 0x186a11ac2b901fa 0x39420d8e15000e 0x8d450d864b040e))) (q (q (w 0x8e450982af0a2e 0xb7e4eb89671936 0x16442678a7d0bbd 0xff469388950456) (w 0x286c38482cd0bce 0xb7c347869d078a 0x8f4509839913ae 0x326c182898101fa)) (q (w 0x28bc4b385170de2 0x28ec2af88ec859b 0xe64166854b1b3e 0x28bc182898112ce) (w 0xb7c35285de859b 0x29f44868dc303c6 0x36bc39a88ed0abe 0x18cc5ce88950e3a)))))) (q (q (q (w 0xabc1cc8a2f059a 0x259c37883051302 0x192c11a8a1a859b 0x3a7c35a89d7145e) (w 0x260416684c30d3e 0x284c157830512ce 0x75418586f11936 0x75606e831700ee)) (q (w 0x1bc428a868107d5 0x133c2ec42358bd2 0xb7e1d38c24859b 0x287a1f5c0611bc5) (w 0x23c4290880b07fa 0x3ab407b84179bc6 0x1e642c885b31222 0x1c344448a431126))) (q (q (w 0x24441f588d28ab3 0xca41b2813f148a 0x1ce434185590aea 0x1bc438e84ef0e6a) (w 0x1c344498799133e 0x1a3c3178a1e87d7 0x1dfc5ce86b30c96 0x1a0426787350e3e)) (w 0x222442d83eb184a 0x285c4ed89b70e1a 0x3eb8de2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,1805979735667294212),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,810728206269186100),(15,7969952820925856006277),(31,13208337187768711176199),(32,66527433515093),(35,75264155684704446714396840),(37,113260906021007),(42,8523364128893101547655),(49,6235476935654773530689),(51,2821381865110967453051932866953763760869793912),(56,109962438246537),(57,116560313417877),(59,139102515896407),(61,139096274690133),(64,76471494859125663271723153),(65,62871706577752443885592712),(71,136351657033781),(74,4422080338314966267830386014953607),(78,76473671809142132414521537),(82,557140121105045931358617329814),(84,1130507972356915350),(86,626473225600864695019930648598),(87,1121523314164293729),(88,9076811516241478590614),(90,6288156113757567189851815341867030),(93,7674633752569565028492),(99,391859900852396085),(106,117661972979867),(110,1139547060200710231),(114,1071984270166769830),(115,232751467765222564116929134614),(116,118761551470739),(120,16711589952),(128,235851083079712),(129,8052963392049551181626759591378948),(132,212945636025492529259076435972),(133,16979255381),(136,391859901187940405),(141,16980402364),(142,117659959279767),(144,12544168821175697858569),(155,389329884951174371177438964367626783047694),(157,1013428127148531847),(160,1126021967331434643),(167,1387177408398270493),(170,609133602681357536394053042308),(181,7563957791726800871560),(196,153935990202390),(201,557121078272726585324201902213),(202,574473094970082798742581878982),(207,68009715161149553970987158),(210,16644571233),(214,8560050449808729636913),(218,9335174021313602404500),(222,1265541735216627734),(234,9335169519363242336343),(235,218259904036963),(236,1139534415213011092),(237,162184811020387),(241,9150598493085333971064),(242,1315106069726666756),(250,139102516584605),(255,1324087980348203017),(256,1324114368627269638),(258,8560262141533687955592),(261,8560329705974398263431),(277,4685864846376405737503),(278,1013431975908991133),(282,76472970778817538182152340),(283,1806001728584532012),(287,9335174024613211054177),(288,12483674284),(291,484582695638971730457588180224453869322289),(293,1076486768806142126),(297,1071984268623061157),(299,1067459227310989472),(308,108210298305266000844955695),(310,1013431975841890449),(312,1396146124410445839),(314,93096623225803162780139573),(315,13208337187768711503919),(317,128452426897000134244352014),(321,1551069588700991796738435064862417226729991643370289856534),(324,549707643026093256057979797638),(328,136903627808916),(329,1139548709803647145),(330,180759194819677270513513791497),(331,9335174024610794676321),(332,1950098772973502481),(334,106115355779217),(339,1787965339640979460),(346,9076897086833086128283),(347,1035953267077488745),(349,1139536612759666865),(352,3800421139085892550678),(354,7748447747163028619411),(358,123709958062285),(360,227799103071384261606997467148),(365,170976205783048),(366,1013429776953188485),(367,626471412397152222247304896638),(377,1139537713076445341),(378,70126147119328882568274118),(379,131407076245678),(395,1139547059462144087),(396,544992735355396128),(400,1324114369768120326),(402,1270082716897075218),(403,7084410015749225414812),(406,3481929),(410,9187518998432538239112),(411,41543324348218522390642658449754120375),(422,307041168638452088749129244700),(423,106115557081245),(425,1076487319165960318),(431,16980025517),(436,25668804577164849336532896077216657900221388554262),(437,1099008066954502308),(438,8486529193585601749044),(439,1035953269896061033),(449,311992928795602618697247981598),(450,106115691372716),(452,626466576952128180761667281076),(455,105015642783903),(456,105561573007481),(457,136904298799264),(462,6715182344217786064949),(464,8486529217774857560160),(467,9335151498367663186121),(474,423386199232094239),(475,307041169819187842248950194204),(478,1121518367436087446),(479,108311694327940),(480,109411205955716),(481,116008275722372),(482,15436906723),(491,1026913082138239049),(494,98964167204916),(496,76473265998777012165517481),(497,1026930677478531177),(498,1031444175731146949),(501,2821354642521613768071033251269739709782237271),(502,1026937276964864197),(503,954875284611965060),(504,1026932878649892996),(505,1026937276696404100),(506,1026937276964839556),(513,4685864840878713200669),(515,12027736546106405347334),(517,139100369043628),(523,31242719946682145505558893383419973580570568654870),(525,963883583378350214),(526,1035941177416278150),(527,1035945575462789254),(528,1035945575865442438),(535,1008905280698196020),(539,954878033323925636),(541,1396146124611698710),(543,116554742792257),(544,1008912430745255990),(546,564568666485528865042819129449),(547,36574064795469741510287433),(548,8302007725051912388767),(555,1139534415481462938),(557,11364509455475548790788),(559,626467785877943291241995747504),(560,139099495915605),(561,15053020595190753755202),(563,112709740839044),(565,113809252466820),(567,120406322233476),(568,125908511531209),(570,15385052987366054699085),(571,1139547610291798184),(572,1603340298196131908),(574,76473265998790206305050800),(587,13208337187768711651407),(591,34730280319139297086324911542025560206),(604,136352395354232),(606,9335151509362980856004),(620,76473819396606069923455102),(629,14757800630218742456338),(636,981902380739747986),(639,1121531563521908952),(642,1139547610426384585),(646,118761551593620),(648,9187451443338951557268),(649,1261048029784490001),(650,1139540462594072724),(658,12618969110134265028615),(659,1013430327178428575),(666,999917878962077846),(669,1013428127551529110),(682,614088385079247602024996962440),(686,869291495843684413),(687,4685864838129934131229),(692,8523368657784919367830),(697,1062977069368484009),(701,119688268305299409180672066),(711,9334903781686459678748),(713,1076486769879949486),(714,119688342092277903713206338),(715,1035953272043544681),(717,1062972121566273712),(720,153935990464534),(721,572004986935042077),(723,423386198426517526),(726,98962556592180),(735,9334921792243591536797),(739,1062977070509138065),(740,37783433354946641343717405),(741,1139533865322610775),(742,8523409182482702393513),(756,1139531116745236680),(758,1135037413527748780),(760,8191210140077751648279),(761,262470492295739760873408970758),(766,1098997070629601427),(768,609136020754362200886062203080),(773,1062977070777794724),(775,4464580474287509905446),(776,30225580658762184805892100),(778,1044962121036144816),(782,886453928013460644046087569431),(784,1540340484101824594),(785,8560320698775009263749),(789,123314344747336099095494722),(791,13208364209366677250121),(813,9224371956382669693087),(819,153936527097873),(820,314470321470415540720478142508),(823,74357498236005666696560809),(824,9335115465172194959549),(825,8560262142083443769477),(826,9335065929974742843552),(828,1639378441399271468),(838,131407076188334),(843,1648378493358686254),(844,1648386740299874350),(849,136904768676053),(860,3800484190580992712726),(866,1909593318791725106),(875,9335124485015967522982),(878,1139536614101991593),(893,9076798002144061571207),(903,9335174033409236967624),(904,262474421489161483201370275844),(909,1139529467276435661),(914,139103590293673),(925,16980476092),(926,6973292646059496177695),(931,4685864854622742921247),(945,1751936540138848260),(946,153938137980950),(947,1769950938648330244),(948,1787965337157812228),(949,9335174023512558469308),(950,15384953880132746133523),(951,1823994134176776196),(952,1842008532686258180),(953,13134568226422340083780),(954,229254349103172),(955,3837283095438514454536),(956,138555176788092),(957,3547445),(958,76473081441260979087999060),(959,12483698857),(960,8302007725043858710583),(963,136352394838070),(965,1751958533056086060),(966,9187491964187369340992),(967,153935319138323),(971,3514649),(972,3547417),(975,1139536614907257008),(977,3416349),(979,3514653),(980,3547421),(982,3514655),(983,3547423),(984,4685864854622742945823),(986,3219749),(988,3186983),(990,3252519),(992,1139529467276009619),(993,9335097462319832473769),(994,14499618272979467206722),(995,1783483730447679532),(996,7121262956101197283358),(997,1819512527466643500),(998,1139538263033880752),(999,14942340130748496445506),(1000,1842020080779714564),(1001,9335065928324669931654),(1003,2531609),(1004,3449141),(1007,238047958835236),(1010,3449143),(1013,3547447),(1014,4501446951832616607794),(1015,9076843046387410395302),(1016,7969952822025367494789),(1017,139101979811997),(1021,1013428677374501023),(1023,30225949719762040749342724),(1024,626461740326408911024217202788),(1025,8302039249149591019646),(1026,139103590449321),(1027,3318087),(1028,4686017987457581506591),(1031,31435023117833409923301384),(1032,3514697),(1033,1878068121400131634),(1034,1945622115810689074),(1035,14610298737421724516418),(1036,1927607717301207090),(1037,1387247788820561973),(1038,1031448024021803144),(1039,119860593524904),(1040,1026940575633997924),(1042,1387144423049437213),(1043,3449173),(1045,1139538264443338916),(1047,1031443076219117701),(1049,153936527015943),(1050,3514711),(1052,869299194304995488),(1054,11275280481),(1055,864790093025452084),(1056,981897982156275784),(1059,3514721),(1060,954843394345042004),(1062,864771401797632064),(1063,1134987379439861884),(1065,1396146124410372127),(1066,3481957),(1069,3383655),(1071,3137895),(1072,3481959),(1080,80273342496894),(1083,963850593599782998),(1085,819735405523927094),(1086,1860053722890649650),(1087,1035947774888738918),(1088,1008886589873487968),(1089,1134992872366907445),(1090,30830043577577798159613956),(1091,7424248318090267605799171332358214),(1094,8302007728900270194847),(1098,1117012568181407864),(1099,8560329705973257527462),(1100,616563963369094323335022846103),(1101,35737819324447),(1102,1117020816195649608),(1103,8560320698774204096645),(1105,3383679),(1106,1139541563179573456),(1108,128108607766600),(1112,139104597410011),(1118,11437553318590417379350),(1126,881501563393400308432514744324),(1130,869283245211238428),(1133,153936527368209),(1135,15385134050509878386741),(1149,1400649722829725704),(1150,711649014467035166),(1161,1062977070844739758),(1162,13208413752811003355174),(1163,136903627808937),(1164,9187550532977523703905),(1165,14316060564863114977284),(1166,1031448024021876937),(1167,9187491976835109216406),(1168,972894631594729605),(1169,1108012515215138985),(1170,544994935452770340),(1171,981897982156251301),(1172,75264118746180302954217619),(1173,123709488226505),(1174,4464580486932766097461),(1175,1139540463600345245),(1180,972894630655074437),(1188,15385039467770274086965),(1195,544992733543440434),(1202,8560320698775210991749),(1207,9076798003793396162710),(1208,123709554925713),(1220,8302007721203017785480),(1228,8301994210404135673992),(1232,70126147096801536703266948),(1233,1116998269227999352),(1235,983027757818548728225922727940),(1236,7932955736241568268438),(1239,1026930674659663941),(1240,1139538264443093156),(1241,100059920719903),(1242,1139529467276443844),(1243,1026930674659958889),(1244,1139541561568633005),(1245,1008928925903593630),(1247,1116972980930379896),(1249,8412616104406569263134),(1251,8412616117600708796470),(1258,8302003224201131188381),(1267,41211017351747871343324049517692625016),(1275,76473634987714876359909533),(1282,99135754568056224639754248),(1288,1008905281101307956),(1292,1135012667737448512),(1297,1139541010806202527),(1299,1035941177416278183),(1301,32040297616812779986280454),(1305,12618036868861838114889),(1306,1540282755446382614),(1307,69823140833611887920095368),(1308,3416421),(1310,3468379737510031573000),(1311,108313439240333),(1312,169328817659957),(1313,3383639),(1314,123709957578897),(1315,3383607),(1316,9003056068993060544676),(1317,1265545583842967574),(1318,279253417023766550),(1319,131401304367238),(1320,153937466810400),(1321,8412670170691841892436),(1323,1013428676904345745),(1324,1121495274603675700),(1325,1540282755446104086),(1326,1396149973036736534),(1327,11437373172956055117855),(1328,1531292599292977237),(1329,136905574113496),(1330,9150553421901131186296),(1331,1387144422915194909),(1332,1387154319325175837),(1333,68009715161141307633746065),(1334,1067469668241670228),(1335,134702322122872),(1336,139104798802156),(1337,9297884160865784561694),(1338,106115691282591),(1339,13208364209916567396422),(1340,8006751685094735937600),(1341,3800443658184346378295),(1342,9150310206077084893214),(1343,2531613),(1344,11400380605617169367072),(1345,123709958062281),(1346,1040457422299799716),(1347,7674633752569565028488),(1348,1139547611433074904),(1349,1121531562716569813),(1350,1121530463137759433),(1351,626473529124141192270933729400),(1352,2548021),(1353,3416405),(1354,3800421137435417001991),(1355,42041784849115257484524618619223720056),(1356,227806659927749087301925576716),(1357,1387164214124494853),(1358,9002984002601856114889),(1359,75564874335441879278280851),(1360,574474002033391393988452622470),(1361,12986944727088527310875),(1362,106115355779241),(1363,972894631259349140),(1364,123709555286176),(1365,169328482099236),(1366,136905640345652),(1367,16980418748),(1368,139104663568468),(1370,262470492037476332793191841836),(1371,123153423269953),(1372,139104999874748),(1373,864791189852258327),(1374,139104999710901),(1375,1013428677307343007),(1376,703226416096657554195989348364),(1377,9076901584935490994326),(1378,138546787590209),(1379,1098997070764351636),(1380,107605761608481293115760645),(1381,1103503969194827933),(1382,139104999612573),(1383,1139544858761240750),(1384,1139529467276443796),(1385,74357461301979076927676551),(1386,3416373),(1387,16980222140),(1388,1040437078246555702),(1389,2793781),(1390,3136315825087020679204),(1391,9334921800490532847776),(1392,31435797993682746101760036),(1393,1071983718196240553),(1394,3514709),(1395,16980082797),(1396,586853704731496090487578239174),(1397,15237433991081509568534),(1398,981901280825409620),(1399,11400358071124277542924),(1400,186922681532467),(1401,67103463383179566070808718),(1402,100067639189659),(1403,1071984268623323333),(1404,16980476083),(1405,8523395679932774531204),(1406,1139538263033618601),(1407,139104798802108),(1408,279253417023799318),(1409,85838345315539250143535116),(1410,12545173125541533229092),(1411,153936527097861),(1412,3121461),(1413,11437553318590417354790),(1414,8560329707623531487365),(1415,74961702837346158496710815),(1416,74357940935341590908985522),(1417,169330361204789),(1418,9187586568371679437001),(1419,1121530463204991192),(1420,3137847),(1421,1108012517094449353),(1422,16912425025),(1423,139100905971886),(1424,1387141674270367780),(1425,9261364533069014925476),(1426,11275083841),(1427,9224371956382669463709),(1428,123708951290016),(1429,1396149973036736550),(1430,139100905914525),(1431,75566866777478066511241399),(1432,170978085085234),(1433,571987392802848799),(1434,954875284611965093),(1435,76473634987712128990462130),(1436,1531277205324840989),(1437,100066162040855),(1438,12886278241),(1439,8412616123095850721344),(1440,9003056068993060806852),(1441,5132053812775654698786604252184745),(1442,138555176222784),(1443,591805464962424588981524570308),(1444,1139538264443338925),(1445,123158188204128),(1446,9298230997419579539660),(1447,130857454641328),(1448,28412966863738020437475350),(1449,116561118240852),(1450,113260906135695),(1451,8523404687681584226503),(1452,12618144960200697258015),(1453,124825649627337670324174870),(1454,12885925985),(1455,66527433064456),(1456,1531292598621872157),(1457,27917549576),(1458,139103590269085),(1459,136902083084340),(1460,9298230997419579277484),(1461,11275313249),(1462,7261716711681375559422779744510025),(1463,74357940935341591244529842),(1464,8412616116498780954676),(1465,8412616117598292582454),(1466,981897982156111924),(1467,62871263824369476659413128),(1468,1026930671908069381),(1469,108202919607636519910301769),(1470,139102919237789),(1471,1531292598487629853),(1472,267426484283635819374929559620),(1473,572010482681421855),(1474,18791604256),(1475,92368641007625),(1476,1135026966690889852),(1477,1117002668415320073),(1478,105565935476894),(1479,136904701681880),(1480,2810165),(1482,391859901523484704),(1483,26297162157928486757777430),(1484,1121523316177813670),(1485,414377900465455126),(1486,1139538264174731440),(1487,1139540463466348708),(1488,15348159487672958091272),(1489,74357239914028594649227462),(1490,9076811514592278274246),(1491,972895730301067411),(1492,74357239909522245437104278),(1493,423388948346871830),(1494,102767107283366575700852800),(1495,267426484283635815526437519368),(1496,123709958062287),(1497,8560302678878136598664),(1498,8781695141208258961583),(1499,1013428677173125280),(1500,2924825),(1501,1013428677844263072),(1502,123709555318944),(1503,1013430327178879136),(1504,126037158072189611890327607),(1505,9076843046387409543207),(1506,619027450555899340452879655069),(1507,139105000005820),(1508,1135023662853726292),(1509,9076843046387410083975),(1510,589329584920792349826102902918),(1511,73753035317191151377784965),(1512,1071982620496699568),(1513,1067447680156934276),(1514,8302021240249378193558),(1515,1040457422433992870),(1516,100063947726902),(1517,1071984269764190384),(1518,13208364209916567396390),(1519,74357940935336641697374386),(1520,88518807060502),(1521,8412616116501197168692),(1522,1040449725718405270),(1523,9003056068993060806857),(1524,139101174472878),(1525,9076870068535266418886),(1526,9298185943824139755625),(1527,9298185943824139460677),(1528,5030594719408646382986220784574548),(1529,13134969048988400787554),(1530,3210026235790281318431),(1531,32039670540121858879045636),(1532,136354475253880),(1533,154487558414404),(1534,414377899525931016),(1535,436895897662758920),(1536,1878047778421571637),(1537,9261373529272213880982),(1538,1139531116677685405),(1539,1139536613296578748),(1540,170428463505427),(1541,1531274456545402885),(1542,869299739899117598),(1543,153933775626259),(1544,103374594950228149008785430),(1545,3394583749619435700255),(1546,8194856082979735404887902930714630),(1547,108313439338637),(1548,1261038134381240328),(1549,2576128490155799620174094440783916),(1550,76473561164710336339083428),(1551,9150589481488032718968),(1552,981897982156210240),(1553,62870636594536924620849285),(1554,119860593524862),(1555,1396149973036711967),(1556,9335025395928628043977),(1557,37480722203628425615786021),(1558,58337607564905673344139280),(1559,1040453574143418569),(1560,129757942767783),(1561,20737630312),(1562,3088741),(1563,139101979844796),(1564,841831266974935055394060419076),(1565,126451958202433),(1566,28723585128),(1567,18858582120),(1568,544992731664138248),(1569,13134568226422474448964),(1570,37480722217145821701881900),(1571,76473118285205137123434641),(1572,1540287703248609299),(1573,107598235323386772811522116),(1574,66527433064470),(1576,8781695141208057897161),(1577,1098996520874180756),(1578,8560194582591139094664),(1579,139105000128621),(1580,108312969494662),(1581,12101532540045925842961),(1582,74357461157846294518423702),(1583,125359358943332),(1584,31435797993673398306619428),(1585,20736901142),(1586,1026926276680384609),(1587,116556353511508),(1588,12953534641),(1589,4990022472863264925714901640593543),(1591,1040449725315408017),(1592,8043748802220925706372),(1593,139103590424733),(1594,1044962122311065775),(1595,981902380337037398),(1596,117655865139286),(1597,4219251282054889266484086431613062),(1598,7969961829224622252167),(1599,14905446626656480772125),(1600,626469297182805273467113865372),(1601,614083549412826601206813065336),(1602,139104597270716),(1603,16980082861),(1604,2287643984012358369288),(1605,1026935627428962436),(1606,869299194304913553),(1608,70126220906306276918108296),(1609,9150598492536249680032),(1610,14094388902452215398462),(1611,1008892084880941089),(1612,1135043454063018081),(1613,139104597057710),(1614,109957672927297),(1615,139104596902045),(1616,1139514621720789020),(1617,153937466810376),(1618,100062068219958),(1619,105561505669184),(1620,123709958037705),(1621,8412697195593711812805),(1622,105565330874422),(1624,626471413061307075289234636968),(1625,9076820523440733208726),(1626,1121530462063993028),(1627,1139528917520589001),(1628,139101979713693),(1629,8228216242957416915008),(1630,1135023662853529684),(1631,9076798001593969074199),(1632,70126220933327874010955926),(1633,959376134184804486),(1634,70125667467949770584162437),(1635,574473094970082794893887996036),(1636,609136625549358428175966994566),(1638,1062977069368336553),(1639,73752444949314404689027219),(1640,65289669010057028514799751),(1641,8191327264457543311495),(1642,959366236768223379),(1643,1013429776953188487),(1644,117654254436417),(1645,76473782561659220706082997),(1646,1013430327178428571),(1647,963857187447693335),(1648,1396151622304153631),(1649,1396161518579933215),(1650,1067478469435760772),(1652,12101960372664677203976),(1653,11437445232199360462895),(1654,11437445226701466550279),(1655,421967749342159459622661963987299036446724),(1656,1860038328989499447),(1657,1071986468787191953),(1658,1531279404817883141),(1659,981886983952621719),(1660,8302034751047723458720),(1661,153933708501014),(1662,557139212270719285252192338054),(1663,1035950524204638342),(1664,4706083596715148973401333604860080),(1665,16980590821),(1666,16980418779),(1667,99135754586077220420763656),(1668,1044961021591658672),(1669,105561505865792),(1670,4990042280206309504225034221305990),(1671,1540282755446358035),(1672,1035937876733272169),(1673,9003056068993060610221),(1674,1044948926493753519),(1675,1013430327178821791),(1677,1121526065091354820),(1678,9076770979996407218326),(1679,1531279404817883209),(1680,12618036868861838041110),(1682,1040455223679312073),(1683,272378244514564324466885181462),(1684,139105000005837),(1685,1139534415213011077),(1686,1121520017173192864),(1687,1099002018566676628),(1688,1062977070509400240),(1689,1013428677844263113),(1690,70125999545369695016329352),(1691,1013431976379097248),(1692,186923352809557),(1693,1540278906820018231),(1694,3088695),(1695,270245118056071190),(1696,1098997070630109317),(1697,126035202730823648683679797),(1698,1396149973036736543),(1699,1121515068766961797),(1700,1387177408264028189),(1701,31133566520765789206003734),(1702,9187586568371478134985),(1703,28789964808),(1704,414377899525931030),(1705,436895897662758934),(1706,1121531562515243209),(1707,1121518367436087431),(1708,8560262141533687939208),(1709,1396185707164639263),(1710,1531277205324726301),(1711,1121530463204942039),(1713,12618036865013211799574),(1714,107598235323386772274618404),(1715,123708950970527),(1716,187470759501874),(1717,604183655802242451499356684420),(1718,8302034751047723122833),(1719,16912425057),(1721,586846752337617685906125824068),(1722,20871848040),(1723,123709554950289),(1724,138555109081185),(1725,972894630990553221),(1726,123709958054089),(1727,16979435581),(1728,67103352950442793689596052),(1729,1387177409069375541),(1731,11364333897566136999986),(1732,9335097462319832539309),(1733,604184865318429938479321612437),(1734,153933574184968),(1735,188022595969055),(1736,123709957603473),(1737,1013431975909269661),(1739,68009715161149554038136982),(1740,123153691910240),(1741,1013428677843878047),(1742,123709555335328),(1743,1013427027637182621),(1744,16980475965),(1745,4464580495730872451108),(1746,8523368657784919343254),(1747,23958855784),(1748,123709957972128),(1749,139104060186781),(1750,1139547610493419735),(1751,1139548158973976733),(1752,1139534415213011140),(1753,74961259836229473207877752),(1754,1013431976445862045),(1755,9076770979996205965462),(1756,75264118773201901591314632),(1757,999917878961578119),(1758,1121523315305422983),(1760,1013427028107010208),(1761,123709353959584),(1762,73753182904656193364926645),(1763,124826276807624029391740932),(1764,238056951439413),(1765,1139548161054449861),(1766,76473671881201374646018180),(1767,1139541011276013700),(1768,8523409190731656716435),(1769,1261048029985816593),(1770,262474119257666047147497807878),(1771,39383065168886697228160227992690524320),(1772,8301899612812734611484),(1773,154485410684981),(1774,169328817692725),(1775,1013429776952729733),(1776,124808865546388),(1777,1261055728781877256),(1779,1071983720276615337),(1780,423386199433338912),(1781,1008926177124515936),(1782,74357498236005666696560806),(1783,262470492037476332790507159556),(1784,7121298999746992775313),(1785,999917878961954963),(1786,9335097462318624678057),(1787,74357498236005666696650924),(1788,571987392802840605),(1789,86871887847441),(1790,71939646596761015184359593),(1791,549710667369995835210221011076),(1792,2642952764820475761153209130616583843963256992),(1793,864795044384989340),(1794,76473819464163364680687788),(1795,56831393532348856878730955387725955094),(1796,959382182505652357),(1797,1396163717401862197),(1798,1540300897388216351),(1799,93997893635188841955999766),(1800,544992735355478047),(1801,9076870068535266394151),(1804,153935319138335),(1805,136902083084342),(1806,9335052420825128099997),(1807,123153691705409),(1808,1121531563521777865),(1809,169876627103766),(1810,1012738319093439253098075930628),(1811,1013428677374386321),(1812,1860038328989442086),(1813,126450683093057),(1815,604186074354943536044875022504),(1816,896324638145159302),(1817,1261048032200409105),(1818,1531279404348096585),(1819,1531279404482338889),(1820,119687567270473414545522717),(1821,1697904892972613687),(1822,1396151622304178207),(1824,846764701413228677),(1825,1035941177416278159),(1827,123709957996577),(1828,8560302678878136615108),(1829,11275280449),(1830,2150098844510337046311130433110020),(1831,98964167467060),(1832,8302034737850428686352),(1833,1076480171736342663),(1834,1099004218327802025),(1835,9334921800490532733085),(1836,8523409190730717511876),(1837,626466576620073274987484086404),(1838,1139540463600836772),(1840,74357498236005667501957255),(1841,227056332455986),(1842,138551351042169),(1843,1139547061609234532),(1844,1135006070667681844),(1846,1139531116745236676),(1848,1099008066954502340),(1849,270245117116547094),(1850,391846156621488160),(1851,4949482416688578056022604863799428),(1852,123709957595281),(1855,9298172442926567202940),(1856,1013429776953188478),(1857,138546921807969),(1858,864790645599371318),(1859,127557308907631),(1860,562197982728274243631913617663846764658710),(1861,3468379734762661863453),(1863,139104127238318),(1864,270246217769025558),(1865,851210569699819542),(1866,12617964804669790674951),(1867,13134550211474074664996),(1868,1062973220607885481),(1869,544992736026288150),(1870,1040457421158785193),(1871,1071980419862626473),(1872,7416428880081804624008),(1877,544992731597086742),(1878,544992735355199517),(1880,12953042998),(1881,9335011874133152882845),(1882,100616656371776),(1884,981897982156128310),(1885,123709957988512),(1886,702630817612669013),(1889,69218825511269061470003365),(1890,138546787393601),(1892,76473819464163364680597673),(1893,9334903780586948034588),(1894,626472622282243054507744632952),(1895,1116992224732577846),(1896,139103590228132),(1899,15975344274331910160431),(1901,12544240888116390019109),(1902,900825487114215496),(1903,311992928795602618697113722910),(1904,1135043454063018049),(1905,1116958684795887703),(1908,4612068869477771747350),(1909,169337474703413),(1911,1062977069167222960),(1913,1135044006637436982),(1914,9150598488138068525151),(1920,238048294395957),(1922,391848905400557597),(1923,7121289985950399856799),(1925,20736819208),(1926,1013416030306050078),(1928,76473708581015495828766820),(1929,8302016732800721944648)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2712254 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x345c39c873d1221 0x25ac16f86f10e3a 0x370c65481a10b22 0x1bc41f5854b09aa) (w 0x2406d8d6a85bf 0xc044c243eb829a 0x23c40d889b70632 0x24422acc1f5133e)) (q (w 0x267c2228d171c22 0x13543318b9d184a 0x102c14d85590a96 0x224a16fc2df06be) (w 0x248a222c70d1e02 0xfdc64f85598e0a 0x186e29088dd132a 0x23e407b840316b2))) (q (q (w 0x1ce419c85910b66 0x2d644ca47098e3a 0x4fc0b48e0111f2 0xca412083650406) (w 0x11144b687090aea 0x1cd439c86830672 0x1bc428b871d09de 0x254c38688891486)) (q (w 0x11164c9898b0c76 0x192c347862f1329 0x1c7c3bf8b9d0d66 0x308434084cf0e6a) (w 0x1c34444885b088a 0x264c378898b0c76 0x1ce439e88f8888b 0x1c26378871d1a2e)))) (q (q (q (w 0x164438483a71841 0x13546e18ca90342 0x1bc44a984450a96 0x18ec4048e84888b) (w 0x3942384c9931316 0x3a1239ec1a1035e 0x23e42d9873d0632 0x18ec0fa88dd0e12)) (q (w 0x265218cc9931316 0x1acc325868f088e 0x308434084cf173a 0x264c4c5863b0632) (w 0x11141af840b0536 0x1c742778cda8633 0x152c3318b9d1842 0xd7c205829b0632))) (q (q (w 0x1bc416f8753088a 0x3dc745841685bf 0xc662c885b91222 0x23c40308a4511a5) (w 0x224c3cc8ead1bc6 0x236c46944178e1a 0x3aec20b8911038e 0x22243cc8a430632)) (q (w 0x26dc4b5870d1126 0xc66378899f13b6 0x2562588095083d 0x1f447128565134d) (w 0x21cc43c88750f8a 0x29dc1e883cb0d32 0x290c42d85f71892 0x1c3444588891472))))) (q (q (q (q (w 0x276c50f85e707fa 0x192c50b8a29138a 0x1acc35a86770c66 0x102c132829b0d3e) (w 0x105e1af84c30926 0xc62222c41f0961 0x2cb40e94319882e 0xa6c1588acf082f)) (q (w 0x32a455f84ab1d3e 0xc64223c54b1b86 0x350472d43198de2 0x2b8c4ca45658de2) (w 0x23e44048b5912da 0x290c2dc84ab094a 0x25b234cc70d1112 0x2d6475680f70c36))) (q (q (w 0x222452185a91012 0x199c45d461b8e1a 0x68430d88f9038e 0x224c3cc86991d76) (w 0x18ec18c86f10e1a 0x37ba30dc9931316 0xf2c01e8133025e 0x17dc0c3818307a2)) (q (w 0x349c3d78a390e86 0x68c41b88311a96 0x179c2d48b5901ee 0x1d4c30d403d87fa) (w 0xb7c22382df0632 0x1c74056412f8de2 0x24342e181a901ee 0x2602056c5910a2e)))) (q (q (q (w 0x349c07580fd0152 0x179c1fe828b050e 0x18cc3258a1b05ee 0x1dfc35986b70d1e) (w 0x1a0426787350e3e 0x1bc42c880ad03c6 0x2602056c9d71426 0xff46788a1b0ab2)) (q (w 0x378c51e879107ee 0x327c52288cf00c2 0xdd407b8e8b11da 0xd920c1c1a90b52) (w 0x1cd439c83290d06 0x1bc438e84ef0aea 0x26e432582f685bf 0x380c38f824115fa))) (q (q (w 0x1a04267873b0e6a 0xb7e37882df112a 0x38740e18da91129 0x2b40c1890d05be) (w 0x275c4cd86f112ce 0x1a4401e40ad945e 0x286c2f383fd1a4e 0x28844de86330c96)) (q (w 0x349a16fc0f711da 0x179c31b831987fa 0x1ad4347869d1436 0x1cd42e9867705be) (w 0x170c07b871d0bd2 0x275c50986f1121a 0xa6c0fa8517145e 0x4bc056835f0816)))))) (q (q (q (q (q (w 0x164418b80dd03aa 0x349c07e8ece85bf 0x1a3c50d85e707fa 0x2e7435986330c96) (w 0xb7c0f18681099e 0xa6c4eb8a130b22 0x4bc056835f0816 0xb7e18b80dd03aa)) (q (w 0x1c7427783eb0ae9 0xc621e5c6f1112a 0x192c3478a1b0bce 0x133c5ce86b30c66) (w 0x16a407b83cb0d02 0x7d44eb8a13121a 0xd7c205829b047a 0x260407e880e8633))) (q (q (w 0x136c467830100c2 0xdc464443cb8966 0x7e4101898101fa 0x63c467828f00c2) (w 0x286a1e8c1c7031a 0xfae1fb83fd1bfa 0x7e450d82e11bad 0xdc41e58c890c6e)) (q (w 0x1844c083eb01fa 0x364435388cf0602 0x275c28b83d10bbe 0xd7c205829b047a) (w 0x3f414c88648797 0x179c31b8b7b119e 0xc0450d81c71302 0x1a3c352869d0bbe)))) (q (q (q (w 0x15d439a87390796 0x275c378871d09de 0x23b40d8835f0816 0x3824042429983ea) (w 0x204421883c70922 0xff45bd806110c6 0x71c50d88cf0bce 0x18cc32586db0d1e)) (q (w 0x2e7439a86b30bbe 0xa6444a8681099e 0x102c14d82df0632 0x28bc05681f506be) (w 0x266c50986f113ae 0x75418b80dd025e 0xac40378c7a810b 0x380c07181d3001a))) (q (q (w 0x26fa056c16d09aa 0x2b420580db00ce 0x13bc287816d0116 0x1cd4340889503c6) (w 0x32a454789e715fa 0x13546e18ecd0cc6 0x4bc37880850a96 0x19e18b80dd03aa)) (q (w 0x192c50d83fd0b4d 0x23b464f829b0d6a 0x243407b81a91d16 0x1bc42c885b90956) (w 0x259c4eb84c31336 0x28cc3a08a76810b 0x39214cc63707fa 0x192c34d8a970c42))))) (q (q (q (q (w 0x26045b682991436 0x216c53482d50572 0x1e4c3c88ad51486 0x23b4467834311b6) (w 0x60c48681c3038e 0x259c51780851d76 0x19c4cd8a130de2 0x3740ea812f13ae)) (q (w 0xf44864085862e 0x124c51089bd0b72 0x192c50d863311da 0x119404d8094807b) (w 0x1d045ad409588da 0x3f40948a3d0f22 0x1440cf838f1302 0x2841e884b1083e))) (q (q (w 0x25446781d300c2 0xff4517803d1d76 0x18cc32586771436 0x1a7c0d886b50d66) (w 0xd7c20588ed0536 0x145c4eb808503ea 0xc5c097899b1426 0x37403384c303aa)) (q (w 0xa6c1588416807b 0x32a455f84ab1d3e 0xf42a58dc31d9a 0x1bc40ea812f00ce) (w 0x1b7201ec0dd062e 0xf4033cd030526 0x324071403d862e 0x152c26485d8810b)))) (q (q (q (w 0x26e5988e0a812b 0xf406ec3111281 0x1dc505412f80ee 0x18bc3a085208307) (w 0x20d43f3886107fa 0x168416a419f8fd2 0x1f8c3f48ad50f2e 0x3f44af82b91c16)) (q (w 0x60c187837100ee 0xf409785cb1322 0xc244a0412f80ee 0xf4097818392f2) (w 0x1b646e2407780ee 0x19ec6818aaf08ee 0x1bc466d412f8ca6 0x1a0436d856483ab))) (q (q (w 0xe2414cc73b0e72 0x153449a82df8de2 0x26d218bc03d00ee 0x1cec39c8ce50db6) (w 0xc5a18cc2e301c2 0x22d2078c03d01e2 0xa425680610172 0x33942ec8baf0046)) (q (w 0x130c33b86a9078e 0x24ec11a85150a1a 0x16e41da88f2862f 0x207c2ec84df0b22) (w 0x17a434086a70aca 0x95417b86b28713 0x15941b284650e36 0x5b436d871f1c06))))))) (q (q (q (q (q (q (w 0xc5c1c4873b0e6a 0x1bc433a893b07fa 0x1c3c38985e70732 0x2514378854d14c6) (w 0x3c4378854d14c6 0x1fea12ac03d00ee 0x12b405c43178986 0x17640e980230713)) (q (w 0xc5c3548ce5182e 0x145428684c31b3a 0x1bc418c4023846a 0x8d41af8022846b) (w 0x3c41cc825503ea 0x1534378870f0e26 0x19844a1803d00ee 0x1534378870f0e26))) (q (q (w 0x2a2a011c03d00ee 0x3c63298d030da2 0x1bc41f28c810979 0x34a400783c2846b) (w 0x26d43e0882f0db6 0x8a11ac3e5046a 0x8e01e807701e2 0x2a2c3688d030e1d)) (q (w 0xf403b80230c66 0x75404e83128047 0x153436886d50e02 0x1dc37880231c42) (w 0x1bc1c4409d807a 0x13540e980ad0562 0x16cc00840ad82da 0x38c04580ad157e)))) (q (q (q (w 0x97c6e18ca902da 0x1cd40da8c291a8e 0x2a2c36886d50e72 0x274332830f0622) (w 0xf403b854d0de2 0x1b546aa408b8046 0x1dc011808b123a 0x42c6338023807a)) (q (w 0x8c085893c807b 0xf44f4831100ef 0x2d4c011810b13be 0x22e085802313be) (w 0x27b204ec4c30891 0x7564c680ad8ea6 0xff471d874316b5 0x371a12ac88901fa))) (q (q (w 0x28e470587451592 0x222412a87eb0ef6 0x256c38688931116 0x27b43a9898d0616) (w 0x95631d810b0046 0x263218bc30b12b5 0x25d44f68753060a 0x1dc085802304aa)) (q (w 0x8c4f089c913d2 0xd7c20542558216 0x22f21c4c69d0633 0x2784188898d033e) (w 0x8c085830912ea 0xd0c59888bc833f 0x1bf41888283131a 0x3f44f6819f13c6))))) (q (q (q (q (w 0x198418489750572 0xb3c373870b0b8a 0x256a0cfc10b0046 0x42c011819f061e) (w 0x2724045825500ee 0x4ba0cfc10b0046 0x27a40cf812f8dde 0x42c01189df007a)) (q (w 0x319c18889e8807b 0xf4085802313be 0x8c08589df16a6 0x130c4588aec807b) (w 0x195c1578b9d0d6e 0x42c12ac6ef0cf6 0x8c03b803d033e 0xf6011810b03aa))) (q (q (w 0xa0e16981dd1da1 0xa0a10bc2171731 0x1f8c3b58ad50672 0xc444c689ed117a) (w 0x256c4ba82b901fa 0xf44f4830f0612 0x8c085819f00ee 0x1dbc1bc87ca807b)) (q (w 0x25d40608e0b03f6 0x1a403683051092 0xf1c1fb84050aaa 0x216c2fb891514ee) (w 0x77c0f087eb1472 0x2494449888b1112 0x27944d285170e1a 0x179c33b86630e16)))) (q (q (q (w 0x34c418b89e10c6a 0xabc74f868f0cc6 0x1dc4f68753131a 0x42c011803d0116) (w 0x67e0e48bf08183 0x5cc51b80bd147d 0x73c0a1821d16aa 0x157c1fb88e30c5a)) (q (w 0x25d40cf89010456 0x326c182811b0d8e 0x256c5768be90482 0x278c1c486150d3a) (w 0x3a7c5ce8afd0182 0x263415784d50cc6 0x145c38589ed0ea6 0x22c01e810b0046))) (q (q (w 0x2fcc5d940c180ee 0x3a7c35682290cee 0x13542f38a770d1e 0x1a402981ac833f) (w 0xb4c21083a303ba 0x178c19c84a50342 0x2b543fa87390bb2 0x13545a187e3148e)) (q (w 0x263415c83711c16 0x27b4368897512b6 0x1c4c184830f0622 0x1df43328551078a) (w 0x145c0608ab113d2 0x171401e80230216 0x2d0a060c0770116 0x35542a8868d0da6)))))) (q (q (q (q (q (w 0xa6c05689e90efa 0x19ec3cf898d0d5a 0x1bbc2e284d504aa 0x22c03b80c10cba) (w 0x8e0858023007a 0x3aca01ece8717b9 0x192430a407786ba 0xd6c1ab8e2e8117)) (q (w 0x19ec6818aaf0db2 0x6b615082408183 0x146a12ac1b314a1 0x3b2a141c3b90776) (w 0x3fc08142a19942 0x31fc16a40ff934e 0xfdc28c80b48207 0xb4e185896a816b))) (q (q (w 0x181a18bc8070f7d 0x14821c4c489090e 0xed65218aeb0c2e 0xee650f863913b5) (w 0xeee4b1863912b1 0xe9a1e5cf0d1269 0x7c21d3c54b0de2 0x3f445e4027804e)) (q (w 0x1154024844a87a3 0x10162748d0e87d7 0x216c5ad82eb0c3d 0x1eec583876685d7) (w 0x107e583876e8817 0x18b2223c23d0631 0x3882224c40f0ca2 0x3ac4d444778dd6)))) (q (q (q (w 0x13b429f85328913 0x12f60d085e2895b 0x11e228ac3ad0e75 0x1a6c5f54519879a) (w 0x155636685328a37 0x6060bf81810249 0x189a2accb130a01 0x121403e455f8c9a)) (q (w 0x168665e89de890b 0x14dc29c85bd0839 0x189c02982128b97 0x2c2439742138c52) (w 0x174e1a5858d05aa 0x1e5c57288351c0d 0x35a45bf461589c2 0xca40b4814c8c2f))) (q (q (w 0x17a230dc18b01a2 0x18864f4861f89aa 0x18dc2f386771701 0x284c39a8a1b079a) (w 0x340c363870307ee 0x62c4eb896f0a6a 0x42c4fc84571506 0x1764259871d0c42)) (q (w 0x2ee446d46218bba 0x27c41e686371886 0x263c4e588c313e6 0x298c68186a71b5a) (w 0x1c7437387350cee 0x36b42f489dc8c5f 0x1cd426a862f0d4e 0x25d2317c71d0dce))))) (q (q (q (q (w 0xff4380880f01fa 0x29b44f187130c6e 0x298c35388c100c2 0x12cc39185e91392) (w 0x18bc03d84d50dce 0x1c7431086e70e6a 0x71c0e485d90342 0x18ec5af407b8bba)) (q (w 0x18864e589f100c2 0x1c0c513828f0481 0x1976236896f0a6a 0x1974332c6211185) (w 0x2a0c68186ab0d4a 0x5240c5818f031a 0x71c0d0807b0046 0x1ce412f85d90bba))) (q (q (w 0x18820c7c71d0e6a 0x115c46184d51a06 0x1ec011871d031e 0x17642ee81c70342) (w 0x230c26a8620831f 0x1bbc2ba818b0a6e 0x8c0c786c70d9a 0x176438e81c700f6)) (q (w 0x313203dc5dd0342 0x3420e418b81ea 0xca430d814d0a6a 0x188637d841c831f) (w 0x63c39c86c70c01 0x18066d38c42831f 0x90232ec75313f9 0x1bec08c841d18ea)))) (q (q (q (w 0x1a0c353896f0a66 0x46c39c873b0d8e 0x13cc22b814302d2 0x1ec2ec85dd08da) (w 0x19920a0c71d0282 0x6840e981410216 0x340c541807b0bba 0x5a62ec84db0e3a)) (q (w 0x1a9c35282fb0c51 0x186c08c811b0e76 0x1c0c4b786fb01a2 0x11b42798457031e) (w 0x1ec2ec818f8e3a 0x1dda30dc5dd039e 0x272c030863b079a 0x5a430d88c313e2))) (q (q (w 0x68438e8d0309b6 0x42c2ec84b30bba 0x63c2ee41699506 0x1ee0a0807b0bb2) (w 0x1ce426d83ad0c5d 0x1ec4fc871d0dce 0x5a408585d90bba 0x5a65488a408283)) (q (w 0x5062ec84d50281 0x187c0c7c02313b9 0x1ee03d81410bb2 0x1ea0a0c023131d) (w 0x10ca03dc5d909aa 0x1e644088129197e 0x18438688931122 0x175c26a8c931392)))))))) (q (q (q (q (q (q (q (w 0x69c385807b0966 0x73c0ea461b9182 0x15c62b8861b0bbe 0x15c62b88457031d) (w 0x1b1c39c835d03a9 0x2404522871d0ae2 0x70c6028c9283ab 0x294a0eac70b03aa)) (q (w 0x27742a285719a06 0x1c7403d81d50046 0x36bc32e814083ab 0x1c740ea80230a7e) (w 0x340c4f841d580f6 0xc1449f461b8c76 0x255c15c89770c3f 0xca412f83650c36))) (q (q (w 0x1cd44e585750672 0x1bc42a584ef0e72 0x1ec38e89dd12ba 0x19721b2c02303aa) (w 0xd9455e81410046 0x7446c843658e3a 0x26345af80611182 0x2b62b889c9015a)) (q (w 0x6bc2ef84db1181 0x14fc47180ad0342 0x1c740ea83650a8a 0x6bc5af40ad80f6) (w 0x6dc0d488b286cb 0x23e40d388ba8ae3 0x45c63545718ae2 0xfb40f9803108de)))) (q (q (q (w 0xccc04487390dde 0x53411d832f0652 0x13cc383871d08d2 0xe1462e8240829b) (w 0xca61ad8c8683e7 0x34c29e841d03e6 0x53400680d10296 0x1cc182807180e2)) (q (w 0x11b40e481d1039e 0x1c743838457157a 0x1ec2a2853f09e6 0xd6c39d40d38b62) (w 0x1c1c23680708297 0x1c7455e807309e6 0x151429f84571b22 0x1c618285b100f6))) (q (q (w 0x53604b829d15bd 0x12c52786d71351 0x14f4026841d029a 0x5241c58115033a) (w 0x536279870708da 0x31a434183850765 0x1c41ae8dab0286 0x1ec2a28457029a)) (q (w 0x1c606985b10bbe 0x34e4ad810b12b9 0x50e46080611391 0x1c41828023127d) (w 0x536085861e80e3 0x2b420f9c4090a65 0x13b429f8d2b01c6 0x31c45d383be853b))))) (q (q (q (q (w 0x34ac16f8cb718fa 0x1c4276853f1b62 0x16d475d4333927e 0xbfc199893c870b) (w 0xd6c01343338046 0x1a1c248873b173e 0x552013c4c907b6 0x8d42da84ad1be6)) (q (w 0x1c1c276853f1a56 0xccc49e8071127e 0x556182802305fe 0x1aca199c3cd1885) (w 0x5340aa438b894e 0x16d42a281f2829b 0x12b618384b883e7 0xf0a30dc3af0e75))) (q (q (w 0x7cc6698df30ce6 0x1c1c2a284bf0812 0x19dc3b9461f8b6a 0x2a4c51c873b0a06) (w 0x24b444583390c5f 0x250c1e686658e1a 0x5541f189311276 0x199e18282ff095a)) (q (w 0x5cc0b88025010d 0xf1c3bd8274804b 0x18cc386892d1126 0x1cec19c835b1962) (w 0xbfc256867b0dde 0x24c40aa83050cce 0x207a043c30505fe 0xbfc01381559256)))) (q (q (q (w 0x21c0a6830500e2 0x25142f3861c804f 0x372a13ac3f7081e 0x2ea422686db0d9a) (w 0x216c3b787bf04ea 0x16402e80eb01da 0x2d7c626888900ae 0x250c1e588b50e1a)) (q (w 0x9c0aa84c9126e 0xba41cc81a103a2 0x1514383830500e2 0x9e256814d010e) (w 0x1662a285b519f1 0x1c40138bb7103e 0x5340438545060a 0xefc6388e58804f))) (q (q (w 0x3c008800b10fe 0x186c5ce41558a8a 0x207c5db82758d02 0xc1403886330c3e) (w 0x9c0a680870a8a 0x31dc0858aec804f 0x21e2678b7480e3 0x440a6c3bf1b61)) (q (w 0x13446ef8aed001e 0x12b62da8d6c86b7 0x1ea30dc6c714e1 0x1b1c2aa461d8b62) (w 0x16dc0e48d368aab 0x9c43d8d5b11fa 0x199e2db81188c3f 0x4c30e830b103d)))))) (q (q (q (q (q (w 0x392230fc5450c3e 0x291c444870d0c66 0x14e230fc5450c3e 0x225437f85330cce) (w 0xefc438846b0c3e 0x151430e8c71004e 0x114c32a83f48c3f 0x3a333cdbb089a)) (q (w 0x151430e861f1a66 0x3c2da86668c3f 0x187c27683c319ae 0x187e2a2861d18e2) (w 0x11422683ad186d 0x10442a28bb70992 0x199e3688c02889b 0x199c30d8ac30e69))) (q (q (w 0x1514208844d0d02 0x44005861f08ce 0x187e0038118889b 0x141a333c0231931) (w 0x212c3cc812b0036 0xefa33ac8451526 0x26a208bc117021e 0xe3e1c781150436)) (q (w 0x49409580371871 0x74405e469999ea 0x17ac32086268d4f 0xd4454f46a98dfa) (w 0xf9428546d78e3e 0x3b2239ec6f50e13 0x6c5fb47418c96 0x4ac2838501006e)))) (q (q (q (w 0x37c6974761824a 0xf0c29940df8df2 0x1d4c43847778782 0x25dc08589748efb) (w 0x1ebe2d980ac8f13 0x18323dfc7551319 0x1d3c4c647c18c82 0x26e15c809a8f8b)) (q (w 0x2b545218a691ac5 0x1f460c487930f22 0x39723f0c02312b9 0xf941f847f58cf6) (w 0x1ff63a9884c8ff7 0x10b624b83fb0859 0x107224bc4e50a01 0x2e4469d4807893a))) (q (q (w 0x202e0e4888c9013 0x106a407c7030891 0x2b9c2fb483b9652 0x219619c86bf10c7) (w 0x21ce37f85470a65 0x142a43cc6f90a15 0x153c285488d8dd6 0x22ce2da86fa915b)) (q (w 0x28b2460c5b10df5 0x136c71348eb8046 0x2b545788a66922b 0x10045fb49259526) (w 0xf3421a843108ea 0x13844048a4088eb 0x13142688c249013 0x185e1a5861692ab))))) (q (q (q (q (w 0x256e08584e11462 0x2696517830f12d5 0x8c4d3c75b1461 0x146e20a851a9357) (w 0x253a4dcc6eb14c5 0xbc49c49a5934a 0x279e3eb81289273 0x16c0fe81bd0251)) (q (w 0x28ce188899e837b 0x6dc5194a378376 0x178c2d9895511a6 0x282c2a681a10bba) (w 0x29444fe4955946e 0x89418486a3130a 0xd0c16c87dd0f2e 0x25540ee8311133e))) (q (q (w 0x3674267880292ab 0x15340e185dd0bc6 0x1a8c4fe89ab1416 0x25544788a33044a) (w 0x43408988709007 0x253c4018a2e92ab 0x1a8a401c9ed134a 0x8c4fe4225844a)) (q (w 0x28ce4a78a2f044a 0x26cc5908a9114bd 0x89418489fd130a 0x28c4188899f068a) (w 0x253c51781dd1466 0x27b44d288031222 0x2aac07a8e22844b 0x16d42d887089007)))) (q (q (q (w 0x27b2384c6f509da 0x2abc58e49a588e2 0x2abc51849b3933e 0x130c6ff4a338eae) (w 0x73c0718085001a 0x14fc38485dd0bb2 0xac4d98a331416 0x14d424e8dfe9367)) (q (w 0x5b40718085001a 0x14fc38485dd0bb2 0x1b7432b83e08e13 0x6943ab8a310cf6) (w 0x7c438587091416 0xb9401589b304b2 0xae4d2822513da 0x2b1a0f8cc331555))) (q (q (w 0x1c2601589ed0dea 0x28cc06083e10db9 0x269637a870b034a 0x28c24d9c2b1129d) (w 0x8943028757134a 0x27b4384853f1416 0xac37a8c528c0b 0x314a302c9ed0c0a)) (q (w 0x27b437a86050c06 0x1bc4741402b8056 0x1c0c20a8ba28c07 0x13b42d88d808c0b) (w 0x5dc0e783908e13 0x35e43880d702a2 0x287c0a8c5e71b45 0xf644db80d70832))))))) (q (q (q (q (q (q (w 0x8ec12c825b124e 0x14dc0fb84a50b6e 0x1b1c36786f90a72 0xbc1e38a1703ba) (w 0x1c242768ad11462 0x143a06bc4ed0a1e 0x13b406b8a0b0c06 0x5d440188f081af)) (q (w 0x26140ee8cf702ef 0xbc4aa8911022e 0x15bc37d88708723 0x96c1c8817701a2) (w 0x25ac0fb823b04b2 0x24440ee86c70df2 0xbc4aa8117130a 0xadc0a8417789da))) (q (q (w 0x5dc2874151943e 0x18b206bc4ed01ae 0x214c50f81f90c96 0x17ec36085e50bce) (w 0x224c44587eb1472 0x14ac4c289110e1a 0xf1c08b89550a5a 0x24440d58e1882ef)) (q (w 0x335418a42599416 0x2e405f818d038a 0xfdc21880571366 0x2fa0c6cc5b11a6) (w 0x18b20c8c0b90322 0xac40c882270432 0x154438818d0a7a 0x234c50f870304b2)))) (q (q (q (w 0x17ec62d85e50bce 0x22443cc8a391022 0xba438688931116 0xf1c276870b03ba) (w 0x69202aca0b005e 0xe520c6c70b060a 0x26120c8c9a9060a 0x121c0bb8055031a)) (q (w 0x26dc1f88a0b091a 0x35c2a0853f13b6 0x1560178a1703ba 0x200c4c282090321) (w 0x7dc47882390476 0x330c06c80cd12d6 0x1c0c29c841910e2 0x142401784ed03ba))) (q (q (w 0x7740a8891100aa 0xac4a783c7142e 0x285a06bc9ed044a 0x192c2b9415182a2) (w 0x5445f283f1090e 0x16dc50581a5078e 0x5445f28afb19ca 0xf1c38581dd01ae)) (q (w 0x253c02a8509005e 0x35e4f682250056 0x80431a85e718c1 0x1f1c52387bd10a6) (w 0xddc1bd87d50486 0x2c0455582b903ee 0x25aa0a8c1dd059e 0x21c4019815105ca))))) (q (q (q (q (w 0x255406489851222 0x15406b80eb022e 0x27b451483c7005e 0x253c0158a17044a) (w 0x11240648de0805f 0x84022821910e2 0x1c0c5f2840f08a2 0x18cc4db82b70a82)) (q (w 0x282c0dc8b5e8067 0x94a02ac44b09aa 0x333a06bc2390d1a 0x35c0fb81178df2) (w 0x21c402a840f087a 0x84037806911a6 0x198c01984ed00ae 0x30947368e828043))) (q (q (w 0x2ecc20484cb1416 0x198c010845108aa 0x894015894f005e 0x1845af402193da) (w 0x6840e888d300ab 0x2ef45df8c2481af 0x267c50580d71776 0x844ed87590eae)) (q (w 0xac4a7802f0066 0xb4a010c9ed044a 0xc144c280d79556 0x1c34449877b03ba) (w 0xac4a7802f0066 0x282c0d289ed044a 0x1c2c0108a311b62 0x864f68225005e)))) (q (q (q (w 0x282a0a8cb1d133d 0x253c010853f031a 0x6920bbc9ed044a 0x1dec0bb898501ae) (w 0x14fc505870d1126 0xcc38581dd0042 0x894015894f005e 0xc144a7402193da)) (q (w 0xbe27881168057 0x1d5c505854b1271 0x282a019c0231462 0x7dc12e87571d32) (w 0x28c44db82af0066 0xd9c58040338046 0xd2c47881cf0766 0x2f3435a40d78672))) (q (q (w 0x22142748d3a822f 0x49c292805f084e 0x1e5c70582f104de 0x2c843ea87dd148e) (w 0x27144ed863901ae 0xae407e80231462 0x35c111881c81af 0x1f7c41b87571416)) (q (w 0x8c51881dd055e 0x25ac0f8896b0066 0x27f44f681dd0616 0x89401589850042) (w 0xce24c8dd48057 0x176a015c02b129d 0xac0a840d78a96 0x89401089fd0046)))))) (q (q (q (q (q (w 0x300443285028043 0x39c2015ca931472 0x5de37787f51d86 0x28ba0c6c5b112dd) (w 0x17ac3e041918eb2 0x103c72c42198dd2 0x89e2dd8910844b 0x16c406586d10ae9)) (q (w 0x32e2768709031a 0x90e35e86c30b91 0x90c30b86bb0ba5 0x152432f8dac8487) (w 0x9663738e6684a7 0x38a12dc5b71bfd 0x143c6a080850196 0x32e27986f50a7e))) (q (q (w 0x1ada12ec6851ddd 0xbd21bbc67d0cae 0x102400542f58cb2 0x2f0c290437b98e2) (w 0xe4607e8a431c52 0x102626884c516e9 0x254a21ec74f12d5 0x8c4b444498e9e)) (q (w 0x14ae32986a28a4b 0x14e2292c52512b9 0x94c292452d86f6 0x36b2292c95912d2) (w 0x134c3e645c98cc2 0x16b62d68a588bb7 0x2bec089810d0eed 0x17ee00380e28227)))) (q (q (q (w 0x36aa301c0850a1d 0x13b42858d4119ca 0x16b449846598a86 0x21e26180868b5b) (w 0x1722384c5b70bb1 0x16b44af89690a8e 0x198454545c99262 0x172406987bd8e1e)) (q (w 0x149421185ef1262 0x14962d6895f12d2 0x257c4b480f101a5 0x34e29289610b5a) (w 0x22cc43988070bc1 0x3c62a386ff0b6a 0x1bfc2a38aad09fd 0x257c292896101a6))) (q (q (w 0x69c45b40d38b5a 0x178c2db840911ea 0x102630e81a10bba 0x10f6069843d12a5) (w 0x10f4292c3111261 0x1bfc37484fe887b 0x1f8473444ff8a8e 0x1c1c08a80b08b5b)) (q (w 0x100620084308b93 0xeca2f0c5991755 0x1a745b447c1869e 0x20ea1acc34f06b2) (w 0x17ac354862900a6 0x14e37e8d550c82 0x3422292c52512cd 0x2fa415d46a98996))))) (q (q (q (q (w 0xf645ba429f853e 0x13b430282251a4a 0xaec238836c8577 0x32428742bb8a7e) (w 0x2c34009873d031a 0x181437a89310416 0xeec5f187030bd6 0x18cc276853f0576)) (q (w 0x14dc2b686e48027 0x146a066c0c9019a 0x19f473842bb8e06 0x4c4af451b87ca) (w 0x16c3b440139c9e 0x1bd41f8456d80be 0x143428784870886 0x110e292844887e3))) (q (q (w 0x13b4299444981a6 0x33b2292c6ff0a86 0x2fa4603403f807e 0x1f7e1ee89668f9b) (w 0x28423fac72301a6 0x1fd44a982af08be 0x103c49880130c66 0x259c1b6896b0fc2)) (q (w 0x2dd21b6c72301a6 0x1f343548d151a0a 0x1f361b68633053e 0x259c1b6879f085d) (w 0x1f344a9872301a6 0x257c2a2861c885f 0x1c9449847cd8fc2 0x23d21b6c42f06da)))) (q (q (q (w 0x1324405842f8316 0x25442a2840906da 0x34c4b387e1004e 0x11944dd436d8e46) (w 0x1c963a889668813 0x259c4af836d107d 0x2dd21b6c72301a6 0x15143e6836d1a66)) (q (w 0xdb64b587e112be 0x259a3e6c2b31be1 0xdb439180d31c9e 0x1b3c53a8bc486db) (w 0x36ac64d86830d92 0x18fc15d47e1965a 0x1fd604385d88577 0x3692035c06b1845))) (q (q (w 0xacc67948038832 0x25a43a58442900f 0xdb4734444386da 0x20ee5688e6886db) (w 0xf02224c70b0891 0x14946ab83bd0192 0x1c962248724877b 0x259a2ffc2490bfd)) (q (w 0x219622488539422 0x11244b384ed1075 0x22dc0e88b769077 0x15c498883f00c2) (w 0x96c47a81a31a9e 0x121c24680e3001a 0x108c0ab8465005a 0x96c6d88e6884b7))))))))) (q (q (q (q (q (q (q (q (w 0x219441d844912ce 0x4c2218959187a 0x20fa12dc44912ce 0x21946d8848b1b56) (w 0x96c46c844912ce 0x96e22489671cd2 0x2ef2243c66914ed 0x11244b3801317c2)) (q (w 0x259c508825b01d6 0x342fd40138892 0x142c718857484b7 0x16c42da8b748bf7) (w 0x1c944af87f50cd3 0x1594734483b8026 0x55c41d80cb0886 0x257c224896709da))) (q (q (w 0x25a2065c0130e4a 0x13ec3a587f503aa 0x257c33480cb11b2 0x11244b380130e4a) (w 0x32e0dc8dd28027 0x4c2a1853f10a5 0x75637588ac8027 0x150c6a383bd0521)) (q (w 0x2c4c59c43bd89da 0x2a4c425877b0893 0x19143e14725908a 0x12341f747c38bd6) (w 0x144c45b47f58052 0x20fe2d98b889077 0x3b607680f30ed1 0x3982079c6bf18c1)))) (q (q (q (w 0x344a429c7050826 0x21ce32186f70bd6 0x2e2412084f71621 0x22b63828b1b18ea) (w 0x22b2162c2fb0589 0x213c37b82c30cfa 0x190c2f58853113e 0xa2c17e42fb90e6)) (q (w 0xa2e382820d176a 0x190e0088be70835 0x1bdc2f58897094e 0x21ce27b84f5001a) (w 0xfbc456cb1b0021 0xb8430686090916 0x1bdc2f58705066e 0x13d427886db0012))) (q (q (w 0x21cc314433789ee 0x17ac382833705f2 0x129c087864285f3 0x3444b862905fa) (w 0xbe437283310e42 0x1bdc38285eb0586 0x182424588ac866f 0x36c1728d8b0c1a)) (q (w 0xad43908337058a 0x17ac38282f90dca 0x90215ac6f70586 0x1bdc2f5820d1a26) (w 0xb9452442c5856a 0xb0c064828b0482 0xb962f582b50dee 0x7b4304825f05cd))))) (q (q (q (q (w 0xb946f6825f8dee 0x17ac38282b5058a 0x399451842b58586 0x13e45ef42c5945a) (w 0x19fc23682e70482 0x227c304841b1b16 0xb9637b800703de 0x1ce217cc74b13f9)) (q (w 0x1441458b1f1c0a 0xb0c3828211112e 0xcde2f58d890dee 0xcdc424846110ed) (w 0x27b219bc301056a 0x1d3c4a744618e96 0xbe617c89fa89eb 0x264227bc74b10e1))) (q (q (w 0x3992321c74f0e9a 0x1d3450348738e46 0x253c17f8873115b 0x106c44b48738602) (w 0x2c7c1068bb50d42 0x7bc44f8d8b05ce 0xb0c2f58337000e 0x21cc16283378dee)) (q (w 0xb941e042c585fe 0x18a43138bb50422 0xad416185eb0e0a 0x362c42983be85cb) (w 0x7b412f860d005a 0xad437b82c30bd6 0x181c35285d884bf 0x13e42b5846907de)))) (q (q (q (w 0x155c16283310dca 0x225c028830305fa 0x17ac38288530422 0xb9415a86f70586) (w 0x13e63a589be85ff 0x21c4439c84f0606 0x90419b82b505fe 0x15ac2ec42ff84be)) (q (w 0x1a6c35286e50016 0xb9c16285570656 0x18246c5830307d2 0xbfc0f7889f0c1a) (w 0xb0c2f587050482 0xb1612f82e50dee 0x1441e0889f0835 0x834350828b112e))) (q (q (w 0xad416185eb058a 0x1bdc689428b85ca 0xf945a0800e858b 0xbf419886e509de) (w 0xb0c312841b00a2 0x31d416282410dee 0x1a6c382828b0bd6 0x8427c884e80a3)) (q (w 0xefa162c21103de 0xb12172c60d0c46 0xb9427d867b0606 0xad4028862d0422) (w 0x1c1414585eb0dee 0x8441728c590c0e 0x1bdc2f580510c5a 0x146382828b056a)))))) (q (q (q (q (q (w 0x8441e081ef05c9 0x1bdc2f586290c4e 0x846382828b056a 0x112c2a5874d1101) (w 0x181c33d86a505f6 0xf7c54280210782 0x8440288853113e 0x1bdc2f5828b09f6)) (q (w 0x21cc1a94051856a 0x119c2378e050c4e 0xb940f781ed0782 0x14427686e5056a) (w 0x1bdc38285eb0586 0x1c1420c8e6083db 0xfa434d800a8423 0x19ec439428b877e))) (q (q (w 0x181c0f7846706a6 0x9045b7828b0c1a 0x18b4313820d04be 0xad437b82c30e0a) (w 0x17ac028821103da 0x2c5b78df6841b 0xf040f7860d07d2 0x1bdc161870504be)) (q (w 0x17ac10881ed056a 0x146028820d082a 0x1420f6c4f3166d 0x42c49f40518c7e) (w 0x185a108c93d041b 0x42c4fc425f89c2 0xc5c190428b93d2 0x1a2c0a542b5880e)))) (q (q (q (w 0x224c3cc8a508297 0xbbc19082f08587 0x1d8c2728e34858b 0xb9602d805f0f66) (w 0x1212173c6e714c5 0x1d544d5425184a2 0xbfe2db85c885f7 0x29aa181c6eb1629)) (q (w 0x152c54e4317838e 0xcde37e855e8643 0x23021c3c3870dad 0x1534446440789e6) (w 0x13e632a86a8890b 0x89217ac54f05e9 0x18ec68342258a8a 0xd6e262835a8abf))) (q (q (w 0x44a262c6d10e81 0x10c15a41138e06 0x136636c84d8856b 0x19620bbc67b02ed) (w 0xa0c07f456b8dd6 0xa0e251849e81ff 0x67a0dec0f90379 0x9fc053419f8cc6)) (q (w 0x2872053c0bf016e 0x285205bc9d90c72 0x25f213fca1d0c6a 0x25fa24fc9730c72) (w 0x128e336866b1782 0x34ec51a84990569 0x172607e84e11062 0x2a4c520872b0a01))))) (q (q (q (q (w 0xbc417785c915aa 0x3f427082b91c1e 0x188e73281508c13 0x261232cc30b0216) (w 0x25ac5148a310c12 0x39a2304c0030216 0x1724714466d8216 0x2c043ea8ad50e8a)) (q (w 0x260a2e4c0fd1556 0x19b42e4868b8e96 0x39922e4c6130216 0x64475a46a9860a) (w 0x18240858a310323 0x184c2f784230e16 0x42c34546098cb2 0x470782c48daf))) (q (q (w 0x9243a581e5144a 0x42c07e80c70572 0xc33685c90d16 0x1ee443487b50216) (w 0x1042f7863d10ce 0x182432c86130846 0x608586090d52 0x17145398b0f121d)) (q (w 0x13ec28b8b1d03cb 0x44a645c98e16 0x253a304c74b0216 0x84a000c6090002) (w 0x84e358862904fa 0x2eaa116c5b30459 0x25ac2c880c70e56 0x28c426a830b1b26)))) (q (q (q (w 0x3ba4478427d8216 0x138458e899f04fa 0x2614082810b1462 0x267c0a782d2820b) (w 0x2e6c41681b10ef6 0x23c407e858d16c2 0x28c426a84e1045a 0x261408289110216)) (q (w 0x9f636b8105929e 0x25a4732830b1299 0x1826085874b0f62 0x9f43a5810b0b92) (w 0x2c7475a4105820a 0x414085874b129e 0x42c182899c84fb 0x18f64a68b1d0b93))) (q (q (w 0x416082810b04fa 0x177a13ec10b0c79 0x18245c484ab14e6 0x1d4c15784f91d3e) (w 0x41426a85c51cca 0x42c13e8983129a 0xe0a082c10b1462 0x382c178817f03f6)) (q (w 0xd247078b9b1756 0x25ac15c80c70e56 0x28a44cf80fd0616 0x13843ac8985143e) (w 0xc08280010bde 0x6082874b129e 0x253c75a810b1639 0x6082874b0002))))))) (q (q (q (q (q (q (w 0x42c13f874b056d 0xbda082c0410002 0xbba0bfc5ed0472 0xae40638e0f0aba) (w 0x2bdc5a6427d81fa 0xc141cb825684ff 0x8ee11d822d039e 0x23c412bc24305a5)) (q (w 0x28c41a985ed0476 0x1a7415786b70cee 0x42c12b8a3085a7 0x5cc19783b284af) (w 0x95c47881cf06b2 0xb4c342848f0482 0x1adc74f86770d3a 0x104319810b055e))) (q (q (w 0x544082800109aa 0x170a12bc10b129e 0xd646c983b314ea 0x1adc3428469039e) (w 0xecc19c80c685a7 0x29cc1858a7512d2 0xb4c47785a3121e 0x138428b85c50d0a)) (q (w 0x22c26a86330d6e 0x260c0828e65055e 0x44a687530b92 0x42c12b874b0082) (w 0x23bc2d181e485a7 0xb4c5c485ed0476 0x1adc74f808b0d3a 0x39943a9894d055e)))) (q (q (q (w 0x13ec28b82570e96 0x18cc270870b0216 0x41400084d50082 0x41626184b08003) (w 0x106c007804d15e5 0x3a740f48e7683cb 0x261211dc5eb0dee 0x6460858a310322)) (q (w 0x644345810b0d51 0x9f20c8c70b0216 0x2c747328a73055e 0x17143d8874b144a) (w 0xba400185ef0216 0x73c13e42578322 0xc0858151055e 0x256c4788a2905d2))) (q (q (w 0x17bc0c882570572 0x646734896a82a3 0x42c27d823b02a2 0x1c00080410c66) (w 0x5443a5894c82a3 0x5460a8894f0216 0x8ee5f6874b136d 0x4020810b02a2)) (q (w 0x42c11d804082a3 0x1e64651423b8002 0x147c5508837130a 0x276c1ff805b129e) (w 0x18cc27085170e96 0x407d85eb0082 0x206207dc23b02a2 0x185439382c503b6))))) (q (q (q (q (w 0x3f406382b91c1e 0x2a84185898512d6 0x276c51489c5129e 0x145c58e874b133e) (w 0x10431984e10216 0x17bc0a886130002 0x31e07d823b0bd6 0x25a43d88a7304f9)) (q (w 0x2c74732830b055e 0x28c44a68aa11306 0x17ac0638a251382 0x17140a8823b0bde) (w 0x104319810b0a2e 0x1d2c05b40c78002 0x406380b78772 0xf8a000c0410216))) (q (q (w 0xf6c0aa4041855e 0x184c11282bb1a4a 0x27c408589e0818f 0x16c3c7877081f7) (w 0x263a0a8c12b00be 0x76e4cd898d0002 0x8ee18f831d05dd 0x1bbc33d8b23178d)) (q (w 0x9f606c85fc84af 0x7bc0f484370425 0xdac2f587030c4e 0x7be37b863f1ce2) (w 0x3f469d80330a39 0x151c61d8a1a8067 0x84e08589f312e2 0x84e10987f31329)))) (q (q (q (w 0x84c43f85b51489 0x2912109c10b13e6 0x42c4f982130b62 0x278c29f89708427) (w 0x8c4f942138426 0x2512109c21305a7 0x151c37f87130cc2 0x2ec218ec2d30dce)) (q (w 0x10de43f831f8b6a 0x2b5c1ae87531329 0xc7450d85a3943e 0x10de169861d086e) (w 0x170e2678ebb10fd 0x1e4a2e4c2d3180a 0x236c2fec3cd0056 0x340c50685970c13))) (q (q (w 0x170c38e8b7d12c6 0x14fc4f185df13a2 0x286c21b82d30a8a 0x170e10988c9063a) (w 0x3d46208aaf0b2d 0x2654013835d12fa 0x172448481a70b86 0x15144e880610bbe)) (q (w 0xc7450d843705a6 0x33322e1c2131192 0x165c6888b650cf6 0x68402a45c98c66) (w 0x84c46485d70b92 0xb4c21b854513a2 0x21fa02ac31d1436 0x170c2da85b10b46)))))) (q (q (q (q (q (w 0xb4c18e8a1b00aa 0xb1c72a824080ab 0x128436e42138dc2 0x18cc33d85730d5e) (w 0xb4e68882af0b2e 0x33f218ec0231299 0x10de73f84d719ba 0x356c4fd85b7121d)) (q (w 0x12ac0bf44d787a2 0xbd41148b4d1d32 0x13542a68a631332 0x2a2c36a86eb0642) (w 0x325413f417f8cc2 0x148c5d9881d0d76 0x5fc1fb8cff0092 0x1fa441a859109aa))) (q (q (w 0x298c28b87eb1156 0xbd633086eb0a9a 0x287417a8d2113b1 0xdc4375854d14c6) (w 0x164407e8a3513d6 0xc4c17ac7e9106a 0xba41cc8e65145a 0x243a291c96909ae)) (q (w 0x2a0a2b9c5b71136 0x197c6af45a38a8e 0x168e2b985a28b87 0x205c5fb856d0801) (w 0x100627184e5085a 0x15cc2e4c6210aa9 0x1b1c18480f11306 0x151c3098aad0d9a)))) (q (q (q (w 0x1ba45f782c113f6 0x3c637589eb13b2 0x3c42ebc3111339 0x260c1b88a4c81e3) (w 0x28c41888309133a 0x3c655680f10342 0x168e18485a31305 0x2ab44a68311133a)) (q (w 0x28c417a84d68c43 0x3c1447781c31a5a 0x2ab41848983023a 0x18844fd8311133a) (w 0x47a078c94d01e2 0x297208ec0090612 0x202441b839b0fd6 0xc244c18d3b172a))) (q (q (w 0x19843748cc707ee 0x2ab4188899d0aa2 0x47e37589eb09c2 0x27ec08f80070239) (w 0x17d45558ef2823b 0x1e4c56a8a930a06 0x18c08e8057024e 0x285451289fb09c2)) (q (w 0x267437589eb0dd2 0x26742d18aad0622 0x5ca08ecaad0622 0x234402b807f0326) (w 0x44c19c8883024e 0x25243cb81a1036e 0x1f8c3f48a4d121e 0x22f41b885731136))))) (q (q (q (q (w 0x1bac4f586e9142a 0x3bcc5188aad0a8e 0x1fe08e89d90bae 0x290c1c880b51a75) (w 0xae441688230fd6 0x226427089831c6a 0x4744ec807f13f6 0x285455686cb0d8e)) (q (w 0x198437589eb0dd2 0x1fe4a680f1143a 0x260c18885731339 0x1b1c2a385370612) (w 0x1fc4a68aad0d9a 0x34b42918a3081e3 0x23bc4ec811d8386 0x226c7828637121e))) (q (q (w 0xc244ce898300c6 0x29bc4a68a250622 0x1ba450a8aad0e16 0x3c44fd86eb13d6) (w 0x47e05a851e80c7 0x38dc3f48e891045 0x270451289d90c2a 0x1ba450a86cb0d8e)) (q (w 0x1bac4f584e10cc2 0x5ce4fd8aad0572 0x243c0e184370bc5 0x3c146de88ef1136) (w 0x260c0b985510bae 0x27ec0318a1d0612 0x2ab44a6807f01e2 0x27ec48f890e80c7)))) (q (q (q (w 0xc244c180fd01ea 0x18c07586cd129a 0x1fe3308d5e80c7 0x2342078c94d00c6) (w 0x36d4487417380c2 0x64e3e88b5911de 0x20d40c98ca913b1 0x287429183d10fd2)) (q (w 0x27ac2a68b171462 0x25a4188899d00c6 0x3c44fd80fd061e 0x253433083091306) (w 0x226c08e890e8327 0x3c44fd8f0511de 0xc444ce830f12d2 0x4764a683091306))) (q (q (w 0x18543f483d11461 0x3f40c9811d13b2 0x25a44c180f113f6 0xc441878309133a) (w 0x3c64e08a25129a 0x178a08ec30d01a5 0x451641938386 0x1d4451642f581e2)) (q (w 0xe6e51882f51412 0x37a221bc28d0171 0x138407e8a5106d2 0x27045128ef30376) (w 0x25341cd82f51412 0xbd64a6839b0bae 0x253417a830f01a5 0x13414740d38736)))))))) (q (q (q (q (q (q (w 0x13631f820f01ca 0x140427184e50be5 0x120c5fb420f8a0e 0xda61e685071c6a) (w 0xe6e130848f0bd9 0x123e5238a431821 0x2d320d6c2ab0359 0x1b342e442ab894e)) (q (w 0x148e0368cc489af 0x1b9223ac42d08e9 0xdaa06ac0d515ea 0x7246e1436b8dea) (w 0x84e36782128b47 0x17c17286bf1199 0x1f7a172c12b1c6a 0x9c0c845c9887a))) (q (q (w 0x17244a9843d12ce 0x644727895e8323 0x3a6a0c8c43d12ce 0x21944b545c981ea) (w 0x9861308bd28baf 0x254a172c1b105c9 0xf7621e896707ba 0x177c0d081c9085d)) (q (w 0x10f44b385d707ba 0x2362217c19112a2 0x1fcc34788071076 0x1af44b487490d02) (w 0xdfc07a8c270e96 0x16442db866911ea 0x1fac3cc88a3085e 0x175c38688931112)))) (q (q (q (w 0x25ac0c8895107ba 0x25ac2d6843d12ce 0x16b20c8c43d12ce 0x175c21e89670b62) (w 0x1c746818b70885f 0x175c21e8967015a 0x224440884351cd2 0x22dc030842f0e1a)) (q (w 0x64425984db010e 0x10f44b385d712b2 0x10f44b3836d12d6 0x110c4b5408792d6) (w 0x6462678376815b 0x10f44b385ad12d5 0x4c0bb8e6886db 0x24c4157819106da))) (q (q (w 0x175c1ee83bb17c6 0x21c4b5843d12ce 0x3e44194013815a 0x1840d38c40810f) (w 0xdb62548e42815b 0x1cda1bbc63513e5 0x341463b43bb8ce2 0x19ec32b819107c2)) (q (w 0x272a0c8c35118d2 0x18d431d89f30b9a 0x31a45f4819113e2 0x222c386893f06a2) (w 0x25dc19c8a4115aa 0x18944f94191804e 0x1ad41fa844f045e 0x15c31986350aae))))) (q (q (q (q (w 0x1c3448a84db00d6 0x77447288c3024e 0x68c0d387971112 0x2ccc3f48a471602) (w 0x29d44818d5b01ea 0x1cec4f886830d02 0x9c4bb870b155e 0x64415783b306ce)) (q (w 0x34f46ad406b927e 0xe3431d89030e1a 0x370c64d89f11396 0xecc03586f100ce) (w 0x25dc0c8893f055e 0xc2c49f406b804e 0x27bc4fd806b0026 0x1d4c3a8874b131e))) (q (q (w 0x19bc1bb406b93fa 0x111c36889f1127e 0x2af4557811b06be 0x2ccc009863306ae) (w 0x3d40d08c4d13fa 0x25dc03581c91206 0x31e44f7406b804e 0x1634609406b80d6)) (q (w 0xc2e18580128323 0xb5217cc06b05f1 0xd7e15c83431502 0xdde3868c350665) (w 0xf7617c865d131d 0x3a1f0c3570025 0x2efa217c4071166 0x3f4707443d8a7e)))) (q (q (q (w 0xe341a744439c16 0x16b601189ca8aaf 0x30822e6c5eb1ca9 0x2cba28dc6f50a36) (w 0x90428d84ef0e42 0x31d437a85cd0bd6 0x379c25386450bd6 0x3a46a0884c8b9b)) (q (w 0x34c4f545d78df2 0xc3400945f393f6 0x18963748d4c8c43 0x147473181811dbd) (w 0x382c1a485e105e2 0x160415c8a4101fa 0x1dec3cc87eb09c2 0x29844118a43105a))) (q (q (w 0x253c3a6831c8303 0x1786188893f0622 0x253231ec0d10ae9 0x1784129864596d6) (w 0x19fc48945e18622 0xea61d48a75071a 0x36321acc3ab06b1 0x326a1d5cd490fae)) (q (w 0xc4449d46598d3a 0x25022f0c5e10cbb 0x19742f083110726 0x164e2c986ae8727) (w 0x3d415c8c631a91 0x836129820c8bc3 0x63c23b83ad15fd 0x8363738253041a)))))) (q (q (q (w 0x253a334c37f0135 0x235c33b85d30e2e 0x19144a081cf1a62 0x253449e865f0762) (w 0x197410689330572 0x25021d8c3070726 0x191646b81cf0e9a 0x253a336c94f0696)) (q (w 0x9544a046458c8a 0x1f741bf87970796 0xae43228d490136 0x25343368933127e) (w 0xec43518307129e 0x197c1c98399041a 0x92c357420d8cba 0xc44106424b8d6e))) (q (q (w 0x16cc593420d8c42 0x7ec134827a84ab 0x9a61be82710d26 0xbbc11d826f0699) (w 0x1034225427185e2 0xe4e3a5894e84f7 0xec60138305129a 0x118212ec2a904b9)) (q (w 0x10362f983dd0002 0xdea230c4f7109d 0x15140878ba7031a 0x16c46be410f8e0e) (w 0xc8b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123703179010133),(1,1491011),(2,1805979735667294212),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,1474612),(15,7969952820925856006277),(16,11073994836),(17,2072663),(18,61662153550824910076723344),(19,139103321989303),(21,126039851215756280784781365),(23,972894630655205523),(25,56826647007790112698964401252653785094),(30,886435193500508150699014266918),(31,886458763716739102561779728391),(32,8412616123651780976745),(35,75264155684704446714396840),(37,113260906021007),(38,71939609694261269792940167),(40,127008962437301),(41,75264413961647174977241248),(42,1139537164662710374),(44,1013428127551529120),(49,1135044011738538108),(51,139103590588585),(53,1139528366421909590),(56,9335034403677772824780),(57,116560313417877),(59,1139527816666407069),(61,1139534415682822360),(63,1121530462735098025),(64,76471494859125663271723153),(65,62871706577752443885592712),(66,810733704968315012),(67,153936527286279),(69,127007486189744),(71,136351657033781),(74,1013431976244912329),(77,391847256468676661),(78,1013428677307007135),(82,557140121105045931358617329814),(83,515045321926098099812703469702),(84,1130507972356915350),(86,4464580480333212991505),(87,1121523314164293729),(88,9076811516241478590614),(90,51512574883901990418802218112551149618),(91,1135033563357323369),(93,7674633752569565028492),(96,9335151507164829851816),(99,1040457423105220809),(101,1261061226876813329),(102,4990076945549871644891738849583251),(105,138546787311701),(106,5071211541165059901782640270147739),(107,8302034749398523125920),(110,136904231624800),(111,1013428127954018461),(114,1071984270166769830),(115,232751467765222564116929134614),(116,118761551470739),(118,1787965338030366724),(120,138555177050236),(121,31435797926119403896061988),(125,1139536064413335652),(127,119998505593084561550729220),(128,235851083079712),(129,122112871452837652644347933),(130,8781663611061588770958),(132,212945636025492529259076435972),(133,16979255381),(135,8302003219252859297939),(136,391859901187940405),(137,8523395679932774604932),(139,589329584920792344876689965190),(141,16980402364),(142,136902150684724),(143,3813849419962185482308118652393653883854274582),(144,12544168821175697858569),(151,139104932896936),(155,389329884951174371177438964367626783047694),(157,1013428127148531847),(160,139102583783488),(161,954873081829687305),(165,139101979812013),(166,76472860093849492270399620),(167,1387177408398270493),(168,15090697700326681010208),(170,68010121102126211715899494),(180,170978085101621),(181,7563957791726800871560),(185,1134986279256662025),(187,76473081517828225705246889),(191,623997043734141922212964778153),(192,37782510923167362483413045),(193,136904230830134),(196,153935990202390),(197,544992733207724063),(198,9076811514592278274198),(199,139102583947348),(200,37782068088703107947814941),(201,1013428677374107805),(202,574473094970082798742581878982),(207,59490173906332192396148887998826324038),(210,16644571233),(214,12483698833),(218,9335174021313602404500),(222,3800358072196891148295),(234,1121513419298119876),(235,218259904036963),(236,1139534415213011092),(237,9150598488138068787264),(241,9150598493085333971064),(242,36890417828779555712522323762173157526),(246,76473634987712128990503090),(247,589330793846625478553500041397),(248,544992733207896100),(249,9076811512392852299977),(250,139102516584605),(255,1324087980348203017),(256,1324114368627269638),(258,8560262141533687955592),(261,8560329705974398263431),(262,16711688264),(263,102762605791365006472323078),(264,139102583947432),(265,1031424931995697321),(267,9187519006128649609381),(268,1121523316177797284),(274,1040455223410761924),(275,1004423127856300062),(277,4685864846376405737503),(278,1013430326641549469),(282,76473007681314534593249460),(283,1806001728584532012),(285,1396149423549374486),(287,9335174024613211054177),(288,12483674284),(289,563009332753899549),(291,484582695638971730457588180224453869322289),(293,8707908164361785835694),(296,1207024624592855044),(297,139104932782281),(298,9224385467181551575197),(299,1139536612960993444),(300,139104663568484),(301,98966516703367),(302,1044947826982265005),(303,4612077878327770497053),(304,130302598029444),(308,8620910540316525224013882622099503),(310,1013431975841890449),(312,51510100117918976274520047852777078806),(314,9335097460119400095905),(315,13208337187768711503919),(317,70125667467950870096281735),(318,1098997070629675155),(319,9298230997419579539653),(321,4239536171769933726358021428469917),(324,549707643026093256057979797638),(325,1139547059529613432),(328,136903627808916),(329,1139548709803647145),(330,180759194819677270513513791497),(331,9335174024610794676321),(332,76473561128672742153453756),(334,76472860093849494552281234),(335,139103590424753),(336,1139514613868953628),(339,1787965339640979460),(341,76170886951906917381406919),(346,3763487111394867273767),(347,1035953267077488745),(349,127008962699471),(352,3800421139085892550678),(353,207263780757536),(354,93702598165046504173256710),(358,123709958062285),(360,227799103071384261606997467148),(361,76473044552275886439604329),(365,170976205783048),(366,1013429776953188485),(367,626466576952128180762137075892),(370,3969995475882552868664083670199395400865447965),(371,139104932913368),(373,1022571721747150195295640870967),(377,1139537713076445341),(378,1134975281657454645),(379,131407076245678),(380,117660697174102),(381,6510272577),(383,1013428127954034847),(385,1121531562716471497),(389,12953395252),(395,8301967182756440096913),(396,16980025518),(398,11275305047),(399,123709555400911),(400,9003024534998502449353),(402,1270082716897075218),(403,7084410015749225414812),(404,16980123821),(406,3481929),(409,107598382910852910686052425),(410,9187518998432538239112),(411,9187550532427432140998),(422,307041168638452088749129244700),(423,106115557081245),(425,1076487319165960318),(428,76170886965428710440149149),(429,76472860107361394892087380),(431,19647332212729983858376733),(434,544992731462770696),(436,6896289168210393001981410084438020),(437,1062976521022120100),(438,126457260597391),(439,1035953269896061033),(443,36573991008493446672064585),(445,981902929958609095),(449,311992928795602618697247981598),(450,123709488226464),(451,9334921798841399500947),(452,9003056068993060839629),(453,1062963875161890992),(455,64986515114355347831464095),(456,1022612829947960112727198457911),(457,11275313273),(461,138554371768461),(462,6715182344217786064949),(464,8486529217774857560160),(467,1139534415078727881),(468,8560325204022562119839),(469,4611924736697375531016),(472,123708011634809),(474,124825465155388385798840342),(475,307041169819187842248950194204),(476,1035937873914699881),(477,76473782561670215486791873),(478,136904097587413),(479,108311694327940),(480,109411205955716),(481,116008275722372),(482,15436906723),(485,1013402285940146206),(488,11437553330685716389941),(491,1026913082138239049),(494,14362288214),(496,139101174472756),(497,1026930677478531177),(498,1031444175731146949),(501,8560262142083443753095),(502,1026937276964864197),(503,954875284611965060),(504,65289853518036206349262980),(505,1026937276696404100),(506,1026937276964839556),(512,32704756601788517444756623521200286780203114971140),(513,4685864840878713200669),(514,188022797295635),(515,9076811514592278274183),(516,123160269267102),(517,89168609702059237812879366),(518,1135030815518523513),(523,76471642491625597658448016),(525,963883583378350214),(526,1035941177416278150),(527,122414069741461540117299206),(528,1035945575865442438),(534,886464203882927368394676707396),(535,74357239914028594649202823),(539,72240992360238507778736264),(541,1396146124611698710),(542,1013430327111753888),(543,116554742792257),(544,1008912430745255990),(545,262473514684107295089815380021),(546,4827783005190447967763901656973446),(547,16980074677),(548,102770058298488782059905053),(550,626465669999504545310672756929),(555,1139534415481462938),(557,11364509455475548790788),(559,626467785877943291241995747504),(560,1134987379439861881),(561,15053020595190753755202),(563,112709740839044),(565,113809252466820),(567,120406322233476),(568,125908511531209),(570,312069150333298885165604290579347808559931111212384260),(571,136905708183753),(572,1603340298196131908),(574,76473265998790206305050800),(578,1121520016569286852),(579,487305453034842610175598999721230780022828),(580,7932955736241568268311),(583,15237402456538739040278),(587,186923151433747),(591,8486403093895547002934),(593,1878101112252096594),(598,8302007728900203085969),(604,136352395354232),(606,123709555343393),(610,1139548709937578153),(619,609140554521360683072675758280),(620,9335183031810787975294),(629,14757800630218742456338),(634,11275313217),(635,657599221734547577),(636,125907840344240),(639,136904567431383),(642,1139547610426384585),(646,118761551593620),(648,9187451443338951557268),(649,1261048029784490001),(650,139104060186785),(652,13134563722822712729673),(653,69823915673432424395046976),(657,70125667467949770584432773),(658,1121518367436087494),(659,1013430327178428575),(661,136904567349461),(662,609132393755537921765214331030),(666,999917878962077846),(669,1013428127551529110),(682,1103503968993730758),(683,869299744127836317),(684,12545173129390964834357),(686,869291495843684413),(687,99136381775375726545518600),(690,76472970778817538450620616),(692,8523368657784919367830),(693,626472923923357118407934222493),(694,1787969188669833225),(696,105563720646689),(697,623989790105401180408663957557),(701,119688268305299409180672066),(711,9334903781686459678748),(713,71335183682464945920147630),(714,119688342092277903713206338),(715,1035953272043544681),(717,1062972121566273712),(720,1135030265627795540),(721,1013427027637182623),(723,423386198426517526),(726,139102583849032),(735,9334921792243591536797),(737,1121530462735098057),(739,1062977070509138065),(740,544992736026484767),(741,4990042280206309504225031536951430),(742,571997517012227921815161610304),(745,37783433354946639397535773),(747,65289853518026862714994752),(749,1139538262832316561),(752,4611933745546099154973),(756,1139531116745236680),(758,1135037413527748780),(760,8191210140077751648279),(761,138552828133500),(765,41543324325933486137112978790833889414),(766,84936373348858888844812341),(767,107598382910851808959635501),(768,4464598511778985189444),(769,604180029024783594414740267140),(770,8523409190731657134287),(772,626429095676337548451692060689),(773,1062977070777794724),(775,4464580474287509905446),(776,30225580658762184805892100),(778,129661205255272507137081366),(779,4612068869479248314397),(781,16980566252),(782,1139534415481471191),(783,819742003734659205),(784,16711688244),(785,16913006713),(786,1121531562515169481),(789,123314344747336099095494722),(791,126039851594060299825225796),(798,9224371956382669398163),(801,123158188253309),(802,123709756727497),(812,1139544862184235201),(813,9224371956382669693087),(818,76469022671121025300201525),(819,1116962534630105175),(820,4685864840878847598623),(823,74357498236005666696560809),(825,8560262142083443769477),(826,1589821251701178373),(828,1639378441399271468),(838,131407076188334),(843,1648378493358686254),(844,841883855432596268745663037472),(849,136904768676053),(851,68009752068149049088393352),(860,3800484190580992712726),(866,1909593318791725106),(893,9076798002144061571207),(900,1013428677844271263),(903,9335174033409236967624),(904,262474421489161483201370275844),(909,1139529467276435661),(914,13023838211936069525533),(925,16980476092),(926,8449590689239293116622),(931,4685864854622742921247),(944,841883855432555732500256227360),(945,1751936540138848260),(946,153938137980950),(947,1769950938648330244),(948,1787965337157812228),(949,9335174023512558469308),(950,15384953880132746133523),(951,1823994134176776196),(953,13134568226422340083780),(954,229254349103172),(955,74357129233564148096352388),(956,138555176788092),(957,3547445),(958,657599221734514753),(959,12483698857),(960,8302007725043858710583),(963,136352394838070),(964,1139528367697477686),(965,1751958533056086060),(966,9187491964187369340992),(971,3514649),(972,3547417),(975,1139536614907257008),(977,3416349),(979,3514653),(980,3547421),(982,3514655),(983,9335065931620386021460),(984,4685864854622742945823),(988,3186983),(990,76473745596118427051294889),(991,954868682642432084),(992,7121298993149788815517),(993,1139537714687090857),(994,954868682642661460),(995,1783483730447679532),(996,7121262956101197283358),(997,1819512527466643500),(998,869299194304897169),(999,14942340130748496445506),(1000,31133049917344037193621526),(1001,9335065928324669931654),(1003,2531609),(1004,3449141),(1008,1139516820275060893),(1010,3449143),(1013,3547447),(1014,4501446951832616607794),(1015,9076843046387410395302),(1016,7969952822025367494789),(1017,139101979811997),(1018,116561655931021),(1021,65894316409826377138217092),(1022,7084207323526202384505),(1023,30225949719762040749342724),(1024,626461740326408911024217202788),(1025,8523368657784918950023),(1026,139103590449321),(1028,3210116313280722427957),(1029,8302007728900270465183),(1031,8523413693780588830886),(1032,3514697),(1033,1878068121400131634),(1034,1945622115810689074),(1035,14610298737421724516418),(1036,1927607717301207090),(1037,1387247788820561973),(1038,1031448024021803144),(1039,119860593524904),(1040,1026940575633997924),(1042,1387144423049437213),(1043,3449173),(1045,1139538264443338916),(1047,1031443076219117701),(1050,3514711),(1052,869299194304995488),(1054,11275280481),(1055,76170628674970787597508732),(1056,981897982156275784),(1059,3514721),(1060,954843394345042004),(1062,864771401797632064),(1063,1134987379439861884),(1066,3481957),(1069,3383655),(1071,3137895),(1072,3481959),(1073,107603732844937204911063108),(1080,80273342496894),(1083,963850593599782998),(1084,972894631594852533),(1085,819735405523927094),(1086,1860053722890649650),(1087,1035947774888738918),(1088,1008886589873487968),(1090,30830043577577798159613956),(1091,7424248318090267605799171332358214),(1098,1117012568181407864),(1101,35737819324447),(1102,1117020816195649608),(1103,8560320698774204096645),(1105,3383679),(1106,1139541563179573456),(1108,128108607766600),(1110,1117015861414043768),(1112,139104597410011),(1118,11437553318590417379350),(1130,869283245211238428),(1133,153936527368209),(1135,15385134050509878386741),(1141,136347764326487),(1149,1400649722829725704),(1150,711649014467035166),(1162,123709555220625),(1163,136903627808937),(1164,9187550532977523703905),(1165,14316060564863114977284),(1166,1031448024021876937),(1167,9187491976835109216406),(1168,972894631594729605),(1169,1108012515215138985),(1170,15384967400829850394653),(1172,75264118746180302954217619),(1173,123709488226505),(1174,4464580486932766097461),(1175,1139540463600345245),(1188,15385039467770274086965),(1194,968361341193584766),(1195,544992733543440434),(1202,8560320698775210991749),(1207,9076798003793396162710),(1220,8302007721203017785480),(1228,8301994210404135673992),(1232,70126147096801536703266948),(1233,1116998269227999352),(1235,138546921611329),(1236,7932955736241568268438),(1239,1026930674659663941),(1240,1139538264443093156),(1242,1139529467276443844),(1243,1026930674659958889),(1244,136904701575381),(1247,1116972980930379896),(1249,8412616104406569263134),(1251,8412616117600708796470),(1258,8302003224201131188381),(1267,169876694155272),(1275,76473634987714876359909533),(1282,99135754568056224639754248),(1292,1135012667737448512),(1297,1139541010806202527),(1299,1035941177416278183),(1301,32040297616812779986280454),(1306,1540282755446382614),(1308,3416421),(1312,169328817659957),(1313,3383639),(1314,123709957578897),(1315,3383607),(1317,1265545583842967574),(1318,279253417023766550),(1323,1013428676904345745),(1325,1540282755446104086),(1326,1396149973036736534),(1329,136905574113496),(1330,9150553421901131186296),(1331,1387144422915194909),(1332,1387154319325175837),(1334,1067469668241670228),(1335,134702322122872),(1337,9297884160865784561694),(1338,106115691282591),(1339,13208364209916567396422),(1340,8006751685094735937600),(1341,3800443658184346378295),(1342,9150310206077084893214),(1343,2531613),(1345,123709958062281),(1347,7674633752569565028488),(1348,1139547611433074904),(1349,1121531562716569813),(1350,1121530463137759433),(1352,2548021),(1353,3416405),(1354,3800421137435417001991),(1356,227806659927749087301925576716),(1357,1387164214124494853),(1361,12986944727088527310875),(1362,106115355779241),(1363,972894631259349140),(1364,123709555286176),(1365,169328482099236),(1367,16980418748),(1368,139104663568468),(1370,262470492037476332793191841836),(1371,123153423269953),(1372,139104999874748),(1373,864791189852258327),(1374,139104999710901),(1376,703226416096657554195989348364),(1378,138546787590209),(1381,1103503969194827933),(1382,139104999612573),(1383,1139544858761240750),(1384,1139529467276443796),(1385,74357461301979076927676551),(1386,3416373),(1387,16980222140),(1388,1040437078246555702),(1389,2793781),(1390,3136315825087020679204),(1392,31435797993682746101760036),(1394,3514709),(1396,586853704731496090487578239174),(1398,981901280825409620),(1399,11400358071124277542924),(1400,186922681532467),(1404,16980476083),(1406,1139538263033618601),(1408,279253417023799318),(1409,85838345315539250143535116),(1410,12545173125541533229092),(1413,11437553318590417354790),(1420,3137847),(1422,16912425025),(1423,139100905971886),(1426,11275083841),(1429,1396149973036736550),(1430,139100905914525),(1433,571987392802848799),(1434,954875284611965093),(1436,1531277205324840989),(1437,100066162040855),(1438,12886278241),(1439,8412616123095850721344),(1441,5132053812775654698786604252184745),(1442,138555176222784),(1443,591805464962424588981524570308),(1444,1139538264443338925),(1445,123158188204128),(1446,9298230997419579539660),(1447,130857454641328),(1448,28412966863738020437475350),(1450,113260906135695),(1451,8523404687681584226503),(1452,12618144960200697258015),(1454,12885925985),(1455,66527433064456),(1457,27917549576),(1458,139103590269085),(1459,136902083084340),(1465,8412616117598292582454),(1468,1026930671908069381),(1473,572010482681421855),(1474,18791604256),(1475,92368641007625),(1477,1117002668415320073),(1478,105565935476894),(1479,136904701681880),(1482,391859901523484704),(1483,26297162157928486757777430),(1484,1121523316177813670),(1485,414377900465455126),(1486,1139538264174731440),(1488,15348159487672958091272),(1490,9076811514592278274246),(1493,423388948346871830),(1494,102767107283366575700852800),(1496,123709958062287),(1497,8560302678878136598664),(1499,1013428677173125280),(1500,2924825),(1501,1013428677844263072),(1502,123709555318944),(1503,1013430327178879136),(1507,139105000005820),(1508,1135023662853726292),(1509,9076843046387410083975),(1510,589329584920792349826102902918),(1511,73753035317191151377784965),(1512,1071982620496699568),(1514,8302021240249378193558),(1515,1040457422433992870),(1516,100063947726902),(1517,1071984269764190384),(1522,1040449725718405270),(1524,139101174472878),(1526,9298185943824139755625),(1530,3210026235790281318431),(1531,32039670540121858879045636),(1532,136354475253880),(1533,154487558414404),(1534,414377899525931016),(1535,436895897662758920),(1536,1878047778421571637),(1538,1139531116677685405),(1539,1139536613296578748),(1540,170428463505427),(1541,1531274456545402885),(1542,869299739899117598),(1543,153933775626259),(1546,8194856082979735404887902930714630),(1548,1261038134381240328),(1549,2576128490155799620174094440783916),(1550,76473561164710336339083428),(1551,9150589481488032718968),(1552,981897982156210240),(1554,119860593524862),(1557,37480722203628425615786021),(1558,58337607564905673344139280),(1559,1040453574143418569),(1560,129757942767783),(1563,139101979844796),(1564,841831266974935055394060419076),(1567,18858582120),(1569,13134568226422474448964),(1570,37480722217145821701881900),(1571,76473118285205137123434641),(1573,107598235323386772811522116),(1574,66527433064470),(1576,8781695141208057897161),(1578,8560194582591139094664),(1579,139105000128621),(1583,125359358943332),(1584,31435797993673398306619428),(1586,1026926276680384609),(1588,12953534641),(1591,1040449725315408017),(1593,139103590424733),(1595,981902380337037398),(1598,7969961829224622252167),(1599,14905446626656480772125),(1601,614083549412826601206813065336),(1602,139104597270716),(1605,1026935627428962436),(1606,869299194304913553),(1608,70126220906306276918108296),(1610,14094388902452215398462),(1611,1008892084880941089),(1612,1135043454063018081),(1613,139104597057710),(1614,109957672927297),(1615,139104596902045),(1618,100062068219958),(1619,105561505669184),(1620,123709958037705),(1621,8412697195593711812805),(1622,105565330874422),(1625,9076820523440733208726),(1626,1121530462063993028),(1627,1139528917520589001),(1628,139101979713693),(1629,8228216242957416915008),(1632,70126220933327874010955926),(1635,574473094970082794893887996036),(1636,609136625549358428175966994566),(1640,65289669010057028514799751),(1644,117654254436417),(1647,963857187447693335),(1648,1396151622304153631),(1649,1396161518579933215),(1650,1067478469435760772),(1652,12101960372664677203976),(1653,11437445232199360462895),(1655,421967749342159459622661963987299036446724),(1656,1860038328989499447),(1658,1531279404817883141),(1661,153933708501014),(1663,1035950524204638342),(1664,4706083596715148973401333604860080),(1665,16980590821),(1666,16980418779),(1668,1044961021591658672),(1669,105561505865792),(1670,4990042280206309504225034221305990),(1672,1035937876733272169),(1674,1044948926493753519),(1677,1121526065091354820),(1678,9076770979996407218326),(1679,1531279404817883209),(1682,1040455223679312073),(1685,1139534415213011077),(1688,1062977070509400240),(1690,70125999545369695016329352),(1692,186923352809557),(1695,270245118056071190),(1696,1098997070630109317),(1697,126035202730823648683679797),(1698,1396149973036736543),(1699,1121515068766961797),(1700,1387177408264028189),(1704,414377899525931030),(1705,436895897662758934),(1708,8560262141533687939208),(1709,1396185707164639263),(1710,1531277205324726301),(1711,1121530463204942039),(1713,12618036865013211799574),(1714,107598235323386772274618404),(1715,123708950970527),(1719,16912425057),(1721,586846752337617685906125824068),(1722,20871848040),(1723,123709554950289),(1724,138555109081185),(1725,972894630990553221),(1726,123709958054089),(1727,16979435581),(1729,1387177409069375541),(1731,11364333897566136999986),(1734,153933574184968),(1735,188022595969055),(1736,123709957603473),(1737,1013431975909269661),(1739,68009715161149554038136982),(1740,123153691910240),(1741,1013428677843878047),(1742,123709555335328),(1743,1013427027637182621),(1744,16980475965),(1748,123709957972128),(1749,139104060186781),(1750,1139547610493419735),(1751,1139548158973976733),(1752,1139534415213011140),(1753,74961259836229473207877752),(1755,9076770979996205965462),(1756,75264118773201901591314632),(1758,1121523315305422983),(1760,1013427028107010208),(1761,123709353959584),(1763,124826276807624029391740932),(1764,238056951439413),(1766,76473671881201374646018180),(1767,1139541011276013700),(1768,8523409190731656716435),(1772,8301899612812734611484),(1773,154485410684981),(1774,169328817692725),(1780,423386199433338912),(1781,1008926177124515936),(1785,999917878961954963),(1786,9335097462318624678057),(1788,571987392802840605),(1789,86871887847441),(1791,549710667369995835210221011076),(1793,864795044384989340),(1797,1396163717401862197),(1798,1540300897388216351),(1801,9076870068535266394151),(1805,136902083084342),(1806,9335052420825128099997),(1807,123153691705409),(1813,126450683093057),(1815,604186074354943536044875022504),(1817,1261048032200409105),(1818,1531279404348096585),(1820,119687567270473414545522717),(1822,1396151622304178207),(1824,846764701413228677),(1827,123709957996577),(1829,11275280449),(1830,2150098844510337046311130433110020),(1833,1076480171736342663),(1835,9334921800490532733085),(1842,138551351042169),(1846,1139531116745236676),(1848,1099008066954502340),(1849,270245117116547094),(1850,391846156621488160),(1852,123709957595281),(1856,1013429776953188478),(1863,139104127238318),(1864,270246217769025558),(1865,851210569699819542),(1866,12617964804669790674951),(1867,13134550211474074664996),(1871,1071980419862626473),(1872,7416428880081804624008),(1877,544992731597086742),(1880,12953042998),(1884,981897982156128310),(1885,123709957988512),(1886,702630817612669013),(1890,138546787393601),(1899,15975344274331910160431),(1901,12544240888116390019109),(1902,900825487114215496),(1904,1135043454063018049),(1905,1116958684795887703),(1909,169337474703413),(1911,1062977069167222960),(1914,9150598488138068525151),(1923,7121289985950399856799),(1925,20736819208),(1928,76473708581015495828766820),(1929,8302016732800721944648)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2712254 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a9a32ec54b154d 0x1d2c4ed466d8566 0xa7c35b467193b2 0x1aa342c63f0cf6) (w 0x1bc464d406b8046 0xc143a889408d17 0x1a4e182894f0762 0x27c2353c02313dd)) (q (w 0xc4449946a98046 0x1f0c2628d028d63 0x1b3e3a7896c8d7b 0x14f236bc33b1bb9) (w 0x1d344ce40af815e 0x1b862a3861c8dbb 0x28221f4c3e90015 0x387c4c846e581e2))) (q (q (w 0x1be627a89348def 0x140a382c74f13d9 0x25ec5b9877316e6 0x134626885e28a07) (w 0x18be095862f0f25 0x23923a0c3d9103d 0x1b923b8c8e30216 0x1d3c37247739c3e)) (q (w 0x24cc18886ce8f1f 0x2614184894e8d9f 0x1e2407886cf0f6b 0x60c37e86471516) (w 0x1b9c36780f08f13 0x191c3da87891abe 0x13d407846cf8306 0x2a2c1088789926a)))) (q (q (q (w 0xc1c32381830dfa 0x36b43c447b58612 0x191c0c187b50a8e 0x3c23c4c309060e) (w 0x1d3c03147b58e9e 0x1f0e6af85471b5a 0x32b2367c7890d9d 0xc243c4c6cf0d62)) (q (w 0x24d459286ce8fbf 0x1b3e3c483070fbe 0x3922d6c5ad13b1 0x6023c4c69b082a) (w 0x42c06981818eb6 0x201e18780128fbf 0x29043ee839f0201 0xc444cf83450136))) (q (q (w 0x4c08580d30d9e 0x298a080c30f13fa 0x4044a7439f8dda 0x1bb63658a8c8203) (w 0x46c419c2070fdd 0xce41a188f1193e 0x124c6028c249077 0x23c415885db1222)) (q (w 0x357446980f50c56 0x236c3b281511a3e 0x25243ee879315ca 0x285c4d7883b1482) (w 0x6ec51886e70d7a 0xba400186fd0eb6 0x267c32781011452 0x1b3c4ed894f0622))))) (q (q (q (q (w 0x35dc0e688f08c57 0x236c28388d30b1a 0x25243ee879315ca 0x18c4cf83451482) (w 0xc4450b89af05ce 0x282c27f854700fe 0x404367894f0c56 0x18e4a7880713b6)) (q (w 0x2a344cf86e7134d 0x40403185490622 0x1e5c60c89108c57 0x234c3ee8dd1036e) (w 0x1a40378a4110e2 0x19cc229834500ae 0x1414740899f1462 0x18ac5058d250622))) (q (q (w 0x1934367830f0026 0x404031840f0a92 0x141437680468a0b 0x18c2a486cf05d2) (w 0x108c10640638202 0x1416188894e8203 0x32d2315c54314c5 0xbec50547658dd6)) (q (w 0x1a8c54589fd05f7 0x18c4f686fd0c8e 0xca031c505133e 0xffc29040338076) (w 0x394c229403b820e 0x18a083c45101ca 0x1d5403143ff8e9e 0x14163a6806288a7)))) (q (q (q (w 0x237c0eb857b041d 0x75e17480031526 0x4a2bdc74f1321 0xf3449e439f873e) (w 0x133422a483b9276 0xb7616e867288ab 0x12fe26484bf1841 0x1142266c0fd19bd)) (q (w 0xf0a209c4131796 0x13c08346738016 0x734268404f808a 0x17dc42a86c4820f) (w 0x2634085898e89a3 0xc3c1ff89348d8b 0x151c4c748538026 0x151c4a048659322))) (q (q (w 0x214c3728023127e 0xc341cf8013061e 0x18845b3439f8026 0x219e007867290a7) (w 0xe7c031875510a5 0x16662cc8062873f 0x214e2f9854913b1 0x214e429854f13b1)) (q (w 0x1c8c2d6855113dd 0x32cc48c45ad8046 0x8343aa898a90d3 0x151c2a489cd00c6) (w 0x240c1b385f090e7 0xae46ad8b2b05e2 0x220e3aa898e8be3 0x1d54446c20d131d)))))) (q (q (q (q (q (w 0x8c03188730b5a 0x21ce188893e8b5b 0x8c441c8830046 0x1e4c2058200912f) (w 0x6c41af892504ce 0x792133c2e90006 0x1a044918c770b66 0x70c4978c9f1ace)) (q (w 0x3ac07c82670ee2 0xdc445e8b0b1812 0x8441e6831110ca 0x225c4f7854d13ba) (w 0x1bf43098d5b1206 0x16b421186e70572 0x1b3c1cf802313e2 0x1dc44198c9e83cb))) (q (q (w 0xce44328a690236 0x252432783111c6a 0x27bc2a689dd0422 0x27c42d686e70dfa) (w 0x2a4c56a839f0046 0x8c0f287e31106 0x341403841e580c6 0x175402984ab0817)) (q (w 0x7942d684230aa6 0x102e20581e48bab 0x12a42538e130be1 0x7e425785f0894f) (w 0x291c2538b990c4e 0x1ce419c8a410faa 0x1b3c17486fd01aa 0x8c32085eb0dce)))) (q (q (q (w 0x240a06ac39f059e 0x6841898b330392 0x1a843148053040e 0x102c06a871f0482) (w 0x2d2436782e90baa 0x154c03186410bd6 0x8c0f285ad0846 0x14e37e839f059e)) (q (w 0x14c34386bd1c5d 0x19042f586e71692 0x14e0f2839f059e 0x14c2a6823f13dd) (w 0x23e2029c02303ca 0x1af409740d59706 0x151c3df89de83cb 0x24f211fc0530a86))) (q (q (w 0x150c11f840b8622 0x288c646423f80a6 0x1dec52083390e76 0x23cc5ff882d170e) (w 0x250c2c183cd1a3e 0x235a253c1b31666 0x16b436784a7052e 0xc441cf823f03ca)) (q (w 0x14c2a383111282 0x129e5ab89f6852f 0x301425382f31bd5 0x3e41338b0a894f) (w 0x249452687e301de 0x241425388e70362 0x184c4c883711136 0x2bc11742678572))))) (q (q (q (q (w 0x32ec61081dd09e6 0x31bc15885db05ae 0x20b43aa88bb0ef6 0x3574075805700c2) (w 0x191c15c8d5317fe 0xba418983cd04ce 0x150c11f8297059e 0x1b9c2d680530a8e)) (q (w 0x2be37e86cf073e 0x30845ab869b10d1 0x150c2a386fd1976 0x1e5c06544a78c8e) (w 0x7e445d82f10fd2 0x129c3c48c6f01d6 0x237460282f31842 0x191c02985ad0572))) (q (q (w 0xb3c36782e90626 0x1d5406a80af073e 0x1b9c37e83cd04ce 0x14c2a185470b5a) (w 0xba414b8313047e 0x2be1cf82cf0d9e 0xa5c0578c6513fd 0x14e0f280530a8e)) (q (w 0x17c09587d71535 0x32e0798adc815f 0x1e5c09340d583c2 0x14c03140f38fd2) (w 0x7441ad85e280a7 0x8fe0e48d9a83cb 0x17ca029c05305cd 0x3322133c05316ba)))) (q (q (q (w 0x1b3c17483111b7a 0x104a14bc64d0dfa 0x18b2173c00707ea 0xb9c664835b843a) (w 0xba45c78a8d0dd6 0x104e32686fd0d9e 0x14c2f982670af5 0x14cc2dd8118894f)) (q (w 0x2c03184a70ad2 0xa5c2098cc70012 0xba419b81950942 0x1bac17386cd0d9e) (w 0x1bf43268b8f151a 0xb9e3218062852f 0x28aa19bc0530be6 0x2974093826f0072))) (q (q (w 0xcfc41b87eb0f32 0x202428f8b970692 0x280c4ef80fd09c2 0x99a209c2b913de) (w 0x8344c642678732 0x104c211818104ce 0xfdc20780530be6 0x99e30986cf073e)) (q (w 0x99c253c75b1119 0xfdc20785f30826 0x184c54686eb052e 0x108c02986cf073e) (w 0xa5e25389ee84cf 0xcd2133c6ed04cd 0x1bac19b880f043a 0xc4c1338a8d0d96))))))) (q (q (q (q (q (q (w 0xe7c16786cf05d2 0x115210ec423041a 0xffc078426780de 0x2d41c8431380a6) (w 0x202452087d5148e 0x290c08f40b58572 0x2eac41688230fd6 0x3f405a872b0a02)) (q (w 0xc4c4c6898f09c2 0xae437e8a8d0d96 0x874078864d0d9e 0x47e4dc839f00a6) (w 0x298c365835b008d 0x349416e89b9198e 0x1bf408f840f171e 0x87432686cf05d2))) (q (q (w 0x202449f40478202 0x83453c4101927a 0x204c393809a823f 0xad42f282ef0fc6) (w 0x14741fb84990c5a 0xae437e86130a3e 0x14c02388530c9a 0x3f40fc839f0846)) (q (w 0xcfc515421d8d9e 0x9bc16b8a4103be 0x20dc3f5877b1c16 0x214c15c8613043a) (w 0xe7c2118053008e 0x141420942b58d9e 0x15242a785510c26 0x108c029804710a6)))) (q (q (q (w 0x20c2189c6cf073e 0x10c10e82b50946 0xb3c36782e90626 0x154414b421d873e) (w 0x14c02388530a92 0x162401942978846 0x140469c84a3024e 0x2a4c07e82cf05d2)) (q (w 0xcc2cc89de8067 0x1f8c3f48797106a 0xc4c10e82f116a2 0xae4309829701fa) (w 0x153c2a886cf073e 0x108c029804710a6 0x18c3a7811e8067 0x1c2c019829709c2))) (q (q (w 0x108c029804710a6 0x154428289de8067 0x14c02388530a9e 0xc444c8411f8846) (w 0x27fc2f580b5068a 0x1bf408f81811282 0x214c2a8864d0d9e 0xe7c2118053008e)) (q (w 0x262a019c2970066 0x1d6c1288061041a 0x1e743c183250e5e 0x3e400b80050ec6) (w 0x2c0c0b180f501de 0x1e9c450812b024a 0x161c3ee877b0f2e 0xba40018d490696))))) (q (q (q (q (w 0xe7c01986cf0572 0x165403140478366 0x10a41e482a70ba2 0x4ac092850700be) (w 0xc3cb8ae5108e 0xcc4ec86cf05d2 0x1de205ac053144a 0x1f74533899d00a6)) (q (w 0x11c4f58583016a 0x14c36782b90366 0x151c6cd40b5873e 0x47e4ef89dd1202) (w 0x8cc19182011655 0x1eec12881650272 0xa9c3b387850f36 0x174c33b8d1b16f2))) (q (q (w 0x141c35d84e3078e 0x68408f858d0c2e 0x4ac07a80ef01f2 0xc30983ab024e) (w 0x291c1a5803305d2 0x2b943d387970faa 0x2d43728d490fba 0x1b3c1cf82b900a6)) (q (w 0xc8c4428b2a823f 0x58c3cd81390466 0x3d407c8123054e 0x291c1a582e90006) (w 0x35243ee87a70faa 0x9bc44241238572 0x48c1788a5d0072 0x141c27184e50036)))) (q (q (q (w 0xc309858d0c2e 0x2b943ea8a4705d2 0xe7c15c8d490fba 0xffc4c641238d9e) (w 0x47c091893d0622 0x2d602980b50dca 0x150c4f7411f9372 0x47e05a811f0a9a)) (q (w 0x47c029804713f5 0x11e05a86eb0c56 0xc4402984531339 0x141402980b5929a) (w 0x2ef46ce881e823f 0x151c091c1cf177e 0x596188894111ae 0x3762100c3ff11b9))) (q (q (w 0x8762ee81a11666 0x308459981070ae1 0x8742db85b111f2 0x298c36686050e9e) (w 0x8042a3839f0d9e 0x18c0b280530dca 0x14c17386e48403 0x11c08f81650402)) (q (w 0x27ea08fc873008f 0x47c4c7805307fe 0x3c2c6a44047808e 0x5960d18e90823f) (w 0x2d437242018696 0x8763a680b580a6 0x2b9409381210a3d 0x204c40c87991062)))))) (q (q (q (q (q (w 0x2a2c4f284e1102a 0x1bf43358a030c8e 0xe7c36780fd0572 0x85c10c4121808e) (w 0x1fd41cd80910836 0x1adc05f80bd0d36 0x50c15884db0d6a 0x145c0198053127a)) (q (w 0x15c37e8a8b008e 0xdf41a48a2a80a7 0x382c1788a4106f2 0x14c30a87e90fba) (w 0x49c092805b0342 0xae417480030c26 0x11c1cf86cf01fa 0x2d438b821d0242))) (q (q (w 0x102c4c6405380c6 0x3a542d281d68123 0x2442708e35146a 0x2a4c5238a4307a2) (w 0x2a2c02987930f22 0x1b3c07e839f0c26 0x18c38b821d0242 0x14e02386fd016a)) (q (w 0x14c048c0dd0c85 0x191c05a8063043a 0x2fe1068edc80a7 0x18c05a803300a6) (w 0x23fc3a389c880a7 0x1fa41e888f881bb 0xba400186150e8e 0x50e3e280fd0572)))) (q (q (q (w 0x1c5c2e281210816 0x2a2c15c803301ba 0x2d403180530dfa 0x75e367839f008e) (w 0x75c3a3831111e5 0x2a2c06e81210286 0xcc15c86fd0b8a 0x1c5c1cf86cf008e)) (q (w 0xce02980b500c6 0x2d4031874d0121 0x27f2019c6470066 0x338408889110b6e) (w 0x11e5208a910572 0x74c74f85b905ed 0x33fc4cc806f0452 0x370c0b6825b1c06))) (q (q (w 0xfd2029c50f0e72 0x1cd46818bb30d02 0x1294210800700d2 0x1b4c36a80531686) (w 0x1b9c6d687130da2 0x154418786610066 0xc24023898480a7 0x3c41878013068a)) (q (w 0x1c143a7820d00a6 0x11e106805301e2 0x25b44c78de91319 0xc241068591008e) (w 0x2f42031c6611abe 0x12ac0ca89890452 0x24626a8465094a 0x154426a84bd00c5))))) (q (q (q (q (w 0x8e42f68d3080c7 0x2d3434680b58502 0x356a06ec4d5032a 0x25b44cf8dd911f6) (w 0x16dc0e98157008e 0x3a845a3826700ae 0x8f469881f70916 0x1a3414082870472)) (q (w 0x68418780130612 0x1ba406e85231552 0xcc106805300c6 0x11e26a85510cc2) (w 0x1ad413f82291765 0x11c680412189aa 0x1ba409082f70502 0x1984019809100c6))) (q (q (w 0x83402984d50aa2 0x48405a82f6808f 0x12941908069103a 0x1a8c0bf86d519fe) (w 0x14c02386eb0606 0x83433080330aa2 0x1b94033870e808f 0x19842e28a8b0e9e)) (q (w 0x834023898b13b6 0x36b43a7857280a7 0x25cc00981111396 0x276c3308309061e) (w 0x14c4e4820d1316 0x42c3da4063808e 0x272403185471396 0x11c4ed898b00a6)))) (q (q (q (w 0x2fc0784047841a 0x27242a389cb0216 0x262a029c9db0a9a 0xc444b980130222) (w 0x2724031c309061e 0x119426182aa8123 0x1fc6d6855509ae 0x2444e586ff0cc2)) (q (w 0x17bc02980470066 0x18c27f89ca8123 0x18e4e48091139e 0x2464ed83111db9) (w 0x1ec2ec871b1e25 0x11c2e280910dca 0x2a0a029c06300a6 0x11e0298551008e))) (q (q (w 0x207a031c6ff1749 0x151c2568bbf020e 0x1bc42fd850e80f7 0x2e1c50240918e3a) (w 0x16ec32d40b5916a 0x1e2c48d40bf89e6 0x7ec41d83cf0fba 0xd245cb82c10c2a)) (q (w 0x40427082f5067e 0x251c49b893d0422 0xff407e82b90846 0x1c643e34101927e) (w 0x1fac42d887d04d2 0x20b44118829054e 0x2b8471a81df03c2 0x24dc2f386371076)))))))) (q (q (q (q (q (q (q (w 0x24f415c8423128e 0xcb423a8e348223 0x1e443ca8a9310b6 0x48631b85e70f26) (w 0x10d41fd84b717ed 0x15fc33c41438862 0x28e468f83330b02 0x21b40a1880d1526)) (q (w 0x49c08880f9054e 0x77c4a389370242 0x179c15c8c6103c2 0x18dc49e84231076) (w 0x1cb439d894c8223 0x141c19983390cee 0x18dc5498a391292 0x107c1348c7e8243))) (q (q (w 0x4c07782b91482 0x216c183830d0d62 0x20a43f587990ef6 0x354c02d882d1046) (w 0x20ec2c18bff1a3e 0x108c4a38937127a 0xcc4a28637129e 0x172a0a1c1b3041a)) (q (w 0x102412d8d470c06 0xcc40f8db90a1e 0x150c27686ff0dce 0x2d20abc023127e) (w 0x149419c83f7191a 0x2b5419685bd05aa 0xd9c3c987950232 0x29340928009000e)))) (q (q (q (w 0x55c6db80eb0c06 0x17a40d989330572 0x235c183830d023a 0x1bfc2b584ed0a86) (w 0x25042118023127e 0x18dc2f7894d0dce 0x2d61068033128a 0xacc646808114e9)) (q (w 0x32c5c388f303ba 0x4c15c81111706 0x253c183830d0d62 0x20ec01989450c6e) (w 0xd74106893d0846 0x250405a814311ae 0x4bc4a140b5929a 0x25043a6894d016a))) (q (q (w 0x4bc16f40b5929e 0xc3410684230a9a 0x356c11f88f28223 0x250c1e681210fc6) (w 0x84408ec54709fe 0xcc4a28111127a 0x24cc05a894f041a 0x4861868013060e)) (q (w 0x251427d811d0201 0x2d44a7820d0066 0xc3400983071266 0x2ef404e881e8203) (w 0xe6447983cb0a4e 0x2eec5de881e813b 0x235c091893e823b 0x2b5441a8d4916b2))))) (q (q (q (q (w 0x2746ad87e30fd2 0x2534080893d0a9a 0x24cc00982b90242 0xcc4a28307061a) (w 0x27605a894f041a 0x2d63b787b708b5 0x4061ea81e118c1 0x20e0e582b30105)) (q (w 0x2b2090c05f024d 0x1d2c18e412381ea 0x2744a5894f127e 0x50e2a285e2825f) (w 0x8920abc12f09aa 0x32a41b785b10e82 0x207a0bfc4ed123a 0x6444a6861d04ea))) (q (q (w 0xdfc319817f127a 0x13542a2880b11e6 0xec4499894f025e 0x235c0d0809d1296) (w 0x252a0bfc157039e 0x3d40bf809d189a 0x2744a583b11266 0x13542a2880b11e6)) (q (w 0x24ac0ab81a1025e 0x3b6c16b412f825e 0x224c3bd86c10d7e 0xf8a0abc88b1526) (w 0x4a0bfcd110576 0x73403d40df81be 0x64604e86f880f7 0x5b414e86031251)))) (q (q (q (w 0x32dc61b8bbd05c6 0x1b841de85b5103e 0x25346d88d2b036a 0x24f437584ed0322) (w 0x29da0dac5470066 0x1acc347874910be 0x12440b781d3035a 0x178c1f987150e3e)) (q (w 0x1c1ba87350e76 0x10744798681099e 0x247c40f859107ee 0x24d46db85370a72) (w 0x18cc37086e7013a 0x251437f85471512 0x5be27f89430066 0x20a442a8c570665))) (q (q (w 0xcc4a286e71c6a 0x18cc26f86db1276 0x250c37f85471512 0x228c64a41cb89fe) (w 0x6240d687910d66 0x23cc1ba88d703a6 0x30043c941d7926a 0x32e445a80131c66)) (q (w 0x16442db81d700f6 0x176438a871f0672 0x1a0426787350e76 0xf34373809d126a) (w 0x3ac49d84ff1286 0x47427d81cb02de 0x207a03dc5470dc2 0x1b842a3807b063e)))))) (q (q (q (q (q (w 0x1b9c2e181b5129e 0x1ec0c8894c80f7 0x8c27a894c80f7 0x1ec04e8935127e) (w 0x1ec725894a80f7 0x19ec1f28e7082df 0x34440bf88010dea 0x144c61f863b07ae)) (q (w 0xf2c46b88b501ea 0x47449d81cf03a2 0x9c30e812f1266 0x24d44a7874b129a) (w 0x47603d894b02de 0xae44ab86331739 0xd5c1a8801318d2 0x24cc340873b0672))) (q (q (w 0x6840a8412f804e 0x162c2be8ebb08c6 0x24dc46b8087041e 0x2a4c6c98493128e) (w 0x1c34449888b0f32 0x24ec2da817f0986 0x218a0b7c0271266 0x255c44583391472)) (q (w 0xae438681571076 0x340c009894307ae 0x5bc40f871d157a 0x24d40138933025e) (w 0x24f42a2893b0ea6 0x1ec4a5811d0a7e 0x2534011893f129e 0x1ee03d894b0726)))) (q (q (q (w 0x47603d883d1281 0x1ec4a0809d1679 0x38a03dc11d1296 0x36c009409d859e) (w 0x386070801281b7 0x4a071c6f30025 0x7a4009411d8602 0x5be1678314825f)) (q (w 0x4a0bfc2e10025 0x29bc009419186c2 0x72e5668012836b 0x4a0ebcb1f0025) (w 0x1fc400940e981d2 0x7de55e801283d3 0x2682108c9210025 0x7d40094217859e))) (q (q (w 0x1ce167807283eb 0x4a10cc2cf1c05 0xb3c193421d913e 0x8d616782348473) (w 0x4a133c4470025 0xb3c04242758632 0x9fe43c8012810b 0x180a017c02f0025)) (q (w 0x1440094287859e 0x96e167825a80a3 0x4a0f7c1ef0025 0x2bc454d40138bae) (w 0x64582429787aa 0xf744fc429d8036 0x27a401989e28557 0xad60308d8c8567))))) (q (q (q (q (w 0x27ca079c0f305e1 0x3242167c2b30216 0x73c47642df8a8a 0x14fc276873c85c3) (w 0xb9e6bd8db285c7 0x284a17ac5b11951 0xf6450a81d50e96 0x16d42d88821074e)) (q (w 0x11c42768a171952 0x35ec06c84668603 0x754685899a8607 0x13b465b899d07b2) (w 0xc1c1d884b8861b 0xc3e7708a2e860f 0xf6418681d5163a 0xc1c276810f196e))) (q (q (w 0xc3465b8ac4821f 0xc1c1868759060e 0xf6418681d5061e 0xc1e18384ed196e) (w 0x151400585b11505 0xc1c276870703e6 0xc3637585c2860f 0x26fc3a5814d109d)) (q (w 0x31f41838871061a 0x43e087854509da 0x287c65b874b1439 0x24ac17a8154829b) (w 0x7540a68a1a82ab 0x894276815507b2 0x34720a6c15507b2 0x121a0aac41119a2)))) (q (q (q (w 0x77c099813110c2 0x68c58080e70fce 0x23bc1bf8d5b01ea 0xae431a874b121e) (w 0x216c42a819e8263 0x53c3ea87db129e 0x18d40988a3111e2 0x4ce5ec89828263)) (q (w 0x1182098c0030262 0x197465b8d7b01b2 0x13b419086c702aa 0x67e2a284c907b2) (w 0x7e68e801f0109 0xfdc09885b70129 0x32dc239810f003e 0xc84363830104fe))) (q (q (w 0x151426483d909da 0x7e0cf814d0cba 0x1d3c48685a31335 0x35243ea8a471ab6) (w 0x260417388ed0572 0x43c00f8a2d145e 0x55413f81d5196e 0xf6427683210d8e)) (q (w 0x7e32e85450992 0x7e00f85910129 0x14ec29a85fb0021 0x1b446a08085013a) (w 0x7c27685450d8e 0x4640c6852c812b 0x3a098c545085e 0x10442a2853b17aa))))))) (q (q (q (q (q (q (w 0x5342988ca8829b 0x350428583bf029b 0x13b42a281310d8e 0x25ba0aac01f021e) (w 0x14ec00885b1012a 0x151400680e90192 0x16dc654400d803e 0x36006809582aa)) (q (w 0x1ff20a6c01f0299 0x5344df88711b3e 0x3642a28d7b0dfe 0x13544ea414d801a) (w 0x3406c814d0262 0x3600f810f09da 0x442d8863d12dd 0x1b1c36481f3012a))) (q (q (w 0x151400f800d0a1e 0x70c6d4400d89da 0x2561f08aae803f 0x1cec6958dcf1b61) (w 0xbfc4c140d9801a 0x27ac504890f13f6 0x23e417f8140821f 0x1fea098c027131a)) (q (w 0x2fa430e8d9d186e 0x36c40068d2b0392 0x25dc47b896d0a7e 0x277a098c13112ea) (w 0x43c09889910d16 0x4c6182894c821f 0x260c4ce83b11411 0x34a087c10f0046)))) (q (q (q (w 0x4c44c140d38216 0x2b3a0a0c99d0263 0x2fa41d9808f01c6 0x250438580270f92) (w 0x1f245f48838829b 0x5040a68441004e 0x1dfc163838e829b 0x5240524155854a)) (q (w 0x16dc08a81990482 0x164c57e40a58d8a 0x25b44d48ad9043e 0x2943418af90d06) (w 0x25b4362811502aa 0x23e427d81411322 0x26540bb8992814b 0x18e431d8155173a))) (q (q (w 0x22ec0308b5f0c66 0x264405281a1038e 0x25b427d81410d8a 0x29649a898b11f2) (w 0x26a410a821f0a45 0x12fc339840f0dc6 0x25bc29a85370786 0x151409d853b1be6)) (q (w 0x16dc3838115014a 0x23e44b686c51322 0x43c27d8141029a 0x9941b9838106fa) (w 0x17d460040a586ce 0x33ec6268e730f26 0x2b44732410f8346 0x1bec05887770192))))) (q (q (q (q (w 0x266c381853f09da 0x34ac73240c98066 0x267c019899b0192 0x237408388ba8193) (w 0x30844c58cfb015a 0x2b6019899b11f2 0xcc4cd8db11431 0x1cec4ce4115933e)) (q (w 0x2e340e6874b0472 0xb2445d82fd014e 0x10c41e0805700c2 0xf9c6728c8b091a) (w 0x22444088115078e 0x17344c9863b0e1a 0x25b41fb89350412 0x3ac07a85391006))) (q (q (w 0x23e4006898b0e06 0x18142d88c210b6e 0x266c4cf84ed0a7e 0x1e6405640a78066) (w 0x16dc006870d1126 0x13b429f86050b62 0x29e05380331336 0x266c31d851b1325)) (q (w 0x16c405380ad8066 0x14fc302800d1316 0x3ac75540a789da 0x4c06f880311ba) (w 0x16c447c80ad014e 0x13b429f86050b6e 0xcc4cd800d1316 0x340c4ce40138192)))) (q (q (q (w 0xbf41ca874b0662 0x2f5c419852f0426 0xcc4cd87030bd6 0x25b4325899f0b6e) (w 0x2e7473240a795b2 0xcc4cd85710562 0x122408740ad8c96 0x237457c83390472)) (q (w 0x2bf417986810e76 0x192c05389931cca 0x2ccc56c896d099e 0x16d42d88c21015a) (w 0x26344cf85b711f2 0x4e019899b0026 0x26745ce829b04e9 0x266c32580130e96))) (q (q (w 0x16c4610899f0066 0x35f2009c9350b6a 0x199c51740a78b6e 0x2b545498558815b) (w 0x5ec0be82ee8193 0x19f432a8606821f 0x21cc4c7411587b6 0xd1439d89fa8277)) (q (w 0x21cc4fc41418672 0x5565fb8e34829b 0x2720a6c3dd0299 0x143436f84f112ca) (w 0x19541ef86f50a16 0x1a46ac800e82f7 0x13bc10b83c3022a 0x142c417827d0dbe)))))) (q (q (q (q (q (w 0x5ec32a83df0dea 0x3c260827a822b 0xbc1e1827e82f7 0xfaa017c3df022a) (w 0x7a20bdc17b0996 0xba0bec21d0dbe 0x4540be83df02f6 0x3664504402f8caa)) (q (w 0x45413f417b9ade 0xbe01784ef07be 0x45659d84cd12ed 0x5f6017854b02f5) (w 0x15040be802307b9 0x13bc433417d805e 0x19ec0bd418d89e2 0x152c0568a06833f))) (q (q (w 0x5f42a0854f13f2 0x2b44fc402f805e 0x5f601189f8815b 0x7560d9834b1ce9) (w 0x35a060c8050181 0x1440f740d789aa 0x18c203841c80a3 0x34a031c6ff0a8e)) (q (w 0x11b403141e98e9e 0x93c2ff40638066 0x84e0c8873a83df 0x9c210ac72d0a0d) (w 0x255c44981a30fd6 0x3d438681f10316 0x2edc61242178572 0x1662a2861d00b2)))) (q (q (q (w 0x30da10ec10b05f1 0x8943408d31075e 0x187422642258c92 0x2430f424f8a8a) (w 0x1a04495824e8013 0x93c28a8bb684f7 0x9ee2a2827b1256 0x9ec0a6c0230299)) (q (w 0x4540d08e9284f7 0x2abc08ac1c905d2 0x9f65d88d9d0b6a 0x1b6c27681150e71) (w 0x119413d827d0aca 0x1aa08acd9d0de2 0x14fc0be81150a7e 0x233a08ac1150a9a))) (q (q (w 0x2ccc0d081a704da 0x19ec14983ba84fb 0x1ea13fc08f0986 0x29f475d42938622) (w 0xa2c2da83990b8a 0x4340a942c7822a 0x2fa40508d970336 0x11b41d98e5706a2)) (q (w 0x43615780a18b6a 0x16d4163827d145d 0x54e14981150516 0x22403980311091) (w 0x8a404f813d028a 0xc5c1518221154a 0x1194050819d0332 0x3932018c5b90392))))) (q (q (q (q (w 0x279447189571536 0x3bc018838d0fc2 0xfb4174800301d6 0x1dec13d84650bde) (w 0x27b413485e7007e 0x223c44987eb022a 0x18ec386888910b6 0x432018c2b902a6)) (q (w 0x1fac0188a5d06ce 0x54c31d870d1126 0xc60a9806b0392 0x3302039c1c90219) (w 0x29740fc80eb0c96 0x105403983670c1e 0x1fac01889e3031e 0x54c31d870d1126))) (q (q (w 0x23c08a89010b72 0x85c0a9870b05d2 0x54c1cc87230c76 0x23a018c11513ca) (w 0x130c14f86b70cae 0x1ce4f0872314da 0x2262dc81c904d9 0x16fc0478aa50505)) (q (w 0x177c344823d071a 0x1ca04fcdab16ca 0x1c2c08a82e90062 0x1bbc13f403182a6) (w 0x54c38582e900e7 0x4362618df48143 0x28e42fb808706d1 0x55c0f087991526)))) (q (q (q (w 0x1c340f888931116 0x242c48389c3079a 0x11e46258154827b 0xf340ab81e10eea) (w 0x5164458a391526 0x28409e81c90709 0xc410e827b0926 0x1a6c5ed40a182a6)) (q (w 0x4f631985970082 0x18cc31d8801021a 0x4360a9811504f6 0x62c46581a104d9) (w 0x28408682170246 0x1c8c018821d0b6a 0x237a018c1530732 0x17dc27e83b70ac2))) (q (q (w 0x273c0ab81e11872 0x36ac04f80f90cee 0x171417488e104e2 0x8742da870b0926) (w 0x1fac0f882b912ae 0x222c51c8a931126 0x85c47f81c90e1a 0x4544e4815313a6)) (q (w 0x9ec01887230732 0x6bc04488be813f 0xe644e9821711fe 0xc413d81530e46) (w 0x38e461c4089813e 0xa7407782a70c22 0x2245af8c4d006e 0x9243bd8a93013e))))))))) (q (q (q (q (q (q (q (q (w 0x255c0f888931116 0xae417480030e1a 0x27240a989d30926 0xc608a827b0062) (w 0xc409e870b00e5 0xc613d82e902a6 0x8bc26d8b550cd9 0x49c02b807b055a)) (q (w 0x2c0445f879703ba 0x356c1bf81a70fd2 0x23fc07a86331666 0x1ce13d803113b6) (w 0x22631986e71abd 0x2b041bc80790f8d 0x221452387a71656 0x3bc15387d50fba))) (q (q (w 0x3a44520801501f2 0xce420c83c10e66 0x18d438189230d5e 0x99434e81af0766) (w 0x22fc53a89cf0b2e 0x4b4681824111c2 0x5246028e790652 0x210422b871d028e)) (q (w 0x276c04782af173a 0x275c03981c90b6e 0xc08589cb0112 0x274c319803105d2) (w 0x1045ce401584f6 0x187439e88410083 0x8c4e584ed0a7e 0x14c08840738c66)))) (q (q (q (w 0x2722029c07313ae 0xc413d8053002a 0x231c3cb82b4802b 0x29044748d910fba) (w 0x1ce419c835d075a 0x2e7431d88210e3a 0x18cc00a807b055e 0x37e44e140538062)) (q (w 0x19bc565814911d2 0x26dc19480530d96 0x5dc41085b108ae 0x18ec018827b0e06) (w 0x18cc03d82af173a 0x341443f4053802a 0xabc5ce80530b2e 0x18e4319803104f6))) (q (q (w 0x63a029c01500f6 0x1aa2029c053043a 0x104655406780ce 0x36c429f861d046a) (w 0x18ec03d805300ce 0x54319803104f6 0x286c262807a8083 0x33940a586370e6a)) (q (w 0x187411a88951426 0x36c4695853f0d46 0x21fa029c6330de2 0x3632033c8950066) (w 0x36443c988cf1716 0xd741d6894911da 0x2432039c7390672 0x2b2c0a488ed1bf2))))) (q (q (q (q (w 0x28bc03986cb0cde 0x1c741948a1b0e06 0x19c2d8806308ae 0x10402986370566) (w 0x2e7413d8031002a 0x284a033c633055e 0x1ea039c2591abe 0x104319807300ce)) (q (w 0x2e741f483ee80cf 0x1cd414f80c10e3a 0x18cc03386ef0cf6 0xc400a804100a6) (w 0xc440be401584f6 0x5603d8041002a 0x2914020c5b11129 0x69c47688cf0fe6))) (q (q (w 0x5340188b330346 0x23b46ed82b480a7 0xecc72b88cf0672 0xca42db8a751cf2) (w 0x19e0a6827b13ae 0x19c039c2af011d 0xba4029890d14fa 0x14e51783990b8a)) (q (w 0x19e373807f00f5 0x1cea029c14d00a6 0x224c3bd86811dd6 0x22602980150e1a) (w 0x1ebc4808d5b13d9 0x55c2fb408f95da 0x28e447f8907079a 0x1464507409f9116)))) (q (q (q (w 0x19dc04f821713a6 0xe64391873b155e 0xce44458a3904f6 0x1c34449877b1482) (w 0x3c1a04fc053002a 0xca439d85df0d56 0xce404f81c90b6e 0x1c34449877b1482)) (q (w 0x23c10e8053002a 0x1c3444987eb0112 0x5602980150062 0x2ef41ae80110139) (w 0x14fc06c843d15a2 0x3641d68d2b09da 0x14c00a802305f2 0xc2c03d40158062))) (q (q (w 0x27f200ac0150063 0x8c155405386e2 0x162c2004089900e 0x4ac68f8e3500be) (w 0x1e6442d881115ca 0x18dc42c885110ae 0x266a047c3cd0bce 0x27e21186c50f7a)) (q (w 0x108c01187bd13f1 0x359c2d98c768143 0x1dfc0e38e790bb6 0x33bc46d831b1186) (w 0x1f8c3c98ceb1812 0x27d417480030056 0x226c48185e70202 0xae41e680cb03be)))))) (q (q (q (q (q (w 0x8c4ee80530c6e 0xa2c01982cf0cc2 0x5404f80a101f6 0x10b40a240538112) (w 0x20443bd83cd1556 0x224c3f5803f1122 0x222442d82b90bce 0x8c1ee8052807f)) (q (w 0x226378829880a7 0x1ea04fc05300f5 0x1ea050c6330416 0x18dc19940c1823a) (w 0x3bc07c876281f7 0x49c01c82c4821b 0x1ecc3dc810d0876 0x42c4fe403988b6))) (q (q (w 0x194c60e410b93da 0x27c4e541118cf6 0x230a08ac6530cbe 0x1f743cb88db0b8e) (w 0x19ec40381411482 0x263c03d804700a6 0x1ea023c015022a 0x11c4bb80538612)) (q (w 0x11c66c89ee808f 0x4560bf876a808f 0x4ea08ec80700f5 0x1d40b34047808e) (w 0x4f6157807a8247 0x2202097c12f00f5 0x198403d41418eae 0x13e44588dea828b)))) (q (q (q (w 0xe844e6867b0dde 0x1a7c50089570c72 0xce415c82810d3a 0x37aa0a3c97907c2) (w 0xdea0a4c5bd0b76 0x10442768cb70122 0x52e15482628123 0x24320a6c1bb192d)) (q (w 0x6c447641538352 0x41634d810482ab 0x35120bbcc850b81 0x63e4c2817f9aea) (w 0x21320ccc4db0d69 0x1d3c43841a98efa 0x9c00a887a838f 0x85e48b807a8417))) (q (q (w 0x220210ec02310ed 0x21c4427820b0ea2 0xefc3b2821c8443 0x11ac2378221112a) (w 0x26fa10ec84f08ce 0x8c42742218eba 0x8842a189b48453 0x21346d888810786)) (q (w 0x21dc42783bf043a 0x198c03d421d8452 0x8a63a888708443 0x8a4440820b0351) (w 0x1d5443841a9909e 0x1b9c03d807f1102 0x11bc03881a9112a 0x8742358467109e))))) (q (q (q (q (w 0x1c4149884c80e3 0x119c23781a9112a 0x8c023407188d6 0x6a6165838680ff) (w 0x2fa105c7510ccd 0x16dc0a440bf8e42 0x20e26980828293 0x132040c3630101)) (q (w 0x3422f404d8d3a 0x33606780cc843b 0x221a067c61d03c9 0xa9403d41e58c6a) (w 0x8f6156807a846b 0x1ea12cc65700f5 0x194403d426d8c96 0x9f6182807a84f7))) (q (q (w 0x1ea13fc2b100f5 0x86c03d42838536 0x1be037807a8437 0x1ea032c06500f5) (w 0x87c03d406980d2 0x80e101807a843f 0x1ea103c20700f5 0x79c03d42098412)) (q (w 0x7ae0f5807a83cf 0x1ea036c06d00f5 0x8bc03d42238446 0x8be27b807080f7) (w 0x1d2c0384299937e 0xa763ad884c8537 0xa8e37f85490c49 0xa7603882930539)))) (q (q (q (w 0x26fa152c759137d 0x1bc62a42a989ee 0x8a444042ab8442 0x3ec10a89488453) (w 0x85651c8a93079a 0x226c47e85b70eed 0xa4c029884d10f6 0x1bfc14e88810a8e)) (q (w 0xa7414d89be853b 0x1214154429b90e2 0x73c5de8d9d031a 0x1c4a0c6c071077e) (w 0x144414ec6d5028a 0x27414c83bf0dd6 0xa74242418d831a 0x213415283bf0dd6))) (q (q (w 0xa620c6c071031a 0x8a40c6c18d0a9a 0x8a414989be8453 0x2204038875b109a) (w 0xdc4438418d831a 0xd1414d88770136 0x14c43d422980e2 0x8a6149884d0452)) (q (w 0x21dc03880010281 0x60c688490536 0x60008229137d 0x188442681c700e1) (w 0x61178001137e 0x49a038c5b9107d 0x391c26d88d100c2 0x164461f81419412))))))) (q (q (q (q (q (q (w 0x27ec07e86e5145a 0x28240388140831b 0x4844424071921e 0xb5a021c04307fa) (w 0x27620a0c1270032 0x77c0218a15005e 0x10e2f989fb1382 0x285474b847f0bf1)) (q (w 0xff438889d9005e 0x22142f989fb144a 0x1afc290888b1472 0x10144e0851d09ce) (w 0x22245218a5b0282 0x30fc38688930ef6 0x8ec0ff41c793f6 0x10c3e5812712ae))) (q (q (w 0x14843f58a25038e 0x27043b387bb0ede 0x290c52d8141080a 0x1c34449877b1112) (w 0x1ea021c9fb187e 0x188a0e3c20904da 0x135416f41ff84fa 0x9c40ae84968453)) (q (w 0x21c0868763024a 0x8be24b876e82bb 0x8ee29e84390a6d 0x2a8c61c84290ffd) (w 0x143ce813908ba 0x1f214cc0c3006e 0x165411885d1096a 0x2ce42408bf70532)))) (q (q (q (w 0x1e0c3ee8ae51aba 0x4243b187691482 0x3243c9812b006e 0x290214cc0c30e4a) (w 0xa64084816714fe 0x3243c9812b006e 0x1b0c54c40378186 0x6400d801705a2)) (q (w 0x209c3ec8448802f 0x5c01b81630f4a 0x5e06487930256 0x9cc34c859d0e91) (w 0x209c3ec8b2b08b6 0x1e843d28a471146 0x227450d401986fa 0x7e40fd8d1f00f6))) (q (q (w 0x1f945958611027a 0x31fc1be8347104e 0x7741a1899b0ede 0x165434a87488037) (w 0xde6ae84810ec2 0x7ec03d826d1435 0x1fac595813d03f2 0x6c4538037105a)) (q (w 0x1da4095805703ba 0x266c3b78c7f06fa 0x2b9401b401b8686 0x30e3ea87dd1146) (w 0xdf4061801b05ad 0x6e3b4876f18fe 0x1fac54988ab006d 0xa4c4ca40378fc6))))) (q (q (q (q (w 0x7ec00d80c38066 0xae41a180371656 0xd1c3e3837d0ea2 0x9cc3a4401b867a) (w 0x208c3f588a31656 0x11642b38761105a 0x6c0b0813908ba 0x1f1c1be879b0032)) (q (w 0x174200cc33d068e 0x1e142ca807d0156 0x11ec39f85d08037 0x1ea442281610036) (w 0xc94280882d1526 0xd1c09580190d76 0x16543a440198f36 0x18441e986bb04e6))) (q (q (w 0xb5c6ae8b391656 0x2b545498a471146 0xdf400c87930f22 0xa9c08687c70f66) (w 0xcf407780f90572 0x94c4c54019868e 0x6e106899d131e 0xae454d8adb19e9)) (q (w 0x6cc00c8016806f 0xa0c120401981ea 0x16d4020407d846a 0x1a0422b88948083) (w 0x2ae3a786b7145a 0xc7a07cc1450f85 0x96435b41098a8e 0x133c33e810d827a)))) (q (q (q (w 0x58e142863082c3 0x1cea139c2071935 0x3472142c6a517d2 0x350404242999a1a) (w 0x1cd433b86008537 0x1bc4736871d078e 0x37ac1bd8204853b 0xa662768298840b)) (q (w 0x11602280491a39 0x282419c81dd0221 0xae46c182d505ae 0x190c50441118dd2) (w 0xaa619f8ddc854b 0x239a156c02302f5 0x24140ba8b330346 0x220bac1490ade))) (q (q (w 0xc40ba823b017e 0x13cc1fa8029005a 0x5240bb400992f2 0x9040048c2f0de2) (w 0x37ac5f486930d06 0x22c34e8a0b02f6 0xf740cf83a10e06 0x122c35a8991055a)) (q (w 0x4f455b86330d6e 0xc2004cab71322 0xdfc07a81a7149a 0x1a400081a9120a) (w 0xaac22788c500da 0xe8434e840f0482 0x1a4c33d868312f2 0x24505817b0d4e)))))) (q (q (q (q (q (w 0x264409e86b70d6a 0x92a004c633156e 0x19ec60386af028e 0x1a4c09e86330742) (w 0x1a745f487368053 0x9cc072402d8d4a 0x2fe38e86cb005a 0x18b462882070509)) (q (w 0xa4381840f017e 0x2644319817b0d4e 0x13042658deb156e 0x1c7401640098012) (w 0xaec1c486af1bd6 0x1a9c342867b0dde 0x28044ff85eb02f6 0x273431c863b027a))) (q (q (w 0x2adc4c886330012 0xa624e838a8013 0x1ec05281f90c1d 0x88415380570f8e) (w 0x27346268b5f067a 0xecc1e681a111aa 0x55c14b813d0bee 0x19ec34189ff14ea)) (q (w 0x1c8c50189ad0cee 0x24144458a391526 0x92419c87eb1ab6 0x1dec55581dd1482) (w 0x1cec018870d1126 0x224c3bd8a410672 0x812016c0310e1a 0x30bc2a08a01053a)))) (q (q (q (w 0x36344e680570442 0x52464688c5056a 0x1a0c34089ff14ea 0x290419c873b0cf6) (w 0xb44ef807711ce 0x1e643bd8d5b120a 0xc438688930fd6 0x2635380091416)) (q (w 0x25e2016c59b0a79 0x2d2c0bd80090d26 0x2961e3892c8013 0x3ec74b842d1855) (w 0xcbc2ba40bf8bce 0x19ec23e8aae828f 0x285c1e382568293 0x32468f85070672))) (q (q (w 0x1c340ee888b1526 0x5d61dc89db03e2 0x52614f863f0291 0x6ac47880771221) (w 0x18cc38641778366 0x2ae44f6419f80f6 0x6a6004875102f6 0x8164ab82b91d61)) (q (w 0x30c4103867b056d 0x376c095423b8c66 0x1ec13e8057130a 0x2fa410286330476) (w 0x4f40bb81a90672 0x5ec01089ed0062 0x243a8875d133e 0xadc65b84d88353))))) (q (q (q (q (w 0x1b64319882b136e 0xd4c20a86268477 0x19645a74249984a 0x234a12bc6f10492) (w 0x176c4ed88f1056a 0xf2139ccb70fe6 0x1ec46981f9098e 0x276c5af805700c2)) (q (w 0x1c34444885b027a 0x345474786b6807b 0x9cc612803d0982 0x287c38688930f32) (w 0x5dc4158c5f04ae 0x1c7436c86d1027a 0x27b40d4823b0e3e 0x1d744cf806b0042))) (q (q (w 0xf6004875102f6 0x792016c0290059 0x30b421280ed10ea 0x19dc34187311886) (w 0x271424984c7005a 0x234c075805f0da2 0xce4102402d80c2 0xb461286810e76)) (q (w 0x222c4448a3910b6 0x276c3868b5f189a 0x9b41108c5f143e 0x1c7411d803d04b2) (w 0x5dc09e80310352 0x1ac01089ed09da 0x1d440bd875d133e 0x2a44c2402d8012)))) (q (q (q (w 0x1fba01ec175144e 0xc2054c26d040e 0x14e42e08a75007a 0x13ec385855b0a6e) (w 0x23c42c1846908ca 0x90405486db0fe6 0xf636886d90e3e 0x31320bac2211ddd)) (q (w 0x90407580a90772 0x1b4436c871f007a 0x5d43f988f10366 0x1cda01ec681027a) (w 0xee20bbc0e307c2 0x317a0d4c9b70292 0xce45498bc71a3e 0x5dc38682051116))) (q (q (w 0x23c42c1806b007a 0x5d40d489db0fe6 0x5ec0168681027a 0x243a8875d133e) (w 0x1acc13682f6807b 0x267c194803c82ef 0x5ec00487510eba 0x12844588c24807b)) (q (w 0x1bbc12c86af0d6e 0xe0a0d4c13d0cf6 0x1ec0fc860f04ee 0x234c0dc8b5f00ae) (w 0x4f45148911188e 0x884444885b133e 0x1c34449877b1482 0x77c2e481f103ba)))))))) (q (q (q (q (q (w 0x1a4c4c281f11dd6 0x1dec2f3899f13b6 0x2fa0f2c70d1126 0x347c07d84e30906) (w 0x20440f28e35079a 0x22445498a3910b6 0x2714386888b1112 0x6a462f82b70062)) (q (w 0xb40bd8757143e 0x1d443ae899f007a 0x120c33c41a98012 0x57468f85f710d6) (w 0x1fac3cc8a931472 0x222c0ab81df03c2 0x1c340f8892d1126 0x18ec13e89850572))) (q (q (w 0x28a44e2899f079a 0x23c433b8daa82bb 0x14f20f0cd5d0bee 0x313448880eb0b76) (w 0xaac46981b90316 0x2a4c51c81e1078e 0x13cc386888b02ae 0x3d4113853c82af)) (q (w 0x9c20f0c4f301d6 0x291c55585f51aba 0x1e4c3c88ad51526 0x79615c81251a7e) (w 0x6ac4788c051221 0x55c0f081e50366 0x22c2078985184a 0xc40ae89db0d26)))) (q (q (q (w 0x6a4381814918be 0x1ac016803d027a 0x1d444cf817b1452 0x2600487570eba) (w 0x181c4158b9d1669 0x340c19586d900fa 0x964377867b155e 0x74a01ec009005b)) (q (w 0x2d9429d82dd12aa 0x9fc14182f70d1a 0x1e7c02c861d114a 0xf42a284d5018e) (w 0x8c1ee800904b2 0x84a035c7530732 0xb9407d88f10cee 0x1e645498a390056))) (q (q (w 0x271438688931116 0x26bc50b8753143e 0x31e3a989db136e 0x17943578d730d69) (w 0x1a74054828301ca 0x9d20abc26d040e 0xf7438181570cca 0x31c3a989db0046)) (q (w 0x1d4c50b89af136e 0x1ab414182f6818f 0x1a040aec22102ea 0x13544958c2502f7) (w 0x27b406385450c3a 0x1ac004802307ba 0x16dc20b41a98ea6 0x1cec35682cd0d3a))))) (q (q (q (q (w 0x2ba435b81950166 0x6a4324840f0452 0x31c2a284d500b2 0xe643a989ed00d6) (w 0x16601183dd0012 0x263400a802712e9 0x206c19c80a480d7 0x7bc62240a5955e)) (q (w 0x3ec28384e3085a 0x2cfc5d685e71292 0x216c40880a51326 0x22443bd8a931472) (w 0x1c34449888b1112 0x262c31c89870e46 0x11cc0f68c208167 0x93433c861b15f2))) (q (q (w 0x3ec6b2886f0cee 0x222c3cc8a3902a2 0x1c8c4b6870d1126 0x3042f38639130e) (w 0x164035802307ba 0x2b5a063c0e30012 0x23e461081a30542 0x6842ef85b70b62)) (q (w 0x8c1ee8009018e 0x28e407d40c780b2 0x1cd421a8677101a 0x308445d871d00c2) (w 0x31c25984cf09b6 0x18e4004805900d6 0x1f435940c781c6 0x38c33b837681c7)))) (q (q (w 0x2cfc06384c30d3e 0x99c01e83c51326 0x265431c80b304ea 0x2402c806b1316) (w 0x19dc6d08948807b 0x28e4052850312f6 0x224c445877b1526 0xc4052c9730e1a)) (w 0xf400a8027093e 0xf6004805900d6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9798992004),(1,1491011),(2,1805979735667294212),(4,1835129),(5,119860593524869),(6,123709488275657),(7,119860593524871),(8,119860593524883),(9,8523409194579947683904),(10,139103321989175),(11,11601851317854410268041595779293731041195512274967),(12,1416241615949024690923046359754548779151450116),(13,1121464482708127808),(15,1013431975707664541),(16,11073994836),(17,2072663),(18,61662153550824910076723344),(19,139103321989303),(20,129756265242800),(21,126039851215756280784781365),(22,1139536614907347144),(23,15369674953),(24,1581108),(25,2040039),(27,3726656680787983114245),(28,51513832512100668087372308884167737348),(29,12617996332615961337863),(30,1139537163790647417),(31,933438225492970897113157656629),(32,9150598493086072537208),(33,343040185220511621448535512308357177458694),(34,9076770979996406718599),(35,139104932773974),(37,113260906021007),(38,8523427190833897922695),(39,574474001738252496559116836999),(40,71939794170730649237487668),(41,2039991),(42,1139537164662710374),(44,139102448984129),(49,1121520016971981000),(50,9731907719),(51,139104932864215),(52,13490004103),(53,1139534415010627648),(54,13490004101),(55,13490069641),(56,5679698672462059575625846014328854),(57,1116998822675226677),(59,1139527816666407069),(61,1044931881714614408),(62,1523889),(63,16980582614),(64,9334845229950213267601),(65,923344037020311688),(66,702644564997996597),(67,153936527286279),(68,9335079440773625217212),(69,127007486189744),(71,7241082702925541322193142831906845),(72,76472749417889753648931015),(74,139103590424628),(77,391847256468676661),(78,702643465285042229),(79,9335079445721493610551),(80,1040455773166035049),(82,626458112884542986123190124597),(83,123709488177311),(84,135255434215599),(85,337598660161523256226243851120691114868801),(86,136353804124257),(87,3726571094802541314053),(88,9076811516241478590614),(90,762601289780502559914660511748),(91,1135033563357323369),(93,7674633752569565028492),(95,32705069114395361789558216706421112410616195743810),(96,1499188),(97,16710942784),(100,1878051627853119541),(101,31435797935126603150802980),(102,609140252142318316026823090323),(103,76472860098354194563604564),(105,8322211925),(106,31435797935126603150802949),(107,1013431976244879520),(108,1139534415213011132),(109,117107988783156),(110,5111741693820096719849727261769929),(111,1013428127953821748),(112,117107988668468),(113,130857723101370),(114,1071984270166769830),(115,232751467765222564116929134614),(116,118761551192116),(118,1787965338030366724),(120,138555177050236),(121,247725469846388744),(124,1121520016702824513),(125,13134568225872584286281),(127,119998505593084561550729220),(128,31435797993682744155455493),(129,122112871452837652644347933),(130,8523409194029655048334),(131,1013428677172764817),(132,136904298913999),(133,139102583947390),(134,129757741711553),(135,11437229051169432920091),(136,762646328281682904860412272693),(137,8523395679932774604932),(138,76473745600614878980382772),(139,589329584920792344876689965190),(141,16980402364),(142,2039860),(143,4611924736697375571976),(144,153936527015941),(145,10478385691996046229533),(151,15369281588),(152,138551418126390),(153,138550679904310),(155,389329884951174371177438964367626783047694),(157,136903559659584),(158,1581233),(160,11364455386441161293829),(161,1013428127618637984),(162,2040041),(163,9224371956382669725883),(164,139103724937409),(165,8707732500884695056524),(166,123155771826209),(167,1387177408398270493),(168,15090697700326681010208),(169,1116979577060073505),(170,1116978477548445729),(171,74357461090248864230350916),(174,8707899145068238971081),(176,125909182554305),(177,74357719596934552016511119),(178,2213857015963790319638),(180,170978085101621),(181,7563957791726800871560),(183,136352328237109),(185,1134986279256662025),(186,129756131041456),(187,8707912655867120844974),(189,9335088443574363726025),(190,139104865665144),(191,4464580474287509905439),(192,4612122915425703354421),(193,136904230830134),(196,153935990202390),(197,544992733207724063),(198,5111697095937572852810996081156129),(199,55010773916964935933796383),(200,139100905775156),(201,1013428677374107805),(204,1071984269763936401),(207,13872744268234472095865),(210,16644571233),(214,12483698833),(218,134698496884788),(222,3800358072196891148295),(227,1040432131049029768),(229,139104999415860),(234,4612122915423690072093),(235,139100905914420),(236,1139534415213011092),(237,9150598488138068787264),(241,9150598493085333971064),(243,15369347237),(244,69824827531329),(245,15369281669),(248,544992733207896100),(249,9076811512392852299977),(250,139102516387892),(251,139104999710772),(255,16912932985),(256,4611933745546032029718),(257,12282355879),(259,15503581351),(260,15503646887),(261,136347965464663),(262,16711688264),(263,102762605791365006472323078),(264,972894631594336308),(265,139104059891764),(266,126035128844769811512238133),(267,16711868629),(268,864795044049289269),(269,1450151),(270,76473118393303623680966832),(271,1908903),(272,1908937),(273,1351817),(274,626467483646488383736411332769),(277,4685864846376405737503),(278,1013430326641549469),(279,122416283436329225825599492),(282,1450157),(283,1806001728584532012),(284,7084410015748688412725),(286,12953460881),(287,1013428677844148383),(288,12483674284),(289,563009332753899549),(291,484582695638971730457588180224453869322289),(292,609136625549358439173298159742),(293,8707908164361785835694),(295,76472860093845647872565441),(296,1207024624592855044),(297,139104932782281),(298,9224385467181551575197),(300,1908965),(301,85771907293237),(302,1044947826982265005),(303,4612077878327770497053),(304,130302598029444),(307,16980074548),(308,8620910540316525224013882622099503),(310,1908967),(314,16979968052),(317,15638257865),(318,1581239),(319,1450129),(321,1450159),(323,604180029024783581220265033781),(324,549707643026093256057979797638),(325,1139547059529613432),(328,136903627808916),(329,2040001),(330,180759194819677270513513791497),(332,609136020532996767301737037958),(333,604180029024783581220265173045),(337,136904567349449),(338,1135030264285618272),(339,1787965339640979460),(340,169333179768885),(341,110514207752337),(346,153936527073297),(349,127008962699471),(352,3800421139085892550678),(353,207263780757536),(358,123709958062285),(361,76473044552275886439604329),(365,170976205783048),(368,9150598476589773553692),(369,8449622215536330580174),(373,1022571721747150195295640870967),(379,131407076245678),(381,123153758740545),(385,65289853495513810769977478),(391,138555109081153),(399,123709555400911),(400,9003024534998502449353),(404,16980123821),(406,3481929),(422,307041168638452088749129244700),(423,106115557081245),(428,76170886965428710440149149),(431,19647332212729983858376733),(434,544992731462770696),(437,1062976521022120100),(438,126457260597391),(445,981902929958609095),(452,9003056068993060839629),(462,6715182344217786064949),(467,1139534415078727881),(468,8560325204022562119839),(469,4611924736697375531016),(472,123708011634809),(474,124825465155388385798840342),(478,136904097587413),(482,15436906723),(488,11437553330685716389941),(494,14362288214),(496,139101174472756),(498,1031444175731146949),(504,65289853518036206349262980),(513,4685864840878713200669),(514,188022797295635),(518,1135030815518523513),(539,72240992360238507778736264),(541,1396146124611698710),(542,1013430327111753888),(543,116554742792257),(545,262473514684107295089815380021),(546,4827783005190447967763901656973446),(557,11364509455475548790788),(568,125908511531209),(571,136905708183753),(583,15237402456538739040278),(606,123709555343393),(616,302090014420140066838627778610),(629,14757800630218742456338),(639,136904567431383),(659,1013430327178428575),(661,136904567349461),(666,999917878962077846),(683,869299744127836317),(686,869291495843684413),(687,99136381775375726545518600),(690,76472970778817538450620616),(694,1787969188669833225),(711,9334903781686459678748),(720,1135030265627795540),(723,423386198426517526),(737,1121530462735098057),(745,37783433354946639397535773),(749,1139538262832316561),(752,4611933745546099154973),(756,1139531116745236680),(761,138552828133500),(766,84936373348858888844812341),(770,8523409190731657134287),(772,626429095676337548451692060689),(773,1062977070777794724),(775,4464580474287509905446),(778,129661205255272507137081366),(781,16980566252),(782,1139534415481471191),(784,16711688244),(785,16913006713),(791,626454483229301984297927049224),(801,123158188253309),(802,123709756727497),(818,76469022671121025300201525),(820,4685864840878847598623),(824,138551887863880),(826,1589821251701178373),(843,1648378493358686254),(849,136904768676053),(860,3800484190580992712726),(875,169329153237045),(878,1135012667737251904),(882,138555176222816),(891,123158188236896),(893,9076798002144061571207),(898,116556621840449),(900,1013428677844271263),(925,16980476092),(946,136903627808964),(948,1787965337157812228),(949,9335174023512558469308),(950,15384953880132746133523),(951,1823994134176776196),(953,1135044010328195137),(957,3547445),(960,8302007725043858710583),(963,136352394838070),(964,1044962121573064870),(966,9187491964187369340992),(967,1135044003818635329),(971,3514649),(972,3547417),(977,3416349),(979,3514653),(980,3547421),(982,3514655),(984,4685864854622742945823),(992,7121298993149788815517),(995,1783483730447679532),(997,1819512527466643500),(998,869299194304897169),(999,14942340130748496445506),(1000,31133049917344037193621526),(1001,9335065928324669931654),(1003,2531609),(1007,436896998315450421),(1008,1139516820275060893),(1013,3547447),(1014,4501446951832616607794),(1017,139101979811997),(1018,116561655931021),(1028,3210116313280722427957),(1032,3514697),(1033,1878068121400131634),(1035,14610298737421724516418),(1042,1387144423049437213),(1045,1139538264443338916),(1050,3514711),(1066,3481957),(1069,3383655),(1074,9187455935386055524416),(1086,1860053722890649650),(1098,1117012568181407864),(1101,35737819324447),(1108,128108607766600),(1110,1117015861414043768),(1133,153936527368209),(1141,136347764326487),(1162,123709555220625),(1173,123709488226505),(1188,15385039467770274086965),(1195,544992733543440434),(1233,1116998269227999352),(1236,7932955736241568268438),(1239,1026930674659663941),(1240,1139538264443093156),(1243,1026930674659958889),(1251,8412616117600708796470),(1267,169876694155272),(1306,1540282755446382614),(1308,3416421),(1312,169328817659957),(1313,3383639),(1314,123709957578897),(1315,3383607),(1317,1265545583842967574),(1318,279253417023766550),(1323,1013428676904345745),(1326,1396149973036736534),(1330,9150553421901131186296),(1331,1387144422915194909),(1337,9297884160865784561694),(1338,106115691282591),(1341,3800443658184346378295),(1342,9150310206077084893214),(1347,7674633752569565028488),(1349,1121531562716569813),(1353,3416405),(1354,3800421137435417001991),(1365,169328482099236),(1368,139104663568468),(1370,262470492037476332793191841836),(1373,864791189852258327),(1381,1103503969194827933),(1385,74357461301979076927676551),(1386,3416373),(1387,16980222140),(1394,3514709),(1399,11400358071124277542924),(1404,16980476083),(1420,3137847),(1430,139100905914525),(1433,571987392802848799),(1439,8412616123095850721344),(1442,138555176222784),(1446,9298230997419579539660),(1447,130857454641328),(1452,12618144960200697258015),(1454,12885925985),(1455,66527433064456),(1457,27917549576),(1459,136902083084340),(1473,572010482681421855),(1474,18791604256),(1477,1117002668415320073),(1478,105565935476894),(1482,391859901523484704),(1483,26297162157928486757777430),(1485,414377900465455126),(1486,1139538264174731440),(1488,15348159487672958091272),(1497,8560302678878136598664),(1500,2924825),(1501,1013428677844263072),(1502,123709555318944),(1508,1135023662853726292),(1510,589329584920792349826102902918),(1511,73753035317191151377784965),(1522,1040449725718405270),(1524,139101174472878),(1526,9298185943824139755625),(1530,3210026235790281318431),(1531,32039670540121858879045636),(1532,136354475253880),(1533,154487558414404),(1534,414377899525931016),(1535,436895897662758920),(1536,1878047778421571637),(1538,1139531116677685405),(1540,170428463505427),(1541,1531274456545402885),(1542,869299739899117598),(1543,153933775626259),(1546,8194856082979735404887902930714630),(1549,2576128490155799620174094440783916),(1551,9150589481488032718968),(1552,981897982156210240),(1559,1040453574143418569),(1569,13134568226422474448964),(1584,31435797993673398306619428),(1593,139103590424733),(1601,614083549412826601206813065336),(1602,139104597270716),(1605,1026935627428962436),(1606,869299194304913553),(1612,1135043454063018081),(1613,139104597057710),(1614,109957672927297),(1615,139104596902045),(1618,100062068219958),(1619,105561505669184),(1620,123709958037705),(1627,1139528917520589001),(1629,8228216242957416915008),(1632,70126220933327874010955926),(1649,1396161518579933215),(1650,1067478469435760772),(1652,12101960372664677203976),(1653,11437445232199360462895),(1655,421967749342159459622661963987299036446724),(1656,1860038328989499447),(1665,16980590821),(1668,1044961021591658672),(1679,1531279404817883209),(1685,1139534415213011077),(1688,1062977070509400240),(1690,70125999545369695016329352),(1695,270245118056071190),(1696,1098997070630109317),(1697,126035202730823648683679797),(1699,1121515068766961797),(1700,1387177408264028189),(1704,414377899525931030),(1705,436895897662758934),(1709,1396185707164639263),(1711,1121530463204942039),(1713,12618036865013211799574),(1723,123709554950289),(1724,138555109081185),(1726,123709958054089),(1727,16979435581),(1729,1387177409069375541),(1731,11364333897566136999986),(1734,153933574184968),(1735,188022595969055),(1737,1013431975909269661),(1743,1013427027637182621),(1748,123709957972128),(1750,1139547610493419735),(1751,1139548158973976733),(1752,1139534415213011140),(1755,9076770979996205965462),(1760,1013427028107010208),(1761,123709353959584),(1763,124826276807624029391740932),(1764,238056951439413),(1766,76473671881201374646018180),(1772,8301899612812734611484),(1789,86871887847441),(1791,549710667369995835210221011076),(1797,1396163717401862197),(1798,1540300897388216351),(1805,136902083084342),(1806,9335052420825128099997),(1807,123153691705409),(1813,126450683093057),(1817,1261048032200409105),(1818,1531279404348096585),(1822,1396151622304178207),(1824,846764701413228677),(1850,391846156621488160),(1852,123709957595281),(1864,270246217769025558),(1884,981897982156128310),(1885,123709957988512),(1886,702630817612669013),(1890,138546787393601),(1899,15975344274331910160431),(1904,1135043454063018049),(1905,1116958684795887703),(1914,9150598488138068525151),(1928,76473708581015495828766820)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2712254 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x264c59f863b0cc9 0x24035898b005a 0x19ec02840b380b2 0x2cfc31d815680a3) (w 0x9d434e80511326 0x164035898b0166 0xf7401e87030012 0x58c25840518046)) (q (w 0x3ae42da84c3082a 0x1b6438e869d15ae 0x2940fb827507c2 0x540138149138e) (w 0x2402c806b00a2 0x8c1ee803d0e06 0x5740098d7c807b 0x187402c8c210d02))) (q (q (w 0x8c1ee85451256 0x4e004803d09aa 0x4c127822502f5 0xf742a2892b0bc6) (w 0x2401e84d50046 0x402280b88027 0x86414080e903a6 0x1c7c07182f7051a)) (q (w 0x186c39a85b702da 0x322c1668bbd091a 0xc7c1f2856519ca 0x76427686f101b2) (w 0x18746d88d2b001a 0x8c1ee80130a7e 0x9b42ed403d8012 0x1c7c2b281d3035a)))) (q (q (q (w 0x5b43788ce50e6a 0x16dc0ec80890bc6 0x18141f28c8b0bb2 0x3430e84ed007a) (w 0x4c29f8db11a56 0xf6004802307ba 0xb4c06c83650b1d 0x33c45c80610732)) (q (w 0x344b9853f09f6 0xf400a80270026 0x146004802307ba 0x8fc3f98dfb16bd) (w 0x18141f28eb9138e 0x25cc45c806100a2 0xf400a8027019e 0x14fc0068db10c3a))) (q (q (w 0xf7400984fb09da 0x1ada009c0090046 0xf612c867f046a 0x12cc26d81730865) (w 0x166009862280a3 0xecc0d0818b14e5 0x260c15c89570672 0xe6400980090b8a)) (q (w 0xfc386406b80b2 0x28744f58983142a 0x260c0bf890e807f 0x290c01d80428113) (w 0x10ec705826f1112 0x1c3444987eb01fa 0x10e0e78da88077 0x2052c1cf0f81))))) (q (q (q (q (w 0x2e008800f0016 0x2614478877b029d 0x1ac386874b1126 0x4600980b6801f) (w 0x224c4c28dc90765 0x3c386874b039e 0x4402c800900d6 0x4c2068008801f)) (q (w 0x4c5e489ec80d7 0x2de00986708167 0x1643858073001d 0x22412c83a8801f) (w 0x302c677403f807e 0x7ec15483490e56 0x183c6048aab1482 0x28a44c28a1f0572))) (q (q (w 0x2a4c01f80030e96 0x224c44587eb0ef6 0x4402c80130e1a 0x3c1b380b70166) (w 0x1ce5de800a807f 0x2442063c53f047d 0x4c044874b031e 0x1d2c60640898022)) (q (w 0x31c1ee8e0b1306 0x224c3f5808902f2 0x16400980090e1a 0x461b3803f0022) (w 0x3a01fc0130265 0x39e4468400f8022 0x16400780308023 0x3c13e8058801f)))) (q (q (q (w 0x2eec21e8072801f 0x16e400540738a7e 0xf450a40898a4e 0x15c1fb80510abe) (w 0x7e4075807b1982 0x183c52e85b714ea 0xecc6ad8367121e 0xce40ee87eb1022)) (q (w 0x255c0f888931122 0x28c405b80090e1a 0x9b400980b300d6 0xae402c813d001e) (w 0xad4008890e807b 0x1f7452387971ab6 0xce44778a410faa 0x16400483b3014a))) (q (q (w 0x460098a31016e 0x234447784db1b25 0x14659981a70346 0x182c3fa83a504c5) (w 0x33e53a81e70cfe 0x16c40088051121e 0x17ac15d800b0152 0x2401e8bed02c2)) (q (w 0x1ac38180131462 0x16409e800f04da 0x4602c80130262 0x29cc59981ff1305) (w 0x242e280110342 0x4c51880590732 0x1c340c682c28023 0x2dc00485c50076)))))) (q (q (q (q (q (w 0x39201dc3dd0026 0xfdc052869d040e 0x24201822b11de 0x3c13680131462) (w 0x45a01ec059027a 0x9b434e8207009a 0x1e5c038404d8bd6 0xf45208e910fba)) (q (w 0x2dc2e283b30672 0x5841ee80fd027a 0x44039803b17da 0xf602c80090026) (w 0x69c347819911a1 0x109c35d81290e92 0x3f411585a91c1a 0x22ac3f488350f2e))) (q (q (w 0xdaa028ce0b0fd6 0x243c53a81e70cfe 0x2fb401e836700a2 0x2403983dd0076) (w 0x440098a31016e 0x16409e800f04da 0x6845998a728023 0xe6400485c50022)) (q (w 0x4c40098a3100b2 0xe2008c01300b2 0x2a4c28383cd079e 0x1cac3f587990ef6) (w 0x1c344ab88931116 0x271405b800f0c26 0xfc15c80110e96 0xce40b288f08073)))) (q (q (q (w 0xee07a83b3014a 0xec1cb8331028d 0x1d2c02c800902f2 0x136c469403b807e) (w 0x19dc3cb810d056a 0x23c452082430fba 0x241d980a50672 0x4f4008874b016e)) (q (w 0xec48880cf00b2 0x92405485b109e6 0xe44db81610bd6 0x2403580b30e06) (w 0x3c13680110e96 0xe601f8059027a 0xecc052804d06b1 0x382c6a4836711e2))) (q (q (w 0x4f413687eb0ef6 0x7e421d403b8572 0x1f5402b8a4700f6 0xf615c814f023e) (w 0x13609e804d0149 0x2f340728049033d 0x9b434e82070d6a 0x14602c813d001e)) (q (w 0x5c401285091229 0x144120834f065e 0x19fc01e88f1009a 0x1bd42f5836b0c1a) (w 0x224c38689b702c2 0x841ee80fd0076 0x2401c84fb00e6 0x9b4008874b0026))))) (q (q (q (q (w 0xfc02c813d001e 0x234c03083aa801f 0x3c0e781d111e2 0x164004803f0572) (w 0x9f4008874b016e 0x3e02c803100b2 0x13540a18dc100d5 0x243a007c00f0012)) (q (w 0x23c2008ca311666 0x443a589110bc2 0x3c0e481cf0342 0x2400983b1007e) (w 0x2602c803100b2 0x21f2007c0990015 0xa52008c2bf09ca 0x124c005401380c2))) (q (q (w 0xfc418180848043 0x1144225804f00da 0x1504276840f17ca 0x964684402587b2) (w 0xee75e89ec8073 0x2f201ecc050015 0x3e0df816b001e 0x2a01fc35d0f99)) (q (w 0x9fc0b5800f098e 0x88c0408a74801f 0x8f4602803f001e 0x52c3fa860a807f) (w 0x2ad2027c67f03ce 0xce41a08ad70042 0x3e0df800e8043 0x3214010405180ae)))) (q (q (q (w 0x327c13283390676 0x4ac02888d28043 0x1f74602879711b6 0xf5406a40519222) (w 0x77412c89b080b3 0x300416c8a13078e 0x142035cad51292 0xae401082d51136)) (q (w 0xc4c289db1452 0x86373825300a6 0x203442e8855017d 0xf3416a8c010fb6) (w 0x173c01081a480a3 0x15fc2bb83990eaa 0x1b61cc81a48043 0x1b6434f83890015))) (q (q (w 0x10fa038c6b70d5e 0x1b401081450d46 0x307c0488c828043 0x2062a08cb71a82) (w 0x8601087550075 0x33201dc1451b59 0x11c4048c00b078a 0x27414c8db7196e)) (q (w 0x266276808504b6 0x1b401085430075 0x86c17b8b4e8043 0x2ce4d48203043e) (w 0x86010875b1d89 0x36b205bc0331c55 0x351c04c40bd8ca6 0xcc27685430522))))))) (q (q (q (q (q (q (w 0x36204cc6e70dfe 0x3360ec807302da 0x277a02ac0551401 0x1b9c0a286a31abe) (w 0x191403140cf8042 0x1b9410b870480c7 0x236a067c021019e 0xce44628a410fae)) (q (w 0x17f206acad70bb6 0x23144ff88db0c6e 0x1ad435784c70cf6 0x301406a800b0d3e) (w 0x14c4bc889b120a 0x1b9c64f81450506 0xcc02a8253139a 0x156067802100ce))) (q (q (w 0x38f2067c0210ee6 0x1d3c488898502d2 0x2c02984cf0326 0x151c1a2810900c6) (w 0x15437280cf01ab 0x19c4ef40558042 0x242033c6e50132 0xa646db847107b2)) (q (w 0x1bac12d8085013a 0x1d942a182911a8e 0x21637f803309da 0x19e042870500cd) (w 0x1e6c042c13902bd 0x4c2b68231048a 0x1e5c3d38ceb0256 0x1f741af80ef148e)))) (q (q (q (w 0x29041b88d3f0faa 0x14c4bc82b91136 0x28044d68253139a 0x1b9450583430066) (w 0x239c0a6857d0b1a 0x151c01d86e48027 0x3e447840918026 0x19c00980910b1a)) (q (w 0x3b82009c0550042 0x8450389e9019a 0x1560098a2f0026 0x70c00f8ebb0015) (w 0x18244eb40678b6e 0xe40ba86331426 0xd54467807d173a 0x2b5c34084cf020e))) (q (q (w 0xe630e831f112a 0x1040b581531709 0x29140e6827f0b6e 0x412048c8db119e) (w 0x19c00580a3082a 0x29141208c9f1596 0x1a0c38180a90142 0x46c39d8a1b0082)) (q (w 0xac19c863715ae 0xf34048879300d6 0x15144eb802d1426 0x1ea015c4fb0072) (w 0x281a04cc1eb179e 0x4c02a80210056 0x4c51780131dc2 0x177426780408057))))) (q (q (q (q (w 0x2e3411c40558bc6 0x2cc10482fc813b 0x16d402a816f0a52 0x2743408af90c36) (w 0x1562db804115ae 0x74c13f81771739 0x1a0456b821900aa 0x16dc020830f099e)) (q (w 0x2a02ac3990b6a 0x276166861d063e 0x281c0158055061e 0x2bba050c0130042) (w 0x9ac05c8c1500ea 0x1d61a18185011a 0x9b450d808f017d 0x1d409680ab0c66))) (q (q (w 0x1fdc1ba85ab0746 0xf3442e880d0f56 0x233c13f84db00ae 0x16c607876f11b6) (w 0x17c07688170926 0x1ac3c981890256 0x28844de8343145a 0x243407688af0ebe)) (q (w 0x4ac467805f1cf2 0x1e4c509818911b6 0x1634516806b005a 0x27a44eb857d0b16) (w 0x26f4050853f0a8a 0x15447681550686 0x4c0108a070056 0x8614d850e8027)))) (q (q (q (w 0xae01d82170b41 0x16e4c885811339 0x4c01d802b0526 0x264c31b80508057) (w 0x1adc19c86d90712 0x32ec3408ad70e6a 0x25b415c8b8311f2 0x327c0a2828300a6)) (q (w 0x15dc2bf858311ba 0x26444c68987132a 0x1c8c00d86e70066 0x150c00982930a2e) (w 0x16c4c6406b8056 0x150c035805b8526 0x1c2035c0130056 0x21a038cd030cf6))) (q (q (w 0x134442c8bf70f32 0x2c33b849301f6 0xd3456b873b0e32 0x16402880cb0672) (w 0x2cfc4c986370bce 0x2e0c47c8c0500e2 0xa0c029896d0572 0x237464f8265028a)) (q (w 0x26542bb857f0b06 0x26444c68997130e 0x1c8c00d86e70066 0xef400982930a2e) (w 0x16c015854900d6 0xae009806b077a 0xac0098293133d 0x146639899a8057)))))) (q (q (q (q (q (w 0x16e0e0838d0765 0x4a427580350009 0x158c0628141030e 0x204c56a87970f5a) (w 0x179c3f187e901ce 0x6ac6ad80f506fe 0x2a44868a1b0b3e 0x13ec4de8c9b00ee)) (q (w 0x1b441ae811b0de2 0x260415c8daf0e2a 0x145c0288a1304fa 0x1650380131336) (w 0x340c12c871d00e1 0x20201acc9b027a 0xb52028c6f109da 0x1f8c0738ad502b6))) (q (q (w 0xae46ad80f506fe 0x1f3c56a810280d7 0x22546c684930f26 0x1c7434088cf1716) (w 0x288439c873b191a 0x29d464d8265137a 0x134c60f40758652 0x20604b8a87033a)) (q (w 0x4ac4678057038a 0x1f740758797056a 0x1d419c82d51a7e 0x6cc0288a7513ae) (w 0x1d63788c9b0652 0x1d4486859f00d5 0x15e42c2899b0572 0x281c3c380130366)))) (q (q (q (w 0xac4cd800511da 0x160158a2f0026 0x1d61ae805b0fc1 0x2364868b830f0d) (w 0x160c476813d00ea 0x266c503800513d2 0xac51780130056 0x1d64568a2c800b)) (q (w 0x1d2047c70315a5 0x2e2a002c02b000a 0x28ba03ac0570106 0x2602002c02b000a) (w 0xb8a013c015004e 0x14f2015c5b10b6a 0x4fc368819706da 0x37fa041c4f304aa))) (q (q (w 0x3504287802104b6 0x9f408c402189da 0x2c437d857501a2 0x225401086c70d92) (w 0x31c2ec831f099e 0x16344f484ed0a7e 0x140138a2d11da 0x262010c0131336)) (q (w 0x1b2436c8a650096 0x95404183a90336 0x13cc0e7813d027e 0x12e12c8043112a) (w 0x1342ab804f14e9 0x9640e780730096 0x1360d38b328097 0xf3431b82151741))))) (q (q (q (q (w 0xa247208a64809f 0x286c136808f06b2 0x4fc0258a13009e 0x9f44c0804d121a) (w 0x2e2c4f4889509e6 0x1cc25984c3119e 0x73c0218d93148a 0x140138a2d0042)) (q (w 0x28bc21180131336 0x9f403589808043 0x4c4cd88ed0346 0x16dc4868591145e) (w 0x3002021c0050042 0x356c1e687e30e56 0x9f4039898113d2 0x5845098043039e))) (q (q (w 0x842db8041121a 0x266c0138a2d145e 0xb82010c0050026 0x13544f485e30b1a) (w 0x9c516800d0a8a 0x10c01089d68087 0x8600280131336 0x2ccc4b640438526)) (q (w 0x10c4cf88f900a6 0x17642f185b70342 0x424031800b099e 0x4c00280210a8e) (w 0x1e6400c8124800b 0x4e0d9884b0cea 0x291c677801d1555 0x76272834715aa)))) (q (q (q (w 0x9ec60f85bb0049 0x48c05d4021985e 0x32340e2833917d2 0x174425984bb119e) (w 0x1e643a287a31096 0x6cc0928a4d0f26 0xd2012cb83121a 0x9a408140358de2)) (q (w 0x1e5456a8a4710b6 0x10e15c87930f22 0x32340e2808117d1 0xad409588cf00ae) (w 0x3ac077876f0086 0x26f45108005004a 0x6cc0de8b83121a 0xe3464d40438572))) (q (q (w 0x18dc021404d8de2 0x284c15c89d7015e 0x2e0c486804d006a 0x243402888ed0366) (w 0x17c5ff40359706 0xd9c0124043879e 0x145c0218019149a 0x6cc4de8a21000a)) (q (w 0xde41be801c804b 0x34fc5cd87930f22 0x6cc6a98125149a 0xdc788401d8572) (w 0x7400b80190672 0xd44f4802513ae 0x288400285171706 0x28bc47681b3137a)))))))) (q (q (q (q (q (q (q (w 0x281c50d87871af2 0xa3c04b84dc803b 0x1a743c48b4f0d6a 0x13464d826d040e) (w 0x27a201ac13d0de2 0x281c4eb8035004a 0x96517827d1302 0x174460d84b5119d)) (q (w 0x1d141a384e30556 0x34fc5cd83c707a6 0xdc00c8d53149a 0x27a40a480131426) (w 0xae4012840f0042 0x1428b827d1302 0x281c0d989bd1442 0x23400e8a2f11da))) (q (q (w 0x28bc64c8a2f140e 0x22c1254013940e 0xa429a855b0442 0x6e4526868301d6) (w 0x2254467836714ea 0x16c60f803f0766 0x281c03b81c1180a 0x4c3f9835d027a)) (q (w 0x24345c18a2e8027 0x4e3c38a070026 0x6940098bf91459 0x1e4c0924013940e) (w 0x5e0d980c9002e 0x661a589e71481 0x284c46784db0219 0x1cc4f48d1f056a)))) (q (q (q (w 0x356c3978a7d0cee 0xd2c2e280050e2e 0x2b943cb87d5148e 0x35243bd88a10fba) (w 0x266c0138a2d0572 0x12a00eca2f0026 0x364c2db84c309b6 0x4fc14440218b6e)) (q (w 0x330444a8049148a 0x7e4075878900f6 0x286c17682ef04da 0x7741d980fb06ce) (w 0x290455583390e52 0x20a43f5877b10aa 0x284c1e68507105a 0x142db801f0042))) (q (q (w 0xae409e8027145a 0x23b40e7807313d2 0x4c4cd89d7003a 0x1edc1e6845a803f) (w 0x2a4c043822f0a0e 0x1f8c525812115aa 0x24346ad80f506fe 0x26f40028a2f003e)) (q (w 0x73c03989e90572 0x266c4eb801d11da 0x764cd87870026 0xae451787170ba5) (w 0x27a40138a2d1302 0x73c4768677001a 0x4f41108d310286 0x4c4cd801d09aa))))) (q (q (q (q (w 0x14da00ec99b04fa 0x14fc695828700aa 0x4c4f48ab109da 0xac04e401f803a) (w 0x4c01680218a7e 0x28bc3a7801c804b 0x74012830e8053 0x34ac6e68db0804b)) (q (w 0x4c4f48ab1003e 0x94431b8c42803f 0x15b40e387851436 0x9fc4c082bd03ba) (w 0x209453382d902ce 0x15c5c5805f00c2 0x2ff43bd87a910aa 0x347c1e6882d1052))) (q (q (w 0xae1a189d7137a 0xac00f80291459 0x23b40aa80251426 0x24200fc01d000a) (w 0x3344f483cd17f6 0xc3c00e8013000a 0x7400f80251426 0xdec10e401f93ae)) (q (w 0x962a2861d173a 0x9413f80a703a5 0xe6426a82210bc6 0x4c00f8545003a) (w 0xa6517801d1dc2 0x27a42a280390039 0xa4009801f001a 0x4e00e8a2f1dc2)))) (q (q (q (w 0x1dec60486d719dd 0x277a00ec2b90fd6 0xaa4677401f9a3e 0x1c5c15c801104d2) (w 0x3245b1401190b6 0x34d2014c3430362 0xa0c038402b80de 0x5c46e8b2d180a)) (q (w 0x1dac5c1833911f2 0x145c01d8543131a 0x265c4c386e9028a 0x386c14986dd0526) (w 0xa4c4c88293133e 0x35fc07d401789fe 0x20a43bd88551482 0x150c4c68d1f105a))) (q (q (w 0xa4c01d801b1326 0x30c5a285170e46 0xa4c6534035802e 0x4c00280350026) (w 0xde1498e1a806b 0xea01ac013006a 0xe628b829310ca 0x20a43bd81df0021)) (q (w 0x32c3f1882d1046 0x2cfc08082150a0e 0x179c31b86a3131a 0x26544cb899f1326) (w 0xae400182931316 0x5c0a2803305d2 0xd401b80390dca 0x16ba008c013000a)))))) (q (q (q (q (q (w 0x18643aa849b1136 0x10ac35f84e30ba2 0x14044218429084a 0x2b940a8812b0a0e) (w 0x1f743c9884510ba 0x6ec21f8a410192 0x3b1200bc2e90006 0x5c19c876b068a)) (q (w 0x14c6524035816e 0x327428b852b006a 0x176c01e88e6806b 0x1d3c21586e50052) (w 0x124c34883fb0c32 0x231410786bf04fe 0x236c04385070a02 0x1f7442d879715ca))) (q (q (w 0x226c08889050faa 0x13fc5008a030ca6 0x27344ef81830066 0x13fc29580351416) (w 0x20b476b87c68053 0x2bc68f8d51054e 0xae44d783410676 0x26144f68a17002e)) (q (w 0x1d5450f8a2913b6 0xcc28b80530006 0x5e01482170376 0x216c13481df0039) (w 0x20a402c8c610fd6 0xae41b8882d1046 0x7c2f38637079a 0x26b450189df12f2)))) (q (q (q (w 0x27fc50589cd1402 0xcc01d854700a6 0x7600b82170052 0x20b44c2877b1b05) (w 0x27b44d7850700a6 0x85c00e86e50e9e 0x140098029002e 0x83465340058022)) (q (w 0x108c00985170036 0x15c16d4011800a 0x37645d980f51ab6 0x122c15c85d30342) (w 0x5744b686770286 0x145c00d871700a6 0x94c06e84d5133e 0xcc2a4865f09fe))) (q (q (w 0x108c106800d131a 0x1bfc2e186cd03e6 0x108c10680111322 0x3b12006c013000a) (w 0x1c22008c75b04a6 0x74a00bc54909aa 0x50c24580d50056 0x1b3406e81f302ba)) (q (w 0x13542e184ff002e 0x4437282170dee 0x197c12986ff0066 0x34211820d0a92) (w 0x27e2002c013000a 0x27e2006c00511d6 0x6cc77180050b4e 0x9c03b8a0711da))))) (q (q (q (q (w 0x464cd800513f2 0x2b54247855d1481 0x4e09387930f22 0x1d0c3a283b505d5) (w 0xd2c6a4809b0faa 0x78c52240178572 0x4c00dcb8b00ea 0xff409e801711da)) (q (w 0x27e41058a0713ae 0x82c53e8787000a 0x28b40bc899b145e 0x27e450d83fd0022) (w 0x2b2008c9d7000a 0x1d146e3401d800a 0x47c04d87d500be 0x7e15c834b1a92))) (q (q (w 0x1a7470583670149 0x7e43c880e5148e 0x4c079812707ee 0x9b400f88ed0036) (w 0x28b430989d7027a 0xae400289f90046 0x29f413e8a2f1302 0x266c008801d140e)) (q (w 0x4f42ae401182f2 0x1f7453e8e0b1482 0x260430a81810fd2 0x34c4cd8a21137a) (w 0x28d2009c00513f2 0x4a00dca431dea 0x266c00889e904fa 0x1e1a008c9d702f2)))) (q (q (q (w 0x144fc801101fa 0x9f44cd40119336 0x75447540139302 0x7e00289f91302) (w 0x7c47680771af1 0x26043ef89e91336 0x1f5200fc00513f2 0xecc19c8a410036)) (q (w 0x370c4f4813d01fa 0x1f8a00dc00513f2 0x382c51785e71a86 0x138400d83670886) (w 0x28844de8dc313d2 0x28b4002898113f2 0x7c5038a7d004e 0x440bc899b1436))) (q (q (w 0x29412e8a748037 0x1ad4045869d112a 0x97c476822d027a 0x29f426a8dc313d2) (w 0x22a4516801d140e 0x260415c801b0046 0x5e44cd800513f2 0x266c13e80110846)) (q (w 0xff41158a2e8023 0x243400289f913ae 0x266c50d87870022 0x8cc13c81368037) (w 0x3fc3cd88750d2e 0x4846c784050e92 0x1e443d688351156 0xfe467887e90fd6))))))) (q (q (q (q (q (q (w 0x8ac100837f1ab6 0x1e1c2d4871701ee 0x27e400d8613145e 0x28b4008890d000a) (w 0x266c00e8a07004e 0x1ec4517401b93ae 0x8044768d9f13d2 0x27e4008890d01ee)) (q (w 0x281c0138a2d000a 0x4c00d899b003a 0x443a7800c8023 0x32a4145400d945e) (w 0x5642b181348023 0x1e743b784e90eda 0x27ea009c2370f96 0x763a7801b808e))) (q (q (w 0x7e00680050275 0x7a011cbbd0111 0x27f4002800d003a 0x1fc4c1401d800a) (w 0x267200fc00d000a 0xa4c006800500fe 0xa4c0064029801a 0x34002807e8057)) (q (w 0xa40158642806b 0xdc015899e806f 0x376401185dc806f 0x8ac00b802391f2) (w 0x1e4042401787fa 0x1743b48cef0f36 0x291c1a581af0032 0x35243ee87a70faa)))) (q (q (q (w 0x295c45d40198572 0x291c17881fd0032 0xde41be84e709d2 0x26c3f687d511f2) (w 0x261c1a58d490cd2 0x6615c8717132e 0xdfc6ad8b190e91 0x1a3c00c80230b52)) (q (w 0xc844c98b4d0bce 0x5c4c584d5005e 0x267c55d896d0e2e 0x153454586d50e02) (w 0xac4c689950dd6 0xcc0148723006e 0x5e0068145003a 0xcfc1a481fb0025))) (q (q (w 0x2e545cb8831079e 0x29ec6b182c11012 0x2a5407e80d307fa 0x37643c684e10572) (w 0x340198995130e 0x25b415c825f132e 0x2d2009c01d01a6 0x1f741e7810f0eda)) (q (w 0xb045ca88310fd2 0xff46b186150d72 0x138415c8a9501fa 0x154426a87808033) (w 0x25b400980191316 0xcc4ca8987003a 0x5c0158997001a 0x4e0068053006e))))) (q (q (q (q (w 0x19434f84c70889 0x327c007800b012e 0x1b9413f85db1c3a 0x239c48288c50b22) (w 0x2d6471985210e9e 0x1421183fd0fa2 0x28043cb80fd028a 0x1fa441a87550066)) (q (w 0x1bac009801d07a2 0x361c3c7400f801a 0x3c4e684770da2 0x2b543aa89df0dd6) (w 0x4c00683d10fc6 0x20aa007c01d0572 0x7200bcd030db2 0x3e007801305f6))) (q (q (w 0x3c4bc875b003e 0x186c545400f8026 0x1404f867b005a 0x66211800d028a) (w 0x6840db8d7711a5 0x342a6874f1cea 0x1c140098345003a 0x3400980190dca)) (q (w 0x3c200cc00f0b8a 0x3c006800500fe 0x244404480d6800b 0xc8473a8bf50342) (w 0x2a2c36a874f13b6 0x51400e86eb0a9a 0x7e0098345001a 0x4c1a28e750039)))) (q (q (q (w 0x154426a84bd000a 0x64002801f1392 0x1e3a002c00f001a 0x261400985c5006a) (w 0x14c0078005001a 0x7a400e4005801a 0x741ce80050026 0x3402980050026)) (q (w 0x2e269800a800b 0x19a002c0090009 0x14fc04e400d980a 0x4e0028030801f) (w 0x28b200cc0050239 0x281a00ec0090a56 0x7400481a50042 0x7c2a180bc803f))) (q (q (w 0x1404a401f803a 0x7600f801d0043 0x140978259002d 0x28b400e817c803f) (w 0x33a200ec0190012 0x268a011c0e50966 0x28bc004801d0026 0x4c4cd401d8012)) (q (w 0x7600c801c8053 0xae00286211321 0x1b44cd80211af1 0x1d5408540218012) (w 0x744c689eb0546 0x6a016c423041a 0x8401680d30546 0x28c408a8016805b)))))) (q (q (q (q (q (w 0x1d540028653003a 0xb4002862116ce 0x841498b5d0042 0x6e069801a8043) (w 0x382016c00501b5 0x140c8402f800a 0xce00281b48063 0x84201ac00503ad)) (q (w 0x140fa4037800a 0xee0028b668073 0x99a01ec0050395 0x1413a403f800a) (w 0x12600280de8087 0x84a025c0050229 0x14060404d800a 0x13e0048a06800b))) (q (q (w 0x5a028c009145d 0x194c00e82530096 0x245038293054a 0x5e0108a0b0042) (w 0x6c01580211c3d 0x277c0048a07002e 0x28b200bc021003a 0x5c27f801f0012)) (q (w 0x5c27f80510e9e 0x17cc03f828a8037 0x6c004874f003a 0x6c00c8a2e8037) (w 0x24014401b8012 0x7e00b84ff0036 0x4c00e801903b5 0x5e00b801b003e)))) (q (q (q (w 0x2a00dc6e51459 0x13a005c0b9098e 0xbc000401d834a 0x4c00e4001805a) (w 0xfc03e401d8032 0x64509401f804a 0x1f4a010c0170012 0xdc08940258002)) (q (w 0xae29f84ed0b6e 0x2a00fc221003d 0xa0c049861b008a 0x3394246800103a6) (w 0x1cc2b285e9006a 0x3646958db103b2 0x7c276853f0092 0x2ee47194001802e))) (q (q (w 0x291450d88cf01f6 0x1b4433b80410152 0x13456b8c9f0236 0x275c0198031007a) (w 0x171400d8019003e 0x291c6718e348017 0x6243c987911526 0x44f4800b11da)) (q (w 0x275c00a817901ea 0x171400d8019003e 0x6473c8b8a8003 0x91a005c5b7003e) (w 0x10d421886bf092a 0xcb43fc83a31c6a 0xce42be8a931472 0x2ff43c987950f2e))))) (q (q (q (q (w 0xf34005812b0c5e 0x3c476815513d2 0x448685b7001a 0x6c00c801f13ae) (w 0xdc417480030b8a 0xe00e80090042 0x54001803b1335 0x742e280090036)) (q (w 0x3e00289808007 0xe00480030032 0x6a00ac04713f1 0x1ad200fc5c5003e) (w 0xa0c34e82070046 0x4ac3ca832d0086 0x2c4f48155079a 0x286c486802b001a))) (q (q (w 0x7c4eb86370002 0x171400d80271336 0xcc00e86331abe 0xc3198d5f001e) (w 0x1714019801b002a 0x1d3c0048021003a 0x600c80090052 0x78c0e98261086d)) (q (w 0x34c435a800700d2 0xe9c01280111b86 0x275c14184d50442 0xa2c04f80430072) (w 0x5c00289810026 0x74009899b1dc2 0x6400480010a2e 0x1900a2)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h20 h28 h44 h58 h59 h64 h81 h92 h110 h120 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2712254 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z959 u20 20),Z4134,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1775,Z2573⟩,⟨⟨Z287,Z3839,Z287,Z287⟩,(R u85 Z1159 85),(R u37 Z1912 37),(R u120 Z2793 120)⟩,⟨⟨Z528,Z3970,Z528,Z528⟩,(R u92 Z1422 92),(R (R (R Z2140 u10 10) u44 44) u58 58),(R u121 Z3029 121)⟩,⟨⟨Z743,Z4062,Z743,Z743⟩,Z1573,Z2341,Z3359⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3703,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 Z1026 92),Z4156,(R u92 Z1026 92),(R u92 Z1026 92)⟩,Z1817,Z2630⟩,⟨⟨Z346,Z3879,Z346,Z346⟩,(R u120 Z1218 120),(R u101 Z1987 101),Z2851⟩,⟨⟨(R Z563 u76 76),Z3997,(R Z563 u76 76),(R Z563 u76 76)⟩,(R u21 Z1456 21),(R (R Z2195 u44 44) u59 59),(R u121 Z3150 121)⟩,⟨⟨Z777,Z4079,Z777,Z777⟩,(R u64 Z1622 64),Z2394,Z3451⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1855,Z2675⟩,⟨⟨Z406,Z3907,Z406,Z406⟩,Z1256,(R u120 Z2043 120),(R u57 Z2927 57)⟩,⟨⟨Z651,(R Z4025 u20 20),Z651,Z651⟩,Z1511,Z2251,(R u64 Z3219 64)⟩,⟨⟨Z806,Z4099,Z806,Z806⟩,(R u101 (R u65 Z1698 65) 101),(R Z2432 u127 127),Z3506⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3789,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u85 Z1112 85),(R u37 Z1885 37),(R u120 Z2691 120)⟩,⟨⟨Z505,Z3949,Z505,Z505⟩,(R u92 Z1325 92),(R u57 Z2067 57),(R u121 Z2943 121)⟩,⟨⟨(R Z693 u10 10),Z4042,(R Z693 u10 10),(R Z693 u10 10)⟩,Z1545,(R u37 Z2284 37),(R u64 (R Z3288 u56 56) 64)⟩,⟨⟨Z903,Z4116,Z903,Z903⟩,Z1753,(R Z2486 u128 128),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,Z4139,Z971,Z971⟩,Z1796,Z2589⟩,⟨⟨(R Z297 u69 69),Z3858,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1169 85),(R u101 Z1934 101),Z2797⟩,⟨⟨Z538,Z3974,Z538,Z538⟩,(R u92 Z1429 92),Z2158,(R Z3050 u127 127)⟩,⟨⟨Z750,Z4066,Z750,Z750⟩,Z1584,Z2346,Z3395⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 Z1032 92),(R Z4160 u127 127),(R u92 Z1032 92),(R u92 Z1032 92)⟩,Z1831,Z2642⟩,⟨⟨Z365,Z3885,Z365,Z365⟩,(R u120 Z1223 120),(R u101 Z1997 101),(R u120 Z2898 120)⟩,⟨⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z4006,(R (R (R u12 Z590 12) u28 28) u44 44),(R (R (R u12 Z590 12) u28 28) u44 44)⟩,(R u85 Z1481 85),Z2203,(R u64 Z3173 64)⟩,⟨⟨(R u12 Z783 12),Z4083,(R u12 Z783 12),(R u12 Z783 12)⟩,(R u92 Z1637 92),Z2401,Z3458⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1081 21),Z1860,(R u120 Z2679 120)⟩,⟨⟨(R u65 Z434 65),Z3911,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1277 121),Z2048,(R u121 Z2931 121)⟩,⟨⟨Z660,(R Z4029 u20 20),Z660,Z660⟩,Z1518,Z2257,(R Z3237 u59 59)⟩,⟨⟨Z813,Z4103,Z813,Z813⟩,Z1723,Z2439,Z3522⟩⟩,⟨⟨⟨Z177,Z3794,Z177,Z177⟩,(R u21 Z1131 21),(R u101 Z1891 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z511 u76 76),Z3953,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1341,(R u57 Z2080 57),(R u121 Z2974 121)⟩,⟨⟨Z700,Z4048,Z700,Z700⟩,Z1554,(R u37 Z2296 37),Z3321⟩,⟨⟨Z924,Z4121,Z924,Z924⟩,Z1757,Z2511,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3658,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,Z4143,Z982,Z982⟩,Z1800,Z2593⟩,⟨⟨Z331,Z3863,Z331,Z331⟩,Z1182,(R Z1957 u110 110),Z2823⟩,⟨⟨Z555,(R Z3980 u127 127),Z555,Z555⟩,(R u92 Z1438 92),Z2167,(R u92 Z3094 92)⟩,⟨⟨Z759,Z4070,Z759,Z759⟩,Z1596,Z2382,Z3432⟩⟩,⟨⟨⟨Z87,Z3718,Z87,Z87⟩,⟨(R u21 Z1046 21),(R Z4167 u127 127),(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R Z1842 u44 44),Z2646⟩,⟨⟨Z393,Z3891,Z393,Z393⟩,(R u120 Z1227 120),Z2009,(R u120 Z2908 120)⟩,⟨⟨Z621,(R Z4017 u20 20),Z621,Z621⟩,(R u85 Z1488 85),Z2215,Z3193⟩,⟨⟨(R u12 Z789 12),Z4087,(R u12 Z789 12),(R u12 Z789 12)⟩,(R u92 Z1649 92),Z2409,Z3470⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3775,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1086 21),Z1868,Z2683⟩,⟨⟨(R u65 Z443 65),Z3916,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1309 u10 10) u28 28),Z2052,(R u121 Z2935 121)⟩,⟨⟨(R Z668 u69 69),Z4034,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1530,Z2266,(R u64 Z3270 64)⟩,⟨⟨Z823,Z4107,Z823,Z823⟩,Z1728,(R Z2457 u44 44),Z3546⟩⟩,⟨⟨⟨(R Z192 u76 76),Z3818,(R Z192 u76 76),(R Z192 u76 76)⟩,(R u21 Z1141 21),(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u12 Z516 12),(R Z3960 u127 127),(R u12 Z516 12),(R u12 Z516 12)⟩,(R (R Z1365 u28 28) u59 59),(R u121 Z2100 121),(R u121 Z2978 121)⟩,⟨⟨(R Z720 u110 110),Z4052,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1560,(R u101 Z2320 101),Z3327⟩,⟨⟨(R Z930 u81 81),Z4125,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1761,Z2545,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3666,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1018,Z4149,Z1018,Z1018⟩,Z1811,(R Z2615 u59 59)⟩,⟨⟨Z335,Z3868,Z335,Z335⟩,Z1214,(R u37 Z1969 37),(R Z2830 u56 56)⟩,⟨⟨(R Z559 u76 76),Z3987,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u92 (R Z1446 u76 76) 92),Z2188,(R u57 Z3118 57)⟩,⟨⟨Z773,Z4074,Z773,Z773⟩,Z1606,Z2388,Z3439⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3742,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1060 85),Z1846,Z2655⟩,⟨⟨Z402,Z3902,Z402,Z402⟩,(R u57 Z1239 57),Z2026,(R u57 Z2923 57)⟩,⟨⟨(R Z644 u5 5),(R Z4021 u20 20),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1500,Z2220,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R u12 Z795 12),Z4091,(R u12 Z795 12),(R u12 Z795 12)⟩,(R u37 (R u1 Z1672 1) 37),Z2417,Z3498⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3783,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1107 85),(R u37 Z1875 37),Z2687⟩,⟨⟨Z492,Z3944,Z492,Z492⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R u120 Z2056 120),(R u121 Z2939 121)⟩,⟨⟨Z675,Z4038,Z675,Z675⟩,Z1540,(R Z2274 u76 76),(R u64 Z3277 64)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4112,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1749,(R (R Z2482 u110 110) u128 128),Z3566⟩⟩,⟨⟨⟨Z261,Z3825,Z261,Z261⟩,(R u21 Z1145 21),(R u37 Z1908 37),(R Z2777 u56 56)⟩,⟨⟨(R u12 Z520 12),Z3966,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u92 Z1372 92),Z2112,(R u121 Z2982 121)⟩,⟨⟨Z724,Z4056,Z724,Z724⟩,Z1566,Z2333,Z3337⟩,⟨⟨Z936,Z4130,Z936,Z936⟩,Z1770,(R Z2563 u58 58),Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3637,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z967,Z4135,Z967,Z967⟩,Z1782,Z2583⟩,⟨⟨Z288,Z3840,Z288,Z288⟩,(R u85 Z1166 85),(R u37 Z1913 37),(R u120 Z2794 120)⟩,⟨⟨Z530,Z3971,Z530,Z530⟩,(R u92 Z1424 92),(R (R (R Z2141 u10 10) u44 44) u58 58),(R u121 Z3039 121)⟩,⟨⟨Z747,Z4063,Z747,Z747⟩,Z1577,Z2342,Z3372⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 Z1029 92),Z4157,(R u92 Z1029 92),(R u92 Z1029 92)⟩,Z1818,Z2636⟩,⟨⟨(R Z347 u69 69),Z3880,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1219,(R u101 Z1988 101),(R Z2858 u127 127)⟩,⟨⟨(R u12 Z570 12),Z3999,(R u12 Z570 12),(R u12 Z570 12)⟩,(R u21 Z1461 21),(R Z2196 u59 59),Z3158⟩,⟨⟨(R u12 Z778 12),Z4080,(R u12 Z778 12),(R u12 Z778 12)⟩,(R Z1627 u28 28),Z2395,Z3452⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3757,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,Z1857,Z2676⟩,⟨⟨(R u1 Z417 1),Z3908,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1265 121),(R u120 Z2045 120),(R u57 Z2928 57)⟩,⟨⟨Z654,(R Z4026 u20 20),Z654,Z654⟩,Z1512,Z2252,(R u64 Z3220 64)⟩,⟨⟨Z807,Z4100,Z807,Z807⟩,(R u101 (R u65 Z1703 65) 101),(R Z2434 u127 127),Z3517⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3791,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1128,(R u37 (R Z1888 u5 5) 37),(R u120 Z2692 120)⟩,⟨⟨(R Z506 u76 76),Z3950,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u92 Z1326 92),(R u57 Z2070 57),(R u121 Z2944 121)⟩,⟨⟨(R Z694 u10 10),Z4043,(R Z694 u10 10),(R Z694 u10 10)⟩,Z1546,(R u37 Z2285 37),Z3317⟩,⟨⟨(R Z904 u20 20),Z4117,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1754,(R (R Z2487 u110 110) u128 128),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z972,(R Z4140 u127 127),Z972,Z972⟩,Z1797,Z2590⟩,⟨⟨(R Z298 u69 69),Z3859,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1170 85),(R u101 Z1937 101),Z2799⟩,⟨⟨Z550,Z3975,Z550,Z550⟩,(R u92 Z1431 92),(R Z2164 u110 110),Z3052⟩,⟨⟨Z751,Z4067,Z751,Z751⟩,Z1585,Z2347,Z3403⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 Z1033 92),(R Z4161 u127 127),(R u92 Z1033 92),(R u92 Z1033 92)⟩,Z1834,Z2643⟩,⟨⟨Z366,Z3886,Z366,Z366⟩,(R u120 Z1224 120),(R u101 Z1998 101),(R u120 Z2901 120)⟩,⟨⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),Z4011,(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44)⟩,(R u85 Z1482 85),Z2205,(R u64 Z3174 64)⟩,⟨⟨(R u12 Z784 12),Z4084,(R u12 Z784 12),(R u12 Z784 12)⟩,(R u92 Z1643 92),Z2402,Z3462⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1082 21),Z1865,(R u120 Z2680 120)⟩,⟨⟨(R u65 Z437 65),Z3912,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1280 121),(R u120 Z2049 120),(R u121 Z2932 121)⟩,⟨⟨Z663,(R Z4031 u20 20),Z663,Z663⟩,Z1519,Z2260,(R u64 Z3265 64)⟩,⟨⟨Z817,Z4104,Z817,Z817⟩,Z1724,(R u64 Z2443 64),Z3524⟩⟩,⟨⟨⟨Z179,Z3810,Z179,Z179⟩,(R u21 Z1132 21),(R u101 Z1894 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z512,Z3954,Z512,Z512⟩,Z1358,Z2086,(R u121 Z2975 121)⟩,⟨⟨Z703,(R Z4049 u127 127),Z703,Z703⟩,Z1557,(R u101 Z2313 101),Z3322⟩,⟨⟨Z925,Z4122,Z925,Z925⟩,Z1758,(R u121 Z2516 121),Z3579⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3661,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R Z983 u81 81),Z4145,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1801,Z2594⟩,⟨⟨Z332,Z3864,Z332,Z332⟩,Z1190,Z1958,Z2824⟩,⟨⟨Z556,(R Z3981 u20 20),Z556,Z556⟩,(R u92 (R Z1441 u76 76) 92),(R Z2168 u110 110),(R Z3099 u128 128)⟩,⟨⟨Z761,Z4071,Z761,Z761⟩,(R Z1601 u127 127),Z2383,Z3433⟩⟩,⟨⟨⟨Z88,Z3721,Z88,Z88⟩,(R u21 Z1050 21),(R Z1843 u44 44),Z2647⟩,⟨⟨Z396,Z3897,Z396,Z396⟩,(R u120 Z1228 120),Z2011,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z622,(R Z4018 u20 20),Z622,Z622⟩,(R u85 Z1490 85),Z2217,Z3202⟩,⟨⟨(R u12 Z790 12),Z4088,(R u12 Z790 12),(R u12 Z790 12)⟩,(R Z1656 u128 128),Z2412,Z3488⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3776,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1103 85),Z1869,(R u120 Z2684 120)⟩,⟨⟨(R u65 Z449 65),(R Z3917 u127 127),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1310 u28 28) u58 58),(R u120 Z2053 120),(R u121 Z2936 121)⟩,⟨⟨(R Z669 u69 69),Z4035,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1533,(R Z2271 u76 76),(R u64 Z3271 64)⟩,⟨⟨(R Z824 u76 76),Z4108,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1729,Z2466,Z3559⟩⟩,⟨⟨⟨(R Z193 u76 76),Z3820,(R Z193 u76 76),(R Z193 u76 76)⟩,(R u21 Z1142 21),Z1905,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u12 Z517 12),(R Z3963 u20 20),(R u12 Z517 12),(R u12 Z517 12)⟩,(R (R Z1366 u28 28) u59 59),(R u121 Z2102 121),(R u121 Z2979 121)⟩,⟨⟨(R Z721 u110 110),Z4053,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1562,(R u101 Z2322 101),Z3328⟩,⟨⟨(R Z931 u81 81),Z4126,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1762,Z2551,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3668,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 Z1020 92),Z4151,(R u92 Z1020 92),(R u92 Z1020 92)⟩,Z1813,(R Z2616 u59 59)⟩,⟨⟨Z336,Z3872,Z336,Z336⟩,(R u120 Z1215 120),(R u37 Z1972 37),(R u120 Z2838 120)⟩,⟨⟨(R Z560 u76 76),Z3989,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1447,(R (R Z2191 u44 44) u59 59),Z3129⟩,⟨⟨Z774,Z4076,Z774,Z774⟩,Z1609,Z2389,Z3445⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3746,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1062 85),Z1849,Z2661⟩,⟨⟨Z403,Z3903,Z403,Z403⟩,(R u57 Z1242 57),Z2029,(R u57 Z2924 57)⟩,⟨⟨Z645,(R Z4022 u20 20),Z645,Z645⟩,Z1501,Z2221,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u12 Z796 12),Z4092,(R u12 Z796 12),(R u12 Z796 12)⟩,(R u37 (R u1 Z1677 1) 37),Z2421,Z3500⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3784,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u85 Z1108 85),(R u37 Z1878 37),Z2688⟩,⟨⟨Z495,Z3945,Z495,Z495⟩,(R u92 Z1315 92),(R u120 Z2057 120),(R u121 Z2940 121)⟩,⟨⟨Z681,Z4039,Z681,Z681⟩,Z1541,(R Z2275 u76 76),(R u64 Z3280 64)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4113 u127 127),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1750,(R Z2483 u110 110),Z3568⟩⟩,⟨⟨⟨Z262,Z3830,Z262,Z262⟩,Z1154,(R u37 Z1909 37),(R u120 Z2790 120)⟩,⟨⟨(R u12 Z521 12),Z3967,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u92 Z1375 92),Z2117,Z2998⟩,⟨⟨Z725,Z4057,Z725,Z725⟩,Z1570,Z2335,Z3339⟩,⟨⟨Z954,Z4131,Z954,Z954⟩,Z1771,(R Z2565 u58 58),Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3645,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z968,Z4136,Z968,Z968⟩,Z1785,Z2586⟩,⟨⟨(R Z294 u69 69),Z3841,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1167 85),(R u37 Z1915 37),(R u120 Z2795 120)⟩,⟨⟨Z531,Z3972,Z531,Z531⟩,(R u92 Z1425 92),(R (R Z2142 u10 10) u58 58),(R u121 Z3040 121)⟩,⟨⟨Z748,(R Z4064 u127 127),Z748,Z748⟩,Z1580,Z2344,Z3375⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 Z1030 92),Z4158,(R u92 Z1030 92),(R u92 Z1030 92)⟩,Z1822,Z2639⟩,⟨⟨(R Z349 u69 69),Z3881,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1221 120),(R u101 Z1995 101),(R u120 Z2888 120)⟩,⟨⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),Z4001,(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44)⟩,(R u21 Z1467 21),Z2198,(R u64 Z3160 64)⟩,⟨⟨Z781,Z4081,Z781,Z781⟩,(R u92 Z1633 92),Z2399,Z3454⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1079 21),Z1858,Z2677⟩,⟨⟨(R u1 Z424 1),Z3909,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u121 Z1271 121),Z2046,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z656,(R Z4027 u20 20),Z656,Z656⟩,Z1513,Z2254,(R u64 Z3221 64)⟩,⟨⟨Z811,(R Z4101 u127 127),Z811,Z811⟩,(R u101 (R u65 Z1704 65) 101),Z2435,Z3519⟩⟩,⟨⟨⟨Z173,Z3792,Z173,Z173⟩,Z1129,(R u101 Z1889 101),Z2693⟩,⟨⟨(R Z508 u76 76),Z3951,(R Z508 u76 76),(R Z508 u76 76)⟩,(R u92 Z1328 92),(R u57 Z2074 57),(R u121 Z2945 121)⟩,⟨⟨(R Z696 u10 10),Z4044,(R Z696 u10 10),(R Z696 u10 10)⟩,Z1547,(R u37 Z2287 37),Z3318⟩,⟨⟨(R Z906 u20 20),Z4118,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1755,Z2488,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3653,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,Z4141,Z980,Z980⟩,Z1798,Z2591⟩,⟨⟨Z300,Z3861,Z300,Z300⟩,(R u85 Z1171 85),(R u101 Z1938 101),Z2804⟩,⟨⟨Z551,Z3978,Z551,Z551⟩,(R u92 Z1433 92),(R Z2165 u110 110),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z752,Z4068,Z752,Z752⟩,Z1587,Z2348,Z3408⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1035 92),Z4165,(R u92 Z1035 92),(R u92 Z1035 92)⟩,(R Z1839 u44 44),Z2644⟩,⟨⟨Z375,Z3887,Z375,Z375⟩,Z1225,(R u101 Z1999 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z618,Z4013,Z618,Z618⟩,(R u85 Z1484 85),Z2206,Z3178⟩,⟨⟨Z787,Z4085,Z787,Z787⟩,(R u92 Z1644 92),Z2406,Z3465⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3769,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1083 21),Z1866,Z2681⟩,⟨⟨(R u65 Z440 65),Z3913,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1282 u81 81),Z2050,(R u121 Z2933 121)⟩,⟨⟨(R Z665 u69 69),(R Z4032 u20 20),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1524,Z2261,(R u64 Z3267 64)⟩,⟨⟨Z818,Z4105,Z818,Z818⟩,Z1726,(R u64 Z2445 64),Z3525⟩⟩,⟨⟨⟨Z183,Z3813,Z183,Z183⟩,(R u21 Z1133 21),(R u101 Z1895 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u12 Z513 12),Z3958,(R u12 Z513 12),(R u12 Z513 12)⟩,(R (R Z1363 u28 28) u59 59),(R u121 Z2093 121),(R u121 Z2976 121)⟩,⟨⟨Z709,Z4050,Z709,Z709⟩,Z1558,(R u101 Z2316 101),Z3323⟩,⟨⟨Z927,(R Z4123 u127 127),Z927,Z927⟩,Z1759,(R Z2537 u81 81),Z3598⟩⟩⟩,⟨⟨⟨⟨Z35,Z3663,Z35,Z35⟩,⟨(R Z985 u81 81),Z4146,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1808,Z2598⟩,⟨⟨Z333,Z3865,Z333,Z333⟩,(R (R Z1205 u20 20) u56 56),(R u37 Z1959 37),Z2826⟩,⟨⟨Z557,Z3983,Z557,Z557⟩,(R u92 (R Z1443 u76 76) 92),(R Z2169 u110 110),Z3105⟩,⟨⟨Z763,Z4072,Z763,Z763⟩,(R Z1603 u127 127),Z2385,Z3436⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1057 21),(R Z1844 u44 44),Z2649⟩,⟨⟨Z400,(R Z3900 u20 20),Z400,Z400⟩,Z1229,Z2020,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R Z642 u5 5),(R Z4019 u20 20),(R Z642 u5 5),(R Z642 u5 5)⟩,(R u85 Z1493 85),Z2218,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z793,Z4089,Z793,Z793⟩,Z1659,Z2413,Z3489⟩⟩,⟨⟨⟨Z139,Z3780,Z139,Z139⟩,(R u85 Z1104 85),Z1870,(R u120 Z2685 120)⟩,⟨⟨(R u65 Z450 65),Z3940,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R u120 Z2054 120),(R u121 Z2937 121)⟩,⟨⟨(R Z670 u69 69),Z4036,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1536,(R Z2272 u76 76),(R u64 Z3274 64)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4109,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1732,Z2468,Z3563⟩⟩,⟨⟨⟨Z247,Z3821,Z247,Z247⟩,(R u21 Z1143 21),(R u37 Z1906 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u12 Z518 12),Z3964,(R u12 Z518 12),(R u12 Z518 12)⟩,(R Z1367 u59 59),(R u121 Z2106 121),(R u121 Z2980 121)⟩,⟨⟨(R Z722 u110 110),Z4054,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1563,(R Z2325 u110 110),Z3331⟩,⟨⟨(R Z932 u81 81),Z4127,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1763,Z2557,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3670,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 Z1023 92),Z4152,(R u92 Z1023 92),(R u92 Z1023 92)⟩,Z1814,(R Z2618 u59 59)⟩,⟨⟨Z343,Z3875,Z343,Z343⟩,Z1216,(R u101 Z1985 101),(R u120 Z2839 120)⟩,⟨⟨(R Z561 u76 76),Z3990,(R Z561 u76 76),(R Z561 u76 76)⟩,(R u21 Z1449 21),(R (R Z2193 u44 44) u59 59),(R u121 Z3137 121)⟩,⟨⟨Z775,Z4077,Z775,Z775⟩,(R u64 Z1610 64),Z2390,Z3446⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3749,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1066 85),Z1851,(R (R Z2670 u20 20) u56 56)⟩,⟨⟨Z404,Z3904,Z404,Z404⟩,(R u57 Z1245 57),(R Z2035 u56 56),(R u57 Z2925 57)⟩,⟨⟨Z647,(R Z4023 u20 20),Z647,Z647⟩,Z1506,Z2222,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨Z801,Z4097,Z801,Z801⟩,(R u37 (R u1 Z1678 1) 37),Z2426,Z3501⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3786,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1109 85),(R u37 Z1879 37),Z2689⟩,⟨⟨Z503,Z3946,Z503,Z503⟩,(R u92 Z1316 92),Z2059,(R u121 Z2941 121)⟩,⟨⟨Z687,Z4040,Z687,Z687⟩,Z1542,Z2276,(R u64 Z3283 64)⟩,⟨⟨Z883,Z4114,Z883,Z883⟩,Z1751,(R (R Z2484 u110 110) u128 128),Z3569⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3833,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1156 85),(R u37 Z1910 37),(R u120 Z2791 120)⟩,⟨⟨(R u12 Z522 12),Z3968,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1393,Z2122,(R u121 Z3027 121)⟩,⟨⟨Z727,Z4058,Z727,Z727⟩,Z1571,Z2336,Z3341⟩,⟨⟨Z956,(R Z4132 u127 127),Z956,Z956⟩,Z1773,(R Z2566 u58 58),Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,Z4138,Z969,Z969⟩,Z1788,Z2588⟩,⟨⟨(R Z296 u69 69),Z3854,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1168 85),(R u101 Z1932 101),Z2796⟩,⟨⟨Z532,Z3973,Z532,Z532⟩,(R u92 Z1427 92),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u121 Z3041 121)⟩,⟨⟨Z749,Z4065,Z749,Z749⟩,Z1582,Z2345,Z3388⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1031,Z4159,Z1031,Z1031⟩,Z1828,Z2641⟩,⟨⟨(R Z352 u69 69),Z3883,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1222,(R u101 Z1996 101),(R u120 Z2897 120)⟩,⟨⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z4003,(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44)⟩,(R u85 Z1475 85),Z2201,(R u64 Z3162 64)⟩,⟨⟨(R u12 Z782 12),Z4082,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1635,Z2400,Z3456⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1080 21),Z1859,(R u120 Z2678 120)⟩,⟨⟨(R Z429 u10 10),Z3910,(R Z429 u10 10),(R Z429 u10 10)⟩,(R u121 Z1274 121),(R u120 Z2047 120),(R u121 Z2930 121)⟩,⟨⟨Z657,(R Z4028 u20 20),Z657,Z657⟩,Z1517,Z2255,Z3227⟩,⟨⟨Z812,(R Z4102 u127 127),Z812,Z812⟩,Z1712,(R u64 Z2438 64),Z3521⟩⟩,⟨⟨⟨Z174,Z3793,Z174,Z174⟩,(R u21 Z1130 21),(R u101 Z1890 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z509 u76 76),Z3952,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1339,(R u57 Z2076 57),(R u121 Z2973 121)⟩,⟨⟨(R Z697 u10 10),Z4047,(R Z697 u10 10),(R Z697 u10 10)⟩,Z1553,(R u37 Z2291 37),Z3319⟩,⟨⟨Z922,Z4119,Z922,Z922⟩,Z1756,(R u57 Z2490 57),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3656,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z981,Z4142,Z981,Z981⟩,Z1799,Z2592⟩,⟨⟨(R Z326 u5 5),Z3862,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1180,(R u101 Z1941 101),Z2806⟩,⟨⟨Z554,Z3979,Z554,Z554⟩,(R u92 Z1435 92),(R Z2166 u110 110),(R u92 Z3088 92)⟩,⟨⟨Z753,Z4069,Z753,Z753⟩,Z1591,Z2353,Z3427⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1038,(R Z4166 u127 127),Z1038,Z1038⟩,(R Z1840 u44 44),Z2645⟩,⟨⟨Z381,Z3889,Z381,Z381⟩,(R u120 Z1226 120),(R u101 Z2000 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z619,(R Z4015 u127 127),Z619,Z619⟩,(R u85 Z1487 85),Z2214,(R Z3183 u58 58)⟩,⟨⟨(R u12 Z788 12),Z4086,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1646,Z2408,Z3467⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1085 21),Z1867,Z2682⟩,⟨⟨(R u65 Z441 65),Z3915,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1288,(R u120 Z2051 120),(R u121 Z2934 121)⟩,⟨⟨(R Z666 u69 69),(R (R Z4033 u20 20) u127 127),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1529,Z2263,(R u64 Z3268 64)⟩,⟨⟨Z819,Z4106,Z819,Z819⟩,Z1727,(R u64 Z2451 64),Z3540⟩⟩,⟨⟨⟨Z186,Z3817,Z186,Z186⟩,(R u21 Z1140 21),(R u101 Z1898 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u12 Z515 12),Z3959,(R u12 Z515 12),(R u12 Z515 12)⟩,(R (R Z1364 u28 28) u59 59),(R u121 Z2096 121),(R u121 Z2977 121)⟩,⟨⟨Z711,Z4051,Z711,Z711⟩,Z1559,(R u101 Z2317 101),Z3325⟩,⟨⟨Z929,Z4124,Z929,Z929⟩,Z1760,Z2541,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3665,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 Z1017 92),(R Z4147 u127 127),(R u92 Z1017 92),(R u92 Z1017 92)⟩,Z1809,Z2604⟩,⟨⟨Z334,Z3866,Z334,Z334⟩,Z1213,(R u37 Z1961 37),(R Z2829 u56 56)⟩,⟨⟨Z558,Z3985,Z558,Z558⟩,(R u92 (R Z1444 u76 76) 92),Z2170,(R u57 Z3106 57)⟩,⟨⟨Z772,Z4073,Z772,Z772⟩,(R Z1605 u127 127),Z2387,Z3437⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3724,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1845,Z2650⟩,⟨⟨Z401,Z3901,Z401,Z401⟩,Z1235,Z2022,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R Z643 u5 5),(R Z4020 u20 20),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1496,Z2219,(R Z3206 u128 128)⟩,⟨⟨(R u12 Z794 12),Z4090,(R u12 Z794 12),(R u12 Z794 12)⟩,(R u37 (R u1 Z1666 1) 37),Z2415,Z3495⟩⟩,⟨⟨⟨Z141,Z3782,Z141,Z141⟩,(R u85 Z1106 85),(R u37 Z1874 37),(R u120 Z2686 120)⟩,⟨⟨Z455,(R Z3943 u20 20),Z455,Z455⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2055,(R u121 Z2938 121)⟩,⟨⟨Z671,Z4037,Z671,Z671⟩,Z1539,(R Z2273 u76 76),(R u64 Z3276 64)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4111,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1735,Z2479,Z3564⟩⟩,⟨⟨⟨Z258,Z3823,Z258,Z258⟩,(R u21 Z1144 21),(R u37 Z1907 37),Z2753⟩,⟨⟨(R u12 Z519 12),Z3965,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u92 Z1369 92),(R u121 Z2109 121),(R u121 Z2981 121)⟩,⟨⟨(R Z723 u110 110),Z4055,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1565,Z2330,Z3335⟩,⟨⟨(R Z934 u81 81),Z4128,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1765,(R Z2562 u58 58),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3694,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 Z1024 92),(R Z4153 u127 127),(R u92 Z1024 92),(R u92 Z1024 92)⟩,Z1815,(R Z2619 u59 59)⟩,⟨⟨Z344,Z3876,Z344,Z344⟩,(R u120 Z1217 120),(R u101 Z1986 101),(R u120 Z2842 120)⟩,⟨⟨(R Z562 u76 76),Z3993,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u21 Z1452 21),(R (R Z2194 u44 44) u59 59),(R u121 Z3138 121)⟩,⟨⟨Z776,(R Z4078 u127 127),Z776,Z776⟩,(R u64 Z1616 64),Z2392,Z3449⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3752,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1068 85),Z1853,(R u120 Z2674 120)⟩,⟨⟨Z405,Z3906,Z405,Z405⟩,(R u57 Z1251 57),Z2042,(R u57 Z2926 57)⟩,⟨⟨Z648,(R Z4024 u20 20),Z648,Z648⟩,Z1507,Z2250,(R u64 Z3214 64)⟩,⟨⟨Z805,Z4098,Z805,Z805⟩,(R u101 (R u65 Z1692 65) 101),(R Z2429 u127 127),Z3505⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3787,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u85 Z1111 85),(R u37 Z1882 37),(R u120 Z2690 120)⟩,⟨⟨Z504,Z3947,Z504,Z504⟩,(R u92 Z1317 92),Z2064,(R u121 Z2942 121)⟩,⟨⟨(R Z692 u10 10),Z4041,(R Z692 u10 10),(R Z692 u10 10)⟩,Z1544,(R u37 Z2278 37),(R u64 (R Z3285 u56 56) 64)⟩,⟨⟨Z901,Z4115,Z901,Z901⟩,Z1752,(R (R Z2485 u110 110) u128 128),Z3570⟩⟩,⟨⟨⟨Z284,Z3835,Z284,Z284⟩,(R u85 Z1158 85),(R u37 Z1911 37),(R u120 Z2792 120)⟩,⟨⟨Z525,Z3969,Z525,Z525⟩,(R u92 Z1421 92),(R (R Z2138 u44 44) u58 58),(R u121 Z3028 121)⟩,⟨⟨Z734,Z4059,Z734,Z734⟩,Z1572,Z2340,Z3353⟩,⟨⟨(R Z957 u20 20),Z4133,(R Z957 u20 20),(R Z957 u20 20)⟩,Z1774,(R Z2567 u58 58),Z3632⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
