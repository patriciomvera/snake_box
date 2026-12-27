import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2754804 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138550545711156) (lf 57349) (lf 57349)) (lf 10847144907794660253702) (lf 127007486173319) (lf 16712016103)) (node (lf 1171471) (lf 7449600047) (lf 5839151123) (lf 2056403)) (node (lf 1677910023) (lf 4161060886) (lf 68725987057755) (lf 3195139)) (node (lf 6375858191) (lf 139100905971869) (lf 53332488618016) (lf 3342701))) (node (node (node (lf 10000343173) (lf 2031736) (lf 10000343173) (lf 10000343173)) (lf 468400752277372936) (lf 6241787981) (lf 16980484301)) (node (lf 3422740499) (lf 35737416605737) (lf 990910679573217476) (lf 136905708208312)) (node (lf 17593863946260) (lf 4094124083) (lf 123709890978005) (lf 3309861)) (node (lf 35736342732817) (lf 516155) (lf 15436906723) (lf 116557896908816))) (node (node (node (lf 11208302727) (lf 125359358771296) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034107016) (lf 5436465223) (lf 17114718415)) (node (lf 29138736029701) (lf 12953460905) (lf 9076770979996205891734) (lf 1144052860663316666)) (node (lf 1946378259) (lf 35738222026781) (lf 9298167940976811278492) (lf 3178821)) (node (lf 864779649611399312) (lf 35738289045536) (lf 1044961022799544484) (lf 125354526933016))) (node (node (lf 9739988966106397196292) (lf 15906250925) (lf 8781650092566125265038) (lf 1071986469257216176)) (node (lf 99516339658901) (lf 32988906012708) (lf 1117015867454570648) (lf 139104060407996)) (node (lf 103914654638221) (lf 95509714830349899919622172) (lf 8523604055) (lf 3178833)) (node (lf 99517145063557) (lf 1459212463857246212) (lf 127008828350631) (lf 139648446742556)))) (node (node (node (node (lf 1106053) (lf 117660629778496) (lf 1106053) (lf 1106053)) (lf 95668787273862) (lf 126457663250566) (lf 15638241449)) (node (lf 113259362508934) (lf 16040468655) (lf 14698602707) (lf 1728691)) (node (lf 5838659603) (lf 101716973658265) (lf 53332555767885) (lf 3293443)) (node (lf 2214830097) (lf 9298023808194401632412) (lf 123709890961569) (lf 3309935))) (node (node (node (lf 13221601413) (lf 123159530176596) (lf 13221601413) (lf 13221601413)) (lf 92919941079177) (lf 5167947789) (lf 139104127590573)) (node (lf 10403111059) (lf 11215841098488869093392) (lf 990910679573102740) (lf 8523849851)) (node (lf 88520954929301) (lf 12819341499) (lf 121510733455517) (lf 3162411)) (node (lf 53328528744465) (lf 8523341871) (lf 59930430971973) (lf 126453501706256))) (node (node (node (lf 13355835527) (lf 139653010145376) (lf 13355835527) (lf 13355835527)) (lf 1532079) (lf 7449731143) (lf 140203773452463)) (node (lf 46731190509573) (lf 1466419) (lf 136903762043093) (lf 68727664902236)) (node (lf 102265051635858) (lf 68723570860061) (lf 69825498701915) (lf 3293509)) (node (lf 29140078370853) (lf 106115557171361) (lf 57731273482279) (lf 139648178307096))) (node (node (lf 92919001325703) (lf 12684992653) (lf 1513254010252525584) (lf 1007715)) (node (lf 117110136316053) (lf 101716973740181) (lf 8255152219) (lf 69827176546366)) (node (lf 8117288054694580748428) (lf 139101174472891) (lf 123710025162959) (lf 3178845)) (node (lf 125906229502117) (lf 125907840311429) (lf 8781695141208057757862) (lf 123156577386536)))) (node (node (node (node (lf 1089541) (lf 136352327729216) (lf 1089541) (lf 1089541)) (lf 22542605918217) (lf 745551) (lf 1941613)) (node (lf 6493974569610265067656) (lf 12819226767) (lf 51132995510293) (lf 16712130775)) (node (lf 5838659591) (lf 136902151184553) (lf 53332555702301) (lf 3211529)) (node (lf 4362346521) (lf 4362592315) (lf 8302034753247350751392) (lf 3219847))) (node (node (node (lf 1105927) (lf 138552693194836) (lf 1105927) (lf 1105927)) (lf 128104447385737) (lf 15906513101) (lf 1957999)) (node (lf 15944596496403) (lf 106114751783057) (lf 51682885648406) (lf 8523833403)) (node (lf 119307280490633) (lf 12819325107) (lf 123709890928797) (lf 3309867)) (node (lf 123705863938201) (lf 105565935583406) (lf 468429893160960036) (lf 85772107743256))) (node (node (node (lf 7305658333200028598407) (lf 136354877866086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094042157) (lf 14966989007) (lf 16040960209)) (node (lf 83418980732527781374738436) (lf 483379) (lf 136903762043033) (lf 68726725247036)) (node (lf 51131384569883) (lf 35738221912093) (lf 6510338135) (lf 3293511)) (node (lf 55528088969221) (lf 869299194305118368) (lf 56631493189671) (lf 1277980))) (node (node (lf 684626317392527492) (lf 1433647) (lf 123709085556881) (lf 811059)) (node (lf 6641530511650192507012) (lf 846777897163571348) (lf 16846135515) (lf 1148555360443678942)) (node (lf 8117414157133615890572) (lf 106115557138605) (lf 140202699579599) (lf 3162467)) (node (lf 1026919682631049348) (lf 125358554259588) (lf 1908841) (lf 138549740404776)))) (node (node (node (node (lf 2483200005) (lf 1753174) (lf 2483200005) (lf 2483200005)) (lf 26940786647049) (lf 1794255) (lf 1639378441399271468)) (node (lf 7674638256168252833928) (lf 1450033) (lf 414377900465750036) (lf 2039929)) (node (lf 117657878806662) (lf 1116998273120764072) (lf 68725718556701) (lf 3277077)) (node (lf 6510092321) (lf 8523358271) (lf 1013430876934635680) (lf 92368640737296))) (node (node (node (lf 2617434119) (lf 126458199326806) (lf 2617434119) (lf 2617434119)) (lf 8560118009301034123428) (lf 15906611405) (lf 1648386740299874350)) (node (lf 46731190509587) (lf 11879686313) (lf 122610110881991) (lf 16980598971)) (node (lf 7969822190145161576596) (lf 16845856923) (lf 139103053717709) (lf 3244337)) (node (lf 106113677861009) (lf 35738221944865) (lf 128108474179749) (lf 1245208))) (node (node (node (lf 13745036271621) (lf 139654620758136) (lf 13745036271621) (lf 13745036271621)) (lf 7315365933) (lf 13893165199) (lf 15906709713)) (node (lf 117108257235091) (lf 12550824083) (lf 136904298930329) (lf 139105000063196)) (node (lf 88521223397525) (lf 68723570810925) (lf 6376087639) (lf 3244363)) (node (lf 10773348923201055662084) (lf 1613893) (lf 468430992672604198) (lf 125354795368476))) (node (node (lf 112710479126669) (lf 4228243495) (lf 5839167571) (lf 2023651)) (node (lf 1677910035) (lf 4228177943) (lf 16846119067) (lf 1148553160883421374)) (node (lf 6375612439) (lf 139101174472877) (lf 53332690051105) (lf 3178861)) (node (lf 6912548903) (lf 1468220762757849094) (lf 66527500738601) (lf 116560312827956))))) (node (node (node (node (node (lf 155653) (lf 139650057355316) (lf 155653) (lf 155653)) (lf 96218610196615) (lf 127008023044231) (lf 15638257833)) (node (lf 113809185431687) (lf 4058562945784431820814) (lf 14430150867) (lf 2056371)) (node (lf 47830433718279) (lf 106115288703145) (lf 53332555816989) (lf 3227907)) (node (lf 423372451980951566) (lf 139100905906333) (lf 123710025179345) (lf 3211631))) (node (node (node (lf 11074084997) (lf 2064508) (lf 11074084997) (lf 11074084997)) (lf 468400752277356552) (lf 7315529805) (lf 16980484269)) (node (lf 3025491222364862709779) (lf 26941055115281) (lf 990910679573217428) (lf 1121531562716496056)) (node (lf 13745371906056) (lf 4228341787) (lf 139103322218715) (lf 3326245)) (node (lf 53328528777233) (lf 8523341883) (lf 1876069) (lf 117657408552976))) (node (node (node (lf 13355786375) (lf 126458870415456) (lf 13355786375) (lf 13355786375)) (lf 163831125229612) (lf 6376005711) (lf 17114718383)) (node (lf 46730922074117) (lf 11879653521) (lf 9076798002144061472918) (lf 2072701)) (node (lf 3959660571) (lf 68723839311931) (lf 9298154428528259072156) (lf 3195205)) (node (lf 1008894837687255184) (lf 35738154827808) (lf 1062975421309026468) (lf 126454038577176))) (node (node (lf 9740061023700435124228) (lf 12684992677) (lf 1712209) (lf 130857723101360)) (node (lf 117108525703317) (lf 32988906012692) (lf 1117015867454554264) (lf 2089087)) (node (lf 121508719763613) (lf 95509714816837451367415836) (lf 8523604047) (lf 3211601)) (node (lf 125906229469349) (lf 1459221259950268420) (lf 131407143297191) (lf 98967321215016)))) (node (node (node (node (lf 1204357) (lf 123158187999296) (lf 1204357) (lf 1204357)) (lf 126455515504774) (lf 126458200121478) (lf 136904835899561)) (node (lf 113261375774854) (lf 12819226791) (lf 14430134419) (lf 1126035161941164210)) (node (lf 188423) (lf 136901614280873) (lf 68725987057749) (lf 3326211)) (node (lf 4362346525) (lf 9298010295745849426076) (lf 123709890896033) (lf 3342703))) (node (node (node (lf 11074183301) (lf 125358553464916) (lf 11074183301) (lf 11074183301)) (lf 128104447402149) (lf 7315628109) (lf 130307497500845)) (node (lf 12013723795) (lf 11215908654132681342992) (lf 1761367) (lf 8389615707)) (node (lf 119307817394327) (lf 12685107379) (lf 139103053766813) (lf 3195179)) (node (lf 53330676293657) (lf 1040447) (lf 59930162274341) (lf 136349106503696))) (node (node (node (lf 11208417415) (lf 126459138850916) (lf 11208417415) (lf 11208417415)) (lf 12483674284) (lf 7449862223) (lf 131407143362735)) (node (lf 46732801187861) (lf 434227) (lf 119311441764505) (lf 68727664902204)) (node (lf 119859250954395) (lf 35738221977645) (lf 6510338139) (lf 3342661)) (node (lf 55528357437477) (lf 106115557105825) (lf 57731273252903) (lf 92369446043676))) (node (node (lf 84122371432581) (lf 15906349229) (lf 15101206735) (lf 1007699)) (node (lf 99516339626117) (lf 103916265447589) (lf 6376087635) (lf 69827176415294)) (node (lf 8117414157133615939732) (lf 103916399665309) (lf 140202833862871) (lf 3277149)) (node (lf 125906229436549) (lf 125908377182341) (lf 9076843046387410583718) (lf 125355600674856)))) (node (node (node (node (lf 1409359877) (lf 138551351017536) (lf 1409359877) (lf 1409359877)) (lf 57727112241189) (lf 181425459019852) (lf 68726792429645)) (node (lf 7674638247921714299016) (lf 16040583343) (lf 50583239802948) (lf 17114783975)) (node (lf 118207768879251) (lf 136902151184537) (lf 68725987057693) (lf 3326217)) (node (lf 6509830169) (lf 69823350956091) (lf 1013431976714764448) (lf 3342715))) (node (node (node (lf 1543577607) (lf 139652204838996) (lf 1543577607) (lf 1543577607)) (lf 128104984289417) (lf 14832738501) (lf 69826438291535)) (node (lf 29138736029715) (lf 12953460911) (lf 47834259308566) (lf 13946306041455445753914)) (node (lf 119307817394313) (lf 12819325083) (lf 139103322218701) (lf 3326251)) (node (lf 106113677893777) (lf 139650796044462) (lf 486445941139210276) (lf 92369177608216))) (node (node (node (lf 1122313) (lf 138553901154406) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 16040730831) (lf 16040960177)) (node (lf 83418980840616371454885892) (lf 417811) (lf 136904298930389) (lf 139105067180253)) (node (lf 33537319477269) (lf 68723839311917) (lf 69825498701903) (lf 3342663)) (node (lf 29140078338053) (lf 869299194305052832) (lf 61029808136231) (lf 116558702215196))) (node (node (lf 756683911430455428) (lf 3288719399) (lf 15101206673) (lf 679987)) (node (lf 7822122132367603810436) (lf 828761849185206420) (lf 14832853147) (lf 1148555360443678910)) (node (lf 4228128795) (lf 106115557138589) (lf 1008928926708973774) (lf 3195235)) (node (lf 1368103) (lf 1630279) (lf 66527500755045) (lf 139649252048936)))) (node (node (node (node (lf 4630683653) (lf 1835104) (lf 4630683653) (lf 4630683653)) (lf 216195324652584968) (lf 14631420108) (lf 16980484325)) (node (lf 1543675923) (lf 35737416622121) (lf 50583239688212) (lf 136905775325369)) (node (lf 1253401) (lf 1116994424494424216) (lf 105180088500219139439820828) (lf 3178789)) (node (lf 18143888220177) (lf 4362592303) (lf 6913040483) (lf 98965710602256))) (node (node (node (lf 4764917767) (lf 136353804124246) (lf 4764917767) (lf 4764917767)) (lf 8560081976655523119240) (lf 15906480269) (lf 17114718439)) (node (lf 46732801122323) (lf 106114751766673) (lf 9076798002144061571270) (lf 17114816731)) (node (lf 7969822186296669536392) (lf 9224227824150620029082) (lf 139103053717661) (lf 3178813)) (node (lf 123705863905425) (lf 292768064666468384) (lf 130307497435301) (lf 116558433779736))) (node (node (node (lf 22541129293829) (lf 139654889193596) (lf 22541129293829) (lf 22541129293829)) (lf 3984766962290204639244) (lf 16040845519) (lf 15906709681)) (node (lf 117108525670547) (lf 102266662445202) (lf 1117015867454570708) (lf 139105000063164)) (node (lf 103914654638235) (lf 68723570810909) (lf 8523604059) (lf 3260747)) (node (lf 10773348927599370608644) (lf 55531042086981) (lf 495453140528185382) (lf 126454307012636))) (node (node (lf 112711552966797) (lf 3154436111) (lf 6107603027) (lf 2023635)) (node (lf 47830433718291) (lf 4161159206) (lf 9224371956933029675162) (lf 9408965512754617893054)) (node (lf 6375858209) (lf 139101174472861) (lf 53332622934096) (lf 3195245)) (node (lf 56627600613383) (lf 1468229558850871302) (lf 15638257893) (lf 123157382692916))))) (node (node (node (node (node (lf 155655) (lf 1572928) (lf 155655) (lf 155655)) (lf 127005338443943) (lf 126458200178887) (lf 136904835915945)) (node (lf 113811198697607) (lf 11879702695) (lf 14698586323) (lf 1859795)) (node (lf 5838675991) (lf 106115288703129) (lf 68725718605909) (lf 3252619)) (node (lf 1318945) (lf 7084401006900703232156) (lf 123710025179297) (lf 3244399))) (node (node (node (lf 13221568645) (lf 2080894) (lf 13221568645) (lf 13221568645)) (lf 97318121824421) (lf 6241755205) (lf 15906480301)) (node (lf 10134659219) (lf 35737416605713) (lf 972894631594852500) (lf 136904768684216)) (node (lf 17593863946248) (lf 8254906427) (lf 123709890977949) (lf 3211559)) (node (lf 53330676293661) (lf 8523341883) (lf 59930162520133) (lf 123154966773776))) (node (node (node (lf 10134610055) (lf 136354475212896) (lf 10134610055) (lf 10134610055)) (lf 1433773) (lf 7449747535) (lf 16040714415)) (node (lf 46732801155093) (lf 12953460881) (lf 9076798001593970114710) (lf 68727731888189)) (node (lf 120407060603027) (lf 33539064504349) (lf 1826911) (lf 3227973)) (node (lf 1008911880453062800) (lf 106115691421857) (lf 1062977070777794724) (lf 136349643374616))) (node (node (lf 84122371432583) (lf 11611185293) (lf 53331750412305) (lf 130857454665904)) (node (lf 99516071190661) (lf 29140413874196) (lf 6376104027) (lf 69827243532351)) (node (lf 103914386137229) (lf 106115557187765) (lf 123710025195735) (lf 3293521)) (node (lf 125905424130181) (lf 125908377247941) (lf 9076870068535266394310) (lf 105564391079976)))) (node (node (node (node (lf 1204359) (lf 125357211287616) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 647245) (lf 16712016041)) (node (lf 26940249612297) (lf 11745419407) (lf 14698569875) (lf 17114800375)) (node (lf 5838659591) (lf 136901614280857) (lf 53332555767837) (lf 3350935)) (node (lf 6509830173) (lf 1564735) (lf 123709622460577) (lf 3252619))) (node (node (node (lf 13221666949) (lf 126458065109076) (lf 13221666949) (lf 13221666949)) (lf 101716705222823) (lf 14027432133) (lf 139104127393965)) (node (lf 7748434236364146507923) (lf 106114751783081) (lf 52232641372183) (lf 8389615675)) (node (lf 101715631349909) (lf 12685107355) (lf 123709890928845) (lf 3244331)) (node (lf 88521223381137) (lf 140200686117051) (lf 486445941139456068) (lf 138548129792016))) (node (node (node (lf 13355901063) (lf 138553766936676) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 6375989263) (lf 1144045712428351662)) (node (lf 46732801122309) (lf 3959857203) (lf 136904298930391) (lf 68727664771132)) (node (lf 119859250946194) (lf 35738221977629) (lf 53332690001999) (lf 3211591)) (node (lf 29139809902597) (lf 106115288670369) (lf 61029808365639) (lf 98966515908636))) (node (node (lf 92918464454789) (lf 15906218125) (lf 123709085573265) (lf 1007667)) (node (lf 117110136348821) (lf 103916265447573) (lf 4501428942933745877018) (lf 69826371108926)) (node (lf 8117414157133615939724) (lf 139100906021045) (lf 140202833862863) (lf 3342685)) (node (lf 810742502202318980) (lf 116561924366468) (lf 9076870068535266164902) (lf 126455112319016)))) (node (node (node (node (lf 2483101701) (lf 139650862661696) (lf 2483101701) (lf 2483101701)) (lf 26940786663433) (lf 1695949) (lf 68726792429613)) (node (lf 7674638256168252850316) (lf 16040452239) (lf 50583239802900) (lf 17114783959)) (node (lf 118207768879239) (lf 136901614182553) (lf 68725718556749) (lf 3178773)) (node (lf 4362346513) (lf 4362592303) (lf 1013431976714698912) (lf 83572547584016))) (node (node (node (lf 2617319431) (lf 123159664394326) (lf 2617319431) (lf 2617319431)) (lf 128105521160329) (lf 15906480325) (lf 69826438291503)) (node (lf 46730922074131) (lf 11879702673) (lf 51682885550102) (lf 17114833147)) (node (lf 6789122479188201341064) (lf 16845889723) (lf 123709890863261) (lf 3178801)) (node (lf 123705863938193) (lf 1581121) (lf 130307766132933) (lf 98966247473176))) (node (node (node (lf 13745036271623) (lf 139653412798566) (lf 13745036271623) (lf 13745036271623)) (lf 4094009381) (lf 14966972615) (lf 16040927441)) (node (lf 86321931657363) (lf 12550840499) (lf 123709622493337) (lf 139105067180221)) (node (lf 33537050976269) (lf 68723839311901) (lf 6510338127) (lf 3162443)) (node (lf 55528894341157) (lf 869299194036617376) (lf 495453140528414790) (lf 117658213859356))) (node (node (lf 1155085) (lf 4228259887) (lf 1008921229322190992) (lf 67076786634802)) (node (lf 7822230218758660702340) (lf 846776247694688404) (lf 16846151899) (lf 1148555360443547838)) (node (lf 6375612443) (lf 139101174472885) (lf 1144037465621479630) (lf 3309923)) (node (lf 3154452519) (lf 56630687948871) (lf 57731273498665) (lf 105565196386356)))) (node (node (node (node (lf 4630814725) (lf 1867876) (lf 4630814725) (lf 4630814725)) (lf 468400752277372964) (lf 1679437) (lf 15906676941)) (node (lf 3422724115) (lf 26941189333009) (lf 121510599237829) (lf 136905708339416)) (node (lf 13745439023113) (lf 1116998273120665752) (lf 105181121531399715726917660) (lf 3195173)) (node (lf 35736342732825) (lf 69823350956079) (lf 194620404039779) (lf 105562780467216))) (node (node (node (lf 4765048839) (lf 138552827412566) (lf 4765048839) (lf 4765048839)) (lf 8560118005452542083208) (lf 8707854109071898083468) (lf 16040911055)) (node (lf 29139004497941) (lf 12953460909) (lf 8191327264458147414166) (lf 17114816699)) (node (lf 7969822190145161576584) (lf 1548349) (lf 139103053652125) (lf 3277117)) (node (lf 123708011454617) (lf 35738289143856) (lf 1062977070778040516) (lf 117657945423896))) (node (node (lf 22541666164741) (lf 11879686309) (lf 14966972559) (lf 130857723298000)) (node (lf 117110136283283) (lf 1482805) (lf 1008925627905638552) (lf 139104999932092)) (node (lf 86322065875085) (lf 68723570745373) (lf 69825364418639) (lf 3293515)) (node (lf 99517413531813) (lf 46734412128261) (lf 131407277777095) (lf 136349911810076))) (node (node (lf 918828891648401540) (lf 7449468967) (lf 5704933395) (lf 2023603)) (node (lf 204823) (lf 4161159190) (lf 1810525) (lf 3162371)) (node (lf 6375858203) (lf 103915996946589) (lf 53332622934048) (lf 3244397)) (node (lf 6912598055) (lf 127008023109831) (lf 136904835916005) (lf 125356405981236))))) (node (node (node (node (node (lf 141838207991812) (lf 116561118134336) (lf 141838207991812) (lf 141838207991812)) (lf 127005338427527) (lf 117661570228358) (lf 16712016101)) (node (lf 95667176464518) (lf 12819243183) (lf 14295916691) (lf 1859763)) (node (lf 188435) (lf 136902151184565) (lf 51133398294557) (lf 3260675)) (node (lf 2214830105) (lf 9298023808194401697964) (lf 123709890961617) (lf 3285391))) (node (node (node (lf 11074117765) (lf 117661971955796) (lf 11074117765) (lf 11074117765)) (lf 101716168335525) (lf 7315497029) (lf 139104127590605)) (node (lf 12013707411) (lf 35737416572945) (lf 990909030104334484) (lf 2056315)) (node (lf 17593863929864) (lf 4501284810151336230938) (lf 139103053766869) (lf 3309863)) (node (lf 35736342700049) (lf 516143) (lf 55531981545509) (lf 125353990062096))) (node (node (node (lf 11208351879) (lf 138553498501216) (lf 11208351879) (lf 11208351879)) (lf 1532077) (lf 6375989319) (lf 140203773452495)) (node (lf 29139004465157) (lf 7084346957107568115856) (lf 123709622509781) (lf 68726792364093)) (node (lf 120409073885339) (lf 68723570860085) (lf 53332690034775) (lf 3260741)) (node (lf 1351717) (lf 106115691389089) (lf 1892455) (lf 138548666662936))) (node (node (lf 92918464454791) (lf 15906218149) (lf 53331750395921) (lf 129757943038128)) (node (lf 117108257235077) (lf 32988905898004) (lf 6241869907) (lf 69827176546398)) (node (lf 6936696433977169445004) (lf 106115557187741) (lf 140202833862875) (lf 3342673)) (node (lf 99517413499013) (lf 117111747289221) (lf 9076870068535266394278) (lf 1376296)))) (node (node (node (node (lf 9798992004) (lf 126456722931776) (lf 9798992004) (lf 9798992004)) (lf 26940786663461) (lf 745549) (lf 1117020816129425576)) (node (lf 2951695242168969052172) (lf 16040452263) (lf 1744981) (lf 16712130791)) (node (lf 712727) (lf 106115288604825) (lf 68725987057741) (lf 3178761)) (node (lf 2214797329) (lf 4362592315) (lf 1013431976714764496) (lf 3187075))) (node (node (node (lf 13221798021) (lf 136353669906516) (lf 13221798021) (lf 13221798021)) (lf 97318121808009) (lf 14832771277) (lf 1135037413527748780)) (node (lf 1220629) (lf 11879702697) (lf 51682885648454) (lf 8523833435)) (node (lf 119307817394325) (lf 16845873339) (lf 139103322218709) (lf 3260715)) (node (lf 106113677893785) (lf 140200686117039) (lf 486445941139456036) (lf 139647641436176))) (node (node (node (lf 13356032135) (lf 139653278580836) (lf 13356032135) (lf 13356032135)) (lf 3288703013) (lf 14027448519) (lf 16040960233)) (node (lf 83417800140907063963435012) (lf 3557187603) (lf 123709622509721) (lf 563017030879117372)) (node (lf 1286173) (lf 68723839311925) (lf 69825498701911) (lf 3227975)) (node (lf 55528894308389) (lf 869299194305118384) (lf 61029808365607) (lf 105563585773596))) (node (node (lf 92919001325701) (lf 8707709976289488437388) (lf 15101206733) (lf 811091)) (node (lf 117110136283269) (lf 846777897163571364) (lf 14967087323) (lf 140203773386943)) (node (lf 8117414155484147122316) (lf 139100906021021) (lf 140202699612375) (lf 3318163)) (node (lf 1026915284316102788) (lf 125358017388676) (lf 9076870067985174806694) (lf 136350717116456)))) (node (node (node (node (lf 4630585349) (lf 1736788) (lf 4630585349) (lf 4630585349)) (lf 57727649128487) (lf 1794253) (lf 1639370194458083372)) (node (lf 7674638256168252850312) (lf 8781505959783715618958) (lf 46734747664404) (lf 16577781975)) (node (lf 83573018345606) (lf 864792845361676440) (lf 51132995575837) (lf 3227925)) (node (lf 6509830161) (lf 532543) (lf 1013431976446263456) (lf 85771570872336))) (node (node (node (lf 4764803079) (lf 125358687682646) (lf 4764803079) (lf 4764803079)) (lf 6789194545579406164104) (lf 13758931085) (lf 1648378493358686254)) (node (lf 29139004465171) (lf 106114751766697) (lf 119311441748167) (lf 16980599003)) (node (lf 7969714099905612644488) (lf 12550824091) (lf 139103322218653) (lf 3211569)) (node (lf 123708011454621) (lf 35738356260897) (lf 130307766132901) (lf 105563317338136))) (node (node (node (lf 22541666164743) (lf 138555109113976) (lf 22541666164743) (lf 22541666164743)) (lf 7315234853) (lf 16040714439) (lf 16040927409)) (node (lf 99516071190675) (lf 12148170899) (lf 136903762026649) (lf 139104127525053)) (node (lf 3394471143134332141580) (lf 33538661785629) (lf 8523620447) (lf 3195211)) (node (lf 55528894275589) (lf 869298094524989600) (lf 495453140528414758) (lf 123155772080156))) (node (node (lf 95118293082253) (lf 7449485359) (lf 1728595) (lf 2056439)) (node (lf 1237015) (lf 846777897163456660) (lf 14967070875) (lf 1148555359906676926)) (node (lf 4228128791) (lf 106115557073053) (lf 1843297) (lf 3342691)) (node (lf 2751782919) (lf 56630687883271) (lf 66527500754985) (lf 1474612)))) (node (node (node (node (lf 9463472261) (lf 1884262) (lf 9463472261) (lf 9463472261)) (lf 468396903785332744) (lf 5436448837) (lf 15906676909)) (node (lf 5570207763) (lf 35737416622097) (lf 121510599237781) (lf 136905708339384)) (node (lf 144128933447761928) (lf 4228358203) (lf 105181121517887267174711324) (lf 3227941)) (node (lf 53328528777241) (lf 8523358271) (lf 15504023779) (lf 1179664))) (node (node (node (lf 10134560903) (lf 139652339056726) (lf 10134560903) (lf 10134560903)) (lf 8560118009301034123400) (lf 1695823) (lf 16040911023)) (node (lf 46731190542357) (lf 11879686289) (lf 9076798002144061571222) (lf 16846119099)) (node (lf 7969822190145161560200) (lf 35738222026805) (lf 8265136760400524181660) (lf 3350935)) (node (lf 123708011454609) (lf 35738289143840) (lf 1062977070778040484) (lf 123155503644696))) (node (node (lf 22541666230281) (lf 12685025453) (lf 16040714383) (lf 130857723297968)) (node (lf 86321931657349) (lf 33538661720085) (lf 1117012018962530456) (lf 1139548160517701820)) (node (lf 103914654638229) (lf 95507501207548606221221916) (lf 6376054863) (lf 3342667)) (node (lf 125905692598437) (lf 55531042021381) (lf 128108608413863) (lf 138548935098396))) (node (node (lf 918828892453707908) (lf 4228243471) (lf 6107619411) (lf 2056419)) (node (lf 5838675991) (lf 3355754518) (lf 53332555817045) (lf 3187075)) (node (lf 6375858199) (lf 139100905971885) (lf 53332622835744) (lf 3309933)) (node (lf 6912532487) (lf 118211393151111) (lf 128108608659625) (lf 126455917625396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x62c42ec397077d 0x218635486ea90bf 0x11e425848638756 0x1b24335849290cb) (w 0xeb41d7824a90cf 0x21ae33586ea90d3 0xb8a436c5510969 0x21c6165886f818a)) (q (w 0x21ce1b9830505e1 0x21d634a85710975 0x21de2ec867105fd 0x218a43cc0c50241) (w 0x7d417d487b8aae 0x1cb40ec82430752 0x1c0c37f87050e36 0x48243ec0070dfa))) (q (q (w 0x20c049487f820a 0x1bc2041c41b00fe 0xfba440c67b0d02 0x1284251861b005a) (w 0x220e24286b70db2 0x1bac442c66d05f9 0x222633984b0910f 0x222e36c86810945)) (q (w 0x43c446c2cb05f9 0x224635a86d8911f 0x12fa449c4790929 0x158425848958d2a) (w 0x130a44bc479021e 0xb8a25ec4bd0cf6 0x3fc43644c3817a 0x2266145820a90db)))) (q (q (q (w 0x226e40883150fc9 0x2276400861b0ff9 0x1f9244fc6770db1 0x1752450c309060a) (w 0x135c40b45d58b36 0x22963dc88211147 0x2084453c4d91035 0x1b72455c7b91153)) (q (w 0x3a425148ad8d6a 0x22c6189889a915f 0x1a84459c68d1049 0x22de3218296916b) (w 0x1fba45cc7910ead 0x1fbe44d88b1061e 0x1f2444dc3751159 0x205a458c7b70f8e))) (q (q (w 0x22f640d88bb89aa 0x22fe40d84cf1031 0x1ecc3db83110f89 0x19ac37347ef8fde) (w 0x1ecc18187b69183 0x1ad436d48c39142 0x231e1cc86ea918b 0x92a464c5f31081)) (q (w 0x3a43e948cb83ba 0x19f417848cd8f9a 0x234615b824a919f 0x234e3e7830f0f95) (w 0x9ee13f827b05f5 0xb9213fc2c107ad 0x1a4441f48d58596 0x3a43fb48d78d1a))))) (q (q (q (q (w 0x1b8246dc81711b3 0xc3c3f148dd8c36 0x1d7246fc8a10fea 0x90c20987310ede) (w 0x238e34886a091c3 0xbc2472c8211032 0x3a473c0dd05ae 0xb041e748e981ba)) (q (w 0x23b6321865e91d7 0xdd436e48ef8c36 0x90c386873291e3 0x23ce24184a28e67) (w 0xdd40ee8869079d 0x23de33885b091eb 0x92a47cc3810db9 0xe341e048fb8d72))) (q (q (w 0x38407187f891fb 0x14ec25148cd919a 0x240612e824a91ff 0x14f4481c6210dc1) (w 0x20842688818920b 0x242635a88f8920f 0x1f1a485c68d0d3d 0xc2c34f490d8a16)) (q (w 0x1fec0de87f4921f 0x244e16082409223 0x24560d881af1015 0x125a48bc6110dc1) (w 0x1abc375491988f2 0x246e35b84fa8d5f 0x106a48ec5330b1d 0x19cc24b491f8a56)))) (q (q (q (w 0x1cc639882429243 0x23e2491c68d0d41 0x10cc20d49258a6e 0x12340a284fa924f) (w 0xadc0ee8240828b 0x21ae43584b09253 0x92c02582ad047d 0x24a405582d50232)) (q (w 0x6bc070813e9253 0x6bc1bd83d69257 0x144c1ad86cc925b 0x23a607788e8925f) (w 0x1fe2498c6a90d99 0xbea499c7bb061a 0x37c09f49358732 0x1afe35f868a926f))) (q (q (w 0x1e0a49cc1990af9 0x18dc45cc4131172 0x24f633688c69277 0x199249fc39f0781) (w 0x1bc24a0c209045a 0xa1433249438d6a 0x251e3c68702928b 0x92a4a4c0070e5a)) (q (w 0x21824a5c36d06fe 0x251c3ac494d873e 0x87a4a3c413000e 0xb2c170494f803a) (w 0x254e3c6875892a3 0xbea4aac6690b5d 0xe0c12549578596 0x14f448f495986de)))))) (q (q (q (q (q (w 0x256e0e785b0923f 0x2b2385c70d0e15 0x19bc2d6470d85ae 0x13c104495d8926) (w 0x124c1ec85bc92bf 0x258e0e7821c92c3 0x1a2a4b2c39912ad 0x32c24a49678d6e)) (q (w 0x92a4b5c50d12d3 0x1adc35c841b0c5a 0x247c4ac86e10dba 0x1b24308865e8c5b) (w 0x188420d496d8d52 0x25c622a840692df 0x197c22786250835 0x98432e49738cca))) (q (q (w 0xc441d849758cca 0x1be435e828b0412 0x1a7c20384550de2 0x12e434e4977809e) (w 0x1bc24bcc6f90973 0xec419a84b98972 0x25e414582090622 0xcd602789770d3e)) (q (w 0x18ba4bbc4c90d39 0x1bc24bdc65d12ea 0x8b4104497d92e2 0x25c437c497f850a) (w 0x260635e824a92e3 0x178c2ef868f0669 0x113c4a28940866b 0x113c3324941880e)))) (q (q (q (w 0xa144c1c407128b 0xf0a4c2c04f0412 0x26124c3c6650532 0x260a4c2c5df0bc6) (w 0x178c0278985045a 0x21ec41949858bbe 0x177c347898512ee 0x177c347869f066a)) (q (w 0x262605f87cc930b 0x200a4c5c6a90d91 0x1a7c185822d12da 0x142c2f185df0d1e) (w 0x7cc4b28804931b 0x20541a78870931f 0x1a7c188898d131e 0x1a4c6c5df0d1e))) (q (q (w 0xf3a381c7050e06 0x1252382c28b050a 0x2646172898f8ce6 0x25b6104828512d9) (w 0x197c33284310c5d 0x26562ab857c9327 0x4924cbc33d0d99 0x25b4412499980be)) (q (w 0xcd44c2850b131a 0x1ee42f185df009e 0x25b621683ec866b 0x1afa4c2c0f70601) (w 0xd3c366498d8912 0x267621386c89337 0x92a4cfc0af0935 0x31446a49a1840a))))) (q (q (q (q (w 0x26961ef881c9347 0x1b224a4c9490485 0x19b417149a78c22 0x266e4cd834f018a) (w 0xbea396c72d0485 0x19ac36449a98ce2 0x19a42d649ab892a 0x1d663ac8412935b)) (q (w 0x92a4d7c3650495 0x1b321bec37d06d6 0x26ce24989b18cd6 0x209441186b50971) (w 0x26d612383b08973 0x178c2ef868f0971 0x26de30d85be8973 0x1f424dcc42f0cb9))) (q (q (w 0x98c17849bb817e 0x26fe06282e4937b 0x67c4e0c0fd10f1 0x7cc4b2862d0f9e) (w 0xff419a84b9040a 0x1a7a316c7f70f72 0x243c31649c38622 0x18b634785df1386)) (q (w 0x27024c4c0c51311 0x18a42df49c38326 0x271e07e8300938b 0x1fda4e4c2c91269) (w 0x272440283071382 0x188420d86b70d16 0x82414281930cbe 0x1a7425b869f03e6)))) (q (q (q (w 0x178c2ef804f0d1e 0x1a7a25bc3fd0bc2 0x18b425b45e18d1e 0x12de3dc83350972) (w 0x1a316c66d0dd5 0x271a37ec6ff0dfa 0x12e625c81f30732 0x1a7c18389c31001)) (q (w 0x12e440985df0d1e 0x1bfe1d589c68973 0x1ee419a84b70971 0x12de286857c866b) (w 0x21fa25cc19f0af9 0x15142be49c98326 0x273608081249397 0x1bca4e7c3970601))) (q (q (w 0x137434e49d18d6a 0x123c19a85df0d1e 0xb2c17f43358aee 0x1a74264898293a7) (w 0x1a3c34f897f102e 0xcd42f185df009e 0x2bc27e84a2866b 0x2756243800e9307)) (q (w 0x275e259867305fd 0x4924ecc3eb0b81 0x30409349db81fa 0x3dc2a284be93bb) (w 0x278633686cc93bf 0x25dc20349e385c6 0x1a7c268894093cb 0x177c027868f0d3a))))))) (q (q (q (q (q (q (w 0x1a8a19ac3350bc6 0x32c171494189ae 0x255a4f4c35b13cf 0x120c25f49eb872e) (w 0xce419b868a93db 0x27be1ad87ce866f 0x1a8a4f8c66b095d 0xdc44d749f3861a)) (q (w 0x82418a869e935f 0x27de26b869c93eb 0x1a724b8c97912e1 0x27d24fcc84909b2) (w 0x13c4fc89710516 0x824145897093eb 0x25cc4c04971809e 0x25c4102897d0d76))) (q (q (w 0x178c34785df12fe 0x7cc4e34971809e 0x1a724bcc979071a 0x25e43df897d899a) (w 0x178c2ef868f12e2 0x177c347869f066a 0x178c19a89f5104a 0x12922efc68f0bbe)) (q (w 0x158446345e38906 0xd6c28c86cc92e3 0xb9433885ae92f3 0x1994218865e92ff) (w 0x27e626486a293eb 0x26ba4fdc28d0115 0x27f61ea83d10562 0xbba4ffc5191125)))) (q (q (q (w 0x19dc33e86db0b6e 0x1a7a500c6a50d42 0xaec4344a038c0e 0x238a502c3d107ae) (w 0x9741774a07899a 0x282613086db0d06 0x1252505c2b307a9 0x134c3504a0d8a32)) (q (w 0x2846300869e941f 0x15a425d4a138d1e 0x12242b284ba942b 0xf5c12e82f6942f) (w 0x13142c284c09433 0x286e02f879e8b0b 0xd9e1b383770495 0x1d0a50ec2bd07ad))) (q (q (w 0x287e3b187438f22 0x91c16a81ef05dd 0x288e0db83d69443 0x2896319863511c1) (w 0x1a92513c66f0bb1 0x10409e4a298c02 0x28b62b088629457 0x1b6a50ec3711439)) (q (w 0x11ac2cb4a2f8c22 0x11ac2b485969463 0x159429285929467 0x4f40108138946b) (w 0x28e614283d4946f 0x12ca51dc68305e1 0x131c4f64a27944e 0x8401182f693db))))) (q (q (q (q (w 0x28fe2fb881e947b 0x2402520c61b0db5 0x10c2f54901850e 0xbdc16a89009487) (w 0x1292522c3d705e2 0x19fc3794a4781d2 0x292e34985ef1493 0xbba505c8691415)) (q (w 0x18ec3784a4d8d0e 0x294634382f2949f 0x1662529c483148d 0x1c2c0034a558862) (w 0xf5414986628e17 0x1a5c2f54a578566 0xe2252cc59f0bf6 0x7ac1794a5b8492))) (q (q (w 0x297e2cd85d694bb 0x22524dec9bd05e5 0x2408c4a618ad6 0x9c0b84a638016) (w 0x299e2cd85d894cb 0x3ca534c9810de5 0x128a535c00d0012 0xda41254a6d8a5e)) (q (w 0x32c5064a6f86f2 0x914124838a94e3 0x29d62cf85e494e7 0x1ba253bc0250949) (w 0x190c4c04a798d52 0x1f6a53dc6f90dea 0x1f4253ec85306aa 0x1bd253fc82306aa)))) (q (q (q (w 0x19b435382fd071a 0x104c4a987449503 0x19fc2e1495387c6 0xdd452283d09507) (w 0x1bdc33b86f8948b 0x46616b81188def 0x1be6013826503dd 0x25da4fdc04713f5)) (q (w 0x1a444fc49778d22 0x294e2658a5293f3 0x24aa439c0e110e5 0x43c4e7492b860a) (w 0x28261bf8a08939f 0x1a494c3031251 0x1c0400347098e12 0x1e38380068e03))) (q (q (w 0x90a383c7290485 0x1cbc12147298e56 0x1cae3aa84128487 0x104a397c7570825) (w 0x1d7420947558eb6 0x104e3af84128eaf 0x16723adc7770b39 0x1dd42ce475d8ee6)) (q (w 0x16763b8859c8ebf 0x1c1a359c7930d65 0x1e3c39547078f1e 0x16763c7859c8e57) (w 0x1dea38ec7910e39 0x1e4438047718f22 0x1ca63c887288e03 0x1d72397c7910e5d)))))) (q (q (q (q (q (w 0x1e3438b475d8f22 0x1c7e3c6871e8e2f 0x1d3a3a2c78d0e89 0x1e1c3a3474f8f1a) (w 0x1e3c380068e8f 0x1d52121c7870485 0x1dbc3a447558f0e 0x1d463b787508e93)) (q (w 0x1c223b2c76f0ec9 0x1dbc3ab47098ede 0x1c8e39f87228eaf 0x220a389c73f0e25) (w 0xc0c47a473f882e 0x20e00480828edf 0x106a3b9c1cf12fd 0x223a3bac8810c82))) (q (q (w 0x73c2d94777872e 0x73c47b82e08ef7 0x1e362b6841a8f0f 0x222c24286210eea) (w 0x1f7a3bac52f0946 0x20723c7c34d069e 0xb344a447918bf2 0xb8c0e68793859e)) (q (w 0x8c0f7488385ce 0xbf247ac2f3137a 0x25fe1cb88f7821e 0x16fc16a861f0711) (w 0x78c52882f705e6 0x11bc32e4a858c12 0x159c3c64a878c3a 0x2a2613586dc8f1b)))) (q (q (q (w 0xbc2545c3ab111d 0x1a0c35e89bd0712 0x2a3e16582e2951b 0x3a548c39f077d) (w 0x2a42549c0d901ce 0x18ec32f4a95869a 0xa4c1d84a978c06 0x2a6635a89430dea)) (q (w 0x2a6e2af85590ead 0x163a54ec1e105e5 0x2a862b68a9f88d6 0xbf2551c35510bd) (w 0xebc1ea4aa581fa 0x2aa61ec84a6954f 0xb54555c02b05dd 0xa1c1258a219442))) (q (q (w 0x29141eb83d11412 0x16bc33486c89413 0x11f423d8946955b 0x2ac649082e2955f) (w 0x1b8436e826111f5 0x1a4426486a084c3 0x2ad635a86f49567 0x7ba504c3751411)) (q (w 0xbbc178802b04ce 0x2ade37086dd0d06 0x288616a8a2105e1 0xac615d82b10495) (w 0x1cc215dc0f90e05 0xbe41d1821d0396 0x15243574ab98752 0x2aee34084c08d5f))))) (q (q (q (q (w 0x15f255ec1f914bd 0xbe41104abf8a96 0x3f444342f9824a 0x1a9c36e4ac18756) (w 0x2b1616889489587 0x15c07c87091571 0xbe617c812100ba 0x1c2a55cc4270935)) (q (w 0x49406180b50202 0x2d40904ac7824e 0x15c3854ac981f2 0x2b1e5648ac700ba) (w 0x3e4565c2d305f9 0x15262a4857c959b 0x1a5455a4acf89fe 0x2b4e27f8abe95a3))) (q (q (w 0x48256ac56f0835 0x1ae436e4ad781fa 0x90e121873c95b3 0x1c38c436386c6) (w 0x15262818548800f 0xf8203fc43700fd 0x1c662d685af03a2 0x48239ec02f07dd)) (q (w 0x1cf256dc0f90162 0x7e42ec473d886a 0xeac2ab86ec95bb 0x2b86293841a95bf) (w 0xbfa571c66d05f5 0xe943754ae583ee 0x273602b89cc95cf 0x160215dc1010575)))) (q (q (q (w 0x1cec1af4ae98a16 0x1cee1c683d286bf 0x129c21b802907dd 0x1b32575c0ed02e2) (w 0x2bbe1a48aed8d5a 0x1ba2578c6950df5 0x1bb2579c27504ee 0x1bf257ac27504ee)) (q (w 0x16ac092821f0072 0x124c02f80c3016a 0x1d9423d8469092a 0x18643bc877f0e56) (w 0x16042be84230886 0x1d84569872a95ef 0x21a45684af988d2 0x276a57dc8c50c46))) (q (q (w 0xf6c57c8afd80be 0x2b1c3b34af98886 0x49401c821e95ff 0x1de430c4b0180ae) (w 0x2c0e12984230e56 0x15f42c08af912b9 0x2314567882495f3 0x15f422186111606)) (q (w 0x2b3e1ba8af90b02 0x11a257bc25315ed 0x2b3c40282a715fe 0x16042be844307b6) (w 0x64c4118af712ba 0x9cc5718af2959f 0x1c1c39a4ae384ea 0x6c2d942ab8556)))))))) (q (q (q (q (q (q (q (w 0x11a439587608e6b 0x19c410782fa8ec3 0x186257bc5ad0b66 0x1c2c3a54af984a6) (w 0xbfa57fc01b07c2 0x49a581c125042a 0x74402e85b30036 0x2c0c07c81010e02)) (q (w 0x1dc457c87190ce2 0x1d0e23487630e86 0xdd42ab8afb1049 0x20123b1c57d0a8a) (w 0xe3457b4771854e 0x1a5420f84230dea 0x155c41287430d6a 0x151456787630ee2))) (q (q (w 0x64c2c0857d0886 0x1d8e33885d88e87 0xc023a1c7431045 0xbea3b8c27504e6) (w 0x9443684acf84ea 0x184c1ed895c95ef 0x2bee1a18aec95f3 0x1604221854b0ec1)) (q (w 0x107c4d686c8960b 0x64c2c08b050c26 0x287e50f8468935b 0x26b2003c00701a5) (w 0x34e3a1819315fa 0x34e06981930af9 0x297a3a1c03b0bb1 0x214a4d6c27704e6)))) (q (q (q (w 0x49a582c6f70c76 0x16ba583c05d0186 0xf6c5574b098b36 0x1f7a585c4950936) (w 0x1d0a586c37506e6 0x1c0c39c47438072 0x2c4620f83e0961f 0x1992589c38d05f5)) (q (w 0x166c2d64b158c76 0x1cd60e88734962f 0x2c66212842b0b65 0x1dac05a80b10a3d) (w 0x147e3ac87550e06 0x1c6638c84910b59 0x2c6e17a86830db9 0x2bfa58ec7330f01))) (q (q (w 0x10ac2d64b1f8922 0x2c8e31d86f69643 0x16c210cc21913b5 0x48433882d3163e) (w 0x3f458c8b011606 0x34e06981930432 0x129a10cc59b0e85 0x11143734b018906)) (q (w 0x1b2a581c5530afe 0xefa58cc61504a2 0x26c00343938726 0x2c96017800e800f) (w 0xe461a18391077d 0x255630a89551631 0x207258cc62303dd 0x6410f40d381a6))))) (q (q (q (q (w 0x2bde1298af6964f 0x88a594c63b0df5 0xf02595c1d100ba 0x84417f4b2d8736) (w 0x34c1cb83c0965f 0x49c01c80069663 0x2182003c221024a 0x2bc0904b338aae)) (q (w 0x1e7c0d98aea966b 0x1f4440b83730906 0x2cac003880500be 0x144c27e800785ba) (w 0x1d645618b02966f 0xdd4561c8ad104a 0x2b0c4114b399046 0x20143818b389587))) (q (q (w 0x1c281851115b6 0x34c4e68b2b166e 0x2052003cb3109fa 0xbe256dc8131212) (w 0x111430886ed0e32 0x1a9c334857f0dbe 0x1d643a08b030aa6 0x1c0c37e838115b6)) (q (w 0x273427e88130f9e 0x5bc005814c85f3 0x2b0a2a9c6f903de 0x2b244e68703161a) (w 0x2c1c56482f9160e 0x142c284850d09fe 0x13f40698b31000e 0x120c07684a6800f)))) (q (q (q (w 0x1e0c9800685f3 0x16ca38cc17f0241 0x108c4ae4ac3838e 0x107c50f495d883e) (w 0x17c3b04a1f9622 0x2c3607e82fe95b7 0x16b42d986710422 0x17c50f8adb0846)) (q (w 0x110c595854b13b6 0x104a50fc5810afa 0x34c50f4adb8a96 0x10cc2a040d3800e) (w 0x19044a14a1f894a 0xdfc31188c49623 0x1d9c57e84689657 0x15f44ae8443158e))) (q (q (w 0x64c06980070b02 0x107c2118866800f 0x1d5c3bf861681a7 0x25763c586368ecf) (w 0x2522003c0071039 0xe4458389cd1592 0x15f257ec2a10536 0x1e440034b318a16)) (q (w 0xd0c1c940079032 0xa6c15087308727 0x2ce627184be966f 0x1bea003c0071041) (w 0x11ec2494b3b8cfe 0x24f649e82fc967b 0x29a259fc86914f5 0x29a615e82b310d2)))))) (q (q (q (q (q (w 0x17623c4c7890c6d 0x166c2fa8abd0892 0xfcc25e4b4183f2 0xa3c1254b4381ee) (w 0x19fc35c85eb0bca 0x2d1637086dd0c46 0x128c252843307dd 0x2d2600580dd168f)) (q (w 0x45a5a5c6b90db5 0x12fc25d804d1692 0x2d3634884830992 0x2af257ecafd0781) (w 0x18ec40f8abd8bea 0x1bfa5a7c9430c62 0x85641283c1042a 0xe5c57e8823169e))) (q (q (w 0x1a4408d8b4d102e 0xc0257ec81d000e 0x180440f8b4d83f2 0x106a5a7c97701fa) (w 0x2fc3e888f90a7a 0x1ad42b7857115ae 0x205c5988823042a 0x2bf42a28397169e)) (q (w 0x17b210ac805000e 0x188c36d4afd8c7e 0x1c0a5a7c24b1296 0x2d464e68ac9160e) (w 0x249e25189270949 0x18ec378867f0bcd 0x19fc2f24b538c02 0x2d4c31d83350de2)))) (q (q (q (w 0x8544ed4b538c02 0x2d561cb89c6842b 0x2d5e24184c90945 0x1bb25acc60112ed) (w 0x119c2c04b5b8c62 0x2d7e289857c96bb 0x2d8615e82b30495 0x17641fc8ac70ea5)) (q (w 0x7e42cd80571682 0x205c40f80fd024a 0x2b1e30085f1103a 0xbca595cb2b10d1) (w 0x2acc5634b638d06 0x1a4410a83070d3e 0xfcc2624007800e 0x1a142f5421581ee))) (q (q (w 0x64c0034ac7898a 0x2d9635386c8800f 0x1bfa49ec3991279 0x2aac1784b6783f2) (w 0x2da64c284bc9557 0x3a517c33d145d 0x1aa43734b6b8916 0x25ee320897a96db)) (q (w 0x1bca5b7c07902e1 0x14e44484b718c86 0x1c40c4b738c42 0x2dd6346869c800f) (w 0x1b6c5558b1905dd 0x265a58cc6770cfa 0xa7c59649978d4e 0xe544d683c0965b))))) (q (q (q (q (w 0x3f41cb82fc935b 0x2de621a83ee96ef 0x185c1f187490efd 0x125412c801b16f7) (w 0x184c1ed886696fb 0x2e06105823a96ff 0x2e0e1ca81fd05f5 0xaec5c2c1ff05fd)) (q (w 0x2e1e398872d0e12 0x7e04b801f0129 0x12ea5c4c6110da1 0x30c24d4b8b8ade) (w 0x177c2f34b8d87be 0x1a3437185e50bbf 0x2e461a786ca971f 0x17745c9c4570811))) (q (q (w 0x1a4426886a0972b 0x2e660d284b6972f 0x286643483711431 0x7ba5cdc5450dd5) (w 0x2e7636d82670c36 0x1b625cfc52f0951 0x2e8e35b8ba18c36 0x2e96349863b14d1)) (q (w 0x290a5d3c46f0835 0x18742e24a438082 0x2eae30e86669753 0x23125d6c66b0961) (w 0x190c53783cf0ca6 0x188c3704baf93a2 0x12fc22a84089763 0x1a4424584c11767)))) (q (q (q (w 0x2ede30386a4976b 0x28745dcc86907a1 0x2ef608788649777 0x2efe01785b903dd) (w 0x2f0609c803f027d 0x2f0e37e874107c5 0x16fa5e2c33d1261 0x1bc25e3c61f03d2)) (q (w 0x37c007464f8c9e 0x179419a85e69793 0x2f2e2cf85be866b 0x2f362fe859f0b79) (w 0x2eba5e7c4830981 0x118c3314bd19656 0x2f563468a0297a7 0xdec5ebc53b1159))) (q (q (w 0x17f42cf833497b3 0x227c5014bdb8d1e 0xac41eb489f8c36 0x28f404942b18366) (w 0x2ad25eec29103de 0x26f45df4bdf8d1a 0x2f8644d87f0977f 0x7ba5f1c4c711e5)) (q (w 0x14bc3704be58c0e 0x14042a3857c97cf 0xd4c57b83c297d3 0x2b340fe8ac497d7) (w 0x1252562c30105fa 0x12ca275c4e509d6 0xc0c13f4bed820a 0xf44199890084ff))))))) (q (q (q (q (q (q (w 0xb42514bef87ae 0x6f42c94bf18942 0x2fd6054811697e7 0x2c925fbc19f0b01) (w 0x2fe617b82f105ae 0x4825fdc0bd0241 0x153c5cc4bfd8356 0x300632186f697ff)) (q (w 0x1544601c18d0af9 0x22be26a88ae980b 0x2ca2603c4730b29 0x78c17b4b298d26) (w 0x1a4c5274c098612 0x302e2b686f6949f 0x1a5c2604c0d8c82 0x30461bd86e0981f))) (q (q (w 0x1b72609c2c11259 0x2fbc17b4c1586f6 0x78c18182f697df 0x16ee2dd84a6982f) (w 0x18a435a83790db5 0x306e35a89249833 0x307625f84550981 0x307e34884c9097d)) (q (w 0x21fa610c1ab0af9 0x11542ba4c23817e 0xbc2612c4bf0982 0xb2c5524c27860e) (w 0x30ae2698a6c9853 0x30b625184330949 0x21d250fca1f0945 0xccc37a4c2f87fa)))) (q (q (q (w 0xa9c1e043398672 0x136418986a49863 0x30d616586749867 0x1a3c61bc6010d39) (w 0x30ee1d58c289873 0x12a261ec1b70b29 0x181c34e4c3f8a5a 0x12ec02684be9883)) (q (w 0x310e1ff84bc809b 0x31161cb81990781 0x1a4424184c90099 0x3126348869c988f) (w 0x17024bec69112f9 0x12c2604c4b87da 0x313e2378598989b 0x2e3a5a9c68f16a5))) (q (q (w 0xbac2df4b8f8c76 0x16d434e4c518db6 0x314e4458b9f0cf6 0x315630d862107dd) (w 0x8fa62bc54f1299 0x23fa62cc069061e 0x120c26588ff81c6 0x31761ad82e298b7)) (q (w 0x300262fc6810db9 0x194c1e94c61871a 0x31961828a4498c7 0x319e33b86810099) (w 0xefa52aca550dc1 0x11bc2c84c69833a 0x31761658c5c8b23 0xefa635c373182d))))) (q (q (q (q (w 0x31be1cb8c6d8322 0x9fa638c2c10ccd 0x122c0564c7386ea 0x31d608980d705ae) (w 0xf5263bc56b0b1d 0x31e615782390516 0x198a5a5c61b1695 0x4546214c7b850e)) (q (w 0x246a63ec5691887 0x14c09b491b8aca 0xe641de4c7f81ee 0x159c35d84fa9903) (w 0x114422986f689f7 0x321624284fa9907 0x1284643c6810db1 0x165a218c42d0862))) (q (q (w 0x18343524c89837a 0x32361cc82fc9917 0x2902647c4890099 0x38c5ab4c918d6a) (w 0x3256183869e9927 0x290264bc38111b9 0x243a64cc6b50702 0x71c2e24c9b8c1a)) (q (w 0x327e322865e993b 0xefa650c20d0c1d 0x19043324ca3834a 0x329e2a8857c994b) (w 0x13bc654c4090975 0x32ae61685410832 0x5aa656cc830cc5 0xefa657c1af01c2)))) (q (q (q (w 0x132c4794cb18332 0x122425f48f381d2 0x32d630f85c49967 0x128265bc6b51741) (w 0x14bc4484cb98a5e 0x32f607482f29977 0x2a5265fc4170ae9 0x13f436f4a958316)) (q (w 0x78c06b82f29983 0x2c462b68b109987 0x1fba662c34f077d 0x11ac4bd4cc7820a) (w 0x222417f497b882a 0x12fc2018b6a9993 0x5a25b5c697097a 0xbba0b4c53500f2))) (q (q (w 0x2342665c1e305aa 0xabc32f48d1855a 0x333637089590c7e 0x333e10282af047d) (w 0x1792668c4790965 0x1a5c2034cd38d26 0x104a66ac5e70bd2 0x1a7266bc42b09ca)) (q (w 0x23e43fa4cd989a6 0x336e05f80c50f9e 0x98c66ec02f03d9 0xe043e74cdf8b7a) (w 0x2ec066870a99c3 0x339628589b299c7 0x1c3624380dd0e19 0x246e29184891235)))))) (q (q (q (q (q (w 0x339e082888905f9 0x1b6413583290495 0xba416d4ce98dba 0x61c5fd42e9814e) (w 0x643858cd697f7 0xb8436682e30d96 0x1e4e3c982e299af 0x2e2e34a84891715)) (q (w 0x170a26dc4db0271 0x2b940ec462b8c56 0x1cb4384871f0222 0x95c3684ceb8e62) (w 0x12ca676c35905c2 0x33be08882ff007a 0x2cc2678c55110c9 0x33d62a88cf38332))) (q (q (w 0x21aa67bc7830c6d 0x325267cc561073e 0x13644914cfb8c02 0x2a760778a9c99fb) (w 0xd5467fc18b077d 0x33e607f8cf89a03 0x16ba681c5450961 0x6ec04b4d058c22)) (q (w 0x64c090409788e6 0x230646084b09a0f 0x2312684c05f024d 0x14bc4794d0b8c42) (w 0x1a542b58ab49a1b 0x344634482f29a1f 0x2742689c60d0d3d 0x345e31d8d158d26)))) (q (q (q (w 0xfba68cc71300c1 0xc345cb4d1b8012 0x18c42a286f6972f 0x347e21a83ec9a3b) (w 0x1bec690c6810989 0x34960de83d49a47 0x349e4a0867d1979 0x1b2a694c50b1125)) (q (w 0x81457e4d2b8c2e 0x34b607b84c495fb 0x34be2f4844f19a9 0x2eec50e8a0b135d) (w 0x2eee0c98ca69417 0x245a698c4d90d49 0x1a042534917867a 0x34d63218a6e9a67))) (q (q (w 0x13542978c5f14d9 0x34de228859898bf 0x25da5c7c601171d 0xc4c3504d398c1a) (w 0xc3c037813e9a77 0x34fe01783ec9a7b 0x3506310846f0ccd 0x165a52ac53314a9)) (q (w 0x29b26a1c1bb08e6 0x24126a2c483098e 0x1a9c37a4d4786f6 0x352e31d84089a93) (w 0x284260fc483183d 0x17cc5334a118d26 0x8662f9821894cf 0x10c219ac68f0669))))) (q (q (q (q (w 0x180c6674431885e 0x32be1b98cae999f 0x330a0b4c1b502d1 0xc346934cc38612) (w 0x2bf63018afc9a4f 0x2a3239fc5270e7d 0x17cc5844a8d8d6a 0x2dfe28a8b7e9a9b)) (q (w 0x2cb25dac00d1769 0x11ac5d34b2d832a 0x255612789549a9f 0x17b2666c6031999) (w 0x330a2f4c5e90cf2 0x121c5a445ed85ae 0x2be628a8af89693 0x212a069c51501a5))) (q (q (w 0x2352661c5f70bf2 0x166c4ad4d51839e 0x325e29b8c9692b7 0x1b8458d86810b75) (w 0xe0429d85bb8dba 0x1cf42534d5381da 0x23e458d86e10d02 0x355629d80ed0702)) (q (w 0x1ee26abca3f0fcd 0x1d0c4a44a1b9436 0xb8413a831f0136 0x255c17f821d05ca) (w 0xb826acc1f90596 0xb2c6ac821d04a2 0x4c1724d5983f2 0xb926acc2cb1ab2)))) (q (q (q (w 0x4144324d5b83ae 0x357e29b87ce9abb 0x358635b852b11f1 0x1b826b1c7650efd) (w 0x2efc65e4d65886a 0x1a8433d867d148e 0x2efe26b830d01d2 0x16fc65ec4331a7d)) (q (w 0x359e30d889f0b7a 0x35a624080fb0965 0xaa26b5c4df0b25 0xc8417d4b0f961e) (w 0x26a42eb4d6d863e 0x35be13b82751353 0x30b401785b907dd 0x3a2dcc0e9148e))) (q (q (w 0x4140914a4780d2 0x188c1bf86e09ae3 0x35ce299841a86ff 0x33a453d4d758a46) (w 0x159c4a1864304d6 0x22b436c86210836 0x35de35a8b111aea 0x35e62b584cf1a85)) (q (w 0x3a6bdc0fb0961 0x35fe08a8d7d8226 0x13126c0c5f90fe5 0xbfa6c1c6950912) (w 0x124a6c2c10905a6 0x33a6c3c515133a 0x76a6c4c6fd0e2a 0x35c09c4d8b849e))))))))) (q (q (q (q (q (q (q (q (w 0x6f409f4d8d8226 0x8146554d8f89aa 0xf2c5318237135e 0x2409f8bf10276) (w 0xdcc1ba867d00de 0x1a2407481e105ee 0x2652655c305153a 0x208c3e888250a26)) (q (w 0xa3c6c9c6f31b23 0xf141e58237135e 0x1a0c33e806f030a 0x78417b837306ea) (w 0x36561828a9d01d2 0x206c6ca8a630269 0x3a40378cab0996 0x15042534cab860a))) (q (q (w 0x365e16082369b2b 0x20fa6ccc3ef094d 0x36426cdc5570aa2 0xdd43e88a0b031a) (w 0x3676095830506e6 0xf2c11b8203135d 0x78c0078069026a 0x32ac18280e90bda)) (q (w 0xdd46c94d9f9b3a 0x115c2024d9386e6 0x364c14a80510bba 0x1a04007820318b2) (w 0x101402845dd8cf6 0x36626c9c2950c8a 0x36862b9841709de 0x2146d086f71b21)))) (q (q (q (w 0xdcc1ba8d93052e 0x17740078ccf0406 0x32ac46889af0996 0xf140c28d9f06ca) (w 0x3a46ce8305026a 0x105c2798d98810b 0x121e243870d0296 0xd9465580e9010a)) (q (w 0x2166cf8d9d06e6 0x3a2eec3ef1b29 0x367c0428069090e 0x3a41b283731b3a) (w 0x10642ee40859956 0x3c0288405082a 0x13f46cd857c80a3 0xa44667805111e2))) (q (q (w 0x6bc095813310d2 0x9fc1e78705030a 0xb540ee82c10496 0xbdc341868905ae) (w 0x3a40428c1705e2 0x1462658cab060a 0x43c2b083ab10d5 0x146028881a810b)) (q (w 0x2d22095c203046d 0x2f0400784058bda 0x144202448781d2 0xf141e588b6880b) (w 0x16e449445dd935e 0x1c1617882f70d12 0x12c02284870bba 0x3a4034813b022a))))) (q (q (q (q (w 0x10140078051060a 0x45438240459956 0xc1407480690276 0x32ac202800f00a2) (w 0xdd45168846890f 0x20d40228849090e 0x3a4034813b022a 0x10140078051060a)) (q (w 0x316400740459956 0x8bc09f44059956 0x2d2420245dd8796 0xc1402885dd03c6) (w 0xa3c4c9440581d2 0x4ac12545dd8496 0xb5c007806911a2 0xbdc179837106ca))) (q (q (w 0x4ae655830501d2 0x78c1ba83650bb9 0x4ac115822503ba 0x2fe452981188457) (w 0x4ec025822b05e2 0x14418280e90452 0x1bd46cd41198256 0x8a6340867b0a8a)) (q (w 0x12c43ea8b5f1079 0x4542dc84770452 0x6141ba8373008a 0x4ec07b813f078a) (w 0x46424384050462 0x14418280e90256 0x1145a4800e808b 0x32ac028812b03c6)))) (q (q (q (w 0x6340cb8796808b 0x46669b859280a3 0x41408481111b11 0x1a542b584c48257) (w 0x11bc29a85948453 0x10162638cb88457 0x12f2243c0c50ee5 0x12f22dcc04b009e)) (q (w 0xc0201fc03f0086 0x12c22eec3ab021e 0x1ba2382c0ff0ab2 0x1d4c1fd470d910a) (w 0xdc06188b78e16 0x24a656481250242 0x1c0406183dd092d 0xf41fd874d0e5e))) (q (q (w 0x24a40bd8301159a 0x11e4432855917da 0x13f424a43dd81fe 0x21be166886e9253) (w 0x11b6238846d0835 0x15f262cc685094d 0x31b2210c57f0842 0x132c41d4c6d873e)) (q (w 0x135c3de4cab8f8a 0x1eea655ccab0992 0x80269bc82709a2 0x15d26c8c7090e4e) (w 0x1c0c3c2457589de 0xa9447047858c6e 0x32ac69b4d938ec2 0xe7c6584cab8d32)))))) (q (q (q (q (q (w 0x365667184129a6f 0x18c6cec6fd0e1d 0x76438487209b3f 0x368e34689429b43) (w 0x3696346868f10a9 0x288a6d3c1a516bd 0x19c42eb4a2386ce 0xe344474da985fe)) (q (w 0x7f41d489569b57 0x35962198d649b5b 0x1b6c37086b70a7d 0x36c60e782e49b5f) (w 0x1f4a69acd3513a1 0x16626d9c0c5017a 0x17a26dac1bd099e 0x1da428d4db79342))) (q (q (w 0x646d0451b8e56 0x352a6d0c2e105c6 0x64443f4d4b889e 0x91412483849b73) (w 0x36f604d8d889b77 0x36fe2a685470eb1 0x278a31bc2770c6d 0x279a6e0c5190196)) (q (w 0x1a3c67d4dc3869a 0xb2c08282fc99f7 0x371e02184069b8b 0x179a6e4c0af11a9) (w 0x1d3c1fd4dcb8bf6 0x7e44ab4dcd8eb2 0x37460c781269b9f 0x28924e3c1f9138d)))) (q (q (q (w 0x374e37488610ab6 0x8826eac18f0249 0x1a343794dd783f2 0x376e0738d8e9bb3) (w 0x37760e781f90439 0x1bca6efc1bf0b31 0x4146644de18d26 0x379608284b49bc7)) (q (w 0x2fb24aec73312b9 0x16f26f3c2ff0ce6 0x12c26f4c5bf19ba 0x12c5154deb8212) (w 0x62e0c5893e9457 0xbea6f6c33d05e9 0x120c2024def8c5a 0x14bc2418bf0880b))) (q (q (w 0x12b625683009be3 0x16ba6f9c2c912fd 0x1cca6fac25504b2 0x37726fbc33f0696) (w 0x142c4cd4ddd8bea 0x7e43b189349337 0xfe438587528ec7 0x36766ce80608ea7)) (q (w 0x289e1fb8111144d 0x37e635585050d91 0x37ba6fdc5451bdd 0x7e41cc8763095a) (w 0x31360278c4c895b 0xb826fec04f0811 0x1aa43654dff838e 0x380e1cc86ec9c03))))) (q (q (q (q (w 0x1baa702c34f1a6d 0x124a703c3990a9e 0x38c09c4e0988f2 0x38360e782e09c17) (w 0x3712024c0490811 0x2cc5c34e0f871a 0x7b2709c0c11c23 0x153c6f2402b8056)) (q (w 0x385616682e09bcb 0x16c270bc5051679 0x299a70cc1d107be 0x4820fdc1fb07ee) (w 0x7dc3814e1b8576 0x13943644e1d8e5a 0x40c3854e1f8d56 0x144c25c40fb81f6))) (q (q (w 0xdc01a8de68973 0xf43854de7820a 0x80439487249c43 0x389623c8d869c47) (w 0x198a713c3ab1b9d 0x93c1704e2988e6 0x38b633485d69c57 0x3622717c44511c1)) (q (w 0x22244bf4e3183ee 0x2d72444c551021e 0x43c6784b5d8a1e 0xef4107895699e3) (w 0x9e414085d69c67 0x38de073813a9c6b 0x12da5e9cbd30afd 0x13f449c4e39831a)))) (q (q (q (w 0x7c630481f09c77 0x73c2cd8d59043d 0x382e0d78e0a9ab3 0x88271ec0cd0e05) (w 0xfec01b8e3f807a 0x390e1fb84b29c83 0x2152722c0fb0e16 0x210c3ed88531836)) (q (w 0xf6c59084929c8f 0x19c431c85d69643 0x13a627486748baf 0x1574257844916d9) (w 0x1d543b5851c9c93 0x13ac3b6851c8eab 0x109425984af01f6 0x392e23c8495092e))) (q (q (w 0x38fa208c4110a39 0x3ec38584b300ae 0x393635586cc9c7f 0x1c142094e4f8a0a) (w 0x394e30a86ca9ca3 0x39560fc8d85128d 0x10941ef8de71b9a 0x125424b8d7109d6)) (q (w 0x219423c8bed088e 0xdd46704e57820a 0x396629a841a99c3 0x111c3954e5b8a4a) (w 0x147472587691cbb 0x125424b842509d6 0x15c0914e4b88f2 0x398607d870b1cbf))))))) (q (q (q (q (q (q (w 0x12cc731c03d043d 0x394202bc10300ae 0x111c2cd8e451642 0x414432847917da) (w 0x395c05a80c31ca3 0x11e45f6844707ba 0x18a72bc10510ca 0x1c4e2098713031e)) (q (w 0x1c4a732c375156d 0x13ac21283df1bce 0x125424b887f1ae2 0x219423c8bed088e) (w 0x14dc6b54713820a 0x111c1ee4e67836e 0x2d4728847917da 0x41443287130186))) (q (q (w 0x1da428e4e519cae 0x213c64b88488ed3 0x1de43568d2a9caf 0x34ae282872b11c2) (w 0x254a395c72b0ed2 0x12cc091844700ba 0x125c275842501fe 0x35747288479092a)) (q (w 0x1c2c6c580568ed3 0x1ba202bc7231c7e 0x362c10f47238732 0x22dc39081f91bae) (w 0x395c3f04e3f8e12 0x399c4264e5790b6 0x175a734c7d91082 0x7e44e382ff074e)))) (q (q (q (w 0xb7402b878b07ba 0x362c110405788f2 0x158402b45d7843e 0x30c05a84b3088e) (w 0x35743b480ff08f2 0x5c5e140579ca2 0x111c00b89528ed3 0x13ac3c5c4b30246)) (q (w 0x125424b842510ca 0x394607f8d8b88f2 0xb9a02bc0570fcd 0x39ae24381cf0d8e) (w 0x944121c24306c1 0x13ac082878a86c3 0x11e424a8497084a 0x39843c086188f17))) (q (q (w 0x26fc17382cf1bea 0x1fdc24381cf0b4a 0x11e424a8497084a 0x39ac3fb44878f16) (w 0x11e424a878b090e 0x1fda243cd5d00ae 0x15c2438619818a 0x2c1c0bc8122890f)) (q (w 0x357424380c300ba 0x1e2e0d58580890f 0x15c3f180c50e25 0x1f8c0628e51090e) (w 0x394a02bc057090e 0x306c3e349bf86a6 0x1ed43df87c90f62 0x2d6e5ad85e89837))))) (q (q (q (q (w 0x20044018cb70ff9 0x23841a1872a9003 0x253c5e1472b8a0a 0xf5a4a7c76903f2) (w 0x23e43ec4e5386ea 0x2b0a730c6b5196e 0x2b0e3708b1b0c22 0x3242838517128d)) (q (w 0x2c9e0098b268a0f 0x39ae00980190445 0x394a736c29d0e59 0xb9a729c305037a) (w 0x2b9a737c1c90696 0x23c6ce4ae78d62 0xb2c0e4887c811f 0xc7c375487d839e))) (q (q (w 0x167c6694e718d62 0xf8a739c5fb0c76 0x109428e876b0e8e 0x1d1e3ab875e8a3b) (w 0x254c3a083f50b39 0x1474362867507c6 0x14143ac459d884a 0xa8c736476b8a2a)) (q (w 0x206c29b87d09cdb 0x39de29b8cb69ceb 0x87a6afcd5f1015 0x1cb473682731b3a) (w 0xd1c70a4e798e06 0x39ee1c68d169c2b 0xd2635683490d9d 0x882208c40d0821)))) (q (q (q (w 0x10945e1408f811e 0x235273ec495092e 0x1cb273fc0cd039a 0xc9433a4e8184ea) (w 0xc8c0ab432585f6 0x39b41688d6d05f6 0x38fc0fc8d9d011a 0x2f0c2068429116e)) (q (w 0x1b22046c7030922 0xc8e17d81578cda 0xbda206c3751481 0xdc7314e3f860a) (w 0x28a086c10d0966 0x54473e80a38212 0xb2c1718cef1cfe 0x254a731c479092a))) (q (q (w 0x1094731851d0a9a 0x39fc24a849709d6 0x7e445b451d88f2 0x43c2af84b305fe) (w 0x398e05d82cb08f2 0x33bc73f8bbd0a3a 0x378228ec4790596 0x398c46a4e838c76)) (q (w 0x39fc677851d039e 0x14765de84790596 0x1b44742c4270c2d 0x167c31d8dca9d0f) (w 0xa6c6954dcb8d26 0x5ec1e14d2b8a2a 0x34ae6958e89877a 0x167425981091785)))))) (q (q (q (q (q (w 0x13ac171850b0a2a 0x39fc5388495092e 0x167623c82cb19de 0x1daa2edc1f90bb5) (w 0x16725e1c7030abe 0x39fc28e8bbd1cc6 0x167623c82cb19de 0x7d44b1827512ad)) (q (w 0xd1c1ac87090e62 0x73c46a82e10176 0xb2c73f8cef0b3a 0x1efa28ec4790a3a) (w 0x504051459d9ad6 0xf8c3a487208283 0x12cc01980390bae 0x44a98001088e))) (q (q (w 0x14cc588841a8003 0x200c40087218a46 0x44a347498ff6 0x16f24b1c5590abe) (w 0x2e42834e638cfe 0x12cc0fc8dcc8a0f 0x11e4087855f139e 0x258c16981409d17)) (q (w 0x273c0fb8e8a8283 0x125424b842509d6 0x253c1fd4e8d88f2 0x1cbc0a0874d0006) (w 0x157c25980010eaa 0x125c21284eb021e 0x250a001c479092a 0x5064a586930c92)))) (q (q (q (w 0x2b2a397c5fb0b79 0x5044074acb8212 0x1ffa0a0c89b115a 0x3a3e3fe88031b96) (w 0x395a748c01b116d 0x124c27e85071cc2 0x7dc0fc8e8f1d22 0xe5c4e78acb03e6)) (q (w 0x395e23c810f0966 0x212440a81bd18c9 0x28641e84c658f92 0x2cfa749c305037a) (w 0xbc41338e958cfa 0xdd418288c505ee 0x1fdc63288050f72 0x2bc2b0855f1cae))) (q (q (w 0x214a72bc5450006 0x3a5e0f981f91b96 0x175a72bce571045 0x3a660fb85d7806e) (w 0x4440fb85d70965 0xfea2ebc71d0e02 0x147472b4e9b83f2 0x200a74ec057177a)) (q (w 0x167c3974e9f98ca 0x39b412782aa8e5f 0x3904168871f0ee2 0x3a44677810d1d32) (w 0x6c23c85d70e9a 0x39b616886748baf 0x3a4610686c31d39 0x33a192c2d10649))))) (q (q (q (q (w 0x3a4274ccd85164e 0x210a748cbbd0aa2 0x26ba74ec8411b96 0x6f474983d50512) (w 0x1a4c3e18289860a 0x2a0674e86f71502 0xc140de837307a1 0x2a043e488490fc2)) (q (w 0x2a043ae86749503 0xfec0f9838d0e9a 0x2e404e8d851596 0x15842a285d7000a) (w 0x2bc5de88050abe 0x33c423c810f0966 0x1d7610684870a3a 0x1d746c281f31d1d))) (q (q (w 0x15842af84b30bae 0x14745de8479021e 0x1d763568e6c8baf 0x1c5c74c81f71b99) (w 0x12cc28c85150ed6 0x1474087855f1cae 0x124c2728cf1090e 0x8345de84790bae)) (q (w 0x6bc0de87d68baf 0x286414486f69503 0x604046808e8513 0x12cc20f842902f6) (w 0x11e408789630602 0x121c5938d89177a 0x3614513820d0a3a 0x362428c849303f2)))) (q (q (q (w 0x7e46c28a27164e 0x834243851d08f2 0x2ef46788e570bae 0x23610684870a3a) (w 0xb4c051817d1595 0x44a78dcc82fb 0x5f428e8bbd08f2 0x125c087855f0966)) (q (w 0x125428a8bbd09d6 0xa000c08d08f2 0x14745de80010aa2 0xa847444001811a) (w 0x17443af40039a56 0x2cdc0ed8675043a 0xc1a183530d8a 0x111c3b587570e3e))) (q (q (w 0x36246de809d0966 0x4243851d08f2 0x14541068bbd09ca 0xa842af872a8007) (w 0x2046ce6b0536 0x2b2c718417d9546 0x124c00d8397139e 0x4243851d08f2)) (q (w 0x273a0c0c17d041a 0x5f4000800303ee 0x60428a808d0302 0x33c40008bbd02fa) (w 0x2361ca87308007 0x45de80031d19 0x124c00d89528003 0x3a444114003892a)))))))) (q (q (q (q (q (q (q (w 0x3a5c42640018002 0x606383835e82fb 0x7e40edc5591b99 0x457c80051b0a) (w 0x8821afcbbd088e 0xb4418081cb1d02 0x33bc0fb810d006e 0xd7c0678d890e2e)) (q (w 0x124c1ef812b0966 0x121c28e8479092a 0x23821afc001041a 0x111c6e644298742) (w 0x4246c284b303f2 0x457c8479000a 0x2f0a275cbbd09ca 0x13ac5de8479021a))) (q (q (w 0x175e00083df06be 0xd7c2758bc31779 0x10a2362c00107be 0x12cc1808447074e) (w 0x72c362811103ee 0x457c84790bae 0x175e5de835f09ca 0x457c842911ed)) (q (w 0x362459381f50abe 0x16c408686150ce2 0x1394243851d0b66 0xd7c275820d177a) (w 0x423c85d7092e 0x12cc72e87148d8b 0x1b1400c812b019e 0x139427585d7092e)))) (q (q (q (w 0x14745de847906be 0x457c820d090e 0x1cb40fa821c819f 0x18543ae835f9cf2) (w 0xd7a275c7030b4a 0xd74367435f8e06 0xd242d7835f0cd2 0x1d621a4c10d09d6)) (q (w 0x2ef457c85ab1c3e 0x2e406483490e06 0x33c28c8493141a 0x423c820d090e) (w 0x13ae28c86d086bf 0x55404782750645 0x110c22684eb02a6 0x1c0c39681f506be))) (q (q (w 0x169c3ae81cb177a 0x2e406483490b56 0x124c1068487141a 0x4067851908f2) (w 0x23c0ab8cee811f 0x2e406483490b56 0x33c28c8a0d0926 0x4106848708f2)) (q (w 0x33e338897e811f 0x12cc0fc844703b5 0x11e400281091b0a 0x157c2ac875882a7) (w 0x1564214415587b6 0x72c2238e4104ea 0x4340fd84b30602 0x1d3c381811103ee))))) (q (q (q (q (w 0xf6c1ef815302aa 0x2ef400084790926 0xc147328822821b 0x121c3dc80010b46) (w 0x834047810d09fa 0x39520a9c51d0fee 0x2d040fd8b211c32 0x55600084790b36)) (q (w 0x1fd440981411029 0x23c2a2851d02a6 0x434272815509fa 0x5065de8561177a) (w 0x11e43aa80cf1641 0x33c40a0808f0002 0x3a2a000cbbd09ca 0x273c00081f70a2e))) (q (q (w 0x43427281410abe 0x15c3d94001977a 0x391420940578002 0x125424980b507b6) (w 0x26ba047c479171a 0xfdc38140cf8c86 0x1d6425980c90172 0x43c23c8af9092a)) (q (w 0x50635d841a821b 0x18ec4bd86f113ea 0x4343e186930c06 0xb0450581b70f62) (w 0x1efc02b87c70b46 0x43600088c30f6e 0x54e1b981b704fd 0x434047c08f07b9)))) (q (q (q (w 0x15642af85510a8a 0x43404787c8821b 0x106a086c55f0ab2 0x8ac32081558a4a) (w 0x12520edc7bf0b3a 0xc8e40187c9018a 0x33bc57c8d950929 0x1f1c3da83498596)) (q (w 0x157c2ac808f08f2 0xa243f4410d821a 0xd7e1658cee8513 0x33c1e743dd99c6) (w 0x11360de881a819f 0x121e00088a11416 0xf5c28ec37110d1 0x26bc5dc45a587aa))) (q (q (w 0x16962d282ad056e 0x11e43f883490fc5 0x29c454043498002 0x175e2a884791222) (w 0xf541eb837710d1 0x32c3eb86c58582 0x1b3e23c87fb092a 0x1fdc38bc0cb0fa1)) (q (w 0xf541d782c11446 0x175c24a86cf0582 0xd24411855108f2 0x15442af8559090e) (w 0x121c1a4830f021a 0x15642af8551021a 0x1f5a086c805104a 0x1efc05f884118d6)))))) (q (q (q (q (q (w 0xdc474a4349815e 0x121e0f18c1705e6 0x1f622ebc3030f82 0x54c2eb80bf090e) (w 0xd2405783030a8a 0xdcc3f0415380ae 0x1f2442780bf182e 0x15c0868153015e)) (q (w 0x54e23c84950aa2 0x1bdc32f861f10d1 0x6dc0ed82c10c12 0x1ed406587b10f7e) (w 0x1a64255848f0f82 0xc8c2a880570a8a 0x76e086815308f2 0xf441eb82b710d1))) (q (q (w 0x54c30c81da8647 0x1f9a0a9c479092a 0x121c42041db8002 0x15441878a0b037a) (w 0x2a021a4c0af0a8a 0x82a243c9110196 0x90411c8a9700d2 0x21a40ef861f0baf)) (q (w 0xb0418787fd0c12 0x18242eb46cf875e 0x21a43ec81df0c3e 0xebc160830f06ce) (w 0xf5c1ea86cf0196 0xc3c1608551090e 0x4340a981db0692 0x18240ef8cb48693)))) (q (q (q (w 0x1b3e2558d9a8baf 0x1c7e0f18c79135d 0xe3438f888f1005 0x21240de83d507ae) (w 0xc3c16086090d9e 0x76c0868349109e 0x201423c849502a6 0x1a0c32186f0821b)) (q (w 0x2a14179837d0cfa 0x23a0a9c1e31812 0x399c4c4408f8ab2 0x23a1a4c48f0ff6) (w 0xd22047c7b90abe 0x305c7344349818a 0x1ee405f834906ea 0x1254361848f015e))) (q (q (w 0x1a6423c84ab0aa2 0x23c02b810d0a8a 0x1dbc16a88d0811f 0x1c7e1ba82f705e2) (w 0x1cae1ba8b2b11d5 0xda443488d107a9 0x121c3aec32306f2 0x121e18780af0e3e)) (q (w 0x12523afc1bd0eb9 0x11e42a881db090e 0x23420edc10d011e 0x24b41e8816b0666) (w 0x32c3f0837b0a6e 0xc3c08d80af1d3e 0x1b3c24a8849037a 0x11e404781db0fe6))))) (q (q (q (q (w 0x23e402810d0002 0x43633e82d51531 0x11e41ee41db85e2 0x121e1a786d087bb) (w 0x49438580370965 0x11e40d580b501f6 0x1b3e33682e081f7 0x1e2c07d841f0825)) (q (w 0x224c23c84930036 0x2b2c71084b281f7 0x104c1cb810f139e 0x23c20fc55f0ab2) (w 0x224c23c84930036 0x3894336897e8ab3 0x156604785591046 0xb846d0824f0779))) (q (q (w 0x17462e882008edf 0x1e2e19f834b0e61 0x22863df80c50ff5 0x107a461c6cf0d99) (w 0x125424983db0036 0x3ea475c479011e 0x171207dc54d0a8e 0xf644a7c6090c36)) (q (w 0x11e43e081e30926 0x258e47580570ab2 0x3ec2ac8e751cc1 0x11e40478495017e) (w 0x3ee4758963104a 0xbca4b1c59b0b61 0x217a511c1e3021a 0x1f2c5208a27867a)))) (q (q (q (w 0x1fa43f586b5124a 0x288a542c0010fe6 0x289c3ec4a238612 0x288c420892503b6) (w 0x76e18483b50d6a 0x213c0f18df305e5 0x1514542830903b6 0x15444758495015e)) (q (w 0x3ec2ac808f08f2 0x1ec406587b481f7 0xf6c20f41db9312 0x31bc44787b491d7) (w 0x23ac3fe4989872e 0x124c00d877708f2 0x11e404780fb092a 0x19e430485bc91d7))) (q (q (w 0x168c3618749113a 0x2a1631886f68e93 0x156400087490fc5 0x11e407d849307b2) (w 0x1f2a3a4c8eb0aa2 0x2a5e00087e91cee 0x29044a7833d1bfd 0x1d2416580cb152e)) (q (w 0x156435a855111d6 0x11e424a849307b2 0x15643bb88028ab3 0x2fb2047c0fb011e) (w 0x379c38540fb88f2 0x21fc0928ac90186 0x1c4c6c54559821e 0xc0401e87030186))))))) (q (q (q (q (q (q (w 0x3ec2ac817b1596 0x23822acc10f0002 0xefc14f82a50686 0x1edc3ca83970782) (w 0x16740c281b7036a 0x12ac24785590f7e 0x1d6427e85450d32 0x139428a855f0826)) (q (w 0x15643d8459d811e 0x157c3ac84130b3a 0x167604784e50a2a 0x21341dd81e31bd9) (w 0x19c45628b21054a 0xe5c4bf88b70592 0x49440987ad1bce 0x11e40c281b7036a))) (q (q (w 0x2d46b5810501f6 0x109424b80af0186 0x1f7c07d84470eaa 0x123c2ce87c7108e) (w 0x151434c84790956 0x15c04784e509fa 0x4140c3812080af 0x1f1c2cec0bf054b)) (q (w 0x15e04780570a32 0x25fc3388b211cc1 0x109424b8cdb0e93 0x139423c8c1b0eaa) (w 0x226c35a86c30aa2 0x23ae2af808f09fa 0x3243e083df092d 0x15643db841f196e)))) (q (q (q (w 0x23ac28b87590826 0x11e402b889b0abe 0x154404784e509fa 0xa2614487e480af) (w 0x384657837317dd 0x23ae5f087e48ab3 0xefc59683530e61 0x2a5e0ca85151536)) (q (w 0x1e6254dc5511035 0x25fc1688a97180e 0x427e8545072e 0x1e6446f82888f33) (w 0x43e580e10362 0xefa144c5190a8a 0x1e5c1cb8a970686 0x6f40d881bb0f9e))) (q (q (w 0x20123ccc519030a 0x237e27e83090ab2 0xb4454b8c070f3d 0xa2446f839712fe) (w 0x151427e87990aa2 0x1f4404780571536 0x1faa144c08f0a32 0x141c24b8cb707be)) (q (w 0x12cc28b803d083e 0x1ad447c87cb139e 0x423c87f111d6 0x43c2af808f09fa) (w 0x1f3c3a487de883f 0x141e27e84790eaa 0x217a3a4c1bd1009 0x37340fe88e106a2))))) (q (q (q (q (w 0x25fc259803d05a2 0x145c3a48799939e 0x11e40de81b10a0e 0x43c2af808f09ca) (w 0x156448488128a0f 0x226c3e745598612 0x20722acc5590fbe 0x2bc59088231446)) (q (w 0xed44bf84970ce2 0x11e43aa84250ab2 0x1694402455989fa 0x156428b87990612) (w 0xa24087841f0a0e 0x11e402b855f1536 0x154404784e50a8a 0x15409240578fee))) (q (q (w 0xe9c1ac84288513 0x104c1ee888f151e 0x15c047851509ca 0xabc15c824a883f) (w 0x107e2af841e8853 0x2102283c7131ca1 0x13f472583df196e 0x156623c8497108e)) (q (w 0x1564389c0ff17f5 0x23c2a887bf1142 0x156620f805705ba 0x202c48a830f0eb9) (w 0xb2c42387d712fe 0x1c0c2af87588e93 0x125c00e81510146 0x32c28b88d505c6)))) (q (q (q (w 0x1fa41af82cb0e92 0x11e420f85590aa2 0x15c04784e50002 0x156638d81d88a2f) (w 0x1d260de81b10f9d 0x1acc39285d10ce9 0x33405d83dd0e02 0xe9c1d08425092e)) (q (w 0x223c3aa82ff0966 0x420f855f021e 0x145c2bb808f09ca 0x15c165847906be) (w 0x19d42d381d887bb 0x1c2c37e86b30e36 0xd140a883570146 0x23541718497003a))) (q (q (w 0xb2c1ee80cb0a32 0x423c805706be 0x6412808f09ca 0x2ef202bc6831249) (w 0x116c2b940018002 0x198a047cab513a2 0xdb44a584290c86 0x188436c86db085e)) (q (w 0x98c37040a38d6a 0xd7e35584ec82a3 0xb821eec29911f9 0x1e5a20fc34b03aa) (w 0x802276c1b10376 0x3fc3dc420184f2 0x157e052800e8a2f 0x23c202bc05705e1)))))) (q (q (q (q (q (w 0x8da2d3c3751476 0x8fa2e8c20300d2 0x1c2a0f8c23703e2 0x15a11fc0b50186) (w 0x21400040578702 0x1ace12b82e08003 0x18de37486370779 0xef238dc46b0b29)) (q (w 0x2bf4674479995e6 0x182430d8e629143 0x304c3e848df9742 0x38aa475c8051046) (w 0x8c409f48fd84a2 0x1f5c05f87be9213 0x1d5621287549447 0x27122f0c6050bc1))) (q (q (w 0x18fc2f3460583be 0x2a5e00088209477 0x1bda49cc5511271 0x1662067c2c1019e) (w 0x19143314a9b88e6 0x252c36b82af158b 0x2c862a7886495e7 0x2cb630d86090b7d)) (q (w 0x332c52689c50495 0x8f412082851296 0x2f8626c8c8a9787 0x20945f7c68d1a25) (w 0x291a5fdca97145a 0x2fec4114a4780de 0xbcc33e869e97f7 0x2092604c1e30c16)))) (q (q (q (w 0xdf417b4c1397aa 0x1364350437d81c2 0xdb41ba8a98982f 0x306e179867d05ee) (w 0x322a635cd13152d 0x20943e88bff114e 0x233c1ba8381100a 0x2a5c5fd8c6b0d1a)) (q (w 0x2fee2868c04914f 0x3845f087d11036 0x2102453ca97114e 0x78c5e14bfb97f6) (w 0x326c54b4a47948e 0x31ae51688249787 0x2a5c5e1868d1046 0x326e01e88b69787))) (q (q (w 0x1f42657c4dd1915 0x15e05780bf00ae 0x23c205fc19d10fd 0x2fc4028c730b12) (w 0x344c33b89250fa2 0x1ee465780571916 0x229c54b84ab091e 0xb468f40bf9786)) (q (w 0x344a016c5c10b7e 0x182c604802d0cf2 0xb417948a783c6 0x1ba25e1c6790cfa) (w 0x1a344874c098cda 0xbdc16a88ca996b 0xfcc5f648cb85e2 0x336e0828b209997))))) (q (q (q (q (w 0x1a7a671c1ab10fd 0x1fda68fc8f10cee 0xdec3fa40bf817e 0x9f43744d2b8f9a) (w 0x308e0ce8c229ad7 0x2fe05f830b152d 0x301a6c4c0351b21 0xa4c6744c07836a)) (q (w 0x2f7c6cac9431b17 0x1fda5efc68d0d6a 0x11ac57940bf817e 0x17b43048a4695e7) (w 0x291e2a28a4e8bdb 0x248a453c30b114d 0x37ce4248ded89ba 0x1e626ffc30b195d))) (q (q (w 0x18c42f44799873a 0x2ac600e8ab09c3f 0x121a710c6790b81 0xd3c67282e10b56) (w 0x326a715c2cb0a16 0x12cc43282ff088e 0x43c5904e3188f2 0x392e142820a9c8b)) (q (w 0x145628a850511c1 0x185a351c60b0d45 0x11ac6e34b1d963a 0x39466678db70cca) (w 0x21e25f0c31517c1 0x33d440d4e558322 0x1b160db86c49caf 0xc8a72ec2931325)))) (q (q (q (w 0xc44645432386ce 0x6bc1b383d69cc3 0xc8e0d783229cc7 0xc8c1d782ad07a9) (w 0x272606289c88647 0x251a191c1af0645 0x387a1fac3f707ea 0x7424b43f787e6)) (q (w 0x106a4a3c2e51cfa 0xb2c6464e1f88a6 0x3996311824a991b 0x2cb2046c38f0119) (w 0x982733cba10cfe 0x9541214e69855a 0x2bf44ac8b449cdb 0x39d64558c8a968b))) (q (q (w 0x22ac35083150f71 0x39e63bb80be9cef 0x1a6410687ef1ce9 0x37b46cd4e7d99e2) (w 0x12ac2478d5d0aee 0x383c37a4ded8236 0x1ad434688650a8a 0x20542a784b09d03)) (q (w 0x37b41888cc71d02 0x331e106869908f2 0x39f4740c5611ab9 0x250c2c48d8a9d13) (w 0x1a34491875d0dea 0x2014491c8250d6a 0x12ac2478e891be6 0x35742a28cc70236)))))))))) (q (q (q (q (q (w 0x201205fc0bf1cfa 0x21f205fc0bf0622 0x43c258487d839a 0xb2c08782fe998f) (w 0x4447214d8b83f2 0x2fc6c587e69be7 0x98614382609b17 0x1a84721c68f103d)) (q (w 0x362c72286991156 0x362c18987b89b17 0x39f633f8a409b17 0x251e6a882cb128d) (w 0x391440584d9186d 0x331a61bc80f0d1e 0x245426c85930a8a 0x1f3c722880b1abe))) (q (q (w 0x362c3db84790196 0x331c6c28946998f 0x1f9461b8df303f2 0x2fc23c8d8b0f6e) (w 0x166c0e785ae928f 0x306660c8868986f 0x1f44496865714d1 0x22cc189869f104a)) (q (w 0x21a432486f28caf 0xde41bd87db14de 0x196c4964cc78d6a 0x14fc277864e9b17) (w 0x1ad44628d0b115a 0xde44348bae8a7f 0x305c412853f0c9f 0x53c189848f0d3e)))) (q (q (q (w 0x14fa32bc8b30cae 0x305c34f88c51b16 0x195c3dc453f8626 0x116c55a4657928e) (w 0x20124a3c6b50de6 0x391441246578cae 0x1a6469d88a9175f 0x362e1ba87f6982f)) (q (w 0x1fda6f9ca411631 0x19dc1898a411632 0x2fc3dc8d8b182e 0x162455b46578cae) (w 0x305e50183751412 0x193c247868d0a7d 0x195c34687b90626 0x6a44cc453f900a))) (q (q (w 0x6a60d48d088c9f 0x1a8232bc9c90a7d 0x1fdc4ccc30709ba 0x15dc08d84ab091e) (w 0x48a32bc53f0cae 0xb2c17f89a30422 0x1f9c108c0c5020a 0x26664cc87fa9393)) (q (w 0x1fdc1838c170d41 0x46c255848f1332 0x14fc05f86571392 0x16fc1bc8cdc817f) (w 0x186c32bca410b7a 0xc1c1ba8df29333 0x14fa4e4c6770fee 0xdd458c453f9d02))))) (q (q (q (q (w 0xc1c5e84c17860e 0x342608289d299bb 0x2fe29f88b3017d 0x14fe17389170ee5) (w 0x21a205fc0bf1009 0xc4c26e47738c46 0x12ac247869f0d3a 0x20142bb80bf0be2)) (q (w 0x245e2fa87e69167 0x22ac3f382110fed 0xc4464a869d0d32 0x2fc2f888b30d3e) (w 0x342410989a29167 0x22ce45988048427 0x34264218c330f85 0x17d445587ef0d49))) (q (q (w 0x17c434c8cf11a12 0x1fbe459868f017e 0xc4418989990f81 0x19e433b85f1060e) (w 0x26646b3881c9333 0x19e405f85f1091e 0x22ca3f7c7ef1166 0x3a043f949999c86)) (q (w 0x37b4684c68d0622 0x22cc3f789990bea 0x248c4244ded817e 0x245c6ae85450ac2) (w 0x9fc2c48dfe922f 0x245a491c3751a3e 0x26642fa8d091bda 0x1fbc459868d017e)))) (q (q (w 0x1ffc10887ec922f 0x212c6b383070622 0x1a3c33c85f1091e 0x1ff444e86569333) (w 0x19dc2f886c30426 0x195e18883070cf2 0xbfc37285c91869 0x41416588651b8a)) (q (w 0xc4432b87f30fc6 0x26643468479060e 0x84c10689c88b93 0xf440c2887e8427) (w 0xb8c6e2833d071a 0x245c2e480c50596 0x195e05f88b30fde 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,30226540096645993136242764),(3,8412530502476195242009),(15,7674638256168252850309),(21,810742502202318997),(22,8560320698774942154901),(31,999917878961578119),(34,8265100717857529208985),(36,126457663250575),(38,9076798002144061571207),(40,85771571437601),(43,76472859954220307541336085),(63,887303695062114436),(65,4422080338314117699579800034803847),(66,1040471),(70,222105711403052),(71,77078356160942575187574974),(75,8301827550826086908040),(81,1148557006959190185),(95,9335173954784692183104),(103,77077212224100530965094569),(105,68725181653069),(125,47834460635161),(134,9408979010356273127603),(140,1013430876934627488),(149,3209967671400791711748),(160,140204578554060),(162,9224371956933029240979),(168,1139540462862180517),(169,42374254099907954129826948729804103828),(170,1013431426019328157),(171,68726725247027),(180,8301958157414907936913),(190,9408974452874400833575),(192,19345063877848428137775132),(197,69823350833181),(212,436871705521192977),(237,810733705034899477),(248,455616342612931225477283119236),(253,4464575992130506661895),(256,10847144917140509089798),(264,391859900382519321),(265,5132066198521727013977153098555417),(266,9076798001593969074199),(268,544992186538844167),(276,9408852905719624155286),(277,1013431975707672733),(287,1842018978516606982),(289,37479061866046405432672284),(304,1139531664823124145),(317,3355828239),(319,869298094323605664),(324,144128933447737351),(338,47830702170132),(341,2361444477154332344336),(344,7121289991448763277457),(349,218254736023556),(372,102266997989525),(380,8117535783463230546077),(401,9408708773486366269593),(402,53881573171238),(410,9187550532977523703905),(411,1108009767241474203),(412,1148553159809392795),(420,344406965895083886101792406486083472400405),(431,4612109407376003186714),(432,37479061866046405634015260),(433,37478951172067865758367772),(435,106115557081245),(446,6789217066326187810969),(447,139102986346669),(456,68723839295520),(457,572025876515348512),(494,105015239254048),(506,31133160660864922755940356),(507,1044962118283944007),(514,1139534415213011140),(518,1139548160047718581),(520,12839492374438441771036),(521,224306412503116),(527,454899300049502253),(528,53332622811168),(532,12483698857),(536,1139529467276435661),(550,106113677860960),(566,123709689569425),(579,563009333223759925),(598,4685941425714160476201),(603,436900846605959197),(604,563003286043729945),(606,999917878962077846),(609,270245118056046617),(621,5030592243528567713122289458528404),(628,441403896880578610),(629,563009332753956893),(630,1013398437112283152),(637,9408852908469007302810),(643,391859899509973012),(650,37782363340203724858834988),(651,10201260055),(653,29017651170518961356374044),(654,1148524020670898357),(655,2515249074903823188992562502352900),(671,626464154635858883737326747668),(676,572010485097168925),(681,37887460549781589250162963966414004372),(684,14315123785353289572356),(687,83023128215684),(698,1144037465621504206),(706,74357239909522245437104278),(712,8302034753247350726816),(718,47834460299289),(722,9408708773487171674272),(723,9335043399330276221076),(732,999917878961823879),(733,76473007690320082902622356),(740,42041886298289990650060963019611611161),(744,55617081744409742328144007),(746,495453140528439366),(747,125907236135081),(749,495453140528185385),(750,8523538470),(751,616568497283720817802066059390),(752,136904701313193),(753,972895731307806868),(756,1071984270166769830),(758,9335083926778918805657),(770,9335097462319832473769),(780,98961750958101),(789,8449626711987856973988),(790,69825297104947),(795,906210496653136089734894305340),(807,436871705521209361),(811,76473745438416565199962165),(849,9187586560124268249257),(855,69825498669118),(857,490925348289396781),(863,9076816018191502762162),(866,9408852893623251181725),(871,67623992074276),(891,140203706269886),(892,125355601207437),(894,213856219611140),(895,8523137049),(896,216055242866692),(897,218254266122244),(898,50033618206745),(899,213858904293420),(900,222652312633348),(901,224851335888900),(902,69826370846742),(905,47832312815641),(907,85767611654165),(908,427876601364160532),(909,1013431976714690720),(910,3219749),(911,77078355922229802220986516),(912,1148557009711014109),(913,69827176546369),(916,216057927548972),(917,9408978994412817653929),(918,217707194990636),(919,129757876101316),(920,222105241501740),(921,224854020571180),(922,3984965149810598518789),(925,869298093987987519),(926,130307430326437),(927,139102919524565),(929,468430992672219143),(930,3252549),(931,3763586205431351590988),(932,1013398437112578076),(935,3252551),(936,3318087),(937,3173191300482848571396),(938,37480242601799905253564444),(939,222657145061452),(940,217709342736460),(941,224307217989731),(942,9408978994412817555616),(943,77078356066349938300493977),(944,405368501919383568),(945,4685941425713019625513),(946,3318097),(947,4021840617514677665836),(948,3689691126247949672454),(949,1783494178157273166),(951,2028401911310838193864330094723078),(952,3288719382),(953,1148557009106772159),(954,9408979012007151444116),(955,5839003701),(957,3984965149812410720297),(962,33551454981403057256972292),(963,3837377668281373466665),(964,1819515279198765102),(965,1819489987679658030),(966,140202833862860),(967,1134992872366907445),(968,125352446599209),(969,18135842856281024290144260),(972,572024227247915055),(1015,76473745438416565199962136),(1024,8117378109642684268596),(1070,4362567712),(1071,4362567709),(1072,69827377741886),(1073,8523849822),(1074,51682885672982),(1075,563009333223923780),(1076,140200686117036),(1077,572008835561537558),(1078,53332152991769),(1079,382838957635182617),(1080,46733271146521),(1081,869294245831483545),(1082,9408812373322977894598),(1083,468430990793293846),(1084,382835107532316694),(1085,8523849825),(1086,38385534833790349327089670),(1087,47830903496724),(1088,140203706269907),(1089,18135842856281025699545094),(1090,8254898198),(1091,69825297104918),(1092,6510272577),(1093,9335115471769868869780),(1094,4161183766),(1095,5838979125),(1096,140204713017564),(1097,50583374045204),(1098,9408839395470833500310),(1099,8523538517),(1100,126456656355462),(1101,1148557007965921461),(1103,1139547610292125880),(1104,626473226818966870160966148265),(1105,136903761535060),(1106,119305065365528),(1107,1121522215525195945),(1108,119307280253024),(1109,119305065463832),(1110,140204712886460),(1111,8302025742199402438809),(1112,66497598484775708381413400),(1113,9335174032850017755200),(1114,136903694680190),(1115,3763487110841554223108),(1116,201766424133708),(1117,123709622001748),(1118,119307280056404),(1119,119307280056406),(1120,572017632124526614),(1121,563000534983155748),(1122,140204713017532),(1123,69827176415297),(1124,8412724170455587283040),(1125,6936804533563708219540),(1126,689132662241525788),(1127,1112492474403037332),(1128,106115355779241),(1129,6825997952931338715164),(1130,3557064724),(1131,136905774579798),(1132,117108257234996),(1133,84122639433780),(1134,139103590645948),(1135,1139536614571671721),(1136,3320765255823988736044),(1137,136903694934200),(1138,118759604813910),(1139,959370087072440467),(1140,117110136283270),(1141,6789163011583102156828),(1142,1148547662922252463),(1143,9408979015856314253487),(1144,1139548159443738805),(1145,990910129817165977),(1146,68915560935102388437680265),(1147,5838979122),(1148,1139548159443640477),(1149,139105066664108),(1150,29140413980717),(1151,9335025395928627650713),(1152,105015844151461),(1153,139102986543292),(1154,139101979771037),(1155,119307280253014),(1156,576945347090409416261014593684),(1157,140204444549304),(1158,9297843613625530097688),(1159,1121531562716209321),(1160,6641553030194527731764),(1161,8560158546095726952584),(1162,725165861937872960),(1163,76473745438424261915746368),(1164,47834460618772),(1165,1139534415481462938),(1166,9335065933273479381197),(1167,139103053660317),(1168,46733808001044),(1169,344407132251414889241070265276578171003032),(1170,1139548159779184797),(1171,8043753310768959438996),(1172,121501739794452),(1173,7969862734086948462728),(1174,9334921797191997825177),(1175,563017030140600349),(1176,69827377725500),(1177,9187433413538822389784),(1178,69823350849574),(1179,65288783381671362859958405),(1180,53332488675393),(1181,4095636601008770613294),(1182,69825297129494),(1183,69823350833184),(1184,9187586561773334364313),(1185,1148557009711120606),(1186,1071984268556165296),(1187,1148557009710866622),(1188,2140029502323630850052),(1189,139100905971886),(1190,69827377741889),(1191,1139536612960837796),(1192,4026966052),(1193,3689754181594427990020),(1194,563007134804353069),(1195,4161183782),(1196,139100905914525),(1197,3837386693623106936873),(1198,4095636594410358423596),(1199,109413085282471),(1200,71335183677961888196108370),(1201,468430992873914404),(1202,69823350874150),(1203,9335160511064878760114),(1204,414377900465627165),(1205,436895898602479645),(1206,116562259910788),(1207,139104127500494),(1208,69827176357953),(1209,8781695134059420057773),(1210,130857454665901),(1211,136904768676053),(1212,563017029335293981),(1213,9408974512256620175567),(1214,136904768757975),(1215,5839003698),(1216,140204578291884),(1217,972894631594008597),(1218,10133946406),(1219,8781695128552868380704),(1220,810731501649403964),(1221,69827377856604),(1222,9076816018191838306482),(1223,50583239548948),(1224,414377898519330836),(1225,9298230997419579277484),(1226,69825498677280),(1227,138001393885276),(1229,4612122914324849532953),(1230,563017029805252677),(1231,81919790981188),(1232,1040433780048076967),(1233,46732801245209),(1234,125350030385157),(1235,130300517498972),(1236,495453140528119846),(1237,563009333223923732),(1238,3837386693622905561120),(1239,106115557138606),(1240,68725651431484),(1241,563000536661000252),(1242,105565935485101),(1243,1139538264443338916),(1244,1071986469257322701),(1245,85767611424789),(1246,828761849185280148),(1247,563017030409134125),(1248,46732801212441),(1249,53332018634777),(1250,9335097462319832473764),(1251,56629009915929),(1253,122602056810528),(1254,22542136057863),(1255,5839003686),(1256,1148557009711120574),(1257,3557081110),(1258,117112149426308),(1259,47833453740054),(1260,8560320698775009263749),(1261,2147688456),(1262,238708374114467845),(1263,9076770979996205047831),(1264,68725651243059),(1265,563000534983155732),(1266,75264709114047156589224070),(1267,382838957232504861),(1268,562996686222671901),(1269,4362510374),(1270,9076811516241478590614),(1271,7084252354570109820981),(1272,67626274054214),(1273,9187586561773535666329),(1274,130857454641328),(1275,1121531562716471449),(1276,1121523864994226360),(1277,13825794191),(1278,7121298997548305088657),(1279,562997787881611284),(1280,76473745600617077198487733),(1281,136905708314808),(1282,9408708775686396182673),(1283,136904298913976),(1284,76472970675218802156044448),(1285,1148524020201070752),(1286,562996688168656916),(1287,1121531562246709432),(1288,140204444541112),(1289,16711999672),(1290,74357239914028594649227462),(1291,9076811514592278274246),(1292,77076142303933757819977876),(1293,83572547723273),(1294,869295895300382880),(1295,623989487689483388551901184148),(1296,8412562077158187901096),(1297,8264843990133075779605),(1298,38387490413869084560539692),(1299,12684107805),(1300,136904701575352),(1301,7969822193993922060423),(1302,8523849815),(1303,139104999022653),(1304,1013431976446255264),(1305,1013428677844263072),(1306,8302021240249377882269),(1307,7969822190145161576581),(1308,7121298997547902492832),(1309,9076843046387410395302),(1310,846777897163235461),(1311,126451958226985),(1312,139105000005820),(1313,9076843046387410083975),(1314,9334921797192333394068),(1315,140204511649887),(1316,1148553160883462334),(1317,9408911461310067622054),(1318,1022420481855627428),(1319,140204511650014),(1320,1022418282630906004),(1321,968391031027835033),(1322,9335065929974206136480),(1323,8707800057628622971040),(1324,1040457422433992870),(1325,9298023808193663434908),(1326,8449437547608159715461),(1327,495453140528439334),(1328,9408852906269715611798),(1329,14362534021),(1330,66497856797758229383905413),(1331,544992186539229222),(1332,1148553160883183793),(1333,954848893111279751),(1334,9335065929974743187604),(1335,139101174472878),(1336,562996688168853533),(1337,1135011022027219100),(1338,9076870068535266418886),(1339,7969952822021810364549),(1340,69827377872958),(1341,1148553159809417388),(1342,9298194926832661831741),(1343,138548934615101),(1344,869283249036984348),(1345,1130533264211607716),(1346,140202632265839),(1347,1071984270032773325),(1348,1139548160584810669),(1349,8523538485),(1350,77078282130749907755303060),(1351,4026966036),(1352,69823350931488),(1353,117108257235078),(1354,69823350874141),(1355,136346421878869),(1356,9408979023552426016954),(1357,1013430876934242449),(1358,7859141737249454235781),(1359,1013431976714764495),(1360,1148541614803321039),(1361,8389140509),(1362,4161159193),(1363,9408708773486836179104),(1364,990909030103941189),(1365,846777897163571333),(1366,4612172464368527310884),(1367,3136320334185749331972),(1368,3136216737647807332357),(1369,136903627808952),(1370,1148557009710989502),(1371,76472970796818191319736488),(1372,490942942623146004),(1373,9261373529272213880982),(1374,60480052568105),(1375,53332488708128),(1376,8523595801),(1377,626464157735272228321751769156),(1378,1062963875161702575),(1379,609136625549340423124380074134),(1380,46731391868947),(1381,5838979091),(1382,4160954387),(1383,27491079413798),(1384,1148557008100319422),(1385,53332421550112),(1386,1148540514956067020),(1387,2147688468),(1388,139102986404027),(1389,1837521980657090636),(1390,468430992672604201),(1391,8523726945),(1392,1139532216055480524),(1393,8523227183),(1394,27490542338055),(1395,8523595835),(1396,563003285440167968),(1397,564567156693471044646867304605),(1398,68725651243067),(1399,68725651234845),(1400,9408965508355497582782),(1401,76472860120867794385805481),(1402,69825296998447),(1403,68725651152941),(1404,563007134804648013),(1405,68725651284027),(1406,1108012515215138985),(1407,3099395315889445421062),(1408,990910129817288852),(1409,572024229395554336),(1410,9408974506756511072358),(1411,382828510462550021),(1412,486445941273698340),(1413,30528771529027799841030148),(1414,3355754521),(1415,121332028120386467543837097988),(1416,1148557009711014095),(1417,12818202662),(1418,1148545463832150192),(1419,486445941273698372),(1420,76473671809121789301661864),(1421,9335043396581295685780),(1422,4021840609816753848364),(1423,3431436709216217350150),(1424,572010484829167638),(1425,140203236507838),(1426,108312969494662),(1427,468396903785209861),(1428,1148555359436914878),(1429,1148557006153965749),(1430,1139536614974103716),(1431,225202523840102409),(1432,563003286044188704),(1433,69827377766462),(1434,81915763957782),(1435,1819489987478298665),(1436,5030646715912979893412611723821206),(1437,9408947493957323702462),(1438,50583642480708),(1439,1148553159809441964),(1440,56631627472937),(1441,999917878961037335),(1442,626472017376638421467923816605),(1443,8412688192243149996164),(1444,1026939476591943827),(1445,139103590383803),(1446,56629009915926),(1447,1139548157161939118),(1448,1787975784061992985),(1449,1148554809681100897),(1450,4362387481),(1451,1121517267924459668),(1452,136904701567189),(1453,70126220825214540153864254),(1454,563003284902903825),(1455,563003286043754525),(1456,12953534641),(1457,1130504673687797908),(1458,137997098778716),(1459,69825900912665),(1460,8191327264457340993574),(1461,8523395679932774531204),(1462,69827377872990),(1463,66498484090639526938181777),(1464,1148555360443285679),(1465,140204712829133),(1466,140204444549336),(1467,4362485785),(1468,130307430326404),(1469,4021840609817492029444),(1470,269901155104287026273338302525),(1471,68726255427661),(1472,574473697957081921931403395206),(1473,56629211316271),(1474,56628204453895),(1475,255033179362054345897000714244),(1476,130300517253180),(1477,1148538315999994054),(1478,454914145603756037),(1479,140204444541154),(1480,563017030878896181),(1481,131407076188294),(1482,131407277514886),(1483,136903627546777),(1484,436900846606229533),(1485,122604070322238),(1486,9335178504569244393604),(1487,9335065929974743072916),(1488,139105000005852),(1489,139103590645979),(1490,140203236270257),(1491,123709689569486),(1492,1044961021390258340),(1493,1044961021591658672),(1494,67626274054166),(1495,139644487000149),(1496,139102986404013),(1497,609136020532996765652402487430),(1498,9187514495383337353363),(1499,136904567357624),(1500,9408708775686396280992),(1501,53332488675353),(1502,6308946005),(1503,9187528004530670469273),(1504,7969822190145161560199),(1505,74659729681894428019957924),(1506,103912372674652),(1507,1044961022799421613),(1508,707149264137109638),(1509,1062977070912282788),(1510,1121526065091354820),(1511,9076770979996407218326),(1512,9408979023550479794357),(1513,8781713125361339580448),(1514,140204444524728),(1515,1148557007496118429),(1516,1148557007496159389),(1517,1121527164602982497),(1518,20828717869472982687118714755260691850276870693004),(1519,1148557009912316124),(1520,136904298537113),(1521,1013430876867567764),(1522,9187527981989809660036),(1523,1139540463198052540),(1524,563003285842878496),(1525,563000535318634528),(1526,47834259308569),(1527,140204444156073),(1528,990910679573217413),(1529,8302034753247350628505),(1530,85222352937094),(1531,436899746758762521),(1532,7268863942938726662278),(1533,8412724158909507084317),(1534,436884899660742676),(1535,4685909891720541642781),(1536,140202632265903),(1537,53332622934045),(1538,53332488675357),(1539,1013431976714281105),(1540,69826370846771),(1541,1148548761964372158),(1542,140202833731774),(1543,8523368657784919343254),(1544,1139540462862344349),(1545,136904567095422),(1546,1139548159443738781),(1547,76473745681688467896443048),(1548,1148557008569901247),(1549,77078356052834191414689940),(1550,9076770979996205965462),(1551,1121518367436087446),(1552,436900847075991577),(1553,391859901187727385),(1554,628947897160002727845331353750),(1555,9187347846801680384148),(1556,4161183769),(1557,9335174021313602404500),(1558,972894631594926228),(1559,9408879927867479834831),(1560,292768063391268881),(1561,1121523865665151129),(1562,67076786634805),(1563,3984965150914136940585),(1564,16711999704),(1565,8523259929),(1566,8302034753246813757597),(1567,8302007727800557535380),(1568,136905708314840),(1569,8191327264457945718919),(1570,6510092336),(1571,1121518367436087431),(1572,136904768684247),(1573,70126147164364328817426564),(1574,9076770979996205637767),(1575,1013430876934611104),(1576,626473226450036497236083810485),(1577,5132066193082741935316923462606996),(1578,139104127328388),(1579,572025878663061569),(1580,1022438075987951764),(1581,1139528917520195737),(1582,68723033743380),(1583,9335065928323797557396),(1584,140202632142911),(1585,8818611126460476784800),(1586,628950011193451761647439314968),(1587,1130525566757953671),(1588,292768064666312729),(1589,17046675543),(1590,69823350931481),(1591,4362567705),(1592,1062977069368484009),(1593,1139516820744904864),(1594,968373436022988947),(1595,9408852908468806017232),(1596,70124818809619494066225312),(1597,1071986467646464175),(1598,8302007728900203028615),(1599,7969714099905477402633),(1600,69823350931504),(1601,140201759989950),(1602,9408852908469007327386),(1603,139104060408019),(1604,8302034751047790502041),(1605,136903694680233),(1606,69823350874134),(1607,9076798003793396162695),(1608,140204712960188),(1609,9187469458837173674137),(1610,1121531562716307637),(1611,1139536614907093149),(1612,1148557008569802909),(1613,3763487110842963607556),(1614,1062977070777794597),(1615,1062977069301235887),(1616,1117020816129425449),(1617,436884902144081949),(1618,1148545462288638128),(1619,53332488675360),(1620,609136020754362200886062203014),(1621,1121515609998917656),(1622,9408911464059450671280),(1623,75263897376242568843829400),(1624,53330676531260),(1625,9076798003793396162710),(1626,1148554809747873961),(1627,140204712960220),(1628,9335065929974743187652),(1629,1148557009039925461),(1630,121510263562405),(1631,1144037465621381325),(1632,1139548160517439581),(1633,1035953266741813289),(1634,562985691710398496),(1635,77078356160925530810269724),(1636,51682885287958),(1637,109407246106649),(1638,9335115477817450897565),(1639,1040432680737775752),(1640,47834460635158),(1641,9408911461862038323398),(1642,71939646596776409689276550),(1643,2535603286540910613948541442342918),(1644,1121531562716569813),(1645,572010484829167641),(1646,9408979025203304079541),(1647,584377824689863841435209760933),(1648,1139514621720789020),(1649,436896996973027348),(1650,563003285440069692),(1651,51682885484569),(1652,1139548159443722414),(1653,2028456379463271964571826162647044),(1654,563000534513369133),(1655,47834259144711),(1656,6510272597),(1657,563003286044188737),(1658,563003285574426689),(1659,1765472083670319150),(1660,69824827367449),(1661,136904701386933),(1662,1148554809278136473),(1663,35738289143837),(1664,68723839320093),(1665,122601385639958),(1666,1067410293070250020),(1667,53327991848980),(1669,140204712763580),(1670,9335065929424987136153),(1671,1148557008301646014),(1672,950360688592978068),(1673,136905707946153),(1674,1148557009174192318),(1675,140204712976574),(1676,15089544747482167164932),(1677,125358017388679),(1678,140200484135007),(1680,9261373532570748764310),(1681,631423777755100336306609701014),(1682,8301904132363334844569),(1683,9187523500931043066009),(1684,563003285574426644),(1685,9334903780586948034588),(1686,9076798001593970114583),(1687,71939646596776409890603142),(1688,1121523865665077401),(1689,1130524467044843668),(1690,9408979023550479843517),(1691,69825498456124),(1692,136903627808937),(1693,1121531561642565785),(1694,65289115463598735545761925),(1695,116561924366501),(1696,1139538264174731440),(1697,1013431976445812881),(1698,1139534415213011092),(1699,139101979811997),(1700,1148553159809417339),(1701,1148549310646378630),(1702,544994935452770340),(1703,15101280465),(1704,55528894308372),(1705,1139536614101786781),(1706,1139536064345972893),(1707,126455112474729),(1708,3837386693622100205606),(1709,454892702778163205),(1710,51682885672985),(1711,9335047902374241239068),(1712,139102919237789),(1713,2990417),(1714,139101979844796),(1715,76473745614135025456545976),(1716,47833453633555),(1717,572024227046481959),(1718,4094124070),(1719,468430989384081446),(1720,47830433693704),(1721,1139534415615705294),(1722,139103322218702),(1723,140204713099489),(1724,1148541614467260561),(1725,423386199231766547),(1726,968358042658717828),(1727,118207768879236),(1728,9371702663459204046949),(1729,9408839397120100843670),(1730,5838782483),(1731,563017029335531597),(1732,30829305680793252013350916),(1733,139101174472756),(1734,65289927187903518518485139),(1735,68009936535594184767340680),(1736,30829305680793252013326340),(1737,222853690697250030531020988462),(1738,77078356178969068593447103),(1739,7121271967703197057160),(1740,68916889244808478203216004),(1741,139652338819167),(1742,885524789128048197636),(1743,1475820599486753849348),(1744,247606143699950350403966746630),(1745,1148557009912447198),(1746,136905774579814),(1747,563003286044024861),(1748,495453140527923222),(1749,12818505781),(1750,69825901010991),(1751,76473265962750964663812252),(1752,454892702778335252),(1753,954848886466486293),(1754,8302025743298779947161),(1755,71939646596761015184359593),(1756,47833118089236),(1757,864795044384989340),(1758,15717068780757343856017412),(1759,1783478785128718412),(1760,562996686692458525),(1761,382841706011574301),(1762,47832916992025),(1763,117661570228361),(1764,9999654948),(1765,140203236565158),(1766,3763541157889266212870),(1767,56629010014249),(1768,13745237663752),(1769,314474553411819013518439956524),(1770,13745371881480),(1771,468430989316923400),(1772,1148555360645005502),(1773,68009936535594184767242373),(1774,463926290513526825),(1775,8302025743848535761041),(1776,1148555359906750654),(1777,51682885287961),(1778,572010484829044761),(1779,47830433603591),(1780,71335183677961894102401192),(1781,51682885648403),(1783,69825297104934),(1784,9335065929974877429893),(1786,468429893160902701),(1787,1842007985816510510),(1788,68726725238869),(1789,122604069830694),(1790,126457663250599),(1792,69827377856572),(1793,69826371108929),(1794,572025878662881333),(1795,572024229395619905),(1796,50583374045252),(1797,65289853441461269392728214),(1798,454896551270432809),(1799,105009199357977),(1800,2089231806240791149269436493635588),(1801,255033179472752825838554259477),(1802,68723436593188),(1803,68725584339012),(1804,3837377684775725506565),(1805,1787946645930016772),(1806,17531121683047830522052612),(1807,131406270963916),(1808,1112516666678870180),(1809,30829748429675369062522886),(1810,563017029469773901),(1811,69825901010985),(1812,1071986468787191953),(1813,4612140935321771057205),(1814,554003234286264358),(1815,33551012273072582468943916),(1816,30830818516475327010717700),(1817,2398355985748044619813),(1818,468430992672546863),(1819,65289853400911829846261893),(1820,53332622876701),(1821,121502545199169),(1822,14647097629632178044934),(1823,7121289988698641997972),(1824,98531291680769657035685929),(1826,69825498636373),(1827,69519912916717590018785308),(1828,572025877991931983),(1829,126455716831366),(1830,68725651497020),(1831,68725584339004),(1832,323987365606404935923055492672492125126825),(1833,9335065917328211706009),(1834,382841706011369494),(1835,1008875041846894657),(1836,1013431426824650909),(1837,123709890871453),(1838,76170886951897569451958444),(1839,184661330094096391),(1840,136903694753961),(1841,7121271971552024567961),(1842,139104127238318),(1843,1139536614571450532),(1844,9335043399330544623785),(1845,468400752277233669),(1846,37479061866046405432614940),(1847,292763115857453076),(1848,69825297096763),(1849,140203236565190),(1850,9187307303955579273240),(1851,9187586527132476243992),(1852,761165517469425729),(1853,140204712976447),(1854,139103590703292),(1855,46732801286149),(1856,69824827531289),(1857,140204511649982),(1858,1639370194458026028),(1859,110016861721360227189096492),(1869,12027628455864977121286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754804,get4 s2754804 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754804 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19dc3f5840d0fc5 0x1a9449187fc881b 0x12ac247840d1ace 0x46c33c80bf0be2) (w 0x245c2e482130cae 0x201445980bf0fde 0x84e3b988c4817f 0x2fc54b440d9a2e)) (q (w 0x195e05f88208b93 0x18ec68b87730cbd 0x225c3e486e5974a 0x1fbe2e485f10f86) (w 0x345244ecd81109d 0x1b9441248b38c92 0x19242f349178be2 0x29bc5b088ec8c93))) (q (q (w 0x330c30d8a4106d2 0x210a476c6b50be2 0xc3c3ae81bd19e2 0x245c42a88ed0fda) (w 0x195c2e487ef112e 0x215447687ec8b93 0x1a9c37547ef922e 0x36bc217866691db)) (q (w 0x1f6248bc61b11ba 0xf5c0de891717f6 0x17c424782c1125a 0x1ee43f3830f0002) (w 0x195c00085f70be6 0x234c3d849178b92 0x234e19e82cb13ce 0xdec36188eb0f95)))) (q (q (q (w 0x245c1bd88d29247 0x172432b80010bee 0x29bc46888ee91a7 0xda43d987c90f82) (w 0x1fac47787f291a3 0x25ae23c896a91df 0x25ac40d875f1049 0x17dc2f88b6111de)) (q (w 0xda453780010be6 0x225c46988d11246 0x17cc2fb85f1122e 0x1fdc2e486570002) (w 0x25822e4c91706ea 0x237452084fd0cfe 0x83418d475f8c36 0x21a445948d185ba))) (q (q (w 0x1caa459ca6f06f2 0x3a043f748d38606 0x1fbe00085f7041a 0xf4a477c46b0835) (w 0x61439d49179cd2 0x141c08d83488e77 0x15143f784ab0aa2 0x195c05f85c91aba)) (q (w 0xc0c3958824817f 0x1fbc74080bf0fce 0x29ba05fc5c90cae 0x141e32f83498c7e) (w 0x19222e4cb4b16c1 0x1926349824b1342 0x92a05fc0bf1009 0x19fc35c83350c7e))))) (q (q (q (q (w 0x180441046578c46 0x1fbe6dc80be8e57 0x248e3fb8777017d 0x197a4b0c33d1a6d) (w 0xe646e7496b850a 0x27262fa8c369333 0x19724f3c5f51611 0xa3c4b54a978c8a)) (q (w 0x37a412e85be92d7 0xfde0f983f684bb 0x16f42df8d651a7d 0x181c30d8a410cfe) (w 0x2f2e2fd8bca9613 0x49a5fdc4650afd 0x1e2a0d3c05f034e 0x14f436c4c378e12))) (q (q (w 0x21f41704d098c4e 0x13640d885989a2b 0x359619483849a3f 0x54631481511389) (w 0x370a131c2630b85 0x72417049c58596 0x53627b814c9b03 0x360a03fc02900fd)) (q (w 0x131c6f84d838ade 0x2c7e2128b1e9b5f 0x1c7a4adc5f512b5 0x11fc382471f8606) (w 0x375e2fb8dd68e0b 0x1692563c697158d 0xc3c19145a58606 0x17b618485ec8647)))) (q (q (q (w 0x33a32bc6010cad 0x1a6473b40cf8606 0x37c607e8e549bdb 0x35ba6b3c6071acd) (w 0x180c5a24d6f83fa 0x54e1848152968b 0x1a942da8bf107dd 0x134c33d84a1086a)) (q (w 0x283c33b852f0db2 0x354e6a98d549be7 0x37023b4c0370ed1 0x17b40a94d5586b6) (w 0xe0407088ce82a7 0x280c33c8d669b83 0x338e67180be9acf 0x13f428688f90f61))) (q (q (w 0x2ffe5ff87d09bff 0x273a628c61b18a1 0x284c40f89cf83f2 0x1fbc3dc830d017e) (w 0x1fea3f7c7e71246 0x338e67180bf1be2 0x2fc67187770f69 0x39e2671c7ef062a)) (q (w 0x37c43fb4e438be2 0x1a346f64e55817e 0x338c2bb8e550f92 0x2092671c7ef062a) (w 0x390c6718ded9216 0x3992671c0bf0fde 0x395636e86e10d72 0x225c671495992b2)))))) (q (q (q (q (q (w 0x390c65a882499c7 0x32d63f78ce3017e 0x19dc4928c230fa1 0x414590881b121e) (w 0x344a487c0bf1c86 0x1ee41858bff1b82 0x32d44878e75017e 0x1fbe3f78ce30616)) (q (w 0x2162487c3151a61 0x1fbc4104b21912e 0x6940d587b08fdf 0x26ee4dd87b89847) (w 0x2ef265ac36d1441 0xa2c6e54bbd8a8a 0x34c6678881a99c7 0x2c6c35c82670aa5))) (q (q (w 0x24941c08d610dc2 0x298c0f745538a6e 0x23d417989bd0276 0xc3426c86a10cfa) (w 0x2bc2a984ab1376 0x23d64918d310fde 0x14cc2c38a970835 0x19fc34e8ba10a46)) (q (w 0x252c17585bf0cf2 0x186c58486071ace 0x23d44918d31091e 0x33a4143866491eb) (w 0x26f619483b0924b 0xc0247ac8f51041 0x30c0828bed1936 0x1fba531cacb08f2)))) (q (q (q (w 0x159c20d46198c32 0x186630c87b89637 0x2fb605f8e431bd9 0x225c47a8619062a) (w 0x123c2558cae8c33 0x326e47a86190616 0x2fc34f8dc117fd 0xc2c721881b17da)) (q (w 0x326c05f861911ea 0x15c48787b897db 0xc2c05f87ef1c86 0x208447a8bed0c32) (w 0x18664a588ca80af 0x1fb23f7c7910fcd 0x1fae66187eb0be6 0x1fac35a8bbd149d))) (q (q (w 0x2272465c0570002 0x15c00088cb112e 0x23d627e84929197 0x28ea487c61b0dbe) (w 0x25ac5d08bed8cee 0x1d7c249894b09fa 0x186c2cf85bd07b2 0x167c66f8bca97ff)) (q (w 0x32be14c8c809937 0x186c2f88c9b1aad 0x337c5ff8d5699bf 0x17c423c88cb0ebe) (w 0x298a3afc0570002 0x25cc324455d8aba 0x17cc3ff46498852 0x232442147fd8ffa))))) (q (q (q (q (w 0x13f465b8bae9193 0x2282465c4790926 0x125425784fd07e6 0x1a4c68b875f08f2) (w 0x209435a8a4f0a8a 0x25ce2a28d5c9143 0x25cc3df8dff1271 0x371a4b9c923017e)) (q (w 0x18646678afd08aa 0x1d7c25589730612 0x1ad452780af1246 0x228645088250d26) (w 0x445088891191 0x3572450c057017e 0x225c450455d8aba 0x24644658a229143))) (q (q (w 0xf642f6890f0702 0x78c596867f129e 0x1d7c450892308f2 0x252c56c824a8bdb) (w 0x23262f9881e9143 0x332c6db48cb903a 0x22842f882490c7e 0x13f41bf875f0002)) (q (w 0x248c02b8479092a 0x28c3c6490f8f72 0x28e41286b5149e 0x171c05f83990ab9) (w 0x17b4487875f0146 0x446587b91246 0x371c6db40a380ae 0x2fe124863f199e)))) (q (q (q (w 0x924157863f1ca1 0x24a41bf88a10abb 0x17b42f884790956 0x1d7c05189230612) (w 0x1572487c0570002 0x243c0578619048a 0x12ac05183091196 0x1d7c02b80010be2)) (q (w 0x106a02bc5ed1246 0x14cc33f8a4115e6 0x78c7338b2d0a46 0x1d7c49185ed00ae) (w 0x28e33f86dc80af 0x34da2aec75107f5 0x336440d45ed869a 0x14fa30cc821102e))) (q (q (w 0x326c46e453f839e 0x106a3afc5fb0c36 0x3042487c5270a72 0x22cc45649198a76) (w 0x253e31f86649247 0x25ce35a8a891121 0x9861e8826107ad 0x1b72511c2870495)) (q (w 0xc442f046578cae 0x14bc29b87d294c7 0xd141ab87309513 0x2b6621683ee86af) (w 0x2012579cdb90fe9 0x37140908a8f076e 0x388a1dbcaf3020a 0x9e46f38255063e))))))) (q (q (q (q (q (q (w 0x371417f8d71151e 0x2bce08282cb11aa 0x379466483f71181 0x1fec0cf887e87ef) (w 0x2f6449187cd0a5e 0x2bcc3fc80851006 0x171c02b820d076e 0x23545978af2876f)) (q (w 0x2812460c1050596 0x1fd404288031166 0x1f8c02f879b1b72 0x35c409081851182) (w 0x171c34c83b70636 0x39ec6e243b7820a 0x153c08283f69183 0x2bf61cb8dc487ef))) (q (q (w 0x2cb64918947121d 0x1862597c3b71041 0x1a3c02b83b70c02 0x10321dbcb2f0aee) (w 0x341c40d440d9166 0x2cb21dbc3b7020a 0xf425a46199b56 0x1ee2459c11105fe)) (q (w 0x1adc20d43b7876e 0x2cbe1f2841a965b 0x9825ffc3d90f0d 0x7246754ccb836e) (w 0x332a66fc1cf199f 0x244f24ccb86f6 0x199462c844f07de 0xabc51d86210c36)))) (q (q (q (w 0x261e19e898693cb 0x33345a2820513c9 0x256431f86010d1e 0x195c48c49e58a76) (w 0x30e232bc53b06f6 0x279418b4b4589a6 0xb2c66f46578cae 0x5160a2841a93cb)) (q (w 0x293c58886211635 0x1ad43498b1b9976 0x337e3f087d7199b 0x202c5bbc2cb16ed) (w 0x2092675c84917b2 0x2f466f8ceb199a 0x339a666c085076e 0x293c66fc38d0a8a))) (q (q (w 0x333441986b51a2e 0x147a666c08500ae 0x108401b8ceb8882 0x1c145dd81250afe) (w 0x366c07f819310da 0x30436188c10956 0x284a1dbcccd076e 0x105c2b946578cae)) (q (w 0x2c6c3fc4417882a 0x200c34986b500ae 0xefa382c3b7010a 0x248c36e87f5067a) (w 0x1c143fd81930d6a 0xedc4018d17071a 0x13f45dd48c1810a 0xedc38287fb1182))))) (q (q (q (q (w 0x230619683848e0b 0x342491c47f0961 0x37aa068c6fd0e2a 0x2a2c3e447158902) (w 0x255a58dc7050f6a 0x1eea5ddc3a903ea 0x186634980570c32 0xb2c30c897f0f6d)) (q (w 0x186658d87050f6a 0x1c160de80851029 0x15862b0810f1279 0x1f2a49ec11115c9) (w 0x1cfc5d34ae5952a 0x14bc58dc5990232 0x1ddc3824ccd89aa 0x2aa2382c619199a))) (q (q (w 0x1e1e29f8787015e 0x341e05b80c70e11 0x1c163828a8b1091 0x1fec66685611221) (w 0x1c1630c87051006 0xd5a698c3ef1971 0x2a2c4194d079a0e 0x1fe602b87050ff2)) (q (w 0x295454481190835 0x3832544c33d069a 0x2efc3524d5d8596 0x35860fc8cc8977f) (w 0x3fc05e819f0241 0x353416f8120833f 0x290446287d90c22 0x197a6d5c6b5067a)))) (q (q (q (w 0x186c304890f0c82 0x7545c34dc1996e 0x339c1708e350742 0x37043ec85f30b36) (w 0x36ac09080c10166 0xb2c0cf85510326 0x339e16080ff17b2 0x1f6a6d5c3a71c45)) (q (w 0x339c3e54dc18e26 0x339e5ec8dc1033e 0xb2c6f2c1f91619 0x2f646738dc11bd7) (w 0x7e417f4ce78f72 0x2226f6c2cb1b83 0x71c37b845d0ba2 0x29bc1708643052e))) (q (q (w 0x7cc1c683cf067a 0x43c1658cc9111e 0xc3c3ae81b90582 0x23143b983ce8113) (w 0x17466418474852f 0x7e43f347738cca 0x1544044810f1992 0x29046d8884a9bff)) (q (w 0x333a721c33d1a0e 0x383454782e1018e 0x1c540fa83a11c86 0x1fb4664888f127a) (w 0x37fc08785510112 0x1f2a667c2cb0d6a 0x154408780891ac2 0x339c5ec8ccf0fb6)))))) (q (q (q (q (q (w 0x15ca667c8050113 0x1bdc29386d7195a 0x12845f88b78995b 0x32b465b889119cf) (w 0x29bc69a86430cf6 0xc3c3ae8297078a 0x1034402475d8582 0xb2c2614dff999e)) (q (w 0x186c2fd8c9a9c87 0x35860878d609937 0x12d214bc2c1052d 0x4146f64e51821e) (w 0x1fdc18288ce9ccb 0x12ac434808f09c2 0x127c2bb88c50c46 0x13866c588ad0a4e))) (q (q (w 0x166c30883d90b59 0x200444884a10ffa 0x34d4656867b196e 0x2d8412588690c86) (w 0xdd41bc83690ffe 0x12922d6c40d0d86 0x48404980af00fe 0xf4c33281c3046a)) (q (w 0x1d7416082970f72 0x1bdc22e8d610fc6 0x43c0c686411906 0x2dcc5ec87cd0836) (w 0x188c434808f0cf6 0x16b44568527118a 0x2cd214bc4ab0aee 0x35340e382f50326)))) (q (q (q (w 0xc143dc881d01fe 0x19f414b88d31632 0x1ad45208869011e 0x188c30888ad0a4e) (w 0x12ac2bb85ad118a 0x1c5439a88b6852f 0x1f0c4e68121096a 0x1fac0478b19060a)) (q (w 0x2cac0c6843f0fda 0x43c425841b11a6 0x2f6414b87ff0fb6 0x1ad4520840d16e6) (w 0x231430888ad0a4e 0x154425585770b5a 0xc0c1e7429789c2 0x10c04144e18582))) (q (q (w 0x91412383b28107 0xde44348d348b5b 0x84e34682130e6b 0x1d763f389cf1009) (w 0x1d743f6c889101d 0x135c4fb8c390c1a 0x2de4253475d8d1a 0xe1400580db0ffb)) (q (w 0x2244345832b05b6 0x106c293848512e6 0xc5c5098bd50b42 0x1d745b9868d0d6a) (w 0xe14195868a81b7 0x121465b89730b42 0x1ad468b808f0a4e 0x2de2047cdbb137a))))) (q (q (q (q (w 0xba416d84a70016 0x5940af809085b7 0x16846db86571b8e 0x11d424282db0d16) (w 0x274433285730522 0x224432182af1532 0x25641c1836f196e 0x18345f7808f0a76)) (q (w 0x1d742bb84ab01b6 0x23e35a868d16e6 0x1ad4047890f0db9 0x188c12f8662811f) (w 0x1fb46e787e681b7 0xa1c33286010c1a 0x251c194838d0762 0x19046d184510d1a))) (q (q (w 0x9144da408f811e 0xba6313841a85b7 0x3712195cce70db1 0x16c381436f8756) (w 0x94c1d1872d0556 0x87c6c2893d1776 0x37742fa89c912ae 0x16e0e782cb03f2)) (q (w 0x38321c1c0bd1b61 0x15ce16589c9145e 0x16f232bc53b1829 0x1d7630d889f093a) (w 0x19dc33d869b0655 0x1a6e05e8bfc8657 0x2e8446f86b7165d 0x12745d18b2e8fdb)))) (q (q (q (w 0x186c5ed8bcd0c7a 0xc345df449d9872 0x1a3466e480189ae 0x237e4448804913f) (w 0x280460b489f913e 0x26d61ba83070d42 0x188c32c8bdd0385 0x1a0c37c86db169e)) (q (w 0x127c1e78c2705ee 0x32d455b8c9516c2 0x20046a98a09182e 0x1b6e1ba8307136a) (w 0x181c50186790eb9 0x201418389b50db6 0x1be60de8ccc8db7 0x184425383d90ef5))) (q (q (w 0x341436c49bd8d02 0x1e1c70686810ce2 0x1b723c3c1cf0a5e 0x1e1c19e8be7137a) (w 0x14fe297853f015e 0x1e1e29783c91635 0x129a4dec6810941 0x2b12015c5c30056)) (q (w 0x28061b48a6f16c2 0x1f92504c38d12ad 0x39943e04a2f8eee 0x1a4c425873f09aa) (w 0x28bc29f884f1aee 0x2b162b38a4e945f 0x1b54517889d0fd6 0x1bdc3078924945f)))))))) (q (q (q (q (q (q (q (w 0x2c442b686410d26 0x1fca492c46b0a5e 0x2276427889d0a7e 0x1884517841b124a) (w 0x224444e46d58daa 0x209236ac6d50a5e 0x28be297889d996e 0x2b0a58cc1851669)) (q (w 0x23c434083751552 0x3a426a87749553 0xeea561c7f30f66 0x20543d782a7072e) (w 0x6140dd833d0eea 0x3a426a8ccd18be 0x2c06e87fc8777 0x106c24284fb0292))) (q (q (w 0x1ad45b98cbb124a 0xeec18e87c9196a 0xeee2978d531586 0x159c253873d1835) (w 0x14bc492841b090a 0x1cf665d8b730d6a 0x24940a48c850835 0x2dcc35a852f1aa6)) (q (w 0xc7465a873d01ba 0x395239ec8250236 0x1cec090477594de 0x92a39dc1051b8a) (w 0x1ae43028429193e 0x1816304861b0cfe 0x222a3fec96f17cd 0x2a3a492c73f12de)))) (q (q (q (w 0x1ff419e8925015e 0x1ee429784d50e7e 0x121419684fa8ffb 0x22b44b9841b070a) (w 0x200c66681b116e6 0xe163fe852f0f6a 0x92c3218e0f0ded 0x12142b384fb065a)) (q (w 0x22b44b987f70836 0x36623fec52f16e6 0x13ec0a4800b01ba 0x354c5b9841b090a) (w 0x14bc1bf88a10492 0x135407489249587 0x2b0c4124b1b8a5e 0x102c68d84a69587))) (q (q (w 0xa446b2846102be 0x1a4c37b871b19d2 0x19044b9856d0cf6 0x14bc35a88ad1622) (w 0x12ac412846b082a 0x1a2454e83ee92e7 0x22bc0748309173e 0x102a54ec52f09aa)) (q (w 0x70414884610106 0x10542b686f70e36 0x2284322846b0832 0x1994301882506fe) (w 0x12ac45082af0c8a 0x354c54e837f08d6 0x20e20a852f12e6 0x25ce2978bf11a61))))) (q (q (q (q (w 0x18165d086050fd9 0x13ec45788ff1181 0x135429788ad090a 0x13540de81188fdb) (w 0x22044578d649183 0x163c0d884531906 0x2cae2b684d50232 0x192c10384010bdd)) (q (w 0xb8c05e87e0840f 0x169a200c33d06f6 0x200c1818c731632 0x2f40db87e08c97) (w 0x2ad239dc73b122e 0x129c33d84771a06 0x3714547838d015e 0x29407844a7820a))) (q (q (w 0x1f0c37c880e922f 0x18843408972956b 0x14bc3c38be70dba 0x2c663408cb88f0f) (w 0x3bc5f386dd16f2 0x27243fb42ed85da 0x1ddc3ff4b358fce 0x4b44458611166a)) (q (w 0x37cc2978317199a 0x4b62698c39076a 0x704012845d0125 0x196c5bc807f0b1e) (w 0x222c5cf846b0232 0xbb203fc52f124a 0xdfc03f42ed8a5e 0x117633b8cd880ff)))) (q (q (q (w 0x196e29786071742 0x134c2978c531855 0x1b742da8b189117 0x32e22dac52f17ce) (w 0x14bc59782e9190e 0x1b742da845c85d3 0x49222ec4d30a5e 0xdfc45045b5820a)) (q (w 0x2c660fc8d58924b 0x10341da8ccf0fd1 0xed46678842969f 0x27457f4b9f881a) (w 0x231419e8e0d05ce 0x256c2d784270c22 0x15c2cd81cf03f6 0x2746678840813b))) (q (q (w 0x355c1da8b4f173e 0xa5c40d409d881a 0x20143718699013a 0x7ee1c68d1c813b) (w 0x27640d88890139 0xd8606883611cd5 0x27457fc0851049 0x14462888580813b)) (q (w 0xa5a5a7c29b0781 0xb7440282978d32 0x43c4354b9f904a 0x2e8e2a7886b8756) (w 0x2d3a253c3d9094d 0x13f46534b4f873a 0x333a5e6c89d177f 0x2f7630d88c51936)))))) (q (q (q (q (q (w 0x2f745fec18d0fc1 0x22765e6889d0a76 0x22743fa82971005 0xe8c68a4803973e) (w 0xcf4165893d0e2a 0x2e8435386eb11ba 0x237244ec8030a9e 0x227644e88051b16)) (q (w 0x1b9c31885c90cc5 0x1f3a373ca410d4e 0x280420d4b9f831a 0x14e4293861b0dce) (w 0x15f42bd8463173e 0x153c44e84fd0a76 0xdd46f446e79006 0x2e8446e867f06f2))) (q (q (w 0x1b9c3f348038c36 0x34dc41246e7813a 0x227646e833d196e 0x1b9c44e84fd1271) (w 0x92a04ec81b013a 0x1a4c3ed42b5856a 0x34aa373c37b198e 0x1c54068489d99c2)) (q (w 0x26f64de86dc9403 0x2725e6c1f91b51 0xec6e64bdd8aee 0x92a257c4af0962) (w 0x18fc3ba426984d2 0x15f423184fd0cca 0x2244124c158afe 0xa5e14b88248113)))) (q (q (q (w 0x10343f0818d1829 0x24b414b80890c06 0x21ac5ee830f0582 0xe3c394408991be) (w 0x21ae33f85ee852f 0x147a044c5510111 0x108425a84410a06 0x1442281c57f0afa)) (q (w 0x18c2818dbf08ce 0x2c438187010e22 0x2f643e640638026 0x2f5c3e745038e3e) (w 0x379c031889d0a06 0x1b0c0908125015e 0x1ee40c98105041a 0x22240448bdd1bfe))) (q (q (w 0x18c5d187c880c7 0x11fc67540898112 0x12c42bf857d0842 0x379c0098d9b096a) (w 0x2240828121024a 0x18e03184ab0d86 0x22223fc7510e4d 0x251a031c0630326)) (q (w 0x221470340898cf2 0x140e08288250732 0x387a288c9190fa1 0x31c432f873f0862) (w 0x253a28fc61b0582 0x1ee2388c925055e 0x14fc406471f8356 0x333437c89110fca))))) (q (q (q (q (w 0x1f0429f87b48e4f 0x3192393c7270f66 0x2c6c0748aa1010a 0x1ece297806309aa) (w 0x1c9c3d980851161 0x18c04e852f0d86 0x2f450d87ca8f67 0x6140df8121024a)) (q (w 0x383c1ea47cb8236 0x332c3fb80ff0f96 0x27429787750566 0x1ecc08d86990636) (w 0x14fc3fa431b8fd6 0x27418d87e5101a 0x1914596431b8fd6 0x1a044b9858d0cca))) (q (q (w 0x19923e5c2b31a82 0x1f2c1e9829311de 0x23c415986b71a82 0x2494402852f06ea) (w 0xc6e04e852f0636 0x1fa44208b190ff5 0x14fc40e47cb9086 0x18c3e587f70fce)) (q (w 0x6144c347cb8fd6 0x3334235864518be 0x1f6a322cb1b01d2 0x1f9c256839918d2) (w 0x2adc3dc833d0e7a 0xed434c8645063a 0x1fac04e8d530a5e 0x27429789250f96)))) (q (q (q (w 0xeea18dc31b0f96 0xcf41da86991522 0x61408d80e918be 0x1a64307831a8777) (w 0xc6c0428a2e8637 0x6141df409d813a 0x1fcc36a88ac8637 0x14bc34c87e315ca)) (q (w 0x12b666681b1076a 0x14fe3cd853f0f4d 0x26f431080e707dd 0x191619e8be718be) (w 0x12b429f82a70786 0x6ec0c284d50a5e 0x98c01544ad999a 0x98e031881a8057))) (q (q (w 0x1ee429fc6f91009 0x129c58b46d584c6 0x32ec4568611067a 0x100439d44a78a5e) (w 0xb2c6e2838d094e 0x21440e82c10a5e 0x129e46987f68803 0x14bc08280850c96)) (q (w 0x1b54465809d0802 0x33fa200c80504c6 0x19141df464b869a 0x61426a852f072e) (w 0x19161318401199a 0x2b0a1c2c0830709 0x1ed42b086d58106 0x27432283b50eee))))))) (q (q (q (q (q (q (w 0xe122b0c40104c6 0x188454e43858daa 0xb743fe88248c8b 0x27413183b50106) (w 0x1fda041c5610802 0x98c1da80830daa 0x158467c8401013a 0x12046bd40838802)) (q (w 0x158629786048803 0x22b459587ed0835 0x32ec31486270a5e 0x20c2b0881a8c0b) (w 0x210a041c063013a 0x1b560418063156a 0x18c42183850139 0x1cee36a83b50106))) (q (q (w 0x1a9c3ff86450db1 0x6c43ed8971152a 0x210c297809d199a 0x1b5404187c300c6) (w 0x158442146458e76 0x20c04e864500c6 0xcf472186e68c8b 0x14bc44d88ad0ffe)) (q (w 0x18c04188430c8a 0x614057887e8dab 0x2a2c3ff8c731552 0x14bc04e86d510aa) (w 0x20c42580631086 0x46c4c446d58c8a 0x14bc456833d101e 0xb7403180831086)))) (q (q (q (w 0x20c42a86450daa 0x1ffc42f8e468dcf 0x2154456833d0dce 0x18c421852f0d86) (w 0x33e404186d5101e 0x191404186d5101e 0x20c421809d0ac2 0x1584465464580c6)) (q (w 0x20c0318843013a 0x18c39340838c8a 0x98c04186190236 0x2742568618813b) (w 0xef204ec08304c6 0x14fc30c44ad873a 0xe1229fc2630106 0x1fe4131811b0dc6))) (q (q (w 0x20c30c8063070b 0x27629f83b5013a 0x1eca29fca43026d 0xeec66646458236) (w 0xeee3228263013a 0x1a6439e840d1049 0x1ee404282630106 0x24921ddc09d0776)) (q (w 0xbac11d42498492 0x11ac2f480bf1b8e 0x249438884290c7e 0x9244d086030dba) (w 0x228205fc52f06fe 0x2fc33b867f1476 0xdfc12489a10c06 0x20c25580bf8a5e))))) (q (q (q (q (w 0x2761dd809d04c6 0xe12175c33d0635 0x20c03186190df2 0x2fc04e87ef04c6) (w 0x1fbc13180830956 0x26c068409d813a 0x2743af8082817f 0x81c450431b8a5e)) (q (w 0x189c314800f0836 0x19dc35b80dd01de 0xdd447885bb0dc2 0x2742cf831b100a) (w 0x376131852f0106 0x18c30c86050e09 0x2fb2031c09d0106 0x2e842fd861b12d6))) (q (q (w 0x18c46e894b0b3e 0x27404180dd076a 0x98c2b082630a5e 0x2cd440e4063813a) (w 0x18c4104083903e 0x1f9c2b987f6813b 0x19dc06ec81f103a 0x2012103c09d13ee)) (q (w 0x2092131c68d1a76 0x207c40e87e700b6 0x81c30784d704c6 0x1ad406e405b8fee) (w 0xe642a788ec840f 0x37640d882501ba 0x144202dc05b040e 0x20c3dc8611033e)))) (q (q (q (w 0x1fdc02d881b100a 0x6645df88ac80b7 0x27440d83b5011e 0x1fdc02d80dd00b6) (w 0x1e1c096880480b7 0x208440e84d31be6 0x381a02dc05b00c6 0x20e2a78105175a)) (q (w 0x1ee436d889f0a05 0x206c03188211002 0x1fc66c408f80b6 0x20044da82ed0656) (w 0x354c04e84d31be6 0x16e047852f00b6 0x1a3c4fb83f70f71 0x27440d805b0c02))) (q (q (w 0x206c44f882480ff 0x18044fb861900fe 0x1fe02d809d0d1e 0x208403f8b4500b5) (w 0x21442c405b80c6 0x23e3008b7480ff 0x1b3206ec4cd16e9 0x131c25d412d8a16)) (q (w 0x18f453a419f8906 0x98e0db8592840f 0x3872176c17b0e31 0x50c193431b83ea) (w 0xc6c15d82fe8287 0xaee16580b30182 0x1792195c1fd14bd 0x2d821bfc5e712be)))))) (q (q (q (q (q (w 0xa2c51c438586ca 0xcb40ad81488777 0x3420443f78152 0xcb41fb8149097a) (w 0x274c3fb440d8dba 0x19643288d2f03e6 0x52405186e10492 0x13407b80a907ee)) (q (w 0x246c20686971966 0x163c2c981b10912 0x206429186b70832 0x56c36e40a380ae) (w 0x148c35b85931236 0x92602b881882b7 0x28c2c981c102b6 0x56e291858f08e6))) (q (q (w 0x1a5c659804d17e9 0x1064244891b081a 0x148c2c981b70d6e 0x28c02b815b1032) (w 0x28c39f88168147 0x201c03188088147 0x18c263881882b7 0x1e721fbc0a3102e)) (q (w 0x2ec2206c191031e 0x115c331437986f2 0x49c50d87e689af 0x144602f8dd48a07) (w 0x1a5c25d86850bdd 0x15ce34a89428ac3 0x133c0de8a330835 0x106a2ddc5230a66)))) (q (q (q (w 0x15a46ba4605889e 0x4645d38db48c33 0x2e9a313c5930aca 0x18a62c981190aca) (w 0x133c0de85bb0c4d 0x189e2378db48b77 0x191609c8bc11af9 0x2aea051c5650145)) (q (w 0x1b5636c86598cee 0x334a36dc009022d 0x482373c64707fa 0x1cb2382c1250026) (w 0x8ea388cbeb15f6 0x1c660f285c1004a 0x1a3c2cf85fd0bc9 0x39cc0278dca8e4f))) (q (q (w 0x1cf61ac8d808e77 0x1a043538b9b097d 0x29444ec475f8cee 0x5c557479b83d6) (w 0x49c24d84950066 0xdc2ec41278242 0x86610c8125006a 0x2f8a3cec29f0ec1)) (q (w 0x1dc41e047a781da 0xb4401a89488ee3 0xbf41808705024a 0x12ea3d9cacd0ee2) (w 0x20223dac67d0d12 0x18c41447cb8002 0xd3c17047cd80ae 0x1f9630689128fc7))))) (q (q (q (q (w 0x1ca23f4c3031b2d 0x2abc3a68325864a 0x94c10e43f987f2 0x1ca23a6c1cb13ce) (w 0x1d0c3c182ff05a2 0xfe600083f90c72 0xbec01b80a10ea5 0x35bc71a8dd70602)) (q (w 0x2f2a050c3f903f2 0x133c2cb47538c36 0x146e215851a8fd7 0xaa23f6c56b0ae5) (w 0x38f239cc1950e72 0x11f424a47f38176 0x67a3fdc0bb0feb 0x5ec2c047fd8812))) (q (q (w 0x113c20447ff8af6 0x212e4d884949003 0x12a23f5c56b0fd5 0x15ac4f6489b8a62) (w 0x15942908592913b 0x10642b287fc913f 0x1e9e29887a68ffb 0x3dc16583ab05f9)) (q (w 0x22c62a288629143 0x234e1e8890107ad 0x13244dc4d51135 0x192466948ed8aca) (w 0x180c33f86bb0d7a 0x12ca324ca4f0c76 0xebc1c449118cd6 0x377a48cc329048a)))) (q (q (q (w 0x3f4327492588e6 0x15c285885a8c9f 0x81e1fe82069293 0x147a4a7c0b31b21) (w 0x1154597451f8c12 0x120c5b584c109de 0x116c25e44558d2e 0xff450a495f88ae)) (q (w 0x148420d496b8d2e 0x313a4c3c52d12e3 0x94c1e149898a5a 0xe3444649a184b2) (w 0x5ee0bd84b4937b 0x2cc06083470635 0xbfc46a89510e7a 0xa2415449e78596))) (q (q (w 0x1ca438487370206 0xf0c1df82750e62 0x15f422184688207 0x28845b042898b02) (w 0x1cde2b28cb28553 0x128a4f6c4d113e5 0x23fc42d45298a52 0x27ce1a7834d0fc2)) (q (w 0x1c9a44dc0e31135 0x177e2cf8da50bbe 0x2752393c3551521 0x2f0409f84a3004a) (w 0x226e0d885311136 0x16024eac1951861 0x199a4fbc50b01a6 0x130250ac61d0c12))))))))) (q (q (q (q (q (q (q (q (w 0x10642a044c18226 0x23342514a21882a 0x233624784fd0a26 0x22a517c3e5187d) (w 0xca41d9408b852a 0x28e60dd8a9a852b 0x92a52fc60712ed 0x240784a758526)) (q (w 0x2a7648b8b4681e3 0x164a554cc4f0835 0x353a0aac22b02aa 0x2ad62c985990aca) (w 0x24fa55bc18713b5 0x181c5ba4abb8322 0x2b963488c409587 0x9ac53a4b1b899a))) (q (q (w 0x29d619486670cca 0x2ad4519898912e1 0xebc5b84971898e 0x1a345248334956b) (w 0x29261b383d2866b 0x398a595c2d10635 0x2182553c1af154e 0x13e43604b2d8a9e)) (q (w 0x183a19bc3370d16 0x172227cc6670c76 0x1a2a2e4c2b314de 0x29405384bf09ea) (w 0x1154055868a814f 0x29c25184a509e2 0x29e2cf86970906 0x1cba055c697040d)))) (q (q (q (w 0x115659782078c3a 0x1022053c00b014d 0x22a252cb8b191e 0x132c25d408b88be) (w 0x1cec203445f8906 0xc6c17f44079ce6 0x117a278c67308fa 0x220443a445f8d2e)) (q (w 0x2e12229c453089e 0x155c70144f58e86 0x1d0e2ab84b68d83 0x21d634a8c19128d) (w 0x2b024a3c5571805 0x105465f4a6f8aae 0x217619e885c966b 0x2d1632085710ae5))) (q (q (w 0x32c2055c5fb0155 0x1a5459f4b71872e 0x2e2e2018c0e970b 0x12fa53bc0e714ed) (w 0x2cd41f74b9b8d2e 0x311c2af8c1e9747 0x2eb6296841a8abf 0x16425d8c2550b65)) (q (w 0x3407845918a8a 0x15942b4841a81e3 0x2f5e12883c0977f 0x1bd25ecc2510f65) (w 0x2d5a5eec6b51b2a 0x120c2648bf10abe 0x2f8e1998a228abf 0x10de014843707d9))))) (q (q (q (q (w 0x1fdc3e880e10f71 0x1fc418a87c697db 0x1bc435e84288fe3 0x97c51144298cca) (w 0x5446a425f8652 0x1f524eec9dd0182 0xf82511c7bd017a 0x123435f43e1802e)) (q (w 0x1afe2448966891b 0x18aa36fc5390dbd 0x15c3de462b83d2 0x27bc40949678f76) (w 0x1e925fac2e10f1e 0x2cbc2de4c03832a 0x208c4f487d0981f 0x15c41d49e9902e))) (q (q (w 0x14141af4c15905e 0x139449d435f88f6 0x1bac37482770896 0x1aa45c8842b077a) (w 0x238223dc34f1262 0xefc36882750846 0x9d65f58afb0786 0xd601b803513ad)) (q (w 0xfee1fd847f0401 0x186c3978cbd0ea5 0x24ee336893488ff 0x1b2c31b842b1171) (w 0x1b3427286a91262 0x29e4430844b0d52 0x177e2fe85de8c6f 0xbfa2fec6951139)))) (q (q (q (w 0x1b2a100c2fd0402 0x22761a983bd04a6 0x22e61cc83550779 0x177a4ebc69113d9) (w 0xc1c50345df8b8e 0x281e29b8c0693db 0x1faa3cdc0ef0f35 0xc443f247eb837a)) (q (w 0x23b624488ec8fcb 0x114a260c48b0981 0x97c53a44538ae2 0xfee01e83fa94eb) (w 0x1dc23a6c5f50e99 0x17d458c4771872a 0x1e763ce8d929633 0x862281c11b0a05))) (q (q (w 0x184464e42198be6 0xf6424884871186 0x18443974487869e 0x37e45be8b3c982f) (w 0x11e420785051c9e 0x179c142837e881f 0x1aec562437f8cc2 0x6441a987b2958b)) (q (w 0x2df62928c3c8f67 0x306619e86111c01 0x37e420785a91679 0x179a207c0010a0a) (w 0x1a4c33f8981050a 0x2b146a78974850b 0x2e02282c5f10c76 0x11bc1f68009004a)))))) (q (q (q (q (q (w 0x187c2eb81df0cce 0x14146ab88cb0572 0x2602282c5f1048a 0x293c37b87ef19c6) (w 0x11822ebc63b0c92 0x894625464988d6 0x89632e86650c3a 0x1fdc09e81db11a9)) (q (w 0x14940e381e3044e 0x13ec2e085870b16 0x894237841b07da 0xccc37886790c92) (w 0x104025804f008e 0x82c12589810012 0x1bdc440848f0516 0x15c2928bf4808f))) (q (q (w 0x1f8c3db42258596 0x5c4113c1b10f8e 0x52446a80af018a 0x89427d8333070e) (w 0x71c0f187f70596 0x1f435d86f11c42 0x11bc239841b07da 0x355c2f8805708d6)) (q (w 0x21a444085d71196 0x42828bbd0dee 0xe1e004800d091e 0x59a2c5c22509f5) (w 0x125405780c5044e 0xb2c24784fd0a86 0x137c0d88bf482cf 0x106c0b38aa10b2a)))) (q (q (q (w 0x78c3fb82cb0b16 0xfb403e85c1038e 0x18741618be30cf2 0x1974332842914ea) (w 0x15c2558009070e 0x355c2f884790d32 0x21a444085d71196 0x42828bbd0dee)) (q (w 0xb0c0434167891e 0x11ac23086650522 0xb2c02b8bf4844f 0xa4411281448523) (w 0x78c0f287f7001e 0x106c4658d57038e 0x23d427d41458002 0xf641f6871917c6))) (q (q (w 0x1bc433c81450b82 0x2a1c113841b0d76 0x21a402381670816 0x11e425586f71102) (w 0x175c4658d570be2 0x42478505177a 0x1ddc5388812808f 0x59e23c80570fa2)) (q (w 0xb42e0843702dd 0xccc29284fb0d0a 0x24a427d42278652 0xbd4057802d0d0a) (w 0x11e411381670fee 0x190420d88cb0be2 0xccc4348bbd0bae 0x190c12583310652))))) (q (q (q (q (w 0x42478505008e 0x5bc0d880f4844f 0x894603807d02da 0x5143fb800d02ce) (w 0x89c0e381e303ca 0x355c43483330652 0x190c4c0824b1196 0x175c02386410836)) (q (w 0x42478505177a 0x59c0de84de801b 0x13cc0a385950b1e 0x1f624784ab0d32) (w 0x13f429287170929 0x16f4328807d09f6 0x78c0f287f707da 0x232c6ab85f108f2))) (q (q (w 0x190420d86430496 0x19ec33c85d7008e 0x123c282800d14f6 0x2e0203ec001177a) (w 0xfb401286530012 0x19e403e8e210b7e 0x355c2f8800d14f6 0x14145de85d71196)) (q (w 0x11c3218001091e 0x6c40b387f6801b 0x163c26f812f02a6 0xb0425586990b2a) (w 0x34465846f142a 0x14145de85d71aae 0x1fda023c001091e 0x1f442e281e312d2)))) (q (q (q (w 0x11c27e85350866 0x355c465800d0c3a 0x123c2828bbd0bae 0x3600085f108f2) (w 0x2092023c7470ce9 0x2542006c00d112e 0x1f61ac8e0104ae 0x325207ac24514b5)) (q (w 0x139436641458c1a 0x15c41541478d56 0x1ec312843c82a7 0x201c006880880f7) (w 0x2b3c10e41679022 0x8960728d3c82df 0x2894140844512b9 0x89e4308b6d0af6))) (q (q (w 0xbf2148c35b0985 0x38fa190c321063e 0x2a0c520433181ca 0x7e42ee43878c36) (w 0x1a6464587e711ca 0xc3467e882509b2 0xc34350868f103e 0x132205c7f709b2)) (q (w 0xdfa214c6950ad6 0x1a5c0f581e312da 0x17ec3978bcb0b3e 0x6860d08c3086ff) (w 0x53c28c89bb1125 0x130e2e58e3088c3 0x1b14230c4610fa1 0x207a26fc0571046))))))) (q (q (q (q (q (q (w 0x30c09144e59426 0x7e4272405d80ba 0x8443fb83070bba 0x3441088050fce) (w 0x282c0db846089cb 0x11845aa880488c3 0x207c10881f90fee 0x283c40b811b1422)) (q (w 0x118641187e70d1a 0x19fc5c789c7103d 0x5a2292c00d1042 0x106c50d8be3015e) (w 0x1bcc2da897510fe 0x18ec2c1856d0cca 0x2b140478a4f0c02 0x64429289c7103e))) (q (q (w 0x11841838805072e 0x15c3f382110fee 0x209400688210d1a 0x16743e841698236) (w 0x18c416416982d2 0x15a454f452580ae 0x32a22c5c41b0b07 0x1a0433b841518ce)) (q (w 0x175e18686a08b3b 0x20c22eec52111dd 0x114c2cb46519be2 0x92c13182da8cf7) (w 0xce405482930292 0x1aec27d86f10dea 0x1a4420d8cb30912 0x13342b5858f08a6)))) (q (q (q (w 0x15ac266858f08de 0x164c21785968153 0x98e29885928293 0x16642b685671759) (w 0x13ee0fc88768673 0x172c1fd468f8bee 0x4246c28acb19a2 0x18ec19a41098002)) (q (w 0xfee08d84dc866b 0x235201ac0330069 0x22ba2e5c9511a0e 0x3442362c4850a42) (w 0x3a60748a770046 0x221a38cc1850785 0xc1450547478756 0x21de2aa87588fdf))) (q (q (w 0x133c089848b14c1 0x224e1cb89d4910f 0xf0a47ac3ab1549 0x18ba494c2a106a6) (w 0x3802136c26d0876 0x12a221dc6151bea 0xafc15a43e787ce 0xafe2aa88e0856b)) (q (w 0x2dd24b4c1991329 0x142c704496d8c1a 0x28561cc8ca2941f 0x1e0420986171bf1) (w 0x29862a28b5294b7 0x2fda02ac0550e05 0x38b43644a718a26 0xf0430b827304ee))))) (q (q (q (q (w 0x2fac470839b135a 0x9de3ab877f0722 0xfd213ac2750b01 0x108c364439b8e0a) (w 0xe6a1fac50f0af6 0x64c43680ff0802 0x8542ec439b8aa2 0x19cc23b866f05fe)) (q (w 0x17661ca87068a1f 0x1d5e00b801d0445 0xc02330c61d0cc1 0x7e42fb87631686) (w 0x3f43d9477f8732 0x10410547b398de 0x12622c80488417 0x116641a8e390fa9))) (q (q (w 0xe161e8838507a9 0x31cc154c5c90551 0x6f418283751ca6 0xb041ba82a89507) (w 0x15fc1288e2e8553 0x2bd43578ae70842 0x6641e08a910d82 0x7d40b74251873e)) (q (w 0x1abe2b68a3082df 0x1fda360c0cb151d 0xe8470847ef8fde 0x1c6e2b6871a9463) (w 0x148454fc56717e5 0x2b3e4d787f69597 0xfda57acd171071 0x10944ce43f78ace)))) (q (q (q (w 0x7e449d86e8884b 0x18c41145678732 0x3e607c8b869277 0x26762cf85fb178d) (w 0x98244fc4c7113d 0x9861ba8a45093e 0x54a24fc50d1061 0x38cc4a8415380c6)) (q (w 0x2d0e1d38d88967b 0x1cda1f3c52d07cd 0x4545c54b6d8226 0x2a3654687f696eb) (w 0x12ba595c2d31655 0x22a2257c54f1c92 0x1a6448388a319e2 0xcf450483ce8a9f))) (q (q (w 0x7e46ee82991aba 0x28b447248a38fce 0x228c3fb89b51046 0x1834514881f0d32) (w 0xc4c3528607103a 0xc4e2a78313116a 0x280c2a7c0070fcd 0x13742558691028a)) (q (w 0x5163dc83071036 0x9fc4c98293135d 0x1394160860d114e 0x5144f6881900ae) (w 0xe1450e83b5102e 0xc1c50588250f72 0x228e43d882289cb 0x139426982611036)))))) (q (q (q (q (q (w 0x9861838a0b104a 0x1a9430689c70fcd 0x284c3dc881f04c2 0x9861838385071a) (w 0xdd61ba82a907ad 0x98618982610fed 0x12521c2c05f0555 0x3a1424d44e58a16)) (q (w 0x274463188c4914f 0x84e34682130e6a 0x94c5dd8d6d0709 0x27246ee8d5d043e) (w 0x87e0fc81cf0bea 0x207a129c19315ad 0x22d63f3838596ce 0x25dc462cb2d1031))) (q (q (w 0x73c1d589a3102e 0x972483c6990e56 0xe34374425d8ca6 0x18fc1b3825d07a6) (w 0x20745ed859f0c62 0x1f4445a872b120e 0xb7434c86a9125e 0x177a12ec7e704c2)) (q (w 0x320c0a045df8c76 0x27d430f88691bb2 0x1a34534865f0cca 0xa443e846538c0e) (w 0x1e7a395c2cb06ce 0xf4c16288b58c9e 0xe346e749078fce 0x194c321872b120e)))) (q (q (q (w 0x1f9c40e85df103e 0x15140c145df904a 0x3f40488b530102 0x373c03b881f0326) (w 0x1de162838d10d2 0xf4c040c33d1c19 0xb14165805300ee 0x1dc0c989da80ef)) (q (w 0x1de412864f0f3e 0x177c03b83830fa1 0x98416587e704ba 0xe3434888c480ef) (w 0x2fbc1ea869f104a 0x1dc18882c10c1a 0xdec72187d080ef 0xc4416083d7067a))) (q (q (w 0x197c70f86668123 0x172430d85270a72 0x205c02d86071006 0x21c20c1c7e70422) (w 0x25dc40b8b09067a 0x2072108c1831032 0x314108825d9b62 0x1f9c1658977102e)) (q (w 0x208c04881831032 0x2072108c26100ee 0x1804303881f043e 0x209404887e70422) (w 0xed403b88230426 0x37ac3f3407784c2 0x25dc61c860d103e 0x24613088171032))))) (q (q (q (q (w 0x1de18980770f71 0x20640b4831109bd 0x1f9a108c825099a 0x310440e8d511cc2) (w 0x2094062868d0422 0x8463dc88171036 0x207c3f381051b81 0x134c61c896d0122)) (q (w 0xb2c3dc881b104a 0x98403b8211091e 0x225c40c42118626 0x84e26984cd102e) (w 0x41461c8dc1103d 0x84c73087e70596 0x1dc3dc82111036 0x97210fc2610626))) (q (q (w 0x24440c80c51636 0x84c73087e7043e 0xc4c13087b90596 0x1de03b881b0422) (w 0x8e41e780411131 0xb8c0e3833d0fca 0xc4453182cb05ca 0x24605e860d0582)) (q (w 0x19dc348865709b9 0x205a108c6a50d3e 0x218c41242139382 0x25dc5f78d9b043f) (w 0x206c10888230426 0x183404887d1036e 0x207a048c1850622 0x284c40c82119cca)))) (q (q (q (w 0x84e04887e71566 0x9761098d55102d 0x6cc40d81a90f3d 0x31412e87d1036e) (w 0x2443f38213102e 0x207a0d4c31300ee 0x2443f386011bca 0x6ce165831300ee)) (q (w 0xcd458a858d1035 0x30ec412408f811e 0x37ac40f808f0427 0xf1c0d980910fce) (w 0xc4c03b81a9079a 0x25dc43c8816811f 0x3f40d981831032 0xc4c03b8091030a))) (q (q (w 0x20ca03bc08f1046 0x344c48588d700ae 0xc4c03b87b8811f 0x15440fc8de280ef) (w 0x206c3f38a13103e 0x1a345e88bef08c2 0xc4c04287b9104a 0x24603b87f7060e)) (q (w 0x23944f68ab30289 0x24418386991032 0x1de18980770fee 0x18d40fe8d6f0505) (w 0xa0a048c3a904f6 0x9ec31a81fd15c6 0xd1c57641458752 0x6a60e789e68307)))))))) (q (q (q (q (q (q (q (w 0x39b20d9c1b704c5 0xbfc17e832104f2 0x9862138b7a84bb 0x33b446186d10b56) (w 0x278c33580cd0926 0x98e165850b025a 0x2dea13cc86b0df5 0x26ac24d801d0b56)) (q (w 0x15bc659427b91aa 0x2fe42f142838d2a 0x21a44c0833a8643 0x5660ac833b8496) (w 0xa441ad851313c1 0xdc1cd88b68707 0x21b42bf84210882 0x1c14092855117d2))) (q (q (w 0x10e431740378326 0x20fc00688328737 0x1f5400687d2878f 0x20e4006882c88c3) (w 0x89c0b9835e89bb 0x2184738857d07ea 0x262c12c86a90aae 0x358c30b41738a16)) (q (w 0xcc2113c42308d2 0x144c3e941e783ce 0x149441c43318a16 0x11a63e6883486bf) (w 0xf820a9c153106d 0xf866a68963084e 0x106a26fc33f10dd 0x1334051448d891a)))) (q (q (q (w 0xfa61f4841a8a4b 0x1cca238c4710b31 0x1c3fb45df86a6 0x18ec33f8de0800f) (w 0x1344352464f971e 0x18f41fe85e88ca7 0x178618585e08caf 0x1bee02b8d291045)) (q (w 0x248a395c26b0c5d 0x25ac49345478a8e 0x132425047cd8a42 0xd3c54747e58906) (w 0x21ae1a78b709007 0x21b650889691049 0x259407b81f3158d 0x22ac61c486f991a))) (q (q (w 0x2cac18048978d32 0x191c60548ab85fa 0x230e1a78b3c916f 0x5563e7874902a9) (w 0x27f2190c3210fed 0x201228eca050a3a 0x121429448c580ee 0x14a65308824890b)) (q (w 0x225e4628889112d 0x339246bc3991185 0x14ec3ea48e5867a 0x134444b88188a77) (w 0x208a44bc7b91872 0x1f52483c80518ae 0x11c2491c80906aa 0x15c4044471836a))))) (q (q (q (q (w 0x133440d492f900e 0xc024b4cc3912c7 0xe6431885e903e6 0x3ee07d872307e6) (w 0x25a461c83fb112d 0x5a435480fa87f7 0x1fdc3008a130616 0x20644028897020a)) (q (w 0x5a6124882281f7 0x205c4b483fb01f6 0x3ec269881a81f7 0x3ee3fb8cfb1872) (w 0x1fda1fdc3f31495 0x127402d45e18bc2 0xcd466f8b52893b 0x206424e8907104a))) (q (q (w 0x225c07d88170992 0x30e403b85e10c02 0x1fdc2a78896866b 0x18fc47d449d81f6) (w 0x167c5ed899d18a2 0x1804509830b093a 0xcd407d87f700ae 0x20941cc8a788a9f)) (q (w 0x336c2948c208bc3 0x153c41188970a16 0x1782294c0fb066a 0x167c5ed8b8f0c62) (w 0x3ec2a78823093a 0xc2c436449d8a52 0x208c28587f7093a 0x201407d83350a9e)))) (q (q (q (w 0x132440c40fb80ee 0x2c1c11f8e1a866b 0xcd440b423f939a 0x1dc6f88804866b) (w 0x46c16e83b7066a 0x1a6a1dbc0fb112e 0xcfc711449d81fa 0x153e2b7896e8a53)) (q (w 0x12321dbc3b71871 0xedc41142d985b2 0x225c4cd8804876f 0x205a1dbc3b701f6) (w 0x2b5a1dbc3b716b2 0x1dc1db448d830a 0x33121dbc81912d2 0x1acc36545e1872e))) (q (q (w 0xaec39645e986b2 0xaee165873d151e 0x209444b8c3b01f5 0x3ec707864e8c03) (w 0x3ee44b83b70c02 0x205a185c30b0fed 0x6c42a143b78492 0x106420a858f0b2e)) (q (w 0x18061cc8cc48a87 0x208a2ecc38f0bb1 0x285a327c05713fe 0x14d4238469b8d22) (w 0x1ace2b2841a88e3 0x282a1b9c3730fed 0xc1c3fb486d860e 0x2e00586da860f)))))) (q (q (q (q (q (w 0x128236dc9890835 0x184c3ac4897965e 0x31c67787031b42 0x1b4433586ab016e) (w 0xd6c67686cd151e 0x144c60240c78596 0x1b3422089f08d57 0x1d62220c35b018e)) (q (w 0x2b242aa876100aa 0x64c5988ae915a6 0x198c35389a680ab 0x3dc44647618de2) (w 0x27dc382805491f7 0x1560c980fd024a 0x241e3ff81791119 0x389436485a90005))) (q (q (w 0x130c17f400388f2 0x334400d80030cda 0x450786fb0212 0x3fc01b40038a16) (w 0x2aac3fb40378802 0xce619c85968213 0x5ce28581731261 0x2b52128c55704a1)) (q (w 0x1a545a28bdd16e6 0xde2a880368987 0x1eca3d3c7a70fed 0x3b43fb47b3872e) (w 0x2476237891c81db 0x25a630d8b2f0e5d 0x25b63218c7b0de5 0x278a070c0e10fed)))) (q (q (q (w 0x15bc25249af869e 0xb5c3fb44a58832 0x135407383e685af 0x272602b8816936b) (w 0x1b3a182c3050fed 0x26841e18b91049e 0x114c3f543c38696 0x7760ee87f68d9f)) (q (w 0x1fda186c30d0fed 0xbbc3fb487390e6 0xbce17987f685df 0x1fda178c2f10fed) (w 0xdc43fb436586ca 0xbd617a87f686e3 0x1fda17bc2f70fed 0x35c3fb40eb81d6))) (q (q (w 0x39607287f681af 0x1fda077c0ef0fed 0xc243fb43038606 0x7860f087f68613) (w 0x1fda1c5c2dd0715 0xdac3fb42d585aa 0xdb61b687f686d7 0x1fda0f1c1e30fed)) (q (w 0x7ac3fb41e983d2 0xc5e16e831683d7 0x7b218cc2dd0631 0xe043fb41ed85ba) (w 0x24ae49587f68703 0x1fda47cc8f90fed 0x28f43fb49a1943a 0x278652987f693b7))))) (q (q (q (q (w 0x1fda4a5c94b0fed 0x27f43fb49e394ba 0x27c652687f693cf 0x29ca4feca510fed) (w 0x29143fb49ff85ba 0xbe617c87f6940b 0x1fda504caeb0fed 0x23a43fb4a119692)) (q (w 0x284e50c87f691d3 0x1fda50bcbd10fed 0x9fc3fb4a0b9416 0x28665fc87f684ff) (w 0x1fda478c8f10fed 0x31d43fb48af915e 0x28a65cb87f6943b 0x1fda51ecd0d0fed))) (q (q (w 0x32643fb4a45992a 0x23ce47987f69497 0x1fda526cc970fed 0x1143fb4a519a4e) (w 0x294e6c687f6808b 0x1fda52ec2dd1b75 0x4343fb40cf819e 0x76e16e81da821b)) (q (w 0x1fda0f8c2dd03e1 0x31cc3fb45a58b4a 0x169e2d387f694c3 0x1fda467c8cf0fed) (w 0x2f0c3fb437d86fa 0x154e2a987f694c7 0x1fda539c2dd1ac9 0xb743fc44e189c2)))) (q (q (q (w 0xae16e802a8ff3 0x1fda3cdc79b0fed 0xb7448b47e98fd2 0x2aae71f87f6922f) (w 0x1fda4ebc9d70fed 0x239c3fb49ed93da 0x2a7616e8a9c91cf 0x1fda315c62b0fed)) (q (w 0xb740784ab3978e 0xb7636287f681e3 0x1fda1bfc37f0fed 0x2d8c3fb4225844a) (w 0x2b1e68887f68d8b 0x1fda074c0e90fed 0x2a0c3fb437586ea 0x79e0f387f69507))) (q (q (w 0x1fda154c2a90fed 0x175c3fb499d933a 0x147628e87f68baf 0x356a3fbc86d0fed) (w 0x20b2436c3df1242 0x1292490c82f01f6 0x2c8441d4ac9899e 0x4060808e5e95c7)) (q (w 0x1cc2575c86907a5 0x2bb638483a1074e 0x2ac60668ab105cd 0x1712583c38d1851) (w 0x10b630e8667085a 0x15ea063c513018d 0x144c063854d0882 0x248402b8838818f))))))) (q (q (q (q (q (q (w 0xb541b582f48883 0x2cae279814a9643 0x225e2638483112d 0x226a596c9fd0b81) (w 0x134007489b89aa 0x120c6d78a6d014a 0x131c2fe856b0d2a 0x177e1a185de814b)) (q (w 0x2b725a4c6a91ba5 0x1fba5a9c2fb0ce2 0x15bc3784b598372 0x10125b1c6950d76) (w 0x2dee5f38daf18aa 0x2da25c0c0571045 0xbca2e9c3f30ba6 0x15ac33d4b698cfa))) (q (q (w 0x26ac55c827a8cf7 0x68e0d18b5c84f7 0x11f417d84f515d9 0x7e45a944f58ce6) (w 0xe3454285da9573 0x11843ee4a859572 0x2d4e182851c88c3 0x2d760fb810b05fd)) (q (w 0x15ac3f5842f17e5 0x28cc6ba85988fd7 0xd3429d883c970f 0x2da42eb453b869e) (w 0xb241794b8f861a 0x2eb626c8bb6972f 0x32c44a885d90ab1 0x1dc41d4559819a)))) (q (q (q (w 0x274412f865e8bb3 0x25864b08b0884bf 0x26bc1a7848719c9 0x38417844878a16) (w 0xb5446949d18702 0x9f4140895691a7 0x2f0e16b82f0977b 0x211a5e3c0e1027d)) (q (w 0x2f461a7878f0a62 0x171259dc6791675 0x2a5c4a54b899712 0x2f6e2ab8ae6952f) (w 0x368c5ee8641121d 0x6145484be38d1a 0x238428a8e4c97d3 0x2b14543841a97df))) (q (q (w 0x2542543c5fb0c76 0xeac53c424f849e 0x3dc1cb888c97e7 0x1a6c476840897eb) (w 0xefa34dc691099a 0x167430248ed97ae 0x167634084bb0b1e 0x104e2ad85630825)) (q (w 0x1a6a13bc19904ed 0x223220cc0fb0832 0x156201cc9570072 0xd3c4d782cb19da) (w 0x18161ec8c168ab3 0x152e2a5855504ed 0xbd234dc1af1409 0x334436499f933e))))) (q (q (q (q (w 0x26be12c8bb090db 0x4ac432854d0005 0x35ca001cb810df6 0x2a645ee85a1131a) (w 0x2c443f6810d0c76 0x1e7a432c56b0d2a 0x240a281c5030336 0x61c12e49038a66)) (q (w 0x3f446a8ad705c6 0x614090425d8596 0x14bc24681189763 0x2fde48b84bc97af) (w 0x1f725ebc0af17ad 0x2f605e8a2300c6 0x3f41e48df31762 0x128c34084830dba))) (q (q (w 0x230408c81b717ae 0x2f40904a238a5e 0x23040c281b701fa 0x288c26384d30a5e) (w 0x15b46418594817b 0xdbc6e28859071a 0x134c263852f1076 0x206205ec0bd1446)) (q (w 0x131c05e812180c6 0xf2422e40bd9446 0x37cc26987870232 0x113c5fb41198a5e) (w 0x131c0d9858f0946 0x1ef42b48daf0906 0x2f408c87c500c6 0x1f9a05ec52f1182)))) (q (q (q (w 0x16ec1db4119861e 0xede3dc80bd06df 0x97222ec0fb103d 0x97606283b50d86) (w 0x2f61db80bd102e 0x1a0435b8b2f0055 0x186c46e8ba10cfe 0x20646ba89c900b6)) (q (w 0x214047402b817a 0x16e188860d1be6 0x21a45b9878d1801 0x16c60a877500fe) (w 0x2f46ba83790056 0x1acc503402b8bb2 0x63c3ee87ab1a8e 0x20bc05e89c1030e))) (q (q (w 0x16e01585bb0f8a 0x35043318b950da9 0x3c448b84310c42 0x29b41bd82b30836) (w 0x131c5bd87750146 0x35d402d8daf0906 0x1dc01585bb017a 0x198c1a4860e8057)) (q (w 0x11bc2cc83cb1a82 0x16e29986210dc2 0x2a3c6d981db0f75 0x18846a386e1067a) (w 0x30ec419407f8a66 0x23e20d87bb07ee 0x1fc047825d0f71 0x1fe1b7802b017a)))))) (q (q (q (q (w 0x23e263889f0db5 0x1c4331828f03e1 0x16c56c8b790496 0xf241e580f112e6) (w 0xba4492836906f6 0x2dec0478a6d0146 0x10146d78483098e 0x18c1bc86f91032)) (q (w 0xac34c807f0a5e 0x16e541802b817a 0x25cc269809d1031 0x2f9c5bd862111ba) (w 0x14bc47886811b16 0x167203fc8170056 0x1a0433b856912d6 0x362c47886e112de))) (q (q (w 0x1864047c0a30056 0x1b4c26b84ba813b 0xc0c1e68b9d0cee 0x122c6c582f105ea) (w 0x2b5c3dc40bd85ae 0xac05e81db815e 0x106c519818508d6 0x28c0478533013a)) (q (w 0xc0c5ce40bd80b6 0xffc3da82f105ea 0x2f4079800f18ce 0x1fc247802b1b16) (w 0x14cc04e841b0a6e 0x2f602d80a3011e 0xbda079c3cd0551 0x1fa20f8c30303c2)))) (q (w 0x13840f089db1132 0x198c30d860f0606 0x257c1fe80f30cca 0x2f4004800b097a) (w 0x27420d846b1466 0xac4f6805b1b16 0x23e04785330146 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,2454411749613514542703488041975812),(3,8412152194057900466201),(5,10201784453),(6,123703179010133),(15,7674638256168252850309),(21,139103321989173),(22,8560320698774942154901),(26,5838544903),(27,68725987008537),(28,4161183751),(31,999917878961578119),(34,8265100717856723771444),(35,302088200883787143912926838834),(36,15436669071),(38,9076798002144061571207),(40,85771571437601),(42,68725986992153),(43,16979255381),(45,139103321989273),(46,382828509992763397),(49,139102516093015),(59,2040001),(61,8117504253867792375965),(62,69827377405997),(63,139103321989204),(64,851235858467405865),(65,572010484829003801),(66,1040471),(68,1148557008435798206),(69,16040190086),(70,222105711403052),(71,1139534415280136385),(72,572014334193319983),(75,8301827550826086908040),(80,772468305686171296656278002680647115962157774386489507844),(81,1139534415481471191),(82,1148557008301646037),(83,69823915677937673894011027),(84,1148554809278431447),(85,127008962699471),(95,25388475337674377253666820),(99,4612122915423555747869),(103,9408839382824771723316),(104,25388475337673277540712452),(105,68725181653069),(107,84122639949876),(109,1139541561568633005),(110,1148554809748234455),(112,86321931657268),(114,84122639835188),(116,65289853400911828973822004),(117,86321663090740),(118,117108525670452),(119,117107988668468),(120,702645114753835061),(122,1135012671898640540),(124,255033179362054345897000755204),(125,2040039),(128,22541666254855),(129,14456672959355533238530143528209760260),(132,846777896961876020),(134,9408979010356273111092),(140,106115288473640),(144,139102583955577),(147,27808430148951556166459412),(149,3209967671400791711748),(150,563017030140862524),(160,140204578554060),(161,4501284810151336230941),(162,69825900986415),(163,68725852823612),(164,1013431976446238880),(166,122608030015634),(168,9335097462319832858797),(169,1139536064412590180),(170,557140121031331022552951160860),(171,68726725247027),(172,5172492350612421461391375919718549),(173,9335016377178527531072),(179,9150598488138068787264),(180,14362312789),(183,468401852191678500),(185,69827377766485),(189,391851654716334102),(190,9408974452874400833575),(192,19345063877848428137775132),(193,68725651234869),(197,69823350833181),(207,9076811516241478590662),(208,292768063391244305),(209,563003284902879249),(211,292756517445337105),(212,4612140911129562128406),(217,8302034751048126046365),(237,10201767968),(238,95119098552372),(240,92919806599220),(241,125905424130100),(243,7121289984299857125428),(244,125905692565556),(245,125905155432500),(246,774711505958502453),(248,7121289982100498325556),(253,140195182403647),(256,10847144909993683369990),(259,127008962617540),(261,126455515504777),(264,1035875746608128025),(265,17046085657),(266,9076798001593969074199),(268,36573806527539157284364295),(271,17046675550),(274,65289115463598735545638964),(275,4021840612566875078672),(276,9408852905719624155286),(277,1013431975707672733),(287,15091224628078475214873),(289,37479061866046405432672284),(292,16980295765),(295,32988906004525),(296,8523620417),(297,6509764628),(303,77078356160950272977076413),(304,490947339595644932),(305,563003285440004149),(308,103916332499085),(310,138554371768461),(314,309514329667076999896604573728),(315,2535558723118049099898235306737729),(316,631423777755140872551546732710),(317,4612100396325907300372),(319,869298093518225460),(321,1148538315999994006),(322,77078282337941882249027756),(324,12396648917279309037584),(328,562979093835128857),(330,139650796069038),(331,1769950391912742956),(338,47830702170132),(341,2361444477154332344336),(344,7121289991448763277457),(346,12483698833),(349,37781145733483925388730393),(351,29319956412394514099322924),(362,12550823988),(363,12013690932),(364,9076816011044274528403),(365,12886466733),(366,1013430326977044532),(373,103914653884478),(374,52231030382612),(375,846777896962129972),(376,846777896961998900),(377,828760198978109492),(378,846774597487591476),(379,846777896022474804),(380,8117535783463230349364),(385,106115288604724),(386,106115288473652),(387,136902151184436),(388,101716168220724),(389,136901614182452),(390,136901614051380),(393,16711688345),(395,864792844556238901),(396,1116998273120665653),(397,2140020493476518051844),(400,534855084593248318369779728436),(401,1148524019194241177),(402,14499582239782253985830),(405,495453140528439343),(408,954848891298914397),(410,136903760986196),(411,76776087812551869449257115),(412,9408852906269581377696),(413,77076142290419659933319322),(427,1819487788119474205),(431,1139537163924217958),(432,11327797442410331555254121133047154339623584546822),(433,37478951172067865758367772),(434,106115557187636),(435,106115557081245),(437,103916399468596),(438,139100906020916),(440,106115557072948),(441,106115556941876),(442,1139516820946157620),(444,139102986444973),(446,6789185535630768283700),(447,71939794170730649237487668),(448,139100905775156),(449,563003283292266521),(450,126452360355865),(451,1139536612960993444),(453,9298010295745312423989),(456,68723839295520),(457,572025876515348512),(461,1135037413527888044),(477,869295894897680544),(481,562985691106353184),(483,9371959417022582866041),(494,105015239254048),(496,802221719300356454291347898377),(499,8302007727800557142149),(500,1031444175261311109),(506,563017030140936269),(508,94295447471456457111362058396106658583130149969248260),(509,9408911461309530554439),(512,51682885181459),(515,1148544913942167758),(517,136904298405940),(518,105562780213273),(519,563016479982411861),(520,12839492374438441771036),(521,224308895670348),(523,123160269340877),(524,136904298946775),(527,454899300049502253),(528,53332622811168),(530,68727664648261),(532,9408852906269715611783),(534,1044961021390094500),(539,14228693133),(541,4686036001857030864941),(544,9335088446873300566118),(550,106113677860960),(553,1148536666665394383),(554,8523427206229543993549),(556,8265105201110352314453),(558,2039910),(559,8523395679382884892825),(560,9150598488138068492316),(564,1139533865389334624),(566,123709689569425),(568,1013428677172764817),(573,4686036000755103023157),(575,1139537714687484116),(578,986407079945412756),(579,70126146709437536547643445),(582,10804731924),(590,436884901539848217),(591,9298113844446847803421),(594,9408947489558740271319),(595,1148557006153785396),(598,571992890830880815),(599,314474552673922236670552981580),(603,436900846605959197),(604,563003286043729945),(606,999917878962077846),(608,9076770979995400216723),(609,1148557007966101717),(619,1062963875161890992),(621,5030592243528567713122289458528404),(622,8486515701484524347494),(623,382841706414252057),(626,563003285440184340),(628,441403896880578610),(629,563009332753956893),(630,1013398437112283152),(632,25692736087560076143017988),(634,257522661627158863928350785540),(636,631424382254966689310895898792),(637,468430990793318422),(641,756683904181805076),(642,9408852904067873054825),(643,76473265998790206305050800),(647,74357129228999522687541286),(648,22541666271249),(650,37782363340203724858834988),(651,10201260055),(653,32946770778245046251143196),(654,9408708773485762191412),(655,9335083944373252530345),(658,1139547610023682263),(660,2068966730215651793863039443591174),(669,66801047699485813583093813),(671,40878466961410820707698436323297886343),(673,623989790068512244248981659801),(675,53332421566486),(676,572010485097168925),(677,309516445693121229664322945089),(679,9408979018604690989262),(681,76472970819325192528101428),(684,309515236545918162653126500392),(686,1824013929413140486),(687,1121518367771648213),(688,71939609662750368669941926),(691,572017632728326185),(697,1148557009174118615),(698,1144037465621504206),(705,1013430876934693071),(706,74357239909522245437104278),(709,8302025744948584440012),(712,8302025743848334164063),(722,1148524019194265652),(723,9335043399330275950644),(726,17047216301),(730,47830903496712),(732,999917878961823879),(733,1139534415212847257),(740,139103590424753),(741,238716071434231814),(744,9408848398821059182736),(745,67103352950386711415283774),(746,495453140528439366),(747,1121531561642238004),(749,495453140528185385),(750,1013431426489131212),(751,1842040971433844782),(752,68723839246368),(753,972895731307806868),(756,563017027187785773),(758,572010483352510493),(766,1148541614467752086),(768,572025876515299360),(770,127008961830981),(787,8302025743298578620569),(788,8302025743849005654176),(789,8449626711987856973876),(790,69825297104947),(795,4686036000755103023164),(802,65289927187891973176590468),(804,8781663611061588770958),(805,35738289086493),(807,47834460299284),(808,9298113844444699992089),(809,1121523864993988761),(811,1044962121573064870),(812,1130522268155822230),(813,1139547610292166869),(816,8781695140107338227888),(829,9408852906269715587232),(839,544992184458616854),(845,76471679362586400554909748),(849,9187586560124268249257),(853,68725987008541),(855,1148541614534811808),(863,9335160511064878801074),(864,46733271146525),(866,1130504672546816052),(871,77077323008161510090875033),(877,8302016736649616670880),(879,9335178530960543686844),(882,1148557008771539137),(883,9408884439714182652111),(891,140203706269886),(893,53332153114644),(894,213856219611140),(895,8523137049),(896,216055242866692),(897,218254266122244),(898,17593863946245),(899,213858904293420),(900,222652312633348),(901,224851335888900),(902,69826370846742),(904,14610384306913283522592),(905,47832312815641),(906,6308945939),(907,85767611654165),(908,88515048603696),(909,1148541614803247264),(910,3219749),(911,83569393803297),(912,1148557009711014109),(913,69827176546369),(915,572025876515127325),(916,216057927548972),(917,1135037413527748797),(918,217707194990636),(919,129757876101316),(920,222105241501740),(921,224854020571180),(922,1148557009710751933),(923,9076811514592278274198),(924,119686054439279543999332385),(925,140203236565127),(926,562979093835259945),(927,139102919524565),(929,572010484694515741),(930,3252549),(931,8523595798),(932,1013398437112578076),(934,463926289976598566),(935,3252551),(936,3318087),(937,139103724937380),(938,37480242601799905253564444),(939,468412297619251205),(940,217709342736460),(941,224307217989731),(942,626472924070994128540360417464),(943,9261238420729274294334),(944,631423777755100332456842076252),(945,4685941425713019625513),(946,3318097),(947,4021840617514677665836),(948,3689691127350883926025),(949,1783494178157273166),(951,2028401911310838193864330094723078),(952,35737282281494),(953,631421359682109179315149471888),(955,5839003701),(957,3984965149812410720297),(959,549710667369640007405794762793),(962,33551454981403057256972292),(964,1819515279198765102),(965,1819489987679658030),(966,140202833862860),(967,1134992872366907445),(968,125352446599209),(969,18135842856281024290144260),(972,572024227247915055),(973,8560320691626237272116),(974,27203819665191654117556273),(979,1013428127953821748),(985,8389140505),(986,999917878962077875),(997,7896071221203576725568),(998,571996308381632786205402349716),(1009,562985691106394148),(1010,1121517267924459716),(1013,77077323008161509956657305),(1014,1148557009174143191),(1015,1148524018590228532),(1016,9298280511169976664088),(1017,1787975784867209222),(1018,50583239294995),(1019,1148554807130456116),(1020,9372085527150213128245),(1021,50583239565331),(1022,74357424422003927749927046),(1023,53332488618047),(1024,126457864577158),(1025,68723839246356),(1061,563000536660934676),(1070,12684107808),(1071,4362567709),(1072,69827377741886),(1073,8523849822),(1074,77078356079878331449212980),(1075,563009333223923780),(1076,140200686117036),(1077,68725986828341),(1078,55531041890309),(1079,574474001885821943895133003829),(1080,46733271146521),(1081,869292595154722868),(1082,9408979014206107541697),(1083,1783478785128742988),(1084,382835107532316694),(1085,8523849825),(1086,38385534833790349327089670),(1087,47830903496724),(1088,140203706269907),(1089,18135842856281025699545094),(1090,8254898198),(1091,1148541614467260563),(1092,6510272577),(1093,9335174023513430990996),(1094,4161183766),(1095,5838979125),(1096,140204713017564),(1097,4362412049),(1098,9408839395470833500310),(1099,69219305198682468769243342),(1100,126456656355462),(1101,8301994201055535243412),(1102,563017027993190445),(1103,1013430327111753888),(1104,10134478901),(1105,16912474209),(1106,119305065365528),(1107,110016271425549869557055508),(1108,119307280253024),(1109,279247368904425476),(1110,140204712886460),(1111,8302025742199402209332),(1112,14966317181),(1113,51682885386247),(1114,79171347095577),(1115,1148544913673674942),(1116,572025876515258397),(1117,123709622001748),(1118,119307280056404),(1119,119307280056406),(1121,562985691710398505),(1122,2039872),(1123,69827176415297),(1124,126451958227045),(1125,126459139006569),(1126,534854480019500388186961190964),(1127,1112492474402766900),(1128,1116994422614433833),(1129,58337607600938321272111156),(1130,3557064724),(1131,572025876515299369),(1132,117108257234996),(1133,84122639433780),(1134,139103590645948),(1135,12885696599),(1136,3320765255823988736044),(1137,136903694934200),(1138,851249055560015940),(1139,959370087072161844),(1140,117107988676660),(1141,6789163011583102156828),(1142,35738289020960),(1143,123709689569484),(1144,1139548159443738676),(1145,990910129816936500),(1146,8523235353),(1147,5838979122),(1148,1139548159443443764),(1149,10133946421),(1150,29140413980717),(1151,9335025395928627650713),(1152,105015844151461),(1153,139103322087612),(1154,139101979771037),(1155,3579096242847157231649),(1156,576945347090409416261014593684),(1157,140204444549304),(1158,9297843613625530097688),(1159,139103053717710),(1160,67625804152854),(1161,8560158546095726952584),(1162,725165861937872960),(1163,5756068781163868618805),(1164,9408974489714014150812),(1165,1139534415481462938),(1166,1139534415682797773),(1167,139103053660317),(1168,116556286443604),(1169,7896071240446439505981),(1170,1013430876934512785),(1171,8043753310768959438996),(1172,562985690569449504),(1173,7969862720892540354612),(1174,9334921797191997825177),(1175,1139528367697559616),(1176,69827377725500),(1177,9187433413538822389784),(1178,69823350849574),(1179,65288783381671362859958405),(1180,53332488675393),(1181,117106310848599),(1182,47832111587335),(1183,69823350833184),(1184,9187586561773334364313),(1185,1148557009711120606),(1186,1071984268556165296),(1187,69825498677277),(1188,9371513496330056687701),(1189,139100905914420),(1190,69827377741889),(1191,2068937015120757474300021983723524),(1192,4026966052),(1193,3689754181594427990020),(1194,563007134804353069),(1195,4161183782),(1196,139102986289309),(1197,463926291520200745),(1198,4095636594410358423596),(1200,76473745600614874080878657),(1201,136903762042976),(1202,69823350874150),(1203,1139528367697231896),(1204,9335092958719668560078),(1205,8523409190731657134287),(1206,9408965512754483560623),(1207,139104127500494),(1208,123709488275616),(1209,76472970819351584565772492),(1210,130857454665901),(1211,136904768676053),(1212,563017029335293981),(1213,9408974512256620175567),(1214,136904768757975),(1215,5839003698),(1216,140204578291884),(1217,972894631594008597),(1218,10133946406),(1219,123709890928846),(1220,1013428677710028960),(1221,69827377856604),(1222,9076816018191838306482),(1223,50583239548948),(1224,414377898519330836),(1225,9298230997419579277484),(1226,69825498677280),(1227,138001393885276),(1228,572013781887393833),(1229,4612122914324849532953),(1230,127008962355252),(1231,56826081301418733940015156),(1232,869295894763405364),(1233,46732801245209),(1234,125350030385157),(1235,130300517498972),(1236,495453140528119846),(1237,563009333223923732),(1238,3837386693622905561120),(1239,468429891147636781),(1240,68725651431484),(1241,563000536661000252),(1242,1013427027905290373),(1243,1139538264443338916),(1244,1071986469257322701),(1245,85772108210197),(1246,12818227222),(1247,563017030409134125),(1249,53332018634777),(1250,46733606690845),(1251,56629009915929),(1253,122602056810528),(1254,22542136057863),(1255,56630687834153),(1256,9334881261495541506100),(1257,3557081110),(1258,35738288988177),(1259,1121523864993734708),(1260,8560320698775009263749),(1261,846777894210412596),(1262,29139205824517),(1263,9076770979996205047831),(1264,968391031027605556),(1265,8449437545956878884916),(1266,215419098215602639894023913476),(1267,7121298997546895679540),(1268,1135023664799326258),(1269,4362510374),(1270,1121520016703365172),(1271,7084252354570109820981),(1272,1022420481855488052),(1273,5152266893807543788071336395907125),(1274,130857454641328),(1275,563003285440143392),(1276,1121523864994226360),(1277,13825794191),(1278,1022418281489924148),(1279,1135011021691519029),(1280,232759024621407228233905127428),(1281,136905708314808),(1282,9334921797190924009524),(1283,1139534415682314385),(1284,564567156693471044645457993780),(1285,1148524020200898612),(1286,562996688168656916),(1287,563003285574426692),(1288,1026939476591665204),(1289,77076142303933756410593332),(1290,572010483352567837),(1291,9408979023550479794228),(1292,7268863942936511954996),(1293,83572547723273),(1294,968358592548855860),(1295,623989487689483388551901184148),(1296,1135030266232430748),(1298,38387490413869084560539692),(1299,12684107805),(1300,136903627317300),(1301,7969822193993922060423),(1302,8523849815),(1303,8449622214436684669076),(1304,2089244185641184003072185484877828),(1305,1013428677844263072),(1306,8302021240249377882269),(1307,7969822190145161576581),(1308,1013430876934185105),(1309,9076843046387410395302),(1310,9335065929424986906676),(1311,126451958226985),(1312,139105000005820),(1313,9076843046387410083975),(1314,1121531562716307508),(1315,140204511649887),(1316,7121298993149788815517),(1317,1148557008569606196),(1318,1139536614906896436),(1319,140204511650014),(1320,9187523500929902125108),(1321,65289927187891973176582196),(1322,9335065929974206136480),(1323,8707800057628622971040),(1324,1040457422433992870),(1325,123315045737117300424278060),(1326,864795044049289269),(1327,136904567349461),(1328,1139516819939524660),(1329,74659729681894428019818548),(1330,66497856797758229383905413),(1331,544992186539229222),(1332,1148553160883183793),(1333,954848893111279751),(1335,8523620377),(1336,563003285104205849),(1337,7084410015748688412725),(1338,127557309030589),(1339,7969952822022145908869),(1340,69827377872958),(1341,1148553159809417388),(1342,9298194926832661831741),(1343,138548934615101),(1344,869283249036984348),(1346,9408839333890665005097),(1347,1148544913942257870),(1348,5132006768635977921441615959269429),(1349,8523538485),(1350,77078282130749906077515828),(1351,4026966036),(1352,69823350931488),(1353,117108257235078),(1354,69823350874141),(1355,76473265998777562860855348),(1356,9408979023552426016954),(1357,1013430876934242449),(1358,4624924244112600370573806167687221),(1359,77077323026178108227592345),(1360,1148541614803321039),(1361,8389140509),(1362,4161159193),(1363,9408708773486836031641),(1364,8302025744948584366240),(1365,7121289979352054923316),(1366,4612172464368527310884),(1367,3136320334185749331972),(1368,46733271146501),(1369,1044961022799355956),(1370,1148555360443310255),(1371,1946361864),(1372,468430990793490473),(1373,69823350833177),(1374,60480052568105),(1375,53332488708128),(1376,8523595801),(1377,140204444524760),(1378,140203236532443),(1379,950360687451996212),(1380,77078097834468499038855321),(1381,77077323021672859131453593),(1382,4160954387),(1383,106115557081140),(1384,1148557008100319422),(1385,53332421550112),(1386,1148540514956067020),(1389,1837521980657090636),(1390,468430992672604201),(1391,8523726945),(1392,1139532216055480524),(1393,1144050659156230229),(1394,136904567357655),(1395,8523595835),(1396,563003285440167968),(1397,9408708775685859410080),(1398,283750966988161028),(1399,68725651234845),(1400,9408965508355497582782),(1401,3763527633344072458260),(1402,9408979005958091751510),(1403,68725651152941),(1404,563007134804648013),(1405,68725651284027),(1406,47833118318617),(1407,2080855),(1408,990910129817288852),(1409,572024229395554336),(1410,9408974506756511072358),(1411,12818227225),(1412,1139547610292060348),(1413,30528771529027799841030148),(1414,3355754521),(1415,121332028120386467543837097988),(1416,1148557009711014095),(1417,12818202662),(1418,1148545463832150192),(1419,486445941273698372),(1420,56631627259945),(1421,136904567431383),(1422,4021840609816753848364),(1423,418872699906048006),(1424,842263300809064500),(1425,140203236507838),(1426,108312969494662),(1427,468396903785209861),(1428,1148555359436914878),(1429,121508518396059),(1430,70126147029240944149037108),(1431,1031444175731146949),(1432,563003286044188704),(1433,69827377766462),(1434,139653010940109),(1435,1819489987478298665),(1436,5030646715912979893412611723821206),(1437,1148548762098712766),(1438,292768064666509353),(1439,1148553159809441964),(1440,56631627472937),(1441,30829932870091758138105860),(1442,140204712845519),(1443,8412688192243149996164),(1444,38388006922695450907066412),(1445,139103590383803),(1446,56629009915926),(1447,571992889958408224),(1448,1787975784061992985),(1449,9408708760291152896052),(1450,4362387481),(1451,1121517267924459668),(1452,1148524018120400948),(1453,70126220825214540153864254),(1454,3355779079),(1455,563003286043754525),(1456,12953534641),(1457,140203706245335),(1458,137997098778716),(1459,69825900912665),(1460,1112490274037334068),(1461,8523395679932774531204),(1462,74357239927539943622254739),(1463,66498484090639526938181777),(1464,6510092348),(1465,140204712829133),(1466,8523368657784918974599),(1467,4362510361),(1469,1139534415213011132),(1470,8302034752697057943709),(1471,68726255427661),(1472,8322211925),(1473,56629211316271),(1474,1148539965200146604),(1475,9335065929974877388960),(1476,70126147029229946415054908),(1477,8523368657784918950023),(1478,454914145603756037),(1479,9187451416397091078196),(1480,563017030878896181),(1481,131407076188294),(1483,828752501322186803),(1484,436900846606229533),(1485,8523395679932775022742),(1487,864776896872185889),(1488,139105000005852),(1489,9371972933319761895556),(1490,140203236270257),(1491,123709689569486),(1492,1044961021390258340),(1493,1044961021591658672),(1494,1121522216397635737),(1495,139644487000149),(1497,609136020532996765652402487430),(1498,9187514495383337353363),(1499,136904567357624),(1500,9408708775686396280992),(1501,69822545518633),(1502,7449518127),(1503,123710025162956),(1504,7969822190145161560199),(1505,846777894948724788),(1506,103912372674652),(1507,65288783381671362859958324),(1508,707149264137109638),(1509,129757876101284),(1510,495453140527947798),(1511,9076770979996407218326),(1512,76170481055921719178928181),(1513,8781713125361339580448),(1514,140204444524728),(1516,19647332239749381525544982),(1517,8523620411),(1518,1148557009710989532),(1519,1148557009912316124),(1520,136904298537113),(1521,1148557009912316117),(1522,9187527981989809660036),(1524,88519209394236),(1525,563000535318634528),(1526,81917106159640),(1527,309510702373046261654355296300),(1528,990910679573217413),(1529,8523849838),(1530,10133970997),(1533,436900846203306001),(1534,1144000075715584033),(1535,7268485594932174037033),(1536,140202632265903),(1537,1008885487811174433),(1540,69826370846771),(1542,140202833731774),(1543,71335183677961896652873934),(1544,1139540462862344349),(1545,136904567095422),(1548,130304812507261),(1550,9076770979996205965462),(1552,436900847075991577),(1553,702645111263600673),(1554,628947897160002727845331353750),(1556,4161183769),(1558,972894631594926228),(1559,9408879927867479834831),(1561,1121523865665151129),(1562,67076786634805),(1563,19647295310230786880356356),(1565,8523259929),(1569,8191327264457945718919),(1570,6510092336),(1572,136904768684247),(1574,9076770979996205637767),(1578,139104127328388),(1579,572025878663061569),(1580,1022438075987951764),(1581,1139528917520195737),(1582,68723033743380),(1584,140202632142911),(1587,1130525566757953671),(1588,292768064666312729),(1589,17046675543),(1590,69823350931481),(1595,9408852908468806017232),(1596,70124818809619494066225312),(1598,8302007728900203028615),(1599,7969714099905477402633),(1600,69823350931504),(1604,8302034751047790502041),(1606,69823350874134),(1607,9076798003793396162695),(1608,140204712960188),(1609,9187469458837173674137),(1616,1117020816129425449),(1617,436884902144081949),(1618,1148545462288638128),(1620,609136020754362200886062203014),(1621,1121515609998917656),(1623,97315302416444),(1624,53330676531260),(1627,140204712960220),(1632,1139548160517439581),(1633,1035953266741813289),(1634,562985691710398496),(1636,51682885287958),(1642,71939646596776409689276550),(1643,2535603286540910613948541442342918),(1650,563003285440069692),(1654,563000534513369133),(1655,47834259144711),(1656,6510272597),(1657,563003286044188737),(1658,563003285574426689),(1659,1765472083670319150),(1664,68723839320093),(1665,122601385639958),(1667,2250741493063529701382),(1668,1139548160047816861),(1669,140204712763580),(1671,1148557008301646014),(1675,140204712976574),(1676,15089544747482167164932),(1679,9187491979583754051737),(1680,9261373532570748764310),(1681,631423777755100336306609701014),(1682,8301904132363334844569),(1686,9076798001593970114583),(1689,1130524467044843668),(1691,69825498456124),(1692,136903627808937),(1695,116561924366501),(1696,1139538264174731440),(1697,1013431976445812881),(1698,1139534415213011092),(1699,139101979811997),(1700,1148553159809417339),(1701,1148549310646378630),(1703,15101280465),(1704,55528894308372),(1706,68725181423645),(1707,126455112474729),(1709,454892702778163205),(1711,9335047902374241239068),(1715,1139547610292060344),(1716,47833453633555),(1717,572024227046481959),(1719,57181517258799),(1720,47830433693704),(1722,139103322218702),(1724,1148541614467260561),(1727,118207768879236),(1729,1148538315932745878),(1730,5838782483),(1731,563017029335531597),(1733,139101174472756),(1735,68009936535594184767340680),(1736,30829305680793252013326340),(1739,7121271967703197057160),(1741,139652338819167),(1742,885524789128048197636),(1743,1475820599486753849348),(1746,136905774579814),(1747,563003286044024861),(1749,30829932951159301686484998),(1750,69825901010991),(1751,1139534415213011077),(1752,454892702778335252),(1756,47833118089236),(1758,15717068780757343856017412),(1761,382841706011574301),(1762,47832916992025),(1764,9999654948),(1765,140203236565158),(1767,56629010014249),(1768,13745237663752),(1771,544992182982221832),(1773,68009936535594184767242373),(1776,1148555359906750654),(1777,51682885287961),(1779,47830433603591),(1782,56628405936150),(1783,69825297104934),(1784,46733606690841),(1786,468429893160902701),(1787,1842007985816510510),(1788,68726725238869),(1789,122604069830694),(1790,126457663250599),(1794,572025878662881333),(1797,65289853441461269392728214),(1801,255033179472752825838554259477),(1802,68723436593188),(1803,68725584339012),(1804,3837377684775725506565),(1811,69825901010985),(1812,1071986468787191953),(1813,4612140935321771057205),(1819,65289853400911829846261893),(1820,53332622876701),(1821,121502545199169),(1824,98531291680769657035685929),(1826,69825498636373),(1829,126455716831366),(1831,68725584339004),(1832,6308945990),(1835,1008875041846894657),(1836,1013431426824650909),(1837,123709890871453),(1838,76170886951897569451958444),(1845,468400752277233669),(1846,37479061866046405432614940),(1847,292763115857453076),(1848,69825297096763),(1849,140203236565190),(1854,139103590703292),(1855,46732801286149),(1857,140204511649982),(1859,110016861721360227189096492),(1869,12027628455864977121286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2754804 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6142c481db0b4d 0x16c0158a610606 0x27b4410409d811e 0x26ec28187d0817b) (w 0x40458540f38f72 0x20743dc89bb171a 0x1fc04e87e700b6 0x40621f853709fa)) (q (w 0xa4c1d941db8b92 0xf4c30d8b4b0cc6 0x23c2c3858903b6 0xac6c5810110ea) (w 0x23e29985230836 0x4060db81bf01e5 0x1e7c2a980af1ba1 0x1ee43f38a1b01e6))) (q (q (w 0x16542b4896e81e7 0x1b8408080f308da 0x186c47886b71b16 0x362c04e808f0dc2) (w 0x206403f805b0056 0xa5a02dc07f00ae 0x8044468725072a 0x1616580050136)) (q (w 0x223a03fc2cb0edd 0x35ac4ab408f8742 0x842f1409b8752 0x3ce4c186cc813b) (w 0x26aa080c4fd0ec1 0xe6423d41db8a16 0x97618789128403 0xa4e198849f0fbd)))) (q (q (q (w 0xa5e4198057107d 0xaa620d83e91751 0x1ba2159c4cf02a9 0x1aa4174c6630c62) (w 0x11d437a88490756 0x1504510884709de 0x1cac0dc83cb078a 0x24ac3628b691b16)) (q (w 0xbc50c813f1b1e 0xc145a3800914ee 0x10cc24184cb11b2 0xc3e40c88f313c2) (w 0xdcc1b28b2b1439 0x27844798a19001e 0x1502188c8d9060a 0x2f3c27788cf1b16))) (q (q (w 0x382c0de8043007e 0xc1408a8bc10276 0x278421984cb11b2 0xfac187434991e6) (w 0x20644f083490622 0x90612087e6861f 0xda62b58a130de9 0x20941b7c5191261)) (q (w 0x276c1b9833d0fa2 0x8c3628b6906d2 0x133c09f8823102e 0x39440d81bd140a) (w 0xda61878819060a 0x1cc27e8bc504fd 0x21842a28d430b26 0x294c007427f837a))))) (q (q (q (q (w 0xdee2678305037a 0xbc21d9c37305ed 0x22fc52943b79b16 0x20641b48305001e) (w 0x2e1449888488793 0xdc41b2814b09ee 0x2a0428c82f1067a 0x20a41da83c9122a)) (q (w 0xb5c1db8823143a 0xc3c1bd800f01ae 0xc3e18283691032 0xbba1b4c6c50de5) (w 0x2e2c1118689038e 0x14c03481310fce 0xb043f3437b822a 0xf260f187e6876f))) (q (q (w 0x295a1e5c8630fc1 0x2b3c6a785990872 0x375c1bd8854879b 0x1a43f3805310c2) (w 0x1e4452c8a3e86f7 0xf5c1c6829906f6 0x1f9c0218a2b07a2 0x15ac2b4841b079a)) (q (w 0x1a401f85450aca 0x208c5e08115027a 0xc140de85bb099e 0x2064187881b017a) (w 0xc3e43d8824817b 0x16042be846515b5 0x2bbc39985130346 0x1f44151829d0a26)))) (q (q (q (w 0x6140d781b90f3e 0x2f43f3830f0fde 0x35c16b82f28347 0xa8e0e38305053b) (w 0x110c2118bef102d 0x15f42c086ad04ae 0xcc402886cd0da2 0x1ac19e837313c2)) (q (w 0x1ae18289db004a 0x7d403582a3001d 0x1f9c02982230442 0x13140988ac680d7) (w 0x207c2a28697007e 0x4c602181150afa 0xa8e07083731555 0x19419880510261))) (q (q (w 0x375c182806b0692 0x1f9c11181c70546 0x2f440c81a300a6 0x9418883ec80d7) (w 0x290c5e585c10c3a 0x1e4451f859f0d2e 0x2872098c7e70be2 0x2d6416b848b066e)) (q (w 0x1a5c5218073001e 0x8c3c88a3f0b3e 0x206403585f10262 0x79a035c6c30fce) (w 0x6345f6413186e2 0xcc408d85450afa 0x68e05e80e111b2 0xfcc2018add103d)))))) (q (q (q (q (q (w 0x4544128695098a 0x3c24a866f08ee 0x79e05e881902e6 0x79c3c8872f147d) (w 0x26ac308849b07b2 0xcc406b80e5015e 0x236c05e80e111b2 0x20920d1c7e70346)) (q (w 0x13bc5c281e79262 0x24ac19e8371143e 0x120c1a48321119a 0x15dc18288f30996) (w 0x2092188c8170d86 0xdee18881730fde 0x13e21e6c1731049 0xbdc3b081e904ce))) (q (q (w 0x1a545c28371057a 0x16042a28463079a 0xc141bd81850afa 0x68c188850b0d32) (w 0x1ae05e881900d6 0x20920d1c50d128d 0x2f402887d10e86 0xc44070869a8623)) (q (w 0xc460358823060a 0xdd21bdc9470fa1 0x208c18283110372 0xd24190431180d6) (w 0x205c18288d90996 0x206403588231b16 0x1a5450b43118622 0xc1403588230622)))) (q (q (q (w 0x1442be406b9032 0xc8c5c283310a8a 0x208c0ee831196b2 0xd262bb8045094e) (w 0x226417b812f0b71 0x15f42a280cf078a 0x180c19887ef030a 0xd2412e82a3046e)) (q (w 0x129c41182c1060a 0x15dc03580451032 0x1af474140cf817a 0x30740a58409075a) (w 0xc8c09984c10506 0x44c2458a1d0fde 0x1a540678069001e 0xc42067c81900d6))) (q (q (w 0x129c41180cf0262 0x15dc03580451032 0xcc40f340cf817a 0x7840f882a3067a) (w 0x4c62bb804501ca 0x4ce198837b1049 0x15dc0358045019e 0x35fc09a414b817a)) (q (w 0x4c40a580e1035e 0x1ac05e80cf060a 0x1d0c47541319032 0x1141da8817104a) (w 0x208c1ba81850aee 0x1adc6124135860a 0x4bc09486770d02 0x52e18285a711e2))))) (q (q (q (q (w 0x33c05e81310269 0x2654412413180d6 0x1140994135830a 0x3c16b88730aee) (w 0x1ac098806f00d2 0xdd441180bd019e 0x33c05e8305026a 0xc140a583748263)) (q (w 0x208c28588168267 0x206409884fd0266 0x2f42bb806b008a 0x14343e84045819e) (w 0x234c439406b902e 0x2f618281af0546 0x2082067c0d71785 0x11640c8a29008a))) (q (q (w 0x2e02098c0190435 0xc141784133941e 0xe3416488f6826b 0xc1416a8b61079e) (w 0x1f9a09ac045026a 0x3440b414b8d46 0x7c657f804483cf 0x205a151c0850089)) (q (w 0x21442442c180c6 0x8c5f242f1808a 0x30cc26c813f171e 0x6f409a8371060a) (w 0xc460068ae28047 0x7c60de8b5303e1 0x6f404287ef1065 0x2f040394323808a)))) (q (q (q (w 0xc146c784d501d2 0x1fbc57140e9837a 0x8c0de8323001a 0x7c407480450956) (w 0x3a625583108047 0x24245c741f1808a 0x6f41828c3309b2 0x2b3c72e83d48623)) (q (w 0x362c0f18231045e 0x31e4567422f86e2 0x208c13f88248463 0xe340de82251b16) (w 0x8bc118823307aa 0x6f41828bc1027e 0x7c445d81350046 0x8c2d280230622))) (q (q (w 0x27d43b94023837a 0x2b3c4348b590c86 0x2d84011813506e2 0x17420f8c13506ca) (w 0x2da41b44225882e 0x894331862f0b6e 0x2d643218c01082e 0x1142558acf10d2)) (q (w 0x8c09a8d8b06e2 0xd945b0830503e2 0x6243d241f1826a 0x2d7a028c0510fae) (w 0x366c43087e117fa 0xc144f382f1071a 0x208c1b980450956 0x7c401181351b16))))))) (q (q (q (q (q (q (w 0x2d7c3f041898372 0x1142558d9b0546 0xbc46c5882306e6 0x8c0c4805103e2) (w 0x236c011c13506e6 0x1a40f1825c80a3 0x42f888cb1aae 0x3940228821001e)) (q (w 0x1442e3802301ae 0x28343eb40d78626 0x8c07080af0df6 0x11400684791702) (w 0x1a603487e6826b 0x2bc09a864f0fb9 0x144022802301c2 0x175c09787f6808b))) (q (q (w 0x3ec1518da510aa 0x8e01180d7008a 0x1f9a022c60d0fcd 0x14d4313405197c2) (w 0x3ec0898bb481af 0x3cc547412f89a2 0x4d6071889a81e7 0x1f9a0c4c21f1045)) (q (w 0x23540e381cf1b2e 0xd6c3e841b9909a 0x6e601181b9151e 0x78e4238c5d1501) (w 0x1b620f8c23d0fcd 0x8960c4821f98aa 0x894117c5571049 0x87c62e8846844b)))) (q (q (q (w 0x2bc0de82251502 0x4ec44a8c670046 0x87e2508115027a 0xeac6e7851f0fcd) (w 0xfbc40f88250046 0x15145ba8b350312 0x10d444881b8844b 0xa0c2b8841b165e)) (q (w 0x4f40de8e0b044a 0x128408a813b015e 0x1a5411241b9843e 0x4f40de81b9189a) (w 0x6e610f84a1022a 0x89608a844d0279 0x8940dc84fd0af9 0x45409e81850a8a))) (q (q (w 0x78c11781888373 0x2254621821f121e 0x4f40de80230372 0x4ee08a813b015e) (w 0x18ec2038ba51289 0x293a0c4c5fb1ce6 0x106c2b886e70cfe 0x78e0878cc88373)) (q (w 0x27d210fc2731b21 0x9ba112c6f307ba 0x133c367422f857a 0x8ce225895c8463) (w 0x19b4316823d8e46 0x2fe00c80be84bb 0x9be0cc81910f7d 0x1e8213fc1991805))))) (q (q (q (q (w 0xa0e3d187ab001a 0xe045038905177d 0x3c6d7881a8547 0x16b2178c483009a) (w 0xc1629084d5153e 0x1f9a188c95b000d 0x184417443239a72 0xcc601187b885d3)) (q (w 0x11521a4c35f0881 0x1a54252435b882a 0xda626787ea86cb 0xcaa1bac6951591) (w 0x103c5c0432b8c6a 0xeb60668d5a86f7 0x2a5a1e2c6a90f31 0x168c18843cd8dae))) (q (q (w 0xf460e689e48623 0x1f9a10cc59b0431 0xf563528315862a 0x1f9a15bc2b70fcd) (w 0x7743f342b98572 0xab615687e683bb 0x1f9a1eec60b0fcd 0x17fc3f343e98c12)) (q (w 0xfde30187e687db 0x1f9a181c3030fcd 0xabc3f342c38586 0x8b611687e6855f) (w 0x1f9a037c06f0fcd 0x19c3f3406d80da 0x7860f087e680cf 0x1f9a11ac2350fcd)))) (q (q (q (w 0x8143f342038406 0x77e0ef87e6840b 0x1f9a0f2c1e50fcd 0xc2c3f343098612) (w 0x8e611c87e68617 0x1f9a11bc2370fcd 0x834104423b8476 0x7be10681ee8413)) (q (w 0xb1a0f6c20d03d9 0x83418e42c7841a 0x1ce1068072863b 0xc6218bc20d062d) (w 0x2f64636420d841a 0xe6407e81911576 0xf045ec83be8633 0x10162808abe87ff))) (q (q (w 0x7b2207c3c90b81 0x105e2e085bd04ce 0xedc218c119154d 0x26c428980d08883) (w 0xca41c5409f813e 0x113614582088897 0x2bb2207c3e9081d 0x11435244558066)) (q (w 0x175a23ac31508db 0x1b1c2d7447b8d1a 0xb9e17282e70ce2 0xc04168827d04b9) (w 0x51c13a425d85fa 0x1c420a3c5810886 0x9d610c89ad0e06 0xe6439189bf04b9)))))) (q (q (q (q (q (w 0x54172425d8d52 0x8ea00ac0c10246 0xfda091c2b903be 0x19fc2f285ef0412) (w 0x1c22104ca4f0c76 0xc0c1e7423b8fea 0x127e2ab8c20892b 0x129615c82af0495)) (q (w 0x160a253c04512f9 0xf942e244d9899a 0xfa433343e58c3a 0x1386237861d076e) (w 0x10f4132802703d9 0x3b41d940278b86 0x13de0378dda8767 0x13e63e380630f75))) (q (q (w 0x3854171801903b1 0x1c743948347059a 0x4ee034813a83b3 0xb9206cc0d9001d) (w 0x2102167c0b3059e 0x2c4c57845019586 0x176c56e86310ce2 0x1bc71b450383f2)) (q (w 0x148616182408a3f 0x2762291cbb3179d 0x7961f6859f03ca 0x2a92299c3eb0bc5) (w 0x128a29ac3ab1812 0x46409d45538aea 0x9fa09dc0090906 0xfac4f0427f8586)))) (q (q (q (w 0x15d60838c368587 0x29422c1cdfb0efd 0x78417b45878792 0xc5c02240e581ca) (w 0x148a0f0cc4911c6 0x9404e45238906 0xb5c1e482f2804b 0x250204ec3091422)) (q (w 0xf742c34589808a 0x90472581f08b0f 0x1696156824a8b3b 0x169e00e801b11a9) (w 0x2354547834707a1 0x12cc22384b08b6f 0x16e60bc83be888f 0x14822e1c0451215))) (q (q (w 0x18d453c406d80da 0x7542d7439d873a 0x113c26b41d58c2a 0xedc08c892c889f) (w 0x148634a873489af 0x61438289cd0e01 0x29a431c83d30f06 0x112414082d3071a)) (q (w 0x2f3417f83010c62 0x25b2140c1f90d1e 0x342c36c894b085e 0x2f72224c6b50c42) (w 0x16be34a856f0a56 0x20122e8cc910b41 0x1b822ebcc910a42 0x2d8c20d862104be))))) (q (q (q (q (w 0x2d1434a863b07ee 0x32c28689908bb3 0xfdc4dc45db839e 0x1f3c53985db0dc2) (w 0x2042ec45e58c42 0xb2c2f2853d120a 0x345c406880705b6 0x1a542248b730c76)) (q (w 0x14f60ee88688103 0x10412581dd0481 0x114c33245d98406 0x77417744538c82) (w 0x1bc45c2868306e2 0xc0c34a86410ae2 0x125429e82f68bcb 0x11fc46e453d8606))) (q (q (w 0x17242fd861b0a0e 0xfdc1028a3a8a0f 0x17260fc89a8840b 0x16f44db8d411a7d) (w 0x2e84197867f094a 0xcbe1f4861b11ba 0x310c2b0828d010d 0xff432484cf1a86)) (q (w 0xb1c33140878ad2 0x201a06dc64d01b6 0x174c2e4428d80b6 0x26da163c3ab1572) (w 0xf241e685619cfa 0xbc0f643cd87d2 0xdfa0f6c151005f 0x2a845d345d38c36)))) (q (q (q (w 0x17fe267837518ee 0xfa430f82b90ccd 0x150e23585428573 0x180e1f483c90b89) (w 0x1a542b584291951 0xfac1cd844e8c13 0xb6c1d885e3050e 0x10a44438129001e)) (q (w 0x17f46068aa10906 0x1bc435e84c70cf6 0x15ac34a819f08ae 0x2c544ba82848253) (w 0x8403842858c76 0x214c4e387c6850f 0xfae0df851c8763 0x67c37b84570c11))) (q (q (w 0x115e2b58483098e 0x147608c81bd07ad 0x8aa305c1191a49 0xdd420d460d836e) (w 0x48c3e042318462 0x18c41f980430baa 0x2d8c6c18d4b0caa 0x8c2021c56b16fa)) (q (w 0x2204114412386d2 0xc041f9863101ee 0x15ac0fc8a850b92 0xc14357841a8bab) (w 0x182c4c483290716 0x4640de8aa70a3a 0xc161db84d50046 0x1c21c5c1b71491)))))))) (q (q (q (q (q (q (q (w 0x176411c42038406 0x2624565841a8bb3 0x23ba307c4d5037a 0xfdc1db8b1513ea) (w 0x8a230cc63b158a 0x1a4c10485ef0096 0x293c33f863b1102 0x189433142098ad6)) (q (w 0x106c313c46f0453 0x3222316c20907fa 0x389c429462f89aa 0x17742c9464990b6) (w 0x13540de862f1312 0x28d406b841a8bbb 0x2f2a06bc1bd1466 0x183a30fc1df0c3e))) (q (q (w 0x1bc007460f8ada 0x201a327c0690c5f 0xe9c12146558f96 0x142c2ac42438742) (w 0x241c2c045599c56 0x21e41a580f88cef 0x21c40d584df13ba 0xb2c40f87b91706)) (q (w 0xe5c07e83fe81f3 0x319c5c984ba87ff 0x1a5437a86f70d02 0x1a2c1b685d089bf) (w 0x15bc244810d1532 0x1ad45a284490836 0x152c40f44898d2a 0x106c42e89048a97)))) (q (q (q (w 0x27145a287d10b5e 0x20622e8c0011032 0x42e884898912 0x27dc2a5857c8ba3) (w 0x152e2e888230a16 0x2cb417b83d911c9 0x180a2e8c3e90792 0x152a301c61107b2)) (q (w 0x22420d454b8332 0x342429589b7071a 0x25443e881c71962 0x32dc35a85f1138a) (w 0x12244658c91067a 0x180c24d408980ae 0xc242e880af03b6 0x224411850b090e))) (q (q (w 0x2262a585f11196 0x112420d40f981f2 0x1a545a283650913 0x138c07c88190a57) (w 0x3e604480010d32 0x2d4061827504c1 0x9dc0938e171bf2 0x15f4221881f0f72)) (q (w 0x142c4fb8beb0b02 0x22407c882304de 0x2e642a28a7a816b 0x10bc3e882b914ea) (w 0x32445a2841b1a12 0x232c2f886b5196e 0x2e0440c83650d2a 0x232c2f884871046))))) (q (q (q (q (w 0x1a1401682f48187 0x1dc407b84bf0d12 0x51c52d833d0e66 0x2fac2c085450886) (w 0x142c57d857d13ee 0x1a54295882304de 0x30c1e488c90be2 0x30e465869909c6)) (q (w 0x9cc17d822702ad 0x1ccc1ca83c1053e 0x2fac2c0844314b6 0x142c57d857d13ee) (w 0x30c12488230e3e 0x22604480b51192 0x90205ac4e709d1 0x2c8415785d90c5e))) (q (q (w 0xa741f480e106fa 0x205a061c3c90612 0x15ea044c8050112 0x7fc03f40f98cee) (w 0x206a03fc9eb072e 0x6441ff40898112 0x7fe3908bdc824f 0x89e34a856b1046)) (q (w 0x222124c5af12dd 0x2240068819044e 0x188c6ba86e0844f 0xccc48d426f968a) (w 0x9bc321841b0496 0x343c3f68b451206 0x17fc2a18e5884df 0x9d62b584cf06ea)))) (q (q (q (w 0x1ee413a871705c5 0x1b0c04482cb10e2 0x3440c8227069e 0x35d419742278112) (w 0x2244118865168a 0x29fc1df4227844e 0xe3420d8149030a 0xdd413a84df0a86)) (q (w 0x1b0c044856b099e 0x11ac6524227844e 0xfa41e4842d0836 0x1904080871a84eb) (w 0x1ee2080c41b08d6 0x3440c8227024e 0x15ac0ff40898112 0x22440b41ff8d2a))) (q (q (w 0xadc5dc4089900a 0x1f7c2eb87d8844f 0x148436087de84ef 0xf6c15f429f867a) (w 0x126c25b8345103a 0x1ac2eb8ad3151e 0x7f441187170fa2 0xf5c0c283b5103e)) (q (w 0x21a4126838d12ae 0x8c40d829f079e 0x2241db8119154e 0x8c16589e883fb) (w 0x2241db8119154e 0x14aa0fec1fd0d86 0xa7e41187b91386 0x138c14f80550f71)))))) (q (q (q (q (q (w 0x7f640d869903fa 0x6dc1b9822707ad 0xadc2d242278606 0xa7e37a83d30d7a) (w 0xdc436688691a91 0x148413742b7867a 0x7cc02181008573 0xe34446895701ee)) (q (w 0x1ec40db860d0716 0x1a543e187c71aaa 0x15ac5c28245076e 0xa7a021c1230572) (w 0x21c419e848d160e 0x141434a8043018a 0x2240fe856b170a 0x226414382368087))) (q (q (w 0xfac1e7853d14d6 0xc0c113837103ba 0x10c04483b70046 0x2240fe856b170a) (w 0x4063188af08087 0x205a091c6810975 0x6bc49b40438086 0x10c406387d083fb)) (q (w 0x89e5c083b71036 0x1ee406286fb1035 0x10c0448819044e 0x79c40c4227902e) (w 0x89e021822703cf 0x9040c280530b69 0x232c3dc83c91416 0xedc40c80010be2)))) (q (q (q (w 0x89c18180230086 0x9ea021c8170112 0x1afa044c2cb19da 0x1a1c4cf410d821a) (w 0x89e2e285bf07b2 0x248c275427b8c22 0x2f1a143c69908c2 0x26c4272429f8362)) (q (w 0xf645c443758a16 0xabc120437d9366 0x7c4027859c855f 0x9ee19e827a809f) (w 0xb2c5528a3104a5 0x17ac201808a87af 0x14a2045c9fb0bce 0x2dc4139803911da))) (q (q (w 0x27ac0cc8397188a 0xf6e23f8cb684e7 0x106c4fa827f0449 0x208c35a8b4516c6) (w 0x10c1fb863b0d26 0x100e2ac881a84ff 0x2d8c20d427f84fe 0x204c5a28081085b)) (q (w 0x9fc40240818c76 0x9fc201816884ff 0x1b9c5d3427f900a 0x15ac527867f050a) (w 0x3440c4403958a 0x10c1fb827f0806 0x5dc0bf857c84ff 0x18ec5b181b882ef))))) (q (q (q (q (w 0x15ec3538a4682ff 0x1844411850b0d92 0x2c5432f86e508c6 0xedc31d83f71036) (w 0x9fc30c827f0086 0xf6443341b98086 0xf242df85c10c22 0x1124216427f8b3e)) (q (w 0xb54179442d968a 0xf24102802d0496 0x10c61fb859f133a 0x208a13fc3ed04fd) (w 0x118631d8443885a 0x1e742c044878d26 0x33cc5698c450aaa 0x2bec40e8b7f0332))) (q (q (w 0x121c285827f0a16 0x206c02181b9100a 0x4ac2a38002890f 0x123624381688007) (w 0xc2d483550da1 0x4cc37d89a5103a 0x9fc40c850b0002 0x10c24381b90a16)) (q (w 0xe40d8805091a 0x18ec1fb89f502fd 0x118c5744133876e 0x285c58a81851046) (w 0xedc1fb881b1416 0x10c34980030606 0x2c4424440038372 0x9d4116843084ff)))) (q (q (q (w 0x8b656286931b96 0x8940c2816d050d 0x1844006869902ce 0xccc194846f0cba) (w 0x12941cd8e8304da 0x27d44ba82850cba 0x8b44bd841b08de 0x2b14201827f1046)) (q (w 0x10c349863b07ee 0xc30c80030372 0x2cc5a140038086 0x3f45868705024a) (w 0xb2c0c982531852 0xe001881682db 0x3dc1f98d210de9 0x373c6f68a85071a))) (q (q (w 0xfcc28141b98d2a 0x1a5425f84bd0d02 0x37b4116c0f7044b 0x6b60d68b6e84db) (w 0x4b213fc7f30f25 0x1cb2143c3470d5a 0x60e3fd87030306 0x7d444685751679)) (q (w 0xb2c5ae89eb072e 0x2f341c681008653 0x1392080c1f90602 0x299417a43339b7a) (w 0xe9c39640eb81d6 0x532243c8ab0742 0x106a0a6c2d505ae 0x122634086bb12d6))))))) (q (q (q (q (q (q (w 0x8960fc89850449 0x1f6a246ca7f10bd 0x8961cb8d01044a 0x263225dc9f10059) (w 0x8b408044bd85aa 0xfcc09141018bee 0x17dc34a8a850202 0xb4c23e86748203)) (q (w 0xb2c0b785ca8247 0x73459388d4845b 0x37b40fc810715da 0xb4e1658b5d1b9e) (w 0xb2c49e80d10b6d 0x138e57a882281a3 0x28fc273cd171045 0x265c1e944e98006))) (q (q (w 0x21da1e9cba51d06 0x2d4459889f7080a 0x112456a44eb8326 0x140e34a8ad1168a) (w 0x14162858e8719c9 0x299c3a68e1907f1 0x7e455e8b410b36 0x2d7413f872c87f3)) (q (w 0x39fc16583a70742 0x143411d427f8006 0x2d7412187310196 0xc7c1658e7f074e) (w 0xe5c11dc00304fe 0x9dc482817c8487 0x65c6ce417d8006 0x5f44d784910afa)))) (q (q (q (w 0x32c19e81f70836 0x15142b8856f0176 0x23544a8821d0446 0x9340e48a7b1346) (w 0x1a540018e7f0486 0xe5c5c0881909d2 0x140c41140cb871a 0x2e0440c80cb02fb)) (q (w 0x39fc22a40cb871a 0x90e165873d0ff6 0x86c13182df0111 0x1cf418d89d30486) (w 0x39fc16582870ff6 0x39ac13040898a16 0x142c4258ce50da2 0x1d041f184928487))) (q (q (w 0x1ffc38384f101a6 0xc7c28583a702ee 0x142c45381da84c7 0x90e131824284ef) (w 0x98e3ab8e6b0935 0x1ffc387846500c1 0x88c3838bef03ee 0x1ab42d5816f043a)) (q (w 0x1b3467286d10cda 0x18657c850b04c6 0x63420282bf096d 0x18418f83a70302) (w 0x90c2d18af9000e 0x18628582630112 0x254c3a584651a31 0x142c27587ff07c6))))) (q (q (q (q (w 0x87411181f702df 0x393c368842704ae 0x90e285826319ca 0x142c3ff80d302dd) (w 0x88c6fc886703ee 0x90c12a8259043a 0x2ab2069c50b04c6 0x18406981cb0c2a)) (q (w 0x6c13040618a16 0x142c1ba8ce50da2 0x124c4fb83e281a7 0x6042788745031a) (w 0x142c1d38177090e 0x17e40698089063e 0x32413b416f80c2 0x32638381810ef2))) (q (q (w 0x5e00e80170435 0x5c24d80130261 0xc7c0b780c903ea 0x17e4044850b01a6) (w 0xdcc05e401380c2 0x5e40787c30fb6 0x5c00ecdcb0f21 0xbfc37e81f30172)) (q (w 0x1d04275817716ba 0x1b44336842707c6 0x142c366837519ca 0x2f600185f90bee) (w 0xbfc00ec1f30039 0x142c2758177002e 0x9640ab80030bee 0x5e28580bd06ba)))) (q (q (q (w 0x2f61ba801b19c9 0x9640ed801b10cd 0x1840098017017a 0xe5c00184ab0112) (w 0x2062009c0cb0a16 0x206c009801799e2 0x1edc30687b08027 0x22621b822e80c3)) (q (w 0x328433382bd1009 0x18205ec62508de 0x1df42678185047e 0x185c2c785950f02) (w 0x1b3436584fd0a32 0x137a030c46f083a 0x15ac37b863b099e 0x6e40f482ee8193))) (q (q (w 0x32e407880d063a 0x328431581e90111 0xf3c46880898c4a 0x32406582bd0cce) (w 0xc34c8061067a 0x18ec35386830cfe 0x106c312846f0dee 0x29ec60686f50d76)) (q (w 0x3440c856b0d2a 0x1a642d180bc80c3 0x1bdc31d8a7b0006 0x1a5437a86bb0836) (w 0x303400688190ad6 0x343c411806180c2 0x4c00683971032 0x100c51f40bd871a)))))) (q (q (q (q (q (w 0x20642f880030193 0x1a542b58a7a8197 0x2f4126881901a7 0xe34009800d0196) (w 0x2f6622881a8027 0x7e4019850f0665 0xce28582631bae 0x18c41f980f71a45)) (q (w 0x7e42e48ab90602 0x2b4458281318d2a 0x351c71c87da82df 0x139c0c0c853101e) (w 0x106c2a280031b9e 0x5bc0be856f0ae2 0xc6a0dcc0031036 0x142c4ab82870ff6))) (q (q (w 0x106c0448ab283b7 0x190433f86bb000e 0x8c37b86f50f86 0x1a644078b85056e) (w 0x2c8c044c6950006 0x206c285826303b6 0x6e400180010262 0x206a098c013017a)) (q (w 0x2820f4ce7f03b6 0x172455c84450b9a 0x1f0a050c00103f2 0x86e407802301fa) (w 0x28410d83d31009 0x15f42bd88ab030a 0x4c371850b04c6 0x106c20e85450006)))) (q (q (q (w 0x7a440d856f0ae2 0xc05e81b90262 0x1cec22640a18026 0x373c40f41319b96) (w 0x250c411422f8006 0x8be34a822f0c76 0x203c2b986310b91 0xec211fc3311046)) (q (w 0x8fc08d80070bae 0x411784610006 0xde4411422f8d2a 0x29a43128663085e) (w 0x604098808110d2 0x110c00186951b9e 0x15c42b786ef0836 0x20634a822f0a8a))) (q (q (w 0x361c24985ab0ed1 0x283405c866d02ae 0xcc17d821d0a1e 0x142c6eb81f91572) (w 0x47428784e48067 0xce6eb81f90066 0x1a5401188811671 0xcc10d863b100a)) (q (w 0x4c04086950d32 0x8a2019c0f70006 0x106c4348a6908c6 0x15bc37788050af6) (w 0x22ac01985450ae2 0x20428581e904c6 0xc05086950026 0x440c881b017a))))) (q (q (q (q (w 0xf040cc881a8067 0x2040dc40a18026 0x1cf2040c0011032 0x96436440b98596) (w 0x2ca4044411d8d9a 0x3a0c10d40899032 0x60443488048303 0x1a9c44282fb03f2)) (q (w 0x142c05c811d0cda 0xcc12680130102 0xce40d80030142 0x1bd2050c34f0779) (w 0x15ac34a8c0d0282 0xcf413788228283 0x6060198013077a 0x50431d822b0fb5))) (q (q (w 0x12220a0c56b0dee 0x106a0a4c56b0292 0x189c1338209089e 0xbbc48081ef048a) (w 0x524267831d0212 0x4c452786830d7a 0x207c2b5863b158a 0x60405083550282)) (q (w 0x6141da86990baa 0xcc1de833d0782 0x20620a0c0130006 0x20120a0c1410002) (w 0xda415941498572 0x8c40aa41818ad6 0x15ac26785430302 0x5bc126806082ab)))) (q (q (q (w 0x440c856b01a6 0x5543e140d38006 0x5564298d551852 0x8c455805d0f85) (w 0x21a412681550436 0x5260018149101e 0x18b20aac1411009 0x5544348ba5075e)) (q (w 0x34c0a4863b158a 0xcc0a088190baa 0xce00980030002 0x2c72069c3db1045) (w 0x1f0a0a0c1571b0e 0x28fc019414980aa 0x744ab41558006 0x55400180330026))) (q (q (w 0xdfc30e817e8027 0x8c3e0401d8c76 0x12ac00e880d000e 0x7600185f90be2) (w 0x5540098017802e 0x4e019881b017a 0x20da05eca3f0005 0x3406541558262)) (q (w 0xa22009c0330026 0x1de428283b913ee 0x2bec39887070eca 0x1bbc08640338a16) (w 0x140c224842d0836 0xa22065c823168a 0x39fc194410d8332 0x252a0bfc00302df))))))))) (q (q (q (q (q (q (q (q (w 0x1a54648842d0c86 0x6e60bf88230303 0x6e42d0817f0195 0x136a065c3b50d2a) (w 0x3dc05787bd02c6 0x37b454788710faa 0x434c89c5041a 0x31820bfc33d076a)) (q (w 0x1f5422c8ca30a8a 0xcf40bf8a4b1296 0x40018c91196e 0x1e0c27a832482ff) (w 0x2af42cd86391c32 0x7e40bf88371682 0x206c06588391046 0x4c371829b0542))) (q (q (w 0x8ea065c0010006 0x5f4165801311fa 0x32c40c8081071a 0x274a065c81b0002) (w 0x76c18d817782ee 0x2bdc73f82870ff6 0x2dfc086417d8a16 0x2bec59b80330eca)) (q (w 0x142c57b82a70536 0x5fe0018013021b 0x1ccc233846514b5 0x2bdc1d087ff0556) (w 0xb440a041b98a16 0xbea0a0c66d0ce6 0x7e46b781410372 0x5220a0c50b15ee)))) (q (q (q (w 0xfe20a4c80f0046 0x5246b7814116fe 0x4c371817d02fe 0x32e065881b0006) (w 0x2bdc153829b0065 0x2f406540338a16 0x18841dc8bd2817b 0xe342a2841b167a)) (q (w 0x345c216857316c6 0x18ec3498299168a 0x2f400988230197 0x38ec47c41418006) (w 0x293c0b7854508b2 0x2f40a088230d6a 0x139a0a0c0030002 0x2f40a08081071a))) (q (q (w 0x118c33040819036 0x15142b7857b0836 0x18445b280888283 0x2ac098837f0282) (w 0x18ec2e382990bf6 0x43440c850b017a 0xc009808102fa 0xcc440240898002)) (q (w 0x5f40868089000e 0x20400080130006 0x32c42640819036 0x554271408981a6) (w 0x255c00e40cb8b8e 0x32c2748089071a 0x85c2fc80bd1702 0x7600180130102))))) (q (q (q (q (w 0xcc00b817712ad 0x17e405e801d0a16 0xc0098081042e 0x208c0ff80179036) (w 0x7600b800d1032 0x91431d8ac50c59 0x133c08087a88067 0x2062b580031af2)) (q (w 0x2043dc87b30039 0xc00b8013054e 0xbbc08481ee8103 0x1654276833d063a) (w 0x10e428c8b910d96 0x11bc33187610c22 0xa2c2f783fd0836 0x19fc34186a71302))) (q (q (w 0x293c01986f70bf6 0x20431d8403158a 0xed400e82990d32 0x1a540098003054e) (w 0x322040c0170ad6 0x11c43c640898be2 0x1f5205ec1b50b2e 0x3445f80bd1546)) (q (w 0x1a641418473003a 0x15dc0098003054e 0x1ef205ec081002e 0x3400e80bd0f66) (w 0x182040c0170102 0x2e142ea824d071a 0x15ac00e8805103e 0x5c00680811032)))) (q (q (q (w 0xcc5c2401d8006 0x4c14c88050ad6 0x5c00680811032 0x4c51f801c8027) (w 0xaea001c8170006 0x4e1ca838f069e 0x10d4547833d0dbd 0x14e461684a1015e)) (q (w 0x12fc07b89bc802f 0xc241869509be 0x2d145708bdc803b 0x12fa019c69516e6) (w 0x120c34a84cb17ea 0x4fa030c7b90006 0xc840078163004a 0x13404e84330a82))) (q (q (w 0x23cc46c830906ca 0x120c34a84cb13c2 0x369c2898146804b 0x943dc408186aa) (w 0x2014001803300c2 0xcc0014061824e 0x12c26240bd9046 0x69404040c99bfa)) (q (w 0xe340f982788103 0x131407b888d13a6 0x120c34a864707fa 0x1ecc41140cb8006) (w 0x186030880481a7 0xf5a080c43f0835 0x64c61489dd074e 0x132c084c81f0f72)))))) (q (q (q (q (q (w 0x2cfc1268003003a 0x76030881b0d2a 0xe340f98b3b19a9 0x12fc07b82fd13a6) (w 0x120c34a84cb16ea 0x32e06582cb0006 0x32c0b682730f6d 0x4cc1fb863b0b8e)) (q (w 0x8da00ec01d1036 0x1bc403386410192 0x70c0778683001e 0x239c29e83b305de) (w 0xc0c1b881dd1342 0x1a5403083b7167e 0x7401980250906 0x71409f40258006))) (q (q (w 0x2c94242806f00da 0x30b404e841b001e 0x278446c8309185e 0xfdc24184cb16ea) (w 0x18600187b90266 0x1840c983ff1009 0x206c00e80250266 0x14740058a9c803b)) (q (w 0xfa41cd826b05b6 0x1af42528453089e 0x190455086f10a62 0xcc241860908ae) (w 0x1a540cf84c70bfa 0x961fb84028017 0xa4049400b8016 0x9d4229823507de)))) (q (q (q (w 0x129454685e30382 0x179435e88e90252 0x2a8437885310016 0x12440084150c82) (w 0x25c401286090ffa 0x742638429033e 0xc24186950066 0x4e00988c28017)) (q (w 0x7640f89bd1645 0x39c299881d1632 0x13407b8113001e 0x1a543dc84cb097e) (w 0x9600580030906 0xa600580131009 0x1f441bb82b11169 0x23440148b3f048e))) (q (q (w 0x2f4012811b0706 0x9600586950d32 0x206a014c3971185 0x24a44554025804a) (w 0x3dc089800f0022 0x12fc02683970332 0x1a5401184cb100a 0xce00580030906)) (q (w 0x1b0c024c0d31009 0x2f401280330f72 0xa0410a8a84809b 0xdc44ce8a3f103e) (w 0x1ee4003804d167e 0x1a5437184ab0066 0x9400580030906 0x72012c81b017a))))) (q (q (q (q (w 0x1e442fe80f704da 0x221c00780e70a66 0xc26384830852 0x89200ec00b004a) (w 0x8c45788050f9a 0x208c3c8801d0f4e 0x3c17880e70a66 0x2c2bb8695110e)) (q (w 0x9426384830852 0x6cc3e8401d8006 0xb2c0098291100a 0x94044800a8027) (w 0x25ac27d881e8067 0x4c47484a3130e 0x2c00e87b91046 0x3dc26384830852))) (q (q (w 0x1a540cf83f30bfa 0xcc0018025014a 0x4e07181ac8017 0x30b200ecb2f1601) (w 0x9624184cb11b2 0x12a419e8bff1099 0x106c0718013003a 0x2dcc41140138996)) (q (w 0x15c42b7841b0067 0x30b2026c0030016 0x316c3eb406181c6 0x19e1a7834d108e) (w 0x1e42036cb5f0fa1 0x27ba044ca3f06b6 0x1840364093869e 0x15bc20d85450906)))) (q (q (q (w 0xc265800b0ae2 0x2e7a036c7b9009a 0x1843e840a58332 0x106c2658483031a) (w 0xc00585710ade 0x34a030c06d0f72 0x15bc20d880516e6 0x184001800b0ae2)) (q (w 0x2f61f48baa80db 0x20742cd81d50211 0x4cc411881f017a 0x15fc2318b73076e) (w 0x15c42b7841b0a8a 0x1b403080030236 0x56462c40c98016 0x77c2178aeb0d0e))) (q (q (w 0x2f43e88367181e 0x190c597861d07ca 0x208c4fa88cb0706 0x17c45b983b70266) (w 0x15bc20d80030192 0x1b4030800b0ae2 0x57455a833a817b 0x10f433f868702ca)) (q (w 0x187400e807b004e 0x106c34a8003165e 0x7600585710ade 0x9e1888219163d) (w 0x189469988691bc1 0x18ec5d28663086a 0xb3c01380af103e 0x7440e81cf05ce))))))) (q (q (q (q (q (q (w 0x118c02683830fa2 0x12ac2be857f09fa 0x15c42b7841b0a8a 0x1b403080030016) (w 0x106c0018089017a 0x2f400585710ade 0x1f441b9853c803b 0x15f41298513015e)) (q (w 0x2dcc411806d076e 0x15c42b7841b0a8a 0xc0308193003a 0x12e401940278016) (w 0x15f427e82f90fa2 0x1c597841b0a8a 0x64c00e84ab004e 0x15c4001856f00c2))) (q (q (w 0x2c2b5881b0016 0x23547368a8e8017 0xea45de86ec803b 0x15e42858ae7003a) (w 0xce0058824804f 0x228a026c80504a2 0xcc02687b909ae 0x68c3e8404d9386)) (q (w 0x13640b804d0066 0xf640e3833d070d 0xe4557804680c3 0x1ac41d18b031b9e) (w 0x39fc165801d004e 0x2eec28484ff0a16 0x1dec40e40279aa2 0x124460886110c36)))) (q (q (q (w 0x208c0b78805004e 0x20940a784fd0a16 0xe461b40278016 0x11e5dd8399167a) (w 0x1c246e784450f11 0x2d7456f83ab01f2 0x9c3fd8bbb0596 0x13473f800b104a)) (q (w 0x126c030881c804f 0x27a42ed86c111aa 0x9c3e8806b0e2e 0x2242013c04d0596) (w 0x2382030cb450492 0xcf41a589050202 0xcf419f86dd0d6e 0x1b669b895904e2))) (q (q (w 0x1840368df10f91 0x1860228c4909a2 0x208203dc1070e05 0x13f427f850900c2) (w 0x11419a869c80c3 0x208434880610956 0x130c2f6885880c3 0x1f74286882f0fba)) (q (w 0x2f7a044c06109fa 0x2f65a288910a9e 0x3122030c06100d5 0x3c4291406b808a) (w 0xc8c03040c9922e 0x21ac42b40618112 0x32e0d585e08113 0x1a7a044c0610111))))) (q (q (q (q (w 0x32ac1ea40ef87ba 0x12ac19180cb0f76 0x32e2858089008a 0x3c602289770ca1) (w 0x3c43f886530f8d 0x18404480cb008a 0x2261cb8dce80c3 0x2fc44bb86071745)) (q (w 0x120c2af87e50992 0x1b43ed40cb817a 0x215428484ff0a1a 0x248407d84fd017a) (w 0x15dc27e88530196 0x1b641080fb10d6 0x19fc4db802f0b79 0x2fc4064402f9742))) (q (q (w 0x32624184c916ae 0x92a065c69101f6 0x297433f86b902a2 0x20ac58486071742) (w 0x32441840f18196 0x32634880fb01e2 0x3c63f283d912b5 0xbe303861b005d)) (q (w 0x186030808900d9 0x35144b8815f16f5 0x3e6420882b00db 0xbc07c80f1102d) (w 0x20a2017c959048a 0xbc022897712fa 0x18427e80fb103e 0xd3c63687be805f)))) (q (q (q (w 0x2c6c63687c081e3 0x2122078c34f01e2 0x15ac42740f98a02 0x132407880f91636) (w 0x3c44ad881e81e3 0x3ec2af87e507b2 0xa9c02f822281e3 0x106420d84710f42)) (q (w 0x136441581cf0bea 0x20a43dd8b1b099a 0x2e9a02fc0f11242 0x3c626c8d1f0832) (w 0x20ca07ccc931052 0x11c463b840d0c02 0x136420c841b08de 0xc8c41487bb099a))) (q (q (w 0x17e1da80f900be 0x208a07cc95b109d 0x18427e802f00be 0x13444cc806a805f) (w 0x207c4248df10f7e 0x47a02fc0bd01f6 0x196407b87b9018a 0x10f41f880090812)) (q (w 0x166450d818502c2 0x11bc23886d91a3e 0x1ac20d8621120a 0x2c6c26684d90a4a) (w 0x13f407d848f00be 0x1efa004c02f00c2 0x184017805f9be2 0x3ec04488428203)))))) (q (q (q (q (q (w 0x42426884748213 0x69a080c0610202 0x18043d787c9018a 0x11c463b8599030a) (w 0x136420c841b08de 0x2441184cd09fa 0x13f40788101005e 0x2ddc3e4402f8202)) (q (w 0x31dc2cc81850c02 0x136420c841b08de 0x4545e440f1899a 0x4bc327813d027e) (w 0xbc07881b1062a 0x244118101099a 0x1ae4134400989fa 0xf6436c8a5d087a))) (q (q (w 0x256c310846f1206 0x149426c80c90836 0x20a4266806b076a 0xbe41180cb1242) (w 0x11bc63b87271065 0x133426c84190836 0x20a43e987bb033a 0x189a017c0cb005e)) (q (w 0x1ae4125864d056a 0x240c36c8a5d01b6 0x136420d862108de 0x32629280bd01f6) (w 0x17c1da84fd1046 0x32c28c87d08197 0x32c253805e8197 0x2403084fd005e)))) (q (q (q (w 0x256c52f8840805f 0x17e1ec80fb1086 0x17c34883150b11 0x32202fc8290fca) (w 0x2fa42cc40cb876a 0x106420d80db88de 0x32c3c784d109b2 0x2cbc07c40cb80be)) (q (w 0x1f942b4856507b2 0x32c41988550abe 0x14402f80a901f6 0x1e3c06d405f80be) (w 0x136420c80c90836 0x206c26883b509fa 0x3244e287e08193 0x14427e881b0152))) (q (q (w 0x24017805f1036 0x2e1a004c06109fa 0x24410402f8c52 0x2474051858a8013) (w 0x2600488c480bf 0x186405850b1025 0x24343dd40a9900e 0x2600488208193)) (q (w 0x32e2b28569112d 0x36e09c806f1afd 0x133c09d84f701b1 0x35e26780d681b3) (w 0x3c61a383590e59 0x17a07cc98f1b61 0x32e263852f0196 0x1b629b806d065d))))) (q (q (q (q (w 0x21a073c0e70a65 0xa3c11b40878c7a 0x4e406a864e8203 0x193c0fe4109827a) (w 0x42608481131afe 0x31f203dc10b00f5 0x45460e410b899e 0x2314410410d801e)) (q (w 0x8e41058240823f 0x4be03b88208253 0x205c4cd89611045 0x206c1918133904a) (w 0x27e209fc7b91636 0xed409f8607062e 0x2c6c40d41338266 0x2092099c7b90266))) (q (q (w 0x266c411413f893e 0x258c0354141902e 0x782035c7b9027e 0x208409fc4c9076a) (w 0x31407c4147823e 0x1ac099881d102e 0x47c0a380091042 0x12743e940098f72)) (q (w 0x2d1405e8df1123e 0x47c004813f0282 0x37440d406b9042 0xc5c3504045808a) (w 0x1ac022881b099a 0x2408f83b50d22 0x2012004c7b91042 0x235c41140458626)))) (q (q (q (w 0x11d4044804480d7 0x2084004845d09a2 0x24c428d86ca8013 0xe341fd40898d52) (w 0x2e0205ec4b503e6 0x341c17240c599ea 0xc4c3e440dd85c2 0x1143dc40f9902a)) (q (w 0x4ce0048818808b 0x4fe5d0867f136d 0x47e0998afd023d 0x1a92099c3c51105) (w 0x50650186790eba 0x116410811f0089 0x11400487771031 0x2401388328013))) (q (q (w 0x47e1af8852808b 0x51e3ef80630fa9 0xc9a0a4c05b1011 0xb3457383a502ea) (w 0x20c20a8c6a9068e 0x52441e4155851a 0x56602d87c68293 0x20cc4248027107d)) (q (w 0xcba0aec0090006 0x2c41e415f88fe 0x9c416416190b6 0x2c40441638012) (w 0x2c4244165902a 0xfa42b0416d906a 0x5d61658e1282df 0x34b20adc15b1025)))))))) (q (q (q (q (q (q (w 0x7cc33289d308a2 0x1a5c32b863d07fa 0x32342dc88c682ef 0x93c640417d8732) (w 0x1d7c00b417f8696 0xe6406584c712e6 0x1aa40be40178906 0x2ac4b4417d869e)) (q (w 0x1cbc6ba81ec831b 0x167c2fd87530c36 0x4c445b41938156 0x52441a4131880e) (w 0x6660aa88288293 0x524005805b1091 0x2c41b419d82c2 0xac40d419f909e))) (q (q (w 0x15145ad402b900a 0xe644b2886f03e6 0x2400582128347 0x29bc40d41a59032) (w 0xc0428296834f 0x240d284ab00c6 0x20645c088168357 0x6d600182968367)) (q (w 0x20140dcc05b1035 0x3403181548383 0x5920a4c4690292 0x1b440e4155833a) (w 0xb0440c406d8fa2 0x6ae0d58822833b 0x1f520e1c0331031 0x20ca0e2c7e10016)))) (q (q (q (w 0x21ec0e141cf8006 0x6ac01b81ab0012 0x10943098b1683ab 0x7761db866483b7) (w 0x379c01e817b0249 0x253c579403d81fe 0x63c2008d9e82f7 0x63e43f8d7105da)) (q (w 0xe2c3358d031801 0x1f440ba83b70bd2 0xe341658805104a 0x5ec0c7881b1b8a) (w 0x2c3400a83a7007a 0x30ec1658dc5011e 0x6ac0d280ff0e26 0xf0c081401583aa))) (q (q (w 0x3041a781910722 0x36e40d580150166 0xd3c636403d802a 0x240e180150356) (w 0xd3c0994015807a 0x69428b81a8807b 0x842059c1ab002a 0x2094059881d0262)) (q (w 0x30ec0d284ab002a 0x6ac01b881a802b 0x563dc81a5002a 0x128a059cb8109f1) (w 0x2dd4549896b130e 0x1472060c4cf0906 0xedc09a860b0896 0x293a081c0150232))))) (q (q (q (q (w 0x28bc16c4133850a 0x92c5ba8a93001e 0x133c0f2861f0906 0x1a5c2cf82050156) (w 0x182c14a851c82eb 0x158c67b417b876e 0xeac4318a7903b2 0x26e354807d0136)) (q (w 0x2ec1cb80390edd 0x106c2c886ec831f 0x1cdc0d88e5b0c62 0x7cc07b87df0bce) (w 0xb2c4b28c8d1b86 0x204c0b088310732 0x8140ba817b02be 0x24005859f0156))) (q (q (w 0x57e00a84cf0d2e 0x32ba0c8c1bd12e1 0x208c4818d41067a 0x3dc1fe87370836) (w 0x133c1008c8d0346 0x68e00a83f70d2e 0x27ac01c821f0779 0x254400281d7072e)) (q (w 0xb2c20f834f1006 0xcf414c8718800b 0x11bc4818d410b32 0x28c043841b1aea) (w 0x68c0cf800502c2 0x2400a83f7099e 0x5ec4ff851c800b 0x2400580d7076e)))) (q (q (q (w 0x277c446417b802a 0x5426783ab10c6 0x1b0c0bd8804833f 0xac0bd88128347) (w 0x207c40c80050346 0x46408440059036 0x36427b86448213 0x36608c81bd099e)) (q (w 0x4ce235856d0265 0xfb40af85a30135 0x200a04dc819000a 0x20cc40a834f031e) (w 0xb2c361817502f6 0x207c1f6809b02be 0x5400488190016 0x52002c0050b46))) (q (q (w 0x1440d409b8212 0x208a084c085000b 0x1b8c00282010ff2 0x57c516819882bf) (w 0x25ec0c286da82bf 0x208c41285e1158a 0x340e784d500c6 0x4241fb8009002a)) (q (w 0x2a3a0bac0051036 0x5405780e30f1e 0x63e182882482f7 0x73c0318015100a) (w 0x4240ba8009001a 0x2a1a0bac0051036 0x1ddc00241338266 0x4cc08188148333)))))) (q (q (q (q (q (w 0x1f3a081c3ed0c3e 0x5405780e318ba 0x4240cc810281c7 0x24002881b00c6) (w 0x57c419410382ea 0x206c00681030006 0x2152081c009000a 0x6644078a2d060a)) (q (w 0x40c26e835f023e 0x2400284ab1036 0x171c1398103802a 0xb8405f82e28213) (w 0x2e6a08fc0150236 0x220afc4cb0906 0x2449d81758386 0xb2c088811e8333))) (q (q (w 0x46c4598a008223 0xb8c1708019002a 0x31c2a880198596 0x36ac4e941a38206) (w 0x1544459810f111e 0xd1c1ac81030596 0x171c24781750346 0x66604281758332)) (q (w 0x5d42e3887b0205 0x26e0d7809a8347 0x2a4c25184fd128d 0x132c24187cf16ea) (w 0x54409880918b6 0x5d408485c70206 0x249a084c1a30332 0xedc1fb873f02ee)))) (q (q (q (w 0x132c09d8a930906 0x5408481991032 0x20fa084c1a31046 0xc0bac83319e2) (w 0x4242e381030012 0x5dc545881882ef 0x4242e38103009a 0x25fc40241038012)) (q (w 0x154472841098596 0x209422087d082ef 0x18c4118015018e 0x52063c1090012) (w 0x424063881b031e 0x240e1800900c6 0x206a063c819010a 0x10c41983c7175e))) (q (q (w 0x2140048103018e 0x31e0b9881a8087 0x1cca021c0431031 0x2a442098151113a) (w 0x4261a786a9073e 0x54600480330085 0x74c381417390f6 0x289408385cb0eb2)) (q (w 0x152421080390c66 0x155c56f8bdb0e8e 0x316c3e780a50756 0xb2c0a281731026) (w 0x40c0218015101e 0x2960a8825102a2 0x128c07985310125 0x5426586a901c6))))) (q (q (q (w 0xcf45bd40938906 0x204c6a280af151e 0x2182049c80b0126 0x24c4215839f0212) (w 0x1aa41ce834f1722 0x38e02184ab000a 0x5e64680f7002d 0x5c0bd8bd10945)) (q (w 0x323401c811f00ce 0x123c1658399152a 0x10c24180150996 0x54402180a50126) (w 0x5c0268042802f 0x28c54440938012 0x65458740a5823e 0x3ce5588a91077a))) (q (q (w 0x20a426781b10149 0x29616580150fa6 0xe6401c817f01e5 0x1b2079cc8d020e) (w 0x1e2c384881b10da 0xe6401c8a9501e6 0xb2c0488c8d020e 0x29402184ab000a)) (w 0x323454a80171046 0x10c1cc80390126 0x14b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,17114497145),(2,459419944321720360),(3,8412152194057900466201),(4,983093),(5,17114521721),(6,123703179010133),(9,23021104166695510608361989128413549999489372561449),(10,1245237),(11,117110873694248),(12,3468379745208492269596),(14,37479061852532857771360276),(15,7674638256168252850309),(17,12953264180),(18,968391031631585332),(19,64987584768766307017072693),(20,68723839246377),(21,139094663888949),(22,8560320698774942154901),(23,9335065932173967810720),(25,14429438073),(26,5838544903),(27,68725987008537),(28,4161183751),(30,314474551308664991540586905606),(31,999917878961578119),(33,14361731112),(34,76774722600313044916248629),(35,4685765757837814939652),(36,16913006617),(38,7933054781343073214504),(39,70126183936239890450153512),(40,136904298405928),(42,68725986992153),(43,16979255381),(45,16980385985),(46,382828509992763397),(47,9335065933273747882199),(48,9298167925025503092800),(49,139102516093015),(51,554662125221656728397125492789),(52,84121834545192),(53,1134976929448239145),(54,9335065929417402679324),(55,84121834528808),(57,648593671881523241),(59,2040001),(61,26642407428),(62,69827377405997),(63,31133529496658407844020242),(64,68725986828317),(65,572010484829003801),(66,1040471),(67,1040455223410811033),(68,314474552452529779289507725340),(69,74357498236005668642996367),(70,222105711403052),(71,5838954549),(72,572014334193319983),(73,105559626260520),(75,8301827550826086908040),(77,65289927228422720554704936),(78,65289853261297492416692264),(79,2535541386214584808419358486347780),(80,562985691710398512),(81,1139534415481471191),(82,58033125373000455373103144),(83,69823915677937673894011027),(84,9298167936027263213632),(85,127008962699471),(89,684615321202122776),(90,53882311630898),(92,68723033874473),(94,631421359644630158886218031126),(95,25388807397082652425232390),(96,1040455223410860185),(97,1031410636598706216),(98,53332153114689),(99,123153826160725),(100,9298113859840010592280),(101,1139536614907371733),(103,846777895284269108),(104,20770952211764774773787766508134481924),(105,16911966233),(107,1013428126611644569),(108,8302003224200124506152),(109,534855083523211044262629154856),(110,1955580077085764591622),(112,86321931657268),(113,4686035997456568066088),(114,6936804518167793008680),(115,8449581681490282094725),(116,1144050659894157397),(117,66497856856305024539598900),(118,117108525670452),(119,1121531562514907176),(120,1783494176009527342),(122,1135012671898640540),(124,1144051203006005272),(125,2040039),(128,72240106916522970995294248),(129,15502581800),(133,1013428127551135879),(134,609131789255712106652380577924),(136,3210111804183066935319),(140,106115288473640),(142,68727664771117),(143,25389656059914327735590918),(144,139102583955577),(145,67076786659347),(147,532505),(148,70126183868681498664402984),(149,3209967671400791711748),(150,563017030140862524),(151,1581176),(152,9408879935014976536617),(153,1148545463832322273),(154,1013427026496037017),(157,65289927318514504312086568),(159,1139538264443289764),(160,9335174025162966868152),(161,4501284810151336230941),(163,7896165816038547464220),(164,9335016339795132284992),(165,9187586560124268249128),(166,122607560253492),(168,8456151080),(169,1139536064412590180),(170,4649138019455497584704),(171,68726725247027),(172,1013416029232005144),(173,7896071222853985009728),(174,8265096177419094245429),(175,8523395679382884524182),(176,1134976383652405334),(177,69521167682613175105888309),(178,864760405808562240),(179,9150598488138068787264),(180,14362312789),(182,1008875593884500054),(183,1139536612423925800),(186,1144031967324389473),(187,6510272582),(190,69827377504309),(191,69823350874157),(192,1148557008570081332),(193,309512818251381413798393987076),(196,1148544913942167745),(197,69823350833181),(198,9335092958719668576469),(200,1013428127954116761),(201,76473081517835373267820585),(206,139102583201876),(207,74357239909522240672079925),(208,292768063391244305),(211,15033425945),(214,66498484090637877402304657),(217,14363033724),(218,1139528367697019001),(220,16980123744),(224,16979329088),(225,8456708182),(226,702630819223224348),(231,116556689252436),(237,4612235514763444789325),(238,1071984268623224872),(241,6308945958),(243,123709421158521),(245,125905155432500),(247,1026915284114505769),(248,8560118003803140194344),(253,140195182403647),(255,140204712927447),(257,52896666505286962776145960),(258,1108012517094187048),(259,127008962617540),(262,1116998273119723561),(275,584377824689692690899568074804),(278,3837161480654241898502),(281,4095636603756207259692),(284,8560118009300832780328),(286,314473645979548504753575411756),(288,8560118009300698333224),(296,8523620417),(302,4686036000757518966806),(303,77078356160950272977076413),(317,574473395282612384192801513524),(329,1135023664799686749),(331,1144053407936053374),(334,828752501658509364),(335,68010047175511386971242548),(337,9335065929421228744756),(338,47830702170132),(340,8560320694376492990597),(341,2361444477154332344336),(342,106114751782952),(343,8560118008750942519336),(346,12483698833),(353,8449577176787116400692),(355,67103352950395507575676969),(361,468430989652492329),(362,12550823988),(363,12013690932),(366,1013430326977044532),(372,7674638238024767217726),(373,103914653884478),(377,828760198978109492),(378,846774597487591476),(379,846777896022474804),(385,106115287646248),(387,136902151184436),(388,101715093651496),(389,136901613223976),(390,136901614051380),(391,17046675553),(396,8523358233),(397,2140020493476518051844),(404,35737685008388),(405,572014334193737775),(408,12952436760),(411,76776087812551869449257115),(412,9408852906269581377696),(420,1139537163924963430),(427,1819487788119474205),(432,11327797442410331555254121133047154339623584546822),(433,37478951172067865758367772),(437,103916399468596),(438,139100906020916),(439,572025877857533981),(440,106115557072948),(441,106115556941876),(445,66526561099861),(446,70126146885093315647807548),(448,139100905775156),(450,126452360355865),(457,572025876515348512),(470,454910295165779973),(473,7859182271294428389428),(475,12953460776),(477,869295894897680544),(483,9371959417022582866041),(484,125905154768936),(485,1144000075648450588),(486,76473007694820935024934952),(488,26296276637646806627688466),(494,136904835899432),(496,802221719300356454291347898377),(498,1044961021927202980),(499,8302007727800557142149),(500,15638241320),(501,9408852893623250985012),(506,563017030140936269),(517,136904298405940),(519,1031448572635545640),(520,12839492374438441771036),(521,224308895670348),(523,70126147164355527891656745),(530,68727664648261),(532,9408852906269715611783),(536,74357461333502623306121256),(541,4686036001857030864941),(547,47834259382294),(558,2039910),(559,8523395679382884892825),(564,1139533865389334624),(566,136903694680104),(573,1148554808673902644),(579,1783449644446171140),(582,138548934615069),(586,7121298999746991915048),(594,12483698728),(598,571992890830880815),(599,314474552673922236670552981580),(605,574473397053855650222317936692),(606,9076816018191838306356),(608,9076770979995400216723),(624,1031448023484866600),(630,1013398437112283152),(643,1139537714687410369),(648,22541666271249),(650,37782363340203724858834988),(655,65289853400911829846237224),(657,74357424381469331945603206),(666,8523726873),(669,66801047699485813583093813),(671,40878466961410820707698436323297886343),(675,53332421566486),(676,572010485097168925),(681,628941248031092350388593606804),(686,1824013929413140486),(691,572017632728326185),(705,4381532826993512873827626817757222),(706,74357239909522245437104278),(707,9187509990130280988712),(718,70126183868674899044253736),(723,4630945797),(726,17047216301),(731,37782141835142058941251602),(733,1139534415212847257),(737,140204444155944),(741,238716071434231814),(745,76473339781261803480842292),(750,1013431976244813977),(751,1842040971433844782),(766,1148541614467752086),(770,127008961830981),(775,9408852910117871952025),(780,1148544913673560104),(795,4686036000755103023164),(804,9372081023002708713513),(805,35738289086493),(810,7896161332229927927872),(813,1139547610292166869),(853,68725987008541),(864,46733271146525),(866,1130504672546816052),(877,8302016736649616670880),(891,140203706269886),(893,53332153114644),(895,8523137049),(897,218254266122244),(898,17593863946245),(900,222652312633348),(901,224851335888900),(902,69826370846742),(906,6308945939),(918,217707194990636),(919,129757876101316),(923,9076811514592278274198),(924,119686054439279543999332385),(927,139102919524565),(932,1013398437112578076),(935,3252551),(936,3318087),(937,139103724937380),(938,37480242601799905253564444),(941,224307217989731),(945,4685941425713019625513),(947,4021840617514677665836),(949,1783494178157273166),(955,5839003701),(959,549710667369640007405794762793),(962,33551454981403057256972292),(968,125352446599209),(973,8560320691626237272116),(979,1013428127953821748),(985,8389140505),(986,999917878962077875),(1009,562985691106394148),(1017,1787975784867209222),(1018,50583239294995),(1024,126457864577158),(1025,68723839246356),(1071,4362567709),(1072,69827377741886),(1073,8523849822),(1078,55531041890309),(1085,8523849825),(1086,38385534833790349327089670),(1087,47830903496724),(1088,140203706269907),(1089,18135842856281025699545094),(1090,8254898198),(1092,6510272577),(1093,9335174023513430990996),(1094,4161183766),(1095,5838979125),(1097,4362412049),(1102,563017027993190445),(1103,1013430327111753888),(1104,10134478901),(1105,16912474209),(1106,119305065365528),(1108,119307280253024),(1109,279247368904425476),(1110,140204712886460),(1112,14966317181),(1116,572025876515258397),(1118,119307280056404),(1119,119307280056406),(1121,562985691710398505),(1122,2039872),(1125,126459139006569),(1130,3557064724),(1132,117108257234996),(1135,12885696599),(1136,3320765255823988736044),(1142,35738289020960),(1145,990910129816936500),(1146,8523235353),(1149,10133946421),(1151,9335025395928627650713),(1153,139103322087612),(1159,139103053717710),(1160,67625804152854),(1162,725165861937872960),(1164,9408974489714014150812),(1170,1013430876934512785),(1175,1139528367697559616),(1176,69827377725500),(1177,9187433413538822389784),(1178,69823350849574),(1180,53332488675393),(1182,47832111587335),(1183,69823350833184),(1187,69825498677277),(1188,9371513496330056687701),(1189,139100905914420),(1190,69827377741889),(1192,4026966052),(1194,563007134804353069),(1195,4161183782),(1198,4095636594410358423596),(1202,69823350874150),(1203,1139528367697231896),(1205,8523409190731657134287),(1208,123709488275616),(1212,563017029335293981),(1215,5839003698),(1218,10133946406),(1219,123709890928846),(1221,69827377856604),(1225,9298230997419579277484),(1228,572013781887393833),(1230,127008962355252),(1235,130300517498972),(1242,1013427027905290373),(1243,1139538264443338916),(1247,563017030409134125),(1250,46733606690845),(1251,56629009915929),(1253,122602056810528),(1254,22542136057863),(1255,56630687834153),(1256,9334881261495541506100),(1257,3557081110),(1258,35738288988177),(1259,1121523864993734708),(1264,968391031027605556),(1265,8449437545956878884916),(1272,1022420481855488052),(1273,5152266893807543788071336395907125),(1278,1022418281489924148),(1284,564567156693471044645457993780),(1285,1148524020200898612),(1288,1026939476591665204),(1290,572010483352567837),(1294,968358592548855860),(1295,623989487689483388551901184148),(1299,12684107805),(1300,136903627317300),(1301,7969822193993922060423),(1305,1013428677844263072),(1306,8302021240249377882269),(1307,7969822190145161576581),(1308,1013430876934185105),(1310,9335065929424986906676),(1311,126451958226985),(1312,139105000005820),(1313,9076843046387410083975),(1314,1121531562716307508),(1318,1139536614906896436),(1322,9335065929974206136480),(1327,136904567349461),(1329,74659729681894428019818548),(1335,8523620377),(1336,563003285104205849),(1340,69827377872958),(1342,9298194926832661831741),(1343,138548934615101),(1349,8523538485),(1351,4026966036),(1352,69823350931488),(1353,117108257235078),(1354,69823350874141),(1357,1013430876934242449),(1361,8389140509),(1364,8302025744948584366240),(1369,1044961022799355956),(1371,1946361864),(1374,60480052568105),(1376,8523595801),(1377,140204444524760),(1382,4160954387),(1383,106115557081140),(1394,136904567357655),(1409,572024229395554336),(1412,1139547610292060348),(1421,136904567431383),(1427,468396903785209861),(1429,121508518396059),(1431,1031444175731146949),(1433,69827377766462),(1438,292768064666509353),(1443,8412688192243149996164),(1444,38388006922695450907066412),(1445,139103590383803),(1446,56629009915926),(1447,571992889958408224),(1450,4362387481),(1454,3355779079),(1459,69825900912665),(1460,1112490274037334068),(1461,8523395679932774531204),(1462,74357239927539943622254739),(1464,6510092348),(1466,8523368657784918974599),(1469,1139534415213011132),(1472,8322211925),(1473,56629211316271),(1477,8523368657784918950023),(1483,828752501322186803),(1494,1121522216397635737),(1499,136904567357624),(1501,69822545518633),(1503,123710025162956),(1504,7969822190145161560199),(1509,129757876101284),(1510,495453140527947798),(1514,140204444524728),(1517,8523620411),(1521,1148557009912316117),(1526,81917106159640),(1529,8523849838),(1533,436900846203306001),(1534,1144000075715584033),(1543,71335183677961896652873934),(1545,136904567095422),(1548,130304812507261),(1550,9076770979996205965462),(1553,702645111263600673),(1562,67076786634805),(1579,572025878663061569),(1581,1139528917520195737),(1582,68723033743380),(1588,292768064666312729),(1589,17046675543),(1599,7969714099905477402633),(1607,9076798003793396162695),(1608,140204712960188),(1621,1121515609998917656),(1627,140204712960220),(1632,1139548160517439581),(1633,1035953266741813289),(1634,562985691710398496),(1643,2535603286540910613948541442342918),(1655,47834259144711),(1664,68723839320093),(1703,15101280465),(1704,55528894308372),(1706,68725181423645),(1711,9335047902374241239068),(1715,1139547610292060344),(1716,47833453633555),(1720,47830433693704),(1722,139103322218702),(1727,118207768879236),(1730,5838782483),(1731,563017029335531597),(1750,69825901010991),(1764,9999654948),(1765,140203236565158),(1767,56629010014249),(1777,51682885287961),(1782,56628405936150),(1783,69825297104934),(1786,468429893160902701),(1787,1842007985816510510),(1789,122604069830694),(1794,572025878662881333),(1797,65289853441461269392728214),(1804,3837377684775725506565),(1811,69825901010985),(1812,1071986468787191953),(1824,98531291680769657035685929),(1826,69825498636373),(1835,1008875041846894657),(1845,468400752277233669),(1847,292763115857453076),(1848,69825297096763),(1849,140203236565190),(1855,46732801286149),(1869,12027628455864977121286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2754804 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1d246af8a331551 0x3ce40584cf0146 0x5bc384886d1019 0x172c19e8357038e) (w 0xe408380f30d82 0x5440983ab05fa 0x12ac00282cb0122 0x5c05288070086)) (q (w 0x6c401740918126 0x133c0e2802f8a6e 0x5940b0816d138a 0x2c00a80911066) (w 0x12ac04980170012 0xfa42df40918086 0x19e4308880d038e 0x67c4c583ad11aa))) (q (q (w 0x11dc28a807b0fe6 0x335c61a834701e2 0x29e42b181070b9e 0x218c17e89570072) (w 0x10c03e82cb0756 0x201c40586a91b5a 0x24c002801701c6 0xe602180910956)) (q (w 0x2844aa807b0e71 0xe5c03f82fd198a 0x2ec1658b83069e 0x20cc0b28803019a) (w 0x24c00280910072 0x10c00584ab002e 0x1b440d40178012 0x94400285f31046)))) (q (q (q (w 0x2400b80430956 0x3814002c805152a 0x2094402800501c6 0x1600480430016) (w 0x13cc1968a41143d 0x128c5a380ad1656 0x382c291800f0cfa 0x1bac07b86a70a3e)) (q (w 0x40c1d5855705fa 0x46424185770596 0x134265813b1526 0x1400a80090086) (w 0x10c04d8014802f 0x5e00b81508073 0x1363eb85bb0fbd 0xae1da802b1045))) (q (q (w 0x6f44bc8971102d 0x22fc01c881b0fa2 0x1aa400a80430956 0x35540e2402b8056) (w 0x133c06c80391066 0x5c015815502da 0x10c00584ab002a 0x1600283b50012)) (q (w 0x5e0028ded101d 0x201a015c2511009 0x27cc5b8403984a2 0xac0b2815d0906) (w 0x2400584ab002a 0x104405a87548057 0x11f43fa875b092e 0x39fc3f980471aa2))))) (q (q (q (q (w 0x37dc39688290eda 0x7dc59e833f00ce 0x26641cc817d152a 0xb2c0bf89651776) (w 0x12ac00a816d1016 0x112021c009000a 0xac26580270072 0x2400580150086)) (q (w 0x1414d84ac8057 0xe60028e6f1106 0x44c00780110651 0x1a6410681391782) (w 0x6c42678009000a 0x1eb2008c0150056 0x106c52a80051126 0x4f4032803f0aca))) (q (q (w 0x6c42678699041a 0xe419e81150216 0x39bc0078031007a 0x35406f8009000a) (w 0xac00880af002a 0x224c03287ae8063 0x1434c820d027a 0xac0d884cf0016)) (q (w 0x35406f800f022a 0x2401880150022 0x7346e481388023 0xe7c4ea832909da) (w 0x23ec0028015152a 0x1434c820d073e 0xac00a84cf0012 0x7141a6885e8063)))) (q (q (q (w 0x4400484ab0062 0x1514738887c8023 0x2bc5b58a8f11aa 0x41c4078139146e) (w 0x2d7417e8dcf01ee 0x1a6410682cb0756 0x205400a802b099e 0x24002800b0022)) (q (w 0xac0088577122a 0xd140a1402b802a 0x8b4083887d0d62 0xb2c1d58b5d05fa) (w 0x2c40a8031800a 0x4401587cf0012 0x120c5c58a3e8023 0x5408a80050012))) (q (q (w 0xe612881c28057 0xf600484ab1036 0x1e440e1819300d5 0x24255803d147e) (w 0x464028011000a 0x240b68e271085 0xc43ed403d800a 0x10e7138004807f)) (q (w 0x214c4168d550fb5 0x23fc021803e808f 0x58a01fc0150906 0xfa021c0051c4e) (w 0x16ec01e80430996 0x4425580150c92 0xfe00480050016 0xb4c1d381c90b95)))))) (q (q (q (q (q (w 0x373c62d81c516ba 0x55442a8161008a 0xed42558015007e 0x24002800b0022) (w 0x64401e403f8596 0x44255801510f6 0x389c0234065807e 0x54021803d01ae)) (q (w 0x1b0c00280110956 0x215201ec065007e 0xfc05c803d05a6 0xf600480050016) (w 0x1a5c60e855302bd 0x132c2418b751526 0x10e01887de807f 0xf4004800b007d))) (q (q (w 0x15dc450803f802a 0x117c5fe89ca808f 0x128c27e890f07fa 0x12ac023816118b6) (w 0x2dd454980090016 0x54265803d0906 0x11e004800b061e 0xc403980130099)) (q (w 0x106c09b83e70a5a 0xfc2b281bd0b76 0x1a5c0028c1d02be 0xf42418b751526) (w 0x240aa80150996 0x11c2558011076a 0xed425581551142 0x4e02380090022)))) (q (q (q (w 0x57a01fc7370db5 0x4c00a803d1162 0x26d444f841a8027 0x4e4508012809b) (w 0x440de8697007d 0x54265848312d6 0xfc0268d7e807f 0x4c0b681bd12d6)) (q (w 0xf400480110956 0x11c24180150996 0x41c1b0811e8027 0x21ec5ed801d111a) (w 0x46c01883ab16ba 0x145dd82cb002a 0xed40058045003b 0x4c00480270022))) (q (q (w 0x10c06b8846804f 0xed40048155002a 0x4201ec4ab0022 0x9c01e80270372) (w 0x158c03d876a807b 0x2d74431888d0306 0x20a45dd8e7f0756 0x1405c82cb1092)) (q (w 0xc406b87d2807f 0x2400580151066 0x13f40c140318022 0x2eec2a28b5d0b26) (w 0x39fc06b81c50796 0xb2c25580311aaa 0x440de80050172 0x9c01e803f099e))))) (q (q (q (q (w 0x54004800b0026 0x132c39f8c0e8027 0x2ac2cf861b0a0e 0x105c0538b2e804f) (w 0x132c01580e7001e 0x2ac2cf85f1002a 0x240098a3f0f22 0x35c063402b800a)) (q (w 0x208c35489790fa2 0x17c451f8791004e 0x12ac0e180150022 0x14009802b102e) (w 0x94400e40118012 0x440ad80088027 0x22b4128883e803b 0x4d423440278022))) (q (q (w 0x14ec41e8147004e 0x2cf44bf864b067a 0x440028015072e 0x83400e82cb0012) (w 0x2424780050d32 0x9e2478012803b 0x254446a80dd06c1 0x15441d3871507a2)) (q (w 0x5408d888f011e 0x2d7440c82cb000a 0xb2c24780050022 0x208a015c01d076a) (w 0x741da802b0292 0x202200ec0090022 0xa600280110052 0x27c1078e410965)))) (q (q (q (w 0x1d442a68ded13a6 0x23400c80bf039a 0xd3c40187e30102 0x2e400a811b1186) (w 0x6600282cb127a 0x19bc40685a70b61 0x12c473980d107a2 0xe9c00b83f30e2a)) (q (w 0x5dc04785510d56 0x5408d888f021e 0x140148019102a 0x5e013848f003a) (w 0x1a6410681350f9d 0x5440d80050012 0x8b405b83d08033 0x23c1d3801918ba))) (q (q (w 0x1ddc165893d111e 0x7400280170052 0x660088818802f 0xaac470819717f5) (w 0x19ac2db8e6b07ea 0x151c25887150636 0x23c2a883a713a6 0x1405c888f021e)) (q (w 0x1772013c3b50032 0x9c40d80151162 0x177430788248053 0xa4013881b002a) (w 0x254200ac01d002e 0x21f418d81531bea 0xd2408386690a0e 0x373c4ab888d0dd6))))))) (q (q (q (q (q (q (w 0x2f6c2ab8e7f125e 0x2d7400982510756 0xa5c40d82cb000a 0x5400180111046) (w 0x21ec0ba40138012 0x4c00480030022 0x62009c0151036 0x4c1e380179516)) (q (w 0x2400880150006 0x6ec23983388027 0x440ce401589aa 0x228c00ec48f0012) (w 0x20408889d2804f 0x372c40281f3069e 0x28fc01388250312 0x208c00c848f0022))) (q (q (w 0x140048013003a 0x154405e81e2804f 0x18ec00c810f111e 0x9c6618017104a) (w 0x5e00480050026 0x208c51f813118d5 0x140048013003a 0x4400b881b0032)) (q (w 0x1400480130f22 0x361c257881a802f 0x11e4006837b0d52 0x6cc40c8817104a) (w 0xc00280130bee 0x160088009002e 0xfa418489fd136d 0x1dfa004c0050792)))) (q (q (q (w 0x7e42c140118a8a 0x155c6f740138732 0x209440f839903f2 0x251c3e740178016) (w 0x6340048017102a 0x13f462d802311b2 0x2c41188f30a4e 0x2da40864009800a)) (q (w 0x23641e48309013a 0x1416184830996 0x21240098842802f 0x132c0c680091016) (w 0x5c0058527147a 0x8c41188f3121e 0x13040074009800a 0x6634b8b7507fa))) (q (q (w 0x208400ec0051451 0x48441140098012 0x142c340278012 0xae44488188053) (w 0xac40d888b1041 0x9c402800511b2 0x1401188230012 0x9e00284bc8013)) (q (w 0x8142078b2f0496 0x1a5c2cf899d0156 0x243dc402b800a 0x32c0d388248013) (w 0x48441180090016 0xc2c0a540319046 0xf62648691000a 0x297c018c0311041))))) (q (q (q (q (w 0xf241f4813e807f 0x116c4874043800a 0x324465b8be304be 0x116346861b0c0e) (w 0x2d2a023c0831035 0x2012026c00506da 0x181c0a08307008e 0x206400480050cb6)) (q (w 0x264118031007e 0x3ba01fc0451049 0xfa022c0050616 0x2601888230012) (w 0x106c00784ef191d 0x23cc1618b69053a 0x236418480170996 0x1ee400bc0050792))) (q (q (w 0x20641e483e907ca 0x9400b4031800a 0x6fc1014017800a 0x1e6c11c81290482) (w 0xac1f483b712e2 0x1418180170792 0x30c5598388802f 0xbcc16a800507d2)) (q (w 0x236418489fd05ee 0x961e480090d86 0x22015c0850061 0xc640283991666) (w 0x1dfc42187a714f9 0x1b0c43089310a8a 0x2cba01fc0050732 0x2dd400780a70032)))) (q (q (q (w 0xb0c4f084cb0906 0xd544984019800a 0x21143d387dd00cb 0x23cc27e8019007e) (w 0x206400280090996 0x21440280310056 0x1419840198f72 0x9200cc0190057)) (q (w 0x237a012c0050046 0x640e180050046 0x54449879e8063 0x20940028023100a) (w 0x9400c80311036 0x206a00ac7b91042 0x6600481c310f6 0x2ada012c3030765))) (q (q (w 0x14012403180a6 0x6401b8008804b 0x2bc5cb4019802a 0x14c0f98d7105fe) (w 0xfa41db82410472 0x1418181050792 0x6600c881a807f 0xe643e88a7f18d1)) (q (w 0x1b0c40c81c30f4e 0x2012033c0050012 0x640338819002e 0xfc0244017802a) (w 0x5400b80090d86 0x1bcc1568100802f 0x1b145b48acf1232 0x494057805305ee)))))) (q (q (q (q (q (w 0x1f443cf819b10fe 0x2014181802507d6 0x660028105104a 0x253200bc0171041) (w 0x1aa45a78393047a 0xfe3d98008804b 0x1f4440d87a71031 0xfc00a4049800a)) (q (w 0x35a42238e9a807f 0x1d3c38184811b0a 0x108c3b34067820a 0x29bc024406b823a) (w 0x1ac4c540498386 0x2c0c2898a710a92 0x24943cf406b8d52 0x131c4c380fd0a22))) (q (q (w 0x2ac024806b1036 0x70c40285a3070a 0x122004c0091032 0x5c00a8009030e) (w 0x1260428009807e 0x2d345e681fb1bc5 0x62451f881f03f2 0x4142558825100a)) (q (w 0x54004803f002e 0x2b94004c8210092 0x242478cab1032 0xf407d8384802b) (w 0x2b0c41240178012 0x5c00484c9007b 0xc2c1ee86a4802f 0x206201fc0050012)))) (q (q (q (w 0x1ee200ac015002e 0x304a00bc0090052 0x11c00280090616 0xfc2698017002a) (w 0x21400a40178012 0x5401e8008802b 0x1a6424788a4802b 0x2d5200ac009002a)) (q (w 0x5c00a802983f2 0x2200ac00908ba 0x89a004c015118a 0xefa00ac0051982) (w 0x5419e83811846 0x1430d89b70cfe 0x5e13d898a802b 0x5441180c906fa))) (q (q (w 0x1eec00187c90732 0xf2400483090f8a 0x167200ac00507d2 0xdf201ec00f00de) (w 0x208201fc7e106aa 0x4443040478006 0x2440b40118732 0xe601c88208093)) (q (w 0x201c05480170259 0x1435485770012 0x140118804802f 0xe601c87b900d7) (w 0x1b63e280231021 0x27c403482af1295 0xfa43a989b7007a 0x1be00283c9053a))))) (q (q (q (q (w 0xa4c62b803f1065 0x54061806f1046 0x2400183c907d2 0x6ca00ac0050072) (w 0xfe255800918ae 0x2214223855d0119 0x4ac488835319de 0x6c36486d102ae)) (q (w 0x215439786fb0c22 0x20424985f707b2 0x252441184790002 0x5401f81b51066) (w 0xe400480030956 0x315c0594001800a 0x2400180010f92 0x31441740018072))) (q (q (w 0x600080390012 0x17c449783c9002d 0xc40a84ab0caa 0x2401188071702) (w 0x18144074015800a 0x542fb84931316 0x11e400188150caa 0x15dc40380611702)) (q (w 0x242558023125e 0x401c87b9000a 0x6002800100da 0x240018a6f1065) (w 0x5e5378000802b 0x24001805510b5 0x6c02b81c28037 0x60008015002e)))) (q (q (q (w 0xcf400289a7044d 0x1435483c91262 0x5e25d82f6802b 0xf2400483730606) (w 0x208200dc00507d2 0x60441d40018002 0x244178b8110ae 0x24cc6b34039800a)) (q (w 0xfe00288230012 0x1edc3e48a150f61 0x74522833d0702 0x243038b090302) (w 0x206441180050d22 0xfe000803f1702 0x2f54722893901f1 0x206401f80490a16))) (q (q (w 0x4186860713ae 0x1f4201fc7b9000a 0xcf41c08825142a 0x244118b090302) (w 0x1240028b811032 0x20643488a45100a 0x1430380491702 0x5441240558002)) (q (w 0x181c18585c30a16 0x207a00ac0050092 0x54014c0fb0052 0x401f8055118a) (w 0x1400480168003 0x18fc2e981b2802b 0x24411804d0496 0x1ba00bc005133a)))))))) (q (q (q (q (q (q (q (w 0xf3201fc0050612 0x1efc0218d7508d6 0xfe0028001007e 0xdc2026c00505e5) (w 0x140764055800a 0x18600282d680af 0xdaa036c00505a9 0x140f5406f800a)) (q (w 0x1f6002838080e7 0x282203fc00513c5 0x145084081800a 0x23600283628107) (w 0x282a003c005000d 0x1450e408f800a 0x24e0028a4c8123 0x1e9a04dc00514c5))) (q (q (w 0x145f6409d800a 0x286002840a813f 0xb72052c0051339 0x1418640a7800a) (w 0x2b600280e08153 0x2742057c00506e5 0x1418540b3800a 0x2de00283c8816b)) (q (w 0xc22011c0050045 0x1418140b9800a 0x2f600280ce8177 0x11ea05fc0050545) (w 0x1414e40c5800a 0x30e00280c2818f 0x1252064c00501c9 0x1414f40cb800a)))) (q (q (q (w 0x33e00282f4819b 0x602068c0050799 0x1421840d5800a 0x36600280ea81af) (w 0x208a002c0050299 0x23b4046403f807e 0xbec16881791522 0xe646f786350602)) (q (w 0x1efc011880b0ace 0x208c000814f0126 0x2082046c03f03f2 0x7440d84cf0026) (w 0x40248b811032 0x37ec1634093807e 0x202c2fb84cf0756 0x206400e80931022))) (q (q (w 0x1245c080010046 0x38a2049c03f03f2 0x6840c587950532 0x1edc1cc85670c62) (w 0x24c3df87b102b2 0x208c000861b011a 0x70c42c403f807e 0x2e0440c801d01aa)) (q (w 0x259c0ff87c8811b 0x4004808d0f7e 0xfe01f80491046 0x26c01686850b09) (w 0x13c00484cf1456 0xf403481f10096 0xb605b80b9018e 0xb440c800d1041))))) (q (q (q (q (w 0x1b4026881b00a2 0xf40348241094a 0x171c00080b9018e 0x1243dc83e9016e) (w 0x2d404d8044805b 0x116000881a807b 0x133c25580130385 0x17dc45882c68097)) (q (w 0x12ac011804b02ca 0x1464032404b899e 0x740258820809b 0x109459384988097) (w 0x14543968b490e06 0x48c33982d10076 0x173449a8301113a 0x159c3b186350c66))) (q (q (w 0xf1c0b386a90732 0x7e434c80030bee 0x20840548bb68077 0x8c01d80011152) (w 0xb4022804b0012 0x2eb2000c049007e 0x43dc402d8152 0x5e00b881e8003)) (q (w 0x215409482991171 0x5406b80f50fb6 0xfa405c80c30136 0x8c3618009016e) (w 0xd0c1a98232807f 0x12e31b886114f2 0x2b41108c7f0601 0x29f414d81f50362)))) (q (q (q (w 0x1b0c51f86370096 0x2db420d404f8732 0x7c5218079001e 0x1a5c2678097012a) (w 0x22c00fc4730362 0x1a5c14c82a70f3e 0x81c21981ac80a3 0xad4013806f0836)) (q (w 0x22c0ca879f003e 0x1a5c05585fb0b3e 0x167c028893f015a 0x1f4200fc0ab0bf6) (w 0x13c00f8a7f06de 0xc01f84cf0d86 0x402280170012 0x12400681c30092))) (q (q (w 0x20640118805008a 0x360248045001a 0x1a5c0078d7f0a7d 0x1cc51a82a8803f) (w 0x2ac0d885fb099e 0x2442458336807f 0x2b401f801f00c2 0x216402687dd0362)) (q (w 0x167c2fd86970266 0x2c6c26788511022 0x3a200fc0230d86 0xb442885fb0266) (w 0x12400b801f1032 0x1ee400680450002 0x3603d88aa8003 0x10c6ba846b01a1)))))) (q (q (q (q (q (w 0x1874013841a802f 0x1a5c1028bcb0496 0x21442cf80a50156 0xe644e3401f816e) (w 0x70c01c8858804f 0x1ecc58d84ab0632 0x79a016c001008a 0xc641e340398012)) (q (w 0x402280090006 0x2401e402d805a 0xf641083e9016e 0xb401e80291041) (w 0xa3c11c40298002 0x2ec1db81dd0252 0x90401887de805b 0x204c05d83b70036))) (q (q (w 0x197a00dc3e9016e 0x2ec1db80151832 0x2dc53c8631100a 0x5c00d83ab07d2) (w 0x209400080450052 0x1fa00ac0090006 0x1c42c687b50042 0x1041dd84731002)) (q (w 0x9040948bbf005a 0xedc27085c70472 0x54408801f0176 0x408d80b707d2) (w 0x560228b1b0052 0x7dc0fa85630f09 0x2b0402e870d159a 0x5e07e83ab0dfe)))) (q (q (q (w 0x6e0008b670029 0x5400d80170091 0x2c6c41080330002 0x23140b34001808a) (w 0x11401c812f0012 0x2082000c0010052 0x208a004c7b90142 0x73c41740158382)) (q (w 0x6c406d80cc802f 0x940bc825c8037 0x2014128881a803f 0x84537802a8043) (w 0x440e40219036 0x7e44c284be8053 0x27343828066805b 0x2d42364031820a))) (q (q (w 0x2dec17589708067 0x17cc0ed40399032 0x104c2ef8088807b 0x842bb8d010ab6) (w 0x29e4319803d10c2 0x123c2f9803f8656 0x4d2020c6a90732 0x2743de80438172)) (q (w 0x1f6c06087d4808b 0x1043dc8aa30093 0x1ec2020c021008a 0x10441140458092) (w 0x8401483990072 0x17e41cc803e8083 0x33a01fc0290d52 0x24d40e380570592))))) (q (q (q (q (w 0xd540fa821d008a 0x18dc02583b9067a 0x17e44df803f004a 0xe441186a90082) (w 0x123c01480210732 0x17c002816a804b 0x1f405980ad0362 0x1626780b90a6e)) (q (w 0x2f420d810b001d 0x28c05c89030192 0x35d454d400f899e 0x6140ca8a330f2e) (w 0x3c19e885f077e 0x841cc8005099e 0xba002c8230f72 0x289c3cb400f899e))) (q (q (w 0x35d420d8a391206 0x28c4ea881f010e 0x1cb2007c00f099e 0xd441a0829b001a) (w 0x361cc885f0316 0x842678013001d 0x19a4174400f8732 0xf7c70c81d10b66)) (q (w 0x1ec40c5800d0532 0x27543ca80bf08e6 0x1eec01085f90732 0x940148005001e) (w 0x1f42002c8191046 0x205c026809f0036 0x9401084cf0172 0xf4470400d800a)))) (q (q (q (w 0x360068818801f 0x44009c01f1299 0xa400286a9137e 0x460068021099e) (w 0xed4010803b0025 0x3400286a9137e 0x9400888270052 0x1ac01080090f72)) (q (w 0x1542d680ca800b 0x1600287b8801b 0x15dc00a4011824e 0x6e00880210027) (w 0xb4421d800f12b9 0x158c2ad827d0ce2 0x14d443186ff11ea 0x1400d86a90052))) (q (q (w 0x18c45f98012801f 0x16c1db800d1326 0x17c401086e3100a 0xa400785f90002) (w 0x207a006c8210022 0x3ec00288c5004e 0x8400684cd0066 0xf82002c0851032)) (q (w 0x9940f7400d838e 0x15c0b880d9019e 0x14c404086890002 0x3e00081b7015e) (w 0x2092008c0050385 0x22240084013800a 0x206c02187d08037 0x1ee400980030036))))))) (q (q (q (q (q (w 0x18c55188228037 0x4c008801b0006 0x4a001c821024e 0xc008c0b50b86) (w 0xaa00dc8050007 0x18c00d8823006e 0x5c009800b1032 0x3200fc821000a)) (q (w 0x2c438580190e96 0x1e7c1528059006a 0x494465881f0fa2 0x6140db81bf01fe) (w 0xac40d881d0c32 0x7c00d80bb011e 0x4c005881900c6 0x400280170006))) (q (q (w 0x123c02340039042 0xe00880030026 0x237c40c800b1041 0x36015881b0026) (w 0x1a6445280c50f71 0xce2006c013001a 0x4605381b11a9e 0x20140ce848d0fa1)) (q (w 0x15dc45e80110046 0x24009800b001a 0x3640b87b9001a 0xd744aa807504b5) (w 0x4604c86150396 0x6740e180371045 0x206c009800d0016 0x22240034017800a)))) (q (q (q (w 0x3446280010006 0x5e00b88211036 0x2e005819d01a5 0x120c2fe8429022d) (w 0x6600084d30106 0x6440c89cf0005 0x46c005882108ba 0x2e00b8013001a)) (q (w 0x121c23982c50021 0xc4382879f00a6 0x20740c38511156e 0x460008003020a) (w 0x144400881bf0f3d 0x70c3c887d1020a 0x201400a8821001e 0x15dc006800b118a))) (q (q (w 0x140008003002e 0x2e2478005902e 0x2e00580470025 0x1ee2006c9c70005) (w 0x4001881b000e 0x600584ab003a 0x1bdc440838d0059 0x18c455e40078006)) (q (w 0x1174001856b000e 0x426686910052 0x2062000c00b0026 0x1400081691cae) (w 0xe5c0064001900a 0x2c00086990012 0x201400580fb103e 0x403b800a8003))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h36 h44 h58 h59 h64 h91 h100 h120 h122 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2754804 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4048,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z959 u17 17),Z1810,(R u120 Z2678 120)⟩,⟨Z300,(R u21 Z1144 21),(R u57 Z2080 57),(R u121 Z2940 121)⟩,⟨(R u27 Z520 27),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2332,Z3319⟩,⟨(R u15 Z744 15),Z1545,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3817⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4111 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1014 u28 28) u148 148),(R u37 Z1907 37),(R u120 Z2793 120)⟩,⟨(R u1 Z420 1),Z1193,(R Z2164 u122 122),(R (R Z3101 u122 122) u128 128)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u21 Z1452 21),Z2356,Z3495⟩,⟨Z791,(R u27 (R u15 Z1565 15) 27),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3907⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4133,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1041,(R u37 Z1959 37),(R u120 Z2840 120)⟩,⟨Z473,(R u120 Z1226 120),Z2220,(R Z3155 u117 117)⟩,⟨(R u15 Z619 15),Z1503,Z2379,Z3632⟩,⟨(R Z824 u79 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2591 u122 122),Z3932⟩⟩,⟨⟨(R Z163 u36 36),(R u85 Z1106 85),Z2009,(R u120 Z2908 120)⟩,⟨Z497,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2274 u100 100),(R (R Z3210 u122 122) u128 128)⟩,⟨Z711,Z1524,(R u15 Z2401 15),Z3689⟩,⟨Z923,(R (R Z1734 u33 33) u36 36),Z2636,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4069,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z983 u81 81) u91 91),(R (R Z1814 u97 97) u100 100),(R u120 Z2686 120)⟩,⟨(R (R Z348 u69 69) u79 79),(R u85 Z1159 85),(R u121 Z2102 121),(R u121 Z2944 121)⟩,⟨(R u27 Z528 27),Z1434,Z2340,Z3325⟩,⟨(R u15 Z779 15),Z1550,Z2474,Z3824⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4115,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1018,(R u37 Z1912 37),Z2797⟩,⟨(R u65 Z443 65),(R Z1205 u56 56),(R Z2169 u122 122),(R u57 Z3106 57)⟩,⟨Z592,(R u85 Z1475 85),Z2362,Z3517⟩,⟨Z795,(R u27 Z1571 27),Z2553,Z3911⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4140,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1066 85),(R u37 Z1970 37),Z2850⟩,⟨Z477,Z1235,Z2252,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z665 u69 69) u79 79),Z1510,Z2385,Z3639⟩,⟨Z894,Z1644,Z2598,Z3939⟩⟩,⟨⟨Z175,(R u85 Z1110 85),(R (R Z2034 u36 36) u56 56),(R u57 Z2923 57)⟩,⟨Z501,Z1317,(R u37 Z2284 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z719,Z1530,Z2413,Z3742⟩,⟨Z927,Z1757,Z2643,Z4025⟩⟩⟩,⟨⟨⟨⟨Z35,Z4076,Z35,Z35⟩,Z992,(R u37 Z1879 37),Z2753⟩,⟨Z400,(R u85 Z1169 85),Z2135,(R u121 Z3028 121)⟩,⟨(R u27 Z532 27),Z1438,Z2344,Z3352⟩,⟨(R u15 Z783 15),(R u15 Z1556 15),Z2483,Z3868⟩⟩,⟨⟨⟨Z88,Z4122,Z88,Z88⟩,Z1031,(R u101 Z1934 101),Z2806⟩,⟨Z460,Z1216,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨Z606,(R u85 Z1484 85),Z2368,Z3524⟩,⟨Z816,(R (R Z1600 u79 79) u91 91),(R (R Z2565 u58 58) u178 178),Z3918⟩⟩,⟨⟨⟨Z139,Z4151,Z139,Z139⟩,(R u21 Z1078 21),(R u101 Z1986 101),(R u120 Z2888 120)⟩,⟨Z481,(R u57 (R u27 Z1248 27) 57),Z2259,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z681,Z1514,(R u15 Z2389 15),Z3649⟩,⟨Z899,(R Z1655 u128 128),Z2610,(R (R Z3949 u36 36) u100 100)⟩⟩,⟨⟨(R Z189 u100 100),Z1129,Z2052,(R u57 Z2927 57)⟩,⟨Z506,(R Z1337 u122 122),(R u101 Z2310 101),(R Z3258 u128 128)⟩,⟨Z723,Z1537,Z2425,Z3765⟩,⟨(R Z934 u81 81),(R (R Z1762 u97 97) u100 100),Z2647,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4104 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1001,(R u101 Z1895 101),(R (R Z2777 u53 53) u56 56)⟩,⟨Z405,Z1182,(R (R Z2142 u58 58) u170 170),Z3052⟩,⟨(R (R Z564 u79 79) u91 91),(R Z1442 u91 91),Z2348,Z3417⟩,⟨(R u15 Z787 15),(R u27 Z1560 27),(R Z2487 u128 128),Z3900⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4126,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1037,(R u101 Z1939 101),(R (R Z2830 u53 53) u56 56)⟩,⟨Z466,(R u120 Z1221 120),Z2201,(R u121 Z3138 121)⟩,⟨Z614,(R u85 Z1493 85),Z2372,Z3547⟩,⟨Z820,Z1620,Z2583,(R (R Z3928 u36 36) u100 100)⟩⟩,⟨⟨⟨Z152,Z4166,Z152,Z152⟩,(R u21 Z1085 21),(R u101 Z1997 101),(R u120 Z2897 120)⟩,⟨Z489,(R u121 Z1280 121),Z2268,(R (R Z3205 u122 122) u128 128)⟩,⟨Z698,Z1518,(R u15 Z2395 15),Z3665⟩,⟨(R Z906 u17 17),Z1712,(R (R Z2618 u59 59) u179 179),Z3953⟩⟩,⟨⟨Z288,(R u21 Z1140 21),(R u57 Z2067 57),(R u121 Z2936 121)⟩,⟨(R u27 Z515 27),(R u27 Z1358 27),(R u101 Z2322 101),(R Z3262 u128 128)⟩,⟨(R u15 Z731 15),Z1541,Z2439,Z3810⟩,⟨(R u27 Z945 27),(R (R Z1787 u33 33) u36 36),Z2662,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4049,(R u1 Z5 1),(R u1 Z5 1)⟩,Z968,Z1811,(R u120 Z2680 120)⟩,⟨Z333,(R Z1154 u151 151),(R u121 Z2093 121),(R u121 Z2941 121)⟩,⟨Z521,Z1431,Z2333,Z3321⟩,⟨(R (R u15 Z749 15) u143 143),Z1546,Z2466,Z3820⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4112 u36 36) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1908 37),(R u120 Z2794 120)⟩,⟨(R Z429 u137 137),Z1194,(R Z2166 u122 122),(R Z3102 u122 122)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u21 Z1461 21),Z2358,Z3496⟩,⟨Z792,(R u27 Z1566 27),Z2541,Z3908⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4134,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1960 37),(R u120 Z2841 120)⟩,⟨Z474,(R u120 Z1227 120),Z2221,Z3158⟩,⟨(R u15 Z621 15),Z1504,Z2380,Z3633⟩,⟨(R Z825 u79 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2592 u122 122),Z3933⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1107 85),Z2011,(R (R u120 Z2909 120) u128 128)⟩,⟨Z498,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2275 u100 100),Z3211⟩,⟨Z713,Z1525,(R u15 Z2402 15),Z3690⟩,⟨Z924,(R (R Z1735 u33 33) u36 36),Z2639,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4070,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z988 u81 81) u91 91),(R (R Z1815 u97 97) u100 100),Z2688⟩,⟨(R (R Z352 u69 69) u79 79),(R u85 Z1166 85),(R u121 Z2106 121),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u27 (R u15 Z529 15) 27),Z1435,Z2341,Z3327⟩,⟨(R u15 Z780 15),Z1551,Z2476,Z3825⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4116,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1019,(R u37 Z1913 37),Z2798⟩,⟨(R u65 Z446 65),(R Z1206 u56 56),Z2170,(R u57 Z3111 57)⟩,⟨Z598,(R u85 Z1478 85),Z2365,Z3519⟩,⟨Z796,(R u27 (R u15 Z1572 15) 27),Z2560,Z3915⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4141,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1972 37),Z2851⟩,⟨Z478,(R u57 (R u27 Z1239 27) 57),Z2253,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z668 u69 69) u79 79),Z1511,(R u15 Z2386 15),Z3641⟩,⟨Z896,Z1646,Z2604,Z3943⟩⟩,⟨⟨Z178,(R u85 Z1111 85),(R u120 Z2045 120),(R u57 Z2924 57)⟩,⟨Z502,Z1325,(R u37 Z2287 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z720,Z1532,Z2414,Z3746⟩,⟨Z929,Z1758,Z2644,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4077,(R u1 Z37 1),(R u1 Z37 1)⟩,Z993,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2770⟩,⟨Z402,(R u85 Z1170 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨Z542,Z1439,Z2345,Z3359⟩,⟨(R u15 Z784 15),Z1557,(R Z2484 u128 128),Z3872⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4123,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1034,(R u101 Z1936 101),Z2823⟩,⟨Z462,(R u120 Z1217 120),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3129 u53 53)⟩,⟨Z609,(R u85 Z1487 85),Z2369,Z3525⟩,⟨Z817,(R (R Z1605 u79 79) u91 91),(R (R Z2567 u58 58) u178 178),Z3922⟩⟩,⟨⟨⟨Z141,Z4152,Z141,Z141⟩,(R u21 Z1080 21),(R u101 Z1987 101),(R u120 Z2889 120)⟩,⟨Z484,(R u57 (R u27 Z1251 27) 57),Z2261,Z3192⟩,⟨Z683,Z1515,Z2390,Z3651⟩,⟨Z900,(R Z1656 u128 128),Z2613,Z3950⟩⟩,⟨⟨(R Z190 u100 100),(R u21 Z1130 21),(R u120 Z2057 120),(R u57 Z2928 57)⟩,⟨Z507,(R Z1338 u122 122),(R u101 Z2311 101),(R Z3259 u128 128)⟩,⟨(R u15 Z727 15),Z1538,(R Z2430 u79 79),Z3767⟩,⟨Z936,Z1765,Z2649,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4105 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1010 u28 28) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2790 120)⟩,⟨(R u1 Z408 1),Z1187,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3088⟩,⟨Z565,(R Z1444 u91 91),Z2351,Z3488⟩,⟨Z788,(R u15 Z1561 15),(R u57 Z2490 57),Z3901⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4130,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1038,(R u101 Z1941 101),(R u120 Z2837 120)⟩,⟨Z469,Z1222,Z2217,(R u121 Z3143 121)⟩,⟨Z615,Z1496,Z2374,Z3598⟩,⟨Z821,(R (R Z1627 u28 28) u160 160),Z2586,Z3929⟩⟩,⟨⟨⟨Z153,Z4167,Z153,Z153⟩,(R Z1102 u150 150),(R u101 Z1998 101),(R u120 Z2898 120)⟩,⟨Z492,(R (R Z1282 u81 81) u91 91),(R Z2270 u100 100),(R (R Z3206 u122 122) u128 128)⟩,⟨Z700,Z1519,(R u15 Z2398 15),Z3666⟩,⟨(R Z908 u17 17),Z1729,(R (R Z2619 u59 59) u179 179),Z3954⟩⟩,⟨⟨Z293,(R u21 Z1141 21),(R u57 Z2070 57),(R u121 Z2937 121)⟩,⟨Z516,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2325,Z3263⟩,⟨(R u15 Z734 15),Z1542,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3811⟩,⟨Z946,(R (R Z1788 u33 33) u36 36),(R u120 Z2674 120),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4067 u36 36) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,Z969,(R (R Z1812 u97 97) u100 100),Z2682⟩,⟨Z345,(R u85 Z1156 85),(R u121 Z2096 121),(R u121 Z2942 121)⟩,⟨(R u27 Z522 27),Z1432,Z2335,Z3322⟩,⟨Z777,Z1547,Z2468,Z3821⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4113 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1016,(R u37 Z1910 37),(R u120 Z2795 120)⟩,⟨(R u65 Z434 65),Z1196,(R Z2167 u122 122),(R (R Z3104 u122 122) u128 128)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u21 Z1462 21),Z2359,Z3500⟩,⟨Z793,(R u15 Z1569 15),Z2547,Z3909⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4138,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1060 85),(R u37 Z1961 37),(R u120 Z2842 120)⟩,⟨Z475,(R u120 Z1228 120),Z2222,Z3168⟩,⟨Z651,Z1506,Z2382,Z3635⟩,⟨(R Z827 u79 79),Z1635,(R Z2593 u122 122),Z3937⟩⟩,⟨⟨Z172,(R u85 Z1108 85),Z2020,(R (R u120 Z2910 120) u128 128)⟩,⟨Z499,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3227⟩,⟨Z714,Z1527,Z2409,Z3694⟩,⟨Z925,Z1755,Z2641,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4071,(R u65 Z25 65),(R u65 Z25 65)⟩,Z989,(R u37 Z1873 37),(R u120 Z2691 120)⟩,⟨Z370,(R u85 Z1167 85),(R u121 Z2109 121),(R u121 Z3026 121)⟩,⟨(R u15 Z530 15),Z1436,Z2342,Z3328⟩,⟨(R u15 Z781 15),Z1553,Z2479,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4117,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1020,(R u101 Z1932 101),Z2799⟩,⟨Z455,Z1213,Z2188,(R u57 Z3112 57)⟩,⟨Z603,(R u85 Z1481 85),Z2366,Z3521⟩,⟨Z814,Z1583,(R (R Z2562 u58 58) u178 178),Z3916⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4146,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,(R u37 Z1973 37),(R Z2858 u117 117)⟩,⟨Z479,(R u57 Z1242 57),Z2255,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z670 u69 69) u79 79),Z1512,Z2387,Z3644⟩,⟨Z897,Z1649,Z2606,Z3944⟩⟩,⟨⟨Z179,(R u85 Z1112 85),Z2046,(R u57 Z2925 57)⟩,⟨Z504,Z1326,(R Z2299 u173 173),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z721,Z1533,Z2416,Z3749⟩,⟨(R Z930 u81 81),(R (R Z1760 u97 97) u100 100),Z2645,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4078,(R u1 Z38 1),(R u1 Z38 1)⟩,Z995,(R u101 Z1889 101),Z2771⟩,⟨Z403,(R u85 Z1171 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨Z547,Z1440,Z2346,Z3412⟩,⟨(R u15 Z785 15),(R u27 Z1558 27),(R Z2485 u128 128),Z3895⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4124,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1035,(R u101 Z1937 101),Z2824⟩,⟨Z463,(R u120 Z1218 120),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3132 121)⟩,⟨Z612,(R u85 Z1488 85),Z2370,Z3545⟩,⟨Z818,Z1606,Z2579,Z3923⟩⟩,⟨⟨⟨Z146,Z4153,Z146,Z146⟩,(R u21 Z1081 21),(R u101 Z1995 101),(R u120 Z2891 120)⟩,⟨Z486,(R u121 Z1268 121),Z2262,Z3193⟩,⟨Z688,Z1516,(R u15 Z2391 15),Z3661⟩,⟨Z901,(R Z1657 u128 128),(R (R Z2615 u59 59) u179 179),Z3951⟩⟩,⟨⟨Z247,(R u21 Z1131 21),(R Z2059 u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z509,(R Z1339 u122 122),(R u101 Z2316 101),(R Z3260 u128 128)⟩,⟨(R u15 Z728 15),Z1539,(R Z2432 u79 79),Z3773⟩,⟨(R u27 Z941 27),Z1782,Z2651,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4106 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1011 u28 28) u148 148),Z1905,(R u120 Z2791 120)⟩,⟨(R u1 Z414 1),Z1188,Z2154,(R (R Z3099 u122 122) u128 128)⟩,⟨Z567,(R Z1445 u91 91),Z2353,Z3489⟩,⟨Z789,Z1562,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3903⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4131,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1039,Z1957,(R u120 Z2838 120)⟩,⟨Z471,(R u120 Z1223 120),Z2218,(R u121 Z3144 121)⟩,⟨Z616,Z1500,Z2375,Z3602⟩,⟨Z822,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2588 u122 122),Z3930⟩⟩,⟨⟨Z155,(R u85 Z1103 85),(R u101 Z1999 101),(R (R u120 Z2906 120) u128 128)⟩,⟨Z495,Z1288,(R Z2271 u100 100),(R (R Z3207 u122 122) u128 128)⟩,⟨Z702,Z1520,Z2399,Z3668⟩,⟨Z920,Z1730,Z2626,Z3958⟩⟩,⟨⟨(R Z296 u69 69),(R u21 Z1142 21),(R u57 Z2074 57),(R u121 Z2938 121)⟩,⟨(R u27 (R u15 Z518 15) 27),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2329,Z3317⟩,⟨(R u15 Z740 15),Z1543,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3813⟩,⟨(R u27 Z954 27),Z1808,Z2675,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4068,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z981,(R (R Z1813 u97 97) u100 100),(R u120 Z2684 120)⟩,⟨(R (R Z347 u69 69) u79 79),(R u85 Z1157 85),(R u121 Z2100 121),(R u121 Z2943 121)⟩,⟨(R u27 (R u15 Z524 15) 27),Z1433,Z2336,Z3323⟩,⟨(R u15 Z778 15),Z1548,Z2472,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4114,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1017,(R u37 Z1911 37),Z2796⟩,⟨(R u65 Z440 65),Z1199,(R Z2168 u122 122),Z3105⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1470 u157 157),Z2361,Z3505⟩,⟨Z794,(R u27 (R u15 Z1570 15) 27),Z2551,Z3910⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4139,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1062 85),(R u37 Z1969 37),Z2849⟩,⟨Z476,Z1229,Z2250,Z3178⟩,⟨Z654,Z1507,Z2383,Z3637⟩,⟨Z883,Z1638,Z2594,Z3938⟩⟩,⟨⟨Z173,(R u85 Z1109 85),Z2026,(R (R u120 Z2911 120) u128 128)⟩,⟨Z500,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2281 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z718,Z1529,Z2411,Z3696⟩,⟨Z926,Z1756,Z2642,(R (R Z4022 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4072,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z990,(R u37 Z1875 37),(R Z2697 u100 100)⟩,⟨(R Z377 u136 136),(R u85 Z1168 85),Z2117,(R u121 Z3027 121)⟩,⟨(R u27 (R u15 Z531 15) 27),Z1437,Z2343,Z3351⟩,⟨(R u15 Z782 15),(R u27 Z1554 27),(R Z2482 u128 128),Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4121,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1027,(R u101 Z1933 101),(R Z2804 u117 117)⟩,⟨Z459,(R u120 Z1215 120),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨Z604,(R u85 Z1482 85),Z2367,Z3522⟩,⟨Z815,Z1588,(R (R Z2563 u58 58) u178 178),Z3917⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4147,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1077 21),(R u101 Z1985 101),(R u120 Z2886 120)⟩,⟨Z480,(R u57 Z1245 57),Z2256,(R (R Z3183 u58 58) u190 190)⟩,⟨Z671,Z1513,Z2388,Z3645⟩,⟨Z898,(R Z1654 u128 128),Z2607,Z3946⟩⟩,⟨⟨Z181,Z1128,(R u120 Z2051 120),(R u57 Z2926 57)⟩,⟨Z505,(R Z1336 u122 122),(R u101 Z2304 101),Z3257⟩,⟨Z722,Z1536,Z2420,Z3756⟩,⟨(R Z932 u81 81),(R (R Z1761 u97 97) u100 100),Z2646,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4103 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,Z996,(R u101 Z1891 101),(R (R Z2776 u53 53) u56 56)⟩,⟨Z404,Z1180,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3039 121)⟩,⟨(R (R Z559 u79 79) u91 91),(R Z1441 u91 91),Z2347,Z3415⟩,⟨(R u15 Z786 15),(R u27 (R u15 Z1559 15) 27),(R Z2486 u128 128),Z3896⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4125,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1036,(R u101 Z1938 101),(R (R Z2829 u53 53) u56 56)⟩,⟨Z465,Z1219,Z2198,(R u121 Z3137 121)⟩,⟨Z613,(R u85 Z1490 85),Z2371,Z3546⟩,⟨Z819,Z1609,Z2580,Z3925⟩⟩,⟨⟨⟨Z149,Z4165,Z149,Z149⟩,(R u21 Z1083 21),(R u101 Z1996 101),(R u120 Z2892 120)⟩,⟨Z488,(R u121 Z1271 121),Z2265,Z3204⟩,⟨(R Z695 u142 142),Z1517,(R u15 Z2392 15),Z3663⟩,⟨Z903,(R Z1658 u128 128),(R (R Z2616 u59 59) u179 179),Z3952⟩⟩,⟨⟨Z287,(R u21 Z1133 21),Z2064,(R u121 Z2935 121)⟩,⟨Z512,(R Z1340 u122 122),(R u101 Z2317 101),(R Z3261 u128 128)⟩,⟨(R u15 Z730 15),Z1540,Z2435,Z3774⟩,⟨(R u27 Z944 27),Z1785,Z2656,(R (R Z4038 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z4107 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1013 u28 28) u148 148),(R u37 Z1906 37),(R u120 Z2792 120)⟩,⟨(R u1 Z415 1),Z1190,Z2156,(R (R Z3100 u122 122) u128 128)⟩,⟨(R (R Z586 u28 28) u140 140),(R u21 Z1449 21),Z2354,Z3491⟩,⟨Z790,(R u15 Z1563 15),(R u121 Z2516 121),(R (R Z3906 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4132,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1040,Z1958,(R u120 Z2839 120)⟩,⟨Z472,(R u120 Z1224 120),Z2219,(R u121 Z3150 121)⟩,⟨Z617,Z1501,Z2377,Z3613⟩,⟨Z823,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2589 u122 122),Z3931⟩⟩,⟨⟨Z158,(R u85 Z1104 85),(R u101 Z2000 101),(R (R u120 Z2907 120) u128 128)⟩,⟨Z496,Z1305,(R Z2273 u100 100),(R Z3209 u122 122)⟩,⟨Z709,Z1521,(R u15 Z2400 15),Z3670⟩,⟨Z922,Z1732,Z2630,Z3959⟩⟩,⟨⟨(R Z298 u69 69),(R u21 Z1143 21),(R u57 Z2076 57),(R u121 Z2939 121)⟩,⟨(R u15 Z519 15),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2330,Z3318⟩,⟨(R u15 Z743 15),Z1544,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3816⟩,⟨(R u27 Z956 27),Z1809,Z2677,Z4043⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
