import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2719864 : Store4 := (node (node (node (node (node (lf 57349) (lf 303139) (lf 7315529805) (lf 3342691)) (node (lf 110511187370117) (lf 4228259887) (lf 68725987057741) (lf 10603749406)) (node (lf 30238247673875) (lf 12819341499) (lf 1594332548849745954) (lf 13087719478)) (node (lf 88521223397525) (lf 140200551866527) (lf 141304358772929) (lf 17046683755))) (node (node (lf 1335443) (lf 8412490009117514285188) (lf 7449731143) (lf 13087408144)) (node (lf 87420906365063) (lf 4362477613) (lf 139103322218653) (lf 12886237248)) (node (lf 100615985504407) (lf 68723570810909) (lf 139104127590573) (lf 12885778496)) (node (lf 7010483411371519295630) (lf 9445602264933595480224) (lf 3178761) (lf 7010483411371519295630))) (node (node (lf 13221666949) (lf 97318121808009) (lf 123709085556881) (lf 13087473688)) (node (lf 1543675923) (lf 32988906012692) (lf 52232909938719) (lf 1925283)) (node (lf 17593863946248) (lf 139100905971885) (lf 679987) (lf 16913031292)) (node (lf 35736342732825) (lf 15369609413) (lf 3227943) (lf 35736342732825))) (node (node (lf 13355901063) (lf 4094042157) (lf 47834259308566) (lf 10469531676)) (node (lf 99516071190675) (lf 855785096552431766) (lf 140202699514015) (lf 16912810108)) (node (lf 10404368998033204142098) (lf 69823216705567) (lf 68727664902204) (lf 138552827412566)) (node (lf 123705863954585) (lf 114362699792520) (lf 3227975) (lf 123705863954585)))) (node (node (node (lf 155655) (lf 1351843) (lf 15906513101) (lf 3187075)) (node (lf 110512261177481) (lf 4228243471) (lf 12839366271999406604316) (lf 123155906297886)) (node (lf 30238247673863) (lf 1548349) (lf 129757741613220) (lf 15302311990)) (node (lf 8117288054694580748428) (lf 9371806279240076607646) (lf 1157564759124213952) (lf 8117288054694580748428))) (node (node (lf 1409359877) (lf 1324083581831888902) (lf 16040730831) (lf 15302000656)) (node (lf 113811198713999) (lf 106114751783057) (lf 9298167940976811278492) (lf 1597603)) (node (lf 100615985488019) (lf 106115557187741) (lf 1957999) (lf 1638595)) (node (lf 8191210140627843072142) (lf 565315) (lf 3227925) (lf 8191210140627843072142))) (node (node (lf 1543577607) (lf 828755251310133384) (lf 6107619411) (lf 15302066200)) (node (lf 84672462880915) (lf 101716973625493) (lf 123710025195735) (lf 17046986878)) (node (lf 101715094462613) (lf 9298023808194401697964) (lf 2089143) (lf 15034024032)) (node (lf 53330676293661) (lf 1468216364241534982) (lf 3244331) (lf 53330676293661))) (node (node (lf 13745036271621) (lf 7315365933) (lf 6376104027) (lf 123155772080156)) (node (lf 12147925139) (lf 106115288719529) (lf 53332555735073) (lf 12080144436)) (node (lf 102815008776339) (lf 69823216607263) (lf 140754468831452) (lf 15033262176)) (node (lf 88521223381137) (lf 745539) (lf 3244363) (lf 88521223381137)))) (node (node (node (lf 9518817198302440767492) (lf 99517413531813) (lf 15906611405) (lf 86871082516496)) (node (lf 42333143965709) (lf 16040468655) (lf 123709890977949) (lf 139648580960286)) (node (lf 47832447049751) (lf 68723570860085) (lf 876643) (lf 139650191573046)) (node (lf 8117414157133615890572) (lf 35738289045536) (lf 3187075) (lf 8117414157133615890572))) (node (node (lf 9463472261) (lf 100616656707719) (lf 6510223437) (lf 86871619387416)) (node (lf 26939175854089) (lf 106114751733905) (lf 53332690034719) (lf 14362632278)) (node (lf 118209782210711) (lf 139100906021021) (lf 140203773452463) (lf 15033983072)) (node (lf 53328528793629) (lf 1614019) (lf 3277079) (lf 53328528793629))) (node (node (lf 4764917767) (lf 368675) (lf 1802436) (lf 139648178307096)) (node (lf 29139004465171) (lf 103366241058964) (lf 140202833862871) (lf 1376323)) (node (lf 6789122479188201341064) (lf 69823350956091) (lf 8523849851) (lf 1925320)) (node (lf 53330676293649) (lf 118210990497927) (lf 3244349) (lf 53330676293649))) (node (node (lf 110510650499207) (lf 12684992677) (lf 14967087323) (lf 138548935098396)) (node (lf 10268876933) (lf 106115288703129) (lf 53332622835744) (lf 123157382692916)) (node (lf 981886983818403986) (lf 106115691405471) (lf 2089087) (lf 1867883)) (node (lf 123705863938193) (lf 1794253) (lf 3162451) (lf 123705863938193)))) (node (node (node (lf 1597573) (lf 125905424130181) (lf 5436465223) (lf 98965710602256)) (node (lf 918828891648401540) (lf 1450033) (lf 16980386013) (lf 12080930868)) (node (lf 87421443301523) (lf 35738221912093) (lf 1941613) (lf 117660629778496)) (node (lf 3468267126628559306774) (lf 141300197728433) (lf 3260675) (lf 3468267126628559306774))) (node (node (lf 10000375941) (lf 127005338427527) (lf 114912858284177) (lf 98966247473176)) (node (lf 7674566190327676371080) (lf 3959873587) (lf 69825498701903) (lf 1867939)) (node (lf 7896026205551422750854) (lf 106115557073053) (lf 7449976913) (lf 1884355)) (node (lf 35736342749201) (lf 125907840344261) (lf 3227941) (lf 35736342749201))) (node (node (lf 11208302727) (lf 1532077) (lf 14765555860) (lf 11275567132)) (node (lf 29139004465157) (lf 34088551858214) (lf 140202833862815) (lf 15033761888)) (node (lf 828750302635278472) (lf 35738356146207) (lf 8523833403) (lf 15302574166)) (node (lf 106113677910173) (lf 114362699792580) (lf 3309887) (lf 106113677910173))) (node (node (lf 84122371432581) (lf 15906349229) (lf 1810525) (lf 11275583518)) (node (lf 12147990677) (lf 864792845495992472) (lf 1013431976714698912) (lf 138550545711156)) (node (lf 51129505521685) (lf 106115691307167) (lf 69826371108926) (lf 1884267)) (node (lf 123708011454617) (lf 1925339) (lf 3277149) (lf 123708011454617))))) (node (node (node (node (lf 155653) (lf 319523) (lf 3984911095072614285324) (lf 3285391)) (node (lf 110512261111941) (lf 7449485359) (lf 53332555702301) (lf 13087522846)) (node (lf 47830433718291) (lf 12685107355) (lf 15839568068) (lf 13423263798)) (node (lf 103914386137229) (lf 105015642808479) (lf 141304224555201) (lf 17047576702))) (node (node (lf 1597587) (lf 8412526040113556504708) (lf 7449862223) (lf 13422952464)) (node (lf 96216999387271) (lf 4362477585) (lf 16980353229) (lf 548899)) (node (lf 118208171548823) (lf 68723570745373) (lf 130307497500845) (lf 138551351017536)) (node (lf 8191075032088930599054) (lf 9445602264933327044768) (lf 3211535) (lf 8191075032088930599054))) (node (node (lf 13221798021) (lf 101716168319113) (lf 123709085524113) (lf 13423018008)) (node (lf 10134659219) (lf 29140413874196) (lf 69825364418639) (lf 16912449571)) (node (lf 17593863929864) (lf 139100905971869) (lf 67076786634802) (lf 17046683715)) (node (lf 53328528777241) (lf 15369543813) (lf 3309863) (lf 53328528777241))) (node (node (lf 7305658333200028598407) (lf 7315267629) (lf 51682885550102) (lf 13087506460)) (node (lf 10268876947) (lf 106115288719541) (lf 9371950412022486253726) (lf 17047027838)) (node (lf 87421711769747) (lf 34638307647519) (lf 68727664771132) (lf 139652339056726)) (node (lf 106113677910161) (lf 114362699776136) (lf 3293511) (lf 106113677910161)))) (node (node (node (lf 548871) (lf 1368227) (lf 14832738501) (lf 3219847)) (node (lf 110512261243017) (lf 7449600047) (lf 12839492372788972978204) (lf 15302115358)) (node (lf 47830433718279) (lf 35738222026805) (lf 130857387475110) (lf 15436529718)) (node (lf 8117414157133615939732) (lf 1581121) (lf 141304291655872) (lf 8117414157133615939732))) (node (node (lf 2483101701) (lf 100617059377319) (lf 14027448463) (lf 15436218384)) (node (lf 96217938911367) (lf 106114751766697) (lf 1826911) (lf 1638435)) (node (lf 118208171532435) (lf 139101174472891) (lf 8523735119) (lf 14362001475)) (node (lf 1318945) (lf 581699) (lf 3277077) (lf 1318945))) (node (node (lf 2617319431) (lf 828759099802173576) (lf 5839151123) (lf 15436283928)) (node (lf 1220629) (lf 103366442524836) (lf 140202833862875) (lf 12080971828)) (node (lf 88520954929289) (lf 1564735) (lf 1892567) (lf 1867976)) (node (lf 35736342700049) (lf 118211393167559) (lf 3260715) (lf 35736342700049))) (node (node (lf 1188959098322862084) (lf 11879686309) (lf 6241869907) (lf 15302098972)) (node (lf 99516339658901) (lf 106115288719513) (lf 53332622934096) (lf 13087703092)) (node (lf 837756402579759250) (lf 96111964126363120197550110) (lf 140754468831420) (lf 138553498501216)) (node (lf 106113677893785) (lf 12175328519692063703106) (lf 3260747) (lf 106113677893785)))) (node (node (node (lf 1106053) (lf 125905692598437) (lf 14832738445) (lf 9663963152)) (node (lf 86321394720901) (lf 12819226767) (lf 16980353243) (lf 1376291)) (node (lf 47832446984199) (lf 35738221977645) (lf 1007723) (lf 12885450816)) (node (lf 1302559) (lf 35738154827808) (lf 3195139) (lf 1302559))) (node (node (lf 10000343173) (lf 127005875314855) (lf 5436448785) (lf 10200834072)) (node (lf 2951695233922430500872) (lf 3691421747) (lf 53332690001999) (lf 15033172003)) (node (lf 6715326495144419672198) (lf 106115557138605) (lf 131407143362735) (lf 1867843)) (node (lf 18144022437905) (lf 1630403) (lf 3244315) (lf 18144022437905))) (node (node (lf 4765048839) (lf 483363) (lf 1802388) (lf 86871887822876)) (node (lf 15944596496389) (lf 846777897163456660) (lf 123710025162911) (lf 1597608)) (node (lf 720660063086346376) (lf 35738356211759) (lf 8389615707) (lf 16913072252)) (node (lf 87046201075363972919820304) (lf 127007083520135) (lf 3211583) (lf 87046201075363972919820304))) (node (node (lf 92919001325703) (lf 11611185293) (lf 14832853147) (lf 139648446742556)) (node (lf 12147957909) (lf 101716973658265) (lf 53332488618016) (lf 15302295604)) (node (lf 981886983952621714) (lf 140200686117051) (lf 69827176546398) (lf 1925348)) (node (lf 123708011454621) (lf 1695939) (lf 3227987) (lf 123708011454621)))) (node (node (node (lf 1204359) (lf 99517413499013) (lf 6376005711) (lf 100065222246416)) (node (lf 918828892453707908) (lf 35737416622097) (lf 15101304989) (lf 12214255651)) (node (lf 100615582834835) (lf 68723839311917) (lf 8389501005) (lf 123158187999296)) (node (lf 105014032031895) (lf 7121298999747529801888) (lf 3293443) (lf 105014032031895))) (node (node (lf 11074117765) (lf 127005875298439) (lf 123709085573265) (lf 100065759117336)) (node (lf 7674638256168252850316) (lf 3691405331) (lf 53332689936415) (lf 1884195)) (node (lf 1253401) (lf 139101174472877) (lf 7449976881) (lf 876611)) (node (lf 53328528793617) (lf 15369576645) (lf 3309861) (lf 53328528793617))) (node (node (lf 13355786375) (lf 1053944579064430754) (lf 1761367) (lf 98966515908636)) (node (lf 10182728842672787832836) (lf 34088551858198) (lf 122610245099679) (lf 1867944)) (node (lf 828750302635262088) (lf 69823350956079) (lf 114248139091603012690067514) (lf 15436791894)) (node (lf 123705863954589) (lf 936859236700815496) (lf 3350935) (lf 123705863954589))) (node (node (lf 92918464454789) (lf 15906218125) (lf 68725987057755) (lf 98966650126366)) (node (lf 12147925125) (lf 833265998702641304) (lf 1153045214564941984) (lf 139650057355316)) (node (lf 51131384569877) (lf 140200686117039) (lf 1153061708313116862) (lf 16913318012)) (node (lf 123708011454609) (lf 1053962173398220994) (lf 3293533) (lf 123708011454609))))) (node (node (node (node (lf 286725) (lf 417827) (lf 14027432133) (lf 3252619)) (node (lf 92919001391241) (lf 4228243495) (lf 68725987057693) (lf 13423067166)) (node (lf 30238650343447) (lf 12819325083) (lf 15839568036) (lf 117659958689846)) (node (lf 121506572181645) (lf 140200551833759) (lf 141304291885280) (lf 139654889193596))) (node (node (lf 873787397950718084) (lf 1368103) (lf 14027448519) (lf 117657408552976)) (node (lf 96217938927759) (lf 106114751783081) (lf 14832738461) (lf 1597475)) (node (lf 100615582834823) (lf 95509714830349899919622172) (lf 1067481769849749676) (lf 139650862661696)) (node (lf 8191210140627843104918) (lf 9445602263833815416992) (lf 3293455) (lf 8191210140627843104918))) (node (node (lf 7231862348606289805445) (lf 828759099802173604) (lf 941365585509941392) (lf 117657945423896)) (node (lf 10403094675) (lf 32988905898004) (lf 52232641437727) (lf 16912769148)) (node (lf 88520954929301) (lf 139100905906333) (lf 2089191) (lf 17047249022)) (node (lf 35736342732817) (lf 8412634141899923931268) (lf 3162411) (lf 35736342732817))) (node (node (lf 1122313) (lf 4094009381) (lf 423386199232135190) (lf 13423050780)) (node (lf 99516339626131) (lf 101717107974313) (lf 1843297) (lf 100067638165556)) (node (lf 102815008792731) (lf 69823216672815) (lf 68726725247036) (lf 15302656096)) (node (lf 123705863954577) (lf 647235) (lf 3342663) (lf 123705863954577)))) (node (node (node (lf 286739) (lf 1351717) (lf 15906480325) (lf 3277179)) (node (lf 7379454313395251101828) (lf 11879702695) (lf 15101305051) (lf 15436333086)) (node (lf 47832447000599) (lf 68723839311931) (lf 893035) (lf 12214689846)) (node (lf 8117414157133615939724) (lf 35738289143856) (lf 141304157438144) (lf 8117414157133615939724))) (node (node (lf 2483134469) (lf 96218610196615) (lf 1712209) (lf 139647641436176)) (node (lf 113810124955783) (lf 97318390276241) (lf 53332690034775) (lf 1638563)) (node (lf 100615985488007) (lf 103916399665309) (lf 8523735087) (lf 14362894422)) (node (lf 18144022470681) (lf 680003) (lf 3293461) (lf 18144022470681))) (node (node (lf 4764803079) (lf 828759099802157192) (lf 12470404365078690807826) (lf 10201423896)) (node (lf 15944596496403) (lf 103366442524820) (lf 123710025195679) (lf 12215189558)) (node (lf 101715631349909) (lf 35738356244535) (lf 1892535) (lf 1884360)) (node (lf 53328528744465) (lf 127007486189767) (lf 3309867) (lf 53328528744465))) (node (node (lf 84122371432583) (lf 12685025453) (lf 6376087635) (lf 15436316700)) (node (lf 10537345173) (lf 101717107875993) (lf 53332622934048) (lf 13423247412)) (node (lf 981871590655615122) (lf 96114251527134608856825886) (lf 140754468700348) (lf 139653010145376)) (node (lf 123705863938201) (lf 1695949) (lf 3293515) (lf 123705863938201)))) (node (node (node (lf 1204357) (lf 99517145063557) (lf 15906480269) (lf 10939924496)) (node (lf 95118293082253) (lf 16040452239) (lf 14832853149) (lf 1376419)) (node (lf 84022336846697872777953286) (lf 35738221977629) (lf 1941739) (lf 13087801408)) (node (lf 52231030448159) (lf 106115557171377) (lf 3227907) (lf 52231030448159))) (node (node (lf 11074084997) (lf 127004935774343) (lf 6510223377) (lf 10939990040)) (node (lf 114908697059465) (lf 3959857203) (lf 69825498701911) (lf 15033720928)) (node (lf 7896026205551489900690) (lf 106115557138589) (lf 140203773255855) (lf 1867971)) (node (lf 35736342749209) (lf 178125514752004) (lf 3293473) (lf 35736342749209))) (node (node (lf 9597689991) (lf 10994736881380318609442) (lf 1605780) (lf 10469269532)) (node (lf 29139004497941) (lf 1499191) (lf 140202833862863) (lf 1638568)) (node (lf 828750302635278484) (lf 35738356211743) (lf 8389615675) (lf 17047289982)) (node (lf 88521357631641) (lf 118211393151111) (lf 3244351) (lf 88521357631641))) (node (node (lf 110511187370119) (lf 15906218149) (lf 14967070875) (lf 10603487262)) (node (lf 99516339626117) (lf 106115288604825) (lf 141302345474257) (lf 15436513332)) (node (lf 1286173) (lf 106115691372719) (lf 69827176546366) (lf 16913301628)) (node (lf 106113677861009) (lf 1794255) (lf 3277139) (lf 106113677861009)))) (node (node (node (lf 1335431) (lf 125906229436549) (lf 7449747535) (lf 105562780467216)) (node (lf 9961593105863934074886) (lf 4362477615) (lf 139103322218701) (lf 12215148598)) (node (lf 118207768879251) (lf 68723839311901) (lf 8389500973) (lf 15302393920)) (node (lf 122606218076311) (lf 9445602264933595545776) (lf 3326211) (lf 122606218076311))) (node (node (lf 13221601413) (lf 97318121824421) (lf 123709085556937) (lf 105563317338136)) (node (lf 7674638256168252850312) (lf 1482805) (lf 69825498701855) (lf 1884323)) (node (lf 17593863946260) (lf 139101174472861) (lf 1007699) (lf 1925187)) (node (lf 53330676293663) (lf 13490495621) (lf 3326245) (lf 53330676293663))) (node (node (lf 13355835527) (lf 1417261) (lf 51682885648454) (lf 100066027552796)) (node (lf 10182836929063844724740) (lf 30239925518358) (lf 140202699612319) (lf 1884328)) (node (lf 1269787) (lf 69823350956063) (lf 2072701) (lf 14362173526)) (node (lf 88521357598865) (lf 936859236700815496) (lf 3342661) (lf 88521357598865))) (node (node (lf 110510650499205) (lf 1433647) (lf 53332555816989) (lf 100066161770526)) (node (lf 6641530511650192507012) (lf 4228358203) (lf 1153045214564843680) (lf 105565330604086)) (node (lf 2213753419977885646860) (lf 140200686117023) (lf 141304359002337) (lf 17047535742)) (node (lf 8265006124671624773776) (lf 1679437) (lf 3318163) (lf 8265006124671624773776))))) (node (node (node (node (lf 548869) (lf 811043) (lf 14832771277) (lf 3162491)) (node (lf 110511187435657) (lf 7449468967) (lf 68725718491165) (lf 117658348077086)) (node (lf 47830836387863) (lf 104466222637210) (lf 15369535652) (lf 123157516910646)) (node (lf 6936696433977169445004) (lf 140200551768223) (lf 141304291885248) (lf 6936696433977169445004))) (node (node (lf 1089541) (lf 30239724199943) (lf 14966989007) (lf 123154966773776)) (node (lf 113810124972175) (lf 97318524493969) (lf 16980353181) (lf 1335363)) (node (lf 118207768879239) (lf 106115557187765) (lf 1135037413930401964) (lf 1638467)) (node (lf 8191210140627843104910) (lf 1597507) (lf 3178773) (lf 8191210140627843104910))) (node (node (lf 1105927) (lf 792726454291169416) (lf 1008921229322190992) (lf 123155503644696)) (node (lf 10403111059) (lf 103916265447573) (lf 69825364418591) (lf 17046683683)) (node (lf 84122774184073) (lf 7084401006900703232156) (lf 2089175) (lf 14362935382)) (node (lf 53328528777233) (lf 1630279) (lf 3195179) (lf 53328528777233))) (node (node (lf 13745036271623) (lf 7315234853) (lf 122060220711062) (lf 117658213859356)) (node (lf 10537312403) (lf 101717107974297) (lf 53332690051105) (lf 105565196386356)) (node (lf 120407194837147) (lf 69823216672799) (lf 141304224653533) (lf 15436873824)) (node (lf 123708011454623) (lf 745551) (lf 3162443) (lf 123708011454623)))) (node (node (node (lf 548883) (lf 1315075282931302404) (lf 13758931085) (lf 85771570872336)) (node (lf 24740957921293) (lf 12819243183) (lf 139103322218715) (lf 138549069316126)) (node (lf 47832446984211) (lf 33539064504349) (lf 909419) (lf 138550679928886)) (node (lf 8117414155484147122316) (lf 35738289143840) (lf 3162371) (lf 8117414155484147122316))) (node (node (lf 2483200005) (lf 127005338443943) (lf 6510223439) (lf 85772107743256)) (node (lf 927837190414786694) (lf 106114751766673) (lf 69825498701915) (lf 14362001443)) (node (lf 118208171532423) (lf 139100906021045) (lf 140203773452495) (lf 15033172035)) (node (lf 35736342749213) (lf 811075) (lf 3211543) (lf 35736342749213))) (node (node (lf 2617434119) (lf 385069) (lf 14832672917) (lf 138548666662936)) (node (lf 29138736029715) (lf 101167217803412) (lf 123710025162959) (lf 12886278208)) (node (lf 101715094446217) (lf 35738356244511) (lf 1761463) (lf 1638507)) (node (lf 53330676293657) (lf 113812943986823) (lf 3326251) (lf 53330676293657))) (node (node (lf 92918464454791) (lf 11879686285) (lf 4501428942933745877018) (lf 10469859356)) (node (lf 99516071190661) (lf 106115288703145) (lf 436900847076114464) (lf 117659824472116)) (node (lf 981886983952629915) (lf 106115691405495) (lf 139104060407996) (lf 1884388)) (node (lf 106113677893777) (lf 1679555) (lf 3342667) (lf 106113677893777)))) (node (node (node (lf 1335429) (lf 125906229469349) (lf 1695823) (lf 11275468816)) (node (lf 112710479126669) (lf 8781505959783715618958) (lf 15101305037) (lf 12080021539)) (node (lf 84023517546408279781031942) (lf 68723839311925) (lf 1958123) (lf 13423345728)) (node (lf 2287540397372235497486) (lf 106115557105825) (lf 3252619) (lf 2287540397372235497486))) (node (node (lf 13221568645) (lf 127005875364007) (lf 123709085573321) (lf 11275534360)) (node (lf 6493974569610265067656) (lf 3557187603) (lf 53332690001951) (lf 1867811)) (node (lf 7896026205551489900678) (lf 139101174472885) (lf 1144045712696787118) (lf 1884227)) (node (lf 53328528793625) (lf 13758963909) (lf 3178789) (lf 53328528793625))) (node (node (lf 10134560903) (lf 1433773) (lf 14765555860) (lf 10940022812)) (node (lf 29138736029701) (lf 34638307680279) (lf 123710025097375) (lf 14362673238)) (node (lf 828746454143238280) (lf 69823350956087) (lf 8523833435) (lf 123159664394326)) (node (lf 88521357631633) (lf 8486466157489704943750) (lf 3277119) (lf 88521357631633))) (node (node (lf 110512261111943) (lf 12684992653) (lf 122060556427418) (lf 10940039198)) (node (lf 10537312389) (lf 864792845495992488) (lf 1153045214564942032) (lf 12080472116)) (node (lf 33537319477269) (lf 106115691372703) (lf 69827176415294) (lf 17047519358)) (node (lf 123705863905425) (lf 1794243) (lf 3178845) (lf 123705863905425)))) (node (node (node (lf 1597575) (lf 6641602578041397330052) (lf 6375989319) (lf 9664225296)) (node (lf 9961593105864873598982) (lf 35737416605713) (lf 123709890863261) (lf 12885426211)) (node (lf 87421443301511) (lf 68723570810925) (lf 139104127590605) (lf 15436611648)) (node (lf 122608365592727) (lf 9445602264933595545760) (lf 3350935) (lf 122608365592727))) (node (node (lf 11074183301) (lf 92919941079177) (lf 114912724066449) (lf 10201096216)) (node (lf 7674638256168252833928) (lf 32988906012708) (lf 69825364451415) (lf 1925155)) (node (lf 13745371906056) (lf 103915996946589) (lf 1007667) (lf 16912449603)) (node (lf 18143888220177) (lf 125907571875973) (lf 3211559) (lf 18143888220177))) (node (node (lf 11208417415) (lf 3288703013) (lf 51682885648406) (lf 105563585773596)) (node (lf 10182836931262867980292) (lf 34088551759894) (lf 122609976598687) (lf 1376363)) (node (lf 50029859676187) (lf 69823216705591) (lf 68727664902236) (lf 15772336214)) (node (lf 106113677910169) (lf 110514207752328) (lf 3211591) (lf 106113677910169))) (node (node (lf 92919001325701) (lf 3288719399) (lf 68725718605853) (lf 105563719991326)) (node (lf 1237015) (lf 4501284810151336230938) (lf 1153045214430625952) (lf 12214362166)) (node (lf 3394471143134332141588) (lf 105015911309471) (lf 141304359002305) (lf 16912449643)) (node (lf 1335331) (lf 6241787981) (lf 3162467) (lf 1335331))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe3a2adc5130ab5 0x1e260d7878786aa 0xd9c3c5c5510aed 0xdcc1bd825a8f1b) (w 0x1e3e29e857686e7 0x2623c8c58109fd 0x12dc2314793881e 0x1e5e25e878c8f2b)) (q (w 0x163c2c885b7041d 0x3140b547998022 0x150422f479b8302 0x1e7e15982da8f3b) (w 0x3940c347a18222 0x44423047a382c6 0x133c1e584668f4b 0x1ea61de84548f4f))) (q (q (w 0x35416047ab81f6 0x1e5608387948f5b 0x1dac39181e70d1d 0x1ec60f081588f5f) (w 0x1ece17982f10d9d 0xdc61b8837904b5 0x15b23dac1df02b1 0x3cc22947b78afe)) (q (w 0x7e40ef86888f73 0x1ef617a81590f77 0x1c6a3dfc3370f6d 0x19fa3dec6d90f7a) (w 0x5643de81f903c2 0x1f061dd83de8f7b 0x1f0e36782ed0df9 0x1f0c17582f50d99)))) (q (q (q (w 0x18dc174863c8f87 0x15ca3e2c7c30c76 0xbbc31e47c78a7a 0x11423d9c7b30c6e) (w 0xf4423347c9876e 0x1f361ab85768f97 0x15b23e7c4d10f95 0x75432f47d18afa)) (q (w 0x194a3e9c1590f6a 0x1f4c33f87d583d6 0x16bc08a47d382b2 0x16be079865a822b) (w 0x11623ebc2ab04b5 0xacc16147d9876e 0x1f7607986fa8fb7 0xfac2e685fd0bd9))) (q (q (w 0xcdc2b647df84aa 0x1f8e184856c8fc3 0x173e12a859f0b9d 0x54a3f2c3430ad9) (w 0x3b42d747e783aa 0x1fa625384528b5f 0x1b923f5c1d50cf1 0x1b323f6c6cb05da)) (q (w 0x1fb63f682f305ce 0x1fbe1ef840507c1 0xb823f8c0e708b1 0x7e437347f38456) (w 0x82c12447f58de2 0x13243e547f78412 0x155e2ab85768ff3 0x13ea2e6c5cd04a9))))) (q (q (q (q (w 0x8d412547fb88e6 0xaac108824c8ffb 0x20063c7845e8fff 0x3ae0f580eb02b5) (w 0x19de33b86830049 0x1c44092811b0049 0x12142b146838e8a 0x201625287d89007)) (q (w 0x13ba403c08702a5 0x1941f144ef838e 0xd5c16c4809885a 0x169c30485c49017) (w 0x141a406c0db04aa 0x18142ca480f8776 0x149a408c0110b92 0x9d6281850704ea))) (q (q (w 0xcbe197834104b5 0x11721a0c2b3057d 0x147c2814813896a 0x205e15982d8902b) (w 0xcc6198834504b5 0x205a2cec59f0b39 0x15442b1459f86ae 0x206e28e85609033)) (q (w 0xe941d1833906e1 0x10d4278481d83b2 0x208621684f2903f 0x16562cb85950021) (w 0x96a2cbc1650349 0x5940c64823845e 0x20464088254831b 0xfaa2e4c5c904a9)))) (q (q (q (w 0xc9c12d45e98bd2 0xcfc196825a904b 0x13740b38476865b 0x209e13882cc867f) (w 0x1412414c53f0f99 0x70c32f482b8a42 0x14fc2bb482d839e 0x16442c78010905f)) (q (w 0x16460e184ec8b1f 0xb72418c1070cf9 0x11e422948338566 0xb7241bc0cb106b) (w 0x141a41cc4610a82 0x35c0a1483b8786 0x20fe0b1818a907b 0x210636b84b50dc5))) (q (q (w 0x210e07381630191 0x62a422c0790171 0x6c4276484782ce 0x147418f85609093) (w 0x211604988449097 0x56a1a4c3030691 0xc8432f484d8116 0x20961998824909f)) (q (w 0x214618e81c10725 0x214e263835d0aed 0xe8c1cf82a91049 0xe94157837290ab) (w 0x6cc30d4857873e 0x216e05280bc90b3 0x96a42ec0950321 0xb3a194c3290672)))))) (q (q (q (q (q (w 0x217e077815b006a 0xb3a3c6c4c70f19 0x10f427f486181e6 0x552432c49d10c7) (w 0x1152433c1590066 0x3cc1664037806e 0xe94157837090d3 0x29414b486b873e)) (q (w 0x21be1b7825a90db 0x62a438c165060d 0x3cc22a487382ca 0xe261c4839a90eb) (w 0xb3a2cec59d0021 0x209c1674877843a 0x540098138904f 0xee01d819090f3))) (q (q (w 0xb3c22a83bb0441 0x4dc00d813490f7 0x4de1048860826b 0x96a43ec49908a5) (w 0x214a43fc33b0656 0xd741c848538aa2 0x220e19b82cc9103 0x1e4a442c4c70f15)) (q (w 0xecc1eb4793807a 0xf161d883c487af 0x149228bc5170a6d 0x145429345258a2a) (w 0x88610482208a4f 0x88a10fc209043d 0x80c11442238412 0xea61d483b48453)))) (q (q (q (w 0xf221dac3ad0899 0x144428043c98756 0x83e100820e889b 0x1ff2075c2f101d5) (w 0xbbc3ff450180ee 0x1a0e36486828a6f 0x21aa3fec1e91089 0x121442447ff83c6)) (q (w 0x1e661008798908b 0x422cdc59b0021 0x166400845938b26 0x16662e282548023) (w 0x9522e2c5c704a9 0x179c1f542558b96 0x172e2f583ea8b8f 0xfaa2f3c5ed07d5))) (q (q (w 0x17cc1da43eb8bde 0x17b62fa83b48bd7 0x11321dac5f10769 0x17fc22645ef8c02) (w 0x17c6306855a889b 0x16622adc6070ab5 0x18242e345998c12 0xed630483b48b8f)) (q (w 0x156a226c6090899 0x182c2c9455b8c12 0x171630585c48b27 0x16e22d4c6050b51) (w 0x18142e045b98c0a 0x178630285e08b83 0x422f5c6050bd5 0x180c12a40118c06))))) (q (q (q (q (w 0x172e30185ca84ab 0x16b22d2c5fd0b49 0x17f42da45ad8bfa 0x178e2fe85e28b6b) (w 0x166a2f9c5fd0bf5 0x17f42f3459b8bfa 0x16f62ed85bc8bcf 0x921f9c3f30049)) (q (w 0x1a9401243b18762 0xe9e1d380248bb7 0x921d9c3b30049 0xfdc01243ef87de) (w 0x17d6369802487ef 0x922fdc7350049 0x1c5401245fd8e52 0x18063a080248bff))) (q (q (w 0x92301c7450049 0x1c0401246058e5a 0x182639c80248c0f 0x92305c6410049) (w 0x1bac012460d8e62 0x188631080248c83 0xfea012c6630049 0x1aa41fd40238046)) (q (w 0x6600c83fa8cc7 0x198a00fc01f07f5 0x7fc2ed43fb8d82 0xe9e35383a68bb7) (w 0x11322f7c2070bdd 0x1a542fa4207840e 0x17d635c85fa889b 0x17fa2fdc6ad0bf9)))) (q (q (q (w 0x1b1430045fd8d42 0x180636486028bff 0x181a301c6b10c09 0x1af430446058d3a) (w 0x182631a860a8c0f 0x1902305c6b50c19 0x1854310460d8d32 0x9632b80248c2b)) (q (w 0x188615b82b51021 0x1906092811b0761 0x195e1aa811105b5 0x198e26584d5003d) (w 0x1a9629282790ad9 0x1404124826b0445 0xd9c3d046a9846a 0x1ad610b82ce8d63))) (q (q (w 0x113235ec35d071d 0x1af2360c0e301e2 0xd5438846d3862a 0xacc32b46eb86ba) (w 0x1c5610a82ce8e03 0x1034352c6a50ad1 0x1ca624c856908a2 0x1cb6092811b0899)) (q (w 0xe7c15482af10dd 0x129c2b64731874a 0xa3c14980b68e6b 0xabc154825a8e73) (w 0x1d060808594855f 0xfaa2abc4af0aad 0x13b23a2c42f0862 0x4ac06444b18962))))))) (q (q (q (q (q (q (w 0x442d8481182c6 0x2843024117822e 0x212615d82da8b63 0x12bc276486b8202) (w 0x221e2a082da90df 0x21ba008c0110b55 0x103c04d45ab88fa 0x18740eb865e90df)) (q (w 0x222607c84528c3b 0x222e07480fb074d 0x166a446c4a30f91 0x7c300488f819a) (w 0x13ca448c7830032 0xd842bb48938862 0x1d060848740912b 0x1f2a44bc10505b5))) (q (q (w 0x15843bf47cb825e 0x175a44cc50d0a26 0x175e17e836d04aa 0x157a44dc0cb08a5) (w 0x15542b1489d8a26 0xa041418574913f 0xa0414185789143 0xb8e17182cc8507)) (q (w 0xb7a436c38310d9 0x2272451c28104fe 0x9842b2489d8a1a 0x229e186889e914b) (w 0x15ca008c01101bd 0x15da06fc5130a1e 0x15ca454c3510ab2 0x22ae25c84f1083a)))) (q (q (q (w 0xe3a456c351071d 0x17d2457c30d069e 0x22c600c8023003e 0x119a452c2631149) (w 0xb72459c0ff0956 0x102c25448b5820a 0x8c1d948b788aa 0x22b618688ac9173)) (q (w 0x8c00c801f0c05 0x209c43d46038ebe 0x2723afc7ab01d2 0x20a416d409d8b46) (w 0xcd407c82e28b47 0x115420583c485c7 0x5407483c588a6 0x12e425785e6802b))) (q (q (w 0x1e0c01188909053 0x21ee24284ec8f07 0x22461e583d11171 0x111a2d1c3570b45) (w 0x115245cc3e10fde 0x15c1ed48bb81d2 0x22fe2a88572917b 0x230607c832d0599)) (q (w 0x1c22461c1050d0d 0x91a462c6db05ca 0xa7c1c948c780ca 0x12ee25d84f09193) (w 0x882465c3170ac1 0xc404d48cd8776 0x56a467c0bb017a 0x10dc27e48d181e2))))) (q (q (q (q (w 0xa4c05748d389ae 0x26a057c1a50346 0x9bc01c8413030a 0x56a01cc0b9017a) (w 0x113205ec08101de 0x11720c2c119023e 0x126422c426f8956 0x211625e88448827)) (q (w 0x56246ac07902b5 0x1b40ee88d7823e 0x55402b815a91b3 0x23361de88cc91b7) (w 0x1162413c8270441 0x3a422648cd919a 0x129c3db48dd81f6 0x14ac2b947b7867a))) (q (q (w 0x23861dd845091bf 0x238e18d88a50725 0x7c21b88bd0f4d 0xf44246844f092e) (w 0x80c10282d8889f 0x23960868460917b 0x1cfa473c3ad0756 0x16042c187430aa2)) (q (w 0x114a475c4fb11d3 0x1a02020c4510082 0x4f2476c66102ce 0x73c09e48ef81aa) (w 0x23ce263846491e3 0x6a247ac0c5074d 0x23d247bc57b052a 0x23ac2a148f581e2)))) (q (q (q (w 0x1caa47cc3af075a 0xef422c48fb91ce 0x1d0a47fc0f711fb 0xc5433049018a8e) (w 0x17c2481c2b30582 0xd5c1a6825f04aa 0xe3c15f839306a6 0x1cec35183150392)) (q (w 0x1c9a482c2b307d2 0x71447649078886 0x2c404e49098372 0x5040cb831b0b8a) (w 0xe441c788af1146 0x2c39d86a307ca 0x27608281b506aa 0x2c61d683ab0f49))) (q (q (w 0x11820cbc0870c3d 0xf961d683ab01fe 0x374047831902f9 0x156c2f885a704aa) (w 0x118416b8543120a 0x1cec35183ad0756 0xfa41d7800f000e 0x23e1a6835706a6)) (q (w 0x3761d683ab1025 0x139c452827f1019 0xe3416085550392 0xc5c40b8543071e) (w 0x1cec35183ad0566 0x1e1d7800f000e 0x3e0f681e102d9 0x5f6267843709f1)))))) (q (q (q (q (q (w 0x4441d683ab11e5 0xfa615183908633 0x156e1d683ab08c1 0x17c60118019074d) (w 0x1a8e22a83bb0e4d 0x203647a87a58e66 0x5b2452c1df02a9 0x2292479c1eb03be)) (q (w 0x22c0ab48f585ea 0x23ae26888ea920b 0x15ba485c3bb08a9 0xcec2b5490d894e) (w 0x16e4107490f8a42 0x1cac2a587369223 0x245631f88e71227 0x203a406c6ff101a))) (q (q (w 0xeec2844917842e 0x10624c80408a13 0x225a403c1dd100d 0x102c22a48978566) (w 0x22de45b84529233 0x13ea48cc91908a5 0x15443e6491b8936 0x1cac08884648f9b)) (q (w 0xeac26c84d10d02 0x1d0a48ec4ab075a 0x2476255891d0f9a 0xeb41d5810d08c9) (w 0x247e1b3889688cb 0x119439584d30d02 0x125c22c44658956 0x248e0ed84fa9243)))) (q (q (q (w 0x6c007811f0351 0x249e24c88e0924b 0xb02494c3bb0a05 0x32c22a492b8566) (w 0xbd4125492d8582 0x71c0bf492f80e6 0x187c33084850642 0x28406580ed0dd2)) (q (w 0x1ed40d4815305e2 0x3fc255837d03be 0x2c42ad845d0d02 0x18fc03a83ad0756) (w 0x1d0c2bf873f11ce 0x1c9c0ae871301ba 0xe4418e808e82ff 0x198415188e70726))) (q (q (w 0x6ac0ea808f8c3e 0x2c43408153100e 0x239c31f855b01fe 0x24c618a82c0900f) (w 0x240c37449338566 0x201c06580f301da 0x1c9c0ae88e70c7e 0x5fe37f880d02fe)) (q (w 0x1d4403c8e50c7d 0xeb41d5872702fe 0x1a020bfc6ff101a 0x151c3e58743097a) (w 0x114c23c84ed0956 0x1cac40681cf1207 0x18fc47880cb02fe 0x137c00f49358e4e))))) (q (q (q (q (w 0x24e60e6881e926f 0x11d426f888d003d 0xd9c34087cb0e7a 0x161249dc57f0e86) (w 0x24ee272893b0a8e 0x1c4a49ec3b707b1 0x1a0249dc7271276 0x1e2c3cb84ab0f96)) (q (w 0x6624a0c901127f 0xb6a0ccc1b7097a 0x12ac3e549438a7e 0x66434089430aee) (w 0x250439f857f0e86 0x24d4389893b0e4e 0x5fc395880d02ba 0x150a0ccc63f0dfe))) (q (q (w 0x1cfc2a8893f05ae 0x11d426f801f111a 0xebc1d6873d0f96 0x240439381050d02) (w 0x5fc395863f0332 0x1fa20ccc80d0dfe 0x240c39342d781da 0xe3c18a86e901e6)) (q (w 0x1cac16b866106ae 0x72416b86609207 0xe2c2c489039206 0x5b22c4c74309ca) (w 0x22342338475126e 0xb5c393801b07a2 0x150a49ac1270e7a 0x24de1d783ad0566)))) (q (q (q (w 0x1ee40aa847311e5 0xe6a479c2f101e6 0x23cc374493b86e2 0x24d439f8551126e) (w 0x6c2c4871311e7 0x151c3a1872b024e 0x20340bf872b0332 0x6c479417f8dfe)) (q (w 0x6662a38743024e 0xf5448c8473003d 0x1ba423380f30f72 0x15443e689370956) (w 0x1cfa1eac1270e7a 0x240422d83d51206 0x1bfc40681990e26 0xf5603986d08333))) (q (q (w 0x11cc25180ad003d 0x1c4c1be856d0352 0xc2419083150e7e 0x1ba433082b30582) (w 0x54c06580f301da 0x1c4a2c4c11f0e7a 0x77c0ea81dd011e 0xf540ae85890356)) (q (w 0x117425588130e86 0x114a047c3ad0756 0x2c434043d588e6 0x20340cc872b011e) (w 0x1f2a047c17f0dfe 0x23c48a417f89be 0x239c31f408f8dfe 0xc0c13c83470f72)))))))) (q (q (q (q (q (q (q (w 0xe2c24c856d0ad2 0xd1e0e283908333 0x13e4483861f0546 0xeb41d5845d0956) (w 0x1a04473863f03c2 0x15f43a183570632 0x126433086ff0332 0x6a20ccc08f0e5e)) (q (w 0x2ac23a81e707ca 0x21fc0b8816b06f2 0x1c4c2c1856d0606 0x1cf435384990332) (w 0x203400d808f0e5e 0xeac13784fa82d7 0x3b42294199875a 0x23c397816b0942))) (q (q (w 0x1bfc1d683ab100e 0x11d4269816c82d7 0x5ae0b5891284df 0xc662c181f909f5) (w 0x23b21f2c58709f5 0xe441c98355063a 0x110c30f89090546 0x1626239847509f2)) (q (w 0x7b434087890cc1 0x32c48546a783c2 0xc5c3538588900f 0x1cfc39387b90dd2) (w 0x7041c7458988e6 0x1a040b38661063a 0x1d0c1ab815d013a 0x18fc473872b0a8e)))) (q (q (q (w 0x1f2a2c4c73f0b12 0x1f2c39346a789a6 0x1cac04e868109a6 0x119a04ec15d11ce) (w 0x57609383d1123a 0x17405687ef003d 0x5b40b88305124a 0x247403a873d01da)) (q (w 0x17604e863f0036 0xbcc24d88cd05a1 0x96418187010dd2 0x47c340816d02e6) (w 0x1cac02e815b02a6 0x18fc007807502ba 0x162400d873f013a 0x2034047872f02d6))) (q (q (w 0x1caa007c7270dfe 0xc84160405d8ab6 0x1ba4330809d8566 0x2b606580f301da) (w 0x198a0aec4750ff5 0x5c63c884fb087a 0x16040ae816d0936 0x1cac340878d0e86)) (q (w 0x2b40a98127023e 0x1d40fc801b0e7a 0x16040b840ad8e4e 0x11cc470873282bb) (w 0x203400d816d02e3 0x6743e588fa82e7 0x1c4c056863f02e6 0x1cfc047872f001e))))) (q (q (q (q (w 0x5ce37f880d02d6 0x1f2a0cec7f911f5 0x5b4473872b04de 0x18fc00d8173033a) (w 0x1cfc0078713015a 0x2034047872f02d6 0x1a9c47d401b8dfe 0x127c44486e882db)) (q (w 0x119c3a1801f08ca 0x1cac1e887cf0f4e 0x18fc39e819d11ce 0x10f427c4173815a) (w 0x1ba400f874308ca 0x126c444817d02ba 0x4d40b881f30e7a 0x6c0b980ad0c7e))) (q (q (w 0x5ac39f800f0e26 0x203437f808f0e5e 0x1c4c056863f02da 0x1cbc0b5873f001e) (w 0x1c9c37f880d011e 0xd540da838e801f 0x23e1dd84588037 0x38406440ad81e6)) (q (w 0x7843404135823a 0xeac47280b10c7e 0x7e431f415d875a 0x1cf400f85f082d7) (w 0x5c61dd887482db 0x1caa0b9c44f08a1 0xeac445817311ca 0xeec48583ad0e7a)))) (q (q (q (w 0x5c637f81710c7e 0x1cca0b9c4d709f1 0x160c3f0417182e2 0x48c07f805c82fb) (w 0x5c60b8872680bb 0x1a042ad81230e55 0xe340a9835501fe 0x187c04c82a30062)) (q (w 0x1324267816c8063 0x13e4255845d0e56 0xeb41d58031120e 0x6761ab838c8063) (w 0x225c39f82d70c7d 0x1a043a183670aa2 0x117439584d309a2 0xeac47c84ab126e))) (q (q (w 0x9be24d82b3075a 0xc241a2840f0061 0x3b422c818b0312 0x9bc389849b001e) (w 0xc60b886e90dfe 0xc431f88e51225 0xc637f83ad0756 0x62c0c482770f25)) (q (w 0x13e4065890708b2 0x1cfc18b891d0582 0x3c13787130062 0x5c437486ff0566) (w 0xd541c840318936 0x187c38986810546 0x6ac0f881f303b6 0x1caa018c6ff0062)))))) (q (q (q (q (q (w 0x132c23b426f88ba 0x109c214857a860b 0xb04065887c868b 0x10a63e8840f8612) (w 0x7e40cc88eb0e55 0xc8416080d50c7e 0x66615984290e7e 0x154439f840f0ad9)) (q (w 0x66615981990e86 0x13ec26b84cd02d9 0x116431f840503c2 0xb0434080cb01aa) (w 0x66438983150f12 0x5aa0ccc9370566 0x1b4c1b38713112e 0x134426987430d02))) (q (q (w 0x13dc0d5815d0e56 0x9ba0aec19909fe 0xeb41d584ab09a6 0x10ac05a80ae82d7) (w 0x1740d1815300aa 0x18fc0f0816b09f2 0xb0434080cb01aa 0x23a438983150f12)) (q (w 0x1984159800f02ba 0x5c437489370062 0x32c3d240558dfe 0x126439f83210582) (w 0xacc018866100aa 0xc60b886e90dfe 0x138a02ac40508a1 0xc6c40d405d83c2)))) (q (q (q (w 0xacc1ab82da815f 0xe9a0aec10d016b 0x101c02a416b81c6 0x5c615987ac80ab) (w 0x13ca0ccc5a90ba1 0x5b20d1c1431012 0x129424a83a702fe 0x1a0433080e701ee)) (q (w 0x11e40d181b70386 0xeec48584510196 0x1bfc39388e70e56 0x5fe39980310e5e) (w 0xf820b5c16b1215 0x7241c741a3879a 0x1d4040816a84df 0x203a0b5c3bb07be))) (q (q (w 0x21d40458081043e 0xeec0b5842507c6 0x1c9c39989290a42 0x18fc251849302da) (w 0x1c389416b82fe 0xc4397834b06fa 0x187a003c17f0dfe 0x6ac0ee84f3086a)) (q (w 0x1a0407f8007034a 0x151c39580b10ab6 0xc4397800f0956 0x15443a1817f0c7e) (w 0xf8a003c6ff126e 0x13ac2168435032e 0x1ccc39383bb000e 0x5fc31f80310e5e))))) (q (q (q (q (w 0x1e0b5873f08f2 0x5fc31f80f30d45 0xc603a8152801f 0x1c374800f0e65) (w 0x1ccc4708726800f 0xc541c74007800e 0x2c6071890a801f 0x5ae092807502b1)) (q (w 0x11420b6c08b07c5 0x6bc369417f8932 0x1c2a68736832f 0x85c07082ce834b) (w 0xe9e17286b481c3 0xb72202c317071d 0xe04438440f8f3a 0x10a614885168703))) (q (q (w 0x1f5a227c2170595 0xd0c32f4465854a 0x7440de861088eb 0x10dc21e801e893f) (w 0x4343ce82da89a3 0x6b60d688ee8ab7 0x1f9a2c4c6210581 0x125c3e445d1823e)) (q (w 0x187e48885c88be3 0xc7c15f82670ac9 0xb7402984608c43 0x10641e4463f8226) (w 0x184c04286928cc3 0xb5c0fe46138546 0x13943558157010e 0x198e36181930716)))) (q (q (q (w 0x1b1c0ab86131101 0x1b0c33186b30afa 0x131c1ae88008c27 0x1a0607d87148cc7) (w 0x1a8e092811b0bb5 0x18a331c1070cc5 0x1f1c22f46a7878e 0x1aac48b86b68da7)) (q (w 0x43416e46e98d26 0x15ca37fc2050406 0x2132389c551096a 0x24ea38ac1f901e6) (w 0xc9c227473d83be 0x1fc0ad478985de 0x23c25282748f27 0x195435f86b70776))) (q (q (w 0x80410282bf0642 0x1ade37486970aba 0x81435b80cb0585 0x1aac37486970402) (w 0x1e9620485028d6f 0x1a5c10082050585 0x129c32a47c78dd2 0x1a5c18483150ada)) (q (w 0x5a406447c98dd2 0x1fc03984650bb6 0x7fc17a81510736 0xc2434981df0d7e) (w 0x8143e380cb057e 0x18cc37486970402 0x22c0a940c98cea 0x19540ea86ab02d3))))))) (q (q (q (q (q (q (w 0x32c15f8693062a 0x19d4064869f0f8e 0xb741a580ff0222 0x8041028203117a) (w 0x32631986e90d2e 0x7fe35b87c90d85 0x14192819901b5 0x161298251001a)) (q (w 0x13b425a85490d8d 0x7fc002817b02ee 0x81415f82c30d6e 0x1a6c37486970402) (w 0x109c27f400d8192 0xafc24c87e28333 0x804102800d0d66 0x1ba434b86b70d86))) (q (q (w 0x55403f86a2801b 0xbb43e380cb02b6 0x195418a82be83ff 0x1a7c34981ff03da) (w 0x1b0c10082050b06 0x18cc37486970d6e 0x7fe00680c90d36 0x184c35588fd0d45)) (q (w 0x18cc0d581d50cea 0x1f1c06580c90d36 0xafc18a8655094e 0x8043748697001a) (w 0x80e35b86c3040a 0x32c101884d0d55 0x1a6c31982ed0f8e 0x12d427640c98192)))) (q (q (q (w 0x15fc0bd81770d8e 0x1adc361869f000a 0x5de1ff848a800b 0xafc00280c90d25) (w 0x340ff86b30f8e 0x1ba434b8201040a 0x12d40e784ec800b 0x1a6c2a686ba801b)) (q (w 0x6a2002c0050dfe 0x14f440940c9825a 0x13c20bdc8ab0832 0xbd43c941ff885a) (w 0x142a586ae8403 0x126c22940058d76 0x8161d785ee8407 0x243a103c3af040d))) (q (q (w 0xbcc07042518afe 0x94e010875e81c3 0x1ca2009c0130d51 0x1dc00943258afa) (w 0x14069888e8027 0x109e25387e4875f 0x1182245c44309fd 0x4fa2bec44b0206)) (q (w 0x1dcc45845db821a 0x184e081845e8bdf 0x18ce08782bb05b9 0x218232ac0ef11a9) (w 0x56a33ac0f3104e 0xbc4340469383f2 0xec425484568d03 0x1d8a34bc3ef07ee))))) (q (q (q (q (w 0x1a4234dc4bd096e 0x1a6e34d8687096a 0x1a7e10480f30d2d 0x44426383671001) (w 0x1a04497869e8d47 0x56a34fc335066e 0x52120c3970482 0x85c125869f0116)) (q (w 0x90607982f10482 0x21821cbc3d71171 0x8bc1cb469f85e2 0x22dc1fc83f504b6) (w 0xc9c34b8015023a 0x85c1048681066e 0x56c0fa80eb0422 0x1a7c11f815700be))) (q (q (w 0x3cc16682f101e6 0xbc4434405f85e2 0x17e34f805f0482 0x3ae30881c70ca5) (w 0x3ac0d881bb0c1d 0x4760cc84fa81d7 0x6661bb82e905c1 0x6ee235846d09d5)) (q (w 0x17b2108c53d11bd 0x72c464423f88da 0x3a435a80148483 0x15c02d8466802b) (w 0x41c260845e872f 0x11b64a1857487f3 0x15a22f2c5e50791 0x5022f6c6a50a42)))) (q (q (q (w 0x13b2340c107036a 0x163a1ffc4f107fe 0x142c9458f800a 0x1676002859c8b27) (w 0x166a2cac0050b29 0x142e6459b800a 0x173e00285ce8b9b 0x16622e4c0050b91)) (q (w 0x142e24599800a 0x95600282548b8b 0x1f7a08bc005022d 0x140084697800a) (w 0x175e00285d68023 0x162234fc0050e81 0x1430f4589800a 0x166c2e18228800b))) (q (q (w 0x5dc2e585f88c3f 0x1d1c407875882ef 0x17e62cd85cc8b97 0x1682354c83509d9) (w 0x562355c06b0b1e 0x72443d46af80e6 0x9ec13c81908d67 0x82e105882284f7)) (q (w 0xafc160802f0f31 0x2f617880bc8d6f 0xb2a08ac5930229 0x12b42f442cb85ca) (w 0xb9c43b46bb8966 0x3c422c40ef81de 0x43416d46bf877a 0x41c22f46c38566)))))) (q (q (q (q (q (w 0x145449446c7898e 0x1ba61e3850a8a2b 0x17862f485e10791 0x1bfe0ac80c302b5) (w 0x1a5a28ac5150ea1 0x1eac33a451d8a3a 0x1ca607886928ceb 0x17a28ac5150ee5)) (q (w 0x43420747158e2a 0x1d4608684628e83 0x157a2f2c59d0bc9 0x1504472475f8aa2) (w 0x43c22f477385ba 0x1f1e24d84f88f27 0x239216cc82f05b1 0x17123e4c10d110e))) (q (q (w 0x9223e7c5bf04ca 0x158203fc07f042a 0x83416247d18aa2 0x1f7e07681548faf) (w 0x1d423f2c3090581 0xad415f4751896a 0x1fbe09488428fcf 0x1d123fcc44309f1)) (q (w 0x1fee27684f108f6 0x2026081810b0b39 0x1dca2c8c4850b21 0x1dce086804d0096) (w 0x203611485c50b7d 0xd461ad83510b99 0x1a5a40dc22505bd 0x16a406d441d883a)))) (q (q (q (w 0x1e7432b48238b92 0x172232bc4b70222 0x169c06d4827869a 0x10b41ed45a78b1e) (w 0x1f7e0f587de906b 0x22fa421c2650b99 0x130c22e88718842 0x221e330845c9103)) (q (w 0xdb223ac33708e9 0x160c2b6488b8ba6 0x7640f98688911f 0x22c62a4877c912f) (w 0xa2c1b548b78a9a 0x22f62a487069173 0x144628985110a85 0xe7a44ac5591129))) (q (q (w 0x28403148c986ee 0x156417e8576919b 0x197419e86fc91ab 0x239e175815491bf) (w 0x27a3f3c3110fcd 0x43c424409f8512 0x2126290821e8513 0x96a1b9c51506e5)) (q (w 0x14541b8425b8a2a 0x207628a881c86e3 0xcb2198c5150661 0x145413a432d8a2a) (w 0x209628a882484eb 0x1ffa194c5150651 0x145443f47ff8a2a 0xcbe28a832e90ff))))) (q (q (q (q (w 0x6242ac51510a9 0x145439840198a2a 0x215e28a88568e63 0x7a157c515055d) (w 0x1454011401f8a2a 0x230628a88c08047 0x1192448c5151121 0x145426844658a2a)) (q (w 0x1cf628a873c89a3 0x1bd2105c5150415 0x1dfa28ac6fb0a8a 0x30408a48e9913a) (w 0x22f43b64115834a 0x23ae00c860c917b 0x1732476c12d05c1 0x9ec29248f386a6))) (q (q (w 0x9ee0c8856f082a 0x105600c80230c09 0xd0c13d456f89a2 0x10f421b878291f3) (w 0x8c00f860691f7 0x76430749018032 0xdca30ec61d03c6 0x85c28349038666)) (q (w 0x19a40f38652920f 0x7c4754897912e 0xaac1b948eb8046 0xe6a484c39f074a) (w 0x1132487c37108ca 0xe8a48ac0190046 0xcec195837308ca 0x1f52484c57f1212)))) (q (q (q (w 0x84c12647d583be 0xafa39ec2f50e7a 0x97c1c6491d8a7e 0x1732492c2bf0d6e) (w 0x1962497c30b0626 0x24742b14935863a 0x23de1c388f6926f 0x24ee21c83cd07b9)) (q (w 0x2da3f5c7eb0cb1 0x19c0a0493f814a 0x6b608381ac80cf 0x25063ea81d50cfd) (w 0x62c04a816504b5 0x19fa4a2c3310322 0x83a4a3c1db03e6 0x79c33e49498b6e))) (q (q (w 0xb2e10b82ca9297 0xdfe1c1837f04b5 0x50c27880651069 0x8b40558062906b) (w 0x8b62a9846e8157 0x2194237c01f1229 0x105600f8414922b 0xe421b7c36f04b5)) (q (w 0x96a4a6c353053a 0x8a2439c33110e6 0x18cc144894f850a 0x62c0b2890e92a3) (w 0x1c1a487c39b0556 0xdd41b7494b9296 0xdd6296857486df 0x14b626684d711d5))))))))) (q (q (q (q (q (q (q (q (w 0xe324a9c267057d 0xd444aac5750a76 0x154418b85611096 0xdfc2cb825a92af) (w 0xe36450838c86ff 0x5522cbc0730bf5 0x20aa450c12103c2 0xe0412d482b8426)) (q (w 0x2566086813c8703 0x934146832f089d 0x7bc1cd428d8492 0x256e08c8604889f) (w 0x1a2a4aec0730c01 0x149a4afc5f50232 0x17427b4961881a 0xfb41f8840909fe))) (q (q (w 0xa3202ec6a50ad2 0x2582146c2170fee 0x9e6283850504f2 0x1b9a28ec51b0a39) (w 0x15d232dc65b067a 0x12744754961850e 0xd6c1c6449d891e 0xe36294850a86b7)) (q (w 0xefe10c83bf0a0d 0x18024adc11f12b5 0x17fa4b1c11f0232 0x62a094c129025a) (w 0x175a0cdc90f0336 0x1b0c2ebc2dd050a 0x73421a84f2921f 0x221e44384ea92cb)))) (q (q (q (w 0x6224b3c1b50279 0xf1c1c6496982ce 0xf1e0e883e8871b 0x20221f4c34d11e5) (w 0x147c2b448f380d2 0x25b601582c492d7 0x259a4b7c11f0c01 0xcc42b64967820e)) (q (w 0x1f3e3e782288663 0x15ba128c25106e5 0x13ec27e88d3091e 0x15be4a5867d10ca) (w 0x25c64a588d30cf9 0x25c42b784cd0829 0x23222b7c8650cfa 0x212428348c983be))) (q (q (w 0x22c3fb48498a06 0x82c12249718d5a 0x1e2410b882b08ca 0x18d417a89708417) (w 0x25ce1e6850a92e3 0x8c00c801f0bf5 0x434083894a92eb 0x25de2a686cc9297)) (q (w 0xee440a49798dba 0x2056112838c8773 0x11ba4bdc4390171 0x219429644dd89ba) (w 0x1276469849d09f6 0x10262b484090d49 0x21ba2b4c29d125d 0x5d44a0403d807a))))) (q (q (q (q (w 0x21be090895a90cb 0x1fa38ac2f10e29 0x22449d407f85e6 0x25060fb87f89277) (w 0xfe2441c2ef1105 0xeac2f243f98892 0xe0619683808bcb 0x14721d5c3ab0bc1)) (q (w 0x244a8451d8a1a 0x66e0ec819a8013 0xd0e1a180f90599 0x2452105c2ef0415) (w 0x123c02e45e191a6 0x17860f085e091a7 0xf84285842b0a2d 0xf4c11a80630156))) (q (q (w 0x210e2cd8842922b 0x25ea4a8c1c10279 0xa742e7495b814e 0xcbc166497b8542) (w 0xb6440a8578865f 0x13ea16cc4b51026 0x7842f0848f099a 0x10dc0b945e18daa)) (q (w 0x25f61e983b282e7 0x1172210c4210755 0x178c2f3866108d6 0x11ac085845e8cc3) (w 0x104a4bfc5e70cc2 0xeec4078849007e 0x124c251846e8827 0x4b403888cc9303)))) (q (q (q (w 0x1452038c23b07a6 0xfc01d423b896a 0x129c1dd880f1092 0x233601f84588077) (w 0xeb4224859d0e89 0x13c421785e51026 0x1a424c1c4b501be 0x5ec27849858a8a)) (q (w 0x22e645c857282f7 0x13ac44384490e89 0xbf40158842910f 0x261e39a862e9087) (w 0xd441c785690721 0x24c07b81908ad3 0x262e20f85e49313 0x96a0d4c0a70351))) (q (q (w 0xa64463428f851e 0xd42463c3930286 0xe3c4bf83518542 0x13c41ff842f0726) (w 0x25fe0e784b5001a 0x20ea3ebc7d7118d 0xd441c948c78432 0x15143884351871e)) (q (w 0xd44127892e931b 0x238438143518ad2 0x19822b4c4990e12 0xffc25a8351085e) (w 0x1c00684b509e2 0x73c09e810b0e1a 0x1bf42b48707131a 0x15ba2b4c54d0dca)))))) (q (q (q (q (q (w 0x160c272848b10b2 0x4f438181ab0932 0x160c272856e8917 0x122c4a581070e06) (w 0xa2c421448b89ca 0x1e3c02682c10586 0x118c3ce86d30896 0x1edc38884b508be)) (q (w 0x4f409f81c30cba 0x16c22b7c70d000e 0x59c04781a101ce 0xee41b8893b082a) (w 0x1c0c384882b0776 0x197446f84a71312 0x6ac0e681c30c36 0x19f407f838b0d3a))) (q (q (w 0x122c383856f020e 0x20bc2ec88b88343 0xb0c33088d50a7e 0xffc015842f058a) (w 0x12d44c184f109da 0x42c4c681a10286 0x1c1c2b781070206 0x1c342b4838b0916)) (q (w 0x25dc2a680070dca 0x40c2a6863a8207 0x68615a82c08207 0xd7c39087730f9d) (w 0x2d42ed892b06ca 0xacc3ed82db05ba 0x1ba43e44415821a 0x206c086846d0a52)))) (q (q (q (w 0x151437d446d821a 0x15a622183e28917 0x1b9c2b7c35708d9 0x92220ac4150b63) (w 0xb742ed822500ca 0x43415987db041a 0xb5417c84150916 0x112c30f40658206)) (q (w 0x112c28885c485f3 0xbf4114861f0b7e 0xa14015877304ca 0x1b0c16e85db1256) (w 0xb5400382b30fb6 0x160c24e42fd821a 0x127640a86d2882b 0x8ec2dfc751081e))) (q (q (w 0x6ac33d84150de2 0x194086813d0d46 0x122c08182fd0dda 0x1b2a032c10305fa) (w 0x196081806505fa 0xbe211dc0e7107d 0x156c207845f06ca 0xbe608682d5000e)) (q (w 0xe4a2adc5450ed9 0x176618982c504be 0x16fe25a810d0b7d 0x834321880f0c91) (w 0x19431c81030fb6 0x12d43c782d880cb 0xb6602984628207 0x261a2edc11305ba))))) (q (q (q (q (w 0x197a30dc309062a 0x15343844661928e 0x1ba62a6865c8d3b 0x19a2386c54d0e05) (w 0x153438347cf8fd2 0x7c01183b0902b 0xfee1e183c107f6 0x666174819b0331)) (q (w 0x32c3f480d50dd1 0x1534372419b80ca 0x1fa432f419b8336 0x354065810d016a) (w 0x16c60cd80650b62 0x1f3c2c1849909f5 0x1d4423181ab0956 0x187c02580530282))) (q (q (w 0x43416e82d5000e 0x32c36183650566 0x1f3e06780d701aa 0x206e032819b0b62) (w 0x43420782d905f1 0x79c20a86ec85b3 0x1bc217cc6a30cf6 0x16c440d82f90b7e)) (q (w 0x21f4334419b8336 0x10562a4870285f3 0x1d542d8c08f0eed 0x187a40dc4a70a8a) (w 0x206c17c482f8ee6 0x194065819b01aa 0xb741a9882e85f3 0xacc361881b8282)))) (q (q (q (w 0x73c2a68711021a 0x19406780d70e4a 0x20be0cd874305f2 0xabc11b853310d9) (w 0x59404b89450f06 0x644348862d02ce 0x6ac0db81cd0316 0x66204bc33d0d92)) (q (w 0xec13d41998466 0x129c36481d90332 0x10bc1d54199867a 0x13c41ff8141009a) (w 0x1a6c08383f90f2a 0x116c04b8199130a 0x25e3aa84a70f02 0x187c02388fd0c01))) (q (q (w 0x129c3a181d90476 0xacc16e8285067a 0x66638886c3021a 0x176c278842f0bc9) (w 0x261434d81b70f2a 0x25c38882b30332 0x116c3398755105e 0x35c06a819b0196)) (q (w 0x151417c8065019e 0x1b343b986aa812f 0x4344184199800e 0x25c0cd848a846f) (w 0x44c14e861e812f 0x66e05a819d0b3e 0x12fc17cc44908bd 0x190c04786488757))))))) (q (q (q (q (q (q (w 0x191c24c80650196 0x6942d3448b812e 0x169c01782be8b4f 0x10bc2f3461b8c36) (w 0xd441ff84f10b56 0x176c30d43518392 0x18ec15983570512 0xe2c2c583510a9a)) (q (w 0x18e432681a500ca 0x194424584b509ca 0x112c3c94351812e 0x21cc07f80aa8b57) (w 0x91c29482730da6 0x119411a80770a16 0xcf40c581650322 0x182431b83d303b2))) (q (q (w 0xcf411d85a7004e 0x32c31784a703b2 0x2ae04b863500ca 0x260c2ef8179110d) (w 0x2ac06c85930b3a 0x18ec15985db0b56 0x6941a8863d0a9a 0x122c32184b50c9a)) (q (w 0x25c03286390ca2 0x1534358863a80cb 0x18e432880650c62 0x75c4a24065812e) (w 0x454225845e8157 0xe3440941158b4e 0x202c3c78579044a 0x1920b2c357096a)))) (q (q (q (w 0xa8c30b40658a8a 0x1c94263867e82f3 0x182a1a8c4ab0632 0x921c6c0e301e2) (w 0x2e2245c6051266 0x24cc33e40b98142 0x65c32e45298ca6 0x24cc38141978d46)) (q (w 0x65c29489150cca 0x19cc49987108b27 0x3b40a7848b0b26 0x19406580e301e2) (w 0x153443e838b05ee 0x65c3d087108b27 0x1d436a41978dd6 0x14a43d885df80e6))) (q (q (w 0x3c4076848b032e 0x164c43e80cb01c6 0x19da2c9c0650a9a 0x1ac42c182f50bc2) (w 0x178630286010bfa 0x1ac433f89150e2d 0x53c17a87c30e4a 0x19407180f10bc2)) (q (w 0x111405180b68c37 0x104c43f8395007a 0x234c2b685ed02fe 0x13fc08e8055003e) (w 0x7430d82f70b06 0x116c0a7814d0bc2 0x3b407880e30932 0x160c3f1403d80ca))))) (q (q (q (q (w 0x53630285fd1256 0x19fa1cac5df02b1 0x78437e87250d62 0xf40a6839503f2) (w 0x32c2c984990a9a 0xf603280f101c6 0x1bf439286a30cfd 0xf601e887c829b)) (q (w 0x168a1cac9150dd9 0xbda209c4c70222 0x3c4306814f072a 0x104c33d838b01c6) (w 0xd1a0a7c6fb0dca 0x2364039861902f2 0x18342d7814f02b2 0xd5c03280e301e2))) (q (q (w 0x1bec37284130cf6 0x194209867b03c2 0x1a9a0a7c6e50df6 0x118c051823900da) (w 0x2384088887f088a 0x14b4469867b0ada 0x47402a84ab11d6 0x1fd42c1831909fe)) (q (w 0x3c4306814f0dce 0x19424c845b01c6 0x153401e86e50d32 0x65c294403d90fa) (w 0x3c4076848b023e 0x153443e80cb01c6 0xe7a051c03d00ca 0xc64159819f0fca)))) (q (q (q (w 0x4e42fe86050b06 0xc24447814c829f 0x47c1a8879d0582 0x3c40a28149029e) (w 0x126422d80cb01c6 0x1534051887d01fe 0x1bb2051c03d00ca 0x46408f860d0d7e)) (q (w 0x51624c84130cf6 0x111439c82a90745 0x21fc04d81470292 0x17b443e82d711c2) (w 0x14b446988790ada 0x13fc08e805511d6 0x1b9c3fa85830632 0x1a6437d86e5028a))) (q (q (w 0x116c24c803d0146 0x66a01ec54d00ca 0x43c18a892b01b2 0xbc0cd409b816a) (w 0x43c159892b057e 0x19a425387e3016a 0x6941c5858b0136 0xbd4357409b8eda)) (q (w 0x1a241c6811f0db2 0x1b62051c6b10f76 0x28c358868911ea 0x182c3d48748816b) (w 0x1ac434480b50232 0x1d2205ac71b0146 0x28c05a811f0062 0x1a2404d871b0f76)))))) (q (q (q (q (q (w 0x1bc43b687070d62 0xc62a68065007a 0x203201ec49308a1 0x7e43c8409b86c6) (w 0x2d61fd817e8147 0x36624c83190996 0x47202ec49900b9 0x364204410f83f2)) (q (w 0x1dba051c4990146 0x15143a640d98a8a 0x36624c80d911c2 0x51627b81e709c5) (w 0x192a0a3c0c301f9 0x13ca0a4c66d0386 0x444400414d8906 0xb5c335414f86ce))) (q (q (w 0x5fe0e781c90c92 0x2ee05d8277119d 0x138427681b10cf1 0xdec29a857b0956) (w 0xabc05488ce832f 0x6ac0e3842d0c2e 0x65c42084ed09d6 0x1964195833b10fe)) (q (w 0x116c34a86cf1302 0x65e25184a708f2 0x25620cdc5350af5 0x151436e419f8386) (w 0x196a13bc6e30473 0x16ac2d3431988ea 0x18dc04383e28657 0x25ac05d433b835a)))) (q (q (q (w 0xcec33c80a503c6 0x10b430b83bb0552 0x12d4278881f0daa 0xcf432c869510fe) (w 0x1b3c19b86cb032e 0x1f0c44d892a8677 0x19e415483790746 0x71c0d886370c2e)) (q (w 0x65c19d81ab0386 0xcf419b86590d96 0xc2434a86cf10fe 0x15b20cbc6db04ee) (w 0xcee25a84ed08f2 0x16ac40f80290331 0xb5425a8141033e 0x9da0ccc979021a))) (q (q (w 0x3aa1a3c1970676 0x15b439888c9094e 0x242a075c1ab05d6 0x185c04380a70072) (w 0x2604275842d086a 0x19e436a856d08f2 0x1a5407586cd029e 0x196201cc1ab096a)) (q (w 0xe431b81c30e6a 0xd1c0cb82770db6 0xf3c23740398d9e 0x223401e844d07b6) (w 0xeec05886bf010e 0x13c436a8479085a 0xe4c0bc80eb89da 0x18da0bcc309096a))))) (q (q (q (q (w 0x1b7c13b817912fe 0xc2401c86db0da2 0x18dc16b865882f3 0xe40bc81cf0392) (w 0x1964213803a82f3 0x1b5419d81ab0392 0x1b6c01c817904ee 0xa841f440398db2)) (q (w 0x53201dc393071e 0x3e447c414d8862 0x129c13d4179894e 0x28605080c8832f) (w 0xeec05686bf1091 0x2b40cc8636815b 0xeec37185030ace 0xe4367857f0daa))) (q (q (w 0x192064c6db09ca 0x43436e86cd05c6 0x3ac224863708be 0x13b4278861702ee) (w 0x1b6c2ae817b103e 0x210437186df0da2 0x139401c845b0afe 0xffc36780c90cb2)) (q (w 0x116c367857f1082 0x2b2064c4e50072 0x1b541dd85030ace 0x159c07c8456815b) (w 0x1940e185030cb2 0x2b436e83bb0c6e 0x32427280390daa 0x1e42fd40ad8db6)))) (q (q (q (w 0xe411c858a8193 0xe6056838b09ca 0x13c4276847d0e89 0x3ae078896e815b) (w 0x1cf4125822f10fd 0x8d4063813882ef 0x5b61dd816c82f7 0x5de04282b102ed)) (q (w 0x68a0ccc3a70e05 0x24bc01d427b8872 0x3ac42642a18bce 0xbd40ef87b50dfe) (w 0x1edc32940eb8116 0xcee318867f0386 0x16721a3c10d11dd 0x183a1a8c0d7019e))) (q (q (w 0x15fc3db83a10562 0x178c2e1437986fa 0x1541a2844686f7 0x1dbc3a6816d04a2) (w 0xbd448481f50afe 0x15601c84e50a8a 0x1520fac0650c95 0x1560fa803912e2)) (q (w 0x1c2c346814f0ef9 0x1d540ff816c84a3 0x47c1eb41ff8eee 0x5b41ef87b5084a) (w 0x1d3412883bb0116 0x94617a845b0ede 0x1ed442680f112bd 0x22c0a7868b03be)))))))) (q (q (q (q (q (q (q (w 0x4e17a874b0026 0xf7a0a7c14f0d09 0x22c05883bb12fa 0x207c3114345918e) (w 0x4c1a2814f02ee 0x1c0a0a7c03905ea 0x9440a78709068a 0x7d401c897103fe)) (q (w 0x3ac3aa414f80aa 0x1540a784b50d36 0x1560fa803908b6 0x1a8438e83450e2d) (w 0x7d402a871f01d7 0xd1c33640558072 0x25c3db86f50e16 0x1df20a7c0550276))) (q (q (w 0x1bd417e81ff8f9e 0x4ec04b814f0e16 0x4ec04b871f00aa 0xff4150405580aa) (w 0x13c448084b3095a 0x10b41ef803d084a 0x22c0b683bb129a 0x1bd43bc876f0e9a)) (q (w 0x15400380390e16 0x203c1048344829f 0x1bcc1a286ec84a3 0x15140a742a18d32) (w 0x5943bb434583ea 0x9443aa43478566 0xe4159834702ca 0x1c24128870282cb)))) (q (q (q (w 0xd1402a803902ca 0x53c15081f5029e 0x206a0a7c03903ea 0xbf43cf80d7019e) (w 0x1c2c37a810d0566 0x53c09d8097000e 0x17c38f405580aa 0x17c07540978c96)) (q (w 0x18f41058648829f 0x25e04b814f0c6a 0x1dbc0b2c9170e99 0x17d403b853683eb) (w 0x3ec07484a30a4a 0x15fc44187bf0ad6 0xa863a5871d066e 0xa841a2c5bf0eed))) (q (q (w 0x139401c809703ea 0x1c5c356820a812f 0x82e0fa8217101e 0xe410580970e11) (w 0x4641d9409780aa 0xa9c28581fd07a6 0x8bc03f824b0522 0x21341a1832f02ae)) (q (w 0x1fe07982f30116 0x16fc0fec5450eed 0x1d2c35c807f0c92 0xe2c01c84e50ede) (w 0x59601c816500ff 0xbcc07085970519 0x15143aa40e18c86 0x203c07085bf051b))))) (q (q (q (q (w 0x1fc10b8165118e 0xeec381407f8072 0x25c03f8709120e 0x7a02ac03900aa) (w 0xf7c21283d7111a 0xeec045816d007a 0xbf43db81fe807b 0x192c0e1866d0e3e)) (q (w 0x1c2c0fa86f5007a 0xe422d876f0e9a 0x4c384407f80aa 0x24243bb4013896a) (w 0x53c07582f50026 0x1540d5803909ca 0x20b2009c6b900fe 0x6ac0bc833b06f2))) (q (q (w 0xaf418c81cd036e 0x19432483450386 0x15401c87090026 0x5dc342401380fe) (w 0x6c40e386ad0c46 0x5ec125409785ea 0xac43fb81510e7a 0x243428f8099010a)) (q (w 0x3b419e81910316 0xbd404b8665094e 0x194415825101d6 0x1fc009820b118e) (w 0x1540d5803908b6 0x1d3401e864a8027 0xb5c332407f8ede 0x1fc0e4817f04a2)))) (q (q (q (w 0xe402a8013039e 0x203c070409788b6 0x1943248217118e 0x4c0e7807f012e) (w 0x4e01c845b00aa 0x1d3202ac0e908a5 0x3f204bc76f077e 0xc1c2b3808f018a)) (q (w 0x21fc12d823d073a 0x3fc3f982e1101e 0x5d40e180d5027a 0xdbc17483bb120e) (w 0x60404740c58a42 0x96c11e839b060e 0xba43f982e1101e 0x38619e84a706de))) (q (q (w 0x7341cd82b10c55 0x23c065813d0356 0x129c19e80e101fe 0x14841b780c50cda) (w 0x1fc04b82e9007a 0x1d341dd89070dea 0x116c01c80130ede 0x1dbc494874c807b)) (q (w 0x316104880e812f 0x1d34062803d012d 0x1cec2cc403d8ede 0x42c10785b70b1e) (w 0xb1414082b5056e 0xe3c160813d0bb2 0x25e18a80d50726 0x25c070c96d0285)))))) (q (q (q (q (q (w 0x1f5a04bc31501aa 0x73c04780cb0fc6 0x15242c583310456 0x19b425380c509ca) (w 0xf438f81cf012e 0x1fc1dd89070dea 0x1dbc3a6801308b6 0x153400940398072)) (q (w 0x85c03240138072 0xf6201cc80f04a2 0x194201ec3e300b6 0x28c02e407f8fba) (w 0x17624c8583021e 0x28e2c184990fc1 0x56407ec0e312b9 0x112c309414f90ce))) (q (q (w 0x5b60f887f882cb 0x1a0a04bc1c1012d 0x7dc0ad815901e2 0x5de38882ed010a) (w 0x1bb20bcc8e10e2d 0x1d320bdc08f0332 0x12640bfc76f11c2 0x1d920c0c0130ece)) (q (w 0xb24123418b8026 0x10dc19284290a02 0x8d403b83e10a16 0x3a407d860907a6) (w 0x19aa0ccc87d01e6 0x153438482b31262 0x3b4379805d01d6 0x19436d887d0196)))) (q (q (q (w 0x1760c5818108b6 0x1c740e080cb12b1 0x21f407c866b0146 0x1743a586db0332) (w 0x60434e81810316 0x30606085a680bb 0xc2075c0130e91 0x3ac0c0801301b2)) (q (w 0x366079887c8063 0x364321856f02f5 0x12640be82bd02f2 0xc407585450eaa) (w 0x5ee0c0805d0daa 0xb1c12282990725 0x3e433281c10612 0xb2c2b787028317))) (q (q (w 0x3a42fd82350316 0x5e42a2875502f6 0x85c0be80d90c86 0x126436a88c70062) (w 0xc60c0805d01d6 0xc401c80130db1 0xc4493805d0302 0xd7c2bb401380ba)) (q (w 0x3ec43b40318ab2 0x1762a587788073 0x232c39040d98eba 0xd7420240eb8dee) (w 0x123427c4179836a 0xfd4222417b899a 0x2384204417d87e2 0x79427b848f02fa))))) (q (q (q (q (w 0x1e6a0bec48f09f6 0x123c43e84770606 0x5f424784fb0ada 0x1a443c3871082fb) (w 0x13240be41818e4a 0x1264470874682fb 0x1d620c5c0130a9e 0x153c0c581998026)) (q (w 0x7d61b483748317 0x5c20ffc495067d 0xa409e41718642 0x46430a420b8282) (w 0x20604380810c22 0x1a1431181190191 0x56c0aa88db0102 0x32624b84508103))) (q (q (w 0xa464ba823d87f6 0x20ea08ac32b0229 0x228c1c84299843a 0xae402585f88543) (w 0xb6c16f820b0282 0xe7a15cc86b0542 0xafa163c1f30652 0x4c37742c9862e)) (q (w 0x7400b85fa85af 0x203c35c40178042 0xbda00bc0170412 0x218a00ec15502d2) (w 0xbc409b4169892e 0x126c22c41378d32 0xc0e24684fa8413 0xc1e15181cb0725)))) (q (q (q (w 0x122218cc49b1111 0x152c30343258be6 0xcc613a85ee865f 0xcc20c3c095030d) (w 0xcbc30183b10026 0x5c1f783f307ee 0xcc629f8562865f 0x9d219dc53d08c1)) (q (w 0xd0e1ec833f8f4a 0x173c28e83230ac1 0xd1607884548647 0x1c14486c30021) (w 0x14143bb434785aa 0x24dc2b2820d0a32 0x13ca1bcc4850642 0xeec13a438d8902))) (q (q (w 0xe7602188cc872b 0x7bc05f842b016d 0x56407e8154874f 0xd40ad40fd92c6) (w 0x3f60f080fd01e2 0x1c441d9c2b30591 0x9641388388877f 0x33c30f425784ae)) (q (w 0x4ac097860084b3 0x4be25384588257 0x8341ce8479126d 0x24dc41b82c48713) (w 0x15c099439d862e 0xf6c09580c30a9e 0x22443c188fb0f4e 0x4ae36485f1091a))))))) (q (q (q (q (q (q (w 0x70c41a88b30279 0x1f6c2a787108267 0x32c106807f07af 0x32c1eb43e99216) (w 0x4ce1e8813287af 0x3e407486730c02 0x4ac3b683d70df6 0xeec10683e90276)) (q (w 0x242c01f80cb11c2 0xe9c00c412b8eaa 0x621d3c4a5092a 0x145a1ebc4a5092a) (w 0x4ac3bb4295852a 0x9a413183928257 0x53e0a788e684d3 0xb121f4c54d0ef9))) (q (q (w 0x1dda1f7c0d50642 0x129422b43f5842e 0x32c06a867304ea 0x1ddc3aa87db0776) (w 0xfde37d8013041a 0xfda0cac19508c5 0x1c44095876307ea 0x1c421fac6e307d2)) (q (w 0x24143aa43e987d2 0x1fc179821512c6 0xb541d981810df6 0xe2c1fa8651041a) (w 0x1d8c0098785063a 0x1bea0c0c3e90256 0x60437143e98766 0x541ce86fa8303)))) (q (q (q (w 0x22c12180730c02 0x1e1410680350dc6 0xefa1cec7630026 0x63c063890505da) (w 0x1bec111827104e6 0x2c4076820d0f72 0x7544b18152818f 0x126c3b684ed0d36)) (q (w 0x1e143aa80c708f2 0xe7407687630026 0x13b42e8869a818f 0x3b423c849b0eda) (w 0x9c62a68710831f 0xfa2139c0ed0b61 0x9cc3aa43bf85e6 0xe740638601031e))) (q (q (w 0xa6c41182c4818f 0xe4c15a82b7053e 0x85437d83170592 0x8343c080c7004e) (w 0x4c1fa86510f0a 0x604339812b0ec6 0x1bec18b8388818f 0x1d8c0098785042a)) (q (w 0xbb40a8418f8256 0x56a0a8c7110d06 0x1e141d986fb05e6 0x5460c781510026) (w 0x834063862d03d2 0x19cc1ce80ed0ec6 0x4ac1fa86510302 0xefc07e40c78dc6))))) (q (q (q (q (w 0x18b4348876d02ee 0x19cc0e281af0392 0x5de0098785041a 0x6060c483490321) (w 0x3b40d5820d02a1 0x3f4348415182ee 0x18b40e881b90eda 0x1b8c0a88243010a)) (q (w 0x19440958763018e 0xfc10040c787ea 0x1c44341814e807f 0xc841a0414f85ea) (w 0x1bec229849b0ce6 0x213446d8139002a 0x1d8c0098785041a 0x53c16a82f501fa))) (q (q (w 0x1d520a8c1f9007e 0x9ac12b41778f82 0xbd40a881548313 0x5dc111415183f2) (w 0x1cc0ac806101e6 0x6240a880e30c02 0x3f401f814f05aa 0x1c9417a812b03f2)) (q (w 0xfe1fa8651018e 0xbd4076884d0ea9 0x175c16d406183d6 0xde4030867281fb) (w 0x4c3c2805f0df6 0xfc392876d0ec6 0x31c1fa86510256 0x16141cf403f8dc6)))) (q (q (q (w 0x31e1de834480c3 0x822095c49508a5 0xf2c00c414f81da 0x152c37a41519122) (w 0x6261e0892082ef 0x88a0c7c5f10729 0x12d43c541918556 0x8060ba85ae83d3)) (q (w 0xb5a104c23d11d5 0xe54379423d82ee 0x95e21a84ee8487 0xd9c08289430aed) (w 0x12f41ae857884e7 0xeec0a883d88537 0x24c4ad429f911a 0x9ce25e827285af))) (q (q (w 0x92216dc06d0171 0x1fc20c8c24b0322 0x3c401b43458776 0xd2624a8968806f) (w 0xaa415783290319 0xaa613082b8831b 0x9b6180826d051d 0x20f406b802b0fb5)) (q (w 0x191406a8666851f 0xd641a785988603 0xd66009873e869f 0xd9e283883b0761) (w 0x8761b3821d065d 0x1a22022c0f50089 0x232a07ac6270372 0xd9e18b855112aa)))))) (q (q (q (q (q (w 0x55443380e3065d 0x38c078832e86f3 0xa04200869681e3 0x229c1c9838f0aca) (w 0x12c41c438991c6 0xdec4a7439d809a 0x5c1b9437b8792 0x82c029834686e7)) (q (w 0x4343e4895905be 0x1e2c14588be85bf 0xd1e029837a8517 0xa820c6c1ef0319) (w 0x22741c441ef86a6 0x3ae28680ea8543 0x90215cc31b0571 0x6419742418636))) (q (q (w 0x1f4413383408033 0x12243af437b863e 0xfac2a8851d0646 0x158a191c5c70bee) (w 0x1eb21c4c55308d2 0xef402243bf8642 0x11044ba40458126 0x39c22943cb8876)) (q (w 0xfd62a7870a87d3 0x21c20bfc4a102fd 0xc5c1c943f7883e 0x21c079815a87fb) (w 0x4c370408785e2 0xc0e26683028813 0x23fa209c49b1245 0x124423b44278936)))) (q (q (q (w 0x1234470416782ce 0x1e2423282448853 0x1dea215c2ef042e 0x10c63a9877504a2) (w 0x2b21cec0490739 0x442ca859d0d76 0x110624687b8886b 0xf82218c4310dc1)) (q (w 0x1d141c643cf879e 0x1fec25984ad07d6 0xf86076815a871b 0x1f32222c4b50515) (w 0xc341c74447896a 0x9be1ab826e88a3 0xc74150c2a109e5 0x10042af4457890a))) (q (q (w 0x118a200c48109d6 0x153437a4459820e 0x11d61a9859888d3 0x11a437285bf0c71) (w 0x11a412886f288d3 0x5dc37786f10dea 0x5de28a86ed0d96 0x6c08281b50571)) (q (w 0x13640ed87c68037 0x8f611e86f884a3 0x90c0bb843d1279 0x8f611e855d0dda) (w 0x1bcc1e684290411 0x1bd411e81770dda 0x13c4130841c82ef 0xa0c2ab889507fe))))) (q (q (q (q (w 0x6f41c886bd0536 0x20940bb420986ba 0x90e19b8176847b 0x1642ff80e90d69) (w 0x119414c842b049a 0x4c36282170f12 0x986009877505de 0x54c0aa808505ed)) (q (w 0xa241a988268507 0x16ec2dc85ad01b6 0x45214cc02f041e 0x63449f41158bb6) (w 0x73c1c9418d8652 0xae624a88468537 0x1a5a17bc54d0edd 0x1e2c2ba842306ea))) (q (q (w 0x52e0a5885e866f 0xcba1aec07511ad 0xf361ae83758232 0xffe07b80e7065d) (w 0x59a07bc0f70f51 0x39c4084167899a 0x39c07b832e81cf 0x7cc48d40e78f96)) (q (w 0x107624b87d881ef 0xeec1a1442381e6 0x152c3b743438db6 0xc8424283308857) (w 0x23843b74331877e 0x106402685e488cb 0x50425b879509e2 0xb8220cc1b70416)))) (q (q (q (w 0x239a02bc05900ae 0x5da02cc11b01c6 0x99c16242e385c6 0x11a618f87d104cf) (w 0x9863b082610dc1 0xfca218c4310c9d 0x4c3ad40338066 0x17142e9836a87e7)) (q (w 0xb0406786b686d7 0x11f629f88ca88ef 0x120e4c4823b065d 0x122e47f83e9065d) (w 0xb0218dc31b0b9d 0x1fbc197447d88fa 0x12461bb88ec891f 0x1d1a0e3c1c710f5))) (q (q (w 0x115a264c75300ca 0x12b417c44578712 0x12b62e7838c85f3 0x1142266c3171255) (w 0xdd40aa4451869a 0x36e00480da89c7 0x2152166c2cd02ed 0xb6a277c8571206)) (q (w 0x195427142db83ba 0x5da0eec1dd11b2 0xe1c0d340f381e6 0xcb40c341a7814a) (w 0x3940b181a70702 0x58e08688c281cb 0x61e36789350dc1 0x66011801f0031)))))))))) (q (q (q (w 0x147200fc0f902ed 0x128c00c41a78a56 0x152c3ac44a38926 0x13c621e801889c7) (w 0x1e7a280c98b08bd 0xd5420245158d3e 0x145e067813c880b 0x1582265c4cb0031)) (q (w 0x5da28fc31f12a6 0x126c1f443198632 0x6426883ce87d3 0x11d61a68474879f) (w 0x1a9219ac33502ed 0x21a40bb44d187e2 0x134624984d08a43 0x14f4068863f0d6d))) (w 0xc8431085631256 0xd18566 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3910970977696532963332),(3,1491011),(4,161634048204819),(6,4685909894469454929945),(7,292768064196575261),(8,19949194611137382822494212),(9,2072663),(10,900821092691943571),(11,163),(12,14631420108),(13,309517048790827842191902367769),(14,497709930947489951444236419220),(15,10537312308),(17,119860593524883),(18,702641815212294172),(24,69825297080375),(25,7637681711578803675270),(27,10268778629),(28,125906430894213),(29,14905446628855973863456),(30,114362699776135),(31,17047003262),(32,16980385925),(34,60755200895666459170111621),(42,14765432979),(43,855785096552194183),(44,869295344135118995),(46,1761387),(47,1008912431551160473),(48,628949710548619545502945837216),(50,1139537711398584407),(51,144128933447737351),(56,8523301086194899755143),(63,1143996227424518168),(64,6789122479188066156560),(67,7416460411875863240849),(71,125908846977172),(75,391848905266143257),(77,262462331050229583409802633222),(78,562980193548083220),(79,9961593115210722435078),(80,67102393575606632236327047),(81,139103321989301),(85,626464157218677831915835392145),(86,123314344747336647575863325),(87,68727664549933),(88,125907571515539),(90,1139536614907396302),(92,62870046294216368882516103),(93,515044718533180521813973803150),(94,7416460411875863240837),(96,1033125767164584837124),(98,15369576611),(99,13490135173),(100,15101173956),(104,37782326455716179423436829),(108,876630),(109,727992162191338193253480701956),(110,69825498636355),(111,8523702366),(112,2213847997219260760069),(114,5172564149018489470253818430251153),(115,999917328266420381),(117,864790092891242603),(119,1031424932129742981),(120,10268876934),(121,10268876852),(122,8264852992934283845665),(123,1153045214564720797),(126,2555846072693502838372161886076950),(129,8522967772538641825847),(135,9445746396615620960409),(138,1906761920934667505250779770560516),(139,212945636025492529259076435972),(142,1153045214430617760),(148,9297983259302731743356),(149,14698127508),(151,139101375537300),(153,532374972646880869494751961108),(154,968373436022988947),(155,106113812078644),(162,42540448154296152099453737660669501601),(163,6641530511650326749316),(164,1035913686403522593),(165,6789217054780443140229),(166,53331481591837),(167,123708212748441),(168,8043748802220925706402),(174,4685864843627626668057),(177,963857185367072791),(178,51682885181459),(179,123709756268701),(180,1153045213423935648),(181,7416419880578728534151),(182,8302034753246343700625),(184,562980193548083225),(185,8302025738900263403679),(187,1474612),(188,4686035980413332348953),(189,1013430326641557663),(190,1153060607929049303),(191,139103657795741),(192,5111711971772587458231506138464396),(194,756692158841544836),(195,1135012670489198653),(196,125909182554260),(197,16980385975),(198,36557684857128993526488914619855372424),(199,138553834873033),(200,564558995374142371189595635844),(202,3210048755436209037334),(203,9335079425376905306260),(204,16980410582),(205,9445881505703953678511),(206,571992890830938160),(207,3579060193705750372372),(208,32989308690452),(209,1040445877025054856),(210,67),(211,314474553006017673191443873838),(212,67103020796430335752716433),(214,391842306719981593),(221,53332421533776),(227,563003286043729937),(238,6789217058079112331409),(244,572025878663061566),(247,292764215503224854),(250,69827176030239),(254,15504015486),(255,140202430685341),(256,86321931657268),(257,15100780692),(258,3342435),(259,3186787),(260,38387305919408948053024799),(261,17593863946245),(263,160531650748420),(264,69825297277007),(270,1031423831342989446),(271,810742502202318980),(272,1026915284316102788),(273,1026919682631049348),(276,161631296610310),(278,4612109407376003186714),(283,819741999438700567),(284,2089128),(285,8117414157133750182035),(286,869298643609600052),(287,1801492083522560018),(288,562985690569318417),(289,139101174472756),(296,1148541613997547677),(297,905324692319305875),(298,1806001728584532012),(299,436900847075696657),(300,163424105150056199035300134916),(301,102266259734690),(304,1135024766795030652),(307,490925348289355796),(308,59927746158624),(310,105016045478050),(311,4685909879624235933725),(312,139653479907382),(313,572010482681241625),(314,138553834700996),(315,1376382),(316,138553834578084),(317,1040445326866129032),(321,475423987851927017787237761169),(324,47832917008403),(325,69827377741871),(326,15503786110),(327,247727118711201797),(328,1031448024357388488),(330,139654017433743),(332,2150150839200986629870799672246293),(333,436884902009765913),(335,76473007681313984501850274),(336,2535541388632694783153534759567392),(340,17613609744134922034277388468646780950),(343,869296994543485073),(348,8080520668986331078804),(355,633893309312767021187264168093),(356,562985691106394148),(357,1031427681043259561),(358,103366442254388),(363,512567930690257331173469520005),(364,4685896380919645937668),(365,7674561691126296838279),(367,3210012722241076428825),(369,106115154288692),(379,1867959),(380,53332421566486),(382,391843407707971604),(384,7895909108658213396501),(385,1153045214363123871),(386,1148541614803345562),(387,35738154639377),(396,15100780596),(397,123617277219031559224901678),(401,21104029996758301810087555691694211118),(402,14942295096402295488540),(404,869298643609600157),(405,232759023551496071958751133700),(406,851279847053607069),(407,9798992004),(408,563003283292266521),(410,106115556941876),(411,21104030036375405381759748364321636396),(413,67625804152854),(415,138553834741956),(416,32989040255012),(417,138551955603624),(418,1031445274437066899),(419,42885718728743),(420,8080394567646874599564),(423,14352044306644888551455),(424,15089733919008555704326),(428,8322211907),(429,572024227247915055),(430,7416419867934277705863),(435,572025876515373109),(437,262462633466165444101101944862),(439,869299743725289634),(440,869299742987010207),(441,140200686117036),(442,716156463525970052),(444,828750302635278470),(445,572025875844210733),(447,4503148070659668846165739286274198),(448,77075699505508196780597405),(452,68725852823612),(454,123315045764145495862165536),(458,138553834701001),(459,122060220211335),(462,47832446869511),(467,547227834528895546174341185669),(468,21743837188),(469,69825095983126),(471,14942159953224739758086),(472,887298196832829572),(473,562985691240636452),(474,1751949738842415122),(476,139103590523081),(479,562979093835128857),(482,125357748551812),(483,53330676531217),(484,179225630400518),(485,1013429776953180305),(486,60755311558117602966560900),(487,8302016730051741024391),(490,14698111124),(491,121509860581509),(496,828750302903738504),(498,76776087717974078922424480),(500,15100780691),(501,15053020595190753755202),(503,562979092895604761),(505,16980426966),(506,15436800054),(507,69827377619015),(508,50033617788953),(509,125908712800453),(510,562985691106377760),(511,10537312390),(512,563017030140936269),(514,4611978782643293782047),(516,11275305047),(519,423386197419933718),(521,1153045214564442269),(522,17114398774),(524,3579060180511342379026),(526,123708817088660),(528,4095654615407145836550),(529,1013422629590573209),(531,123708548292741),(532,125909182669001),(533,1867991),(536,16912449560),(538,144295842228684622966291126048652481576964),(544,123709756448921),(546,572025878663061551),(547,4686035998007800373303),(550,92368775725188),(551,58337681405931764137042065),(552,562985691509088288),(555,2535541389538946371962991991324701),(556,423386198426509337),(562,15436841161),(564,572025875709927444),(566,8522967767039405907993),(567,119860593524904),(570,14352044306644888641580),(571,19949489871648497523171334),(574,4612172442925298786324),(577,66497856775239681491214470),(581,120959769223302),(583,824246153520398468),(584,7121271975399778410631),(590,69820151979125755559075862),(591,711647912471830561),(593,16980353230),(598,2535563673064448460004732304719904),(600,436899747496984607),(605,436893149621911583),(612,8523359642337313751164),(613,1148541615004565708),(614,562985691240636436),(616,140754468765915),(622,9408843893572164190367),(625,15504015446),(631,633902376256387107658237477009),(632,1013429776953229513),(640,26297162162413942295543812),(644,129757741654180),(648,7181320242),(650,119988322846223092274110468),(651,238708374114582547),(654,37782953658532082238308398),(655,563017027187785773),(656,103366442295348),(659,138554371571884),(685,127008626425952),(692,1013420430231478408),(695,8522967767039607234585),(702,47833453633555),(708,2150098844208105591415719610859524),(712,563003286043729945),(714,1787965337157812228),(717,1823994134176776196),(718,1842008532686258180),(719,571992890495377446),(722,3318031),(724,3252501),(730,3318049),(732,3252517),(734,3350821),(736,3252519),(738,1769972931565568044),(740,1783483730447679532),(741,14362640470),(742,1819512527466643500),(743,1842030525603495980),(748,292763115857379348),(749,423386197420032007),(751,10268778631),(753,3318087),(755,14942340130748496445506),(756,14610298737421724516418),(757,1787978535861379090),(759,125358956986572),(761,3318109),(773,1008886589873487968),(782,725166955476254736),(783,2435177404754204606468),(784,563000534513369133),(793,47832447107091),(799,391858251249369095),(800,7268841412844082880644),(810,6789217058628868120709),(811,436896996973273119),(816,8301899612812734611484),(817,572004985794191385),(826,8412620622303874842777),(827,711649014467035166),(832,391848903789715464),(841,8301904129062719357064),(843,262470492037476332793191841836),(845,1144031963700273247),(846,15504015414),(847,14647012062339038109700),(849,69824827285535),(850,1153060608130384076),(852,81370370785312),(857,563003286044024861),(861,119687567288493311217205314),(863,120959769190533),(864,92369245610118),(865,391847256133115929),(867,572004986935042073),(884,127004062433308),(895,828750302635253896),(896,391848905400557599),(902,15503786038),(905,572025879535558743),(906,905329640121639065),(916,8301904129062719258757),(918,824251101054427268),(928,423386197419933721),(936,4685909891719534927897),(943,69827377856604),(953,391843405828792327),(965,69827377741886),(966,572025877991710751),(971,572025878662799391),(972,2435168396455438237700),(974,51682885394454),(975,34088551882774),(976,391847256133115935),(977,56826191963905616159858828),(979,1013428127551529110),(981,13490364549),(983,9297884160865784561694),(985,101716972797976),(987,140204712665245),(988,14765432985),(990,55616233081574214498517022),(994,101709120978968),(995,1013431975908999325),(1000,69827377856572),(1001,55616233081574212350754844),(1002,869283249036443676),(1005,30240126828564),(1007,869295893689606294),(1011,68723436593188),(1012,16979828884),(1013,756693258352181276),(1014,101715093667892),(1015,100615985537171),(1022,7674552683927042113669),(1023,77378373745326614956466321),(1025,563017030140657693),(1026,112713432014996),(1027,15369576469),(1028,15089828501747556081668),(1029,571992890495352870),(1030,3910970977696532979718),(1031,15369576612),(1034,127008626180150),(1035,34088551882790),(1036,69827377725500),(1038,77378373727307818400473245),(1040,114905475416096),(1044,122408425186410819356295234),(1049,30240126844950),(1051,761877),(1053,15369273477),(1056,1144031964371361887),(1058,572025878662602781),(1061,68727664451629),(1062,7416419872882147139732),(1063,7084252354570109820981),(1064,562985690770677785),(1065,572025877991792671),(1066,633883637795502616463772221585),(1069,62870636662092569238446216),(1070,66497856833787026402869393),(1072,101167217803417),(1074,725165861937610782),(1079,716156463525953590),(1081,5131994375935777747448446611333268),(1082,13154820249),(1085,563003286043754525),(1088,572025877991931983),(1090,572025877991768095),(1093,118479379190005248588890142),(1097,53332488593440),(1098,69825297080351),(1099,869283245211238428),(1100,16912310332),(1102,8389484636),(1103,68725651243067),(1104,8301863596116719902868),(1106,7121271962204766388372),(1108,69825297129531),(1109,572024229395554336),(1110,572025876515348512),(1111,562985691508899871),(1112,15436537982),(1114,247725469846462489),(1115,1499262),(1117,13154820243),(1118,123153758814262),(1119,69827377872990),(1120,828761848916754589),(1122,125356742189110),(1125,563017030878896181),(1127,515044718053547161499015979150),(1128,828750302635163781),(1133,828750302635262087),(1134,99517077823622),(1136,15369732297),(1137,563000535318634528),(1138,391858252256043033),(1140,16912310364),(1144,436884899660742676),(1145,123615875086315979421130761),(1147,77380661294709194334920854),(1151,120959769223301),(1157,15369576596),(1159,1405091241687656415246162025162602923925118998),(1160,218256011206660),(1161,704579),(1164,1679508),(1166,67623992074276),(1167,571987392802840601),(1170,163427732517905444268813729798),(1173,32989040254996),(1174,107756166488114),(1180,53332622385169),(1184,8302034753246343667857),(1187,1013398437381013534),(1188,213308208881668),(1190,35737819275296),(1192,292749920375586836),(1195,14905541237436584566837),(1196,391843406298685460),(1200,572024227046481959),(1202,53332488167441),(1203,391848903789715476),(1209,1071983718800367782),(1212,1376310),(1213,1842030526073356337),(1220,8117414157133615865989),(1222,127005807853622)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2719864,get4 s2719864 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2719864 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b52091c1231149 0x185c0bb8637010e 0x95c06885910356 0x21e24286d109da) (w 0x1b6a12bc0ed1009 0x41c20c45259216 0x138426e416582ca 0x10dc214846e8833)) (q (w 0x10f636a86db087a 0x262237c7b302ed 0x76415c83490672 0x3b4292409987e2) (w 0xd262a586dc8673 0xd2436b8841010d 0xce432c82770ae2 0x5ac360815487e3))) (q (q (w 0xfc436687c50242 0x5ae09d838b03be 0x6c413b84bd09d9 0x1964242816b0cf2) (w 0x4cc32c416b8672 0xbec06580f911ba 0x1b6c3ff83bb1216 0x25942b186170612)) (q (w 0x13942c285510d2a 0x9cc33c85710aba 0x5ac31b82770d9a 0x11e447086da81f3) (w 0x14c21040f981f2 0x1d44389840105f2 0x1b5c420810d0e82 0x9dc2a885710dbe)))) (q (q (q (w 0x5ac31b86cd01f2 0x23fc16b83d681f3 0x1fbc038844d00fa 0x185c32c86dd0c3a) (w 0x59449c85910cf2 0xe2c2a786d71082 0x9dc0b586370ae2 0xf4c1a1407181f2)) (q (w 0x87a03ec55d0dba 0x148c24b844d00aa 0xf8c2818275006a 0x1b6c21e83bb101e) (w 0x1c436c807d006b 0xd2436b40558aba 0x1b5402a840900e3 0x1f625e820880ab))) (q (q (w 0x1b5207cc4b702c9 0xd5400d4035806a 0x4ce3dc81768037 0x212c18882b508ed) (w 0x4c3bf41658aa2 0x6c6178817682d7 0x8260e080d50bb1 0xe4c465825f1239)) (q (w 0x5da10fc31304d2 0xb3c0bb421b8436 0xb3e193817684d3 0x5da16bc33302ed) (w 0xb4c0bb42d185a2 0xbc63d1817685a7 0x5da074c0e902ed 0xbbc0bb40fb81f6))))) (q (q (q (q (w 0xbce179817685df 0x5da10ac21502ed 0xb9c0bb42e585ca 0x85e10b817685cf) (w 0x5da111c2bd0445 0x21d40bb42fb865a 0xcb642a8176864f 0x5da129c25302ed)) (q (w 0x23040bb43338f56 0xd0e46281768673 0x5da09ac13502ed 0x17c0bb434990c2) (w 0xfc632a817680bf 0x5da00ac01502ed 0x2f40bb44218e2a 0x3be0778176817b))) (q (q (w 0x5da1c0c38102ed 0x19d40bb42cb8596 0x28e051817688ef 0x51a032c2bd00c9) (w 0xaf400e4147857a 0x60615e8180803b 0x3aa26ec8bb02ed 0x8740bb40eb857a)) (q (w 0x64615e8190843b 0x5da01cc03902ed 0x1140bb44418882 0x9861308176808b) (w 0x5da141c2bd0505 0x108c0bb414b8296 0xaf615e84c88847 0x5da264c4ef02ed)))) (q (q (q (w 0x3940bb41dd83ba 0x5de34f813e81cb 0x125624a84a50031 0x3421cac3950eb1) (w 0x34616a8007090a 0xe0221bc43709e1 0x5ba270c2fb10ba 0x16c10e416f88e6)) (q (w 0x16e26e83d907c6 0x2f210ec30d0635 0x152c23240bd83f2 0x30c485876e861b) (w 0x123401187a70a96 0xca011c30d092e 0xeec48583db072e 0x544267854b0ede))) (q (q (w 0x123400b8019086e 0x8e011830d092e 0xce207849d08c5 0x1a5a061c1f707e1) (w 0x11d44a441519156 0x85c4078746861b 0x8040ad431b8dae 0x13b4259845687b3)) (q (w 0x1b5c36c81870cb2 0xf6e29f8560830f 0xeec21284a304e9 0x1d41ef88e1080e) (w 0xeec06380b1065e 0x2c4197807507c6 0x1c1203ac0c70776 0xf72058c23702c6)))))) (q (q (q (q (q (w 0x12d416c40c787a6 0x3a4197416381ae 0x16a11bc90b0666 0xeec0628429086e) (w 0xcce21c801880b7 0x72436881870dc1 0x121436c86cf0cb2 0x61e27281750dc2)) (q (w 0xf21eec0230da9 0x1b5436d843d0776 0xf7436b8013006a 0x11ec0578696806b) (w 0x154367800d1152 0x111436886df07ee 0xd436c84b50802 0x25e2006c4090aa2))) (q (q (w 0xd436c800d0ea2 0x1fac0aa400d84ee 0x1b7c2a486e300fa 0x4c1c581870da2) (w 0x116c01a86d901e6 0x1b3400686370fda 0x1cb407786da807b 0x3431b86cd007a)) (q (w 0x15444018658807b 0xf4367827705c6 0x1b343f685210612 0x18dc01a86d90812) (w 0x21c204403d801a 0xd436c8277096a 0x196419a806080fb 0x19e41a581df00fa)))) (q (q (q (w 0x15c425a87970f16 0x1024367846f04ee 0x18dc01a86d90026 0x1aa203ec03d001a) (w 0x3431b80f303a2 0x21e01a86d900fa 0x61c32c84a508a5 0x3431b80f308b6)) (q (w 0x1b6403e80130716 0x10640cd40af806a 0x7fc1c380af0032 0x116c0c386590b1a) (w 0x111c37186570cf2 0xe2c36c803d0812 0x2be009803500fa 0x10b43fe82db0899))) (q (q (w 0x11e424a84eb014e 0xbec270809505e2 0x21c30b80af0702 0x111c37180f30d2a) (w 0x1fac32c86790812 0x4c22d838b030e 0x1f432b800d0c6e 0x21e01a86d9007a)) (q (w 0x1b405b826b05a1 0x1b52036c0a7089a 0x1b403c821b008a 0x1fac07980e5012a) (w 0x21c255800d0c6e 0x102422386e30702 0xbec01e86570cf2 0xe2c0c386590d2a))))) (q (q (q (q (w 0xd436c845b00fa 0xd3425640458026 0x1b61e381d106a6 0x185c27080450929) (w 0x1b7c1c0825d00da 0x1b8c07986d10d2a 0x196433c8409088e 0x116c1c581870fd6)) (q (w 0x195c00686370026 0xd436c803d00fa 0xf5c35f86d4808b 0x23dc2bd81850a6a) (w 0x1b8c2c68045070e 0x196433c8409088e 0x116c1c581870fd6 0x195c00686370026))) (q (q (w 0xd436c803d00fa 0x1b3a006c0870956 0x11ec0d3403d80aa 0x154446583171032) (w 0x1c4c22288a9001a 0x1b4420480350db2 0x8e43718841007a 0x3601a86d908b6)) (q (w 0x11ec13188ad02a1 0x73c1ad83930902 0x154418b88191196 0xf625e8894806b) (w 0x3a006c00d00e1 0xa24492400f86aa 0x15612f8340808b 0x1b61b28227102d)))) (q (q (q (w 0x13e40b804f0f3d 0x1c601180130ec5 0x8c038854507e5 0x160c1f686a480e3) (w 0x1f624c88e10932 0x13fa043c4290169 0x160c2688437028a 0x15c403e80870932)) (q (w 0x4f2038c02300e2 0x79c16a80b10356 0x126408e84cf00fb 0x51c23340878b06) (w 0x109403e8041014f 0x7cc087808709ee 0x32c2c18499023a 0x29a03ec49908a6))) (q (q (w 0x3dc27b8453084a 0x4c32284cf0082 0x160c24c810f00fa 0x1f617a800c8083) (w 0x1d1c0be82910e95 0x10403885830026 0x2a412d40418146 0x2032038c3ed119e)) (q (w 0x6bc0074087809e 0xd944b08816801f 0x29e2a6864a8147 0x32054c8370ac5) (w 0xd5c1b340af8596 0x1040c587048163 0x2de18d8758816b 0x6c4210807508ed))))))) (q (q (q (q (q (q (w 0xf14021826881df 0x3bc19380f30362 0xb3c0b781348087 0x4dc16683b1066a) (w 0x6c409183270266 0x90c25440ef81e6 0x7e41cb8471059a 0x49c46d81570fbe)) (q (w 0xc9c20580f30362 0xf0c02140f78266 0x2dc19380f701de 0x2de126800c8087) (w 0x32077c33505a5 0x1cc19740f7842e 0x43e02f800c80e7 0xcba08ec1b10599))) (q (q (w 0x213446d80bd04a6 0x2ea05ec1b103f2 0x115448c83fb0876 0x30c22083490442) (w 0x8f4157832d0526 0x10c22d81390042 0x47416782d7066a 0x7e40d8815511b6)) (q (w 0x232021c1b103ba 0x6c4349803711b6 0x2f4021808d83f2 0x23605e808c8087) (w 0x62427a80710031 0x110403c83c50266 0xe6400b808d0d26 0xb5c19a81b10086)))) (q (q (q (w 0x2f40fc811d059e 0x5401b80728087 0x10c05e81b10d26 0x17c36e4015821e) (w 0x1a4a021c0150a9a 0x49419781b10296 0x55402180150236 0x5602181f90362)) (q (w 0x52021c1df06b9 0x153c383401581e6 0x1c6054892a80bf 0x1c24039c0750e05) (w 0xc842428564811b 0x2ee0c8800c8153 0x1d3205ec2490019 0xa042c440c38a96))) (q (q (w 0xe4c024838f0412 0x35418a8143027a 0x30601780c0821f 0x4940128641029d) (w 0xce208ec14b0236 0x1e43084123802e 0x49e3298677038a 0x6e401280790c1d)) (q (w 0x56c08d8127035e 0x3cc0d5815511b6 0x3cc450402585ce 0x552012c2e7004a) (w 0x80417380798356 0x5c173811d004a 0x6ac0ad802502ea 0x9617380250402))))) (q (q (q (q (w 0x47630581bd0ced 0x4741f8849f01e9 0x6ac09081250236 0x1e2012c02505ce) (w 0x96173802501e6 0x1d9a03cc4430795 0xc6405381cf0a9a 0x153433640f5804a)) (q (w 0x199a07ac0f50382 0x3d4053411b8026 0xb940064025804a 0x1db40118754814f) (w 0x476009870481eb 0x5b2075c51301d5 0x31414f41218936 0x49e0eb8482818b))) (q (q (w 0x392099c093074d 0xc5c23e40218042 0x4d60f1818c81cb 0x3209bc1d709c1) (w 0xab400641398556 0x51e152800c828b 0x320a5c2b10019 0xbbc006414f85d2)) (q (w 0x55e153800c82a3 0x32042c0850019 0x22c00640898112 0x1ee03d800c8117) (w 0x32037c06f0019 0x854006407780ee 0x5be176800c82db 0x320bec22b0019)))) (q (q (q (w 0x8d40064185845e 0x626119800c830f 0x320c6c2130019 0x20c00641918432) (w 0x66e118800c8107 0x320d3c2f30019 0x92c00641af848a 0x36123800c8363)) (q (w 0xcda080c1010a2d 0xaa41c741bd8a1a 0x11ec25841dd8722 0x80607b850683c7) (w 0x8260c4814f05c1 0x5f4194421386ee 0x85e234836a842b 0x13cc20d83890541))) (q (q (w 0x4fc01582c28433 0x15343bd421b81ae 0xc54070810e8443 0x322070c1c101aa) (w 0x7c07740c98782 0x43e01b872881df 0x1bfc0ac8125065d 0x1c0c2a6874c824b)) (q (w 0x8ae009864e844f 0xcba117c0130ea5 0x1c32118c1250bbe 0x8ce3a686850d46) (w 0xb0a11ac02f041d 0x4fa11cc0cf056e 0xdd2028c04d00a2 0x1dc197411f823e)))))) (q (q (q (q (q (w 0x61c28540838106 0x64441d423d87a6 0x177c03e87bc8323 0x1f404587bc8487) (w 0x4964688124848b 0x3cc0d380f704d1 0x1d9403a8748848f 0xacc02780448493)) (q (w 0x1714445404586a6 0x68618881a08497 0x936230841f08bd 0x13220c5c18b0e15) (w 0x43c11841fb83f6 0x1660fc805905d6 0x8c618184d70031 0x13f427d848d086d))) (q (q (w 0x94c26a84ca84a7 0xdc197425b82d2 0x25ec1f540378bbe 0xd5408281dc84bf) (w 0x1dfa082c2d5000e 0x6d408241dd81d6 0x7c40ed8610820b 0x4e40a3838084c7)) (q (w 0x9ae1be81d90736 0x188213bc42f0975 0xa6408a821f09ce 0x13341d9802f0566) (w 0x69c0f683d8822b 0x52c22741ed8116 0xa0410a81b08503 0x6c60a7814b0112)))) (q (q (q (w 0x85619a815104d5 0x9ae09e88f30285 0x7cc1d18147058d 0x5360e1814c8503) (w 0x4660ad8119006d 0x75c04a8145017d 0x1f9c11a81a0812b 0x87c14e85bd0b9e)) (q (w 0xc5c0e7829b071a 0x17040048594817f 0xacc18682c88013 0x2940ab8296828b) (w 0x2962988185070e 0x82c2e4839d0011 0x9044a684510282 0x224a004c10d0396))) (q (q (w 0x5432441cb8902 0x8d6188889e83af 0x17220ebc1d70e39 0x1ec197417782ee) (w 0x1254336406f80de 0x1dec3b7833111c2 0x1acc24282188483 0xcc432e4219863a)) (q (w 0x72410c42898e0e 0x1c1c08286888393 0x6c3a941058ed2 0x86600387030d0a) (w 0x20ca144c2890c75 0xc5c42742918d3e 0x2de0c680b68527 0x1d9a0c6c5470ea9))))) (q (q (q (q (w 0x644197417f82fe 0x24c03d8134852f 0x1ee00b81d91312 0x4d6188831f0b91) (w 0xdc214cc4f507c5 0x5c40e429b802e 0xa8600b8328853f 0xe02152c01706dd)) (q (w 0x5c1bf42a7802e 0xaae00b88728553 0x9b2055c0170155 0x5c09b426d802e) (w 0x85600b8214826f 0x6c2140c0170501 0x5c0fd41b1802e 0x38e0718036802f))) (q (q (w 0x76409c829b073d 0xc5413741fb853e 0xa6e044856884df 0xdaa156c167086d) (w 0x12fc1fc878b0516 0x434159890e8517 0x94621b8250855f 0x123a033c1cd00cd)) (q (w 0x51c15042b1884e 0xf820fdc29f03f6 0x6440cb41eb83d6 0xa7e04583e0832f) (w 0x56a055c4a70155 0x90c1bc415b81e2 0x96e2c0825a8487 0x8b2150c13906e5)))) (q (q (q (w 0x25ca0afc4c102be 0x38c092422d8a5e 0xade0b781e11142 0x149a163c1f904b5) (w 0x21409241398272 0x66c248408583ee 0x4ca092c7ef065e 0x4940a5807b00de)) (q (w 0x4b4197407b8fde 0x4ce0bd8018825b 0x7de34786a30e1d 0xa420b1c16305f9) (w 0xb5400385c9101a 0x58434f85b28523 0xd7c17f84af0f3e 0xb5400385590062))) (q (q (w 0x3541a0802f04e6 0x58615982c1019e 0x81c2a181bb0769 0x15ca0ddc20f0b6e) (w 0x84a103c52b0972 0x53c03d41318262 0x19b438f862b00f7 0x9ce1f9877a8427)) (q (w 0x1c6208dc11b0ce1 0x1452164c7610f6e 0x8d431085c90496 0x2e41ff424b8566) (w 0x2d605a87188173 0x19b432e81310ca5 0x5de0d081768263 0x59205ac0b50ec1)))))))) (q (q (q (q (q (q (q (w 0x212c1d5828b0216 0x141438441658aa2 0x19ac04b871c8597 0x8342b085190a0a) (w 0xa4c16082c50a7e 0xb3e1ed82c0859b 0x13641c280a1024d 0x197a050c1f10936)) (q (w 0x49e149860f060e 0x60415480930259 0x2940378079012a 0x1d6a049c4d903b6) (w 0x1c3a0c0c77d0a8e 0x153438741f18442 0xa4e22d827302c6 0x35c06784e90375))) (q (q (w 0x154449583411032 0x1d6a0ddc37b0566 0x1c4c3b442a987ea 0x151c34842d18a1e) (w 0x151c38c42d38d0e 0x151c3b642d78e4a 0xc440b042db8eae 0xb8e009876a82c3)) (q (w 0xb3a08ec11d0e1d 0x672133c31f04ce 0x1c1202ac31300aa 0x19b20cec70b0a96) (w 0xb020bfc77b02fe 0x2b215ac2b5061e 0xad42e785cd1052 0x2b606a81c3029a)))) (q (q (q (w 0x2ce29c853b0165 0x167a05ac0b50ead 0x672043c357010e 0x151c3ac419d8a9a) (w 0xd1419742b58eee 0x201400c42e58322 0x312173c4df09b6 0x129c24981491042)) (q (w 0x3163a688e108f2 0x1dba020c0410315 0x1043b380c5818a 0x5fa020c77b0e3e) (w 0x1dec02080e1018a 0x1b43cc40419226 0x2b43ed828f0202 0x102036c0d50386))) (q (q (w 0x4ba020c05d0a96 0x1b416186670196 0x244c40783bb041a 0x1d6415987470eba) (w 0x1b62a6870480bb 0x1043b0875b00ba 0x2b6470875880bb 0x244c07086670942)) (q (w 0x2d43ab87470eba 0x176020876100ba 0x1d6c02e85450ec5 0x26421b40418082) (w 0x46c09087c7084e 0x32c06a87af0956 0x434351803303ee 0xa4c17182d505fa))))) (q (q (q (q (w 0xce391845b04e6 0x9cc019854d0239 0xa54031403388b6 0x4a404183d3047a) (w 0x1fbc15881db02e6 0x1a3c0c4849b084e 0x384331811d0236 0xa4c171803302ba)) (q (w 0x9cc1ac816b0ae2 0x15143c2403388b6 0x9cc15e803300bb 0x106020801308b6) (w 0x942031c2210239 0x994495409983fe 0x1fa433640c58fb6 0xfd2080c0cb01aa))) (q (q (w 0x152c3bd8101018a 0x4c432f41018082 0x14cc1dc8018823b 0xcbc006823d0446) (w 0x8ec0a381850106 0xcf415582b9032e 0x154343871903b2 0x36253825d123e)) (q (w 0xd04090c20d0b95 0x343b182c90626 0x10406280cb0602 0x4041398065057a) (w 0x34032806c801b 0x1dd2006c10104e6 0x8b4023849505ca 0x20cc08d82250c3e)))) (q (q (q (w 0x43406b80d5019e 0x1e1439f824f05fa 0x18c3b082730066 0x40413982bd001a) (w 0x137c0d4400d8082 0x10621f83328067 0x2d2031c15710b5 0x201c3b240658026)) (q (w 0x8c39540c58e92 0x3d62a380f48203 0x8c2092c14f0249 0x1d1a094c25302d2) (w 0x152c333412f8186 0x12c41941318cda 0x68414881770d3e 0x18aa09ac92b026a))) (q (q (w 0xd2c34682410066 0x3fc2e588170a96 0x86c40681ab039a 0x36409a8001051e) (w 0x11a40d089130aba 0x342a880a30566 0x7ea019c7db041a 0x152c38c8705029e)) (q (w 0x152c34341478262 0x5242c281468293 0x15c4272855d028f 0x4bc19880330552) (w 0x4743334033801a 0xe8418481ba823b 0x15c4272855d0b0a 0x12c0a5814102af)))))) (q (q (q (q (q (w 0x19c1a588330c46 0xa440ec804f0212 0x1d3c38b86650d0a 0x28c0b0837b0662) (w 0xb9c073415d8aa2 0x18940a5815681cf 0x13c1a580670e32 0x20cc02581410356)) (q (w 0x39c34541098212 0xa4409881091216 0x5841bd833101b2 0x35c0ae85510146) (w 0xce00680330196 0x39e3a3854f0e05 0xcc084c1470551 0x3419884e50aba))) (q (q (w 0x78c34b40338ae2 0x7d406c884b0396 0xcc0db803d04ee 0xce00685511226) (w 0x1f9a01ec1a1042d 0x5941b585e91222 0x100406e884b040e 0x1e2c01e80d70aa2)) (q (w 0x13941688445096a 0x3401980f902c6 0xd406e89128067 0x34019838b01d6) (w 0xd60c687468067 0x152c3b185450301 0x92a01ec0330302 0x50425b84e7113a)))) (q (q (q (w 0xa1430f87730bb6 0x43406b80cf1066 0xacc17e81a50d86 0x4c6146874c81bb) (w 0x2024135806706a1 0x9c10981cd071a 0x1c7c346870b024a 0xcc43bc87370cda)) (q (w 0x1524144402781ba 0x53c05e40678ce6 0x20c2a48725007e 0x51e4c681890fde) (w 0x55e34885490cf9 0x3740988067028e 0xf401384e50662 0xf407c800d0066))) (q (q (w 0x3ac0d280be804f 0x3401e80270716 0xce3ce821a804f 0x99c2a880a30269) (w 0xaa42a580ac807b 0x244c01e806781ce 0x19a056c479001a 0x19e23c80ad051e)) (q (w 0xaa411c854b0241 0x2b6489803d022e 0x1c64382807b0c49 0x474154854b0292) (w 0xc84056828f00d2 0x50c02480671032 0x4a2024c00d027a 0x1d8c2c0806783ce))))) (q (q (q (q (w 0xb4c01a80f50eae 0x9c024807b85ae 0x5c40ce82a88093 0x27c059875e815b) (w 0x8fc1f3846b117e 0x150c0e988170bd6 0x16942da85c10452 0x4015802d040a)) (q (w 0x17342e482550006 0x1f6c051803d0b9e 0x68413385510566 0x1c6409287048003) (w 0x39c0a48023084e 0x408e82a90212 0x1ec2b889130aba 0x340138049015a))) (q (q (w 0x1d9c2a587568003 0x5cc0b380188007 0x251c016c49b083a 0xc01186670d0e) (w 0x199410187488007 0x32c06a80270006 0x109c09240018002 0xf640a87668007)) (q (w 0xb2c28482090edd 0x83c015813f01fe 0x6f42f4834b0b72 0xae28c820d0aa2) (w 0xb32024c5050e65 0x146444080490056 0x1f442a0820d090e 0xc841df83ef1032)))) (q (q (q (w 0x68417e828b02ea 0xc336402b84ce 0x2382001c68d0e16 0x153432e87090936) (w 0x1ee2a6867c8093 0xac17e80490005 0x27e2c381288093 0x124056c6610cfe)) (q (w 0x15c401e82270056 0x1dba015c2fd0aba 0x83428c850903fa 0x12619083ef059e) (w 0x225c001825b04e1 0x26416640498092 0x4c4024867f0e4a 0xae17e802b117a))) (q (q (w 0x1d943af847905c9 0xa4426180470a3a 0x28c1af82d90756 0xf433486c3021a) (w 0x35406b87490e5e 0x1262a8884b0056 0x19943a5823b052d 0xab434540b38466)) (q (w 0x2cc47084f90cd6 0x1f440d584790612 0x11c28e81410ebe 0xa4425584c30096) (w 0xd7c16c83ab1066 0x694361810d0146 0x1ba2023c5511096 0xc03d804b805a))))))) (q (q (q (q (q (q (w 0x89c2b880ad112e 0x32c2ae8049008e 0x401580d501ae 0x16ea023c00d004e) (w 0x1584107851b064a 0x14f442582af0682 0x187c125863f08d6 0x1b0c0868833050a)) (q (w 0x55a024c2b3034a 0xe44b80030096 0x19fc330802d0cbd 0x12445e81310006) (w 0x35406b80cb008e 0x9c000802b019e 0x10543aa4001801a 0x19f404c865c8007))) (q (q (w 0x23843b8402b8e22 0x43a7889d08f2 0x1b43ad4001801a 0x2dc15240478046) (w 0x18ac0a580890362 0x1260a7866d0ede 0x247c01e8047044d 0xad201ec001004e)) (q (w 0x157407a83950192 0x9c00682db006a 0x1c2201ec03d008f 0x1534024404b9216) (w 0x1242a6871e8093 0x50411981b30096 0x166c028804d0196 0x1164019851f0b9a)))) (q (q (q (w 0x112c1b0836901be 0x131c3518541075a 0x64c2a886c7110a 0x96a019c1ad020e) (w 0x22dc388865d03e6 0x12e2a686fc8093 0x22f400180490e3e 0x502001c033035a)) (q (w 0x41c3b98053032a 0x69412c82fc8067 0x22d410d83630066 0x41c00182b30d86) (w 0xce1db80188007 0x3400080030079 0x14744654001804e 0x134231833b098a))) (q (q (w 0xd3c2d0806b0016 0xff410f838f053a 0x259c08383f90052 0x3ac34081b5115e) (w 0xe18b83070716 0xeac22e810b0791 0x12241f384bf0892 0x25c28d85e30be6)) (q (w 0xc5c40c87d112ae 0x4ca005c38b01d6 0x624116844303ca 0x19cc3368653024e) (w 0x23c016868a8053 0x1074014849b04c6 0xa618b83070716 0x1464106850905ed))))) (q (q (q (q (w 0xa406580e5058a 0x2e2014c3170056 0x1bc03c80930306 0x76c3f7849b0142) (w 0x1994381862303fe 0xa43a687550d0a 0xc5c183838b0aba 0x35416640038006)) (q (w 0xe1c5800302ea 0x2c001855b0ecd 0x212c29e863e8007 0xe2c07581450c3e) (w 0x33c1a981a50566 0x43426688330436 0xe00182b30d86 0xa005c1db0059))) (q (q (w 0xe0068001004e 0x8c343800b0601 0x134c20940298196 0xa43a386850cca) (w 0x15742b8858702f2 0xc000838b001a 0x10741ca402981aa 0x1574014803501ea)) (q (w 0x32c001800d004e 0xae08087268053 0x134c0ed849b07c9 0xb63a386850cca) (w 0xa601380290189 0x199c34381db013d 0x15c41c5855d0046 0xe2c2ae8179005a)))) (q (q (q (w 0x364070402d8ae2 0x4001802b005a 0x133402f402b801a 0x4013802b0eae) (w 0x11c0148003001a 0x84444040018006 0x152c32540038986 0x63a006c0010c8a)) (q (w 0x4321800d0026 0x432380010c92 0xb9403b80c6804f 0x146420880a90c5e) (w 0xeec2818275067e 0x4321855d004e 0x432580010c92 0x6000800d0456))) (q (q (w 0x138c00080750e8d 0x1d43a6400d8a96 0x9e006876f0002 0xe2c2c381290e95) (w 0xa600081e10ae2 0x1c2415b88530d15 0x401382490002 0xae01380130eea)) (q (w 0x9243c680290d15 0x1dd401380130002 0xa601380130056 0x402c82b70cfd) (w 0x43c43782428057 0xac37e867d03f2 0xae000813b0f8a 0x1a4c07881870175)))))) (q (q (q (q (q (w 0x22c2a686fd021e 0x1f1401581930466 0xae00082490276 0x1d2c03e83cd0489) (w 0x78438e807d021e 0x1a2c01480010492 0xb43c68774805b 0x9c00980290056)) (q (w 0x1afc1de82988053 0x54c065892a8057 0x784094802b023e 0x43a5808b062e) (w 0x250413d84ca8057 0x6e424d82570c52 0x1a2c00784050cd6 0x1d2c3bb808b0056))) (q (q (w 0xbdc38480130eea 0x9c12480290002 0xb1c38e400f8002 0x3c00087770e96) (w 0x3e00082490052 0x1d4a014c0730001 0x4c2a680290162 0x4013800f00ea)) (q (w 0x3c03a87170053 0x1f4121402b8002 0x64c0f0811f0056 0x64403a80290466) (w 0x40138249001e 0xa8c0dc83fc8053 0xa403a828c8057 0x562007c001001e)))) (q (q (q (w 0xa6000815501c6 0x32c076809d0cbd 0x3c3b7402d8002 0x18ac015868c807b) (w 0x9cc0b78085056e 0x3c000824908b6 0x238c002402b804e 0x19b423c8555038a)) (q (w 0x18ac1f4845300e2 0x47c0a98283006e 0x1a3406583c303c2 0x1c04266892d005e) (w 0x1c2c15983b3008a 0xe2c18b803d0056 0x3c1398779034a 0x4013824908b6))) (q (q (w 0x1df412d874c800b 0x1c2c08f868d0f1a 0x1f408780590052 0x9cc002871f03f2) (w 0x9c22d8249001e 0x1d438440058002 0x3e2a680010e1a 0x409d80d10229)) (q (w 0x3c3a980278cae 0xe2c009800503ba 0x9e01380048057 0xb02015c02b0069) (w 0x409d82bf0182 0x189407680aa806f 0x1d8434d80010236 0xe442bc81d10a96))))) (q (q (q (q (w 0x21c13e827f050e 0x13c06c80370616 0x1e7c13780551016 0xd5c2b882b3000a) (w 0xd5c1b3802b001e 0xd5c081800f0056 0xae00780050056 0xac2a580750eb1)) (q (w 0x9c02e402b8002 0xe2c015801303ba 0x40c0154027801e 0x14007802706ae) (w 0xd403a82b4801f 0xae11780278002 0xd62d485c101b5 0xde1598113006d))) (q (q (w 0x409d85db0655 0xacc16082bf005e 0xdb42408234807b 0xa1401e84b70d76) (w 0x175401b879f1066 0xb0444c802f006a 0x409d81a5057e 0xbe00280d10566)) (q (w 0x4443d0809b1065 0xde0078716806b 0xacc25b85db0069 0x3fc0144035800a) (w 0xacc01a87d501fa 0xc4418f800501a2 0x3c0138013005e 0x401b807d0056)))) (q (q (q (w 0x3fc00e40298e9e 0xb401a80fd10ca 0xacc16a87210cbe 0xc7c00280d10002) (w 0xae009802f0622 0xd407e80ff0fa5 0x19ba01ac2b30002 0xac03e803503d6)) (q (w 0x344017831f0622 0x40458013000a 0x4c01480750eea 0x9e0078001004e) (w 0x4013854d0119 0x3fc00e8716804f 0x197c4068865081e 0xb4068844506f6))) (q (q (w 0xb5400980010e46 0x37c15985db0d46 0x7600284b50062 0x1f541a5830900c1) (w 0x1394068878b007a 0x1f435184b50ae2 0x10c0ad40298002 0x7dc0ef87530116)) (q (w 0xb5400e807d0052 0x14013800f0002 0x3c025401d8026 0x743864029803a) (w 0x10c07880808057 0x71c43d867d0356 0x15340f5865d108a 0x9c25a802b0116))))))))) (q (q (q (q (q (q (w 0x3c00e87c5000a 0x7c401480010276 0x160068013003a 0x143b7400d8e9a) (w 0x6000800d00ea 0x203c3a94005848e 0xf7a006c00101ee 0xeec11b83d100ee)) (q (w 0x3e18d80c30002 0x36000800d0026 0x7600080f7101d 0x3dc002880f0c85) (w 0x402d40058002 0x342ae8278804f 0x18a014c00101ee 0x126c010813700de))) (q (q (w 0x40f284d9003e 0x112423f815e8043 0x3e000800e8057 0x3ba016c0e904d1) (w 0x1d02017c00102a2 0x12d40f48751068e 0x87401d40318006 0x1444126838d0bce)) (q (w 0x1dcc00882bb0896 0x25340e581410416 0x1c0e781c911e2 0x408682f905aa) (w 0x3dc4078716806b 0xde000800d006a 0x3dc017880f0cc9 0x1dcc21a403d8002)))) (q (q (q (w 0x34c0a088e9019a 0x70c242814d033e 0x43416a80070aba 0xf401b40438002) (w 0x14007800d0086 0x3c00e8748801f 0xde2b7874c801f 0xf60da835505bd)) (q (w 0x82022c027025d 0x188a010c1ff00f2 0x1c33280210012 0x1d3c2ae82d50432) (w 0x1dcc1d740218eaa 0x7044a8803b0282 0x1d3c010803b863a 0xdc08682d5000e))) (q (q (w 0x860068045004e 0x10341a581390735 0x141423680290402 0x1a140a881e70e9a) (w 0x9c07b855d0e2e 0x11400686a30042 0x32c134400d8002 0x199431181bf12b2)) (q (w 0x16040a8802f002e 0x3400087550e2e 0x3c01380450042 0x1600080f7000a) (w 0x2a006c0010059 0x1a343368767003e 0x1d7a007c0010e9a 0x5a010c51b090e))))) (q (q (q (q (w 0x1c0a00bc0010b02 0x15a002c005003a 0x29c0d780bd04da 0xe419780010336) (w 0x3dc05380af001a 0x9a2002c0050002 0x400f400d8002 0x7e00080fa803b)) (q (w 0x48a008c0010021 0x41a140278002 0xb600082a68053 0x982017c00100fd) (w 0x421140378002 0x11600084408073 0xcd2023c00101e5 0x400a40498002))) (q (q (w 0x12e00081a6802b 0x5b2026c00102a1 0x4012404f8002 0x14600080a6804b) (w 0x852029c00103d9 0x40eb40558002 0xa0415083a48003 0x1262c0804903e6)) (q (w 0x3202bc2490c8d 0x192200fc01f009e 0x14215404f800a 0x192202cc0050eb2) (w 0x1d2a00ac005002a 0x1a743b7405b800a 0xe0c170405d800a 0x1c8a028c05102fa)))) (q (q (q (w 0x6643ba405f8026 0x164030c45b000a 0x164223871c80c7 0x1ae02e800500c6) (w 0x16403180310029 0x143b2805d00d6 0x552011c0230063 0x214c34581e10232)) (q (w 0x11c01880010096 0x2a023c0050c92 0x4b4028400b803a 0xa400f80270fde) (w 0x17a00fc0050e12 0x116c2728065006e 0x14011874a804f 0x184011c0050eb2))) (q (q (w 0xa402380228053 0x8c3b7846d008f 0x14384800506ae 0x206423f825e80a3) (w 0xc18e88510042 0x1a2c00f866b115a 0x1ccc3b880470cc6 0x9416a80290046)) (q (w 0xc8a00fc00500a2 0xd941af866b0042 0xc3a5846d0016 0x1a8c345876f0756) (w 0x1dc40008709021a 0xa4011803109ca 0xbdc0028007003e 0x12c14f4003800a)))))) (q (q (q (q (q (w 0x1d8c2a5877c803f 0xbc00640218006 0xc328804b007e 0x2c01a876c801b) (w 0x1e0400d86910ce6 0xec00180130f0a 0x4c3c2810d0f02 0x8400687550006)) (q (w 0x2e00180070e22 0x10405280950059 0x195c345400d8112 0x14c00f805703aa) (w 0x19ac0028649000a 0x143b7401b800a 0x11400c84370346 0x15a00cc08b0072))) (q (q (w 0x6c02780190392 0x1c2200cc0130862 0x1640038019000a 0xf3c245401980b6) (w 0xd4007401b8106 0x3e01e854704e6 0x15f4319824d068d 0xb7c1ce80110896)) (q (w 0x73c47881410416 0x343134011821a 0x19a43b4800903fe 0x3600382e3020a) (w 0x126c095841d0035 0xca00dc01d07d2 0x9ec0f2829b02f6 0x2430780890886)))) (q (q (q (w 0x6c08d866f0ca6 0xf40078011001a 0x2392004c547000e 0x187c16e85410a02) (w 0x7bc10580cd073a 0x240e089510282 0x1643848007021a 0x1d2c00280190016)) (q (w 0xc4584009800a 0x1dda004c0090a9a 0x1c72001c0050006 0x1a2a005c0050012) (w 0x10c07c866b00aa 0xdc00a80050e12 0x151c00580590026 0x1243b2400d8006))) (q (q (w 0x3e002804d0006 0x46002800d0ec9 0x100a009c0270169 0x146c24380910866) (w 0x12341ea8304802b 0x541f584170bde 0x10742ce85dd0752 0xe7406580cd0056)) (q (w 0x50409e868b00d2 0x18a40868067037e 0x4384874b0cd6 0x142c080070ee2) (w 0x4400b801300b2 0x24005804d001e 0x15240018547001a 0x6))))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h52 h56 h58 h59 h60 h64 h106 h108 h120 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2665 52) 56) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2719864 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 (R u1 Z836 1) 21),(R u37 Z1908 37),Z3774⟩,⟨Z182,(R u21 Z1131 21),Z2343,Z3967⟩,⟨Z515,(R u85 Z1475 85),(R (R Z2511 u50 50) u51 51),Z4052⟩,⟨Z698,Z1595,Z3300,Z4160⟩⟩,⟨⟨(R u65 Z31 65),Z932,(R u37 Z1970 37),Z3905⟩,⟨Z331,(R u56 Z1197 56),Z2371,Z3988⟩,⟨Z544,Z1519,Z2797,Z4073⟩,⟨Z771,Z1656,Z3351,Z771⟩⟩,⟨⟨(R u65 Z70 65),Z1027,Z2052,Z3927⟩,⟨(R u1 Z408 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2395,Z4008⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1544,(R u57 Z2928 57),Z4100⟩,⟨Z789,(R u106 Z1755 106),Z3501,Z789⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1078 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3947⟩,⟨Z488,(R Z1388 u89 89),Z2428,(R Z4032 u20 20)⟩,⟨(R Z640 u5 5),Z1569,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4131⟩,⟨Z810,(R (R Z1869 u108 108) u116 116),Z3645,Z810⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),(R u85 (R u65 Z862 65) 85),(R u101 Z1934 101),Z3866⟩,⟨Z186,(R u21 Z1143 21),(R Z2351 u42 42),Z3972⟩,⟨Z520,Z1500,(R (R Z2593 u116 116) u122 122),(R Z4057 u50 50)⟩,⟨Z719,Z1605,(R Z3313 u124 124),Z719⟩⟩,⟨⟨(R u1 Z37 1),(R (R Z959 u20 20) u51 51),(R u101 Z1987 101),(R Z3910 u50 50)⟩,⟨Z336,Z1216,Z2379,Z3992⟩,⟨Z550,Z1529,Z2806,(R Z4080 u36 36)⟩,⟨Z775,(R u37 (R u1 Z1666 1) 37),Z3415,Z775⟩⟩,⟨⟨(R u1 Z90 1),(R Z1039 u116 116),(R u57 Z2076 57),(R Z3932 u50 50)⟩,⟨(R (R Z455 u89 89) u105 105),Z1328,Z2409,Z4016⟩,⟨Z594,Z1548,(R u123 (R u121 Z3038 121) 123),(R Z4105 u36 36)⟩,⟨Z793,(R (R Z1788 u36 36) u51 51),Z3521,Z793⟩⟩,⟨⟨Z152,(R u21 Z1085 21),(R u37 Z2278 37),Z3952⟩,⟨(R u106 Z495 106),Z1425,Z2450,Z4036⟩,⟨Z656,Z1573,(R (R Z3205 u122 122) u125 125),Z4135⟩,⟨Z814,(R u37 Z1882 37),Z3665,Z814⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z920,(R u101 Z1939 101),Z3897⟩,⟨Z262,(R u85 Z1159 85),Z2359,Z3980⟩,⟨Z531,Z1507,(R u37 (R u21 Z2719 21) 37),Z4064⟩,⟨Z723,(R (R (R Z1631 u28 28) u64 64) u160 160),Z3318,Z723⟩⟩,⟨⟨(R u65 Z62 65),Z970,(R u56 Z2025 56),Z3919⟩,⟨Z359,Z1225,Z2386,Z3998⟩,⟨Z557,Z1536,Z2850,Z4086⟩,⟨Z781,(R u101 (R u65 Z1692 65) 101),Z3427,Z781⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1045 21),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3939⟩,⟨Z465,(R (R Z1339 u89 89) u122 122),Z2414,(R Z4020 u20 20)⟩,⟨Z612,Z1557,(R u57 Z3106 57),(R Z4109 u36 36)⟩,⟨Z797,Z1800,Z3601,Z797⟩⟩,⟨⟨Z174,(R u85 Z1107 85),(R u101 Z2304 101),Z3959⟩,⟨(R u106 Z500 106),Z1432,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4041⟩,⟨(R Z669 u69 69),Z1582,Z3211,(R Z4142 u50 50)⟩,⟨Z818,(R u101 Z1891 101),Z3697,Z818⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z925,(R u37 Z1959 37),Z3901⟩,⟨(R Z296 u69 69),Z1182,(R u106 Z2367 106),Z3984⟩,⟨Z539,Z1514,Z2753,Z4069⟩,⟨(R Z747 u143 143),Z1647,Z3323,(R Z747 u143 143)⟩⟩,⟨⟨(R u65 Z66 65),Z981,Z2044,Z3923⟩,⟨Z401,(R u57 Z1248 57),Z2390,(R Z4002 u50 50)⟩,⟨Z564,Z1540,(R u56 Z2862 56),(R Z4090 u51 51)⟩,⟨Z785,Z1750,Z3491,Z785⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1062 85),(R (R (R u106 Z2169 106) u108 108) u122 122),(R Z3943 u20 20)⟩,⟨Z476,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2418,(R Z4025 u20 20)⟩,⟨(R Z616 u108 108),Z1561,(R u57 Z3118 57),(R Z4125 u50 50)⟩,⟨Z806,(R (R Z1865 u108 108) u116 116),Z3611,Z806⟩⟩,⟨⟨Z178,(R u85 Z1111 85),Z2329,(R Z3963 u20 20)⟩,⟨(R u106 Z504 106),(R Z1443 u124 124),(R Z2483 u108 108),Z4048⟩,⟨Z684,Z1587,(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z4148 u51 51)⟩,⟨Z822,(R u101 Z1901 101),Z3746,Z822⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 (R u1 Z842 1) 21),(R Z1931 u166 166),Z3823⟩,⟨Z183,(R u21 Z1133 21),Z2344,Z3968⟩,⟨Z516,(R u85 Z1481 85),(R (R (R Z2588 u113 113) u116 116) u122 122),(R Z4053 u36 36)⟩,⟨Z714,Z1596,Z3306,Z4161⟩⟩,⟨⟨(R u65 Z32 65),Z934,(R u37 Z1972 37),(R Z3906 u36 36)⟩,⟨Z332,(R u56 Z1202 56),(R u106 Z2372 106),Z3989⟩,⟨Z545,Z1520,Z2798,Z4077⟩,⟨Z772,Z1657,Z3384,Z772⟩⟩,⟨⟨(R u65 Z71 65),Z1029,Z2055,(R Z3928 u36 36)⟩,⟨(R u65 Z434 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2399,Z4013⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1545,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4101⟩,⟨Z790,(R u106 Z1758 106),Z3505,Z790⟩⟩,⟨⟨Z139,(R u21 Z1080 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3948⟩,⟨(R u106 Z489 106),Z1421,Z2434,(R Z4033 u20 20)⟩,⟨Z645,Z1570,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4132⟩,⟨Z811,(R (R Z1870 u108 108) u116 116),Z3649,Z811⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u85 (R u65 Z868 65) 85),(R u101 Z1936 101),Z3868⟩,⟨Z187,(R u21 Z1144 21),(R Z2354 u42 42),(R Z3973 u50 50)⟩,⟨Z521,Z1501,(R (R Z2643 u113 113) u116 116),(R Z4058 u51 51)⟩,⟨Z720,Z1606,(R (R Z3315 u120 120) u124 124),Z720⟩⟩,⟨⟨(R u1 Z38 1),Z967,(R u101 Z1988 101),(R Z3911 u51 51)⟩,⟨Z343,Z1219,Z2382,(R Z3993 u36 36)⟩,⟨Z551,Z1530,(R u56 Z2814 56),Z4083⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),Z3417,Z777⟩⟩,⟨⟨(R u1 Z91 1),(R Z1040 u116 116),(R u57 Z2080 57),(R Z3933 u51 51)⟩,⟨Z459,(R (R Z1336 u89 89) u122 122),Z2411,(R Z4017 u20 20)⟩,⟨Z596,Z1553,(R u123 (R u121 Z3039 121) 123),(R (R Z4106 u36 36) u50 50)⟩,⟨Z794,Z1796,Z3522,Z794⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u85 Z1103 85),(R u37 Z2281 37),(R Z3953 u50 50)⟩,⟨Z497,Z1426,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4037⟩,⟨(R Z665 u69 69),Z1574,(R (R Z3206 u122 122) u125 125),Z4139⟩,⟨Z815,(R u37 (R Z1888 u5 5) 37),Z3666,Z815⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z922,(R u101 Z1940 101),Z3898⟩,⟨Z284,(R u85 Z1169 85),(R u106 Z2361 106),(R Z3981 u20 20)⟩,⟨Z532,Z1511,(R u37 (R u21 Z2720 21) 37),Z4065⟩,⟨Z724,(R (R (R Z1632 u28 28) u64 64) u160 160),Z3319,Z724⟩⟩,⟨⟨(R u65 Z63 65),Z971,(R u56 Z2027 56),Z3920⟩,⟨(R Z376 u136 136),(R u57 Z1239 57),Z2387,Z3999⟩,⟨Z559,Z1537,Z2851,(R Z4087 u50 50)⟩,⟨Z782,(R u101 (R u65 Z1698 65) 101),Z3445,Z782⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1053 21),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3940⟩,⟨Z470,(R Z1340 u122 122),Z2415,(R Z4021 u20 20)⟩,⟨(R Z613 u108 108),Z1558,(R u57 Z3111 57),(R Z4112 u36 36)⟩,⟨Z801,Z1801,Z3608,Z801⟩⟩,⟨⟨Z175,(R u85 Z1108 85),(R u101 Z2311 101),Z3960⟩,⟨(R u106 Z501 106),Z1434,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4042 u50 50)⟩,⟨(R Z670 u69 69),Z1583,(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z4143 u50 50)⟩,⟨Z819,(R u101 Z1894 101),Z3701,Z819⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z926,(R u37 Z1960 37),Z3902⟩,⟨(R Z298 u69 69),Z1190,(R u106 Z2368 106),Z3985⟩,⟨Z541,Z1515,(R u56 Z2767 56),Z4070⟩,⟨Z762,Z1653,Z3325,Z762⟩⟩,⟨⟨(R u65 Z67 65),Z982,Z2046,Z3924⟩,⟨Z403,(R u57 Z1251 57),Z2391,(R Z4003 u51 51)⟩,⟨Z565,Z1541,(R u56 Z2863 56),Z4091⟩,⟨Z786,(R u106 Z1752 106),Z3495,Z786⟩⟩,⟨⟨(R u65 Z118 65),(R u85 (R Z1075 u69 69) 85),Z2170,Z3944⟩,⟨(R Z481 u42 42),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2421,(R (R Z4026 u20 20) u50 50)⟩,⟨(R Z617 u108 108),Z1562,Z3129,(R Z4126 u51 51)⟩,⟨Z807,(R Z1866 u108 108),Z3613,Z807⟩⟩,⟨⟨Z179,(R u85 Z1112 85),Z2332,Z3964⟩,⟨(R u106 Z505 106),(R Z1444 u124 124),(R Z2484 u108 108),Z4049⟩,⟨Z690,Z1588,(R Z3261 u125 125),(R Z4152 u51 51)⟩,⟨Z823,(R u101 (R Z1904 u69 69) 101),Z3747,Z823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u21 (R u1 Z847 1) 21),(R u101 Z1932 101),Z3854⟩,⟨Z184,(R u21 Z1140 21),Z2345,(R Z3969 u36 36)⟩,⟨Z518,(R u85 Z1487 85),(R (R (R Z2589 u113 113) u116 116) u122 122),Z4055⟩,⟨Z715,Z1598,(R (R Z3311 u120 120) u124 124),Z4167⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),Z936,(R u101 Z1985 101),Z3908⟩,⟨Z334,Z1213,(R u106 Z2373 106),Z3990⟩,⟨Z546,Z1524,(R Z2802 u120 120),Z4078⟩,⟨Z773,Z1658,Z3388,Z773⟩⟩,⟨⟨Z87,(R Z1037 u116 116),(R Z2060 u120 120),Z3930⟩,⟨(R u65 Z437 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2400,Z4014⟩,⟨Z592,Z1546,(R u123 (R u121 Z3036 121) 123),Z4102⟩,⟨Z791,Z1761,Z3517,Z791⟩⟩,⟨⟨Z141,(R u21 Z1081 21),(R (R Z2196 u59 59) u171 171),(R Z3949 u36 36)⟩,⟨Z491,Z1422,Z2435,Z4034⟩,⟨Z647,Z1571,(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4133 u50 50)⟩,⟨Z812,(R u37 Z1878 37),Z3651,Z812⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z883,(R u101 Z1937 101),Z3870⟩,⟨Z190,(R u85 Z1156 85),(R u106 Z2356 106),(R Z3974 u51 51)⟩,⟨Z522,Z1504,(R u37 (R u21 Z2710 21) 37),Z4059⟩,⟨Z721,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z3316 u120 120) u124 124),Z721⟩⟩,⟨⟨(R u1 Z41 1),Z968,Z2011,Z3917⟩,⟨Z344,Z1220,Z2383,(R Z3994 u36 36)⟩,⟨Z555,Z1532,(R u56 Z2815 56),Z4084⟩,⟨Z778,(R u37 (R u1 Z1677 1) 37),Z3418,Z778⟩⟩,⟨⟨(R u1 Z92 1),(R Z1041 u116 116),(R Z2086 u42 42),Z3934⟩,⟨Z460,(R (R Z1337 u89 89) u122 122),Z2412,(R Z4018 u20 20)⟩,⟨Z603,Z1554,(R u123 (R u121 Z3040 121) 123),(R (R Z4107 u36 36) u51 51)⟩,⟨Z795,Z1797,Z3524,Z795⟩⟩,⟨⟨Z172,(R u85 Z1104 85),(R u37 Z2287 37),(R Z3954 u51 51)⟩,⟨(R u106 Z498 106),Z1428,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4038 u36 36)⟩,⟨(R Z666 u69 69),Z1577,(R (R Z3207 u122 122) u125 125),Z4140⟩,⟨Z816,(R u101 Z1889 101),Z3668,Z816⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z923,(R u101 Z1941 101),Z3899⟩,⟨Z287,(R u85 Z1171 85),(R u106 Z2362 106),(R Z3982 u20 20)⟩,⟨Z533,Z1512,(R u101 (R u85 Z2736 85) 101),Z4066⟩,⟨Z734,Z1643,Z3321,Z734⟩⟩,⟨⟨(R u65 Z64 65),Z972,(R u56 Z2031 56),Z3921⟩,⟨Z386,(R u57 Z1242 57),Z2388,Z4000⟩,⟨Z561,Z1538,Z2852,(R Z4088 u50 50)⟩,⟨Z783,(R (R (R Z1736 u36 36) u42 42) u50 50),Z3473,Z783⟩⟩,⟨⟨(R u65 Z115 65),(R u21 (R Z1059 u5 5) 21),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3941⟩,⟨Z471,Z1341,Z2416,(R (R Z4022 u20 20) u36 36)⟩,⟨(R Z614 u108 108),Z1559,(R u57 Z3112 57),(R Z4113 u36 36)⟩,⟨Z804,Z1809,Z3609,Z804⟩⟩,⟨⟨Z176,(R u85 Z1109 85),(R u101 Z2317 101),Z3961⟩,⟨Z502,Z1437,Z2475,(R Z4043 u51 51)⟩,⟨Z671,Z1584,(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z4146 u50 50)⟩,⟨Z820,(R u101 Z1895 101),Z3703,Z820⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z929,(R u37 Z1961 37),Z3903⟩,⟨(R Z323 u5 5),(R u56 Z1191 56),Z2369,Z3986⟩,⟨Z542,Z1516,(R u56 Z2768 56),(R Z4071 u50 50)⟩,⟨Z763,Z1654,Z3327,Z763⟩⟩,⟨⟨(R u65 Z68 65),Z1016,Z2048,Z3925⟩,⟨Z404,Z1288,Z2392,(R Z4004 u51 51)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1542,(R u57 Z2924 57),Z4092⟩,⟨Z787,(R u106 Z1753 106),Z3496,Z787⟩⟩,⟨⟨(R u65 Z127 65),Z1076,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3945⟩,⟨(R Z483 u42 42),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2424,(R (R Z4027 u20 20) u51 51)⟩,⟨Z618,Z1563,Z3158,Z4127⟩,⟨Z808,(R Z1867 u116 116),Z3641,Z808⟩⟩,⟨⟨Z180,Z1129,Z2333,Z3965⟩,⟨Z506,(R u21 Z1449 21),(R Z2486 u108 108),Z4050⟩,⟨(R Z692 u142 142),Z1589,Z3293,(R Z4153 u51 51)⟩,⟨Z827,Z1905,Z3756,Z827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u21 (R u1 Z849 1) 21),(R u101 Z1933 101),Z3865⟩,⟨Z185,(R u21 Z1142 21),Z2349,Z3971⟩,⟨Z519,(R (R Z1496 u89 89) u125 125),(R (R (R Z2591 u113 113) u116 116) u122 122),Z4056⟩,⟨Z718,Z1599,(R (R Z3312 u120 120) u124 124),Z718⟩⟩,⟨⟨Z35,Z953,(R u101 Z1986 101),Z3909⟩,⟨Z335,Z1214,(R u106 Z2374 106),Z3991⟩,⟨Z547,Z1527,(R Z2803 u120 120),(R Z4079 u36 36)⟩,⟨Z774,Z1659,Z3412,Z774⟩⟩,⟨⟨Z88,(R Z1038 u116 116),(R Z2061 u120 120),Z3931⟩,⟨(R u65 Z443 65),Z1326,Z2401,Z4015⟩,⟨Z593,Z1547,(R u123 (R u121 Z3037 121) 123),(R Z4104 u36 36)⟩,⟨Z792,Z1765,Z3519,Z792⟩⟩,⟨⟨Z146,(R u21 Z1083 21),(R (R Z2218 u105 105) u108 108),Z3951⟩,⟨(R u106 Z492 106),Z1423,Z2439,Z4035⟩,⟨Z648,Z1572,Z3198,(R Z4134 u51 51)⟩,⟨Z813,(R u37 Z1879 37),Z3661,Z813⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R (R Z906 u20 20) u50 50),(R u101 Z1938 101),Z3896⟩,⟨Z261,(R u85 Z1157 85),Z2358,Z3979⟩,⟨Z528,Z1506,(R u37 (R u21 Z2716 21) 37),Z4063⟩,⟨Z722,(R (R (R Z1629 u28 28) u64 64) u160 160),Z3317,Z722⟩⟩,⟨⟨(R u1 Z43 1),Z969,(R u56 Z2019 56),Z3918⟩,⟨(R Z349 u69 69),Z1222,Z2385,Z3997⟩,⟨Z556,Z1533,Z2849,Z4085⟩,⟨Z780,(R u37 (R u1 Z1678 1) 37),Z3424,Z780⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1044 21),(R u106 Z2161 106),Z3938⟩,⟨Z462,(R (R Z1338 u89 89) u122 122),Z2413,(R Z4019 u20 20)⟩,⟨Z605,Z1556,(R u123 (R u121 Z3041 121) 123),(R Z4108 u36 36)⟩,⟨Z796,Z1798,Z3525,Z796⟩⟩,⟨⟨Z173,(R u85 Z1105 85),(R Z2299 u173 173),Z3955⟩,⟨Z499,Z1431,(R (R Z2459 u64 64) u176 176),Z4040⟩,⟨(R Z668 u69 69),Z1580,(R (R Z3209 u122 122) u125 125),(R (R Z4141 u50 50) u51 51)⟩,⟨Z817,(R u101 Z1890 101),Z3670,Z817⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z924,Z1958,(R Z3900 u20 20)⟩,⟨Z288,Z1180,(R u106 Z2366 106),Z3983⟩,⟨Z538,Z1513,(R u101 (R u85 Z2742 85) 101),(R Z4067 u36 36)⟩,⟨(R Z745 u143 143),Z1646,Z3322,(R Z745 u143 143)⟩⟩,⟨⟨(R u65 Z65 65),Z980,Z2042,(R Z3922 u20 20)⟩,⟨Z400,(R u57 Z1245 57),Z2389,(R Z4001 u50 50)⟩,⟨Z563,Z1539,(R Z2856 u120 120),(R Z4089 u51 51)⟩,⟨Z784,(R u106 Z1749 106),Z3488,Z784⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1060 85),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3942⟩,⟨Z473,Z1353,Z2417,(R Z4024 u20 20)⟩,⟨(R Z615 u108 108),Z1560,(R u57 Z3117 57),Z4124⟩,⟨Z805,Z1817,Z3610,Z805⟩⟩,⟨⟨Z177,(R u85 Z1110 85),(R (R Z2325 u105 105) u125 125),Z3962⟩,⟨(R u106 Z503 106),(R Z1442 u124 124),(R Z2482 u108 108),Z4044⟩,⟨Z683,Z1585,(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z4147 u50 50)⟩,⟨Z821,(R u101 Z1898 101),Z3742,Z821⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z930,(R u37 Z1969 37),Z3904⟩,⟨(R Z326 u5 5),Z1196,Z2370,Z3987⟩,⟨Z543,Z1518,Z2796,(R Z4072 u51 51)⟩,⟨Z769,Z1655,Z3328,Z769⟩⟩,⟨⟨(R u65 Z69 65),Z1018,Z2050,Z3926⟩,⟨Z405,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2394,Z4006⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1543,(R u57 Z2925 57),Z4099⟩,⟨Z788,Z1754,Z3500,Z788⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1077 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3946⟩,⟨(R Z484 u42 42),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2426,(R Z4028 u20 20)⟩,⟨Z622,Z1566,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4128⟩,⟨Z809,(R (R Z1868 u108 108) u116 116),Z3644,Z809⟩⟩,⟨⟨Z181,(R u21 Z1130 21),Z2339,Z3966⟩,⟨Z512,(R Z1470 u157 157),(R Z2487 u108 108),Z4051⟩,⟨(R Z694 u142 142),Z1591,Z3294,Z4158⟩,⟨Z830,(R u37 Z1907 37),Z3765,Z830⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
