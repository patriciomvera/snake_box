import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2506472 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (lf 4094042157) (lf 132506252353743) (lf 62129856897071)) (node (node (lf 112710479093893) (lf 3506559) (lf 112710479093893) (lf 112710479093893)) (lf 33538661720085) (lf 8255152219) (lf 9224480056518695862450)) (node (node (lf 14429905047) (lf 2031683) (lf 14429905047) (lf 14429905047)) (lf 69823216705591) (lf 12913288357382577635406) (lf 9445881521099734106302)) (node (lf 1319069) (lf 647245) (lf 13208364209916567142438) (lf 3162411))) (node (node (node (lf 4630585349) (lf 3457381) (lf 4630585349) (lf 4630585349)) (lf 1433647) (lf 5839151123) (lf 140203773452495)) (node (node (lf 7674638247921714299016) (lf 123155772080156) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1581239) (lf 68725987057755) (lf 16577650871)) (node (node (lf 1270064576834265106) (lf 16644866148) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 1441187619047702576) (lf 17114587343) (lf 141303956250849)) (node (lf 1368227) (lf 7315497029) (lf 7584161893) (lf 3473719))) (node (node (node (lf 2617319431) (lf 3309935) (lf 2617319431) (lf 2617319431)) (lf 16040583343) (lf 9003002018649834406036) (lf 132507192107217)) (node (node (lf 46732801122323) (lf 12215189558) (lf 46732801122323) (lf 46732801122323)) (lf 12685107379) (lf 105181121517887267174711324) (lf 17114816731)) (node (lf 85837127663781805736280084) (lf 6778691653) (lf 9445746397716005191888) (lf 3416479)) (node (lf 56628540137479) (lf 6376005711) (lf 1007723) (lf 3457353))) (node (node (node (lf 92918464454791) (lf 3219847) (lf 92918464454791) (lf 92918464454791)) (lf 132503030800529) (lf 9076770979996205891734) (lf 1666398938913718322)) (node (node (lf 1237015) (lf 16644472884) (lf 1237015) (lf 1237015)) (lf 33538661785629) (lf 139103053652125) (lf 9335178535360133824700)) (node (lf 12819062927) (lf 5839052807) (lf 13134568226422340206628) (lf 3326231)) (node (lf 11342749833) (lf 14966972559) (lf 139104396091621) (lf 3490133)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (lf 7315365933) (lf 123709085556881) (lf 69826438291535)) (node (node (lf 9731956871) (lf 100065222246416) (lf 9731956871) (lf 9731956871)) (lf 1387137825643986964) (lf 104576584825608357357961242) (lf 16980549861)) (node (node (lf 1237129) (lf 126458065109076) (lf 1237129) (lf 1237129)) (lf 140200551866551) (lf 123710025162959) (lf 9408965512754617893054)) (node (lf 1581217) (lf 1679555) (lf 127008828350631) (lf 3326251))) (node (node (node (lf 9463472261) (lf 3408231) (lf 9463472261) (lf 9463472261)) (lf 4228243495) (lf 14698602707) (lf 8855513644349823500462)) (node (node (lf 1204243) (lf 138548935098396) (lf 1204243) (lf 1204243)) (lf 2039991) (lf 68725718605853) (lf 17249018073)) (node (node (lf 102814874558611) (lf 16107044971) (lf 102814874558611) (lf 102814874558611)) (lf 1441187618913386528) (lf 53332690051105) (lf 9482770506746634698944)) (node (lf 55528894341157) (lf 14832771277) (lf 128108608659625) (lf 3440955))) (node (node (node (lf 10134560903) (lf 3441009) (lf 10134560903) (lf 10134560903)) (lf 35737416622097) (lf 1761367) (lf 9445818464107210014928)) (node (node (lf 46732801122309) (lf 14228455508) (lf 46732801122309) (lf 46732801122309)) (lf 9224227824150620029082) (lf 139103053766869) (lf 1711436586065690716)) (node (lf 103914386186389) (lf 55531042021381) (lf 9445746397715736690848) (lf 3383707)) (node (lf 127004935774343) (lf 5302181903) (lf 2056427) (lf 3195211))) (node (node (node (lf 11342520453) (lf 3375485) (lf 11342520453) (lf 11342520453)) (lf 3959857203) (lf 136903762043093) (lf 2007251)) (node (node (lf 1252047976952643590) (lf 16644489270) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 139100906021021) (lf 9298154428528259072156) (lf 1720444884832075870)) (node (lf 855771900466610318) (lf 118211393151111) (lf 130307766132933) (lf 3490077)) (node (lf 385069) (lf 6510223439) (lf 139104396091565) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 1080978823360118928) (lf 110621361578709332567638062)) (node (node (lf 11745222791) (lf 131951059927056) (lf 11745222791) (lf 11745222791)) (lf 34638307680279) (lf 14832853147) (lf 16712130791)) (node (node (lf 14563942549) (lf 125358687682646) (lf 14563942549) (lf 14563942549)) (lf 17114325167) (lf 15101321423) (lf 141304358969585)) (node (lf 15100813469) (lf 1794243) (lf 8781695141208057757862) (lf 3391797))) (node (node (node (lf 11074117765) (lf 3539303) (lf 11074117765) (lf 11074117765)) (lf 7449600047) (lf 51132995510293) (lf 62129856946225)) (node (node (lf 10134659219) (lf 1597603) (lf 10134659219) (lf 10134659219)) (lf 2040001) (lf 68725987057741) (lf 8389615707)) (node (node (lf 14698111123) (lf 16913465468) (lf 14698111123) (lf 14698111123)) (lf 811075) (lf 12986944728738600452128) (lf 3187075)) (node (lf 125905692598437) (lf 15906480325) (lf 132506789388457) (lf 3440961))) (node (node (node (lf 11208417415) (lf 3539313) (lf 11208417415) (lf 11208417415)) (lf 62126769446929) (lf 1540278906820018198) (lf 9445818464106941382832)) (node (node (lf 14295408787) (lf 15436415078) (lf 14295408787) (lf 14295408787)) (lf 68723839311931) (lf 139103322218709) (lf 1711436585126035516)) (node (lf 8117288054694580748428) (lf 125908377182341) (lf 15504023779) (lf 3457297)) (node (lf 8486322024707362447522) (lf 14027448519) (lf 62129722662957) (lf 3342667))) (node (node (node (lf 24740957888517) (lf 3473789) (lf 24740957888517) (lf 24740957888517)) (lf 12148170899) (lf 16711885015) (lf 2023635)) (node (node (lf 1499287) (lf 117660629778496) (lf 1499287) (lf 1499287)) (lf 9298023808194401697948) (lf 69825498701915) (lf 14093884496544365527102)) (node (lf 999903581619536014) (lf 1035941177349128326) (lf 9003056068993060733092) (lf 3178789)) (node (lf 1532077) (lf 6510223437) (lf 130307497500845) (lf 3391835)))) (node (node (node (node (lf 873787397950718084) (lf 3342691) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992653) (lf 5839167571) (lf 132507192058031)) (node (node (lf 26940249612297) (lf 100066027552796) (lf 26940249612297) (lf 26940249612297)) (lf 1396146124410372118) (lf 16846119067) (lf 17114783959)) (node (node (lf 1777825) (lf 139652339056726) (lf 1777825) (lf 1777825)) (lf 35738356260897) (lf 17114587355) (lf 141304224751857)) (node (lf 303139) (lf 6241787981) (lf 1908841) (lf 3522869))) (node (node (node (lf 13221798021) (lf 3309933) (lf 13221798021) (lf 13221798021)) (lf 12819226791) (lf 12544200348022960848916) (lf 13577312605488510795824)) (node (node (lf 14161240211) (lf 2031651) (lf 14161240211) (lf 14161240211)) (lf 8254890043) (lf 51132995575837) (lf 114248139091603012690067514)) (node (lf 33537051025429) (lf 1859779) (lf 123709890961617) (lf 3260675)) (node (lf 6641602578041397330052) (lf 15906480269) (lf 1117024664621465768) (lf 3547567))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (lf 132503030849681) (lf 122609976533143) (lf 1007667)) (node (node (lf 14295408773) (lf 2031784) (lf 14295408773) (lf 14295408773)) (lf 68723839311925) (lf 139103322218653) (lf 9445872513900345131228)) (node (lf 8117414157133615890572) (lf 1630279) (lf 59930162520101) (lf 3293461)) (node (lf 11879653543) (lf 14966972615) (lf 68726792429613) (lf 3375445))) (node (node (node (lf 95118293082253) (lf 3383707) (lf 95118293082253) (lf 95118293082253)) (lf 1482805) (lf 16711950553) (lf 2056371)) (node (node (lf 12282159251) (lf 16644571200) (lf 12282159251) (lf 12282159251)) (lf 69823350956091) (lf 69825364451415) (lf 141304358887615)) (node (lf 53328528777233) (lf 1477224662940811272) (lf 61029808136231) (lf 3211559)) (node (lf 1532067) (lf 7584096337) (lf 9298226494919463764140) (lf 3277149))))) (node (node (node (node (node (lf 155655) (lf 3342687) (lf 155655) (lf 155655)) (lf 3288702989) (lf 123709085573265) (lf 69826572574799)) (node (node (lf 112711552966797) (lf 3539327) (lf 112711552966797) (lf 112711552966797)) (lf 11363464594523139899412) (lf 6376087635) (lf 16980582645)) (node (node (lf 1237141) (lf 2031811) (lf 1237141) (lf 1237141)) (lf 69823216672815) (lf 123710025195735) (lf 9445881521099733975230)) (node (lf 10805813393) (lf 745551) (lf 13208364209366475784230) (lf 3195179))) (node (node (node (lf 2483134469) (lf 3506533) (lf 2483134469) (lf 2483134469)) (lf 3288719399) (lf 14430150867) (lf 140203773452463)) (node (node (lf 7674638256168252850316) (lf 125354795368476) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16711688375) (lf 53332555816989) (lf 16712130777)) (node (node (lf 10537361555) (lf 138553766936676) (lf 10537361555) (lf 10537361555)) (lf 1441187619047702560) (lf 9371954918371161194702) (lf 141303956119745)) (node (lf 1466531) (lf 7315628109) (lf 1621357445551800420) (lf 3506487))) (node (node (node (lf 4764803079) (lf 3342703) (lf 4764803079) (lf 4764803079)) (lf 16040452239) (lf 9002984002601856041108) (lf 141303419363561)) (node (node (lf 29139004465157) (lf 12886278208) (lf 29139004465157) (lf 29139004465157)) (lf 12685107355) (lf 123709890978005) (lf 17114816699)) (node (lf 85837127663781805736280076) (lf 5704818693) (lf 8302034753247350751392) (lf 3449251)) (node (lf 10847144907794593103878) (lf 7449747535) (lf 1941739) (lf 3490121))) (node (node (node (lf 11342520455) (lf 3277179) (lf 11342520455) (lf 11342520455)) (lf 8855301943827497320616) (lf 9076798002144061472918) (lf 2023669)) (node (node (lf 47832446984211) (lf 116560447045686) (lf 47832446984211) (lf 47832446984211)) (lf 68723570810925) (lf 9298167940976811344076) (lf 9445872510601273245884)) (node (lf 14966546575) (lf 56630687948871) (lf 13134550210374361710628) (lf 3293467)) (node (lf 15637749925) (lf 16040714383) (lf 132507057823949) (lf 3539285)))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 1335429) (lf 1335429)) (lf 11879686309) (lf 132505178579089) (lf 69826438291503)) (node (node (lf 113809185431687) (lf 116557896908816) (lf 113809185431687) (lf 113809185431687)) (lf 1387141674136010772) (lf 14967087323) (lf 16980549845)) (node (node (lf 14563860617) (lf 15772319828) (lf 14563860617) (lf 14563860617)) (lf 17114325179) (lf 140202833862871) (lf 141304359002361)) (node (lf 1843361) (lf 1794253) (lf 131407143297191) (lf 3178801))) (node (node (node (lf 11074084997) (lf 3424615) (lf 11074084997) (lf 11074084997)) (lf 3154436111) (lf 14430134419) (lf 9372026984762365821102)) (node (node (lf 1543675923) (lf 1376291) (lf 1543675923) (lf 1543675923)) (lf 1482921) (lf 53332555767885) (lf 9445854497302812360920)) (node (node (lf 120407060603027) (lf 2031723) (lf 120407060603027) (lf 120407060603027)) (lf 565315) (lf 53332689952801) (lf 9482770504547611443392)) (node (lf 55528894275589) (lf 15906513101) (lf 136905372803303) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3457393) (lf 13355786375) (lf 13355786375)) (lf 62126769446959) (lf 52232641372183) (lf 9445818464107210014896)) (node (node (lf 10182836931262867980292) (lf 14362673238) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1548349) (lf 121510733455517) (lf 1711436586065690684)) (node (lf 121506572230805) (lf 125908377247941) (lf 9445746396616225063072) (lf 3178761)) (node (lf 127005875364007) (lf 7449862223) (lf 1941613) (lf 3244363))) (node (node (node (lf 11342585993) (lf 3391869) (lf 11342585993) (lf 11342585993)) (lf 3557187603) (lf 14564384981) (lf 2007219)) (node (node (lf 1237139) (lf 138550679928886) (lf 1237139) (lf 1237139)) (lf 139100905906333) (lf 9298167940976408625308) (lf 1720444884832075838)) (node (lf 999887088542466190) (lf 127008023044231) (lf 9003074085041039229124) (lf 3522845)) (node (lf 483373) (lf 7583965263) (lf 132507057627309) (lf 3473751)))) (node (node (node (node (lf 1597575) (lf 3195235) (lf 1597575) (lf 1597575)) (lf 12684992677) (lf 1080987069898670224) (lf 110621361574202983892762670)) (node (node (lf 13892706439) (lf 16644177936) (lf 13892706439) (lf 13892706439)) (lf 34638307581975) (lf 16846151899) (lf 16712130775)) (node (node (lf 1220745) (lf 15772336214) (lf 1220745) (lf 1220745)) (lf 9371810785588751548590) (lf 17114603743) (lf 141304358969569)) (node (lf 123705863938193) (lf 1053962173398220994) (lf 9076843046387410583718) (lf 3424565))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (lf 11879702695) (lf 1531274456545771588) (lf 62129722499121)) (node (node (lf 12013707411) (lf 14228414548) (lf 12013707411) (lf 12013707411)) (lf 2039977) (lf 53332555702301) (lf 8389615675)) (node (node (lf 14698373275) (lf 17047683198) (lf 14698373275) (lf 14698373275)) (lf 1614019) (lf 1585320401457250336) (lf 3195139)) (node (lf 125905424130181) (lf 13758931085) (lf 136905372803241) (lf 3473729))) (node (node (node (lf 13355901063) (lf 3359091) (lf 13355901063) (lf 13355901063)) (lf 11216124826914795126800) (lf 1540282755446259734) (lf 9445818463007429755056)) (node (node (lf 117108525670547) (lf 1376363) (lf 117108525670547) (lf 117108525670547)) (lf 68723570860085) (lf 123709890928797) (lf 141304224768221)) (node (lf 8117414157133615939732) (lf 1026937276964839618) (lf 8634112179769926238370) (lf 3490067)) (node (lf 8486322021408760414342) (lf 14966989007) (lf 68727060930637) (lf 3391821))) (node (node (node (lf 86321394720901) (lf 3506557) (lf 86321394720901) (lf 86321394720901)) (lf 12282388627) (lf 136904298930389) (lf 2023603)) (node (node (lf 1761431) (lf 125357211287616) (lf 1761431) (lf 1761431)) (lf 9298023808193998979228) (lf 53332690001999) (lf 141304358985967)) (node (lf 999903581216882830) (lf 1035945575395639430) (lf 9003074083391570215076) (lf 3227941)) (node (lf 1925293) (lf 7583965261) (lf 139104127393965) (lf 3440987)))) (node (node (node (node (lf 1089541) (lf 3375461) (lf 1089541) (lf 1089541)) (lf 15906349229) (lf 6107603027) (lf 140203907735759)) (node (node (lf 82209907429036952849055752) (lf 105563585773596) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1396149973036613654) (lf 9224371956933029675162) (lf 17114783927)) (node (node (lf 972865490509791368) (lf 126458870415456) (lf 972865490509791368) (lf 972865490509791368)) (lf 35738356162593) (lf 140202699579599) (lf 141304224751841)) (node (lf 319523) (lf 7315529805) (lf 62129454243941) (lf 3359031))) (node (node (node (lf 7231862348606289805445) (lf 3342701) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11745419407) (lf 1531274456545656852) (lf 13577312605488242360368)) (node (node (lf 7748434236364146507923) (lf 2031779) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228341787) (lf 68725718556701) (lf 17114833147)) (node (lf 51129505521685) (lf 1613893) (lf 141302345474265) (lf 3293443)) (node (lf 1368103) (lf 8707854109071898083468) (lf 893035) (lf 3375433))) (node (node (node (lf 1140924423) (lf 3449251) (lf 1140924423) (lf 1140924423)) (lf 97318390276241) (lf 9076798002144061571270) (lf 811091)) (node (node (lf 14295670933) (lf 16912810108) (lf 14295670933) (lf 14295670933)) (lf 35738221912093) (lf 139103053717709) (lf 9445872513900345131196)) (node (lf 12819112087) (lf 5839118407) (lf 55531981545509) (lf 3326229)) (node (lf 11342766217) (lf 16040714439) (lf 110016382146554406048989228) (lf 3391829))) (node (node (node (lf 112710479126669) (lf 3408255) (lf 112710479126669) (lf 112710479126669)) (lf 33538661834789) (lf 1117015867454570708) (lf 1859795)) (node (node (lf 14429642899) (lf 14228676692) (lf 14429642899) (lf 14429642899)) (lf 35738356211759) (lf 69825364418639) (lf 140204578824415)) (node (lf 53330676293661) (lf 1477237857080344584) (lf 13208364209916567371846) (lf 3227943)) (node (lf 1053944579064430754) (lf 6510223377) (lf 1957999) (lf 3342685))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375457) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315267629) (lf 132505178595473) (lf 69826572574767)) (node (node (lf 918828891648401540) (lf 85771570872336) (lf 918828891648401540) (lf 918828891648401540)) (lf 1387141674136125476) (lf 8255168603) (lf 16712114405)) (node (node (lf 14563860629) (lf 16913031292) (lf 14563860629) (lf 14563860629)) (lf 17114341567) (lf 140202833862875) (lf 9445881521099197104318)) (node (lf 15100813469) (lf 12175328519692063703106) (lf 131407277777095) (lf 3244331))) (node (node (node (lf 2483200005) (lf 3539301) (lf 2483200005) (lf 2483200005)) (lf 4228259887) (lf 14698586323) (lf 131407143362735)) (node (node (lf 7674638256168252850312) (lf 126454307012636) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1499305) (lf 68725718605909) (lf 17249018101)) (node (node (lf 12550643867) (lf 15435915366) (lf 12550643867) (lf 12550643867)) (lf 11806208975238779502624) (lf 1843297) (lf 9482770506747171700928)) (node (lf 1859747) (lf 100344827939109294114897932) (lf 132506789404901) (lf 3522871))) (node (node (node (lf 2617434119) (lf 3375473) (lf 2617434119) (lf 2617434119)) (lf 8781505959783715618958) (lf 9003002017000365523092) (lf 141303419363537)) (node (node (lf 46731190509573) (lf 1376323) (lf 46731190509573) (lf 46731190509573)) (lf 12819325083) (lf 139103322218715) (lf 9372081034554964132026)) (node (lf 85837127663781805736230924) (lf 6778560517) (lf 9445746397716005191840) (lf 3514795)) (node (lf 96218610196615) (lf 6375989319) (lf 1958123) (lf 3539273))) (node (node (node (lf 9731907717) (lf 3309947) (lf 9731907717) (lf 9731907717)) (lf 1466419) (lf 9076798001593970114710) (lf 2056437)) (node (node (lf 47832446984199) (lf 117659958689846) (lf 47832446984199) (lf 47832446984199)) (lf 68723570810909) (lf 9298167940976811344028) (lf 2089087)) (node (lf 12819030159) (lf 56630687883271) (lf 13134568226422339960868) (lf 3391773)) (node (lf 15637749897) (lf 8781650092566125265038) (lf 132507057823917) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (lf 12685025453) (lf 132506252353681) (lf 69826438094895)) (node (node (lf 11745239183) (lf 117657408552976) (lf 11745239183) (lf 11745239183)) (lf 12685058213) (lf 14832853203) (lf 16443547861)) (node (node (lf 1777815) (lf 16644735060) (lf 1777815) (lf 1777815)) (lf 12819292335) (lf 15101321431) (lf 141304359002353)) (node (lf 15100813457) (lf 1794255) (lf 9076870068535266394310) (lf 3244337))) (node (node (node (lf 13221568645) (lf 3457383) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 8043744303020015894674) (lf 1974385)) (node (node (lf 1812111379) (lf 1376419) (lf 1812111379) (lf 1812111379)) (lf 2039989) (lf 68725987057749) (lf 2056315)) (node (node (lf 120409073885339) (lf 2031851) (lf 120409073885339) (lf 120409073885339)) (lf 581699) (lf 1585320401457348688) (lf 9482761497348356702400)) (node (lf 10773348923200854310916) (lf 14027432077) (lf 132506789404841) (lf 3375425))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (lf 35737416605713) (lf 1540282755446358086) (lf 8892402629997261095088)) (node (node (lf 10182981046450943836164) (lf 15033761888) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 35738222026805) (lf 139103053766813) (lf 1711436586065559612)) (node (lf 121508719730843) (lf 117111747289221) (lf 6913040483) (lf 3211529)) (node (lf 127005338427527) (lf 7449731087) (lf 68727060930661) (lf 3260747))) (node (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (lf 3959873587) (lf 136904298930391) (lf 2056439)) (node (node (lf 14429642899) (lf 139650191573046) (lf 14429642899) (lf 14429642899)) (lf 7084401006900703232156) (lf 1826911) (lf 1720444884831944766)) (node (lf 999903581619568790) (lf 1035945575865442498) (lf 9003074085041039229092) (lf 3178785)) (node (lf 10994736881380318609442) (lf 62128917192783) (lf 139104127590605) (lf 3490135)))) (node (node (node (node (lf 1335443) (lf 3228003) (lf 1335443) (lf 1335443)) (lf 11611185293) (lf 1080987069898653840) (lf 140203907735783)) (node (node (lf 13892968591) (lf 11275567132) (lf 13892968591) (lf 13892968591)) (lf 1396149973036711974) (lf 14967070875) (lf 16712130743)) (node (node (lf 14563844233) (lf 131955757547606) (lf 14563844233) (lf 14563844233)) (lf 1581121) (lf 140202699612375) (lf 141304358969537)) (node (lf 15100813457) (lf 1679437) (lf 9076870068535266164902) (lf 3473717))) (node (node (node (lf 11074183301) (lf 3342697) (lf 11074183301) (lf 11074183301)) (lf 12819243183) (lf 1531274456545771540) (lf 13577312605488510992464)) (node (node (lf 12013723795) (lf 14362632278) (lf 12013723795) (lf 12013723795)) (lf 1116998272919437480) (lf 68725987057693) (lf 8523833435)) (node (lf 981886983818403986) (lf 1630403) (lf 1585320401323032608) (lf 3227907)) (node (lf 125906229502117) (lf 15906611405) (lf 1080992019110461608) (lf 3506497))) (node (node (node (lf 13356032135) (lf 3391859) (lf 13356032135) (lf 13356032135)) (lf 97318524493969) (lf 122610110881991) (lf 1007715)) (node (node (lf 10537312389) (lf 1925288) (lf 10537312389) (lf 10537312389)) (lf 35738221977645) (lf 139103322218701) (lf 141304224653533)) (node (lf 8117414157133615939724) (lf 954875284410613892) (lf 1876069) (lf 3178773)) (node (lf 8486322024707295297670) (lf 16040730831) (lf 68727060930605) (lf 3359055))) (node (node (node (lf 95117487743109) (lf 3539325) (lf 95117487743109) (lf 95117487743109)) (lf 12550824083) (lf 15101272277) (lf 2056419)) (node (node (lf 14429642887) (lf 15772155968) (lf 14429642887) (lf 14429642887)) (lf 1564735) (lf 69825498701911) (lf 141304358985951)) (node (lf 1318945) (lf 5436399685) (lf 9003074085041038983332) (lf 3309861)) (node (lf 1532079) (lf 5436448785) (lf 8855504637150434525356) (lf 3490139)))) (node (node (node (node (lf 1409359877) (lf 3391845) (lf 1409359877) (lf 1409359877)) (lf 15906218125) (lf 5704933395) (lf 140203907735727)) (node (node (lf 6493974569610265067656) (lf 116558702215196) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11437260579116744491030) (lf 1810525) (lf 16577781975)) (node (node (lf 1269787) (lf 16644833376) (lf 1269787) (lf 1269787)) (lf 35738221944865) (lf 14967038159) (lf 141304224686305)) (node (lf 811043) (lf 5436448781) (lf 7047274597) (lf 3408183))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (lf 16040452263) (lf 9003002018649834406084) (lf 13577312604388730732592)) (node (node (lf 1220629) (lf 16912769148) (lf 1220629) (lf 1220629)) (lf 94905178124558541550665754) (lf 68725718491165) (lf 16980599003)) (node (lf 51129237020685) (lf 5704884293) (lf 141302345474257) (lf 3326211)) (node (lf 30239724199943) (lf 1695823) (lf 909419) (lf 3408201))) (node (node (node (lf 1188959098322862084) (lf 3187075) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 132503030833321) (lf 8191327264458147414166) (lf 811059)) (node (node (lf 117108525670533) (lf 17047027838) (lf 117108525670533) (lf 117108525670533)) (lf 68723839311917) (lf 121510330736797) (lf 9445872513900345000124)) (node (lf 10403111055) (lf 6912860231) (lf 59930162274341) (lf 3211543)) (node (lf 15637749927) (lf 13893165199) (lf 110016824881924623630434348) (lf 3424597))) (node (node (node (lf 112711552868493) (lf 3441023) (lf 112711552868493) (lf 112711552868493)) (lf 33538661834773) (lf 1794139) (lf 1859763)) (node (node (lf 12282159239) (lf 14362894422) (lf 12282159239) (lf 12282159239)) (lf 69823350956087) (lf 12913153249393756520526) (lf 140204578824383)) (node (lf 53330676293649) (lf 1477237857751449608) (lf 13208364209916567371814) (lf 3309863)) (node (lf 1417261) (lf 7583965201) (lf 69826572574823) (lf 3211615))))) (node (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (lf 7315234853) (lf 132506252353741) (lf 62129856700463)) (node (node (lf 918828892453707908) (lf 11275468816) (lf 918828892453707908) (lf 918828892453707908)) (lf 1387141674136125460) (lf 6376087579) (lf 16712114389)) (node (node (lf 1319063) (lf 125358553464916) (lf 1319063) (lf 1319063)) (lf 12819325111) (lf 15101321435) (lf 9445881518900173848766)) (node (lf 1319057) (lf 1695949) (lf 128108608413863) (lf 3309867))) (node (node (node (lf 4630683653) (lf 3359079) (lf 4630683653) (lf 4630683653)) (lf 7449485359) (lf 14295916691) (lf 140203773255855)) (node (node (lf 7674638256168252833928) (lf 16644276252) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16711606441) (lf 51133398294557) (lf 17249018089)) (node (node (lf 14698127515) (lf 16644882534) (lf 14698127515) (lf 14698127515)) (lf 1441187619047604256) (lf 53332690051153) (lf 9482770506747171569856)) (node (lf 1351717) (lf 14027432133) (lf 136904835916005) (lf 3359035))) (node (node (node (lf 4764917767) (lf 3408241) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 9003002018649834291348) (lf 141303419314353)) (node (node (lf 46732801187861) (lf 1597608) (lf 46732801187861) (lf 46732801187861)) (lf 12550824091) (lf 123709890977949) (lf 2072701)) (node (lf 88521223397525) (lf 55531042086981) (lf 9445746397716005126304) (lf 3547567)) (node (lf 127005338443943) (lf 7449731143) (lf 1925347) (lf 3162443))) (node (node (node (lf 92918464454789) (lf 3342715) (lf 92918464454789) (lf 92918464454789)) (lf 3691421747) (lf 123709622509781) (lf 2007267)) (node (node (lf 1252030384766599174) (lf 12214689846) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 68723570745373) (lf 9298167940976811278492) (lf 69827243663455)) (node (lf 14966513807) (lf 127008023109831) (lf 128108474425541) (lf 3440925)) (node (lf 8560081976655523119240) (lf 1712209) (lf 139104396091597) (lf 3408215)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (lf 11879686285) (lf 1080987069898670284) (lf 110620845065368920025317422)) (node (node (lf 13892722831) (lf 125353990062096) (lf 13892722831) (lf 13892722831)) (lf 1499191) (lf 16846135515) (lf 17114800375)) (node (node (lf 1319061) (lf 138552693194836) (lf 1319061) (lf 1319061)) (lf 17114325175) (lf 140202833862863) (lf 141304359002337)) (node (lf 10805813393) (lf 1925327) (lf 9076870068535266394278) (lf 3375413))) (node (node (node (lf 10000375941) (lf 3506535) (lf 10000375941) (lf 10000375941)) (lf 4228243471) (lf 1744981) (lf 62129856946257)) (node (node (lf 82814444134824463330082835) (lf 548899) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1581225) (lf 53332555767837) (lf 8523849851)) (node (node (lf 12550627475) (lf 16644964464) (lf 12550627475) (lf 12550627475)) (lf 680003) (lf 1585320401457348640) (lf 3162371)) (node (lf 95119098552453) (lf 14832738501) (lf 136905372803301) (lf 3408193))) (node (node (node (lf 13355835527) (lf 3506545) (lf 13355835527) (lf 13355835527)) (lf 62126769446957) (lf 1540282755446358038) (lf 9445818464107209818288)) (node (node (lf 10537312403) (lf 15302197348) (lf 10537312403) (lf 10537312403)) (lf 35738222026781) (lf 123709890928845) (lf 14020088513050138345532)) (node (lf 6936696433977169445004) (lf 125907840311429) (lf 106993846205060452603936802) (lf 3326217)) (node (lf 6715398561535624495238) (lf 100949364644900102929432590) (lf 62129722662989) (lf 3293515))) (node (node (node (lf 42333143965709) (lf 3441021) (lf 42333143965709) (lf 42333143965709)) (lf 3691405331) (lf 15101272279) (lf 2023651)) (node (node (lf 1237127) (lf 116561118134336) (lf 1237127) (lf 1237127)) (lf 9298023808194401697964) (lf 53332690034775) (lf 1720444884026638398)) (node (lf 999903581619568782) (lf 963883583311200390) (lf 8707908163813707907236) (lf 3244321)) (node (lf 1433773) (lf 53331750412305) (lf 139104127590573) (lf 3539287)))) (node (node (node (node (lf 1597587) (lf 3309923) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 1728595) (lf 132507192058063)) (node (node (lf 927837190414786694) (lf 98966515908636) (lf 927837190414786694) (lf 927837190414786694)) (lf 1396149973036711958) (lf 14698569883) (lf 17114783975)) (node (node (lf 1777813) (lf 16644751446) (lf 1777813) (lf 1777813)) (lf 35738356260913) (lf 14967070935) (lf 141304358904033)) (node (lf 15101075617) (lf 5436448837) (lf 9076870067985174806694) (lf 3506485))) (node (node (node (lf 13221666949) (lf 3178861) (lf 13221666949) (lf 13221666949)) (lf 16040468655) (lf 1531270608053633044) (lf 13577312605488510992432)) (node (node (lf 12013756563) (lf 1925283) (lf 12013756563) (lf 12013756563)) (lf 4228358203) (lf 68725718556749) (lf 8523833403)) (node (lf 1286173) (lf 1728707) (lf 141302345490649) (lf 3252619)) (node (lf 125906229436549) (lf 14832738445) (lf 1117020816129425576) (lf 3522881))) (node (node (node (lf 7305658333200028598407) (lf 3506547) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030849705) (lf 122609976631495) (lf 1007699)) (node (node (lf 14295474325) (lf 16107503728) (lf 14295474325) (lf 14295474325)) (lf 35738221977629) (lf 123709890863261) (lf 141304224653501)) (node (lf 8117414155484147122316) (lf 1026932878448541828) (lf 59930162520133) (lf 3227925)) (node (lf 97318121824421) (lf 14027448463) (lf 68726792429645) (lf 3440975))) (node (node (node (lf 112709673787525) (lf 3359103) (lf 112709673787525) (lf 112709673787525)) (lf 6863008549520194945170) (lf 16711885013) (lf 2056403)) (node (node (lf 14429905047) (lf 131954281152576) (lf 14429905047) (lf 14429905047)) (lf 35738356244535) (lf 69825498701903) (lf 141304358953151)) (node (lf 35736342732817) (lf 1477237857751449668) (lf 1892455) (lf 3326245)) (node (lf 1925295) (lf 62128917192781) (lf 9298240007368015970476) (lf 3178845)))) (node (node (node (node (lf 2483101701) (lf 3424613) (lf 2483101701) (lf 2483101701)) (lf 8707709976289488437388) (lf 6107619411) (lf 132507191861423)) (node (node (lf 7674566190327676371080) (lf 117658213859356) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 9076653868811560468630) (lf 53332555817045) (lf 16577781943)) (node (node (lf 1270046982634954770) (lf 131956697071716) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 11806208975238779502624) (lf 17114587351) (lf 141304224555201)) (node (lf 1351843) (lf 6241755205) (lf 7584161895) (lf 3424567))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1543577607) (lf 1543577607)) (lf 12819226767) (lf 8117540287063797563540) (lf 141303419363565)) (node (node (lf 29139004465171) (lf 12080971828) (lf 29139004465171) (lf 29139004465171)) (lf 12819341499) (lf 105181121531399715726917660) (lf 16980598971)) (node (lf 85835946946058649289785356) (lf 6778626117) (lf 141302345441489) (lf 3350935)) (node (lf 56628540203047) (lf 5436465223) (lf 876643) (lf 3424585))) (node (node (node (lf 9731907719) (lf 3195259) (lf 9731907719) (lf 9731907719)) (lf 132503030833297) (lf 9076798002144061571222) (lf 679987)) (node (node (lf 7822230220957683957892) (lf 125356405981236) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 68723839311901) (lf 139103053717661) (lf 9445872513899808129212)) (node (lf 12819062935) (lf 6912925767) (lf 13134568226422340206660) (lf 3277079)) (node (lf 128104984289445) (lf 16040845519) (lf 110016824868412175078228012) (lf 3473749))) (node (node (node (lf 95118293049477) (lf 3473791) (lf 95118293049477) (lf 95118293049477)) (lf 29140480991253) (lf 6376104027) (lf 1728691)) (node (node (lf 14429642887) (lf 876611) (lf 14429642887) (lf 14429642887)) (lf 69823350956079) (lf 12913288357932669026382) (lf 9445881521099734106334)) (node (lf 1297089471455658000) (lf 1477237857751433224) (lf 13208337187768711561254) (lf 3326247)) (node (lf 3288703013) (lf 62128917192721) (lf 62129856897103) (lf 3244383))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x113235cc5c10d71 0x13cc226493586be 0x137c453493786c6 0x24e616582d70dc2) (w 0x113a49dc6af0dd9 0x8540a7493d8832 0x195c376493f8426 0x250e436881c9283)) (q (w 0x199436f4945908e 0x146c22d46df8dc6 0x21e43f246e38d32 0x1e6a4a4c7bb128f) (w 0x21b4435494b90f2 0x15d24a7c807129b 0x6b22b7c56f0cce 0x1439787310ee2))) (q (q (w 0x254612180968aeb 0x1bfa4a9c5fd0dd5 0xd5a4aac6710cee 0x10f422085e1006e) (w 0x109434586bd0db2 0x1bb432c829692af 0x1d1443e87a312b3 0x256e3f487ed0e86)) (q (w 0x110401b80d30031 0x19a421f495d887a 0x19dc220443f888e 0x1b62223c68b0db2) (w 0x2586345895f8d76 0x9d613a82730625 0x117a4b1c4190869 0x259e07989658d32)))) (q (q (q (w 0x21a44b4c87910ed 0x3ac077801892d7 0x1174338846292db 0x118e4a6884688bb) (w 0x25be47c82b31185 0x257e341870b12bd 0x1d924b8c54d0af5 0x25d6403897390da)) (q (w 0x1f944bbc8790fb1 0x1e4c42d876692f3 0xb861708283028a 0x1d9e3a488530cc1) (w 0x1d94429c86d0f5d 0x25ee158896e8ecb 0x23624bec8610f91 0x25be4b7897b055e))) (q (q (w 0x20124bfc6bb0db9 0x260e43b898190f2 0x25e421b49858a66 0x262634186aa930f) (w 0x23624c5c6870d55 0x263e155898d855a 0x7ea4c8c18b0235 0x1c2c35549938622)) (q (w 0x265e42d8792932b 0x1ed43a2880d0a65 0x20b442687ea9333 0x26764a5878e9337) (w 0x201c4cfc86d0fb5 0x26064c087e49343 0x268e3a088070a69 0x1f6a4d2c79b0529))))) (q (q (q (q (w 0x260422649a39346 0x26a6407880c934f 0x214c3c849ab8f6a 0x14c218fc31f135b) (w 0x216c3ee49af9352 0x1d143cb82889363 0x143422f49b38fc2 0x113432b86e8936b)) (q (w 0x26963a489a4936f 0x263c45f82b311c1 0x26ee35d86da9373 0x1bb24dec9990651) (w 0x270635789bf85fa 0x25fa4e1c8790f59 0x1eb419349c58e1e 0x39a4e3c8770e92))) (q (q (w 0x252c3d640e78eba 0x27260c081688ebb 0x272e45382b31129 0x8ae117822b0529) (w 0xa0a117c18102d5 0x36c45f428384ce 0x21e442249cd9192 0x238406d890c939f)) (q (w 0x27462f086de81b7 0x24323b4c7450ed1 0x1f3a4e9c6830d16 0x7b41c287871002) (w 0xf241e689b693ab 0xf3616586dc8793 0x1e260f6873f0f11 0x158a4dbc9410899)))) (q (q (q (w 0x147c4b349d78cba 0x27660c0811a92cf 0x11024edc5fd0ddd 0xe4a4eec4df0d16) (w 0x1d824efc4cb09ba 0x21b43c847618e7e 0x22ec481801893c3 0xa9415988e89207)) (q (w 0x13842f386de93c7 0x1f84407879693cb 0x99c4d9843693cf 0x208442687de93d3) (w 0x27b62b1843713d7 0x21da4f7c1230175 0x271c37749c39386 0x27c64d68328938f))) (q (q (w 0x1f824f9c9a30875 0x279c21b49f5901e 0x27e60c8811a93ef 0x209a4fdc50d08b9) (w 0xacc46e482790f2 0x27fe35a86ec93fb 0x1502500c6bd0935 0x197c21b4a0389aa)) (q (w 0x1e1e3c381ec940b 0x281e34584d11389 0x28260c585130a91 0x282e46682b31239) (w 0x5aa4e7c9cf10ed 0xebc1c94a0d824e 0x19ac36c4a0f8916 0x284e4a0844e9423)))))) (q (q (q (q (q (w 0x285607a80ed0031 0xc8a50bc4b50289 0x265c4374a198eba 0x25764ef895c9437) (w 0x1b324efc85b10dd 0x12d43664a1d9436 0x3640688018943f 0x288e4d682869443)) (q (w 0x289648a87111231 0x2892513c2b31195 0x1b3436886af0b9a 0x2940848170944b) (w 0x28a60ba817d111a 0x25741a6848f09cd 0x9dc34084430882 0x257608180ed142a))) (q (q (w 0x28842218a0f0881 0x124c37a86c4941f 0x1b2a37ac1f703ea 0x252c4344a1592d6) (w 0x108c507845e9443 0x259c33b8708941f 0x288414a4a2b8a3e 0x288635782fd0d9a)) (q (w 0x1a02516c2a911c5 0x3b422082770da6 0x1b4e2118a0f0206 0xc8a517c2fd0529) (w 0x33c00c4a318f5a 0x286414a4a3381aa 0x214c4354a3585fa 0x288251bc32310a7)))) (q (q (q (w 0xacc4644a3985b2 0x125624a85229477 0x28f60b8816907b2 0xa1251fca230651) (w 0x197c1434a41943a 0xe144be883c9487 0x1fb44db4a458c1e 0x1e8c3a1874510fa)) (q (w 0xbf427a82950f3e 0x291e42d87e8936f 0x292e2268a4990fa 0x26dc32c865f137e) (w 0x216c3df49b789ea 0xdf4527c809149b 0x1bfa529c53314a3 0x216c3cf4a558d76))) (q (q (w 0x1bb414a879f90fa 0x296642c873494af 0x17da52dc0050f0a 0x29762b58571042e) (w 0x1f2a094c12902ad 0x55e1c2800514b2 0x29663a0886b0d99 0x14d452fc94f0d99)) (q (w 0x298e133828494c3 0x1132532c6550ac1 0x21b43de4a6789ea 0x29ae1bb8a698fb6) (w 0x29b609384cd0935 0xa52537c5ed0ad9 0x99c14a4a718cba 0xba417581fa94e7))))) (q (q (q (q (w 0x29de4c186ec94eb 0x5c40b582c50625 0x1cf639f873c94f3 0x157a138c2710175) (w 0x1f6c40e84330cb6 0x251c434473f8e82 0x29ee40787ec903b 0x29fe2268a7d8f46)) (q (w 0x24ea540c4970d01 0x21f429786cd0632 0x1d243a1880510d2 0x106422687e50fd2) (w 0x47a3a4c4ad0d5e 0xbf45394a83815a 0x2a1e17e8a56950b 0x10d2544c6bd0d01))) (q (q (w 0x1b32545c4af018e 0x253c29a4a8d8d5e 0x2a4643486cc951f 0x14bc549c9ab0645) (w 0x269e4d3852e952b 0xdba54bc34111e5 0x10642264a99866a 0x2a7651b86cc9537)) (q (w 0xa1c54fc9ad0645 0x2a8e1fc85349543 0x192c1e885eb0725 0x23ca2f5c3350ca2) (w 0x17342b588df05b2 0x237e36486cd0b96 0x1922479ca5f0a5d 0x1aaa108c6510422)))) (q (q (q (w 0x1c1c38084550cca 0x192410885f888ab 0x2a961ec836e94bf 0x2a9e11981d9039d) (w 0x7ea554caa50e0d 0x214c3654aab8d86 0x73c1518262955b 0x28d2151c1a103b2)) (q (w 0x29f414c4aaf85b2 0x2ace2ea86ca9563 0x1b2a3e1c80f0f85 0xffc2994ab58c62) (w 0x2ae61a0843a956f 0x21ba55dc3410865 0x195c21a4abd9362 0x1d1443787e10d9a))) (q (q (w 0x1d163c987970e86 0x1cd639b87350009 0x1cde3a187dd0869 0x1b34143886f0cbe) (w 0x1a142b547438e8a 0x10d44bc8a668f27 0x4940b647dd8832 0x26de4db88ca957f)) (q (w 0x210a560c0390371 0x172c3264ac38f12 0x21a429a86c907ce 0x1b22562c4ad100a) (w 0x91c1934ac78742 0x1e92562c7ad158a 0x2b2614a87a58e8e 0x552565c1c703f5))))))) (q (q (q (q (q (q (w 0x1d1c3cc4acd824a 0x296e52d81ec8f33 0xa1a567ca4f0a69 0x2b4e32c8ad18e8a) (w 0x7ec00c82cb0251 0x6cc1da83b90da2 0x15c452e85cb042e 0x4a634286c70f26)) (q (w 0x157a3c2c78503d9 0x1f2c1c24ad58caa 0x2b5e42986d08f97 0x21ac21986570d99) (w 0x212a56cc7410fb6 0x2b6e405884b909a 0xdda56ec5350c7a 0x168456fc535149e))) (q (q (w 0xdda570c3f90682 0x1eea571c3410b42 0x49c24d49a5934a 0x2b9e360851915cb) (w 0x27ca574c5f10ad9 0xfe44f94aeb895e 0x2bbe4a187bc95db 0x1edc31e874710a1)) (q (w 0x1f0642687c08e8f 0x269205bc0b704ed 0xfe4571826705fa 0x2bc65348436934b) (w 0x562579c1630139 0x17bc2b64af580e6 0x2be619d843695ef 0x10ca57dc6590dd9)))) (q (q (q (w 0x1cbc0024afd8956 0x12bc297472f8e62 0x2ac655884508e63 0x13d43a44aff84ce) (w 0x2c064038aa28e93 0x17245554b038e82 0x10cc19d88de9557 0x2b1246fc7db10d6)) (q (w 0x1ca417e8a2f1296 0x246647885251232 0x1e4c562c33b0865 0x1b3448885cb0cae) (w 0x21ac3ed8a250da2 0x2c160e388c2944b 0x2a9a583c6bb0e01 0x10645334aa78342))) (q (q (w 0x114432f82989613 0x2c361a885709617 0x2c2a587c65f08a1 0x2a723cdc79b0fca) (w 0x29ca585c6af05fa 0x15454c4a199432 0x2c4e09181529623 0x2c5614386590d99)) (q (w 0x1d063a0879110d6 0x233a3c8c2d91431 0x2604299486b8b9a 0xd4421f4a1988a6) (w 0x232c27a88dc962f 0x2c6e06989ee9633 0x7ec58ec30b0e11 0x1e5c58a4b1f9556))))) (q (q (q (q (w 0x1ec2074b1590e6 0x2c860c7809d014a 0x10b2591c9ab0a69 0xfe450c4b258172) (w 0x2ca63dd8ae2964f 0x1a02595c065013d 0x99c5434b2d885a 0x29bc560856a950f)) (q (w 0xd542b84ac18bda 0x1a0413b80090372 0x2cbe56083930d7a 0x29404e83ad081d) (w 0x2cbc21483929663 0x26944674ac19582 0x230446188d711ba 0x7dc3698ac11192))) (q (q (w 0x1c2c0e781ef03ea 0x1aac15982b10e32 0x6840dd847106ce 0x15419a83590d22) (w 0x26e413c85890b0e 0x26dc46046d38552 0x26de03580a4934b 0xd640dd82b31349)) (q (w 0x11024d2c6d30552 0x26944bd4ac189be 0x2cbe38589fc934b 0x26945978a5513f9) (w 0x1a44369836f07b2 0x1b4e2c58055066a 0x236a4d2c12702a5 0x1b4e3698b2f8566)))) (q (q (q (w 0x106425789a31515 0x4d405c86809347 0x1b4c3418b2e9667 0xb940638ad08da7) (w 0x2a7e54f828495a3 0x1a0259ac5cd0d91 0xb1405b86c5164a 0x2c9619a8a3d02d6)) (q (w 0x2c940ba81891231 0xdbc133838d07ba 0x6ec23888e51226 0x149402a83350342) (w 0x62621782790d8e 0x1b1c47282671231 0x10a421581349233 0x5d40c0891908be))) (q (q (w 0x8ec11c817102e6 0xacc15881cf03ea 0x1540d081bb0312 0x13b427a82a90313) (w 0x162c2c485870d22 0x246636986af0d4a 0x272444c8a871135 0x1a0413280b715a2)) (q (w 0x8e40c484570dea 0xac40e781f50476 0x1540d081bb0566 0x12b435782790d8e) (w 0x115c552818888af 0x6263578055066a 0x1984307819d1585 0xb4c13e83c30462)))))) (q (q (q (q (q (w 0x24ec2dd82090c5e 0x1b24366852d0dd2 0x21a4402887d10ae 0x1fb443c885b101e) (w 0x2c243ee87e50fd2 0x115e25686af0832 0x246422b82a90311 0x161c1ac86910aee)) (q (w 0x1b4c352858b0b12 0x115e3628b328313 0x115e22b84991501 0x5c424cc0b70302) (w 0x7dc11d823902e6 0x68415981cf03ea 0x23ba37ac27900aa 0x283c47182b1150e))) (q (q (w 0xdbc0d081bb08e2 0x1fa61ec8055066a 0x7dc44cc2b3039d 0x68415486f50fd2) (w 0x1b1c2c480550d22 0x62436986af0d4a 0x1bd6211845e83ef 0x1fa6485891308ee)) (q (w 0x238e19a8367141d 0x238c51e849902e5 0x73c0fa823b0472 0x68423b82a90566) (w 0x14942c480550d22 0x28d224cc6d30d8e 0x8e416c817102ea 0x73c47782670476)))) (q (q (q (w 0xaa415982b1145a 0x13b427a87e90932 0x6840dd818903ee 0x9e436980550d22) (w 0x127436441898d4a 0x21e41a88869087e 0x13d422987e512da 0x1abc19a83590342)) (q (w 0x99c55741f781c2 0x7dc47288f11452 0xf4432685cb0bf2 0xcd40dd836f070e) (w 0x40c02a8aa70d8e 0xd9c211895c83ef 0x7d411d823903ee 0xac40e7872903de))) (q (q (w 0x68423b82a90566 0x161c02a83350d22 0x1b1c292858b0b12 0x62435282790da6) (w 0x12661338a3883ef 0x115c09386c51659 0x3cc075816f04ee 0x73c0fa823b0472)) (q (w 0x68415482b3020e 0x1a440fb82790d8e 0x1b4c2c48055066a 0x2a92083c1890d4a) (w 0x1540fbc33508b2 0xe3c079836e88af 0xcd40c48457020e 0x14b2083c9fd00aa))))) (q (q (q (q (w 0x25f43fe41899302 0x2a8a22bc501070a 0x1cc5954459895a 0x1a1452e83550a03) (w 0xe1c1e883dd1222 0x22341fc836f15c6 0x5d40bd817d113e 0x21b43de880708b2)) (q (w 0x245447882d9144a 0x15419a83591226 0x1166256842f0d8e 0x8342fcc2c305dd) (w 0x28c0ac864d82a2 0x1c4411982a28fd3 0x73c18487088547 0xc260d081f50d86))) (q (q (w 0x1ac18482ef1625 0x1fa403c82a3014a 0x68451985010032 0xa8e38a82790d8e) (w 0x2c7a177c06b1129 0x29404f8233041e 0x684151820f85de 0x2c72177c17b02ea)) (q (w 0xc3c44c43098d86 0x68402a82390fd3 0x3c457f8888911b 0xbbc446817101c2) (w 0xf641e883dd09c6 0xdbc1c78387071a 0x15419a83590376 0x106421786c70a4a)))) (q (q (q (w 0x5d4388871508b2 0x8ec04b42ef82fa 0x1f844078b149113 0x2236091816a8fc3) (w 0x1624083858b05dd 0xbbe36986910b0e 0x12b454580c70fc1 0xa8a3f0c2d90832)) (q (w 0xf441ec8055066a 0x61c3f0820f07ba 0xf641e883dd09c6 0xdbc1c78387071a) (w 0x162c02a83350342 0x116421786c70a4a 0x162408387110e2a 0x83e36986910b0e))) (q (q (w 0xbd444782510649 0x1ab419d87090f26 0x1b4436684330b96 0x21b43da88730fb6) (w 0x14d44068807101e 0xa8e25683f915c2 0x203440787b50651 0x1a4415143258a6a)) (q (w 0x162c2c4858706b2 0x247a151c6d305b2 0x172c19d83410f26 0x21cc3ed86d10866) (w 0x2034403880f10da 0xa8c44883fb0a6a 0x15419a836f07b2 0xb6425685890b0e)))))))) (q (q (q (q (q (q (q (w 0x1064177820f0da6 0x41c388871508b2 0x83e2c385890da6 0x10cc19d8129152d) (w 0x21b451988730fb6 0x2034403889b101e 0x106425685351346 0xc3c0e783f911ea)) (q (w 0x15419a81a10472 0x23dc36985890b0e 0x1ab458188de8253 0x1a4409487090cca) (w 0x9e42c585890b0e 0x23dc20c86d3095a 0x21b43f384508253 0x199435680e111be))) (q (q (w 0xa8e20c870902e2 0xa7614e8a7d08a1 0xf7458287e90545 0x684094817506de) (w 0x162c02a833506b2 0x1b4c22c84ad04f2 0x23dc34885870b12 0x41c3888715041e)) (q (w 0x4a602a8335154a 0x60408784e70881 0x21e424e8a90841f 0x384081879b0882) (w 0xe1c10781708547 0x1b0446482a306de 0x8e438486770d5a 0x1aa435281cf0476)))) (q (q (q (w 0x1a440d081bb0566 0x162c02a833506b2 0x4a408386c70a4a 0x25ec14786d305b2) (w 0x83e15988c08253 0x289c09482a38552 0x4a602a8335154a 0xacc0e782391455)) (q (w 0x4a415484710342 0x162c02a8691020e 0x9844db41079372 0xbc40f882f28253) (w 0x1540d0889885df 0xbce23b898a85e3 0xdbe19a84551551 0x230222ac2f31191))) (q (q (w 0xab44bd88bf0932 0x71c22a84ad0376 0x161c08382a905e2 0xdbc46e86d30d22) (w 0xaa41788239038e 0x161c02a8691020e 0xaa444c41078b16 0x6844fe836f0472)) (q (w 0x1d7414d42f180aa 0x162c178436f864e 0x15b2178c6910b0e 0xcec21f44558762) (w 0x116632a849d0abe 0x10ca24cc3d10a85 0x161e1a086d1157a 0x2b422c4c4230885))))) (q (q (q (q (w 0x41c50546d38976 0xbc617889fd0e26 0xc8a38ac8791035 0x2af4366479b82ea) (w 0xb9406384bb12c6 0x19441d5864a8fb7 0x15ec32a86f08fc3 0x114432d857a8fd3)) (q (w 0x223e04680a4901b 0x10d2448c5fd0dd1 0x273c31d48998976 0x227e42d887c9137) (w 0x1a442d385510b25 0x238e31181fa91bf 0x207a472ca6906fd 0x159436588ef93be))) (q (q (w 0x10a4281845a91e3 0x24f44bc843491eb 0x2456289870291ef 0x24662c0899b08a1) (w 0x275248fcaef06f5 0x15fa4aec6090c16 0x25241bd496d8cb6 0x26de42d884892fb)) (q (w 0x15fa4efc9450c6d 0x1fb432e880f105e 0x20be32a857a8fdb 0xa7622887ed0539) (w 0x1fb621c8abd0d9d 0x157a40fc85b103d 0x227c41549eb93d6 0x283e2768548913f)))) (q (q (q (w 0x20b243bc97710ed 0x10042a4482d909a 0x2896286854892ef 0x28a620085090a91) (w 0x28ae28184c70a89 0x10ca516c5cd0d95 0x17344784a3392f2 0x213441048f18682)) (q (w 0x1efe4db87be9043 0x1bd24dbc96d08a1 0x4940a94a3988ce 0x2a062f086da94fb) (w 0x11442b187150fc9 0x1c562a6835f0682 0x118e36484630c79 0x152a3f2c6750e01))) (q (q (w 0xee40434a878756 0x1cf639e8004952f 0x5c2552c031014d 0x12ec3664aa7811a) (w 0x18ec3df837c9553 0x2592557c3fd0bfa 0x17ec38449658a16 0x1ede3dc87b69587)) (q (w 0x15fa568c3fd0c79 0x98a57fc35f0a9a 0x227c377420b8416 0x20ae42d882a84c7) (w 0x249a42dc4d10881 0x31c44c4b038b2e 0x2c762a8858c960b 0x24ea47bc41911ed)))))) (q (q (q (q (q (w 0x18745554a15942a 0xc9a58fc7070e06 0x264c58f4b258f6e 0x264e34b86150612) (w 0x2aac0fd830b0e05 0x1c143368706965b 0x1c1e1f189508e0b 0x74a444c04d1111)) (q (w 0x6840e841d38342 0x9de0d1827683a3 0x18a22e4c5c90d89 0xcd41b646298b8a) (w 0xdc619a837086db 0xd4a19cc3390aa5 0xcdc21643538666 0xd561998354885b))) (q (q (w 0x73a1abc33306ad 0x6840ea41cf8342 0xdce19a837283ab 0x17d22a9c5c50c55) (w 0x170c2fb45f58b86 0x6e60cf81b88b87 0x177a05bc2c7016d 0x16ec2ee42c78b76)) (q (w 0x176e2dd85da8bbb 0x18420cdc19b0385 0x16f430941c38b7a 0x17de2de860e8bbf) (w 0x6b22a7c5bf0a9d 0x1a2453741ad8332 0x183e3448af68b7f 0x2c32280c18f0a01)))) (q (q (q (w 0x167457f46118d1a 0x7ce0f985ea8c27 0x24e21c8c39112ad 0x13ec1e445eb8d16) (w 0x18ae2d088f08793 0x2aba362c5bd12b9 0x6642ba48f18b3e 0x15d639d80048333)) (q (w 0x12399c7330009 0x1d4c05740058e72 0x1ce63c081ec815f 0xaf20f6c78303d9) (w 0x1ea415e473b8f4e 0x1d4e3e38384857b 0xe123c0c7c90709 0x1f3c1c247838f9a))) (q (q (w 0xe163e883848f4f 0xf3a1d2c7d30749 0x1f5c1e747a98faa 0x1f1e3f88488879f) (w 0x12223e4c7f50911 0x20542a744898fe6 0x1f3e40c854e8f9b 0x153a3e8c8130a9d)) (q (w 0x2154330454f902e 0x198642b86608fa7 0x1ae23eac8630d71 0x217c35c47d790ce) (w 0x1ae643286b88fe3 0x1ea239dc8790e75 0x21b41d247a990f2 0x1f1e43687c6874b))))) (q (q (q (q (w 0x1d423e9c86d0fa5 0x203c0574751909a 0x1f2640787c8815f 0x1ce23b5c7b90ed5) (w 0x21743a9473990ba 0x1cce43087328ea7 0x1e020f6c86103d9 0x21843e8478190c2)) (q (w 0x1f4643087f08f73 0x1dca3abc8590ead 0x21643bd477390b2 0x1f3642c87cc8ef7) (w 0x1e0a002c83f0009 0x20043ac4783907e 0x1d8e40087628eb3 0x1e9a2bac8010ae9))) (q (q (w 0x1eac3bb47a79002 0x1dfe3d5877e8eef 0x1d6a3a7c7ab0e9d 0xcdc00c475b8f56) (w 0xcce1998018866f 0x6219ac3350031 0x231c00c43898712 0x1fc647d80188f57)) (q (w 0x623f9c9050031 0x5c1c9401991fa 0x1fd64588392802f 0xe4a006c00d0725) (w 0x22dc3fa40138026 0xce60d283388727 0x1f3a05bc1a3016d 0x6742a741a3833a)))) (q (q (q (w 0x1ee60ce87b88a9f 0x1eaa0cec19d0f99 0x22cc3f847ab915a 0x1f3e45e87f28f9b) (w 0xe4200cc8b50031 0x167438a43918716 0xb5c16c88a88e2b 0x9ac1348a5a8fe3)) (q (w 0x4c00b89028fe7 0xa5a3fac92d001a 0x86c36e48018f4a 0x19dc409c5f5101f) (w 0x110421f88158762 0x205e26884470d16 0x206606880d90f55 0x20fe12885cd15a1))) (q (q (w 0x114c21083610e69 0xfd41d2484d889e 0x175c25e833f00de 0xb6416f889680df) (w 0x204e40986d8874b 0x143c42ac4010a81 0x10f41d8881290af 0x134434589610d76)) (q (w 0x1b4422c8a2c90b3 0x17344238943129a 0x256c49e4459907e 0x217e4f8828490bb) (w 0x218611a823f0139 0x55e20e841b02ad 0xdfa431c3f906fd 0x28141434865959e))))))) (q (q (q (q (q (q (w 0x1d0a433c9e1133e 0x1aec381474395a6 0x21e62fd863690db 0xe1244bc4f113fd) (w 0x18d2454c3ed07ee 0x10a453648b18b9e 0x2ea459c6bd0a2e 0xb1a45ac42b01f6)) (q (w 0x14ba45bc7a71072 0x127c27888971306 0x231e1378296917b 0x10ca2abc5570fa5) (w 0x13c429748fb893e 0x241634c886c91fb 0x1fd249cc55b0fa5 0x197c14b49518a2a))) (q (q (w 0x2576044817092af 0x21a47ec4a311f9 0xed436e49f18766 0x147428b87f493ff) (w 0x15342fe857a940b 0x29b632c829494b7 0x180c35b84ab13a9 0x225c37786ed0a5a)) (q (w 0x2abe1fb853494df 0x20143d2896912b1 0x1abc51649599022 0x2b462e086c8959f) (w 0x1b32569c51d08b9 0x89c3754af78d66 0x89c3774aff844a 0x20dc2ee4b0d844a)))) (q (q (q (w 0x2bfa599c5bb0ea6 0x29b6112822314da 0x295259bc7390f15 0xc3c4364b398e1a) (w 0x2cf638689049677 0x1b42568c5bb15a1 0xb4457b42018402 0x114023857e967f)) (q (w 0x2d0628f87028aff 0x157a3c6c7350f19 0xe8c2b24b438a9a 0x16f43744b45873e) (w 0xe8c2af4b478b82 0x2d2e2a6857e9693 0x1ba25a6c5cb0db1 0x2d3e27b85330786))) (q (q (w 0x23b25a8cad50d95 0xe41994b538a3e 0x806102820096ab 0x1c0c38486150e59) (w 0x67e0cf8b5496af 0x11725aac101053d 0xe6c39f4b5989da 0xd645ac4397872e)) (q (w 0x2d6e35b86ea96b3 0x2d7622183af09cd 0x26ea5afc61b14a9 0x10140514b618bd2) (w 0x1c344bf4b63811e 0x1e9c41c85da92ff 0x2d9e42185f696cb 0x5c00680130031))))) (q (q (q (q (w 0x293c1bf40199226 0x294429a49138a66 0x294620d8432949f 0x2da627084cd0fe9) (w 0x1bb25b5c6bf0dc1 0x1af43fa4b6d92d2 0x2dc6181878696df 0x10142738183013d)) (q (w 0x2a325b9c38d011e 0x1afc36d4a37946e 0x2dd635788f28db7 0xebc5bbc00d06ad) (w 0x163a5bcc4410886 0x1c4430a86ff0cea 0x19d42c64b7b8b56 0x18540838b7d8dfe))) (q (q (w 0x2dee38885ab16f6 0x2a725bfc311163d 0xc8a54ec4b505be 0x13c43d34aad955a) (w 0x106c47d4b8189ee 0x108c234844091f7 0x2e1644186ee9707 0x26ea4d5c9ab0a5d)) (q (w 0x127439f4b878e16 0x1aec5c386dd0b96 0x2e2e256852e9713 0x244a5c6c4b50a5d) (w 0x19ec2c94b8f87f6 0x173439f4b9188ca 0x252c14b4b93895a 0x2b5c1944b958f5a)))) (q (q (q (w 0x73a56bc2dd0baa 0x73e2c9858d047a 0xce25cbc9a10875 0x268421a43398b8e) (w 0x18a25ccc52f0b8f 0x241452a8b9b8482 0x27fe4ff8b86920b 0x1ba25cec42b066d)) (q (w 0x1c024c1c52f1306 0x96455581fb0616 0x186c52f4aab84be 0x2e7e03d815894bf) (w 0x2e862f384db12c1 0x2e8e30e83110e01 0x19425d2c0890139 0x175c2af4aab9556))) (q (q (w 0xec41ab4ba7867e 0x2cde59b82529753 0x2eae17d81bf0529 0x15ea5d6c1c10531) (w 0x70a1e1c3c3077e 0xa4051483d907a 0xe9c3fa4baf814a 0x2ece28a845a9763)) (q (w 0x1b942c682f10b1d 0xb6436542f18d1e 0x2ede1ed8370976b 0x14c0fb45858b0a) (w 0x2ee61fc852c83ef 0x1396275838b09c9 0x21a275c3fb0a65 0xa605180a50052)))))) (q (q (q (q (q (w 0x25a398c17b0e61 0x25e0b6816b047e 0x110a5ddc7d310f5 0x3bc3d54bbd8d0e) (w 0x10b43404bbf81d6 0x2f0e268843e9783 0x1bba5e2c5e10db1 0x196c3f64bc79102)) (q (w 0x27d421c47ed8caa 0x1b3c2af86571046 0x161437f46cf8fda 0x1fb61af88f08b0b) (w 0x26d2478c04b06e1 0x15ba4dac46f01e6 0x178c3294bc98b96 0x2f3606388949797))) (q (q (w 0x2f3e4028947089d 0x14ca5e8c657089d 0x2f3c2974bd3979e 0x2f5607b88c0979f) (w 0x21ea5ebc0f708bd 0x24ec52cc6af14b2 0x23ca5ecc4b505ca 0xffc31e4bdb8cae)) (q (w 0x9441ff8adc97bb 0x117c1ec837097bf 0x2f86349842b08c2 0x3ac07780650f55) (w 0x17fc1ae857a97c7 0x18ec56d853497cb 0x23cc32b8bce97cf 0x2a3e54786d097d3)))) (q (q (q (w 0x27525f5c5ef0dc1 0x1bb41e386050d6e 0x251c4b4844d0dde 0xd04519893497db) (w 0x25b64b689349467 0x1eaa4d1c17b1345 0x163a5f7c0cf01aa 0x2f1a083c58d020e)) (q (w 0x2f1e49a85fd14f6 0x1d225f8c9791575 0x1e4a5f9c8dd06be 0x1eaa5fac5a70aa2) (w 0x118207ec0f901fa 0xd7c2294bf78846 0x29de53b852e97f3 0x1a442d38551020d))) (q (q (w 0xd6c1e487a897f7 0xf264b489470c06 0x21b23d4c99b0af5 0x209c406499b8d1e) (w 0x134436f480d928e 0x2ffe4f5843697fb 0x1582600c20d0139 0x2f3a601c54d0b36)) (q (w 0x253c3684c05883e 0xca24a7c5d31546 0x10d2100c2dd0402 0x1a02241c47f0906) (w 0x2312551c6850aa2 0x99c1434c078566 0x10f401b84409813 0x256a606c6871817))))) (q (q (q (q (w 0x1baa4adc4f505fa 0x21ec4348321156a 0xb643e987670f5e 0x1abc198832f04ce) (w 0x13d43984ab585fa 0x303e4f382868e63 0x5c230ec61d0e09 0x299a608c7050486)) (q (w 0x6342a14c13928e 0x1c742068546982b 0x301e6038900982f 0x1bfa60cc09502e1) (w 0x259a60dc6970c2a 0x27260ec42308d6 0x1d9c5484c1f84b2 0x126628484989523))) (q (q (w 0x2822610c50f0e09 0x31c1434c238e2e 0x309e34e8460984b 0x306210bc2170371) (w 0x144c3824c198a22 0x186c29087049853 0x1a2c26f86e09857 0x30be3b981ac985b)) (q (w 0x216a618c8010fdd 0x1e641434c338d16 0x2e8e35d8ba2986b 0x1a3c35d83111229) (w 0x100c2a44c378e36 0x117c1ec84609873 0x1a4c234845e9877 0x1d9c3c78286987b)))) (q (q (q (w 0x310626d8b82987f 0x1aaa4cdc70b1335 0x1a0c6204c438d22 0x1a0c239885a9883) (w 0x11041d78442988b 0x2d765ae8440988f 0xc8a624c51b1879 0x313616c8c4b972a)) (q (w 0x1aaa627c7c106f5 0x310a628c6910b56 0x14c22f4c538b4e 0xec42fa4c5588b6) (w 0x3fc1b4845c98af 0x108c2348c5486d3 0x3fc2324c598d26 0x11b439086aa98b7))) (q (q (w 0x6442a24c5d8d26 0x157c4a2863498bf 0x31862f881b8928b 0x1aaa146c28d0ad9) (w 0x111c5e186710ad2 0x1bfc5cd870298c7 0x2702633c68f18cb 0x2f41434c6989ea)) (q (w 0x1a2c06b8ac098d7 0x31b6211846b1583 0x31525e2c6891789 0x1b7a637c66d0cee) (w 0x65c2a24a87950e 0x99c3e94c718e3e 0x31d63c7828498e7 0x110263bc50b0a81))))))))) (q (q (q (q (q (q (q (q (w 0x178436d4c79884e 0x31ee05e811a8db7 0x15c263ec21d0b85 0x1a245404c7f8aa2) (w 0x320660784369503 0x320e1e983d50e09 0x10f4642c6770db1 0x321e34583a70756)) (q (w 0x152a644c2d71541 0xb745594c8b8316 0x135c0c285429567 0x99c17e8296991b) (w 0x9441fe863a991f 0x324e2148c549923 0x1bba5c2c7a51709 0x1ec0534c95930a))) (q (q (w 0xf543254c978816 0x1c345d14c998ca6 0x2cda64dc6991747 0x15ba457c8ff115e) (w 0x187c32548ff834e 0x32760bd8322966f 0x117a64fc37108b5 0x117a650c4290a2e)) (q (w 0x172c31e4ca38852 0xf9c2a34ca58dc2 0x32a6350829e994f 0x1aec2f0870d0db1) (w 0x12745a64cab8d12 0x9fc3e94b4d8abe 0x1344345843c995b 0x13443878960995f)))) (q (q (q (w 0x1bd635086f49963 0x6e25afc50f16bd 0x4ac05d4215842a 0x1a6c187829e8257) (w 0x32d616c83229967 0x1c5c1c3840114bd 0x3400b87cc94bf 0x2e723e6c90b0026)) (q (w 0x1a7422e845f06d6 0x2e7603d81509217 0x28d4510852914ad 0x192a65bc2fd0d5e) (w 0x1b7c53a861904ae 0x32ee34b858c9973 0x32f630a86970b29 0x6e24c5c4731315))) (q (q (w 0x1e4c1098cbf8072 0x274436c86750ada 0x260a660c7190bc2 0x2f924c1c4ad0d5e) (w 0x29d45b54be58b3e 0x32439e4b6b83f6 0x1c2c5a04cc38182 0x2b625a0c6bb0622)) (q (w 0xb1409a4cc5895a 0x19c43878914998f 0xafc0fd49158cee 0x1b7436c821b1993) (w 0x1fce3f982869997 0x2ece34c84291765 0x5aa4ecc0ef13b1 0xb9450f4cc7998e))))) (q (q (q (q (w 0x30bc3c24a1f8d5e 0x333610386d0985f 0x333e12183e30c51 0x27841718ccd0509) (w 0xacc4554ccd929a 0x1c5620c87149157 0x334625a82df11e5 0x292669c3410ac5)) (q (w 0x2c1a66ac40d032a 0x15f266bc6150d2e 0x1e7c375426384c6 0x336e1d8835499b3) (w 0x3376384867708c9 0x337e35784f50dd1 0x14d24b1c4ad12c5 0xf6c54c4ce187f6))) (q (q (w 0x18d2672c58f19c7 0x18541784ce78bf6 0xee410e85f499d3 0x33b62558aae99d7) (w 0x223a677c6770889 0xf4c2a54cf184aa 0x33d635a87d299e7 0x2d3c1df865714cd)) (q (w 0x22ae45588b8969f 0x33a245cc9e70869 0x11c44b34ce98b56 0x33e601c835499ef) (w 0x1522543c4d5150d 0x216a67dc195081a 0x216e211868b08ce 0x6722a7c3310a9d)))) (q (q (q (w 0xcc40d1419d8662 0xcc619887b88347 0x2e1a3dcc3b918f9 0x1a1c5c14b878d06) (w 0x30f62118c3c9707 0x215a63ec70d19ad 0x1a5c5bd48578e2e 0x41e348810696f7)) (q (w 0x321a624c4231891 0x1a2436d4c878752 0x2a8e3488aa28db7 0xe425a0c6991681) (w 0x166c52d43918992 0x20fe2d0883e94b7 0x27fa5f0c00f17c1 0xe3c52f49ff8d76))) (q (q (w 0x21663878858871f 0x2a7245bc5bb116d 0x1a644824a5f82f6 0x2a763428cc0920b) (w 0x2b5a5b9c38716e5 0x13ec1e44ad7849e 0x2d5e34b8b568793 0x2e2265cc5ad1971)) (q (w 0xe1c2094b898e16 0x19bc2ca4413882a 0x1c2c4ff44158b22 0xe5e1cc83968b23) (w 0xf222cac5af1539 0x1a0c5c443c987d6 0xebc1d9815493ff 0x127c2558384953b)))))) (q (q (q (q (q (w 0x32b665684369713 0x5621dcc3b90be9 0x335e36f8cc199d6 0xadc3c286c50339) (w 0x24ec37482090462 0x1f1c4408ad10d92 0x1f9c53d894d0fa6 0x9bc07180ad127a)) (q (w 0x2b64558419180e 0x82411882b70f09 0x2b44364893b0dd2 0x1f9c53d894d1102) (w 0x1cbc1b080e508a2 0x22ac60387550eae 0x82415b8b7099d7 0x220456886c91276))) (q (q (w 0x22ac3f38a7b129a 0x1b24104878496e3 0x1d9c43d8869168e 0xa4415b83030fa6) (w 0x4e43e44cfd9156 0x2b4413e83850196 0x21ec440894d0fa6 0xd7c0d18cfd0dda)) (q (w 0x1cf45b8844d06b6 0x301c07287350aea 0x47a13ec8ab19d6 0x180c3d384890272) (w 0xc0c39c88370bb6 0x24ec3748209056e 0x22043b18ad10d92 0x29ec5238b71129a)))) (q (q (q (w 0x2b413e893d0fce 0xd0c1a08419180e 0x1d9a056c8ab067a 0x38c148873d0346) (w 0x113c49d836106be 0x301c4a38969089a 0x2b421a411f9156 0x47c43487d90d9a)) (q (w 0x2b620c83410686 0x210c0d185cd0bed 0xc0c10486610f12 0xd6c1af8291056e) (w 0x1ba45a386c90d9a 0x21cc226844f1276 0x1f644fa894712d2 0x22ac20c80ad0866))) (q (q (w 0x47e0d58288815b 0x295209cc8e50865 0xec436f427d8e1e 0x10dc6618b888523) (w 0x2cea15bc8ab1576 0x2af444c44898d36 0x198632c865f0d9a 0x22ac12988af0f19)) (q (w 0x1f26538857c8f1b 0x22661fc85cd151d 0x1534457c35f0af5 0x142c2378cfa91cb) (w 0x3c00380de94e3 0x1e043fe84fe81bf 0x2d1e1af84509677 0x2dc634c842908c9))))) (q (q (q (q (w 0x5c40b981810269 0x38c137829899d7 0x12dc563843299f7 0x177a563c94d133e) (w 0x1d540654cfd845a 0xdf2065c8ab0e5e 0x33fe1ad8a9b0782 0x90c30f836d00ad)) (q (w 0x340e31187089a03 0x238a682ca651459 0x171634b85970b8a 0x158c2af82070bb9) (w 0xb6465b48e38cb6 0x33cc2a24cb784ce 0x341e3858a5499e7 0x12b429689811279))) (q (q (w 0x38c07280ca9303 0x342626c86e08197 0x342e20384d70a8d 0x3436111822d0c75) (w 0x18d431d8205116d 0x26164c28890916f 0x99c5cacb950641 0x8646644d0f85fa)) (q (w 0x8bc0a88153047e 0x114074423f82da 0x1172664c297052a 0x1bba024c0490096) (w 0x13e4374489b9136 0x100c0064d118d6a 0x1c3c2444d138812 0x345e2f786d89a2b)))) (q (q (q (w 0x19ec2224d199026 0x1c644c44d1b8cce 0x22ac36249898d26 0x29be4558a6e8d8b) (w 0x12397c8ab0e5d 0x22ac39940059156 0x55e45581568e67 0x1cd239ec8ab0e79)) (q (w 0x22ac2ba47359156 0x1e1e45587868aeb 0x1e123c4c8ab0f11 0x22ac39c47859156) (w 0x7b645581ec8e73 0x2752426c8ab1099 0x22ac5f649d59156 0x1fce45587f297db))) (q (q (w 0x30ba661c8ab1985 0x11ac48b48ab9156 0x3544814c2f88ee 0x1df40cd4d1d819e) (w 0x1e0c3fc4d1f8aea 0x348e2ba87869a43 0x341a692c7710359 0xfe444d4d278d1e)) (q (w 0x34ae1fc863a9a53 0xefc696c73d0709 0x9c1a380ab008e 0x10cc226893d0a5a) (w 0x267c52389a9086a 0x106443d887d1102 0xd6c1bb4d2f89ea 0x5ec5c64d3187d2))))))) (q (q (q (q (q (q (w 0xc0c66c8a72971b 0xa4266cc1bf0c16 0x19e45084291875e 0x1f6c32c86d29423) (w 0x87410d81589a67 0x2b2e0d08aca9a6b 0x4d248fc91f0abd 0x46a05cc0b9092e)) (q (w 0x1bd224bc0f50092 0x940cc46f581ee 0x159269bc285050e 0x330c0d145658502) (w 0x39a69cc35f06c2 0x7d417640e78e66 0x13bc3e54d3b83de 0x89c2fb4d3d89e6))) (q (q (w 0xed41d58542844f 0x309616b8c248bef 0x2a6269fc33d1a59 0x16942c74d418096) (w 0x329e65383769a87 0x66a62dc36b18b5 0x13d40564d45845a 0x39469640ad8d5e)) (q (w 0x1abc4a94d4781c6 0x31642118c9e9a93 0x19744574d4b8d26 0x353e1af83769a9b) (w 0x15b26a8c6970e01 0x32fc2b54d53834e 0x10843e94cbf8ada 0x355e071844e9aab)))) (q (q (q (w 0x3c029804f19d5 0x1440268cea9ab3 0x384400404d801e 0x10cc01380ca9003) (w 0x13d44ad84529ab7 0x1a2c2118c0a9abb 0x19544574d5f89a2 0x358e17d89d49ac3)) (q (w 0x359616682d50f11 0x251c4b489411269 0x35a64d683209acf 0x25b2496c2b31259) (w 0x3944db496d86be 0x24b446a49b786ca 0x24b617a8c2891ab 0x11c46b5c0f308b9))) (q (q (w 0x1184478811a9adb 0x251c413896c91e3 0x35be3c4884292db 0x27526b8c05506e1) (w 0x209c45746018c02 0x14cc4c288050caa 0x13d42fe83f90b3e 0xa5c0558d36930b)) (q (w 0x28b40e08267050e 0x1abc16c8a851566 0x253444187990f4a 0x2ace17e8d4910f6) (w 0x22ba6b9c4a10d89 0x291c41589350cb6 0x337e27a8cdf10fa 0x35d61fc84f50a59))))) (q (q (q (q (w 0x2bbe2af8aef06ed 0x10f45de80d709cd 0x26ae4d583289aef 0x35e62e885cf13a9) (w 0x1b2455ecabd1575 0x292e52588909af7 0x21f432d882b115d 0xd7c2fe88911496)) (q (w 0x26764ce8284915f 0x10da525c04f06e1 0x12945284d7d8682 0x2ac6914a518682) (w 0xbd465a4d23804a 0x9cc07c8b1a9aff 0xbe45ad40f9884e 0x173c1cb863c9637))) (q (q (w 0x36062108734872f 0xc826c1c6af1121 0x18d26c2c2dd049e 0x1e1a6c3c63b040a) (w 0x12ac29a4d898496 0x115e1e584569b17 0x18f26c6c1ed0ef1 0xbd41914d8f8732)) (q (w 0xf041e283769b23 0x36366c6819a9b27 0x365617f82f90f0d 0x254a444c88902e1) (w 0x365e2fe882f905e 0x10fa6ccc419158d 0x19a44da4d9b805a 0x367e06e8b169b3b)))) (q (q (q (w 0x16026d0c05f13b1 0xcc0ac4da38376 0x15f632a857c9b4b 0x1e126d3c0e50e69) (w 0x7044db4da985ee 0xc6467689d4936f 0x143af4ced85f6 0x197c54540059992)) (q (w 0x1d7e3cc899f184a 0x18ea664c0c90e69 0x34521e0c3cb0782 0xb7c5544d158a26) (w 0x36ae387886c9553 0x2d261a38b490865 0x1fe63c187f9097d 0x35f21c1c383097d))) (q (q (w 0x29441c24dad8832 0x17643654a518e7a 0x36c61b08a509b5f 0x24a26d9c6b30d95) (w 0xbf43754db58c6a 0x36e664184109b6f 0x13ec3578d990709 0xd1c57e4dbb89f2)) (q (w 0xb540d4828a9b7b 0x36be16e8dae9b7f 0x36ca6e0c6bb1789 0xd6c6964db385a2) (w 0x1cf45c44dc38686 0xefc1e386349b8b 0xf1c35a8384877f 0x68a6e3c6ef0dda)))))) (q (q (q (q (q (w 0x15a528c73d14a2 0x154465d4dc98112 0x37362d28dcb8c2a 0x12fc3fb835b0ea5) (w 0xe8c16347f7873e 0x12dc25287ca9b9f 0xe0e1c083829ba3 0x1f5a6e9c5790c69)) (q (w 0x370a15cc4810572 0x1c22240c33d06c2 0x18f23ebc17107c6 0xe8c6c74dd58742) (w 0xc410a4d8f8ff2 0xf0423f8d8e8063 0x22a46ea8384842b 0x9ee13d87669b1f))) (q (q (w 0x1142057c0e3015d 0x136448d4dd581c6 0x198c34b86dd114a 0x12fa452c6bb0e06) (w 0x350a25fcb4508fe 0x246e34b85510c2a 0x9f26a1c6750ad5 0x15aa6ebc6970c46)) (q (w 0x38c4634dd98b4a 0x376e2f781b8918f 0x7ea6ecc5511bb1 0x235453a41fb91aa) (w 0x297646a8a5c94eb 0x2cb24c9c8d51325 0x23540064b2d91aa 0x4e46a8012801b)))) (q (q (q (w 0x2de200bc8d5002d 0x23545bb4b7991aa 0x2aae46a8aaa96ef 0x32e2665c8d51995) (w 0x23545b54cb991aa 0x344e46a8d1296d7 0x2b2a11fc8d5047d 0x1f443b348d591aa)) (q (w 0x2ac07343318662 0xbec3c340e7980e 0x12e625c8b3a8fa3 0x2d1a565c0170f9d) (w 0x333469b4ddd92f2 0x3400b87aa9bbf 0x1876188861c9bc3 0x335a6f1c31103f5))) (q (q (w 0x198c344827d0c82 0x151c35d86dd0dbe 0x331e66381708c83 0xea6f2c0ef0126) (w 0xb643684de780e6 0x37ae32c82849bd3 0x31fa6f6c33d0865 0x4c5654c7f8b52)) (q (w 0x7fc1904acb801a 0x1e1a6f7c2851a6e 0x22526f8c2cd05aa 0x37ac3664df385be) (w 0x1df45a3819a9bd7 0xa5c14c857505f6 0x3941b084509beb 0x37e62a685629bef))))) (q (q (q (q (w 0xc2c3828ccf02e1 0x37ee59681fb0d2e 0x340a608c3111821 0x29d2681c6970622) (w 0x19bc0d287090622 0x94402e41a58d76 0x18d412585de9bfb 0x11445a383750c7a)) (q (w 0x37ee6088dfa86eb 0x22860c0818b1141 0x37fe0c081871109 0x272700c1811129) (w 0x5640ae8a7504aa 0x272701c07302a2 0x11ec08d4e05811a 0x1c3c53a86409c0f))) (q (q (w 0x95c12e81fa8c83 0x1e409281fa9c13 0x382e53a815902a6 0xe7c4018cc3086d) (w 0x11fe23f8b3b09fe 0xc1e186830703f5 0x39a535ca6b086d 0x24402b4e0d8192)) (q (w 0x5f455b41c5838a 0x383e091823e956f 0xa123e3c6b10f8d 0x1902708c2d50352) (w 0x1902709c4d91822 0x20401d4e159bae 0x1c3c2898e129c2f 0x33f417d8a729c27)))) (q (q (q (w 0x136470a4cfd8bbe 0x1e1c17b8a729c2b 0x32440bf4e198336 0x37860098de09c37) (w 0x7ea70ec3491a59 0x66a53eca7514fa 0x33ec4638e1f8452 0x388e4cf8d7c9c43)) (q (w 0x1364707c0eb1c1d 0xd0c69f4e258316 0x1baa195c32b1a7f 0x547074e278c0a) (w 0x38ae0d18cf49c53 0x250c4cf854d1691 0x38be10382849c5b 0x38c637582270641))) (q (q (w 0x1c74719c4010a8d 0xc1c55f81fa9c6b 0x2bfe57f83209c6f 0x30406487351ba1) (w 0x350a71cc4370866 0x2f142d885e10d12 0x38ee24f84809a87 0x38f65398d450ddd)) (q (w 0xd0469f873d1c55 0x35143784e2b8686 0x33942c946f194e6 0x15bc3dc803a99cb) (w 0x38fe56d863a9a8b 0x106439884af0b8d 0x1cc62a6891e8b8f 0x2c0248fcccf02dd)))))))) (q (q (q (q (q (q (q (w 0x6c43074b01933e 0x390607789028c1f 0x18642c74e4381d6 0x391e26387f49c8b) (w 0x15242a28d0b0802 0x1fd2725c7171c93 0x3382726c4030812 0x14443fa4ce182fa)) (q (w 0x39461a387f89c9f 0x2aea71ac5111c69 0x14643fa4b019602 0x13d44ad893c9ca7) (w 0x395e12888929cab 0x396620c8ddd1575 0x2f1272dc35f124d 0x16c42b64e5d8e3a))) (q (q (w 0x17bc0fd4e5f8bc2 0x398e11a81709cc3 0x1b32732c0e31a7d 0x2b5459a4abd957a) (w 0x2b625680ac95ab 0x27d4410887315a9 0x2b5655d85cd0fbe 0x2c06257817b1601)) (q (w 0x204c36c83ab1915 0xddc2778e64966b 0xd7c49a8937168e 0x2142732c4191bee) (w 0x17d45c34e678f6e 0x268455d45f58b22 0x26864d08d749cd3 0x2bbe1fc85cd15dd)))) (q (q (q (w 0x1772735c79d052d 0x336a736c5751072 0xde2b8856d006e 0xa761b281c10539) (w 0x1adc1368bbb16b5 0x2eee0e0873484db 0x13cc1f683631431 0x39be091816e99b7)) (q (w 0x39c626384d7002d 0xc9a4f5c9eb0865 0x1eec6984e739cce 0x2d342194e758792) (w 0x39de11686ea969b 0x2b5273ccd0d1a3d 0x25e46fb4e7b8682 0x1b224bcc4191576))) (q (q (w 0x27ac4fa865510e6 0x1b262eb83470866 0xd5273ecae70fe9 0x92c1934da59b4a) (w 0x3a0631387089cff 0x25f66fb836112f9 0x3a0e34787130d55 0x317a52ec35514b9)) (q (w 0x2dfc5964e8589b2 0x20b444087e896ff 0x182422687eb14f6 0x249a3f4c36309f6) (w 0x9f2743c4ed1836 0xda744c6210d2e 0xd7c49385510b52 0x391e26b8e469d17))))) (q (q (q (q (w 0x3a36282850f0fe9 0x24f2747c4ed1835 0x1f644a38e591d0e 0x394a72cc4191576) (w 0xd044f54e538a42 0x7ec46a8e449d0f 0xa5a748c6750d7e 0x1fac3d2882d1a9a)) (q (w 0x32b26a6cb470fde 0x2d1c38a87e7133e 0x32b62a683410832 0x1f4c21b827f0ac5) (w 0x38e213fc99f1286 0x13ec4cf8a7b1bee 0xa5c42e879d0f46 0x27a2749c26705fa))) (q (q (w 0x1cd46618e958356 0x129425b8dd1070a 0x27045248a9a9d2f 0x3a5c74cc4fb06b6) (w 0x3a4a74dc0e301ca 0x24044f18e938832 0x3a7638b89330682 0x3a6e1a084191d35)) (q (w 0x6ac3f982ff15fd 0x1f8c3cc828b1b7e 0x278a57fc7af10f6 0x106455e8e9d1d36) (w 0x24cc35782d91202 0x219c57f4e9d8e2e 0x3a744dc4aff886e 0x3045284e9d9242)))) (q (q (q (w 0x10dc2af83bf06c2 0x26c440f884b08a2 0x21a44378871128e 0x18ac5168cad0356) (w 0x17342c384b70682 0xefc6d8462b8832 0x251c4fa884708a2 0x32440d88231286)) (q (w 0x19545ff855f0182 0xd042c384b70c56 0x18ae16c85cd0832 0x1d3467f883f00b9) (w 0x156c3998ad51d2e 0x212c14382850192 0x1e644a38767149a 0x21d4434886f10e2))) (q (q (w 0x106416c8901145a 0x2b8a2adc9b904ce 0x208c1f5835b0f86 0xd042c3855f1d2e) (w 0x19542e682d90832 0x18ac07180e50ab6 0x156e4dc890113c6 0x24c44908e9d125e)) (q (w 0x207e2fd84148c57 0x1f624d8c35f14b5 0x9ee21b89ed04f6 0x2ed2315c2b30c55) (w 0x10448c46318c62 0xdec1f5862f1c72 0x2ed4366843106ee 0x25344cf835f05b2)))))) (q (q (q (q (q (w 0x2d1c3f587c10fce 0x2f9469f49198832 0x29463108a9893db 0x2b560b88ccf0e11) (w 0x672656c1231205 0x1f4c53d87cb168e 0x1e8c19e84fb09f2 0xa5c749885d0f3a)) (q (w 0xbf435782670832 0x20b45f28e389b63 0x1fac32a81c1133e 0x2d1c48c8ab10fce) (w 0x2f96133841906be 0x1ac40e0882d13d9 0x2f9455887eb0caa 0x10641af8b471232))) (q (q (w 0x377a48cc0c104ce 0xd6c59d49ed93c2 0x251c5f2c451127a 0xa1c25b84a50f1e) (w 0x172749c4190e86 0x33fc1e5874d1922 0x370c69f87331536 0x212c4fa84370686)) (q (w 0x2f9267fc9470f82 0x10473c4be58832 0x1f04425829906fe 0x2f943f787eb0f4a) (w 0x1294218854307ce 0x2f96292849d096e 0xd6c27f87350ffd 0x1064228893d1bee)))) (q (q (q (w 0x2cfc17d88aa8fff 0x25346668297050a 0x1fbc3f387a50f32 0x2a42455c26705b2) (w 0x24f43ff8d39090a 0x2f94242c8ab08a2 0x1c5c289892f1232 0x3a4c00d89330182)) (q (w 0x3840868e431b62 0xb640c285250832 0x99c36988a71202 0x1e646f74a919372) (w 0x129469f4be58f6e 0x1f8c43a8e39151a 0x3940718e9917ca 0xb6420c82fd1b62))) (q (q (w 0x35645284db184ce 0x6ec17a858f0b26 0x1fbc3d28299052e 0x8fc3ff8125024e) (w 0x1a5c224849d094a 0x249c2a885a9090a 0x246405e80c10192 0x229c45d84191d26)) (q (w 0x24cc16c82670da6 0x26e42aa89011b62 0x2a6c12783c0890b 0x1e644a3884f1a6e) (w 0xddc3e287bb0f86 0x10c41c283eb06b6 0x1ffe4dc82671986 0x1e3c3ca8cff0f2d))))) (q (q (q (q (w 0x12dc25287ff050e 0x26e413382d90832 0x16344238ce694a3 0xfcc34b85510b52) (w 0xe144938ad90ba6 0xd641ad835f0902 0x265c4244ce79202 0x224c0fe8c911a6e)) (q (w 0x15c0e2808903f6 0x385a424c8bb1202 0x21244818cff869e 0x78c0ee85a906da) (w 0x20c20eec55503ca 0x1342c082f517ca 0x249c1b688490376 0x35620f1c0631202))) (q (q (w 0x7242c785930df2 0x15540f186970aa2 0x1a40d98cfe83c7 0x1fd40ee81e31206) (w 0x8fc7078125024e 0x13fc1e583bd1c8e 0x144c0c288bb0a4a 0x7764998717125e)) (q (w 0x1fbc3f387991bbd 0x339c0ee8a9a83c7 0x330c40180bd0892 0x38c52881e30e86) (w 0x1c5c497848501ca 0x2a446d889330a26 0x149436988a7030a 0x155448082d904ce)))) (q (q (q (w 0xff40bf41dd9372 0x17541278ad70c7a 0x21c43cc884b1a6e 0x77435886cd10ea) (w 0x1d0c06487350ede 0x121407280e314a2 0x24cc38b8513125e 0x14940c28a911b62)) (q (w 0x229c16c89010aaa 0x26e447482670da6 0x153c4db8cc283bb 0x20b453d87a7050e) (w 0x27846dd87d31b32 0x1e843d184fb09f2 0xbf414b885d0f3a 0x99c16c84190d5e))) (q (q (w 0x24c415281dc83c7 0xe120eec2b30c56 0x1ac466187bd1a62 0xd0455e8979198a) (w 0x13fe20c84ad0d92 0x248415288e90e86 0x24c425682d91202 0x153e0ee891d1372)) (q (w 0x11441ac8dcb1cb5 0x23a43a180c91156 0xb6420c80e101e2 0x18ae2d88555095a) (w 0x5f41fd835f149d 0x1ac48d8893124e 0x60408d805903b6 0x2474224842f08f6))))))) (q (q (q (q (q (q (w 0x1b4c05e88a70d93 0xa9447482670e86 0xb64256854f0c56 0x24c4396891d0e4e) (w 0x7760ee83151372 0x13d4546881d1279 0xacc0ee454f895a 0x21bc706873683bb)) (q (w 0x10643a48a8d008e 0x1b2a315c4ad05b2 0x25343e982850ab2 0x3a6c55e472793c2) (w 0x200e0be8bde8e6f 0x153e16c862b0a9d 0x28ca2e3c0c70b8d 0x104558462b8832))) (q (q (w 0x24f240ec36112fa 0x2e2469e8d311292 0x3040648cc30e6a 0xbdc6b148498956) (w 0x1e943e082971a62 0x27a43f187df0352 0x12ac24f8849086e 0x10641338341103a)) (q (w 0x28ce4f38c2492f3 0x24d2527c2671516 0x261e20c8341130e 0x374a4a4c94906ed) (w 0x22a41c282990ba6 0x27b4661879d108e 0x30413384ad06ca 0x2f944414a919372)))) (q (q (q (w 0x24f42778a9097bf 0x32420c88ab08a2 0x26e425682d90e86 0x2f924c0c98109e6) (w 0x37a431e88750636 0x14d42968d3d0ba6 0x27b439a8807108e 0x304133898101ca)) (q (w 0x12b416c87430192 0x10ca4c0c3f91372 0x225c3c48d3f1712 0x220416a82cd1756) (w 0x29ec5f287a5133e 0x38c07287ef0fce 0xbf46ae8b090fd2 0xd7c4dc82670832))) (q (q (w 0xc6466d89d49523 0xa5c14382f705aa 0x1fbc0df87a50f32 0xd7c1338b471562) (w 0x251c3e08e6499b7 0x37a267fc7d90fbe 0x286e25d8c251436 0x357625b84a513a9)) (q (w 0x24d20eec1dd12dd 0x1ea20c4c3f90312 0x22bc1af89350caa 0x358e2fe84f50f53) (w 0x78c14b87270f39 0x99c35782d90832 0x1cdc6d841e385fa 0x78c35782d90832))))) (q (q (q (q (w 0x24c448082a511d2 0x28cc58241e39372 0x16a458e472784ce 0x246449089270d2e) (w 0x1d0c1e883d50ab6 0x392424e8e47125e 0x4342898a090a8a 0x24cc16c890103ba)) (q (w 0x1c9c453819103c6 0x26e449888f911d2 0xa94070891d0832 0x24661858abe8e6f) (w 0x49c519c4010fe9 0x342c45d823f0a8e 0x2d0c4934abf8322 0xe3c3ef85ad1042))) (q (q (w 0xe3e2aa83411576 0x172c1c785e51241 0x391c29c861b0c9e 0x382408b8abf093a) (w 0x24640fd84191c96 0x24740c885131822 0x181c1e7438f9176 0x92c11583eb0782)) (q (w 0x1ac43c387cb19ce 0x2cfc2ba8735067a 0x32466184330d9a 0x1e7442389f510ea) (w 0x1e5c3cc89970e8a 0x39469b8a5113da 0x156c490848501c6 0x7ec0fe838f125e)))) (q (q (q (w 0x7742898c111232 0x24cc16c88bb1202 0x229c0c8826703c6 0x23e415288e90e4e) (w 0x247420c89b91262 0x339c49741dd8e6e 0x13bc39e85a91b96 0x24f46fb892706b2)) (q (w 0x24844558b4708a2 0x1d0c49980c109fe 0x390c474801b015a 0x240420c80e101e2) (w 0x78e25689b905b2 0x8ae49980ad0a9d 0x2f427f86c91241 0x23a45278743114e))) (q (q (w 0xb644808419054a 0x78c25685251372 0x163c1ed8d40871f 0x154408d81db0b26) (w 0x2f40c086970b52 0x23a44c08743124e 0x268c49088a7054a 0xe3c49783f91cf6)) (q (w 0x10bc23d81e30456 0xb6448084190892 0x78e25685251372 0x8ae546896b18d1) (w 0x24c447c81e303b9 0x78e186829e83bb 0x7741c7c31512dd 0xf06203854a83bb)))))) (q (q (q (q (q (w 0x23a21e7c5050fe9 0xacc0ee448581e2 0x13fe1a08c8083bb 0x317a2a7c9e11849) (w 0x49c0a8455b8a26 0x1b262fe88e48c0f 0x34b239bc77b1a79 0x319a1b1c36506c6)) (q (w 0x227c4ed474587aa 0xd8415b489f8d92 0x395a455cd3115c6 0xc9a10ac2151c06) (w 0x18143b689819c36 0x37dc68f872f0496 0x251c4258a85118e 0x1f7c16b87b70f4a))) (q (q (w 0x32040d587e30fb2 0xd0420c89e9086e 0x2e3a3b6c2fd04ce 0x2bc443149ed82fa) (w 0x2bc600f837a94a3 0x1f7c16a87c10332 0x99c4f484371902 0x13e435a88ae8333)) (q (w 0x39407181991a7e 0xd7c2fe87e91a9a 0x38f25c7c2fd0832 0x252c4b48c678ef2) (w 0xa241a1878f0e66 0x339e17e826713d2 0x1e72020c04106f9 0xffc31d454f8a9e)))) (q (q (q (w 0xa7466182869b63 0x1e0c3ea82f7059a 0x278471687d3070a 0x99c0ee86c70832) (w 0x18da14ec54d1372 0x114417b85791af2 0x211c14b8bab0532 0x13bc14e879d0fce)) (q (w 0x26e4133841909e6 0x10cc35c8556853b 0x14a416687a70c7a 0xc9c19083970a56) (w 0x252c42587ad133e 0xe5e13382970f42 0xbdc17d8dbd13a9 0x27844cf8e11072e))) (q (q (w 0x35e443c439784ce 0xbd417b82fb0e12 0xe5c3ce8847052e 0x13bc14e89270d2e) (w 0x1b1c20c84ed09e6 0x77449986bb1202 0xc9a14ec9b904ce 0x1fd21cbc17d04a2)) (q (w 0x127410a452b8bda 0x212c6128abb114e 0x1e743d089e1133e 0x424721829710ba) (w 0x1b1c20c80e10206 0x99c45d890103ba 0x278c0c582fd1372 0x1d1c1904109923a))))) (q (q (q (q (w 0x224c04780a4842b 0x1fd410a824704a2 0x8fc140853f024e 0xe8c1cc8b450236) (w 0x10dc3fc80bd072a 0x24044cf89431576 0xd0448e818b1176 0xfcc1c24215826e)) (q (w 0x1db457185579986 0xa5c6fb86c90896 0x1e743de87e71052 0x13b427d84f9042a) (w 0x99c48086c70832 0x4244f182fd1372 0x1c3c499871d125e 0x24740ee84d912de))) (q (q (w 0x92c30289808d73 0x21fc68f87b71096 0xbf44df8a571106 0x2aea3a3c7350ede) (w 0x4dc4cf82150706 0x1e7443d8e3c842b 0x1d1c35a82150f07 0x1ccc3fd85370ef2)) (q (w 0x2f40648cc30236 0x227c07280e30eda 0x1b1c20c86b910ba 0xbf44dc82671202) (w 0x24bc08489e30316 0x25bc38789330e3a 0x24740ee84d9026e 0x350440f89268213)))) (q (q (q (w 0x13b428887ed1136 0x224c712825107fa 0x18c03581db1206 0x1640f280690226) (w 0x24bc45d84490212 0x24cc4b782fd0e3a 0x278c0ee891d0e1e 0x31c16b8c808213)) (q (w 0x10641a08109114e 0x26e44f1826712de 0xe6437386348213 0x10cc16a87d31b9e) (w 0x37bc69c883b070a 0x37dc2288cc30902 0x252c4258a7b0f5a 0x106414b87a10f46))) (q (q (w 0xbf413381dd0d8e 0x267c4f084f909f6 0x18d20edc9b90182 0x1b9c10ac3770f7e) (w 0x10cc3e983a30732 0x330c69f81a3070a 0x10640ed80e50896 0x267c27c84fb04ce)) (q (w 0x8520edc9b90182 0xe1421983a30732 0x35340728cc31a7e 0x3040ed835f0bfa) (w 0x13ec17e89b90832 0x1fe20edc99f09f2 0x76c21b8435067a 0x7743638419133e)))))))))) (q (q (q (q (q (w 0x66210ac4f909f6 0x112c69f83770aae 0x1f9c14b88c71bee 0x13e410a879d0f7a) (w 0x26e4133841909f6 0x212c686419985fa 0x2a1471e8d1f10fe 0x856399877905fa)) (q (w 0x212c1bf8dfd0c79 0xe6410a87a10f82 0x38ac1c284330746 0x1d2c661899f04ce) (w 0x8521ccc0c90e5e 0xe641f5835b14fe 0x217407180e50832 0x1e0c4dc80c905fa))) (q (q (w 0x1ccc3a387790d6a 0x3944dc82670192 0xbf45e3885d01c6 0x1b5c6d242158832) (w 0xdc2b685bf0ae2 0x16a410a8ce7034e 0x38c5e389270aa2 0x13640cc885d01ca)) (q (w 0x26e420c842f026e 0xbf438e892f1202 0x1c3c499818b12de 0x2484344891d13c6) (w 0x10d2084c1dd0212 0x231c6fb8d3f094e 0x252c4a383c913ea 0x3094640878f0f2e)))) (q (q (q (w 0x42445380c705ae 0x1c74499892f05fa 0x77420c891d0e1e 0x278c133896f1202) (w 0x27b444941099372 0x319a1ccc05900d6 0x6ac3d289690e66 0x10dc4f487e30fb2)) (q (w 0xe6408d80bd130e 0x229c0c089010682 0x13d417e8419149e 0x395407180e501c2) (w 0xcec63d89e8894f 0x397c2b581a703c2 0x17842d889270aa2 0x129c4908a910d12))) (q (q (w 0x1b9472a872b01c2 0x11ec157890103ba 0x11240c0842f0a4a 0x278c0848a4f114e) (w 0xabe20c89b912de 0x2aec15b80e512f1 0x3862253c3410832 0x1de414e824b19fe)) (q (w 0x2b8c39985750896 0x251c3e08e111bee 0x1f643ef87a50f32 0x106427984a70fc6) (w 0x3041fc82671202 0x24f2253c9b90192 0x46c070897917e2 0x240405e84a70732))))) (q (q (w 0x26e452788a70302 0xa5a29bc3410832 0x99c225829d062e 0x38c6e2429d9372) (w 0x2b8c14e893d0a5a 0x1f044038df71a62 0x267c0d587a5128e 0x27a43f187d90fbe)) (q (w 0xd0429b84371902 0x26e413389010832 0x2124219429d87f2 0x13bc27984191a7e) (w 0x5378182 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,6287759922768338584462920419164164),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,981902380337037398),(20,515044718053547161499015979150),(24,98967322140813),(27,73753035317191154599231637),(32,12101532530699875442695),(36,999917878961578119),(38,8191336257911895941255),(55,15385147562957692182545),(75,67102983767830900373586054),(86,4686035998007800537143),(87,1062178850868946647605405974547),(91,100067639189659),(92,116010960257179),(101,215421516141055859897210675204),(109,136349441753140),(111,954862087519248519),(115,243207025671061508),(124,117110270566547),(126,100616589467780),(131,9187550532977523703905),(132,636376139828978503962359160917),(143,11363649242107861958661),(148,8892267485169968095374),(149,66196437058138960729112723),(156,31435465893740974772355080),(171,262468981064678267941168398340),(196,34155954870293305429254226),(204,126472415604351082470788792236385031776498359191658524),(205,1324114368627269638),(206,218259904036963),(207,108312969494662),(209,224307217989731),(210,77078356124915427704283293),(214,1315106069726666756),(220,810742502202318980),(225,13503584177088541343790),(226,7305698876042572267655),(231,609136625549358428175966994566),(232,1035927981531660455),(233,1035927981128999046),(234,1035927981531652230),(237,312051884103992549661156448983944556311493019911512085),(238,9297920179767735935061),(241,9076622340865188479126),(246,1769972931565568044),(249,633898146676441616215547707565),(251,14966907031),(253,102266259734690),(256,114859759342597481028755488),(261,8855301943827497287845),(263,16711598134),(264,9445818464106941382829),(266,11601929382714764379216438517805316718442976608277),(267,1067452079008948356),(275,13503521126143398363185),(277,314474552489432276284576596023),(279,999885439275024526),(287,549711874340253388804092772500),(305,314470019275912684102266372134),(310,38387453497858540018556983),(312,7748447747163028619411),(314,9371810785588281720979),(315,837769598330101906),(317,20272836556412256590050347215369969684),(318,9408979023553500029150),(319,8458066893528130193255825274339381),(321,11363464595622852853780),(326,73753182904656193364926645),(328,1153060606586691772),(334,22655684089162254211119174427680550117348523647031),(337,2039862),(343,636376139829073080654582440021),(347,462801633332184016474644802299873380966406),(348,15053110685878018875453),(350,126941712344346214680379418),(355,13429788191944442740780),(368,1866112920293351043608965686657036),(375,1135012671898681500),(376,9408961004756541432034),(377,1153058410315186389),(387,105015642783906),(388,1148553160883421371),(399,11400380605617169367072),(402,29319845686888028388589600),(405,32039855016569794759639046),(408,68629366581368887409045734018735620146),(409,887298196832829572),(410,896305396087570564),(411,950348591616016516),(412,15436906723),(425,125358554316997),(426,116561924366468),(427,125358017388676),(433,2150190460839210870385628521054212),(436,999917878962151559),(438,126458200178887),(439,19647332212727234408218646),(440,126457663250566),(441,126458200121478),(442,33618619160509313803676794328218914862757011005462),(449,12839492374438441771036),(450,15053020595190753755202),(452,923326993851793540),(455,193),(456,9445872508950864920789),(457,119860593524899),(459,11806425167262682431505),(460,614069341656303638322883362881),(466,810733703222796349),(476,1080994217999040653),(479,13577312604388730724423),(480,77380144799410672119685280),(481,13208337187768711651407),(484,1860056472676393039),(486,9445872513900344999997),(487,9408956494009484296396),(521,131956429430928),(522,1071984270166769830),(534,981902380739747986),(543,990910679573102740),(547,77380587570808037050065044),(554,73753035317191154129739940),(555,311994441502547770308997775426),(556,35893476405906341103971200473248530449),(558,999917878962077846),(561,309521886228293921513503588400),(575,3791298203677352377755461649332632496630046726),(576,262470492369558261266127536146),(577,1531276106215890964),(578,16644235318),(580,1153061709319749815),(586,9371954918370892693659),(587,8191327264454791561351),(588,68010194893611054185111712),(595,185591070417873809355562698684386996687870996433526805),(604,20937491106743615037808528242502025245),(607,59157704398011392666285937046048768028),(626,1135030266232471708),(629,1585320401456857105),(639,30528513261090075635499028),(640,936835043887792261),(661,9335169524312118608078),(667,3791270980755711986139945874007016852705943558),(679,11474257655553352679453),(681,1144046262788145326),(685,9445881507354093748381),(690,881445952805698018997334089749),(695,1062977070777794724),(698,1823994134176776196),(702,13208422760010325221414),(703,13208337187768711176199),(706,633902378359595183829352505478),(707,37782916814591228576940092),(708,9002984003701568995476),(712,9408979025203169960124),(714,76473745654667421699965096),(735,9335097462319832735908),(737,1135039063399170220),(738,631419243840446821342454792354),(739,38386973832974677137858589),(740,1144052860663316666),(749,13429734148748914294828),(750,13429788193594314162220),(751,13503584176538181550126),(757,626473226892776360596723966005),(762,631425893781212124466986320044),(763,8744770122914773704864),(764,9298023808193998979227),(768,18777597050402363529304283675741339692),(771,8117553768722064375948),(775,9335097462319832473769),(776,8560320698775009263749),(777,1612345298226176038),(782,1153061708514443439),(788,1080995317645164718),(789,3800484194429753286741),(792,940872213290266487855325290545),(800,42374274372414038500186952163359170708),(806,41875144472763756836151099224833032332),(816,37782326446705681365180436),(866,314470321470415540720478142508),(868,108203546837467972772864087),(871,63140865368410444705342629295335899156),(873,562996686222671901),(877,9445872508951535780027),(879,1153060608667254972),(881,9408812373322977894598),(888,520002970203373534781682071319324047876102),(890,999917878962200759),(898,1153061708313116862),(899,131401304367238),(906,3800484190580992409622),(915,37782068178780599597047837),(919,1751936540138848260),(920,32644834516288610958344200),(921,1769950938648330244),(922,1787965337157812228),(923,89162190343223924555874370),(924,1751958533056086060),(925,124826092160020613624643610),(926,1842008532686258180),(927,126034501659974905484714052),(928,15385147558008749203476),(929,4612100396326377136148),(930,5192928283521914457929043303710929),(931,778599036321160868816906763380874402638097148778947592196),(932,38388006895679902000398401),(935,3350793),(936,3481873),(937,14352044320389790793794),(939,3252501),(940,3318037),(941,3350805),(942,2629943),(943,130881604994736979389620253),(944,3350807),(945,3318043),(946,2629917),(947,1860053722890649650),(948,3514653),(949,3547421),(950,11601929379992173238266984359545587548059613962260),(953,3252517),(955,3350821),(957,3252519),(959,3350823),(960,14499618272979467206722),(962,1783483730447679532),(963,1819512527466643500),(964,1842030525603495980),(966,2271773491464582780496249394085892),(968,37781330218940160975093792),(969,9187541525778134745284),(972,3547445),(973,1441240395807178812),(975,3137847),(978,3547447),(979,14942340130748496445506),(980,314470926191642830307068665938),(981,92368775725188),(987,3547457),(988,138554573168781),(992,3481929),(993,3514697),(995,126035128804232467466305562),(996,886458763938104537795170590758),(997,14610298737421724516418),(998,981901280825409620),(999,1134987379439861884),(1000,122105418783589787358388268),(1003,631424986976067851716553605270),(1005,4612235505416387600413),(1006,38386973855493776128655380),(1008,9445818464106941358256),(1010,9445881518900173889726),(1012,38387232159450403762200638),(1016,1134992872366907445),(1017,51177427936563469212387987540404125700),(1018,136354073264332),(1019,20605184107796781495978786224519790620),(1020,2515281263158786803703400460992540),(1023,5675149824730061154319902150311986266295368766875746078703622),(1024,1950141655940522034),(1025,34156139369260889183625233),(1030,124825649627337670324174870),(1031,77380587633871627382128813),(1033,633901773896676373164203933900),(1034,5192923329948036532075826305982661),(1035,633901773527669425848832401556),(1036,117109263868038),(1038,257517825333508018466520743943),(1040,3481957),(1043,3383655),(1045,3449191),(1046,3481959),(1047,7748766872050630666602952947974206),(1054,14462814868921438027822),(1055,13577366650332836798481),(1060,1182081069105538065314697414972581916512002054),(1061,3481969),(1062,119998505593084561080893444),(1065,3121473),(1066,77380144799411771899838671),(1067,9408924968811891458255),(1068,631425893449098665299034153170),(1069,1139534415213011092),(1070,38386863152510234679238678),(1071,19647258416744840498020384),(1072,7047444454062500708488),(1073,12101573076292473487368),(1074,31435650392705808942235656),(1075,15384967400829514850324),(1077,1026913082406740077),(1078,9445881522749001416894),(1083,3137877),(1092,67102983902946036691419280),(1094,8191075030989150511246),(1095,7674638264415596716168),(1096,14093884496544566927454),(1099,1720444883154198590),(1100,37783101282034714921107488),(1104,10805313564),(1106,5192928284427612473252007362953244),(1108,123314603042287727034376258),(1109,254448167070265264233288025384137845820324834609479733),(1111,38387896287282400838008919),(1112,111225344864159682825683021),(1113,139102919516317),(1114,968371786755506323),(1115,500916249433740747871160036878566971506754),(1116,1391662868097286164),(1118,4685909893919564873760),(1123,1396163717401862163),(1130,1040433780048076967),(1135,1121523316177813670),(1137,7383678546518012172228435154403396),(1138,13208364209916567396439),(1143,3121509),(1144,4990042280206309504228330138943636),(1145,37783433305411993916112928),(1146,9076811514592278274246),(1147,3468402264857574031380),(1149,1531277205727518788),(1150,12987079838376621506589),(1151,1062977070777794597),(1153,136349240836228),(1154,633902378470248625024578281678),(1157,69823657410009289765077124),(1161,31435650401713008196976648),(1162,1148557008301613246),(1164,9408839379524223475862),(1165,1148550411634647206),(1167,72544367756494956485935258),(1174,1153061708313141311),(1178,1540287703718486098),(1179,12618036870511105556559),(1180,126035018155287723565793317),(1181,1720444885033271358),(1182,1540282755446382614),(1183,6383316631413488566420),(1184,1720444882952806462),(1185,3416421),(1186,279807698323500494243930701892),(1187,3383639),(1188,1544791852162007108),(1189,3383607),(1190,3416445),(1191,37783101264017566625923104),(1192,9408956492909435797708),(1193,14093884496544566927422),(1194,1153061708313116883),(1195,1396161518378606614),(1196,13023973324872827199510),(1197,103670074941846170930438166),(1198,8191210140627239051399),(1199,1148557009912430812),(1200,9445881522748330311893),(1201,12544348973408069525524),(1202,9408852906269715611798),(1203,140202229817554),(1204,3383679),(1205,3137917),(1206,15237479035876493942822),(1207,64),(1208,13208364209916567396422),(1209,3416349),(1210,2892061),(1211,77380144799411771631329440),(1212,1182081069770233207701455519629856954443538454),(1213,2039872),(1214,31435281412781740535119879),(1215,9408979022454189686972),(1217,38388006954232195318456352),(1218,4685981958111478079520),(1219,3800484194429417725972),(1220,9335174030110970544343),(1221,9445854497302006997205),(1222,1482920),(1223,181),(1224,1013428673481703560),(1225,77380661380308377741394082),(1226,77078356174465470442569944),(1227,3449141),(1228,1445708813008764960),(1229,1148557009912316094),(1230,1400652473018236964),(1231,3416405),(1232,12581251477551507538007),(1233,29319661241973536102719517),(1234,8117553784115428565140),(1235,29319919527919614859722784),(1236,3514721),(1237,29319919527907518755242016),(1238,2629941),(1239,15827743316089871400992),(1240,13208440776058035019863),(1241,1535756613347213332),(1242,135255031472338),(1243,108211478896886720403791879),(1244,52),(1245,9445881522748867313852),(1246,29319919473864323226796064),(1247,14093884496543291547703),(1248,14093884498192558989367),(1249,3137857),(1250,9408979022453115945148),(1251,38387453479834795660148768),(1252,855770251199168654),(1253,1277980),(1254,92368976642100),(1255,3137905),(1256,9445872508951536042172),(1257,16980549716),(1258,262470492037476332793191841836),(1259,13134550210372348305444),(1260,972863841108033671),(1261,14093884491596093440062),(1262,9335025395928627650708),(1263,13171484235866900856880),(1264,3416373),(1265,1384502),(1266,9445872508949925167261),(1267,2793781),(1268,25692699239113973116993556),(1269,267426484283635825972804730948),(1271,7748434238013413949587),(1272,887303695062114436),(1273,29319845709414273399390228),(1274,3514709),(1275,1391659019605147668),(1276,8302007697010540576904),(1277,1013428677844189334),(1278,17047691390),(1279,8458396230616527526634116325482564),(1280,9335052421375286984858),(1281,77380587521269540660576461),(1282,136354408882380),(1283,1148557008301629628),(1284,1153061707440652496),(1285,1835104),(1286,8191340745016902598798),(1287,9445746394416664543327),(1288,1153060608667254963),(1289,115465033918152339079282710),(1290,38388007008281438160666684),(1291,703187724824897537175839735820),(1292,29319919505397767626555414),(1293,37782916742518788984291357),(1294,1391681012522254396),(1295,14020097521897922011165),(1296,314474552304843223513463930918),(1297,1445688469291941908),(1298,9445746394417134698656),(1299,16711860310),(1300,77380144799408473029337248),(1301,77379554476576516559077533),(1302,14020088513050473963580),(1303,11437553318590417354790),(1304,1855518784765788192),(1305,9150670551779823460556),(1306,38385793119740276106379296),(1307,38388006873149807692054560),(1308,9076811516241478590614),(1309,16711843924),(1310,628941247698974383220416757902),(1311,19647258416744840497987604),(1312,37783433282875301464260644),(1313,1387154318989631508),(1314,2271904730338006202848682145497134),(1315,3449175),(1316,3137879),(1317,126457663250575),(1318,3449161),(1319,29319587441478195374104605),(1320,279805884528857123838264246280),(1321,31435650401713008331194376),(1322,9445881522749001547998),(1323,38387896201690914952200230),(1324,1724948484660625468),(1325,13208440776058035019846),(1326,5111771407403501709985383521550468),(1327,4612235510912603635741),(1328,37783433305410893599178784),(1329,1387141674270367780),(1330,13134635782615975370788),(1331,12618144956902162448454),(1332,2793801),(1333,31435207625812043773804564),(1334,14094708658021262041135),(1335,34897276695312468453238693811207806528288683573292),(1336,9445881516150522306705),(1337,1396149973036736550),(1338,1139514621251829917),(1339,38387896215219308503482400),(1340,628940642424331266672850813070),(1341,3514711),(1342,626464157218722869561577939092),(1344,9445872513900143747260),(1345,1270046982634954773),(1346,11437553318590417379366),(1347,77380587521266241387331744),(1348,76473634987712128990462130),(1349,12544222866021097578525),(1350,1711437685778513980),(1351,37782916796576829731733536),(1353,1589806406750928928),(1354,29319919527907518889558048),(1355,1067447680156934276),(1356,117661570228358),(1357,1540282755446382662),(1358,7564052382712339865754),(1359,19647332235247982129479712),(1360,19647332235247982129446932),(1361,9224493560170953719986),(1362,62870636617056572025143429),(1363,8191210148874247389329),(1364,14020088513048594620445),(1365,5192928282312693481398185753854097),(1366,37783433354935644885319712),(1367,12987016787981905797152),(1368,26297162157928486757777430),(1369,314474553079777614694311190581),(1370,38388006967726499579748405),(1371,12987016787982039916561),(1372,1531279404817883156),(1373,1531279404817883218),(1374,37783433323425292444385340),(1375,5192910949640395843681497461735572),(1376,1139529467276443805),(1377,9408965512753543889007),(1378,1531332181376016466),(1379,15385147574503101579341),(1380,1950092727203282982),(1381,1135026966690889852),(1382,8117414171977224265868),(1383,14020097521898996146236),(1384,208915598762076),(1385,972895730905170070),(1386,5172633493308612027649046307143830),(1387,4612194975767178092576),(1388,15385147558010427047996),(1389,3023201),(1390,279807093712985204193264795680),(1391,31435650392705809076748320),(1392,34155881083315910609518624),(1393,12101573074642400837702),(1394,9224371956933029675165),(1395,1148538865957093533),(1396,73753035317191154129543332),(1397,29319587432472643843104788),(1398,34155733486841473364394004),(1399,309519165813126866775497556036),(1400,12101532525202183069701),(1401,67404108418090684514402440),(1402,66497856775238581375606917),(1403,1711436584052031547),(1404,1531332180906229780),(1405,1720444882952634419),(1406,12544222866021097775172),(1407,11602029736067659083385934140875356967766721724422),(1408,34155881083312062117453853),(1409,74962477686172243348209766),(1410,12544348966810663952413),(1411,9445881522749001547966),(1412,12618144956902162473030),(1413,38388006873149807557795872),(1414,1720444882952527919),(1415,1540278906014556182),(1416,117661570228391),(1417,8117414157133615890579),(1418,15790975927630359339028),(1419,8449599696438547349637),(1420,1144031964371361887),(1421,1720444884026400827),(1422,9076870068535266418886),(1423,633902378211998707192077582498),(1424,594278926303732229409510375560),(1425,1445708812874547232),(1426,1950094376940470304),(1427,34155733495849772264980502),(1428,15200626079025605509190),(1429,7674566190327676371077),(1430,77380661402821424854696098),(1431,16913473660),(1432,594278926303732231058777817224),(1433,307042983687519092713074475052),(1434,5192923331761572848961158962184408),(1435,77380144848956864486310063),(1436,9408979023553701462238),(1437,311992929976338370547801489474),(1438,9408979020803647135934),(1439,1711436584052072507),(1440,1148557009912258735),(1441,13134568226422474448964),(1443,1540287703248683030),(1444,881516070503235683983752314957),(1445,13208337187768912502791),(1446,3969995471897891329294467802600914741323513924),(1447,7748752081750438496603893685411872),(1448,940942028867007175288410374204),(1449,1004420926618452022),(1450,9076766462650871070886),(1451,5172638446277990141194655717916862),(1452,972895727079120967),(1453,1720444884026376251),(1454,5111771402567281864138860839272596),(1455,77380661434359820882550991),(1456,77380661434358721370620077),(1457,8892262985418631422092),(1458,2271899778577775274351287710793772),(1459,15053047628335000698926),(1460,1139547059999326365),(1461,626471413061253001856599474333),(1462,1860056473280430142),(1463,1139548711078707404),(1464,9408839397120100843670),(1465,623994625845600194305648066696),(1466,38388006895683750760775712),(1467,1026940575633998021),(1468,604183655986736918782690312340),(1469,9408961006405741690977),(1470,633902378211985201893505482950),(1471,77380661402831873436385442),(1472,122408425186410819356295234),(1473,1121517267924459668),(1474,1400689310483333182),(1475,1148557009912430780),(1476,123314344747336099095494722),(1477,12987070831177568526368),(1478,12987070831177568362525),(1479,11601929382714764521208161023838434249372525305876),(1480,609136625549340423124380074134),(1481,1032479775865302696979031826500),(1482,19647332235249081641205782),(1483,1589821251701473300),(1484,29319919527918515347783700),(1485,1080995317645164735),(1486,66498483964537087903039633),(1487,66498484090639526938181777),(1488,9445881522748665798861),(1489,1148557009711145135),(1490,6493974569610130817159),(1491,13134644787616005505101),(1492,130307430326404),(1493,11437445232199360462895),(1494,11437445226701466550279),(1495,7674638256168252850309),(1496,1117012568382750917),(1497,1148538315999994054),(1498,14020088513050138124341),(1499,131407076188294),(1500,1585329197751713884),(1501,119989687923298944350830596),(1502,9187451443338951557268),(1503,11275526276),(1504,5071211541165059919798140304507026),(1505,9335065929974743072916),(1506,9445872513900143747292),(1508,1044961020786016365),(1509,77380144830940816776732848),(1510,756690505009897493),(1511,29319919527919614859411478),(1512,1540298698834763798),(1513,29319919505398867809271830),(1514,118208775512118),(1515,9076798002144061571255),(1516,38388006895683748747452445),(1517,37782510954696409440813088),(1518,111225344855152483302244369),(1519,63638818702590945100217602004863827974),(1520,9187514495383337353363),(1521,92369111359625),(1522,71946493676246669305866396131615981574),(1523,279807698175895011507852148768),(1524,309514329740872988338164072470),(1525,76473782561666368001245357),(1526,4605276765716465124106420426129301742576713772),(1527,92369514045574),(1529,628924319453546936595252944961),(1530,1121526065091354820),(1531,9076770979996407218326),(1532,1540287703718486038),(1533,1121527164602982497),(1534,9445872506202488479932),(1535,267426484283635822124312592404),(1536,57128128270896396512624776),(1537,13134590746619634556964),(1538,29319919527921814218211350),(1539,67),(1540,1387141674270367764),(1541,9003002018649834406021),(1542,9187469459386929922181),(1543,1535760461839351828),(1544,9445881505701805949078),(1545,15237582615368918777926),(1546,8302034753247350751377),(1547,76473450434700800018350225),(1548,8301967182757513920662),(1549,9445881521099398504670),(1550,17114521813),(1551,72844237712862870622011528),(1552,9445881514501254799550),(1553,1148550411231887568),(1554,11363577191111095369757),(1555,8523368657784919343254),(1556,1153061708313141438),(1557,1153061708514320574),(1558,9335178530960543547549),(1559,14564368470),(1560,1544768760739938326),(1561,9335065929974743187604),(1562,1950091627557437460),(1563,1148557009912340655),(1564,77379554490087314904318097),(1565,9076770979996205965462),(1566,1121518367436087446),(1567,36875853429412795251048468),(1568,9335174015816044224660),(1569,9445854496202495418584),(1570,9335174021313602404500),(1571,9002984002601856114836),(1572,9408960992110882447510),(1573,19647332235249081641074710),(1574,309504657153557798708773650454),(1575,1914087020935282696),(1576,9445854496203099398360),(1577,9445854496202428293336),(1578,9076798002144061571207),(1579,1080994217999245484),(1580,1121518367436087431),(1581,9076838537839242788999),(1582,9187577559523157352663),(1583,9445746397716005191837),(1584,71637304344289428509073540),(1585,348491185613331859818718580726797480648852),(1586,633902378359595187678180262094),(1588,115457101809195093984813111),(1589,1387190602873348146),(1590,139102651064477),(1591,1130525566757953671),(1592,9335065933273747882177),(1593,15385134050509878386741),(1594,1855516035382657060),(1595,77380661308244735987212496),(1596,9003002018649833898131),(1598,1148557009375518910),(1599,9003051565391419875492),(1600,25692699239116721896177684),(1601,1153061706366836926),(1602,9445872510601273245907),(1603,9445872495206566863053),(1604,19647332203721134262427668),(1605,1153045214430691536),(1606,8302034751047790600349),(1607,11437553318590417379350),(1608,13577312605488242237457),(1609,9076798003793396162695),(1610,38387453493361538668937248),(1611,72845344589573134576918664),(1612,9445818463007429746864),(1613,1148557009375387823),(1614,11806353092076257116189),(1615,609136020754362200886062203014),(1616,1108005919353659542),(1617,9076798003793396162710),(1618,61149619874779626261293144548225712176),(1619,6653264243308130712326950823182404),(1620,7932955736241568268438),(1621,1148557009375502556),(1622,1116979029653635204),(1623,9335065929974743187652),(1624,1148557009039925461),(1625,1148518522240155798),(1626,11806479192865823432736),(1627,38388006895667805359087654),(1628,5192923329041194566386265514852509),(1629,9408911461862038323398),(1630,9408924972660920205478),(1631,604186074354943536044875022504),(1632,594282856124500891624589729940),(1633,15089819494550180372486),(1634,15385147560759206117436),(1635,67103426489689768914469006),(1636,119989023840511190087385094),(1637,633901773896676362166604251298),(1638,15385147558008279416877),(1639,131957436235919),(1640,37783433305411992103944221),(1641,13134550210374361849892),(1642,8892344050210917433480),(1643,5192923328738667914020240177209492),(1644,4686022490505305563183),(1645,84566322326384458705697630267523030282030819741712404),(1646,631423777755100336306609701014),(1647,38388006954236044213231703),(1648,1585320401322909713),(1649,131406002446470),(1650,74357498236005668575559814),(1651,11601806712279461648071058906392451135682327494662),(1652,1148554810352263394),(1653,67103426624814250410000526),(1654,263407994123709837068228209976017072538662900454580268),(1655,9261364524271848161428),(1656,7674633757517434462344),(1657,9445746396616225054880),(1658,15385156568508619440178),(1659,140204444410066),(1660,116561924366501),(1661,1396163716931960851),(1662,7424129475846127265390361259204661),(1663,56660493513272687749864098435200204855),(1664,4888652519339961606468618897391751),(1665,1148555359436914863),(1666,7708197100478707265419444872511524),(1667,9408979025203304448222),(1668,76473782561670216627486877),(1669,77380144799411770892746909),(1670,13577312602188096593959),(1671,38385793119740276307787798),(1672,1720444884026613847),(1673,1013429776952729733),(1674,140204712927415),(1675,77380587633871626845257901),(1676,633901773896676373163666931885),(1677,1022438075987951764),(1678,136349979156614),(1679,30830043577577798159613956),(1680,12876304794493026664514),(1681,2150098843603384418180325745795078),(1682,1747451633954234372),(1683,1148557009912447198),(1684,314470926191642827008533577776),(1685,13577312605488242499632),(1686,262470492037476332790507159556),(1687,63639366426696328461942222926344003650),(1689,562997787881807901),(1690,8744747577974843482260),(1691,6247229765882061438279230744051718),(1693,864795044384989340),(1694,119687567288493311217205314),(1695,262470492295739758674184388614),(1697,77380587593330983257538729),(1698,5111761501465224958596606862622853),(1699,2150158273491163044391432973639684),(1700,14093884498193834369086),(1701,75264118773202451481403598),(1703,12101532543345400348740),(1704,9445881521099197178046),(1705,9003074085041039228965),(1706,15385134050510213890067),(1707,12617996332616565317651),(1708,8191336262859966857351),(1709,462799306899207946952516221462738133770261),(1710,2535563671855448907461402672087084),(1711,9335065929974877429893),(1712,13208422760010325221463),(1713,38387564205356127261220946),(1714,15089914069593136472110),(1715,15237582618667923464254),(1716,1391648023146627120),(1717,122060287959238),(1718,136904097587398),(1719,1652879341253935148),(1720,126457663250599),(1721,21104030009139818081447655068085469228),(1722,12987079847173117673559),(1723,41875732791398606323322789417916661956),(1724,2292182188181463838263381710028846),(1725,37783433354955438108090450),(1726,1531279404348096532),(1727,11806776463426780045344),(1728,14647106653327127003140),(1729,14093884498193834369118),(1730,11806479219254303899693),(1731,13577312605488242360365),(1732,122105677222655503525879852),(1733,12986944723789992796192),(1734,32040297616812779986280454),(1735,555401969594952438438998576675246869856304),(1736,1441256888481579040),(1737,1477237858758156356),(1738,14905541226988472623148),(1739,945894393560867997995703517246),(1740,15385147574503235821645),(1741,8117540287059636330629),(1742,135256373731543),(1743,8449599696438547423365),(1744,972863841108107399),(1745,13208620918393929523270),(1747,119989097627488584571437060),(1748,119687567144360528807575596),(1749,9408979023552627589310),(1750,1531279404482338836),(1751,14020088513049668362285),(1752,111225344864159682556985361),(1753,1711436585125814331),(1754,111230030337156604477898832),(1755,14093884496544365289527),(1756,77380661375792682278305936),(1759,11363649248705133256724),(1760,9445881522748665929948),(1763,8276168942867201469388755357417534),(1764,7305658333200229924999),(1766,1148550411634647238),(1767,13429788191944442880044),(1768,119688268305299409180672066),(1770,12617964804669589348371),(1771,9408979015306290380975),(1772,9003096605238333579460),(1773,76473302878739515617616004),(1774,1535784103621312534),(1776,119860593524904),(1777,1148522920823586978),(1778,67103426701361150826791047),(1779,59243416400319521383055493),(1780,14020088505352482988085),(1781,114859316620739711664037924),(1782,1531274456545771597),(1783,435612606965043340591911241923478046261254),(1784,14905446628856040955950),(1785,756690507694350397),(1786,3813849393540736296073494223545724861287546884),(1787,1540278906819895303),(1788,13134550211474074664996),(1789,633902377990552182424973082774),(1791,10804756496),(1792,11275608092),(1793,344402312522002174164126464620489035808901),(1794,6494042131851214160008),(1795,614085967227608350223437561992),(1796,1085469776657326242),(1797,626464157218677832465591206033),(1800,11363649248705133297709),(1801,631425892895399069774253310100),(1802,5172640916414822477991840629104788),(1806,17614319690375003757757909580850020358),(1807,1324114369768120326),(1808,93702598165064096694820870),(1809,1878056575655624724),(1811,14093884496544566591535),(1812,8191345248616529952915),(1814,126034354081518715711144013),(1815,11363685274753373192237),(1816,520012275326686678888104799910442517905468),(1817,77380144799411771899764896),(1818,9335137992517053178016),(1819,549700692219197857197966205078),(1821,2150175606465433851065698460647442),(1822,63476925073653995207123740383540322310),(1823,13023910283276955811888),(1824,136349576478852),(1825,16644235396),(1826,74357830281905344559308966),(1827,1117016417478754461),(1830,1117016417277452433),(1831,1117016417613070540),(1832,168797668312490710580357389383408701423644),(1833,140204377366732),(1834,38386973832974677137874966),(1836,42540468498611221044171734610185199638),(1838,9335178533710396661980),(1839,76473561187226685007012004),(1840,9335119980315284979874),(1841,8191151602079091572878),(1843,3023169),(1844,1589826199973699666),(1845,1873531533537984534),(1846,2515296122367639844610651296153604),(1847,8191210140627708829838),(1848,1013431426018943123),(1849,1661864000788758560),(1850,38387564205352828055183428),(1851,14093884496541143916583),(1852,61146779975913701523868611845883478020),(1854,77078171576400550393643165),(1855,11806425149670294937632),(1856,77078245480477032680243375),(1857,9408961008055076266200),(1858,9445872500154973225117),(1859,32644834507279763912695890),(1860,9408979015306290381007),(1861,5030641765663610884336349172392007),(1862,1148554259522642124),(1863,9445881521099398504543),(1864,5132071149981424160061994871103650),(1866,250089580634885929502739955717),(1868,38388006850642805812371511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506472,get4 s2506472 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506472 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fac55887c10081 0x3242020cdf706c2 0x1743d2884b19fa 0x4e43f187df19fe) (w 0x212429b88430e96 0x104661872f1a7e 0x13cc1fc82670832 0x26e406480c109de)) (q (w 0x1645c481388a6f 0x39408d8cc31a7e 0x2f4060853701c2 0x13cc1fc89b90832) (w 0xbec0cd413989de 0xcc414b82990ef2 0x1f6467f82cd0f4a 0x1b1c21b8c810fc6))) (q (q (w 0x26e4133804103ba 0x29ec1ba43318832 0x1e843d185cb1096 0x15442d48e210ad6) (w 0x1e9c493877b1082 0xcf469f8cdb1a7a 0x106402083310676 0xfe44dc82671202)) (q (w 0x13cc0ee89210d12 0x34fc535433189de 0xcc407280e30896 0x240427984ef0272) (w 0x26e452788a70302 0xcc614e83f90832 0xc64255849f0ffd 0x201414b85330a5a)))) (q (q (q (w 0x1043f789470f4a 0xfe41338419127a 0x200a1bac9b90182 0x224c19d84311792) (w 0x7940f0806b0732 0x2f41ba80e10236 0x293c45381811202 0x248420c89b913c6)) (q (w 0xa1c18c853283c3 0x1e943cc8805052e 0x99c49e87ef128e 0x251c7458a9a8633) (w 0xe643ec81a70236 0x11ec20c843713d2 0x14de21784490a4a 0xa1c14482d50359))) (q (q (w 0x2a6c71d84348aaf 0x1e3c3cb894713ea 0xd0c39787710aae 0x38407280e30a6e) (w 0x1a2419881e10632 0x24bc1fc829d1242 0x60415789330e1a 0x1494527847b114e)) (q (w 0x77420c842f0212 0x99c224896f1202 0x10d2084c9b913c6 0x267c61284371ca2) (w 0xd1c70e41e193c2 0x10d43fb8450855f 0x267c53d8c25086e 0xa5c3ce87a313c2))))) (q (q (q (q (w 0x21ea18cc2670832 0x33f431a433199ea 0x1cfc2a6879d108e 0xe142e7834713d6) (w 0x14de4218b891152 0x330c39e83491d29 0x201c67682968d73 0x267c16a82cd0f4a)) (q (w 0x99c21b8c810fc6 0x96c12a81fa8daf 0x1f642bc8c128dcf 0x34bc21986ef1c7a) (w 0x1594190473f8832 0x88c3db89430bba 0x347c441887b03d2 0x12ac5c487e91c7a))) (q (q (w 0x1b1c20c8a850e7e 0x330c41d82fd03ba 0x395407287330ef2 0x15964dc80c10192) (w 0x10cc58484ab1b8d 0x1e944cf8a7b1106 0x1cfe20c879d0f46 0x159444b887711f5)) (q (w 0x39466182fd0e7e 0x24f22b2c9b91caa 0x26641cb47839862 0x38f23dfc3ff02fa) (w 0x25a458486ef0af2 0x1e9454287d3928e 0x1f4a3eac811100a 0x1e943998a850ef2)))) (q (q (q (w 0x27a43f187d90356 0x39417e8419086e 0x2bfa3e9ce5501c6 0xabc32e865904f6) (w 0x388c3f3427b84d6 0x11fa157c419127a 0x26e420c8abb0706 0x249c6ee81dd0d8e)) (q (w 0x77420c89331c2a 0x247427688bb1202 0x9446874383914e 0x1954140805d1c62) (w 0x2aec5a484bf06fe 0x38b43e087ad1106 0x252c3d2899f1286 0xe1414b879d0f42))) (q (q (w 0xe0c27d84f905fa 0x1cbc3fd88430e96 0x23a413380411986 0x151c1f38341054a) (w 0x32445384d90322 0x106405e80c1018e 0x24040ee86c71372 0x10648e84ed0212)) (q (w 0x13e417e81e11cd5 0x786133841909f6 0xa5c5a382f51149 0x1f6416587a5128e) (w 0xd0421b8c810fc6 0xe0e1338419026e 0x11fe45382d709fd 0x99c0f089330706)))))) (q (q (q (q (q (w 0x106402082a511d2 0x24040ee86c71372 0x1fd2020c4ed0212 0x39e20f0c4c509aa) (w 0x24cc4978a850d92 0x2afc3d28827109e 0x1f143dd87c31c26 0x23a41f380e506ee)) (q (w 0x64415283410a8e 0x31c06488a709b2 0x22ec48080bd0182 0xe0e22580e109da) (w 0x1f0445384d9194d 0x10dc64087df05ae 0x99c1a084bf923a 0xe0c0c582a511d2))) (q (q (w 0x24744b780410896 0x4240ee89b90832 0x3964497404189da 0x1aec4808979094e) (w 0x13d4499848911d2 0x26e4276810903ba 0x7041b28ab08707 0x396436b892e894f)) (q (w 0x240420c834112f2 0x1aec27784f30706 0x13d4499848911d2 0x26e4276810903ba) (w 0x25c45d581c28707 0x24cc4978c1b124e 0x1f643d288270a6e 0xe141a384330fc6)))) (q (q (q (w 0x99c48088431712 0x112c07280e30d72 0x1224474896f0706 0x13cc27789330d76) (w 0x1064276804109ea 0x42448081dd1372 0x323c15288e88083 0x24cc49e87ef0f4a)) (q (w 0xe0e4dc80410387 0x1e0c39a81a91b51 0x249c133881d0e2a 0x190470a88e90442) (w 0x10641a08383054a 0x2f402088bb1202 0x77426c80c90182 0x26e406388a70322))) (q (q (w 0x70c4dc4383923a 0x1041c185130387 0x25bc02082af123a 0x26e40638214855f) (w 0xe1467a87e6842b 0x15341af87e91536 0xe542f38cb9124e 0x38d455f85070fea)) (q (w 0x3946618215125e 0xa94474826705fa 0x22ec48084191266 0x136405e80410212) (w 0x31c453819103ba 0x26e448e82af01c2 0x38445d8e128707 0xe0c4b745378322))))) (q (q (q (q (w 0x2f406388a70a6e 0xabc48e81dd1372 0x2ffc32a86f08707 0x1e1c3bc85cb1756) (w 0x25a439985750dbe 0x6ac16582cd0f4a 0x32043f187d90352 0xbf4133843713d2)) (q (w 0x247448084d90682 0x1cf46e38a9a8d73 0xd1c1a4894712d2 0xb5c6128c810f1e) (w 0x39407186b9114e 0xa94474826705fa 0x7744dc84191266 0xabc02081091202))) (q (q (w 0x345448e43478706 0x3a121a4c1dd068e 0x11fc2898537022e 0xd1c1a488e904ce) (w 0x4240ee89b90832 0x25bc1c182af123a 0x171c0c088a6855f 0x9445ee43479266)) (q (w 0x29d42708cd68693 0x31f443686231ca6 0x129c49386971aa2 0x2f406080c90aea) (w 0x1aec45d89010832 0xae449c438384ce 0x23dc1438289086e 0x38443c387890706)))) (q (q (q (w 0xbec3cc899f0302 0x1fbc3f382f505ee 0x293c49e8783114e 0x1b9415288e904ce) (w 0x1b1c4dc84190386 0x25bc2aa810903ba 0x15920e1c2af0082 0x1ac70342b98682)) (q (w 0xbf415c87bf1126 0x10bc05e834713c6 0x38429289010892 0x1f4a15cc9b91266) (w 0x26e44f183478682 0xae615c89331202 0x11ec1a083990235 0x1f421c1c525085e))) (q (q (w 0xc44583439985ee 0xe0a23fc6970c46 0x60422480bd01c2 0xe0e4dc80c7114e) (w 0xb2c60d89e51ca5 0xd044c38c81124e 0x24bc2b2c6bb0832 0x229c133810903ba)) (q (w 0x1ae620c89b9149e 0x1124217847b0539 0x1b944f186b90a4a 0x70c4b783830572) (w 0x1512020c041055e 0x64427684d9021a 0x2afc0ed892e8387 0x13640e18c8f0f3a))))))) (q (q (q (q (q (q (w 0x240415288e909da 0x10405e80c7114e 0x76e4dc81dd0212 0x70c0ed8e131265) (w 0x2f406388a70322 0x42445d81dd1372 0xbf418c41c3923a 0xc446dc41db89f2)) (q (w 0x1b643208e030bda 0x136406a85471b82 0xa7603486bb0d12 0x120c21a83c50971) (w 0x1e5c4a389f508a2 0xabe4538c250f1e 0x240420c8e43053a 0x99c276891d1176))) (q (q (w 0x76c0c58933090a 0x248448086c7090a 0x29d44e242b9923a 0x3044157831989b2) (w 0x99c0ed89330316 0x10640e182b913c6 0x22ec48086c71372 0x10449086890212)) (q (w 0x70e276891d03ba 0x38d472e840716dd 0x24cc0cc892e855f 0x229c26c8537157e) (w 0x13b448080bd018e 0x10448e89e301c2 0x70c4dc81dd0212 0x37ec35d8d168333)))) (q (q (q (w 0x127427d8d431266 0x27d424184351a7e 0x15d43ba85570f2e 0x66425f833b0686) (w 0x99c07280e30316 0x70c070844b13c6 0x24044dc841909da 0x248434481091176)) (q (w 0x66648e81dd0082 0x144c721829d114d 0x1e644998c250316 0x24f43c187ef05fa) (w 0x70e13388bb01c2 0x144c4538c110631 0x1e644998c250316 0x24f43c187ef05fa))) (q (q (w 0x382214ec2671176 0xabc72e86530d7e 0xabe45d85b10bc2 0x6644f189010429) (w 0x32041658158842b 0xae61aa833b0066 0x69c2df80370ae2 0x249c67385510b52)) (q (w 0x240420c842f171e 0x99c0ee89210d12 0xcec64043839372 0x16a40d382d70ae2) (w 0x249c67388a70aa2 0x24bc10a8b8f0706 0x99c4808419055e 0xa740c580e301ca))))) (q (q (q (q (w 0x278c344891d0386 0x26e402089210332 0x309210ac1dd0212 0x136445380c71172) (w 0x86c6fd429d893a 0x1aec28989c50db2 0xa7415782151266 0x278c13381c30316)) (q (w 0x22ec4dc84190332 0x10449086890212 0x6664b7891d03ba 0x1c1433886271cf9) (w 0x17b453a83110e06 0x1a2445d86d90dba 0x69472f41c38d76 0x1aec344861b1502))) (q (q (w 0x69409c892e834b 0x240472181b3021a 0x138426687f50302 0x229c02089210386) (w 0x24cc24488e9149e 0x13b408481dd09ea 0x4e620c89b90332 0x29d40fd85ef1375)) (q (w 0x8563448c111232 0x1b5c18b87771b1d 0x212c14b82870aae 0x1f7c49787a50f32) (w 0x6cc21a81a50fc6 0x38472181390036 0x138426687f5042a 0x229c0c081c3093a)))) (q (q (q (w 0x12244748267149e 0x13d427984ef1266 0x7744dc841909da 0x248408488bb1202) (w 0x26fa09cc1990082 0x274435682cb17be 0x69617e8267178a 0x112421780bd1c0d)) (q (w 0x229c0c08525062f 0x1ac0708419149e 0x69449787bf1126 0x248472a80e501c6) (w 0x77448081090082 0xbf44dc81990272 0x694497838313c6 0x2484084890103ba))) (q (q (w 0x229c0c081390082 0x38c0728419149e 0x278c0cc89b91caa 0x29d47048b36834b) (w 0x382464c438385d2 0x16c42f083830db6 0x3840c083168707 0x224c03585251caa)) (q (w 0x24841c1892f0f7e 0x4e445d81090082 0x138426687f505fa 0x293c45381dd034a) (w 0x6644f189b90832 0x14b41fb8bec862f 0x25a440382d5112e 0x1f8c3ec899f17ca)))))) (q (q (q (q (q (w 0xe0c4978317086a 0x127427084cd0fea 0xbf407280e3034a 0x22ec48081dd1caa) (w 0x4e402089210212 0x278c52788a704ce 0x69620c89b90332 0x70c36c85ed1ca5)) (q (w 0x23da0e1c6bb0d12 0xe0c070892f06ea 0x133472987f5042a 0x24cc0e1849d09c2) (w 0x293c4538181034a 0x26e420c813913c6 0x42445d890103ba 0x25bc0cc80411242))) (q (q (w 0x7e00f828a8083 0x323a084c36106ed 0x37dc07287ef0f4a 0x66623c85488273) (w 0xada0d2c5fd0f51 0x1fac4cf87c10212 0x4261a084190fce 0xd0c1a0873d0345)) (q (w 0xd1a0d1cc81187e 0x1ab45a641dd89ea 0x8564cf894304fe 0x20a4571862f12e1) (w 0x15345ff82150f7a 0x17ec683427f8682 0x20a454d88e509da 0x15341a082150fce)))) (q (q (q (w 0xd7c34786830832 0x2dc0918bc0862f 0x15341a08214868f 0xdd60038354842b) (w 0x10da241c0e5094d 0x27d453384351c76 0x10643c78797128e 0x12264d98434890b)) (q (w 0x18941ef83e314f1 0x90c51e88de894f 0x12e62a9823d0482 0x35d225fce690a59) (w 0x330c4cf8b89100e 0x4245338361056e 0xd0420c83f91cea 0x10644d084348a6f))) (q (q (w 0x190615488c08c5f 0x1aec38083df10d9 0x12e625384b88d73 0x6e2364cce3039d) (w 0x2440fd46d78426 0x15ac6ed85708db7 0x168449746f18d12 0x1442c947019242)) (q (w 0x1c56311858e80a3 0x358a3a5c8070a59 0x1a2449047a98b3e 0x1f4e2cf892e8fa3) (w 0x1a5c0fd88d50e29 0x1fa626686dc8e2b 0x7ea3f6c5e903f5 0x11fc2f487f78616))))) (q (q (q (q (w 0x223a3fdcb8718fa 0x20c3fa47ff84b2 0x200e0a98159024e 0x15b240ec9c315f5) (w 0x19bc5408cbf0426 0x1c642f086890cda 0xbe4362466f8b5e 0x378a40fc6ed0dd2)) (q (w 0x6ec20a48438616 0x1bbc1ac8a2f0bf6 0x251c4b48a6715f6 0x13d43f187d90f4a) (w 0x5d46c8484985fa 0x16ac23c8c4290ef 0x15b41488cf890f3 0x1a0c54086750f26))) (q (q (w 0xa462d785e10e32 0xef436e86bd1bc1 0x39455d82b7093a 0x1fec46e8e551092) (w 0x234c38c868313ca 0x22541a088c5115a 0x23044b78419149e 0x1cfc51742b78552)) (q (w 0x39540728cc31a3e 0x30446e8b1905fa 0x32041108ba30192 0x1a4415b82cb14ea) (w 0x22b446984490aee 0x22541338341118a 0x23044b78419149e 0x299c46e42b78552)))) (q (q (q (w 0xd7c10a83170fce 0xc5e34184190b3a 0xc5c46885ab056d 0x13b40cc42b78e32) (w 0xddc226818b07ce 0xd7c10a87bd0fce 0x233443c88d10b3a 0x1a0c20c8341056e)) (q (w 0x5aa10ac8bf0e32 0x187c04a864907a6 0x13842668a751bc2 0x23345278895029a) (w 0x230408c8479021a 0x19bc14882a90d56 0x233c2f085af0b2a 0x1c6445f88ad042a))) (q (q (w 0x25bc20c842f0d06 0xa4627d87f8842b 0x2c1a10ac21511b1 0x277c60142b78c52) (w 0x1cfe2838de08c3f 0x1b623fcc6bf1cc1 0x37823fdc5ed09c2 0x12e45fd48798a32)) (q (w 0x223e00386c88973 0x252244dc47f14e9 0x6241af89350862 0x1b7244fc3f90832) (w 0x22b4296849d1136 0xd04455489b8d76 0x267c1fc84190b42 0x22964048a4d100e)))))))) (q (q (q (q (q (q (q (w 0x188c6f08a750fd1 0x233c5fd87fb0c42 0x234c341889b114a 0x225435d88c5115a) (w 0x1fa64b783f91346 0x17fc44dc26913a9 0x18d41438221049e 0x172c1658a750c7a)) (q (w 0x1b6436e87991096 0x12ac24f87ef0fd6 0x24d42cf889f093a 0x10643f488d10312) (w 0x231445688d30d06 0xfe44d188950d76 0xc5c46847e992de 0x17bc6f088cf0c42))) (q (q (w 0x332c2c88b87099a 0x266c1208b2d14ea 0x22543f484ed1a0e 0xfe435d868f1346) (w 0x25bc45688d711ba 0xeac40943178d06 0x11e40c8854a8fd3 0x1b743fc86de913f)) (q (w 0x11e42ad47f994ea 0x1ae415b48a989b2 0x22ae15f82ec856f 0x144c50487451a0d) (w 0x1a0c61b83188e8b 0x99c27f4319915a 0xaa462988c1119e 0xc6444a82d708f2)))) (q (q (q (w 0x23344b786830832 0xc6423c87448633 0x1a3c35d8317119a 0x1fa436c431991ba) (w 0x31c454889489ff 0xc5c46e88cd0632 0xc6635683cc862f 0x29d40fd85f30dbd)) (q (w 0x72e0e581e2879b 0x240f1c3550de1 0x1fa61338c248e8b 0xd6c1f583c91651) (w 0x1e6408f805c9153 0xfc3f1874f04f6 0x10dc55b8b89127a 0x2294454810914a2))) (q (q (w 0x13d420c85a10682 0x426317849f07f2 0xaa408681190971 0x42408cc8cf18a6) (w 0x1b9418a8449119a 0x9ee46b88c511a6 0x23042cc876d119d 0x11e41548c4318a6)) (q (w 0x1a0c2bb827b0a4a 0x25bc18b88d7118a 0x9fc5c7864084f7 0x9ec468835f0b3e) (w 0x231446986830832 0x9ee4b7831711ae 0x46413fc5a10a6d 0x1b9418a8449119a))))) (q (q (q (q (w 0x46646b88c511a6 0xd043c1803f12f9 0xbf435684ed0e8e 0x15142cc88cf04ce) (w 0x310c62988c1166a 0x11e415484d90322 0x10642bb81190a4a 0x25bc46b88c50d06)) (q (w 0x31c44a80c10192 0x13b423c8e848233 0x167c6b181a5119a 0x31c44a811911a2) (w 0x106418b88d704f6 0x9ee0708e548233 0x12e218bce670641 0x380415488c104f6))) (q (q (w 0x23744b783150892 0x92c6f8427b919a 0x233c13d88d08973 0x171c2d0859f0a6f) (w 0x1c2c46e871b119a 0x18be4b7811911ae 0x18bc0848d630a6d 0x171c46288d30832)) (q (w 0x233438588dd12de 0x42646b81190e36 0x233c13d87a911a1 0x23342e3810904fe) (w 0x234c46288d711ba 0x106408c871b0e16 0x42610a88bf12de 0x26f208cc5ff0c01)))) (q (q (q (w 0x35457a421582fa 0x9fe40e8aa084f7 0xf3a29bc10911b1 0x17b466587030d72) (w 0x22ec4e286d91a76 0xf3e38786bb0d12 0xa1a0e5c69f0395 0x1ebc4b489e115f6)) (q (w 0xa1a2e3c3210f5a 0x99c17e86019ad2 0x1a7e01989f08c5f 0x2dc22c8c6830b21) (w 0x11ac37a46b98a2a 0x1d1e2338d5e8deb 0x2d7a3a7c68518a5 0x1c5c538476d8e1e))) (q (q (w 0x1ea63448e5e8f07 0x55a3fdc6890ff5 0x11a46a54157865e 0x229634e8b90903b) (w 0x17d2057c26f015d 0x1a243fc426f8d06 0x198625d86608beb 0x3792240c32d0901)) (q (w 0x188425347f9801e 0x22a62dd8d78894f 0x4621b1c32d06c5 0x60411f41198b7a) (w 0x22e630c8d00847f 0x3882457c59f115d 0x167c0d240038006 0x9b6180826c834b)))))) (q (q (q (q (q (w 0x380a2cdc59b0c3d 0x1674472461f8016 0x2be21080ae91ab 0x38a23fcc38d0ff1) (w 0x8f445c48e5819e 0x187e0c1861e9173 0x23de4368dd71995 0x24e60bd84af0a69)) (q (w 0x2b22084c2ad0211 0x276c13188830cba 0x1afc3f642638bfa 0x197653a86dd0dbe) (w 0x31fa3f6c2b30211 0x212620c884915f2 0xd1a49ece8311b9 0xebc36c4347824e))) (q (q (w 0x19b433c829e9293 0x25c62838e4e8cf3 0x15924bcc2a50a6d 0x24bc35d870d1d1e) (w 0x24040ee85a11266 0x99c49585370082 0x23a448e8a4f114e 0x1064470896f12f2)) (q (w 0x187432e41dd8fda 0x7742ce89268acb 0x1fb449585370082 0x127433a86e083bb) (w 0x24bc3ee85e10f52 0x2124493859f06be 0xa1c14482cb034e 0x240472a80e3090a)))) (q (q (q (w 0x99c49580410b32 0x1fb4490868912de 0x17b454e856a890b 0x2da40a9465d8d12) (w 0xc24721862101aa 0xba432e8e531232 0x1a5c30783470e2a 0x1a240c088bb0aa2)) (q (w 0xe0c5b441538d76 0xd1e45d8cab0e1a 0x24cc0a989270fa6 0x229c0ee8921090a) (w 0x1124217891d149e 0x1042cc88e10832 0x23a4495896f0a6e 0x5520eec7ed12f2))) (q (q (w 0x305c09380d5010a 0x25c43fa85e9157e 0x323c4f286df01c2 0x1e9438e8e35114e) (w 0x1f8c49782cb05ae 0xd046be85a11902 0x62c49585370082 0x99c4b781dd053a)) (q (w 0x1fb4470897911d2 0x306c49743838832 0x144c2ce85a1124e 0xe0c49986bb0e1e) (w 0x1fb449585370082 0x1c74157438383ba 0xbf40ed885c890b 0x16fc01b82b883b7))))) (q (q (q (q (w 0x1544344842f18fe 0xcf427c8290806f 0x69c4f4848919ce 0x99c20c8137006e) (w 0x25bc0ed80e501c6 0xf244ea40378d8e 0x93c12586b50d6e 0x18bc0d1878f067a)) (q (w 0x229c16b8c251902 0x3942cf8927006e 0x1b1c49981db01c6 0x24ac02085991202) (w 0x2484242892f0a4a 0x99c4b7829d0706 0x1064470897911d2 0x1fb429b81dd0316))) (q (q (w 0x249c34b83ce806f 0xdc387859f0386 0xe0c4908485125e 0x99c0ee818b053a) (w 0x238420c897911d2 0x25bc29b8041062a 0x38da01bc7ed1256 0x23620d1c307154e)) (q (w 0xde3f680370556 0x5b20e1cd6f0bbd 0x9fc19141db824e 0x42608488d883bb) (w 0x5f41ff8b23072d 0x14841888e8084ff 0xa76032811a8523 0x25da155ce6314f1)))) (q (q (q (w 0xae626a81e112e2 0x152c2a2840712e1 0x157a15cc18b0572 0x2e145d543079152) (w 0x31421c1c2fd0c16 0x1a3c4ca43978e32 0x1f5429943c98d06 0x1e221e7c17d07f6)) (q (w 0x224a242c24f0496 0x15d4035877d079e 0xbf407080e50236 0xf3e48084f51caa) (w 0x11fc7298a7513c9 0x24842ce89271836 0x24cc35d870d068e 0x2f44f18181079e))) (q (q (w 0x424020896f1176 0x112423d891d1256 0x229c06480c1085e 0x26e43f68037018e) (w 0x54c1e78932868f 0x2f415289e30302 0x11ec48e859912de 0x1684490842f0892)) (q (w 0xd1c497859f124e 0x30449581090082 0x238406388a70192 0x54e4c787ed006e) (w 0x25c449385e71971 0x4344908abf0b3a 0x22ec38e82b9055e 0x37ba157c4d90322))))))) (q (q (q (q (q (q (w 0x1e744a589e10f5a 0x99c68f8df1150a 0x88409c857505fa 0x249c2a8860f14fa) (w 0x24bc2d0859f1242 0x240405e8419055e 0x1042cc896f1176 0x64406480c11256)) (q (w 0x54c06388a709b2 0x1fb401b810913c6 0x10405e82ae8273 0x54c06388a71256) (w 0xabe3f680370212 0x154468c81f50e29 0x249c34487fb0bea 0x24bc2d0859f1242))) (q (q (w 0x24cc35d870f055e 0x1042cc88bb0272 0x229c26c892b0212 0x54c3f68037018e) (w 0xde4c787ed11c2 0x1c52020c2fd1181 0x1b72084ce0903e6 0x34da09cc6750cce)) (q (w 0x323a0a9c1eb059a 0x6ac3f941eb81c2 0x262a157cdbf0516 0x136c6f042b98e36) (w 0x38fc29943478992 0x34c21389dc879f 0x184401a843e88ff 0x203c4b0448986a2)))) (q (q (q (w 0x14ca29bc68b0d76 0x12e419345df969e 0x56225ccd950646 0x5c22f4c07301ba) (w 0xf4c052460b811e 0x1fd2307c08f02e2 0x7ea32ec4c909b6 0xfcc31a4235846a)) (q (w 0x1c561278d9487e7 0xaba30fc0670c3d 0xb6c3c342af9be2 0x1c5419447d3859e) (w 0x173c1f947158646 0x275a1f9cd11070a 0x1f560d5811f068a 0x23da3eec3a706ad))) (q (q (w 0x1aec34b870f0a26 0x1c540f48df08fdb 0x141c24d41e98972 0x1c560308dc88973) (w 0x1fce165831d1949 0x24ca407c0d31625 0xca23f6c8bb0fda 0x212616a828b03fe)) (q (w 0x13444e98c8f0fd9 0x18ba3f6c037121a 0x111a42ec2d5049e 0x1a2c4ee843f102a) (w 0x5c199481589be 0xd441a583930026 0x5c19b844491ef 0xe4c009800d16ee))))) (q (q (q (q (w 0xcb4197844c92ef 0x1af42128ae4865b 0x1d3c40b432f89be 0x284a4bcc71b08e6) (w 0xbf4647895b0f3e 0xe5c4bc497d89ea 0x349a4bcc68308e6 0x261e31089818a42)) (q (w 0xb6019802d013d 0xe9c1d58c850889 0x1d54066498f8d16 0x74397cc070e5e) (w 0x26562108d568eab 0x113a4d0c1831c15 0x39e39780e70842 0x150a4d1c2a511b1))) (q (q (w 0x344c4bb8b2b07c2 0x10fc1a6803306a2 0x25de23a8441084a 0x27a4d9c251110d) (w 0x302447449bb8112 0x1af421284b8937b 0x1adc15e8e4d023a 0x224c0f68089014a)) (q (w 0x91c128824f0ef2 0x2a1419082230336 0x27844cb894b0f5e 0x13442bb89bd0f1e) (w 0x99c01e892f1256 0xb5c49988e905fa 0x44c08789031396 0x2f406880d901ae)))) (q (q (q (w 0x46c0f28ce4857b 0x112419b81a10316 0x26420d0c67b0ce2 0x26420f2c47500d2) (w 0x109c0f281a100c6 0xad415e84751866 0x25c20d0c3151346 0x1c7c638854b190e)) (q (w 0x11d426888f9032e 0x39020cbc8e10342 0xc9a0d0c0d101b2 0x9441fe8d0f0fe6) (w 0x224c42587ad0b42 0x25dc3d0894b1242 0x240c3f682fd06a2 0x62c499892f11d2))) (q (q (w 0x2f0c07084d10d16 0x68461984270cee 0x65c4d180ef08ea 0x1c7c1a888168343) (w 0x109c5e188f91206 0x40c07784751866 0x247447081970342 0xcdc1998cae832f)) (q (w 0x4c00680170726 0x152c6798391080e 0x62c38e847509a2 0x2d9a0cbc1970343) (w 0x65c48e41e58f12 0xaf61ab8cae832f 0x152c59a8c870cee 0x1c6c06c810f0b4e)))))) (q (q (q (q (q (w 0x1a444bc82b909a2 0xff63458477072e 0x24340cbc1971416 0xdc0cb8a3b006e) (w 0x12e601181ac832f 0x1c7e16580bd1811 0x183c0b4849502e1 0x10943404495811a)) (q (w 0x9be455826e8c1f 0x332a3f6c61b1301 0x10f23f9c6bb0622 0x1a2c36c8c0d1752) (w 0x19b433886a312ef 0x204c1d8843e8d47 0x204e35d868b12c2 0x18724bcc5051835))) (q (q (w 0xdcc1f249818a42 0x1a2c60582bc86e7 0x261c2da42bd89a2 0xf9634782b305e6) (w 0x27442ca86750519 0xa362d785e1178a 0xaf22cac2cb18d5 0x19dc65742bd8cee)) (q (w 0x13fc64382bc930f 0xae215ec4d10d16 0x318c62242b98cda 0x264623984d10d16) (w 0x2ff436e8569130d 0xcda2b4c4d10d16 0x15a415c43938726 0x11cc268868b0dba)))) (q (q (q (w 0x235c2cf88d08573 0x261e2878e888ad3 0x1fde61589810fed 0xa243cc52110f1) (w 0x14d24c0c1ef04b2 0x268e1f889978966 0xa24dec08f0051 0x7ea014c0a30432)) (q (w 0x265439749c384b2 0x22bc32b81a4938b 0xc8c1278398834b 0xfdc4cb48af8652) (w 0x130669084c0932f 0x274626f8cc11859 0x177e4b489470bbd 0x1cba4c0c08d1301))) (q (q (w 0xbec73f49d7804a 0x1f4e3d388af0fa6 0x24924eec0e31b4d 0x36d2492c5bd11aa) (w 0x20f24efc5bb0b7a 0x23543098781045a 0x10846ea4781924a 0x8402e874d0e66)) (q (w 0xd7c4db837706fa 0x37c44574021980e 0x265c3e9437d8f4e 0x15963868564907b) (w 0x3782492cd1b0ad5 0x1fcc48a49978802 0x109457347f38e1e 0x255e4ab8b46922b))))) (q (q (q (q (w 0x1e142ba89dd1759 0x1baa4dbc2f70732 0x17f441389691ac2 0x54e134815293d3) (w 0x27ae2c68b110b1d 0x1cba0fcc1f905d9 0x11dc1e449ed8156 0x236415888c293e3)) (q (w 0xbf416b8a949417 0x2c6446e889502f6 0x5ec54f4a13919a 0x11245094a3b85ae) (w 0x1a8c560849d117e 0x11dc4f882f30ce2 0x2372351ca0b11b2 0x293e46b89f1834a))) (q (q (w 0x112446688d11632 0x1a8c46c870b0e32 0x1a8c32088d88d47 0x2e843f68de08d47) (w 0x1c6423b83910e32 0x1fb635185b70b6a 0xcc620f8331112d 0x6ac19f83bd1a8d)) (q (w 0x179c2b08b431bc2 0xcfe2a688d30b96 0x112424e84df1425 0x1b7c2ca84468ac3) (w 0x206c198833f0ac2 0xbf44be8d670f1e 0x2c6446788dd0a9a 0x99c22488cd11a2)))) (q (q (q (w 0xe442cc88bf180e 0x16dc2da871908ee 0x23043f68a0b0d46 0xcc635185b70552) (w 0x94e12987390f15 0x11d426882bd1915 0xcfc38d88d8867f 0xcc64c683310342)) (q (w 0x25a41918319137d 0xbf440888050f6e 0x17ec27683ce8633 0x1a5c35d8d5110da) (w 0x16ac34882f2867f 0xe4646c87190662 0xf3e0bd817d1109 0x235c1fc89b3067d))) (q (q (w 0xcdc13789bb079e 0x36406b810f0226 0x204c4bb83b901a2 0x1a2c4b0853709fe) (w 0x11dc1568391062a 0x236434882f30b32 0x9be46686bb0662 0x7e219fc3e5068d)) (q (w 0x1b74409826f01ae 0x1a2c35d833f0a6e 0x11dc1568391062a 0x35c40a41f991b2) (w 0x7e60fc88dc84df 0x14ca137c47704dd 0xfe40bd85610632 0x22fc46b88951182))))))))) (q (q (q (q (q (q (q (q (w 0x9bc372868b0552 0x7e427a88d90722 0x23720fcc8cd131a 0x9be15480418082) (w 0x14cc40887b70646 0x112458c817b05ae 0x33aa18cc8d707f2 0x18944be852301c2)) (q (w 0x41c46082410486 0xba453a86a70552 0x19ec2128e0113a2 0x35c560847f0cee) (w 0x22fc46e8319112a 0x1c2c1988449115a 0xe4446682ad08ee 0x7e650588d903f2))) (q (q (w 0x23640fc83fd0661 0x1adc18086ec83f3 0x7b416682848633 0x66c68f87790356) (w 0x231c14b80e51c22 0x99c3d2879914e6 0x162c1ed86288663 0x19dc33c8465047a)) (q (w 0x8f634d87030e0a 0xcfe2d083411725 0x14e41c8c49109c5 0x29c0ac814f0752) (w 0x24a41fc89de8773 0xa9e15388d2879f 0xf96211846708b5 0x2c72153c2a71255)))) (q (q (q (w 0x19a422d43fd8c2e 0x12465218434888f 0x1cba153c2a711cd 0x1cd43e58dd10952) (w 0x18c437544a9980e 0x1e3c3cc896910ea 0x1abc13382870c5e 0x2a7c2a88d528a47)) (q (w 0x28b409d85cb119e 0x15863578a8d176a 0x2a1471380451a3d 0x21a43d28969191e) (w 0x2fc061856110ea 0x1abc55988d10a46 0x1c4c39088dd11ae 0x301c46d8895119a))) (q (q (w 0x1fc435386a50566 0x23322b0c9b904ce 0xacc2b080411d06 0xaa435386a50d52) (w 0x158615482b31182 0x22622c5c3a10bb5 0x303c5824595896a 0x1c3c48245b7818e)) (q (w 0x189673386388bb7 0x1314318c18b0a89 0x1a8e62a83708d37 0x23a4133854f191d) (w 0xc4e12083128a9f 0x274a14fc055053d 0x249a352c917006e 0x250c5a146a9834a))))) (q (q (q (q (w 0x1cbe1a08b428d6f 0x1de646480371195 0x6600c80370f99 0x30e23c5c4091bc1) (w 0x140c34d47ed8a12 0x111e33184468fe3 0x204e27b86030ddd 0x353a40ac4cb1229)) (q (w 0xd9c65d486d8b3e 0xe645ca48858c42 0x1a642858daa912f 0x1b8435d872a917f) (w 0x15448d48e78dbe 0x16b474840559b9a 0x39e4e280e6920b 0x245619a833708b5))) (q (q (w 0xb1a494c2b30f55 0x22c24b0c7891076 0x13d40d243f787ee 0x25de5b687ac9163) (w 0x2c9a4c6c5a70ae1 0x1c8462849c586be 0x15c410b879293bf 0x24a210bc5af0d0a)) (q (w 0x2e008800b002a 0x11405580251a3d 0x5616c83208023 0xade347870b056d) (w 0x3232005c00b1175 0x10242a145718812 0x10fc24e86d08f27 0xdda509c33b0aba)))) (q (q (q (w 0x33021e1c3c306ba 0x13844bf86e10bda 0x304064800494a3 0xf8c66e4a6784ce) (w 0x29ae0b8869907ba 0x5aa538c0c11991 0x25e22e809707ba 0x34aa53fc3d106e1)) (q (w 0xcfc3a54a819ce6 0x14b23a5c3f9095a 0xc045ad4a91972e 0x2a76269843e8603) (w 0x151251cc50b1471 0x130c2a24aa78752 0x2ade21189b49563 0x27ee23780f313f5))) (q (q (w 0x240a55fc4711205 0x147c2324ac18d26 0x2b8e25286cc9593 0x1182572c2671899) (w 0x2c19b833501e6 0x14b219acac1157e 0x13cc4ea4abf895a 0x35da560c4b10942)) (q (w 0x2a72573c68708ee 0x24a44814a9d88ea 0x14440c587f89253 0x2bd62818c548a23) (w 0x1b0436181091975 0x306c30a85ad0cea 0x1b0430741098e2e 0x10cc534886c8c1f)))))) (q (q (q (q (q (w 0x1c3c34d4a698832 0x195c32a8e8695f7 0x2c16389855a95ff 0x2c264f0894d1bd5) (w 0x2b022dbc2e50b6d 0x14d4299822505ee 0x2652560c3290646 0x205a39bc0030e6e)) (q (w 0x14d240bc4731322 0xff24c8c3f10962 0xf5c04e43fd86ce 0x2c244034b11814e) (w 0x2a7e16c8a9e9627 0x286258ec24d0731 0x37a250cc4f307d2 0xf6447b4b2390ea))) (q (q (w 0x108c48584610916 0xf7c22d4b278d3a 0x73a2c6c69d0b1a 0x132c006405180a2) (w 0x133c1e04b2989ba 0xb9c2ea86d0966b 0x23960c088e485cf 0x17e60a885f902b1)) (q (w 0x2cde16f81770651 0x2632281c5031945 0x11024c6c6850aa2 0xd446f34b458996) (w 0x2a7606b8a9c9693 0x28f424a82331b91 0x1d7c4034a3d8112 0x1a0c3e8475f9022)))) (q (q (q (w 0x27041e586ea8fa3 0x2fc02289690952 0x312c25e87ad004a 0x2c2c1918a9f1542) (w 0xbf43578267146a 0x24fc0dc44bd85be 0x2c2e27a8b74927f 0xe961d28a591381)) (q (w 0x29a52cc0d50235 0x2bfc6bd402f805e 0x2d3e23886aa969b 0x2d6c32b8ded13a9) (w 0x20144cf896912a6 0x14d4127824b100e 0x13dc45e859f17ce 0x22f61fc85fd192a))) (q (q (w 0x242c07f80fb1229 0x1e9441587c8922b 0x250c4718d7c8f93 0x199c67448e3933e) (w 0x3cc232495398a2 0x2d9e4ee8d3c96bf 0x41e34787e5020d 0x1bac44187c910f9)) (q (w 0x1f96092814e8f93 0x2cc22f84930d01 0x2d434040b18162 0x1104221848f164e) (w 0x1a7434684230162 0x1a741fe40b38aa2 0xff62f18dd8816b 0x24059449391ee))))) (q (q (q (q (w 0x2ecc64983708013 0xe9c34683568bc7 0x2f5a593c43f0882 0x3cc6514b6d8d42) (w 0x247e48f870896df 0x118a371c9550dc5 0xf4437144638b9a 0x11c45b7495587aa)) (q (w 0x108c22d4b6f8d26 0x20ba5b8c69308d2 0x20be2fe882712d2 0x35aa08cc1190af5) (w 0x15fc5d6457b89da 0x176e28585da8aff 0x2ce2040c0810775 0x186c28d8b398d32))) (q (q (w 0x2bf619e8afc96eb 0x26ea05ac5a50169 0x86404349bb80be 0x8661b58c26810f) (w 0x182449a8d810f95 0x3646cd4b8589ea 0x173435b8846971f 0x27e235bc59d107e)) (q (w 0x132c30349f981ae 0x2e4604480a28c0f 0x2e825c9c6c118c9 0x90452a4b958e1a) (w 0x2e5e35d87031996 0x150a5d0c68b0e1a 0x2a2a1dbc3ad076e 0x20443cc80c71486)))) (q (q (q (w 0x8d2521c807133e 0x25345a842c5858a 0x18d44238a8b9286 0x154a5a8c5cd0b42) (w 0xecc1aa4ba98482 0x13d42ef4bad8066 0xafc10682348bbf 0x1e062bb8780846b)) (q (w 0x2e125d9c17b19a1 0x114c1a2841f1696 0x20ac5d38563126a 0x21ec43e8943148e) (w 0x337c1af854d09ea 0xd145784b4b8b3a 0x2e9c022841f170a 0x184c49a88d508a6))) (q (q (w 0x13d41af8b4b0b3a 0x2934523887b1286 0xd162a6887d1056 0x19fc1ac8da316a9) (w 0x184e080845f08ba 0x236246ac4291511 0x1b822d4c5a90b4e 0x183c0094a8989b6)) (q (w 0x31c330460f8c42 0x23dc2b546618da6 0x16de20c85b695e3 0x238449886d3114d) (w 0xaa446c46d3921a 0x2bc63468af091c3 0x245a470c2a511c1 0x26325a5c90d006e))))))) (q (q (q (q (q (q (w 0x154447b8af118c2 0x29244df4b558b4e 0x12943e34a499536 0x133c6f047c78836) (w 0xe6c4ea4b858986 0xca419186d1044a 0x28e21cdc201167e 0x387c14c4a398d32)) (q (w 0x8143654bc1852e 0x1fd25e1c2dd0642 0x5ba261c4c3099e 0x1a0c3524bc7824a) (w 0xe5e34183968d4b 0x2bea4a9c71112a5 0x145c5b74afb8a0a 0x9ee0c7827a96df))) (q (q (w 0xae24c7c3a9131d 0x1c345b042b98e36 0x2bd62148af496c3 0x255240bc71b102d) (w 0x11d44fc49558a36 0x1a2e3458a8893f3 0xf32544cab51565 0x1a1414643cd89c2)) (q (w 0x1fce33487f2851b 0x2582535c52114d5 0x19b448245bb8b76 0x258606e8b48920b) (w 0x24522c6c3670b19 0x146c37149158d3a 0x198617286608dc7 0x37ea0f2c5bd03c9)))) (q (q (q (w 0x60c0d14ab38016 0x27a62cf89e88347 0x2862528c6bb14a1 0xcb4426435b86b6) (w 0x213661d88f0865b 0xfca478cc0714cd 0x5ec41e43f38b42 0xe6e568839a907b)) (q (w 0x37a458485cb11fd 0xb644a6833b0862 0x17e4109815891ff 0x34d42fc40318062) (w 0x1b044bc4a198f72 0x13c50649798e2e 0x24a2506ca990026 0x49c0918a67801a))) (q (q (w 0x1c3c2238b96956b 0xfc46c54ad18a16 0x33341cc8a949693 0x32c2ba82d904ce) (w 0x38c4cf8433004e 0x2e645e7880701ca 0x32e25684191716 0x17e40ac82130075)) (q (w 0x2c125e4c3a9074e 0x317a582c4d308e6 0x142c62a4bd7898e 0x34c63c4bdd8d32) (w 0x2f9e2d78c5c81a7 0x28962868aa71449 0x2fb620185090a85 0x19b41c38c6f193d))))) (q (q (q (q (w 0x29d46164bf18cee 0x8a4118858097fb 0x8c60c081da8453 0x141c55845818a32) (w 0x2ffe4aa85489563 0x300e2a283a90a91 0x220a223c6a3088d 0x105c6db84611002)) (q (w 0x1a8e17e865f0cae 0x200609384c70935 0x73a454c8a90c69 0x2eac4db41cf9532) (w 0x1b04093891e936f 0x1c4430a8106923f 0x1b0428c8702820f 0x209c49b8780981f))) (q (q (w 0x2cbc4984c13928e 0x10540278244982f 0x1f3a027c5a5039a 0xcaa2d2c0f501da) (w 0x10ec21a841b083a 0x3b42158964886b 0xe8c0ab47cf88de 0xe8e1a0843b1afa)) (q (w 0xa5a4b2c251166d 0x2c3e4a58947161e 0x270a60dc34d087d 0x1a145f3425f84be) (w 0x111e33484469387 0x2e622c2c6a70b09 0x1d8c20d87c71506 0xb4416e8d950d8a)))) (q (q (q (w 0x2ecc53b8983100e 0xb46357852f11e6 0xb761c3838d09c5 0x1eb43da89a90bbd) (w 0x5ec16f85948837 0xb7c25a832489c7 0x201c5a4432582f6 0xd7456f4595958e)) (q (w 0x107c4d3435d87d2 0x209c3c0441f89de 0x36bc4778b428bbf 0x13d41a2881f0bb2) (w 0x2faa1a2c59d0d5e 0x1aec39645d98d12 0x207e1f485328f8f 0x13aa4c1c0d50539))) (q (q (w 0xe6c29a44eb82fa 0x16e21cdc4b505be 0x15ae2b585730366 0x27ba2dcc2fb0e71) (w 0x2d1c39b49ef8cd6 0x1cde4ee873d0842 0x2a5a1cdc17b0735 0x17cc473421d843a)) (q (w 0xad40348a589507 0x2e4a52cc0f3122a 0xf745254a97871a 0x103c1e987f887bb) (w 0x17c052809d075a 0x143c7194a4b8112 0xb5c18f8286958f 0x1c0a18fc0c704ce)))))) (q (q (q (q (q (w 0x280a56fc6970d82 0x1ac15a4a038e3a 0xbec6d44b938236 0x1dcc3ac80cd118e) (w 0x1d6601281ad0eea 0x2d923bac4cb1349 0x25424d2c9d50496 0x34449449518a36)) (q (w 0x2e662118c330e8e 0x862267c4cf1835 0x145454b4be781ea 0x28563578a1497d7) (w 0x29da613c779182d 0x29de27a8bcf0cae 0x39a400c5071001 0x145465140e7804a))) (q (q (w 0x12ec50e4bcf8d32 0x9ac6aa4a1d85ca 0x4ae139812a985b 0x9ce25684b51139) (w 0x170a44ec4b11ae5 0x1a144c6856d0696 0x30c60dc85a70aa2 0x30de1b580510431)) (q (w 0x30e600a88531769 0x30fe2a981ef197d 0xca2622c05302e1 0x2c4c29746258c4a) (w 0x76e28c81da9627 0x313638d846d0fe1 0x2ed2628c34f0019 0x141456f4c538cb2)))) (q (q (q (w 0x317e0c285f898bb 0x2d362e685a11699 0x1b8a630c4ad0832 0x152a371c62106ce) (w 0x12b45a64c638812 0x314e629828698cf 0x34125c3c5cb170d 0x31ae2e68943129a)) (q (w 0x31c626b84c70019 0x31e630b83670829 0x53a5e0c0e11781 0x85c52e43918722) (w 0x1c6c621421786aa 0xaec4ea4a5d8d06 0x260c02f83368577 0x23c6004c7b8236))) (q (q (w 0x11a421e4c018bf2 0x306a63fc6870846 0x3022594c00d1652 0x94410a4c1b85b2) (w 0x3941b08452842b 0x17342e989a488a7 0x269612786d1167e 0x312c550802513b9)) (q (w 0xb641338c07153e 0xc8411183309903 0x322e28f8914990b 0x25a42c785fb1b6d) (w 0x2a3451088690376 0x942ba4c8d8d5e 0x38441cc80e51927 0xa6467d8285050e))))) (q (q (q (q (w 0x301c3d2879914e6 0x12746464c9984ce 0x32965388d3c9947 0xa24478c04511e1) (w 0x1e943cc8c8f150a 0x155a144c26705fa 0x356c4b145579afa 0x21ec16c899f1caa)) (q (w 0x10646038c690456 0x1e7c6474ca7895a 0x118427680e10dde 0x220a3cfc2fd08b6) (w 0x23c46474caf8512 0x32dc54688750f4a 0xa5265cc2d905fa 0x23c6133829711e2))) (q (q (w 0x2a444088cbb8f4a 0x1bba548c3410a5a 0x32be48584ed195e 0x70a65fc2b31199) (w 0xc1a0e1c2fd05f6 0x195435a86050c06 0x301c4df86ef0632 0x1ebc4a187ad12d2)) (q (w 0x27f417e88c2860f 0x2a9c0cc4cc18546 0x18846104aa788f2 0x2594733883e9843) (w 0x62c5538de09993 0x1c4c62e8c210a26 0x13446f4c5d85ea 0x260c383404d9ab2)))) (q (q (q (w 0x3cc6458171000e 0x330462e88cc91bf 0x2a2a62ec2b10566 0x228a668c5cd0682) (w 0x2252451c907184a 0x1ebc4f088c9184a 0x43c4d98817064e 0x99c0ba81950322)) (q (w 0x1fb45128de099af 0x1de43178c4d1366 0xb5c38d842f018e 0x134415e854a99b7) (w 0xb2c4d98320857b 0x13b45438409060e 0x227c67985451bc2 0x336c62689cb09b2))) (q (q (w 0x233c46487790682 0x335c15e871b08f2 0x1d3c1cb89fd11ae 0x1c6c4dc8a5d0b32) (w 0x62183c2a308f2 0x340098017066a 0x1de200cc4d509a2 0x142c2a5810f102e)) (q (w 0x1a0c00c8b9709fe 0x1a4438d874f072e 0x11e457d86bb130e 0x121c39d4019860e) (w 0x43e1e581e5148a 0x33cc2a284070e7d 0x12744e58191113e 0x199c4648c8d0976)))))))) (q (q (q (q (q (q (w 0x254c4ef898b13fa 0xb6446b85ab0e42 0x11e4151869104ce 0x317465f8019165e) (w 0x7964dc82b30016 0x15b42b081910061 0x1a142a885a70e9e 0x2b3c2e5849d119e)) (q (w 0x1abc23c8bb50d9a 0x2cbc15689b905b2 0xa1471380108063 0x1e644b48c8f150a) (w 0xc443a88690f4a 0x99c16c8523017a 0x301c2bb86af1372 0x6459781e50546))) (q (q (w 0xac40058c5d197e 0x2f3446440118566 0x15143d58b8518e2 0x142c3e784970fda) (w 0xcc414388cb017a 0x26cc12581750f32 0x28b461c8aad10ea 0x234c16c8267180e)) (q (w 0x11469140318b9a 0xa5c14282870496 0x1e641908d8514e6 0x99c60387b70f4a) (w 0x14143c5430785b2 0x6542a2854b19e6 0x121c41f8886890f 0x214443a8de9093a)))) (q (q (q (w 0x173401886b3060e 0x1d3c2bb88d3119e 0xa8c23c87131372 0x2cbc0f2801113fa) (w 0xacc62e800b0032 0xacc15888c3197e 0x3445f383328023 0x108c5c18c7f181a)) (q (w 0xc60f882768033 0xd9c0f2c0f315a5 0x121e25688c8860f 0x78a2b0c2b311ad) (w 0x2c41994667801a 0x122461b858d11ee 0x30bc2118c7f1706 0xacc151828f0d22))) (q (q (w 0x2c62d385510d0a 0x31aa199c4251689 0x25342e68a8b1426 0x84610888428913) (w 0x233a2c6c1871375 0xc4307473b8566 0xbcc31f87291862 0x26342b68355055a)) (q (w 0xacc151828f0d22 0x1a144bd83150a4a 0x445fd85a70aa2 0x25a46344031801e) (w 0xb6414289fd0f1e 0x26e410b860f04ce 0x1a440f881b504ee 0x25ec15982a3051e))))) (q (q (q (q (w 0x169c2a886850d8e 0x69c007801117f6 0x6e615681b8842f 0x1b1c1598031042e) (w 0x6e615981b88063 0x172437e86fb0099 0x9dc578842d1546 0x6e40f885f1036a)) (q (w 0x169c2a882a3051e 0xe1c007801117f6 0x11544c6404d8716 0x1a443648031009a) (w 0x1b1c15982a3051e 0x2fec2d385510d0a 0x169c5fd888f0022 0xa8c14786910aa2))) (q (q (w 0xbc2018c0110566 0xa8c14786910d92 0xacc01888ce809b 0x6d628c8b7a8063) (w 0x15b44f081a714c5 0x18e419485cb0f5e 0x232a0dcc9b307f2 0x27f2018c2b30062)) (q (w 0xa8c17a82fd020e 0x7c62d5897b0022 0x4210bc0d71129 0xbce0188a2718c2) (w 0x22543cc84b51645 0xb6405e80d7050e 0x3946d98d8c885b 0xcc414b829510ea)))) (q (q (q (w 0x93c1258ac10636 0x1e7440388470c7a 0xfe42d084890f5e 0xbcc4648477085a) (w 0x301c2bb85cd11a6 0x289c01880110566 0x26e416c82a304ce 0x29945da429592f6)) (q (w 0xacc14a88d685e7 0x13b454d88c8852b 0x254c5bd835908ee 0x31a40dd89fd197a) (w 0x252c4a3896914e6 0x26e416c83230f5a 0xacc14a85ab03e2 0xa8c513897b0022))) (q (q (w 0x2aac20587cc8637 0x1a4444581b50a42 0x16ac4bd817d0016 0x18540088b7b0e22) (w 0x12fc1f38210836b 0x13b40da84ad0832 0x1c445bd81070c2a 0x289c01880110016)) (q (w 0x41e23b85ab0636 0x41c4fe84870455 0x4415982a308ee 0x41e4bd82d9144e) (w 0x220c46987b71909 0xb646038c69196e 0x27f40838952836b 0xacc1518577036a)))))) (q (q (q (q (q (w 0x289c018897b0022 0xc614a89b903e2 0xbf450a874f10d5 0x322c27689fd0e52) (w 0x2c0088525122a 0x1b1c15182b3062a 0xc4238897b05b2 0xacc4c18894820f)) (q (w 0x444bd817b02ea 0x41c443803108e2 0x5f401882b301e6 0x235c4dc897b0022) (w 0x278445141b58566 0xca431287af0b9a 0x61c0c089b307f2 0x50444a421185b2))) (q (q (w 0x46c05e8b150ed2 0x1c1c139811d00ca 0x8440b888df02da 0x1a9c17885fb0df2) (w 0x3cc00882b30016 0x25ec16c82a304ce 0x19ec28f8c1d000e 0x846018847112ce)) (q (w 0x1a4410885851885 0x19a433b80071372 0x11c428f845d12ce 0x6e2108c03101e6) (w 0x46c3ca81871096 0x69c01a802b050a 0x2fec62885fb131a 0x11741b382110b4e)))) (q (q (q (w 0x259c28f86690cf6 0x2dbc23880110566 0xa8c133803101e6 0xae4dc897b05b2) (w 0x1abc3a7886b1559 0xac4fe872905fa 0x26e42b082d9020e 0xa8c15983150a4a)) (q (w 0x11c44bd80110d8e 0x328a015c1b50062 0x33c45a81510cfa 0x1634051838902c6) (w 0x260c205807b1216 0x11c45b780f31bc2 0x6ec443889518f2 0xc40058691196e))) (q (q (w 0x5d464e82670b56 0xc84123832302fa 0x7c44dc82d90022 0xa8c159897b0056) (w 0x41e23889528147 0x43a0b1c02b0062 0x1bac7088395045a 0x25a44f08de11276)) (q (w 0x1eb43d78c7916de 0x32dc05181bb11a6 0xb640b189fd0d5e 0x301c2bb89b904ce) (w 0x25ec00882a30566 0x7c42d5862d0062 0x2bc446440a38056 0x2dbc646863f095a))))) (q (q (q (q (w 0x31e42a88bfb0e9e 0xb6465b81bb119e 0x1a4423889b904ce 0x25ec00882a30566) (w 0x28c01585ab0062 0x28c08389fc8147 0x2cba015c0310056 0x1cec2d380318792)) (q (w 0xc2051c02b08e2 0x2522018c5a70056 0xab40f186f10bda 0x305c00386bb0e16) (w 0x169c0188477009a 0xac15986850aa2 0xdc0fc89068063 0x28c01889231222))) (q (q (w 0x792018c02b0566 0x26cc4e38b1908e2 0xc542538175030e 0x25ec01889fd05fa) (w 0x154402885fb0022 0xf6c34882a3051e 0x235c15988cf0b4e 0x233a026c2b30c2e)) (q (w 0x44159804d17f6 0x1b541da8ae6809b 0x2c447b8af10846 0x154400580110a4a) (w 0x11c43a784490b4e 0x28e1cb8c3e80a3 0x1443e6890f0bda 0xac1598471055a)))) (q (w 0x1544342804d0062 0x4439d8bfb0b4e 0xacc0158c2680a3 0x2c41568b548163) (w 0x1440e780070026 0xacc151828f0d22 0x1cec2d38551009a 0xa3)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,11438305440071300866067),(2,6287759922768338584462920419164164),(4,571997517233665424539738456211),(5,163),(6,119860593524869),(8,16711999584),(9,119860593524871),(10,11806479192865823432752),(11,119860593524883),(12,75264155657683399645765794),(15,11363464594521126412293),(16,7261949488229923806966666618134544),(20,515044718533180521813973803150),(21,16711999613),(22,7674732831760427630725),(23,62870636594532526574338181),(24,140204444541028),(27,16979255381),(32,1144014372185055295),(36,999917878961578119),(38,136904701501540),(39,596759038545247553771170816135),(40,1121523315438813268),(42,1148550411634647175),(55,15385147562957692182545),(64,71334740861516989099909253),(67,918838238302544004),(75,549710667369788644338594611334),(81,190088477703024490131597915167867320274235339105009832),(86,4686035998007800537143),(87,15827698258648691277843),(88,136904701558996),(89,4685803661178187157829537433280644),(90,1085494519158989007),(91,100067639189659),(92,116010960257179),(101,170158797699039872445873782158025629630492),(105,9003002018649833971859),(109,136349441753140),(111,954862087519248519),(115,846779399838072843353612001286),(124,117110270566547),(126,100616589467780),(132,77077913371531361771659426),(140,487303126885849985666127053347903408390188),(143,11363649242107861958661),(148,8892267485169968095374),(149,66196437080656958865965203),(156,1153060608063275196),(169,762601289780547599211818008582),(171,32039670540121858879045636),(196,34155954870293305429254226),(203,9372085527155850346583),(204,9445854485756463677600),(205,1324114368627269638),(206,218259904036963),(207,108312969494662),(208,139104395993301),(209,67102135271651103778979985),(210,572019281996005463),(214,1315106069726666756),(225,2251609940124150302693580440264748),(226,7305698876042572267655),(229,1040432131183337622),(231,4990047236500344315688310736748678),(232,1035927981531660455),(233,1035927981128999046),(234,1035927981531652230),(237,9408825870374608806038),(238,314465182133603519358027694100),(240,1139547060267884750),(241,5132024103121443089840328007811204),(242,118761685901510),(244,1000352270494138392211066626080),(245,11437661439067005837365),(246,1769972931565568044),(249,633898146676441616215547707565),(251,14966907031),(252,1139536064345866327),(253,102266259734690),(256,114859759342597481028755488),(261,8855301943827497287845),(263,16711598134),(266,34155733495845923638968337),(267,117109263867932),(268,8523368657784918950023),(270,130302598029444),(275,13503521126143398363185),(276,13208337187766832455727),(277,314474552489432276284576596023),(279,999885439275024526),(280,999919526551462038),(282,105016045478050),(286,633902377990552206066352316566),(287,67103500285673813031698580),(297,33853833920188962826453008),(303,1085469776657268881),(305,314470925970277392872976605222),(310,4685968444562810036279),(311,1144051205824585791),(312,7748447747163028619411),(314,9371810785588281720979),(315,837769598330101906),(317,990895282651799685),(318,9408979023553500029150),(319,4169401060404111065105),(321,11363464595622852853780),(324,1072094460589134904923127193636),(326,77380587629366377950445736),(328,1148555360443424943),(334,7969714098256210960517),(335,74356280566225577106915463),(337,2039862),(339,876598),(341,628940642424331268322118254734),(343,67132261031769992436841700808414363654),(347,77078356174462170967818414),(348,9335174023513430991036),(349,2150158270771006118244576347389979),(350,633901773527669425848832401568),(354,860284847150874779),(355,13429788191944442740780),(360,1416267478904515311247342008354471388123766816),(366,1135030266232471759),(368,1866112920293351043608965686657036),(371,14020088508101261893661),(375,1135012671898681500),(377,7708197100478522779962657584095268),(384,1720444884026351671),(387,127008090284239),(388,1148553160883421371),(393,9372022455321329352886),(395,1661864000788856880),(396,1720444882952609847),(399,210469454010727376716709494813),(402,4612122911576070422557),(405,32039855016569794759639046),(406,14648255077280829849604),(407,1139532766214004893),(408,589386673847065438610858665177499052711982),(409,9002997515050206601364),(410,118207298977924),(411,950348591616016516),(412,15436906723),(415,15385147569556373119061),(418,1416267478904515321151768943224255463748550721),(419,1139532216055480488),(420,111225344855152483302383633),(425,125358554316997),(426,116561924366468),(427,125358017388676),(429,436896997912608790),(430,31435871776159289401966624),(433,262474421489161483201370275844),(436,999917878962151559),(438,126458200178887),(439,19647332212727234408218646),(440,126457663250566),(441,589328980125787105439928926342),(442,116561924366471),(446,3568273057008844520987282489614878585668354080),(449,38387195225417763256680495),(450,15053020595190753755202),(455,193),(456,41875225674209645930340890209701494924),(457,65894242622850078675615876),(459,1139547611097522392),(460,14905446628856175190060),(461,63145470000283397004500115044417675293),(465,6896289168210393001981406527668228),(466,445705566935737865860366737463),(475,8302034751047588905101),(476,343040685466027991641699281211697637982344),(479,13577312604388730724423),(480,77380144799410672119685280),(481,108210962388052657274740804),(484,1148557009912398040),(486,77380587431177754084917405),(487,1657456611449176161),(494,15436669071),(498,9076811516241478590662),(505,555404300916011507175164883964768922746946),(507,111225344864159682825822285),(510,9003096602489420095684),(521,131956429430928),(522,1071984270166769830),(525,11843381705806361255968),(527,3579082731498989207584),(538,102762605791365006471888902),(543,990910679573102740),(547,74357977846845786507894990),(553,1540282755446136839),(555,311994441502547770308997775426),(556,35893476405906341103971200473248530449),(558,999917878962077846),(561,309521886228275905465726664752),(575,1139529467276009619),(576,32039855025580842439712786),(577,3800421137435417001991),(578,15089945617330784911409),(584,102770058275970783923052564),(585,604187585475324561788092661965),(586,42207532655818064223487422742362464392),(587,8191327264454791561351),(588,68010194893611054185111712),(596,2535563671855190644012429787316228),(604,1315106069726666765),(606,314474552821352054828417941533),(608,2515281262251981731506388558430236),(609,1117016417478811854),(615,8302007727800557142149),(625,4612194980717128065053),(626,1135030266232471708),(629,1585320401457127441),(639,633901773896676373164203933905),(640,936835043887792261),(641,9076811514592278274198),(648,123708950937735),(657,2576175538828136249009048058765332),(661,9335169524312118608078),(667,9445881522747256512685),(679,614073270296196918405652258838),(681,1144046262788145326),(683,56498437525999524954790058430921080836),(685,9445881507354093748381),(688,16712073328),(690,631425893596731163034866958493),(692,131956831748201),(693,5030641768989042606747434027090053),(695,1062977070777794724),(696,8302034751047588880529),(698,1823994134176776196),(701,118761685827679),(702,13208422760010325221414),(703,886458763716739102561779728391),(704,1148538314254688406),(707,37782916814591228576940092),(708,9002984003701568995476),(709,13429734148748914237484),(710,114358941220999),(712,1148557009912176828),(714,37783433305407045442838560),(717,34156213174254881670037540),(722,1135025313731870844),(724,15638257893),(731,4612077878327770497053),(732,117571946960034927953240108),(733,37480722248663321169739820),(735,9335097462319832735908),(737,1135039063399170220),(738,631419243840446821342454792354),(739,314465182133603519358027825172),(748,9335178527112722612397),(749,77078356133924276428005582),(750,13429788193594314162220),(751,68623951143336044415560389809071030338),(753,631423777459952433327488295118),(756,66498779238544706290983045),(757,626473226892776360596723966005),(762,77380587539282836839481501),(763,8744770122914773704864),(764,5111711971772587458231506138464396),(768,19647332235247982129578004),(771,8080633258976881049740),(773,8191286718314249896081),(776,8560320698775009263749),(777,59487942833848150993293425239011426407),(782,1153061708514443439),(783,626464157034187868781952508037),(786,279807698323392388059114111008),(788,1080995317645164718),(789,3800484194429753286741),(791,38385793119740276307787796),(792,1153045214564942040),(800,16711483446),(806,41875144472763756836151099224833032332),(814,1139547059999383758),(816,68725181423645),(819,42041541452770862013368939017590440104),(823,76473745681695617137934504),(828,1130507972356915350),(837,9335178530960543686844),(845,9445872500154973249752),(847,108313439338637),(849,4990007617582350495526918747070519),(850,16980549846),(852,9150620958300805251159),(859,37783101291044111588532241),(860,1148538315932745878),(866,314470321470415540720478142508),(871,63140865368410444705342629295335899156),(873,9298276022417515315250),(875,851279296895164548),(877,837764099563708551),(879,1153060608667254972),(881,9445881510652360188111),(883,837766848812695697),(890,122060220833975),(896,136355549839465),(898,1153061708313116862),(899,131401304367238),(906,7305671852795540676743),(911,1387212599078608949),(915,37782068178780599597047837),(919,13134568226422474448981),(920,32644834516288610958344200),(921,1769950938648330244),(922,1787965337157812228),(923,4561042818328967511978927799804418771594035204),(924,1751958533056086060),(925,16711975012),(926,1842008532686258180),(928,15385147558008749203476),(929,4612100396326377136148),(930,5132024103121443089840328007811219),(931,1139534415213011077),(932,38388006895679902000398401),(933,4612194980717128302677),(935,1153058409308528856),(936,3481873),(937,14352044320389790793794),(938,3099179116718851170310),(939,3252501),(940,421967749281364232151743723580465027973141),(941,3350805),(942,2629943),(943,13023838211936405069853),(944,3350807),(945,3318043),(946,2629917),(947,1860053722890649650),(948,3514653),(949,3547421),(950,9408979023553701355727),(953,3252517),(954,8080633274370245238932),(955,3350821),(956,139102583947432),(957,3252519),(959,3350823),(960,59485508672314747789346716269643661378),(961,1148550411231879313),(962,1783483730447679532),(963,1819512527466643500),(964,1842030525603495980),(965,8302016732800855900305),(966,2271773491464582780496249394085892),(968,37781330218940160975093792),(969,68010268698602297154076817),(972,3547445),(973,1441240395807178812),(975,40878142403238244656329596767354413109),(978,3547447),(979,14942340130748496445506),(980,9335137994716478775460),(981,92368775725188),(987,3547457),(988,138554573168781),(991,4169401061503622692881),(992,3481929),(993,3514697),(995,77682892880257378365997248),(996,314473646274736963220564008998),(997,14610298737421724516418),(1000,16980549732),(1001,435580207154399965940830382033066233430045),(1002,107605761608481291773313029),(1003,631424986976067851716553605270),(1005,4612235505416387600413),(1006,125358352932996),(1008,9445818464106941358256),(1010,6936818032816577216652),(1012,11363577191111229612061),(1014,77379554463065167384281233),(1016,9445872500154771898583),(1017,9408979012007419863202),(1018,136354073264332),(1019,9445881516149313994914),(1020,999912927468421255),(1021,9445872513899338244253),(1023,8892267488468502978696),(1024,1126023616599310493),(1025,614084758006532751171349880980),(1030,124825649627337670324174870),(1031,8117526762517664342163),(1033,14093884491595690663998),(1034,140202431127709),(1035,9335174029560744943764),(1036,117109263868038),(1038,9187514498681872752846),(1039,1585320401457242144),(1040,3481957),(1043,3383655),(1045,3449191),(1046,3481959),(1047,124826276857169123924820030),(1054,479170744036687511012086748975743252226077),(1057,140200551743650),(1060,96725429056282854917668884),(1061,3481969),(1062,609136020532996765649785241748),(1065,3121473),(1066,77380144799411771899838671),(1067,9408924968811891458255),(1068,631425893449098665299034153170),(1069,1139534415213011092),(1070,38387564029689350561570836),(1071,19647258416744840498020384),(1072,7047444454062500708488),(1073,12101573076292473487368),(1074,31435650392705808942235656),(1075,15384967400829514850324),(1078,12101573075742046683204),(1083,1441256894924070972),(1084,140202699489448),(1090,9408884439714182652111),(1092,67102983902946036691419280),(1094,8191075030989150511246),(1096,14093884496544566927454),(1099,8194355942810861777645007886712854),(1100,37783101282034714921107488),(1101,2150158270771006118239079124811820),(1102,2576175538225075449395465035399212),(1104,10805313564),(1106,70126220933327874010955926),(1108,500914421684384458613345013679175879835694),(1109,7084410015749225414812),(1111,1000352269977598010409483690016),(1112,572019281996030039),(1113,139102919516317),(1114,968371786755506323),(1115,500916249433740747871160036878566971506754),(1116,72846599139315178533879943),(1118,172882219891467664331114629531679184109600),(1119,1148557008301646014),(1123,1396163717401862163),(1130,76473634987712128990503090),(1136,183),(1137,69293392384427452586246455236751818772),(1138,122060555919507),(1139,5132063721736688662495436910100668),(1143,3121509),(1144,93694924242954495960981525),(1145,37783433305411993916112928),(1146,9076811514592278274246),(1147,1031444175731146949),(1149,1531277205727518788),(1150,12987079838376621506589),(1151,8458339278116590225033410459901973),(1153,136349240836228),(1154,76473819441644812828483746),(1161,31435650401713008196976648),(1162,8523395679932774629508),(1164,9408839379524223475862),(1165,1148550411634647206),(1167,5172623587974540044272982874652829),(1170,604186074354943532748554928276),(1172,9798992004),(1174,1153061708313141311),(1178,1540287703718486098),(1179,12618036870511105556559),(1180,12986944723789992697885),(1181,1720444885033271358),(1182,75264635327077459491618942),(1183,445709195115306919975552450692),(1184,1720444882952806462),(1185,3416421),(1186,279807698323500494243930701892),(1187,3383639),(1189,3383607),(1190,3416445),(1191,37783101264017566625923104),(1192,1148554259388358860),(1194,9445881502405955821775),(1195,103374595022295088895549462),(1196,13023973324872827199510),(1197,103670074941846170930438166),(1198,8191210140627239051399),(1199,1148557009912430812),(1200,69218862224589580804358277),(1201,12544348973408069525524),(1202,11806479219254303629329),(1204,3383679),(1205,3137917),(1206,15237479035876493942822),(1207,64),(1208,136354543165644),(1209,3416349),(1210,2892061),(1211,1445725307562344510),(1212,1148550411634614491),(1213,2039872),(1214,38386973832963681350492182),(1215,9408979022454189686972),(1216,72845455396146612939227281),(1217,7969714102104635875461),(1218,4685981958111478079520),(1220,9335174030110970544343),(1223,9445872493557030953108),(1224,1585335794821341216),(1225,77380661380308377741394082),(1226,1540282755446136851),(1227,8892344073304957092008),(1228,1445708813008764960),(1229,1148557009912316094),(1230,1400652473018236964),(1231,3416405),(1232,76472675441733133644497041),(1233,1585320400316006429),(1234,517249969199435360084425400192720490168369),(1235,29319919527919614859722784),(1236,3514721),(1237,29319919527907518755242016),(1238,2629941),(1239,15827743316089871400992),(1240,13208440776058035019863),(1241,756683909819277361),(1242,135255031472338),(1243,3456759802611396243640586916833859183545827332),(1244,52),(1246,515045625780947561594479673489),(1247,14093884496543291547703),(1248,14093884498192558989367),(1249,1121528813736173783),(1250,34155954870293305093259286),(1251,38387453479834795660148768),(1252,855770251199168654),(1254,92368976642100),(1255,3137905),(1256,5132068672287477158941551637012628),(1257,16980549716),(1258,262470492037476332793191841836),(1259,3099219652963989602310),(1260,972863841108033671),(1261,14093884491596093440062),(1262,14647106643980540108804),(1264,3416373),(1265,1384502),(1266,9445872508949925167261),(1267,2793781),(1268,15237582624166085582910),(1269,74357719601440902302318798),(1270,3099179117818564100100),(1271,9039850438361158418579),(1272,9371702656311170416727),(1273,29319845709414273399390228),(1274,3514709),(1275,1391659019605147668),(1276,1013427024684040328),(1277,15101255878),(1278,17047691390),(1279,8458396230616527526634116325482564),(1280,9335052421375286984858),(1281,76473450434700799750308045),(1282,136354408882380),(1283,1148557008301629628),(1284,1153061707440652496),(1285,1376320),(1286,549710062575035626820522451094),(1287,9445746394416664543327),(1288,1153060608667254963),(1291,703187724824897537175839735820),(1292,5111761502976050173715964948095124),(1293,37782916742518788984291357),(1294,11400650854581838192669),(1295,14020097521897922011165),(1296,314474552304843223513463930918),(1297,1445688469291941908),(1298,9445746394417134674080),(1300,77380144799408473029337248),(1301,77379554476576516559077533),(1303,11437553318590417354790),(1304,1855518784765788192),(1305,9150670551779823460556),(1306,38385793119740276106379296),(1307,38388006873149807692054560),(1308,1148541614467752086),(1309,29318849481636657039179805),(1310,42207532655818064186526375102639046791),(1311,19647258416744840497987604),(1312,37783433282875301464260644),(1313,13023838211936069525533),(1315,3449175),(1316,314473645684364581773125361719),(1317,72543814110944278179094663),(1318,3449161),(1319,9372026945720910856279),(1320,631425893596569014752557375636),(1321,31435650401713008331194376),(1322,9445881522749001547998),(1323,38387896201690914952200230),(1324,337598493947179032295987000160947577028765),(1325,13208440776058035019846),(1327,4612235510912603635741),(1328,37783433305410893599178784),(1329,1387141674270367780),(1331,981897982155833478),(1332,34155954847771458531885124),(1333,9408807865323961450646),(1334,14094708658021262041135),(1335,34897276695312468453238693811207806528288683573292),(1336,14647097636781151133702),(1337,1396149973036736550),(1338,1139514621251829917),(1339,38386973855493774584840214),(1340,628940642424331266672850813070),(1341,3514711),(1342,626464157218722869561577939092),(1343,126457864577158),(1344,279807698175894996663237214240),(1345,42041866008466953080422738753668743341),(1346,11437553318590417379366),(1348,38388006967746290789048373),(1350,1711437685778513980),(1351,37782916796576829731733536),(1352,16783471073276652960167145802463371317),(1353,1589806406750928928),(1354,29319919527907518889558048),(1355,77380661402831324217852123),(1356,117661570228358),(1358,123709353918621),(1359,37781330218939061262123040),(1360,19647332235247982129446932),(1361,9224493560170953719986),(1362,62870636617056572025143429),(1363,9445854485756463653024),(1364,14020088513048594620445),(1367,12987016787981905797152),(1368,9445746396066469290144),(1369,77380661375799826956157078),(1370,927853683961716870),(1371,135255031472341),(1372,1531279404817883156),(1373,1531279404817883218),(1374,37783433323425292444385340),(1375,12987070831177568526416),(1377,9408965512753543889007),(1378,1531332181376016466),(1379,77380661380305079072579744),(1380,9408947481311798935702),(1381,1135026966690889852),(1382,8117414171977224265868),(1384,5172640920948294292569191284785314),(1386,5172633493308612027649046307143830),(1387,4612194975767178092576),(1388,15385147558010427047996),(1389,3023201),(1390,279807093712985204193264795680),(1391,9445881510652762874046),(1392,34155881083315910609518624),(1393,14020088513048997437500),(1394,37781330218940160975044630),(1396,73753035317191154129543332),(1397,29319587432472643843104788),(1398,34155733486841473364394004),(1399,309519165813126866775497556036),(1401,67404108418090684514402440),(1402,9076811514592278274183),(1403,1711436584052031547),(1404,1531332180906229780),(1405,1148557008301678808),(1406,1531277205324841037),(1407,4538385488073689104469),(1408,34155881083312062117453853),(1409,74962477686172243348209766),(1410,1148554809278374045),(1411,9445881522749001547966),(1412,15385147558008749203492),(1413,38388006895682650913603616),(1414,1720444882952527919),(1415,15237402456538739040278),(1416,7637744768020833730696),(1417,309514329740872973494287368224),(1418,15790975927630359339028),(1419,8449599696438547349637),(1420,1144031964371361887),(1421,1720444884026400827),(1422,122105418783589787157012497),(1423,633902378211998707192077582498),(1424,594278926303732229409510375560),(1426,1950094376940470304),(1427,66498890031626630512935044),(1428,65894427121817113412665477),(1429,7674566190327676371077),(1430,77380661402821424854696098),(1431,16913473660),(1432,594278926303732231058777817224),(1433,307042983687519092713074475052),(1434,77380144799408472895103136),(1435,11806479192864883712017),(1436,9408979020804720935127),(1437,311992929976338370547801489474),(1438,9408979020803647135934),(1439,1711436584052072507),(1440,1148557009912258735),(1441,13134568226422474448964),(1443,1540287703248683030),(1444,1585320400853245984),(1445,139104865665236),(1446,4612194980716792684626),(1447,9445854497302812360919),(1448,37783101322569309785456700),(1449,1004420926618452022),(1451,5172638446277990141194655717916862),(1452,972895727079120967),(1453,1720444884026376251),(1454,5111771402567281864138860839272596),(1455,1108007568553951430),(1456,9408979022454189424813),(1457,8892262985418631422092),(1458,2271899778577775274351287710793772),(1459,2150175607069896720337866682720260),(1460,1139547059999326365),(1461,626471413061253001856599474333),(1462,999917878962176183),(1463,16711901399),(1464,1121518367436087494),(1465,623994625845600194305648066696),(1466,1148557009375387855),(1467,1026940575633998021),(1468,604183655986736918782690312340),(1470,633902378211985201893505482950),(1471,77380661402831873436385442),(1472,122408425186410819356295234),(1473,1121517267924459668),(1474,1013431426489106600),(1475,1148557009912037485),(1476,123314344747336099095494722),(1477,12987070831177568526368),(1478,12987070831177568362525),(1479,990910679572619397),(1480,7674638256168252833927),(1481,5030572429837740316498609327734929),(1482,1148557009375371469),(1483,633902378470275654318923940002),(1484,9335065929974877429894),(1485,1080995317645164735),(1486,66498483964537087903039633),(1487,66498484090639526938181777),(1488,631425893670518139329705582754),(1489,1148557009711145135),(1490,6493974569610130817159),(1491,13134644787616005505101),(1492,1144046262788145343),(1493,11437445232199360462895),(1494,14228693133),(1495,7674638256168252850309),(1496,1117012568382750917),(1497,4612235510914549817373),(1498,14020088513050138124341),(1499,131407076188294),(1500,1585329197751713884),(1501,119989687923298944350830596),(1502,9187451443338951557268),(1503,11275526276),(1504,93702598385748724773437446),(1505,114859759342613973703311405),(1506,9445872513900143747292),(1507,8191210155471317213326),(1508,343039356096065244229504787093834630758533),(1509,77380144830940816776732848),(1511,1148538315999994006),(1512,1540298698834763798),(1513,29319919505398867809271830),(1514,118208775512118),(1515,9445746397715938082973),(1516,38388006895683748747452445),(1517,37782510954696409440813088),(1518,9408852906269715611783),(1519,63638818702590945100217602004863827974),(1520,9187514495383337353363),(1521,92369111359625),(1522,71946493676246669305866396131615981574),(1523,1040450275608510599),(1524,309514329740872988338164072470),(1525,77380661402831324217827543),(1526,68010194893611054184792209),(1527,92369514045574),(1528,9261301474976778084557),(1529,628924319453546936595252944961),(1530,1121526065091354820),(1531,9076770979996407218326),(1532,1540287703718486038),(1533,1121527164602982497),(1534,76473782525628771802038429),(1535,633902377437149884406499500192),(1536,2810193377895418023255690019537291389657251976),(1537,9445746397715736666272),(1538,29319919527921814218211350),(1539,67),(1540,1387141674270367764),(1541,9003002018649834406021),(1542,9187469459386929922181),(1543,1153061708849963198),(1544,9445881505701805949078),(1545,562167407766208875852528981248688901423170),(1546,8302034753247350751377),(1547,2064508),(1548,8301967182757513920662),(1549,11363757335096324431892),(1550,17114521813),(1551,72844237712862870622011528),(1552,9445881510652964102334),(1553,1148550411231887568),(1554,11363577191111095369757),(1555,117661972627580),(1556,1153061708313141438),(1557,1153061708514320574),(1558,15385134050510213914643),(1559,14564368470),(1561,9335065929974743187604),(1562,1950091627557437460),(1563,40878466961410820707946165641032302727),(1565,9076770979996205965462),(1566,1121518367436087446),(1568,9335174015816044224660),(1570,8191250689517230866567),(1571,9002984002601856114836),(1572,9408960992110882447510),(1573,19647332235249081641074710),(1575,1914087020935282696),(1576,1031444175261311109),(1577,940927521757171778295085572116),(1578,9076798002144061571207),(1579,1080994217999245484),(1580,1121518367436087431),(1581,9076838537839242788999),(1583,5111724359635903807229822470619276),(1584,4612194980717128245333),(1585,77379554481080115515359377),(1586,633902378359595187678180262094),(1587,4612194980717128228946),(1588,115457101809195093984813111),(1590,139102651064477),(1591,1130525566757953671),(1593,15385134050509878386741),(1594,1855516035382657060),(1595,77380661308244735987212496),(1596,8892375605649576943782),(1597,4381522934052738601692297142878353),(1598,1148557009375518910),(1599,1121517267924459716),(1600,982962173334481132321407148064),(1601,1153061706366836926),(1603,9445872495206566863053),(1604,19647332203721134262427668),(1605,9408879927867479441540),(1607,11437553318590417379350),(1608,13577312605488242237457),(1609,14942159957622517809158),(1610,38387453493361538668937248),(1611,72845344589573134576918664),(1612,8782545832198088765692615363829798),(1613,1148557009375387823),(1614,11806353092076257116189),(1615,609136020754362200886062203014),(1616,1108005919353659542),(1618,17614238573116594265094239237217361926),(1619,314474552489409757186928074780),(1620,7932955736241568268438),(1621,1148557009375502556),(1622,1116979029653635204),(1623,1416187529789891820525086569468306435014528084154503307300),(1624,1148557009039925461),(1625,1148518522240155798),(1626,11806479192865823432736),(1628,21104029974474172029588662673998258197),(1629,130869393196104343083196437),(1632,1144051207436042303),(1633,15089819494550180372486),(1634,15385147560759206117436),(1635,67103426489689768914469006),(1636,4612194980714980286481),(1637,633901773896676362166604251298),(1638,15385147558008279416877),(1639,131957436235919),(1640,126035128889807458127224892),(1641,13134550210374361849892),(1642,8892344050210917433480),(1644,4686022490505305563183),(1648,1585320401322909713),(1655,9261364524271848161428),(1656,7674633757517434462344),(1657,9445746396616225054880),(1659,140204444410066),(1662,7424129475846127265390361259204661),(1665,1148555359436914863),(1668,76473782561670216627486877),(1669,77380144799411770892746909),(1670,13577312602188096593959),(1677,1022438075987951764),(1678,136349979156614),(1679,30830043577577798159613956),(1682,1747451633954234372),(1683,1148557009912447198),(1684,314470926191642827008533577776),(1685,13577312605488242499632),(1686,262470492037476332790507159556),(1689,562997787881807901),(1690,8744747577974843482260),(1691,6247229765882061438279230744051718),(1694,119687567288493311217205314),(1698,5111761501465224958596606862622853),(1700,14093884498193834369086),(1710,2535563671855448907461402672087084),(1714,15089914069593136472110),(1715,15237582618667923464254),(1718,136904097587398),(1720,126457663250599),(1726,1531279404348096532),(1727,11806776463426780045344),(1729,14093884498193834369118),(1731,13577312605488242360365),(1732,122105677222655503525879852),(1734,32040297616812779986280454),(1736,1441256888481579040),(1737,1477237858758156356),(1738,14905541226988472623148),(1739,945894393560867997995703517246),(1740,15385147574503235821645),(1742,135256373731543),(1743,8449599696438547423365),(1744,972863841108107399),(1750,1531279404482338836),(1751,14020088513049668362285),(1752,111225344864159682556985361),(1753,1711436585125814331),(1755,14093884496544365289527),(1759,11363649248705133256724),(1764,7305658333200229924999),(1767,13429788191944442880044),(1768,119688268305299409180672066),(1776,119860593524904),(1779,59243416400319521383055493),(1780,14020088505352482988085),(1781,114859316620739711664037924),(1783,435612606965043340591911241923478046261254),(1784,14905446628856040955950),(1785,756690507694350397),(1786,3813849393540736296073494223545724861287546884),(1787,1540278906819895303),(1788,13134550211474074664996),(1791,10804756496),(1792,11275608092),(1794,6494042131851214160008),(1800,11363649248705133297709),(1807,1324114369768120326),(1815,11363685274753373192237),(1825,16644235396),(1826,74357830281905344559308966),(1827,1117016417478754461),(1830,1117016417277452433),(1833,140204377366732),(1846,2515296122367639844610651296153604),(1847,8191210140627708829838),(1848,1013431426018943123),(1851,14093884496541143916583),(1857,9408961008055076266200),(1862,1148554259522642124),(1868,38388006850642805812371511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506472 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154434282ad0145 0x10bc05840a38b4e 0x17b405140b180a2 0x16940d38cae820f) (w 0xff431f834f0ada 0x149415981070e52 0xbf401583150016 0x25ec01889fd0546)) (q (w 0x2fec2fd85510d0a 0x11c43a784490022 0x2b2a083c5a71372 0x2c415681070cce) (w 0x15442d38051085e 0xac159804d0e76 0x7d413b8aa2809b 0x1af40f18553084a))) (q (q (w 0xe34151828f072e 0x236c2d385510716 0x2fec018802b055a 0x73c003800f0022) (w 0xe3439d85510b4e 0xa8c14782b3009a 0x11dc613400f8d22 0xac159800f00a3)) (q (w 0x643a28276801f 0x23542a986d503ea 0x2c34883970146 0x1341c5838d0062) (w 0x445fd85510d0a 0xab415982a3051e 0x3c238874f0b4e 0x2cc1aa40a38e76)))) (q (q (q (w 0x15b45fa8039033e 0x30dc05187290c7e 0x3c23884290e9e 0x1a142a885a717f6) (w 0xc4026838b0e76 0xacc151828f0d22 0xc5400580110a4a 0xac597400f92f6)) (q (w 0xba40e685c48063 0x19ec2c88a7505d6 0x2f3c1b582190026 0x1361a088c88073) (w 0x1582051c70b172d 0x347a058c031072e 0x1146868d7d083a 0x323c54288f10356))) (q (q (w 0x168460382fd0512 0x29d44ff40b38f4a 0x213c05989fd1682 0x1f143de87c3133e) (w 0x1684464804d06fe 0x2c008857707f2 0x3c15182b312f6 0x26e402c80b10892)) (q (w 0xc407981810236 0x1e943be8bc08167 0x314408857508c2 0x105c20e83590086) (w 0x27cc43285350cbe 0x5ec2578b0115c2 0x16844648895009a 0x301c348857707f2))))) (q (q (q (q (w 0x2c400782a30566 0x2ce4bd80110166 0x3104264830716ed 0x2c05985890032) (w 0xc4341800f0aaa 0x35401c83348033 0x1b8c081800b019e 0x1d7c49c40398e16)) (q (w 0xacc01c89b9112a 0x2baa01cc97b0022 0x343453740b382f6 0x25a44258807150a) (w 0x1f643ef899f0f4a 0x86420b84370fc6 0x1eac42e84ed01ea 0x33c06a89b9122a))) (q (q (w 0x27f402080b3112a 0x1341fc85a10072 0xa3c60388d31192 0x3c00582b30546) (w 0x2c400c80bd0062 0x24a2008c97b0022 0x36401cc0d117ce 0x4600c80110846)) (q (w 0x1de42aa81f91195 0xc400782b30022 0x3c2388050801f 0x5ba007c02b0566) (w 0xe4a008c08d0622 0xbf453b4019801a 0x230c6f988da8057 0x1460098a668063)))) (q (q (q (w 0x2c626b8e71098e 0x318a00bc01700a1 0xefc1bb40518326 0x2ce42387bd07d6) (w 0x2ad40a880730821 0x168446740c5800e 0x40e3018c94819f 0x41e310851b14a9)) (q (w 0x301200cc0130031 0x3642087c4ef0946 0x138400b41638f6e 0xb34550419f899a) (w 0x132426d8016836b 0x7366c68a848373 0x1e64410887505e5 0x73e16c82850f2a))) (q (q (w 0x78e1718e2f0d95 0x12f4546813b050d 0x13a20f8c2df04ce 0xe1c2a085490322) (w 0x134c0694211871a 0x10ac07d845e8433 0x9ce17e8ae4845b 0xa56341871b0d55)) (q (w 0xa8e13382fd1541 0x93c2e881a90b35 0x1e944418300855b 0xb7e53888f10f0a) (w 0xb8e20c84ad0865 0x16e2174c93d1199 0x2ac0a942f185ee 0x29cc14b87390382)))))) (q (q (q (q (q (w 0x543d6894b1756 0x940d6877105e2 0x99c16c8285050e 0x542fd892c8157) (w 0x278442587af0c76 0x1a4c47a42f38f2a 0xc1e2838bd68603 0x7f41a082f30155)) (q (w 0x210c534896f04a2 0x320c46b8569110e 0xf9c6f084010806 0x156c5048aa7093a) (w 0x22b446988c50a26 0xc1c0c88037165e 0xbce23c800f11a2 0x13b455389970331))) (q (q (w 0x25ec5448a4911ae 0xc1c17988dd0d5e 0xd7c01b8b2f08f2 0x19040c8800f11a2) (w 0xbce54486408333 0x1c8446188dd11ae 0x23440cc87230e26 0x26e401b8b2f001e)) (q (w 0x25bc39388c08333 0x2cbc20c89b90552 0xc1e0cc8895006e 0x28ac6f084d700a1) (w 0x27c2028c46d0fda 0xc6e46b84ed0a26 0xcd644188311b2d 0x37821a7cc0d0f55)))) (q (q (q (w 0x23dc21e43899452 0xe5e3d28a728727 0x235a1dac0f31879 0x13cc29643bf9162) (w 0x1b045ae43ed87da 0x14843eb43fd8cee 0x10ce290860a885b 0x15242a5850f1709)) (q (w 0x121e3328cee88ab 0x2e146f085050a89 0x115659a84550802 0x12262f4880f0f55) (w 0x2344253c00f11b1 0x132616c89b8897f 0x64c02845059186 0x378426a83c080a3))) (q (q (w 0x62c22a43c19452 0x143e2038a028a0f 0x14662858b751bc2 0x33da2b0cbab0f09) (w 0x1ac455e45858cd2 0xf0c39e8157070a 0x1e743de88290afe 0x233c026854d198a)) (q (w 0x23042cc85af04ce 0xaa406480c10d56 0x231416c874308e2 0x230c00788d111a6) (w 0x23242568693071e 0x166e28f8b7e82af 0xe542c281571371 0x147c40e41578e22))))) (q (q (q (q (w 0x55e1c3800f02ae 0x31fc6d7834b119d 0x2a34374849d113a 0x234446288751106) (w 0x77417c86af001e 0x23040808c3d09da 0x311c05e82d90546 0x230c23486870846)) (q (w 0x35c46544585871e 0x16143cc828704ca 0x30f427681dd05ea 0xa8c460810117ee) (w 0xb643498387001e 0x230c46d815711ba 0x108c62380bd071e 0x85a0eec4690d0e))) (q (q (w 0x108c62381dd02f6 0xe3c461868708d2 0x16345f087aa83bb 0x221c4c1840b00f6) (w 0x5d40bd817d112a 0x11c41c788c3001e 0x9bc51b421781e6 0x77446484ad042e)) (q (w 0x23741c788c305b2 0x55e4dc88db02ae 0x23440eec2f31371 0x85e1c788c3001e) (w 0xdc2179c8db11ae 0x1d0c70080bd092e 0x11744dc82d90cc2 0xbcc46e851f01e6)))) (q (q (q (w 0xe1c1c788c3001e 0x55c23888c9095a 0xfe44d742f391b6 0x13b425a817b162a) (w 0x206406b8c59112a 0x55c46b88c3139a 0x311c28280bd085e 0xe3c23486870846)) (q (w 0x107a0abc8db05e6 0x13cc40f42f38942 0x13cc10182ba8b0b 0x285c0a0822509de) (w 0x1da41918329171a 0x1d0458a87af100e 0x1eaa0a0c2d9096a 0x2ca4069820393b2))) (q (q (w 0x50444a80d709ba 0xe541c388d3118a 0xe3c46186870716 0x2ca410142bb88ee) (w 0x311c213838b070e 0x80e23b8687017a 0x34f42d2c35f134d 0x20141cd45a78e6a)) (q (w 0x1f9c4a387b7129a 0x269c22884f30fde 0x169c1b2803f05e6 0x80c44a84b5017e) (w 0x2f400e8c47082e 0x234c46280590576 0x23441ca838f1186 0x80e23b8687001e))))))) (q (q (q (q (q (q (w 0xaa446082670905 0x23144d38d3d0e6a 0xd9600788d111a6 0xd8c35884ef1765) (w 0x12d405f80c306ca 0x230c00788d111a6 0x304c3dd4363871e 0x1674577834506f6)) (q (w 0xd7c46782f30a9a 0x137421f833b0696 0x311c20b8363112a 0x230c46988c5017a) (w 0x3c4688395071e 0xd8e10184770d0e 0x244c3dd84f30bbd 0x2bbc1a283fb06f6))) (q (q (w 0x221c179854d0b3a 0xd2c02f835f119e 0x34c21f87ab0676 0x225406b84dd1652) (w 0x80c1b181410576 0xe3c46188d3118a 0x23441c58395070e 0x232c23b8687001e)) (q (w 0xaee5df8c7a8407 0x13745948c4701a6 0x5f444a888701ae 0x11dc101817502f6) (w 0x236c45686871372 0xe2c1c3838f1186 0x16bc47f40d382ae 0x1f9c46b88cf198a)))) (q (q (q (w 0x34f449a81890c56 0x2304133848314e2 0x234446988c50552 0x1d0c20c8395001e) (w 0x12b41c788c305b2 0x232446d81571196 0x6dc01d40d381a6 0x34e06989b882af)) (q (w 0x99c06584831949 0x19843a186410832 0x234446988c505b2 0x12b41c788c3001e) (w 0x6de16c87428197 0x236c101c4ad1372 0xbce05e838f1186 0x1da429a839d0289))) (q (q (w 0x5043a08b15100e 0x35c44a84b502f6 0xbcc46489cd0a0a 0x230c46d88d3118a) (w 0x37820a0c0bd071e 0x315407a8c3b0a2e 0x80c46484231032 0x504465869308e2)) (q (w 0x34c1c788c311b6 0x51c0b84141817a 0x1324662414782e6 0x230c19e8b49100e) (w 0x21320b9c8db071e 0x3cc2388be118f6 0x5ec0be8895110e 0x230c00788ad02ea))))) (q (q (q (q (w 0xa72101c693071e 0x35fc4dc429d830e 0x1ac45b242f382e2 0xc44b28a61151e) (w 0x80417981811c02 0x1edc4cf894d1576 0xfec6708811100e 0xf743d5829d110e)) (q (w 0x30ec0f28369082e 0x37845f083bd0a3a 0x234c4628b6f01e6 0x1a4c1c788c3001e) (w 0x80c0b988db095a 0x232423880d30282 0x30ac6078de082e7 0xe3428a85e283cb))) (q (q (w 0x37840798c4885e7 0x1a4c069800f05e6 0x26e21a2c17308d2 0x2db407088c104e6) (w 0x11a41c788c3187a 0x14746f042738846 0x236c139848b06c7 0x5cc5c180d30406)) (q (w 0x5ce1a288dd0282 0x269a139cb0b11b9 0x8ac460434597b6 0xb6429080f911ba) (w 0x48c5df827081f3 0x221c23b8da084e3 0x26e416c834502fa 0x23441af838f1186)))) (q (q (q (w 0x14044434365801e 0x3e41a287ab02fa 0xf4c1f084ed05b2 0x139c1af83651372) (w 0x236c24e848b1bc2 0x34c292838f1186 0x23440b988cb0282 0x30b207cc4ed001e)) (q (w 0x27540d686b30a9a 0x334135828503fe 0xd961c2875b0eee 0xd940128a630c81) (w 0x3c46888d3118a 0xd961c788c305b2 0x894424889b050d 0x23ca1bdc3230652))) (q (q (w 0x16921cdc6b10942 0xe7600788d10962 0x230464085210081 0xe6c1ce87cb0552) (w 0xb6427688d3118a 0x105c1de838f1186 0xe6e46586870882 0x2254443802d0575)) (q (w 0xe6c0ba817b02fa 0x109c6f083e107a6 0x11dc21f8441084a 0x22b434380f91372) (w 0x34c1c788c311b6 0x2fca07cc1730282 0x23441c788c310f2 0x236c07c88c9001e)))))) (q (q (q (q (q (w 0x3e60b988cb01a6 0xca41bd822906c9 0x1edc3cc88270646 0xddc3e287bd0f76) (w 0xe3c461843f0676 0x12b446484b5093a 0x128400788d106be 0x11dc46984b1118a)) (q (w 0x3c46b856907f2 0x2302114c4ad1192 0x1c1417a830f1902 0x1f2c11487110c36) (w 0x231440a8de1077a 0x12841c788c311a6 0x225425688c90962 0x359c5184229896a))) (q (q (w 0x24d432f81e28577 0x1ebc4a389e1129a 0x2ebc07e41e38f5a 0x60c04784050346) (w 0xca4123824d110e 0x1e9c6ca81fd03c6 0x22b446988c5077a 0x12d444a84b10942)) (q (w 0xaec4c288d70d5e 0x3c468838f1186 0x68e23b833281fb 0xaec02080fd1bc2) (w 0x230c11488dd1632 0x1a1c25a8895071e 0x3c46884ad1192 0x3e406989b91196)))) (q (q (q (w 0x132446d814102e6 0x3f646d838f1186 0x30020f1c64d0139 0x12246f08b8f0066) (w 0x368421f83330f56 0x221c13c847711ca 0x3f40ba817d1372 0x12d446488950d0e)) (q (w 0xe3c461849d095a 0x236c0a080f901a6 0x2e3c01981e281fb 0x10fc24482790f56) (w 0x36840ba89b911ca 0x5ec44a80f908ee 0xe3c461817d110e 0x2f8c04e41e38282))) (q (q (w 0x1e40a6820d045e 0x1ab423188ce829b 0x235c2b4870912c2 0xf9c1ea82470416) (w 0x14040af809d16e6 0x48c3d5829d00ca 0x7bc03c814d029e 0x22546d08525001e)) (q (w 0x3e404781e302f6 0xb6411588dd0d1e 0xaa446088db01fa 0x221c0ba814108ee) (w 0x232c1c788c302fa 0x2934436414d82e6 0x1b3446b833b10de 0x1ab412c83e7177a))))) (q (q (q (q (w 0x189c12285010cee 0x10cc0fd8bbf0522 0x1a3c0a68843178e 0x22b416c822b11ba) (w 0x230404780fd11a2 0x232c07c8da103a6 0x5ec44a88db02e6 0x5d40a084770552)) (q (w 0xe3c461817d110e 0x16320a6c9b9001e 0x74403c8dc907a2 0x2b446e83111086) (w 0x17c0b882a91182 0x3c45687ab177e 0x23c0bd889502ea 0xe3c461817d110e))) (q (q (w 0xcec0ab88ce83a3 0x235c2fc8a6918c2 0x2741f38405041a 0x194039827b0a02) (w 0x232416e88e503a2 0x3c468808f029a 0x5cc46580f90a4a 0x5d407e88db0282)) (q (w 0x5f4443817b112a 0x2720a6c38f1186 0x247a0abc16f046a 0x23743478c0f0e22) (w 0x7ec46082bf194e 0x230c00788ad0552 0x247a0e8c895071e 0x74e3848c0f0c8a)))) (q (q (q (w 0x26942418bab0f19 0xbd418783211182 0x2c6432c868f03a6 0x24dc2968b3f0d9a) (w 0x1e743f3880710e6 0xb8c56c89f50f5e 0xec053833b07ce 0x7440fe8213041a)) (q (w 0x2344dc81b70182 0x53c24782cb02ae 0x6c032807302a2 0x234445688d3118a) (w 0x221c1c788c3001e 0x106444a812708fa 0x175c69e41d19196 0x15cc467862b0b0e))) (q (q (w 0x1e40a7821b06aa 0xb640db884314e2 0x19ac33e82750906 0x23044dc893f04ca) (w 0x1eac09582710176 0x8fc044808d091a 0x7445df823102d6 0x234c46288c90832)) (q (w 0x5d400788d1115a 0x3784093817d110e 0xe3c461817b112a 0x1a1c0d1412b9196) (w 0x5346f0812b029f 0x230c46d817b112a 0x5cc0a080d3071e 0x2d9a095c0fd01f2)))))))) (q (q (q (q (q (q (q (w 0x258c57e8b47004e 0x20144cf894705c6 0x26e2013c419100e 0x68e5a4814d8196) (w 0x230418780f10461 0x269c46e81a3004e 0x234c462835f0e92 0x3c468838f1186)) (q (w 0x232c0a788c90832 0x16540a640279bc2 0x186c38886ff0d5a 0x32a0a6c68f0832) (w 0x235c4dc82d9129e 0x32e1c788c3029a 0xb442978d99100d 0x32c46e8b190d5e))) (q (q (w 0x3c46888d3118a 0x9c465838f1186 0x5cc07c80fd0256 0x32e46d80d30282) (w 0x26e41af82d90689 0x3c468838f1186 0x8042eb8758829b 0x25343a08b091bd2)) (q (w 0x204440387b70f4a 0x234c1f8814f8a6a 0x230c16c82a91182 0x30aa0d1c9b9071e) (w 0xe6456b88d70e22 0x34f43d38c8105ea 0x53458c81a309de 0xe3c46188d3118a)))) (q (q (q (w 0xaa446083bd1196 0x9c06581371372 0x5040b980f901a6 0x9e09580fd11b6) (w 0x1582065c38f1981 0x19643598c811296 0x297c46081fd0f5a 0xbd41878843193a)) (q (w 0x234c347871103ca 0x230c00788d1115a 0x235c4dc8273071e 0x287a0a6c8951196) (w 0x237458c8d8312d6 0x1b3432b81888347 0x62600788d1129a 0x230c0c488071719))) (q (q (w 0xe3c018814d1196 0x225406980fd0256 0x62646d8173004e 0x1e1406180bf1775) (w 0xbdc60480e10532 0xff44608ad504ce 0x149434384770552 0x68c3478ad70c5a)) (q (w 0x1e7400788d1112a 0x1e64191822505ea 0x13cc27789a510ea 0x61c46288d30312) (w 0x1ebc19489b31196 0x4ac0138031029a 0x5040b980f901fa 0xe3c46188db01a6))))) (q (q (q (q (w 0x6b43b98d3c81f3 0x37a406185cd0ba6 0x3e44a687411612 0x2b5c0c486611192) (w 0x232c46188d3118a 0xe3c018814d112a 0x5cc07e812b004e 0x9e4dc88db01a6)) (q (w 0x143465085711bc1 0x5ec32c8aa081a7 0x124a07cc2d714be 0x36426740fd8d1a) (w 0x9e413b412b88ea 0x53613c82ec8283 0xbba0c4c2790569 0x9e405b41a384f2))) (q (q (w 0x37e13c80de816f 0x22aa0d6c2790cdd 0x9e40cb41d184f2 0x74e13c85f8832f) (w 0x1b5a0f1c2790749 0x9e436941e584f2 0x89613c8bc88403 0x2962114c2791431)) (q (w 0x9e45c9422b84f2 0x91613c8c5e8463 0x242212cc40b014d 0xbca132c90d001e) (w 0x3546f3427188de 0x132c26e801684e7 0x1c243e3870484eb 0x61473742778d2e)))) (q (q (q (w 0x2d0c47786ce84f3 0xd841258d8c8523 0xc9c4ab82cf05b6 0x5ec64e829b161e) (w 0x188413b429d928e 0xe841a48020856b 0xad4493859f10da 0x24ac3e9829d05ea)) (q (w 0x24bc1fc83151202 0xd6c0878827128e 0x1974290891d02f6 0x20443d287b7100a) (w 0x202c4258809149a 0x24cc49783f90a6a 0x247424e817b0056 0xae0f285728043))) (q (q (w 0x17b43fa81d11905 0x32c457d85410a6e 0x2c5a0e8c70f140e 0x253462941e581b2) (w 0x614685429d93c2 0xaee01b8c16856b 0x11bc007850d0455 0xafe2858bfe8457)) (q (w 0xb3e4f0899f0921 0x54c5f282d51b19 0xb5c62541538f32 0x20b42be42d184ce) (w 0x17f43d087c905b7 0x6da16ec2fd150a 0x3492176c4ad1972 0x32ec53182ef85e2)))))) (q (q (q (q (q (w 0x245a178c0c90f32 0xbf445e43338566 0x9440be8a80868b 0x2c1c11a864a8693) (w 0xb6447f8cc4846b 0x1e821aac4ad036e 0x109400c42db85b6 0x14c14f4019884e)) (q (w 0x4fc011828a80a7 0x2362011c97313c2 0xa7e466813f804e 0xbd419182d71371) (w 0xe3c461817b1336 0x261446e436191b2 0x5ec00788d106c2 0xd8646c838f1186))) (q (q (w 0x7d42c8814d1371 0x266c15b887903de 0xade1c7830f11b2 0x266c15b8b9510f1) (w 0xc3c3bc88d9001e 0xd963318446856f 0xdee44383e71829 0x6221cdc0430e79)) (q (w 0x8921cec38f061e 0x1e1a112c07b00ca 0xd8a1d2c5750632 0xd1c1a743638a2e) (w 0x118428e80ff01f6 0x1a4c234842316e2 0x91c05040fb91b2 0x21146488d2b110e)))) (q (q (q (w 0x230c2fe8a5b104e 0x3c468859d071e 0x157c1358e6c8143 0x206c1438dbf0faa) (w 0xbd4029426b8f1e 0x25a44df86ed1182 0xb2c4dc86ad04d6 0x1c6450886df0db2)) (q (w 0x16742a680a111ae 0x23dc1d383b1119e 0x12c05e833b0766 0xe54623843d007a) (w 0x233446e834706e2 0x147c28b851d06c6 0x1a1c46284ed0a1a 0x108c1c788c311a2))) (q (q (w 0xd64363869308d2 0x236400780fb07ba 0x14e079845e8097 0x1a4c23484230096) (w 0xed446c404b91b2 0x12c0b988cd0a1a 0x85c46c404b91b2 0x1c8423986308143)) (q (w 0x62c2a440fb91b2 0x1c8407d8b850802 0x236423980a111ae 0x11cc38986308143) (w 0x3ee46c80a111ba 0x1ebc4dc89e10155 0x221c59b88c103fa 0x26cc2aa830f1086))))) (q (q (q (q (w 0x235c2da8c830806 0x2e140c584550a92 0x1c4c582889501f6 0x234c05088dd05d2) (w 0x234434388c5115a 0x14941c788c3001e 0x18c2050c8d908e6 0x284597871b09a2)) (q (w 0x2372050c8d908e6 0x159c19c40ab8e26 0x2dc40c86810886 0x3c0b587f90172) (w 0x2e5c1a383e30d76 0x1a1c38588ad0d1e 0x26e415483c91a4e 0x2334013899b0616))) (q (q (w 0x36c207dc8d90142 0x3ec0c388871366 0x327407087b31096 0x26e446082d705a2) (w 0x4dc1e485990552 0xbd41c788c302f6 0x186c46b85fb1336 0x22b43478b97068e)) (q (w 0x9c69386870e16 0x11dc46c80a1119a 0x11dc46c40fb91b2 0x1aac2d781f8842f) (w 0xefc135c6870e32 0x234401382170d2a 0x12c46588d9001e 0x3ec46e80a1119a)))) (q (q (q (w 0x220c3db836085d3 0x232c00788d113b6 0x12c58c88dd004e 0xba402080a1119a) (w 0x23641c788c301f6 0x30c0d483a48617 0x1eb41518a3b12d2 0x327407180e50706)) (q (w 0xb5c1688267119e 0x235c13589b9035a 0xba446080410616 0x3ec46e8b19042e) (w 0x230c46288d302f6 0x234402588cb071e 0x2844668027001e 0xa340fc40fb91b2))) (q (q (w 0x28e34780a2835b 0x237400788b111a1 0x3ec44a84df0146 0x23644568687004e) (w 0x284466804b1196 0x85c0d688d6842f 0x225426f804b1196 0x284466802701f6)) (q (w 0x1c641df41ad91b2 0x137c05188dd035a 0x233401380fb112a 0x234434388ad0142) (w 0x12c46588d9001e 0x28426d88788143 0xadc3fd887881f7 0x69446e86bb0e16))))))) (q (q (q (q (q (q (w 0x13b446c800f11a2 0x12c46581f90142 0xae438f89b8835b 0xcd44668799102e) (w 0x230c46e80411162 0x18b42b481f9071e 0x234402588cb06be 0x6b446088d9001e)) (q (w 0x257c2f68878835b 0x28446c81ad01f6 0x3ee02588cb03f2 0xd1c1e983df0c91) (w 0x2842d785e1051a 0x236407d88d70e32 0x3ee02588cb03f2 0x302414281f101cd))) (q (q (w 0x7043cc894d148e 0x295c441887b10fa 0x237402086af1276 0x12c465842f11a6) (w 0x3c46880a109da 0x23641c788c305b2 0x230413380fb11b6 0x141c2da8e8281cf)) (q (w 0x3c15489b901ce 0x9c46684730d0e 0x2f92073c8d901f6 0x220c0e087a5118e) (w 0xb6413389c114ae 0x6b64dc88c10082 0x231446e86af0552 0xe3c461800f11a2)))) (q (q (q (w 0x13b402588cb11b2 0x155407d88db0142 0x2334050851301ce 0x39e46c80fb004e) (w 0x39c3898721149d 0x13b407d8027119a 0x234402588cb0142 0xc02025c8d9001e)) (q (w 0x150c6f080ff14fe 0x2fb4286857101a6 0x221c23686930326 0x69464888cb11b2) (w 0x17f431685770ad2 0x12b4466887f1096 0x253454684bb112a 0x12c4648d8310f6))) (q (q (w 0x2362050c8c30992 0x1bba050c0a10562 0x23642fe86e504de 0x18dc104832081a7) (w 0x35944dc40e7849e 0x18cc2988dcf1076 0x1c6c4668d2b063a 0x155446985cb0dbe)) (q (w 0x3ee16580e711b6 0x233438d81950a95 0x18dc1f389b307f2 0x11c446d80fb0c6a) (w 0x12c46482bb1196 0x26e41788c0881f7 0xaec2aa88d301f6 0x39c3cc804b1192))))) (q (q (q (q (w 0x10413181bf0f6e 0x212c4d488e11182 0x34c441887f1102 0x230c46c85fd0dca) (w 0x18b42b480a1071e 0x1c6414640a18aee 0xaa40d688ca81cf 0x9c35788cd1386)) (q (w 0x155446280e711b6 0x236405088d70dca 0x270c0b988cc8143 0x2860508a0a81f7) (w 0x146c28a85ed1bc1 0x9c051877912be 0x12c45688d90d0a 0x37820b9c0a111ba))) (q (q (w 0x15044aa8c6517e2 0x1a644e1846d17d6 0x15dc46c81958a16 0x7c638988d8835b) (w 0x233405088dd035a 0x1a1446c40a182e6 0x232418388d8835b 0x98e46582178096)) (q (w 0x12fc0b988cd0142 0x5ce1fc8abe8143 0x4b6214812d1401 0x3782135c46f16d9) (w 0x11c45b78bef06d2 0xd14101817b112a 0x1e242dd8b89072a 0x12c46488c511a6)))) (q (q (q (w 0x9c363838f1186 0x82418b8d2a84df 0x17f42cf826f049e 0x1172104c38f1186) (w 0x196414b80e108e2 0x25a44178db706b2 0x18d442888450f4a 0xe3c46180410412)) (q (w 0x167c37288c111b2 0x8261fc88d10bfa 0x10ec137c0bd0405 0x822146c33d1692) (w 0x13dc46c82098552 0x2bd41b842b189da 0xade349846d0602 0xae617a86130081))) (q (q (w 0x17f43728827105e 0x221c0c6879285d3 0x378417488451922 0x13b41de83c5056e) (w 0x11b446885fd0b3e 0xba61c788c30d26 0x11f42a18bed0f15 0x112427684fd031a)) (q (w 0x8140f687fd119a 0x324431d8635110e 0x230c466846d11a6 0xb2c3cd418d871e) (w 0x1ab438d86dd0a8a 0x17f46a486eb11b6 0x21443db838f1186 0x209c15c884512d2)))))) (q (q (q (q (q (w 0x11b42fe86e5108a 0x7b61c788c30d26 0x7b4648837b0319 0x1a1423688c305d2) (w 0xac446688d9071e 0x167c05084ed0aaa 0x63625388d10bfa 0x64c38d80310645)) (q (w 0x230c2a1854102ea 0xadc6f04205871e 0x221c10284090806 0xe3c23688c31922) (w 0x21fc3db884b11b2 0x17f42cf8b5b1106 0xbe4505420591a2 0x12ac1464205840a))) (q (q (w 0x267c42589a9116e 0x2c6c43d887f1102 0xe3c01388c30d8e 0xfe427884f711b2) (w 0x23244628205119a 0x17f42cf84ed0096 0xd646b6420591a2 0x92c6958845105e)) (q (w 0x167c1c788c305fe 0x13b446c828d8bfa 0xdec31d42b191a2 0x230c0f6824b1922) (w 0x23641c7868508da 0x23442fe859f09da 0x8140c682b1119a 0x63605084a70aaa)))) (q (q (q (w 0xdda073c0e701f5 0x236207dc33d07e2 0x39e0c688d701ce 0x2362029c69300a5) (w 0x23740d6813f0146 0x22b405084ed01ce 0x129c38981948143 0x28446680e711ba)) (q (w 0x98c46640a191b2 0x2843bc88d9004e 0x27a443440a18096 0xaec3578aa90196) (w 0x3c468804b1192 0x32e372838f1186 0x27ec21583dd198d 0x1a4c5b789b501e6))) (q (q (w 0x3c44a80cb1196 0x39e69982ba8197 0x270c465818d9372 0x232a0cac04b1192) (w 0x2a5c10b8de1057e 0x23743478713154e 0x11e40ca88d70196 0xada065c00f112a)) (q (w 0x22520d6c00f071a 0xc6c4654195832a 0x654286800f11a2 0x7b616b82a2832b) (w 0x23640ca818b0195 0x23440ee88d68197 0x236c46c800f1386 0x65606580a109b2))))) (q (q (q (q (w 0x12c464819911b1 0x37840f882be8333 0x11bc05084d7098e 0x232c0ca88dd0322) (w 0x29ca065c0cb0332 0x282a0cac303037a 0xebc1c840cb8196 0x4fa0f8c4e5175a)) (q (w 0x81606588cd0d8e 0x327446b82f51679 0x14d43d784ed07f2 0xb5c3af82cf0a5e) (w 0x12c464817b018e 0xe7210bc38f1186 0x5c4117814b0406 0x221c0ba808f01e6))) (q (q (w 0x230c24e8ce10a6a 0x52e1fc851b071e 0x90431a8a75170d 0x266c69385690bf6) (w 0x202c42588d9001e 0x2dd446b83f90296 0x13342708de10a36 0x22b44dc8217112a)) (q (w 0x32c46680a1093a 0x81415d88cb11b6 0x8220a5c04b1192 0x17f42768b1b051a) (w 0xe3c46888c301a6 0x20144b488d9001e 0x12c46482bb1196 0xb34167887a81a7)))) (q (q (q (w 0x17f414682091636 0x80c46888c3017a 0xaec465800f071e 0x34c29684ed0a6a) (w 0x13342708de1077a 0x12742aa820511b6 0x12c46483f90142 0x52c46e80cb119a)) (q (w 0x11c44c440a191b2 0x235c46c85af01a7 0x232415d88cb0142 0x28610288db0096) (w 0x5ec16b82a30c81 0x2254063838f1186 0x28446c804b1192 0x52c46e80cb119a))) (q (q (w 0x32e17e8c9c8143 0xaea050c0a11371 0x1574584414b994e 0x12b416c8de9198a) (w 0x1e7c5ea4203929a 0x20ac52d835908c2 0x14c276889110fa 0x233c37086770d5a)) (q (w 0xe3c46186930142 0x3c46885fd0d06 0x235c05080ce840b 0x364c275805c819f) (w 0x29c439987cb0e9a 0x12ac1bb80430182 0x10e1fc88fb10c6 0x221c02881dd0155))))))))) (q (q (q (q (q (q (q (q (w 0x11b414a88db0d6e 0x1a4c467804b009a 0x18b400785b511a2 0x23641c788c30142) (w 0x21ec2948a6e80a3 0xb7c43382a3100e 0x234c24e82050596 0xab40138449118a)) (q (w 0x230c00788d10bfa 0x233c02588c9071e 0x105c136405d8142 0x13dc278805313aa) (w 0x70402e8a9109da 0x230402082dd037e 0x112446288d30552 0x172c1c788c3055a))) (q (q (w 0x23742fe89450b9e 0x23442a6804b1192 0x233c1fc85a1001e 0x2d3a029c4710142) (w 0x9c34180530e16 0x16d44dc8051119a 0x18b446c800f0d26 0x284467804b009a)) (q (w 0x166c53a8b6080a3 0x9c34186991936 0x14446b88ad0e22 0xa24460405391b2) (w 0xe3c46184490552 0x23442a68563104a 0x232405088cf001e 0x12c02689b90096)))) (q (q (q (w 0x234405088cf0b3a 0x14c46e88d9001e 0x21ec65d886680bb 0x359439c83191106) (w 0x20ec41c8b810706 0x2ae13385dd106e 0x3ec54883590af5 0x10405584ab07e2)) (q (w 0x234c23882a91182 0x12c4648449118a 0x16741c788c30d8e 0x3c46880a1119e) (w 0x15e435141dd91ba 0x3ee07d8afd06b2 0xe143d38cc3055d 0x2eac542857f01f6))) (q (q (w 0x11c415488c104ce 0x12c46488c511a6 0x15341c788c30d26 0x233c00788d10b3a) (w 0x27d41e188fb0142 0x208c3d28799104e 0x77439788251036 0x13402e89b90352)) (q (w 0x14409f804b1192 0x284467859d0a9a 0x237446c800f11a2 0x9bc1d1405d80a6) (w 0x2ac2bf83811692 0xaa4460804104ce 0x37e410389b90356 0x250c413880b0e5e))))) (q (q (q (q (w 0x1eec3e087a5133e 0x167402e87c50f7a 0xe3c46888c30a9a 0x4fc36388d9001e) (w 0x2314469805311ba 0x12c02684491192 0x10602880a1119e 0x12fa029c7f10781)) (q (w 0x17605088cf0b3a 0x14340c282b50711 0x6b402888d70e42 0x236402088cd08da) (w 0x1040cc88ca8083 0x12c0208779053e 0x12c0c688c88083 0x26e2028c041112a))) (q (q (w 0x12c46480ab818e 0x2bb207dc041112a 0xa4209fc4af02f6 0x236c01884bb0b9a) (w 0x4fc466846d052a 0x33c02685b501f6 0x232405088cf11ae 0x1a4c02088950096)) (q (w 0x3c46880511196 0x3092067c38f1186 0x10e432f8657143a 0x26e409fcb1513ea) (w 0x225446488db0062 0x1341c788c30082 0xc605088cf0096 0x11b4018818b00a5)))) (q (q (q (w 0x33c39080511196 0x26e40f688c08063 0x230c02088950552 0x11b40298175071e) (w 0x14446580cf0e42 0x12ec46d851911ba 0x225402588c90062 0x6b423680cf0082)) (q (w 0x232405580511196 0xc602088950096 0x23f446e82171371 0x1cbc66982071666) (w 0x267c1f88821100e 0x3ec55c89f30fbe 0x12bc0bd86c706ba 0x17401888cd004e))) (q (q (w 0x12c46488c5009a 0x1444658041112a 0x23442a6838f1186 0x18b405088cf001e) (w 0x245a013c8d9019e 0x35941f9403197f2 0x1eb4422887f0646 0x27a427d81bf105a)) (q (w 0x69416e89b10bfa 0x24cc0cb82fd124e 0x2162020c92b180e 0x1c0449780410fe6) (w 0x248445d84d10a4a 0xf9c58d88a88083 0x20b4422854310fe 0x13b427d84f9037e)))))) (q (q (q (q (q (w 0xb744d885fd13d2 0x65c17e8927034a 0x5d415e870f1266 0x684380892f0082) (w 0x24842688525180e 0x26e419982b308ea 0xacc5a5404192de 0x14aa020c0270082)) (q (w 0x1c3c6588afb19e6 0x7444dc404b89a2 0x12c2f681911d1a 0x1b82025c4d11962) (w 0x3934043821d0d7a 0x136052809d0812 0x65c0ec836d0e29 0x2240258189009a))) (q (q (w 0x11d4020851100be 0x5dc48e889309a2 0xc54352817502f6 0x390c14780d11206) (w 0x35c453803701b6 0x1462248b4b01b2 0xb5c05e82a31265 0x11245a580d7114e)) (q (w 0x14e028803701b6 0x2d2c23a804b0081 0x1761338c888097 0x21e13382d71445) (w 0x7fc655849d05c1 0x2754497873700e2 0x268c41e8d3d070a 0x13bc14387971352)))) (q (q (q (w 0xbdc17d826709e6 0x24ac043832900ba 0x251c4a582d71202 0x1784386864a80e3) (w 0x16642cf85fb125e 0xa4c32d896d0b06 0x209c0388031126a 0x1741af8449128e)) (q (w 0xb5c0438329048e 0x2754251841e8063 0x201442489a30b0a 0xbdc04380310f1e) (w 0x24041af805d05f6 0x13bc29940319256 0x1eb44028585107a 0x61c525405d87f2))) (q (q (w 0x91c128889300e3 0x81c1634087925e 0x20e44208cfd0c4a 0x161429a84a30f4e) (w 0x27844d482831346 0x21c19487af0f6a 0x24bc1fc805d1296 0x1554018892700aa)) (q (w 0x2f449589010d8e 0x344481803d05ae 0x229c01b80db01b2 0x1b940288b4b01ae) (w 0xc54029804b123a 0x11f43c040318892 0x31f45ca87f5124e 0x21c316870d1856))))) (q (q (q (q (w 0x1ebc4d185850652 0x1e5c4f088271352 0x2a8414382f50f1e 0x12c48e80311242) (w 0x99c02880530dca 0x240c05e83151202 0x229c16b80d901a2 0x36c2248b4b01ae)) (q (w 0x23844744031806e 0x26e2018c0310097 0x46c03180518312 0x1040f283371c86) (w 0xc5445d88e111d2 0x11d4619842709a2 0x14e2248b4b0062 0x240c0f2861f03f1))) (q (q (w 0x110423f8da118f6 0x2d2c26f88bb0d4a 0xf440e240558892 0x111421383370032) (w 0x1cc03d87dd1c86 0x1ac12a8cf1013a 0x268404686a503f2 0x11245a584df1176)) (q (w 0x11345f287ee810f 0x25f40718bdf1282 0x13b449985eb05ea 0x22e42f08905009e) (w 0x2c841b68a0d1956 0x99c1ac83d100f6 0x26e40e289e3013a 0x2474480825519e2)))) (q (q (q (w 0x22ec4d0808d03de 0x15542248b4b09be 0x13e02f803d010e 0x22ec4d0830d00a1) (w 0xac4dc405189be 0x23dc52885ed0aa2 0x10cc0938e5306da 0x1440b48a3d02e2)) (q (w 0x22ec4d0808d0d4a 0xae0038b4b09be 0x28f42198cab1641 0xac6e482390466) (w 0x23418a805f009e 0x2d2c26f88bb1342 0x240a015c0870892 0xf64280804f91ca))) (q (q (w 0x31d2028ca9907a2 0x1ea449381a71ace 0x19f417a82390b2e 0x24cc189840f0ce6) (w 0x394c1e980bb1392 0x239409182cb09da 0x1ec4818427101e 0x278c04e826700e6)) (q (w 0x95467889b9054a 0xac028802700d6 0x268404681f5062a 0x11245a584df1176) (w 0x229c0be8893010e 0x5d4029891d02f6 0x224c02a810d0062 0x24740bd817d114e))))))) (q (q (q (q (q (q (w 0xae018817500a6 0x2d2c26f861f004d 0x14672180310892 0x1a7c0168c1f081d) (w 0x4d4222838d0716 0xb60fa81ef0172 0x15634f810d087d 0x1940c3816f10c2)) (q (w 0x17e04681ef1c86 0x12cc3e5895b0659 0x43c1ad82fd14ee 0x8dc1198b02810f) (w 0x111404e89c50ce2 0xd3403b892f1a36 0x21c4998e53172a 0xb402f84ed03ee))) (q (q (w 0x24ac5a586a51202 0x3ac070802b0062 0x6c07888e90892 0x14c48e8e4300ca) (w 0x23402888a7030e 0x842028980805b 0x2d2c016865d09b6 0x3c447480e10892)) (q (w 0x144453818700a6 0x10140948026805b 0x2d2c32e8021011e 0x860c380530892) (w 0x1dc34f80190889 0x191c492405f80ea 0x7e45e283510bc2 0x21e12f82610d7e)))) (q (q (q (w 0x102c00680191401 0x29c5b1815d02ce 0x10145d740a1813a 0x21c050805f011e) (w 0x390c03a805480bf 0xc244be893280ab 0x22ec10586e71372 0xc243954087862a)) (q (w 0xd440fc84ff0dce 0x19c433b80870076 0x11245a588bb0d4a 0x55a050c91d062a) (w 0x1afc62b86e10586 0xd440fc86e704b6 0xf4c1ea80a1088a 0x1a940478b2b013a))) (q (q (w 0x61c2248b4b1176 0x59c50040a180ca 0x342078b2b02ba 0x360c38445069a) (w 0x77c0eb85930c51 0x21e18a820b010e 0x251c14c8df71c3d 0x18a402e85771296)) (q (w 0x534184826705a2 0x1a2c39589b90426 0x21c05383ab131e 0xd3401d892f062a) (w 0x1e9c3be84491696 0x43c4958901072a 0x17648e835b114e 0x6402e84ed17a5))))) (q (q (q (q (w 0x19c433b84170cf6 0x1540508a99001a 0x8402f892f07f2 0x247402888a7005a) (w 0x1a940c3806500a6 0xac0188b4b1176 0x11240778e4301c2 0x166a006c0f111d2)) (q (w 0x39dc53940198d32 0x86181894b12d2 0x9c03380611205 0x245a015c247013a) (w 0x9a006c0f3001a 0x16c4013402d8362 0x1463588ae28063 0x14e2858109004d))) (q (q (w 0xdfc1bb801d0735 0x15609188b4803b 0x99202eccc31069 0x15dc0078931095a) (w 0x21e0f8815880bf 0x2861ff81790a69 0x24ca035c06b004d 0x672055c9170d52)) (q (w 0x1f2c2ac84a90906 0x298c5da8a8d00a2 0x27844a68d9918e6 0x99c20c82d90d5e) (w 0xde205cc0c10192 0xcac0bf83f50132 0x13e4225876f0f96 0x323c6fb89bf13ba)))) (q (q (q (w 0x1f9c43d83230642 0x2e43d7879d0f7a 0x106416c80c90182 0x3a6405686af0fb6) (w 0x2ed45e1858a8133 0x21d441b8d7d086e 0x1e643a989f50f5e 0x129425b879713c2)) (q (w 0x2640db8c090a46 0x106416c86af1d32 0x2b6063813e8133 0x182a05cc5ad004d) (w 0x18c01340bb830e 0x33e0e4802680c7 0x36e07680f51205 0x115a075c1c7004d))) (q (q (w 0x9fc3df849f0956 0xb8c15d40ed8692 0x3c64a88b3881df 0x3ee4818e4312b9) (w 0x462084c2b3004d 0x224656410f8caa 0x4a601289ec8233 0xea09ac59f124d)) (q (w 0x1c5c63b413f874e 0x55e0f38026829b 0x2b220b4c5b3004d 0xda20b7c69901e6) (w 0x63c4c141798a3a 0x63638b8ac68313 0x3f206ec0dd1651 0x1a5c08340fd870e)))))) (q (q (q (q (q (w 0x66634c82f2820f 0x28a032c06504e5 0x2e2c15d40a38d06 0x69623a8b98833b) (w 0x24520d6c69904e1 0x3c5ab41b18016 0x71e34c8ad0838b 0x33420e1c5bd0385)) (q (w 0x3c13b41c98b42 0x74616c829c801f 0x148a011c0c30045 0xffc10a41d785b2) (w 0x776386823483b3 0x225a056c2e50159 0x96c01341df84ce 0x7c612e802683cf))) (q (q (w 0x9a0d7c1af004d 0x95c01341f784c2 0x81612a802683f3 0x9a034c069004d) (w 0x184013406780ce 0x9e0d9802680c3 0x6ce0f8802d02ad 0x32cc1878a6b1111)) (q (w 0x19c05342078202 0x962104c07503ce 0x188c007420b83ee 0x13dc5c442158622) (w 0x7ea10bc5350a66 0x2d7a0fcc1f103f2 0x2b540b8867707ba 0x60407986990a3e)))) (q (q (q (w 0x8ce51188ae843b 0x27d43cc88731bd5 0xb45b542358fc6 0x90634485ed0b7e) (w 0x77a103c51f040d 0x174c3e587a713ba 0xb6436686d10d62 0x1544013861084ab)) (q (w 0xd442c442578b52 0x276c5ac882e84b3 0x7dc64b425b92d2 0x97e4fb8c1a84bb) (w 0xbf404cc0990575 0x49436d892884c3 0x4960b681710246 0x98e22883c5089d))) (q (q (w 0x3912132c0611749 0x5a136c0b901d6 0x2152137c4d5098a 0x36745cb42718a12) (w 0x2c34c810704de 0x7e432741078a16 0x9ce0e0843484df 0xc42f281f10ca5)) (q (w 0x846200821083e3 0x1a642858bdd193d 0x7ec0168ae884ef 0x199436180170c46) (w 0x2c3818adf0e0a 0xf6c13b428d8aa2 0x108c23383e50e0a 0x28a400b42918a16))))) (q (q (q (q (w 0xa562338a251562 0x1a242f7802d0ad9 0x18c03489288533 0xc3c080823c853b) (w 0x12141c2423d8a3e 0x10e2188042853f 0x7606084310039 0x116a152c02505dd)) (q (w 0x1c1433b8c6f176e 0x62156c6990e06 0x5a157c9e505d6 0x21a0edca6b03b6) (w 0x331421d82cb017a 0x12b44cf833b175a 0x1ec0458016810f 0x5a045cb91014a))) (q (q (w 0x22c158c4090806 0x22fc43b82be8117 0x5a159c70f0bb6 0x23c00b42b78a1e) (w 0xaf6182821c8573 0x61c2c08433002d 0x1f2c2e986d0857f 0x103a163cdd100a2)) (q (w 0x29c588821f0756 0x1c3c08342df80f2 0x1e40f380a6820f 0x1a5c5be42e18306) (w 0x9b433a8d0285c7 0x3fc6e4426d8d2e 0x3fe1b580cf00c2 0xb963bd80030e69)))) (q (q (q (w 0x7ca146c5a90519 0xc244c982e303f2 0x2e430a86970a26 0x2e7a0f9c71712f2) (w 0xa84396418f831e 0x12c4557423d847a 0x1db434d82b68543 0xade28586990e2e)) (q (w 0x2902169c2d315ed 0x19c49442e385b2 0x31141b8406180c2 0x56c148406787ba) (w 0x1c5c14a86991472 0x14e005805282b7 0x1a3412c415b82b6 0x63e06b818e84b3))) (q (q (w 0x2f2a148c0d91251 0xae405242958062 0x7dc15cc183192e 0x101400b42e980d6) (w 0xae60fb8c970572 0x17042de8db7054d 0x5b4091829c854f 0xbce14c8b6a85e3)) (q (w 0x2d7a17cc0270add 0x8ec1ee8ca90cfe 0x3dc350830d02e2 0x6d613481b48477) (w 0x23a44768b530145 0x9a6005849d11c2 0x9a449882a911d5 0x13dc0814269895a)))))))) (q (q (q (q (w 0xa2c2ae85ba8207 0x93c125863510ce 0x34a43cc884b063a 0x180c441887b10fe) (w 0x3592154c3f91026 0xa7c69485c70c0a 0x12ac24f82a91712 0x147c05142a98a52)) (q (w 0x28e24e89fd0016 0x9940468d1d1341 0xae00582470056 0x99410e81e70589) (w 0x9ec0aa892901fe 0x2c28f88e50596 0x23940158601058b 0x210c09242ff8a3e))) (q (q (w 0xc06005807300f2 0x2934021c9a90085 0x1ebc3d887b5133e 0xbfc19083038192) (w 0x2394180802b058a 0x224c6ff851f01e6 0x4dc24e844901da 0x28c495893304ce)) (q (w 0x316a015cc0704d2 0x200c3708d1d0cd2 0x10b453a81fb0be6 0x874681891903b6) (w 0xbd428f818101e6 0x24cc34c86bb0056 0xae005849d0146 0xa7c4ea86051501)))) (q (q (q (w 0xf3c4e782a68147 0x6d442e80a281db 0x40c3d381e90606 0x28e1fc84ab093e) (w 0xc641668c351105 0x7a629482670552 0x1e8c4cf87c10085 0x23c4064879d0f42)) (q (w 0x23a2021c0a303d2 0x301c02180a3841e 0xbf405140438892 0x1b1c01580ed0086) (w 0x424497402b91c2 0xfbc129402b8056 0x13dc64a8383138e 0x60c15c404385fa))) (q (q (w 0xc8c3ae88f08147 0x5a406940ed85fa 0x220c111839681a7 0x13dc30686ef138e) (w 0xfc0e6416985fa 0x20444ac8a530f4a 0x325410b86c5078e 0x37c44ea8b8107d2)) (w 0xb5417e81b51aca 0xb6c66c41cd8546 0x99c3628bab037e 0x37f))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,11438305440071300866067),(2,6287759922768338584462920419164164),(4,571997517233665424539738456211),(5,163),(6,1139547055301206081),(7,631421964366411451708906930366),(8,9408839372927153684625),(9,119860593524871),(10,11806479192865823432752),(11,14631420108),(12,9445881516149850865826),(14,8296317647994807200082781341655061),(15,11363464594521126412293),(16,15237582629110666403887),(17,126032730542822310992363525),(19,15369281669),(20,515044718533180521813973803150),(21,42041703677364511949977705651842326581),(22,15369347237),(23,62870636594532526574338181),(24,16175145189),(27,16979255381),(28,69823436044575709332676740),(32,1139536065151549495),(33,11601918237787015433623121841536260287714094841888),(36,999917878961578119),(37,2031670),(38,2821381868268127356707595703803203007013781636),(39,9150584980634030096516),(40,1711436583985127484),(41,1148550411634614487),(42,968371786956832915),(46,13318932063474063417350),(47,1135034113918247005),(48,9799082121),(49,1122439),(50,882795697455374469),(51,8486502186286723874976),(52,1122437),(53,1187977),(55,15385147562957692182545),(56,8855446058464609181831),(64,71334740861516989099909253),(67,69291121002170078033085543527498915925),(69,557138910629564697202163515527),(75,549710667369788644338594611334),(76,2576128489249363464843608396849205),(80,12987016787981905403921),(81,1085487367500996744),(85,9372063008610239520862),(86,37782326446710080351412253),(87,15827698258648691277843),(88,123709890871453),(89,15348200035464847679556),(90,1085494519158989007),(91,100067571884085),(92,16175145191),(93,999912929481638033),(98,4868323061667661521313334088073349),(101,96718751479049958212427805),(103,15503515783),(105,139104932995287),(109,136353871487108),(110,8043753310768690602117),(111,954848892909838389),(115,47834460495901),(117,15503581351),(118,2576078971042591243035253535932437),(119,1531277205459083332),(120,77078356169959121633337548),(124,37782510824075525559132180),(125,74961592026247635802398852),(126,8892371100950639321293),(127,127008022601863),(129,38387564173818284277743648),(131,1148557008704381143),(132,249),(135,487304788603388880635069062201090287026220),(140,9150292210923317878916),(143,11363649242107861958661),(146,549702807765550169408197017732),(148,3099219652964123844614),(149,123709353992325),(150,76472749435906351315771549),(154,136354877808745),(156,1153060608063275196),(159,63173937978606307440132229),(160,837769598262722613),(163,8191210138977971642510),(165,38386973832974677137874972),(166,77077913344507014826090704),(167,93545788319236484493689431086243080891880072185905180),(169,39553070138614904739403911506344128523107070787590),(171,1044931881714614408),(173,1148550411231879381),(177,1950163646374445088),(180,314466089344490572443879333920),(183,140202162667718),(185,12987070839973862948949),(188,118761685901447),(196,972863841242325125),(198,9408924968811891384480),(199,8117526771865392226449),(202,11437553313092724973575),(203,9372085527150213128245),(204,1148544363515281623),(205,1324114368627269638),(206,12986944728738264948768),(207,139103053660317),(208,139104395993301),(209,1135012671898484789),(210,1139534415213011078),(214,1148544363917959383),(215,11611185285),(216,1040453574210543748),(217,8892375604547246407816),(218,2398355985198288732180),(219,4612100396326712680468),(220,139103053717710),(223,1416238894686969730670275033863945491736551468),(225,274853519207739438184538759212),(226,631425591586592153365460287678),(227,631425892895660309342859083938),(228,15385147569556373020732),(229,1040432131183337622),(230,95042366073922743422606375041691079850275715059810324),(231,309517654655852330344134361124),(232,15385147566805177770004),(233,5111711971772292256281481385705525),(234,1035927981531652230),(235,314474553079606475708776751124),(236,4169401061503622676497),(237,77076954019223093321638038),(238,5172640920948884669455339540160674),(239,8194355942810861777646657154154518),(240,1139547060267884750),(241,386275680263920817619081814069),(242,1031445275444158597),(243,11879686289),(245,11437661439067005837365),(246,38385793097221177249865748),(248,1153054011127627949),(249,1148550411634614434),(251,16174686353),(252,132503634845858),(253,102266259734690),(256,9298276022415903858738),(257,126035128835760413234176053),(258,11879702673),(259,9408807852129016610960),(260,936843840987472005),(261,8892253969422276984968),(264,633901471333094497890808266959),(266,77077876478042664596930735),(267,8276094666464844360088008698380320),(268,9003024536647970824339),(270,9408920467960707399837),(274,41874921398445463645601192385522475061),(275,13503521126143398363185),(276,5111761502976050173704969630416949),(277,4685793756448061462810345623232565),(278,1108007568621101203),(279,999885439275024526),(280,5030572429837740226421119087943733),(281,67128305961886399807326534551321444372),(282,12581242458804897357860),(285,8486502191233452335264),(286,77078319276470423518896311),(287,67103500285673813031698580),(288,5132024103121443125869674379886749),(290,5111724359635903771192778510401589),(298,284361177800778518173198787046958210091618364102639620),(299,127008962683013),(300,8449581681490282053765),(301,8377170021390408568896684271919166),(302,8892253969423082332296),(303,309510702520584188195590545428),(304,314468809722822688579541983285),(305,1540278906820091926),(306,792721505079361671),(309,1013431976379170999),(310,1148550411634589871),(311,77380144857966262831497378),(312,77380144799410672119767247),(313,6896281739663130883595460829044756),(314,121510330744989),(315,77077507516135194125549774),(316,8302034736750716412046),(317,990895282651799685),(318,9408979023553500029150),(319,4169401060404111065105),(321,11363464595622852853780),(324,1072094460589134904923127193636),(326,633902378211953675046242336958),(328,117107988775046),(330,9445818459157528420528),(332,1139538264443338925),(334,1196169),(336,12987070839973862809632),(337,38385793119740276307656724),(338,262473513872351470606270898197),(341,628940642424331268322118254734),(342,77380661330763833635692734),(343,633902378470253120376727158941),(344,123709689569425),(345,53174292472315770006205388393967788092),(346,9445818456959444689053),(347,9408979020803848470743),(348,8892312516218238148744),(349,8322211925),(350,9408920467960707424413),(351,9408758316379996864657),(355,8032775075259019681438149892390972),(359,15384998935372755279892),(360,19647332212729982784610326),(361,1711436584052023349),(366,314470925970277376929588224038),(367,39881383598817348051967330852317307016),(368,936843840786145416),(369,37783433282878050243330084),(370,983018086707139712522848878596),(371,14020088508101261893661),(372,1085487370923647121),(374,314474552489405253587300704309),(375,262473513872351470606270898180),(376,8191210140627708854409),(377,42041784859019080178030199887916974237),(380,1062977070777794693),(384,77077212075463599038013581),(393,9372022455321329352886),(399,210469454010727376716709494813),(402,4612122911576070422557),(405,32039855016569794759639046),(406,14648255077280829849604),(407,1139532766214004893),(408,589386673847065438610858665177499052711982),(412,15436906723),(415,15385147569556373119061),(420,34156213156237182209867793),(425,125358554316997),(426,1032512118910716586802417246261),(427,125358017388676),(434,9039940546092263465166),(439,19647332212727234408218646),(441,589328980125787105439928926342),(442,116561924366471),(446,3568273057008844520987282489614878585668354080),(457,604183958291987807583545737422),(460,14905446628856175190060),(475,8302034751047588905101),(476,343040685466027991641699281211697637982344),(486,77380587431177754084917405),(494,15436669071),(502,12987016787981905879119),(507,111225344864159682825822285),(521,131956429430928),(522,1071984270166769830),(525,11843381705806361255968),(537,9408771827179080302737),(543,990910679573102740),(553,1540282755446136839),(556,35893476405906341103971200473248530449),(558,999917878962077846),(575,1139529467276009619),(576,32039855025580842439712786),(577,3800421137435417001991),(579,1130524467044843668),(586,42207532655818064223487422742362464392),(587,8191327264454791561351),(588,68010194893611054185111712),(604,1315106069726666765),(606,314474552821352054828417941533),(608,2515281262251981731506388558430236),(609,1117016417478811854),(625,4612194980717128065053),(629,1585320401457127441),(641,9076811514592278274198),(647,9335137992517187469517),(648,123708950937735),(667,9445881522747256512685),(679,614073270296196918405652258838),(681,1144046262788145326),(683,56498437525999524954790058430921080836),(685,9445881507354093748381),(690,631425893596731163034866958493),(693,5030641768989042606747434027090053),(695,1062977070777794724),(698,1823994134176776196),(704,1148538314254688406),(724,15638257893),(731,4612077878327770497053),(737,1135039063399170220),(748,9335178527112722612397),(757,626473226892776360596723966005),(762,77380587539282836839481501),(763,8744770122914773704864),(771,8080633258976881049740),(782,1153061708514443439),(788,1080995317645164718),(791,38385793119740276307787796),(814,1139547059999383758),(828,1130507972356915350),(860,1148538315932745878),(866,314470321470415540720478142508),(890,122060220833975),(896,136355549839465),(898,1153061708313116862),(899,131401304367238),(920,32644834516288610958344200),(922,1787965337157812228),(928,15385147558008749203476),(929,4612100396326377136148),(931,1139534415213011077),(933,4612194980717128302677),(936,3481873),(938,3099179116718851170310),(939,3252501),(944,3350807),(945,3318043),(946,2629917),(947,1860053722890649650),(949,3547421),(953,3252517),(954,8080633274370245238932),(955,3350821),(957,3252519),(959,3350823),(961,1148550411231879313),(962,1783483730447679532),(968,37781330218940160975093792),(972,3547445),(978,3547447),(979,14942340130748496445506),(987,3547457),(988,138554573168781),(991,4169401061503622692881),(992,3481929),(1000,16980549732),(1001,435580207154399965940830382033066233430045),(1006,125358352932996),(1008,9445818464106941358256),(1010,6936818032816577216652),(1012,11363577191111229612061),(1016,9445872500154771898583),(1018,136354073264332),(1019,9445881516149313994914),(1021,9445872513899338244253),(1023,8892267488468502978696),(1024,1126023616599310493),(1025,614084758006532751171349880980),(1030,124825649627337670324174870),(1031,8117526762517664342163),(1034,140202431127709),(1043,3383655),(1057,140200551743650),(1061,3481969),(1062,609136020532996765649785241748),(1065,3121473),(1067,9408924968811891458255),(1069,1139534415213011092),(1071,19647258416744840498020384),(1072,7047444454062500708488),(1078,12101573075742046683204),(1090,9408884439714182652111),(1094,8191075030989150511246),(1100,37783101282034714921107488),(1104,10805313564),(1106,70126220933327874010955926),(1111,1000352269977598010409483690016),(1112,572019281996030039),(1113,139102919516317),(1115,500916249433740747871160036878566971506754),(1119,1148557008301646014),(1123,1396163717401862163),(1136,183),(1137,69293392384427452586246455236751818772),(1138,122060555919507),(1139,5132063721736688662495436910100668),(1144,93694924242954495960981525),(1147,1031444175731146949),(1153,136349240836228),(1164,9408839379524223475862),(1165,1148550411634647206),(1172,9798992004),(1184,1720444882952806462),(1185,3416421),(1187,3383639),(1189,3383607),(1190,3416445),(1192,1148554259388358860),(1202,11806479219254303629329),(1204,3383679),(1207,64),(1208,136354543165644),(1210,2892061),(1211,1445725307562344510),(1212,1148550411634614491),(1214,38386973832963681350492182),(1215,9408979022454189686972),(1224,1585335794821341216),(1226,1540282755446136851),(1228,1445708813008764960),(1230,1400652473018236964),(1231,3416405),(1232,76472675441733133644497041),(1233,1585320400316006429),(1236,3514721),(1237,29319919527907518755242016),(1238,2629941),(1243,3456759802611396243640586916833859183545827332),(1244,52),(1246,515045625780947561594479673489),(1256,5132068672287477158941551637012628),(1257,16980549716),(1258,262470492037476332793191841836),(1259,3099219652963989602310),(1262,14647106643980540108804),(1264,3416373),(1266,9445872508949925167261),(1267,2793781),(1268,15237582624166085582910),(1269,74357719601440902302318798),(1271,9039850438361158418579),(1274,3514709),(1276,1013427024684040328),(1277,15101255878),(1280,9335052421375286984858),(1282,136354408882380),(1284,1153061707440652496),(1287,9445746394416664543327),(1293,37782916742518788984291357),(1296,314474552304843223513463930918),(1300,77380144799408473029337248),(1303,11437553318590417354790),(1305,9150670551779823460556),(1306,38385793119740276106379296),(1311,19647258416744840497987604),(1313,13023838211936069525533),(1318,3449161),(1320,631425893596569014752557375636),(1327,4612235510912603635741),(1328,37783433305410893599178784),(1329,1387141674270367780),(1333,9408807865323961450646),(1334,14094708658021262041135),(1336,14647097636781151133702),(1337,1396149973036736550),(1338,1139514621251829917),(1340,628940642424331266672850813070),(1341,3514711),(1342,626464157218722869561577939092),(1343,126457864577158),(1345,42041866008466953080422738753668743341),(1346,11437553318590417379366),(1348,38388006967746290789048373),(1350,1711437685778513980),(1351,37782916796576829731733536),(1353,1589806406750928928),(1354,29319919527907518889558048),(1358,123709353918621),(1359,37781330218939061262123040),(1360,19647332235247982129446932),(1362,62870636617056572025143429),(1364,14020088513048594620445),(1368,9445746396066469290144),(1369,77380661375799826956157078),(1370,927853683961716870),(1371,135255031472341),(1372,1531279404817883156),(1373,1531279404817883218),(1377,9408965512753543889007),(1378,1531332181376016466),(1382,8117414171977224265868),(1386,5172633493308612027649046307143830),(1387,4612194975767178092576),(1389,3023201),(1390,279807093712985204193264795680),(1394,37781330218940160975044630),(1401,67404108418090684514402440),(1404,1531332180906229780),(1407,4538385488073689104469),(1412,15385147558008749203492),(1414,1720444882952527919),(1416,7637744768020833730696),(1417,309514329740872973494287368224),(1422,122105418783589787157012497),(1423,633902378211998707192077582498),(1424,594278926303732229409510375560),(1426,1950094376940470304),(1427,66498890031626630512935044),(1430,77380661402821424854696098),(1432,594278926303732231058777817224),(1434,77380144799408472895103136),(1436,9408979020804720935127),(1437,311992929976338370547801489474),(1443,1540287703248683030),(1445,139104865665236),(1446,4612194980716792684626),(1448,37783101322569309785456700),(1455,1108007568553951430),(1456,9408979022454189424813),(1460,1139547059999326365),(1461,626471413061253001856599474333),(1462,999917878962176183),(1466,1148557009375387855),(1468,604183655986736918782690312340),(1472,122408425186410819356295234),(1476,123314344747336099095494722),(1478,12987070831177568362525),(1482,1148557009375371469),(1485,1080995317645164735),(1486,66498483964537087903039633),(1488,631425893670518139329705582754),(1489,1148557009711145135),(1491,13134644787616005505101),(1492,1144046262788145343),(1494,14228693133),(1495,7674638256168252850309),(1496,1117012568382750917),(1500,1585329197751713884),(1507,8191210155471317213326),(1511,1148538315999994006),(1512,1540298698834763798),(1516,38388006895683748747452445),(1522,71946493676246669305866396131615981574),(1523,1040450275608510599),(1524,309514329740872988338164072470),(1534,76473782525628771802038429),(1537,9445746397715736666272),(1541,9003002018649834406021),(1544,9445881505701805949078),(1548,8301967182757513920662),(1549,11363757335096324431892),(1550,17114521813),(1552,9445881510652964102334),(1553,1148550411231887568),(1556,1153061708313141438),(1557,1153061708514320574),(1559,14564368470),(1565,9076770979996205965462),(1573,19647332235249081641074710),(1575,1914087020935282696),(1576,1031444175261311109),(1587,4612194980717128228946),(1588,115457101809195093984813111),(1590,139102651064477),(1591,1130525566757953671),(1596,8892375605649576943782),(1598,1148557009375518910),(1601,1153061706366836926),(1603,9445872495206566863053),(1605,9408879927867479441540),(1607,11437553318590417379350),(1608,13577312605488242237457),(1609,14942159957622517809158),(1610,38387453493361538668937248),(1612,8782545832198088765692615363829798),(1614,11806353092076257116189),(1616,1108005919353659542),(1621,1148557009375502556),(1626,11806479192865823432736),(1629,130869393196104343083196437),(1633,15089819494550180372486),(1634,15385147560759206117436),(1636,4612194980714980286481),(1637,633901773896676362166604251298),(1638,15385147558008279416877),(1639,131957436235919),(1642,8892344050210917433480),(1644,4686022490505305563183),(1648,1585320401322909713),(1657,9445746396616225054880),(1665,1148555359436914863),(1668,76473782561670216627486877),(1678,136349979156614),(1686,262470492037476332790507159556),(1690,8744747577974843482260),(1691,6247229765882061438279230744051718),(1694,119687567288493311217205314),(1698,5111761501465224958596606862622853),(1710,2535563671855448907461402672087084),(1714,15089914069593136472110),(1715,15237582618667923464254),(1726,1531279404348096532),(1731,13577312605488242360365),(1732,122105677222655503525879852),(1734,32040297616812779986280454),(1743,8449599696438547423365),(1750,1531279404482338836),(1753,1711436585125814331),(1764,7305658333200229924999),(1768,119688268305299409180672066),(1780,14020088505352482988085),(1783,435612606965043340591911241923478046261254),(1784,14905446628856040955950),(1786,3813849393540736296073494223545724861287546884),(1787,1540278906819895303),(1794,6494042131851214160008),(1800,11363649248705133297709),(1825,16644235396),(1827,1117016417478754461),(1830,1117016417277452433),(1833,140204377366732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506472 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ebc4f0899f0aad 0xae44498249064e 0x2a4000841d053a 0x6133818101d2) (w 0x2e42f0855105e5 0x313c3d040e98016 0x11e0ca803f008e 0x112402388b30001)) (q (w 0x1e72000c34105fa 0xd04000829711c6 0xbf4133862d0d8e 0x24843e880e88003) (w 0x20e40df89270002 0x2e243d387770ec2 0xb540e6822102d2 0x240449582a3036a))) (q (q (w 0x127c255802b01a6 0x85a000c2fd093a 0x275414483e91022 0x3a616682d51aca) (w 0x220c00e85271619 0x1e843d2836f0f82 0x330c0ca81bd008e 0xa0407481691712)) (q (w 0x1124000843101da 0xac06989011256 0x617e849f0956 0x224c03588b30571) (w 0x10a00ec17502fa 0x7400040438d8a 0x1fd2000c02b01a6 0x1c345ba88b3055e)))) (q (q (q (w 0x34c47480011266 0x2482000c00b0056 0x182464a402b8062 0x2023c4f707d2) (w 0x1864493400191c2 0x27942ce8a7503ba 0x22cc49087f50bce 0x1a64655870d16ea)) (q (w 0x35f2069c00b0b32 0x20144cf89691282 0x10c29985a3100e 0x275441a8b8107d2) (w 0x6d416a8d651be2 0x99c480892b0546 0xa04074404385fa 0x2404495804301da))) (q (q (w 0x17642f08b6a8087 0x167435689210fa2 0x2c1108a7519b2 0x20441138b2481d3) (w 0x224a0cac533192a 0x6d61f383fb05d2 0x267c32b88f11af9 0x1eb43d7894b0042)) (q (w 0xae44498249064e 0x65427688e5053a 0x60407485a3036a 0x1e9c41988411166) (w 0x127c224804302d2 0x18b4480892b0956 0x34c49982fd003a 0x2384474849d0002))))) (q (q (q (q (w 0x10e07682a28043 0x22cc68182410fe9 0x154444286bb0a3e 0x166424e89330016) (w 0x24bc00081350e02 0x19e43fd40d38042 0x22cc47487f50202 0x2e246b2804301d3)) (q (w 0x240449584490206 0x1b94395892f07f2 0x3a2076c525062a 0xd9c5d480ed05fa) (w 0x17d407585930b1e 0x127406986e50e56 0x15442cc8525062a 0x409a869d0e02))) (q (q (w 0x34e0058021125e 0x2544442812d002d 0x17d412081fb0e56 0x3a600585510532) (w 0x90c449806b1661 0x5d40be8367046e 0x3ac06985930b1e 0x154434e80e90442)) (q (w 0xc5424e8701026a 0x24bc00085990a4a 0x2542000c1090042 0x2c34c8ba1172a) (w 0x4636890c8043 0x34e310800e8003 0x30ba000c1090001 0xa8c02540e98892)))) (q (q (q (w 0x2f40bd80ed85ae 0x108c07481018882 0x40e45380211266 0x1a0416088e10281) (w 0x2f9c1d8833911ce 0x30ec49487f511ee 0x1a6406d80d1179e 0x10f42208c0b0d76)) (q (w 0xc5449980e90846 0x243206dc1030a4a 0x229c06d810101d2 0x36e486842313a6) (w 0x36a01cc4230071 0x424e88a7095e 0x307448640018212 0x1104331884c81b7))) (q (q (w 0x30bc06b80f30302 0x24a2074c4230892 0x328406e866b00aa 0x3cc5f384411876) (w 0x108c2248c2f01ae 0x127402ac0e90d3a 0x12b448684b5114e 0x2482000c0011262)) (q (w 0x206ec33b16a2 0x3f43fa40018212 0x147c10a40b5816a 0x252c0f5825a81d3) (w 0xd416f40fd85fa 0x99409180611252 0x7bc0c189a102aa 0x2c03c81e705d6)))))) (q (q (q (q (q (w 0x4064bb8322806b 0x2c4404580731251 0x5a045c0610326 0x393404580a700f6) (w 0x5a030c0610326 0x6140c68717056a 0x140c33688008117 0x72c11d41038852)) (q (w 0x81c39286e114ea 0x2db433b86690cfe 0x52096c00b01e6 0x34244988c1b135a) (w 0x5ac17a80bd0292 0x19c1b2849718de 0x8ac4748a7f07ba 0x17dc4978251025a))) (q (q (w 0x393400b8893080e 0x15142a184990206 0xc5428689fb01e6 0x19e005819108de) (w 0x19a081c06b04b9 0x4084891d093a 0x1fc41388016825b 0xc7a0a0c71d0a1e)) (q (w 0x3dc2a74149848e 0x14340a040f781c2 0x216c486414188de 0x224a0aac0bd018e) (w 0x32440ba8247009a 0x1eb442283230642 0xbf407e83dd0bfa 0x23a422e8927026a)))) (q (q (q (w 0x1d1c07a804917ce 0x274c21181a50dea 0x24bc23782d7121a 0x12645381410a1a) (w 0x1a7411880df14fd 0x3934214850304d6 0x5d40bb85431126 0x10bc07b845d01da)) (q (w 0x12740aa850d0092 0x11bc09688a7062a 0x1360008109123a 0x424000850d1239) (w 0x150c206889281bf 0x23a425e817502ee 0x24ac24e80df0dea 0x2434000891d08de))) (q (q (w 0x229c02689310976 0x12f206fc109025a 0x1bd42a288e902ea 0x243406f87250a1a) (w 0x1b9402689310976 0x229c4958315093a 0x42448e846f025a 0x25e40cc404d8002)) (q (w 0x53442b8407002e 0x41c1ed8b9a802f 0x1a6413e88bf038e 0x2c23780170a16) (w 0x24c425d80da81bf 0x229c026893301be 0x4084891d025a 0x29fc04f4001893a))))) (q (q (q (q (w 0x814702404d87ba 0x6000896e813f 0x8206fc2951241 0x7ea010cb750cba) (w 0x2c53a40ed8016 0x4b60058b2c81eb 0x332a0a6c00b163d 0x2c11f41558016)) (q (w 0x60e00583cc82d3 0x26820c2c00b14f9 0x2c004418d8016 0x64e00588428013) (w 0x2ff20cac00b1741 0x2c64541998016 0x660058018834b 0x1fda0dec00b0ac9))) (q (q (w 0x2c09241bf8016 0x71e00581f8824b 0x7ca0e5c00b04dd 0x56c499400b8016) (w 0x32840dc839282b7 0x24a20e6c4231876 0x302c01c40098012 0x32840dc803996f2)) (q (w 0x30bc211869d1876 0x9620dcc0f30892 0x290c48640d981b2 0x42248c2f0a6a) (w 0x32a0eec2d702f6 0x238447480fd0f5a 0x249c1fc81dd05ae 0x290c29a41dd826a)))) (q (q (q (w 0x5ec00080db81b6 0x24bc48e83f905ae 0x24bc48e81dd1266 0x6e20eec96f114e) (w 0x3cc4e98c2f039a 0x12f40218931121a 0xb5c0bd892b0892 0x36c49941b98d3a)) (q (w 0xb5c0bd80010372 0x24bc1fc896f114e 0x36e02581dd123a 0x1220dccc1d1265) (w 0x1e3c3f4890d09a2 0x229c54480fd1262 0x73606d846f125e 0x1441ac833d021d))) (q (q (w 0x2b41738aa905a6 0x21d4159893113f6 0x27843cc88270f5e 0x307448687e90f1e) (w 0xb5c23789010002 0x249c4b7892f026a 0x36c4b781cd1266 0x24bc09a8927114e)) (q (w 0x1a7455b40518096 0x393401781b0821f 0x224c286806b0462 0x140c0ba8177048e) (w 0x31c07b82a30c5e 0xc54237810f121a 0xbe474869d05ae 0x172c49085a905f1))))))) (q (q (q (q (q (q (w 0x2b450d833b0682 0x6c44988c1d121a 0xbc499850b020e 0x23a4133846f0002) (w 0x36c02888e112de 0x197401c402f914e 0xe62248c2f0846 0x2f9c05a80d90011)) (q (w 0x262118449185e 0x12028c17b03d9 0x1613380bf0186 0x1eb40e0894b00a2) (w 0x24cc17e80cb146a 0xbc48084490042 0x229c0bd826705ae 0x2b625e81b880a3))) (q (q (w 0x24c205ac17b1256 0x14645380b500a2 0x17842b7802d0031 0x1ebc06589330e1a) (w 0x10ec19d82d7059e 0x27d455c89210062 0x31c00087e90f2e 0x229c4b78051121a)) (q (w 0x99c1004019805e 0x25bc0288019016b 0x134402489328033 0x10bc237802f056e) (w 0x1e640028c1a8093 0x288443a81c10f4a 0x99c16b82fd151a 0x124498815b000b)))) (q (q (q (w 0x229c48080010892 0x62c5144049805e 0xbc38e814103c2 0xd0406f405188de) (w 0x105c18f8439048e 0x9dc17a8177080e 0x844156889309d2 0x1c5c3c181ad002e)) (q (w 0x24c400289330a16 0x1fa43cb89f500a2 0x1124024890d018e 0xbc45389010002) (w 0x6448e846f12de 0x1fd2002c04b124e 0x29c1ee83a90d72 0x328401c4017813a))) (q (q (w 0x3cc235800918f2 0x28d448689d30376 0x1a7422489330086 0x5243f0400984ce) (w 0x31f448680f105ea 0x2438680210c2a 0x5ec00282d7005e 0x664b788a7123a)) (q (w 0x5ec49580ad1261 0x6405a88a7123a 0xbc05c804b12de 0x43c0024019800a) (w 0x7840a040218032 0x2a340dd893118f2 0x1e644a58875145e 0x8448687e90f1e))))) (q (q (q (q (w 0x14c474893304ce 0x400288e10172 0x229c4b782d7005e 0xf7411740058032) (w 0x3cc215812308ca 0xf446e489028033 0x48c43080a500e6 0x2ec0b58a790556)) (q (w 0x3cc0c0851d011e 0x3d456681828043 0x2da43fa807b013e 0x224c459806b0042) (w 0xb7413f89310376 0x112447482fd05da 0x60418a89330002 0x2384235890d000a))) (q (q (w 0xbe493892f0b3e 0x8468e80891641 0x18ec0358231048e 0xd240dd88451126) (w 0x23a417e82dd01fa 0x604079802f11c2 0x24741fc859f000a 0x249c49789330bfa)) (q (w 0x864b783150e56 0x8400282bd11f1 0x34740b08168805f 0x2c441328017013a) (w 0x9fc449830103ce 0xbd40c98019053a 0x60410e80f30a3e 0x1a6449780050002)))) (q (q (q (w 0x5e48e802f0042 0x2a1402388f104e5 0x267c025802185fa 0x14d440888070f4a) (w 0x112400e88b3036a 0x24cc493892b0002 0x14235890d12de 0x24c4176804a805f)) (q (w 0x25bc224802f0073 0xbe235890d1266 0x18c5028123012d 0x46c26e8231053a) (w 0x604079805511c2 0x10e18a800501ae 0x201c3d2899f0041 0x22cc0da85351022))) (q (q (w 0x23a41768931003a 0x1124021890d11c2 0xbc002892b0002 0x864b789271266) (w 0x22cc5d181830fe9 0xbe34c8b750e1a 0x3334584820305dd 0xb6440888071976)) (q (w 0x11e0db80c904ce 0xc0435c82650099 0x147c48c81c70572 0x3384023804a8093) (w 0xbc49880491126 0x147c48c8019053a 0x4224818101e6 0x1a644b780051256)))))) (q (q (q (q (q (w 0x66235890d0042 0x24c408d80bd036d 0x8b4486802f053a 0x3cc28f8c1d1232) (w 0x1a6400280010302 0x64010896f005f 0x347200bc91d002e 0x3cc723811b02f2)) (q (w 0x140c8846f00ce 0xf74446829c8033 0x3cc28689fb0032 0x5c4b780050322) (w 0x16a46338920802f 0x1a7423288a5082e 0x164a00cc0cf06d6 0x1d2c49085510b52))) (q (q (w 0xdac067801909da 0x4e42cb40198d3a 0x2440cf80f50aa6 0xdac06780570126) (w 0x8634e81151a3a 0x27c07a87e501d9 0x79c0d782de8093 0x1cc04f804901ea)) (q (w 0x67c5ce87f4809b 0xd9c28e8b5e80a3 0x240c215812300a2 0x9fc44980ff009a) (w 0x1a7447088e905fa 0x146459892f123a 0x224c47482fd04fd 0x14e000806b11c2)))) (q (q (q (w 0x1cac00b802100a1 0x40028181062a 0x24bc4b7893300a6 0x11ac4868039123a) (w 0x24cc4b7891d0892 0x9fc07f88928043 0x46c4748d1d05fa 0x840c0805311c2)) (q (w 0x5c00280011266 0x8648e896f125e 0x19a40cf8a830025 0x5bc04980f501da) (w 0x1ae4074851f1232 0xdac067805706d6 0xc5408a8d1d0222 0xe60c080048027))) (q (q (w 0x79c04e83d7033d 0x3b4180818d05c2 0x138440140519232 0x142029c1db14d6) (w 0xbd413f889300d6 0x246407a80ed00a6 0x1400080e90a3e 0xc54497891d002e)) (q (w 0x8400b80050026 0x13a009c96f0072 0x2c4420782250752 0x34740f3830105c2) (w 0x2264177885e809f 0xb640be825104fe 0x1ac027405184ce 0x6dc06480511126))))) (q (q (q (q (w 0x8f409688e903fa 0x24ac00080e90a3e 0xe4010869d000a 0x644b783150e5a) (w 0x11ac48680131262 0x4e00b891d125e 0x69406a80690235 0x1401080130302)) (q (w 0x3632009c0f3002e 0x323c5178a6d008a 0x1edc3d28969064e 0x6d429a8811100a) (w 0x22cc00cc2d5059a 0xbb4498801d0012 0x4224893305fa 0x2e42bb80051256))) (q (q (w 0x2384474896f04ce 0x86235890d002e 0x17201cc04719c1 0xddc1bc85a3007e) (w 0x15543ce87bd0536 0xfe19d8353010e 0x6dc101879d11e1 0xd640dd803e808f)) (q (w 0x84c1f3891b0ade 0xb8449086b90436 0x11c03582b90772 0x40c18082bf05ea) (w 0x6dc05e80391126 0x2ce40e380ed1262 0x185428f891904da 0x422481810042)))) (q (q (q (w 0x15dc002892b1202 0x24744b780b90c5a 0x5c00988e111d2 0x2482010c46b121a) (w 0x2201cc20306aa 0x24c4650801d0032 0xbf4021890d05da 0x24ac00084491266)) (q (w 0x2e434e8577000a 0x2384474896f04ce 0x25bc010802f002e 0x60798013123a) (w 0x19c4fd83671c8d 0x44b78017000a 0x164258d868003 0xb1a004c2ef05c5))) (q (q (w 0xa941914013929a 0x201c3db87411612 0xb6456b85351022 0x6616b80ca802f) (w 0xeea000c1090001 0x224a00ec0830be2 0x24bc123825100c2 0x2e5472981bc8043)) (q (w 0x1b32017c9d309be 0x20144a6894717a2 0x21201fcbb9100e 0x632021c5ed0bde) (w 0xfb41634047892a 0x33144fa880710e6 0x3ea028c4ad01de 0x462029c8e504f6)))))))) (q (q (q (q (q (q (q (w 0x1560b8816d0312 0x6202bc275031d 0x24a202ec17b1332 0xf441e98dc911ca) (w 0x81407580a51662 0x2340c3806b009a 0x229c26f80d7031a 0x249c070889300ba)) (q (w 0x22c41fc897d0f7e 0x2d2c49982fd09ea 0x24bc00089171262 0x34b2026c52512de) (w 0x106c1f880c30d6a 0x6402e81ed0202 0xbf427a817b05ae 0x664be80e501c6))) (q (q (w 0x1760be8a9309d5 0x1eec141875506f1 0xbf41af8d670f1e 0x99c4ce8a8480c3) (w 0xddc0a987c480cf 0x66c3bf88350b46 0x249c20a835900ce 0xc40ab81a700c2)) (q (w 0x111419d83570aaa 0x8e403983e7084a 0x27c3ff80a30626 0x1ac02381f50442) (w 0x224c0fb818d0206 0x99c14784f500ba 0x18b415d89d305fa 0x39407180e1009a)))) (q (q (q (w 0x2d2c06b84df12fa 0x6445381811262 0x245c29289011256 0x24cc4b783150002) (w 0x2a141248d8c808f 0x1edc3d28d67064e 0x5f42758811100a 0x1dd414e80a31126)) (q (w 0xb2c16a82cd101e 0x13417e84f5008e 0x35c26f897d01ca 0x229c0c089311696) (w 0x245c480892b0032 0x66499896f0002 0x306c14280e50251 0x220c0a5879912fa))) (q (q (w 0x6416c8c6917b2 0x13d44b7826705fa 0x12c00089171266 0x11e06882908033) (w 0x94451f404b8112 0x23a413382d702f6 0xb0c500404d92de 0x19c461580ed0fea)) (q (w 0x25fc0ca81550a6e 0x2e5435d842f13a6 0x204202ec70d0c3a 0x19746708c2b02c6) (w 0x186386805d093a 0x34f404d805b0e69 0x26a405089a3027a 0x30c3d987b50ea2))))) (q (q (q (q (w 0x9440268329017e 0x24ac4808061125e 0x5ec00089170032 0xfec276896f05ae) (w 0x32d406182ee809b 0x1edc3a08b0900de 0x204440386b313aa 0x3384530824d0492)) (q (w 0x13449884b5064a 0xb5c0bd892b1202 0x13cc277896f11d2 0x1361fd8001122e) (w 0x1c40b881e70325 0xfda02dc1870112 0xe62030c9a315b6 0x27744f082d11c22))) (q (q (w 0x1f4c69e87a70f5e 0x13cc277826702f6 0x3c17a833080cf 0x2b7440885fb0496) (w 0x12cc4d185cf00c2 0x95c490870100ce 0xc544958901124e 0x24340bd85250032)) (q (w 0x245c4b788e901ce 0x24bc1fc84ed0002 0x824076400f8036 0xd343fa840f0266) (w 0x5b4338808d088a 0x61c05d8ad502e2 0xec1a6840e80c3 0x82403a81af1622)))) (q (q (q (w 0x1974030406783ce 0x15dc03381930176 0x274c0358187001e 0x3402d80470d76) (w 0x4dc276804d1126 0x39c48685250032 0x3e000891712de 0x1f740f3807d014d)) (q (w 0x111407687f511ee 0x1974046812f0262 0x61c05d817102da 0xde2030c42700d6) (w 0x1cd419d80c3003e 0x268c24e8d3d088a 0x278452689a90a6a 0x112c3d787b10f6a))) (q (q (w 0xbd4625832301ca 0x240c054842700c2 0xfe402d8047001e 0x644958901125e) (w 0xb5c0bd81370a4a 0x344e984ed04ce 0x39c486804d1126 0x448b896f11d2)) (q (w 0x23c0148b60801f 0x17432e81bf080a 0x3c0fb870d172a 0x13b409b801913a6) (w 0x24340268893030e 0x3e000891701ce 0x5ec1fc84e3002d 0x1dc1054017896a)))))) (q (q (q (q (q (w 0x87c2e58a8e803f 0x82403a81af07ce 0x23409980ec8053 0x2ec0b8816d0fea) (w 0x10144de405b830e 0x14d44ba814280c3 0x2ebc04e83e700da 0x55a034c11d02ba)) (q (w 0x1c243218645154a 0x7541648673029a 0x714034801101da 0x16c03087f50d82) (w 0x1c00f80290326 0x1ac0c381370a4a 0x460fb8931096a 0x4740a187650645))) (q (q (w 0x5c40b5806d05ea 0x82a00fc08904ca 0x4c407687f500fa 0x5c40b6808d025e) (w 0xa603581870176 0x166469e8ba71a6d 0x55c39a89e11286 0x3943d780c30376)) (q (w 0x1e440fe8655034e 0x2a7c625832301f2 0xa417a819314be 0x390c00f89290152) (w 0x5c49781f70022 0x3c49881a3096a 0x134449818700d6 0xc54495890109da)))) (q (q (q (w 0xb5c0bd81370032 0x23a4073890d04ce 0x3e000891712de 0x12e409084a30289) (w 0x47c01187730516 0x93c2ba87850186 0x114c3b182fb05ee 0x22bc64e8329132a)) (q (w 0x1edc3cc876b128e 0x14cc4088807100a 0x99c16b817b07f2 0x2a5417a8c2a8023) (w 0x394c02e849d0cba 0x34da00bc70d172a 0xa4c0ff87991932 0x2c4c40880e301ca))) (q (q (w 0x2e345f48a951356 0x24bc00b8931096a 0x24ac480800f0022 0x99c16b817b0032) (w 0x25bc47480e7121a 0x3e4708001122e 0x224c3fa800d0865 0xca43d38251072a)) (q (w 0x6044958901115e 0x21b406989268023 0x13041ca839f0fea 0x1ed452689a90a6a) (w 0x149449589010f62 0x13bc276892f07f2 0x189c1b9401789e6 0x6140038257012a))))) (q (q (q (q (w 0x34d402187f50826 0x5644e88a5100a6 0x5c00882cb0bd6 0x13bc0c08525062a) (w 0xdc4e986c709e6 0x25bc276832f09be 0x6435d8917125e 0x229c0008b4b01ae)) (q (w 0x34d40cc4011801e 0x35c00881930622 0x645a584df0d76 0x3c45380010302) (w 0x2014150837c8023 0x312c40682fb0f5a 0x333c1af817101c2 0x24ac4808927026a))) (q (q (w 0x24bc474818104ce 0x13bc276800f114e 0xb64000891709e6 0x37200bc5fb12de) (w 0x9d43fa84450696 0x298402f881501ae 0x188433286770d5a 0x1c142fd8017038a)) (q (w 0xfe400788a70032 0x149439684ed125e 0x25bc49882d9062a 0x278419f8d36802f) (w 0x1ebc02280e30252 0x2a7c5728aa103fa 0xbd40c98cb50f22 0x4449882d9002e)))) (q (q (q (w 0x99c00780191202 0x245c497896f11d2 0xc0402440118002 0x137c006803501ae) (w 0x3603581811696 0x19c039809f01d9 0x6045e381711c86 0x24a200bc0d700d6)) (q (w 0x7144728487069a 0x23c66782750fea 0x205406b80170112 0x29c200bc72d0e0a) (w 0x21c02887e71bee 0x390c01380650676 0x319c0db80551242 0x5c486847b0832))) (q (q (w 0x60418a892b1202 0x24bc006893105b2 0x6400788a7122e 0x7e4b780010a4a) (w 0x99404e8165009d 0x8e0c9807903ce 0x224c035800d003e 0x13b4008817d0a52)) (q (w 0x60400c83150a4a 0x229c000896f11d2 0x6c0214011801e 0xe640ac89d10aea) (w 0x1efc16582d50bd6 0x24ac480889303b2 0x2654497896f0302 0x1aec26f891708a6))))))) (q (q (q (q (q (q (w 0x45a580d70032 0x122014c00f114e 0xd4021ce5300f6 0x35c014806b001a) (w 0x642928b4b09be 0x44b788e90302 0xa6008800f114e 0x306c5318c93115d)) (q (w 0x114c014893105b2 0x1edc3cc8947132a 0x24042998811100a 0xfe400089171256) (w 0x444b788e9125e 0xd406b80428053 0x6045a584df001a 0x12b4486400d80d6))) (q (q (w 0x24c418a8017003e 0xa40be8893001a 0x6400788a711d2 0x8c000852512de) (w 0x340358181062a 0x229c014817d1126 0x14944b78019001e 0x83457940178002)) (q (w 0x137402b815103a6 0x7e03d818101ae 0x3043cc80e51a6d 0x2044403803f199a) (w 0x5cc63384ad036e 0x148400f890d0832 0x24c416c80171ca6 0x5f4449806b001a)))) (q (q (q (w 0x23a413380110052 0x25bc00c83151202 0x229c2928001122e 0x36470892f001e) (w 0x245c01b802f1695 0x32d458e83288023 0x2d1c001401785b2 0x944ee80cd0842)) (q (w 0x251c4f08c1b14c6 0x5c3d687af1296 0x34f43d387570ef6 0xe27984ef05b2) (w 0x5e16c84b1029d 0x275a00fc06b0145 0x306c531899508a6 0x20444028799128e))) (q (q (w 0x7c44980030a66 0x10bc40a81b5002e 0x229c00c892b1202 0x245c16c800d001e) (w 0xaa001c96f0002 0x344b780390406 0x29c469e819c802f 0x1f9c4038df71322)) (q (w 0x106425681b7002e 0x24ac4808003121a 0x24c44b78001122e 0x3c45380190022) (w 0xe4748001001a 0x8c46fb80e11be9 0x2f4060879d0fce 0x12b40db80c9002e))))) (q (q (q (q (w 0x243423d84190576 0xc54480801f102a 0x229c29289170032 0x99c000800d001e) (w 0x5f4449817511d2 0xe470896f0006 0xb64194885304a9 0x321c7268410801b)) (q (w 0x3e268854b19e6 0x224c0f182b1141d 0x12f40eb81770276 0x24ac558800f1262) (w 0xbf4453818b125e 0x46001891d08ea 0x21b431a83a1116d 0x1eec422854307ce))) (q (q (w 0x27a427684f909f6 0x249c05581350bfa 0x134402081970aaa 0x11d400887250d8e) (w 0x24ac4808099121a 0xc5448b818b125e 0xbf4001891d0002 0x46474896f1266)) (q (w 0x2a8456b80c30019 0x320c0bb825105ea 0x12744988893077a 0x28240078e4d0fea) (w 0x24045588c030a8a 0xb5c49782671256 0x243423a85130316 0x2474000891701ce)))) (q (q (q (w 0x159c0ab400f8006 0x1a040f3802d0376 0xbd437b819314e6 0x126c0b8843d016e) (w 0xac404486c1084a 0x252c3d789651126 0x11c60d878f13c2 0x23a44b7811b017a)) (q (w 0x150c346870f1262 0x794721818b0a26 0x5e001891d08ea 0xa740898427164d) (w 0x62c2a181e5002e 0xc48e84750a26 0x1ee433d856a802f 0xd44013803b0886))) (q (q (w 0x1a3408d8e4304ae 0x3406187408033 0x9444b28ad70f5e 0x64035889302ee) (w 0x130c1de8511008e 0x24ac4808017093a 0x11d40c582d7125e 0x24c448b80e7121a)) (q (w 0x25bc453800f0e1e 0x247400888e90002 0x36cc6c4400d8006 0x2bc43a863d0aea) (w 0xf43cb8799108e 0x2f40238c1b03a2 0x57c5618b50802f 0x1104118833b0cc6)))))) (q (q (q (q (q (w 0x126c08e8017087e 0xf9c15886c1084a 0x144c0c583150a86 0x73c0d581a908ea) (w 0x70a00bc2670b9a 0x18dc05f82f7136e 0x212c1238c1b0642 0x2943db87a50f32)) (q (w 0xef4047887510e2 0x1274261853d1bd2 0x6a40d5806b002e 0x173466481cf1126) (w 0x24ac48089210e02 0x62c16b892f04ce 0x24c448b80e7121a 0x25bc453800f0e1e))) (q (q (w 0x247400888e90002 0x2ec2006c00d0006 0x3e558854b19e6 0x367c14e8e4313f1) (w 0x3c392804108fe 0x25bc18a88e90002 0x2a7426984750322 0x3e001891d001a)) (q (w 0x224c490870108b1 0xa7472682d90032 0x1c3c47285431262 0x24bc40a855b0a26) (w 0x247426984750322 0x25bc00780d70006 0x37dc69b400f801a 0x252c4a389e1118e)))) (q (q (q (w 0x99c00a87ad0f5e 0x1a5c146401185b2 0xbd46148c830c52 0x7f409380210022) (w 0x10646088ab302d2 0x24cc289854711ca 0xaec495890104c2 0x23a44b78001122e)) (q (w 0x340c8800f121a 0x5e2aa8003123a 0xa1c6fb80c11bdd 0x252c4f08a7b0f5a) (w 0x99c14b879d0f46 0x6615d82d90832 0x320c06283ad027d 0x390c013801905ea))) (q (q (w 0x155408b801701c2 0x239414e81910a8e 0x240413089330a26 0x245c4958003123a) (w 0x2434474896f0002 0xb9200bc00d001e 0x21b46fb8dd10356 0x1ef43f380b3039e)) (q (w 0x7242e68b4d0f3a 0x5c49087010682 0x24bc133854707ce 0x144c20c800d0322) (w 0x247448082611266 0xaec16c892b0006 0x23a44b78001122e 0xb1a00bc00f121a))))) (q (q (q (q (w 0x3944ee8be510ea 0xaec16c82670032 0x15d40fe81de803f 0x120c07680e10042) (w 0x249c5e3817104f2 0x30a4610862707c6 0x304064801f05ea 0x131c3a18b4d077a)) (q (w 0x99c00b849d0162 0x10640068191125e 0x240413089330a26 0xb644958003123a) (w 0x25bc00089170576 0x5e007890d11d2 0x306404080071569 0x64c0768bad024a))) (q (q (w 0x8400881fd048a 0x45c1148169024e 0xc5400c80e11232 0x14fc20c8b4b0322) (w 0x144c00b853b11ca 0x247448082611266 0x245c15d892b0006 0x2434474896f0002)) (q (w 0x72003c00d001e 0x1e5c3fa89f515f2 0x306c09285810126 0x35468e8105028e) (w 0xaec20c8191017a 0x24742898001122e 0x8d456240118006 0x7f4177803b1aba)))) (q (q (q (w 0x3b400d802700fe 0xef40498c191252 0xbec17a855505b2 0x74092402185ee) (w 0x29c412f401d8102 0x240c0fe803d0f0a 0xcec5d68c5103a6 0x5c401087f5003a)) (q (w 0xa7420c89190b02 0xbdc17d851311ca 0x1c17a80110452 0x984499853f0aaa) (w 0x245c15d892b1202 0x14ec0c888e9121a 0x34001891d002e 0xc54000800f1696))) (q (q (w 0x2cec196401d92de 0x12dc2528dd1128e 0xaec60d81b70f1e 0x29c400987e68043) (w 0x10641338483168e 0x19942b640138576 0x18842a885a90e12 0x8400989270d2e)) (q (w 0x24cc289892f077a 0xc48e890104c2 0x245c15d82d91256 0x2434474896f0002) (w 0x251c1314023801e 0x106460d80210f1e 0x19a440040218576 0x27ac2b68c510de6))))))))) (q (q (q (q (q (w 0x1a5c2a885a91a8a 0x143c24025804e 0x29c43f583eb0bfe 0x4d42418b470026) (w 0x8c0108025124e 0x384721801b004e 0xbdc0088229003a 0x155400382f505f6)) (q (w 0x64418a892f04ce 0xa7429f84191696 0x144c00b853b11ca 0x247448082611266) (w 0xaec16c892b0006 0x23a44b78001122e 0x16006800f121a 0x6ac53889dd0041))) (q (q (w 0x2cc0e78dd11bee 0x7242e68b4d0fce 0xc49087010682 0xb6420c892f04ce) (w 0x448b82610576 0xe62003c9011256 0x94431c80150baa 0x8cc226817f0796)) (q (w 0x15d419584810ede 0xd0c01080e313ba 0x212c4fa87af086e 0x1e5c4f084a5128e) (w 0x6dc01e878f0f2a 0xc05e8d1d1836 0xb6420c813704ce 0x448b82610576)))) (q (q (q (w 0x4fa008c9011256 0xbd401180c5076e 0x390c00c801b004e 0x44114811b01c2) (w 0x23942a1829d07ce 0x340c88315125e 0x98449985131696 0x24ac001891d1202)) (q (w 0x1c0028555122e 0x44b7800f121a 0xbc408d401191d2 0x7f43568008802b) (w 0x1a5c31085c30e12 0x4c01389270046 0xbd400a80e11c86 0x2f406080c9003e))) (q (q (w 0x2c426b8743077a 0x15540028011093a 0x9844998513000e 0x24345a582bb05b2) (w 0x245c4958901001e 0x25bc49788e904ce 0x247400681910002 0x12c11840058006)) (q (w 0x11d40fb806b19aa 0x2ac451940078316 0x11d438b8c23166a 0x130c2a140098316) (w 0x33540038167011e 0x224c20681f700d6 0x2449984bd02ee 0x24ac0c581a11262))))) (q (q (q (q (w 0x144b7831511d2 0x1e001891d08ea 0x25c43038a330a85 0x64423a812b0066) (w 0x2606b8a9d09a6 0xa7410c842713dd 0x11d40048e4313f2 0x229c06b8003123a)) (q (w 0x15ba003c005000e 0xb42f281d506ea 0x36b2004c0310366 0x3615d8c1b13ce) (w 0x144c045812702d1 0x172c57f8766801f 0x2aec30d81cb0fb2 0x3c24e8e470a72))) (q (q (w 0x15342ce800d017a 0x246407680091242 0x2c49388a10832 0x1c5c28982b50c3a) (w 0x24ac48082611266 0x229c001891d000a 0x23a4133896f0b6e 0x245c003890d0576)) (q (w 0x1cc2004c10d0002 0x24842e585990682 0x1c1c0f881cb0ca2 0x5ac29c81c701da) (w 0x42c09188e51232 0x16414e806300d6 0x16dc45388a10012 0x1c5c289861d04ce)))) (q (q (w 0x24cc005892706be 0xaec495890104c2 0x1c48688e912de 0x245c0028003123a) (w 0x84472340098002 0x1c5c28980090ab6 0x9842db8933114e 0x1c4868b4b0576)) (q (w 0x247448b892b1202 0x25bc13380010006 0x424470800511d2 0x1372) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h20 h28 h36 h44 h58 h59 h64 h76 h79 h92 h100 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2506472 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1078 21),Z2045,Z2813⟩,⟨⟨Z291,Z3885,Z291,Z291⟩,Z1305,(R u37 Z2284 37),(R u121 Z2945 121)⟩,⟨⟨(R u79 Z557 79),(R Z4097 u60 60),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1566,(R Z2408 u15 15),Z3259⟩,⟨(R u79 (R u76 Z804 76) 79),(R u37 Z1873 37),(R Z2619 u59 59),Z3517⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1129,(R u57 Z2080 57),Z2849⟩,⟨⟨Z402,Z3952,Z402,Z402⟩,(R u92 (R u76 Z1426 76) 92),Z2332,(R u121 Z3041 121)⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R Z4145 u60 60),(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R (R Z1628 u28 28) u64 64),(R u79 Z2428 79),Z3307⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1911 37),(R u36 Z2659 36),Z3577⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3824,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1170 85),Z2166,Z2888⟩,⟨⟨Z469,(R Z4018 u20 20),Z469,Z469⟩,(R u85 Z1478 85),Z2354,(R u121 Z3143 121)⟩,⟨Z694,(R u36 Z1726 36),Z2482,Z3331⟩,⟨Z956,(R u37 Z1960 37),(R u37 (R u21 Z2720 21) 37),Z3656⟩⟩,⟨⟨⟨Z173,Z3868,Z173,Z173⟩,Z1227,Z2220,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z512,(R Z4047 u60 60),Z512,Z512⟩,Z1517,Z2375,Z3209⟩,⟨(R u79 Z764 79),(R u36 Z1774 36),(R Z2563 u58 58),Z3430⟩,⟨(R u92 Z1029 92),(R u101 Z1999 101),Z2790,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1085 21),Z2052,Z2823⟩,⟨⟨(R u79 Z331 79),Z3902,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1312 u28 28) u58 58),Z2299,(R u121 Z2977 121)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4117,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,Z1592,Z2413,Z3263⟩,⟨(R u79 (R u76 Z809 76) 79),(R u101 Z1890 101),Z2636,Z3525⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3786,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1140 21),(R u121 Z2102 121),Z2855⟩,⟨⟨Z406,Z3959,Z406,Z406⟩,(R u92 (R u76 Z1430 76) 92),Z2339,(R u92 Z3097 92)⟩,⟨⟨Z650,Z4154,Z650,Z650⟩,(R (R Z1632 u28 28) u64 64),Z2439,Z3314⟩,⟨Z901,(R u101 Z1933 101),Z2677,Z3593⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3828,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1190,Z2170,Z2906⟩,⟨⟨Z479,(R Z4023 u20 20),Z479,Z479⟩,Z1496,Z2361,(R (R Z3179 u58 58) u64 64)⟩,⟨Z703,Z1732,Z2486,Z3341⟩,⟨Z972,(R u37 Z1971 37),(R u101 (R u85 Z2746 85) 101),Z3663⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3873,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u57 Z1242 57),Z2252,(R u121 Z2933 121)⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R Z4062 u60 60),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,Z1536,Z2380,(R (R Z3232 u59 59) u64 64)⟩,⟨(R u79 Z771 79),Z1809,Z2579,Z3456⟩,⟨(R u21 Z1044 21),(R u36 Z2016 36),Z2794,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1106 85),(R Z2060 u100 100),Z2830⟩,⟨⟨(R u79 Z343 79),Z3914,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1353,(R u101 Z2311 101),(R u121 Z3027 121)⟩,⟨⟨(R u76 Z604 76),Z4125,(R u76 Z604 76),(R u76 Z604 76)⟩,(R u79 Z1599 79),(R u79 Z2417 79),Z3295⟩,⟨(R u76 Z816 76),(R u101 Z1898 101),Z2643,Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3792,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1144 21),Z2135,Z2863⟩,⟨⟨(R u65 Z434 65),Z3992,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 (R u76 Z1439 76) 92),Z2343,(R u57 Z3111 57)⟩,⟨⟨(R u79 Z657 79),(R Z4165 u60 60),(R u79 Z657 79),(R u79 Z657 79)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2459 u64 64),Z3318⟩,⟨Z922,(R u101 Z1937 101),Z2686,Z3616⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3832,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1202,(R (R Z2194 u44 44) u59 59),Z2910⟩,⟨⟨(R u76 Z489 76),(R Z4027 u20 20),(R u76 Z489 76),(R u76 Z489 76)⟩,Z1504,Z2367,(R (R Z3184 u58 58) u64 64)⟩,⟨Z719,Z1758,(R u121 Z2516 121),Z3395⟩,⟨Z984,(R u101 Z1985 101),Z2766,Z3670⟩⟩,⟨⟨⟨Z264,Z3877,Z264,Z264⟩,(R u121 Z1271 121),(R u76 Z2259 76),(R u121 Z2937 121)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4069,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z1549,Z2385,(R Z3237 u59 59)⟩,⟨(R u79 Z775 79),(R Z1814 u100 100),Z2591,Z3488⟩,⟨(R u85 Z1062 85),(R u36 Z2022 36),Z2798,Z3735⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3774,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1110 85),(R u57 Z2067 57),Z2839⟩,⟨⟨Z370,Z3945,Z370,Z370⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2322 101),(R u121 Z3037 121)⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4132,(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,Z1609,(R u79 Z2424 79),Z3301⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1907 37),Z2647,Z3570⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3816,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1166 85),(R Z2142 u58 58),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z450 65),(R Z4011 u60 60),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1456 21),Z2347,Z3129⟩,⟨Z677,(R u101 (R u65 Z1704 65) 101),Z2472,Z3323⟩,⟨Z930,(R u101 Z1941 101),(R Z2698 u100 100),Z3620⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,Z1218,Z2214,(R u57 Z2925 57)⟩,⟨⟨(R u76 Z500 76),(R (R Z4031 u20 20) u60 60),(R u76 Z500 76),(R u76 Z500 76)⟩,Z1513,Z2371,Z3205⟩,⟨Z723,Z1765,Z2548,Z3418⟩,⟨(R u92 Z1020 92),(R u101 Z1995 101),Z2771,Z3707⟩⟩,⟨⟨⟨Z287,Z3881,Z287,Z287⟩,Z1288,(R u76 Z2268 76),(R u121 Z2941 121)⟩,⟨⟨(R u79 Z550 79),(R Z4076 u60 60),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1557,Z2394,Z3246⟩,⟨Z792,(R (R u36 Z1840 36) u44 44),Z2613,Z3500⟩,⟨(R u85 Z1069 85),(R u36 Z2028 36),Z2804,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3757,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1079 21),Z2046,Z2814⟩,⟨⟨Z293,Z3886,Z293,Z293⟩,(R Z1309 u28 28),(R u37 Z2287 37),(R u121 Z2973 121)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z4098 u60 60),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,Z1571,Z2409,Z3260⟩,⟨(R u79 Z805 79),(R u37 Z1879 37),(R Z2620 u59 59),Z3519⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3782,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1130 21),(R u121 Z2093 121),Z2850⟩,⟨⟨Z403,Z3953,Z403,Z403⟩,(R u92 Z1427 92),Z2333,(R u92 Z3088 92)⟩,⟨⟨(R u79 Z645 79),Z4146,(R u79 Z645 79),(R u79 Z645 79)⟩,(R (R Z1629 u28 28) u64 64),Z2429,Z3309⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1913 37),(R (R Z2669 u20 20) u60 60),Z3578⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3825,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1171 85),Z2167,Z2890⟩,⟨⟨Z476,(R Z4019 u20 20),Z476,Z476⟩,(R u85 Z1481 85),Z2356,(R u121 Z3144 121)⟩,⟨Z695,(R u36 Z1727 36),Z2483,Z3333⟩,⟨(R Z959 u20 20),(R u37 Z1961 37),(R u101 (R u85 Z2736 85) 101),Z3658⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3870,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1230,Z2221,(R u121 Z2930 121)⟩,⟨⟨Z528,Z4054,Z528,Z528⟩,Z1518,Z2376,Z3210⟩,⟨(R u79 Z765 79),Z1782,(R Z2565 u58 58),Z3447⟩,⟨(R u92 Z1030 92),(R u101 Z2000 101),Z2791,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1103 85),Z2053,Z2824⟩,⟨⟨Z333,Z3907,Z333,Z333⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2304 101),(R u121 Z2978 121)⟩,⟨⟨(R u76 Z600 76),Z4119,(R u76 Z600 76),(R u76 Z600 76)⟩,(R u79 Z1595 79),Z2414,Z3291⟩,⟨(R u79 (R u76 Z810 76) 79),(R u101 Z1891 101),Z2639,Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3787,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1141 21),(R u121 Z2106 121),Z2856⟩,⟨⟨(R u1 Z408 1),(R Z3981 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 (R u76 Z1434 76) 92),Z2340,Z3099⟩,⟨⟨Z651,(R Z4156 u60 60),Z651,Z651⟩,(R u37 (R u1 Z1666 1) 37),Z2444,Z3315⟩,⟨Z903,(R u101 Z1934 101),Z2678,Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1191,Z2188,Z2907⟩,⟨⟨(R Z480 u12 12),(R Z4024 u20 20),(R Z480 u12 12),(R Z480 u12 12)⟩,Z1500,Z2362,(R (R Z3180 u58 58) u64 64)⟩,⟨Z704,Z1755,Z2487,Z3351⟩,⟨Z980,(R u37 Z1972 37),Z2753,Z3665⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3874,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u57 Z1245 57),(R u76 Z2253 76),(R u121 Z2934 121)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4063,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z1546,Z2381,(R (R Z3233 u59 59) u64 64)⟩,⟨(R u79 Z772 79),Z1811,Z2588,Z3458⟩,⟨(R u21 Z1046 21),(R u36 Z2017 36),Z2795,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3767,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1107 85),(R Z2062 u100 100),Z2832⟩,⟨⟨(R u79 Z344 79),(R Z3915 u60 60),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1358,(R u101 Z2316 101),(R u121 Z3028 121)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4128,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,Z1601,(R u79 Z2418 79),Z3296⟩,⟨Z818,(R u101 (R Z1904 u69 69) 101),Z2644,Z3566⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1156 85),(R (R Z2138 u44 44) u58 58),Z2875⟩,⟨⟨(R u65 Z440 65),Z3996,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 (R u76 Z1440 76) 92),Z2344,(R u57 Z3112 57)⟩,⟨⟨(R u79 Z660 79),(R Z4166 u60 60),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2460 u44 44) u64 64),Z3319⟩,⟨Z925,(R u101 Z1938 101),Z2691,Z3617⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3833,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1205 u20 20),(R (R Z2195 u44 44) u59 59),Z2911⟩,⟨⟨Z492,(R Z4028 u20 20),Z492,Z492⟩,Z1507,Z2368,Z3187⟩,⟨Z720,(R Z1759 u100 100),Z2537,Z3408⟩,⟨Z986,(R u101 Z1986 101),Z2767,Z3672⟩⟩,⟨⟨⟨Z284,Z3878,Z284,Z284⟩,(R u121 Z1277 121),Z2261,(R u121 Z2938 121)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4071,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,Z1552,Z2387,Z3239⟩,⟨(R u79 Z776 79),(R Z1815 u100 100),Z2592,Z3491⟩,⟨(R u85 Z1064 85),(R u36 Z2023 36),Z2799,Z3737⟩⟩⟩,⟨⟨⟨⟨Z35,Z3775,Z35,Z35⟩,(R u85 Z1111 85),(R u57 Z2070 57),Z2840⟩,⟨⟨Z379,Z3946,Z379,Z379⟩,(R (R Z1366 u28 28) u59 59),Z2325,(R u121 Z3038 121)⟩,⟨⟨(R u76 Z613 76),Z4134,(R u76 Z613 76),(R u76 Z613 76)⟩,Z1614,Z2425,Z3302⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1908 37),Z2648,Z3572⟩⟩,⟨⟨⟨Z87,Z3817,Z87,Z87⟩,(R u85 Z1167 85),(R (R Z2143 u44 44) u58 58),(R Z2884 u64 64)⟩,⟨⟨Z455,(R Z4012 u60 60),Z455,Z455⟩,(R u21 Z1461 21),Z2348,(R u121 Z3132 121)⟩,⟨Z684,Z1712,Z2473,Z3325⟩,⟨Z936,Z1957,(R u37 (R u21 Z2710 21) 37),Z3652⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3861,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1220,Z2217,(R u57 Z2926 57)⟩,⟨⟨(R u76 Z501 76),(R Z4032 u20 20),(R u76 Z501 76),(R u76 Z501 76)⟩,Z1514,Z2372,Z3206⟩,⟨(R u79 Z756 79),(R u36 Z1770 36),Z2551,Z3420⟩,⟨(R u92 Z1023 92),(R u101 Z1996 101),Z2776,Z3708⟩⟩,⟨⟨⟨Z288,Z3882,Z288,Z288⟩,Z1293,(R Z2270 u100 100),(R u121 Z2942 121)⟩,⟨⟨(R u79 Z551 79),Z4082,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1558,Z2399,Z3251⟩,⟨Z793,(R (R u36 Z1842 36) u44 44),(R Z2615 u59 59),Z3501⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u36 Z2029 36),Z2806,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3758,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1080 21),Z2047,Z2815⟩,⟨⟨(R Z296 u69 69),Z3896,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2290 37),(R u121 Z2974 121)⟩,⟨⟨(R u76 Z595 76),Z4100,(R u76 Z595 76),(R u76 Z595 76)⟩,(R u79 Z1589 79),Z2411,Z3261⟩,⟨(R u79 Z807 79),(R u37 (R Z1888 u5 5) 37),Z2626,Z3521⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3783,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1131 21),(R u121 Z2096 121),Z2851⟩,⟨⟨Z404,Z3954,Z404,Z404⟩,(R u92 (R u76 Z1428 76) 92),Z2335,(R u92 Z3091 92)⟩,⟨⟨(R u79 Z647 79),Z4148,(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z1630 u64 64),Z2435,Z3312⟩,⟨(R u85 (R u65 Z875 65) 85),Z1931,Z2674,Z3579⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3826,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1180,Z2168,Z2893⟩,⟨⟨Z477,(R Z4020 u20 20),Z477,Z477⟩,(R u85 Z1487 85),Z2358,Z3155⟩,⟨Z697,(R u36 Z1728 36),Z2484,Z3337⟩,⟨Z968,(R u37 Z1969 37),(R u101 (R u85 Z2742 85) 101),Z3660⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3871,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1235,Z2222,(R u121 Z2931 121)⟩,⟨⟨Z532,Z4055,Z532,Z532⟩,Z1519,Z2378,Z3211⟩,⟨(R u79 Z767 79),Z1785,(R Z2567 u58 58),Z3452⟩,⟨(R u92 Z1035 92),Z2009,Z2792,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1104 85),Z2057,Z2826⟩,⟨⟨(R u79 Z334 79),Z3908,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u92 Z1325 92),(R u101 Z2307 101),(R u121 Z2980 121)⟩,⟨⟨(R u92 (R u76 Z601 76) 92),(R Z4121 u60 60),(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,(R u79 Z1596 79),(R u79 Z2415 79),Z3292⟩,⟨(R u79 Z812 79),(R u101 Z1895 101),Z2641,Z3547⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1142 21),Z2112,Z2859⟩,⟨⟨(R u1 Z411 1),(R Z3982 u20 20),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u92 (R u76 Z1436 76) 92),Z2341,Z3105⟩,⟨⟨Z654,(R Z4157 u60 60),Z654,Z654⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2456 u44 44) u64 64),Z3316⟩,⟨(R Z906 u20 20),(R u101 Z1935 101),Z2680,Z3614⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1196,(R (R Z2191 u44 44) u59 59),Z2908⟩,⟨⟨(R Z481 u12 12),(R Z4025 u20 20),(R Z481 u12 12),(R Z481 u12 12)⟩,Z1501,Z2365,(R (R Z3181 u58 58) u64 64)⟩,⟨Z707,Z1756,(R u57 Z2490 57),Z3352⟩,⟨Z981,(R u37 Z1974 37),Z2764,Z3666⟩⟩,⟨⟨⟨Z247,Z3875,Z247,Z247⟩,(R u57 Z1248 57),Z2255,(R u121 Z2935 121)⟩,⟨⟨(R u76 Z542 76),Z4064,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1547,Z2382,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u79 Z773 79),(R Z1812 u100 100),Z2589,Z3469⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2019,Z2796,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3769,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1108 85),(R Z2063 u100 100),Z2837⟩,⟨⟨(R u79 Z346 79),(R Z3943 u20 20),(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2317 101),(R u121 Z3029 121)⟩,⟨⟨(R u76 Z606 76),Z4129,(R u76 Z606 76),(R u76 Z606 76)⟩,Z1606,Z2420,Z3297⟩,⟨(R u76 Z821 76),Z1905,Z2645,Z3568⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1157 85),(R (R Z2140 u44 44) u58 58),(R Z2880 u64 64)⟩,⟨⟨(R u65 Z446 65),Z3998,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u92 Z1442 92),Z2345,(R u57 Z3117 57)⟩,⟨(R Z669 u69 69),(R u101 (R u65 Z1698 65) 101),(R (R Z2461 u44 44) u64 64),Z3321⟩,⟨Z927,(R u101 Z1939 101),(R Z2696 u100 100),Z3618⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3835,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1214,Z2201,(R u57 Z2923 57)⟩,⟨⟨(R u76 Z496 76),(R Z4029 u20 20),(R u76 Z496 76),(R u76 Z496 76)⟩,Z1511,Z2369,Z3198⟩,⟨Z721,(R Z1760 u100 100),Z2541,Z3412⟩,⟨Z988,(R u101 Z1987 101),Z2768,Z3680⟩⟩,⟨⟨⟨Z285,Z3879,Z285,Z285⟩,(R u121 Z1280 121),(R u76 Z2262 76),(R u121 Z2939 121)⟩,⟨⟨(R u76 Z547 76),Z4074,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1553,Z2388,Z3240⟩,⟨Z777,(R u36 Z1819 36),Z2593,Z3495⟩,⟨(R u85 Z1066 85),(R u36 Z2024 36),Z2802,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3776,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1112 85),(R u57 Z2074 57),Z2841⟩,⟨⟨Z400,Z3950,Z400,Z400⟩,(R Z1367 u59 59),Z2329,(R u121 Z3039 121)⟩,⟨⟨Z618,(R Z4138 u60 60),Z618,Z618⟩,Z1620,(R u79 Z2426 79),Z3304⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1909 37),(R u36 Z2650 36),Z3574⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,(R u85 Z1168 85),Z2164,(R Z2885 u64 64)⟩,⟨⟨Z459,Z4014,Z459,Z459⟩,Z1470,Z2349,(R u121 Z3137 121)⟩,⟨Z689,(R u36 Z1723 36),Z2475,Z3327⟩,⟨Z953,Z1958,(R u37 (R u21 Z2716 21) 37),Z3653⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3866,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,Z1221,Z2218,(R u57 Z2927 57)⟩,⟨⟨Z503,(R Z4033 u20 20),Z503,Z503⟩,Z1515,Z2373,Z3207⟩,⟨(R u79 Z761 79),(R u36 Z1771 36),Z2560,Z3424⟩,⟨(R u92 Z1024 92),(R u101 Z1997 101),Z2777,Z3710⟩⟩,⟨⟨⟨Z289,Z3883,Z289,Z289⟩,Z1294,Z2276,(R u121 Z2943 121)⟩,⟨⟨(R u79 Z555 79),Z4084,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1560,(R Z2404 u15 15),Z3252⟩,⟨Z797,(R (R u36 Z1843 36) u44 44),(R Z2616 u59 59),Z3505⟩,⟨Z1076,(R u36 Z2030 36),Z2811,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1083 21),Z2051,Z2816⟩,⟨⟨(R Z298 u69 69),(R Z3900 u20 20),(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2291 37),(R u121 Z2975 121)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4116,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,(R u79 Z1591 79),(R u79 Z2412 79),Z3262⟩,⟨(R u79 (R u76 Z808 76) 79),(R u101 Z1889 101),Z2630,Z3524⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3784,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1133 21),(R u121 Z2100 121),Z2852⟩,⟨⟨Z405,(R Z3958 u60 60),Z405,Z405⟩,(R u92 Z1429 92),Z2336,(R u92 Z3096 92)⟩,⟨⟨(R u79 Z648 79),(R Z4151 u60 60),(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R Z1631 u28 28) u64 64),Z2437,Z3313⟩,⟨Z883,(R u101 Z1932 101),Z2675,Z3589⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3827,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,Z2169,Z2903⟩,⟨⟨Z478,(R Z4021 u20 20),Z478,Z478⟩,(R u85 Z1490 85),Z2359,Z3158⟩,⟨Z698,Z1729,Z2485,Z3339⟩,⟨Z969,(R u37 Z1970 37),(R u101 (R u85 Z2745 85) 101),Z3661⟩⟩,⟨⟨⟨Z179,Z3872,Z179,Z179⟩,(R u57 Z1239 57),Z2250,(R u121 Z2932 121)⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4059,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,Z1520,Z2379,Z3225⟩,⟨(R u79 Z768 79),Z1808,Z2570,Z3454⟩,⟨Z1038,Z2011,Z2793,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1105 85),(R Z2058 u100 100),Z2829⟩,⟨⟨(R u79 Z335 79),Z3910,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1341,(R u101 Z2310 101),(R u121 Z3026 121)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4122,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,(R u79 Z1598 79),Z2416,Z3293⟩,⟨(R u76 Z814 76),(R u101 Z1896 101),Z2642,Z3563⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3791,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1143 21),Z2117,Z2862⟩,⟨⟨Z429,Z3989,Z429,Z429⟩,(R u92 (R u76 Z1437 76) 92),Z2342,(R u57 Z3106 57)⟩,⟨⟨(R u79 Z656 79),(R Z4162 u60 60),(R u79 Z656 79),(R u79 Z656 79)⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2458 u44 44) u64 64),Z3317⟩,⟨Z921,(R u101 Z1936 101),Z2684,Z3615⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3831,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1197,(R (R Z2193 u44 44) u59 59),Z2909⟩,⟨⟨(R u76 Z486 76),(R Z4026 u20 20),(R u76 Z486 76),(R u76 Z486 76)⟩,Z1503,Z2366,(R Z3183 u58 58)⟩,⟨Z718,Z1757,Z2511,Z3359⟩,⟨Z983,Z1983,Z2765,Z3668⟩⟩,⟨⟨⟨Z262,Z3876,Z262,Z262⟩,(R u57 Z1251 57),(R u76 Z2256 76),(R u121 Z2936 121)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4068,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z1548,Z2383,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u79 Z774 79),(R Z1813 u100 100),Z2590,Z3471⟩,⟨(R u85 Z1060 85),Z2020,Z2797,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3773,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1109 85),Z2064,Z2838⟩,⟨⟨(R Z349 u69 69),Z3944,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2320 101),(R u121 Z3036 121)⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R Z4130 u60 60),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,Z1608,(R u79 Z2421 79),Z3298⟩,⟨(R u76 Z822 76),(R u37 Z1906 37),Z2646,Z3569⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1159 85),(R (R Z2141 u44 44) u58 58),(R Z2881 u64 64)⟩,⟨⟨(R u65 Z449 65),Z4008,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1449 21),Z2346,(R u57 Z3118 57)⟩,⟨Z671,(R u101 (R u65 Z1703 65) 101),Z2467,Z3322⟩,⟨Z929,(R u101 Z1940 101),(R Z2697 u100 100),Z3619⟩⟩,⟨⟨⟨Z139,Z3840,Z139,Z139⟩,Z1215,Z2207,(R u57 Z2924 57)⟩,⟨⟨(R u76 Z498 76),(R Z4030 u20 20),(R u76 Z498 76),(R u76 Z498 76)⟩,Z1512,Z2370,Z3199⟩,⟨Z722,(R Z1761 u100 100),Z2547,Z3415⟩,⟨Z1016,(R u101 Z1988 101),Z2770,Z3683⟩⟩,⟨⟨⟨Z286,Z3880,Z286,Z286⟩,Z1282,(R u76 Z2265 76),(R u121 Z2940 121)⟩,⟨⟨(R u76 Z548 76),Z4075,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1554,Z2390,Z3244⟩,⟨Z791,(R (R u36 Z1839 36) u44 44),Z2594,Z3496⟩,⟨(R u85 Z1068 85),Z2025,Z2803,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3778,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1128,(R u57 Z2076 57),Z2842⟩,⟨⟨Z401,Z3951,Z401,Z401⟩,Z1393,Z2330,(R u121 Z3040 121)⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4144,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,(R Z1627 u28 28),(R u79 Z2427 79),Z3306⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1910 37),(R u36 Z2653 36),Z3575⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1169 85),Z2165,Z2887⟩,⟨⟨Z465,(R Z4017 u20 20),Z465,Z465⟩,(R u85 Z1475 85),Z2353,(R u121 Z3138 121)⟩,⟨Z692,(R u36 Z1724 36),Z2478,Z3328⟩,⟨Z954,(R u37 Z1959 37),(R u37 (R u21 Z2719 21) 37),Z3654⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3867,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1224,Z2219,(R u57 Z2928 57)⟩,⟨⟨Z510,Z4042,Z510,Z510⟩,Z1516,Z2374,Z3208⟩,⟨(R u79 Z762 79),(R u36 Z1773 36),(R Z2562 u58 58),Z3427⟩,⟨Z1028,(R u101 Z1998 101),Z2778,Z3712⟩⟩,⟨⟨⟨Z290,Z3884,Z290,Z290⟩,Z1296,(R u37 Z2278 37),(R u121 Z2944 121)⟩,⟨⟨(R u79 Z556 79),Z4091,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1562,(R Z2406 u15 15),Z3258⟩,⟨(R (R Z799 u12 12) u15 15),(R (R u36 Z1844 36) u44 44),(R Z2618 u59 59),Z3506⟩,⟨(R u21 Z1077 21),Z2031,Z2812,Z3753⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
