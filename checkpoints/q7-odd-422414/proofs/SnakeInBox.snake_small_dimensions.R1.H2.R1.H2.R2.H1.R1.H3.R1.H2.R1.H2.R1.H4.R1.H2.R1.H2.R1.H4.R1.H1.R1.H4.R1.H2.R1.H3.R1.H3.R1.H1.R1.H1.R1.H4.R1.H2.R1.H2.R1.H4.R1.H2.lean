import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit344456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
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
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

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
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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
private def s2397740 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 15906218125) (lf 990912328639266970) (lf 3277139)) (node (lf 113810124955787) (lf 833265998702641304) (lf 128108608643271) (lf 14630912090)) (node (lf 12282224791) (lf 14027399305) (lf 134706483585203) (lf 15704809578)) (node (lf 1318945) (lf 132505178595529) (lf 3293443) (lf 136355146301546))) (node (node (lf 10134610055) (lf 133602945163411) (lf 139103053766861) (lf 3309923)) (node (lf 936836693155233928) (lf 8389107765) (lf 136905372803241) (lf 119856968712216)) (node (lf 50029859676187) (lf 113813212455051) (lf 112434676557187076642734132) (lf 16107618358)) (node (lf 319523) (lf 16309248211) (lf 3359007) (lf 319523))) (node (node (lf 5033287691) (lf 16443154581) (lf 6241853521) (lf 3285391)) (node (lf 14161240211) (lf 811075) (lf 129207784521898) (lf 126454307012636)) (node (lf 120407194820755) (lf 6241787981) (lf 66528306077785) (lf 128656685744206)) (node (lf 1876141) (lf 14295916693) (lf 3162419) (lf 1876141))) (node (node (lf 95118293082253) (lf 828762948696850582) (lf 827491) (lf 3416479)) (node (lf 30238650327059) (lf 13490512007) (lf 132507057856721) (lf 16107421726)) (node (lf 8117414157133615939724) (lf 44535523139599) (lf 1711436585663037500) (lf 15705350250)) (node (lf 15637749927) (lf 8120901657) (lf 3506497) (lf 15637749927)))) (node (node (node (lf 1204363) (lf 2886000655) (lf 6241869901) (lf 3359067)) (node (lf 927828394321764490) (lf 4093992987) (lf 127558852591782) (lf 15704653930)) (node (lf 84122774184073) (lf 50033081294923) (lf 133605831098546) (lf 16241680498)) (node (lf 2214846489) (lf 132505178546321) (lf 3482023) (lf 16913399932))) (node (node (lf 13356032135) (lf 4094074931) (lf 139103053652125) (lf 3457383)) (node (lf 5570207763) (lf 103915929829532) (lf 9150666052578913616040) (lf 16107372568)) (node (lf 50029859659795) (lf 129207314800843) (lf 139104664576213) (lf 13825065027)) (node (lf 1368227) (lf 1089990970819895442) (lf 3522847) (lf 1368227))) (node (node (lf 11476770955) (lf 1396146674501828646) (lf 1585318752055656480) (lf 3424627)) (node (lf 46731190542357) (lf 1745097) (lf 139104396091627) (lf 136349911810076)) (node (lf 981871590655615114) (lf 14027432139) (lf 1693419988130267224) (lf 138552290541646)) (node (lf 3691307015) (lf 1098999269653364884) (lf 3424567) (lf 3691307015))) (node (node (lf 2080497675) (lf 8120639543) (lf 1876195) (lf 3408255)) (node (lf 87421443301523) (lf 15503777927) (lf 16175169744) (lf 12214255651)) (node (lf 18144022421519) (lf 12322848423038629232654) (lf 139104664395965) (lf 16242221170)) (node (lf 1044936279962468488) (lf 50033349713947) (lf 3195205) (lf 1044936279962468488)))) (node (node (node (lf 1105927) (lf 63225610018867) (lf 8389369941) (lf 3318163)) (node (lf 114908697059469) (lf 172627352436762) (lf 1621353597059760200) (lf 16912613500)) (node (lf 6789122479188201341064) (lf 50033081278475) (lf 66528306159669) (lf 16912769148)) (node (lf 270365) (lf 1728595) (lf 3277077) (lf 270365))) (node (node (lf 110511187435657) (lf 12416622771) (lf 1135028616763637916) (lf 3359083)) (node (lf 3422773267) (lf 499769) (lf 1630362445917470762) (lf 86871887822876)) (node (lf 6107127827) (lf 1053962173398221003) (lf 139104933028021) (lf 1966147)) (node (lf 160535408967714) (lf 7852433491) (lf 3260709) (lf 160535408967714))) (node (node (lf 13624270987) (lf 12416639155) (lf 63229100089443) (lf 3252619)) (node (lf 117108525703317) (lf 1876181) (lf 139104127639725) (lf 100066161770526)) (node (lf 85837127663781805736280076) (lf 15906513101) (lf 16712106216) (lf 128657491050586)) (node (lf 10847144912192639614982) (lf 1720470) (lf 3359035) (lf 10847144912192639614982))) (node (node (lf 43432789794823) (lf 8120639513) (lf 1892455) (lf 3539327)) (node (lf 100615985504407) (lf 5973286983) (lf 64329148555315) (lf 13825761358)) (node (lf 10551960966121102950414) (lf 114363102478478) (lf 139104597278908) (lf 16913309820)) (node (lf 7181000715) (lf 12765570287405265141786) (lf 3293515) (lf 7181000715)))) (node (node (node (lf 4764917767) (lf 7717937171) (lf 8389369885) (lf 3490145)) (node (lf 720655664502898824) (lf 499741) (lf 132506789404841) (lf 10939990040)) (node (lf 828750302635278472) (lf 99740291179273090748661770) (lf 68727597867061) (lf 12214640694)) (node (lf 88521357598865) (lf 14698586323) (lf 3375389) (lf 88521357598865))) (node (node (lf 1138699) (lf 12416622741) (lf 778271) (lf 3178861)) (node (lf 10403111059) (lf 175925887434784) (lf 129207851638955) (lf 10469531676)) (node (lf 87421711769739) (lf 1053962173398212746) (lf 9150688575524852891828) (lf 119860592590926)) (node (lf 1417385) (lf 7852499029) (lf 3309863) (lf 1417385))) (node (node (lf 7453250302387237781643) (lf 12416639127) (lf 133606435250403) (lf 3187075)) (node (lf 1237015) (lf 13893181639) (lf 132507057627309) (lf 10604027934)) (node (lf 121508719730829) (lf 15906480269) (lf 16712007864) (lf 138553095848026)) (node (lf 1035920284480454790) (lf 8120901717) (lf 3350935) (lf 1035920284480454790))) (node (node (lf 113809185431691) (lf 101717107875993) (lf 1612345848116297798) (lf 1335440)) (node (lf 12282175639) (lf 14027399367) (lf 1666395641519816754) (lf 1876131)) (node (lf 10805829775) (lf 5436465229) (lf 3162371) (lf 136354877866086)) (node (lf 12684992683) (lf 120960977617098) (lf 3457359) (lf 12684992683))))) (node (node (node (node (lf 1138823) (lf 352295) (lf 120410617757850) (lf 3293523)) (node (lf 113810124955783) (lf 1116994424628740264) (lf 128108608413863) (lf 1179749)) (node (lf 12282159239) (lf 15638012041) (lf 134156727894226) (lf 1966115)) (node (lf 2214846493) (lf 114912858284177) (lf 3326211) (lf 138554169589866))) (node (node (lf 13355835527) (lf 819754100241744018) (lf 121510733389981) (lf 3342691)) (node (lf 936836693155217544) (lf 8389107741) (lf 9150666052579048063144) (lf 15369175064)) (node (lf 50029725442067) (lf 129207314784459) (lf 139104933028083) (lf 133053121708086)) (node (lf 352291) (lf 14698569875) (lf 3408159) (lf 352291))) (node (node (lf 2885902347) (lf 1499191) (lf 6241853473) (lf 3482023)) (node (lf 14161436819) (lf 827477) (lf 1941613) (lf 128653330300956)) (node (lf 120407194820747) (lf 7315529805) (lf 66528306077753) (lf 16107814990)) (node (lf 1876149) (lf 16443482325) (lf 3309875) (lf 1876149))) (node (node (lf 112710479126669) (lf 1515577) (lf 860261) (lf 3539325)) (node (lf 30238650327047) (lf 15503843527) (lf 132506990739664) (lf 133051511095326)) (node (lf 8117414155484147122316) (lf 12322848423588720623686) (lf 1711436585662906428) (lf 1966181)) (node (lf 12416524425) (lf 12691900403601361141784) (lf 3522881) (lf 12416524425)))) (node (node (node (lf 1335435) (lf 166029074677774) (lf 8389369947) (lf 3391835)) (node (lf 927828394321764486) (lf 3422904347) (lf 127008761233574) (lf 1966224)) (node (lf 101715631349911) (lf 58829174317131) (lf 2007157) (lf 16643981347)) (node (lf 270367) (lf 1080978823360118984) (lf 3514795) (lf 136355683172466))) (node (node (lf 84122371432583) (lf 3825639445) (lf 1135028616763703500) (lf 3539303)) (node (lf 1812127763) (lf 138551150149804) (lf 1925227) (lf 133051108442136)) (node (lf 2080595979) (lf 120410416439435) (lf 139104664576181) (lf 14630469699)) (node (lf 1400995) (lf 1744981) (lf 3178789) (lf 1400995))) (node (node (lf 13624254603) (lf 1396146674501828630) (lf 1585318752055590944) (lf 3277173)) (node (lf 10182981059645284720658) (lf 1876169) (lf 132507057873101) (lf 138548935098396)) (node (lf 981871590588432522) (lf 14832738507) (lf 1693419988130267192) (lf 14630559834)) (node (lf 6912663591) (lf 14161600663) (lf 3473719) (lf 6912663591))) (node (node (lf 43432789794827) (lf 66524279136281) (lf 1908965) (lf 3441023)) (node (lf 100615582834835) (lf 1035941177416278150) (lf 16175136976) (lf 12215148598)) (node (lf 17044242358287) (lf 113813078204559) (lf 139104127525053) (lf 16643981413)) (node (lf 1400875) (lf 12765570287955625001034) (lf 3293509) (lf 1400875)))) (node (node (node (lf 1543626759) (lf 7717953587) (lf 6241820701) (lf 3375457)) (node (lf 88520417992841) (lf 172626681348122) (lf 1621361843598295112) (lf 85772107743256)) (node (lf 720660063086346376) (lf 58829174300683) (lf 68727329415253) (lf 12214362166)) (node (lf 270361) (lf 63228026183699) (lf 3162391) (lf 270361))) (node (node (lf 110512261177481) (lf 12685058227) (lf 1135028616360984732) (lf 3391851)) (node (lf 5570256915) (lf 4094107681) (lf 1630362445917274154) (lf 10469269532)) (node (lf 6107127819) (lf 981897982156300426) (lf 136905641074869) (lf 16241279043)) (node (lf 1384611) (lf 6241853525) (lf 3309861) (lf 1384611))) (node (node (lf 11476885643) (lf 101717107957927) (lf 106993846205060452603936802) (lf 3375481)) (node (lf 117110136348821) (lf 125358554317000) (lf 130307900154029) (lf 10603749406)) (node (lf 86322065875085) (lf 14027432077) (lf 136905574121656) (lf 16107913306)) (node (lf 127005875314855) (lf 14094483606) (lf 3391803) (lf 127005875314855))) (node (node (lf 5301723143) (lf 11511308765289750364184) (lf 57731273482311) (lf 10201727000)) (node (lf 10671562903) (lf 7047028807) (lf 64329148424243) (lf 14630469667)) (node (lf 10551960965571011592206) (lf 114363102445710) (lf 139104060407996) (lf 128658296356966)) (node (lf 129204227498123) (lf 121510733439131) (lf 3342667) (lf 129204227498123)))) (node (node (node (lf 9597689991) (lf 92487031301390908245950482) (lf 105181121517887267174711324) (lf 3514795)) (node (lf 7674566190327676371080) (lf 1024061) (lf 136904835915977) (lf 100065759117336)) (node (lf 828750302635262088) (lf 99740291233316286277107722) (lf 66528305913909) (lf 15369420854)) (node (lf 88521223381137) (lf 16309199059) (lf 3391773) (lf 88521223381137))) (node (node (lf 1006739467) (lf 16443187381) (lf 6376087631) (lf 3244397)) (node (lf 12013723795) (lf 581699) (lf 129758144512202) (lf 113260167282716)) (node (lf 120407194837147) (lf 5436448843) (lf 9298262528114529304756) (lf 13825253454)) (node (lf 1482921) (lf 7852433429) (lf 3359023) (lf 1482921))) (node (node (lf 86321394720907) (lf 101717107859607) (lf 1053968771944571042) (lf 3219847)) (node (lf 17044108140563) (lf 127007486189767) (lf 8855504637150434525356) (lf 15369224222)) (node (lf 6936696433977169445004) (lf 8707854109071898132620) (lf 2072701) (lf 15435874405)) (node (lf 1035927981061849222) (lf 5973385241) (lf 3375425) (lf 1035927981061849222))) (node (node (lf 87420906365063) (lf 136901614297257) (lf 1612345848116297766) (lf 12214992950)) (node (lf 10671546515) (lf 15638012103) (lf 1666395641519685682) (lf 15435874339)) (node (lf 10671579287) (lf 5436465225) (lf 3187075) (lf 138553901154406)) (node (lf 15906218155) (lf 990912328639266970) (lf 3490127) (lf 15906218155))))) (node (node (node (node (lf 1204359) (lf 352271) (lf 1810525) (lf 3342675)) (node (lf 711647915559436422) (lf 4094058539) (lf 127558852821190) (lf 1876112)) (node (lf 6715326495144419672198) (lf 1044949476249747592) (lf 134156727894194) (lf 1966243)) (node (lf 2214846493) (lf 132505178595473) (lf 3350935) (lf 16242311282))) (node (node (lf 11208417415) (lf 1089970077883973778) (lf 139103053766813) (lf 3359079)) (node (lf 1204243) (lf 139100905971869) (lf 8855486620552901755048) (lf 126454038577176)) (node (lf 6107144219) (lf 120410282221707) (lf 136905641320661) (lf 136351656640566)) (node (lf 417827) (lf 16309182611) (lf 3473695) (lf 417827))) (node (node (lf 9597722763) (lf 31339772796967) (lf 6241787937) (lf 3359091)) (node (lf 7748434236364146507923) (lf 11953940565911115726914) (lf 1639370194860933196) (lf 16107405340)) (node (lf 711654513434574986) (lf 5436448781) (lf 66528305946681) (lf 133054732320846)) (node (lf 1026919682631073954) (lf 14832803989) (lf 3359031) (lf 1026919682631073954))) (node (node (lf 918828892453707914) (lf 3825655861) (lf 893029) (lf 3359103)) (node (lf 10256524826167014998022) (lf 13893165191) (lf 16175169768) (lf 136350046027806)) (node (lf 8117414157133615890572) (lf 12322848423588720623630) (lf 1711436585126035516) (lf 1966309)) (node (lf 15637881001) (lf 1794139) (lf 3547567) (lf 15637881001)))) (node (node (node (lf 1335443) (lf 1466419) (lf 6241869853) (lf 3490139)) (node (lf 927828394254614662) (lf 172627352502314) (lf 1908841) (lf 16241524850)) (node (lf 101715094462601) (lf 58829979623499) (lf 68727597867123) (lf 16644333688)) (node (lf 2214830105) (lf 941365585509941392) (lf 3547567) (lf 138554706460786))) (node (node (lf 92918464454791) (lf 7852204085) (lf 995415378645057692) (lf 3211625)) (node (lf 3422740499) (lf 1499295) (lf 59930565173323) (lf 136349643374616)) (node (lf 50029859659787) (lf 129206509461643) (lf 134706483601589) (lf 15435874371)) (node (lf 1466531) (lf 5973385299) (lf 3195173) (lf 1466531))) (node (node (lf 10403045515) (lf 1396146674501730326) (lf 1585318751787155488) (lf 3309941)) (node (lf 86321931657363) (lf 1745101) (lf 132507057873069) (lf 10603487262)) (node (lf 1286173) (lf 15906480331) (lf 1693419988130136120) (lf 15369715802)) (node (lf 6912532487) (lf 1720518) (lf 3522871) (lf 6912532487))) (node (node (lf 5301723147) (lf 3825639449) (lf 1941733) (lf 3473791)) (node (lf 10268893331) (lf 1646665) (lf 132506990739664) (lf 1335363)) (node (lf 10551960966121102983190) (lf 114363102478534) (lf 139104597410012) (lf 16644874360)) (node (lf 352267) (lf 12765570287955625000986) (lf 3342661) (lf 352267)))) (node (node (node (lf 4764852231) (lf 3691405331) (lf 8389369933) (lf 3408225)) (node (lf 114908697059465) (lf 1548349) (lf 136905372803303) (lf 86871619387416)) (node (lf 828750302635278484) (lf 58829979607051) (lf 68727329415221) (lf 113261912113206)) (node (lf 88521357631641) (lf 12470404363979179180050) (lf 3211543) (lf 88521357631641))) (node (node (lf 900812294115631238) (lf 16443154611) (lf 778331) (lf 3457387)) (node (lf 5570453523) (lf 499745) (lf 1630361895557480490) (lf 10940022812)) (node (lf 85232590831888008332066826) (lf 1053955576194228362) (lf 139104664330421) (lf 16643981379)) (node (lf 1417379) (lf 7852466261) (lf 3326245) (lf 1417379))) (node (node (lf 13624369291) (lf 101717107957911) (lf 106994141352965631956762658) (lf 3424633)) (node (lf 954862087250813074) (lf 1630279) (lf 139104396091597) (lf 113260301500446)) (node (lf 103914386186389) (lf 15906611405) (lf 16712106168) (lf 133055537627226)) (node (lf 127005875298439) (lf 1622166) (lf 3506491) (lf 127005875298439))) (node (node (lf 5301854223) (lf 101717107974297) (lf 57731273482279) (lf 10470162460)) (node (lf 100615582834823) (lf 5973352521) (lf 63228563054643) (lf 14631067738)) (node (lf 10805829787) (lf 113813011087502) (lf 1139544861982818492) (lf 16108011622)) (node (lf 94569476931722) (lf 121510733373595) (lf 3359055) (lf 94569476931722)))) (node (node (node (lf 11208302727) (lf 133602945179827) (lf 139103053766869) (lf 3539297)) (node (lf 936828446616682632) (lf 8389107765) (lf 136904835915945) (lf 10201096216)) (node (lf 1269787) (lf 120410416455883) (lf 112434528969722038816768052) (lf 126456051843126)) (node (lf 88521290514584) (lf 14295916691) (lf 3490077) (lf 88521290514584))) (node (node (lf 1812062219) (lf 12685058197) (lf 6376087583) (lf 3309933)) (node (lf 14161207443) (lf 614467) (lf 129758144512170) (lf 119857237147676)) (node (lf 120407060603027) (lf 6241755211) (lf 9298276040562678857908) (lf 15369617486)) (node (lf 1876137) (lf 14832804051) (lf 3457327) (lf 1876137))) (node (node (lf 95117487743115) (lf 12282388631) (lf 1089997568963535010) (lf 3375485)) (node (lf 17044108140551) (lf 113812943986823) (lf 9298226494919463764140) (lf 126454441230366)) (node (lf 8117288054694580748428) (lf 1695823) (lf 68727329235005) (lf 15436914790)) (node (lf 12416524455) (lf 8120901705) (lf 3408193) (lf 12416524455))) (node (node (lf 113809185431687) (lf 136901614297241) (lf 1612345848116068390) (lf 1179715)) (node (lf 12282159251) (lf 13490512009) (lf 1666395090623021106) (lf 15436374118)) (node (lf 10671546511) (lf 132505178595533) (lf 3195139) (lf 16108044394)) (node (lf 12684992653) (lf 120960977617050) (lf 3539279) (lf 12684992653))))) (node (node (node (node (lf 1335431) (lf 319503) (lf 6241869909) (lf 3211609)) (node (lf 927820697673220230) (lf 4094058523) (lf 127558852821158) (lf 15436218470)) (node (lf 48932092846101) (lf 1663051) (lf 134156727763122) (lf 16241279011)) (node (lf 2214846489) (lf 132505178579089) (lf 3449251) (lf 16644964472))) (node (node (lf 13355901063) (lf 3825639475) (lf 139103053717661) (lf 3424615)) (node (lf 1543675923) (lf 139100905906333) (lf 9150634525732254580904) (lf 128653061865496)) (node (lf 2080595987) (lf 129206375243915) (lf 136905641320629) (lf 138550679928886)) (node (lf 811043) (lf 133605361344659) (lf 3490079) (lf 811043))) (node (node (lf 10403029131) (lf 31339772796951) (lf 1585318752055656528) (lf 3391859)) (node (lf 15944596496403) (lf 1679561) (lf 1639378441399468108) (lf 133051376877596)) (node (lf 981871590655615122) (lf 7315496973) (lf 66527500640313) (lf 136353267253326)) (node (lf 1368103) (lf 16443416725) (lf 3408183) (lf 1368103))) (node (node (lf 1171471) (lf 3825655833) (lf 958565) (lf 3383707)) (node (lf 10256632912558071889926) (lf 127007486173319) (lf 132506990739664) (lf 138549069316126)) (node (lf 1302559) (lf 12322848423588720590862) (lf 139104664527069) (lf 16241279077)) (node (lf 15637749897) (lf 51133398278219) (lf 3178821) (lf 15637749897)))) (node (node (node (lf 89070240874630) (lf 3691421747) (lf 68725718605853) (lf 3293533)) (node (lf 79724190736521) (lf 172627352502298) (lf 66527500755017) (lf 16644178040)) (node (lf 101715094446217) (lf 58829979639883) (lf 66528306159701) (lf 16912449571)) (node (lf 2214830105) (lf 1080978823225868432) (lf 3383707) (lf 138555109113976))) (node (node (lf 92919001391241) (lf 7852236853) (lf 1135028616763703452) (lf 3342697)) (node (lf 5570224147) (lf 1491102) (lf 1630362445917470794) (lf 138548666662936)) (node (lf 6107160603) (lf 129207314768011) (lf 139104933028053) (lf 15704342595)) (node (lf 1859747) (lf 6241820755) (lf 3227941) (lf 1859747))) (node (node (lf 11476787339) (lf 1396146124410372118) (lf 1859683) (lf 3342709)) (node (lf 99516339658901) (lf 1876173) (lf 139104127639757) (lf 10940039198)) (node (lf 85837127663781805736280084) (lf 14832771277) (lf 1693419987324829752) (lf 126458467762266)) (node (lf 56628540137479) (lf 14094483606) (lf 3211577) (lf 56628540137479))) (node (node (lf 2080497671) (lf 8120639541) (lf 2007269) (lf 3506559)) (node (lf 87421443301511) (lf 5436416071) (lf 1990771) (lf 13825064995)) (node (lf 10551960966121102983182) (lf 936862535504150670) (lf 139104597409980) (lf 16912449637)) (node (lf 876587) (lf 12765570287955624935450) (lf 3162443) (lf 876587)))) (node (node (node (lf 2617434119) (lf 7717969971) (lf 6241755165) (lf 3440993)) (node (lf 114909770817677) (lf 499765) (lf 132506789404873) (lf 10200834072)) (node (lf 828746454143238280) (lf 99739700883462732043010058) (lf 68727597867093) (lf 119858981978166)) (node (lf 88521357631633) (lf 12470512450370236071954) (lf 3162395) (lf 88521357631633))) (node (node (lf 900812294652502150) (lf 12685090997) (lf 778319) (lf 3539307)) (node (lf 14161191059) (lf 466977) (lf 130307900334283) (lf 100066027552796)) (node (lf 87421711769747) (lf 1053962173263995018) (lf 9298276040563618513076) (lf 16912449603)) (node (lf 1482915) (lf 5973385237) (lf 3211559) (lf 1482915))) (node (node (lf 13624500363) (lf 12416639143) (lf 106994141370980030466244642) (lf 3449251)) (node (lf 954862087519248530) (lf 56630151012359) (lf 139104396091565) (lf 119857371365406)) (node (lf 121506572181645) (lf 14832738445) (lf 136905574121656) (lf 136354072559706)) (node (lf 819747502366670982) (lf 14094483606) (lf 3522875) (lf 819747502366670982))) (node (node (lf 87420906365067) (lf 136901614297269) (lf 56631493189671) (lf 10604380190)) (node (lf 10268893319) (lf 7047159881) (lf 1666395641519816786) (lf 1335397)) (node (lf 10805829783) (lf 1712209) (lf 3129438) (lf 133056342933606)) (node (lf 128654404575394) (lf 120410684874907) (lf 3408207) (lf 128654404575394)))) (node (node (node (lf 13355786375) (lf 133602810945683) (lf 121510733455517) (lf 3162467)) (node (lf 936836693155233932) (lf 8389107741) (lf 136905372803273) (lf 113259898847256)) (node (lf 2080612379) (lf 129206509478091) (lf 112434676543674628493180980) (lf 128655075131446)) (node (lf 1335331) (lf 133605361361107) (lf 3522845) (lf 1335331))) (node (node (lf 2885804043) (lf 16443220149) (lf 6375989279) (lf 3342701)) (node (lf 12013756563) (lf 680003) (lf 129758144315562) (lf 10469810204)) (node (lf 120407060603019) (lf 7315497035) (lf 2039929) (lf 126457662455886)) (node (lf 1482925) (lf 16443416787) (lf 3522863) (lf 1482925))) (node (node (lf 112709673787531) (lf 12282290327) (lf 1089999767986790562) (lf 3391869)) (node (lf 30238650343447) (lf 15503794375) (lf 9298240007367613317292) (lf 128653464518686)) (node (lf 8117414157133615939732) (lf 44535523139655) (lf 1711436585663037532) (lf 15704342629)) (node (lf 11342766217) (lf 5973286937) (lf 3440961) (lf 11342766217))) (node (node (lf 113810124972175) (lf 136901614280857) (lf 1612345298024710182) (lf 13825605710)) (node (lf 10671546503) (lf 15638077641) (lf 134706483716307) (lf 15704342563)) (node (lf 720663361889681550) (lf 114912858316945) (lf 3260675) (lf 133056611369066)) (node (lf 15906349229) (lf 120960977551514) (lf 3162451) (lf 15906349229))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd8a3c8c3a10799 0xb0423c4793886e 0xb5423c47958576 0x1e6616a83cc8f2f) (w 0x1682312c6670c49 0xf84354479b8cce 0x4bc0b6479d8f0e 0x1b9421a818b0f3f)) (q (w 0xdfc1b847a18eae 0x178e2c685e28f47 0x177c3d2c6570ca9 0x1e9e22c84848bbf) (w 0x185a2ddc6670b75 0x113230bc6550cae 0x184a32ac18b0872 0x19bc2bb47a98f36))) (q (q (w 0x169c3d5c58b0cdf 0x15da3d7c1710f5b 0x194c3d8c58f0cca 0x184c33386648f67) (w 0x11343dac5770ccb 0x174633385d08f6f 0x6c42f586110b65 0x15323ddc2c50f73)) (q (w 0x841b947bd8f66 0xdfc1c182d28f7f 0x1f0e19082d28f83 0x1b122d4c58d0b51) (w 0x19c23e2c753081a 0x16923e3c5770b1a 0x1b123e4c5bd0c86 0x3dc1ea47cb8532)))) (q (q (q (w 0x1f3e097816e8f9b 0x10e436b47d18316 0x19642e047d3886a 0x17060d8821b0b56) (w 0x14f23eac2690491 0xbe41ea47d78476 0xbac1be82d28fb3 0x8c411147db85f2)) (q (w 0x7e40fd856e8fbb 0x1f862e885da8fbf 0x62c14d82b9051a 0x1f9626484e28fc7) (w 0x18523f3c5230a0d 0x44a3f4c65f0cc2 0x163c32e47eb81e6 0x186630d86188b1f))) (q (q (w 0x190c2fc47ed8bc2 0x17ee30d85fa8bf3 0x16822c3c5870b91 0x1ea4225458f8b1e) (w 0x197c33085dc8b43 0x182633386088b93 0x162c2ea47ef8c26 0x1fce33085d28fe3)) (q (w 0x1fc430647f58b46 0x1bd637a800e8fe3 0x16c23fbc711001d 0x32c0d885910c82) (w 0x1646171836c8197 0x1732335c66b0aed 0xc741ff47c78f8e 0x16242de47f98842))))) (q (q (q (q (w 0x52400481468ff7 0x52637c800e828f 0x10d43a646f985a6 0x1ffe21a87588ffb) (w 0x15322e2c6670b89 0x17142ed48018bbe 0xa3a402c24d1007 0x11bc2b64807841a)) (q (w 0x1bac007480988da 0x16f4321866c8dd7 0x16342df45bd8aee 0x202e21082d28b7f) (w 0x169a406c6610cbd 0x196c2d6458b8b16 0xb122d3c1b10b9e 0x11bc2b745cf8bce))) (q (q (w 0x1c440e2480f88da 0x16142da47118ee2 0x8ac3dc45858362 0x2f41fe45b5858a) (w 0x204629185548f73 0xf42409c3cb06e9 0x135427148158746 0x20662918504902f)) (q (w 0x17d630986670be9 0xdca40dc6610c15 0x148c2a8481d85b2 0x20862fc85a4903f) (w 0x212411c4d509d1 0x20961b9836d00a2 0x1b2a413c32b07f1 0x1b02414c29b0532)))) (q (q (q (w 0xa64363482b8532 0x1dac2d38272905b 0x169e378800e84e7 0x1b7a378c4390db9) (w 0x20c6371882f88a2 0x10e436d48338872 0x20de21c86ce906b 0x20e6234846f0a05)) (q (w 0xf4241dc7db09d5 0x6a40ec483d873a 0x20fe0f084ea83b3 0x13a427282ff094d) (w 0x1b7408f86c09083 0x11ac23785529087 0x7e40ff84be908b 0x11b41a884de908f))) (q (q (w 0xb24166838e9093 0x18c63338630871f 0x212e14f81ef0521 0x1922426c3910805) (w 0xd2419b46498cae 0x19163338644909f 0x13ac272835109b9 0xa0a333c1bd03ca)) (q (w 0xcd2428c1b9037e 0x214e1fe84030696 0x10d439c807f0d01 0x172415c4855886e) (w 0x18c432e45c98ac6 0x215e0f283048c63 0xa3a26ec46d09b9 0x15e242cc2b90fc2)))))) (q (q (q (q (q (w 0x42d5885b8cb2 0x1434372485d8362 0x191e330864690bf 0x1e02430c1ef0415) (w 0x217c373486384d2 0x15ec2bc800090bf 0x15ee01383728af3 0x1ab2432c50d09f5)) (q (w 0x1d12433c26704d2 0x10dc38a4869886e 0x10d421b873890d7 0x21be1c082d290db) (w 0x15922c6c58d0bad 0x158a2ebc4bb0986 0x72c23f48718a1a 0x6bc234845c90e7))) (q (q (w 0x16262c485ca88bb 0x172e02980550981 0x130243ac32906e9 0x12f243bc04f00a2) (w 0x10e436a48798992 0x1f4c194887b886e 0x21fe285856c90fb 0x15c242cc29910b1)) (q (w 0x220e2858881852a 0x2162442c4c90ad9 0x10e434a4859842e 0x222610b84fc910f) (w 0x202a445c54109ed 0x22361fc880b883a 0x92a41bc837001d 0x21fa447c2b91006)))) (q (q (q (w 0x18d243fc4f70986 0x8fc2b646358c86 0x162431446438ae6 0xa3a2c4c47f0492) (w 0x7bc2594629842e 0x18ce33086329123 0x169a2e3c4b50b8e 0xe041b94893886e)) (q (w 0x225e22884b4912b 0x226614a84c30ae5 0x138a44dc58d0519 0x10d43a7489d892e) (w 0x22861e18572913f 0x17fa451c4370e7d 0x17ba2ffc5e70cb2 0x14343a445ef8cb2))) (q (q (w 0x229e1948402914b 0x1542318c6310ac9 0xb641ea48a9891a 0x22b61d084029157) (w 0xdd2313c6570c4d 0x1341b8465785c6 0x22c616c836c915f 0xff2459c0b907a1)) (q (w 0xb941eb48b58696 0x22e61de82d2916f 0x15442ac823b0a75 0xd3c45c83d09177) (w 0x12ba45ec2d907fe 0x142c2a848bf90fe 0x15540f284a49183 0x18d425948c38aa2))))) (q (q (q (q (w 0x1a6634c800e918b 0xb14000885b0bcd 0x83c10a885c8bcf 0x6ce0d9800e90b7) (w 0x231e2a8846f1175 0x116a464c44f0a09 0xb34218445b88d2 0x1541ba442f885e)) (q (w 0x232e1d083d08863 0xff4466c3c30a05 0xca41b648cf873e 0x15440f2855491a3) (w 0x22d645a840291a7 0x1ef246ac6610b45 0x1ed422448d78a1a 0x236e40d866891b3))) (q (q (w 0x102c46ec57707d6 0xc442f348df886a 0xbe424443118612 0x1fd414848e185fe) (w 0xfe402a83348feb 0xa8c15c48e387fa 0x200640082b891cb 0x239e25a828b09f9)) (q (w 0x23a6246850b0a91 0x23ae00f82fd006d 0x125427548ed83c6 0x182e46a860a91df) (w 0x13aa336c66d0aed 0x9c42a788d5891a 0x1eae3d5860c91e3 0xcca479c11f02d9)))) (q (q (q (w 0xda47ac2d30732 0x6e051809f0036 0x22ba47bc2e307ad 0x19a42bb48af80aa) (w 0x23e60f180348cd3 0xc642c185d90be5 0x133c25d43198002 0x92a47dc31f0be7)) (q (w 0x1eb40b647c78f8e 0x74c24c848691fb 0x24061bd844c91ff 0x1e7a481c3e10891) (w 0x106446c47ad8f5a 0x241e3308668920b 0x102c46c465f8cbe 0x17b62f682c49213))) (q (q (w 0x1542485c25d07a1 0x163433844e189c2 0x2392486c5770526 0x17942e648e58bc6) (w 0xf3401383d08b9b 0x24460c988d8921f 0x244e1b8802306d9 0x93a48ac02106e9)) (q (w 0xbac1e649178b9a 0x9ec2ac4919921e 0x121c0ee85589237 0x944282491d893a) (w 0x12740e98486923f 0x149c10e85049243 0xb9e173848a9247 0xa442e9c9070ba5))))))) (q (q (q (q (q (q (w 0x249624a8550920f 0xaa2493c5230ad9 0x4bc1494929908e 0x24b616a83d29257) (w 0x1292497c02b0135 0x4bc1f7493183c2 0x17ae2f582c49267 0x14f249ac43d0aed)) (q (w 0x24de2818509046a 0xb1249cc6170a91 0x186c30645ff8bfe 0xf2606883c88c1b) (w 0x15b22e9c5d3051d 0x15c199493b883a 0x112a49ec4bd0976 0x199620589350cca))) (q (q (w 0xfb23dac7b50895 0xf3246dc57711b6 0x1254271493585c6 0x116e0d7845a927f) (w 0x75a112c1ad0449 0x6a40ed41d78352 0x14e6237853883b7 0x117a29dc46f0a75)) (q (w 0x6ac0fa445f835e 0x7de0d581f683eb 0x88a29bc46f0a6d 0x11bc3eb4223835a) (w 0x14f6237853c8faf 0x128a26dc46d09b5 0x11ac25244a388d6 0x12a623584a8894b)))) (q (q (q (w 0x129a26fc46d09bd 0x6b43ee44a788d6 0x124623184908fbb 0xc6a28fc4670a3d) (w 0xaf418b431b857a 0x124e2318492862f 0x1472290c4670a41 0x69410d451d88ce)) (q (w 0x131e23284c68437 0xe52262c4650989 0xafc1cb4395857e 0x7460d081d0872f) (w 0x114a22ac1a708a9 0x69c22b4453834e 0x2506076883c88af 0x1f423cfc43d0f3d))) (q (q (w 0x6942e047d18872 0x9ce38582728b83 0x1f4a18cc2bd0631 0xaf4188485590aa) (w 0x242621a89088623 0x2332c4390cc9 0x160c00045818b02 0x15f62be80008b07)) (q (w 0x6c2000c57f0001 0x16b40d8457f8b56 0x16b62d781b08b57 0x6c22d7c5b10361) (w 0x17a416241b18b66 0x15de3388576858b 0x16722cdc6610b35 0x17942cf459d8c36))))) (q (q (q (q (w 0x16c632c861e8b3f 0x165a2c9c6590b25 0x196c2be45978cb2 0x16ae32d85aa8afb) (w 0x16b2162c65b0589 0x190400045ad8ca2 0x16be32085ae8003 0x180a2d9c6110be1)) (q (w 0x184430745e58c22 0x160630885808bd3 0x160a2f5c6110bd5 0x6a400745838bb2) (w 0x6de0db800e8353 0x3a0d7c1af001d 0x6ac007419f833e 0x6b60d6800e8357))) (q (q (w 0x3a0dac1b5001d 0x1bdc00745d98dda 0x180e367800e8be3 0x3a307c6fd001d) (w 0x1c1400746118e12 0x187e35a800e8c37 0x3a320c70d001d 0x19e400746518e02)) (q (w 0x1e00381c4801f 0x712005c00b0389 0xb0422a400d801a 0x114e1608452838b) (w 0x71222ac2c108ad 0x118422941c588c2 0x1156230845488a7 0xdb222bc46908bd)))) (q (q (q (w 0x754111445f85aa 0x6e425384ea8cb3 0x1986274865b89ba 0x6b212ac2550fb9) (w 0xae2338c00b000e 0xd5427446798532 0x1b3e24787ba8d6b 0xa3a376c7b10bb5)) (q (w 0x233237bc299023e 0xefc28446fd877a 0x20840b747018a0a 0x14419b470586d2) (w 0x136a384c37306da 0x2492386c57103fe 0xe6c49a48cd8a4a 0x25161c885069287))) (q (q (w 0xf5a464c20d1191 0x197c2b1494785d2 0x1bb637682b89293 0x157a4a5c4c309d1) (w 0x20341f584f7095a 0x13ce2798562895b 0x137a4a6c3bf0ae1 0x2546260894f83f6)) (q (w 0x132449e49538976 0x13142f5863c92ab 0x14bc386856c8c7b 0x255e297856c8e1b) (w 0xf424a9c32912a5 0x142c2aa49598722 0x158c4aec26312b7 0x258611f853892bf)))))) (q (q (q (q (q (w 0x15ca46ec30f11b9 0x12ba4b0c56d12c2 0x17fc1cb4963898e 0x17fe18783ea872f) (w 0xb4a4b2c0f307a1 0xf224b3c4270852 0x18fa1e4c5290736 0x64c15c49698b0a)) (q (w 0xf3405e83a892d7 0x25be16f896d87aa 0x1212262c63b0989 0x13e231dc2df092e) (w 0x116431d4971889e 0xbec17c84e292e7 0x13a417f84e492eb 0x25de07983d485ff))) (q (q (w 0x12ea4bcc459126d 0xe6c281497b88b2 0x25fe0e9848892fb 0xf524c0c52912f9) (w 0xb7c244498381f2 0x261e2278484930b 0x13e427b80b50729 0x132c19184ba816b)) (q (w 0x262e0cd809a9313 0xf524a3c103128d 0xb7c1e6498d85aa 0x1fa63f48448931f) (w 0x1fb422449918ac6 0x97c24447ed8572 0x264e16f849707a2 0xffa4cac13f1159)))) (q (q (q (w 0xbc0f44997865e 0x122c17d848683d3 0x8fe11f853c9333 0x11644bd834b1279) (w 0x267617483d49337 0x5b24cfc9750799 0x13244cf45a18b42 0x26862a28562933f)) (q (w 0x268e16482f912d9 0x25624b7c2c912dd 0xe4427d49a581b2 0x1ef444182b8934f) (w 0x15dc2f182711107 0x108c20f82d29353 0x13041aa894e9357 0x142c2a9494f8976))) (q (q (w 0xae42b18263135b 0x187430a85e3101a 0x185647783770896 0xf524d7c0ff1339) (w 0x125430a49b181fe 0x230624d88c08c2b 0x75a4d9c2e107a9 0xc1c45f49b58052)) (q (w 0x22fe1fe83ff0722 0x26d624389b50909 0x26d24dbc2df07a9 0x121c48e855904ae) (w 0x26ee26584ba9373 0x7d24dec49f05a5 0x12ec26084d300a6 0x26fe081899c89a7))))) (q (q (q (q (w 0x125449283c31175 0xb2424f88ba9383 0x158c4ae82b89387 0x211c2b9495d8536) (w 0xa6c15c49c589a2 0x272609e83fc938f 0x17ca4e5c4951371 0x192427b45f38646)) (q (w 0x123423e49cd8cd6 0x274613b8554939f 0x246a4e9c2a70ae5 0x128427249d5893a) (w 0x4624ecc4c913af 0x6ec29d49db805e 0x13aa252c8c3094a 0x191c33449dd86ee))) (q (q (w 0x274629389d093bf 0x18524f0c3a70a11 0x7fc2b846158536 0x2fc128822293c7) (w 0xd341fc49e58462 0xd3c16949e786aa 0x27ae030809893d3 0x26e24f6c4d70add)) (q (w 0xc1c22f49ef88b2 0x27c626582d288bf 0x7d24f9c2e30909 0x14cc2aa49f583f6) (w 0xb943df83d493ef 0xb2429788c28f7f 0x27ee03c837493f3 0xb4a4fec3bf05a5)))) (q (q (q (w 0x255c169470d8e1a 0xddc3da49579016 0x28064d583fe93ff 0x280e16482d912d9) (w 0x1304502c04f06e1 0xc7c4dd4a07865a 0x185e30b84489377 0x1702504c2c90859)) (q (w 0x193428e4a0b844e 0x12042a84a0d8bd6 0x28464ac83ec941f 0xf42509c32d06e1) (w 0x44a50ac3a501fa 0x1e8a50bc0cd01d2 0xc7c1b647a3863e 0x21be1be886e9433))) (q (q (w 0xe0450dc49f09d5 0xe044584a1d85a6 0x287e1d283d09163 0x1c224f7c49513dd) (w 0xd3432d4a2185b2 0xd2c45c465b89d2 0x1ece3d9854e9447 0xdcc16a88d508f1)) (q (w 0x289e0f884b4944b 0x1222173c1d505cd 0xe9c4e44a2983aa 0xf5405e89349393) (w 0x24e42264a2b85c6 0xb3426a89609273 0x127413d8552945b 0x28c609b817e945f)))))))) (q (q (q (q (q (q (q (w 0xf32519c50d1001 0xa4251ac2d9074a 0xb641e647f18fe2 0x28e62b38550946f) (w 0xfb251dc5310aa9 0x2f40d44a3d824a 0xb941ea4a3f804a 0x8ac05480ca9483)) (q (w 0x53c1f68107076e 0x178c2cf86090572 0x2a614c861d0c26 0x53c1a283b70b69) (w 0x4dc37540cb82a2 0xf5c1b58402820f 0x9c4392422b8746 0x167e079869a876f))) (q (q (w 0x15922dac72507c2 0xfdc1ba4a43853e 0x41a522c8b705ca 0x9c43f641078272) (w 0x4ac2c147ed87c2 0xa8415c4a47824e 0x8b42b14a4984de 0xae2525c2a10572)) (q (w 0x208a526c29704da 0x79c2ac4a4f870e 0x1baa475c8eb11da 0x1c38d800d0016) (w 0x2946119857091db 0x294e1ff80c107f1 0x295625e834d0665 0x6a476c71b11d9)))) (q (q (q (w 0x295e05181e70606 0x25464bd845912a1 0x1baa52cc1251095 0x5ba52dc0b9115e) (w 0x22ca52ec121087a 0xe143704a5f8746 0x1e41b84a6190f6 0xdba531ca6110f6)) (q (w 0x1f4a532c2e500fa 0x1f4c1d188b30806 0x299c531883694cf 0x298e530887b14ca) (w 0x2996172807d06e5 0x29845328a5f106d 0x21ec3e98a630656 0x299e40583fc94bf))) (q (q (w 0x1554315826311c9 0x1ac40c7865b144a 0x221c1fe89ab0786 0xb4c46788331282) (w 0x1bc443e845b063a 0x297c53386e705c6 0x20dc1d1837305b2 0x298c1958a6114ca)) (q (w 0x63e41a87d310f6 0xe8c0c7836b0799 0xcac5308a65106e 0x1b8443d87d314c6) (w 0xdae45983fc831f 0x19da252c4a51175 0x28fc1ea418f831e 0x10e40c7465b879a))))) (q (q (q (q (w 0x1bc6133888e831f 0x2ec0d647d38532 0xffc1de89e89067 0x8d411148358806) (w 0x21ee2848503106f 0xae2427c84f06e5 0x201614c8267100a 0x142243ec3a10a11)) (q (w 0x221e1d08503046a 0xe8444382230a11 0x50c0a08892910f 0x1bd2447c86d031e) (w 0x75a449c0ff01f6 0x22ce242848b03c2 0x21b445dc2e307a9 0x8540e48580919f))) (q (q (w 0x2934125824d0362 0x12d431b85e30b9a 0xc1c196875103de 0xdd4227819304ce) (w 0x5f445986a10072 0x36407f80f31126 0xb8c1568717119e 0x1bcc3a5886d031e)) (q (w 0xe1434048cf8e56 0x27a61b988e58ea6 0x27a64f4817d07a9 0x1a0425381e70141) (w 0x250437a4a2589d6 0xd3402588eb05a6 0xdc4274809f0142 0x215447287530d02)))) (q (q (q (w 0x1d4a475c2d905ca 0x23ac42a88e5144a 0x1ff40c789e905b2 0x1a8242ac8cf10da) (w 0x33408a48cf8326 0x25941e0811491cb 0x215621a885491d7 0x22ca4f4c0230f99)) (q (w 0x7b42c04a2585be 0x83c2c682910362 0x11fc2c4862b042a 0xba424545898396) (w 0x13044fa84ba8c57 0x298601183d494bf 0xe8c2d380770cfd 0x298421b818f10aa))) (q (q (w 0x29860c7817d07a2 0x122a531c0fb0d31 0x5f40c74a6985c6 0x20c03f800e94d7) (w 0x20e530818f0102 0x215404181410455 0x20e535818f14c2 0x259408a839901ad)) (q (w 0x8ae13182670d32 0x1844115819110b1 0x187c0d781b7110e 0x1624451422b8dd6) (w 0xf5c22782d505d2 0x216443483a1110e 0x162614c886b0022 0x1a7c1ea801f0231)))))) (q (q (q (q (q (w 0x6442c4826304ce 0x1ca4377886b0d76 0x10dc1158a450e76 0x50c09d811d055a) (w 0x63c041885502fe 0xdc417c88348457 0xcac0a1858986ea 0x93422885c690b3)) (q (w 0x221c13381ef0c22 0x194437581cb035e 0x122c18383290c1e 0x21640d481af06ea) (w 0x20144d5861e8b8f 0x72c0bd83fd0326 0xb8c16c83cb0c1e 0x3cc53180d90b8e))) (q (q (w 0x3fc42c81010dd6 0x50c40984028b8f 0x5242e348058656 0x5822e3c0ff100a) (w 0x19fc02d8749084a 0x1bc435d82950536 0xb7c16946f18fa6 0xcbc22d83c30fa7)) (q (w 0x141c1fe88b5079a 0x21a41d088ad110e 0x64c378820d042e 0x169c447886b0d3e) (w 0x3cc07f85c70e7a 0x63c11580d90202 0x8ae041843710aa 0x8ac0a080fb02fd)))) (q (q (q (w 0x20e42a818f0106 0x2172115c2e31165 0x5d40c745c7839a 0xd5421641758106) (w 0x20a378c5710ade 0x204e0c7880582ee 0x21561b888bd06e9 0x1a0242cc64709f5)) (q (w 0x10d4350488f886a 0x22f610b82489147 0x11a423589f30eb9 0x291621a871693e7) (w 0x1d52530c4350ea5 0x15c43ff4a6b886a 0x228a3ffc2950536 0xae4133888f0332))) (q (q (w 0x223e0c780830302 0x228e13484350ead 0x228c124821714d5 0x189423e848d0aa2) (w 0x1ffc44785db0b8a 0x72c1cd83bf077a 0x1ffe1a684e88c4b 0x189416987db06e2)) (q (w 0xf441ea82d505b2 0x1ff452088bb113e 0x29840c782ad148a 0xb04230885c8c4b) (w 0x20c0bb86248ffb 0x22ac37c4625831e 0x1d9237cc3d10732 0x223e235846d09ca))))) (q (q (q (q (w 0x1be40a4831d10a9 0xcac4478854863b 0x29041e883a3063a 0x5d60ba86251026) (w 0x13ac18ec2fb07a9 0x1be6101828c8c4b 0x176c2e285d10492 0x1aec13382990572)) (q (w 0x19fc0cc81970d3e 0x21ac21b82170302 0xf441d08869055a 0x5d4436818f0106) (w 0xb4a0bac18f100a 0x1f6451045c5863a 0x5e40ba4805858e 0xffa041c083031e))) (q (q (w 0x22520bac13b084a 0xe7c533417985ba 0x1254243418f85a6 0x83c14e828c85bb) (w 0x7bc22884b09027 0x21a6228875090ab 0x31e09180c7029d 0x138a091c45109f1)) (q (w 0x1f742aa486b893e 0x21b628285030186 0xd3426048958a46 0x1d433b489f897a) (w 0x16f410548a38cfe 0x22ae03a87ae8b7b 0x288636a811f0d75 0x2916370811f0d89)))) (q (q (q (w 0x1a2a530c4cd0979 0x15da085c10b0146 0x29ae14d889b9136 0x1da400580070c21) (w 0x1c005860294db 0x29be36d800d0db6 0x1f5e28287010fad 0x13ac538c35109b9)) (q (w 0x185c2a64a7389ca 0x8c412982828a9b 0x1164245423183ba 0x185e22c848684a7) (w 0x15b2450c8a10a71 0x228429b49e393c6 0x102c20686ca8a6f 0x1b241f086929143))) (q (q (w 0x1d5c1f086a094eb 0x29e618e84a694ef 0xd8a53dc4c909c9 0xe741694a7d861e) (w 0x1af420c875894ff 0x22943a248a19142 0x1c3c367877a914b 0x2a06231850d0a22)) (q (w 0x1c72541c5230add 0xd5426d4a8588a2 0x2516285894489b7 0x136e2b784db0ae1) (w 0x2a1e1e8890f0209 0x259c1a7880b0859 0x4fc1ff4a898786 0xe32546c32f1517))))))) (q (q (q (q (q (q (w 0x1f4301438d859a 0xc40894a8f80f2 0x15bc54485729523 0x2a4e24a84e49513) (w 0x1ed254ac4d705fd 0xe2433b4a978106 0x112c05488d89533 0x1b64366840d024a)) (q (w 0x1540a240a98322 0x25041fc8a67028b 0x123449c83e10d2a 0x142c37286db09ca) (w 0x255c20e856d077e 0xb4c0c880a90dae 0x1ac433b83870106 0xddc54c8a89054e))) (q (q (w 0x1eea054c4d70db6 0x192427e441d8676 0x2a6604189109273 0x13aa54dc5310aa1) (w 0x277c27c4a9d8942 0x1b4436e82171062 0x115c0ee827b090e 0x142c25089d90ab2)) (q (w 0x234c04185230dc6 0x32417a839683bb 0x112c2248217068a 0x28f40638151029e) (w 0x18242cd8619051e 0x176c2ee85e10ba2 0x1ac414c81250572 0x101440589670dae)))) (q (q (q (w 0x1b4404181930ae2 0x8dc13f82770d2a 0x1b6436986db04c6 0x2a6c2aa849f0a62) (w 0x31e0ee8a6f0a62 0xb4a064c30f07dd 0x1417541dd8712 0x15c213dc3a912da)) (q (w 0x247c4364397854a 0x7bc25845dd88b2 0x247e20586d68c13 0x74c111800914bd) (w 0x1ac414a816293bf 0x12644ef84869537 0x13044a881fb14de 0x7d24efc45912f6))) (q (q (w 0x2ec1e84a9f80ae 0x180a551c0c31543 0x15c5518aa585d2 0xba41d28602954f) (w 0x116402b8aa70a12 0xe7c5508aa4954f 0xb7c1698701065e 0x116436d8aa7113e)) (q (w 0x15842078a9a9543 0xf1c3d8865d0abe 0x260428186e70a16 0x10ec02580550736) (w 0x1bf455086d70666 0x227c26182df05a6 0x116436d8aa7097a 0x277a207c2e30daa))))) (q (q (q (q (w 0xe6c4c085030a5a 0x277e22c82cd0e02 0x277c16984cb0dc1 0xb7c207897b0db6) (w 0x277e22c8a5e881f 0x2a6e282821d10d9 0x2a86265849705a5 0x2a8425482c712a1)) (q (w 0x141438085270a56 0x25ec4598a6f043a 0x1b6c001805703e6 0x1e9c22c848b03c2) (w 0x27d64fa8951881e 0x2a964a881bf03e9 0xefc29e84950dc1 0x2a9e20787a7154a))) (q (q (w 0x30c32cc6590c05 0x2aa455385049553 0x122c552855b12a2 0x22ca553c40f08b2) (w 0x122c32c80050442 0x1b8405484e88cb3 0x19642848aa70dce 0x25444fa8aa514de)) (q (w 0x1e9c22c848b03c2 0x14b44be4659881e 0x1b845308aa114de 0x1e9c24581e10db6) (w 0x116432c84bd081e 0x14b602a814a881f 0xdc232cc25f07a9 0xa9c2ba49518652)))) (q (q (q (w 0xf8434a457592ce 0x1404061822492fb 0xe442844501846a 0xf3417d891893eb) (w 0x2ec12e883694c3 0x1c041cd83d10a06 0x2a8620786e2906f 0x1562552c4a114e5)) (q (w 0x1542553c3cd05f6 0x19da554c46f08d6 0x33c08d4aab8316 0x17b403485828237) (w 0x14d629a82d2955b 0x2abe07480ef0dd5 0x2a3a498c46b1261 0x3c45574a8f80fe))) (q (q (w 0x24ee294893a81e3 0x19c2499c43d1265 0xe044354671801a 0x10f621e87ce955f) (w 0x19ba3e7c2cb1385 0x69c3fe49c38872 0x24de41c89368ffb 0x28324fcc2d113f1)) (q (w 0x7042ba4a0d88ce 0x2a960dc8aa48aeb 0x1b3a2e3c1a10b8d 0x143c54046cf88c6) (w 0x224001808a9503 0x22e21383c88113 0x1fb21e4c43b11b9 0x14f428247ed8326)))))) (q (q (q (q (q (w 0x10141fe453d8e02 0x2ac6228847a91bb 0x1372559c3290b11 0xd241994ab5858e) (w 0x2ae6236893c956f 0x2aee235846d09c9 0x129a55ec2eb07a9 0x266425444a7956a)) (q (w 0x2a7c25d4487890e 0x227c26f4a9f897a 0x343204ab5897a 0x1db63b680070016) (w 0xf4255fc30f0969 0xc0c01b4ac1877e 0x1961ac80649587 0x27b2562c0f90d29))) (q (q (w 0x6ba29bc4d70a6e 0x11a4003800b001a 0x2b2600681a8958f 0x1e1229dc3bf0a75) (w 0x1292565c7890a1a 0xe8428144a58786 0x2b3e1d0890e959b 0x29ca568c0dd0b05)) (q (w 0xe4446e44a7894e 0x197e32f887091bb 0x25161f689450ac5 0x19bc3d8860d0cba) (w 0x2b5646e84fa95a7 0x103e371840f0dbd 0x22b256bc2170495 0x298a56cc05300ae)))) (q (q (q (w 0x3434c4adb81fe 0x1a8c00386a30016 0x2c003865095bb 0x6aa56fc761001a) (w 0x169a570c00d000e 0x1cf4006800b000e 0x2b9608f86bc95c7 0x26d2573c16f087a)) (q (w 0x47c3614ae9892a 0x1fcc146828f03de 0xb4a575cae70b46 0x4bc5724aed870e) (w 0x22e645c890e95cb 0xf42577c1ef0e3d 0x1c0074af181b2 0x1ac2579c00b001a))) (q (q (w 0x183a57ac125025e 0x1d74005800d000e 0x29b60068a6c95ef 0x2be639281cb0ef1) (w 0x1e4257dc38509d5 0xbe43c84afd85f6 0x6b41958a6095ff 0x1e4428384810176)) (q (w 0xb4c1e186fd159e 0x22d446588ad15fa 0x1c12580c3a107fa 0x20cc1e84705887e) (w 0x11ec28588c89607 0x161c313854b0faa 0xe1427348c98f4a 0x2c16004822289cf))))) (q (q (q (q (w 0x27a3f8c7f107dd 0x10140b04b078402 0x2c2e20885ea9613 0x1612586c27112d5) (w 0x10442f642a18542 0xf744804b0f882a 0x2c2e20a8b0a9203 0xdca588c05b02b5)) (q (w 0x18d42584b1380ce 0x2c5e1948a52962b 0x1ec432e89a111b1 0xae44808585161e) (w 0x176c3d886131492 0xca44894b198f62 0x1e419583709637 0x2c7e0958578963b))) (q (q (w 0x13122a9c4950aa5 0x9fc2aa44c58b5a 0x10e40c586ec8b5b 0x132c18f84be9643) (w 0x132c19184be863f 0x203440d89449647 0x2c960718578928b 0x29c00982f50bcd)) (q (w 0x158c1a2803b0776 0x5bc0b684490896 0x186432e8151029e 0x17542e8859d0b16) (w 0xa7c08f8419051e 0x126453d403b8872 0x15cc17f8966814f 0x98c590414f89ae)))) (q (q (q (w 0xeee17f880a868b 0x28f22e8c52311a5 0xec429045d5881a 0x269e28589a68a43) (w 0x174a593c5230ae1 0x10343da4b29842e 0x2cb614d83449657 0x273a597c37b0925)) (q (w 0xbcc2494b3185aa 0x2c7a179c47b08fe 0x2c7e2bf8493824e 0x111a592c0e11649) (w 0x7bc44d4b3387ba 0x2cd6297886e9137 0x148627c852109f9 0x16142d8864f08a6))) (q (q (w 0x225259bc2650afe 0xcfc2634b3988b2 0x11ea59dc4b50962 0xac445e48a99152) (w 0x2cfe1588248967b 0x6c4229851109f1 0xfdc26046218c42 0x1bc034858087ef)) (q (w 0x2d0e06182229683 0x13a25a2c5290ae1 0x4bc4a24b478992 0x14c2c449458816) (w 0x6c25a4c4c110ee 0x201c4a24b4b9616 0xc3c4994807825e 0xb1430383e2928b))))))))) (q (q (q (q (q (q (q (q (w 0x13ac26c89bc858b 0xe1c0ee43e389d2 0xa321f1c3e303bb 0x2c450544d983de) (w 0x1bb2303c291051a 0x27a4dec08304c6 0x8dc2b74a0b80c2 0xe2444e4b4d8476)) (q (w 0x2d4630382b8969f 0x152c2a783b50a3d 0x153e4b484c68a3f 0x25a624b838909d5) (w 0x161419f863f098d 0x29ea5a9c609096a 0x14c426d4b55892a 0x1ebc00b849289b7))) (q (q (w 0x162c03a820b02de 0x2d5e33687fb0cde 0x10f24f8c9f109d1 0x2d040d84b5980ea) (w 0x2246187889096b7 0x2d76363850d0d95 0x1d5a5afc2690d6d 0x15925b0c78f0816)) (q (w 0x9940d885eb0686 0x2d962c589c296c7 0x158a5b3c04902c5 0x9942bf4b698816) (w 0x2db60ff8a9296d7 0x252201ac3030069 0xe1454e43038816 0x219c1db869a9293)))) (q (q (q (w 0x2dbe03a8170876f 0x16b2570c00b15c1 0x1bc55645ad8a62 0x29741c983ad0676) (w 0xbd42d483ed07de 0x1ed42bb88d91036 0x486090840d0cd2 0x19ea1d6c76914d9)) (q (w 0x297615c868f04d2 0x2772536c2690dd9 0x102c3404aad891a 0x247c3734b718d22) (w 0x1b141518788923f 0x2dce2bc86388547 0x104e20b84130bd9 0xafc39583c90e5d))) (q (q (w 0x1b4453686e4882f 0x2dd610685d294db 0x241c2c582050879 0x2dde097829b0cde) (w 0x2de623384630a91 0x15625b2cb6516b1 0xd0c31e4b7b892a 0xcec1f743438abe)) (q (w 0x102433487b51036 0x2df603081608677 0x572505c3851415 0xa9c5be4b7f80c6) (w 0x2e06068815c96fb 0x33c0884b83883e 0x4fc09e85a6970b 0x2e260f78780970f))))) (q (q (q (q (w 0x2e2e3b1873110b9 0x39a4edc27913b5 0xa6433a40e78b2a 0x13441538a828b2b) (w 0x5bc1448b56971b 0x62c4e1858b0afe 0x1582144c29700ea 0x16c04d422d845a)) (q (w 0x2e3e0c8867496af 0x2cca5c8c44f08fd 0x149c2aa4b3386f6 0x19c1054b9384fe) (w 0x2e5e01f8580972b 0x1d1a5afcb5f0d91 0x1db25ccc71504d2 0x186a5cdc8ed04d2))) (q (q (w 0x2e760058007001a 0x1eea5cfc1910d75 0x2e863a586f30e56 0x1c0c3b187310f75) (w 0x1e0c20587509747 0xaac0fe815c974b 0x10061c8840083fb 0x5ac2c1833b0bd9)) (q (w 0x5a6034806f02d2 0x2ac2495c1ef1255 0x47c0b74ab18396 0x19d60c28674974f) (w 0x1d5a5d4c1d7090d 0x1e043c786c914b2 0x1b9408f884a94b3 0x1df2425c78f0d92)))) (q (q (q (w 0x10f43734bab83de 0x19d633a8676975b 0x1aa25d7c18511e5 0x64c34a4bb18326) (w 0x2d6434a4bb38316 0x1bd25dac69f0d42 0x2ede006800b000e 0x1d1a5cec7651739)) (q (w 0x1d4a5dcc69f07c2 0x1d345db4bbb96b2 0x28ee13b8a3a976f 0x2ef635783e10f1d) (w 0x1d225dfc4190d91 0x1b125e0c6bb0832 0x1e3a5e1c7890832 0x1e742244bbf977e))) (q (q (w 0x19dc0c48672978b 0x5841e280d4978f 0xca452f4bc982b6 0x2f3633888189797) (w 0x1d625e7c4c9153d 0x4bc3ac4bad975a 0x2ebe5d78a7497a3 0x1a025e9c34f0855)) (q (w 0x6ba5eac16d025e 0x1e025ebc0fd0206 0x4fc1fd484b9096 0x1e2446b878497b3) (w 0x2f6e0f7878291af 0x102c5df8a8d0ead 0x27ea5dfc78f080a 0x22943de49fb865a)))))) (q (q (q (q (q (w 0x235c3c34bdd9156 0x2c0038ac891af 0x2f7e09787389593 0x2f860b8816d00ea) (w 0x76229ccac10a71 0x226c3b94ac18052 0x2f9644d878097c7 0x2f9e479879f0d79)) (q (w 0x130245fc451117d 0x224435d4be98356 0xda5f5c6bd0d86 0xde04c809f0602) (w 0x192180c1e71585 0x3cc56d40658402 0x2b0e2358b008403 0x175253ec43b14f9))) (q (q (w 0x10dc48045d5886a 0x210655d88409203 0x18f229bc1bf0a6d 0x1194262463d88ca) (w 0x153e232854e898b 0x168241dcabb1075 0x61401d44398872 0x16860d2885a8077)) (q (w 0x22aa1f1c1c107c5 0x7040a7443f887e 0x201e21a8806829f 0x2cca090c4350241) (w 0x10ec0644437886e 0xc0e21a83028193 0x4820a7c2a7029d 0xb241c64121830a)))) (q (q (q (w 0x7ee0fd8ae0830b 0x21521c6c3bf0ad9 0x49436144358986 0x215644d85d30877) (w 0x12b640d86470959 0x12d2239c4730a91 0x8840a244f589ea 0x216e28483fd07f2)) (q (w 0x215644d88550ea1 0x22ae36081250e9d 0x2d72253c4a71081 0x2b6e2b285610832) (w 0xb4a570c3a107f1 0x2e9c373498f931e 0x1bf449b4b018d96 0x1d5a42dc3a110b6))) (q (q (w 0x2b9436b4b33881a 0x6ac55a4b5d95ea 0x2e9e07e8814956b 0x1b3a0efc1df03b1) (w 0x1edc1a084110a32 0x9c448887bd0f66 0x1cc43c487750d52 0xa6c5864bed8e06)) (q (w 0x2fb25f7c7890d52 0x2fb63ce82ad1766 0x1b825f8cb4b11b1 0x2fc45f9c18b055a) (w 0x1dd45658549091e 0x9bc38187310f12 0x1ec432988d716f2 0x2fd6131826091af))))) (q (q (q (q (w 0x13ec43882131695 0x1e2456587850536 0xe4438187310ec6 0x235c1ee80f907a2) (w 0x1ec4334865d0c8e 0x1fa45b448d797da 0x15144e347e98816 0x2fde09f8a009597)) (q (w 0x186c1768bab065e 0x1d4c4e48bf10c0e 0x292415c84050d8a 0x13bc46c89051212) (w 0x1d943b187310e06 0x16343d885db0536 0x1e241218bf30aee 0xcfc5d14bf991ae))) (q (q (w 0xc0c32e85190aca 0xf741ec88df0f62 0x1e243a9840b0536 0x3e41e883910742) (w 0x235e5f688d717f2 0x1fe616c87f905a5 0x2fb636e87ad0e9d 0xb4a509c0791425)) (q (w 0xe0c1bf89671702 0xdfe02d8079013e 0x446066819b0221 0x2df40af82a50019) (w 0x334017803112ce 0x77e0ef809c96fb 0x2e0605c80f90d31 0xa4411480ad1715)))) (q (q (q (w 0x1c0c3be8bab1256 0x2e2e09785770b1a 0x1e743e2819b06fd 0x284c1bb86550f6a) (w 0x1d0c037868b1716 0x1d4c5dd87ad0fa2 0x1ec430980390eca 0xda21bfc66f0b16)) (q (w 0x12d403a820b08ee 0xcac3be8bab0e86 0x241a23bc307065e 0x1b140b78299040a) (w 0xffc2128a450cab 0xab4370837f08ee 0x162c2fd85bf0c66 0x235c33785770cd2))) (q (q (w 0xe6c1e8437f8eea 0xe0c22e82d308ef 0x2e2c50987a30982 0x36403787430d16) (w 0x1b8447e816f1776 0xe43b28753055a 0x14c0268055023a 0x1b823b2c66f0b16)) (q (w 0x1d940a1813f0caa 0xdfc08e866f0b16 0xc644ac83f086ff 0x1a419d8b8b0956) (w 0x1f4409780d900de 0xab43708bbb0f5a 0x162c05287030ea6 0xff218cc66f0c1a))))))) (q (q (q (q (q (q (w 0x195646c84050746 0x19543ce80f91029 0xf4218cc61b0632 0xc6432ac0b90182) (w 0xc665f9837f0c36 0x36407c8baf0d29 0x1a543cf8a7686ff 0x2b123b2c0d901f2)) (q (w 0x141a46bc0d911fa 0x66c0ad49598736 0x6440c586b09717 0x2eee0c586d4975f) (w 0x1b725f9c42507f9 0x62c3014bf98316 0x293436787b297f7 0x2ff63d885db04e2))) (q (q (w 0x2ffe0cd80310135 0x2e5e0d88013172d 0x241c2c5826f02de 0xa6433788fd1642) (w 0xc6618c87869803 0x2782116c22d0571 0x183450849e18442 0x23f406c8c038cde)) (q (w 0x301e0b4843c980b 0x2af61d482c91579 0x30260d281a709f9 0x2a02502c0571409) (w 0x1ef4204878d0e6e 0x2a0646c89090f66 0x29242a4848f17e1 0x176c33587a50a1a)))) (q (q (q (w 0x153c3044bf18f62 0x1c3c3bd826f08a2 0x18cc3c68a81174a 0x236420489090cd2) (w 0x235c0978694974b 0x1e9408080f911e2 0x302e3db83770cd6 0xf44261838d0751)) (q (w 0x2436f88310c12 0xc1c1b882ea871b 0xe441d483f10592 0x10f403383d107aa) (w 0x302c156838d025e 0x19bc306858b0012 0x236420286690c66 0xc645d287b706ee))) (q (q (w 0x3640808bec981b 0xa544a683a8981f 0x1b74097829107a2 0x1dcc0f78c0f055a) (w 0x10145d28c0d0012 0x25362bb858d11b2 0x1ed23b2c1010ec9 0x30361bb838516e2)) (q (w 0x4a40b746618cc2 0x11f423082070b8e 0x9bc2a3879508f2 0x162c01c838d0572) (w 0x176c33586270cde 0xb5433486330f62 0x864603438d87aa 0x1d6c3bb8bed0dba))))) (q (q (q (q (w 0xe345f186fb0e5a 0xbac3308571052a 0xef415682c9059a 0xf441ea83a9077e) (w 0xf841ec83dd0eca 0x24337858b129a 0x2af41e8438d8632 0xddc5038c0b0a8f)) (q (w 0x1e5622e80090f6e 0xef44428c0d140d 0xf442a383a9077e 0x162c3ca83e10eca) (w 0x117400483190cde 0x2ff434a438d871a 0x303c3d686cd0da6 0x102420380d901f2))) (q (q (w 0x2424348479591b2 0x68c0d2890c929b 0x1e0c49586e6957b 0x237c18687ba97c7) (w 0xc363d885db1492 0x982411c82305a5 0x16c03387d703be 0x1b2c4a68bad041a)) (q (w 0x19bc2c5845b17c6 0x103448485770b1a 0x1f5e3db837711b2 0x20245f6c6251045) (w 0x1e5420283770fae 0x1f5e18c88d90f6e 0x4bc36c86cd0619 0x102c46f8c03057a)))) (q (q (q (w 0x1eb40568168861b 0x1cdc5f186e7175a 0x19bc2c5876f0e1e 0x1b7a0b4c5770b1a) (w 0x102c1868c03025e 0x301e402882297c7 0xddc09786db0daa 0x302e3da8c030792)) (q (w 0x101440487db17d9 0x26a605c3d51816 0xc40cd843d00ce 0x1b7c3ed882300b6) (w 0x1d8436186a70d12 0x17545f181691816 0x1d941e883d50722 0x1f5c1f083d907ba))) (q (q (w 0x162c30682ad106e 0xc641c6845b0cde 0x237c20e87b497c7 0x1ec42ed840b1492) (w 0x1b6436683dd07b2 0x4bc46f82bd055a 0x1d941e88c030722 0xf84205866f0b16)) (q (w 0x2d643a4441d9212 0x162c4a686e71426 0xab43db83770cde 0x1a445098748981b) (w 0x1f6c15686e716b2 0x1d941e883d50736 0x19bc2c58c0d07c2 0xe345f183190ee2)))))) (q (q (q (q (q (w 0x23a43f2441d883a 0x1e942028377110a 0x1dc633588d90f6e 0x12fc23487db1409) (w 0x25d4175832d0976 0x1d941e883d50736 0x19bc3b8858b07c2 0x2f8c18c841d0992)) (q (w 0x1f6c411438d871a 0x2504411441d92ea 0x2a3c474c6db0d2a 0x19c04288f1087a) (w 0x2fb24bac80506e2 0x25d42a383d1073a 0x202451683370f2a 0x11342028377055a))) (q (q (w 0x184c18c8ba50892 0x19bc2c587b10ca6 0x217c2564975871a 0x300c09786e30dbe) (w 0x12b633481690816 0xddc09788e90c05 0x15b2474c7b51806 0xefc3288611086a)) (q (w 0x202451682d3073a 0x19a431988e9080a 0x2f8e4d18624886b 0x1d743078a2d14fd) (w 0x2f8c4748435080a 0xf441c882ad095a 0xf841ec83dd0eca 0xc64337858b12ea)))) (q (q (q (w 0x2d642d34435871a 0xe9449b44ad8c06 0xe94256475d8fee 0x2024411880507a2) (w 0xab441b87950eba 0x1134484840506ee 0x116c1c683190892 0x162c3d88613086a)) (q (w 0x208c388475d8cde 0xe44437830d100a 0x6dc25681b3036a 0xf4441b81490ca2) (w 0xf741568765142a 0x162c3ae83e107b2 0x116c1c683190cde 0x7e429b4149886a))) (q (q (w 0x452186cbcf10f2 0x1abc066894d0336 0x3f45408bfd04c6 0x1fdc3bd870f0e6e) (w 0x242420384091142 0xa6c3f4443591b2 0x4bc37344ad8a1a 0x297c18388df07e2)) (q (w 0x1d941e88391055a 0xc34337858b0c1a 0xc3421a83e108ba 0xc640a4838d08ba) (w 0x6b443c853c886b 0x1d760d781ab036e 0xc640a48435142a 0x1ffc1b64149871a))))) (q (q (q (q (w 0x12b43fb438d8e12 0xdf441144358c22 0xf745a544ad859a 0xa6c5f88a490cbe) (w 0x13a2384c7b10bb6 0x12c426187b706ee 0x1144334863303de 0x1c243ac830d0ea2)) (q (w 0x1174395874b0de6 0x1e563aa874f0632 0x151c2f7835d062d 0xf641ee87650b9e) (w 0x1bd401c879507c2 0x12c419f866f0b16 0x11443348633096a 0x1d64186875103de))) (q (q (w 0x1bcc3a787550e12 0xc6422e872b0e96 0x190c29c856c862f 0x17be07e88d9080a) (w 0x29dc1ea89410839 0x130c18b80fd0bde 0x1d440f784510962 0x18cc3848759061a)) (q (w 0x1d2c39583190cd2 0x11743a7874d0de6 0x10760a483178eaa 0x1b3c5d082ef08f9) (w 0x181c10186f30e56 0xa6c52484110572 0x189c3d885db0e96 0xd042bb858d0cd6)))) (q (q (q (w 0x220a177c8d90f6e 0x2fb22f7c7b10bb6 0x17bc13886a101f2 0x1d643b8845b1302) (w 0x1edc202837705de 0x13bc3a6824311b2 0x2c2c2b142ef8e9e 0x292415c81b10a8a)) (q (w 0x1ec432e85db0536 0x2fb43ac460787ba 0xf541cd87db0c0e 0xbbc1f0876507a2) (w 0x1d2c395866f0b16 0xbbe18c874d0de6 0x2f3a0a4c149083a 0x18423b8c87903f2))) (q (q (w 0x183c0cf85d917e2 0x15ac1dd47958be2 0x2f742ae86e68777 0x23641388b0d0f7a) (w 0x1c222aec7b10bb6 0x1a94355869d0d2e 0x36407c855d0d5e 0x15763d8865316f2)) (q (w 0x1574275846b0b89 0xc941958399055a 0x1edc1bb83190292 0x1dec5248b4a8abb) (w 0x1e543fb45c58df6 0xffc2ae83a30d3b 0x52446c840507fa 0x2b2c14d85628abb)))))))) (q (q (q (q (q (q (q (w 0xf542a087968f2b 0x1abc22880f9139a 0x1e543bd878d0f06 0x100c1ff8391080a) (w 0x189c3d8865d0bb6 0x118438447978cd6 0x219427b81a50582 0x1ccc38386068fd3)) (q (w 0x11842e246078ece 0x181c27b87e90582 0x176c1ee8acb0f2a 0x19ac32487b10cba) (w 0x2f6c44b87828b8b 0x197a3cac77b0f1a 0xe441fe84050536 0xc1c3ca86070b8a))) (q (q (w 0xf8433486330f2e 0x3e419786988c0f 0x2e9c1f083d10806 0x176c565855e8f2b) (w 0x2ffc348455f8cba 0x1ed41bb855f0d5e 0x130c202843305a6 0xffc43b804908da)) (q (w 0xf8452f84c10976 0x18422afc7b11312 0x17c40cf85d90e12 0x157a384c60f0fee) (w 0x1e541cc8709065e 0x11742ae8ba70c0e 0x1a9a2aec3190292 0x157e35286ab117e)))) (q (q (q (w 0x2942303c83f03b1 0x9840618225046a 0x9c42af80f90c0e 0xddc1fe85ef04c6) (w 0x52446c87b7080a 0x19a4319866b0c92 0xc642ae845d061a 0xf44212837e846b)) (q (w 0xf52384c3e107fa 0xb4c07c831d1076 0x157e51688090abe 0x2aec275831d1015) (w 0x10943da837f06ee 0x1c241cc855f080a 0x18cc11a83e1055a 0x19ac334858b0c92))) (q (q (w 0x117418c830d0cde 0xff211ac1490aba 0x15760a482350742 0xdfc22d841f126d) (w 0xe841e887950202 0x236433783e10b16 0x15742028149046a 0xf44080870886ff)) (q (w 0x19bc46c858b0742 0x8d41bf855d080a 0x21bc1b642358292 0x1bd448487f686ff) (w 0xf843b283d08abb 0x1d545f887588abf 0x2e945bc872b0e9e 0x151a384c7b10ca6))))) (q (q (q (q (w 0x1d9416482cd0cc2 0xf842af80c10752 0x2af4337858b0e12 0x198611a811d0632) (w 0x1b0a21ac4350de9 0x241c0f78bdb120a 0x47409f87099052 0x1a7409e87088f2b)) (q (w 0x241a3cac11d0f2a 0xe442e28bdb1052 0xf8408e88d707a2 0x9822e2c143027e) (w 0x6a43fb8603165a 0x17141568b81035a 0x19843ca83e1174e 0x172c11a45c5846a))) (q (q (w 0x982330c5c508ba 0xddc54082630c0e 0xc6405c80bf0f6e 0xc5c11a8661086a) (w 0x304156814a862f 0xc5c1f08b8107a2 0x2c0218bc2350cc2 0x2b6c39b86e71682)) (q (w 0xae411381b1098a 0xd045bc88290ba6 0x176c329865d0b16 0x1ec433788d90f6e) (w 0x50409e84ab157a 0x172c08e869d014a 0x6ac1fb434188ba 0xf845c08ba707a2)))) (q (q (q (w 0x171418b85cb0682 0x2fd218bc45d046a 0x6a42f788f111ae 0x47445782ad035a) (w 0x235a1a0c7b10ca6 0xb4c08e86251352 0xab41a088e30732 0xddc5d38809145a)) (q (w 0x8d446c87b7080a 0xd0618c8317083a 0x20243ed862505a5 0xf541f98399145a) (w 0xf8415688d707a2 0xc6411a811d0682 0xc5c1868317083a 0x142218bc31908ba))) (q (q (w 0x98205fc0bf0182 0x77c04d8165021e 0x235c14a820d0336 0xa44486894d0d5e) (w 0x1014203813917fa 0x1343bd873717b6 0x1c242c68377008e 0xcec2ae890911b2)) (q (w 0x47455e85770f6e 0xab43eb814a821f 0x8d4177810f1302 0x1a22087c45b062e) (w 0x302c5da82fd1316 0x20243ed88af1046 0x52c023804d02d2 0x101420582ad028e)))))) (q (q (q (q (q (w 0xe441cd8c0307aa 0x15dc2d4855f0eca 0xbbc11a811d0632 0xf741ec83e1062e) (w 0xc5c11a80bf021e 0x10141fc410f88b6 0x2bf457f84ec82cb 0xfe442d880b0ace)) (q (w 0x20e40d68055027e 0xe8443e8acd055a 0x116c08780bf0632 0x141a05fc235062e) (w 0x10cc1e883c304ba 0x132426583a107f2 0x154029813f097e 0x2fc18c82350eba))) (q (q (w 0x8d432a8149062e 0x43e0c98672817f 0x1b9c42f829b0605 0x5260c586d70dc6) (w 0x1b540b4c38509d1 0x7bc26184b5061e 0x1b5c41886df0c12 0xc340c586690c66)) (q (w 0xab45558bf90292 0x52622e80bf0632 0x284a0efc40b1421 0x170444d4235870a) (w 0x2e4425d425d8536 0xc4418381cd05ae 0x1b541c8843707d6 0x97436f823507a2)))) (q (q (q (w 0x4c428c85170986 0xa6c0ef83030aca 0x184c277891f0dce 0x19ac31387b10cba) (w 0x1b6436b86691036 0xe1460341df8d9a 0xd8c285847284bb 0x101422184450ada)) (q (w 0x22441e484b50986 0xf4436a8391061e 0x194c36f81ef04ba 0x17e433486330f62) (w 0x97636d86d70cda 0xbbe411831d0fc9 0x97417787d915d9 0x62c36d81df0116))) (q (q (w 0xc641218bfb01f2 0x2fe45d78aab1766 0x312188c0bf055a 0x88407580cd074a) (w 0xab45d98baf0622 0x12fa075c149017e 0x77c045825d0992 0x14b402980f90316)) (q (w 0x2ecc18c824317f6 0x2fc5fc8baf1556 0x52407582ad0caa 0x5260c8861e81d7) (w 0x276c3ed8a7909d5 0x62c36d80f907aa 0xc645fd805b1706 0x2ecc5d78aab0302))))) (q (q (q (q (w 0x2e9c05f80eb055a 0x4f45fd41df81d6 0x2ebc0ef825d827e 0x2fe05f80eb055a) (w 0x10aa075c451157d 0x62c36d41df8dfa 0x2e2418388968623 0xc341c283710f02)) (q (w 0x1e3c033868f0e8e 0x18cc5bb87d116b2 0x1d5c33786690b16 0xab4372818b0632) (w 0x2fc3c5845d0ef2 0xd061c28b1c862f 0x2f9410582130b8d 0x16fc3b587351712))) (q (q (w 0x2efc2eb43638aee 0xd8c186832f0f1e 0x1d4144816f024e 0x197434783410e8e) (w 0xc6433787b10b16 0x62c3b587350e16 0x190401c82ad0dca 0x2fc3c5845d0ef2)) (q (w 0x8344fa4289862e 0x1e04183892b07e2 0xe1411a837108b6 0x2d64033868f0e8e) (w 0x18342c6812f0fa2 0xc6433785770b16 0xa2415686e50316 0xd8e05f86410eae)))) (q (q (q (w 0x232a1f9c3410d1d 0xfcc3a38b6f01b2 0xd8c0c5866f0b16 0xab437283190512) (w 0x2052144c0bf0c82 0x2e9c144431981b2 0xa261448a15062e 0x290218bc0fd1195)) (q (w 0x14a44ac43638206 0xfde028837287e7 0x107611083a50a11 0x246221ac32507f1) (w 0xf0408944378732 0x11ce2ca82b88887 0x138a28bc98d08f9 0xbaa271c46b08da))) (q (q (w 0x6bc534452d85f6 0x1441718a2b0cb6 0x10d4471455d86e6 0x165632c8488886b) (w 0x1716471832f07f1 0xc1441f801d03ad 0x230a00ec4970912 0x72c3ea44a5894a)) (q (w 0xb341cf88e28baf 0x187e040817e8c0f 0x189639085d70ee9 0x2ad232ac0fb143d) (w 0x265a32dc1af036a 0x1f4c3c846618286 0x1a7617289b08ce7 0x2462384caa515d1))))))) (q (q (q (q (q (q (w 0xbe41e647358736 0x246422c887a8ecb 0x46411c80d68f2b 0xd4425d40d78226) (w 0x1f4e04187b08f2f 0x29b23ebc34b0661 0x841ea47e98106 0xf2436f40238046)) (q (w 0xfb2402c6d70daa 0xf22404c083025e 0x182c40448318722 0x29dc54c483f8f3e) (w 0x8c175485b8d42 0x220e0c28bd290bf 0x1b5a44bc12f1809 0x62c36f48bf8316))) (q (q (w 0x241604187aa91d3 0x20c1878af50fe1 0x25360c386928fe3 0x23624acc1930d4d) (w 0x251437049758106 0x2dd456949458ea6 0x7bc3f8498b8106 0x265e14d898a8fe3)) (q (w 0x19fa4d4c4691571 0x1dc0da49f5832e 0xd5426e88b9160e 0x19fc4ff84dd89d2) (w 0x10bc4fa873d0caa 0x10aa4fac083080a 0x27d44ffc2c70592 0x195439e84dc93eb)))) (q (q (q (w 0x25941de842b069e 0x60433f81930d3e 0x10aa4fac9ff13ea 0x5dc1e883bd0d6a) (w 0x284621781971106 0x1a2426186311121 0x220c340829b09d2 0x8cc5884631880a)) (q (w 0x141c0d7817b0446 0xf141e186fd07a2 0xd3c21588b9077a 0x27fc2178abb09ba) (w 0x18c41e2c2ad0caa 0xf4226eca1113ea 0x19543ca46319062 0x1ad61a786b48f2b))) (q (q (w 0x1e541de88318856 0x13744ff8795855a 0x1a440cb83c489bb 0x27fc3ca84dd085e) (w 0x1376097898a878b 0x1bf622d86fd1061 0x1b3436a8b190dc9 0x20c14d86d90da6)) (q (w 0x20c60418b770f2b 0x2334418488391de 0xf14441834f0856 0x20344d048318dfa) (w 0x20c33488d91642 0x20c0e585bc9107 0x1d5c30a86fc8b7b 0xa6c41886d71106))))) (q (q (q (q (w 0x1bf604183c5080a 0x2ecc15780f90c61 0x1bf45dd84050dbe 0x22fc37e818b078a) (w 0x77a318c3c50dfa 0x77e4cd845906aa 0xde41bd8a4b1419 0x1ed42f1880d076a)) (q (w 0x15dc33483031212 0x133453746fd8106 0x20c627584e90942 0x1b543ca853f0df9) (w 0xa6c27784050da6 0xa6c1e2840509ba 0x11e416b885c8f2b 0x111c49e8541089e))) (q (q (w 0x130c2748377069e 0x4cc09885190aca 0xc0c40686190c4e 0x19a4337866b1316) (w 0x1b6414d84050dca 0x20c36e86cd0da6 0x10ac1a788308263 0x246415783bd13a2)) (q (w 0x18c40ef89ff0262 0x13741e287951776 0x24ca098c4050536 0x20344af413386c2) (w 0x1d5c04186691642 0x1b5c45f829b1106 0x4c61e284050262 0x2eb216bc4a1176d)))) (q (q (q (w 0x1ed42d4881b0266 0x1b9c3ac85770cd2 0x128448d41338106 0x10140c58132888f) (w 0x4c41e286e70e92 0x4ce41c898e8263 0xf241c889651761 0x1e1c4b28bee878b)) (q (w 0x1df41e483910dc2 0x265c2f1812f0e86 0x1d4c20280830aee 0x202440244dd8262) (w 0xf5442f817e8a33 0x1b845f780f3032a 0x178c4c5811d025e 0x1e1c14d80830aee))) (q (q (w 0x101421789ff03be 0x4c43a984dd0262 0x1df41e286fc885f 0x1dc32843c589de) (w 0xf1614d83c489bb 0x105c1e289450dbd 0x19a4097881b0e86 0x14fc0988405132e)) (q (w 0x77c1e2c083085e 0x230c27f894e83bf 0xfac2158307059e 0x101448c8391077a) (w 0x27fc1e286691036 0x20c098842f03be 0xf1605d825483bf 0x201a044c08900b1)))))) (q (q (q (q (q (w 0x295a217c5a30fe6 0x140a318c34f06ae 0xf3437ec5510902 0x2016011892e8f2b) (w 0x1e2409881df0ea5 0x60c4a641318262 0x201e0fa84be83bf 0x1b0a2ffc5ff0dbd)) (q (w 0x20c604183c9147a 0x19541e8810110f5 0x19a440d883090bb 0x196400e48318106) (w 0x196624b82df0912 0x1b7c1e880d917cd 0x2bd441880c90722 0x19bc2c586691036))) (q (q (w 0xb843e6485f8106 0x1f1c14c86b68f9b 0x83406c83b710aa 0xef41f983d112ca) (w 0x20c15686b5085a 0x19641c4867e90ab 0x1a9a45cc73d12ce 0xf2430c87811206)) (q (w 0x2362461c0830cde 0x240e461808314ee 0x11a40de846b1369 0xe240878902837b) (w 0x259c16f865912ee 0xab41c888b9037a 0x109c21484050266 0x20ea0dec13110aa)))) (q (q (q (w 0x3cc4bb831d05c2 0x2ee4488869e88d7 0x1cf44b3846b1077 0x11ae0418427080a) (w 0x256245cc4051185 0x101442d88b90792 0x5fc26e86889173 0xfb44b3811d05c2)) (q (w 0xf2440d84dd8ec2 0x1d8604184050cd2 0x20c20283c909b9 0x1cc03685a089bb) (w 0x9a40e585bd0492 0x1d443a7871703de 0x173426e874b0eae 0x105c33485771036))) (q (q (w 0x65407983d5055a 0x21741c8846b1172 0x101442a81bd08b6 0x6f604186550262) (w 0x20c33786191789 0x25941c88830882f 0x105e3a98743082e 0x206c06481250d89)) (q (w 0x2562064c0830cd2 0x20c4064839112ca 0x11ae0c886bc8193 0x10143a184170192) (w 0x25dc41d40c9837a 0x101439e896705be 0xf243be44178106 0x109c0998391080a))))) (q (q (q (q (w 0x216a20bc4170852 0x1d344b382df12ee 0x3240de8405082e 0x1d841ea44178262) (w 0x1d0c45c819501e6 0x3240de86550262 0x105c22d885d0722 0x3012064c1bd0ea6)) (q (w 0x20c57a86d51776 0x105e5d7885e837b 0xfca0dec405037a 0x1a04527842d16ea) (w 0x1af436b829915ca 0x3240988083037a 0x1d4c20b8742837b 0x6f60648405037a))) (q (q (w 0x105e32c84e312cd 0xf4443d80bb0a11 0x3642af87a089bb 0x14641c883d109ba) (w 0x23641bb841708b6 0x19bc40d858b0f6a 0x6f406484050cd2 0x13722afc0830262)) (q (w 0x19661c883d101f2 0xe2420b845b0a32 0x10145d9831112ce 0x32455581bd0262) (w 0x157e041855f0f56 0xae414b86cf0a3d 0x46407c87168d9f 0xc4367826304d2)))) (q (q (q (w 0x1a04326874f0336 0xddc1bc85eb082e 0x178c3298a7707b2 0x15dc3d888d90f6a) (w 0x1cac2ad84ef080a 0xbb43ab86f30e96 0x105e041874d12ce 0x4c42af8739117e)) (q (w 0x13722afc1bd0192 0xf4409980f908b6 0x18645e285190722 0x20c334866f1036) (w 0x20c40485fe8c9b 0x10a4202864c8bff 0x17fa326c131084e 0x101409983910f56))) (q (q (w 0x4ce04184270852 0x206c28c86591765 0x4cc22d80830cd2 0x4c4202864d1776) (w 0x1d4c2af81bd0192 0x3b408940c98abe 0x2b42e94133819a 0x20c14c8c0111fa)) (q (w 0xab451241bd95ca 0x11b41aa898105a6 0x14664cd8459135e 0x29b415c827111ad) (w 0x1eb435886e50532 0xfb41c883d101b2 0x19a42bb881b0bc6 0xbfa2afc08315ea)))))))))) (q (q (w 0x260421645ff8992 0x19364cd845906aa 0x206c51e88230d89 0x10b4167834f0cd2) (w 0x101448c8391077a 0xb1c50446598106 0x3cc17787528d9f 0x1af414c87ed0d42)) (q (w 0xb3c20286590eae 0x24641de842d069e 0x4c4064864d0d9e 0x6f436b42cf8106) (w 0x1d2c37987570d7a 0x1014167855f0e56 0x37b 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,80274013634694),(13,62871522074282909435568268),(14,8892371089404626256054),(17,1171591),(26,1049431081818857606),(27,50780788066544879878111366),(29,37782621509036969098993693),(50,130302598029450),(65,95),(68,510092353212071850506194092171),(69,1139544310682984601),(83,1139543212648358057),(84,9335137983717805637662),(90,111838108835827811588194388),(95,9150620989088540336222),(99,9335174030106943537182),(100,9150679563927081926862),(101,25942769225122153660684405521167855158816384720922),(107,64078972100324597892792456),(115,14462490561363849658374),(117,109412029908202684592807978),(120,716156463526002742),(131,6715331001493094449206),(133,72543223855662467493494920),(135,10201727009),(136,55616380669045303061651592),(141,6789217058629136621704),(144,34760307072599182939512861),(145,13651113095330943262770),(152,1135040711592984782),(153,720662262310920328),(162,914317596245057682),(163,119857371906203),(164,702641815480746017),(167,139104395567261),(178,120410617757789),(180,132506990534801),(186,1139531115805270173),(188,1085481323139809415),(194,117112015798416),(199,76473524235186243397812378),(207,80273610948643),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(216,222108060123170),(217,92918531571846),(218,95117554827398),(219,99515601338502),(222,74962366929142209915879456),(226,194621209362531),(232,1324114369164140550),(235,100066833784966),(236,126455112851590),(237,126456052375686),(238,1085492868750647441),(239,85772107784223),(244,8560118005452541993105),(250,11544125578),(251,15704883371),(253,1067478468093370536),(254,623988277693590458920372224148),(256,87421308977176),(269,11289920813158069854226),(273,100067639189650),(274,133052988022930),(277,1040455772629549190),(278,114859759342606276786298912),(280,136351858450599),(282,1085496716705276043),(287,1135043461982617789),(297,1094503917571063974),(298,101716839293074),(302,8080385559347973898273),(313,9150125523854927757336),(317,73148498570860252624437448),(324,1117019163707097182),(336,1842040973782655010),(337,138554572505149),(354,297135835857880420980431011864),(363,75264524651112766155096154),(366,1121528813870399654),(371,1040455772629557383),(377,13283268087715086483494),(383,16175169737),(384,128103306305670),(385,68727262109756),(390,9335169527061703123170),(392,15369224225),(395,133605361115283),(396,14698045463),(397,12175328519691929477130),(398,15638012054),(399,1085496716705767594),(413,423388397919535130),(416,1085487920612253835),(417,63140865388218089759925032312006836290),(418,12415631391),(433,13893034119),(437,120960977617043),(447,8892357580805170086086),(454,8892384605701536342214),(455,131955691233424),(458,1522266157712302098),(459,1139544860908757149),(470,1089970077414260850),(475,136351656902713),(477,9335137994166387826877),(482,12416606359),(484,481935743771099215),(497,1121528812594897041),(505,139104530112690),(507,936862535571259531),(512,990912328102002771),(519,1040418382992457758),(521,15052993575241854238749),(523,42041866005991375122617383824527056928),(526,133605830877331),(535,10589525541744317792287),(536,932353984919879819),(538,8634067138824709456011),(539,1035948325114331336),(540,3394561215127013769238),(541,1053928081825947675),(542,1288079523354763278),(543,43432857034774),(545,7859263322892843270280),(547,136905372393641),(553,194620672491619),(554,194621209395299),(555,16242262243),(557,15705358563),(558,16242229475),(559,114363101438023),(565,119857237147681),(569,1441237652329660448),(571,16309198998),(579,9150666051479267508390),(584,197919140266056),(585,14351864145615215878150),(593,1117024664621465768),(594,623997044361407791260415795400),(595,76171477306278366437277864),(596,1117024664621220008),(598,9335137994165448188104),(610,490950638600355874),(611,200119438647372),(617,1058470171004977307),(620,172630506700850),(621,76473745650166568704188588),(622,133605831098550),(623,1135039063399170220),(624,1121530463809020113),(625,16175112400),(627,1085497268139319441),(633,114852565067372739238002739),(634,109412029908191688335450154),(640,16443400371),(651,1612371136950886438),(652,626471110792954175489398390943),(654,13724918087124272185396),(655,931043344219167655751412285492),(656,921139219441970303187357696050),(662,1049465170840576134),(666,9335156008563756302517),(667,9335169527061702738093),(668,1117027414004105366),(669,1135041812513841332),(670,9298276039463032750258),(675,73148498570856949995421830),(678,36574286111356581564579872),(679,558506282278354978),(681,1121530463808970936),(686,8523332624589384106118),(698,9335151509361906786461),(699,3539038),(700,14351864145614343323654),(701,936862532081139847),(702,14499438098204019736582),(703,213311967100962),(704,14942159955973048975366),(705,15089733908562725388294),(706,224856839192610),(707,3449143),(708,8412701699742960402574),(709,3514655),(710,3547451),(711,3121439),(712,127007553347786),(713,3186967),(714,127558852591799),(715,3186971),(717,3416349),(718,3514653),(719,819742553489719320),(720,3689646082557309173766),(723,927821796849270862),(724,3547423),(725,216060746170402),(726,139104932503705),(727,220458792681506),(728,3187043),(729,3318091),(730,9150404803113427607606),(733,3383599),(734,56628540162062),(735,3547439),(736,4206308038458818846738),(738,8117553796213143863435),(739,31133529501157608485175306),(740,4612208486565724749856),(741,129207784136843),(742,3547447),(743,14315123807345938333762),(744,139104933011625),(745,51681073446938),(746,190221619183645),(747,1396182411850997810),(748,80273610948675),(750,9187577560622870356153),(751,3088705),(753,3547457),(754,3318099),(755,2028448957264014187361744988487686),(756,3318109),(757,14942313105852063088706),(758,15052993570294320398402),(759,76472675203004965367250976),(760,80273610948709),(761,1139539913509396685),(762,2892111),(764,3481935),(765,3514703),(767,139104396075209),(769,711649014735487006),(771,8966171583096624423118),(772,199018853261410),(773,2842911),(774,3514715),(775,1035908187906162790),(776,1089951383434608754),(778,75264524642054433837645856),(779,1094503917638443174),(780,3514721),(781,131951194357894),(783,7637672709877644050571),(784,8195009592078595304595242908794914),(786,11438062316066542919730),(787,3449191),(788,1414193508939915290),(789,127008760971399),(792,8597178146576980443281),(793,3416427),(794,3481963),(797,132506655146185),(798,4021867635813772755010),(800,1116972981198831736),(801,139104060407989),(802,3383667),(803,3416435),(804,3449203),(806,626471110792954175489398390940),(808,1053922586415644778),(810,16308756627),(811,127007486197902),(813,9298240006262598221958),(815,4612231017210527318076),(816,1058466873409265803),(818,562999986569347103),(819,9298244509315087302825),(820,3407966),(821,3440734),(822,3473502),(823,3506270),(824,1026919683100868776),(825,8966158076695788814540),(826,86871888756769),(828,175925618802717),(844,684627416971264024),(846,13892837511),(858,16175046861),(871,121510666248348),(885,819735405792378934),(886,51681073496096),(888,9335151499467107565724),(890,981864992377716826),(891,172626681258013),(892,172627352502311),(894,9187577560622601748679),(896,133605831123122),(898,23879015370781403396653070),(900,76171514199766513923932342),(902,626472924366164552817562976456),(904,1135006073687965820),(922,1094501167584100552),(942,74962367019223544285446278),(946,14094573769),(950,1116991675178483832),(952,1139543212648317117),(968,16309248198),(969,1504246261309063238),(970,1121530463943188690),(971,1058470171273437386),(972,1720391),(973,3383583),(974,136355549216857),(975,1288079523354763286),(977,1058459725644046478),(978,3449209),(979,1094503917638443206),(980,2892063),(982,423388394899628054),(983,423355959239426062),(985,544992735825428536),(986,51683221176352),(987,51682952740896),(988,990912324880752787),(989,30226244885683271100694562),(990,544999332895195192),(991,13960339591),(992,1026937277300465809),(993,8412670174545636294795),(994,131956026343517),(995,423369154989801494),(996,2482463),(997,16107405373),(998,13490135175),(999,1135044011537342665),(1000,157236269932558),(1001,413),(1002,1396182408629731366),(1003,1053963823470985419),(1004,14027399318),(1005,72846267160992591470190726),(1006,101717040849042),(1007,139104596893867),(1008,2629947),(1009,562980743102677023),(1010,1139543212648366288),(1011,1139547611231568050),(1012,9150404802557564420126),(1013,720663361822556296),(1014,544987238132842521),(1015,2892123),(1016,47758325740864593552072764),(1017,3416379),(1018,157783945461786),(1019,1134987379708313724),(1020,76472970792327787375550618),(1021,3481903),(1022,445884951620042758),(1023,132505111470283),(1024,4464634531777025081376),(1025,2629943),(1026,7674566194725924208775),(1027,1062978718233100426),(1029,1139536064883155144),(1030,3416445),(1031,16980418748),(1032,139104933011640),(1033,1414199006162493482),(1034,14698070163),(1035,1139543212446843085),(1036,1139547611231699122),(1037,3416411),(1038,114363102470286),(1039,139104933011688),(1040,2744607),(1041,9335137994165783757000),(1042,7674777888648294695046),(1043,990912328639307915),(1044,16912711741),(1045,126454307012669),(1046,133051376877629),(1047,8633787858466026315806),(1049,98416425255046),(1050,8412701700842472407194),(1051,16309305557),(1052,16309330130),(1054,14295416979),(1055,3394610782210772688918),(1056,1117025214578606248),(1057,1035914786183626779),(1058,16711983288),(1059,129206173802669),(1060,1135039063399211180),(1061,94909975115782900881260664),(1062,120410080493651),(1063,70730204160228680669446282),(1064,136351858475181),(1065,8634062630277010899082),(1067,7674750867052342616200),(1068,1878064824006098994),(1072,166033436753934),(1073,1117021357562339383),(1074,13651153631026661179442),(1075,136349642858551),(1076,8634058074443668545626),(1077,1121528814205796553),(1078,1121530463943147702),(1079,1085492868750647503),(1080,14020088512500852293692),(1081,1612345298024710199),(1082,1058466322848465038),(1083,129207784038539),(1084,1139543212648317098),(1085,1094498968359321746),(1086,133605831172274),(1087,111834973357709642949214290),(1088,139104597278781),(1089,4612231004563861405727),(1090,1139544862318485724),(1091,1094498968963301522),(1092,1666395090623021111),(1093,111830102944390724457275474),(1094,9335079442422691348680),(1095,229),(1096,1630362445917413455),(1097,981872140075745370),(1098,1139547611231699126),(1099,423388948614873119),(1100,139102985756733),(1101,58830180810802),(1102,1085497268072218825),(1103,129207784546474),(1104,138553096110173),(1105,113260302041103),(1106,9298248997517256466510),(1107,1058466323049865370),(1108,13208990287230585815078),(1109,1035947771532460059),(1110,133605361270938),(1111,114363102093451),(1112,132505044336841),(1113,1040455772025569414),(1114,120410617782426),(1115,115462613680263),(1117,15503843478),(1118,1396179110161997862),(1119,119857371365409),(1120,136904701452405),(1122,1914089222441615402),(1123,1135044011537268948),(1124,1042418959786412277014991396902),(1125,16309248150),(1126,1121529914053157077),(1127,119856968712225),(1128,1058466322915647686),(1129,16712106153),(1130,16174940265),(1133,423388948615282714),(1134,120406858768467),(1135,68725584314442),(1136,127007620407462),(1137,8634067138824709456076),(1138,6789122481387425939603),(1139,916185041101089603360561643547),(1140,128653464518689),(1141,7859141725703306944662),(1142,819754099772031030),(1143,136905372786896),(1144,13873037025297109286937),(1145,10551960966121103007766),(1146,68916557171886655438127242),(1147,127007687565462),(1148,900821639964467334),(1149,1139539913509298381),(1150,423355959239458838),(1151,1085494518957400233),(1152,1585333594590093344),(1154,347),(1155,51681073381402),(1156,68725584363552),(1157,14094360755),(1158,51680402292762),(1159,1720455),(1161,114363102478471),(1162,932356186828890247),(1163,1950088878576943126),(1164,126457931743432),(1166,136904701657257),(1167,1135026963468754974),(1168,1121523315976364201),(1169,1121529913046130869),(1170,136905574195431),(1171,1139547611231781084),(1172,1058456975791521948),(1173,1414189112973738015),(1174,14094090311),(1176,1080992019110232231),(1178,15503868111),(1179,9298276039463033012434),(1180,1896078671618916402),(1181,1139544312226996437),(1182,8707921672962785788108),(1183,1121528814205984976),(1184,14295441555),(1185,133606166667471),(1187,127007687368839),(1188,1121528812259319953),(1189,16174940269),(1191,9298240006267967611082),(1192,1058466322915647630),(1193,76171182131347190535807180),(1194,76473450479738995181469900),(1195,76473745632148873740386504),(1196,128653061865505),(1197,16711614581),(1198,14020966784797604806688),(1200,9335169527061367455956),(1201,110025605586145804856950858),(1202,14094164121),(1203,1139536064882999453),(1204,132506654941329),(1205,175925887434777),(1206,133055538430150),(1207,133056410894537),(1208,1666456664482406450),(1209,1094507216374653129),(1210,6174736416),(1211,13288857753),(1212,623996742166823858302160109778),(1213,1094504467595583690),(1214,711652312129151006),(1215,1044962120432017577),(1216,139104530219221),(1217,13289054361),(1218,127558852616358),(1219,127558852591715),(1220,1085496717980950733),(1222,1228871),(1224,37783211930971210739318816),(1225,1085494517883805879),(1226,1094495119531548811),(1228,127008761258150),(1229,73450951463264434129682638),(1230,15503376519),(1231,1139543212648186057),(1233,133055538405577),(1234,679959),(1235,1666466566462398514),(1236,1058471821144867020),(1237,1026942225773822109),(1238,136904768422005),(1239,15503450247),(1240,13288857735),(1241,13490110599),(1242,1044962122311057576),(1243,15503794326),(1244,136904768807138),(1245,1085496717980852429),(1246,12415631392),(1247,15503646855),(1248,76171514204273961842016477),(1249,3506207),(1250,1139539913106604205),(1251,175930249510944),(1252,1094495670428213395),(1253,136905372786914),(1254,522480785271013458),(1255,1612416766616059942),(1256,136905506611381),(1257,1139540462862180509),(1258,136904701305001),(1259,136905372827817),(1260,1139547611097555113),(1261,6752269527285920612497),(1262,16175136849),(1263,1094503917571096714),(1264,1094498968963309715),(1265,139104597278893),(1266,12416606363),(1267,130306826453197),(1268,10268827783),(1269,6383294111765278867592),(1270,1139544862318100653),(1271,1121529914053189863),(1272,8892389114798990295240),(1273,15369625702),(1275,136903493353653),(1276,1139547611030405333),(1277,1058459725174284427),(1278,1103507267192979656),(1280,8412701696994047139994),(1281,133055538389193),(1282,114363102224523),(1283,1058470171206344843),(1285,72845418363038630533013646),(1286,297140974714950986839901093940),(1287,1121530463137849543),(1290,16308953235),(1291,5903674262249740066952),(1292,1058460275534569670),(1293,136905372598473),(1294,9187564041576107335884),(1295,16308682899),(1296,927828395126538267),(1297,1026942225236975816),(1299,1630361895557480459),(1300,1044962120432017543),(1302,9335169527061703000269),(1303,1121530463137489065),(1304,5903674262249538740366),(1305,37783396492985339107278880),(1306,133604555956371),(1307,14094557385),(1308,1139547610829095133),(1309,139104932520117),(1310,12765570287955625000989),(1311,116009685147786),(1312,13892763783),(1313,1711436585126035485),(1314,131951999811611),(1315,15089733908563597942790),(1316,1441220608355901472),(1317,14020966716625668972576),(1318,175925417476121),(1319,139104395829393),(1321,120960977551507),(1322,71032730812578762820239498),(1323,8597119575042276073612),(1324,94909975115782904907792504),(1325,62871780391747587306209334),(1326,11807033199946923212832),(1327,129207784521866),(1328,128108541395150),(1329,5866749245605387747352),(1330,114363102011527),(1331,9335079442422691332250),(1332,127008761307302),(1333,68725785378858),(1335,810742502202261534),(1336,1135037413930442924),(1337,1135039612953886892),(1338,1116978479696125980),(1339,1117012564556595289),(1341,139104396075240),(1342,12322906976431257542726),(1345,1139547611231781052),(1346,8486321992267675230262),(1347,945855987910377618),(1348,9335115476167445512380),(1349,990912328102027403),(1350,1058466873409249419),(1351,932325396946477086),(1352,7416311777694326096017),(1353,136905372827879),(1354,139104395796653),(1355,6174670880),(1357,1121530463943147701),(1358,136905372598441),(1359,129758144512172),(1360,1058472916629209118),(1361,1466515),(1363,136903292166328),(1364,2040037),(1365,10604380193),(1366,16174096465),(1367,1121528814205788361),(1368,13208386729564038815799),(1369,8670996655768945770638),(1371,981899631557959818),(1375,13355924648408021327914),(1376,126457193234599),(1377,133606300934298),(1378,824245603361079320),(1379,124806650757288),(1380,1026919682631073959),(1383,16309248135),(1384,1012654900665982928595003260938),(1386,111833718681875605451677746),(1387,1396179110161997846),(1388,133605361016971),(1390,810742502202212376),(1391,1053941280395296874),(1392,133605428519114),(1393,927840490828922958),(1394,119857236664347),(1395,86446239585475344420036622),(1396,9187564043226314096808),(1397,4746623636263194528103375608995854),(1399,128655074705451),(1400,1720343),(1401,1026919682631073936),(1403,1035926881885814886),(1404,1117019163639873575),(1405,132506722099345),(1407,133605361328329),(1409,115460734533766),(1410,100067639189643),(1412,6936696433977169379421),(1413,14942425704639981224002),(1414,175929981108249),(1415,15053106169082238533698),(1417,114363102445583),(1418,1914089222441812010),(1419,1058466873409659027),(1421,1058466322915647623),(1423,30225580694789333430001670),(1424,4026990623),(1425,1085496717511073962),(1426,117570471175457090184601610),(1427,1139547611231649980),(1428,517965638221094938),(1429,423388398120861725),(1431,1621361843598139471),(1432,1612416773058781222),(1433,1117012562409136157),(1434,76473745672688417816322255),(1435,503638508511097502809358322315360639270946),(1436,9335174031210683621558),(1437,13430860056902564069418),(1438,1396179110497542182),(1439,1396149423280898086),(1440,14942159955973921456143),(1441,116010692018355),(1442,1139544311153205436),(1443,139104396075216),(1444,71032804635591001771688075),(1446,139104060121269),(1447,1085497268072161425),(1448,792376530025791166083141812256),(1449,896306069091077018147522691106),(1450,1139547611097555175),(1451,62870046285209169762017416),(1452,1288079526508888095),(1453,30225580694789333429927951),(1454,119857371906075),(1455,1116992773615460380),(1456,1135043460169924701),(1457,4237311745521495003116912528502995573461671970),(1458,50033080926239),(1459,66497856824778177679360139),(1460,1711436585662898236),(1461,1747451634826797090),(1462,1121528813870096557),(1463,10551960991959693385750),(1464,138553096011869),(1465,13466420430076284846086),(1467,563001636574986271),(1469,136905372786872),(1470,5132014178744612506526785484234889),(1471,66498483964537087903039633),(1473,66196547657538609962229900),(1474,55617266144289887205113992),(1475,8080601732130087682126),(1476,136355146301483),(1477,56825306493165181198278796),(1478,9335174031210683146397),(1479,10470162465),(1481,136905506594969),(1482,166035852705830),(1483,247607957051754753504219119631),(1484,1117005969499996217),(1485,9150404814659709632569),(1486,131953476337832),(1487,113260167282721),(1489,1080910095158149172),(1491,14698340499),(1492,74962256293718160368271494),(1493,16108044331),(1494,86447494243330724112629774),(1495,10604478497),(1496,16107372577),(1497,10604445729),(1499,981883686357368922),(1500,1117005967486820430),(1501,113260301500449),(1502,1135043455740772441),(1504,1135020366264770638),(1505,138554572505181),(1506,106394622792095407073361952),(1507,86871620321313),(1508,465519862336850895076083253388),(1509,1058470171944542346),(1510,626472924476817994559859818664),(1511,1139543212648317100),(1512,1135026961186545691),(1514,86446239531432148891590678),(1515,124806851911818),(1516,8117553796212875042955),(1517,138554169589803),(1519,981897973699174427),(1520,86446239810655325788561430),(1523,86446239585475344420036630),(1524,8670987639219748421766),(1525,109416420733248415315361820),(1529,1139531116342124698),(1531,8412701696994047139979),(1533,711649014735487009),(1540,203417369329699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2397740,get4 s2397740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2397740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a423782230a09 0xb3e15689670386 0x1fac177c1570145 0x2f1434581950062) (w 0x19bc1bb86190bfe 0xb3c04184050f6a 0x4c40de80c90caa 0x1d3444b86da832b)) (q (w 0x20c44b44698106 0x1d4a2afc5ff0dc2 0x259c2af8739082e 0x654098840508d2) (w 0x26ca0cac0c9037a 0xef421641bd8206 0x266c36789190d6a 0x28f436244178992))) (q (q (w 0x11ac041866f0c1a 0x193436789190722 0x3240ca8405082e 0x17fc16944178262) (w 0x11a621384291352 0x259c1888655059d 0x46e018811a859f 0x1e9c0f082310ce2)) (q (w 0x159c2828aab1766 0x146416f848b09a2 0xb2c0c0899b08b2 0x8c602d809e83c3) (w 0x298c0be82f9021e 0xf441e6890f12ca 0x2e540bf42cb8302 0x189407981cb0516)))) (q (q (q (w 0x1e1c3ba8bb10e42 0xb2c1c883ed023a 0x19bc30684050326 0xab42bb85cd0b7e) (w 0x11a416781e10302 0x3240988195082e 0x62c37041e18106 0x105c23481e10597)) (q (w 0x32609880c9032a 0xc43ec82ef0225 0x233c34088bf01e6 0x4c420b82cf0192) (w 0xa02064c1950302 0x1bc41ea823701e6 0x1f7440c83f30902 0x234c2a88811055a))) (q (q (w 0x14120cac6550a46 0x65422d82ad0fba 0x65640885230caa 0x26fc31880890369) (w 0x2261ab819d0502 0x12041ea810d0215 0x22413e87dd1032 0xd5c11b82a90fbe)) (q (w 0xef421686f1069e 0x234c24a8795074a 0x148c2a888110fae 0x4c40648195028e) (w 0x1b543f886de8113 0x6c4518aeb0dae 0xd5c14a827d033a 0x1bc410687dd069e))))) (q (q (q (q (w 0x260428283a5085a 0x1014044845b1232 0x65429188d31022 0x20c09880c90d9e) (w 0x4c40648195175e 0x14141d282548037 0x126c18e845b14c2 0x2aa4408801b12ce)) (q (w 0x4c406485230aa2 0x22629185dc8037 0x1bc451182371251 0x204455485230d9e) (w 0x16c345410b877a 0xa9411c813902b6 0x5dc44a8281035e 0xe944bb810101fe))) (q (q (w 0x51e2af8752821b 0x9f444a8b8d158d 0x4340a38bb304fe 0x259c24f82fb063a) (w 0x6c0448a610216 0x234c5548811080a 0x4c406485230aa2 0x22604186ec8037)) (q (w 0x77c34a818d0d61 0x42e1de89188193 0x19ea086c2670d41 0x24b2098c6870396) (w 0xc3c3be41478722 0x23220bbc08306d2 0x72c390419584d2 0x20c33541df8eea)))) (q (q (q (w 0x9560c586e483c3 0x236a154c18b0da1 0x2b1c5e642cf8106 0x2464085827a85df) (w 0x22943a343578036 0x105e041854c87db 0x5c20b6c08302d9 0x20c22641718106)) (q (w 0x11260418448889b 0x5ca0b7c08302dd 0x20c1f741738106 0xfae04183ea87df) (w 0xfc2225c0830895 0x20c1b243f18106 0xd9e041836686cb 0x1eba1b4c08306d1))) (q (q (w 0x20c47944698106 0x146604187c68917 0x15da2a6c0830f79 0x20c334455f8106) (w 0x15de041866e8acf 0x24322eec0830cd9 0x20c47e46318106 0x185604186148c9b)) (q (w 0x1eda32cc0830fd9 0x20c53546698106 0x19b604189cc8cd7 0x197a337c08315cd) (w 0x20c2e9465f8106 0x1af6041889a8ba7 0xcea36dc0831655 0x20c483433b8106)))))) (q (q (q (q (q (w 0x1bc60418bc48ddb 0x2ca23a6c08316ed 0x20c5f347618106 0x1e860418bd48f2b) (w 0x2f823d5c0830f65 0x20c05f47af8106 0x1ec60418990817f 0x2dba3d6c0830f59)) (q (w 0x20c2f747b38106 0x20e04182888bdf 0x15b2144c49f1471 0x9443ee47b589c2) (w 0x1ede26684e884a3 0xdc419b8009150d 0x2dec11d853a8f7b 0x16c0ae453b924a))) (q (q (w 0x1f5e4d283f08f8f 0xf7e1ed83df0bd9 0xd9a3eec23b0501 0x1e41b947df85aa) (w 0x1fb607e883c8fd7 0x15642aa849f13f9 0x202603a83668fe3 0x14062aa850104c1)) (q (w 0x20c61bc84090895 0x160a41dc11f02dd 0x2cc2f3483d81b6 0xe8c47b40b3875e) (w 0x1614150822c875f 0x135c274422d961e 0x126413c81e88543 0x14bc49241e983a6)))) (q (q (q (w 0x179e2fa844a84f3 0x14022fac4cd1525 0xf442ac82fb1262 0xeb217dc27d07aa) (w 0xa9408884eb03ca 0x5740af808f0122 0x1da40a78967019a 0x4420a7c0cd1522)) (q (w 0x18404782ab046e 0x446066815d02be 0x130c27480950225 0x1e3408884050aca) (w 0x1e143e9865d029e 0x33409b817f056a 0x1aac0c886c70d1a 0x62c37181810326))) (q (q (w 0x1ec03b86108223 0x54c0ee809a829f 0x1e143b4811301a2 0x5fc09c86110056) (w 0x1b1c3468111029e 0x1b8c0c986ab0322 0x1aac07981810316 0x4460c581930dc6)) (q (w 0x2d5a0a7c5a90abd 0x1f4c2ed41e580f2 0x215640685668c23 0x216e02d813902b9) (w 0x18c2254c1bb0951 0x213c1ba485d83de 0x155411b8570909f 0x182c1f8485f8a62))))) (q (q (q (q (w 0x225e5b984c68c17 0x5ba44dc34b0665 0x192452c5fd0b52 0x1961b8809d0096) (w 0x2aa44058289155d 0x1d4426c843a8513 0x22e631c84c68877 0x5fa44bc1f1112d)) (q (w 0x29842a848c3810e 0x272a46bc9251193 0xd9246cc4c908ae 0x135c43548a5914a) (w 0x138629784e091b7 0x299c183811d0e09 0x269427d470587f2 0x23f626b89d291e7))) (q (q (w 0x207c48e89d908ad 0xf8c33f49038942 0x240c13c8ae3120f 0x23ba486c9250a62) (w 0x9e4237890d10de 0x117c2574279924a 0x159c313863308f2 0x20641d6845103c2)) (q (w 0x2b1c3388adf15ee 0x138c26184d70992 0x13a427584a1091a 0x117e0338468875b) (w 0x32606380c90f7a 0x1f4c2ed810f08e5 0x364064817d00ca 0xa244b383bd07a2)))) (q (q (q (w 0x8dc13181bf0ae2 0xb4c298855504ee 0x1324271849f09aa 0x13ac1d685ad0602) (w 0x326405857080cb 0x15543df80651699 0x19613c83ad0a62 0xa2614a8aab0111)) (q (w 0x2aac1d6c377152d 0x21ba239c065070a 0xe044078a8909c2 0x138e11b855489c3) (w 0x222237c46f1669 0x98c14447bd852a 0x11bc2b88555070a 0xa260328473080a))) (q (q (w 0xe1434284e315e5 0x11ce2b5856913ae 0x11cc1538b8f152d 0x11ce2708377070a) (w 0x1ed2270c4c91511 0x11ce239846f88de 0x194239840508dd 0x12ec1a4893c80cb)) (q (w 0x6343de89ec88df 0x9f42ba869f0d76 0x15442aa849f04c6 0x111c51d8ae309ae) (w 0x11cc297890688e7 0x11ce2238a3b15c6 0x21e435a81f90ae5 0x19423944e389ae))))))) (q (q (q (q (q (q (w 0xb5406c83d288e7 0x123413184790a32 0x78431385510aaa 0x13e427e850b0722) (w 0x784324873f042e 0x19413c84730e2a 0x2e7c4ee8a9687a7 0x1cf4202880b093e)) (q (w 0xf4c3a2456980ca 0x2e7c1d643d380ca 0x22522b5c42510d6 0x11441e9447388e6) (w 0x12ac22d84730e8a 0xf4e13c80650e7e 0x221444d84250ad1 0x21e426484bb00ae))) (q (q (w 0x11ce03283d30e82 0xd2c44d856b05a5 0x2b8a2b4c73d080a 0x15a42b981f913b2) (w 0x15c23985310a5e 0x1d0426488790976 0x2e7a239c06507a6 0xa5415c8ac70aea)) (q (w 0x2a0c1318b4d093e 0x2764408881f0a46 0x1d04264847308ba 0x1943e985db07a6) (w 0x1014225427984f2 0x11ce323856687a7 0x159a298c2170a31 0x69c25a456990b2)))) (q (q (q (w 0x17e42ee456b8346 0x1a1646285dc8aeb 0x44a39ec1530131 0x3340ae47b58042) (w 0x15443ee85588f7b 0x216631a85dc8fbb 0x136a44dc40d07dd 0x91417944db837e)) (q (w 0x241e1348088918b 0x1a12486c07f06e5 0x53c0b74685861e 0x246e18783f09223) (w 0xa4242ac8550ac9 0x162c326816f172e 0x24a62b387f30aee 0x226a478c65311e1))) (q (q (w 0xa64376489b824a 0xa6c42a492d824a 0xfe40a283fc90ab 0x24be0c18678828b) (w 0x24c607e81030c35 0x1d4a42cc8590969 0x245c2af4933825e 0x25160f78858922f)) (q (w 0x21060dc84d71081 0x271a4a6c2170c61 0x1f5a401cad71006 0xaba3ebc79f025e) (w 0x27404f83010332 0x16a43eb495f95f6 0x1b8c2b3855f1036 0x12c3aa895f055a))))) (q (q (q (q (w 0xdc418381110682 0x12ca4afc37305ca 0x1d524c5c1ef1296 0x262c3bf8bcb0fae) (w 0x157c40d86330b52 0x44415686e30ace 0xb8c22e8371060e 0x235423e47d786e6)) (q (w 0x1c8c0e581e10c4e 0xb8c3bb82d50fae 0x1f5e3c2895f06e6 0x1aaa46ac1dd13e1) (w 0x20041f086ab92ca 0x25842858295077e 0x14fc08888850ae6 0x1324156872304d2))) (q (q (w 0x196435548018f0a 0x101421383bd105a 0x13a40ee868c8cb3 0x1da426488010cb2) (w 0xc2c20d46598f0a 0x12cc22583ab0d0a 0x130c1bb81dd0e8a 0x123427284eb15f6)) (q (w 0x16bc2f4864b0a3e 0x19e415c82970362 0x18cc3d2868d0c26 0x159c0f087d30bc6) (w 0x19643bf81ef0abe 0x1da438387670ab6 0xab439182690222 0x18444e3441b8f0a)))) (q (q (q (w 0x44420d878d0bd3 0x106e156872304d2 0x21542b083b90a39 0xee63e9865d0536) (w 0x13941c387f114c1 0x130c54984e902d2 0x9942d7864b0772 0x176c34689c704c6)) (q (w 0x1da438387670fa6 0x1e2c15687230222 0x1af21c3c78d0836 0x1b403985a1167e) (w 0x7bc2af85bd0b9a 0x72c3b387330efe 0xccc2ff880a8773 0x1dc402b84e30ae6))) (q (q (w 0x132443c8bcf0976 0x1da422e87770772 0x9e41ae82ad0e46 0xee61c3841b0f16) (w 0xee424a88d909c9 0xe1e20d878b070e 0xee62b981f90979 0x1f5a1c3c3870f09)) (q (w 0x10f220dc785070a 0x106c03384bd829e 0x106e1c386e30222 0x234422e848115f5) (w 0x14761a083851796 0x124c2bf829716a1 0x11a4105816f002e 0x16fc3e985db03de)))))) (q (q (q (q (q (w 0x19662af858d0b52 0x12cc355c4c302d1 0x19640338371060e 0x1dfc0f785670c66) (w 0x90c20d87550a3a 0x1d9c3998385055e 0xe1c37181110e0e 0x90c32c441b8f0a)) (q (w 0xa3c14b857e8a3b 0x2daa32cc16b164a 0x196432685190926 0x19662af858d0b42) (w 0x215220dc41b0d19 0xbfc3c684c3045a 0x1d9c39982ed0bfe 0x19742ed81110e0e))) (q (q (w 0x23d41fe422d8fa6 0x26ac50082cd151a 0x1a34363822d11aa 0x5bc3aa811d023e) (w 0x1d42af85a916b2 0xe1c37181110ed2 0xaba116c7450f0a 0x1ffa28ec0750a3a)) (q (w 0x1dfa346c3ff0692 0x106c3a2822d0a3a 0x44438387670e66 0x2d22088c3870dc6) (w 0x2e43dc422d8652 0x106e3ef83d4870f 0x2a4228ec0df0f59 0x24c08a46c78336)))) (q (q (q (w 0x1d41b44093822e 0x1b8e133824c822f 0x1b0a383c1230ea1 0xefc1d441238246) (w 0x45a399c5550e47 0x2a5a3a2c7b31042 0xcb422b4755923e 0xda32bca690cae)) (q (w 0x5c202ec00300ba 0x20ec37347678f52 0x23341f147698d96 0x9dc29385528eef) (w 0x154e033876684ef 0xdca3b3c27d0ab1 0x3223bfc3750692 0x299a064c2c90a5e))) (q (q (w 0xb4a3c2c2c90732 0xd74032478b837a 0x7ee23681fa80cb 0x140a236cbf3175d) (w 0x108451645038a46 0x1ee60cb885a8f53 0x10d2064c2d10191 0x209c2e24435904e)) (q (w 0x1760dc805c8b8b 0x2a22168c2d10f09 0xb240854785901e 0x1f5e26a85728217) (w 0x1292059c2bf0165 0x68c44b44a59552 0x1ffe1588b628fbf 0xbea05fc53f017d))))) (q (q (q (q (w 0x1ddc53842fb81f2 0x2a0a3bbca9311de 0x1b42400c57106aa 0x1f04532480f84d2) (w 0xfac08e8b089043 0xd24198482d87e2 0x13402888348663 0x225e1e2850690b7)) (q (w 0x1f4237ec5250df9 0x13a2217c29b085e 0x57a237c4cb08de 0x2f7c36a41fd83fa) (w 0x2356097891a8fa3 0x52a46ccb0503e9 0x7fc338414b809a 0x19c640c8b27124e))) (q (q (w 0x23d60c08161175d 0x1e1a407c80f0dc9 0x255248dc72104d2 0x7fc493495f88de) (w 0x9a44e34961964e 0x263e0cd81329317 0x1d0a4c8c40b0e91 0x3124cbc6e100ea)) (q (w 0x14ac1cb40c581da 0x26464c887388a57 0x11fe0f0862708fd 0x7ee25d81fb0981) (w 0x1e324cdc32b17ed 0xa44149829b042e 0x265619789948f1b 0x268622c891d03f5)))) (q (q (q (w 0x1422293c5271535 0xff441980b9035e 0xe84487832f07a2 0x66408949a595c2) (w 0xdec58749a98056 0x1b924d9c449089a 0x2b124e6c69504e2 0xbd406549d38202)) (q (w 0x21bc1fb88b08197 0x1f5c16943f785b2 0x120c28047d792ce 0x3e413e83d507a2) (w 0x275e18783648907 0x276608c82390225 0x1bb24eec2990d75 0x1441ad49ed83de))) (q (q (w 0x27d6097871693e3 0xae24fec5d105dd 0x60c36249ff9236 0x15742c841838dc2) (w 0x32c224455d8f7e 0x176c30982b90896 0xa642d1879b0b36 0x2826456801a8b23)) (q (w 0x16f23e7c4ef0f9d 0xee2508c1ed00da 0xd4447743b989a2 0x27942aa4a139526) (w 0x20d4292839f0a0e 0xe06194838110de 0x1744554823705dd 0x1c022e8cb271022)))))))) (q (q (q (q (q (q (q (w 0x25aa41ac39b1606 0x2d124b5c6ad10ce 0x262423749e5884e 0x28960c8869288df) (w 0x2a1438f4a2b8326 0x17464b085d0945b 0x5fa01ac1e70069 0x582077c07b01de)) (q (w 0x2402d80d5047a 0x28e609783f081ab 0xa22400c5231001 0x842bd4a3d86ba) (w 0x1b743a6874e8af7 0x29ae13a8b8494a3 0x201a1c6c86f0719 0x40c45b4807908e))) (q (q (w 0xcb450284be908f 0x2f405c88a6916f 0xefc190837e94db 0x211642283cd0fe2) (w 0x162538cac107a9 0x22bc190805f140a 0x15141814a0580f2 0x5fa2a2c08912ea)) (q (w 0x21ea53cc13900ee 0x19ca459c8b30796 0x5ec45a88d70a4a 0xe8441c83a11196) (w 0x2b2456382dc82f7 0x29fe3bf82d29073 0x6c540c2e30ab9 0x2a144a1886e950b)))) (q (q (q (w 0x225c2aa49438036 0x2a161cd852507a2 0xdf418f87b703e9 0xc7e164873483eb) (w 0x29e239ac7651231 0x27cc53f4765832e 0x1fbc1f542e385c6 0x17562ea86c28fdf)) (q (w 0xb8e49a839b05c5 0x155a48cca0f0799 0x120426e4897912e 0x2afc37f49f3879a) (w 0x2c7a0d3c1a3034e 0x8b45e54a0f949a 0x101c1bd85ec94ff 0x20c41ef89750cd2))) (q (q (w 0xfc2543c5770c32 0x1834094864d015e 0x179c1b240af8aee 0x100c1fe8307080a) (w 0x184c1e983f88253 0x5bc452879b060e 0x2212094c129023a 0x17fc27043d38776)) (q (w 0x179e20285ee89c3 0xf7a2f7c1910db5 0x8bc3dd45ff907a 0x1eac2a582f507b2) (w 0x176c0f087a50572 0x13845a347a58fa6 0x1eee2ba8a7c89c3 0x193404482870a31))))) (q (q (q (q (w 0x22965b682aa907b 0x1562164c2c907ed 0x130c44843c5878a 0x94e129811087ef) (w 0x22f2544c2b50dd9 0x10242e74a9196d6 0x5f41184a99880e 0x11c41e887350402)) (q (w 0x6040878bb3144a 0x2a2254dc35d0722 0xc1c1f4805903d6 0x1e4e2bb85fb0f26) (w 0x1e4a06ac0d50f71 0x60416a809f06ee 0x16c5d980770272 0xe441e68a25021e))) (q (q (w 0xad41f485d28f27 0x85c2bb85fb06d2 0xc3c4ef86a687d3 0x15dc2fd8369060e) (w 0x5fc03383e90222 0xb541748699026e 0x1a6c3c9820107ae 0x6045d98a25055a)) (q (w 0xfa654d86a50722 0x1a9c1e4844513ad 0x111635186a909c2 0x11123c9c8010221) (w 0x5fc03385770bf6 0x11165d9818114c6 0x111403d820102fd 0x1462222cbb30302)))) (q (q (q (w 0xea4553821710ce 0x259c21382390222 0x5845e4815b0036 0x243b2805b01b2) (w 0xab434d86a3088a 0xd741f281811766 0x15cc26486a88473 0x10141f8830f0d4e)) (q (w 0x4742bb82cf0c1a 0xefc39a42398472 0x15b427282d30932 0x1a9a1f8c2ff09d2) (w 0xfc426184c91122 0xd7435186a9149e 0x28a1f8c5dd0c6a 0x259c0ac89a30066))) (q (q (w 0xf9435183f10036 0xa9c1528add06ba 0x28941f482390302 0x204c2624033821e) (w 0x1a9c26184bf03d6 0x21542c683070612 0x1a5c2af88df0792 0xfa401986af0816)) (q (w 0xce5d982ad0d36 0x27a0acca8505a5 0xb64486423980c6 0x1a62184c7c105a6) (w 0x27c02d82011462 0x1aa21f4c07f14ca 0x4421f4c3e9070a 0xfa434f43f1912a)))))) (q (q (q (q (q (w 0x43c5d98a250066 0x1be445e40338302 0x1ec34c43e9842e 0x8041e8817f0746) (w 0x1abc10b866a888b 0x164212811103d6 0x1a5e5468995065e 0x264354830114e5)) (q (w 0x35234fc00300ba 0x1a5c34f842505a2 0x4ec222807700b6 0xab434d80330d42) (w 0x6040878bb3144a 0x108c20f8672888b 0x1a7e43e81108d2f 0xb1c26a878509d1))) (q (q (w 0x142628481108d47 0x1a9e27482ff0f09 0x249a37cc7e70221 0x17342af47858036) (w 0x200650f81108fcf 0x174c167865d09e5 0x1d448844f38fa6 0x1d243a6873890cf)) (q (w 0x27da448c86710fb 0x26ac5ec489584fe 0x82448b49118656 0x1562104c94d042e) (w 0x25f43724927939e 0xe861d0811092fb 0x442112c4ef0449 0x87c088421d843a)))) (q (q (q (w 0x14162828110843f 0x442283c5070221 0x13bc22b445988b2 0x13fe27f811088af) (w 0x4421d4c4ef0751 0x14a408845238a46 0xe6e1cd81108a53 0x4421cfc39f0221)) (q (w 0xe9408843a7874e 0x14962928110874b 0x442110c2210221 0x13bc22e48ad915a) (w 0x231e27788c688bb 0x44249bc9370221 0x13bc4b6497992f2 0x2336466811092db))) (q (q (w 0x4424c0c9810221 0x1e9c088497392e6 0x22e04581108f4f 0x442380c7010221) (w 0x13bc4e0493b9276 0x27064f781109347 0x25ba4bdc97b0221 0x1e44088496f89de)) (q (w 0x273e50a81108f23 0x280a4e8c9d10221 0x28d408849d789de 0x27264e4811093bf) (w 0x442443c8870221 0x63c088486d90da 0x206640c8110831f 0x44229ec53d0221))))) (q (q (q (q (w 0x13bc29b49ef959e 0x27de54181108a6f 0x44241bc8370221 0x2b64088487b90f6) (w 0x285656181109407 0x44250fcaff0221 0x2c9c08848cb9196 0x20464088110944b)) (q (w 0x442491c9230221 0x13bc29c4a359672 0x107620e81108a73 0x4424f0c9e10221) (w 0x13bc18643f387e6 0x1ea627787a8861b 0x151a3aec75d0221 0xc5c088454789de))) (q (q (w 0x6e00d8110862f 0x44226ec4dd0221 0x2b8408846078c0e 0x29ce5c6811094c7) (w 0x442339c6730221 0x19540884195832a 0x129627784a48cab 0x14ea1f6c4ef07d9)) (q (w 0x13bc13d453b89de 0x140e281811084f7 0x44240fc81f0221 0x9dc08846178c2e) (w 0x1dde3bb811084ef 0x195a399c4ef0e65 0x13bc391465789de 0x1bf637e81108e47)))) (q (q (q (w 0x4424b0c9610221 0x27f408842ef85de 0x26964d2811093fb 0x442504ca090221) (w 0x14ac08849a19342 0x149e29381108a57 0x1e32338c6710221 0x265408844ef89de)) (q (w 0xe061c081108f1b 0x442217c42f0221 0x279408849439286 0x5ee0bd8110932b) (w 0x442459c8b30221 0xb8c0884897912e 0x17462e8811085c7 0x44241ac8350221))) (q (q (w 0xc7c088447788ee 0x27964f98110863f 0x4420acc1590221 0x1e1408846978d2e) (w 0x4465c981108f0b 0x9f417d84830ab1 0x27ce14c80888907 0x222333c1b90ccd)) (q (w 0x85c48b4a8384ce 0x2a160298b66922f 0x15cc2b884d50a69 0x114458a41c38386) (w 0x20bc30445358bba 0x15a254dc6dd0dbe 0x163410984d9045e 0x64c019422f8abe))))))) (q (q (q (q (q (q (w 0x2a9613385308067 0x2172553c6a90e42 0x64c34d4aa9842e 0x29e43e686ea956b) (w 0x259c01880f3131e 0x16c0784a798e36 0x1baa55cc17f0136 0x1dc03d81070f7a)) (q (w 0x2aee04c80918122 0x5fc08381531351 0x24455d805b01e2 0x54c07889a88123) (w 0x26c55c805b020e 0x33408940918122 0x1dc03d80f10dd6 0x64435b40918122))) (q (q (w 0x1dc03d86ea9573 0x1baa55ec2a91577 0x44c066815301de 0x2ae402d818101e2) (w 0x1dc04c40ef8552 0x3bc0c082a901e2 0x604077809881e3 0x3c408980cd157a)) (q (w 0x2392077cab90302 0xa0c1548abb01d2 0x3c655c8181037e 0xaa455d80e90229) (w 0x23b40678b8b046e 0x3c655c818101e2 0x2ae407881070551 0x3bc047802f0056)))) (q (q (q (w 0x7fc274872081e3 0x23b413f811482a7 0x3a40668b8b02a6 0x3c41548abb020e) (w 0xbc0158ab90302 0x23e077808f012a 0xaa408380f302fd 0x3bc0158ab90302)) (q (w 0x23e55a867b011e 0x25604785e90e4d 0xa32077c40b152d 0xeec4fb40f19712) (w 0x135c0e0815392c2 0x70454a880a8553 0x2e3c14a8a5c8777 0x90c15081dd11fa))) (q (q (w 0x24ec1dd85730382 0x54c2af85e309ae 0x21aa0a9c4d70382 0x10144058a9706ee) (w 0x13b21ddc4d70382 0x2e3c1dd43898712 0x704405849f0712 0x1d821ddc42509ae)) (q (w 0x47420044ed823a 0xd2410b876109f6 0x784324850b0542 0x15cc14a849f12ae) (w 0x278c0e0815309ae 0xeee26b84e50776 0x17345c4826907d1 0x157c10b858d051a))))) (q (q (q (q (w 0x54c1dd8537052a 0x17a612182ae8803 0xb4c1df84ed14cd 0xa5417f840107a6) (w 0x54c1dd87a90a6e 0x14c20a9c4d70382 0xa9c29b42ff81b2 0xf4e26b86a68777)) (q (w 0x774079818111d5 0x2e3c5d784e91456 0xa0c15384d70382 0xf4c12181b9037e) (w 0x1dc435e843a837f 0x1e1422e82170ec2 0x2e3c0b4855f0b1a 0x2db414a815309ae))) (q (q (w 0xd5a1e9c1bf054e 0x5a454985730d9e 0x54c0df83d3171e 0x127c1c4440189ae) (w 0xe244b388fc8713 0x25921c4c4d70382 0x15bc28585690722 0x27dc0c98445042e)) (q (w 0xf4c1c48aab09ae 0x2ba20dfc1bf0802 0x236c4b343898372 0x2a5a1e9c8fd0382) (w 0xf4c1bb8401880a 0xeec1e9c8fd037e 0xf4e1e988408777 0x7043eb83ad1139)))) (q (q (q (w 0x135c2b98405132a 0xeec0df83d3054e 0xf4e4f986ba8777 0x148221dc2990ec1) (w 0x1614325862f118a 0x2552276c2650b5e 0x1b02271c4e300ca 0x13b221dc8ab0876)) (q (w 0x7ac3a5887910d2 0xa3413481250346 0x156c14c86790c52 0x178c10b845d037e) (w 0x1924313855f0b1a 0x54c1dd843b03c2 0x192e22886c28b5f 0x14dc28584e30245))) (q (q (w 0x13b2091c4d70ade 0x22443c82690c96 0x1afc091829503f2 0x192421d85af0d66) (w 0x117410b81e10c4e 0x54c1dd81bf0ab6 0x2245498b5e8247 0x142c4b883888877)) (q (w 0xe2626b856f0a6e 0x13e428584010ad9 0xddc0f08649089e 0x21e44838b8889c7) (w 0x7e4150828d09c6 0x85c1c4829516da 0x48c0df84d70486 0x784324855f0b1a)))))) (q (q (q (q (q (w 0xa8609287568247 0x9a42a585df0571 0xa8615086c88713 0x258420283ad09d1) (w 0x2ccc21d43ad89ae 0x54c1218a970712 0x139424683bb037e 0x135c42084e906ee)) (q (w 0xf0c35a842c8877 0xeb421d44e38ade 0x210221dc123037e 0x54c26b856d1286) (w 0x48c21d850b0382 0x48e09181bf075a 0xeec2b9815309c5 0x48e26b8123052a))) (q (q (w 0x54e38b84bd0da1 0x259c0dfc0310265 0x2ecc0c08aab0622 0xeb603080a28383) (w 0x2320e0c1c1175d 0x55c02d8a8f0f6a 0x77401880a30142 0x7040c08aab1766)) (q (w 0x109c214818b05a6 0x23a046c311175e 0xea41e84157855a 0xad615a83e88383) (w 0x232a188c1930889 0xeee443869f0176 0x27bc37580b91195 0xe8453183fd00aa)))) (q (q (q (w 0xddc21c86d0884f 0x4743758a5b0286 0x24d422d88a714da 0x10141dd83a1011e) (w 0x232c06c89ef084e 0x1c9c3f287208853 0x130c2d1880d1486 0x1b4435b84bf0916)) (q (w 0x1bac0a1878d1406 0x101404783f50172 0x232c06c89ef084e 0xeec22c873514c2) (w 0xf7a05cc3a10852 0xf6c1a143f58b06 0x184c32e844b0892 0x3ec3a286d08687))) (q (q (w 0x22b4183832f035e 0x27bc1dd808f0172 0x232c06c879105aa 0x16d205cc4290e2a) (w 0x122c368872102f6 0x158c3d886630b52 0x232c06c8405011e 0x26ac35b829f0852)) (q (w 0x116c16f880b0e4e 0x109c38d87910776 0x1b442da897482f7 0x141c44b820d0076) (w 0x1ba438c817b0a16 0x10141d0808f0e26 0x26ac35b84811196 0x116c16f880b0e4e))))) (q (q (q (q (w 0x109c38d87910776 0x9a415c403b8172 0x1c5c086824c8173 0x1c9c37186ae821b) (w 0x2aac03c8bfa82f7 0x109e3f7844a87b7 0xf2c33b83850fd5 0x1b8405e83630c06)) (q (w 0x10ee3e087ea8853 0x223c16487c306fd 0x10ee447843a8917 0xdbe03c87c106dd) (w 0x3e406c8bb308bd 0x182a22fc3750852 0x1a043d084d7825e 0xe44183800f0656))) (q (q (w 0x195c47082e289c7 0x2f1c27142e388e2 0x10a41b180f908be 0x1e7a271c0d9017a) (w 0xb8c04144d789ae 0x1f041cd825f0e66 0x9641b180bd06e6 0x117c19584e300f2)) (q (w 0x2c4c234425f911e 0x1bd41cc87c105c7 0x97c34c818709ae 0x3e422f830709c6) (w 0x2f41c880d906c6 0x5720c3c88f0852 0x1e8212fc04b00aa 0x223c1b7414f829e)))) (q (q (q (w 0x61e1e5818686df 0x112a214c19b0f8d 0x117e3e9861316e2 0xdd41bb8307084d) (w 0x9e01080270af6 0x1fdc43c82ef0945 0xb4c46f8031060a 0x6bc0da81b7060e)) (q (w 0x41437a81ab0366 0x2a043f5836d1432 0x2f41c887c11042 0x223c1cd83cb030e) (w 0xc16245868a85df 0xbbc1e5839b010a 0xcb4007408581ee 0x2f407b808506ea))) (q (q (w 0x53a042c2ef0796 0x9a0a7c6e1178e 0x109e34086910816 0x21bc17780d9029d) (w 0x21408287bf0736 0x21644780bd030e 0x53e36b891f004d 0x1efc1c78885084d)) (q (w 0x61c1c88105178e 0x25b41de80bd0e46 0xdd2177c3cb010a 0x2dc4196844b0aa6) (w 0x109e4128377001e 0xcb41b6837701dd 0x109c36b86e70c06 0x22141c78824884f))))))))) (q (q (q (q (q (q (q (q (w 0xbbc07b8aab084e 0xef405e872301b2 0xbbe1e5808512da 0x20fa1c7c8850c35) (w 0x1bd41c787f70816 0xe4406c80f70c06 0x25b41de80bd0e46 0xfd21c7c3cb010a)) (q (w 0x1abc39b870f0ede 0xf433486650812 0x9c234864d015e 0x1d4c1bb80d90022) (w 0x29941c28391029e 0x841ba830705de 0x2f40c3838f020a 0x12dc2b640278796))) (q (q (w 0x19a20a7c9f914d2 0xdd4013814f0f3a 0x29940108377070a 0x1c8c0c3838f020a) (w 0x2144b683bd017a 0x9e51f82ef0796 0x2f401380f717f5 0xbbc4fd80271766)) (q (w 0x5c437040278796 0x19d4225861d0b52 0x75c0dc8849084a 0xffc25f88e1080a) (w 0x134027885b08ba 0x21d40338329045a 0x13e44788d106ee 0x13c0d581af0981)))) (q (q (q (w 0x2344010837f0f82 0xe841cc88750652 0x61c05e80d9004e 0x5c2013c88f0796) (w 0x19c010860317f6 0xdd4027c0bd01b2 0x2161e585770b16 0xdfc042836f0d15)) (q (w 0x21644783990796 0x1a2c437857b001d 0x2141958399017a 0x13c1b9414f911e) (w 0x53c3e085770b16 0x21419583990796 0x155c372404f911e 0x934246854304c6))) (q (q (w 0x20bc33681cb1562 0x173436f83910e46 0x2160f086270abe 0x122c43787bf0c05) (w 0x1b7437080850736 0x9c1e580bd01b2 0x223c0c386d1009e 0xe6c43786e0810b)) (q (w 0x223c04283cb0aba 0x29a4012822a829f 0x61c042814f08ae 0x8ac0ed4085804e) (w 0x9c22b8187004a 0x60412f8bae829f 0x1e84214879483b7 0x97c0228374845b))))) (q (q (q (q (w 0x8240b942ef82ba 0x60404782ef15ca 0x1342184173845a 0x4142bb858b02e6) (w 0x2f404280d90006 0xf2c4b683bd0782 0x24e2082c187009e 0x183c22881e1042e)) (q (w 0x245437581738ca2 0x2f41c88105066e 0x13c1e5896d059a 0x9c22b814f14d2) (w 0xe6c1824105830e 0xf2c082839b0876 0x61e06c82e2829f 0x82600780f7178d))) (q (q (w 0x8242348067109d 0x13c1e580bd01b2 0x9e0a78085004e 0x1f0404283cb030d) (w 0x223c082839b004e 0x2161e58372809f 0x4141cd80270f82 0x841ed4027911e)) (q (w 0x8602780bd004e 0x58c53a4027855a 0x112c14a8a77081a 0x176c30982b9089a) (w 0xcdc02a804b0fa6 0xdf41e083bd0732 0x13e447837710de 0xdcc4868051001d)))) (q (q (q (w 0x3fc05e804f020b 0x2a5a027c0210796 0x12c11b81631142 0x234c19b828100aa) (w 0xefc1de83990fe2 0xddc437837d0782 0x3fc1e58279020a 0x9c01080bd06ba)) (q (w 0x1a62025c88f009e 0x155442286eb04ce 0x98c1db80ff0796 0x9c01080bd0096) (w 0x21e446f87f68097 0x3fc44981ab035e 0xe440258329065a 0x12e1838021017a))) (q (q (w 0x8407f80bd0c35 0x2f43998810809f 0x98c1db88df02f6 0xe4406c824d021a) (w 0x7842c3872103be 0xc243454105804e 0x41411584570736 0x223c01080ff004e)) (q (w 0x13c195832d0642 0x186a025c04b060e 0x3cc025404f90de 0x7bc2de404b8042) (w 0xf2c0be8374820b 0x245a025c0210096 0x12c04781cb01b2 0x1c04027410d804e)))))) (q (q (q (q (q (w 0x43405e81af1066 0x5f4042404f911e 0x183a027c04f0042 0x6bc013804f0456) (w 0x9e01080ff017a 0xc2451183c104bd 0x1dfc0878a2b0706 0x6041e5837506e6)) (q (w 0x8401380810096 0x8601080f3111e 0x1562013c3a90035 0x108c013404b8942) (w 0x26ec237404f859a 0x2f644782d2810b 0x202a086c88f0fb5 0x223c4bc414f911e))) (q (q (w 0x36447800c82f7 0x1a005c88f0015 0x223c50e4007911e 0x61e44789a282fb) (w 0x1c32104c88f12ad 0x223c4d5422d911e 0xa06447896684bf 0x63a15cc88f0b11)) (q (w 0x223c446418f911e 0xb8e4478a6685a7 0x2802177c88f10dd 0x223c4114305911e) (w 0xcb6447837e8643 0x1fe21b7c88f0959 0x223c339437f911e 0x77644781dc8707)))) (q (q (q (w 0x1f021c7c88f0e09 0x223c3c543cb911e 0x109e44789fc87eb 0x1f5a218c88f0ce1) (w 0x223c4cd443b911e 0xe064478380889b 0x20e2237c88f1565 0x223c1c6448b911e)) (q (w 0x12864478a7e871b 0x1a5a0acc88f02b1 0x223c27044a3911e 0xc264478308895b) (w 0xb22260c88f1221 0x223c5be42c9911e 0x129e33384a689af 0x138616082bd1289))) (q (q (w 0x138e49a80211175 0x13b605c82950959 0x150e15f82c11111 0x28e22a9c575022d) (w 0x150a15fc2bf057a 0xaec2a9447388e6 0x154e3948543857a 0x25cc41b80850179)) (q (w 0x11cc270872f08b2 0xf4406c843888e7 0x1b4c48282be8873 0xaec0e5847e8abb) (w 0x1cc4239872d0582 0x11ce1a680bc8583 0x10e223fc4e10e5d 0x22bc369840506ee))))) (q (q (q (q (w 0x22b45c7811d055a 0xd041958827089a 0x1cc416087130592 0x3643a242c98742) (w 0xaec369818b1196 0xaee1648729057a 0x1c4c15d81011195 0x2e9c2ec41018582)) (q (w 0x404160871313de 0xb0415687128203 0x111c4e88ac68577 0xaf61c084a10f6e) (w 0x1cac15f82ad0da5 0x183416087130202 0xab42ae41018aee 0x1caa160c2c10e26))) (q (q (w 0xafc39787290942 0x159c40d84e10a86 0xaec369810108ba 0x19f41c287308203) (w 0x1cc215fc06712a2 0xc1420f82db065a 0x5bc35c811d07fe 0x270c2c582bf1076)) (q (w 0x40415d86d30316 0x154c160872b0652 0x40623f82bb0da6 0x11640dd821d1369) (w 0x7ec0e982228577 0x74e22c86170576 0x1ae035812d02dd 0x4b608080db15a1)))) (q (q (q (w 0x13a215dc01b0ba1 0x130c34242bf83ba 0x11e40a384fc8583 0xca43cb8b1a828f) (w 0x42c1fe42c992a6 0xe6405e42db8732 0x2f41cc82d2865b 0x10e61d281aa8703)) (q (w 0xf42223c38514c9 0x25d223fc42b077a 0xcb41e844e187c2 0x4bc3fa816c8a87) (w 0x3f607e83ae8aa7 0x146404482290b09 0x4040c98267150e 0x6360c68678875f))) (q (q (w 0x10e22aec9b70179 0x1d4a21cc3d1133a 0x10e22bdc975081a 0x227c267897b064e) (w 0x10e622c89810aba 0x241d2883502f5 0x262c3c3458988b2 0x74a2d7c7890e42)) (q (w 0x2ea2254c2230952 0xd34254853d0376 0x21ec1cd855d058e 0xd364ce858908b2) (w 0xd32254c4770ab9 0x1a2a1a6c4a90996 0x2c0e981e7013a 0x27622c88770a7a))))))) (q (q (q (q (q (q (w 0x1d410587c90cdd 0x90447a8a850e86 0x121c28281c7047e 0x2a8404e81bb043a) (w 0x2824265834d055a 0x25ec1a88a070092 0x6ac029805703e6 0x7ac166899d0b12)) (q (w 0x12622c84a9113e 0x12a419385271341 0x12621c804908b2 0x87c0eb81b911b1) (w 0x10744f285090c2e 0x267402481ab074a 0x232c22c84a9113e 0x1f4c2ed89fe8093))) (q (q (w 0x1cc036857880af 0x10c592406d8202 0x82a039c10110ce 0x8a42bf806d050a) (w 0x246c1268249015a 0x1d8c381872103be 0x1fec0f085870e86 0x186a04ec0570bba)) (q (w 0x65c0bf81371482 0x4c2bc80390f96 0x1dd403f82850b7a 0x93406c80ad0d16) (w 0x8a42bf81df1236 0x15c0f085870c4a 0x1c0c3c387210ec6 0x10c0b741b98202)))) (q (q (q (w 0x1b845928b410416 0x8a42bf81b10372 0x162c312824d015a 0x15dc02b85870ff6) (w 0x1d8c0ef81e10bba 0x246c3c387210e06 0x36445d41b98202 0x15fa0e9c469038f)) (q (w 0x9341248b250452 0x161c0e9820700d2 0x1c0c3b181e100ae 0x4040dc891b0e42) (w 0x74e0cb8a308373 0x75e0808585150d 0x123c23c82f10a91 0x6160c288c683cf))) (q (q (w 0xdec0358b251531 0x15dc33489750b16 0xbc43dd41f38202 0x87608084411532) (w 0x281210fc31d1309 0x8fe00d842d069e 0x267401282e904a5 0x9062ba8808804b)) (q (w 0xa8c0b7858f0ac9 0xbc63c486e10306 0x54452583470989 0x166c151870305e2) (w 0x1b143c485a3101a 0x1b840b7879b0bb6 0xa8e3e5808882a3 0x162c178c2051075))))) (q (q (q (q (w 0x1b1437085770dda 0x474193c1830f96 0x20ea1a3c13d0282 0x1bb42c58213172e) (w 0x1c0c2bb864d0ba6 0x1f2c36286e10ec6 0x2d420c1c1010306 0x105a1a6c5e30b1a)) (q (w 0x9ac20287870f3a 0x1b82135c6a90f0e 0xd0c3c441898312 0x62413586f90fa6) (w 0xbb44ef88530956 0x141c28583c3017a 0x3ec07680bb0d52 0x22d43b180091196))) (q (q (w 0xe9c1a383fd080a 0x66434540bb8202 0xc5c05d87208313 0x60e52281828177) (w 0x17743fd8b5b10c1 0x29140a8426b8202 0x107607683d0882f 0xf42216c4510ef9)) (q (w 0x10e61d180091262 0x1b8435480df154d 0x3340c144418e42 0x29421c8441018a) (w 0xe8c55180bb068e 0xad615b82b48307 0x60e0c180e91029 0x60c21c8319154d)))) (q (q (q (w 0x1fc34540bb8176 0x66403f817e8307 0x17ba15bc68b0333 0x1f14092857b0196) (w 0x1c0c36287cb0546 0xc6608087530ec6 0x135c13189c70f11 0xc64066898f0126)) (q (w 0xad432a40938176 0x7843f985870126 0x6240bf80870ace 0x143e985db0b32) (w 0xadc39080e90012 0x1952043c2ad01d2 0x4dc08e87cb0ec2 0x21e1568721010e))) (q (q (w 0x1b12049c0fb0091 0x60c0c6868b03a6 0x1c843e985db04ce 0x3ec04386a9055a) (w 0x60e52681d681d3 0x1c0c3e985db1762 0x1d4c04386a90ec6 0x21e07487430176)) (q (w 0x258a074c0ed1001 0x8143764189861e 0x6080800083af 0x160a15bc1010b01) (w 0x4042f543198202 0x10e608085ce868f 0x15e2220c1010bd9 0x4042be44878202)))))) (q (q (q (q (q (w 0x12a60808a0c891f 0x171a2a4c101148d 0x40431e455d8202 0x15d60808b0a8acb) (w 0x2c922bcc1011681 0x4042d0457b8202 0x124e08084928afb 0x1ffa209c1010825)) (q (w 0x40409045818202 0xf7e08083de8243 0x24a22c1c1010fbd 0x40432c45898202) (w 0xb1608082c48b1f 0x26ca065c1010195 0x4042c845998202 0x166e0808a0e8b23))) (q (q (w 0x17fa2d0c1010f49 0x4041a145c78202 0xd0e16a87448203 0x1a2a15cc32b0571) (w 0x1ad42a145cf80f2 0x2aac0b880d907fe 0x2042bb858b0cee 0x22c41a08067009a)) (q (w 0x59454b40818656 0xe642608b8f0732 0xd041b8837705de 0x206040832b1162) (w 0x5960a1811d064e 0x1bb2040c0810b9d 0x20415c4341823e 0x28dc260408182ca)))) (q (q (q (w 0xb643ec836c82cb 0xcac0b28021089a 0xe7c37e40818102 0x61c29d83f882cb) (w 0x110c47c81148573 0x262c3c0432b8782 0xeea1cfc7830e3e 0x2c5c5f4444d88b6)) (q (w 0x294c04081af0102 0x150e0c586e68983 0x1fda2e7c3a107f9 0x34405b80bd05c2) (w 0xba61748a288bb3 0xdf426588b703e9 0x177e09f830483eb 0x289a193ca45064d))) (q (q (w 0x11d428f43138626 0x153c32785350962 0xa6c14b82b10b0a 0x131a28fc5dd0c6a) (w 0x11d41d986090ac6 0x9bc28d854b0a9a 0x121c2ae86390872 0x197435e89ed0162)) (q (w 0x2c62ee86350fa6 0x10e1468043051d 0x91e2e982470c99 0x15fa146c1f10b1d) (w 0x85c39043b3890e 0x18a43f080b8898f 0x2c842ce80ca8a37 0x15364e18975152e))))) (q (q (q (q (w 0x70e15282810385 0x2a5a270c5e709c1 0x17ec1bc8365067a 0x5dc3a9433d8aee) (w 0x39e24780e682ef 0x15ec0f983d90871 0xd962bb858b00d6 0x27622c7c1d50c55)) (q (w 0x15fa2f5c0f70056 0x7b427c848708ce 0x15f22f6c1a3042e 0x163414786ed03da) (w 0x110c1e8457d8abe 0xb7c05e40d781ae 0x182e19283048bff 0x7c48784430751))) (q (q (w 0x2e3c09d800507aa 0x60407f89e902fe 0x9445c282228887 0x14f421d868a8447) (w 0x2dc41674251971e 0x9443c982cf8d02 0x9461c880bd09fe 0x5541288571059d)) (q (w 0x243c1c889d90226 0x140c0801f0446 0x11dc00d8b8f023a 0x4ec22183d50f9a) (w 0x29040bf82ad171e 0x5560c080ff13d2 0x144d4873d01ad 0x27a40aa802b02fe)))) (q (q (q (w 0x26206bc18101fe 0x25620aac0a106a6 0xab404780d71552 0x3fc011817f023a) (w 0x35c08742238302 0x2adc11c833284a3 0x297c1288a2b0276 0x8c0bf8a410446)) (q (w 0x3fc001818108ba 0xe2a011c9af01ae 0x243a0aac18102aa 0x7740aa42238736) (w 0x88c05e80630136 0x28ac4d8801f05c2 0x3fc0c0807b1482 0x8e128802301ae))) (q (q (w 0x215a04dc45b126d 0x18405e800705c2 0x604402406180c6 0x8c5d980231556) (w 0x5560118bb281af 0x46408980d100c1 0x3dc555802b0bd6 0x8c0c080d702aa)) (q (w 0x2aaa030c023175e 0xac5d940d78046 0x23a206bc02301ae 0x7741654155897e) (w 0x35c07b811301a2 0x2aac0308baf1766 0xfea011c0230302 0x2fea030c3a3027a)))))))) (q (q (q (q (q (q (q (w 0x2ebc01180611516 0x6040ee80a280c3 0x2ebc0118bfb00b6 0xb2c5558bb30062) (w 0x2ebc030825f083e 0x334363825e81af 0x2ecc03080d701da 0x150a030caab175e)) (q (w 0x2ebc1d1813d08da 0x2f4018809881af 0x14419280d10227 0x2fec212805b03b6) (w 0x8c0c080d70a86 0x1845558baf1766 0xc945c1811281af 0x2ecc0c0805b00a2))) (q (q (w 0x97a089caab175e 0x8cc0fe41bf837e 0xe8c06281bf02be 0x6040898bfb019a) (w 0x2aac5d78bb30046 0x18406b825d0ab6 0x2052030c023175e 0xb544bb40c581f6)) (q (w 0x26640b940d786d2 0x35c183830514be 0xe440d485770bf6 0x5fc1e885a700ce) (w 0x3c22282010332 0xab40c983bb011e 0x6040628023035e 0x214425340d780c2)))) (q (q (q (w 0x117408c868b10ee 0x25dc46382df05fa 0xe640ba8305063a 0x5fc1e8876500a2) (w 0x60407982ad1196 0x1d9406c8aa48227 0x116a0afc445021e 0x1e3420f84230706)) (q (w 0x23c0af85cf0776 0x18406b8113055a 0x5fc03b814881af 0x35c5158b8f01e6) (w 0x1840c080c50046 0x50c09d814881af 0x8c03080c501ae 0x16342e682b480c3))) (q (q (w 0x5242af865501af 0x44e01182ad011e 0x113c2f6839309f9 0x1b0c45e85cb0392) (w 0x19240c882970566 0x25342af81e10b9a 0x47455482170ec2 0x5265d586ec8287)) (q (w 0x5220afc573052a 0xd4425f815f1052 0x27c3ec81dd017a 0x11ac0a18477047e) (w 0x474156808f00c2 0x5fc029804700aa 0x3cc5c7811300ee 0x7da029c1811456))))) (q (q (q (q (w 0x16c079805900ba 0x15609c876500ee 0xe6a02cc033119d 0x17342c683d1056a) (w 0x44e156808f0abe 0x50e07980331125 0x162089c0610226 0x184089876501e6)) (q (w 0x1e8c328411380a6 0x474544830903de 0x6043b2817f03a6 0xc220a4c07f0046) (w 0x5240a183cb140a 0x4e406a414380c2 0x526079831081ab 0xb020afc1370f79))) (q (q (w 0xce4328835b03de 0x6bc0d585a7113e 0x8c0c0815f0dea 0x18c3b2814300c2) (w 0x35e06b855e82e7 0x23c18881730036 0x44c0a18149055a 0x186a0b9c05300c2)) (q (w 0x1620c8c7650046 0xd3c0ee819102be 0x5240c0806302e6 0x16602980610226) (w 0x23c1e880d70749 0x1840e04173855a 0xf2419f84c48323 0x1764205885511be)))) (q (q (q (w 0x17341248431041e 0x98c14181cb0abe 0xe4408c86c70c1e 0x6dc0d982df05fa) (w 0x6444bb83d1017a 0x6bc0cf85a70066 0x8c0c081730dea 0x50c156808f00c2)) (q (w 0x14c08981490eca 0x135c099403380b2 0x10ac1888191026e 0x52402c80330036) (w 0x14c03081810286 0x4e430f40338226 0x13ac01a8a1680b3 0x3c4a0868b05de))) (q (q (w 0x3cc011818100b2 0x4dc4614035821e 0x8c00780230302 0x2592089c10f01e6) (w 0xb7c140847f009e 0x44c004854707aa 0x3cc01180350036 0x17ec0bb4035821e)) (q (w 0x13541ea82d50aee 0x19fc0ff82ab099e 0x5740b0823d00ce 0x43c079817f008a) (w 0x44c09c8061006a 0x13e02981810066 0x19fc2bb85fb0835 0x13c1ad837700ce)))))) (q (q (q (q (q (w 0x4e40bf804500a2 0x44c08780f30302 0xcc0308053006a 0xc74275868a809f) (w 0x34402780bd0fb2 0x4e40bf804502ba 0x43c07981810226 0x1840298033006a)) (q (w 0xb6419580bc808b 0x8c0c0897707a2 0x13a4345404f81e6 0x3c0af835906a6) (w 0xd40228059009e 0x14c019810f01e6 0xce03080230302 0x1d8201ac3bd0179))) (q (q (w 0x247c1f5404596ba 0xc3c2fb881b11aa 0x1ef41d4404f94fa 0x146166834f06a6) (w 0x1fb4068842917f5 0x60402880bd08fe 0x3e45558baf0046 0x90448f40519766)) (q (w 0xe2c29d82550cbe 0x14406083a9059a 0xa6c02788e90092 0x18445f83770ab6) (w 0x8c17582d51776 0xcc5d980f905f2 0x22141c5404f8722 0x1461d48723059a)))) (q (q (q (w 0x14e09980c109ad 0x2a028c0510091 0x206c41682a7054a 0x23a453e830f0bee) (w 0x14c5fd805b00a2 0x276c02785430502 0x2ebc1bb81810722 0x2eec03088bf1556)) (q (w 0xbe401182eb05aa 0xf440198bb301f2 0x13e0198bb301f2 0x13e0278033055d) (w 0xcc5d98983055d 0xe14165404f809e 0x13e02780331556 0xcc01180bf055d))) (q (q (w 0x1102028c03304aa 0x42405140538b0a 0xb2a084c05b00b3 0x794017800b1416) (w 0x2ebc5d9818100f2 0x3a45fd40799556 0x8c00d811100f2 0x9fc006410f9766)) (q (w 0x3344a0811507c6 0x22540be411181da 0x4445fd8079140a 0x275c14084a51292) (w 0x2ecc5558baf0046 0x23a03cc10f0302 0x36407c82630a62 0x4cc29685470ab2))))) (q (q (q (q (w 0xd5c085803112da 0x2ebc011810f00f2 0x1e60c08bb31556 0x98c3998a610ab1) (w 0x36407c808f0a62 0x9ea087c0230a8e 0x3344a083d10d8e 0x2aac5d7810f01da)) (q (w 0x3045bf410f9766 0x3344a083d1017a 0xf6c118411181da 0x275c088811397f6) (w 0x2aac5d78023021e 0x1440c080791766 0x43e0308033009e 0x2aac5d781810225))) (q (q (w 0x4660a5809e8227 0x4220a1c05b0852 0xbf405141098302 0x50c08483d505d6) (w 0x3a45fd811300b6 0x1840118079021e 0x13c5d98aab175e 0x14602880330302)) (q (w 0x340fc83c902a9 0xe44060815b046e 0x4cc1e88115005e 0x22fc06680ed0302) (w 0x138c0198bbb00c2 0x2f403183550696 0x44420280511282 0x33407681810d8e)))) (q (q (q (w 0xcc5d780331556 0x9540c382ca801b 0x150c202829b0cbe 0x138c00d896f0502) (w 0xcc5d7805100c2 0x60408c815c80f3 0x2fec02d8061009e 0x2aac5d78023001a)) (q (w 0x162060c0790066 0x2fec02d804f0302 0x3045558023001a 0x28a02cc033175e) (w 0x27c404f402f805e 0x2f4017800b03fe 0x60402c83d505be 0x2fec02d8051009e))) (q (q (w 0x1e45558023001a 0x2ebc06080d1019e 0x46447a400b8066 0x2fec02d80790016) (w 0x8c0c08baf1556 0x34027803300c2 0xeea005c0331766 0xebc13388930a62)) (q (w 0x60a006c0d90402 0xf52011c7d30bb6 0x1564574802f8a5a 0x1a12027c2631736) (w 0x194414b854f03de 0x2244e387f710f2 0x6bc005861b009e 0x176c2d3819f0356))))))) (q (q (q (q (q (w 0x6d40d981b70fa6 0x4ec37a833b009f 0xc12028c00b023a 0xafc275831d08e6) (w 0x1bd41e8839903ba 0x19c19e804f0c36 0x169c006805102fe 0x6bc37581970016)) (q (w 0x36156819f0be2 0x13e06c86e30401 0x2e6c2ac8b3107a9 0x1a8c184405184c6) (w 0x186c14a87f7106a 0x14404489c7117a 0x176c2e68627009e 0x72c3e9855f03c2))) (q (q (w 0x183c0db81b3036a 0x1bac0d7800d0456 0xf52006c2ad0016 0x1ec0cb89eb003e) (w 0x15fa003c00701fe 0x1d243b785bd00da 0x694044829b050a 0x27200fc215041e)) (q (w 0xa5451280a103ba 0x1c01684710112 0x83400f852b07e6 0x2c45e82490036) (w 0x3fc0bf813b055a 0x1f9c0e5807b032e 0x189c0e58516800f 0xac42be401f83c2)))) (q (q (q (w 0x474008801f08c6 0x3fc0bf8a41000e 0x1e006807b032e 0x292c1bd83b50951) (w 0x24245b484f30a8a 0xcec14d840b01de 0x1f4c2ed8567101a 0xac53c8090803f)) (q (w 0x7c39380230d36 0x1c5c38a86e90e32 0x2904156800b000e 0x3fc0bf813b023a) (w 0x1e006807b032e 0x27b43bd801b1131 0x7c55481ef0d0a 0x26bc39f874f0ee6))) (q (q (w 0x5fc08e813b0016 0x3fc03d8a41032e 0x2894264809c805b 0x6c2be82950ae6) (w 0x297a027c0110016 0x253422e81eb14aa 0x1d3c00f877b009e 0x2674005873f0eb6)) (q (w 0x4ec00382ad005a 0x29040cb817f023a 0xb600680ff00f6 0xab401689af0e39) (w 0x572003c00d000e 0xc7405e806306aa 0x21c0ee82bf09d6 0x65c1e8839d016e))))) (w 0x1e00380fb026e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(3,87421711687818),(5,33),(7,80274013634694),(13,121510666289266),(14,8892371089404626256054),(15,562999986502238234),(16,14161666199),(17,3689758685740992299033),(18,129208119517298),(19,8154442781860782784658),(23,1049465170840174726),(25,1302561),(26,121510196510920),(27,50780788066544879878111366),(29,120408737988662),(33,172627352502283),(34,8043492070648114020407),(36,129208119640178),(37,136905372401833),(41,3689727158896883564578),(42,70729613652724947470131339),(43,1117024661197520928),(46,6383294109016499798155),(50,139104932995279),(53,10551947481160811274251),(54,1751943688038268943),(57,963141228878298764383592112151),(64,14698537099),(65,136354878382214),(66,132506923581645),(68,4026990624),(69,1139527814250438770),(70,1139543211708235809),(71,12214255649),(73,1058472916696588402),(74,138550679371830),(77,76171477274750968814780530),(78,9150666050928169631776),(83,1139543212648358057),(84,9335137983717805637662),(87,409868250168680467),(88,4192704811769860664248437334960091905791180806),(89,2028471242300489109506482273075206),(90,111838108835827811588194388),(92,1441218405239021600),(93,16107921555),(94,14228750536),(95,126456119214201),(98,14698143891),(99,9335174030106943537182),(100,1139547609620979900),(101,386577386038335467288713041531779894452250),(106,544757696257681158551547027595),(107,7717969953),(115,16321753051493542756696070),(117,109412029908202684592807978),(119,68725584298016),(120,11585672299648100302898),(126,1040451924338860179),(128,8356662276777069488713409906343961),(130,58830784749582),(131,6715331001493094449206),(133,126458669998286),(134,8892366588004559020166),(139,1504245711217672223),(141,60755311652693745165607057),(144,4243201546945994940445),(145,139104395567159),(148,66196436616743308373516302),(150,15089589791725851959306),(152,126456052187175),(162,8117553796209922244754),(163,916183833466578105988018880562),(167,139103053766856),(168,5111761479097403665727648868548622),(169,8043600158134588669966),(171,10670751777),(172,136902889504882),(178,9187519000632098349170),(180,132506990534801),(182,1288047087694594070),(183,1288047087694594062),(184,1288047087694561294),(186,1139531115805270173),(188,1085481323139809415),(189,76171477279255118197964914),(190,1121528812595175628),(194,76171514159220371703857267),(195,9298280541963484373107),(196,901329760961706433389148102732),(198,175925618778137),(199,9335038901779036323954),(202,127243907139973097386860582),(204,7637668203529170501777),(211,1630431714076123171),(212,91819019944070),(214,98416089710726),(215,124804368777350),(216,222108060123170),(220,9150666038282174070815),(222,13490380935),(225,1139543210299138205),(226,194621209362531),(227,15503843351),(232,1324114369164140550),(235,4026744847),(236,126455112851590),(238,132505379938449),(239,131956831862823),(240,420),(243,113652235457531251960594505),(244,8892371075658583056529),(249,2028466292051599846406918072688663),(250,132506923425997),(253,1058470170803470504),(254,76170444013849974603464852),(260,9335174027361318961352),(269,11289920813158069854226),(270,117269752556261899925921871),(271,127007083249814),(272,100617327632498),(274,98968060182643),(278,76473745650166570851860680),(279,63229099917365),(282,1085496716705276043),(291,2213866024262623813658),(297,1058472919313989746),(298,136350046027809),(303,121510733349021),(309,32342455257714145959862290),(313,9150125523854927757336),(315,9187564043223428407410),(316,139104932995150),(320,139103053611165),(324,9335174030109292347470),(326,2170465432222902404248807483236358),(336,1117012564825276443),(337,131951864774688),(340,9335174030110097776754),(347,1823976541990764550),(348,76171514199764863850987635),(349,1139547609553813618),(350,75264524660120516977680498),(351,132506990575761),(354,36271464338120168576712728),(356,76171182131347190535807111),(357,16107421729),(360,139102919499930),(361,1139531116342493384),(363,75264524651112766155096154),(365,1035948325114331290),(366,1121528813870399654),(369,1139531116342476954),(371,1040455772629557383),(372,127558852468871),(375,132505379938511),(376,1288053135075696669),(377,13283268087715086483494),(381,1121528264047124633),(383,83020845875255),(384,128103306305670),(385,68727262109756),(390,9335169526511544582259),(393,1630361895557521419),(395,120408805367922),(396,1841990940500246534),(397,12175328519691929477130),(399,126458133069938),(400,1139543211104665800),(403,16107421852),(406,120410684883144),(408,1053962173599563979),(413,50032946708506),(414,43435876941838),(416,32988167659549),(417,7342159966391041777686),(418,12415631391),(419,1824012830304206920),(422,130870426281325365649817632),(427,1035949424961503432),(433,13893034119),(434,164713282785576419195440857789105092943895),(435,1504246261309030414),(437,120960977617043),(439,1139543210769096904),(447,9335038906177552965786),(448,1139531115939840200),(449,1040451924674576498),(451,120960977133715),(452,4464634540573118095392),(454,8892384605701804777670),(455,42041298039091981039655947453574930446),(458,1522266157712302098),(459,1139544860908757149),(461,14295916658),(463,96723363845204846253522976),(464,14698569842),(467,120410684416114),(470,7674624745370176069768),(473,3689583020615439302662),(475,136351656902713),(476,1139539913509404845),(477,124259512270962),(482,136904768381079),(485,116562259992721),(489,927827290380238880),(495,1837523629521862681),(500,11585951457400028856375),(502,9298276019114752237646),(503,1558296054712582170),(504,1139547610090487922),(505,139102516559986),(506,116561924251783),(507,1630433364417405007),(512,14831714336),(519,1040418382992457758),(521,1837523629790265373),(523,623994321178882283414019637262),(526,14094114963),(531,1139547607003398258),(534,1080992561147732067),(535,563012631691255822),(538,1053963273782313099),(539,1035948325114331336),(540,1747451636638908488),(541,9335137985368885264541),(542,1288079523354763278),(543,43432857034774),(544,1837523629186318408),(547,132505043869831),(548,193520221224992),(549,193520221159456),(550,1053968771340222578),(553,194620672491619),(554,194621209395299),(555,15705333875),(556,129208120270962),(557,15705358563),(558,15436898419),(559,1135026962529124384),(564,17594266599438),(567,1058466322848104590),(571,14295416946),(577,136905305284761),(579,1751918947952836614),(581,9187564043223227007144),(583,1769933346462318598),(584,197919140266056),(585,1751918948825391110),(592,129207784661199),(593,1040453024655581298),(598,139104396075196),(606,50029926801422),(608,8670960626971927199878),(610,490950638600355874),(611,131953610088499),(617,1058470171004977307),(620,172630506700850),(621,9335174029561348718773),(622,124258908291186),(623,1135039063399170220),(624,9334597485234214928409),(625,1892559),(627,1085497268139319441),(630,96723400707168341942788128),(631,11585690248621305708570),(633,4612203982968177786906),(634,109412029908191688335450154),(639,134705409843314),(640,9187428909396083916950),(641,1139547610090717298),(642,134155586650226),(643,134154512908402),(644,124258908258418),(652,30790016974870),(653,4464630012783899181082),(654,409857804808216601),(655,62476170238403389815217806831757090850),(656,921139219441970303187357696050),(657,139104933027954),(658,136905641074802),(659,136904365744242),(660,139104664330354),(661,1139531664151781490),(666,517973337956999210),(667,9335169526508390031475),(668,1117027409843110003),(669,9298280541963484291187),(676,1841990941372801030),(678,247615815364689620277586534426),(679,558506282278354978),(681,3357577660484672544790),(686,3800479667736824397834),(687,432),(690,490950639137423432),(691,416),(692,63779392602162),(693,199018785882147),(698,1824026575273435208),(699,428),(700,1823976542863245327),(701,14351814606019314769930),(703,213311967100962),(704,63140865348599776672078855759836143650),(705,37480722280188517554470918),(706,224856839192610),(707,3449143),(708,247606143662984798064836034578),(709,3514655),(710,3547451),(711,127008761110663),(712,86744117320514244758970394),(713,3186967),(714,127558852591799),(715,3186971),(716,123323420671525002253295648),(717,792311849542656470909374898182),(718,3514653),(719,819742553489719320),(720,299612925268085654981057986592),(723,927821796849270862),(724,3547423),(725,216060746170402),(726,139104932503705),(727,11807051250635759861792),(728,3187043),(729,3318091),(730,9150404803113427607606),(733,3383599),(734,56628540162062),(735,3547439),(736,4206308038458818846738),(738,990912328639283339),(739,2028461336663004930983957629059078),(740,4612208486565724749856),(741,129207784136843),(742,3547447),(743,120960977158258),(744,139104932823154),(745,4026941466),(746,12766200827088835666002),(747,1396182411850997810),(750,424),(751,986399382491603083),(753,3547457),(754,3318099),(755,9334597487985141678112),(756,1294391),(759,6107562013),(761,1139539913509396685),(762,1121528814138876077),(764,3481935),(765,3514703),(767,127007821758663),(769,711649014735487006),(771,8634067138824910782578),(772,199018853261410),(773,8080597252170094690443),(774,3514715),(775,1035908187906162790),(776,321),(778,9187564043219535364128),(780,3514721),(781,131951194357894),(784,8195009592078595304595242908794914),(787,3449191),(788,1414193508939915290),(792,3355787290),(793,3416427),(794,3481963),(797,132506655146185),(800,1116972981198831736),(801,139104060407989),(802,3383667),(803,3416435),(804,3449203),(806,17594266632214),(808,1053922586415644778),(813,9298240006262598221958),(815,563016481593065532),(816,1058466873409265803),(820,5906235424),(821,8389017642),(822,63779392733266),(828,175925618802717),(838,1085488471173865626),(846,13892837511),(847,124259512238194),(851,139104396083388),(853,132505043869805),(858,16175046861),(862,7181140018),(877,50033148035101),(885,819735405792378934),(886,4026875930),(888,12987624852550708854816),(891,172626681258013),(899,916146359274931756155043266610),(900,76171514199766513923932342),(904,1135006073687965820),(913,1103501769634365555),(934,68725583904799),(938,9298140884735168348190),(942,74962293205176722878677106),(944,63225945579546),(946,716158662482206859),(947,136904768413849),(948,86447493973113646958772238),(950,1116991675178483832),(952,1139543212648317117),(955,76171514199766513923268722),(966,1058466319492538482),(968,14698463346),(970,10552519480644684996630),(972,1720391),(973,3383583),(977,1058459725644046478),(979,1058473471284658290),(980,9335169526510470668403),(981,66527433523256),(982,50029926801430),(983,10552519508132475691030),(985,1288072926284996630),(988,8117283551094550700171),(999,1135044011469906035),(1000,981897979068268571),(1001,413),(1002,1396182408629731366),(1004,14027399318),(1006,1121523862779265176),(1009,562980743102677023),(1010,1139543212648366288),(1012,9150404802557564420126),(1014,14295687315),(1017,3416379),(1019,1134987379708313724),(1022,445884951620042758),(1025,4612203963174552338454),(1027,1062978718233239690),(1028,1504246261309030431),(1030,3416445),(1031,1116992773749678110),(1033,1414199006162493482),(1035,1139543212446843085),(1036,1139547610090455154),(1038,114363102470286),(1039,139104932921458),(1044,16912711741),(1045,126454307012669),(1047,8633787858466026315806),(1048,1585317101915709472),(1051,15168348274),(1053,1288047087694618638),(1054,252231817850249238),(1056,1139547061341700269),(1057,1035914786183626779),(1059,115462613950599),(1061,94909975115782900881260664),(1062,120410080493651),(1066,8389492828),(1068,58830449360938),(1070,7181058074),(1071,139104932823221),(1072,166033436753934),(1073,1117021357562339383),(1074,13651153631026661179442),(1075,43432857034778),(1078,1121530462801936498),(1080,14020088512500852293692),(1081,1612345298024710199),(1086,9298140911123313197087),(1087,111834973357709642949214290),(1088,139104597278781),(1089,4612231004563861405727),(1090,1139544862318485724),(1093,111830102944390724457275474),(1096,9298140911120226181146),(1101,190221619118109),(1102,1085497268072218825),(1105,113260302041103),(1106,9298280541963484111028),(1108,13208990287230585815078),(1110,120410080493682),(1112,132505044336841),(1113,69823804830804306664931442),(1116,213313578180684),(1118,1396179110161997862),(1119,119857371365409),(1120,136904701452405),(1123,1135044010866016371),(1124,1121530463070601422),(1125,14698070130),(1126,1121528813870293106),(1129,16712106153),(1131,1121530463808798926),(1134,120406858768467),(1137,8634067138824709456076),(1139,916185041101089603360561643547),(1143,136905372786896),(1144,15201202598604197003289),(1145,1666395641519423511),(1147,127007687565462),(1149,1139539913509298381),(1150,1139543211641249949),(1151,1085494518957400233),(1152,1585333594590093344),(1153,1139547611097522345),(1156,68725584363552),(1157,14094360755),(1159,1720455),(1161,114363102478471),(1164,1121530463137849554),(1166,136904701657257),(1167,1135026963468754974),(1168,1121523315976364201),(1169,1121520564311597170),(1170,136905574195431),(1171,13208990254245236752422),(1173,1414189112973738015),(1174,6107250717),(1175,175925618794525),(1176,131953677492362),(1177,131956025319451),(1179,9298276030116244635762),(1182,8707921672962785788108),(1183,1121528814205984976),(1187,127007687368839),(1188,1121528812259319953),(1189,16174940269),(1190,63225609928730),(1191,9298240006267967611082),(1197,16711614581),(1198,14020966784797604806688),(1199,9335137998015014060238),(1202,14094164121),(1204,132506654941329),(1205,11807033183452638183479),(1207,127008224387187),(1210,6174736416),(1214,1116979579207753758),(1215,1044962120432017577),(1216,139103389261938),(1217,13289054361),(1219,127558852591715),(1220,1085496717980950733),(1221,1441220608355917856),(1222,1228871),(1224,1135026966689980494),(1225,1085494517883805879),(1226,1139527816330846322),(1227,131955221053455),(1228,127008761258150),(1231,1139543212648186057),(1234,129207382007922),(1235,1666466566462398514),(1238,136904768422005),(1242,1044962122311057576),(1243,15503794326),(1244,136904768807138),(1246,12415631392),(1247,15503646855),(1248,1121528814138876018),(1250,1139539913106604205),(1251,175930249510944),(1252,990912325082046578),(1253,136905372786914),(1254,1116979579207491614),(1255,12282126450),(1257,100615447625752),(1258,136904701305001),(1259,119860660609139),(1261,6752269527285920612497),(1262,113260167282749),(1264,1017933924591100018),(1267,130306826453197),(1270,7181139994),(1271,14697947250),(1274,981884777949028379),(1275,1139547610761625714),(1276,1139547611030405333),(1281,120407999996018),(1288,56630150881291),(1289,136905372786893),(1290,128107802738802),(1293,136905372598473),(1295,120410550640754),(1296,927828395126538267),(1302,8634112154473641828406),(1303,1121530463137489065),(1305,37783396492985339107278880),(1306,9335174026812368273522),(1309,139104932520117),(1310,1139547611097325726),(1313,1711436585126035485),(1314,131951999811611),(1316,1441220608355901472),(1317,14020966716625668972576),(1318,175925417476121),(1319,139104395829393),(1320,8486484145494968549408),(1323,8597119575042276073612),(1324,94909975115782904907792504),(1326,11807033199946923212832),(1328,128108541395150),(1329,120960977551474),(1332,127008761307302),(1333,55315034689386229911437448),(1335,810742502202261534),(1336,126455112851606),(1337,9335174026808475754610),(1341,139104396075240),(1345,32989040082969),(1350,1058466873409249419),(1352,117277242001913666288795682),(1355,6174670880),(1357,109416420787265219813277726),(1358,136905372598441),(1359,129758144512172),(1360,1058472916629209118),(1364,63229099696154),(1365,10604380193),(1366,16174096465),(1367,1121528814205788361),(1379,124806650757288),(1386,111833718681875605451677746),(1387,1396179110161997846),(1394,119857236664347),(1396,9187564043226314096808),(1399,128655074705451),(1400,1720343),(1404,1117019163639873575),(1405,132506722099345),(1414,175929981108249),(1425,1085496717511073962),(1431,1621361843598139471),(1435,503638508511097502809358322315360639270946),(1437,13430860056902564069418),(1438,1396179110497542182),(1441,116010692018355),(1443,139104396075216),(1447,1085497268072161425),(1449,896306069091077018147522691106),(1450,1139547611097555175),(1455,1116992773615460380),(1456,1135043460169924701),(1458,50033080926239),(1461,1747451634826797090),(1469,136905372786872),(1475,8080601732130087682126),(1476,136355146301483),(1484,1117005969499996217),(1486,131953476337832),(1489,1080910095158149172),(1493,16108044331),(1494,86447494243330724112629774),(1495,10604478497),(1499,981883686357368922),(1500,1117005967486820430),(1502,1135043455740772441),(1504,1135020366264770638),(1505,138554572505181),(1508,465519862336850895076083253388),(1512,1135026961186545691),(1515,124806851911818),(1517,138554169589803),(1525,109416420733248415315361820),(1529,1139531116342124698),(1540,203417369329699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2397740 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc042ac81e30fb9 0x138404a400d8132 0x2c34d87250b6a 0x1d9415680f3076e) (w 0xedc17f402d800e 0x1c3b282ad01e6 0xf0406a402d805a 0x9a027c1970f72)) (q (w 0x13c1de802d0742 0x1d9407980090042 0x2c2004021800e 0x65c02e82aa804f) (w 0xcc402a402d80ee 0xf1c069802d110a 0x9c3dc83fd02c2 0x27c1bb81dd070a))) (q (q (w 0x4e403b81970042 0x1c3b280f300b6 0xc1568197001a 0x1d94079805b00ee) (w 0xa5402b4021800e 0x4e402d800b1792 0x1d9407981970012 0x6ec01b4027855a)) (q (w 0xb40068026805b 0x1d9402d80f30042 0xab4003800300ee 0x20c41b24007832e) (w 0x363e986130f5a 0x1eaa010c0d91195 0x226a013c669155a 0x1e0a016c6db06be)))) (q (q (q (w 0x1014285850d0ae2 0x22f423a8452809f 0xd1c3118409016a 0x1460d885850bca) (w 0x14410888f30495 0x1d7c37f804f0a96 0x159c32387d30ca6 0xf641ee855f0b9a)) (q (w 0x13ac3be404f852a 0x1461bb854b091a 0x135431d803507a1 0x11ec2b787730ae2) (w 0x1f5412684f101b2 0x189c2af85cd08ae 0x1e0c2a0850b03c2 0x138c3b940358a1a))) (q (q (w 0x16841bc87410396 0x1442a0877d006a 0x22414a804f152e 0x1f4c329875f0dfe) (w 0x13e24d814e806b 0x2a0a028c5d1103e 0x179c4ba40558536 0x16e22c895e80b3)) (q (w 0x16e202ec37711dd 0x2ec30d4061856e 0x68c0d0820a80ef 0x1b9c14d87e880f3) (w 0x21e1a6855e80f7 0xfba048ca490afd 0x219a04aca9706c2 0x2665728167175e))))) (q (q (q (q (w 0x1db2051c2710319 0x12b415282a7014e 0x7cc2bd821c814f 0x1ac3b587250f02) (w 0x1d7a05bc5770b16 0x30631c84610312 0x2d92066c3d90881 0xe240e840cf8016)) (q (w 0x16dc248850f052e 0x123c31784410afe 0x34600b8319090e 0xadc18d8019022d) (w 0x82c14586210b66 0x49c068886101a7 0xcf443387af0256 0x1d2c45f87571202))) (q (q (w 0x16fc03a8079019e 0x191c2c585fb0c32 0x59c2b385770abe 0x1e3a06ac35d08e2) (w 0x2bc24340e9885e 0x1c6438f8439061e 0x3ee2bb858b00d6 0x3ec006857b0181)) (q (w 0x25405b84071202 0x1ac0d386191062 0x162c0b780710c9a 0x2c34350406b8aee) (w 0x265404585e3052a 0x135430480bd0c6e 0x113c16f84e50986 0x2edc24c88ff12fe)))) (q (q (q (w 0x16c29588fd0ea2 0x10ea038c35d0036 0x3644ca83d505be 0x9a405c883d052a) (w 0x1c42af85e30e2e 0x33c0b388bf0eae 0x6c2038c09901aa 0x240452480958aea)) (q (w 0xa6c30c85e31106 0x1c43ac85770abe 0x1bcc3a588bf0eae 0x18a2038c167019e) (w 0x266392878f0536 0x221205bc29b0a35 0x1aec0e182810a72 0x364377873b0242))) (q (q (w 0x12f44518b4f0c9a 0x30626481670fa2 0x304067c1c70f59 0x15e40d840c180e2) (w 0x163449582190426 0x1bbc3a0855f097a 0x30406780710e76 0x2534071828c8183)) (q (w 0x1d0438a87ad097a 0x59c39d86ef0fa2 0x33c038887c81ab 0x262c3a440c18182) (w 0x14e207dc7470e2a 0x3fe14085710386 0x4261cd890b07e5 0x36427f88810aa5)))))) (q (q (q (q (q (w 0x2f2087c3d5079a 0x43c16f8481102e 0x18ec52780bc821f 0x6c08481dd021e) (w 0x16c3a0867f03de 0x170a02dc0710182 0xb7c00e41098af2 0x3644ca843b0fb2)) (q (w 0xf4c044883d052a 0x30402d87151732 0xaba00ec4e300e2 0x1d343a4405b82ce) (w 0x76271801d00e2 0x1c400e84e30e71 0x2d943a1401d8316 0x74060c75300e3))) (q (q (w 0x4462bd857e821f 0x3600683dd03e5 0x1d4a087c0cf021d 0x760c5810f003a) (w 0x1d0a006c00d0f59 0x344069410f90ce 0x15dc2fd812b024e 0x157c2df807908d2)) (q (w 0x34e480833d10ce 0x228c33f868f0d06 0x1f4c2b386130c8e 0x12ac1f2847102ce) (w 0x10542254113803a 0xf7c2cc411586f2 0x46608a826d0b0a 0x1662090c26d0361)))) (q (q (q (w 0x186408a81338b8e 0xadc09089c70bc2 0x292a090c0dd025a 0x9cc28a821315aa) (w 0x10fc3c789c70242 0x4ac09386c9014e 0x1d1c433811d023e 0x178c121876b0e16)) (q (w 0x191c3e9865d0abe 0x75c0b7412d8ace 0xefc14a83fd023a 0x53c05e88850ae6) (w 0x16a43d484c9169e 0x1dbc06941378abe 0x34e3e986130e92 0x4e62b084150989))) (q (q (w 0xa6c2868a490cbe 0x16fc2f1807901a6 0x34e3e9865d0abe 0x1bbc3a484930121) (w 0x24603a806f0e76 0x34e2af85e301a6 0x5bc3a4829b03ad 0x4b409b80d310ce)) (q (w 0x157c2b385a90c8e 0x741f284710226 0x191c069412d8956 0x1d1a069c8670ace) (w 0x219c38a413790ce 0xff408e81370a36 0x22142b983bf052a 0x13245a7814f017a))))) (q (q (q (q (w 0x1cc5b5413b8f52 0xa6c21f80890cd6 0x1d1c392878f042e 0x34a0a1c76b0e16) (w 0x4ec0a184ab07ca 0x11c400e812d0226 0xf7420a80b28293 0x172409580e310ca)) (q (w 0x2dc40186451466 0x1d242ed82170536 0x3ec38a8b9907da 0x50c0a4873b0dde) (w 0x7409681130276 0x6c4288866c8167 0x152415b862308a6 0x2a341c8861b0022))) (q (q (w 0x49c5228bf3084a 0x12ac238811d0256 0x2ec3b1870302ce 0x1e1c059801d10ce) (w 0x2de05987430166 0xf9423880d30f0d 0x2dc059801d0956 0xe0a059c0b30e86)) (q (w 0x7422c85f31302 0xe8441b817a816f 0x2cc00e80b708b2 0x219c3a440b389c6) (w 0x44e14d8870816f 0x53a059c18b0165 0x1da2096c4570c76 0x212c32f874900ea)))) (q (q (q (w 0x15dc2af858b0b1a 0x74096882902ce 0x219a096c4050166 0x153209dc167148a) (w 0x1bbc35d8a2113ba 0x4b40b3813b0e76 0x115c31d412d880a 0x260c378413b8166)) (q (w 0x50e3e9861305be 0x50c3e985db0b5d 0x4b4212825f0276 0x4b60c58405003a) (w 0x1ea4471863b0659 0x182c196413b88ae 0x39a0a1c13f07fa 0x4644e34149802e))) (q (q (w 0x5562ed86130297 0x10fc43081210291 0x219c095812700ea 0x1c2c3a387810f1e) (w 0x157c2df82430ed6 0x5c03081d08293 0x2184095812700f2 0x34c4338075087e)) (q (w 0x157c2df824308e2 0x34e00b846880c3 0x864048849304d6 0x292433586ed0afe) (w 0x1d043a481ef0536 0x176c030873b0dde 0x4ec1f281490fa6 0x186059801d025a))))))) (q (q (q (q (q (q (w 0x1c9436482170ded 0x85c14d86bc8293 0x176c1cf87250f1e 0x56e03080b30fa6) (w 0x119c23082c30169 0x49c00080d10c02 0x1e419e80170256 0x1d421f886110ce)) (q (w 0x19243e986131202 0x56c2af85bf03c2 0x11c409d80fb073e 0x176c096801d07ca) (w 0x605980610fa6 0x1d8c3be80d110c1 0x1e419e812b024e 0x1d4433843f1202))) (q (q (w 0x184c2af85bf08e2 0x2cc3c387430fa6 0x10442b240018002 0x60c5800080c3) (w 0x240422083d90b31 0x3f40d440b5822a 0x346173808114d2 0x2172000c4e30001)) (q (w 0xb4c08e830709ea 0x3f61c881ef05c6 0x53c03a8799071d 0x21a096c3a11326) (w 0x4b43c7829b1712 0x43a382430ed6 0x2cc0b38255003a 0x2f5c47b413b8f0e)))) (q (q (q (w 0x34604083a101a2 0xdb4261848109cd 0xc1c31983850c12 0x2e2442c85670d1e) (w 0x56e0598781089e 0x2044f082e70c81 0x5740ad878682bb 0x4ee000801d0276)) (q (w 0x47c14c8247125d 0x63a0adc7d30bb6 0x4ec02d415d949e 0x10d40d789368277) (w 0x128c0afc6071392 0x5861d08947025a 0x9c446580f90d25 0x20a44338089023e))) (q (q (w 0x4ec000801d025a 0x4ee4ee89ec825b 0x59c09687411442 0x2ee4224412d8166) (w 0x173c30980f9080a 0x5845c387d31196 0xe844a380b3025a 0x1642096c001003a)) (q (w 0x29140a2883b080a 0x1c0c3b180bb0d8a 0x1d0c0b0c16700ea 0x6b40d7869e82e7) (w 0xe8421289c9086a 0x741d0894702e6 0x1ecc3a141778166 0x3e4378861d0b52))))) (q (q (q (q (w 0x57c20283d101b2 0x5dc1d0894702e6 0x4b4000801d0166 0x1412096c05b0316) (w 0x34400e415f889e 0x602d8001025a 0x1e400ec4930afd 0x24432640d182de)) (q (w 0x162c3e985db02e2 0xa6c1a640918aee 0x157c3b187891756 0x5ce2ea8750825b) (w 0x5cc09dc8670275 0x36457283d10722 0x15dc306858b0f2a 0xa541a2826082ef))) (q (q (w 0xd5c1cb8571044a 0x140de80290e46 0x3641ea83d10106 0x42bb858b0f5e) (w 0x1c544fa806a800b 0x18cc0bb80050e2e 0x257c2bb85670c1a 0x162ad800108ba)) (q (w 0xc320bbc2990681 0x606000817b88ba 0x240428f81cd0161 0x1b2435f81ef10c2) (w 0x4ac19e80790d86 0x219c03a8843023e 0x194c309800102ce 0x2c62af85bf0fa6)))) (q (q (q (w 0x59c3a08a210275 0x4ee0c080b18162 0x1dac3c0822f0afd 0xc00c80bf090e) (w 0xffc1838335022e 0x219c08e812b024e 0x30242bb85fb087e 0x14d20c1c1e10c92)) (q (w 0x1cfc0f7845110fe 0x78432481830e82 0x4ec21288e30722 0x400287a90302) (w 0x14d414585888277 0x15c42b682950986 0x13dc10c82130a16 0x1094471839109fa))) (q (q (w 0x1ba438f8a2d0162 0x192409d871d0e32 0x143d4818103c2 0x184427640058002) (w 0x1834097806a8163 0x35439c406b8aee 0x1d4403a810481ab 0x354121806b0e9e)) (q (w 0x42b386330486 0xc4c07083b280d7 0x114441e8297039e 0x1afc5af80b90faa) (w 0x52436086c30d66 0x161c3e985db0486 0x85c2af858d03c2 0x11443bc40d582b6)))))) (q (q (q (q (q (w 0xa5404480b910c6 0x13f427d850b0ae2 0x1f4c2ed88e30722 0x1aea082c1e10c92) (w 0x56c082842501aa 0x18cc03587a9042e 0x400281810ace 0x22c41c040058ab6)) (q (w 0x12bc057858280d7 0x1eb425e801310b2 0x171c17b82c4815f 0xb5433483ab08f2) (w 0xdc41ba837705de 0x18cc0578307062a 0xcec03380130c4e 0x1eb422881e10ace))) (q (q (w 0x1de43c0812f097a 0x43b5870b0eae 0xcdc172837481ab 0x416001817906de) (w 0x19c03e843d0d01 0x2fc2bb858b020a 0x142ad800101aa 0xf9c445413b8302)) (q (w 0xb5454b866908f2 0xc1c1b8837506ee 0x189c3248633015e 0x19c0f085670676) (w 0x27d438f8a2d02a6 0x35409d871d0e2e 0x142ad800102ce 0x85c49540af8302)))) (q (q (q (w 0x51a09dc55f0b1a 0x1d3c38384510a82 0x36401380350276 0x78441e86270c92) (w 0x406a8269042e 0x2bc0c080050ab6 0x1e045c48858815f 0x51e183806a81ab)) (q (w 0x1de43c0845101aa 0x1a2206ac7a90002 0x52638f80bf088e 0x239a0a9c363017d) (w 0x54c51683cf0722 0xdcc033817101b2 0x47416882ef06fe 0x78432485770b16))) (q (q (w 0x28c10c80e682e3 0x190c29c41798dee 0x5e435b84250ada 0x216425781f10986) (w 0x3640098153145a 0x176c0b8864d02de 0x16342bb858b0fa6 0x51c0a4856b0abe)) (q (w 0x7c43fe41478f52 0x1ac18384af0966 0x1a9c01a80e10986 0xa5c02c883d002e) (w 0x2e413487d5052a 0x161c3198147042e 0x1f4c0f085670bb6 0x2bc06a87a90002))))) (q (q (q (q (w 0x304002c0050302 0x124c3a5857e80d7 0x81c0b740af825e 0xa5c0d08017015e) (w 0x9a405c87d5107a 0x1e1c0a98721042e 0x15dc2c587d30bb6 0x1ac00081e10b0e)) (q (w 0x2934073406b800a 0x356068812b024e 0x4421f899710ce 0x176c0b38243017e) (w 0x16fc2bb858b0fa6 0x1d8c38187430abe 0x143c38001013a 0x4035845d0942))) (q (q (w 0xe44117854e813b 0x12c4183833f07f2 0x2eac228842510b2 0x1c0c3ba877d064e) (w 0x59c2b386330ab6 0x1ac002809d0002 0x1d1c097801e800b 0x158200fc7570f1e)) (q (w 0xa6c524806b898a 0x1bcc3ac850d022a 0x197430985db16ca 0x44c3a4409d8fa6) (w 0x197400f809d1322 0x15a200fc0050fa6 0x14541098a4b11ba 0x219c08e811904e6)))) (q (q (q (w 0x1c2c3c78747138e 0x197430985db0ed6 0x35204ec2430fa6 0x1c3c048886700ea) (w 0x16fc2bb858b0ede 0x157c05f80110486 0x1582048c7d30bb6 0x45414d856300c2)) (q (w 0x12ac48080910a1a 0x1863e9865d0c26 0xa6c52481390ac5 0x184377874907da) (w 0x19742ed84ab013a 0x1cc2bf40618fa6 0x85c132866b087e 0x1c2c3c78725138e))) (q (q (w 0x1ce3e985db0ed6 0x1dec39382170bad 0x158437484c48123 0x262c08a829b1492) (w 0x3ec03980910a1a 0x197430985db00c2 0x140f085870fa6 0x7e00084ab003e)) (q (w 0x1d5c5b0812f09e5 0x1e3c14d84a10f1e 0xa5c01f811080c3 0x54c39380b909de) (w 0x1dbc3878bad0f5a 0x176c0b3875917a2 0x16342bb858b0fa6 0x1bcc26240738abe)))))))) (q (q (q (q (q (q (q (w 0x220c2b08303082a 0x1cc286829b1492 0x12843e9865d0bb6 0x4255845d00c2) (w 0x1d4a00fc01f000a 0x124c45c40618e9a 0xe14489407390ce 0xcfc18380730e92)) (q (w 0x2f6c30488590d22 0x114438780bf0022 0x159c319877b0f06 0x4ec302839480e7) (w 0xa5c07083b10b0a 0x2e428c84fd09f2 0x1cc393821704d2 0x11440f085e30c92))) (q (q (w 0x1dbc38787830abe 0x1400f877b0f1e 0x157413540738002 0x4ac09382130123) (w 0x1c2c3b589ed0d7a 0x1cc14d87790f02 0x1aa04ec001003e 0x22432e841504de)) (q (w 0x1bfc14d87d31106 0x49c0d283b280d7 0x1ac4f686bd0256 0x1974137856108ca) (w 0x2fc00887d30112 0x79c029406b8536 0x28b438e87190dd2 0x1054208826904de)))) (q (q (q (w 0x220c04486530c4e 0x143414d87d303c2 0x1cc04e850d00d6 0x79a029c001003e) (w 0x1df43ba8ba308a2 0x292444184150822 0x1e2414d87870a1a 0x7842ed86530c4e)) (q (w 0x1400080530fa6 0xa1459d4005803e 0x161431f864f0a42 0x7e0f08649052e) (w 0xada029c4510112 0x5bc42c80130082 0x86414382850c9a 0x16140d8864f0a42))) (q (q (w 0x19242bb858b052e 0x7bc5a9404183c2 0x1b0435986bf08a2 0xbc40bb406b8d86) (w 0x1622039c5770b16 0x19342e980ad0426 0x5a41998806813b 0xc3408a4f095a)) (q (w 0x132427689f5017e 0xd3206ac7d30bb6 0x7bc03a80d1052e 0x16fc12180bf0022) (w 0xf6419e843881c3 0x20f402c816b0af6 0x240407089f504d2 0x157c3a586f30256))))) (q (q (q (q (w 0x15dc2c587d30c26 0x16609780d50ea2 0x2fc082807d0d01 0x38c057407d8eae) (w 0x9a405c883d052e 0x1f4c2ed812f0de6 0x16403e87d0815f 0x2bc4fa816701aa)) (q (w 0x2f443a9812f0eae 0x1660028001025e 0x173a03ec2ef06e5 0x4743c786c9084a) (w 0x27bc05f40af823e 0xeec276845a81ab 0x176c06a80e18076 0x38e00280010fa6))) (q (q (w 0x116c20e878d0eb9 0x25d449b8bbd13de 0xe842e78405083e 0x47c07186cb023a) (w 0x40028059015e 0xe845f986c4815f 0x1402c811d023e 0x1660578789015e)) (q (w 0x22142b984ff0ee1 0x207405e40af8992 0xd8c04140e38796 0x41616c83208107) (w 0x116c4c082ef071a 0x44e04181368223 0x4dc03e82ef0209 0x1b2404584bd00ce)))) (q (q (q (w 0x1d5c28e86ad02b6 0x1e1c3c781130e4a 0x1f602c80050002 0xf3440380030219) (w 0x14a427480bd0692 0x2bc4428573133e 0x242001c01b0992 0x21740348297015a)) (q (w 0x1cec377816f13da 0x219c2c5873f0e82 0x20c00185770c9a 0xe000800500b6) (w 0x54c045c059021e 0x38a048c00100fa 0xc0dc40af88ee 0xe02c80910116))) (q (q (w 0x400181531121 0x1d22045c05900fa 0x1d64387876f001a 0x18c01880bc801b) (w 0x341e5809f0142 0x1abc34884770336 0x1c9c0ad80df0d96 0x193403380d90116)) (q (w 0x1f40018759097a 0x1932001c059000a 0x6b434f400d8042 0x278404083a1108e) (w 0x14006403188b6 0x3a2001c00300b2 0xc3ab855b00ea 0x91c044400d800a)))))) (q (q (q (q (q (w 0x20c3a340598e4a 0x1d5c0978059001a 0x3600080030536 0x2fc05a80110631) (w 0x1bcc3a587d30c26 0x166097812b024e 0x59c02c81530fa1 0x89c3a585c080b3)) (q (w 0x174c044874d015a 0xa6c02c82430c9a 0x1400680030002 0x176c4c589f480b3) (w 0xfc07340638fa6 0x1bb413886e9015a 0xa6c4e3898b0ba6 0x18c326816f0026))) (q (q (w 0x1f4c2bb85db0b16 0x36006800300b2 0x4e10d810902dd 0x190420f832f0135) (w 0x173c08180d50d92 0xe8418b88cb115a 0xfe2ad811f023a 0x16623384650ac1)) (q (w 0x340028001007d 0x10142b1403f8006 0x141c22d850b134a 0x2034147820d0d3e) (w 0x5b2031c3a10fe6 0xa6c03185a30042 0xc0028001007e 0xd0c3c84021801a)))) (q (q (q (w 0x3dc0768640807f 0x116c5af878d1196 0xec1dd815b1316 0x1f4c2ed829b0112) (w 0x8414d8089076e 0x40028003001a 0xe29488848003 0x10ca002c59102dd)) (q (w 0x1e340a28b230216 0x261d080091406 0x612000c18b0001 0x125453d88ef092a) (w 0x14bc0ee400d8002 0x58a010c7e50aa2 0x229408e81fd012e 0x8ec1e3864d0f2a))) (q (q (w 0xf445bd892501b2 0x7742bb858b0a76 0x844778001030e 0x360008495001a) (w 0x34010c4571395 0x125440f400d8002 0x1f6477800080c7 0x1f41bb806308bd)) (q (w 0x772031c001001a 0x34031807d119a 0x1d82006c0c10002 0x24cc3c487210536) (w 0x18cc00f809c80c7 0x1d0403ec56708a2 0x14fc39f873b0dde 0x257c09788670002))))) (q (q (q (q (w 0x2da041c45d0ab6 0x102c279408b825e 0x20c097808b0536 0x4bc15d88908107) (w 0x20e000800d0106 0x1824109833d0a9d 0x157c2c6807509b2 0x257c3a88451003e)) (q (w 0x1d2c379853f0eb2 0x22e3a7845d0e72 0x39c3b38011005d 0x49c06c81190d42) (w 0x90c433843f0256 0x184c39c874b0de6 0x22c3e985db138e 0x3400085670c66))) (q (q (w 0x127c0ac40118106 0xbe27484eb0996 0x22e09581270ab9 0x24601781dd0d01) (w 0x14041e84097863e 0x3e4025c04b14e2 0x1bcc13181190d42 0x1524099409b8e96)) (q (w 0x2b409581cd01ce 0x16ec3d7816f10c2 0x271c3f185db0f36 0xd3430e81150136) (w 0x1d3c121807503de 0xa6c39c874b0de6 0x25c3a882bb0eb2 0x20c000800d0022)))) (q (q (q (w 0x443a980710023 0x14ec1fe401180b6 0x28bc2454071830e 0x20e13b85230552) (w 0x4a204bc4ff1249 0x249447784ff06ee 0x202416a85948137 0x29ec010409d8bfa)) (q (w 0x17404e4021892a 0x47403a816f0b52 0x44010849500e2 0xba45c340218002) (w 0x18545e0849500e2 0x2dea02ec2790e92 0x27e4e3809d84c6 0x4008802100b9))) (q (q (w 0x2e7419789c48043 0x2ec4df8a3b0c36 0x96410f814e80bb 0x27542ac805d04ae) (w 0x172050c0010022 0x28424d849d029e 0x295a02ec0010022 0x186c0a1805f033a)) (q (w 0x1a2c05d814f0b1e 0x8b422b848306ee 0x40b3849b029e 0x11c01b868a80bf) (w 0x50c1ff819d009a 0x163c0b3861b064a 0x40a7822d1242 0x17c09480110746))))))) (q (q (q (q (q (q (w 0x4403a84830936 0x4010805d08ae 0x1600286c4806f 0xdc4dc4047948a) (w 0x84000805d08ae 0x101412f8416806f 0x29145e18150809b 0x50c4df807680bb)) (q (w 0x12ac0b3804d00ba 0xffa026c0750936 0x134000405f929e 0x1e6c2858100809b) (w 0x36412d87b30aae 0x97c16f89b70912 0x177c17684ab080a 0x1d4354805d151a))) (q (q (w 0x1e2430d832f0ece 0x12ac0b380bb0ec6 0x84026800105d2 0x11a026c011006e) (w 0x1c0c0b3840504be 0x2f0c00240478ec6 0x1d8c3818167148a 0x1762c78076800b)) (q (w 0x172050c0db0241 0x115c02380050286 0x13403a80010936 0x160088021006e) (w 0x2843d9879b02a9 0x1e2402e86a90072 0x1d9c22b87030ec6 0x401b804d000a)))) (q (q (q (w 0x843a180210022 0x26640b280bc800b 0x270432d81d504a6 0x7ec191832f00a2) (w 0x116449089e11246 0x1d404d89ca8043 0xe60288000806f 0xe401082430259)) (q (w 0x440028001006e 0xe650980bc806f 0xb1c47180971395 0x185420286070072) (w 0x1d0c01080830e92 0x440008005006e 0xb6c3e780bc800b 0x12b2010c45d1312))) (q (q (w 0xa5c03540378ee2 0x159c044892f0c66 0x156413187d30bb6 0x156c212814f093e) (w 0xe6000845d006e 0xffc183898d022d 0x10fc2fd811d01b2 0xe601c857710ce)) (q (w 0x219c08e86b50d19 0x43e78437017a 0xe600880050072 0x1d8c35480dd0b35) (w 0x1d4433843f00f2 0x157c2ed85bf05f6 0x1401c80010fa6 0x2184109808a8073))))) (q (q (q (q (w 0x8414d87410d7a 0x5bc08e82790e92 0x157c2df85770b16 0x86000873b0e7e) (w 0x19ac37682130039 0x9e43a4829b040a 0x1bbc39d802100de 0xe43a180110002)) (q (w 0x28541e2401d800a 0x148c46b40219196 0xb543c840398742 0xc1c06c803e808f) (w 0xfe1d084031196 0x2f6a026c377005d 0x83414782930536 0xe4026845b0a12))) (q (q (w 0xc1c08b404d8742 0xf5c21182d514c6 0x4fc03b893107ea 0x1fcc2fc804d02c2) (w 0x4740b785a30b4a 0xe8418f8129007e 0x286c12f403f80ea 0x1401f8000809b)) (q (w 0x116a01fc011003a 0x40c34f85a70012 0xe44e788cb0042 0x7bc01787408013) (w 0x862d187f30522 0x7740108af102d9 0xa6c004811d0cfe 0xc7c0b380390e92)))) (q (q (q (w 0x148c46440098742 0x243a140218742 0xfc008801d0002 0x2602d8005800a) (w 0x2462008c66b0ef5 0x13e427e850b0722 0xe1c2e281ae803b 0x24641e8890f0786)) (q (w 0x126c05e402f8732 0x17fa017c02f118e 0xfe1e883d50732 0x1af2028c5250aa9) (w 0x4a02dc213053a 0x19342c580ad0452 0x4e2bb885d13da 0x227202ec3a306d5))) (q (q (w 0x130c18382d3143e 0x113c22d860910b2 0x18cc0f783bb0742 0x1064521406b8ace) (w 0xa7c4ad856280df 0x1d63e9865d0832 0x1e640c8b430a05 0x1b82041c49f0179)) (q (w 0x25e0bd808b8002 0xc26482bf1555 0x1f4c2ed84ed011a 0x4372808b012e) (w 0xa6c00580888007 0x90c40780030dce 0x1c15140038002 0xc134808d8d16)))))) (q (q (q (q (q (w 0x2c404bc7870016 0x11ec2468a7a8137 0x1de457c81e10c4e 0xdc22782430136) (w 0x1a4204bc00b012e 0x20a414d809b800e 0x25c00180890143 0xd9a058c00b04d2)) (q (w 0x643a3847d165e 0x81406c87fd0332 0x93c021811d0156 0x115410b87610cd6) (w 0x16c42d5862d05e6 0x22452e826516d6 0xa6c3b5870b0486 0x16342e687d30bb6))) (q (q (w 0x189c2bb85fb0abe 0x176c4b5800b03c2 0x1de414d8af90fa6 0xc04b80b10f1e) (w 0x2982001c4ab0486 0x662ac8555134e 0x862e880210035 0x23ec4eb89f90179)) (q (w 0xc22e84a1012f 0x1dd40ef88a88163 0x2c429183f1089e 0xc0f086270486) (w 0x119c23084f88163 0x22f41318018816b 0x173412181df098e 0x840f086490abe)))) (q (q (q (w 0x26b200cc0030162 0xe4423e8569091a 0x3641ea83d105aa 0x189c2af85cd049e) (w 0x253c26040b183c2 0x1b8205bc3290592 0x6412184a100c6 0x24370406388ba)) (q (w 0x4740cc406380c6 0x1d8435480d90177 0xa6c02a824f0d16 0x64121878903be) (w 0x3062af85cd042e 0x2154037840b0269 0x9942cb84c50156 0x93c08a8a110ec2))) (q (q (w 0x1d0c14d89c716d6 0x1e24381877503be 0x2d403181670182 0x184c32e85cd0c92) (w 0x157c0f082170bb6 0x6425582430fa6 0x3cc465406381ae 0x643c480550d52)) (q (w 0x1602031c5e900c6 0x242420583b505ea 0x1d8c3a9830301de 0x1e2414d89c70e06) (w 0x18c3e9865d0bb6 0x2a4200cc00b0032 0x1eb40e580690af6 0x1c3c3bd8bad0eb2))))) (q (q (q (q (w 0x144c2c040638dce 0x1d54484830305ea 0x165c2bd8135123e 0x93c2bf80ab029a) (w 0x1d8402280430346 0xa6c33581cb04ca 0x12840318a51138e 0x19742ed8217016a)) (q (w 0x16342e685a90fa6 0x1940f086490abe 0x116001801908ba 0x72c45e82630161) (w 0x85c2af85cd0ef6 0x1a603a813480c7 0x19742ed840b12b9 0x2ac034806f8fa6))) (q (q (w 0x1a62bf824f0b2e 0x1d8402181a30406 0xa6c335826304ca 0x85c05a8063138e) (w 0x64032804502ce 0x16342e687d30bb6 0xc0f086490abe 0x98c028817c8087)) (q (w 0x12dc1b84045938e 0xe1403f816910da 0x9e40be86910a4a 0x641ae81f50486) (w 0x7d42f480450006 0x643e985db0086 0x14cc16b40438006 0x1562022c5550ab2)))) (q (q (q (w 0x10a028c0510106 0x1bc36b40438016 0x80c03487608107 0x98c13281a303da) (w 0x2d44e3866b0536 0x1f4c2ed821700c6 0x784324855f0b9a 0xdc00185e902ce)) (q (w 0x18e06b801908ba 0xeec227804710e5 0x11e12181e10c4e 0x1dec02a89650d49) (w 0x90c15783a1008e 0x2a740ee8690808f 0x21449e84cd0e22 0x156010831f0a4e))) (q (q (w 0x21cc016809b0d95 0x1dec3ac8055089e 0x189c2bb860d0e92 0x242016c02103c2) (w 0xc7c157802d00de 0x641218021008e 0x2c001804300c6 0x660a0846e8007)) (q (w 0x1b82010c2a514dd 0x9a400180b3011a 0xfa2016c0d70f0e 0x10e14d85cd0b1a) (w 0x262c414809b0dcd 0x1f4c2ed84ed0172 0x19e2023c0030166 0x156c05386c9166e))))))))) (q (q (q (q (q (q (q (w 0x1f4c2ed84710956 0x85c0f08649016a 0x2c8c01f40558e16 0x7ac00380f30542) (w 0xa6c335868f12d6 0x1b9402a878f0132 0x157c2ed858d008e 0x2cc12182170fa6)) (q (w 0xb606b802d0006 0x9402480931165 0x2cc550802588b2 0xb61218003005a) (w 0x16b442f804f0fb9 0x15cc3308806808f 0x12626784210646 0x16b414a8a830d51))) (q (q (w 0x126c05e8b9d0192 0x53c1dc8243136a 0x90c48e89b50936 0x2b1a027c003005a) (w 0x1240278243008e 0x11e01680030bd2 0x85c27c850b11a5 0x15601681e10c92)) (q (w 0x85c10488c109f1 0x154324804709a2 0x124027844f03c2 0x11e01680030bd2) (w 0x232024c0070d15 0x2f4297855504c6 0xd2c1dc404f899e 0x13c54f84bb127a)))) (q (q (q (w 0xc2f4896f09c6 0x72023c047005a 0xc0f08649042e 0x2d54023844f005a) (w 0x760058003005a 0x11e00e84df153d 0x1c402e85cb0351 0xb742428029030e)) (q (w 0x740168047092a 0x134c02f40298006 0x7401489890646 0x13f408e884c8053) (w 0x7843248217129a 0x11e22781eb0972 0xb400e802f0051 0x11c25f402f8006))) (q (q (w 0x11e01783230052 0x78432484c709f9 0x90c02389e70722 0xae40178029089e) (w 0xc016802f0646 0x1bc3c44029803a 0x35c00e802d0ea6 0x138c001402f8052)) (q (w 0x3cc29d83d0808f 0x1c3c01186ae809f 0x34373804f0ede 0xb400187490eb2) (w 0x11c0178029003a 0x1f4c2ed809e801b 0xb4001800d0047 0x1b12006c0d7005e))))) (q (q (q (q (w 0x1b84131800700ea 0xa6c004868b0112 0xb400e80470f12 0x34001802d0bea) (w 0x1843c4400d81ae 0x28d4014c0b7003b 0x103c121802d08b2 0x24001800d0956)) (q (w 0xc00684ab081e 0x90c0128002805f 0x96005802f001a 0x149405e82f911dd) (w 0x125443687a7010a 0xb40068459004a 0x1dd2001c2430006 0x2e4078400d885a))) (q (q (w 0x157c2c687d30bb6 0x2cf2012c2170006 0xb610b86bd0396 0x4610b81ef0022) (w 0x1b12017c95b0ac1 0x15c023c2990092 0x11c35e40498486 0x17a400182170efa)) (q (w 0x1e411984da808f 0x11c00182431032 0x402486e0809f 0x9942a740498016) (w 0xcfc4fb82950112 0x2eac30484b50986 0x159c31987030efa 0x13c22780470ab6)))) (q (q (q (w 0x11e00580030092 0xf42438015124d 0x1bb45b58263042a 0xa6c4e385bd0cd6) (w 0x1dd43c48bab03be 0x176c31387030ec6 0x11c12187d303c2 0x1d0a00ac0030092)) (q (w 0x82c2bf806d09c6 0x16fc1078215048a 0x1c0c2af866b0112 0x1e245d5829b0ec6) (w 0x2c0018047002a 0xf631d80fe802b 0x42bf859301c9 0x157c2e687d5002e))) (q (q (w 0x4c200bc2170a32 0x17a412188bd000e 0x11e2af85cd04d2 0x11c56b80d90079) (w 0x22414a855f0b9a 0xc22b8269002a 0x1acc0558016807b 0xa5c56b8aa90d7e)) (q (w 0x9c01a83e10532 0x9a40448003007a 0x5e00a855f0b9a 0x5412183bb0221) (w 0x5c01ac00308b6 0x1a041fb8572807b 0xeec00d86890cfe 0x17a40018243000e)))))) (q (q (q (q (q (w 0x18cc001845b007a 0x22400b82950ace 0x261c304401b84d2 0x25a4275868905f2) (w 0x1a9c21d84c3092e 0x18cc00189950036 0x5404482950ace 0x218200dc01704d2)) (q (w 0x8a42bf803d80da 0x118c0b980ad034a 0xf4c1c8824d0faa 0x38426e81cb032a) (w 0xc22d882b006a 0x15dc306808903c2 0x6c2af85cd0b7e 0x5413487d30bb6))) (q (q (w 0x2faa01ac0170486 0x130c14c86c300d6 0x6c01a84e30d4e 0x2243198295002e) (w 0x5400182430ace 0x1c347401784d2 0x24b403587568037 0x1de4016801b0d92)) (q (w 0x2e243c085e90486 0xc00b855f0b9a 0x6c2f4402d802a 0x91401e401b802e) (w 0x16fc35e857f042a 0x57201ac2650abe 0x27b43ab8969023a 0xa64496802514ba)))) (q (q (q (w 0x176c016801b0d92 0x5c3c08b890fa6 0x2c00a80030486 0x1824106815e802f) (w 0x15b414a84c30d7a 0xa0405e85290ae2 0x2ba200dc969149e 0xe415d402d9206)) (q (w 0xb422b881e8073 0x1c063402d892a 0x1b0414b820701a2 0x2240e581c90d0e) (w 0x176c09188bd0cf2 0x17342d485bf0fa6 0x192410b80b50abe 0xf600b801503c2))) (q (q (w 0x98c10b81cb0161 0x1dcc15886bc808f 0xc10b803d008e 0x90c22d83f1002e) (w 0x90c01680170006 0x35c00b80150006 0x90c22d83f1005b 0x207a01ec0170006)) (q (w 0x5c01e8495005a 0x441cf4017802a 0x17343e985db0486 0xb600180170abe) (w 0x1e0c3b980470085 0x157c2e6802d0022 0x460058003002e 0x5c121800100f5))))) (q (q (q (q (w 0x13a4261802e805b 0x1132017c05106fa 0xf612180030022 0x2e434880071051) (w 0x176c2f4878f0087 0x2962023c0170fa6 0xa6c4c58a5d000e 0x176c121803d008e)) (q (w 0x5c2af858d0fa6 0x1b2a023c5e90006 0xf43ac892d000e 0xc00b8bdb0d22) (w 0xa6c01740498bd2 0x176c4e382630cba 0x1bc3a8402f8fa6 0xd40378738809f))) (q (q (w 0xbc02786bd034a 0xa6c02c89c7007a 0x4400a80470092 0xc3e9865d0bb6) (w 0x28401240118016 0x10a012c02d002e 0x5c3e985db1316 0xdc41838858805f)) (q (w 0x16c41c2807f038a 0x297401a857f01f6 0x1c2c14d89c71026 0x94017876b0f1e) (w 0x1634008847103de 0x1f4c2ed839f0abe 0x90c0018017002a 0x1a42012c00b005a)))) (q (q (q (w 0x1c2422b89c70eee 0x5404e87d30bb6 0x941218011002e 0xb72001c00b0006) (w 0x1c5a008c1af0352 0x1fb405e401580de 0xc39040178f9e 0x20400c81ae804b)) (q (w 0xab404540198942 0x54c372402d804a 0xbe00080030da2 0x41c0bf81970cf5) (w 0x32c22440358006 0x19e420681250bde 0x15dc30c859d0532 0x1c9a01ec7d30bb6))) (q (q (w 0x19a44848377168e 0xf435b80350b6a 0x1c5c38c86e9005a 0x66001802f0032) (w 0x27b452e80bb0d35 0xd435b82990146 0x1f4c2ed80030e4a 0xddc478859e806b)) (q (w 0x1f4c39285b50cd2 0xb400c871f006a 0x19ea00cc003005e 0xc017801900fe) (w 0xbc156802f0d3a 0x64019802e8033 0x128404b801989c6 0x1174014402d88ba))))))) (q (q (q (q (q (q (w 0x109a014c02d0dc2 0x28ec014832714e6 0x1da014c019055e 0x1b82016c3630102) (w 0xa4157802d003a 0xa60678752803b 0x1b840c584e30039 0xabc1b18076803b)) (q (w 0x104148402f8102 0x2eac3be800d1266 0x159c3f987030ec6 0xbc00e80190a7e) (w 0x3601786e100c2 0x8345d589330c61 0x64016845b1032 0x2f44009877c805f))) (q (q (w 0xb43818061005e 0x3400e82af0006 0xb4014400d8dc2 0x3637082af001a) (w 0x3200ecbd10025 0x1fda006c6e10316 0x19c11a87a3002e 0xd8c3ac84bd0d22)) (q (w 0x3403284a1055e 0x2f2014c01908ba 0x127c26584cd008a 0x98c3408afb02d2) (w 0x64006874d0112 0x117425080290536 0x64144800c8053 0x30c1fe402d86ba)))) (q (q (q (w 0x13409e838704c2 0xe144a486c303b2 0x271c344807304c6 0xabc1b187830ca2) (w 0x1f4c2ed8081001a 0xdf400b402f8032 0x5e1b18385001e 0x183c00786ab0a69)) (q (w 0x252c29a400f83de 0x34c249403583de 0x9ac2bf89ed0af2 0x1d6c02d829b0362) (w 0x29401a877b0df6 0xd8c0178017001e 0xa400c800d055e 0x1e0a007c081005a))) (q (q (w 0x1f43bd402f809e 0x14fc387876f17a2 0x1aac34040358032 0xd4528874d0a6a) (w 0x3c006802f03de 0x3e00c802d0052 0x12540118afb0d21 0x340078a3d0032)) (q (w 0xaf400c400f8032 0x2ba014c00d055e 0x1934033869101b2 0x162c0168bd1175a) (w 0x98c02840358aee 0x1f4c2ed8035138e 0x7d40148019001a 0x7201ac00f001a))))) (q (q (q (q (w 0xd3200ec0030e1e 0x7bc00e829b00b2 0x159c2af802f101a 0xb401a80310006) (w 0x7600c82af001e 0x5f417789e7127d 0x8841d385070a4a 0x461b180810022)) (q (w 0x1c3c5e880130f05 0x4451e80230006 0x3400e89c1055e 0x1b9a007c00f0032) (w 0x117401b84a10106 0x460078019001a 0xb437380290105 0x4600780190022))) (q (q (w 0x13a2009c3a305a5 0x2043018013002e 0x1b9a009caaf06c6 0x4c36b802d00de) (w 0x14d442c84c3060e 0x6400682af105e 0x4436f81ef0dba 0xc40414013801e)) (q (w 0x44009802d0dce 0x460078019055e 0x28f4009c0230dcd 0x3400c800f0022) (w 0x3e14d8086801b 0x92006c00b0019 0x5e0068011855a 0x5200ec0650031)))) (q (q (q (w 0x52011c7270102 0x1a7401186eb018a 0x34001801d0e4e 0x341568019002e) (w 0x36001800d02ae 0x3400180090da1 0x3400286e0802b 0xb2c002c011002a)) (q (w 0x21c2002c0050066 0x46524829b012a 0x210400ac9db14dd 0x1b6436680110dce) (w 0x2fc01580f514d6 0x159c40680030da2 0x186448087d30bb6 0x1b5437280050aee))) (q (q (w 0x77200bc00d0002 0x5200cc00508ee 0x29ac00b8019075a 0x1b9405f802b01ea) (w 0x5600180010da2 0x29bc0e182750235 0xc36881e90a6e 0x8200bc001000a)) (q (w 0x443738017054e 0x18642ed865d1202 0x1b3437285770fa6 0x7a400686d50db2) (w 0xc00086d1002a 0x3c3734017800a 0x3e00086d90006 0x142b386330035)))))) (q (q (q (q (q (w 0x103c0f7800f081e 0x3e0008015002e 0x2734372897d004d 0x4002800f002b) (w 0x3c0cd8014801f 0x19da007c001000a 0x332007c00f0002 0x104c54b897506f2)) (q (w 0x186413785851202 0x1b3437285770112 0x436a82990db2 0x400786b1001a) (w 0x3400440018016 0x3e13e804a8013 0xc2c35e82270a9d 0x7bc02984b5003e))) (q (q (w 0xdc36f882f1536 0x1b3429f80050ab6 0x18cc36e86d50db2 0x5622e800d0ace) (w 0x3e34a89d3001d 0x52c37380150071 0x15dc3e986190bb6 0x3436a86d90d9a)) (q (w 0x2400186d1001e 0x23ba007c0050002 0x4c00280c70152 0x24000800f000a) (w 0x9bc2a740018016 0x1c5c0ba86b70cf2 0x12d4075833f060e 0x28b438f8aef0c12)))) (q (q (q (w 0x24040088727061a 0x176c309865d0c6a 0x1c7439287d30bba 0xc37487190e2a) (w 0xab4006845d000a 0x3cc01f40098002 0xedc0c6869a8017 0x1ea4003800b0d6e)) (q (w 0x197448080110e4e 0x15dc3e986190bb6 0x1ba438c87150e4a 0x4002800d0006) (w 0x2600082ad0012 0x2415680030cf5 0x1c33d40098002 0x1c5c01e86b7000f))) (q (q (w 0x400186e90e32 0x2600082ad0012 0x22005c2ad0001 0x26000800302ae) (w 0x1e0008003000d 0x13da006c001055a 0xdc516871f01fa 0x1d4285849f0e4e)) (q (w 0xf438b85550ab2 0x1c64374845d000a 0x78432485dd0c6a 0x1adc14c808904c6) (w 0xc0478009001a 0x2dea007c001055a 0xc35b8299137a 0x3400782ad000a))))) (q (q (w 0x401980010012 0x14001803a800b 0x1ba401e8716800b 0x1adc00280030e32) (w 0x55c0058003000e 0x10006 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h24 h29 h32 h48 h55 h59 h61 h95 h96 h97 h107 h108 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u88 := (R u24 Z1182 24)
  have u22 := (R u32 (R u24 (R u23 Z1184 23) 24) 32)
  have u20 := (R u32 (R u24 (R u23 Z1187 23) 24) 32)
  have u8 := (R u32 (R u24 (R u23 Z1190 23) 24) 32)
  have u56 := (R u32 (R u24 (R u23 Z1191 23) 24) 32)
  have u93 := (R u29 Z1447 29)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2397740 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1121 82),(R Z2327 u125 125),Z3703⟩,⟨Z341,(R Z1441 u96 96),Z2623,(R Z3908 u8 8)⟩,⟨(R u107 Z557 107),(R u98 Z1838 98),Z2948,Z4008⟩,⟨Z777,Z2043,Z3325,Z4160⟩⟩,⟨⟨(R u65 Z125 65),Z1277,Z2363,Z3773⟩,⟨(R Z404 u88 88),(R u32 Z1513 32),Z2691,Z3930⟩,⟨Z622,Z1882,Z2991,(R Z4046 u56 56)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u107 Z2102 107),Z3460,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1334 82),(R u48 Z2446 48),Z3823⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1669 1) 34),(R (R Z2752 u119 119) u125 125),Z3955⟩,⟨Z657,(R u34 Z1916 34),Z3085,Z4109⟩,⟨(R u82 Z912 82),(R u98 Z2152 98),Z3553,(R u82 Z912 82)⟩⟩,⟨⟨Z287,(R Z1391 u123 123),(R u34 (R u18 Z2551 18) 34),Z3875⟩,⟨Z524,(R u107 Z1781 107),Z2897,(R Z3977 u56 56)⟩,⟨Z721,Z1962,(R (R Z3199 u61 61) u64 64),Z4144⟩,⟨(R u82 Z1000 82),(R u48 Z2242 48),Z3618,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u23 Z1141 23),(R u48 Z2331 48),Z3733⟩,⟨(R Z350 u87 87),(R u29 Z1455 29),(R (R Z2645 u119 119) u123 123),(R Z3913 u8 8)⟩,⟨Z593,Z1854,(R (R Z2964 u123 123) u125 125),Z4012⟩,⟨(R u48 Z784 48),Z2056,Z3335,(R Z4164 u56 56)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1293 18),Z2375,Z3789⟩,⟨(R u1 Z415 1),(R (R Z1547 u93 93) u96 96),Z2699,(R Z3936 u56 56)⟩,⟨Z631,Z1892,Z2997,Z4079⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2115 u97 97),Z3467,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1363 u31 31) u59 59),(R (R u48 Z2458 48) u64 64),Z3837⟩,⟨Z472,(R u98 Z1736 98),Z2781,Z3959⟩,⟨(R Z668 u93 93),(R u98 Z1932 98),(R (R Z3092 u59 59) u64 64),Z4113⟩,⟨(R u23 Z934 23),(R Z2166 u108 108),Z3575,(R u23 Z934 23)⟩⟩,⟨⟨(R u23 Z314 23),(R u32 Z1401 32),(R u98 (R u82 Z2577 82) 98),Z3882⟩,⟨Z539,(R u107 Z1792 107),(R (R (R Z2909 u88 88) u119 119) u128 128),Z3983⟩,⟨Z729,(R Z1984 u55 55),Z3222,Z4148⟩,⟨(R Z1021 u88 88),Z2294,Z3633,(R Z1021 u88 88)⟩⟩⟩,⟨⟨⟨Z88,Z1239,(R u48 Z2341 48),Z3756⟩,⟨Z383,(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R Z2670 u20 20) u56 56),(R Z3917 u8 8)⟩,⟨Z612,Z1867,Z2969,Z4016⟩,⟨(R u48 (R u32 Z793 32) 48),Z2064,Z3417,(R u48 (R u32 Z793 32) 48)⟩⟩,⟨⟨Z185,(R u82 Z1316 82),(R Z2379 u112 112),Z3801⟩,⟨(R u1 Z423 1),(R u32 (R u24 Z1617 24) 32),(R (R Z2722 u55 55) u61 61),Z3940⟩,⟨(R u29 Z637 29),(R Z1899 u97 97),Z3004,(R Z4095 u56 56)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R u34 Z2125 34),Z3493,(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22)⟩⟩,⟨⟨(R u65 Z233 65),(R u95 Z1368 95),Z2499,Z3854⟩,⟨Z498,(R u98 Z1742 98),Z2788,Z3964⟩,⟨Z695,(R u98 Z1943 98),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4128⟩,⟨(R Z941 u20 20),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3589,(R Z941 u20 20)⟩⟩,⟨⟨Z318,(R u32 Z1413 32),Z2594,Z3886⟩,⟨Z544,(R u34 Z1801 34),Z2921,Z3994⟩,⟨(R Z749 u31 31),(R (R Z2008 u111 111) u119 119),(R (R Z3226 u125 125) u128 128),Z4152⟩,⟨(R u29 Z1043 29),(R Z2302 u61 61),Z3668,(R u29 Z1043 29)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u29 Z1254 29),(R u48 Z2345 48),Z3762⟩,⟨(R Z400 u88 88),(R u32 (R u29 Z1503 29) 32),Z2680,Z3921⟩,⟨(R Z616 u108 108),Z1875,Z2978,Z4042⟩,⟨Z808,(R u107 Z2091 107),Z3451,Z808⟩⟩,⟨⟨Z194,(R u82 Z1328 82),(R u63 (R u48 Z2392 48) 63),Z3810⟩,⟨(R u65 Z443 65),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2745,Z3947⟩,⟨Z646,(R Z1904 u97 97),Z3015,Z4104⟩,⟨(R u82 Z906 82),(R u34 Z2134 34),Z3505,(R u82 Z906 82)⟩⟩,⟨⟨Z244,(R u95 Z1373 95),Z2525,Z3866⟩,⟨Z512,(R u107 Z1777 107),Z2795,Z3973⟩,⟨Z717,(R u98 Z1950 98),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4132⟩,⟨(R Z966 u87 87),(R u48 Z2235 48),Z3613,(R Z966 u87 87)⟩⟩,⟨⟨Z330,Z1428,(R (R Z2615 u55 55) u59 59),(R Z3899 u8 8)⟩,⟨(R u107 Z548 107),(R u98 Z1826 98),(R (R Z2934 u59 59) u61 61),Z4004⟩,⟨(R u95 Z758 95),(R u48 Z2013 48),Z3317,Z4156⟩,⟨(R u82 Z1107 82),(R (R Z2323 u111 111) u125 125),Z3684,(R u82 Z1107 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u24 (R u23 Z1130 23) 24),(R (R Z2328 u111 111) u125 125),Z3704⟩,⟨Z344,(R Z1442 u96 96),Z2630,(R Z3910 u8 8)⟩,⟨(R u107 Z558 107),(R u98 Z1841 98),(R (R Z2959 u123 123) u125 125),(R Z4009 u56 56)⟩,⟨(R u32 Z780 32),Z2044,Z3327,Z4161⟩⟩,⟨⟨(R u65 Z127 65),(R Z1282 u93 93),Z2364,Z3774⟩,⟨(R Z405 u88 88),(R u32 Z1516 32),Z2695,Z3933⟩,⟨Z625,Z1886,Z2992,Z4047⟩,⟨(R u18 (R u1 Z836 1) 18),(R u107 Z2103 107),Z3462,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1341,(R u48 Z2448 48),Z3830⟩,⟨(R u65 Z452 65),(R u34 Z1726 34),Z2753,Z3956⟩,⟨Z659,(R u34 Z1917 34),Z3086,(R Z4110 u56 56)⟩,⟨(R u82 Z914 82),(R u98 Z2160 98),Z3560,(R u82 Z914 82)⟩⟩,⟨⟨Z288,Z1394,(R u34 (R u18 Z2557 18) 34),Z3879⟩,⟨Z529,(R u107 Z1789 107),(R (R Z2906 u119 119) u128 128),Z3978⟩,⟨Z722,(R Z1979 u55 55),(R (R Z3200 u61 61) u64 64),(R Z4145 u56 56)⟩,⟨(R u82 Z1010 82),(R Z2247 u43 43),Z3619,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R u23 Z1155 23) u31 31) u55 55),(R u48 Z2332 48),Z3735⟩,⟨(R Z351 u87 87),(R u29 Z1464 29),(R (R Z2646 u119 119) u123 123),(R (R Z3914 u8 8) u56 56)⟩,⟨Z597,Z1855,Z2965,Z4013⟩,⟨(R u48 (R u32 Z787 32) 48),(R Z2058 u112 112),Z3337,Z4165⟩⟩,⟨⟨Z172,(R u18 Z1302 18),(R Z2376 u112 112),Z3792⟩,⟨(R u1 Z417 1),(R (R Z1548 u93 93) u96 96),Z2700,Z3937⟩,⟨(R u29 Z632 29),Z1893,Z2998,Z4083⟩,⟨(R u82 (R u65 Z862 65) 82),Z2117,Z3488,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1364 u31 31) u59 59),(R (R u48 Z2459 48) u64 64),Z3847⟩,⟨(R Z483 u2 2),(R u98 Z1737 98),Z2782,Z3960⟩,⟨(R Z670 u93 93),(R u98 Z1936 98),(R (R Z3093 u59 59) u64 64),Z4125⟩,⟨(R u23 Z935 23),(R u107 Z2211 107),Z3577,(R u23 Z935 23)⟩⟩,⟨⟨Z315,Z1404,(R u98 (R u82 Z2583 82) 98),Z3883⟩,⟨Z541,(R Z1795 u97 97),(R (R (R Z2910 u88 88) u119 119) u128 128),Z3984⟩,⟨Z735,Z1997,Z3223,Z4149⟩,⟨Z1023,(R Z2297 u61 61),Z3639,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u29 Z1242 29),(R u48 Z2342 48),Z3758⟩,⟨Z384,(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R Z2673 u20 20) u56 56),Z3918⟩,⟨(R Z613 u108 108),Z1868,Z2971,Z4036⟩,⟨(R u48 (R u32 Z796 32) 48),Z2083,Z3422,(R u48 (R u32 Z796 32) 48)⟩⟩,⟨⟨Z186,(R u82 Z1319 82),(R Z2381 u112 112),Z3803⟩,⟨(R u1 Z424 1),(R u32 Z1618 32),(R (R Z2724 u55 55) u61 61),Z3941⟩,⟨(R u29 Z638 29),(R Z1900 u97 97),Z3007,Z4097⟩,⟨(R u82 Z901 82),(R u34 Z2128 34),Z3495,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1369,Z2511,Z3858⟩,⟨Z504,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2789,Z3967⟩,⟨Z702,(R u98 Z1944 98),(R (R Z3119 u123 123) u128 128),(R Z4129 u56 56)⟩,⟨Z952,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3591,Z952⟩⟩,⟨⟨(R u23 Z319 23),(R Z1418 u20 20),Z2597,(R Z3895 u8 8)⟩,⟨(R u107 Z545 107),(R u34 Z1802 34),Z2922,Z3997⟩,⟨(R Z750 u31 31),(R (R Z2009 u111 111) u119 119),(R (R Z3227 u125 125) u128 128),Z4153⟩,⟨Z1059,Z2309,Z3670,Z1059⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1259,Z2354,Z3763⟩,⟨Z401,(R u32 (R u29 Z1504 29) 32),Z2681,Z3923⟩,⟨(R Z617 u108 108),Z1877,Z2981,Z4043⟩,⟨Z814,(R u107 Z2093 107),Z3452,Z814⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1329 82),(R u63 Z2396 63),Z3813⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2747 u119 119) u125 125),Z3949⟩,⟨Z648,(R u34 Z1906 34),Z3016,Z4106⟩,⟨(R u82 Z907 82),(R u34 Z2137 34),Z3536,(R u82 Z907 82)⟩⟩,⟨⟨Z275,Z1375,(R Z2537 u97 97),Z3868⟩,⟨Z513,Z1778,Z2802,Z3974⟩,⟨Z718,Z1955,Z3177,Z4141⟩,⟨(R Z969 u87 87),(R u48 Z2236 48),Z3614,(R Z969 u87 87)⟩⟩,⟨⟨Z331,Z1429,(R (R Z2616 u55 55) u59 59),(R Z3901 u8 8)⟩,⟨(R u107 Z551 107),(R u98 Z1828 98),(R (R Z2935 u59 59) u61 61),Z4005⟩,⟨(R u95 Z762 95),(R u48 Z2016 48),Z3318,Z4157⟩,⟨(R u82 Z1109 82),(R Z2324 u111 111),Z3686,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u24 (R u23 Z1132 23) 24),Z2329,Z3706⟩,⟨(R Z347 u87 87),(R u29 Z1452 29),(R (R Z2641 u119 119) u123 123),(R Z3911 u8 8)⟩,⟨Z559,(R Z1850 u108 108),(R (R Z2960 u123 123) u125 125),(R Z4010 u56 56)⟩,⟨(R u48 Z781 48),Z2047,Z3328,(R Z4162 u56 56)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1286 u93 93),Z2365,Z3784⟩,⟨Z406,Z1545,Z2696,Z3934⟩,⟨(R u29 Z628 29),Z1887,Z2994,Z4048⟩,⟨(R u18 (R u1 Z838 1) 18),(R u107 Z2106 107),Z3464,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z221 65),Z1343,(R u48 Z2450 48),Z3833⟩,⟨Z455,(R u34 (R Z1729 u2 2) 34),(R (R Z2776 u22 22) u56 56),(R Z3957 u56 56)⟩,⟨(R Z665 u93 93),(R u34 Z1918 34),Z3087,Z4111⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2161 98),Z3572,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u32 Z1395 32),(R u34 (R u18 Z2560 18) 34),Z3880⟩,⟨(R Z534 u43 43),(R u107 Z1790 107),(R (R (R Z2907 u88 88) u119 119) u128 128),Z3979⟩,⟨Z723,(R Z1982 u55 55),(R (R Z3201 u61 61) u64 64),(R Z4146 u56 56)⟩,⟨(R u82 Z1011 82),Z2276,Z3620,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1235,(R u48 Z2333 48),Z3739⟩,⟨(R Z352 u87 87),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2647,(R Z3915 u8 8)⟩,⟨Z599,Z1860,Z2966,Z4014⟩,⟨(R u32 Z789 32),(R Z2059 u112 112),Z3339,Z4166⟩⟩,⟨⟨Z173,(R u18 Z1303 18),(R Z2377 u112 112),Z3794⟩,⟨(R u1 Z420 1),(R u127 (R u95 Z1598 95) 127),Z2706,Z3938⟩,⟨Z633,Z1894,Z3001,Z4091⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2119 34),Z3489,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1366 u31 31) u59 59),(R (R u48 Z2460 48) u64 64),Z3848⟩,⟨Z486,(R u98 Z1739 98),Z2783,Z3961⟩,⟨Z671,(R u98 Z1937 98),(R (R Z3094 u59 59) u64 64),Z4126⟩,⟨(R u23 Z936 23),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3579,(R u23 Z936 23)⟩⟩,⟨⟨(R u23 Z316 23),(R u32 Z1406 32),(R u98 (R u82 Z2586 82) 98),Z3884⟩,⟨(R u107 Z542 107),Z1799,(R (R Z2911 u88 88) u128 128),Z3991⟩,⟨(R Z747 u31 31),(R (R Z2005 u111 111) u119 119),(R (R Z3224 u125 125) u128 128),Z4150⟩,⟨(R u29 (R u23 Z1037 23) 29),(R Z2299 u61 61),Z3641,(R u29 (R u23 Z1037 23) 29)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u29 Z1247 29),(R u48 Z2343 48),Z3759⟩,⟨Z386,Z1500,Z2678,Z3919⟩,⟨(R Z614 u108 108),Z1872,Z2972,Z4038⟩,⟨Z804,(R Z2086 u43 43),Z3424,Z804⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1323 82),(R u63 (R u48 Z2385 48) 63),Z3806⟩,⟨(R u1 Z426 1),(R u32 (R u24 Z1620 24) 32),(R (R Z2726 u55 55) u61 61),Z3942⟩,⟨Z640,(R Z1901 u97 97),Z3010,Z4099⟩,⟨(R u82 Z902 82),(R u34 Z2131 34),Z3496,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1370,Z2512,Z3860⟩,⟨(R Z509 u66 66),Z1746,Z2793,Z3969⟩,⟨Z703,(R u98 Z1948 98),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4130⟩,⟨Z963,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3595,Z963⟩⟩,⟨⟨(R u23 Z320 23),Z1423,Z2598,(R Z3896 u8 8)⟩,⟨Z546,(R u34 Z1810 34),Z2932,Z3998⟩,⟨(R u95 Z753 95),(R (R Z2010 u111 111) u119 119),(R Z3229 u128 128),(R Z4154 u56 56)⟩,⟨(R (R Z1070 u87 87) u93 93),Z2311,Z3680,(R (R Z1070 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1265,Z2361,Z3764⟩,⟨(R Z402 u88 88),(R u29 Z1507 29),Z2682,Z3926⟩,⟨Z618,Z1880,Z2989,Z4044⟩,⟨(R (R Z826 u96 96) u112 112),(R u107 Z2094 107),Z3456,(R (R Z826 u96 96) u112 112)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1331 82),(R u63 Z2398 63),Z3816⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1666 1) 34),(R (R Z2748 u119 119) u125 125),Z3951⟩,⟨Z651,(R u34 Z1910 34),Z3017,Z4107⟩,⟨(R u82 Z909 82),(R u98 Z2148 98),Z3540,(R u82 Z909 82)⟩⟩,⟨⟨Z276,(R u95 Z1379 95),(R Z2538 u97 97),Z3873⟩,⟨Z517,Z1779,Z2804,Z3975⟩,⟨Z719,Z1958,Z3196,Z4142⟩,⟨(R u82 Z998 82),(R u48 Z2240 48),Z3615,(R u82 Z998 82)⟩⟩,⟨⟨Z333,Z1430,(R (R Z2619 u55 55) u59 59),(R Z3904 u8 8)⟩,⟨(R u107 Z554 107),(R u98 Z1829 98),(R (R Z2938 u59 59) u61 61),Z4006⟩,⟨(R u95 Z767 95),Z2040,Z3319,(R Z4158 u56 56)⟩,⟨(R u82 Z1119 82),(R (R Z2325 u111 111) u125 125),Z3688,(R u82 Z1119 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u24 (R u23 Z1135 23) 24),(R u48 Z2330 48),Z3726⟩,⟨(R Z349 u87 87),(R u29 Z1453 29),(R (R Z2642 u119 119) u123 123),(R Z3912 u8 8)⟩,⟨Z581,Z1852,(R (R Z2961 u123 123) u125 125),Z4011⟩,⟨(R u32 Z783 32),Z2053,Z3333,(R Z4163 u56 56)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1290 18),Z2374,Z3787⟩,⟨(R u1 Z408 1),Z1546,Z2697,Z3935⟩,⟨(R u29 Z630 29),Z1888,Z2995,Z4049⟩,⟨(R u18 (R u1 Z840 1) 18),Z2109,Z3465,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1344,(R (R u48 Z2456 48) u64 64),Z3835⟩,⟨Z460,(R u98 Z1735 98),(R (R Z2779 u22 22) u56 56),Z3958⟩,⟨(R Z667 u93 93),(R u34 Z1924 34),Z3091,Z4112⟩,⟨Z917,(R u98 Z2163 98),Z3574,Z917⟩⟩,⟨⟨Z300,(R u32 Z1400 32),(R u34 (R u18 Z2561 18) 34),Z3881⟩,⟨(R Z536 u43 43),Z1791,(R (R Z2908 u88 88) u119 119),Z3980⟩,⟨Z724,(R Z1983 u55 55),Z3220,Z4147⟩,⟨(R u82 Z1012 82),Z2281,Z3632,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u29 Z1236 29),Z2339,Z3747⟩,⟨Z380,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2655,(R Z3916 u8 8)⟩,⟨Z605,Z1866,Z2968,Z4015⟩,⟨(R u48 Z790 48),(R Z2063 u112 112),Z3341,Z4167⟩⟩,⟨⟨Z184,(R u18 Z1306 18),(R Z2378 u112 112),Z3800⟩,⟨(R u1 Z421 1),(R (R u95 (R (R Z1600 u87 87) u93 93) 95) u96 96),(R (R Z2721 u55 55) u61 61),Z3939⟩,⟨(R u29 Z634 29),Z1898,Z3003,Z4093⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2122 34),Z3491,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1367 u31 31) u59 59),Z2488,Z3849⟩,⟨Z497,(R u98 Z1740 98),Z2787,Z3962⟩,⟨Z694,(R u98 Z1942 98),(R (R Z3096 u59 59) u64 64),Z4127⟩,⟨Z937,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3582,Z937⟩⟩,⟨⟨(R u23 Z317 23),(R u32 Z1407 32),(R u98 (R u82 Z2587 82) 98),Z3885⟩,⟨Z543,(R u34 Z1800 34),Z2912,Z3993⟩,⟨(R Z748 u31 31),(R Z2006 u111 111),(R (R Z3225 u125 125) u128 128),Z4151⟩,⟨(R u29 (R u23 Z1038 23) 29),(R Z2300 u61 61),Z3661,(R u29 (R u23 Z1038 23) 29)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u29 Z1248 29),(R u48 Z2344 48),Z3760⟩,⟨Z394,(R u32 (R u29 Z1501 29) 32),Z2679,Z3920⟩,⟨(R Z615 u108 108),Z1874,Z2977,Z4040⟩,⟨Z805,(R Z2088 u43 43),Z3441,Z805⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1325 82),(R u63 (R u48 Z2390 48) 63),Z3809⟩,⟨(R u65 Z441 65),(R u32 (R u24 Z1623 24) 32),Z2732,Z3944⟩,⟨Z645,(R Z1903 u97 97),Z3013,Z4101⟩,⟨(R u82 Z903 82),(R u34 Z2132 34),Z3500,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u95 Z1372 95),Z2513,Z3861⟩,⟨(R Z510 u66 66),Z1765,Z2794,Z3971⟩,⟨Z715,(R u98 Z1949 98),(R (R Z3121 u108 108) u123 123),Z4131⟩,⟨(R Z964 u87 87),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3596,(R Z964 u87 87)⟩⟩,⟨⟨Z328,Z1424,Z2610,(R Z3897 u8 8)⟩,⟨(R u107 Z547 107),(R u34 Z1813 34),(R (R Z2933 u59 59) u61 61),Z4003⟩,⟨(R u95 Z756 95),Z2011,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4155⟩,⟨(R (R Z1071 u87 87) u93 93),Z2320,Z3682,(R (R Z1071 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1271,Z2362,Z3765⟩,⟨(R Z403 u88 88),(R u29 Z1510 29),Z2690,Z3928⟩,⟨(R u29 Z621 29),Z1881,Z2990,Z4045⟩,⟨Z830,Z2096,Z3458,Z830⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1332 82),(R u63 Z2402 63),Z3817⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1668 1) 34),(R (R Z2750 u119 119) u125 125),Z3953⟩,⟨Z653,(R u34 Z1911 34),Z3071,Z4108⟩,⟨(R u82 Z910 82),(R u98 Z2151 98),Z3543,(R u82 Z910 82)⟩⟩,⟨⟨Z277,(R u95 Z1384 95),(R Z2539 u97 97),Z3874⟩,⟨Z518,(R u107 Z1780 107),Z2805,Z3976⟩,⟨Z720,Z1959,(R (R Z3198 u61 61) u64 64),Z4143⟩,⟨(R u82 Z999 82),(R u48 Z2241 48),Z3616,(R u82 Z999 82)⟩⟩,⟨⟨Z335,Z1436,(R (R Z2620 u55 55) u59 59),(R Z3906 u8 8)⟩,⟨(R u107 Z556 107),(R u98 Z1837 98),Z2946,Z4007⟩,⟨(R Z772 u111 111),Z2041,Z3323,Z4159⟩,⟨(R u82 Z1120 82),(R (R Z2326 u111 111) u125 125),Z3697,(R u82 Z1120 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
