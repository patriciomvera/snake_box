import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s1871611 : Store4 := (node (node (node (node (node (lf 548871) (lf 828762948696850582) (lf 15772442795) (lf 14362722390)) (node (lf 7600842263877932630150) (lf 127008023060679) (lf 136905574121656) (lf 15369617486)) (node (lf 14832345243) (lf 14295916693) (lf 3539291) (lf 14832345243)) (node (lf 102815948431499) (lf 121510733455517) (lf 138548129792016) (lf 102815948431499))) (node (node (lf 2617368583) (lf 1116994424494424216) (lf 1925351) (lf 14631223386)) (node (lf 46731190542357) (lf 14564270217) (lf 3260675) (lf 138552827412566)) (node (lf 15100780697) (lf 118761685926038) (lf 3391851) (lf 15100780697)) (node (lf 15906349229) (lf 1843297) (lf 136349643374616) (lf 15906349229))) (node (node (lf 900812294652559497) (lf 139100906021045) (lf 134706483716307) (lf 1876154)) (node (lf 12282159239) (lf 14832738507) (lf 3326247) (lf 138553498501216)) (node (lf 1417385) (lf 136904298930389) (lf 3375481) (lf 1417385)) (node (lf 97318524493969) (lf 1908965) (lf 128653330300956) (lf 97318524493969))) (node (node (lf 95117487743115) (lf 1859779) (lf 139104664576181) (lf 1597541)) (node (lf 12550643867) (lf 63228026216531) (lf 3359055) (lf 133056611369066)) (node (lf 6715398561535624495238) (lf 120960977551514) (lf 10939924496) (lf 6715398561535624495238)) (node (lf 8929043885775664726162) (lf 1908841) (lf 14631067738) (lf 8929043885775664726162)))) (node (node (node (lf 1138823) (lf 100617260679318) (lf 68727060930637) (lf 1876142)) (node (lf 3422740499) (lf 118211393151111) (lf 2072701) (lf 133054732320846)) (node (lf 8117414155484147122316) (lf 16443482325) (lf 3440993) (lf 8117414155484147122316)) (node (lf 129205167022219) (lf 139103322218709) (lf 12483493912) (lf 129205167022219))) (node (node (lf 11208351879) (lf 102816351084699) (lf 1892527) (lf 15704965226)) (node (lf 1237015) (lf 50033081294923) (lf 3482023) (lf 126458467762266)) (node (lf 319523) (lf 66526963769431) (lf 3539307) (lf 319523)) (node (lf 11879702671) (lf 1859683) (lf 11678220316) (lf 11879702671))) (node (node (lf 5033385995) (lf 1135011022027194524) (lf 134156727894194) (lf 16241868914)) (node (lf 1253401) (lf 1695823) (lf 3195187) (lf 15705350250)) (node (lf 1876141) (lf 9150562459341049888920) (lf 3506553) (lf 1876141)) (node (lf 1080961229026295952) (lf 1612345848116297798) (lf 1425443) (lf 1080961229026295952))) (node (node (lf 1171471) (lf 1745091) (lf 9150688575524852891828) (lf 15704342595)) (node (lf 120409073885339) (lf 133605361377491) (lf 3490127) (lf 136355548954736)) (node (lf 12416524455) (lf 53332555816989) (lf 9664225296) (lf 12416524455)) (node (lf 12685058227) (lf 66528037642281) (lf 15436374118) (lf 12685058227)))) (node (node (node (lf 1204363) (lf 101717107974297) (lf 139104127639725) (lf 16241770610)) (node (lf 12013723795) (lf 8486430125394151096454) (lf 1711436585126035516) (lf 123159664394326)) (node (lf 10403111055) (lf 1540279456911474758) (lf 3359079) (lf 10403111055)) (node (lf 1417261) (lf 139103322218653) (lf 117657945423896) (lf 1417261))) (node (node (lf 13356032135) (lf 103366643761306) (lf 7584194665) (lf 16912924796)) (node (lf 100615582834835) (lf 120410282221707) (lf 3522841) (lf 136354072559706)) (node (lf 1368227) (lf 66526963769369) (lf 3482023) (lf 1368227)) (node (lf 11745419407) (lf 133606435250403) (lf 13087506460) (lf 11745419407))) (node (node (lf 10403045515) (lf 1597507) (lf 68727597867123) (lf 13826023502)) (node (lf 12416393367) (lf 6510207049) (lf 3375425) (lf 16644874360)) (node (lf 1324080283297005574) (lf 1558296054712647706) (lf 3391869) (lf 1324080283297005574)) (node (lf 102816619602099) (lf 15638257891) (lf 1523875) (lf 102816619602099))) (node (node (lf 96216999387271) (lf 1745101) (lf 1693419988130267224) (lf 16241942642)) (node (lf 14698111115) (lf 8929206034056162730178) (lf 3473751) (lf 14698111115)) (node (lf 15637815465) (lf 51133398229021) (lf 119856431841296) (lf 15637815465)) (node (lf 12416622741) (lf 136904835915945) (lf 16241680498) (lf 12416622741)))) (node (node (node (lf 1597587) (lf 136901614297241) (lf 1974507) (lf 1491011)) (node (lf 14161436819) (lf 14564270279) (lf 139104597278908) (lf 128657222615126)) (node (lf 1843357) (lf 119311441748167) (lf 3506535) (lf 1843357)) (node (lf 11611234445) (lf 8265136760400524181660) (lf 126454038577176) (lf 11611234445))) (node (node (lf 40133852274697) (lf 8389107741) (lf 1666395641519816786) (lf 14362820694)) (node (lf 118209782161559) (lf 8634004080183119200394) (lf 3309861) (lf 128657893703776)) (node (lf 10773348927599370633250) (lf 136904298930391) (lf 3473779) (lf 10773348927599370633250)) (node (lf 7583703081) (lf 827491) (lf 123155772080156) (lf 7583703081))) (node (node (lf 13624369291) (lf 811075) (lf 139104933028083) (lf 14631329882)) (node (lf 1269787) (lf 7584096273) (lf 3522881) (lf 133056342933606)) (node (lf 127005875314855) (lf 121510733373595) (lf 3383707) (lf 127005875314855)) (node (lf 133603213631667) (lf 15504007367) (lf 13825064995) (lf 133603213631667))) (node (node (lf 13892706443) (lf 1630279) (lf 136905641238745) (lf 16913031292)) (node (lf 1286173) (lf 8929206034056095482002) (lf 3391835) (lf 1286173)) (node (lf 8560118009301034123400) (lf 123709890977997) (lf 128652524994576) (lf 8560118009301034123400)) (node (lf 101717107957927) (lf 8855486620552901755048) (lf 1523886) (lf 101717107957927))))) (node (node (node (node (lf 548875) (lf 101167352135846) (lf 1062978719843958954) (lf 14631157850)) (node (lf 1187857) (lf 118210990497927) (lf 136905573990584) (lf 126457662455886)) (node (lf 121508719730843) (lf 14832836821) (lf 3318163) (lf 121508719730843)) (node (lf 129205167038635) (lf 139103053766861) (lf 85772107743256) (lf 129205167038635))) (node (node (lf 11208302727) (lf 103916399648939) (lf 1925327) (lf 15033876576)) (node (lf 954862087250813074) (lf 15638012041) (lf 3293443) (lf 123159932829786)) (node (lf 15100747921) (lf 118761685827734) (lf 3441003) (lf 15100747921)) (node (lf 8707709976289488486540) (lf 193520556802136) (lf 138548666662936) (lf 8707709976289488486540))) (node (node (lf 1138699) (lf 103916399599773) (lf 134706483585203) (lf 15436562534)) (node (lf 14429642887) (lf 15906480331) (lf 3162411) (lf 15435874405)) (node (lf 1482921) (lf 123709622493337) (lf 3408249) (lf 1482921)) (node (lf 132503030833297) (lf 1941733) (lf 131951865233436) (lf 132503030833297))) (node (node (lf 95118293049483) (lf 598083) (lf 139104933028053) (lf 1876163)) (node (lf 14698127515) (lf 63228026183699) (lf 3408207) (lf 136355146301546)) (node (lf 8486285992611741450374) (lf 120410617757850) (lf 11678122000) (lf 8486285992611741450374)) (node (lf 8929061900174174208146) (lf 66528037642343) (lf 15033720928) (lf 8929061900174174208146)))) (node (node (node (lf 1204359) (lf 1515577) (lf 68727060930605) (lf 15436464230)) (node (lf 3422773267) (lf 127008023044231) (lf 1711436585663037532) (lf 136353267253326)) (node (lf 1269911) (lf 14832803989) (lf 3490145) (lf 1269911)) (node (lf 8633913991695816810658) (lf 123709890928797) (lf 10201096216) (lf 8633913991695816810658))) (node (node (lf 13355835527) (lf 846779546229620890) (lf 1695919) (lf 16107618416)) (node (lf 47830433718291) (lf 58829979639883) (lf 3547567) (lf 128657491050586)) (node (lf 352291) (lf 53332287348761) (lf 3285391) (lf 352291)) (node (lf 96218744414351) (lf 63229100089443) (lf 12215091228) (lf 96218744414351))) (node (node (lf 9597722763) (lf 499769) (lf 134156727763122) (lf 16644522104)) (node (lf 48929945346069) (lf 1504245711217672206) (lf 3277107) (lf 16108003440)) (node (lf 1876149) (lf 9150593986187708924056) (lf 3187075) (lf 1876149)) (node (lf 1080961228892078224) (lf 1612345848116297766) (lf 1425571) (lf 1080961228892078224))) (node (node (lf 1215980696489771014) (lf 1679561) (lf 9298262528114529304756) (lf 15705071722)) (node (lf 12550627475) (lf 120410953375891) (lf 3359063) (lf 138554572243056)) (node (lf 11342766217) (lf 68725718605909) (lf 13087408144) (lf 11342766217)) (node (lf 12148170901) (lf 108807751488355205353373736) (lf 15704342563) (lf 12148170901)))) (node (node (node (lf 1335435) (lf 136901614297269) (lf 139104396091565) (lf 16644423800)) (node (lf 14161207443) (lf 8486466154191170060422) (lf 139104664395965) (lf 14362124374)) (node (lf 10335993998) (lf 1540279456911474710) (lf 3408231) (lf 10335993998)) (node (lf 7315234859) (lf 139103053717661) (lf 119856968712216) (lf 7315234859))) (node (node (lf 7305658333200028598407) (lf 102816283967642) (lf 1657386792527921200) (lf 1523779)) (node (lf 12282175639) (lf 120410416439435) (lf 3244315) (lf 138553095848026)) (node (lf 1400995) (lf 123709622509781) (lf 3359091) (lf 1400995)) (node (lf 792729753094504590) (lf 8634112179769926238370) (lf 113260167282716) (lf 792729753094504590))) (node (node (lf 11476787339) (lf 581699) (lf 66528306159669) (lf 14362001475)) (node (lf 14564139161) (lf 7584096335) (lf 3408193) (lf 16913309820)) (node (lf 100617059377319) (lf 1558296054712582170) (lf 3416479) (lf 100617059377319)) (node (lf 133602945179827) (lf 128108608643271) (lf 1597475) (lf 133602945179827))) (node (node (lf 11745239183) (lf 1876173) (lf 1693419988130267192) (lf 16643981379)) (node (lf 14698373275) (lf 8043744303020015894674) (lf 3490135) (lf 14698373275)) (node (lf 12416524425) (lf 68725718605853) (lf 123154966773776) (lf 12416524425)) (node (lf 16443187381) (lf 136905372803273) (lf 16644333688) (lf 16443187381)))) (node (node (node (lf 873787397950750854) (lf 833265998702641304) (lf 1974503) (lf 1597622)) (node (lf 7748434236364146507923) (lf 15638012103) (lf 139104060407996) (lf 131955757547606)) (node (lf 1253521) (lf 119311441748119) (lf 3309929) (lf 1253521)) (node (lf 15906218155) (lf 9298167940976811344028) (lf 128653061865496) (lf 15906218155))) (node (node (lf 92918464454791) (lf 68723570810909) (lf 1666395641519816754) (lf 14631256154)) (node (lf 12282159251) (lf 8634058123378647646346) (lf 3326245) (lf 131956428636256)) (node (lf 1384611) (lf 123709622509721) (lf 3506547) (lf 1384611)) (node (lf 7583703057) (lf 860261) (lf 10469810204) (lf 7583703057))) (node (node (lf 13624500363) (lf 1630403) (lf 136905641320661) (lf 15033172035)) (node (lf 50029725442067) (lf 1728595) (lf 3547567) (lf 136354877866086)) (node (lf 100617059360903) (lf 120960977617098) (lf 83572547584016) (lf 100617059360903)) (node (lf 133602945163411) (lf 15504007335) (lf 13825761358) (lf 133602945163411))) (node (node (lf 11745222791) (lf 56630687948871) (lf 136905641238713) (lf 117661569302606)) (node (lf 10478164998020038606868) (lf 14564368595) (lf 3440987) (lf 10478164998020038606868)) (node (lf 1400875) (lf 139103322218715) (lf 131951059927056) (lf 1400875)) (node (lf 101717107957911) (lf 1630362445917470794) (lf 1425475) (lf 101717107957911))))) (node (node (node (node (lf 548883) (lf 101167352135830) (lf 1941613) (lf 15033811040)) (node (lf 792713258540826760) (lf 127007083520135) (lf 1121530463204868280) (lf 128656685744206)) (node (lf 14832607389) (lf 16443449557) (lf 3375457) (lf 14832607389)) (node (lf 102816082649227) (lf 121510733389981) (lf 10939990040) (lf 102816082649227))) (node (node (lf 13355786375) (lf 103916399648923) (lf 1925295) (lf 1876150)) (node (lf 954862087519248530) (lf 1044953874296258696) (lf 3350935) (lf 14630559834)) (node (lf 123155772539024) (lf 118211594469526) (lf 3457387) (lf 123155772539024)) (node (lf 11879702699) (lf 15101305049) (lf 10469269532) (lf 11879702699))) (node (node (lf 1812062219) (lf 139100906021037) (lf 133605898215603) (lf 15704997994)) (node (lf 14429905047) (lf 15906611405) (lf 3309867) (lf 15436914790)) (node (lf 1876137) (lf 136904298930377) (lf 3424633) (lf 1876137)) (node (lf 132503030800529) (lf 2007269) (lf 133051376877596) (lf 132503030800529))) (node (node (lf 918820095555379338) (lf 11953940565911115726914) (lf 139104933028021) (lf 15435874371)) (node (lf 102814874558611) (lf 120410953392339) (lf 3440975) (lf 138554169589866)) (node (lf 7046766631) (lf 1810525) (lf 12214992912) (lf 7046766631)) (node (lf 7852171315) (lf 62129454243881) (lf 1335397) (lf 7852171315)))) (node (node (node (lf 1335431) (lf 3825541145) (lf 139104396091627) (lf 15704899690)) (node (lf 12013707411) (lf 8486466157489772093634) (lf 1711436585663037500) (lf 138552290541646)) (node (lf 1269903) (lf 16443416725) (lf 3514795) (lf 1269903)) (node (lf 8633859947400709554314) (lf 139103322218701) (lf 13087473688) (lf 8633859947400709554314))) (node (node (lf 11208417415) (lf 103366643826858) (lf 1080992568866095278) (lf 16241836146)) (node (lf 47830433718279) (lf 50033081278475) (lf 3383707) (lf 131956025983066)) (node (lf 417827) (lf 48934106505241) (lf 3441009) (lf 417827)) (node (lf 11745452199) (lf 106993846205060452603936802) (lf 12483526684) (lf 11745452199))) (node (node (lf 10403029131) (lf 499761) (lf 133605831098546) (lf 16912957564)) (node (lf 10330573028832560988180) (lf 13893165199) (lf 3309875) (lf 16241279077)) (node (lf 1026919682631073954) (lf 1794139) (lf 3219847) (lf 1026919682631073954)) (node (lf 1466419) (lf 1612345848116068390) (lf 1491107) (lf 1466419))) (node (node (lf 9731956875) (lf 1745097) (lf 9298276040562678857908) (lf 16107044931)) (node (lf 14698111123) (lf 133605092909203) (lf 3408215) (lf 136355683172466)) (node (lf 15637749927) (lf 51133398294557) (lf 113259361976336) (lf 15637749927)) (node (lf 16443154611) (lf 136905372803303) (lf 15704809578) (lf 16443154611)))) (node (node (node (lf 1597579) (lf 101717107875993) (lf 139104127393965) (lf 16912859260)) (node (lf 12013756563) (lf 8486466157489704943750) (lf 139104597410012) (lf 15369683030)) (node (lf 1286297) (lf 1540279456911376406) (lf 3424615) (lf 1286297)) (node (lf 11879686315) (lf 139103053652125) (lf 123155503644696) (lf 11879686315))) (node (node (lf 1122313) (lf 1548349) (lf 132506990739632) (lf 1597626)) (node (lf 14429659287) (lf 129207314768011) (lf 3522845) (lf 15369764960)) (node (lf 1466531) (lf 136903762043093) (lf 3391859) (lf 1466531)) (node (lf 1450033) (lf 8929260084949279064226) (lf 117658213859356) (lf 1450033))) (node (node (lf 13624270987) (lf 614467) (lf 68727329415221) (lf 14362894422)) (node (lf 119309428007049) (lf 6510206993) (lf 3440961) (lf 128658296356966)) (node (lf 96218610196615) (lf 1558295504352788506) (lf 3441021) (lf 96218610196615)) (node (lf 133603213615283) (lf 15638257863) (lf 1335363) (lf 133603213615283))) (node (node (lf 13892722831) (lf 1876181) (lf 1693419988130136120) (lf 16644595832)) (node (lf 120409073868939) (lf 8929188018558074372242) (lf 3539287) (lf 120409073868939)) (node (lf 15637881001) (lf 68725987057693) (lf 15369109520) (lf 15637881001)) (node (lf 12685058197) (lf 136905372803241) (lf 16912769148) (lf 12685058197)))) (node (node (node (lf 1105927) (lf 1116994424628740248) (lf 1974479) (lf 13825917006)) (node (lf 15944596496403) (lf 13490512009) (lf 3162371) (lf 133055269191766)) (node (lf 1843353) (lf 119311441649815) (lf 3342697) (lf 1843353)) (node (lf 12685025453) (lf 9298167940976811278492) (lf 131951596797976) (lf 12685025453))) (node (node (lf 756688309946753158) (lf 68723570745373) (lf 1666395641519685682) (lf 15033909344)) (node (lf 14429642899) (lf 8634058124478159274122) (lf 3211559) (lf 133055940280416)) (node (lf 1417379) (lf 136903762043081) (lf 3539315) (lf 1417379)) (node (lf 97318524526737) (lf 958565) (lf 15369207836) (lf 97318524526737))) (node (node (lf 15944059559947) (lf 1663171) (lf 136905641320629) (lf 15033983072)) (node (lf 1270030489893355530) (lf 63228026200147) (lf 3178821) (lf 138553901154406)) (node (lf 127005875364007) (lf 990912328639266970) (lf 85771570872336) (lf 127005875364007)) (node (lf 133603213598867) (lf 15503777959) (lf 14362632278) (lf 133603213598867))) (node (node (lf 13892706439) (lf 118211393167559) (lf 136905641107641) (lf 119860592590926)) (node (lf 10478164998020038606860) (lf 14832804051) (lf 3473755) (lf 10478164998020038606860)) (node (lf 1342096881098178570) (lf 123709890977949) (lf 133050571571216) (lf 1342096881098178570)) (node (lf 101717107859607) (lf 1630362445917274154) (lf 1597614) (lf 101717107859607))))) (node (node (node (node (lf 9518817198302440800262) (lf 101167352037526) (lf 68727060930667) (lf 1425509)) (node (lf 1812127763) (lf 127008023109831) (lf 136904768684216) (lf 131955220676686)) (node (lf 121508719730837) (lf 14564368533) (lf 3408225) (lf 121508719730837)) (node (lf 129205167055019) (lf 139103053766813) (lf 11678187544) (lf 129205167055019))) (node (node (lf 10134610055) (lf 103916399583387) (lf 1892559) (lf 15436529766)) (node (lf 954862087519273109) (lf 1663051) (lf 3449251) (lf 15369715802)) (node (lf 1335331) (lf 1777753) (lf 3506539) (lf 1335331)) (node (lf 11879702695) (lf 15101296856) (lf 10940022812) (lf 11879702695))) (node (node (lf 2885804043) (lf 139100906021021) (lf 134156727894226) (lf 16107651184)) (node (lf 118209782145159) (lf 1062970472097464460) (lf 3162419) (lf 15704342629)) (node (lf 1482925) (lf 8265118743802991411352) (lf 3449251) (lf 1482925)) (node (lf 1080961229026328720) (lf 1892455) (lf 138548935098396) (lf 1080961229026328720))) (node (node (lf 918828891648401546) (lf 1646787) (lf 9298276040563618513076) (lf 15436636262)) (node (lf 102814874558603) (lf 133605092925651) (lf 3457359) (lf 133057014022256)) (node (lf 7046832169) (lf 68725987057755) (lf 12483428368) (lf 7046832169)) (node (lf 12416622771) (lf 66528037642313) (lf 15435874339) (lf 12416622771)))) (node (node (node (lf 1597575) (lf 8120639513) (lf 139104127639757) (lf 16107552880)) (node (lf 10403111059) (lf 7896134315035445444742) (lf 1711436585662906428) (lf 119861129461846)) (node (lf 1237135) (lf 1761367) (lf 3342691) (lf 1237135)) (node (lf 8633913990596238000266) (lf 123709890863261) (lf 113259898847256) (lf 8633913990596238000266))) (node (node (lf 13355901063) (lf 103366643826842) (lf 1974385) (lf 16644489336)) (node (lf 10268893331) (lf 129207314784459) (lf 3293455) (lf 133055537627226)) (node (lf 811043) (lf 66526426882073) (lf 3457393) (lf 811043)) (node (lf 11745452175) (lf 106994141352965631956762658) (lf 10469531676) (lf 11745452175))) (node (node (lf 13624254603) (lf 175925887434800) (lf 2007157) (lf 13825065027)) (node (lf 10330573028832560988168) (lf 113813011087502) (lf 3350935) (lf 16242221170)) (node (lf 1368103) (lf 1558296054712647754) (lf 3375485) (lf 1368103)) (node (lf 1378130076700524562) (lf 1612345298024710182) (lf 1523747) (lf 1378130076700524562))) (node (node (lf 9731956871) (lf 1876169) (lf 2039929) (lf 16107724912)) (node (lf 12550627467) (lf 133605361344659) (lf 3424599) (lf 12550627467)) (node (lf 12416589993) (lf 68725718605901) (lf 117657408552976) (lf 12416589993)) (node (lf 12685090997) (lf 136904835915977) (lf 16107462768) (lf 12685090997)))) (node (node (node (lf 1335443) (lf 136901614297257) (lf 8855504637150434525356) (lf 1523894)) (node (lf 14161240211) (lf 1646665) (lf 139104597409980) (lf 126458199326806)) (node (lf 1286289) (lf 1540278906820018198) (lf 3457383) (lf 1286289)) (node (lf 12684992683) (lf 9298167940976811344076) (lf 15369175064) (lf 12684992683))) (node (node (lf 13745036271623) (lf 8389107757) (lf 1990771) (lf 13825949774)) (node (lf 100615582834823) (lf 8043708269824413548682) (lf 3178789) (lf 126458870415456)) (node (lf 1859747) (lf 123709622509769) (lf 3424627) (lf 1859747)) (node (lf 3288670225) (lf 8929278099347788546210) (lf 119857237147676) (lf 3288670225))) (node (node (lf 11476885643) (lf 680003) (lf 68727597867061) (lf 14630469699)) (node (lf 7969822186296669536392) (lf 7583948817) (lf 3506497) (lf 131956831289446)) (node (lf 100616656707719) (lf 121510733439131) (lf 3539325) (lf 100616656707719)) (node (lf 102816619585683) (lf 15638257831) (lf 1597603) (lf 102816619585683))) (node (node (lf 11745222795) (lf 1026937276964864194) (lf 1693419987324829752) (lf 16912449603)) (node (lf 8043618171440365453450) (lf 8929206032956583854226) (lf 3359067) (lf 8043618171440365453450)) (node (lf 15637749897) (lf 123709890978005) (lf 126453501706256) (lf 15637749897)) (node (lf 16443220149) (lf 9150666052579048063176) (lf 1491118) (lf 16443220149)))) (node (node (node (lf 1543626759) (lf 1116994424628641944) (lf 1974447) (lf 14362787926)) (node (lf 29139004497941) (lf 15638143177) (lf 3227907) (lf 136353804124246)) (node (lf 1843345) (lf 118761685926086) (lf 3359083) (lf 1843345)) (node (lf 15906250925) (lf 9298154428528259072156) (lf 133051108442136) (lf 15906250925))) (node (node (lf 900812294652502150) (lf 103916399665309) (lf 1666395090623021106) (lf 1523813)) (node (lf 118209782145171) (lf 7315497035) (lf 3309863) (lf 136354475212896)) (node (lf 1482915) (lf 119311441666201) (lf 3252619) (lf 1482915)) (node (lf 132503030849709) (lf 1876195) (lf 126454307012636) (lf 132503030849709))) (node (node (lf 24740957921293) (lf 1728707) (lf 139104664576213) (lf 827459)) (node (lf 10537361547) (lf 63227623530515) (lf 3293509) (lf 131957099724906)) (node (lf 127005875298439) (lf 120960977617050) (lf 9663963152) (lf 127005875298439)) (node (lf 6863008549520194945170) (lf 1044962122311188646) (lf 14630469667) (lf 6863008549520194945170))) (node (node (lf 13892968591) (lf 113812943986823) (lf 136905574121688) (lf 123159127523406)) (node (lf 10537361549) (lf 16443416787) (lf 3490139) (lf 10537361549)) (node (lf 102816082665643) (lf 139103053766869) (lf 136349106503696) (lf 102816082665643)) (node (lf 100617327796375) (lf 1630361895557480490) (lf 13825851470) (lf 100617327796375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf22377c1bb0ac5 0x1442378c25304b2 0xcc42ce45118ab2 0x1362379c6e90d76) (w 0x151c2a244ab8956 0x15142a3852c89b3 0x18140c3863c8a5b 0x1bde2a385088deb)) (q (w 0xf8c23846f98a8a 0x1bf628885408df7 0x4e426f85030971 0x12a428b44b984ca) (w 0x81237fc3cf0a2f 0xb1c13b470182d2 0x4d40ee801a858f 0x131e2a584c68e07))) (q (q (w 0x11b2382c0c50225 0x14b4219470783e6 0x14b620383e308ee 0x125a0efc1e703bd) (w 0x141a384c1970336 0x6a385c5510aa6 0x1872386c6550bba 0x6a387c5f700fe)) (q (w 0x17dc30d85cd00ee 0x142e286850a8e23 0x13a2273c53109cd 0x156427b44e98a1a) (w 0x6a38ac5050e27 0x153a2f0c6590bc2 0x19e400d47178e26 0x197400d45f58bea)))) (q (q (q (w 0x174400d45e38bc6 0xe2413b45d18c6a 0x97c1ad465d871a 0xf1424a467984ba) (w 0x151c27747198786 0x13ae2ac84ea8e37 0x173630d85cd0035 0x9da38ec71b09c9)) (q (w 0x13ac28243838706 0x1c862a985508e3f 0x532391c07f0225 0x125a2eec6950bba) (w 0x12ea34ac3c3078a 0x120a252c139094a 0xf1422444bb88b2 0x1c9e02982328e4b))) (q (q (w 0x17fa394c0f30225 0x822395c07900ee 0x1782396c131026a 0x1cbe07980ef01d6) (w 0x3bc398c0770225 0x96c12f83248e67 0x1cde22c84488e6b 0x13e2270c55909c1)) (q (w 0x1ce627684f98aa6 0x116423f473b86a2 0x1cfe28b84f08e7b 0x7d418581070149) (w 0x7d612d8292820f 0x1aa2149c2b306b5 0x1852185c6d905c2 0x6a3a0c5a90472))))) (q (q (q (q (w 0x6a2e5c5cb0bfa 0x1d0e39a872d8e5a 0x176e32885db0035 0x2923a2c3ab0d71) (w 0xf1422340a583d6 0x4c40b141eb877e 0xf041e2848082c7 0x1d260eb82048e8f)) (q (w 0x12a4297474b8162 0x180419486128953 0x1b041b986a28a5f 0x156428f474d8b72) (w 0x87c0a1821c8a3f 0x87e2a38536843b 0x11da299c5590a65 0x129c2aa45378a82))) (q (q (w 0x8ba253c545091e 0x150a2a2c1e703de 0x152c24e45438e42 0x4e400384b7093b) (w 0x1d3e2a985348ab3 0x144a3a8c5330a81 0xf3c29ac5350aa6 0x3cc1af4753887e)) (q (w 0x1d5e228848e8eab 0xed23acc0a90225 0x1a1a1dac137077e 0xf8c23b475b85b2) (w 0xe0e1bf83828ebb 0x14923afc30508d1 0x7dc23447618a62 0x14823b1c49b092a)))) (q (q (q (w 0xbfc17a45218aa6 0x1d9e03a81248ecb 0xd8a3b4c3090935 0x11d23b5c25d04be) (w 0xdec1d3476d889e 0x1f403f85ca8edf 0x1dce377860e8ee3 0x29a3bac4070921)) (q (w 0x26e04d81f1060e 0xc8413e833304ed 0xbf41d340a7864a 0xba41b141f185f6) (w 0x14562a385148eef 0xe9a2a3c70102c5 0xde413b43198632 0xb401883248e03))) (q (q (w 0x1dee18182768ef3 0x1df60148031059d 0x9da3bfc0310645 0xc923c0c333066e) (w 0xd1413b47838512 0x1d463a88474868b 0xd7a3c2c1410441 0x7cc23547878582)) (q (w 0x1c023c4c47f090e 0xcbc23a470186ee 0x71a3c6c4510f17 0x86a0e3c1c90282) (w 0x5d41fc41c983ce 0x58a3c7c47f0906 0x151c104479182d2 0x16342c2801a8f27)))))) (q (q (q (q (q (w 0x12b42a784908b0b 0x1c24e84dc895b 0xe401b849d84ca 0x33406780a1013a) (w 0x10a421283b2806f 0x124c0fb846c8073 0x33609d801a8143 0x4ee23f83c50f11)) (q (w 0x8ca26ec1d90411 0x7dc124458d83b2 0xefc1d947898926 0xa3e14c828e8767) (w 0xe6e1cd82710739 0x111a1cec2d70c1d 0xdec24c47958612 0x11fc0ba84828f2f))) (q (q (w 0x1e1e3c383628f33 0x12723cdc1d90899 0xc8224ec2a9055a 0x16415c479d8672) (w 0x11a23cfc35f06b6 0x8ba3d0c1ed0886 0x12b427b47a381e6 0x101c1fd44ad869e)) (q (w 0x9414e803e89ef 0xd041a2402582e6 0x149429884fc868b 0x8b2292c3ff069e) (w 0xc92298c1ed03ee 0x1c541d14287850e 0xb642b147a586a2 0x6e60dc84328f4f)))) (q (q (q (w 0x6e23d4c1d90891 0xb4c30241b987d2 0x1eb616a85628f57 0xe8a3d7c2350461) (w 0x1632277c4ef0dee 0xcc41d146f78312 0x185412385a88f63 0xe8a3d9c36706d2)) (q (w 0x15462a885530a0e 0x13ca2a9c0790225 0x62438144f38a1a 0xc1418483a68f6b) (w 0xc7c01783208f6f 0x1ee4148831e8f73 0x1ef619c83a68f77 0x8143dfc02d02c5))) (q (q (w 0x50c3df47c18406 0xe9a0a1c203040a 0xbfc3c747bf858a 0x1f1616b85628f87) (w 0xc4a3e3c3e30791 0x8123e4c5090e36 0x7dc11747cb8126 0x1f3e1f6847e8f9b)) (q (w 0x12523e8c2ff08fd 0x11f410247d388b2 0x1f5e08f85628fab 0x1f6e30787d985ae) (w 0x1f761d3838f0e81 0xfe23efc7db0bfd 0x1eac30747e182da 0x2e41a547ab8bfe))))) (q (q (q (q (w 0x9923f1c31f064a 0x83c2c3426589be 0x11340f6846c89bf 0x5941f547e5888e) (w 0x1eea3f3c3c9079e 0x143427f47e98672 0x143607a836289ff 0x17da3f5c4190c1d)) (q (w 0x17da3f6c5f903b2 0x3cc2fc47ef818a 0x17fc20c87da8fe3 0x1f7424747f38846) (w 0x55c10447dd8a9e 0xed613083b48feb 0xeca046c08d0149 0x4d40f140a5826e))) (q (q (w 0x586098816083c7 0x11a2179c25f05e5 0xf1423543b3878a 0xede09b83b688d3) (w 0xa3214ac25b0529 0x4d40f0428d84b6 0xbde12f82f683c3 0x63a0c5c1330315)) (q (w 0x4cc0c6418f8266 0xade12e82b6831b 0xbd2178c25f05e1 0x97c17c42f584be) (w 0xa4612d829085f3 0x1c1a233c3c508cd 0xf14236446b878a 0xaee12e82ba88db)))) (q (q (q (w 0xae220bc3c3082d 0x97415e42b984ba 0xfde1e083f6857b 0x77a1fcc3c107f1) (w 0x1e43b841df826a 0x1d9612f87648e0f 0xe23afc3c50ebd 0x96c1474039826e)) (q (w 0x1dc61e287a0851f 0xfaa050c3090141 0x4b40e743bb8776 0x5460948150825b) (w 0xeba0bec12b02f9 0x4bc1d641cf825e 0x29e39a80a6875b 0x1a1d7c2550939))) (q (q (w 0x127c00343eb8946 0x1e2508006893b 0x12c209cc4b70271 0x136c25a449f89b6) (w 0x128e2a584c28943 0x1272258c54d0991 0x14ac003449d8a7e 0x12be28184ae800f)) (q (w 0x9921f5c50307d5 0x133c26042658a06 0x4c6098801a896b 0x6a09fc13f0035) (w 0x49c00d4137826e 0x4ce099801a824f 0x6a09ac1350035 0x175400d413d827a))))))) (q (q (q (q (q (q (w 0x13062f2801a896f 0x6a261c5e90035 0x17bc00d44c98be2 0x136e2d3801a899f) (w 0x6a281c5f30035 0x158400d452b8bda 0x36006814c8037 0x532009c0130299)) (q (w 0x175c0a64017802e 0x73e12c81ce829b 0x73a1d6c2590759 0xee41d641cf8772) (w 0x14fe13080a4875b 0xe21dbc3bf076d 0xbfc3b84039877e 0x2861e280a08a97))) (q (q (w 0x49a09bc261026d 0x94425b41278ba6 0x12de33084c084a3 0x130a0a6c6630299) (w 0x19c426444c18cce 0x132633784ce8987 0x140a267c5b109b5 0x19ac29544db8cea)) (q (w 0x6e2b5801a8a07 0x77a295c4f909c5 0x294223454d83f6 0x9dc3db87f30bfa) (w 0x9dc0f885fd0c12 0x58a0f8c5fd0c12 0xac14840238046 0x2943f684488ac3)))) (q (q (q (w 0xa4104456b8bfa 0x15ae3f9856a8b4f 0x174e009800d0269 0x11322eac41d0bfd) (w 0x175e2fe80a50fda 0x15c0c645e58fe6 0x8bc11681470bd3 0x17b632e80a108da)) (q (w 0x17be00580930f25 0x8bc2f8c1970491 0x1f722f9c0d90b1a 0x11742f983510e26) (w 0xe3c32e85ed0c2a 0x17e42fb83a706ca 0x113c30186090bfa 0x1794138844305b6))) (q (q (w 0x17b63f981f10ad6 0x8240f981690441 0x4741a4831b040a 0x65c0c645f38bee) (w 0x25c330c233045e 0xbcc2fc87718022 0x1fcc2f685f30672 0x179422181f104e2)) (q (w 0xfac266456b8ad6 0x3cc1588360899b 0x81401685cb0bcb 0x4741a4847d0406) (w 0x11241d385f90bee 0x1fcc2fe80a50fda 0xba40f8837904e2 0x1fcc2eb856b05de))))) (q (q (q (q (w 0x7c638e82ca814b 0x11322b5c2fd0f29 0xd522ebc44905fe 0x109c2ff45ed8e72) (w 0x12640d084168be7 0x1e56070822e8e3b 0x1e8606080bb026d 0x294213841b0fbd)) (q (w 0x1ede04982f2814b 0x17ca3eec0530319 0x342e545f38556 0x112a3efc013002e) (w 0xb5c2ff47f385b6 0x76c05d82048fef 0x1fee16d835e8ff3 0xeba3fec2ed0649))) (q (q (w 0x14ac1a742e385c6 0x47426f84728a57 0x1d04247855509b2 0x1844228838b06ca) (w 0x9dc1c48615014a 0x183c1f185fd0c12 0x106430644df8c16 0x29a3ffc4390756)) (q (w 0xb8430087bb0fde 0x123c2a785330ffe 0x184422882fd0e82 0x18541c5860b014a) (w 0xd941bb86030712 0x9dc181861309be 0xd3a053c5fd0c12 0x101c155848b0e2e)))) (q (q (q (w 0x1084213860d0bfe 0x18043f7832089bf 0x185422884df05c2 0x294308861306ca) (w 0x180c17e83030c1e 0x182413b838906ee 0x29c20d80a70bfa 0xc24181878e814f)) (q (w 0x29c2fe860904ee 0x101c15584ac89bf 0x109c30685ff095b 0x185417087410842) (w 0x18041ea831e8fff 0xd9426f847f0ffe 0xc2417e83890606 0x9dc1bb86030716))) (q (q (w 0x29430885fd0c12 0x146226fc60f014e 0x9ec1e4834f09fe 0x17fc1d587ff8556) (w 0xb8420c841d0c1a 0x180420e87e89003 0x184423f83e11002 0x180c17e8365014a)) (q (w 0x137c3e7860b06ee 0x182413b83090606 0xb2a053c0a70bfa 0x12ac127437789ce) (w 0x1f642ff44df8aae 0x1f3e05383a68aaf 0x1f6606080bb0b95 0x11d2400c2ff0931)))))) (q (q (q (q (q (w 0xdcc11c84a7894e 0x1d74305480388a2 0x105c26a842109b2 0x125411a81a1049e) (w 0x1bbc40186150932 0x4642d4820f023e 0xd0c18285870c1e 0x182413b87cf064e)) (q (w 0x184430980a70bfa 0x200c2d44343814a 0xcbc107811909ab 0x13c2377c11d0b0e) (w 0xeac18883fb0ec2 0x1d7617082ab04f6 0x183420d860b0baa 0x185424a8405081a))) (q (q (w 0x29430880a70dde 0xccc3008305064e 0x17f430482770f9e 0xd7a1a1c6130686) (w 0x9dc1d382fb0fe2 0x180c05385fd0c12 0x102425c40a78686 0xd043e743438816)) (q (w 0x29c2fe860904ee 0x102638e8494814f 0xeca205c0990bdd 0x87c27d44b983ee) (w 0x17be01583248bab 0x12e624a84b90935 0xc82377c6090fbd 0xe5413b471d816a)))) (q (q (q (w 0x101c24543938726 0xc7c04982f68f9f 0x46c2b147df8646 0xaac306480585aa) (w 0x11862308448900f 0x202602a82c30571 0x123a405c281063d 0x11443e745518aa2)) (q (w 0x23604680d68f9f 0x203611982450319 0x50a3e4c7c90745 0xc8a0a1c46d08d6) (w 0x7a40f0480f8516 0x204e11982311023 0x624073c0e70461 0x205e13d8310902b))) (q (q (w 0xd823b8c0990ee1 0x4404b88198572 0x80a40dc79f05ea 0x914377481d83b2) (w 0xe141c08276903f 0xe1614183228703 0x78a385c70b0921 0x2086104820703ce)) (q (w 0xcd619e833504ed 0x582407c0c7101d 0xf7c016816903fa 0x91424d41618646) (w 0x2540f048238822 0xed20f0c22d0462 0x128c0be48258842 0x75c10444a38272))))) (q (q (q (q (w 0x20a60fb8468904f 0xfc4415c217090d 0x9b413880a6905b 0xb7616e82e2905f) (w 0xb8e1d1871506a5 0x205a418c02f051d 0x1f54224481785c2 0x20ce0d084988fab)) (q (w 0x8ba41ac50b0a4d 0x104c24b483783b2 0x207e0f7881e9073 0x12e23e0c1d90f81) (w 0xe8a207c277081e 0x9b41cc44b98df2 0x20ee38381128df3 0x20f617680bf0641))) (q (q (w 0x116e173845b088d 0x4b241fc2ed0641 0xb6430744cb8996 0x210e17d82f69083) (w 0x105a422c4f30a75 0xb84189484784e2 0x212e17083109093 0xc5a426c703045d)) (q (w 0x103a427c34f0e72 0x1194241440f8cba 0x214e274852690a3 0x125a42ac09905e9) (w 0x1c2c1d14857833e 0xc14234470b86ea 0x216e0fb848090b3 0x4b242ec3750aa1)))) (q (q (q (w 0xeb421c843b05be 0x129409c850f098e 0x114425342df8686 0xfa41f382de8687) (w 0x11c437d823d0476 0x114424787cf0916 0x141c39085050a66 0x180211dc50909b2)) (q (w 0x24c098423d8656 0x30c08942df805a 0xf9e1448322875b 0x18aa1f4c1850461) (w 0xb5c2b2447185ae 0xb4c31144a78c3a 0x1f3e16a85648df7 0x217e2fb870f00e6))) (q (q (w 0x4ca430c1870465 0x8e4318486380ae 0x219e0c4823290cb 0x21a61c7838b04ed) (w 0x8ca435c0f306c5 0x1732436c23103d2 0x21be31280170026 0xe3c1c688650b55)) (q (w 0x21961b487a48b57 0x8c2437c00d10dd 0xb8439d4871848e 0xbec3db473b9096) (w 0x14de27585368f6f 0x1c561d18715069d 0x7c613d81f1102d 0x17b617085ed102d)))))))) (q (q (q (q (q (q (q (w 0x21ce07780eb0b99 0xf32312c62510dd 0xf8c1e6c4770dfa 0x3bc0c646fd841e) (w 0x254116486f845a 0x5cc02048758462 0xd7a06ac0d50083 0x14d421c48778706)) (q (w 0xc7c16f832290f3 0x14d629a843a90f7 0x67443ec1e90491 0x22060ff823290ff) (w 0x1e0c441c8430645 0x24409a48858512 0x222610c8124910f 0xc84445c2990521))) (q (q (w 0xb5c2b9488d864a 0x223e069834a8ae7 0xc8a409c1851025 0x2246144878305f6) (w 0x126424b82c50731 0x224e22482250733 0x14b244ac4050805 0xc8a296c331041e)) (q (w 0x20a244bc29f0536 0xac44548298926 0xfda445c3250642 0x2ec38643f7912e) (w 0x203411748998182 0xbd417e8360901b 0x304443489b8a1a 0x123244ec2070406)))) (q (q (q (w 0x200443b448d8a86 0xdfe3b5826d06fe 0x7d220ac4150935 0xa640fa45438536) (w 0x17402f855883eb 0x36c04e80fa80bb 0x36e1d5843a80bf 0x159a2acc4590f51)) (q (w 0x15b2400c63705ae 0xd8243bc2d905a6 0x86a157c2af06f2 0x9ec16540b5816a) (w 0x8c244fc6870dae 0x1e6c30848a181e6 0xfac26248a38bee 0x342e8417d82fa))) (q (q (w 0x8ca1f5c6410026 0xb4c36544c581e6 0x2296285853a8ba3 0x1e92453c3290f49) (w 0xb542b348a985c2 0x3bc11848ab8c6e 0xd5c17e82f6915b 0xdcc26f877486af)) (q (w 0x123423944df8472 0x56c05b820888e7 0x101c1f18472816f 0x11242eb846a88e7) (w 0x2bc075811288d7 0x123604a8208815f 0x11d2457c0d30e39 0x1fc0b144b98972))))) (q (q (q (q (w 0x65c11748b18052 0xb5438748b38466 0x22d621285f68e1f 0x1db245bc1ef0459) (w 0xb84453476d89b2 0x1bfe37f84fc914f 0xeca45cc24503c1 0x107c20b47698ed2)) (q (w 0x126424b818d058a 0x107c0c648bb8e12 0xc2424d819b082e 0x125245dc8bb04e2) (w 0xb5431b48339066 0x47403f85670c7a 0x22f62fc81130236 0x1dc245fc20903ae))) (q (q (w 0x1bba3b8c2330306 0x85410885f91166 0x2ba459c8bf03f2 0x11ca057c2330356) (w 0x15ec2bb857908a2 0x11ce2c0857d0afe 0x22f22bfc2d50c79 0x22fc0fc88b3015e)) (q (w 0x22ce03d8112815f 0x6c08e82d50bc5 0x1dc03987070bb6 0x22f6057811300f6) (w 0x4742b182d50c09 0x1c1c2ff88bf8236 0x17fa057c8bd015e 0x230630288bd8f5a)))) (q (q (q (w 0x44a057c0af0225 0x188a42fc0af10be 0x344057885f023a 0x217e0f388b6815f) (w 0xb5445bc42b0c39 0x474311811b0aca 0x5a40d948c38bee 0x1da423348c582de)) (q (w 0x1d6e16a875a88cf 0x1d6c2c0823908e5 0x170c16c855c88e7 0xda42e3447388e6) (w 0x137c351455d86ce 0x1b0435d86b90b72 0x1374233849708e6 0x18f2239c0b301e6))) (q (q (w 0x16e6323856705b2 0x6f408a811d08e6 0x10ac0da819d033e 0x107c0d984250852) (w 0x844057820b02b6 0x22aa239c8c30432 0x3ac45545c781de 0x6c16a85da8d83)) (q (w 0x178a2e3c5c70d82 0x1b0631e80ef01d6 0x10ac08d811d0b8e 0x1da616c85668b8f) (w 0x43405784730b8d 0x1db42254473815e 0xe8c308850903b2 0x22bc300852f05c2)))))) (q (q (q (q (q (w 0x864309820b05b6 0x18143f8860306d2 0x3842d488c3023a 0x17fa2e3c0af0bf2) (w 0x2014193852f07ce 0x18141b485c70f4a 0x3842e585a9023a 0x17e430180ef01d6)) (q (w 0x2bc06c84730fe2 0xf9e46180b30432 0x56c0d9841f0395 0x46c1f580ef0e86) (w 0x85410888af012e 0x190400b44738166 0x1ec3a1476d81d6 0xfac07780b308e6))) (q (q (w 0x11ce10882150eda 0x1a9c3678369114d 0x47436885bd0d6a 0x2cc0ad800d09ba) (w 0x177439686d18dde 0x3bc07980e108e6 0x534377876d07d6 0x84405780d907ce)) (q (w 0x230c05982150432 0x3cc07086d087cf 0x1db42ee813307d6 0x11ce02b80d9029a) (w 0x18141b4852f0f49 0x180c06c811d0b8e 0x5fc07085a901e6 0x86410a83e708e6)))) (q (q (q (w 0x85605788c30422 0x18f410cc11b0ed1 0x17e420f811d0c8e 0x34c43d4215842a) (w 0x8a409982090062 0x2cc39a805701d6 0x22bc17480f688e7 0x2c05b81e3022a)) (q (w 0x25c45740b78422 0x11cc2fc80b70e86 0x2cc1f38057042a 0x882057c0af1186) (w 0xa4205bc1250672 0x254104815d0856 0x25c19283210532 0x1e4a0f1c0c50e86))) (q (q (w 0x25410481e307ba 0x3143a18097064a 0x222c0ae808083c7 0x84614388b08103) (w 0x7cc10ac0390891 0xf7608f80b7050f 0x192c0de821307d5 0x21940928331010a)) (q (w 0x16b405785890742 0x1ef439e839e87cf 0x162414382208b13 0x225c17b83e70d82) (w 0x94148826b04da 0x36439a80af0646 0x14402680df0022 0x57444682db02d2))))) (q (q (q (q (w 0x18ec06281f90bf2 0x1b02012c1e301e2 0xbec43282f707ba 0x16b431d8025064e) (w 0x1cd4057888d05b6 0x3c406f801101b2 0x5740b480c503c6 0x17e421581f90bf2)) (q (w 0x19f416986ac804b 0xf76215888c850f 0x67c24b84df0c99 0xfac3228647033a) (w 0x223422185ad0c76 0x10a420f842b036a 0x17e446284250366 0x94104882103ce))) (q (q (w 0x14402b80df01e2 0x31410581e30022 0x2640d88208804b 0x1dc3a1807f1116) (w 0x960128705018a 0x15fa028c8010c8d 0x10a401240df8232 0x79c10440258bf2)) (q (w 0x2bc2fc822102b6 0x6cc212818e83c7 0x5bc0b485f900f6 0x78a1f3c0090282) (w 0x78e01283e7018a 0xc8c019833d01a9 0x5240cd82c687d7 0x10ac22d818f057a)))) (q (q (q (w 0x63e0d984250072 0xe422d82bd058d 0x72c0a4819f084a 0x38c07f8283031e) (w 0x1cd409283eb0202 0x38e03d81130012 0x3fe190847d088d 0x3dc08c811701c5)) (q (w 0x10ac01c80ff05d2 0x1ec4108113083e 0xf9c0f185f902b6 0x1cd401280090016) (w 0xf72012c0af018a 0x143c0e740e38852 0x9430b40ff894a 0x1cc03b801a804b))) (q (q (w 0x7bc115418f80f6 0x72e462821b03ce 0x31408585cd030a 0x63c01280af0186) (w 0x1de40188882839f 0xaf608f86fa83c7 0x107c2b2861d0c56 0xb4c2bd42c78856)) (q (w 0x1b2c16986b485d3 0x47c0de85d30d02 0xa0c3e182f687bb 0x15d405b83eb0642) (w 0x107c215822107ba 0x8a446281b30852 0x56c26e820903ce 0x38416387430e6a))))))) (q (q (q (q (q (q (w 0x73c08980ef01e6 0x73e01280af031e 0x75c10481ab0465 0x26e04d8320858f) (w 0xaac1d1883507fd 0x1e1c15c43dd86d2 0xb1c2b242b986c6 0x3ac05e811300e6)) (q (w 0x22ca0e7c025039e 0x6bc08942c78186 0x6141638133017a 0xddc27e43e7804a) (w 0x1d0a1bbc34f04f2 0x6430d83eb818a 0x940c282c707ce 0x3ac3a1887287cf))) (q (q (w 0x129620f847088b7 0x137e0e7842b0c3a 0x137c287c15b0411 0x8a4085818508b6) (w 0x3521f3c02507ce 0x35619180330542 0x1c42150c70f0c45 0x1c140e544df80f6)) (q (w 0x86a0e5c0ef00ee 0xf9c26f88c510be 0xbda26fc0af004a 0xa0c19083f90fa2) (w 0x2dc1108429083e 0x3cc07081d901aa 0x143c0ad885f118a 0x3143a1807b058e)))) (q (q (q (w 0x72c0e7808309be 0x137e057802507ce 0x209a2bac10d0461 0xa822bdc00b0102) (w 0xc842bd821d0672 0xf9c0e581cf0106 0x94075811300fe 0x1fe05784df017a)) (q (w 0x1fc041c0990465 0x941f384df01d6 0x18143d987a480ff 0xc8c19383390c06) (w 0x1d0c3bc803105b6 0x36407780f301d6 0x217c119822d0442 0x2bc012816903f2))) (q (q (w 0x72e03f85f7018a 0x1bbc12187bd0249 0x73e2fb80af042e 0x181419887b30685) (w 0x161c30a86030c22 0x8d4057820b0c26 0xe9c0578125048e 0xac3a1806d039e)) (q (w 0xbdc17d82fd0646 0x44c0f3882709ba 0x3141048025044a 0x1d8a0e7c07f0bee) (w 0x109c21083611012 0x5040a2824906f6 0xf5409d42a18442 0xce43778323048a))))) (q (q (q (q (w 0x79c26e82a1042e 0x17dc0578209044a 0xb3414d85608543 0x1bbc19182450276) (w 0x79c26e82170672 0x1e0209dc5f70412 0xd843b183a70586 0x5040a2824906f6)) (q (w 0x464150813b0442 0x8940f384dd0e6a 0x4ee2fb80af0412 0x314036806f0e85) (w 0xb0e452843c8543 0x1543a1807d1181 0x4ec092810506c2 0x44c15081cf05ca))) (q (q (w 0x3144138209044a 0x1fc2fb8025015e 0x134427082ca8277 0x180c2ff824f0be6) (w 0x106c21087730c1a 0x15403c850d0522 0x9e414c802b0e86 0xa8409d8321064a)) (q (w 0x8d4112811300d2 0x82401288270416 0x4ee03f85f7018a 0x73e01281cb0aea) (w 0x137441383570631 0x1842166c5f7018a 0x184c30a860309aa 0xc9c1d2875f0932)))) (q (q (q (w 0xa2c16683210fd2 0x1d0c06a82890506 0x46408f80ef01e6 0x1cd410581cf0e0a) (w 0x79c012882709ba 0x1fc2fb80c50412 0xb7206ac1cb0276 0x1414389835305a2)) (q (w 0x181443283690746 0x180c30885ff0b52 0x1e0c19386070b92 0x18320e7c01d0642) (w 0x10fc1d582d30fd6 0xda41a884fb043e 0x18442ff85a90c0a 0x2244407860b0c06))) (q (q (w 0x73c16d82f705f6 0x3bc07980e10e86 0x209c26e870501b2 0x72c10481cd004a) (w 0x35403f85f7018a 0x12c0848124839f 0xc8c015874301de 0x31417d830105fa)) (q (w 0x1d0a025c2f70542 0x12c192802b115a 0x4ec06a81cf1142 0x940e584dd104e) (w 0x1fc2fb80c5015e 0x14c01587428097 0x1d0c3bc820881ab 0x35438280ef0452)))))) (q (q (q (q (q (w 0x2020e5c0c5064a 0x44c0b48211022e 0x3ac0eb88270136 0x3140e5800b0022) (w 0x1dc42a286ee8103 0x209c0b485f703ae 0x12c04080c501d6 0x2bc012807f0bee)) (q (w 0x6641c081088137 0x1bbc05b833d0292 0xb0a0ccc0af0442 0x185430983a308a2) (w 0xd941c386f50c22 0xd2c13580670212 0x19e0c683270232 0x19c09282af0f01))) (q (q (w 0x5040a28217031a 0x7340f380a30332 0x1374104813b05ee 0x1d0c191802905f6) (w 0x44c02982a101aa 0x20416d80c50e6a 0x9403f85f70096 0x1122033c09b015e)) (q (w 0x51c0f9818d0802 0x14fa051c0af0442 0x84c3ea86ef0306 0xc8c17d82f70146) (w 0x8240af81690062 0x3bc07982290e86 0x12c040809b00ce 0x9405785f7018a)))) (q (q (q (w 0x14ac165402580fe 0x16dc1ba86b28097 0x11442be40678aba 0x106c29f407f8b02) (w 0x116424b40818832 0x28e27788488137 0x217a06ac7f70ac5 0xb1420b413b834a)) (q (w 0x72e22787f28333 0x73e33f85730d75 0x15b2108c2d70cf9 0x73c144c75b05d2) (w 0x9ac136839e839f 0x19e033874c8517 0x66624b81990931 0x7040aa80710365))) (q (q (w 0x120c14f87e080e3 0x1f8424342af8902 0xabc234830504da 0xb361f184328587) (w 0xd4a168c3f30869 0x3a41af42dd8556 0xc0643c83c885d3 0xbdc3ef800b0521)) (q (w 0x4e626381388633 0x9da1a1c3650935 0xb84427435387de 0xe06297860486af) (w 0xf9e2c2832f09b5 0x1ec060815b0065 0x10ce098889c8067 0x131e194832f0b29))))) (q (q (q (q (w 0x131c2d0832b0d7d 0x1a441988590898f 0x1c32263c4c70d3e 0xac41ae44d58e86) (w 0xcac2cd435d86f2 0x211421f43798d72 0x135226fc2e11092 0x31438280ef01d6)) (q (w 0xc7c14d848689c3 0x143605d874889df 0xaac1d586ff06a9 0x14ac212866a8a57) (w 0x19c426082e104f6 0x1944439879b02ba 0x4dc386825f0856 0x1cbc075845b0262))) (q (q (w 0x116e0a780d901de 0x10ac2ed455d8226 0x8c40c288868ac3 0x9841db456d845e) (w 0xe61308038876f 0x1eda16fc25f05bd 0xc24414431b8636 0x15d606288988ae7)) (q (w 0x143a2bdc0170ba5 0xcf4277450f818e 0x13be33c879e867b 0x5f22bfc1eb0fc9) (w 0x9d41bf417d8256 0xabe3a382ae86ff 0x206a05bc0d3016d 0x5342bd40d38cf2)))) (q (q (q (w 0x162600888128af7 0x79409680490999 0xd441a78087015a 0xb84424843f0872) (w 0xd6415d40498756 0x11b4224408780b2 0x9c2f742bb8bae 0x11b6170886486b3)) (q (w 0x17e2266c0690eb1 0x7a41024591883e 0x168614883228b2b 0xaba2e3c027040d) (w 0x76c10445d382ba 0x2ec09945ef8176 0x186e03d84c88be7 0x9ec1f185370629))) (q (q (w 0x18761ed84488a6f 0x4c2360c3ed0901 0xb8a368c89d02b6 0xf8c37642e386d2) (w 0x123408946ed8db2 0x6a605d81a9034e 0x3c38685750e69 0x1a7422886a0891b)) (q (w 0x1bee15583fe8deb 0xfa37fc0250409 0x23c117403f8546 0x1c3e05c82048547) (w 0x10e2235c1d908d5 0x119c41c471185c2 0xe3c3c0472d8826 0x6cc0fc822c8e7b))))))))) (q (q (q (q (q (q (q (q (w 0x15f416b86888e93 0x4c00b81368e9b 0x15ea3acc3bf001a 0x5c098475b83a2) (w 0x1db617f84688ed3 0x1dc637584510dcd 0x1f1a3c1c345074d 0x27c02e47878756)) (q (w 0x17607e80fb013a 0x8cc11882430eb5 0x27e4128402813b 0x8b207ec23b0745) (w 0x394115479f83b2 0x207401682048f6f 0x1d6c10247c383b2 0x125a016c02d02ae))) (q (q (w 0xa643bd446788ce 0x1cd619083250e6a 0xeca3bdc32f1091 0x1f460cc8467108e) (w 0x10f22e3c0290b8d 0x74423447e1908a 0x14d41e547e583b2 0x1fae17087fe8a6b)) (q (w 0x80a3f9c0bf0409 0x13ac42447f782ba 0x81c0ac875a8fff 0x72c2474801840a) (w 0x216424341cb86a2 0x85c3ac48058902 0xbfc3dc48098426 0x8ba234c85908d2)))) (q (q (q (w 0x1f343d4480f8482 0x15c02d87768f9b 0x2ec06085848eef 0x5c00681329027) (w 0x4c00685da9037 0x1faa410c681002e 0xaac35147eb8756 0xda42f048258cfe)) (q (w 0x1302414c4cf0bc6 0x1b140098017001a 0x7560ea8460906b 0x1b42423c1830f3d) (w 0xf0423f48658176 0x9a42bf4879878a 0x112a448c26104be 0x10040c6489983b2))) (q (q (w 0x51c3c248a58072 0x114422b80fe8f0b 0x4e609c812c81ff 0x44a22bc0af0f09) (w 0x175c17948a781b2 0xb5c2b748ab889a 0x1c8427c81ca915f 0x22c620f869a8397)) (q (w 0xf7a460c2d70cf5 0x125a461c421076e 0x10fa463c1f303de 0x74c23048c98756) (w 0x7a40f7820283a7 0x11863af83a683d3 0x39a3afc87f0461 0xb6437540e7830a))))) (q (q (q (q (w 0x8bc2f882329197 0x94c12b83168be3 0x16ce11c85b2919b 0x120a467c3090fc9) (w 0xa7c1a348d18ae6 0x234e24184810606 0x206a46ac3670145 0x15ea40dc14d0026)) (q (w 0x182a0e1c1c3038a 0x180c2ff8611102e 0x1bac1b386ac91af 0x16041b3857091b3) (w 0x170c11c86ea91b7 0xfb61f6848691bb 0x237e009875b101d 0xa42470c1ed0af5))) (q (q (w 0x91442348e38012 0x23963f28482908f 0x37624e84b301b9 0xf3a24ec2d30c8d) (w 0x5c26444b384f6 0x8a473c013001a 0xd9c355402382d6 0xb0424d48e98dca)) (q (w 0x9ec1d5875291d7 0x23b638b848a8ea7 0x23605c808d0e1d 0x239a387c8410ac5) (w 0xcc434548418d96 0x1bce37982d30b1e 0x2362428c21310a1 0xe8a46cc8db05b2)))) (q (q (q (w 0x2082379c3a10de6 0xcac2cc48db85a6 0x23be070823091cf 0x177c356823b0d5d) (w 0x195c35885b70d66 0x1a7c37a848e8477 0x235437345b78d42 0x21522efc6eb0d5a)) (q (w 0xe1c174822f06fe 0xc4446437f81d2 0x2121c3c207064a 0x31c09b485580c2) (w 0x343b448f1817e 0xd2a0a6c013029a 0x1da619083250532 0xbe017831d051d))) (q (q (w 0x160218ec7750d59 0xde434c45819196 0x10cc0af889c86f3 0x1764024867c9197) (w 0x9ec34286890b1e 0x1f2418a88cd0616 0x21e16080868093 0x1bfa01fc177007d)) (q (w 0x22dc2fb4177818a 0x1bfe05988128bb3 0x1382246c0150919 0x24415144e1861e) (w 0x1f360e887cc8547 0x1cb22cac1ef0b29 0x4ac251472d828e 0x3fe09780fe8947)))))) (q (q (q (q (q (w 0xb0a1bfc24706fd 0x1a9411d42c38e8e 0x123600c848c8477 0x226a07fc3bd01fd) (w 0x177c34d481380aa 0x6e16c801a8bbf 0x20622f9c0c10be5 0xae417a82fd04e2)) (q (w 0x3cc0f184e09033 0x220a086c0c5021a 0x130a0f1c3590056 0x1cbc414870d1152) (w 0xd6607780d90742 0x7c2414c3ab0981 0x209633f86a3104a 0x15ba441c0111025))) (q (q (w 0xeac26f456f9182 0x27c21182b69153 0x212413d86a8856f 0x233432948b7862a) (w 0x1a64197859a9183 0x1c8402485b691e7 0x141c27587130a66 0x4d2024c6f30a0a)) (q (w 0xb643b8453383ae 0x1fe46c84b900fe 0x1662003c0070995 0x217216cc697065e) (w 0x185430285a908a2 0x10ac31b44b98c22 0x1dc27044cb85a6 0x75c10386d102b6)))) (q (q (q (w 0x12340628177004a 0x9a43f145b7861e 0x10ac345426984b6 0x1dc640582768de7) (w 0x1bca3f1c56b0afd 0x75c3f946f385a6 0x3f61ba80fc8fe7 0x9a6133825f04d1)) (q (w 0x2fc22583050ed1 0xc16176883d03b6 0xdd607781170ebd 0x12e23afc20f0b09) (w 0xe8438781170e82 0x5ae0b581628973 0x202e1d084c70971 0x164a46cc0bb104d))) (q (q (w 0xd9c47486a90a5a 0x10ac0da80490b02 0x7fc11a84250366 0xe8426382330462) (w 0x44c05485df0152 0x1d7c0c2807701de 0x202c1d084c700fe 0x226c15988768093)) (q (w 0x1fe024801b01e6 0x132444d82b30511 0x12602480f300fe 0x92c2d187570b3d) (w 0x2124376407f841e 0x1fc23a84770dea 0x8ec275872109b2 0xe8c28285070a12))))) (q (q (q (q (w 0x44c054811700ce 0xd6203fc3a1098e 0x2a42ef423b81c2 0x131c11d811300fe) (w 0xdd40d9407f8742 0x44c0c2823303fe 0x1dac368824b80e6 0x124039807f01e6)) (q (w 0x33411043599016 0x3cc2a2824b0ed6 0xd64024807300fe 0x1cc14440499016) (w 0x2ec07581130e46 0x16b2024c80b0092 0x19242dc80fd022e 0x191c31f86330b9e))) (q (q (w 0x1241d084c70c9a 0x14fc3e682488093 0x163437b822f0302 0x1fe0ec80ef022e) (w 0x1fe405d879109b9 0x124387807f0b96 0x20740d6853080ff 0xe410a846b0576)) (q (w 0xaea10ac89103b2 0x76437b853f0f9a 0x7642a384dc8497 0x12410a807e8513) (w 0x17e426586468093 0xad4159842c80ff 0x126024807e86b3 0x16dc2c383310971)))) (q (q (q (w 0x2fc3c943758092 0x3143c940bf83ae 0x1241ba81d9042a 0x46c387404980fe) (w 0x3f408a84ce80ff 0x12dc09382510bea 0x2cc28687330986 0x132207ec07f015e)) (q (w 0x2cc1bac50d0e66 0x1fc07e8475815e 0x1ccc26a40fd8092 0xca403f80b30a1a) (w 0x3f602480af01fa 0x2c43a58791104d 0x12e605c84d4896f 0x224409b846b0865))) (q (q (w 0x854059828888d7 0x191a07ec04901fa 0x12607e80490432 0x3f60eb8547104d) (w 0x866089806d0b96 0xc4c07787fb0c05 0x141605487d90ef6 0x44c3f880eb0475)) (q (w 0xd9427086010a0a 0x142c2ff87b100ea 0x15042a482d309d6 0x161c107870f08ee) (w 0x1d630583e30c22 0x1d603a811b0f4d 0x13843a182d30e55 0xe042c384b70172))))))) (q (q (q (q (q (q (w 0x1d61d080750662 0x1ea4455849306c1 0x8bc119853f00b6 0x172c07784938dee) (w 0x76414481770176 0x237a03ac04900ea 0x236a25bc231048a 0x4940d9842b0382)) (q (w 0x91c120824503fe 0x3bc03b856d0466 0xe8400a81850e66 0x141e16985608a0b) (w 0x44c12380730249 0x2ec039c0eb045e 0xe84282850703ae 0x1ccc08d801a8a0b))) (q (q (w 0x141405780b30a1a 0x1434399870c8037 0xca426380af0166 0x1d2282c5b70742) (w 0x17e200dc0490036 0x6ca00dc01b0996 0x91c0ff81250382 0x1dc2b68233096e)) (q (w 0x132400a818501de 0x1ca03ac6cb0176 0x1d439984c903ae 0x6c323860f08ea) (w 0x124a00dc0490742 0x60446f404983b2 0x440244073896e 0x14c43881248093)))) (q (q (q (w 0x4ca03ac11300da 0x11d6118822f03ae 0x3bc07580e1099d 0x3bc07584c88927) (w 0xb6c1b287c8896f 0x1d0a1b1c36306c2 0x112a076c0ed0aea 0x12e42c2444b85ce)) (q (w 0x4fc06482208973 0x9a425c8433019a 0x6c30940c9861e 0x6c37986e8819b) (w 0x1dc382401b819a 0x4fe024824a819b 0x9a607580ef09b5 0x18041d1871f11ad))) (q (q (w 0xe8e20e83a10702 0x16a2219c0b30249 0x4fc1d1860306d2 0xc34084413f883e) (w 0xe8e20e801a861b 0x45c1d1841f1179 0x1a2209fc01b027e 0xbec2d043a384f6)) (q (w 0x222c25cc2f704da 0x33406280790512 0x4fe09f80110e0a 0x132e2e580bb01f9) (w 0x2322283c0bf0191 0x4fc265450985c2 0x1b6209fc01b083e 0xe8e42483150746))))) (q (q (q (q (w 0x17e225cc4b91119 0x4fe00d841f027e 0x6a265c4190035 0x4444d450b8b22) (w 0x1dac450847500b6 0xfa61f484748a5b 0x1d4215ac2b51135 0xb6c2c38439041e)) (q (w 0x16a41b282e9022a 0xeac228885d0aa2 0x184430686150c16 0x1146057850c85d3) (w 0x14b411a841f05d1 0xad22a3c13f0036 0x10642a342b58022 0x14c3d745478036))) (q (q (w 0x16dc382850705d2 0x10642a3813f0742 0x5ac04642e98036 0x45438e820705ca) (w 0x161c1c08025018a 0x1c12046c3270742 0x4fa0b5c23100a6 0x14141748331011a)) (q (w 0x127c06742e585d2 0x71404284f5006a 0x161c0928315041e 0x17fc05480b304f6) (w 0x204c159804f0226 0x18041d080111136 0x13e0eb85ca806b 0xdfc01a40cf901a)))) (q (q (q (w 0x1caa01ac60900e6 0x1fbc38282190f5a 0x106430580cf006a 0x33e09a880c806b) (w 0x6c09f803505c9 0xd4198808c806b 0xd600d841f027e 0x17e2046c0990f95)) (q (w 0xd600d841f006a 0x26614c829d01ad 0x142c06bc24b08d5 0x4fc01a835f05de) (w 0xbbc0508898838b 0x17e40ec80d7045e 0x107c09f8035038a 0x1ddc02440d78036))) (q (q (w 0x7642c68419101a 0xd406b801b0bf2 0xd600d841f027e 0x8ea06bc0f101d9) (w 0xd41d080ef0192 0x1c32076c03501d6 0xe8407780f18192 0x3ac0768329006a)) (q (w 0x142c01a80f3006a 0x35e18780d681db 0x25c17980ef0191 0xe840ec879b0bae) (w 0x142c29f80ed006a 0x25404b844c81db 0x3b40798034812b 0x132c00d841f0bf2)))))) (q (q (q (q (q (w 0x107c076c613006b 0x5ac296413f8036 0x716005888482d7 0x8ca0f1c00b03c5) (w 0x117c2254219830a 0x76c176844c8477 0x92e211853e83b7 0x102214cc8c50441)) (q (w 0x3d444d429d8eca 0xf415242e58022 0xba6158835a807b 0x96e12f825b063d) (w 0xd8417580550e85 0x31406b888d0226 0xbae107880281af 0xedc09b88f10ff9))) (q (q (w 0xba617484ee85df 0x13840ec80ef0e4d 0xace15982e485e7 0x48406884bb0515) (w 0x486253862a81a3 0x1dd2194c0bd107d 0x72422443318472 0x1d1a0e4c4830f32)) (q (w 0xd6e0a581450436 0x19321bfc1af0465 0x16b432286470662 0x112e0c481328703) (w 0x1b9434682dd0d65 0xc7618e86aa88bf 0xc72235c2d70ab5 0x1c8427c845f06a2)))) (q (q (q (w 0xac0138322863b 0x1c14191829108bf 0x45c0e744a7818a 0x13be08a834a8997) (w 0xe5a282c2d30c79 0x20aa283c26b04da 0x7ac3b8450b87ea 0x151e16986a283d7)) (q (w 0xe3c43c835308fd 0x10a40b043538716 0x2442a64161890e 0x246190833d089a) (w 0xcf620388ed05b9 0x1e3a080c101094d 0x1c5c16e454d90f2 0xc0c27745518eea))) (q (q (w 0x158615584f689df 0x31407b88e30645 0x9ac37c40f7894e 0xe160638384894f) (w 0x34422481fb0391 0x19741f788970a7e 0x116423f88790976 0x3141ea832281a3)) (q (w 0xc8c0f780b48393 0x1cdc11d83d30732 0x11fc25d81c903be 0x2d619484590f32) (w 0x14fc07b81df0891 0x12ec22c8329016a 0x3de19b865c816b 0x17dc3d481d90285))))) (q (q (q (q (w 0x164420d853f083e 0x72620f80a48287 0x50e0a180810ad5 0x147c2bf83a90ac1) (w 0xe04256854f05b6 0x19342d686470472 0x29211dc6370c8a 0xca6145839b0852)) (q (w 0x18a431884ad0c55 0x8541b285ab0bb2 0x14fc2bf82db085a 0x8ec1cf839b0652) (w 0x1a3211dc3650286 0xf643dd43378b66 0xbf42b58333063e 0x8ee1cd828b0476))) (q (q (w 0xa22199c4250bf1 0x2921c0c4dd0efe 0xe661cd828b084a 0x854310423b8476) (w 0x18ec1cd828b014a 0xf643f140a58476 0xa2c0e44215863e 0xbcc26a41c98736)) (q (w 0x123a11dc30f018a 0x18a4318833d11ba 0xa442a7850f0bb2 0x42c1a883230e26) (w 0x47c02885f101b2 0xb6c19c854d089e 0x110c22e842d0fd2 0x42e3f483390a9a)))) (q (q (q (w 0x1ab416b811f0ae1 0xd94194810b0cfa 0x7241cd80a50516 0x39c42640a58732) (w 0x72638186608217 0xc8419182db06ed 0x57c06384dc8517 0x15c07281328523)) (q (w 0x292179c79f106e 0x107c2fb431f8232 0x76406287d48653 0x46428383290202) (w 0x106c29f81430b22 0xc6c3ea4101814a 0x122c0dc80fe8287 0x12a43b0854f0ac2))) (q (q (w 0xd3c11b84fd0e26 0x3fe20382ab095a 0xe2c1c7873d03d5 0x192c07f82db0a0a) (w 0x18dc322864d0c8e 0x3fe1e383650c82 0xa443d480a105e5 0x111408287948373)) (q (w 0x29408080ff042a 0x29408c850709de 0x8540dc85f6842b 0x40405280ff0852) (w 0xfbc140816081ff 0x7ac43c844110d2 0xe2c1c7833906a6 0x18dc282864682c3)))))))) (q (q (q (q (q (q (q (w 0x394099822c8373 0x396073810b0e06 0x76440481590405 0x42e0b084ca81cf) (w 0x50e0ec81430f35 0x404052810b01fd 0x3fc214860281ff 0x12a412682cc81ff)) (q (w 0x101c256834f09fa 0x191c32586430556 0xd9431b86450c9a 0x58607083ac8217) (w 0x39210ac0e1058d 0x42c072c215020a 0x294080857f05b6 0x10b407f853f0ad6))) (q (q (w 0x151a085c10101fe 0x42c33e86ad0232 0x225a085c101014a 0x120c23f81df03f6) (w 0x153c245844f0892 0xb6c176834f0e26 0xd9419c88690122 0x191c15584070372)) (q (w 0x190431b86450c9a 0x61409940918a7e 0x10b4081858d0373 0x14fc1c281db05e6) (w 0x42c072809083bf 0x10b4052810101fe 0x1882048c10101fe 0x40419c886903be)))) (q (q (q (w 0x24431d80ff0d4e 0x19f42a380a50216 0x24604881010d5a 0x1272072c5f9084a) (w 0x1eea07fc63d0832 0xaea080c2fd0606 0x8bc119823f0802 0x1ed422f81608217)) (q (w 0x1eec08584450806 0x40407081150696 0x4041cb82c50582 0x108428380e5014a) (w 0x2262080c31f0122 0x1532085c2fd0612 0x2420b0c7bb0882 0x112c20141df916a))) (q (q (w 0xe040b0883d018e 0x1e7c081858c818f 0x29406381430802 0x109416082c50a0e) (w 0x77c08583970832 0x244080831f0842 0x47c090409181ca 0xb4c31540a58652)) (q (w 0x188c2fb841f0bb2 0xce406840a5814a 0x14608f8050818f 0x10a42fc40d18b22) (w 0x18dc2c8849c81cb 0x218a068c0d10c7a 0x3dc41b879f070a 0x1ea41e280a10cba))))) (q (q (q (q (w 0x5cc152410183b6 0x1e140cc82410eb2 0xc8c220881d0172 0xa040f583db07a2) (w 0x14fc040865d01ee 0x2441c68101077e 0x2e606880a50216 0x6343e184730f09)) (q (w 0x20dc3cf80570192 0x2040ed87a90142 0x15c3cf4081883e 0xa4411d4057906e) (w 0x3c2064c0a501a2 0x1ea428780a100ae 0xc3c064853f085a 0x34405c808103b2))) (q (q (w 0xf644464081814a 0xbb405881db05de 0x2040058011060a 0x142040c0a50172) (w 0x20407f80810832 0xe1411d40518c6e 0xefc32e80f7107a 0x29402880910202)) (q (w 0xe0444782048143 0x108421281d9018a 0x20408580a1094e 0x20da040c0a500a2) (w 0x144040824701c2 0x2d2028c091014a 0x111c16d8715064e 0xd9425380e50a7e)))) (q (q (q (w 0x18ec32282ab08b2 0x144063863d0c6e 0x7ec39b40818122 0x11fc1f788970a7e) (w 0xe541c983350976 0x14422c80a50102 0x20619986410122 0x90412280e70eb1)) (q (w 0x1564148813700ae 0x28622c889905da 0x202425d831b0409 0x2264050853f108e) (w 0x20422c855903b2 0x14604880a500a2 0x5400c879b0b99 0x18d4130825f001e))) (q (q (w 0x3cc1b0405180a2 0x30414a803c8103 0x23441d3403d818a 0x9e01381e28123) (w 0xf7a050c1f30435 0x2961f8882d051e 0x61407a88810365 0x2d644b83f88163)) (q (w 0x27205cc1d70f6d 0x3bc03a409d81d2 0x31e077886680eb 0x1b42064c7670225) (w 0x2bc059874b0e66 0x3962d3879281a3 0x17da073c7c30219 0xb6c44c40e98852)))))) (q (q (q (q (q (w 0x75c047823281e3 0xdec1be85f0811f 0x10fc2ea835481ef 0x56c0eb813081ff) (w 0x2e2080c207040a 0x145c3e340b98486 0x42e1be82488207 0x1efa090c87f0365)) (q (w 0x4141b041318692 0x14fc02488ab0492 0xd3a024c83703b2 0xba20a1c4ed09f2) (w 0x464124837b053a 0x14fc3e6804882c3 0x10e40f2813883b7 0x65c3774139887e))) (q (q (w 0x20dc0ae81590b2a 0x4d20efc4dd0b1a 0x65c11981d71026 0x1d520f5c0f30a5a) (w 0x7ce1bd87970eca 0x17c210dc2170409 0x8de0eb84750b2a 0x21a11dc2ab0095)) (q (w 0x81a043c2cf0846 0x10ac2fb80e781ce 0x8fe06180eb004a 0x9360c981e50945) (w 0x39e06180eb01cd 0xc5a147c2e106a9 0x10740e34291908a 0x65c40d429d8856)))) (q (q (q (w 0xaee24181ef0f32 0xb92160c2450461 0x5f20c6c18d00b6 0xffc0c980210116) (w 0x1d741e7804509be 0x1b5c44f83ab04f6 0x1d8428b84e70cda 0x13b427c835509e2)) (q (w 0x8615582e10626 0x7c42f68069114d 0x22e12d8654808b 0x5f6231831905e1) (w 0x1ca0c5c18d0315 0xb8418b418d81de 0x107420f85fe8327 0x72e1b981ca83e3))) (q (q (w 0x121a162c2450829 0x216a166c2071062 0x28424342ef83de 0x11940cc40a188fe) (w 0x21641f642f3828e 0x10342f442fd8d82 0xc0e463885f0a8a 0xa92182c86f045d)) (q (w 0x172184c65d074a 0xdcc11c824f041a 0x6e214801a841b 0x56c33784b707d1) (w 0x90412288408627 0xdd2189c1530626 0x56c0a9884103de 0xc6e0ad84b68633))))) (q (q (q (q (w 0x9ec1b982e10475 0x1a40f586870d5a 0x16dc08987230d36 0x163437384250dbe) (w 0x65c12185c30636 0x1b5c0ad866f0632 0x57618986eb02ba 0x5fc11581f906e9)) (q (w 0x44a0f5c15d02b6 0x1d6c115823b8356 0x5740a986cb03d6 0x186a0aec15b096e) (w 0x65c0d981eb904e 0x1ccc0ae8841033a 0x7ac462431383de 0x1120f5c73302ba))) (q (q (w 0x88c10440458556 0x81c0ae831303d6 0xeac07f41eb82ba 0x1b5c06c86df0556) (w 0x10a408984250d0e 0x75c264807b0856 0x1ab41708733039a 0x16dc34d81eb1142)) (q (w 0x8240ae84dd0dce 0x22cc26440ff82ba 0x82439981d70452 0x86207fc15d01fe) (w 0x2ec06084c9096e 0x3fc0fd815d81fe 0xb94158816083d7 0x840ce86ad0627)))) (q (q (q (w 0x1dc19786bb0366 0x22742ce869b0036 0x1b7c05980c50182 0x10ac21484250d0e) (w 0x1ba40f580a90cde 0x3fc0ff81d1011e 0x860ae81d90dce 0x23c01088ad0da1)) (q (w 0x860f580ff0cde 0x19bc01081850be5 0x19bc432402181fe 0x174a0aec1eb01fe) (w 0x8ac03982c303ee 0x3fc36581ff02a6 0x12dc2c6802103d6 0x5740c284290012))) (q (q (w 0x137c17486ac8457 0x120419387650ae6 0x6744208171090e 0x1b7c21583ab0462) (w 0x10940d981cd03a2 0x1b9c36b822b0406 0x1dc34d858d0852 0x3fc05480c5096e)) (q (w 0x44004802103d6 0x50a010c15d030a 0x19a20a1c84b05c2 0x57612a825907f6) (w 0x22720f5c24711dd 0x16611881e100b2 0x22b20f0c2470f29 0x914116422b8312))))))) (q (q (q (q (q (q (w 0x9b414f88e48587 0x7440ec880507f2 0xa7e0fd841f0852 0x140a0c7c2d7031d) (w 0xc6621284291052 0x17841708291087d 0xc64260827b10d6 0x97c05481cd0852)) (q (w 0x176c2ba813504ba 0x7640eb84c30856 0x142433d404f809e 0x19f434486850d06) (w 0xa463a286b684bb 0x1a8a18cc8cf11a5 0xc6e35e869109be 0x1db417a82fb0905))) (q (q (w 0x64e13d819285f7 0x13a162c38d0589 0x36c355404f8182 0xc343f240db8d5e) (w 0xc1c084430d919e 0x18c08c83470632 0x3bc05980c50486 0xfd42bd83f3009e)) (q (w 0x7ec3a381d9100a 0x70c042410983a2 0x2cc0e8810f024a 0x24059803f0682) (w 0x7443a38805009e 0x21608481d903f6 0x183430588a90c05 0xd74183c6110c02)))) (q (q (q (w 0xc9c00a8277068e 0x2140308124863f 0x734084831f0682 0xbec07780b30152) (w 0x31420f83f303ae 0xfd42bd804f0832 0x74417e8747100a 0x1812030c1d903f6)) (q (w 0xc32042c587047a 0x2152031c24300c6 0x2cc01f81c300da 0xfe0e8857b0012) (w 0x18c01f83a70865 0x15ec0308483119e 0x7440ec880507ea 0x13c07781fb0e8e))) (q (q (w 0x10643aa8306807f 0x1e2420e802f1186 0x314054823103d6 0x14b4183402f864e) (w 0xbc11181890836 0x142c24083270eca 0xfc0c6814107ea 0x1d1c20f80c501de)) (q (w 0x2a40eb81d9039a 0x13c00481ff03f6 0xfe02d8058805f 0x16635e82910635) (w 0x764054842b060d 0xfa030c0c5039a 0x1e400a82cf0122 0xcac30284870a86))))) (q (q (q (q (w 0x18419385870c02 0x240fd81d103b2 0x13c21580b3018a 0x1eac01fc42703fe) (w 0x7ac0924061805e 0x18e0b881c1100a 0x6cc1f4819d0af6 0x764030818500ee)) (q (w 0x240ff81fb03a2 0x13c07780b3002a 0xf041a3848480c3 0x18413783c504ea) (w 0x18605980c503f6 0xb5c1e483ab0af1 0x22dc13d84f10a2e 0x19f4454868480f3))) (q (q (w 0xb8406d407980f2 0x22dc33e4091887a 0x24429d84f30746 0x1f8442440918e9a) (w 0x24436c86a90616 0x230c21680210ade 0x12041668327089e 0xa7a048c11f090e)) (q (w 0x6140d98171031a 0x7ec3a3804f03fe 0x24408f810f01aa 0xbc062803f00c2) (w 0x73405481fb03fe 0x84307403f83b2 0x28a01fc02f007e 0x180430280850f66)))) (q (q (q (w 0x184211855680c3 0x183c11586110c06 0x2a40ec803f084a 0x13c05980c5005e) (w 0x1d543808318807f 0x63440282fb07de 0x75c3a38359014a 0x240ff81fb03a2)) (q (w 0xedc059802f002a 0xacc17280ef056a 0x13c01f81d9018a 0x15ec0b080628123) (w 0x1d1c04880b1033a 0x204c17282b30562 0xfc15a852d0446 0x76406280b301de))) (q (q (w 0x240fd81d103ae 0xbda017c02f009e 0x6040d1403f85fe 0x5a42a2881a809f) (w 0x38423685a880c7 0x20ea048c5f901b2 0x29611781d703f6 0x29407980910c05)) (q (w 0x2bc01280850c02 0x1fa052c3a10bf2 0x1804048808503e2 0x3ac30185cb01ce) (w 0xe842fc80f301de 0xbc213813e80ff 0x75c38381130182 0x17e4052807f045e)))))) (q (q (q (q (q (w 0x322052c5ff0c22 0x1c1a030c0610152 0x2c6059811308a2 0x1fcc0f180750269) (w 0x1fbc01281770e0a 0x17f41a680b100c2 0x17e412383a10c22 0x1d403e813480c3)) (q (w 0x940bb87050fe6 0x1f6406440758fde 0x17e42fe80750566 0x75c10d80ec80eb) (w 0x2004089807d0e0e 0x180c03a80af0166 0x91c1d0860900c2 0x17e412082450dde))) (q (q (w 0x1804042809080c3 0x1fc3018177015e 0x29403080f3044a 0x18442ff85f90742) (w 0x8943fa86ee80c3 0x1d62fc8241048a 0x126c053827f010d 0x8b4182819b058a)) (q (w 0x1df4103407f8bf2 0x12641d383b308fa 0xd441aa8365054e 0x74421f853b09fe) (w 0x18341d5807f039a 0x180417080750846 0x1f6438385cb047e 0x3cc07780eb0c06)))) (q (q (q (w 0x182c417861101b2 0xc1a03ac5f9084e 0x184c211807f865e 0x2a4017860103e6) (w 0x75c38381130e0a 0x4742c3822f039a 0x21e03a85f9084e 0x108c30982b300fd)) (q (w 0x2a401787d90c02 0x75c38381130e0a 0x1fe21385f9039a 0x20ac27881030c25) (w 0xeac170860f062e 0x107413c854303ea 0xacc167860d0c06 0x3043ec805b0846))) (q (q (w 0x18442fc81130152 0x24630084270c16 0x8cc04884230fb9 0x914377807f02ee) (w 0x161c03a80870482 0x17fc0308605023a 0x109c02440618bf2 0x2ec3ec86f700b6)) (q (w 0x203c2c681970226 0x17e441b81d902ee 0x1f640ef80fc8093 0x12403e872b0e0e) (w 0x12603085f90bfe 0x137403ac15f0495 0x3ac45587d90b96 0x5dc02480f301de))))) (q (q (w 0x17fc2fc806103b2 0x5dc03a88aa8093 0x4e2030c1d909ba 0x18341d583cb02ce) (w 0x64402f824f0846 0x184c10986ef0e82 0x5a40a785870f1a 0x814104820b015e)) (w 0xdcc30385f70b92 0x17e17085a90c2a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,19949194714727321077628934),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,9150666025087565611105),(16,1080966727188471920),(17,126455515504777),(18,1761465),(19,1089990971020664967),(22,68915671629080378624761991),(23,1121499123834839191),(25,891813343278465159),(26,9150620989088540336225),(27,3122240455364105195389349438561857214248787978),(28,1859759),(30,38552277366823764265817713507071877264),(31,1103514964244193426),(32,900821640501395593),(34,371416772350995155627658633295),(36,139100503261262),(37,27808651527896491276943374),(39,71333560175304735051579531),(40,1094496220117393614),(43,1094478076094898315),(44,40213893525861085607136952157747953686),(46,3166841946425577600608726120151796729356886022),(47,2305150193037140450333139832351735180068893652639567011927),(48,601704753187658131152449978503),(49,68915671633577930871070874),(51,1135030266030686301),(56,788223404620783751),(57,76472970648196653763477643),(60,21377026328422740697291712300734893747728026058774),(64,120960977551547),(65,950362337122140307),(66,1008923975953350745),(69,14497112150),(70,116010826260627),(71,842273747041968275),(74,133605830647955),(76,7416487435122425118868),(77,1139547611231781052),(78,68916852234211894783967389),(79,1090000867967975594),(80,9187523502580377649304),(81,34760196396652087829258262),(83,123708749971630),(87,1515673),(90,8855486620552029077654),(91,65592158647310226220613776),(92,6899906537418346700947),(95,69521167570066619963170950),(99,129205167079563),(102,968374536943911051),(103,5132029044302060292531397067882630),(104,873801144329429145),(105,599233709292125307270466224332),(107,69521352181640139468365958),(110,19948530528354027813552134),(111,102265118122001),(113,968389380350853254),(114,8486326530506415587471),(115,7932942225992777425031),(116,1892534),(120,1099011912292032595),(123,68010231800594605511426202),(126,69520134534379144305860742),(127,8855279429127962280048),(128,58639802162356030840946826),(129,15680277460337350688838),(131,121508719665298),(133,76170628665970734161887404),(134,73147945028910507017592978),(144,623978908149531051570102501518),(147,80273610948643),(150,168228769128466),(152,614089896642359503180113969304),(153,873792345753075846),(155,124804368777350),(157,842274847292006575),(158,873793445264703622),(159,1117019163707097185),(161,34760011924706101771714630),(166,1026919682631073959),(168,161630893957126),(174,199027308986435),(177,1035923583082487942),(181,599229174639565999459250823302),(187,14429905074),(190,42041886293353041494925658299154677960),(197,73148646149317538956542123),(198,9335079424828693086347),(199,788210208736157775),(201,103367400792108542871592982),(204,9335151511563211866284),(212,100617193644179),(220,7158178969948368552070),(226,8929206034605582499975),(227,131953275027600),(228,601709588411321238805166506118),(229,1032515441575152628214060523546),(231,131956429406352),(233,1139544311555612853),(234,1139544311555645621),(237,330793345231513003510034692121357362282635),(240,139100771729565),(244,103916131229862),(248,1974350),(262,29233199622594050368839034432271001131323530289158),(264,981897976048467985),(266,968376735967191175),(268,842270998598467723),(269,1121496924475957398),(270,136351858475160),(271,3449203),(277,129205234262155),(283,41874617117732847225589548075828985990),(285,788223954242453654),(294,35365102064323975211974666),(296,80273610948675),(301,14497276099),(302,7505090787060779112545627602010162),(306,14942313105852063088706),(308,1116995522328051832),(323,1080983771161567322),(324,73450729886136376067539078),(325,534855082268526168386226962446),(326,1035945575865450695),(327,12765664862997775466522),(329,990912328639307915),(330,1035945575865442438),(332,74960226922158432969752718),(334,13892984976),(336,968374534997680271),(337,103366643605651),(343,9187577558973266985127),(345,8929210537655454359691),(346,73148683042805687247913099),(347,73148720008353628869181578),(348,8634062630277010899082),(349,9187577552375257735339),(350,100065289838671),(352,1139513521673158810),(353,1139513522008727722),(354,1139534414541709485),(355,118209245298823),(360,1121528814205739184),(364,8486466127797655748697),(366,12765628834750780792858),(367,116009685147786),(369,3579078226249221644314),(370,8929210537655118815371),(372,8634067138824709456011),(373,37783396492986990253547545),(375,136904768463029),(376,1089990970954121427),(377,9335174029561348718773),(378,1089988771796639890),(380,1089990970954113170),(384,35063091988392191936053318),(385,76473450263543670596026540),(386,8633923006042299809964),(388,626467785988668796628127727752),(389,8929260079443331440723),(393,22107888672595414730365173744853937892849601364107),(398,69291121041790809157195973726378098714),(408,14020088508102268911645),(411,1135020366264647741),(417,139104060145757),(418,9187505493132019597506),(427,34760011924705551143452694),(429,136904567079064),(433,66196141802114400809312278),(444,8634085150470546735193),(447,842270998598467727),(449,9335079443522806939842),(451,69521167673662056447795350),(462,131953072922641),(471,2028466290842674116885172300431366),(474,16242229475),(477,13282196226605859799080),(486,36573843430029008950460454),(494,264948790668730163492750180381),(499,74959009283906837427200087),(500,58639839069354977142194310),(501,968374534997622918),(507,9150666052579047956630),(508,1080992019110232232),(516,9335151511563212128460),(517,1035943925054292115),(519,5132063721132041249219137427275970),(523,1080994218401956012),(555,16644513965),(557,6899870505321786163334),(560,9150688575524651630772),(563,9335169527061367193780),(564,9298262528113656627335),(565,684626315781464088),(566,34760196392146838866862106),(568,131953609793553),(570,58639839069354975732777094),(582,13087727702),(585,102814740168732),(591,3547417),(592,3547421),(594,100067302826001),(597,3547457),(598,309519165923766794971811274812),(599,3318031),(600,3219763),(601,13208332681419566997542),(602,3350823),(604,599232500292500697545736077446),(608,1035908187906162790),(609,1089951383434608754),(610,120409074057386),(611,1117015867252736089),(614,10334953487),(615,702641815480746012),(620,3449209),(621,1116972981198831736),(622,1094477526070509718),(623,34760233285634986286137366),(624,968376736503939206),(627,3481935),(628,3514703),(629,3383639),(633,3514711),(635,13356005721448725102666),(636,3416411),(639,3514715),(641,1053922586415644778),(642,123157785485391),(644,111829881547431942942285874),(646,102816686727315),(647,968374537145409671),(648,3383655),(650,3449191),(651,3481959),(656,3416427),(658,32342381650910976496189482),(661,2332742054721546701969483549163546),(663,1117010367009792089),(664,134702725243050),(665,7158178974346951868550),(666,35063091988392191935791142),(667,299615645461891783585207615510),(671,15705358563),(674,102816753819802),(677,136355885244595),(680,309519165923766794971609792538),(681,113809789468811),(686,6899870505321450553478),(688,109412398870107956041179215),(694,58639839069350577686372486),(698,100615448510550),(706,684627416971264024),(708,8929066404873044705419),(710,1094477526070542490),(712,1974458),(714,103916131229846),(731,118210050842799),(739,101167351849095),(741,95667310641286),(742,100065357152390),(744,131956764057679),(746,3039579),(748,1491022),(749,927821796849270862),(750,963869287847886934),(752,981864992377716826),(753,1008886590141939808),(754,990912328303599755),(758,284757342233196325944452268058),(759,133602945056915),(760,9298001285247925452954),(761,873798944500670602),(762,1134987379708313724),(782,1099011915244781735),(786,100067639132328),(814,9335079445721964413122),(828,14765744323),(842,16980418748),(872,7158165463547801387146),(887,98967724851368),(888,196819561537603),(891,8966176068551893532811),(893,13355924648408021327914),(894,36574175471422335722242073),(895,100615448510488),(898,118209782169742),(899,13892731023),(900,139104596893867),(901,4612172460519363936285),(902,963850593868234838),(904,13651113095330339184727),(906,3579082731499056414794),(908,16980418780),(909,3449175),(912,3416445),(914,133606032556210),(916,120409073827982),(917,9597706318),(918,9335169527061702738093),(919,102814740168794),(920,96217603424395),(921,102816082477195),(922,8412710711340798935190),(923,1139547611231699122),(924,2842967),(925,34760011924706101771681818),(927,2941271),(928,138550143320125),(932,465521978879489530049099808910),(934,1089984369185931377),(935,3416435),(937,284758551601733291994249576486),(939,14020088512500852293692),(940,124806650757288),(941,8412557571359201657000),(944,3481963),(945,76473708765686722736128212),(948,74961665925842512922214550),(951,139103322202328),(953,131953073455153),(956,118211594215559),(960,8412728726839155589314),(961,9187505493132220924098),(962,136351858401432),(963,108203325485551235583762502),(964,1103503417425625244),(965,13872496542762007986201),(966,113643639274792352479641625),(969,8486326530506415587462),(973,1094498968359362743),(974,1121520016703504534),(975,1094478076094898346),(976,124806851911818),(977,120409141239986),(978,3579082731499056414746),(980,1099011914909311159),(988,118761685926023),(990,136904298954967),(992,73450729886136926427529384),(993,1094477526137757831),(994,95667176218703),(995,13208413754460270772294),(999,100065222598735),(1000,626472622208523650349258932396),(1001,1139547611231781084),(1003,15100919824),(1004,100616992120970),(1005,131956496253007),(1007,8929206035155875692742),(1011,7302553858654636807934968194465862),(1013,284758551638698843234070356047),(1014,16308920494),(1015,14429831319),(1017,968376736571383955),(1019,1040432681274720431),(1020,133603012305043),(1023,15237528568874922598422),(1024,69823878640316744065187990),(1027,1053937976423866443),(1028,1121521114201645228),(1032,1089975025887764626),(1034,1058449279075721355),(1035,103367400792108542938767439),(1036,599233709255209296722970951818),(1037,1026919682631098536),(1038,1094477526137757862),(1039,9334903784443359903912),(1040,927840490828922958),(1041,1139539913106481325),(1042,37222805957337297256416767353769615374),(1043,842273746773524627),(1047,15101239470),(1049,139104597278893),(1050,1035926881885814886),(1051,1094478076094898330),(1052,1139544862318100653),(1057,1089990971155439762),(1058,3039575),(1059,9335147005211651268781),(1060,12618090910408166268950),(1063,27808651550416138681237526),(1064,1139547609419407541),(1065,2974031),(1067,1139544858761240749),(1072,1058448728716075162),(1078,102816485294234),(1081,102816552280198),(1082,103366643761299),(1085,7969961822627082592394),(1086,1135011021960085660),(1087,1135011021960126620),(1088,6899906535768877908119),(1089,73148092724462484783751307),(1091,873796744135131270),(1092,9187487456740995465360),(1097,42041784876348427154792627861454028955),(1098,1058470170803388525),(1100,1099011913835569335),(1102,873799495061913738),(1104,120409141239978),(1105,1017928977057431666),(1106,124806113878154),(1109,8966135553199758000274),(1111,963849492678492239),(1112,117659489140822),(1115,846820508149126327687409426454),(1116,76473487157030168680571050),(1117,9335106460720444039306),(1119,11678195791),(1120,188030850195478),(1121,1089998668676251814),(1122,833262149740863630),(1125,8523269561548874596490),(1126,188022327369750),(1130,37783175050993312446734358),(1132,102816619479187),(1136,1103507265045233832),(1139,8486186877131357364311),(1141,1139540461855793340),(1145,8634040080387332194393)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1871611,get4 s1871611 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1871611 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10fc1d584230c19 0x136410f805f039a 0x13ec25584a10a2e 0xb841a8850109fa) (w 0x18541b981c50c02 0x16a4030860b0c22 0x3bc3ec85cb01c2 0x36407980eb0c06)) (q (w 0x17e21385f90bee 0x18608c83670c09 0x1d6302808511a9 0x109c10582af0405) (w 0x184c01b802f083a 0x1d5c24882bf089e 0x13e4390834f091e 0x212427a84ed093e))) (q (q (w 0x181c2fd85f90b92 0x1fe1b982e10152 0x8cc2f881f70575 0xcbc309802f045e) (w 0x16a43a0807f064e 0x1d408f81190ac6 0x17e421b82b30c06 0x2a42c386150c12)) (q (w 0x1f6402180c50c02 0x109c0ed40438bee 0x20dc37b819700b6 0x1f6402186110b1a) (w 0x17dc2fc80bb018a 0xd40ac88268087 0x5c302821b0c26 0x8cc2f881970232)))) (q (q (q (w 0x1c1c23a81d70b2a 0x10c2a9811300fa 0x17dc2fe86090bf2 0x1f411b8706802f) (w 0x45405985530226 0x17f4024805f002e 0x5e2fc85f70bfe 0x10e02e81b70419)) (q (w 0x176a024c42b002d 0x17603d81b1104e 0x93c1a88343066d 0x208425584ff033e) (w 0x231429e853b036a 0x894170825d0e92 0x1a240e6822903a2 0x176c0ad84dd0412))) (q (q (w 0x3cc07580e10cfa 0x82c02e811301b2 0x194421284290202 0x5c31b85b70cf6) (w 0x5c39980490bb2 0x1e202fc0490c6e 0xcbc1f1867f0626 0x1d6c345801b0382)) (q (w 0x7a40ce81cd005e 0x107c1f482330d0e 0x1a0432884250366 0x163c05485b70cf6) (w 0x3bc2c686890166 0x18dc0c284290d06 0x30405d85db0e56 0x12400b85d900be))))) (q (q (q (q (w 0x176c07781851102 0x18dc02f80c10176 0x12600b85d90092 0x1e1202fc02f040d) (w 0x65c1514075823a 0x1d643924079811e 0x16340cb806300fb 0x1fe0f7816903b2)) (q (w 0x4cc09b825f0f35 0x2463cf82a3010f 0x24c03c88a50f35 0x20da008c011011e) (w 0x764102820900fe 0xe41ed828880f3 0x441048079012a 0x1e0a008c1d90016))) (q (q (w 0x51c45c407f86f6 0x10242a58232811f 0xd7c1b085e500b6 0x80a04ac0f506f6) (w 0x304089405f80be 0x2c607980a580f6 0x55c064c21700bd 0x1f603e881a81ab)) (q (w 0x17e206dc81f0bf1 0x2c05f40ed9146 0x24602b8090817f 0x122080c25b10f5) (w 0x12c024410985aa 0x3f600580fc8097 0xad2087c29305d1 0x107c00d413581e6)))) (q (q (q (w 0x4e616b80488037 0x1220abc5370091 0x51c181416185a6 0x5c61ee804882cf) (w 0x5aa0c8c52b0091 0x10ac02e416b81de 0x5f623c817c80bb 0xd201ec0b30079)) (q (w 0x3d4441403588de 0x436075810c81eb 0x5f202ec07700b9 0x9043ac417d88b2) (w 0x14424a41b7848a 0x70e1e283c30d9e 0x71617681dd0899 0x76e37d88530595))) (q (q (w 0xa22081c10309e1 0x67442b41dd8f86 0x23c1eb805e83bf 0x6540ef847b0c6a) (w 0x52413b819d0136 0xe9c1c4838d033e 0x1fac0f841df87de 0x19ac045866707f2)) (q (w 0xf8413386590ce2 0xb5c08f857683c7 0xf8402487eb0dae 0x77c0f1865d07e6) (w 0xe9c0a0836506f6 0x6740cf809b0292 0x3bc368860c83d7 0x125c43a823108f6)))))) (q (q (q (q (q (w 0x19120f7c6290c8a 0x7ba0f8c0d90462 0x77c0f1819503d6 0xdec0ce819f0136) (w 0x7ae1d3814106ca 0x15c40e3842b0421 0x19741f986ad023e 0x6740cf809b03c6)) (q (w 0x77c0a4814106ca 0x7ae1d3837b03d6 0x1b9c164811f0e99 0x10ac08f81c683df) (w 0x67c04d81ef0d12 0x19741f981eb033a 0x67c04d81df03c6 0x5041b2837b033a))) (q (q (w 0x1a720e3c149074e 0x53c29a41eb8fbe 0x11ec116805f039a 0x187c24b83ab089e) (w 0xf8431c86970d32 0xa6c0e381eb0fbe 0x5040ef81e30cba 0xe241b281950292)) (q (w 0xdec0ce819f0136 0x8ac2fc41c7874e 0x6540e38425056e 0x6740cf809b071a) (w 0x3fa0e3c3a706f6 0x3b408f841f0e9a 0x121c316822d03f6 0xed432480490592)))) (q (q (q (w 0x6740cf809b032a 0x63409e40ed838e 0x8b40fc88c3050a 0x5240a0862d10ea) (w 0x67c04d8671032a 0x3b42438649033a 0xe9c0a486710cba 0x6740cf809b038e)) (q (w 0x6fc16b80fe81db 0xa742b8867d0c06 0x18ec11681fb023e 0x6741d3837b032a) (w 0x191207fc1c7090e 0x10a421286430756 0x10e40e6822d0bf2 0x27c0f8413d887a))) (q (q (w 0xd441a782a70556 0x13ec10f813c837f 0xb8404d8049037e 0x113c1b2819501fe) (w 0x6740cf83a708fe 0x65404740ff838e 0x185c0ce819f0136 0xe2417880ed01fe)) (q (w 0xdec0ce819f0136 0x175421d40ed874e 0x1a5c34c83ab05ba 0x1243008429084a) (w 0x8c411680d9039a 0x3b431c868f0d3a 0xdec04d8365032a 0x6740e3847f089e))))) (q (q (q (q (w 0x102a076c3a7033e 0xf439a84b90352 0xa0c08f811d0142 0x1f7c32e828104fa) (w 0x71c076830f0116 0x67c0a481410136 0xdec1c68389033a 0x9ec3c3403d874e)) (q (w 0x16f42d8865c8117 0x10a42e540a18722 0x19ac33880450cce 0xd1400786590caa) (w 0x63402483a7064e 0x5240a0803f0f3a 0x21d44118833058a 0x126c0cd822d005e))) (q (q (w 0x19e403f40ed848a 0x1184162814901da 0x12203fc833028e 0x58c02f40ed8592) (w 0x5041a2847d001e 0x8ac15b40ff8292 0x91416284110306 0x13a09ec07f06f6)) (q (w 0x540268345007a 0x13612282c50292 0xf40d3847d00bd 0x13408f80650346) (w 0x125c216817f0462 0x914162814708ce 0x3b409e807f0722 0x1d240c7805c809b)))) (q (q (q (w 0x56c0d8855c809f 0x13c032c20700bb 0x7fc08881b2809f 0x21d42168021009e) (w 0x67c0cd8231045a 0x3b409e8245009a 0x12421487da809b 0x642e5404d809a)) (q (w 0x197200cc00f002a 0x3fc01e801905a2 0x104c41c841b083e 0x52403f804d0e5a) (w 0x1f0a00cc245058a 0x66c043809b00ea 0x643cf80570022 0x14741dd4011848a))) (q (q (w 0x21f40d084028033 0x8d40dd824e807b 0x113c08f81990aee 0x152426b820f0f16) (w 0x75c1bf404d885e 0x189c30580eb0226 0x182c39984c10c86 0x107c36b404f8c86)) (q (w 0x13fc08e8599009a 0xc2c08980d906aa 0x16dc34b815b09ba 0x12405886a90556) (w 0x13c03d84250daa 0x189c32180110c16 0x85c3ad8208809b 0x4402686db00be))))))) (q (q (q (q (q (q (w 0x13c0ad86430d8a 0x10a026c6270c16 0x1b72021c3730472 0x12ac2508043009a) (w 0x36415583550a02 0x44c354830b0daa 0x1ec05884dd084a 0x16fc027801d02b6)) (q (w 0x1b0c08f85770232 0x1a5c02485e70cca 0x182c08e85990b6e 0x1a4a021c6270c86) (w 0xee435286cd0e22 0x224003404d877a 0x134203ac1e5009f 0x24c03c407f8ffe))) (q (q (w 0x7643cd88ab012e 0x2ec06084ce8113 0x25e08e85828127 0x184a04dc8e70d6d) (w 0x3b62d4858705d6 0x17c207fc7570c25 0x1f6404880ef03d2 0x17e40ec84dd0182)) (q (w 0x7dc07885248223 0x3bc2c685f102f6 0x12415581d900ae 0x172c07581c881e3) (w 0x1834088815f01e2 0x17e430883730762 0x9841d484290b52 0x222078c0e90912)))) (q (q (q (w 0x17e430881d902ee 0x3a407884290223 0x12b430740f1869a 0xb84210841b0c1a) (w 0xdcc3a080490c02 0x122407884290b52 0xce419d80ec827b 0x4241458605064e)) (q (w 0x16a41b980490556 0x3b4210860c81db 0x138403482a10ac6 0x3143f9820702be) (w 0x10a42fc813d004a 0x188a074c0e901e2 0x12408c81170f9e 0x2b415680dc81db))) (q (q (w 0x28c38a87a50156 0x4242b140a385c2 0x10a408c81170c0a 0x181404280a2815b) (w 0x12403c86110232 0x161c2e485fb01f2 0x18042fc80e1022a 0x2b605680e881bb)) (q (w 0x12408b80df0acd 0x131c09f805881bf 0x2a40e6802f084a 0x163408a87310466) (w 0x38400481850232 0x4642f140598b6e 0xb84155884f06ce 0x3a6261850304f6))))) (q (q (q (q (w 0x84c0d580b90299 0x143441384c70436 0x1af435a882503ae 0x1a42f186b90d22) (w 0xcac05140b980f6 0x156c2af85690147 0xd9c02481090afa 0x3c416988b081e3)) (q (w 0x45c08a85b701f2 0x12406f80e100f2 0x44c08c84250172 0x16dc02482c900f2) (w 0x4541a680ad00b2 0x3a205cc0df01c2 0x1e842ba84250112 0x2e405480bb0182))) (q (q (w 0x37c02c85b70092 0x130a05cc34d015a 0x178c04483670146 0x1bfc2ba812704a2) (w 0xd3405d80c10f42 0x1e436c40e98092 0x1adc07483670146 0x179c33286970092)) (q (w 0x4542cc8119015a 0x3b42db80590172 0xd3407c80df01c2 0x13344274059815a) (w 0x107c010404b8096 0x12411c8373095a 0x14542b087e68147 0x138c272851b0a42)))) (q (q (q (w 0xcb419782cb04ca 0xeac089804500d2 0xb84025836b06de 0x2e602482ab04f6) (w 0x37e104815b08b5 0x28a074c27b06ad 0x22428184c305c2 0xd343d08575084a)) (q (w 0x28e06080bb0b6e 0xfa411981ff0241 0x5403b818501de 0x28c04940ed8182) (w 0x24e02c848901da 0xaac29d84ff069d 0x130c281850905c2 0x7340eb84c10e1a))) (q (q (w 0x151411d82008147 0x109405182330be2 0x3b62db804900f2 0x137421280a301bd) (w 0x2b402480ed08b6 0x24c24485b700b2 0xb8418e40a386e6 0x93c34c86e109a6)) (q (w 0x81c010820b0aa2 0x8a40d981b5083e 0xb241a680d901be 0x8e41b985b70092) (w 0x1ec212815b09ba 0x44c24480930146 0x28e04980a300f6 0x12c05c809700cd)))))) (q (q (q (q (q (w 0x16bc2dd8489069a 0x12415582e104f6 0x1e42e284250b82 0x25e2df85b70b6a) (w 0x10fc0238455009d 0xb2c37d83170872 0x139c3b0871b043e 0xeac1aa84fd09f6)) (q (w 0x17142e082e10556 0x740ad84dd084a 0x9ec04b80d90926 0x16fc2d285af0b6a) (w 0x16dc04987330146 0x13e02c80ad0092 0x159202cc41f0c55 0x16402482d7057a))) (q (q (w 0x1412027c04f00b3 0x24e16b8567023e 0x13c024841f0c8e 0x3ec0658316809f) (w 0x140427d84a10e36 0x25e170873b06a2 0xb6c17083870c01 0x122051c0490592)) (q (w 0x1832065c04f117e 0x180412487530456 0x58c2e584b90282 0x171c0e681d1029e) (w 0x28c102820701fa 0x124164834d0226 0x10dc2fc860b0bee 0x62444a84908147)))) (q (q (q (w 0xaac276860d0e42 0xb840258317054e 0x1fbc3ec860104f6 0x182c2fb80490152) (w 0xdcc24487410bf2 0x10dc1da804f0b52 0xf411540ed815a 0x10641ce403d80a6)) (q (w 0xf42e5806f0ac6 0x12c05c82a70c1a 0x94300827b05c2 0x3f408980a301ca) (w 0x12421b83b501da 0x17e4056860b0bee 0xdcc24485fb0c0e 0x13c2d480cb0b0e))) (q (q (w 0x14fc0c485f2807b 0x1844088858d00f2 0x1be2fc85fd0bee 0x13c056834d007a) (w 0x180428984b2807b 0xea40bb81cb029e 0x184408887ed09ba 0x2b43058049069a)) (q (w 0x1f6406c87410b52 0x12242fc803d01de 0x25a051c04f0bee 0x39a05cc04904f6) (w 0x28c05c8601004a 0x36407580ef0b96 0xdcc0658587007a 0x17dc24485a90e82))))) (q (q (q (q (w 0x13c2fc80ad0c16 0x12e40138704807b 0xb2430080c5017e 0x10dc2fc85f70092) (w 0x13c030402780de 0xbc07f4061807a 0x183440a80c7046a 0x3a427682ab0e42)) (q (w 0x17dc05487d9062e 0xb84024860b04f6 0xf4070806f004e 0xd34056804f0bf2) (w 0xc3c03080dd00c2 0x17e401e80e1004e 0xd34056804f0bee 0x4bc37d85ea807b))) (q (q (w 0xcbc0ab404f8256 0x107c3734061841e 0x2b621586108147 0xb4c3a6811f0d79) (w 0x4404740b98d12 0x54c064408f82fe 0x8b4298875b0fa2 0x2b405c40bf8332)) (q (w 0x4c2051c6110146 0x662056c41704d6 0x2e618287d103da 0xb842c9832f0d61) (w 0x2382064c315062e 0xdec1af40cb878a 0x3962c6862e81bb 0x2c07280a51021)))) (q (q (q (w 0x75c31740e78462 0x1422074c0e709b6 0x25435880c9108a 0x6cc08c819d0492) (w 0x7fc05986bf04f6 0x6c20f869f0152 0x162406680770e66 0x10ac345886d0462)) (q (w 0x39c0e680a30db6 0x39407484250dc6 0x3d440c401b8466 0x39617380a28193) (w 0xbe2073c43705e9 0x110c05140e9886e 0x3c60ec80a281db 0x28a07cc79b0145))) (q (q (w 0x1bdc05140fb8fda 0x4263e980a281ff 0x1d8a088c4dd0145 0x1fe40514115886e) (w 0x34e21b80d2822f 0x103a090c7c10145 0x224c051412b886e 0x4c639b80a2825f)) (q (w 0x28a09ec7c30145 0x1e7c051413f8f52 0x55e40e80a282a7 0x28a0c4c43708d1) (w 0x754051418f9132 0x27e21b809e832b 0x28a0cdc1d30145 0x10dc15b419d8c3a)))))))) (q (q (q (q (q (q (q (w 0x3d621b80f4833f 0x5aa086c4370219 0x10dc172416b886e 0x14602880a28343) (w 0x28a02bc0570145 0x10dc09a41a3908e 0x69e21b88c2826b 0x62a0d4c58d0145)) (q (w 0x20dc051418b886e 0x1f603e80a28363 0x28a043c0870145 0x244051407980f2) (w 0x6ee21b88428123 0x28a01fc437007d 0x77405141bf838a 0x13621b804c838b))) (q (q (w 0x28a044c0890145 0x10dc04740a38bde 0x2fe21b80be811f 0x32205cc4370171) (w 0xb0c0a640c9886e 0x65409781c301da 0x3940d6842b0072 0x19c3d2862081cb)) (q (w 0x36410a862301ca 0xb6c193815502b6 0x3cc00587790376 0x240188101058e) (w 0x188401e863080cf 0x534162878081cb 0x19c07281950386 0x55408087790376)))) (q (q (q (w 0x2c004815b0062 0x3cc2158039001e 0x11c42b2400f858e 0xc608f841f0092) (w 0x8a4033c695017d 0x4442878011044a 0x107c06182c70062 0x882018c00f084a)) (q (w 0x231405a80b708fe 0x143c0f382290312 0x85416382070222 0x4740078429083e) (w 0xc403d80c3023e 0xb1c079803101ca 0x10ac20f81ce8063 0x8a414c40b78062))) (q (q (w 0x2fe103850f03ce 0x6f4065819901c9 0x89411481b300e2 0x394120862481db) (w 0x6cc1168071037a 0x65401f87688203 0x39431281991176 0x5e2097c00b0012)) (q (w 0x5fc113812f0076 0x8740768101034a 0x107c01c83f7017e 0xb1c07984250852) (w 0x2dc08d8031001e 0xc82018c07b0186 0x1ee205fc47902fa 0x2fc01f817908fa))))) (q (q (q (q (w 0xa0c00581990262 0xfc00683250076 0x3940cc813105e6 0x2c0d2817f044e) (w 0x10a4212841f0072 0xbbc006400b8856 0x8b403881bd016a 0xb1c079800b0366)) (q (w 0xd6c0078429083e 0x2dc08d803100f6 0x4ec240400b8186 0x6f405a80cb001a) (w 0x2c11481b300e2 0x10a420f82c706b6 0x30c05b811b001e 0x2e2db803100f6))) (q (q (w 0x3e355803d0dc9 0x3ac07783eb10e5 0x10a426040318016 0x6bc04180e28077) (w 0x1c61f585cc807f 0x2f4089800b007d 0x2e00580710062 0xc400580cd00b1)) (q (w 0x7040de80128017 0x12415586028063 0x180a01fc52707fa 0x1a02cc615007a) (w 0xb4c00b400783ca 0x180c155814280e3 0x2b408a836506f6 0x181441784210c1a)))) (q (q (q (w 0x69c197827900e2 0x85c0ac81750c26 0x183c30080170c12 0x2bc2c385f70836) (w 0x8240af85ca802f 0x6342a287d901d6 0x182400b86ef0eb6 0x1fc12740178bee)) (q (w 0x2e404a82350c06 0x181408f84210ee6 0x184c197820f00e2 0x161c0c6815900be) (w 0x200405480b30fb2 0x180420d860f002e 0x5e21485f70c12 0xa3c28182ab0bb5))) (q (q (w 0x1fe06c80eb0e5e 0x183c08c80710c09 0x2284262841b10fa 0x5c21480590316) (w 0xdec38c40178842 0x34c08583e880e3 0x107c2e840838162 0x20a056c6b50092)) (q (w 0x9d4139807101e6 0x4fc02482c90cc6 0xefc21285b7078a 0x189437780ad0c82) (w 0x1c60a4814b028a 0x8d402580d9012d 0x1c64050849706ca 0xf417082ab0da6)))))) (q (q (q (q (q (w 0x3442cb80710d4e 0x1774364827b015a 0x10a42db8425106a 0x18943778641027e) (w 0xf1413783bf0092 0x52c0a286630786 0x1c61c1804b8292 0x32009c04b0025)) (q (w 0x12c095400d8096 0x25e025875a8107 0x206a016c04b0059 0x12c03940a18096) (w 0x276025809c80e7 0xc22056c04b0319 0x12c0a640b18096 0x18e0258062816b))) (q (q (w 0x17a018c04b0061 0x12e0a38213005a 0x196a05bc2d30cb5 0x1ef205cc2d30ede) (w 0x10a42fd40bd80a2 0x48c107858a817f 0xb5c193856908ee 0x19dc215864f0172)) (q (w 0x1444290854109ee 0x94c3e383e30a26 0x107c336825904aa 0x424202815c8173) (w 0x95427b867706f6 0x1aa061c66904b2 0xf940a884bf095e 0x96412983c9079e)))) (q (q (q (w 0xb2c16b80030002 0x148c293851509d2 0x19cc215864f0186 0x95412986690172) (w 0x2fc332841f0cda 0x196a035c5fb084a 0x1ae336806b02c2 0x1ac05cc41f0bf5)) (q (w 0x30e1d3865a80d7 0x2dc03582c90179 0x2de02480b90cda 0x2dc04480390bf5) (w 0x195a01cc61900d6 0x2de33b806b007a 0x233205ec0c50c31 0x96412986650206))) (q (q (w 0x2f405f86530ce6 0xe405c866d0152 0x32e1ed8110817b 0x94405a824500ad) (w 0x57c06581bf0336 0x3c41028169016e 0x32e30c80bd0222 0xf3419382d30185)) (q (w 0x144065866507c6 0xe4339806b04a6 0x8141058111029e 0xb2430c80f1017a) (w 0x229201cc0b90cda 0x54c02b865b0022 0xe404481b705a6 0x2dc05c866d00d6))))) (q (q (q (q (w 0x444078820502d2 0x18cc0248619017a 0xb4c20f866c8073 0x47432d80490bf6) (w 0x12f4258812c80a3 0x10fc0b2815108a6 0x1d3c1e786f10872 0xc4427884ed0a2e)) (q (w 0x194c028858b065e 0x94c33286330b6e 0x95c002800104b2 0xe433985fb0c32) (w 0x542002c5fb0852 0x94c1e786f102ca 0x62000c00104b2 0x5740b284b50862))) (q (q (w 0x145c3b083cf0002 0x94c18084390a72 0xe4131825704b2 0x10fc0b2824c8003) (w 0xf3c378815d07fe 0x13b428b87610e9e 0x96412a825309e2 0xe412b80030cbe)) (q (w 0x37c08940038cd2 0x10fc16581cd00d2 0x145c28c853909d2 0xc9c23f83e10792) (w 0xc46083110152 0x194c2128001089e 0x94c05f85b70cca 0xe412b825904aa)))) (q (q (q (w 0x18cc30c846f0bf6 0x17ea000c64f000a 0x32000c0010856 0x84323400381aa) (w 0x164404980058c1e 0x12006c6170092 0x7dc0ce401985ae 0x6a40ac818100fa)) (q (w 0x3bc0d880f102ae 0x3412f808d1196 0x101c297870a8043 0x18542d48605005e) (w 0x10a4053860d0e52 0x4d402a82350be2 0x914121826d04e2 0x3a40d0816b028e))) (q (q (w 0x3bc010801701ce 0x97c04688cb0012 0x83c3c64021801a 0x15542c3861309b2) (w 0x1ca419880b3005e 0x3d430683650b52 0x185409a810f013a 0x232c0c080ad00b2)) (q (w 0x5c0a0802103ae 0xbe30085fd001a 0x60405684c500b1 0x50401782050fb2) (w 0xbe214800d002e 0x7dc44081810169 0x5642e5809101de 0x45c09e82050fee))))))) (q (q (q (q (q (q (w 0xbc0c780f102ae 0x12010c00d0042 0x86010802f8836 0xa842b182d7005d) (w 0x81c07d810d0e0a 0x3140bb800b0fe6 0x8600680490042 0x49419f80990549)) (q (w 0x41443e837b00e2 0x5ac0a0816d020e 0xa842e5816301ae 0x8c38280270052) (w 0x123410381c5021a 0x3140bb800b0fe6 0x3402482c9061e 0x3d4394400b8042))) (q (q (w 0x1b43e24023801a 0x106400281130092 0x180c17087530c1a 0x182c00586010046) (w 0x73400680ef0092 0x8e00480210f26 0x64c301818b0989 0xeac1e7851909e6)) (q (w 0x2a40ff80c70c1a 0x240b181410046 0x2c300827b001a 0x53c02480210c16) (w 0x8e394800c8013 0x10440cf88eb013d 0xb843a9860d0306 0x8c02c8603048a)))) (q (q (q (w 0x8142e3802d039a 0x53c00487d90b96 0x2c300800d0092 0x1812004c0210c16) (w 0x180c16d80dd006a 0x18341d58509087e 0x15043c686150832 0xc5427684eb0e9e)) (q (w 0x184107832f000a 0x2cc07781cd0b0e 0x80c30980a90182 0x2402f8207113a) (w 0x180413d85fd001a 0x124010860b0016 0xd8408287888013 0x6a429f805b027e))) (q (q (w 0x50407780ff00de 0x71409085cb0122 0x8e010800d027a 0x1ca2013c0450c05) (w 0x12416480f30192 0x240114029801a 0x2405d80fc8013 0x194004c021001a)) (q (w 0x1cfc0c94023801a 0x9ec1d58659079e 0x1b4428180f90572 0xb2416f85750982) (w 0x304054850d0092 0x24430853f029e 0x8401181ff001a 0x7fc004800d0432))))) (q (q (q (q (w 0x644335402d8046 0x109407c827b05c2 0xb7c2ba84c10da2 0x364077872f0f42) (w 0x84024814f005a 0x30400680090a1a 0x184002402d8046 0x15d437f84c1083e)) (q (w 0x143401080ef04d2 0x8c06080a90012 0xbe016800d00be 0xae41d584df0cb1) (w 0x10941f3825f0cd6 0xb2444385750982 0x2a4004850d0092 0x17c01180b30182))) (q (q (w 0x734010800d02ae 0xe6017802d0406 0x146024806108d5 0x134404a84eb116d) (w 0x83c08c824f10fe 0x1442cc86b705b2 0x8d40da800d0092 0xc4002856d115e)) (q (w 0x6cc20f801b006a 0x540c28077084a 0x80c0e8802f0072 0x124016805f02ae) (w 0x240058021001a 0x8c05980c10152 0x64c39c807e8013 0x1e8439784250112)))) (q (q (q (w 0x12416480a90182 0x3cc0778009004a 0x2ac003400b801a 0x142421c801f008e) (w 0x87c16586fb062e 0x13ec27387610e36 0xb8415583ab09fa 0x49c2c2850300fe)) (q (w 0x3ac07782c90e5e 0x4024827b001a 0x10e40238074800f 0xeac37d85090596) (w 0xb84024827b0556 0x214400140158002 0xde447980110dc6 0x2bc012800d001e))) (q (q (w 0x52007c3270012 0x13ec2738761043e 0x644147812909fa 0xb84024827b0556) (w 0xa340208032802b 0xebc35c8297023e 0x1cec2f6846d06da 0x166c2e0800f0156)) (q (w 0x9400a86c70bd6 0x7413d80e101b2 0x3cc1e38425000e 0x2bc02482c9001a) (w 0x47c35c40158012 0x3c01b83690af2 0xaac156859b0b82 0xd541a8804d0552)))))) (q (q (q (q (q (w 0x1d8427c874f009e 0x13d427884ed093e 0x82c17080150326 0x1c07080d9004a) (w 0x12400680f3084a 0x1e0008009015e 0x47c2b8841f0031 0x107c143400f8d46)) (q (w 0x12400780490592 0x1e00680f3000e 0x2c00380f101bd 0xcbc37e4007801a) (w 0x20240b38613000a 0x5a429f81a30eb2 0x940888089029e 0x161c024827b078e))) (q (q (w 0x3402c8009015e 0xe02580028017 0x2ac1d782970106 0x127c08f8563006e) (w 0x181427a882f0022 0x205c1b8836d055a 0x3439d85ed08da 0x17f4024827b0416)) (q (w 0x161c00e85c90c0e 0x60008009015e 0xcbc00880030c25 0x161c012800d010a) (w 0x201a001c009015e 0x2c00185ed0002 0x172c02c86030b52 0x36402480070fb2)))) (q (q (q (w 0x38407580f301de 0x11b43024001801a 0x16a400b80030022 0x182c2e580590c06) (w 0x3bc06c8009004a 0x3407080eb01e6 0xb8c35b40078002 0x1aa42df80430556)) (q (w 0x30421284290daa 0x38407980d90092 0x3bc01d400b801a 0x26a007c00d01d6) (w 0x30400584290086 0x240578007001e 0x57c30540078002 0x4dc3d0811101be))) (q (q (w 0x400380f10112 0x3cc0778009004a 0x2222000c00d01d6 0x19c11081bd011e) (w 0x8a411288c50366 0x1a8420f80df03a2 0x56c01e84250222 0x1c342ba868f00f6)) (q (w 0x3ac07080010c02 0x9400680ef01e6 0x294000c009015e 0x2e0008112800f) (w 0x2ec0fd81b90465 0x1954000800d0016 0x240128601000e 0x15d4413870c8017))))) (q (q (q (q (w 0x1804003800b00ee 0x3e0048025001a 0x1dc29980010465 0x1c00686550016) (w 0x4600480250c02 0x2c00881ab001d 0x2e00480250c02 0x61400380a3010d)) (q (w 0xaac0ed400f801a 0x9ec15c85e10023 0x140c260825f0756 0x402482c90266) (w 0x12200ac17b0016 0x236400a40118022 0x61400380690852 0x56007800d030e))) (q (q (w 0x400485450019 0x85c03084da8033 0x2a405d86ff0982 0x28420f8113000a) (w 0x3c00a80170032 0x34003817f030a 0x2c0008009004a 0x1014040803e801f)) (q (w 0x13cc2f884350162 0x9ec30283150232 0x182c14a842d006a 0x17f401280490592) (w 0x183406080a90a8a 0x44c0fd87d9018e 0x161c197800d0002 0x560058009015e)))) (q (q (q (w 0x1814127811f0ee5 0x16a429481710956 0x180c1d481e10df6 0x82c024808900b2) (w 0x31c3068009004a 0x4006822f046a 0xd8407b86048033 0x5c20d801906c6)) (q (w 0x5cc309832f002a 0x4c10b816f02ea 0x1f640fd818100b6 0x3408985450152) (w 0x5ec0058001004a 0x4e00480af0b0e 0x1e42a085110115 0x1841f180a908ee))) (q (q (w 0x24105800d0092 0x56005832f0002 0x1812009c00f0025 0x12416981390fae) (w 0x6420c80048033 0x209c06486028033 0xb2430683ab0022 0x1a40bd8009004a)) (q (w 0x4c02987d900f2 0x9ec000800d001e 0x182c00c80490016 0x11ec0d34011801e) (w 0x4cc02c802b0e12 0x209c22b81830192 0x9402482c9002e 0x1f6403c85fd0012))))))))) (q (q (q (q (w 0x34007801300a6 0x112007c0110002 0x180c03980cf0006 0x12416480c900b2) (w 0x40048025001a 0x44c30685fd0016 0x400681a90282 0xb2406480268007)) (q (w 0x24012800d0092 0x44c306800b0002 0x1bbc10b8613065e 0x209c10481d10006) (w 0x400781a90016 0x240578587001a 0x32001c0190c16 0x1084064400b8466))) (q (q (w 0x5c08982c100b2 0x2c0eb81fb0006 0x6a401280490592 0x340048001001e) (w 0x7ec21280288007 0x2401284c503ae 0x4006800f0352 0x85c04b40118006)) (q (w 0x17d400a82450cea 0x19ac214803d0982 0x14cc2c285e1084a 0x7ec20f8733000a) (w 0x2bc119823103ae 0x4006800f0012 0xe0088003000e 0x2400181fd00b9)))) (q (q (w 0x36c1174005801a 0x7e40b48001001a 0x1e00280090006 0x1643d1819700c5) (w 0x7e4002800b000e 0x3400480010006 0x47c0b086228003 0x42fb841f0c56)) (w 0x425285f68007 0x400185650092 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h31 h32 h40 h55 h59 h61 h79 h80 h95 h111 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1871611 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z1388 u95 95),(R u119 Z2739 119),(R Z4023 u23 23)⟩,⟨Z349,Z1780,(R (R Z3119 u123 123) u128 128),Z4107⟩,⟨(R u80 Z701 80),(R u98 Z2152 98),Z3741,(R u80 Z701 80)⟩,⟨Z1057,Z2362,Z3917,Z1057⟩⟩,⟨⟨(R u1 Z100 1),(R Z1446 u96 96),(R u127 (R u119 Z2843 119) 127),(R Z4040 u27 27)⟩,⟨Z472,(R u98 Z1840 98),Z3323,Z4123⟩,⟨(R u80 Z816 80),(R (R Z2219 u111 111) u123 123),Z3803,(R u80 Z816 80)⟩,⟨(R u82 Z1120 82),Z2435,Z3938,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z193 u66 66),Z1533,Z2946,(R Z4058 u29 29)⟩,⟨(R u79 Z555 79),(R u98 Z1936 98),Z3506,Z4140⟩,⟨(R u82 Z906 82),Z2261,Z3858,(R u82 Z906 82)⟩,⟨Z1214,(R u98 (R u82 Z2583 82) 98),Z3956,Z1214⟩⟩,⟨⟨Z276,(R u98 (R u65 Z1695 65) 98),Z2998,Z4089⟩,⟨(R u79 Z647 79),Z2076,Z3680,Z4159⟩,⟨Z964,(R (R Z2326 u111 111) u125 125),Z3899,Z964⟩,⟨Z1285,Z2647,Z3998,Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z1393 u95 95) u123 123),Z2767,(R Z4027 u23 23)⟩,⟨(R u1 Z420 1),Z1790,Z3177,Z4111⟩,⟨Z722,(R u98 Z2160 98),Z3760,Z722⟩,⟨Z1069,Z2367,(R Z3924 u29 29),Z1069⟩⟩,⟨⟨(R u65 Z126 65),Z1490,(R u127 (R u119 Z2850 119) 127),(R Z4045 u27 27)⟩,⟨Z512,Z1854,Z3335,Z4127⟩,⟨(R u18 (R u1 Z833 1) 18),Z2229,Z3809,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u119 Z1165 119),Z2488,(R Z3943 u23 23),(R u119 Z1165 119)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1552 u96 96),(R (R Z2960 u123 123) u125 125),(R Z4062 u29 29)⟩,⟨Z565,Z1958,Z3555,Z4144⟩,⟨(R u82 Z912 82),Z2273,Z3863,(R u82 Z912 82)⟩,⟨(R Z1233 u96 96),(R (R Z2615 u55 55) u59 59),(R Z3981 u23 23),(R Z1233 u96 96)⟩⟩,⟨⟨Z300,(R u98 Z1732 98),Z3015,Z4093⟩,⟨Z654,Z2102,Z3686,Z4163⟩,⟨(R u82 Z998 82),Z2333,Z3904,(R u82 Z998 82)⟩,⟨(R u82 Z1319 82),Z2665,Z4006,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1423,Z2788,(R Z4031 u23 23)⟩,⟨(R u65 Z446 65),Z1795,(R (R Z3201 u61 61) u64 64),Z4115⟩,⟨(R u79 Z761 79),(R (R Z2191 u47 47) u59 59),Z3784,(R u79 Z761 79)⟩,⟨Z1076,Z2371,Z3929,Z1076⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1497 u95 95) u125 125),(R u40 Z2871 40),(R Z4049 u27 27)⟩,⟨Z541,Z1887,Z3439,Z4131⟩,⟨(R u82 (R u65 Z859 65) 82),Z2242,Z3830,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u119 Z1174 119),Z2525,Z3948,(R u119 Z1174 119)⟩⟩,⟨⟨(R u65 Z231 65),Z1659,Z2966,Z4080⟩,⟨(R u80 Z597 80),(R u40 Z2016 40),Z3614,Z4150⟩,⟨(R (R Z938 u23 23) u27 27),(R (R Z2299 u47 47) u61 61),Z3874,(R (R Z938 u23 23) u27 27)⟩,⟨Z1262,(R u119 Z2621 119),(R Z3986 u29 29),Z1262⟩⟩,⟨⟨Z332,(R u98 Z1739 98),(R (R Z3092 u59 59) u64 64),Z4098⟩,⟨(R u79 Z659 79),Z2111,Z3721,(R u79 Z659 79)⟩,⟨(R u82 Z1009 82),Z2338,Z3908,(R u82 Z1009 82)⟩,⟨(R u82 Z1328 82),Z2682,Z4012,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1430,(R u127 (R u119 Z2834 119) 127),(R Z4036 u27 27)⟩,⟨(R u65 Z452 65),(R u98 Z1827 98),(R (R Z3226 u125 125) u128 128),Z4119⟩,⟨(R u80 (R u79 Z807 79) 80),Z2198,Z3791,(R u80 (R u79 Z807 79) 80)⟩,⟨(R u82 Z1108 82),Z2377,Z3934,(R u82 Z1108 82)⟩⟩,⟨⟨Z159,(R u32 Z1516 32),(R (R Z2933 u59 59) u61 61),(R Z4054 u29 29)⟩,⟨Z548,Z1901,Z3495,Z4136⟩,⟨(R u18 (R Z900 u2 2) 18),Z2255,Z3839,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u32 Z1200 32),(R u34 (R u18 Z2551 18) 34),Z3952,(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R u1 Z1669 1) 34),Z2992,Z4084⟩,⟨Z618,(R u40 Z2031 40),Z3619,Z4155⟩,⟨Z952,Z2311,Z3881,Z952⟩,⟨Z1274,(R u119 Z2632 119),Z3993,Z1274⟩⟩,⟨⟨(R u79 Z341 79),Z1746,Z3111,Z4102⟩,⟨Z671,Z2116,Z3735,Z671⟩,⟨Z1021,Z2357,Z3913,Z1021⟩,⟨Z1369,Z2696,(R (R Z4018 u23 23) u29 29),Z1369⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z1389 u95 95) u123 123),(R Z2751 u125 125),(R Z4024 u23 23)⟩,⟨Z353,Z1781,(R (R Z3120 u123 123) u128 128),Z4108⟩,⟨Z707,(R u98 Z2154 98),Z3756,Z707⟩,⟨Z1058,Z2363,Z3918,Z1058⟩⟩,⟨⟨(R u65 Z117 65),Z1478,(R u127 (R u119 Z2846 119) 127),(R Z4041 u27 27)⟩,⟨(R Z509 u66 66),(R u98 Z1841 98),Z3325,Z4124⟩,⟨(R u80 Z821 80),(R (R Z2221 u111 111) u123 123),Z3805,(R u80 Z821 80)⟩,⟨Z1126,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3939,Z1126⟩⟩,⟨⟨Z194,Z1534,Z2948,(R Z4059 u29 29)⟩,⟨(R u79 Z556 79),(R u98 Z1937 98),Z3517,Z4141⟩,⟨(R u82 Z907 82),Z2262,Z3859,(R u82 Z907 82)⟩,⟨Z1224,(R u98 (R u82 Z2586 82) 98),Z3957,Z1224⟩⟩,⟨⟨Z281,(R u34 Z1714 34),Z3003,Z4090⟩,⟨(R u79 Z648 79),Z2083,Z3682,Z4160⟩,⟨Z966,(R (R Z2328 u111 111) u125 125),(R Z3900 u23 23),Z966⟩,⟨Z1286,Z2652,Z4000,Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1394,Z2768,(R Z4028 u23 23)⟩,⟨(R u1 Z423 1),Z1792,(R (R Z3198 u61 61) u64 64),Z4112⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z2161 98),Z3762,(R u80 (R u79 Z751 79) 80)⟩,⟨Z1071,Z2368,Z3926,Z1071⟩⟩,⟨⟨(R u65 Z127 65),(R Z1494 u95 95),(R u127 (R u119 Z2852 119) 127),(R Z4046 u27 27)⟩,⟨Z516,Z1866,Z3339,Z4128⟩,⟨(R u18 (R u1 Z836 1) 18),Z2230,Z3823,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1167,Z2499,(R Z3944 u27 27),Z1167⟩⟩,⟨⟨(R u65 Z221 65),(R u32 (R u31 Z1607 31) 32),(R (R Z2961 u123 123) u125 125),(R Z4063 u29 29)⟩,⟨Z569,(R (R Z1984 u47 47) u55 55),Z3559,Z4146⟩,⟨(R u82 Z914 82),Z2275,Z3866,(R u82 Z914 82)⟩,⟨(R Z1234 u96 96),(R (R Z2616 u55 55) u59 59),(R Z3982 u23 23),(R Z1234 u96 96)⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),(R u98 Z1735 98),Z3016,Z4094⟩,⟨(R u79 Z656 79),Z2103,Z3716,Z4164⟩,⟨(R u82 Z999 82),Z2335,Z3905,(R u82 Z999 82)⟩,⟨(R u82 Z1322 82),Z2673,Z4007,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1424,Z2794,(R Z4032 u23 23)⟩,⟨(R u65 Z447 65),Z1796,Z3222,Z4116⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z2193 u47 47) u59 59),Z3786,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u18 Z1083 18),Z2374,Z3930,(R u18 Z1083 18)⟩⟩,⟨⟨Z139,(R (R Z1499 u95 95) u125 125),(R (R Z2881 u55 55) u64 64),(R Z4051 u29 29)⟩,⟨(R u79 Z544 79),Z1893,Z3445,Z4132⟩,⟨(R u82 (R u65 Z862 65) 82),Z2250,Z3833,(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1176 u95 95),Z2537,Z3949,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z232 65),(R u34 (R u1 Z1663 1) 34),Z2969,Z4081⟩,⟨(R u80 Z610 80),(R u40 Z2019 40),Z3615,Z4152⟩,⟨Z948,(R (R Z2300 u47 47) u61 61),Z3875,Z948⟩,⟨Z1265,Z2623,Z3990,Z1265⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z1740 98),(R (R Z3093 u59 59) u64 64),Z4099⟩,⟨(R u79 Z660 79),Z2112,Z3722,(R u79 Z660 79)⟩,⟨(R u82 Z1010 82),Z2339,Z3909,(R u82 Z1010 82)⟩,⟨(R u82 Z1329 82),Z2690,Z4014,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1441 u96 96),(R u127 (R u119 Z2837 119) 127),(R Z4037 u27 27)⟩,⟨Z455,(R u98 Z1828 98),(R (R Z3227 u125 125) u128 128),Z4120⟩,⟨(R u80 (R u79 Z808 79) 80),Z2200,Z3799,(R u80 (R u79 Z808 79) 80)⟩,⟨(R u82 Z1109 82),Z2378,Z3935,(R u82 Z1109 82)⟩⟩,⟨⟨Z173,Z1519,(R (R Z2934 u59 59) u61 61),(R Z4055 u29 29)⟩,⟨(R u79 Z550 79),Z1903,Z3496,Z4137⟩,⟨(R u82 Z901 82),Z2256,Z3840,(R u82 Z901 82)⟩,⟨(R u32 Z1202 32),(R u34 (R u18 Z2557 18) 34),Z3953,(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 (R u65 Z1689 65) 98),Z2994,Z4085⟩,⟨Z625,Z2064,Z3620,Z4156⟩,⟨Z960,(R (R Z2323 u111 111) u125 125),Z3895,Z960⟩,⟨Z1277,(R u119 Z2633 119),Z3994,Z1277⟩⟩,⟨⟨(R u79 Z343 79),Z1763,Z3112,Z4103⟩,⟨(R Z694 u16 16),(R u98 Z2145 98),Z3737,(R Z694 u16 16)⟩,⟨Z1023,Z2358,Z3914,Z1023⟩,⟨Z1370,(R (R Z2721 u55 55) u61 61),(R Z4020 u23 23),Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z1390 u95 95) u123 123),Z2753,(R Z4025 u23 23)⟩,⟨(R Z402 u104 104),Z1782,(R Z3121 u123 123),Z4109⟩,⟨(R u80 Z713 80),(R u98 Z2157 98),Z3758,(R u80 Z713 80)⟩,⟨Z1063,Z2364,Z3921,Z1063⟩⟩,⟨⟨(R u65 Z118 65),Z1479,(R u127 (R u119 Z2847 119) 127),(R Z4043 u27 27)⟩,⟨(R Z510 u66 66),(R Z1850 u104 104),Z3328,Z4125⟩,⟨(R (R u80 Z829 80) u96 96),(R (R Z2222 u111 111) u123 123),Z3806,(R (R u80 Z829 80) u96 96)⟩,⟨(R u119 Z1159 119),(R u80 Z2474 80),Z3941,(R u119 Z1159 119)⟩⟩,⟨⟨(R u1 Z205 1),Z1535,Z2958,(R Z4060 u29 29)⟩,⟨(R u79 Z557 79),(R u98 Z1948 98),Z3524,Z4142⟩,⟨(R u82 Z909 82),Z2266,Z3860,(R u82 Z909 82)⟩,⟨Z1227,(R u98 (R u82 Z2587 82) 98),Z3958,Z1227⟩⟩,⟨⟨(R Z295 u66 66),(R u34 (R Z1729 u2 2) 34),Z3004,Z4091⟩,⟨Z650,Z2091,Z3683,Z4161⟩,⟨(R u18 Z974 18),Z2329,(R Z3901 u27 27),(R u18 Z974 18)⟩,⟨(R u18 Z1297 18),Z2654,Z4003,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1411 32),Z2781,(R Z4029 u23 23)⟩,⟨(R u65 Z440 65),Z1793,(R (R Z3199 u61 61) u64 64),Z4113⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z2163 98),Z3763,(R u80 (R u79 Z752 79) 80)⟩,⟨Z1072,Z2369,Z3927,Z1072⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1495 u95 95) u125 125),(R u119 Z2855 119),(R Z4047 u27 27)⟩,⟨Z521,Z1867,Z3341,Z4129⟩,⟨(R u18 (R u1 Z838 1) 18),Z2232,Z3828,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u119 Z1168 119),Z2511,(R Z3945 u29 29),(R u119 Z1168 119)⟩⟩,⟨⟨(R u65 Z225 65),(R u32 (R u31 Z1608 31) 32),(R (R Z2964 u123 123) u125 125),(R Z4064 u29 29)⟩,⟨(R Z588 u16 16),(R u119 Z2003 119),Z3560,Z4147⟩,⟨(R u82 (R Z916 u66 66) 82),Z2276,Z3868,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1235,(R (R Z2619 u55 55) u59 59),(R Z3984 u27 27),Z1235⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1736 98),Z3017,Z4095⟩,⟨(R u79 Z657 79),Z2106,Z3718,Z4165⟩,⟨(R u82 Z1000 82),Z2336,Z3906,(R u82 Z1000 82)⟩,⟨(R u82 Z1323 82),Z2678,Z4008,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1428,Z2799,(R Z4033 u23 23)⟩,⟨(R u65 Z449 65),Z1798,(R (R Z3224 u125 125) u128 128),Z4117⟩,⟨(R u80 (R u79 Z804 79) 80),(R (R Z2195 u47 47) u59 59),Z3787,(R u80 (R u79 Z804 79) 80)⟩,⟨(R u82 Z1103 82),Z2375,Z3931,(R u82 Z1103 82)⟩⟩,⟨⟨Z141,Z1500,(R (R Z2911 u104 104) u128 128),(R Z4052 u29 29)⟩,⟨(R u79 Z545 79),Z1898,Z3458,Z4134⟩,⟨(R u82 (R u65 Z864 65) 82),Z2252,Z3835,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1182,Z2538,Z3950,Z1182⟩⟩,⟨⟨(R u65 Z233 65),(R u34 (R u1 Z1666 1) 34),Z2972,Z4082⟩,⟨Z611,(R u40 Z2020 40),Z3616,Z4153⟩,⟨Z949,(R (R Z2302 u47 47) u61 61),Z3876,Z949⟩,⟨Z1268,(R u119 Z2626 119),Z3991,Z1268⟩⟩,⟨⟨(R u79 Z335 79),(R u98 Z1742 98),(R (R Z3094 u59 59) u64 64),Z4100⟩,⟨Z664,Z2114,Z3724,Z664⟩,⟨(R u82 Z1011 82),Z2345,Z3911,(R u82 Z1011 82)⟩,⟨(R u82 Z1331 82),Z2691,Z4016,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨Z88,(R Z1443 u96 96),(R u127 (R u119 Z2840 119) 127),(R Z4038 u27 27)⟩,⟨Z460,(R u98 Z1829 98),Z3317,Z4121⟩,⟨(R u80 (R u79 Z810 79) 80),Z2205,Z3800,(R u80 (R u79 Z810 79) 80)⟩,⟨(R u82 Z1113 82),Z2379,Z3936,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z188 u66 66),Z1520,(R (R Z2935 u59 59) u61 61),(R Z4056 u29 29)⟩,⟨(R u79 Z551 79),Z1904,Z3500,Z4138⟩,⟨(R u82 Z902 82),Z2257,Z3841,(R u82 Z902 82)⟩,⟨Z1211,(R u34 (R u18 Z2561 18) 34),Z3954,Z1211⟩⟩,⟨⟨Z249,(R u98 (R u65 Z1692 65) 98),Z2995,Z4086⟩,⟨(R (R Z639 u15 15) u29 29),Z2070,Z3632,Z4157⟩,⟨Z961,(R Z2324 u111 111),Z3896,Z961⟩,⟨Z1280,(R u119 Z2639 119),Z3996,Z1280⟩⟩,⟨⟨(R u79 Z344 79),Z1777,Z3113,Z4104⟩,⟨(R Z695 u16 16),(R u98 Z2148 98),Z3738,(R Z695 u16 16)⟩,⟨(R (R Z1044 u23 23) u29 29),Z2359,Z3915,(R (R Z1044 u23 23) u29 29)⟩,⟨Z1375,(R (R Z2724 u55 55) u61 61),(R Z4021 u23 23),Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1392 u95 95) u123 123),Z2755,(R Z4026 u23 23)⟩,⟨(R u1 Z417 1),Z1789,(R (R Z3122 u123 123) u128 128),Z4110⟩,⟨Z716,(R u98 Z2158 98),Z3759,Z716⟩,⟨Z1064,Z2365,(R Z3922 u23 23),Z1064⟩⟩,⟨⟨(R u65 Z125 65),Z1481,(R u127 (R u119 Z2849 119) 127),(R Z4044 u27 27)⟩,⟨(R Z511 u66 66),Z1852,Z3333,Z4126⟩,⟨Z830,Z2223,Z3808,Z830⟩,⟨(R u119 Z1162 119),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3942,(R u119 Z1162 119)⟩⟩,⟨⟨(R u1 Z206 1),Z1536,(R (R Z2959 u123 123) u125 125),(R Z4061 u29 29)⟩,⟨Z558,(R Z1955 u104 104),Z3553,Z4143⟩,⟨(R u82 Z910 82),Z2271,Z3861,(R u82 Z910 82)⟩,⟨(R Z1232 u96 96),Z2594,Z3960,(R Z1232 u96 96)⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1730 98),Z3013,Z4092⟩,⟨Z652,Z2093,Z3684,Z4162⟩,⟨(R u18 Z983 18),Z2332,(R Z3902 u29 29),(R u18 Z983 18)⟩,⟨(R u82 Z1316 82),Z2664,Z4005,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1413 32),Z2787,(R Z4030 u23 23)⟩,⟨(R u65 Z443 65),Z1794,(R (R Z3200 u61 61) u64 64),Z4114⟩,⟨(R u80 (R u79 Z755 79) 80),Z2170,Z3774,(R u80 (R u79 Z755 79) 80)⟩,⟨Z1074,Z2370,Z3928,Z1074⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1496 u95 95) u125 125),Z2859,(R Z4048 u27 27)⟩,⟨(R u79 Z539 79),Z1886,Z3388,Z4130⟩,⟨(R u18 (R u1 Z840 1) 18),Z2233,Z3829,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u119 Z1171 119),Z2512,Z3947,(R u119 Z1171 119)⟩⟩,⟨⟨(R u65 Z227 65),(R (R u32 (R Z1632 u16 16) 32) u64 64),Z2965,Z4079⟩,⟨(R Z590 u16 16),(R (R Z2006 u104 104) u111 111),Z3613,Z4148⟩,⟨Z917,(R (R Z2297 u47 47) u61 61),Z3873,Z917⟩,⟨(R (R Z1256 u27 27) u29 29),(R (R Z2620 u55 55) u59 59),(R Z3985 u29 29),(R (R Z1256 u27 27) u29 29)⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z1737 98),Z3071,Z4096⟩,⟨(R u79 Z658 79),Z2109,Z3719,(R u79 Z658 79)⟩,⟨(R u82 Z1007 82),Z2337,Z3907,(R u82 Z1007 82)⟩,⟨(R u82 Z1325 82),Z2681,Z4010,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1429,Z2802,(R (R Z4034 u27 27) u29 29)⟩,⟨(R u65 Z450 65),Z1799,(R (R Z3225 u125 125) u128 128),Z4118⟩,⟨(R u80 (R u79 Z805 79) 80),(R (R Z2196 u47 47) u59 59),Z3789,(R u80 (R u79 Z805 79) 80)⟩,⟨(R u82 Z1107 82),Z2376,Z3933,(R u82 Z1107 82)⟩⟩,⟨⟨Z146,(R u32 Z1515 32),Z2912,(R Z4053 u29 29)⟩,⟨Z546,Z1900,Z3488,Z4135⟩,⟨(R u82 (R u65 Z866 65) 82),Z2254,Z3837,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u32 Z1199 32),Z2539,Z3951,(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z237 65),(R u34 (R u1 Z1668 1) 34),Z2978,Z4083⟩,⟨Z615,(R u40 Z2021 40),Z3618,Z4154⟩,⟨Z951,Z2309,Z3879,Z951⟩,⟨Z1273,(R u119 Z2627 119),Z3992,Z1273⟩⟩,⟨⟨(R u79 Z340 79),(R u98 (R Z1745 u66 66) 98),(R (R Z3096 u59 59) u64 64),Z4101⟩,⟨Z669,Z2115,Z3733,Z669⟩,⟨(R u82 Z1012 82),Z2356,Z3912,(R u82 Z1012 82)⟩,⟨(R u82 Z1332 82),Z2694,(R (R Z4017 u23 23) u27 27),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1445 u96 96),(R u127 (R u119 Z2841 119) 127),(R Z4039 u27 27)⟩,⟨Z471,(R u98 Z1839 98),Z3321,Z4122⟩,⟨(R u80 (R u79 Z812 79) 80),(R (R Z2217 u111 111) u123 123),Z3801,(R u80 (R u79 Z812 79) 80)⟩,⟨(R u82 Z1115 82),Z2380,Z3937,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1532,(R (R Z2938 u59 59) u61 61),(R Z4057 u29 29)⟩,⟨Z554,(R u34 Z1911 34),Z3505,Z4139⟩,⟨(R u82 Z903 82),Z2258,Z3854,(R u82 Z903 82)⟩,⟨Z1212,(R u98 (R u82 Z2577 82) 98),Z3955,Z1212⟩⟩,⟨⟨Z261,(R u98 (R u65 Z1694 65) 98),Z2997,Z4087⟩,⟨(R u79 Z646 79),Z2074,Z3639,Z4158⟩,⟨Z963,(R (R Z2325 u111 111) u125 125),Z3898,Z963⟩,⟨Z1282,(R Z2644 u123 123),Z3997,Z1282⟩⟩,⟨⟨(R u79 Z346 79),Z1779,(R (R Z3118 u123 123) u128 128),Z4105⟩,⟨(R u80 Z699 80),(R u98 Z2151 98),Z3739,(R u80 Z699 80)⟩,⟨Z1051,Z2361,Z3916,Z1051⟩,⟨Z1381,(R (R Z2726 u55 55) u61 61),(R Z4022 u23 23),Z1381⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
