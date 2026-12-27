import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s1872410 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 68725718605901) (lf 16108011622) (lf 1161964990027153414)) (node (lf 1482925) (lf 1099011914909499570) (lf 1482925) (lf 1482925)) (node (lf 101717107957911) (lf 3539307) (lf 101717107957911) (lf 101717107957911)) (node (lf 15772377291) (lf 14631157850) (lf 15772377291) (lf 15772377291))) (node (node (lf 11745239183) (lf 63229100089443) (lf 11745239183) (lf 11745239183)) (node (lf 15637815465) (lf 139104664395965) (lf 15637815465) (lf 15637815465)) (node (lf 103916399648939) (lf 3539325) (lf 103916399648939) (lf 103916399648939)) (node (lf 132505178595473) (lf 13825949774) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 118209782161559) (lf 127008761233574) (lf 118209782161559) (lf 118209782161559)) (node (lf 12684992683) (lf 3522881) (lf 12684992683) (lf 12684992683)) (node (lf 175925887434800) (lf 123155503644696) (lf 175925887434800) (lf 175925887434800)) (node (lf 1540279456911474758) (lf 119860592590926) (lf 1540279456911474758) (lf 1540279456911474758))) (node (node (lf 14698373275) (lf 139104396091627) (lf 14698373275) (lf 14698373275)) (node (lf 1080961228892078224) (lf 3391835) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 126457663258823) (lf 14631026778) (lf 126457663258823) (lf 126457663258823)) (node (lf 119311441666201) (lf 126458467762266) (lf 119311441666201) (lf 119311441666201)))) (node (node (node (lf 1269903) (lf 123709890977949) (lf 16913399932) (lf 1269903)) (node (lf 1368103) (lf 68727329415253) (lf 1368103) (lf 1368103)) (node (lf 101167352135830) (lf 3473779) (lf 101167352135830) (lf 101167352135830)) (node (lf 1504246261309063238) (lf 15436464230) (lf 1504246261309063238) (lf 1504246261309063238))) (node (node (lf 13892837519) (lf 133056612303075) (lf 13892837519) (lf 13892837519)) (node (lf 1400875) (lf 2040049) (lf 1400875) (lf 1400875)) (node (lf 103366643826842) (lf 12483428368) (lf 103366643826842) (lf 103366643826842)) (node (lf 50033618214931) (lf 1523813) (lf 50033618214931) (lf 50033618214931))) (node (node (lf 12416393367) (lf 132506789404841) (lf 12416393367) (lf 12416393367)) (node (lf 96218744414351) (lf 3359055) (lf 96218744414351) (lf 96218744414351)) (node (lf 811075) (lf 10604478492) (lf 811075) (lf 811075)) (node (lf 118761685926038) (lf 138552290541646) (lf 118761685926038) (lf 118761685926038))) (node (node (lf 10671579279) (lf 16175145137) (lf 10671579279) (lf 10671579279)) (node (lf 133603213631667) (lf 3375457) (lf 133603213631667) (lf 133603213631667)) (node (lf 14564270279) (lf 15704768618) (lf 14564270279) (lf 14564270279)) (node (lf 1558296054712647706) (lf 138553095848026) (lf 1558296054712647706) (lf 1558296054712647706)))) (node (node (node (lf 1663131) (lf 1585320401323098192) (lf 1663131) (lf 1663131)) (node (lf 126455515512999) (lf 1693419988130136120) (lf 126455515512999) (lf 126455515512999)) (node (lf 8120639513) (lf 3424633) (lf 8120639513) (lf 8120639513)) (node (lf 114912858300615) (lf 16644423800) (lf 114912858300615) (lf 114912858300615))) (node (node (lf 7674638247921714299016) (lf 2007269) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 129205167038635) (lf 3162371) (lf 129205167038635) (lf 129205167038635)) (node (lf 8389107741) (lf 138548129792016) (lf 8389107741) (lf 8389107741)) (node (lf 133055269994707) (lf 1966266) (lf 133055269994707) (lf 133055269994707))) (node (node (lf 155033018785810) (lf 9150666052578913616040) (lf 155033018785810) (lf 155033018785810)) (node (lf 96768768655502) (lf 3490127) (lf 96768768655502) (lf 96768768655502)) (node (lf 1876181) (lf 119857237147676) (lf 1876181) (lf 1876181)) (node (lf 66526963769431) (lf 126458199326806) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 15100797085) (lf 1990771) (lf 15100797085) (lf 15100797085)) (node (lf 12685058227) (lf 3514795) (lf 12685058227) (lf 12685058227)) (node (lf 15638077641) (lf 16912728188) (lf 15638077641) (lf 15638077641)) (node (lf 120960977617098) (lf 16107962464) (lf 120960977617098) (lf 120960977617098)))) (node (node (node (lf 11611119757) (lf 1843421) (lf 11611119757) (lf 11611119757)) (node (lf 12416524455) (lf 2072701) (lf 12416524455) (lf 12416524455)) (node (lf 136901614297257) (lf 3391869) (lf 136901614297257) (lf 136901614297257)) (node (lf 1712209) (lf 14362787926) (lf 1712209) (lf 1712209))) (node (node (lf 47830433718291) (lf 127008828350631) (lf 47830433718291) (lf 47830433718291)) (node (lf 15772115115) (lf 3383707) (lf 15772115115) (lf 15772115115)) (node (lf 139100906021037) (lf 10201096216) (lf 139100906021037) (lf 139100906021037)) (node (lf 14832804051) (lf 14362001475) (lf 14832804051) (lf 14832804051))) (node (node (lf 120409073885339) (lf 129758144315562) (lf 120409073885339) (lf 120409073885339)) (node (lf 132503030849709) (lf 3473751) (lf 132503030849709) (lf 132503030849709)) (node (lf 56630687948871) (lf 1425566) (lf 56630687948871) (lf 56630687948871)) (node (lf 66526963769369) (lf 136353804124246) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 123155772539024) (lf 1666395090623021106) (lf 123155772539024) (lf 123155772539024)) (node (lf 16443187381) (lf 3506535) (lf 16443187381) (lf 16443187381)) (node (lf 50033081294923) (lf 1523886) (lf 50033081294923) (lf 50033081294923)) (node (lf 1810525) (lf 1966309) (lf 1810525) (lf 1810525))))) (node (node (node (node (lf 2617434119) (lf 68725718605853) (lf 133056342933606) (lf 2617434119)) (node (lf 1876141) (lf 133605831098546) (lf 1876141) (lf 1876141)) (node (lf 101717107859607) (lf 3482023) (lf 101717107859607) (lf 101717107859607)) (node (lf 7315497035) (lf 15033811040) (lf 7315497035) (lf 7315497035))) (node (node (lf 96217938927759) (lf 133606435250403) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416524425) (lf 2072825) (lf 12416524425) (lf 12416524425)) (node (lf 103916399648923) (lf 3383707) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728595) (lf 14362820694) (lf 1728595) (lf 1728595))) (node (node (lf 118209782210711) (lf 66527500755017) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685025453) (lf 3547567) (lf 12685025453) (lf 12685025453)) (node (lf 581699) (lf 16107372568) (lf 581699) (lf 581699)) (node (lf 1540279456911474710) (lf 16107814990) (lf 1540279456911474710) (lf 1540279456911474710))) (node (node (lf 1286173) (lf 9298240007367613317292) (lf 1286173) (lf 1286173)) (node (lf 1466419) (lf 3473755) (lf 1466419) (lf 1466419)) (node (lf 126458200129735) (lf 15033679968) (lf 126458200129735) (lf 126458200129735)) (node (lf 136903762043033) (lf 16107913306) (lf 136903762043033) (lf 136903762043033)))) (node (node (node (lf 1400975) (lf 139103053766869) (lf 136355683172466) (lf 1400975)) (node (lf 100617059377319) (lf 136905641320629) (lf 100617059377319) (lf 100617059377319)) (node (lf 101167352037526) (lf 3506547) (lf 101167352037526) (lf 101167352037526)) (node (lf 1504246261309063182) (lf 15704899690) (lf 1504246261309063182) (lf 1504246261309063182))) (node (node (lf 13892968591) (lf 1876195) (lf 13892968591) (lf 13892968591)) (node (lf 102816082665643) (lf 2040033) (lf 102816082665643) (lf 102816082665643)) (node (lf 103366643761306) (lf 9664225296) (lf 103366643761306) (lf 103366643761306)) (node (lf 120410953392339) (lf 1876154) (lf 120410953392339) (lf 120410953392339))) (node (node (lf 7969822186296669536392) (lf 136904835915945) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 792729753094504590) (lf 3408207) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 11953940565911115726914) (lf 11678220316) (lf 11953940565911115726914) (lf 11953940565911115726914)) (node (lf 118761685827734) (lf 119861129461846) (lf 118761685827734) (lf 118761685827734))) (node (node (lf 87421510402190) (lf 132506789224625) (lf 87421510402190) (lf 87421510402190)) (node (lf 133053122248883) (lf 3408225) (lf 133053122248883) (lf 133053122248883)) (node (lf 15638012103) (lf 1966238) (lf 15638012103) (lf 15638012103)) (node (lf 1558296054712582170) (lf 15369764960) (lf 1558296054712582170) (lf 1558296054712582170)))) (node (node (node (lf 1663147) (lf 193520556802136) (lf 1663147) (lf 1663147)) (node (lf 7046766631) (lf 1693419987324829752) (lf 7046766631) (lf 7046766631)) (node (lf 101717107974297) (lf 3449251) (lf 101717107974297) (lf 101717107974297)) (node (lf 114363102478478) (lf 16912859260) (lf 114363102478478) (lf 114363102478478))) (node (node (lf 5570256915) (lf 1612345848116297798) (lf 5570256915) (lf 5570256915)) (node (lf 12550791339) (lf 3227907) (lf 12550791339) (lf 12550791339)) (node (lf 103916399665309) (lf 10604445720) (lf 103916399665309) (lf 103916399665309)) (node (lf 133055538430163) (lf 16241868914) (lf 133055538430163) (lf 133055538430163))) (node (node (lf 10671595675) (lf 1630362445917470762) (lf 10671595675) (lf 10671595675)) (node (lf 96218677297294) (lf 3359063) (lf 96218677297294) (lf 96218677297294)) (node (lf 125358554317000) (lf 123155772080156) (lf 125358554317000) (lf 125358554317000)) (node (lf 53332287348761) (lf 128657222615126) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 10671562897) (lf 1666395641519816786) (lf 10671562897) (lf 10671562897)) (node (lf 12148170901) (lf 3359079) (lf 12148170901) (lf 12148170901)) (node (lf 15638012041) (lf 1425443) (lf 15638012041) (lf 15638012041)) (node (lf 120960977617050) (lf 133055940280416) (lf 120960977617050) (lf 120960977617050)))) (node (node (node (lf 1171471) (lf 1843417) (lf 1171471) (lf 1171471)) (node (lf 11342766217) (lf 1711436585662906428) (lf 11342766217) (lf 11342766217)) (node (lf 136901614297241) (lf 3416479) (lf 136901614297241) (lf 136901614297241)) (node (lf 53331750412305) (lf 1876150) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 47830433718279) (lf 127558852821190) (lf 47830433718279) (lf 47830433718279)) (node (lf 1053944579064430763) (lf 3522841) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 139100906021021) (lf 113259898847256) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443416787) (lf 15033172035) (lf 16443416787) (lf 16443416787))) (node (node (lf 12550660251) (lf 1062978719843958954) (lf 12550660251) (lf 12550660251)) (node (lf 97318524493969) (lf 3490135) (lf 97318524493969) (lf 97318524493969)) (node (lf 47834057990151) (lf 1491102) (lf 47834057990151) (lf 47834057990151)) (node (lf 119311441764505) (lf 138552827412566) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 10773348927599370633250) (lf 133605898215603) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 12685058197) (lf 3309929) (lf 12685058197) (lf 12685058197)) (node (lf 58829979639883) (lf 1425475) (lf 58829979639883) (lf 58829979639883)) (node (lf 68725987057755) (lf 16242221170) (lf 68725987057755) (lf 68725987057755))))) (node (node (node (node (lf 109962438312073) (lf 68725987057693) (lf 16108044394) (lf 109962438312073)) (node (lf 1876149) (lf 2007157) (lf 1876149) (lf 1876149)) (node (lf 100617327796375) (lf 3359091) (lf 100617327796375) (lf 100617327796375)) (node (lf 15906480331) (lf 1425509) (lf 15906480331) (lf 15906480331))) (node (node (lf 113810124972175) (lf 128658297356515) (lf 113810124972175) (lf 113810124972175)) (node (lf 15637881001) (lf 2072817) (lf 15637881001) (lf 15637881001)) (node (lf 846779546229620890) (lf 83572547584016) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 50033618231379) (lf 14631256154) (lf 50033618231379) (lf 50033618231379))) (node (node (lf 10330573028832560988180) (lf 13282196222757233557544) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 15906250925) (lf 3178821) (lf 15906250925) (lf 15906250925)) (node (lf 614467) (lf 136349643374616) (lf 614467) (lf 614467)) (node (lf 1540279456911376406) (lf 133054732320846) (lf 1540279456911376406) (lf 1540279456911376406))) (node (node (lf 14832607389) (lf 16175177905) (lf 14832607389) (lf 14832607389)) (node (lf 102816619602099) (lf 3490139) (lf 102816619602099) (lf 102816619602099)) (node (lf 7047028745) (lf 1876126) (lf 7047028745) (lf 7047028745)) (node (lf 1794139) (lf 133055537627226) (lf 1794139) (lf 1794139)))) (node (node (node (lf 1663119) (lf 139103053766861) (lf 138554706460786) (lf 1663119)) (node (lf 127005875314855) (lf 9298276040562678857908) (lf 127005875314855) (lf 127005875314855)) (node (lf 100617260679318) (lf 3252619) (lf 100617260679318) (lf 100617260679318)) (node (lf 1504246261309030414) (lf 1966254) (lf 1504246261309030414) (lf 1504246261309030414))) (node (node (lf 113811198828687) (lf 1908965) (lf 113811198828687) (lf 113811198828687)) (node (lf 11745468587) (lf 1974497) (lf 11745468587) (lf 11745468587)) (node (lf 102816283967642) (lf 119856431841296) (lf 102816283967642) (lf 102816283967642)) (node (lf 133605361377491) (lf 15436562534) (lf 133605361377491) (lf 133605361377491))) (node (node (lf 1269787) (lf 8855486620552901755048) (lf 1269787) (lf 1269787)) (node (lf 96768768688294) (lf 3440975) (lf 96768768688294) (lf 96768768688294)) (node (lf 1745097) (lf 12483526684) (lf 1745097) (lf 1745097)) (node (lf 118211594469526) (lf 123159664394326) (lf 118211594469526) (lf 118211594469526))) (node (node (lf 10671595673) (lf 16174948529) (lf 10671595673) (lf 10671595673)) (node (lf 1482805) (lf 3440993) (lf 1482805) (lf 1482805)) (node (lf 13490512009) (lf 16241639538) (lf 13490512009) (lf 13490512009)) (node (lf 1558295504352788506) (lf 126458870415456) (lf 1558295504352788506) (lf 1558295504352788506)))) (node (node (node (lf 909820593553129612) (lf 193520556802128) (lf 909820593553129612) (lf 909820593553129612)) (node (lf 7046766601) (lf 16712016057) (lf 7046766601) (lf 7046766601)) (node (lf 136901614297269) (lf 3187075) (lf 136901614297269) (lf 136901614297269)) (node (lf 114363102445710) (lf 1523894) (lf 114363102445710) (lf 114363102445710))) (node (node (lf 116560313417877) (lf 1612345298024710182) (lf 116560313417877) (lf 116560313417877)) (node (lf 129205167055019) (lf 3449251) (lf 129205167055019) (lf 129205167055019)) (node (lf 139100906021045) (lf 11678187544) (lf 139100906021045) (lf 139100906021045)) (node (lf 7852433429) (lf 16644522104) (lf 7852433429) (lf 7852433429))) (node (node (lf 102815008792731) (lf 1630361895557480490) (lf 102815008792731) (lf 102815008792731)) (node (lf 1450033) (lf 3408215) (lf 1450033) (lf 1450033)) (node (lf 1630279) (lf 16107405340) (lf 1630279) (lf 1630279)) (node (lf 48934106505241) (lf 16107880534) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 15100797081) (lf 1666395641519816754) (lf 15100797081) (lf 15100797081)) (node (lf 16443154611) (lf 3408231) (lf 16443154611) (lf 16443154611)) (node (lf 8560262142083443769480) (lf 1523747) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 120960977551514) (lf 136354475212896) (lf 120960977551514) (lf 120960977551514)))) (node (node (node (lf 43431850270727) (lf 1843409) (lf 43431850270727) (lf 43431850270727)) (node (lf 15637749927) (lf 1711436585126035516) (lf 15637749927) (lf 15637749927)) (node (lf 833265998702641304) (lf 3441021) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 132505178595533) (lf 16241836146) (lf 132505178595533) (lf 132505178595533))) (node (node (lf 100615985504407) (lf 127558852821158) (lf 100615985504407) (lf 100615985504407)) (node (lf 7315365933) (lf 3244315) (lf 7315365933) (lf 7315365933)) (node (lf 1135011022027194524) (lf 117657945423896) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 14832803989) (lf 15704342595) (lf 14832803989) (lf 14832803989))) (node (node (lf 14698143899) (lf 129207784521898) (lf 14698143899) (lf 14698143899)) (node (lf 132503030849705) (lf 3539287) (lf 132503030849705) (lf 132503030849705)) (node (lf 56630151012359) (lf 1523870) (lf 56630151012359) (lf 56630151012359)) (node (lf 136904298930391) (lf 123159932829786) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 1417385) (lf 134156727894194) (lf 1417385) (lf 1417385)) (node (lf 16443220149) (lf 3457387) (lf 16443220149) (lf 16443220149)) (node (lf 14698537163) (lf 13825851470) (lf 14698537163) (lf 14698537163)) (node (lf 53332555816989) (lf 16644874360) (lf 53332555816989) (lf 53332555816989))))) (node (node (node (node (lf 1269901) (lf 139103322218715) (lf 16242311282) (lf 1269901)) (node (lf 125356406571176) (lf 68727597867123) (lf 125356406571176) (lf 125356406571176)) (node (lf 101167352135846) (lf 3391859) (lf 101167352135846) (lf 101167352135846)) (node (lf 1695823) (lf 1876142) (lf 1695823) (lf 1695823))) (node (node (lf 11745353871) (lf 133056343867619) (lf 11745353871) (lf 11745353871)) (node (lf 15637749897) (lf 2072801) (lf 15637749897) (lf 15637749897)) (node (lf 103366643826858) (lf 11678122000) (lf 103366643826858) (lf 103366643826858)) (node (lf 63228026216531) (lf 15033909344) (lf 63228026216531) (lf 63228026216531))) (node (node (lf 10330573028832560988168) (lf 136905372803303) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 15906349229) (lf 3293509) (lf 15906349229) (lf 15906349229)) (node (lf 680003) (lf 138548666662936) (lf 680003) (lf 680003)) (node (lf 1540278906820018198) (lf 136353267253326) (lf 1540278906820018198) (lf 1540278906820018198))) (node (node (lf 121508719730837) (lf 16175145169) (lf 121508719730837) (lf 121508719730837)) (node (lf 133602945179827) (lf 3318163) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027399367) (lf 15436333158) (lf 14027399367) (lf 14027399367)) (node (lf 1558296054712647754) (lf 136354072559706) (lf 1558296054712647754) (lf 1558296054712647754)))) (node (node (node (lf 1400987) (lf 1843297) (lf 138555109113976) (lf 1400987)) (node (lf 127005875364007) (lf 2039929) (lf 127005875364007) (lf 127005875364007)) (node (lf 1515577) (lf 3375481) (lf 1515577) (lf 1515577)) (node (lf 1504245711217672206) (lf 16241770610) (lf 1504245711217672206) (lf 1504245711217672206))) (node (node (lf 14027202705) (lf 1941733) (lf 14027202705) (lf 14027202705)) (node (lf 12550774955) (lf 138555110064352) (lf 12550774955) (lf 12550774955)) (node (lf 1548349) (lf 136349106503696) (lf 1548349) (lf 1548349)) (node (lf 119861130461395) (lf 15704997994) (lf 119861130461395) (lf 119861130461395))) (node (node (lf 50029725442067) (lf 9150634525732254580904) (lf 50029725442067) (lf 50029725442067)) (node (lf 96768768688270) (lf 3457359) (lf 96768768688270) (lf 96768768688270)) (node (lf 1876169) (lf 117658213859356) (lf 1876169) (lf 1876169)) (node (lf 1777753) (lf 15369683030) (lf 1777753) (lf 1777753))) (node (node (lf 10671595665) (lf 1085497268139327664) (lf 10671595665) (lf 10671595665)) (node (lf 12416622771) (lf 3490145) (lf 12416622771) (lf 12416622771)) (node (lf 14564335817) (lf 16644292728) (lf 14564335817) (lf 14564335817)) (node (lf 121510733439179) (lf 128657893703776) (lf 121510733439179) (lf 121510733439179)))) (node (node (node (lf 11611021453) (lf 193520556769360) (lf 11611021453) (lf 11611021453)) (node (lf 11879653543) (lf 1121530463204868280) (lf 11879653543) (lf 11879653543)) (node (lf 101717107875993) (lf 3375485) (lf 101717107875993) (lf 101717107875993)) (node (lf 113813011087502) (lf 1491011) (lf 113813011087502) (lf 113813011087502))) (node (node (lf 1237015) (lf 128108608413863) (lf 1237015) (lf 1237015)) (node (lf 15772016811) (lf 3547567) (lf 15772016811) (lf 15772016811)) (node (lf 103916399599773) (lf 12483493912) (lf 103916399599773) (lf 103916399599773)) (node (lf 14564368595) (lf 16912957564) (lf 14564368595) (lf 14564368595))) (node (node (lf 12550643867) (lf 129758144512170) (lf 12550643867) (lf 12550643867)) (node (lf 97318524526737) (lf 3424599) (lf 97318524526737) (lf 97318524526737)) (node (lf 56630151028807) (lf 138548935098396) (lf 56630151028807) (lf 56630151028807)) (node (lf 66526426882073) (lf 133055269191766) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 15100797073) (lf 1666395641519685682) (lf 15100797073) (lf 15100797073)) (node (lf 12685090997) (lf 3424615) (lf 12685090997) (lf 12685090997)) (node (lf 1663051) (lf 1491118) (lf 1663051) (lf 1663051)) (node (lf 120410617757850) (lf 138553498501216) (lf 120410617757850) (lf 120410617757850)))) (node (node (node (lf 10671497359) (lf 1859683) (lf 10671497359) (lf 10671497359)) (node (lf 12416589993) (lf 16980549821) (lf 12416589993) (lf 12416589993)) (node (lf 1116994424494424216) (lf 3506557) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 132505178595529) (lf 1523779) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 118208171548823) (lf 127558852591782) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879686315) (lf 3309861) (lf 11879686315) (lf 11879686315)) (node (lf 499769) (lf 119856968712216) (lf 499769) (lf 499769)) (node (lf 1761367) (lf 1966147) (lf 1761367) (lf 1761367))) (node (node (lf 120409073901723) (lf 1941613) (lf 120409073901723) (lf 120409073901723)) (node (lf 132503030849681) (lf 3359067) (lf 132503030849681) (lf 132503030849681)) (node (lf 117661570236615) (lf 14362591318) (lf 117661570236615) (lf 117661570236615)) (node (lf 123709622509721) (lf 15369715802) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 1876137) (lf 134156727763122) (lf 1876137) (lf 1876137)) (node (lf 101717107957927) (lf 3506539) (lf 101717107957927) (lf 101717107957927)) (node (lf 15772278987) (lf 14362722390) (lf 15772278987) (lf 15772278987)) (node (lf 68725718605909) (lf 16913309820) (lf 68725718605909) (lf 68725718605909))))))
set_option maxRecDepth 65536 in
private def p1872410 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64a208c1990325 0xbca209c19702ce 0xadc16042f38646 0xb060f08152856f) (w 0xc4420ac31305d9 0x10660888290882f 0x1ec16382e7057d 0x264084407b8296)) (q (w 0x65c2098162857f 0x106e05a80d28827 0x41a20ec0e9024d 0x107e046823f014a) (w 0x93a210c04300d5 0x72a11bc16b046e 0x8f20b7c16702de 0xc6c175424f811e))) (q (q (w 0x9c1bb44238632 0x109e0138392884b 0xbba214c2b9062d 0xc0c167442b85e2) (w 0xb4617882d0859f 0xba4216c32305bd 0x10c62168316885f 0xb5a0edc1db0581)) (q (w 0xc8c16942c18626 0xb3221ac30f0867 0x23c08644378582 0x54e10681528873) (w 0x714106c43305d1 0xc6c18c443b842a 0x10fe01680ce887b 0x8ac220c23104f9)))) (q (q (q (w 0x111602f806a8887 0x111e014802706f9 0x16c224c02700d5 0x113605a82588897) (w 0xb22227c02d00d5 0x114e17484518646 0xb54170c31b05c1 0x6f4033803488ab)) (q (w 0x23c069406781f6 0x64c0b1801301f7 0xf820dec02b032a 0x34a1f0c403034e) (w 0x4c41c944038166 0x8841b444578696 0x8841f7436986da 0xd6079803487df))) (q (q (w 0xe42079c0b3019d 0xf7222cc37f03a2 0xd4e1a983f70406 0xfde06080c704b1) (w 0xc1222dc3230609 0xc3c14943058852 0xa6c15a831c8527 0x3dc09442b58622)) (q (w 0xc54158431181de 0xc56143836e8563 0xbd218ec31b060d 0x9e411a83070636) (w 0xc1e18a837085eb 0xa6a13bc28704ed 0xdc0354315850e 0x89e11582268853))))) (q (q (q (q (w 0x1176005800d04b9 0x54a130c26104ad 0xc0c17e41538416 0x30406180ce8417) (w 0x118604b80ce88bf 0x4b2012c02500f1 0xc4c17b446380be 0xafe15f809085ef)) (q (w 0x64a189c0090325 0x1f408f4465805a 0x11a60eb829088cf 0x2dc069446b850e) (w 0x11be016819688db 0xa72238c2bf0219 0xb1215cc2b9062e 0xac60a580010562))) (q (q (w 0x4b2162c0e90219 0x3f409e447381d2 0x8ac11244758542 0x11de0748282844b) (w 0xac211cc239044d 0x59c11f417982f2 0x440f8423f82e2 0x17c09441f183e6)) (q (w 0xae615c82de8563 0x28e051816d0009 0xb7e0e2820d042d 0x79c17e830305c5) (w 0xc0e0bd82fd84aa 0x3d607a80fd024d 0x4f2230c46101a5 0x441894479854e)))) (q (q (q (w 0x7a421782128627 0x11f6074827c88f7 0x11fe10b84530311 0x84a240c12f0255) (w 0x11ca16bc2d7082a 0x92411e44158172 0xbac1094249811a 0xd2a18cc3190636)) (q (w 0x7ec0fe83930276 0x120e156838c8637 0xb6a242c02900d5 0x24408342db85e2) (w 0x10be2178214890f 0x70a244c0e906f1 0x8f2160c2ed0582 0x9f2125c24b011a))) (q (q (w 0x8ea145c28b01ce 0x3f409442ed82be 0x52e163814a8917 0x912163c2a70705) (w 0x24e11982350126 0x9160c584530429 0xc0d481a502f1 0x8d40c481c10486)) (q (w 0xbe416482d30466 0xbbc17482f10646 0xe0ac82110876 0xdda0d2c2f105c9) (w 0x1840fb42118912 0x90e152838c8467 0xb261ac804306ed 0xa3211bc22d046d)))))) (q (q (q (q (q (w 0x8b4126428d8462 0x9461168250849b 0x11b2117c22f04c5 0x5140bc4263804e) (w 0xe0e8800282f3 0xaea000c2b30001 0xc3400042b38586 0x52e173814a8003)) (q (w 0x8da114c22b0451 0xb841654237813a 0xb0e21b818e8577 0x6ee13e81bb0505) (w 0x4a20f6c45503d9 0x5740c642cb80aa 0xaec0f3415d803a 0xb4e21881e88577))) (q (q (w 0xa42167c2cf031d 0x80c09882b5856a 0x17c0fa42e1850e 0xb9e143839285cb) (w 0x21a177c07106b1 0xfc0e442f1870e 0xc3618c829a807f 0x12a191c18103e9)) (q (w 0x5ac11e4431806a 0xb04109443b8482 0x4ac07880ea8583 0x15c09540eb825a) (w 0x5640e044538172 0x7c60d881f088db 0xbc2244c0e9020d 0x69c236448d8272)))) (q (q (q (w 0x123e074812888db 0x1232248c05f0255 0x3a4243448d81ee 0x124e21981c0890f) (w 0x42220bc4170425 0x6dc0d94495807a 0x126616d830a892f 0x71a24dc1a70385)) (q (w 0xe4222ac1e708aa 0x814186449d83ae 0xad614382b4893f 0xe52250c1d306fd) (w 0x25c04344a380b6 0x34c067845f01e2 0xe54059812b025a 0x1094251839b06ee))) (q (q (w 0x96413280ce812f 0x128e059812a884b 0x502252c0b50259 0x2e409644a78222) (w 0x12ae02f81f68953 0x21a256c0f10259 0x7f423d439b8736 0x12c609d812a895f)) (q (w 0xa4a259c02d0329 0x66c23f42938866 0x564161846c896b 0x69c0f6846c8587) (w 0x116c187841883db 0x3c6078813c8833 0x41409644b78186 0x1aa25dc0d30973))))) (q (q (q (q (w 0x125c0e544bd80b6 0x12fe00780d2892f 0x7340e4816902c1 0x130e05980ea8983) (w 0x42a262c0270841 0x125c0e644c7811e 0x125e12f825a839b 0x8cc0d881b903e9)) (q (w 0x67e0cf81628363 0x58a0b5c16b02c5 0x61412e416382d2 0x10bc0f5418584ae) (w 0xeac04341b983fa 0x132600480ce885f 0x4aa265c05b0255 0xd9404380ab0992))) (q (q (w 0xd8c156836a899b 0x3fc264812c86c7 0x133404380c1019a 0xd7408b811306b2) (w 0xdaa267c36506b6 0x133e1ac84cf01b2 0x133c268c365010d 0x133e1ad81170226)) (q (w 0x6e2269c0d90991 0x3320dcc17b0336 0xa42056c0d9015a 0x5ec1224417882e) (w 0x10ec0af42458336 0x135e07b812689ab 0x136604f80990199 0x4aa249c1590925)))) (q (q (q (w 0x133a055c0ab08be 0x7d41c044db8892 0x109a26ec1f903fa 0x4bc246838f062a) (w 0x133c096812b01d2 0xde4057811b0722 0x10f408b811305e2 0x3426e821505d6)) (q (w 0xd2c19383830336 0xdf4036807300ea 0x1ac26d84cf0052 0x25c267411b899e) (w 0x126024811b084f 0x32a08dc0ef09ad 0xd5a246c09f0132 0xe921abc1fb03fa))) (q (q (w 0xe84194834d0372 0x13402d805d075e 0x135e02d83a68373 0x36407f81270761) (w 0x109c06780d308be 0x117e267804900d2 0x117c26dc05b06f1 0x10ba22fc4cf0092)) (q (w 0x44c024845f00b6 0x3c2678427022e 0x45421740498092 0x76401883b501ae) (w 0xcdc10784af00f2 0x382089c34d0092 0x47c04084c9055a 0x44c26b80770556))))))) (q (q (q (q (q (q (w 0x72c051816102ce 0x14c007804d0092 0x68c04c8009000e 0x10c1bc808f0982) (w 0x135a003c05d074a 0x1c0e784af0436 0x13040d1834d074a 0x10c02e8053009a)) (q (w 0x1e2003c379011e 0xc4c264802f043a 0x3c0248379000e 0x76419f400780a6) (w 0x34c1bc40a387ce 0x1e004800f000e 0x1312070c2ad0761 0xd32003c379000e))) (q (q (w 0xe52089c3a703fa 0x3dc0924007800e 0x45e246811d01de 0x79c0aa82cf05c5) (w 0x59e0598006823b 0x16c0138421022d 0x45e024800702ce 0x1c07f805b0259)) (q (w 0x1e20b3c11706ee 0x46417881370556 0xad20fec3770092 0xe3c1c181d90636) (w 0xe4419a83930702 0x4ec0978049021e 0x11e210dc04900f2 0x47c03e821b05de)))) (q (q (q (w 0x3bc162801f03fa 0x434003812300d6 0x45c1bb80430092 0x47c03e847883fb) (w 0x43407782ef0556 0x7d2077c3770092 0x1e4032821b801a 0x1ac00f81fd01de)) (q (w 0x124021810d0246 0x3be08b8377000e 0x132a0fec05b0841 0x3be003816701de) (w 0x1aa0b3c00b03f9 0x3ba15ac0430016 0x1c08b837702ce 0x3be15d818e800f))) (q (q (w 0xd5c1a8820507d1 0x59e16b849a822f 0x134215dc11706a5 0x1332167c0dd01b2) (w 0x31c062807d0102 0x4b406184c885af 0xcfe07482e3824e 0x26426c800b01a1)) (q (w 0x10dc0c44351813e 0x5ec0f541898382 0xd4e02c81f283d7 0x11521abc2a906d5) (w 0x11641c14427834e 0xed40eb8336886f 0x7440eb834088b3 0xd140e983f48683))))) (q (q (q (q (w 0x76419e43418682 0x9ac067433d879a 0xf620b8c171049a 0x332126c341067a) (w 0x9e2135c0d10016 0xcf60d3849b0932 0x5ae0b581710329 0xc4c007826d019d)) (q (w 0x3ce01380f282e3 0xaea136c15905bd 0x5aa15dc1f903e6 0xa3413e416b88c2) (w 0x6c214428d8376 0xf240cd83308683 0x11940cf846e868b 0x5860b081ca833f))) (q (q (w 0x9421e4c00f0991 0x89a128c23d0876 0x614117427b84f6 0x1354120418584ae) (w 0x5fe0bf8412845f 0xf6a1fac15505bd 0x952214c3d7050e 0x66c136443b82f6)) (q (w 0x117e003810884db 0x1223cc1d9082d 0x8dc0ca400582e6 0x104084417381a2) (w 0x12361158086846f 0x4aa24cc0e5010d 0x33a257c499026e 0x12bc09644cf81be)))) (q (q (q (w 0x4cc0728124895f 0x89c00680fa8267 0xb5c2268257067e 0xdaa16bc35d016a) (w 0xd6219fc0cd059e 0x2cc1ac42cf859e 0xd5c08f44d586ba 0xdaa08fc04901ee)) (q (w 0xd7404084cd059e 0x49a266c11f06b2 0x135e1ac835d0166 0x135a26fc1d70935) (w 0xd9408f84cd0932 0x4e4268411f86ba 0x26426a80cc899b 0xd6c08f8359013e))) (q (q (w 0x4ce02b8132823f 0xc5226bc08b067d 0x1332169c20305a6 0xb4a266c371026a) (w 0x15c1ae42d3834e 0x7a412f82b889c3 0x9fc11281a3089a 0x129c199427d84fa)) (q (w 0xd7c1908237056e 0x9f41b682d3062a 0x132426880d501ea 0xd5c1b7820305c6) (w 0x13841a4804d025e 0x4b403083610022 0xd64047808b06ba 0x133408f835b020e)))))) (q (q (q (q (q (w 0xd7408383590116 0x126208fc35b023e 0x3941b2813909ae 0x9f61ae811f06b6) (w 0xd6c08f80e5067d 0x8141b142b986ba 0x9d422d8317062a 0xd9c16b834906d2)) (q (w 0x22c0478499095e 0x9f41b883070572 0x4bc1ab836f06ca 0x3a41b6812301c6) (w 0xd641ae835b023e 0x6140628256823f 0xb3c2648358818b 0x49c09580e506d6))) (q (q (w 0x47e1ad835d023e 0x47a091c08f020d 0x4c0c9411f89aa 0x23424c41278016) (w 0xc520c2c1090216 0x108c18a4193860a 0x10c263427d8426 0x46c26c848c8573)) (q (w 0x45408c848c8237 0x4d609a8128859f 0x5ca169c48b08f9 0x9ec0964173805a) (w 0x8cc03080b904ba 0x95c13280c48467 0x996074827e818b 0x119a011c023099d)))) (q (q (q (w 0xab41ea427b8102 0x31606280f285af 0x47c1d1837f016a 0xf4c10f83d5054a) (w 0xc1600680ce85c7 0xc1e094805f035d 0xc1c14f80fd0519 0x11f407484770376)) (q (w 0xc1e1d1811f0732 0x87c171822107ae 0xb8c15483d485c7 0xc86047826a85c7) (w 0x2aa19fc2a507a9 0x41c24c802700b6 0xdfc127808f052a 0xf3c1cc811f0496))) (q (q (w 0xe8c17183d1043e 0x99c0b9822e852b 0xdfc127808f04d2 0xa541ea8399023e) (w 0x5ce10f82e307a2 0x23c12880a104d5 0x60411940a1849e 0x3a402d84a48467)) (q (w 0xdfc1cc811f0746 0x99e047826284a3 0x9a61bf8399023e 0x94413482270189) (w 0xdfc08f83a3016a 0x9ec059811a818b 0x23c1628489007a 0x47c1d18307044a))))) (q (q (q (q (w 0x125208dc37f0732 0x38c12682518092 0x116c21582750426 0x83c18a8317063e) (w 0x12bc06e830484d3 0xc2410582550152 0x7d40d1817704e6 0xf2c1a7805906a6)) (q (w 0x9a40fc81fb040a 0xf6408d83d70852 0x47c0b983cf0552 0x3141e9837f0732) (w 0x1661ea83a30532 0x16602c82d70799 0x128a062c0c90979 0x47c098834f00aa))) (q (q (w 0xf6c02c812f0746 0x1aa02cc37f067e 0x6ec0d740c9809a 0x7ec14d411b8506) (w 0x6ee110827882e7 0x12ba134c4b70255 0x30409e405780ae 0x99213ac129025a)) (q (w 0x66c1e042658346 0x9ee109821703f6 0xa0e06d808b01a1 0xdf41c7846d0711) (w 0x7ec19642958702 0x126409a42d78662 0xaf402842e3810e 0xce01980018002)))) (q (q (q (w 0x242028c21f0469 0x88417a409b8136 0x22402842bd82b2 0xbd6063825680a3) (w 0x8da05fc0bf010d 0x21a11bc0410862 0x7641e3430587f2 0xf7c04343078676)) (q (w 0xcbc0ec83248613 0x84c10a83070336 0xd1c0ec840e860f 0x84c0fd8344863f) (w 0x7ec18f4325842e 0x89218fc325060e 0x11740bf4325882a 0xfa4051827a865b))) (q (q (w 0x28e183831f05ae 0xf52089c1130749 0xe8a13dc34303a6 0x1216bc33703a6) (w 0x10c22f4005814e 0xb4e07282d2814f 0x6c20b8c02b02e1 0x1a40fe4307801a)) (q (w 0xc7e110833c80d3 0xe8a092c0e30249 0x7ec0b3432f88b2 0xe8c0e883a68663) (w 0xae015817e8677 0xed20bfc02703f9 0x604112433b8676 0xd0e045826a867f)))))))) (q (q (q (q (q (q (q (w 0x894169c2d30519 0xb121a2c0e9082a 0x112a15fc0e9057e 0xd2608f8347807a) (w 0x5ca1a7c1c500b1 0xaba0b9c1fb0632 0xa840fa42af841e 0x894009847d0236)) (q (w 0x4a620a8129025a 0xa86095813905c5 0x93218cc0270975 0xd5e0bf820f068e) (w 0x41403c80db0195 0x128c09682a10276 0xfe4059805b004e 0xe3408f83490896))) (q (q (w 0x36e157820f0762 0xb8a094c0e90251 0x1e2150c2a1015e 0x1ac00f800b0962) (w 0x68c0fc82c0855f 0xcca171c1f703ea 0x4a41a240418082 0x10cc0aa834e8253)) (q (w 0x84c0d082e9032a 0xdc01e824d00f2 0x656107802900d6 0xdfc109820d0529) (w 0x6560ca820f086e 0x112c011803d00f1 0xa9408b41a18166 0x83c0d08129032a)))) (q (q (q (w 0xcf418d8124822f 0xe2c1bf822102ce 0xdc1268389071e 0x104c035801300da) (w 0x12d2092c20f0052 0xdf4193815902f6 0xe2421b838b06fe 0x4c25d4195841e)) (q (w 0x104c09281a180d6 0x36c09481170052 0x2cc18c844a824b 0x45c0378125032a) (w 0x5641e2412581b6 0x70c0e2849b07c2 0xdc17480590866 0xcb4130806b0146))) (q (q (w 0x89c09280b908ba 0x45c036824d00de 0x28e10780db0252 0x118409980d90611) (w 0xe04059802701e6 0x47c06d81170146 0x5340db81608147 0xafc079c4c10366)) (q (w 0x108426280430052 0x133a051c0a3023e 0x36404340218042 0x45e0d381ba81b3) (w 0xb4a092c357023d 0x4b405a8225054a 0xa941db412981d2 0x69c01b82c103f6))))) (q (q (q (q (w 0x9c02c833b00d6 0xde41d9811f098a 0x10c0204133841e 0x28c09980da8083) (w 0x58605183788267 0x34405680dd010d 0xa1414080e7020a 0xb0408884790346)) (q (w 0x16419d8037066e 0x13140138449007a 0x6561d5820f023e 0xa9411283b703f6) (w 0x4cc05180db02c2 0xc10f81948367 0x16401583a10336 0xeb41ba839f0752))) (q (q (w 0x7ec05b80210652 0x47c26282a5076e 0x6de06e83428007 0x4cc0d9800302c1) (w 0x105a001c0a301b6 0x7ec0b98133827e 0x4fe1d983b7050e 0x58606e808b0199)) (q (w 0xe05180030749 0x28e24880130361 0x9ca0b9c1810361 0x1b40d183350832) (w 0xc341a581f906a6 0xe241108287093e 0x47c1c7838b0726 0x6c400681a08303)))) (q (q (q (w 0x28c09781810343 0xc0b98003023e 0x60400584808367 0xc08f817f0842) (w 0x60600182330366 0x42c0d5809b046d 0x1c021806d007e 0x83c1ac8335086e)) (q (w 0x6040ec8003039e 0x36c1528181024a 0x9f2092c379007f 0xcda099c2870266) (w 0x68c03682730832 0x7e410281f3069a 0x47c14382210266 0xeb41d983b7075e))) (q (q (w 0x4cc0fc83228303 0xfc0c083b3076e 0x131408f403f8006 0x49401f81d100b2) (w 0xe8201fc0db054a 0x84c0cf82e90926 0x68c1d681f903de 0x5a40b6804a824b)) (q (w 0xca401b826c8097 0x5f401084490742 0x1641d6811f0026 0x7441bc80db068a) (w 0x7d40d6834500b2 0x4ce001803f03e6 0x5a601f834506f1 0x7e40fb833f0329)))))) (q (q (q (q (q (w 0x49402c416d868a 0x47c0b681ad0676 0xc1a280db041e 0xa9401f813302d2) (w 0x16c1ac400381b6 0x47a01fc3790006 0x4ce001812580b6 0x4ce099813f0749)) (q (w 0x1640b8804101e5 0xc09981d103b2 0x47a020c0db007e 0x106001804100ba) (w 0x4ce00880090825 0x10606d82a50081 0x3c07a82a50519 0xc06d80e908fa))) (q (q (w 0x6e209fc2250082 0x14c00780210266 0xc06d8379023e 0x4fc1bc4021827e) (w 0x10bc07380a682d3 0x3c0db84d3023e 0x1040b480210006 0x1092010c13f01b6)) (q (w 0xfc0088009001e 0xe01080db0006 0xa841da40218722 0xff40b381fb081e) (w 0x4a41da403f836e 0x93401f840b0083 0x11241ec8037007a 0x36c1078021098a)))) (q (q (q (w 0x124201fc00307ce 0xed2094c0a3056a 0x8402084c50342 0xdbc01f800301b6) (w 0xc1da40218006 0x106074841e807f 0x6c209fc0b30259 0x64c13b416980c2)) (q (w 0x17410d806a82db 0x44417041718086 0x64e0be81688303 0xca06fc0df01a1) (w 0x62c0f381eb003a 0x8541748451085a 0x472019c17b0336 0x4760e481cb0346))) (q (q (w 0x62e20e800f091d 0xd6a0cac2a90761 0x36c1f8419f812e 0x6ae0bb81e68343) (w 0xaba0d6c42b0425 0x16c25441b180b6 0x96012806a8367 0x4f20dcc43508d1)) (q (w 0x12dc06541bb8412 0x137c14381b88197 0x118405580868373 0x17c18340ab8166) (w 0x7460bd80ee8397 0x5a209cc1390255 0x6c06441698026 0x2ea064c2c303da))))) (q (q (q (q (w 0x16c150416982d2 0xecc21383a483b3 0x7be0d381c683db 0x74c10b820d0935) (w 0xa8c15381a083ef 0xc1407b81088343 0x22e04583f90932 0x56410181a703a1)) (q (w 0x6c0e583c307c6 0x5fc035844f07aa 0x89c12b8405023e 0xd540928473080e) (w 0x22c06380c1026e 0x684204808f0802 0x42c045c1250946 0x13640618304826f))) (q (q (w 0x2cc04580f7019a 0x2425140c3826e 0x22c05980c301a6 0x22e0bd80c88013) (w 0x24082805b027d 0xdac059802701a6 0x30e09d82ca8013 0xfd2064c0b90995)) (q (w 0x36406641378332 0xfb2066c0e502c2 0xcf41ee416187de 0x7ba0d0c3f3079a) (w 0x2c412c41cb82b2 0xe2418f83808163 0x7461c7837f0716 0x7be19a84a10705)))) (q (q (q (w 0x5861f981610341 0x7420d0c0290805 0xdc08281a10086 0xfc2102c0e301d2) (w 0xf4155820984f6 0x81610280430552 0x5e00c801700f1 0x1403c82690061)) (q (w 0x8b4257400580b6 0x64400280af00b6 0x2bc1558017002a 0x92c11681d9010e) (w 0xa41028241047a 0x16c01e810501ca 0x742002c0e90452 0xdc114822f0412))) (q (q (w 0xaa4002803d0086 0x1607180e9020a 0x56059802701a5 0x161558105000a) (w 0xe0c0f7831b02cd 0x98c1c6401786fe 0x161548105000a 0x48418380d30719)) (q (w 0x10c02d80050146 0x47c154810501d2 0x2641888086800b 0xc6047822e8033) (w 0x4c1c0841103ed 0xf41bf80a3066a 0xa40358421006e 0xe3c1bc84db0256))))))) (q (q (q (q (q (q (w 0xdc01240a386fa 0xf42424017802e 0x4ae16481b0804b 0x83c1c78025002e) (w 0x64a00bc3790276 0xe0401283790256 0x28c26d820f002e 0x9fa00bc2c706fa)) (q (w 0x137416081a3053e 0xdc01e81ef0026 0xe0c239837f00d6 0x30c1a580a7054e) (w 0x111c1bc848f01d2 0x5e1bc805b002e 0xe0a051c4db023d 0xcc2061c2ef03f6))) (q (q (w 0xe04241838303de 0xe4c1bc82710326 0xddc021837f006e 0xe0c0f782de8257) (w 0x65c0cc821d02aa 0xe3c2398013024e 0x10c014837f0256 0x12141bb8379006e)) (q (w 0xdf400b80a3004a 0x2200bc11f06ee 0x3ea012c0e1055a 0xb4021802b016e) (w 0x5c012819e8053 0x2cc25c81a0804b 0x5c08f819f00b6 0x11bc09b84648057)))) (q (q (q (w 0xecc19883b68147 0x894010811b0546 0x34c07d83a5020a 0x28c008801302fa) (w 0xac1d3805905ae 0xdc021803d0052 0x5c08f802d033e 0x14c2274011804a)) (q (w 0x12426381328057 0xae227802b00f2 0x76c0f1819d01b5 0x10b40f481a30392) (w 0x1e40cc821505d2 0x14c18983a50226 0xeac1d3802b00ba 0x44225844f009a))) (q (q (w 0x9400b811f033e 0x3c07d81328023 0x49c01780d0801f 0x7b2012c0fb011e) (w 0xa5c02c82bb01ea 0xfc2015c28b0546 0x6bc043802b0042 0x5540b1814d029e)) (q (w 0xbc08184b3037a 0x34c0b5802301ae 0x5dc009817d087e 0x1dc01282250826) (w 0x10c014806f001e 0x3e0168283006e 0x113c1e4802f0625 0x5c08f8011001e))))) (q (q (q (q (w 0x112c08f400f833e 0x4600783a1002e 0x5c22384030741 0x2cc25c800f023e) (w 0x3c1d0801100b6 0x3e08f8017033e 0x1102008c0050215 0x11cc0608019091a)) (q (w 0x123c07b809901d2 0x5e0748109021a 0x11d2008c011020d 0x3a012c1f500ca) (w 0x17c0b9402981de 0xb6122800e8057 0x2aa017c05b0251 0xa3c001405d80b6))) (q (q (w 0x1de03083068007 0x4fa02ec02700b9 0xa9c1f5406180c2 0xcdc08883b48133) (w 0xd3409883b68147 0x34606e80d88157 0x96a069c007023d 0xfe2063c0f1018e)) (q (w 0x3a408d40d78552 0x4bc0c580aa81b3 0x17405984ac8157 0x6041c840db8946) (w 0xe4206ec34b066a 0x91c18b80ef862a 0x80c0f3838d085a 0xe2c1a5845702f6)))) (q (q (q (w 0x65405140f58532 0x10ec18082b70282 0x3ec05480b3075e 0x9ac01380ab01aa) (w 0x8a410f800f007a 0x2ae14c811f011e 0x39c04380ad0761 0x131c21c82c506a2)) (q (w 0x23c11582290156 0x67c08f808f04c6 0x3f413282fc8157 0x16c23982750152) (w 0x5ec074811f0316 0x80c111838b001e 0x2ac1a58379071e 0x2ae0cf8299043e))) (q (q (w 0xe3c07480a701b1 0x61c11740ad86f2 0x3f604780d9801e 0x8bc089c0d30571) (w 0x2ac056811b811e 0x61c08f81e5033e 0x61c08d40ab801e 0x93406e411b801e)) (q (w 0x49e1c682a9055a 0x47c055811b0092 0x2e417a84988253 0xe1c04681b30192) (w 0x53401a804a8257 0xbb411d803d04a2 0x36409580f5024e 0x61c1bf81a70252)))))) (q (q (q (q (q (w 0x2ac08d8379001e 0x77c06e4035823e 0x4741c181cf03ba 0x80c007817b005a) (w 0x4ac1c5402d8696 0x6c00f8327005a 0x34c021810b03fa 0x47c08d8379006a)) (q (w 0x8e40e6402d8156 0xd606980430216 0xc2c1fb81a50355 0x61407182790192) (w 0x3fc0d940dd8212 0xb3a07ac379023e 0x5dc1c8825f0162 0xc5c0f3846b053a))) (q (q (w 0xc2c22d81a5061e 0x3d408680e304f2 0x3740878049066a 0x80c22b822b043e) (w 0xdfc0d382290696 0x9c40168379006a 0x2ac0f28299023e 0x1424e833c8163)) (q (w 0xf419a81b301c6 0xd41bf80b1006e 0x87c08f81e506f2 0x2ac138802d0452) (w 0x47c016822904ce 0x47c04b80ab04e2 0xd6114811a805b 0xd4074844301b5)))) (q (q (q (w 0x2ae047805504c6 0x741d880df0651 0x7ac000815b031e 0x6a417f82d1034a) (w 0x3ec05483030876 0x5ec07e821f004e 0xdd4047800f075e 0x98c0898059073e)) (q (w 0x76031808f0156 0x11ec01c803b0001 0x6b2000c1a702ce 0x1c417f838303de) (w 0x29c054821f0876 0x9c41088473015a 0x154036800f03ca 0x15a01cc38b06f2))) (q (q (w 0x10c0c2807d015e 0x7bc000403b81a6 0xe3c03880018706 0xdcc1bd8063002e) (w 0xde402a806d066a 0xdec000405786fe 0x61bf833506e6 0xaac1c881110371)) (q (w 0x61bf83350002 0x41c784150071 0x1b401d8057006e 0x741c3837900aa) (w 0x67c0168063023e 0x7603883828003 0x740558071074d 0xb40cf800103f6))))) (q (q (q (q (w 0x14c08f4001823e 0x9741798050803b 0xba40bb8263016e 0xcc109847f075e) (w 0x1b419482d70336 0xe7c1ba806300de 0xe9c0fd805902b2 0xe5400e84c500e2)) (q (w 0x408f800f075a 0x9340108160803b 0x38c082800504c6 0x1b4224812d006e) (w 0x154059807108e6 0x314096402182fe 0x74010819e805b 0x76000811f03ca))) (q (q (w 0x86014834108a9 0xb3417d82f70125 0x7540eb818f0296 0x884035808b0036) (w 0x69c01081ff0402 0x47c007817b02b2 0xce0ac84268053 0x128c09681050195)) (q (w 0x47c01380b300b6 0x47c225801d0532 0x38400ec11f012e 0xe9c154803e8073) (w 0xec41ca80010072 0x1d4197401d803a 0x69c260837e8073 0xee00781870346)))) (q (q (q (w 0x1ac0ab801b0319 0x79c026804f02f2 0xa6c144803b03d2 0x1144216843d02ba) (w 0x66c10a82e905d6 0x1d40398383064e 0x3c01e82bf071e 0x41c48377023e)) (q (w 0x115c1b9838506f2 0x741a582030532 0xaf4064838a8037 0x3cc03e837f027a) (w 0x38c07280890122 0x79401d81090216 0xddc0078187023e 0xee13883790712))) (q (q (w 0x10f405c84970539 0x5dc0bd82d50716 0x5640d38021038e 0x3c01b82c906fe) (w 0x115c1bc8389023e 0x741a582030532 0x1360008271044e 0xe2c00580c70191)) (q (w 0x69c010802902ee 0x11c4069837f02b2 0x89c026806b0076 0xddc08f800f04e2) (w 0xe141bc80010712 0xcd4101829906f6 0x6e00e834b0036 0xddc1c783250159))))))))) (q (q (q (q (q (q (w 0x79400d802186f2 0x16c00e8001023e 0x6e00e8379023e 0x61c1bf804301e5) (w 0x841388377001e 0x6c00e80c28053 0x4bc00280ee8077 0x10f41c584530366)) (q (w 0x71c01982d502f6 0xe240ac8377006e 0x8401481a7001e 0x741bc801b00aa) (w 0xec0f2811f0002 0xa40df803b00ae 0xddc1bc801b00aa 0x47c0f28001003a))) (q (q (w 0x1609283b28003 0x1034000806107c9 0x17200dc3b3071e 0x47c1fd801b026a) (w 0xecc02d838f0766 0x484067401b823e 0x39401380d10946 0x6c08f83b307f6)) (q (w 0xe3c1ce8407000a 0xc8407380d0800b 0x81c0f9401b8246 0xce0738004803b) (w 0x8a201dc27f0009 0x3a4002404d84e2 0x1461388226809f 0x12029c2110009)))) (q (q (q (w 0x9c40f84055882a 0x176243800480af 0x12030c2710985 0x1224002406388fa) (w 0x1be138829480db 0xba038c27100ed 0x62c002402f84e2 0xae138802a80e7)) (q (w 0x5a203ac4730009 0x5c002407784e2 0x24e13880ea802f 0x12020c0410009) (w 0x9c401a40ab857e 0x1600d8004806b 0x6e02d84c5012d 0x2b61c980010701))) (q (q (w 0x132030c05b00c1 0x98c02640b18836 0xa9404782a30142 0x682050c24300c2) (w 0xc2030c061011e 0x9c04b808f0162 0x9241c6403180c2 0x1dc23180930932)) (q (w 0x2b402f8387009a 0x2b401580a10062 0x262018c0a10062 0x6ec2514061841e) (w 0x35c1fe405780ae 0x8b412783eb0006 0x17c02b40938456 0x8c4031815100c2))))) (q (q (q (q (w 0x24c1d5822b02fe 0x21403f839b05e2 0xffa02bc11f0106 0x15c1ef8001054e) (w 0x1fc1cd82f10126 0x70a000c083010a 0x40a940578526 0x186000808680bf)) (q (w 0x76203fc0010309 0x405f40838002 0x21e00080cc810b 0x1200cc0010031) (w 0xab41df40018002 0x1cc07b807e800b 0xcc04084390176 0x74c1a383388103))) (q (q (w 0x24e1cb837b073e 0x2a405a82550779 0xefc195820b0046 0x6240e0819b05b2) (w 0xdec0bf83b90126 0x5140a1800f073e 0xeec1cb81470292 0xec2002c005023e)) (q (w 0xea004c38d0012 0xe419d40238346 0x65401f4039823e 0x2201dc395074e) (w 0xee1ca803b055a 0x1ea01fc2630069 0x59404a81b50306 0x94c12a8291017a)))) (q (q (q (w 0xc3c0a08047008a 0x10cc15b82b30416 0x70c02b82dd05b2 0xebc1da83a906ea) (w 0x16407680a901aa 0x87c04080370072 0x61c25f8421045e 0x9440518337001e)) (q (w 0x9c07d80850066 0x23c131803504d6 0xe5401d811f06f2 0x3e40118005032a) (w 0xd404280330246 0x9c131826b01f6 0xe5408f803b011e 0x6dc1d8400586f2))) (q (q (w 0x160028379072a 0x8641c181ef05c5 0xdfc04180ad03ea 0x94404680370026) (w 0x1b400b80750246 0x47c002805b009e 0x2bc25c84448047 0x2b4011803100e2)) (q (w 0x1402d808d0106 0xac0564023823e 0x1b406c804d054a 0x24002811f0046) (w 0x23c01f80008047 0x608f80090046 0x24154816d0721 0xb9409781a303f2)))))) (q (q (q (q (q (w 0xe4c006802f0956 0x1a40418421015a 0x1fc071805300fa 0x402180a70036) (w 0x5d2000c005023e 0x1e40f0816f0096 0x194078820700be 0xbc03e809d00ce)) (q (w 0xa400f809102e2 0x2ac034809b0842 0x10c053801b0216 0x4002811f037e) (w 0x47c0388444801b 0x1174035401b800a 0xe040d382bd0716 0xe24006837f0036))) (q (q (w 0x1402d8051001e 0x423880e3023e 0xe0403b84628037 0x8d417c82db0396) (w 0x4140d9838b0442 0x24403e801b006e 0xdfc0ac8005023e 0x3c0008389001a)) (q (w 0x111408f401b8112 0x2e4130401f800a 0x7400183828047 0x45c13c83810346) (w 0xe4c011838b0442 0x10cc18e830f08d6 0x75c00481c505aa 0x16c07183350222)))) (q (q (q (w 0x41c1c88037007a 0x14400d80110216 0xdfc0ac8005023e 0x3c0008389001a) (w 0x4c01280628007 0x1540108075044a 0x174039807d00b6 0x60008005023e)) (q (w 0xb641c0820b0875 0x60018000801b 0xe08f80050896 0x414000813f0009) (w 0x47c002805b0006 0x4604380088007 0x400280030029 0xa940044001823e))) (q (q (w 0x7ba009c0ad0007 0x12408f8007054e 0x16c00240158002 0x112c002401b823e) (w 0x47c000800706fe 0x74080813e803b 0x1c1bf801b000a 0x1200ec11f0002)) (q (w 0x9bc1c640218166 0xb64105825304be 0x5540af81c5047e 0x18404f80a50082) (w 0x5c10f8311006e 0x3c0c38031045e 0x7400d811f000e 0xe2c05780010152))))) (q (q (q (q (w 0x8e01080050172 0x7c03782210019 0x140078187002e 0x361c4801d0036) (w 0xa1403182a505cd 0x714219830f08d2 0x564004800d006e 0x75c0118389044a)) (q (w 0x2a400e810f001e 0xe2c0008049066a 0x2601080050172 0xe4408c811500c1) (w 0x400280af0012 0x4a004c00b0042 0x1d408f80070056 0x4002801b0012))) (q (q (w 0xe0400a808a8017 0x140078071015a 0x7408f8001000e 0x1d408f806b0716) (w 0xe24004801b000a 0x4b4002400b8016 0x4e403880ac801b 0x404005803100d6)) (q (w 0x1d408f8007001a 0x14000801b0012 0x24008812c800f 0x1e003801b000a) (w 0x40c07f802d023d 0x6c0028001000e 0xac406080188013 0x240068003015a)))) (w 0x400d800701fe 0x47c04b8005023e 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872410 : (runProg 5 (evenMask 217) (s1872410,get4 s1872410 0) p1872410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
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
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h56 h59 h61 h69 h80 h95 h96 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have good : Claims4 f s1872410 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z2337,(R Z4154 u56 56),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u82 Z910 82),(R Z2962 u123 123),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1370,Z3809,Z1370,Z1370⟩,⟨(R u69 Z1898 69),(R Z4024 u23 23),(R u69 Z1898 69),(R u69 Z1898 69)⟩⟩,⟨⟨(R u69 Z329 69),Z2499,(R u69 Z329 69),(R u69 Z329 69)⟩,⟨(R u82 Z1009 82),Z3222,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1478,Z3879,Z1478,Z1478⟩,⟨Z2047,(R Z4053 u29 29),Z2047,Z2047⟩⟩,⟨⟨Z548,(R (R Z2646 u119 119) u123 123),Z548,Z548⟩,⟨(R u82 Z1107 82),Z3619,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z3931,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨(R (R Z2191 u47 47) u59 59),Z4104,(R (R Z2191 u47 47) u59 59),(R (R Z2191 u47 47) u59 59)⟩⟩,⟨⟨(R u69 Z664 69),Z2781,(R u69 Z664 69),(R u69 Z664 69)⟩,⟨(R Z1234 u96 96),Z3735,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z1795 u67 67) u97 97),(R Z3971 u15 15),(R (R Z1795 u67 67) u97 97),(R (R Z1795 u67 67) u97 97)⟩,⟨Z2258,Z4127,Z2258,Z2258⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z2359,(R Z4164 u56 56),(R u69 (R u65 Z231 65) 69)⟩,⟨Z917,Z2971,Z917,Z917⟩,⟨(R (R Z1390 u95 95) u123 123),Z3839,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R Z1979 u47 47) u55 55),(R Z4028 u23 23),(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩⟩,⟨⟨(R u69 Z341 69),(R (R Z2539 u81 81) u97 97),(R u69 Z341 69),(R u69 Z341 69)⟩,⟨Z1023,(R u128 (R u127 Z3295 127) 128),Z1023,Z1023⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z3902 u29 29),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2077,(R Z4057 u29 29),Z2077,Z2077⟩⟩,⟨⟨(R u80 Z597 80),Z2680,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1167,Z3680,Z1167,Z1167⟩,⟨(R u34 (R u1 Z1669 1) 34),(R Z3940 u15 15),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,⟨(R (R Z2219 u111 111) u123 123),Z4113,(R (R Z2219 u111 111) u123 123),(R (R Z2219 u111 111) u123 123)⟩⟩,⟨⟨(R u80 Z752 80),(R u128 Z2903 128),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1274,Z3758,Z1274,Z1274⟩,⟨(R u98 Z1827 98),(R Z3976 u15 15),(R u98 Z1827 98),(R u98 Z1827 98)⟩,⟨(R (R Z2299 u47 47) u61 61),Z4132,(R (R Z2299 u47 47) u61 61),(R (R Z2299 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R (R Z2456 u47 47) u64 64),(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z3094 u59 59) u64 64),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R u32 Z1413 32),Z3860,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z1985,(R Z4032 u23 23),Z1985,Z1985⟩⟩,⟨⟨Z402,(R u98 (R u82 Z2587 82) 98),Z402,Z402⟩,⟨Z1058,Z3317,Z1058,Z1058⟩,⟨(R u32 Z1516 32),Z3917,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R Z2114 u73 73) u97 97),(R (R Z4061 u29 29) u56 56),(R (R Z2114 u73 73) u97 97),(R (R Z2114 u73 73) u97 97)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u15 15) u29 29),Z2699,(R (R (R Z639 u5 5) u15 15) u29 29),(R (R (R Z639 u5 5) u15 15) u29 29)⟩,⟨(R (R Z1180 u95 95) u119 119),Z3686,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u98 Z1742 98),Z3951,(R u98 Z1742 98),(R u98 Z1742 98)⟩,⟨Z2229,Z4118,Z2229,Z2229⟩⟩,⟨⟨(R u80 Z807 80),Z2912,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u82 Z1319 82),Z3763,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 Z1837 98),(R Z3980 u15 15),(R u98 Z1837 98),(R u98 Z1837 98)⟩,⟨(R (R Z2323 u111 111) u125 125),(R Z4137 u56 56),(R (R Z2323 u111 111) u125 125),(R (R Z2323 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u69 Z281 69),(R u128 (R u80 Z2477 80) 128),(R u69 Z281 69),(R u69 Z281 69)⟩,⟨(R u82 Z998 82),Z3177,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1429,Z3874,Z1429,Z1429⟩,⟨Z2011,(R Z4039 u27 27),Z2011,Z2011⟩⟩,⟨⟨Z516,Z2636,Z516,Z516⟩,⟨(R u69 Z1069 69),Z3341,(R u69 Z1069 69),(R u69 Z1069 69)⟩,⟨Z1535,Z3926,Z1535,Z1535⟩,⟨(R u98 Z2148 98),Z4081,(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩,⟨⟨Z654,(R (R Z2750 u119 119) u125 125),Z654,Z654⟩,⟨Z1212,Z3721,Z1212,Z1212⟩,⟨Z1763,(R (R Z3963 u15 15) u23 23),Z1763,Z1763⟩,⟨Z2242,Z4122,Z2242,Z2242⟩⟩,⟨⟨(R (R u80 Z829 80) u96 96),(R (R Z2938 u59 59) u61 61),(R (R u80 Z829 80) u96 96),(R (R u80 Z829 80) u96 96)⟩,⟨(R u82 Z1329 82),Z3791,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1854,(R (R Z4018 u23 23) u29 29),Z1854,Z1854⟩,⟨Z2329,(R Z4146 u56 56),Z2329,Z2329⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z2339,Z4155,(R u1 Z102 1)⟩,⟨(R u82 Z912 82),(R (R Z2964 u123 123) u125 125),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1375,Z3830,Z1375,Z1375⟩,⟨(R u34 Z1911 34),(R Z4025 u23 23),(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩,⟨⟨Z334,Z2525,Z334,Z334⟩,⟨(R u82 Z1010 82),(R u128 (R u127 Z3291 127) 128),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1479,Z3881,Z1479,Z1479⟩,⟨Z2064,(R Z4054 u29 29),Z2064,Z2064⟩⟩,⟨⟨Z557,Z2655,Z557,Z557⟩,⟨(R u82 Z1113 82),Z3620,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u34 (R u1 Z1663 1) 34),(R Z3936 u56 56),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,⟨(R (R Z2193 u47 47) u59 59),(R Z4110 u56 56),(R (R Z2193 u47 47) u59 59),(R (R Z2193 u47 47) u59 59)⟩⟩,⟨⟨Z671,Z2805,Z671,Z671⟩,⟨Z1235,Z3738,Z1235,Z1235⟩,⟨(R (R Z1796 u67 67) u97 97),(R Z3972 u15 15),(R (R Z1796 u67 67) u97 97),(R (R Z1796 u67 67) u97 97)⟩,⟨Z2259,(R Z4129 u56 56),Z2259,Z2259⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z2361,Z4165,(R u69 (R u65 Z232 65) 69)⟩,⟨Z948,Z2995,Z948,Z948⟩,⟨(R (R Z1392 u95 95) u123 123),Z3840,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R Z1982 u47 47) u55 55),(R Z4029 u23 23),(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩⟩,⟨⟨(R u69 Z342 69),(R u98 (R u82 Z2577 82) 98),(R u69 Z342 69),(R u69 Z342 69)⟩,⟨Z1051,(R u128 (R u127 Z3296 127) 128),Z1051,Z1051⟩,⟨(R (R Z1497 u95 95) u125 125),Z3904,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2091,(R Z4058 u29 29),Z2091,Z2091⟩⟩,⟨⟨Z615,Z2682,Z615,Z615⟩,⟨(R Z1176 u95 95),Z3682,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R Z3943 u23 23),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,⟨(R (R Z2221 u111 111) u123 123),Z4114,(R (R Z2221 u111 111) u123 123),(R (R Z2221 u111 111) u123 123)⟩⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z2904,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1285 u73 73) u81 81),Z3759,(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨(R u98 Z1828 98),(R (R Z3977 u15 15) u56 56),(R u98 Z1828 98),(R u98 Z1828 98)⟩,⟨(R (R Z2300 u47 47) u61 61),Z4134,(R (R Z2300 u47 47) u61 61),(R (R Z2300 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R (R (R Z2458 u16 16) u47 47) u64 64),(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,⟨(R u18 Z974 18),(R (R Z3096 u59 59) u64 64),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1423,Z3861,Z1423,Z1423⟩,⟨(R (R Z2008 u111 111) u119 119),(R Z4033 u23 23),(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z2615 u55 55) u59 59),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u69 Z1063 69),Z3321,(R u69 Z1063 69),(R u69 Z1063 69)⟩,⟨Z1532,(R Z3919 u15 15),Z1532,Z1532⟩,⟨(R (R Z2115 u73 73) u97 97),(R Z4062 u29 29),(R (R Z2115 u73 73) u97 97),(R (R Z2115 u73 73) u97 97)⟩⟩,⟨⟨(R u69 Z646 69),(R (R Z2722 u55 55) u61 61),(R u69 Z646 69),(R u69 Z646 69)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3716,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3952,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩,⟨Z2230,Z4119,Z2230,Z2230⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z2933 u59 59) u61 61),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u82 Z1322 82),Z3784,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u98 Z1841 98),(R Z3981 u23 23),(R u98 Z1841 98),(R u98 Z1841 98)⟩,⟨(R (R Z2325 u111 111) u125 125),Z4138,(R (R Z2325 u111 111) u125 125),(R (R Z2325 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨Z300,(R u128 (R u80 Z2480 80) 128),Z300,Z300⟩,⟨(R u82 Z999 82),(R (R Z3200 u61 61) u64 64),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1430,Z3875,Z1430,Z1430⟩,⟨Z2020,(R Z4043 u27 27),Z2020,Z2020⟩⟩,⟨⟨Z521,(R (R Z2641 u119 119) u123 123),Z521,Z521⟩,⟨(R Z1071 u81 81),Z3439,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z1536,Z3928,Z1536,Z1536⟩,⟨(R u98 Z2151 98),Z4085,(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩,⟨⟨(R u69 Z658 69),(R Z2751 u125 125),(R u69 Z658 69),(R u69 Z658 69)⟩,⟨Z1214,Z3722,Z1214,Z1214⟩,⟨Z1764,(R (R Z3964 u15 15) u27 27),Z1764,Z1764⟩,⟨Z2253,Z4123,Z2253,Z2253⟩⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z2958,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1331 82),Z3799,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z1866,(R Z4020 u23 23),Z1866,Z1866⟩,⟨Z2332,Z4148,Z2332,Z2332⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z2345,(R Z4158 u56 56),(R (R Z191 u66 66) u67 67)⟩,⟨(R u82 Z914 82),Z2965,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1381,Z3833,Z1381,Z1381⟩,⟨(R u98 Z1937 98),(R Z4026 u23 23),(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨Z335,(R (R Z2537 u81 81) u97 97),Z335,Z335⟩,⟨(R u82 Z1011 82),(R u128 (R u127 Z3292 127) 128),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z1494 u95 95),Z3895,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2065,(R Z4055 u29 29),Z2065,Z2065⟩⟩,⟨⟨(R Z588 u16 16),(R Z2673 u56 56),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u82 Z1115 82),Z3632,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3938,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,⟨(R (R Z2195 u47 47) u59 59),Z4111,(R (R Z2195 u47 47) u59 59),(R (R Z2195 u47 47) u59 59)⟩⟩,⟨⟨(R u80 Z713 80),(R u128 Z2900 128),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1262,Z3739,Z1262,Z1262⟩,⟨(R u34 Z1815 34),(R Z3974 u15 15),(R u34 Z1815 34),(R u34 Z1815 34)⟩,⟨Z2276,Z4130,Z2276,Z2276⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z2363,Z4166,(R u69 (R u65 Z233 65) 69)⟩,⟨Z952,Z3017,Z952,Z952⟩,⟨(R (R Z1393 u95 95) u123 123),Z3854,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R (R Z1983 u47 47) u55 55),(R (R Z4030 u23 23) u56 56),(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩⟩,⟨⟨Z346,(R u98 (R u82 Z2583 82) 98),Z346,Z346⟩,⟨(R u69 Z1052 69),(R u128 (R u127 Z3298 127) 128),(R u69 Z1052 69),(R u69 Z1052 69)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3908,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2102,(R Z4059 u29 29),Z2102,Z2102⟩⟩,⟨⟨Z618,Z2696,Z618,Z618⟩,⟨(R (R Z1177 u95 95) u119 119),Z3683,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u98 Z1736 98),(R Z3945 u29 29),(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨(R (R Z2222 u111 111) u123 123),Z4115,(R (R Z2222 u111 111) u123 123),(R (R Z2222 u111 111) u123 123)⟩⟩,⟨⟨(R u80 Z804 80),(R u128 Z2905 128),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1288,Z3760,Z1288,Z1288⟩,⟨(R u98 Z1829 98),(R Z3978 u15 15),(R u98 Z1829 98),(R u98 Z1829 98)⟩,⟨(R (R Z2302 u47 47) u61 61),Z4135,(R (R Z2302 u47 47) u61 61),(R (R Z2302 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u69 Z244 69),(R (R (R Z2459 u16 16) u47 47) u64 64),(R u69 Z244 69),(R u69 Z244 69)⟩,⟨(R u18 Z986 18),(R u128 Z3115 128),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1424,Z3866,Z1424,Z1424⟩,⟨(R (R Z2009 u111 111) u119 119),(R (R Z4034 u27 27) u29 29),(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z2620 u55 55) u59 59),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1064,Z3333,Z1064,Z1064⟩,⟨Z1533,(R Z3922 u23 23),Z1533,Z1533⟩,⟨(R u34 Z2137 34),(R Z4063 u29 29),(R u34 Z2137 34),(R u34 Z2137 34)⟩⟩,⟨⟨Z647,(R (R Z2726 u55 55) u61 61),Z647,Z647⟩,⟨Z1182,Z3718,Z1182,Z1182⟩,⟨Z1746,(R Z3957 u56 56),Z1746,Z1746⟩,⟨Z2232,(R Z4120 u56 56),Z2232,Z2232⟩⟩,⟨⟨(R u80 Z810 80),(R (R Z2934 u59 59) u61 61),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u82 Z1323 82),Z3786,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1850,(R Z3985 u29 29),Z1850,Z1850⟩,⟨(R (R Z2326 u111 111) u125 125),Z4139,(R (R Z2326 u111 111) u125 125),(R (R Z2326 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨Z307,(R u128 (R u80 Z2481 80) 128),Z307,Z307⟩,⟨(R u82 Z1000 82),(R (R Z3201 u61 61) u64 64),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z1441 u96 96),Z3876,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2040,(R Z4047 u27 27),Z2040,Z2040⟩⟩,⟨⟨Z544,(R (R Z2642 u119 119) u123 123),Z544,Z544⟩,⟨(R u18 Z1094 18),Z3445,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R Z1552 u96 96),Z3929,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u98 Z2161 98),Z4093,(R u98 Z2161 98),(R u98 Z2161 98)⟩⟩,⟨⟨(R u69 Z659 69),(R (R Z2752 u119 119) u125 125),(R u69 Z659 69),(R u69 Z659 69)⟩,⟨Z1215,Z3724,Z1215,Z1215⟩,⟨Z1765,(R (R Z3965 u15 15) u29 29),Z1765,Z1765⟩,⟨Z2255,Z4124,Z2255,Z2255⟩⟩,⟨⟨(R u82 Z906 82),(R (R Z2960 u123 123) u125 125),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1332 82),Z3806,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u69 Z1893 69),(R Z4022 u23 23),(R u69 Z1893 69),(R u69 Z1893 69)⟩,⟨Z2333,Z4150,Z2333,Z2333⟩⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z2358,(R Z4162 u56 56),(R u69 (R u65 Z225 65) 69)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2966,(R u82 (R (R Z916 u66 66) u81 81) 82),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3835,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1958,(R Z4027 u23 23),Z1958,Z1958⟩⟩,⟨⟨(R u69 Z340 69),(R (R Z2538 u81 81) u97 97),(R u69 Z340 69),(R u69 Z340 69)⟩,⟨(R u82 Z1012 82),(R u128 (R u127 Z3293 127) 128),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z3900 u23 23),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2076,(R Z4056 u29 29),Z2076,Z2076⟩⟩,⟨⟨(R Z590 u16 16),Z2678,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u82 Z1120 82),Z3639,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3939,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,⟨(R (R Z2196 u47 47) u59 59),Z4112,(R (R Z2196 u47 47) u59 59),(R (R Z2196 u47 47) u59 59)⟩⟩,⟨⟨Z716,(R u128 Z2902 128),Z716,Z716⟩,⟨Z1265,Z3756,Z1265,Z1265⟩,⟨(R u98 Z1826 98),(R Z3975 u15 15),(R u98 Z1826 98),(R u98 Z1826 98)⟩,⟨(R (R Z2297 u47 47) u61 61),Z4131,(R (R Z2297 u47 47) u61 61),(R (R Z2297 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z2435,Z4167,(R u69 (R u65 Z237 65) 69)⟩,⟨Z961,Z3071,Z961,Z961⟩,⟨Z1394,Z3858,Z1394,Z1394⟩,⟨(R (R Z1984 u47 47) u55 55),(R Z4031 u23 23),(R (R Z1984 u47 47) u55 55),(R (R Z1984 u47 47) u55 55)⟩⟩,⟨⟨(R u80 Z399 80),(R u98 (R u82 Z2586 82) 98),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u69 Z1057 69),(R u128 (R Z3316 u96 96) 128),(R u69 Z1057 69),(R u69 Z1057 69)⟩,⟨Z1500,Z3916,Z1500,Z1500⟩,⟨(R (R Z2112 u73 73) u97 97),(R Z4060 u29 29),(R (R Z2112 u73 73) u97 97),(R (R Z2112 u73 73) u97 97)⟩⟩,⟨⟨Z625,Z2697,Z625,Z625⟩,⟨(R (R Z1179 u95 95) u119 119),Z3684,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u98 Z1737 98),Z3950,(R u98 Z1737 98),(R u98 Z1737 98)⟩,⟨Z2223,Z4117,Z2223,Z2223⟩⟩,⟨⟨(R u80 Z805 80),(R Z2908 u119 119),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u82 Z1316 82),Z3762,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 Z1836 98),(R Z3979 u15 15),(R u98 Z1836 98),(R u98 Z1836 98)⟩,⟨Z2307,Z4136,Z2307,Z2307⟩⟩⟩,⟨⟨⟨(R u69 Z276 69),(R (R (R Z2460 u16 16) u47 47) u64 64),(R u69 Z276 69),(R u69 Z276 69)⟩,⟨(R u82 Z997 82),(R Z3121 u123 123),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1428,Z3873,Z1428,Z1428⟩,⟨(R (R Z2010 u111 111) u119 119),(R Z4036 u27 27),(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩,⟨⟨Z512,Z2630,Z512,Z512⟩,⟨(R u69 Z1065 69),Z3339,(R u69 Z1065 69),(R u69 Z1065 69)⟩,⟨Z1534,(R Z3924 u29 29),Z1534,Z1534⟩,⟨(R u98 Z2145 98),(R Z4064 u29 29),(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩,⟨⟨(R u69 Z652 69),(R (R Z2748 u119 119) u125 125),(R u69 Z652 69),(R u69 Z652 69)⟩,⟨Z1211,Z3719,Z1211,Z1211⟩,⟨Z1752,Z3960,Z1752,Z1752⟩,⟨Z2233,Z4121,Z2233,Z2233⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z2935 u59 59) u61 61),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u82 Z1325 82),Z3787,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1852,(R (R Z4017 u23 23) u27 27),Z1852,Z1852⟩,⟨(R (R Z2328 u111 111) u125 125),Z4140,(R (R Z2328 u111 111) u125 125),(R (R Z2328 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u69 Z328 69),Z2488,(R u69 Z328 69),(R u69 Z328 69)⟩,⟨(R u82 Z1007 82),(R u128 Z3216 128),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R Z1446 u96 96),Z3878,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2043,(R Z4051 u29 29),Z2043,Z2043⟩⟩,⟨⟨Z545,(R (R Z2645 u119 119) u123 123),Z545,Z545⟩,⟨(R u82 Z1103 82),Z3495,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u32 (R u31 Z1607 31) 32),Z3930,(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩,⟨Z2170,(R Z4095 u56 56),Z2170,Z2170⟩⟩,⟨⟨Z660,Z2753,Z660,Z660⟩,⟨Z1218,Z3733,Z1218,Z1218⟩,⟨(R (R Z1794 u67 67) u97 97),(R Z3970 u15 15),(R (R Z1794 u67 67) u97 97),(R (R Z1794 u67 67) u97 97)⟩,⟨Z2256,Z4126,Z2256,Z2256⟩⟩,⟨⟨(R u82 Z909 82),(R (R Z2961 u123 123) u125 125),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1369,Z3808,Z1369,Z1369⟩,⟨(R u69 Z1894 69),(R Z4023 u23 23),(R u69 Z1894 69),(R u69 Z1894 69)⟩,⟨Z2335,Z4152,Z2335,Z2335⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872410 ok1872410)
