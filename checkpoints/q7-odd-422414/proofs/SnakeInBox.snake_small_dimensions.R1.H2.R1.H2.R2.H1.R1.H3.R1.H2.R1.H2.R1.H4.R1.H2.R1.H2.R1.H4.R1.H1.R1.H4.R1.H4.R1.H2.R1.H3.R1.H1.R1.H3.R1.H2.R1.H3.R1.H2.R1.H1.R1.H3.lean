import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2461169 : Store4 := (node (node (node (node (node (lf 90119) (lf 5973352521) (lf 3547567) (lf 90119)) (node (lf 5570224147) (lf 123709085573321) (lf 3424627) (lf 5570224147)) (node (lf 87421510402190) (lf 53332555702301) (lf 138553095848026) (lf 87421510402190)) (node (lf 96768768688270) (lf 13429788191944845393964) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 13355835527) (lf 120410416455883) (lf 3440943) (lf 13355835527)) (node (lf 1237139) (lf 119860996235410) (lf 3506559) (lf 1237139)) (node (lf 385063) (lf 139103053652125) (lf 385063) (lf 385063)) (node (lf 12081062034) (lf 1657386792527921200) (lf 12081062034) (lf 12081062034))) (node (node (lf 13624369291) (lf 15906480331) (lf 3342661) (lf 13624369291)) (node (lf 50031738740763) (lf 118761350283414) (lf 95668115193886) (lf 50031738740763)) (node (lf 10994736881380184383498) (lf 15101305041) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 103916399648939) (lf 2007157) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 113810124972175) (lf 114363102445710) (lf 3514795) (lf 113810124972175)) (node (lf 120409073868939) (lf 121510733373595) (lf 123157785346106) (lf 120409073868939)) (node (lf 12684992683) (lf 1630362445917470794) (lf 12684992683) (lf 12684992683)) (node (lf 178126521466952) (lf 139104127525053) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 1204359) (lf 13490512009) (lf 3293463) (lf 1204359)) (node (lf 12013723795) (lf 123709085573265) (lf 3187075) (lf 12013723795)) (node (lf 1843359) (lf 123709890977997) (lf 131957099724906) (lf 1843359)) (node (lf 62125695688749) (lf 132507057873069) (lf 62125695688749) (lf 62125695688749))) (node (node (lf 13490004103) (lf 129206509461643) (lf 3522871) (lf 13490004103)) (node (lf 10671546503) (lf 6241820693) (lf 1179664) (lf 10671546503)) (node (lf 11879653543) (lf 6510338079) (lf 11879653543) (lf 11879653543)) (node (lf 12685058197) (lf 132506990739664) (lf 12685058197) (lf 12685058197))) (node (node (lf 25840603766799) (lf 1695823) (lf 3342667) (lf 25840603766799)) (node (lf 120407194837147) (lf 15101272277) (lf 119857371365406) (lf 120407194837147)) (node (lf 129205167055019) (lf 196819561496646) (lf 129205167055019) (lf 129205167055019)) (node (lf 103366643826842) (lf 16913440948) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 113811198697611) (lf 62127843434573) (lf 3359083) (lf 113811198697611)) (node (lf 12684861595) (lf 120960977617050) (lf 1785946) (lf 12684861595)) (node (lf 15906349229) (lf 15839617226) (lf 15906349229) (lf 15906349229)) (node (lf 14228750536) (lf 139104060407996) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 1543626759) (lf 15638012041) (lf 3178789) (lf 1543626759)) (node (lf 14161436819) (lf 132506252353681) (lf 3416479) (lf 14161436819)) (node (lf 1843345) (lf 121510733455517) (lf 1843345) (lf 1843345)) (node (lf 132503030849705) (lf 139104396091565) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 5033287691) (lf 1053962173263995018) (lf 3506491) (lf 5033287691)) (node (lf 17044376608779) (lf 14832836821) (lf 128652524994576) (lf 17044376608779)) (node (lf 1400875) (lf 1843297) (lf 1400875) (lf 1400875)) (node (lf 1531963) (lf 7852548179) (lf 1531963) (lf 1531963))) (node (node (lf 43432789794827) (lf 12322848423588720623630) (lf 3359067) (lf 43432789794827)) (node (lf 120407060603019) (lf 1777865) (lf 138549069316126) (lf 120407060603019)) (node (lf 1053944578930204810) (lf 1908841) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 68723570860077) (lf 860249) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 113811198828687) (lf 53331750412305) (lf 3244397) (lf 113811198828687)) (node (lf 17044242358287) (lf 53332555817045) (lf 2064508) (lf 17044242358287)) (node (lf 1360113478899417126) (lf 68727060930667) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 1468216364308684806) (lf 3227907) (lf 1468216364308684806) (lf 1468216364308684806)))) (node (node (node (lf 11208302727) (lf 58829979639883) (lf 3309867) (lf 11208302727)) (node (lf 1237015) (lf 6107586579) (lf 3383707) (lf 1237015)) (node (lf 1482921) (lf 139103322218709) (lf 1482921) (lf 1482921)) (node (lf 483379) (lf 1135039063399170220) (lf 483379) (lf 483379))) (node (node (lf 10403045515) (lf 7315529805) (lf 3178821) (lf 10403045515)) (node (lf 32437673615379) (lf 1777863) (lf 1277980) (lf 32437673615379)) (node (lf 58827831894059) (lf 1585320401457348696) (lf 58827831894059) (lf 58827831894059)) (node (lf 1414163272303001642) (lf 203417436569682) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 81605370723237347941498886) (lf 114912858267791) (lf 3318163) (lf 81605370723237347941498886)) (node (lf 102815008776331) (lf 12765570287955624935450) (lf 123156980039726) (lf 102815008776331)) (node (lf 7315234859) (lf 132506789159081) (lf 7315234859) (lf 7315234859)) (node (lf 139100906021037) (lf 1711436585663037532) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 14027202705) (lf 62128917192721) (lf 3457393) (lf 14027202705)) (node (lf 10551960965571011592206) (lf 68725718605853) (lf 131955220676686) (lf 10551960965571011592206)) (node (lf 97318524510351) (lf 68726792478765) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893165191) (lf 3416479) (lf 13893165191) (lf 13893165191))))) (node (node (node (node (lf 155659) (lf 14027399367) (lf 3383707) (lf 155659)) (node (lf 5570453523) (lf 132505178595529) (lf 3252619) (lf 5570453523)) (node (lf 1302685) (lf 68725987057693) (lf 128657893703776) (lf 1302685)) (node (lf 96768768655502) (lf 13429788193594314162220) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 11208417415) (lf 129206509478091) (lf 3457327) (lf 11208417415)) (node (lf 1302679) (lf 1744981) (lf 3539327) (lf 1302679)) (node (lf 319495) (lf 8265136760400524181660) (lf 319495) (lf 319495)) (node (lf 12685058227) (lf 1657386792259289136) (lf 12685058227) (lf 12685058227))) (node (node (lf 13624500363) (lf 14832771277) (lf 3211591) (lf 13624500363)) (node (lf 50031738707979) (lf 1777753) (lf 102265185058846) (lf 50031738707979)) (node (lf 102816082665643) (lf 15101272273) (lf 102816082665643) (lf 102816082665643)) (node (lf 103916399583387) (lf 1024117) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 113811198713999) (lf 113813011087502) (lf 3408231) (lf 113811198713999)) (node (lf 8043492070650799079562) (lf 120410684874907) (lf 128655343566906) (lf 8043492070650799079562)) (node (lf 15906218155) (lf 1630362445917470762) (lf 15906218155) (lf 15906218155)) (node (lf 1679561) (lf 139104597410012) (lf 1679561) (lf 1679561)))) (node (node (node (lf 1204363) (lf 14564335817) (lf 3375389) (lf 1204363)) (node (lf 14161207443) (lf 132505178595473) (lf 3219847) (lf 14161207443)) (node (lf 15100797073) (lf 139103322218715) (lf 138554169589866) (lf 15100797073)) (node (lf 62125695688721) (lf 139104127639757) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 900812294115631238) (lf 129207314768011) (lf 3359035) (lf 900812294115631238)) (node (lf 118757323341960) (lf 14832804051) (lf 113259361976336) (lf 118757323341960)) (node (lf 15637749927) (lf 6376087631) (lf 15637749927) (lf 15637749927)) (node (lf 16443220149) (lf 132506990739632) (lf 16443220149) (lf 16443220149))) (node (node (lf 43432789811215) (lf 44535523139599) (lf 3359055) (lf 43432789811215)) (node (lf 102814874558611) (lf 1777877) (lf 123155906297886) (lf 102814874558611)) (node (lf 129204361715851) (lf 196819561496614) (lf 129204361715851) (lf 129204361715851)) (node (lf 103366643761306) (lf 16443408564) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 96217938911367) (lf 53331750412361) (lf 3391851) (lf 96217938911367)) (node (lf 14832345243) (lf 120960977551514) (lf 1835104) (lf 14832345243)) (node (lf 1433647) (lf 15839617194) (lf 1433647) (lf 1433647)) (node (lf 1630279) (lf 3129438) (lf 1630279) (lf 1630279)))) (node (node (node (lf 4764852231) (lf 1663051) (lf 3309861) (lf 4764852231)) (node (lf 7748434236364146507923) (lf 8855378520966094717072) (lf 3441021) (lf 7748434236364146507923)) (node (lf 123155906789520) (lf 139103053766861) (lf 123155906789520) (lf 123155906789520)) (node (lf 132503030849681) (lf 1135039063399416012) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 2885902347) (lf 5436448843) (lf 3522875) (lf 2885902347)) (node (lf 32437673631771) (lf 16443482325) (lf 131951059927056) (lf 32437673631771)) (node (lf 58827026571307) (lf 53332690051161) (lf 58827026571307) (lf 58827026571307)) (node (lf 33539064487963) (lf 7852548147) (lf 33539064487963) (lf 33539064487963))) (node (node (lf 25840603750407) (lf 12322848423038629232654) (lf 3391835) (lf 25840603750407)) (node (lf 120409073885339) (lf 1794139) (lf 1425454) (lf 120409073885339)) (node (lf 3288703019) (lf 925801) (lf 3288703019) (lf 3288703019)) (node (lf 68723570860061) (lf 206715971502168) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 6420178585566483398790) (lf 62127843434513) (lf 3309933) (lf 6420178585566483398790)) (node (lf 1288081172555055126) (lf 53332555817037) (lf 119860592590926) (lf 1288081172555055126)) (node (lf 1360113478899384334) (lf 62129722712141) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 13893181639) (lf 3293443) (lf 13893181639) (lf 13893181639)))) (node (node (node (lf 13355786375) (lf 50033081278475) (lf 3326251) (lf 13355786375)) (node (lf 2080563219) (lf 14698586323) (lf 3408255) (lf 2080563219)) (node (lf 1482925) (lf 139103322218701) (lf 1482925) (lf 1482925)) (node (lf 417811) (lf 1974385) (lf 417811) (lf 417811))) (node (node (lf 11476787339) (lf 7315628109) (lf 3195205) (lf 11476787339)) (node (lf 50029859659795) (lf 1728711) (lf 113260167282716) (lf 50029859659795)) (node (lf 58827026554891) (lf 1585320401457348688) (lf 58827026554891) (lf 58827026554891)) (node (lf 1414163272303001626) (lf 203417436569650) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 113809185431691) (lf 113813078204559) (lf 3375457) (lf 113809185431691)) (node (lf 120407194820747) (lf 12765570287405265141786) (lf 1523770) (lf 120407194820747)) (node (lf 7315267629) (lf 15638003880) (lf 7315267629) (lf 7315267629)) (node (lf 139100906021021) (lf 1711436585663037500) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 1204243) (lf 123709085573325) (lf 3482023) (lf 1204243)) (node (lf 10671579287) (lf 68725987057749) (lf 138552290541646) (lf 10671579287)) (node (lf 97318524477583) (lf 68727060930637) (lf 97318524477583) (lf 97318524477583)) (node (lf 113263121064070) (lf 3449251) (lf 113263121064070) (lf 113263121064070))))) (node (node (node (node (lf 141838208024582) (lf 14564270279) (lf 3244303) (lf 141838208024582)) (node (lf 12013707411) (lf 114912858284177) (lf 3375481) (lf 12013707411)) (node (lf 15100797085) (lf 105181121517887267174711324) (lf 131956428636256) (lf 15100797085)) (node (lf 96218677297294) (lf 139104396091627) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 13356032135) (lf 129207314800843) (lf 3522863) (lf 13356032135)) (node (lf 1237127) (lf 5973385299) (lf 85771570872336) (lf 1237127)) (node (lf 96218610196615) (lf 6510338139) (lf 96218610196615) (lf 96218610196615)) (node (lf 12148170901) (lf 132507057856689) (lf 12148170901) (lf 12148170901))) (node (node (lf 1171471) (lf 15906513101) (lf 3342663) (lf 1171471)) (node (lf 87421711769747) (lf 6510288981) (lf 1294366) (lf 87421711769747)) (node (lf 129204361732267) (lf 123709823844560) (lf 129204361732267) (lf 129204361732267)) (node (lf 102816351084699) (lf 8389566549) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 96217938911371) (lf 1712209) (lf 3424615) (lf 96217938911371)) (node (lf 10478020865789331144716) (lf 120960977617098) (lf 131953878499386) (lf 10478020865789331144716)) (node (lf 12685025453) (lf 1630361895557480490) (lf 12685025453) (lf 12685025453)) (node (lf 1745097) (lf 139104597409980) (lf 1745097) (lf 1745097)))) (node (node (node (lf 9799024774) (lf 15638077641) (lf 3490079) (lf 9799024774)) (node (lf 12013756563) (lf 132506252353741) (lf 3375485) (lf 12013756563)) (node (lf 1843357) (lf 123709890977949) (lf 138554572243056) (lf 1843357)) (node (lf 132503030849709) (lf 139104127639725) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 1138699) (lf 981897982156300426) (lf 3391803) (lf 1138699)) (node (lf 1269787) (lf 16443416787) (lf 119856431841296) (lf 1269787)) (node (lf 15637815465) (lf 6376087583) (lf 15637815465) (lf 15637815465)) (node (lf 16443154581) (lf 132506990543024) (lf 16443154581) (lf 16443154581))) (node (node (lf 43433863553039) (lf 44535523106831) (lf 3457359) (lf 43433863553039)) (node (lf 120407060603027) (lf 15101272265) (lf 128653464518686) (lf 120407060603027)) (node (lf 837765199746654346) (lf 196819561267238) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 102816283967642) (lf 958569) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 113810124955783) (lf 62127843434569) (lf 3441003) (lf 113810124955783)) (node (lf 14832607389) (lf 120410617757850) (lf 1917034) (lf 14832607389)) (node (lf 26941189349391) (lf 15772237994) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302198343) (lf 3162371) (lf 5302198343) (lf 5302198343)))) (node (node (node (lf 4764917767) (lf 50033081294923) (lf 3326245) (lf 4764917767)) (node (lf 151738241949714) (lf 1728595) (lf 3539325) (lf 151738241949714)) (node (lf 2392108) (lf 121510733389981) (lf 2392108) (lf 2392108)) (node (lf 1080961228892078224) (lf 1080994218401956012) (lf 1080961228892078224) (lf 1080961228892078224))) (node (node (lf 5033385995) (lf 6241755211) (lf 3350935) (lf 5033385995)) (node (lf 50029859676187) (lf 16443416725) (lf 138548129792016) (lf 50029859676187)) (node (lf 58827831877675) (lf 53332690051153) (lf 58827831877675) (lf 58827831877675)) (node (lf 33539064422427) (lf 7852417075) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 43432789794823) (lf 114912858300615) (lf 3490139) (lf 43432789794823)) (node (lf 102815008776339) (lf 12765570287955625001034) (lf 113261375242286) (lf 102815008776339)) (node (lf 4094009387) (lf 7584161865) (lf 4094009387) (lf 4094009387)) (node (lf 103916399665309) (lf 2072701) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 7600770206283894702214) (lf 62128917192781) (lf 3342701) (lf 7600770206283894702214)) (node (lf 1288081172555055118) (lf 68725987057755) (lf 123159127523406) (lf 1288081172555055118)) (node (lf 1360112928808026126) (lf 62129722712109) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 113812943986823) (lf 3326211) (lf 113812943986823) (lf 113812943986823)))) (node (node (node (lf 10134610055) (lf 58829174300683) (lf 3359023) (lf 10134610055)) (node (lf 2080563207) (lf 14295916691) (lf 3441023) (lf 2080563207)) (node (lf 12081004712) (lf 139103322218653) (lf 12081004712) (lf 12081004712)) (node (lf 3959840787) (lf 62129722695729) (lf 3959840787) (lf 3959840787))) (node (node (lf 13624270987) (lf 14027432139) (lf 3227973) (lf 13624270987)) (node (lf 32437673615371) (lf 1728663) (lf 119857237147676) (lf 32437673615371)) (node (lf 58827831861259) (lf 1585320401457315920) (lf 58827831861259) (lf 58827831861259)) (node (lf 1414163272302936090) (lf 203417436438578) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 113809185431687) (lf 114363102478534) (lf 3408225) (lf 113809185431687)) (node (lf 120409073901723) (lf 121510733439179) (lf 113262180548666) (lf 120409073901723)) (node (lf 7315365933) (lf 1925227) (lf 7315365933) (lf 7315365933)) (node (lf 139100905971869) (lf 1711436585662906428) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 1812127763) (lf 132505178595533) (lf 3359091) (lf 1812127763)) (node (lf 10671579279) (lf 53332555767837) (lf 123159932829786) (lf 10671579279)) (node (lf 792729753094504590) (lf 68727060930605) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1646665) (lf 3482023) (lf 1646665) (lf 1646665))))) (node (node (node (node (lf 1138823) (lf 15638012103) (lf 3178773) (lf 1138823)) (node (lf 10403111059) (lf 132506252353743) (lf 3449251) (lf 10403111059)) (node (lf 1302673) (lf 123709890978005) (lf 138553498501216) (lf 1302673)) (node (lf 1450033) (lf 132507057873101) (lf 1450033) (lf 1450033))) (node (node (lf 7305658333200028598407) (lf 120410416439435) (lf 3408183) (lf 7305658333200028598407)) (node (lf 10671546515) (lf 7852433491) (lf 102264245534736) (lf 10671546515)) (node (lf 11275657350) (lf 6510338127) (lf 11275657350) (lf 11275657350)) (node (lf 16443154611) (lf 132507057660081) (lf 16443154611) (lf 16443154611))) (node (node (lf 17043571204107) (lf 15906611405) (lf 3162443) (lf 17043571204107)) (node (lf 102815008792731) (lf 6510288969) (lf 113260301500446) (lf 102815008792731)) (node (lf 102816082649227) (lf 876643) (lf 102816082649227) (lf 102816082649227)) (node (lf 103366643826858) (lf 139104664330421) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 113810124955787) (lf 53331750412365) (lf 3457383) (lf 113810124955787)) (node (lf 10478164998020038606860) (lf 990912328639266970) (lf 1687630) (lf 10478164998020038606860)) (node (lf 15906250925) (lf 130307900137643) (lf 15906250925) (lf 15906250925)) (node (lf 1745101) (lf 139104597278908) (lf 1745101) (lf 1745101)))) (node (node (node (lf 1105927) (lf 15638143177) (lf 3522847) (lf 1105927)) (node (lf 14161240211) (lf 132506252353737) (lf 3391869) (lf 14161240211)) (node (lf 15100780689) (lf 139103053766869) (lf 15100780689) (lf 15100780689)) (node (lf 97318524493969) (lf 139104396091597) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 2885804043) (lf 1053955576194228362) (lf 3440955) (lf 2885804043)) (node (lf 17044376608787) (lf 14295916693) (lf 123154966773776) (lf 17044376608787)) (node (lf 15637749897) (lf 6375989279) (lf 15637749897) (lf 15637749897)) (node (lf 170427658059798) (lf 132506722107568) (lf 170427658059798) (lf 170427658059798))) (node (node (lf 25840603750411) (lf 43435743043599) (lf 3490127) (lf 25840603750411)) (node (lf 102814874558603) (lf 1843417) (lf 131951999451166) (lf 102814874558603)) (node (lf 1053937981860438154) (lf 196819158614054) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1548349) (lf 958553) (lf 1548349) (lf 1548349))) (node (node (lf 113811198697607) (lf 62128917192783) (lf 3457387) (lf 113811198697607)) (node (lf 1302559) (lf 1810525) (lf 1966192) (lf 1302559)) (node (lf 26941189316623) (lf 1941613) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302181895) (lf 3187075) (lf 5302181895) (lf 5302181895)))) (node (node (node (lf 4765048839) (lf 58829174317131) (lf 3162411) (lf 4765048839)) (node (lf 14295408787) (lf 6107603027) (lf 3359103) (lf 14295408787)) (node (lf 1417385) (lf 139103053766813) (lf 1417385) (lf 1417385)) (node (lf 1466419) (lf 1135037413930401964) (lf 1466419) (lf 1466419))) (node (node (lf 5033517067) (lf 7315497035) (lf 3547567) (lf 5033517067)) (node (lf 50031738724379) (lf 1777875) (lf 86871887822876) (lf 50031738724379)) (node (lf 32438747488267) (lf 53332555800657) (lf 32438747488267) (lf 32438747488267)) (node (lf 32439015923739) (lf 6644457523) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 43433863667727) (lf 114912858300559) (lf 3244381) (lf 43433863667727)) (node (lf 120407194820755) (lf 12765570287955625000986) (lf 119858445107246) (lf 120407194820755)) (node (lf 3020251149) (lf 860233) (lf 3020251149) (lf 3020251149)) (node (lf 139100906021045) (lf 68727329366109) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 9731956873) (lf 62128917192777) (lf 3375473) (lf 9731956873)) (node (lf 1288081172555022350) (lf 53332555816989) (lf 128656685744206) (lf 1288081172555022350)) (node (lf 97318524510375) (lf 68726792478797) (lf 97318524510375) (lf 97318524510375)) (node (lf 13490512007) (lf 3350935) (lf 13490512007) (lf 13490512007)))) (node (node (node (lf 11208351879) (lf 12175328513094859710474) (lf 3408175) (lf 11208351879)) (node (lf 1252017190627065862) (lf 14698569875) (lf 3473791) (lf 1252017190627065862)) (node (lf 1368103) (lf 139103053717661) (lf 1368103) (lf 1368103)) (node (lf 102816485367955) (lf 1657386792527921232) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 11476885643) (lf 14832738507) (lf 3293509) (lf 11476885643)) (node (lf 50029859659787) (lf 1630359) (lf 128653330300956) (lf 50029859659787)) (node (lf 10994520702001000833034) (lf 1585320401323098192) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1414162721943142426) (lf 203416228479026) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 96217938927759) (lf 114363102478478) (lf 3490145) (lf 96217938927759)) (node (lf 120409073868947) (lf 121510733439131) (lf 119859250413626) (lf 120409073868947)) (node (lf 11879686315) (lf 59930564976683) (lf 11879686315) (lf 11879686315)) (node (lf 1135011022027194524) (lf 1711436585126035516) (lf 1135011022027194524) (lf 1135011022027194524))) (node (node (lf 3422740499) (lf 114912858316945) (lf 3391859) (lf 3422740499)) (node (lf 10671546511) (lf 68725987057741) (lf 128657491050586) (lf 10671546511)) (node (lf 96768768688294) (lf 13429734148749316948012) (lf 96768768688294) (lf 96768768688294)) (node (lf 5973286983) (lf 3514795) (lf 5973286983) (lf 5973286983))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x143e254818b09a5 0x97a288c20b03d1 0xe8a289c2630406 0xb440f445158a1e) (w 0x145e1a983d285a3 0x1466201849707d5 0x116c28dc499092d 0xcf428fc3eb0a3b)) (q (w 0x148e24c842a8a43 0x1164209452588b6 0x149e0f08115087e 0xd3c233c3fd08cd) (w 0xfac28d84848a53 0x14ae11282e48a37 0x125e24b849908ed 0x9fe13f828503d1))) (q (q (w 0x11c2142c401081d 0x7841c0843d0906 0x14b60a481848703 0x72a297c12102e1) (w 0x12841f545318262 0xfac20084a28943 0x524261440f881e 0x9e419e45338982)) (q (w 0x14de06080f48a6b 0x132228ac3530a29 0x132a29cc3250652 0x14e629c84fd065a) (w 0x7a229dc20706b5 0x58c1f2453d84fa 0x434275453f82c2 0x13ac18584f08a83)))) (q (q (q (w 0xe141d4454389d2 0x151e1c283688a8b 0x152627881db09b5 0x1176247849108b9) (w 0x11322a5c4030919 0x1184227444d88f6 0x334068800c889f 0x114624c8450819b)) (q (w 0x7a22a6c4910859 0xa7c006454f8502 0x153e184854e8aa3 0x7a224ec49d07d5) (w 0xb4218cc31b0632 0x1c427942d18596 0x19c27944d789ae 0x19c27a4553801a))) (q (q (w 0x1c426c4555801a 0x1544176455789ea 0x156613d81e88aa3 0x36c006455b89ce) (w 0xc94280455d81ae 0x11ec24f45018a0e 0x5cc211c3eb0846 0x109620084248abf)) (q (w 0x10322b0c31303d1 0x117c19d440d87fe 0xc1c0f443ff87fe 0x158e038818088bf) (w 0x10522b2c43903c1 0xbaa1fbc11507ee 0x19c0064415844e 0x19c03284d48acf))))) (q (q (q (q (w 0x36406a800c8ad3 0x159e2b384e68ad7 0x322b6c0710201 0x1264225456f844e) (w 0x1244229444b88b6 0x15c611382e488a7 0x13322b9c3530699 0xd1c2814575868e)) (q (w 0x15e62ba83290aef 0x12dc2688303067d 0x8341ad433f8996 0x3da2bdc3ad0756) (w 0x83c1d7457d881e 0xff423c457f8416 0x11e61a9839e87fb 0xb02234c49908d1))) (q (q (w 0x2340d04581852a 0x12022c1c1c70396 0x8f41184585890e 0x1626130858784c6) (w 0x11f22c5c2c30581 0xdbc1d544998932 0x163e0fc82608b1b 0xba4176823f045d)) (q (w 0x5ac26b80710b23 0xbb415d82628b27 0xc9c29c84c70b2b 0xb4416045978652) (w 0xbb4110825b0b33 0x11e22cdc29f0142 0x11a4246447986e2 0xa0c23c84ce88d3)))) (q (q (q (w 0x11e6121826503d2 0x11e41dc849908ed 0xbac12e82950536 0xbb223cc3c305da) (w 0x11f223cc4790576 0x74c1dd83dd0a96 0x7e413144998332 0x322cec00d0a97)) (q (w 0x89c2cfc0a9014e 0x40415e82ed0202 0x168e0b0814e8b43 0x168a2d2c1c9039a) (w 0x168e0e481cd0076 0x169e27a832b09f9 0x10442d4c48907d9 0x4ec2d5c115000a))) (q (q (w 0x18425341338266 0x11fa09dc4dd0986 0xa7c2c844a78922 0x13f400680d70b5b) (w 0x924195806500d6 0x164a26cc55709b2 0x1ac00680d7053e 0x131c2b484d709aa)) (q (w 0xca407e84c489fb 0x166c274455789d6 0x15ba2c9c56709ce 0x14e426384790b36) (w 0xca426244798b26 0x15bc03684e68adf 0xc9c192855708f2 0x13c41a384eb0652)))))) (q (q (q (q (q (w 0x155e1e184f088f3 0x13b22d7c3c309a1 0xfb4002447988f2 0xf0c1de43ed87de) (w 0x60c0af815087df 0xb8c2cc45b1830a 0x340fc82630442 0x28c08080db01ae)) (q (w 0xc9c27345b388f2 0x13ec19385068b6b 0x16e62da84ea8b6f 0x16e22ddc04305d9) (w 0xc9c27945b38b66 0x13a22d3c5a7064a 0x68c0d045bd864a 0x17062de84ea8b7f))) (q (q (w 0x7e42c445b38b66 0xf7423483648b87 0x7240e681cf0262 0xd940e7853088d3) (w 0xfec246846d07ba 0xeec23e84810806 0xbbc1098469032e 0xb02234c2e905da)) (q (w 0x884131447d814a 0x14e415c82d10a63 0x17161948327098e 0x12dc0e7830307b9) (w 0x130c23480d3038e 0x171e19481970332 0x47c09081850981 0x2640f582c08983)))) (q (q (q (w 0x109c23181af069e 0xeec23f83f90982 0xd3e19483c30b8e 0x12dc06f81d30985) (w 0xbbc066800d07ba 0x165c17281f9007e 0x4c41b2821304c6 0x14e42368493069e)) (q (w 0xca41e18327098e 0x7e423e434f8b8a 0x11a406f80e1001a 0x12041dd81990986) (w 0x131c29c834f07f6 0x171419483c3064e 0xd841b884ce869f 0xfec0f4846d0506))) (q (q (w 0x98424082130442 0xaec14d83b904c6 0x13341e1834f052a 0xc9c19484c709a2) (w 0x16cc29c857909d6 0x1bc0a6434f88f2 0xbac19f80d3019a 0xf6417783350666)) (q (w 0x13441e1845b091a 0xec1b4816306de 0x131c29c822506da 0x3361a78329064e) (w 0xe64199c28303d1 0xaec14d824704ba 0x3219ac2ed05d6 0x6fa19fc01d010e))))) (q (q (q (q (w 0x4840ba44278332 0x10ac213853308c7 0x1140668403083a 0x58c19a80ad0262) (w 0xd3c112836906da 0x14e41948327098e 0x10062008432819b 0xf642618495084e)) (q (w 0xb9400682ef01be 0xfc13182bb03f2 0x4c419a80ad019a 0xdb41e1836f02c6) (w 0x131c268822506d2 0xca4193834f0a72 0xcd61e183dc819b 0x16dc25d830303a6))) (q (q (w 0x324006854b0867 0x11b6066832701ae 0xf6c06281d30979 0x7e41e1836f001a) (w 0x14042d3826306d2 0x334192834f08da 0xc0c0e983dc818b 0x11b408184bc88db)) (q (w 0x33419285010786 0x11b62158403091a 0x11b411280c90865 0xc9c1a7803f018a) (w 0x10ac201848d019a 0x10ae0518100818b 0x135a062c0cd018a 0x164a219c04508c6)))) (q (q (q (w 0xbb411284d500d6 0xd3c2ab83bd052a 0x11b60668327064a 0x11e6112806d0aa1) (w 0xfec240819908d9 0x107c0628433085e 0xc9c098842d07f2 0x1352217c0cd064a)) (q (w 0x35c006806b00da 0x314219803b085e 0x4c421683f9083e 0x118c0668325064e) (w 0x10b41fc841f0262 0x139a062c0c5008a 0xc9c1a7803b08f2 0x16ec006442f819a))) (q (q (w 0x40405480a7057a 0x13a4217c0cd085e 0x31421380ad064a 0x1b42a540c58262) (w 0x35c26e800d044a 0xd3c21780dd007e 0x16f406280cd064e 0xdb411285b4818b)) (q (w 0x1232062c34f018a 0x13a2066c1bb0a46 0x3162758325018a 0xd3e01f804106d9) (w 0x3360e980cd07b9 0xdb2217c22504c5 0xe8a219c03b007a 0xdaa236c2790316))))))) (q (q (q (q (q (q (w 0x5240c0447d870a 0x12061a983a088ff 0x139a249c38507c5 0xc9419384e9044a) (w 0x19c23c44bd89d6 0x3f42ce44798b42 0x3f623c834f01ae 0x139a23cc56f09d5)) (q (w 0x12f4275832701fa 0x158207ec5c108f2 0x130617284bd861e 0x135612f82030576) (w 0x1574176450184c6 0xbb2291c2bb03ee 0x14e606f8533853e 0x152e08d83cb0a7d))) (q (q (w 0x154616880a10581 0x168c0e581d70341 0x15be06f82e88ac3 0x322bcc0a50019) (w 0x12f42b8459383f2 0x89c13182bb03e6 0x11be23d846e8ae3 0x11ee0b181670301)) (q (w 0x5960b081650301 0xf2a094c1290301 0x13542e04597834e 0x148c0f444d5818a) (w 0x169c172830f0626 0xaec23c80c509aa 0xf8c0d583ca861f 0x167612084d587d2)))) (q (q (q (w 0x169c11782e103ce 0x168602080fd018a 0x8c40f3823f0b39 0x16822cec0fd018a) (w 0x1042ce80d70b26 0x11e415f8101061e 0x11e42cf8598861f 0x167417185a10442)) (q (w 0x11aa2c9c30f0082 0x164c21545998922 0x98c2da459388f2 0xc3e275830f0b26) (w 0x16f22c9c28304c1 0x169a2cec30f0b36 0x1694048859d0b22 0x1676005816b01fa))) (q (q (w 0x12f4272857f0581 0xbb4174818b04b6 0x137c26e813b053e 0xc3c07780c50b3a) (w 0xc940c38479014e 0x15ac26f413b864e 0x11e4192813b01ae 0x4840b984eb0012)) (q (w 0x138209dc30f008a 0x19c2b084dd064e 0x3f4062800d0072 0x154a2cec30f08f2) (w 0x9240368555064a 0x1b426e45538b4e 0x11e4270859d064e 0x3742b04555861e))))) (q (q (q (q (w 0x3f406285530aaa 0x8ba2a9c30f08f2 0xbb4174823f0b36 0x1556005830f01fa) (w 0x3f42d180910b82 0x15860b58553061e 0xea42cec36f06c1 0xbb412b84e50426)) (q (w 0x13741a88353053e 0xc9c1a3834b09be 0x15842708121064a 0x107c1fc846b061e) (w 0x4ec21083fb08ca 0x138209dc16b0aa6 0x35c06a84df064a 0x4e42a9813b01ab))) (q (q (w 0xfee098816b08f2 0x1b400680d70b35 0x13fc27b80670843 0xfec2818325064e) (w 0xfee187847901fa 0x11ae2e0829f0aa9 0x107c1fc842d084d 0x11423580ad08c6)) (q (w 0x138a1fcc3fb061e 0x35407e813b0ac2 0xfa206ac47907f2 0x58c2a5813b8566) (w 0x3540a781610a7e 0x5ac07e80c50016 0x3403685b8818b 0x16e206ac479061e)))) (q (q (q (w 0x354187847900ce 0x15a421040c5818a 0xc9419384fd09ae 0x3bc07e80c509b2) (w 0x111a062c30f08f2 0xc1c2a740d58912 0x53e143834481fb 0x402187c3af09dd)) (q (w 0xcac26284e905c6 0x121c23243f9865e 0x139c140855a87f7 0xc2618481e8883f) (w 0x972210c1d30971 0x1b42b3442783e6 0x424262442d89ce 0x13aa231c32f088f))) (q (q (w 0x35c08044658212 0x11e608d819488d7 0x111e274832d088d 0x119426244878536) (w 0x139c26bc32f064e 0x137608480c489b3 0x9540f9845f0689 0x107a22fc2210572)) (q (w 0x117c16082610592 0x1374262832f09ce 0xd0c130445f818a 0xf0c06643438582) (w 0xbbc18c819909e2 0x7cc2b5834509b6 0xd0c0fc82b904aa 0x40405681050972)))))) (q (q (q (q (q (w 0xcac19684e7098a 0x336062845f09d2 0x139c1308487083d 0xfe406682bb018a) (w 0x4b41ad40cd819a 0x7a2082c3a9075a 0x7a21a1c2c9059a 0xd0c16043f9840a)) (q (w 0x33412d82dd08bf 0xd1216ec4470442 0x111c11082dd0686 0x136406280cd04ae) (w 0xd14231841e819b 0x334172829b056e 0x107c12e42dd818a 0x13ac131842d053a))) (q (q (w 0xcac27380cd064a 0xb74274832d098a 0x117c13d825c88c7 0xc9427384eb08c6) (w 0x33416e84e90656 0x107c155845e88c7 0x97423180c50486 0x107e26b80cd09ce)) (q (w 0x148c184c3070611 0xcbc19584c509d2 0x13a2066c41f019a 0x131419681f30612) (w 0x107c06684e70212 0x33415c8344819b 0xb7422340cd883e 0x33606280cd0682)))) (q (q (q (w 0x13b216ec1970399 0x8a42cf441f868e 0x4c4024836d098a 0x100c20e817102e6) (w 0x13bc0c5851508ee 0x33414482870952 0x994090816b018a 0x157411582ec8453)) (q (w 0x1314274859f0152 0x33415e832f0656 0x131419684e88807 0x98412e80ff044a) (w 0xafc20184e70452 0x126426d40ff819a 0xb841e184690972 0xaf41778543061a))) (q (q (w 0xd1c0628331019a 0x21c2bc422989d2 0x89c201c22905d2 0x3fc27680cd057a) (w 0xd0412e441d89d2 0x314274841d05ca 0x31606682bd057e 0x31419680a30989)) (q (w 0x8a417640c5819a 0x13a4054855d05d2 0x139c197832b098a 0xaf407f84ed018a) (w 0x1a419f40c5819a 0x13b207fc26305da 0x3fc11282270806 0xcb419784e909ce))))) (q (q (q (q (w 0x31426984dd098a 0x31606682bf057a 0x10e2066c2810ab1 0x3fe0f080050b52) (w 0x972114c28f03d1 0x147c19c4281844a 0xd06229849a867f 0x3fa201c3eb05aa)) (q (w 0x8ba07fc2150436 0x85617482e50082 0xefa10dc247072d 0xd820dbc365036e) (w 0xa34114441d86e2 0xea40b3821a8453 0x2cc079428d875e 0x111e17a82d88873))) (q (q (w 0x982094c1290309 0x9ac19e406180c2 0x118e24d83ea88bf 0x126a234c2f5067d) (w 0x121e1f5848f0922 0x11040f0448f87b2 0x124624683da8883 0x6fc24cc4010945)) (q (w 0x10dc214449b87d6 0x10de0e981ba8853 0xd1226bc51b0a2d 0xfaa26cc247048a) (w 0xd4c1a44497892e 0x10f621e81e089bb 0x78226fc0c105b1 0xcb41f5443f887e)))) (q (q (q (w 0xe060ad838089fb 0xfaa22ac46108a9 0x10c11644618932 0x6ea24cc36b06d2) (w 0x147419d446188c2 0xb5a27ec2f509fa 0x3d21a0c3eb0682 0xc9422344ff8096)) (q (w 0x11a61928468888f 0x12194c32909f9 0xfd400243f387e6 0x161f8800487eb) (w 0x4521f8c4110229 0x10ec0f041158826 0x104625183ea83c3 0x105a1f5c49f07d5))) (q (q (w 0x122c0f044138912 0x16241800483c3 0x102220bc4830879 0x11641f9440988b2) (w 0x10ee22c843e87e7 0xfd220dc4350835 0x4ac29d43f5886a 0x10f61568596886b)) (q (w 0x59c08b835b075d 0x1166082843f872e 0xeb221bc0b7086d 0xd5c2934483848e) (w 0x2c04785a486af 0x97401e82308913 0x59c1cb448b84c2 0xe5224fc3a9075e)))))))) (q (q (q (q (q (q (q (w 0xba2251c3e702d2 0x103407944fd852a 0xa6407f45178942 0x10dc1da82d681ff) (w 0x58c1cc43b587ba 0x3221bc36906da 0x10ec239451b803e 0xdfe0ae837f0877)) (q (w 0xf8a239c497073d 0x89421b44978946 0xbe405b83b4886f 0x6ae0d583e885f3) (w 0xe0a1dac23f06d1 0x100a251c36102b2 0xc840f444038432 0xfdc23a431f863e))) (q (q (w 0x81c10183a88643 0xeb410683aa88eb 0x1476120822e841b 0x147e1f182ad09a9) (w 0xc1620b84570609 0xe7c1d1823b0701 0x8d41b0438186a6 0xffc25042358476)) (q (w 0x115e06981c887ff 0x148e0e685bf0395 0x82e105820f0a89 0x83e05280a10019) (w 0xe7a244c0910911 0xe3c26a437b86f6 0x14ee1c28498871f 0xc4618a831103d1)))) (q (q (q (w 0x144218ac38706d1 0xea2288c2b10486 0x104c09f453f870e 0x16141dc454b87e2) (w 0xa5c07f454f893a 0x14fe114853e81ff 0x154e123824105c9 0xfca2aac39107c9)) (q (w 0x74c17c407d80fa 0x15660b1814c85f3 0x3562b280d5043d 0x156e15982ad0a55) (w 0x13522b0c31105d5 0xc521c5c1e90716 0x78422143158446 0x9f613e833283c3))) (q (q (w 0x10fa199c283084d 0xd9221fc1050482 0xb1c1c04443827a 0xe3e0f3838e8acf) (w 0xe522b4c24503d1 0xd4c1d1457983ce 0x165e16683448747 0xe2e16683190715)) (q (w 0x7322cdc4010379 0xb8c13145a18292 0x2f41fa45a383f2 0x2fc1f940b98172) (w 0x8e41c145a58176 0x16a606e82ec8b4f 0x16ce0e581a30399 0x72a2dac0d30395))))) (q (q (q (q (w 0x49c0c245b78292 0x68c1f345b98252 0xbac04782e48347 0x16ee1c3834285cb) (w 0x161c2dec07104c1 0xdac120822c8b0f 0x8fc1fc45bf86da 0x49a1fcc25f04c2)) (q (w 0x2340e345c18256 0xcb407a408d8396 0x17413045c5816a 0x12f4174405d83f2) (w 0x17260cc83ba8b8f 0x15ea2e5c1a70341 0x14f22e6c117031a 0x11aa29ec25d0666))) (q (q (w 0x224006446b814e 0x49c08b81508b9f 0x16e401f85b10b72 0x17460aa85aa82a3) (w 0xe622e9c1470a45 0x15641b445d5848e 0x8941b6455986da 0xee61a383b88baf)) (q (w 0x5c40d7813105b9 0x7860f081f085bb 0x5c21dec4a70779 0x5a41cc45d9884a) (w 0x35c04581008bb7 0x35e0fa85928117 0xa0c24f820704c1 0xdac120836c83eb)))) (q (q (q (w 0x164e1378250893f 0x127c1b585db0395 0x139c02b84c48bb7 0x4fc1f984188bbb) (w 0x5fc00f81268bbf 0x146a2f0c1430302 0x146e0c0817f0072 0xa822f1c1cb011a)) (q (w 0x32155c2df0556 0x9141cb42df80d6 0xb7a122c3ab075e 0x24417642df80ca) (w 0x179e0ec85828bcb 0xdaa09dc13b0795 0x72a0a2c145071a 0xf220b2c14302ca))) (q (q (w 0x9e427c413b8276 0x8a41d7438d84e2 0x2a403581008793 0x17ae12383948bd3) (w 0xdb22dfc1490b7d 0xdc426645ed8292 0xf942f583e68bdf 0x7401181828bd7)) (q (w 0x6440c6811c8be3 0xc6425e83228be7 0xace159831f0486 0xc7e11580d105d5) (w 0x16d2191c26f0675 0x6ac24945b583b6 0xacc1f441ab870a 0x113c12842b387ca)))))) (q (q (q (q (q (w 0x17d619582190942 0xd8a2fbc2290689 0xdc423945f98b32 0x17ee09c836288e7) (w 0x97a2fec2f50991 0x14a41f545ff844a 0x78c0fa4529868e 0x78c118851283eb)) (q (w 0x110402783f48c03 0x18161e381e88c07 0x137a047c08f0555 0xcbc27f42ab865a) (w 0xcb6196853689bf 0x164a1fcc2b107f1 0xc9c19144ff864e 0xfe628883f88647))) (q (q (w 0x100a29bc00b0ba5 0x1c42c3432b8656 0x58e0b183948807 0x16002840500b1) (w 0x165202cc3470695 0x9c425a4405844a 0x9c425d458789f6 0x78c1cb44a5894a)) (q (w 0x10c0a644bb86b6 0x13d20a6c36b06d2 0x322c9c4af04e6 0x181e03785d380d2) (w 0xe661b5849f0731 0x7ea304c21906c9 0xd1427541fb83ca 0x183604380e28c17)))) (q (q (q (w 0x10d60c1843504c1 0x1552043c0870391 0x14321c8c3910276 0x8841a145558786) (w 0x72c02080e28c1f 0x17940e44041811a 0x5242f145e581be 0x2c405783f48c23)) (q (w 0x2c609d83e4815f 0x4ee21e808f07cd 0x17ac05885790795 0xe640b3836a8797) (w 0x10f625d824487cb 0xcd225dc21305d9 0x37c28d4487890e 0x15e60a1808c8a37))) (q (q (w 0x17422ecc5d90821 0x5ce0b98171005e 0x13ba0b8c13102e1 0x4940c1450f8a1e) (w 0x9d613a837a8ba3 0x11021bdc1690bc5 0xdb2309c2ff05f6 0xb1c22f46158456)) (q (w 0xb1416381e088bf 0x16c113825e8c2f 0x166e2cd84108c33 0xfb22c6c3510b19) (w 0x83425e461b813a 0x7e00f85c08c3b 0x2522e0c0cd0689 0x103c26f40958552))))) (q (q (q (q (w 0x15fc12381e88553 0x26c30d4247875a 0xfca30dc3f1081f 0xeb21f9c053009e) (w 0xac4123461f870a 0xac614383ae848f 0xdb4219803f0b29 0xc861908382807f)) (q (w 0x13a21c1c35903d1 0x912219c4f108d2 0x5840ef46218286 0x134a311c1c9039a) (w 0x5be0b781838306 0x18960c38045023e 0x12ca313c06f0309 0xe361c684ab04de))) (q (q (w 0x157a255c27109e5 0x14c30144f38242 0x171414c82a50466 0x80414282d705b2) (w 0xffc208833f08a6 0xa9605a82f708c6 0xb5e02183670a39 0x136273804d0951)) (q (w 0x11021b3c5fd09a1 0xdfa17ec30105fa 0xc061ec83dd0472 0xffc229823305b1) (w 0x38a1bfc2f308c6 0x1182071c0070012 0xdc427c43dd8332 0x152425c451d89ee)))) (q (q (q (w 0x17f617b84b88abf 0x472067c0cf0019 0x162096c12d02be 0x8ac006415f8242) (w 0x7760ee811c8457 0x532301c51d09f5 0x9bc290414d870a 0x11b61a9846c8c53)) (q (w 0x1292315c371091d 0x143a2c3c5870606 0x224043450f82d6 0xc9e193845e810f) (w 0xaa21c8c11b0721 0xc9415242a9865e 0xc961388250854b 0x12f41f3838f0c09))) (q (q (w 0x117e1b88502865f 0x15ea0b4c1690731 0x5c0f04399887a 0x11140f8443d8696) (w 0x18161a3850a8af7 0x6ee0e980b30375 0x1372316c31907d1 0x32c067462f83d6)) (q (w 0x8942ac40cb8972 0x15660a58614819f 0xba22fec5fd09d1 0x14a42764615862e) (w 0x11f40b083908c63 0x904082414d829a 0x586245825d03c6 0x18720f1c3890b99))))))) (q (q (q (q (q (q (w 0x69c0d1424187c2 0x81410480aa8347 0x13c418184b8834f 0x82629281bc840b) (w 0x8b21c8c4ab0959 0xd1c30444ab84ae 0x13b4292c4e7095b 0xa2c30c45cd89d2)) (q (w 0x187614f856e8c33 0xd0a319c2cf029d 0x16ec08246358446 0xe2a166c14f059a) (w 0x7cc18c42c98592 0x106020836c8717 0xb022ddc2b902c1 0x51c2dc4637853a))) (q (q (w 0x13f627e83ee8c73 0x12d228cc0c50a31 0x108c0ba44b58096 0x120a0bac0c50242) (w 0x17bc26742438486 0x117e22f85048847 0x832241c2190839 0x31419f45ef870a)) (q (w 0x18ee0c885d0867f 0x13ec27b851d06c5 0x117e22f850689f7 0x32283c0c70bd1) (w 0x61c0b8451d828e 0xd06062834082e3 0x18f61c282b30209 0x3da079c0c501e5)))) (q (q (q (w 0x31419e40f7818a 0xce60628338867b 0x3e207ac0c501e9 0x31429a40f9818a) (w 0xb6606282d88a6b 0xcea16ac0c505a9 0x31416d433b818a 0x946062825085b7)) (q (w 0x15f2129c0c504a5 0x31421c457d818a 0x104606284108873 0x118a24ec0c50939) (w 0x3142504463818a 0xfae06283ea8943 0x145a24dc0c50935 0x31417c4517818a))) (q (q (w 0x1486062852085f3 0x14a2239c0c508e5 0x3142a74529818a 0xffe06283fe8a9f) (w 0x123a26bc0c509ad 0x314243448f818a 0x11860628460890f 0x13ca2ecc0c50bb1)) (q (w 0x3141bf44f3818a 0x166e062859a86ff 0x18aa1eec0c507b9 0x314192462b818a) (w 0x18c60628630864b 0x602062c0c50c51 0x10200fc17f003e 0xbcc19d40418292))))) (q (q (q (q (w 0x2cc07a417f84ce 0x18a614284108303 0x52409440f981f2 0x190609c849a8c7f) (w 0x174a255c23d0955 0x9cc25445d38c4e 0xcec22583248c4f 0x23c160432584e2)) (q (w 0xdac1c485da8897 0xe142f7862c8713 0x30405a855e8bb7 0x8b611f822c816b) (w 0x8fe0ae81590379 0xc8218dc31b071d 0x3a41f4455f82b2 0x18b602480f481d3))) (q (q (w 0x1262321c3850565 0x127224cc369047a 0x118a322c3bb0b0a 0xbd419c43bd877a) (w 0x192623783ea8c8f 0x12461b885190921 0xb76212842905b9 0x60018001013d)) (q (w 0xcea001c0910341 0xbdc16c464b84f2 0xede1db82da8c9b 0x912327c14908f9) (w 0x11f21bdc3ab06f6 0x2ba0b8c61f02e2 0x2be07a80f7013a 0x16aa1bdc62106f5)))) (q (q (q (w 0x6f40178011026a 0x1284206851701ea 0x11020dec4630a9a 0x53a134c26d04d2) (w 0x18a407a426d8686 0x1886054856c8a9b 0x100a328c30307fd 0xbdc1ff440383f2)) (q (w 0x193605b864c8ca7 0xd92247c3c3091d 0x66424d43658c92 0x12f42ad84928c93) (w 0xfa25ec28304fa 0x46c2f3403f844a 0x37c24485908237 0xa405544898016))) (q (q (w 0x156e0c284d28053 0x179e30f85ef0c85 0x12aa03bc0770155 0x144412344ab807a) (w 0x14461a38644848f 0x133c26884230741 0x187e05a84e88847 0x1412321c2ad0541)) (q (w 0xdaa1c6c38d0b26 0xd1c2fc45938292 0x18a419645f988c6 0x19161d38194865b) (w 0x1956131823d04c1 0x13b232bc06304c1 0x70c28d45118a22 0x196e0d181a08cb3)))))) (q (q (q (q (q (w 0xe3a1c1c3830791 0xd0c2fb43138626 0x46c1ca438f8616 0x7e4298416382c6) (w 0x294014439580de 0x115e0ed84568793 0xb32298c1e70a7d 0x58c1c942cd850e)) (q (w 0xe260a4838882c7 0x1721c9c06f0ba1 0x15a412f427f84fe 0xa6c1c7453f8a26) (w 0x12d625a84d0871f 0x15a62908587067d 0xea22c3c1a30239 0xe1c24c83ad025a))) (q (q (w 0x9c41ff412d893e 0x4b6096853a870f 0x15c0b6836309ed 0x12842cc840d01ea) (w 0x12c196405788c6 0x13a427384a909b6 0x13c419484e88753 0xea4262432989d6)) (q (w 0x28605080928753 0x3224cc5d30309 0x17fc18f802105ca 0x8142748281044a) (w 0x861ea82ef05ea 0x134c098804502e9 0xda42f6836d0a7e 0x412172c22303ce)))) (q (q (q (w 0x162c290431f8b2e 0x984132810909d6 0x37403885b1004a 0xcea07dc62101f6) (w 0x13ac0e981310412 0xbbc07e84f1030a 0x144c2608265004a 0x8942ff842f0a56)) (q (w 0x136c056807101f6 0x188406484b901ba 0x3ec235800c81f7 0x188400640fb80e2) (w 0x22e07d80710116 0x157406d85a301f5 0x89c2ca40fb80e2 0x1c407d808b0413))) (q (q (w 0x3ee32484da8117 0xbbc17a849309e1 0x47c090855a88d7 0x13bc13784e68a57) (w 0xcf413586128a7f 0x1c2c443398672 0xe8e1d184ee867b 0x8641f5846f06c1)) (q (w 0xd0a2c5c4e909da 0x10f41a445318a62 0x96c10782c08693 0xbdc1c8443d807a) (w 0xbde19f8521094a 0x10f41c8c29505a9 0x114c130825d0426 0x8e41b0443d88c6))))) (q (q (q (q (w 0x9419e42338466 0xcf603881850b72 0x139a229c1390a5d 0x88c29e44a5867a) (w 0xb52111c2d10596 0xab422a829508d6 0x7a410984a10582 0x195413184e905a2)) (q (w 0xb2e0fc80d7085e 0x13a4321846b0879 0xca221ec22504ae 0xda4132829b070a) (w 0xb0421e825d0a7a 0x1b426281f90012 0x7e411182cb0662 0xd6c09780aa8447))) (q (q (w 0x5d42698179075e 0xa7404b82c104b2 0xec1078223001a 0xc540f480450262) (w 0x96c31b800c812f 0x7a4111836d007a 0xf62738097062a 0x264051857d0989)) (q (w 0x5d201ec045007a 0xb7c29184d30262 0xd1c1b24097808a 0x139c27682190147) (w 0x5d4269856d0b7e 0x9cc2af412f85a6 0xf0c2cc83610472 0x118c10c83470bea)))) (q (q (q (w 0x129425484ed0a22 0xb4c2b6805f0b7e 0x8e6022812f0262 0x40a080150a51) (w 0xfc42048413013e 0x54c21481af022a 0x134c09084f30822 0x4c40e681970472)) (q (w 0x25c005807b025e 0x40402281b101de 0x30420c81408003 0x3e40a980bf0b4a) (w 0x14ea04bc17509e6 0x204fc385076a 0x2fc26d84c50b3e 0x30e056802d0186))) (q (q (w 0x2b406e80570989 0x13a426d84890a46 0x8641a3813906be 0x13cc109836d09da) (w 0x139c0b581750262 0xd441a9830e80af 0x143c08884ea81f3 0xcdc305412f8a7e)) (q (w 0xf0c17783d30586 0x4bc23e84f1091e 0x57c276836b06de 0x15c128826501f2) (w 0x5d42798131030e 0xfac233844d09ce 0x13aa02bc519090a 0xbbc010812f859a))))))))) (q (q (q (q (q (q (q (q (w 0xa1c2874021891e 0x148427541418512 0x50613281410473 0x5041d182870471) (w 0x5061f583fd04ca 0x45400a80c300f9 0xecc1d881af05b6 0x61c07c834b07a6)) (q (w 0x1140ba84f302a6 0x50412e82610426 0xfac233812103d6 0x146424284a108aa) (w 0x13200ac4110852 0x13602b85dd020e 0xbbc2fe812f09dd 0x84c13282d90a2a))) (q (q (w 0x98422a83fd0462 0x12841f5865504c6 0x15ac06384e903f2 0x10ac05680d901ba) (w 0x13aa03ec16b020e 0xbbc1618343067e 0x15bc110825b0582 0x42748533053e)) (q (w 0x1b4216859f0ad6 0x19e124807d00ce 0x4cc16882e509d9 0x1cc0d7809d00ee) (w 0x1ec0cb85cf010a 0x148c0e680090016 0x10440ba84290262 0x114262812102d6)))) (q (q (q (w 0x4dc30d81ae80db 0x5d4279842902a6 0x48426d81990822 0x1cc036805680e7) (w 0x1532036c4c5008a 0x1314022806d015a 0x1de07a84c480db 0x1ee05684a1081a)) (q (w 0x44427582a50195 0x1ec02484a909d2 0x26c0b9407d898a 0x6641ee816d035e) (w 0x14c03e84db01f6 0x131409080ad00f6 0x1ee2088429084a 0x19240d781550c35))) (q (q (w 0x10a40cc80c107ba 0x111c2a4407d8822 0x4c409981cb043e 0x5c401084f0810b) (w 0x13bc2fc828b09da 0x2142ec818902b6 0x11541248121022a 0x13a420884250942)) (q (w 0x12e41fa844909b6 0x444275837f054a 0x14c078809b07e6 0x13c03e80490952) (w 0x1522029c12109d2 0x12e414584ed0042 0x56c15284ef0bf2 0x44408a84eb0312))))) (q (q (q (q (w 0x66c0b681c907e6 0x14c0d782dd032e 0x13c254807d09b6 0x104421481210092) (w 0x169407a402189d2 0x65c0d7809d022a 0x13cc0988153039a 0x1ec010807302ea)) (q (w 0x128420684c50242 0x8627484110852 0x2b4168858105b5 0x25c09880990a46) (w 0x128422a807302ea 0xbcc1c882c0809f 0x7fc0f080a505a2 0x13bc2758573002a))) (q (q (w 0x9fc14582890546 0xd7402780490952 0x98c13082310426 0x2400781f90caa) (w 0x11542338021000e 0x48427484a107d6 0x56124806d098a 0x13b4277835302bd)) (q (w 0x7e402e842f0516 0x98414584ee8043 0x14a40af81eb06a6 0x37c006404f8242) (w 0x13b4202834f019e 0x860b58021009e 0x98c1d582130b39 0xd1c0af81eb06a2)))) (q (q (q (w 0x143c2eb84ed0c62 0x5d42798131030e 0x11bc01084a90092 0x48400a83eb08ce) (w 0x15a00ac06d098a 0x57a00ac0150bba 0x862768511079a 0xf44215855d0865)) (q (w 0x7ac0f9834d007a 0xa5427582c10446 0x13c416883ef0212 0x9240b5814d062a) (w 0x6bc04c8463094e 0x48420884290042 0x136c0cc83eb08ce 0x8600a804d00ce))) (q (q (w 0x84277846d08c9 0x146423b81070952 0x9f40b04015802a 0x1c03486388043) (w 0x12608c8478807b 0x1782026c16906d5 0xf94308404f822e 0x33a026c149009a)) (q (w 0x20416d4053807e 0x128422a80bb0a2e 0x52c00385b880af 0x74296405d80ca) (w 0x90424940238046 0x19e0a1811a80cb 0x10e13180430b11 0x15ca036c13102f9)))))) (q (q (q (q (q (w 0x10d41d7407383d6 0x1f61d2801e80f7 0x6da040c0b70971 0x74c24340858426) (w 0x2961e18490812f 0x159205bc3470905 0xaa05dc2f105e6 0xb0405581a70036)) (q (w 0xae10982628037 0x97a061c30b05d1 0x81c01040c7850e 0x144a010c35b03ca) (w 0x32e2eb822502f2 0x1362067c0990581 0xf8430e40d98b76 0xcac1eb854e81e3))) (q (q (w 0x8641f5846f06c2 0x13b405284ee81f3 0x137427740a589e2 0x456003840281f7) (w 0x173208bc52509d1 0x454097c3eb08de 0x1ac0c2852d0262 0xa82099c5e901ba)) (q (w 0xb0c16080ab055e 0x424275810705ee 0x2a42838009022a 0x3740998019004a) (w 0x1e432240a98bd2 0x16fc2c985bd08f6 0x9409280a908fe 0x17a406e80070266)))) (q (q (q (w 0x2a62b5806b80d6 0xf7a035c06b0019 0xc942c9854306de 0x18742d482ef0426) (w 0x123400084a909d2 0x40402f80450a32 0x1ac04681cf014e 0x2a42d981cd0006)) (q (w 0x29c054856d09ce 0x13b202fc4ed00d6 0x13a202fc05f0292 0x15b42c880018002) (w 0xd74054806b014e 0xa7c000405f80be 0x2a403580a700be 0x139a000c0a90a6e))) (q (q (w 0x17e427b405f870e 0x1661a9805880d7 0x1442053c15f09c5 0x57c27640a98332) (w 0x4560cc864081bb 0x25a092c36f07b5 0xbd41ff40978606 0x20604084e88267)) (q (w 0x134a09bc42109e1 0xdc42fc40018002 0x4de09b84da8283 0x54e1b3862b09a1) (w 0x33614d80cd04c1 0x1384282818b08a5 0xffc2128503095e 0x48429441698822))))) (q (q (q (q (w 0xc2c10585f682db 0x2fc07a417183ca 0x89428040bf80a2 0x14b431f812682e7) (w 0x5942d9811c824f 0xf620b2c1490c7e 0x5d617a864708ba 0x135204fc09f0355)) (q (w 0x103c05d417d85ae 0xcfc206826b017e 0x4b20c2c4a10a42 0x6441d7409f813e) (w 0x6261778486825b 0x18220c5c3470a11 0xe220d3c2190946 0x18a40c04145828a))) (q (q (w 0x136a0dbc4db0972 0xfc0a841d387ba 0x89c003803d0b2a 0x3f4213400780d2) (w 0x1a611384150612 0x974132852302d1 0xec02d800b0a7a 0xbac177803f0536)) (q (w 0x134c1048069044e 0x89c17682bb000e 0x12dc32884d08017 0x5b4258403b8996) (w 0x1284206803b0c5a 0x99413e829b0982 0x31c289825f03d6 0x2b4113861904c6)))) (q (q (q (w 0x2c06d803901a2 0x16e00384d3007e 0xfd41aa857b0a51 0x45427280a70242) (w 0x6ec2b8850a80d3 0x1a427184bf0332 0xfec07a80110136 0x127428b840d0802)) (q (w 0xb412484a10822 0x134c01c80d1015a 0x38401f805b000e 0x454261402d8016) (w 0x134c01f802d099a 0x36c07080ad000e 0x5642ef40078016 0x2e10c860906c2))) (q (q (w 0x110a016c30b0355 0x64c2774039843a 0x16e17a848e807f 0x1a602a81ef04a5) (w 0x30627480c109b5 0x103c0c282c50ac9 0x346250840d017e 0x134a06dc11f035d)) (q (w 0x4dc1ee41158b62 0x5a60c984d282a3 0xd9205cc0550171 0x134a019c033006a) (w 0x18fc26941438286 0x5960b284d282db 0x134a019c03301e9 0x63402741858bda))))))) (q (q (q (q (q (q (w 0x63613b8520809f 0xcea068c32701a1 0x171a0d5c26705fe 0x17bc0f48065055a) (w 0xcd2032c3130bce 0xc341858543026e 0x6be19882d305de 0xc9c22082c50671)) (q (w 0x14420741ab8356 0xc142b281810872 0x6ee04e80f68303 0x2e62be80b90a2d) (w 0x2e404e809b07e9 0x1b603684d28173 0x159a042c2950109 0xe020f0c477058a))) (q (q (w 0x3141918327058a 0xb1c18041e584de 0xbd40998469058a 0xd8a0f7c519091a) (w 0x8b209ac13506f2 0x5c4147847504c2 0x176c31e83e902f2 0x8520a5c14b070a)) (q (w 0x5c6189830b071e 0x7fe1198373073d 0xaac02f80cb09d1 0xfa401f82ef0952) (w 0xe141cd85e70c7a 0x77201fc5470426 0x2cc03284b90322 0x73c2cd80ad0182)))) (q (q (q (w 0x11f40f18131007e 0x128422a84db029a 0x55430d8516807f 0xd842fc8037036a) (w 0x8cc11d83fe806f 0x136c01b815d0642 0x2a2065c4630b32 0x136c19f81b5879e)) (q (w 0x2b417580c083bb 0x77417781d30413 0x118c2cc83610426 0x8220e9c4ed083e) (w 0x56411f80a30426 0xbbc11a832109b6 0x13b406581d303ba 0xe6c278803f083e))) (q (q (w 0x118c2cc84110802 0x1940c8811c807f 0x166c05680c1005a 0x151c098814b039e) (w 0x136c0a6847d03c6 0x32e2a183e8805b 0xc8411d82370556 0x73c01b836f02ba)) (q (w 0x1664250845509e2 0xc2c104403788c6 0x1fc0de414b8182 0x30a03fc51708c2) (w 0x2b4060814b010a 0x107c276803700fe 0x136c01f84eb005a 0x12742c2839b09e2))))) (q (q (q (q (w 0x10ea016c4630b32 0x8cc10085a7058a 0x13c201bc3ff067e 0xcb4274403f8196) (w 0x32e1308281008a 0x14841cf823b0c2d 0x5c065826507fe 0xd4c07d834b03d6)) (q (w 0xfec28c847709de 0x57627384eb093a 0x304202806300a5 0xbc420b41bd815a) (w 0x3041db849a83a7 0x84c112813109d2 0x115426d836906d6 0x189407a41e38942))) (q (q (w 0x12a40f581bd0ae6 0xe7c13282790196 0x5740f1836f0902 0x136c27581e509ce) (w 0x11dc22d84ef06a6 0xfec250840d0a32 0x5761ae802d093a 0x934254810f036d)) (q (w 0x7ac06584e704e6 0x57401684ef09b6 0x1140b740cb84ca 0x61c250840d01ea) (w 0x189c273416f823e 0x52c25c8225021e 0x15cc0b780c10166 0x136c240839f0196)))) (q (q (q (w 0x146423b84ef06a6 0x574016849d07f6 0xc2c28f40cb89e2 0x52e05680c10186) (w 0xc411b80ff01a9 0xd0415581fd052e 0xfc1f482ef0632 0xcc4250845509e2)) (q (w 0x4c41b540d586de 0x4406a81cf0b36 0xdbc0a5851701ea 0x136c1ae815d0196) (w 0x32e250840d09e2 0xc5c30a80850411 0x2b406080b30972 0x166424e858509b6))) (q (q (w 0x344273408588c6 0x14d2068c51908b6 0xfb405d8005058e 0x15c1558139027a) (w 0x115428c845b0146 0x344124802b0942 0x166427681ff09b6 0x7ac28c847708c6)) (q (w 0xd4c20f834b002e 0x5e022849d07f6 0xc8c19382c50301 0x2ee26d84e7018a) (w 0xae022802b0145 0x1c01581390229 0x136c00b84e90176 0x118c2cc81ff08b6)))))) (q (q (q (q (q (w 0x3ec0f5851908ee 0x13bc1a9834b023e 0x11428b849d07f6 0x107c276808501ea) (w 0x5e250840d09e2 0x17ec2fc818700d9 0x4441d4406d8902 0x4e42ad40bb81de)) (q (w 0x7ac05d802b0262 0x103404280f5008a 0xd4c1a5811f0942 0x136c20f849d07f6) (w 0x73c03f402b89da 0xdbc01582d3007e 0x11400b84eb00da 0xd2c08f808501ea))) (q (q (w 0x32c20f84ed01f6 0x11dc20683fb0b32 0x128424e846306a6 0x13c401684ef0a32) (w 0x624174401789b6 0x153c1dd82950366 0x2b424e85850786 0xbbc0d984fc8057)) (q (w 0x2b41e1848f07b6 0x139c05c81aa805b 0xac016836f03c6 0x116c00b84db017a) (w 0x12742c28519091a 0xf0c2e484da8057 0x184a01fc49d0b0a 0xd5c1e982c707ee)))) (q (q (q (w 0xf6c17f82fb03a2 0x12141e184db091e 0xfd2036c519091a 0x126c0d58051033a) (w 0xdac0f1813109ce 0x4401f806d06de 0x13a4015851701ea 0x5c1e184db03de)) (q (w 0x1284206851908b6 0xc7a015c39b06ba 0x139c025825104ca 0xdbc2548213044a) (w 0x12e4016810f05d6 0x2b406080b3035e 0x113c28c848d09b6 0xb624e85850942))) (q (q (w 0x13a417c810d0971 0x115428c848d09b6 0xfe25084110802 0x43c1d681370249) (w 0x134c25482910326 0x3bc27385dd09be 0x17fa025c0f507aa 0x11401f804b050e)) (q (w 0xac275802d01ea 0x146424680170786 0x149a015c4a1081a 0x9d416282c706fa) (w 0x14641a9847700da 0x5c1e184ef09ae 0xfe2a084b8805b 0xfa025c4db0166))))) (q (q (q (q (w 0x123426d84e905f2 0x104420084550a32 0x444254403f8942 0x17fa036c4e709be) (w 0xfc036843704f6 0x13ac02580f5008a 0x5c1ea802b005a 0xf0c05484a1081a)) (q (w 0x41200bc4db002e 0xae1c28545040e 0xa02016c3190b81 0x31a015c4bd0056) (w 0xfe14381f5087e 0xffa025c04501e9 0x1b628c80c503c2 0x6ea03fc41f01f5))) (q (q (w 0xbbc173405580aa 0x125c2a983e2810b 0xeec1df83c1052a 0x21614a80848167) (w 0x48c2be80130ae5 0xb141a44013813a 0x12741fd8012813b 0x2ee163818c8027)) (q (w 0x18e145806300f5 0x14407a803509fd 0x14617783fe806b 0x2f61ff81070719) (w 0x14e029807102e5 0xefc14a84bb06c9 0xd1c060c49d0b0a 0x17e40c3858c818b)))) (q (q (q (w 0x31e09c845302be 0x134a065c14909a5 0x644269406f80de 0x3560a384d281a3) (w 0x134a077c17b09a5 0x5e4269407180e2 0x4360c784d281ff 0x134a091c17709a5)) (q (w 0x16e426941258252 0x4e629b84d28253 0x134a09ec5e309a5 0x16fc26941478be6) (w 0x52e30384d28293 0x134a0aec56d09a5 0x15e4269415f8be2 0x5ce28d84d282df))) (q (q (w 0x134a0a6c16b0299 0x7c269416b8ab2 0x10602084d2803f 0x134a0bbc5b709a5) (w 0x51426941798b42 0x5ee2b184d2828b 0x134a0c0c59309a5 0x184426941898c9e)) (q (w 0x63e1bd84d2831b 0x134a0c8c63b09a5 0x11fc26941938cb2 0x6be1ca84d2833b) (w 0x134a0d9c39309a5 0x1264269408b8116 0x6ee19e84d2836f 0x134a01ec03d09a5)))))))) (q (q (q (q (q (q (q (w 0x8c269404d809a 0x19e03384d28047 0x134a03ec07d09a5 0x1474269407b80f6) (w 0x13e02784d2837b 0x134a02ec05d09a5 0x4b42694127824e 0x18e03184d2825b)) (q (w 0x13120e8c65709a5 0x48403941e1802e 0x61c254817b00c2 0xe7c1d0826504f2) (w 0x1861a9836b06de 0x4c432481030101 0x127423b83fb00c2 0x136c27584ef0a32))) (q (q (w 0x14e0f0805303c2 0x13bc29f806d09cd 0x14c1ea835d09d6 0x12e417780e880a7) (w 0x10c422a864d05b2 0x6640ae80ad037e 0x136c275859f09d2 0x11f4098802b070a)) (q (w 0x53402e85470426 0x402015c1e100a6 0x1924056806501fe 0x4c402e84db0b3e) (w 0xac04f814d08fa 0x12e2015c1e100a6 0x13ac04b80538206 0x78426d802b09e2)))) (q (q (q (w 0x149a015c1e10212 0x4cc274405d86aa 0x18a030c4f10a7e 0x17c254406382d2) (w 0x22c262405f840a 0x13a4329805280cb 0x13aa029c4eb0a7e 0xafc0ae406180c2)) (q (w 0x4c40218649015a 0xac038808b0376 0x14240f284f680db 0x146423b845b0a06) (w 0x16140cc80b280e7 0x2f42754081893a 0x1cc1a3808105de 0x78426d806d07aa))) (q (q (w 0x78403680530056 0x3240a8405389b6 0x26406d4081815a 0x1c4003815d022a) (w 0x84c04240078056 0x107c20e8323077e 0x13c427784e709da 0x161428c845b09d6)) (q (w 0x1c2318599093a 0xac20884290102 0x14c26d819903c2 0x6e40818136800f) (w 0x104420081bb0262 0x136c0cc81e10056 0x1c030800700a6 0x107c059400780a6))))) (q (q (q (q (w 0xac24e85850616 0x14e26d8199000e 0x11ca030c01700c9 0x2e4220826906aa) (w 0x107401c83c5042e 0x1314276841f0152 0x166427884ef09ce 0x14c26d802b08c6)) (q (w 0x174239403980c2 0x10741e28273042e 0x107c05484a9026a 0x13c427784e709da) (w 0x1c08584630b32 0xac02980610072 0x1b40f0400789b6 0x7b4293403989b6))) (q (q (w 0xdd41b982a709ba 0x107c054858b077e 0xfec27784e709da 0xac24e85850332) (w 0x1e01c84db000e 0x139c27480b709d9 0x139201cc4f109de 0x12741fd80a706a6)) (q (w 0x17ea029c0070056 0x107c06e8453073a 0x109402984ef09da 0x166424e83fb0822) (w 0x1e003802b08c6 0x14e00b81070989 0x17603285fd03b9 0x139c13881b50a41)))) (q (q (q (w 0x12a426d801700ba 0x1314081802b00a6 0x131408484eb002e 0x10940634017802e) (w 0x1c24e83fb0822 0xac276801709b6 0x5e2ab8510800f 0x104414280470065)) (q (w 0x13c420f841c8057 0x1a019c4ef09da 0x3c404640478362 0x32c0b58181001a) (w 0x12042774053800e 0x242918173030e 0xdbc065804d00a6 0x146423b80070302))) (q (q (w 0x1c112818480a7 0x1862e585ea80bb 0x974132809d0a41 0xd4c10981eb03fe) (w 0x107c05180fb0176 0x11dc27684ef09d6 0xfac23784670a32 0x68c1e540658492)) (q (w 0x1c0ed8457062e 0x58c17084d480db 0x7e403781af04c6 0x17ac1e5800d078e) (w 0x3540a181c301be 0x4c40324071800e 0xbf2042c0530103 0x22e191824f015e)))))) (q (q (q (q (q (w 0x139c25c80fb064e 0x1314275841f0146 0xa1428c845b09de 0x25e1f584670822) (w 0xf54039813100da 0x1c0a18053010a 0x111402280ae80db 0x2ec02c81f10a56)) (q (w 0x107c25c80fb0026 0x13b427784c509d6 0xfac2338411050a 0x106c09f40858492) (w 0xe8c1cf82fd02b6 0xd405d83530646 0x139c29f80970972 0x116c27784c509d6))) (q (q (w 0x1044142851908ee 0xd602383eb089a 0x16d41ea809780e6 0x1b42da8085000e) (w 0x312036c00700a6 0x22c268409d832e 0x50427d836509ba 0xa1428c845b068e)) (q (w 0xfac23784670822 0x92c057408b8176 0x62c0d5865106ca 0x22c27c84cf0a1a) (w 0x1044142851908b6 0x27e0a084f08117 0x27c0c585550a9d 0x12e40698591052a)))) (q (q (q (w 0x22e00384ed0116 0x13b4045845f0bf1 0x1c09880d50102 0x6dc08f80588117) (w 0x119c05281cf011a 0x14c04584ed07d6 0x166277800700da 0x73c0e580d30069)) (q (w 0x1c276808b014a 0xd6029806d00b2 0x73409c80030b21 0x1342029c0070b66) (w 0x67c00340598282 0x22e0eb800680db 0x1a04fc1d5000d 0x38400340a78196))) (q (q (w 0x2be06f80068153 0x1a059c0d3000d 0x71c00340b7838a 0x2ee0e580068173) (w 0x1a05ec1c9000d 0x73400340c583b6 0x3260a18006818f 0x1a065c0d5000d)) (q (w 0x76400340d38382 0x36e0e1800681ab 0x1a06ec56f000d 0x4e4003408d811a) (w 0x38602385de81bf 0x1a074c13d000d 0x21c00340f18292 0x3ee023854a810f))))) (q (q (q (q (w 0x1a080c5e5000d 0x5cc003410382de 0x4263118006820f 0x1a085c583000d) (w 0x5dc00340418082 0x47e0bc8006822b 0x1a090c145000d 0x62400341338302)) (q (w 0x4de0c68006826b 0x1a09cc18f000d 0x58c003413d82da 0x50e30e8006827f) (w 0x1a0a2c193000d 0x148c0034149833a 0x46e08d8006829b 0x1a01ec03d000d))) (q (q (w 0x8c003404d809a 0x19e03380068047 0x1a0a8c5b3000d 0x13c003415b837a) (w 0x60008006809f 0x1a0aec539000d 0x5940034127824e 0x2e023800a800f)) (q (w 0x902023c1250239 0x22c08e814301a2 0xd640964163809e 0x4740a183110506) (w 0x5960ad804f013e 0x4240d4829f0141 0x2f40ad816302ca 0x99402840a1806a)))) (q (q (q (w 0x7e414d826105d2 0x42606881b280a3 0x1654110805103d1 0x284028c06f01ae) (w 0x90417540a1806a 0xc4c08e822f01a2 0x58e06580a70116 0x15840f4823d087d)) (q (w 0x474068813906b2 0x29c2c8829b013e 0x13c05e81630196 0x17e0b4805e813f) (w 0x77a09cc0a70732 0x58c04f81390232 0x13c05e84eb0142 0x33c28b409f806a))) (q (q (w 0x994290803b0586 0x7e40f482610536 0x1bc06b806f035e 0xcbc275803b806a) (w 0x1bc08480d7023a 0x2aa050c035009e 0x112c00c83e7035a 0x7dc0af857f0306)) (q (w 0x2bc00680db065e 0x44a00cc0350196 0xee426640ab82d2 0xf9c14a80f50782) (w 0x6422582c1008a 0x7dc055815f0afe 0x16142088285065e 0x32c057800d093a))))))) (q (q (q (q (q (q (w 0x29c05680db0166 0x17e42664019806a 0x6441b7804501ea 0x13c00c811d0162) (w 0x10441428131006a 0x36c06580af001a 0xffa00cc0a7015a 0x8141b280f50496)) (q (w 0x107c27684c509ce 0x4c400c8411050a 0x32c057800d0142 0x29c05680db0166) (w 0x1ea00cc09f09d6 0x91c160825b04aa 0x40406e8591028e 0x56c2e7809100da))) (q (q (w 0x34c05b80cb006a 0x14403dc0a70032 0x14601a8019016e 0x27e28185770181) (w 0xcbc15b82bd0051 0x16440d081a501a6 0x29c05b80cb0012 0xa41e186048053)) (q (w 0x12741de8585077e 0x27c0288591052a 0x29c098803500f6 0x6405b81970196) (w 0x51402f84ea8033 0x17405c80c70166 0x3b40ef4029826a 0x5340a8809101ba)))) (q (q (q (w 0xb0c00d4051822a 0x137c257407b8ad2 0x1ec14284cb09ea 0x34401181a50822) (w 0xb8c00681a102d2 0x2b405980af020e 0x5ac1b6802900a2 0x6401a804f026a)) (q (w 0x95c096402380ba 0x47402382ed003e 0x5440638091028e 0xa6027814d00a6) (w 0x51c045803b0019 0x2bc05480b3015a 0xd400c8029020e 0x47201dc02309d6))) (q (q (w 0x13ac01d805f0116 0x41c06880b3009e 0xd400c80230052 0xcfc16183c88077) (w 0x13c2c3832f05de 0x342758017034a 0xec05c810b032e 0x2a4057810701a2)) (q (w 0x8c00c80350052 0x96c00185508033 0x47c1b68151029a 0x8e053849f000e) (w 0xa6069806d0795 0x162201ac0230101 0x314042403b804a 0x8e01180350176))))) (q (q (q (q (w 0xd61ea811700e5 0x3c409883eb08de 0x14600c802301be 0x14405d80c5012d) (w 0xf5406f802301e2 0x11bc01c40238032 0xd7c02d403987d6 0x194274803309e2)) (q (w 0x1341f584ed08de 0x73c05d403389d6 0xcc026803880a3 0x12011c0190046) (w 0xb6428b80310136 0x4c05a864b0b8a 0x13a426285fd0972 0x146422d8411050a))) (q (q (w 0xf5406284a108aa 0x142fe8322800b 0x13bc28c845b018a 0x4e0538080800b) (w 0x1141a3862f0b11 0x119c208828501ea 0x16bc0a9403187d6 0xcc01e80308067)) (q (w 0x9403c81d08063 0x42c0db800d0092 0xf40028137011a 0x3bc01d4025809a) (w 0x23407481b7001a 0x13ba019c03d000a 0x9401984ed0062 0x4c01180ad0032)))) (q (q (q (w 0x29c01a80388027 0x641f5846f0262 0xd3c07840258026 0x23403080b88063) (w 0xc4012811b000a 0xe400c80230026 0x4c01180190062 0x37c078400589d6)) (q (w 0x180c03540138062 0x2b402280068047 0x1a012c0f301ee 0xa5405682c104b6) (w 0x26410982d505b2 0x12341428451004a 0x5d41ec82c3092a 0x13a427883c305ea))) (q (q (w 0x4d41b5836d06de 0x131400c8005014e 0x9600c801309d6 0xacc1ff80c50bf9) (w 0xdbc199810504ca 0x13b405185f90426 0x12c02340318262 0xce1ea808b016a)) (q (w 0x3bc1fc820f0035 0x4ec0db8587034a 0x2e4085808d01a2 0xa1401980e90176) (w 0x13c031803d0822 0x6426284e90062 0x6e2758005004a 0xb141bc83770a4d)))))) (q (q (q (q (w 0x13c421985f9058e 0xde407d403189da 0x12a4018805b0056 0x13a4276841f09e2) (w 0x7c122402b80c6 0xac2624031809e 0x64012801b000a 0x64274401b89d6)) (q (w 0x15c0ac80e08057 0x162c25680bf00aa 0x139c276841f0432 0x11bc20882850056) (w 0x9400d801907d6 0x11c40e980368057 0x5fc1b081a702b2 0x15d425683270432))) (q (q (w 0xac26684c9098e 0x14641f5845b08de 0x6c002839b0032 0xfd2002c3d5004a) (w 0x6ac02a80bf0336 0x13c427384e9002e 0x146422d8411050a 0xd614c800a8057)) (q (w 0x64002802b0989 0x1627580250036 0x2fc02a803501f1 0x13c4273841f09da) (w 0xfac2378411050a 0x47406a81028033 0xd1c034800a8037 0x4002400b8432)))) (q (w 0x121c2be84d0800b 0x11404c8087039e 0xc240f982610582 0x30c30782ef01fa) (w 0x1414f815d0286 0x30c00b402582b6 0x54406381970006 0xe02e8005004a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1302574),(1,8080606236279403757614),(2,1835054),(3,129202952192046),(5,7343059252810270665414944552534026),(9,129207247683630),(10,47),(11,16913350706),(12,9298212968718223654943),(13,1139509673046728750),(15,128104917188654),(16,8892384613948544639144),(17,9298240005716868448298),(20,76473413581721406524448915),(22,9335065929974676054216),(24,9298244509314483306542),(25,708178174002972115000313102367),(30,13892673582),(31,9298244509317771944078),(32,8670951602726953517102),(33,8634058125027579355278),(35,810742502336348206),(38,138554573152302),(39,16174653486),(40,11409768509),(41,8634062628075571724334),(44,9297870644020326514718),(46,129207314800686),(51,16979959854),(55,113809051148334),(56,626470204061641925474833883182),(59,157240766185486),(62,1085497817961938990),(63,196828689416262),(69,16980091061),(71,14832787611),(74,151738845929490),(78,986386735020466218),(82,138554573144124),(83,15771983918),(84,14698111115),(87,14698111123),(89,14698127515),(92,12617924778),(93,12617859226),(94,12617924762),(97,1139534415481421978),(99,11946770586),(100,11611234350),(101,11476754478),(102,8302021237500062253198),(104,132503030800430),(105,12685041835),(108,596758736424455115552935502029),(109,12684976283),(111,10335903790),(112,1697298636805591089158),(113,981871590655615111),(122,157232243359758),(126,1013431426891784399),(127,97318255845422),(131,986385086827159598),(134,97318121644078),(138,129205233991726),(144,129204227358766),(145,97318256042030),(146,93469830922286),(147,129202146820142),(148,93468018917422),(151,128657491869738),(153,15839617070),(154,139104396075054),(158,129203958825006),(159,131957302051020),(160,68727060914218),(161,14765744275),(163,132503232192558),(164,129204428587054),(165,113809252540462),(166,11409768594),(167,1085491220020134095),(168,12148097178),(173,94018043166766),(176,8892384605701536342214),(180,132503030603822),(184,9335137997465191145678),(190,9335043409777113260203),(193,96768164479022),(253,117111814414470),(262,132506990485680),(269,1135037413930541228),(276,132506252378321),(277,1058466322579603590),(289,132505983885488),(290,9298244509318241452204),(310,1085491220020060364),(326,9298244509318241820880),(340,43432789884945),(344,1085495068646301872),(356,139103993340121),(358,1085496717913850063),(388,123709890977992),(396,139103322218696),(397,139104395993293),(417,15101272268),(434,58830449360938),(449,8892344070006086434985),(453,1139534415615615175),(460,9298244509314483323048),(485,9335133493863080427692),(501,424),(502,213856219643910),(518,3514655),(529,911200040096166688525549699102),(551,3514703),(556,9298244509316631068872),(563,3481959),(567,3481963),(581,8634058125577939419334),(587,9335151511563212128460),(590,420),(591,15772262570),(592,428),(597,119860794843279),(602,9297870661063897899023),(620,130307229155533),(623,1288072926217846801),(651,2080587798),(652,413),(664,1085496718383653081),(679,7785431122),(698,128653464461342),(706,3449203),(708,8634058125027579117706),(711,114363101986951),(712,8634062630277010899082),(725,24190463852550),(726,8634062628074497925258),(727,138549069258782),(733,8892384605702140330191),(736,1013430876934668495),(737,8634058125023820988551),(742,1630431722599989290),(746,1135039063399309484),(757,9335151511563211866284),(763,1085491220020134100),(764,7248633898),(768,8634058125027780444298),(774,8043492070650799120522),(783,981888630937346075),(793,132506252443855),(794,1058469622054510795),(813,139102986330258)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2461169,get4 s2461169 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2461169 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x98406680fd05d1 0x14001806f03f2 0x29c2d6815a8007 0x17540868382804b) (w 0x47403a80c3060e 0x4cc090829f0286 0x5340a88007093e 0x1406f802500a6)) (q (w 0x5f417540258006 0x27405e402b8616 0x4c427680a5039e 0x1644002829b0056) (w 0xc06f814d014e 0x9a01ac0250012 0x83410880ff0246 0x17dc184821b051a))) (q (q (w 0xadc15d80350452 0xa6c01580c9057a 0x53406f80a70b22 0x1400180250012) (w 0xf8431a83448007 0x51c00f82b0804b 0x5442558025009a 0x1c08a836d0266)) (q (w 0x24a003c0a70026 0x125c1f482b501a6 0xae42e081e7027e 0x10c18c82bb057e) (w 0x2f200fc0cb0c02 0x131407a83d50c3e 0x1284206801f008a 0xa40018005000e)))) (q (q (q (w 0x140648003000e 0x9b41c5848a803f 0x10a013c2870636 0x7c0ad806f03f2) (w 0x140018007004e 0xa6098812e803f 0xe0a015c005000e 0xaa01ac2c103f6)) (q (w 0x133200fc003003e 0x73c052402b80b2 0xe600380bd006f 0x119c02181eb00fd) (w 0x65c00b403b87d6 0x14003801f0072 0x3641cb40178006 0xa1c01f80ff075a))) (q (q (w 0x140018007002e 0x60a00bc01f0192 0x7e12283990256 0x1400380170051) (w 0xcc27440178006 0x292014c0670176 0xa4262403380a2 0x128420680170066)) (q (w 0xa60018005000e 0x6c0a380270069 0xd0c00480910112 0xc6c0a68151018e) (w 0x18ca004c005000e 0x6e1438021051a 0x6c262801909d1 0xa4004803101a2))))) (q (q (q (q (w 0xc0028007002e 0x1e05380708007 0xb3c0fc80cd0581 0x133a004c5170132) (w 0x1c00480178056 0x14057815b00de 0x29c0988003015a 0x180415c802c800f)) (q (w 0x6606580a70b12 0x6400dc04500ed 0x142f583cb078e 0xc06d80c9015a) (w 0x1c05384a1081a 0x3d4022803a8033 0x29c250840d015a 0xc0038019002e))) (q (q (w 0x163a003c0a70262 0x90c22c401980de 0xfc0f9814f01fe 0x2bc01381610b76) (w 0x1c143801902b6 0x1e00180a7000a 0xfa409f82cf09b1 0x50425840218616)) (q (w 0x137c08884b50966 0x5c250840d01ea 0x12a200bc0210046 0x7c0b484e709be) (w 0x128420680f5008a 0x20c10e85aa803f 0x153c1dd836506f2 0x16bc26385750bf2)))) (q (q (q (w 0x5c400f84cd09a2 0x2bc0ad800f002e 0x32409880ad000a 0x12742c2800301b6) (w 0x11bc2e680a7000e 0x4c4053800707d6 0x8ac00e82c0800f 0xa4c0ca8203027a)) (q (w 0x4d4164834500f2 0x127c1b6805d000a 0xd12007c13302ce 0x13403e83a70a62) (w 0x41c17082e3001e 0x2bc002836d0266 0x760a58046801f 0x44427382a90951))) (q (q (w 0x2b4002801d098a 0x2e40458003015e 0x14033830b0cb6 0x760018007015e) (w 0x3d402280090251 0x108a004c4a1081a 0x11dc00484cf06a6 0x1bc00640098a32)) (q (w 0x41c0c38009007e 0x2bc05480ad000a 0x740018007001e 0x39c04a80e48013) (w 0x384203815502ae 0xdc00b802f07da 0x3d428b809b0022 0x146420580ad000a)))))) (q (q (q (w 0x3c00484a1081a 0x2cc00e84b9000e 0x1312006c4c50006 0x24006804f003e) (w 0xc056800f003a 0x43c0ca4009800e 0x49c092814901c6 0xd1418e8040801b)) (q (w 0x18d400684ab004a 0x4cc1b6804d00ce 0x96c30682c0801b 0xb34094808f01d6) (w 0xa1c03e80190a62 0x141b68133001a 0x170c0944005807a 0x1284206801b007a))) (q (w 0x1c00180ad000a 0xbc00540058012 0x173427484ed09ce 0xfac23784a1089e) (w 0x145c07a809b0026 0x2b426284a1081a 0x400480050006 0x2a))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h28 h31 h51 h55 h60 h61 h64 h80 h95 h96 h107 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u26 := (R u60 (R u28 (R u27 Z1398 27) 28) 60)
  have u32 := (R u60 (R u28 (R u27 Z1401 27) 28) 60)
  have u20 := (R u60 (R u28 (R u27 Z1403 27) 28) 60)
  have u12 := (R u60 (R u28 (R u27 Z1404 27) 28) 60)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u115 := (R u51 Z2594 51)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u76 := (R (R (R Z3925 u12 12) u32 32) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u57 := (R (R (R Z4076 u32 32) u96 96) u121 121)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s2461169 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u34 Z1810 34),Z3339,(R u1 Z8 1)⟩,⟨(R u1 Z421 1),Z2042,Z3837,(R u1 Z421 1)⟩,⟨(R (R Z776 u95 95) u111 111),Z2344,Z4132,(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2778 u50 50),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z127 65),Z1880,Z3539,(R u65 Z127 65)⟩,⟨(R u107 (R u76 Z542 76) 107),(R (R Z2115 u97 97) u121 121),Z3885,(R u107 (R u76 Z542 76) 107)⟩,⟨(R u51 (R u27 Z935 27) 51),Z2375,(R u51 (R u27 Z935 27) 51),(R u51 (R u27 Z935 27) 51)⟩,⟨(R (R (R Z1285 u81 81) u91 91) u121 121),(R (R Z2881 u55 55) u64 64),(R (R (R Z1285 u81 81) u91 91) u121 121),(R (R (R Z1285 u81 81) u91 91) u121 121)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1937 98),Z3641,(R u65 Z238 65)⟩,⟨Z634,(R (R u107 Z2218 107) u111 111),Z3963,Z634⟩,⟨(R Z1048 u17 17),(R u80 Z2476 80),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1478,Z2965,Z1478,Z1478⟩⟩,⟨⟨Z335,(R (R Z2009 u111 111) u119 119),Z3763,Z335⟩,⟨Z664,Z2311,Z4056,Z664⟩,⟨(R u82 Z1107 82),(R (R Z2721 u55 55) u61 61),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3223,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u98 Z1829 98),Z3428,(R u65 Z25 65)⟩,⟨(R u65 Z446 65),Z2046,Z3866,(R u65 Z446 65)⟩,⟨(R u80 (R u76 Z810 76) 80),Z2357,Z4158,(R u80 (R u76 Z810 76) 80)⟩,⟨Z1186,Z2783,Z1186,Z1186⟩⟩,⟨⟨(R u76 Z176 76),Z1894,Z3579,(R u76 Z176 76)⟩,⟨(R u107 Z556 107),(R u34 Z2135 34),(R (R Z3903 u32 32) u96 96),(R u107 Z556 107)⟩,⟨(R u82 Z997 82),(R u63 Z2392 63),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1331 82),(R (R Z2906 u119 119) u128 128),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨Z308,Z1958,Z3670,Z308⟩,⟨Z648,(R u107 Z2250 107),Z3971,Z648⟩,⟨Z1064,(R (R (R u51 Z2615 51) u55 55) u59 59),Z1064,Z1064⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R (R Z3013 u114 114) u121 121) u124 124),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z342,Z2014,Z3801,Z342⟩,⟨(R u80 Z700 80),(R (R Z2325 u111 111) u125 125),(R (R Z4069 u32 32) u96 96),(R u80 Z700 80)⟩,⟨(R u82 Z1120 82),(R (R (R Z2747 u113 113) u119 119) u125 125),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3227 u125 125) u128 128),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1841 98),Z3488,(R u1 Z99 1)⟩,⟨(R u65 Z452 65),Z2057,Z3875,(R u65 Z452 65)⟩,⟨(R u80 (R u76 Z821 76) 80),Z2362,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1215,Z2794,Z1215,Z1215⟩⟩,⟨⟨(R u1 Z207 1),(R Z1903 u97 97),Z3595,(R u1 Z207 1)⟩,⟨Z620,(R u98 Z2154 98),Z3913,Z620⟩,⟨Z1023,Z2435,Z1023,Z1023⟩,⟨Z1447,(R u57 Z2920 57),Z1447,Z1447⟩⟩,⟨⟨Z315,(R Z1982 u55 55),Z3733,Z315⟩,⟨Z653,(R u107 (R u76 Z2258 76) 107),Z3980,Z653⟩,⟨(R Z1074 u81 81),Z2647,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1509,(R u60 (R u28 Z3091 28) 60),Z1509,Z1509⟩⟩,⟨⟨Z346,Z2020,Z3813,Z346⟩,⟨Z735,Z2330,(R (R Z4078 u32 32) u96 96),Z735⟩,⟨(R (R Z1151 u31 31) u55 55),Z2755,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1768 u33 33) u43 43),Z3321,(R (R Z1768 u33 33) u43 43),(R (R Z1768 u33 33) u43 43)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1866,Z3524,(R u65 Z117 65)⟩,⟨Z512,(R u57 Z2083 57),Z3881,Z512⟩,⟨(R u82 Z907 82),Z2367,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z2805 u114 114),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u65 Z231 65),(R u34 Z1917 34),Z3632,(R u65 Z231 65)⟩,⟨Z630,(R u123 (R u107 Z2204 107) 123),(R (R Z3946 u32 32) u96 96),Z630⟩,⟨Z1038,(R (R Z2458 u16 16) u64 64),Z1038,Z1038⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R (R u57 Z2933 57) u59 59) u61 61),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨Z323,Z1991,Z3756,Z323⟩,⟨Z658,(R Z2300 u61 61),Z4025,Z658⟩,⟨(R u18 Z1083 18),Z2692,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1535,(R (R Z3198 u61 61) u64 64),Z1535,Z1535⟩⟩,⟨⟨(R u80 Z399 80),Z2031,Z3829,(R u80 Z399 80)⟩,⟨(R Z750 u31 31),Z2339,Z4110,(R Z750 u31 31)⟩,⟨Z1158,Z2762,Z1158,Z1158⟩,⟨(R u107 Z1790 107),Z3331,(R u107 Z1790 107),(R u107 Z1790 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u98 Z1826 98),Z3341,(R u1 Z12 1)⟩,⟨(R u1 Z426 1),Z2043,Z3854,(R u1 Z426 1)⟩,⟨(R u80 (R u76 Z804 76) 80),Z2345,Z4136,(R u80 (R u76 Z804 76) 80)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2779 u50 50),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z128 65),Z1881,Z3540,(R u65 Z128 65)⟩,⟨(R u107 (R u76 Z545 76) 107),Z2117,Z3886,(R u107 (R u76 Z545 76) 107)⟩,⟨(R u51 (R u27 Z937 27) 51),Z2377,(R u51 (R u27 Z937 27) 51),(R u51 (R u27 Z937 27) 51)⟩,⟨(R u82 Z1319 82),(R (R Z2884 u55 55) u64 64),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1942 98),Z3644,(R u65 Z239 65)⟩,⟨Z638,Z2223,Z3965,Z638⟩,⟨Z1051,(R u80 Z2479 80),Z1051,Z1051⟩,⟨Z1481,(R u60 (R u57 Z2966 57) 60),Z1481,Z1481⟩⟩,⟨⟨Z336,(R (R Z2010 u111 111) u119 119),Z3786,Z336⟩,⟨Z666,Z2320,Z4060,Z666⟩,⟨(R u82 Z1109 82),(R (R Z2722 u55 55) u61 61),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u98 Z1735 98),(R (R Z3224 u125 125) u128 128),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1836 98),Z3451,(R u65 Z28 65)⟩,⟨(R u65 Z447 65),Z2047,Z3868,(R u65 Z447 65)⟩,⟨(R u80 Z812 80),Z2358,Z4161,(R u80 Z812 80)⟩,⟨Z1192,Z2787,Z1192,Z1192⟩⟩,⟨⟨(R Z190 u66 66),Z1898,Z3589,(R Z190 u66 66)⟩,⟨(R (R u76 Z615 76) u92 92),(R u98 Z2148 98),Z3906,(R (R u76 Z615 76) u92 92)⟩,⟨(R u82 Z1000 82),(R u63 Z2396 63),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1332 82),(R (R Z2907 u119 119) u128 128),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z309,Z1962,Z3680,Z309⟩,⟨Z650,(R u107 (R u76 Z2253 76) 107),Z3972,Z650⟩,⟨Z1065,(R (R (R u51 Z2616 51) u55 55) u59 59),Z1065,Z1065⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R (R Z3015 u114 114) u121 121) u124 124),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z343,Z2016,Z3803,Z343⟩,⟨(R u80 Z701 80),(R (R Z2326 u111 111) u125 125),(R (R Z4070 u32 32) u96 96),(R u80 Z701 80)⟩,⟨Z1129,(R (R (R Z2748 u113 113) u119 119) u125 125),Z1129,Z1129⟩,⟨Z1746,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1852,Z3495,(R u1 Z101 1)⟩,⟨Z455,Z2060,Z3876,Z455⟩,⟨(R (R u80 Z827 80) u96 96),Z2363,(R (R u80 Z827 80) u96 96),(R (R u80 Z827 80) u96 96)⟩,⟨Z1218,(R Z2800 u114 114),Z1218,Z1218⟩⟩,⟨⟨(R u1 Z211 1),(R u34 Z1906 34),Z3596,(R u1 Z211 1)⟩,⟨Z621,(R u98 Z2160 98),Z3914,Z621⟩,⟨Z1027,Z2436,Z1027,Z1027⟩,⟨Z1453,(R u57 Z2921 57),Z1453,Z1453⟩⟩,⟨⟨Z317,(R Z1984 u55 55),Z3735,Z317⟩,⟨Z654,Z2276,(R (R Z4019 u32 32) u96 96),Z654⟩,⟨(R u18 Z1077 18),(R u60 (R u51 Z2652 51) 60),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1510,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z1510,Z1510⟩⟩,⟨⟨Z347,Z2021,Z3816,Z347⟩,⟨(R (R Z747 u16 16) u31 31),Z2331,Z4104,(R (R Z747 u16 16) u31 31)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2756,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R u107 Z1777 107),Z3325,(R u107 Z1777 107),(R u107 Z1777 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1867,Z3525,(R u65 Z118 65)⟩,⟨(R u27 Z524 27),(R u107 Z2091 107),Z3882,(R u27 Z524 27)⟩,⟨(R u82 Z910 82),Z2369,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2859,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z1922 34),Z3633,(R u65 Z232 65)⟩,⟨Z631,(R u123 (R u107 Z2210 107) 123),Z3949,Z631⟩,⟨Z1039,(R (R Z2459 u16 16) u64 64),Z1039,Z1039⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R (R u57 Z2934 57) u59 59) u61 61),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z330,Z1997,Z3758,Z330⟩,⟨Z659,(R Z2302 u61 61),(R (R Z4050 u32 32) u96 96),Z659⟩,⟨(R u18 Z1089 18),(R (R (R Z2697 u114 114) u115 115) u124 124),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1536,(R (R Z3199 u61 61) u64 64),Z1536,Z1536⟩⟩,⟨⟨Z406,Z2039,Z3830,Z406⟩,⟨(R u80 Z751 80),Z2341,Z4113,(R u80 Z751 80)⟩,⟨Z1161,Z2767,Z1161,Z1161⟩,⟨(R (R Z1795 u97 97) u115 115),Z3333,(R (R Z1795 u97 97) u115 115),(R (R Z1795 u97 97) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1827 98),Z3385,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z440 65),Z2044,Z3858,(R u65 Z440 65)⟩,⟨(R u80 Z807 80),Z2354,Z4137,(R u80 Z807 80)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2781,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z130 65),Z1892,Z3543,(R u65 Z130 65)⟩,⟨(R u107 (R u76 Z547 76) 107),(R u34 Z2119 34),Z3896,(R u107 (R u76 Z547 76) 107)⟩,⟨Z949,(R u63 Z2385 63),Z949,Z949⟩,⟨(R u82 Z1322 82),Z2898,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z300,(R u98 Z1943 98),Z3651,Z300⟩,⟨Z645,(R u60 Z2235 60),(R (R Z3966 u32 32) u96 96),Z645⟩,⟨Z1053,(R (R Z2482 u111 111) u128 128),Z1053,Z1053⟩,⟨Z1490,(R u57 Z2971 57),Z1490,Z1490⟩⟩,⟨⟨Z340,Z2011,Z3787,Z340⟩,⟨(R Z692 u16 16),(R (R Z2323 u111 111) u125 125),Z4061,(R Z692 u16 16)⟩,⟨(R u82 Z1113 82),(R (R Z2726 u55 55) u61 61),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u98 Z1736 98),(R (R Z3225 u125 125) u128 128),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1837 98),Z3465,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z449 65),Z2051,Z3873,(R u65 Z449 65)⟩,⟨(R u80 (R u76 Z816 76) 80),Z2359,Z4164,(R u80 (R u76 Z816 76) 80)⟩,⟨Z1212,Z2788,Z1212,Z1212⟩⟩,⟨⟨Z194,(R Z1900 u97 97),Z3591,Z194⟩,⟨Z618,(R u98 Z2151 98),Z3908,Z618⟩,⟨(R u82 Z1009 82),(R u63 Z2398 63),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1334 82),(R (R Z2909 u119 119) u128 128),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨Z310,Z1965,Z3684,Z310⟩,⟨Z651,(R u107 Z2254 107),Z3976,Z651⟩,⟨(R Z1070 u81 81),(R (R (R u51 Z2619 51) u55 55) u59 59),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R (R Z1499 u95 95) u125 125),(R u60 (R u28 Z3086 28) 60),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z344,Z2017,Z3805,Z344⟩,⟨(R u80 Z713 80),(R (R Z2328 u111 111) u125 125),(R (R Z4074 u32 32) u96 96),(R u80 Z713 80)⟩,⟨Z1132,(R (R (R Z2752 u113 113) u119 119) u125 125),Z1132,Z1132⟩,⟨(R u51 Z1752 51),Z3317,(R u51 Z1752 51),(R u51 Z1752 51)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1854,Z3496,(R u1 Z103 1)⟩,⟨(R (R (R Z483 u2 2) u12 12) u26 26),Z2064,Z3879,(R (R (R Z483 u2 2) u12 12) u26 26)⟩,⟨(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u26 26) u50 50),Z2364,(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u26 26) u50 50),(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u26 26) u50 50)⟩,⟨(R Z1234 u96 96),(R Z2802 u114 114),(R Z1234 u96 96),(R Z1234 u96 96)⟩⟩,⟨⟨(R u1 Z212 1),(R u34 Z1910 34),Z3613,(R u1 Z212 1)⟩,⟨Z622,(R u98 Z2163 98),Z3917,Z622⟩,⟨Z1032,Z2437,Z1032,Z1032⟩,⟨Z1455,(R u57 Z2922 57),Z1455,Z1455⟩⟩,⟨⟨Z318,Z1985,Z3739,Z318⟩,⟨Z656,(R Z2297 u61 61),Z4022,Z656⟩,⟨(R u18 Z1081 18),(R u51 Z2653 51),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1532,Z3177,Z1532,Z1532⟩⟩,⟨⟨Z348,Z2025,Z3817,Z348⟩,⟨(R (R Z748 u16 16) u31 31),Z2332,Z4105,(R (R Z748 u16 16) u31 31)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2757,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1779,Z3327,Z1779,Z1779⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1868,Z3536,(R u65 Z125 65)⟩,⟨(R u27 Z529 27),(R u107 Z2094 107),Z3883,(R u27 Z529 27)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2371,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u57 Z1254 57),Z2872,(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1932 98),Z3635,(R u65 Z233 65)⟩,⟨Z632,(R u123 (R u107 Z2212 107) 123),Z3951,Z632⟩,⟨Z1043,(R (R Z2460 u16 16) u64 64),Z1043,Z1043⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R (R u57 Z2935 57) u59 59) u61 61),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨Z333,(R (R Z2005 u111 111) u119 119),Z3759,Z333⟩,⟨Z660,Z2307,Z4053,Z660⟩,⟨(R u18 Z1094 18),Z2700,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z1545,(R (R Z3200 u61 61) u64 64),Z1545,Z1545⟩⟩,⟨⟨(R u1 Z417 1),Z2040,Z3833,(R u1 Z417 1)⟩,⟨(R u80 Z752 80),Z2342,Z4124,(R u80 Z752 80)⟩,⟨(R Z1176 u95 95),Z2768,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1799,Z3335,Z1799,Z1799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1828 98),Z3412,(R u65 Z24 65)⟩,⟨(R u65 Z443 65),Z2045,Z3861,(R u65 Z443 65)⟩,⟨(R u80 (R u76 Z808 76) 80),Z2356,Z4140,(R u80 (R u76 Z808 76) 80)⟩,⟨Z1182,Z2782,Z1182,Z1182⟩⟩,⟨⟨Z139,Z1893,Z3574,Z139⟩,⟨(R u107 Z551 107),(R u34 Z2125 34),Z3902,(R u107 Z551 107)⟩,⟨(R (R (R Z967 u81 81) u91 91) u115 115),(R u63 Z2390 63),(R (R (R Z967 u81 81) u91 91) u115 115),(R (R (R Z967 u81 81) u91 91) u115 115)⟩,⟨(R u82 Z1323 82),Z2901,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z302,(R u98 Z1948 98),Z3661,Z302⟩,⟨Z647,(R u60 Z2240 60),Z3969,Z647⟩,⟨Z1063,(R u57 (R u51 Z2499 51) 57),Z1063,Z1063⟩,⟨(R (R Z1495 u95 95) u125 125),Z3010,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z341,Z2013,Z3789,Z341⟩,⟨(R Z695 u16 16),(R Z2324 u111 111),(R (R Z4067 u32 32) u96 96),(R Z695 u16 16)⟩,⟨(R u82 Z1115 82),Z2736,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u98 Z1739 98),(R (R Z3226 u125 125) u128 128),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1839 98),Z3467,Z88⟩,⟨(R u65 Z450 65),Z2054,Z3874,(R u65 Z450 65)⟩,⟨(R u80 Z818 80),Z2361,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1214,Z2793,Z1214,Z1214⟩⟩,⟨⟨(R u1 Z206 1),(R Z1901 u97 97),Z3593,(R u1 Z206 1)⟩,⟨Z619,(R u98 Z2152 98),Z3909,Z619⟩,⟨(R u82 Z1012 82),(R u63 Z2402 63),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R Z2910 u119 119) u128 128),(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩⟩,⟨⟨Z314,Z1971,Z3686,Z314⟩,⟨Z652,(R u107 (R u76 Z2256 76) 107),Z3977,Z652⟩,⟨(R Z1072 u81 81),(R (R (R u51 Z2620 51) u55 55) u59 59),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z1500,(R u60 (R u28 Z3087 28) 60),Z1500,Z1500⟩⟩,⟨⟨Z345,Z2019,Z3806,Z345⟩,⟨Z724,Z2329,(R (R Z4075 u32 32) u96 96),Z724⟩,⟨Z1135,Z2753,Z1135,Z1135⟩,⟨(R u51 Z1765 51),Z3318,(R u51 Z1765 51),(R u51 Z1765 51)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1855,Z3517,(R u1 Z104 1)⟩,⟨(R u76 Z489 76),(R u57 Z2070 57),Z3880,(R u76 Z489 76)⟩,⟨(R u82 Z906 82),Z2365,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1235,(R Z2804 u114 114),Z1235,Z1235⟩⟩,⟨⟨(R u1 Z213 1),(R u34 Z1911 34),Z3620,(R u1 Z213 1)⟩,⟨Z628,(R u123 (R u107 Z2199 107) 123),Z3940,Z628⟩,⟨Z1037,Z2446,Z1037,Z1037⟩,⟨Z1464,(R u57 Z2932 57),Z1464,Z1464⟩⟩,⟨⟨Z320,Z1988,Z3745,Z320⟩,⟨Z657,(R Z2299 u61 61),Z4024,Z657⟩,⟨(R u18 Z1082 18),(R u60 (R u51 Z2655 51) 60),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z1533,Z3194,Z1533,Z1533⟩⟩,⟨⟨(R u80 Z384 80),Z2028,Z3826,(R u80 Z384 80)⟩,⟨(R (R Z749 u16 16) u31 31),Z2333,Z4109,(R (R Z749 u16 16) u31 31)⟩,⟨Z1156,Z2761,Z1156,Z1156⟩,⟨(R u107 Z1781 107),Z3328,(R u107 Z1781 107),(R u107 Z1781 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1875 u33 33),Z3538,(R u65 Z126 65)⟩,⟨(R (R Z534 u12 12) u43 43),(R u107 Z2103 107),Z3884,(R (R Z534 u12 12) u43 43)⟩,⟨Z917,Z2374,Z917,Z917⟩,⟨Z1267,(R (R Z2880 u55 55) u64 64),Z1267,Z1267⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1936 98),Z3639,(R u65 Z237 65)⟩,⟨Z633,(R u123 (R u107 Z2216 107) 123),Z3956,Z633⟩,⟨(R Z1044 u17 17),(R (R Z2461 u16 16) u64 64),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R (R u57 Z2938 57) u59 59) u61 61),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨Z334,(R (R Z2008 u111 111) u119 119),Z3762,Z334⟩,⟨Z663,Z2309,Z4055,Z663⟩,⟨(R u82 Z1103 82),Z2710,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z1552 u96 96),(R (R Z3201 u61 61) u64 64),(R Z1552 u96 96),(R Z1552 u96 96)⟩⟩,⟨⟨(R u1 Z420 1),Z2041,Z3835,(R u1 Z420 1)⟩,⟨(R u80 Z755 80),Z2343,Z4128,(R u80 Z755 80)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2776 u50 50),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u34 Z1801 34),Z3337,(R u34 Z1801 34),(R u34 Z1801 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
