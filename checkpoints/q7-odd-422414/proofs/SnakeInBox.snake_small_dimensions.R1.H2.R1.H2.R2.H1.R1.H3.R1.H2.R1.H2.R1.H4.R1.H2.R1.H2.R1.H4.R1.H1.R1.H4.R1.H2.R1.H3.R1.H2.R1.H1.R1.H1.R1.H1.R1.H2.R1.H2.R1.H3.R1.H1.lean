import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2521109 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 33539064504349) (lf 13577380161131920359472) (lf 141838208024582)) (node (lf 102814874558603) (lf 15638143177) (lf 3506491) (lf 102814874558603)) (node (lf 15637881001) (lf 745555) (lf 3187075) (lf 15637881001)) (node (lf 132504104607917) (lf 8265136760400524181660) (lf 128657893703776) (lf 132504104607917))) (node (node (lf 1812062219) (lf 139101174472877) (lf 139104664330421) (lf 1812062219)) (node (lf 10805797015) (lf 6241787981) (lf 3539279) (lf 10805797015)) (node (lf 1053937981860438154) (lf 16443449557) (lf 105562780467216) (lf 1053937981860438154)) (node (lf 3825639475) (lf 106390194929469984315408416) (lf 3825639475) (lf 3825639475))) (node (node (lf 43433863553039) (lf 106115557171361) (lf 8658067569) (lf 43433863553039)) (node (lf 53330676293649) (lf 12322848423038629232654) (lf 3473761) (lf 53330676293649)) (node (lf 11142112670088899674150) (lf 12765570287955625000986) (lf 138548935098396) (lf 11142112670088899674150)) (node (lf 1515671) (lf 132506789159081) (lf 1515671) (lf 1515671))) (node (node (lf 116560313360530) (lf 5302181895) (lf 3383707) (lf 116560313360530)) (node (lf 1368103) (lf 132505178595533) (lf 3342701) (lf 1368103)) (node (lf 35737416605713) (lf 68725987057741) (lf 123158187999296) (lf 35737416605713)) (node (lf 11584834534455804051482) (lf 68727060930637) (lf 11584834534455804051482) (lf 11584834534455804051482)))) (node (node (node (lf 9799024774) (lf 68723570745373) (lf 132506990739632) (lf 9799024774)) (node (lf 12550627467) (lf 58829979639883) (lf 3473729) (lf 12550627467)) (node (lf 58827831894059) (lf 14228807826) (lf 3416479) (lf 58827831894059)) (node (lf 132504104607889) (lf 6510338139) (lf 131957099724906) (lf 132504104607889))) (node (node (lf 10403029131) (lf 9298023808193998979228) (lf 68727329366077) (lf 10403029131)) (node (lf 1310870) (lf 14832738507) (lf 3473751) (lf 1310870)) (node (lf 3288702989) (lf 1540282755513466902) (lf 128652524994576) (lf 3288702989)) (node (lf 12416622771) (lf 123709823778976) (lf 12416622771) (lf 12416622771))) (node (node (lf 936845490254913676) (lf 106115490054304) (lf 8657969217) (lf 936845490254913676)) (node (lf 12953329809) (lf 13960339654) (lf 3408231) (lf 12953329809)) (node (lf 96768768688294) (lf 120960977617098) (lf 131953073193006) (lf 96768768688294)) (node (lf 1368215) (lf 1630362445917470794) (lf 1368215) (lf 1368215))) (node (node (lf 1237139) (lf 13423403142) (lf 3178789) (lf 1237139)) (node (lf 11342766215) (lf 123709085573265) (lf 3457393) (lf 11342766215)) (node (lf 62125695639569) (lf 139103322218715) (lf 138551351017536) (lf 62125695639569)) (node (lf 103916399583387) (lf 132507057873101) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 13355901063) (lf 139101174472891) (lf 203417436569682) (lf 13355901063)) (node (lf 120409073868939) (lf 120410416439435) (lf 3178821) (lf 120409073868939)) (node (lf 102815948431499) (lf 7852433491) (lf 3408255) (lf 102815948431499)) (node (lf 1466419) (lf 6376087631) (lf 138554572243056) (lf 1466419))) (node (node (lf 909820593553113227) (lf 1432179870104240174) (lf 139104597410012) (lf 909820593553113227)) (node (lf 4362346525) (lf 14027432077) (lf 3440987) (lf 4362346525)) (node (lf 15906218155) (lf 794713) (lf 102265050841116) (lf 15906218155)) (node (lf 16443187381) (lf 6644359207) (lf 16443187381) (lf 16443187381))) (node (node (lf 10134659219) (lf 1679561) (lf 3227907) (lf 10134659219)) (node (lf 123708011454621) (lf 53331750412361) (lf 3211625) (lf 123708011454621)) (node (lf 11745444006) (lf 1810525) (lf 119859250413626) (lf 11745444006)) (node (lf 4362543145) (lf 130307900137643) (lf 4362543145) (lf 4362543145))) (node (node (lf 5973155861) (lf 7047159881) (lf 3408175) (lf 5973155861)) (node (lf 7046766631) (lf 123709085524113) (lf 3391859) (lf 7046766631)) (node (lf 132503030849709) (lf 139103053766813) (lf 131955220676686) (lf 132503030849709)) (node (lf 103366643826842) (lf 139104396091597) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 109960827576454) (lf 139100906021037) (lf 2007157) (lf 109960827576454)) (node (lf 103914654638235) (lf 1053955576194228362) (lf 3359055) (lf 103914654638235)) (node (lf 129204361715851) (lf 14564368595) (lf 3539327) (lf 129204361715851)) (node (lf 12148170899) (lf 106389051217826615441096736) (lf 12148170899) (lf 12148170899))) (node (node (lf 918828892453707914) (lf 96718788228421268288176160) (lf 1056863) (lf 918828892453707914)) (node (lf 53330676293661) (lf 44535523106831) (lf 3318163) (lf 53330676293661)) (node (lf 15906349229) (lf 14564360392) (lf 123155772080156) (lf 15906349229)) (node (lf 12416606359) (lf 1908841) (lf 12416606359) (lf 12416606359))) (node (node (lf 14161436819) (lf 1630279) (lf 3416479) (lf 14161436819)) (node (lf 1417385) (lf 62127843434513) (lf 3441003) (lf 1417385)) (node (lf 35737416622121) (lf 51133398294557) (lf 1523770) (lf 35737416622121)) (node (lf 1531963) (lf 15772237994) (lf 1531963) (lf 1531963))) (node (node (lf 10537361555) (lf 13490512009) (lf 3309875) (lf 10537361555)) (node (lf 15637749927) (lf 8855446076609772716176) (lf 3178869) (lf 15637749927)) (node (lf 106114751783057) (lf 123709890863261) (lf 128657491050586) (lf 106114751783057)) (node (lf 35738222026805) (lf 1135039063399170220) (lf 35738222026805) (lf 35738222026805))))) (node (node (node (node (lf 1138823) (lf 68723570860061) (lf 132507057856721) (lf 1138823)) (node (lf 120409073885339) (lf 14564270217) (lf 3522875) (lf 120409073885339)) (node (lf 15637749897) (lf 679955) (lf 3219847) (lf 15637749897)) (node (lf 106114751733905) (lf 9298167940976811344028) (lf 131956428636256) (lf 106114751733905))) (node (node (lf 2885804043) (lf 139101174472861) (lf 16913440948) (lf 2885804043)) (node (lf 10738679958) (lf 7315529805) (lf 3359063) (lf 10738679958)) (node (lf 1053944578930204810) (lf 16443482325) (lf 113259361976336) (lf 1053944578930204810)) (node (lf 7852171315) (lf 123709890896033) (lf 7852171315) (lf 7852171315))) (node (node (lf 114910844690577) (lf 106115557105825) (lf 8658067553) (lf 114910844690577)) (node (lf 10805813393) (lf 114912858300615) (lf 3490145) (lf 10805813393)) (node (lf 11142112670088899674126) (lf 12765570287955624935450) (lf 105564793733166) (lf 11142112670088899674126)) (node (lf 12013854871) (lf 16108036296) (lf 12013854871) (lf 12013854871))) (node (node (lf 1237015) (lf 581639) (lf 3244315) (lf 1237015)) (node (lf 3154436103) (lf 123709085573321) (lf 3285391) (lf 3154436103)) (node (lf 62126769446957) (lf 68725987057693) (lf 128655746220096) (lf 62126769446957)) (node (lf 11584834534455803985946) (lf 68727060930605) (lf 11584834534455803985946) (lf 11584834534455803985946)))) (node (node (node (lf 1105927) (lf 106115557187765) (lf 132506990543024) (lf 1105927)) (node (lf 14698111115) (lf 120410416455883) (lf 3506497) (lf 14698111115)) (node (lf 102816082665643) (lf 14631461010) (lf 3506557) (lf 102816082665643)) (node (lf 7084346957107568115856) (lf 794719) (lf 1917034) (lf 7084346957107568115856))) (node (node (lf 11476885643) (lf 4362592315) (lf 14020102025498824769596) (lf 11476885643)) (node (lf 1261718) (lf 15906480331) (lf 3490135) (lf 1261718)) (node (lf 7315267629) (lf 1540282755513368598) (lf 131951059927056) (lf 7315267629)) (node (lf 12685058227) (lf 123709555343520) (lf 12685058227) (lf 12685058227))) (node (node (lf 1812127763) (lf 106115489988768) (lf 8657838145) (lf 1812127763)) (node (lf 15100813457) (lf 13893189830) (lf 3424615) (lf 15100813457)) (node (lf 96768768688294) (lf 120960977617050) (lf 1425454) (lf 96768768688294)) (node (lf 101167016493206) (lf 1630362445917470762) (lf 101167016493206) (lf 101167016493206))) (node (node (lf 1237127) (lf 5436416071) (lf 3309861) (lf 1237127)) (node (lf 11745419399) (lf 132505178595473) (lf 3482023) (lf 11745419399)) (node (lf 62126769446929) (lf 123709890977949) (lf 119860592590926) (lf 62126769446929)) (node (lf 102816351084699) (lf 132507057873069) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 13356032135) (lf 103916399665309) (lf 203417436569650) (lf 13356032135)) (node (lf 8043618171440365453450) (lf 129206509461643) (lf 3195205) (lf 8043618171440365453450)) (node (lf 129205167038635) (lf 6241853525) (lf 3441023) (lf 129205167038635)) (node (lf 3959857203) (lf 778319) (lf 2064508) (lf 3959857203))) (node (node (lf 15944059559947) (lf 1581121) (lf 139104597409980) (lf 15944059559947)) (node (lf 6509830173) (lf 15906611405) (lf 3473755) (lf 6509830173)) (node (lf 12685025453) (lf 6510288981) (lf 105563585773596) (lf 12685025453)) (node (lf 12685058197) (lf 196819561496646) (lf 12685058197) (lf 12685058197))) (node (node (lf 10403111059) (lf 1745097) (lf 3260675) (lf 10403111059)) (node (lf 123708011454609) (lf 44535523123217) (lf 3342697) (lf 123708011454609)) (node (lf 1450033) (lf 53332555817037) (lf 123157785346106) (lf 1450033)) (node (lf 12953526453) (lf 15839617226) (lf 12953526453) (lf 12953526453))) (node (node (lf 1269787) (lf 14027399367) (lf 3506479) (lf 1269787)) (node (lf 3825606697) (lf 132506252353681) (lf 3424627) (lf 3825606697)) (node (lf 106114751783081) (lf 139103322218709) (lf 1687630) (lf 106114751783081)) (node (lf 103366643761306) (lf 139104396091565) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 109962438189190) (lf 106115557138589) (lf 8389566549) (lf 109962438189190)) (node (lf 121506840682651) (lf 1053962173263995018) (lf 3408207) (lf 121506840682651)) (node (lf 129205167022219) (lf 14832804051) (lf 85771570872336) (lf 129205167022219)) (node (lf 12550824083) (lf 106390194929471084095537184) (lf 12550824083) (lf 12550824083))) (node (node (lf 918828892453732493) (lf 96718788228421268019740704) (lf 1056831) (lf 918828892453732493)) (node (lf 4362346513) (lf 12322848423588720623686) (lf 3375457) (lf 4362346513)) (node (lf 1433647) (lf 15034163400) (lf 128653330300956) (lf 1433647)) (node (lf 1515699) (lf 7584161865) (lf 1515699) (lf 1515699))) (node (node (lf 1946329107) (lf 5302198343) (lf 3482023) (lf 1946329107)) (node (lf 1482921) (lf 62128917192777) (lf 3457387) (lf 1482921)) (node (lf 35737416622097) (lf 51133398229021) (lf 138550948364346) (lf 35737416622097)) (node (lf 33539064487979) (lf 1941613) (lf 33539064487979) (lf 33539064487979))) (node (node (lf 10537361547) (lf 14564335817) (lf 3359035) (lf 10537361547)) (node (lf 12416589993) (lf 1728595) (lf 3342709) (lf 12416589993)) (node (lf 132504104607919) (lf 139103322218653) (lf 131956025983066) (lf 132504104607919)) (node (lf 35738222026797) (lf 1974385) (lf 35738222026797) (lf 35738222026797))))) (node (node (node (node (lf 1204359) (lf 68723839311901) (lf 132507057660081) (lf 1204359)) (node (lf 12550627475) (lf 1663051) (lf 3162431) (lf 12550627475)) (node (lf 8560118009301034123400) (lf 6107586579) (lf 3375485) (lf 8560118009301034123400)) (node (lf 132504104607913) (lf 9298167940976811278492) (lf 1835104) (lf 132504104607913))) (node (node (lf 2885902347) (lf 7084401006900703232156) (lf 16443408564) (lf 2885902347)) (node (lf 10738679958) (lf 5436448781) (lf 3408215) (lf 10738679958)) (node (lf 1053944579064422538) (lf 9003002018649834406036) (lf 119856431841296) (lf 1053944579064422538)) (node (lf 4094107701) (lf 123709823844560) (lf 4094107701) (lf 4094107701))) (node (node (lf 792721505079361672) (lf 106115288670369) (lf 8658067521) (lf 792721505079361672)) (node (lf 12953329821) (lf 114363102478534) (lf 3514795) (lf 12953329821)) (node (lf 11142112670088899641358) (lf 12765570287405265141786) (lf 113261375242286) (lf 11142112670088899641358)) (node (lf 1466535) (lf 16108036264) (lf 1466535) (lf 1466535))) (node (node (lf 188435) (lf 113812943986823) (lf 3490077) (lf 188435)) (node (lf 11745435815) (lf 132505178595529) (lf 3375473) (lf 11745435815)) (node (lf 35737416572945) (lf 123709890978005) (lf 131954281152576) (lf 35737416572945)) (node (lf 11584834533905444192282) (lf 13429788193594314162220) (lf 11584834533905444192282) (lf 11584834533905444192282)))) (node (node (node (lf 10134560903) (lf 106115557187757) (lf 132506722107568) (lf 10134560903)) (node (lf 14698373275) (lf 129206509478091) (lf 3522881) (lf 14698373275)) (node (lf 96218878664843) (lf 1744981) (lf 3359103) (lf 96218878664843)) (node (lf 8855234388183685070992) (lf 6510338127) (lf 138554169589866) (lf 8855234388183685070992))) (node (node (lf 13624369291) (lf 4362592303) (lf 14020102025498287898684) (lf 13624369291)) (node (lf 1318945) (lf 14832771277) (lf 3359067) (lf 1318945)) (node (lf 11879686315) (lf 1540282755110715414) (lf 1179664) (lf 11879686315)) (node (lf 16443154611) (lf 876643) (lf 16443154611) (lf 16443154611))) (node (node (lf 3422740499) (lf 106115221553312) (lf 3162371) (lf 3422740499)) (node (lf 15101075617) (lf 1712209) (lf 3457383) (lf 15101075617)) (node (lf 11812593834) (lf 120960977551514) (lf 105565599039546) (lf 11812593834)) (node (lf 1515577) (lf 1630362445917274154) (lf 1515577) (lf 1515577))) (node (node (lf 3825393685) (lf 7047028807) (lf 3326245) (lf 3825393685)) (node (lf 95668787273862) (lf 132506252353741) (lf 3506545) (lf 95668787273862)) (node (lf 106114751783085) (lf 139103053766869) (lf 123159127523406) (lf 106114751783085)) (node (lf 846779546229620890) (lf 139104127639757) (lf 846779546229620890) (lf 846779546229620890)))) (node (node (node (lf 891803995751907463) (lf 139100906021045) (lf 203417436438578) (lf 891803995751907463)) (node (lf 85837127663781805736280084) (lf 129207314768011) (lf 3293509) (lf 85837127663781805736280084)) (node (lf 102816082649227) (lf 5973385237) (lf 3473791) (lf 102816082649227)) (node (lf 1378133375302656018) (lf 1843297) (lf 1378133375302656018) (lf 1378133375302656018))) (node (node (lf 24740957921293) (lf 96716463925156082222497824) (lf 139104597278908) (lf 24740957921293)) (node (lf 35736342732817) (lf 1695823) (lf 3490139) (lf 35736342732817)) (node (lf 15906250925) (lf 6510288969) (lf 113260167282716) (lf 15906250925)) (node (lf 16443220149) (lf 196819561496614) (lf 16443220149) (lf 16443220149))) (node (node (lf 14161207443) (lf 1745101) (lf 3293443) (lf 14161207443)) (node (lf 1008911880453062800) (lf 62128917192783) (lf 3359083) (lf 1008911880453062800)) (node (lf 35737416622125) (lf 68725987057755) (lf 128655343566906) (lf 35737416622125)) (node (lf 12953526441) (lf 15839617194) (lf 12953526441) (lf 12953526441))) (node (node (lf 50031738724379) (lf 14564270279) (lf 3522863) (lf 50031738724379)) (node (lf 11879653543) (lf 8265082710607389065360) (lf 3473779) (lf 11879653543)) (node (lf 97318524493969) (lf 123709890928797) (lf 138552290541646) (lf 97318524493969)) (node (lf 102816283967642) (lf 1080994218401956012) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 109962438246537) (lf 139101174472885) (lf 8389566517) (lf 109962438246537)) (node (lf 8117288054694580748428) (lf 5436448843) (lf 3457359) (lf 8117288054694580748428)) (node (lf 837765199746654346) (lf 16443416787) (lf 95667175669776) (lf 837765199746654346)) (node (lf 102266662445202) (lf 106390194929471084095471648) (lf 102266662445202) (lf 102266662445202))) (node (node (lf 25839664226315) (lf 96718788228420168508112928) (lf 778303) (lf 25839664226315)) (node (lf 6509830161) (lf 12322848423588720623630) (lf 3408225) (lf 6509830161)) (node (lf 26941189316623) (lf 1794139) (lf 131951865233436) (lf 26941189316623)) (node (lf 12416508055) (lf 7584161833) (lf 12416508055) (lf 12416508055))) (node (node (lf 3557007381) (lf 598087) (lf 3514795) (lf 3557007381)) (node (lf 1482925) (lf 62128917192721) (lf 3506539) (lf 1482925)) (node (lf 62126769446959) (lf 68725718605853) (lf 113262583201856) (lf 62126769446959)) (node (lf 32439015923739) (lf 68727060930667) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 12550643867) (lf 15638077641) (lf 3391803) (lf 12550643867)) (node (lf 11879653513) (lf 696403) (lf 3252619) (lf 11879653513)) (node (lf 132503030849681) (lf 139103053717661) (lf 1785946) (lf 132503030849681)) (node (lf 35738222026781) (lf 13577380161132188991536) (lf 35738222026781) (lf 35738222026781))))) (node (node (node (node (lf 1204363) (lf 68723570810909) (lf 132506990739664) (lf 1204363)) (node (lf 14698111123) (lf 58829174317131) (lf 3375425) (lf 14698111123)) (node (lf 1400875) (lf 120410819158163) (lf 3391869) (lf 1400875)) (node (lf 132503030800529) (lf 9298154428528259072156) (lf 138553498501216) (lf 132503030800529))) (node (node (lf 5033385995) (lf 9298010295745849426076) (lf 2072701) (lf 5033385995)) (node (lf 1310874) (lf 14027432139) (lf 3424599) (lf 1310874)) (node (lf 3288703019) (lf 1540282755513466950) (lf 123154966773776) (lf 3288703019)) (node (lf 3825639445) (lf 123709823844512) (lf 3825639445) (lf 3825639445))) (node (node (lf 936845489248239752) (lf 106115490054320) (lf 8657969249) (lf 936845489248239752)) (node (lf 15100813469) (lf 13960339658) (lf 3539297) (lf 15100813469)) (node (lf 97318524510375) (lf 121510733373595) (lf 123156980039726) (lf 97318524510375)) (node (lf 1466519) (lf 15638003880) (lf 1466519) (lf 1466519))) (node (node (lf 188423) (lf 13826064583) (lf 3522845) (lf 188423)) (node (lf 96218610196615) (lf 132506252353743) (lf 3408241) (lf 96218610196615)) (node (lf 62126769446953) (lf 123709890977997) (lf 1572928) (lf 62126769446953)) (node (lf 103916399648923) (lf 139104396091627) (lf 103916399648923) (lf 103916399648923)))) (node (node (node (lf 11208417415) (lf 106115557187741) (lf 7852417075) (lf 11208417415)) (node (lf 120409073868947) (lf 129207314800843) (lf 3547567) (lf 120409073868947)) (node (lf 129204361732267) (lf 5973385299) (lf 3383707) (lf 129204361732267)) (node (lf 8855301943827363070096) (lf 778331) (lf 1966192) (lf 8855301943827363070096))) (node (node (lf 13624500363) (lf 4228341807) (lf 139104127525053) (lf 13624500363)) (node (lf 2214830097) (lf 15906513101) (lf 3391835) (lf 2214830097)) (node (lf 12684992683) (lf 1777753) (lf 138548129792016) (lf 12684992683)) (node (lf 12685090997) (lf 7047241767) (lf 12685090997) (lf 12685090997))) (node (node (lf 3422773267) (lf 178126521466952) (lf 3187075) (lf 3422773267)) (node (lf 106113677893777) (lf 53331750412365) (lf 3506535) (lf 106113677893777)) (node (lf 11812593830) (lf 120410617757850) (lf 113262180548666) (lf 11812593830)) (node (lf 4362543157) (lf 1630361895557480490) (lf 4362543157) (lf 4362543157))) (node (node (lf 5973155863) (lf 5973352521) (lf 3359023) (lf 5973155863)) (node (lf 1384489) (lf 132506252353737) (lf 3359091) (lf 1384489)) (node (lf 97318524526737) (lf 139103053766861) (lf 128656685744206) (lf 97318524526737)) (node (lf 103366643826858) (lf 139104127639725) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 92918464454791) (lf 103916399599773) (lf 203416228479026) (lf 92918464454791)) (node (lf 85837127663781805736280076) (lf 981897982156300426) (lf 3342661) (lf 85837127663781805736280076)) (node (lf 129205167055019) (lf 7852499029) (lf 3506559) (lf 129205167055019)) (node (lf 12550840499) (lf 53332555800657) (lf 12550840499) (lf 12550840499))) (node (node (lf 86321394720907) (lf 96718788228421268288241696) (lf 139104060407996) (lf 86321394720907)) (node (lf 53328528777233) (lf 44535523139599) (lf 3539291) (lf 53328528777233)) (node (lf 12684992653) (lf 15034163412) (lf 119857237147676) (lf 12684992653)) (node (lf 12416606375) (lf 196819158614054) (lf 12416606375) (lf 12416606375))) (node (node (lf 14161240211) (lf 14228750536) (lf 3350935) (lf 14161240211)) (node (lf 160532187676712) (lf 53331750412305) (lf 3391851) (lf 160532187676712)) (node (lf 26941189365777) (lf 53332555816989) (lf 131953878499386) (lf 26941189365777)) (node (lf 105565532881064) (lf 129758144315562) (lf 105565532881064) (lf 105565532881064))) (node (node (lf 10404224881745549475850) (lf 15638012103) (lf 3277107) (lf 10404224881745549475850)) (node (lf 12416524455) (lf 8855378520966094717072) (lf 3506547) (lf 12416524455)) (node (lf 132503030849705) (lf 139103322218701) (lf 123159932829786) (lf 132503030849705)) (node (lf 1548349) (lf 1135037413930401964) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1138699) (lf 106115557073053) (lf 1675407238955171892) (lf 1138699)) (node (lf 8117414157133615939724) (lf 7315497035) (lf 3490127) (lf 8117414157133615939724)) (node (lf 1053944579064430763) (lf 14832836821) (lf 102264245534736) (lf 1053944579064430763)) (node (lf 1482805) (lf 106390194929471083827036192) (lf 1482805) (lf 1482805))) (node (node (lf 25839664226311) (lf 106115557171377) (lf 210015311609918) (lf 25839664226311)) (node (lf 6510092321) (lf 12322848423588720590862) (lf 3440993) (lf 6510092321)) (node (lf 25841409253391) (lf 12765570287955625001034) (lf 1277980) (lf 25841409253391)) (node (lf 1515687) (lf 1621357445551554600) (lf 1515687) (lf 1515687))) (node (node (lf 98966516703378) (lf 647239) (lf 3547567) (lf 98966516703378)) (node (lf 12081004712) (lf 123709085573325) (lf 3539307) (lf 12081004712)) (node (lf 62125695688721) (lf 68725987057749) (lf 119859653066816) (lf 62125695688721)) (node (lf 11584834534455804051498) (lf 62129722712109) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 14698127515) (lf 14027399305) (lf 3473723) (lf 14698127515)) (node (lf 15637815465) (lf 6107603027) (lf 3449251) (lf 15637815465)) (node (lf 106114751766673) (lf 139103053652125) (lf 138553095848026) (lf 106114751766673)) (node (lf 68723839311931) (lf 13577380161132188794928) (lf 68723839311931) (lf 68723839311931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16560af816b0a85 0x165428e815d0a41 0xb541c682ba8a3b 0x165e13d82568b2b) (w 0xb1a2ccc2cd058d 0x121a2cdc2cb04e6 0x117c246459d8a1e 0x12fe27f84be891b)) (q (w 0x167e230850d087d 0x10fc25d850f0a19 0x11ea2d1c39f0b43 0x116c26645a58a1e) (w 0xd222d3c3b7099b 0xa9c2cb45a9851e 0x16b628784e48b57 0x12ec1cf45af8a1a))) (q (q (w 0x16ce08b81508b63 0x14f22dac15d0475 0x10fa2dbc57b06ae 0x4240a145178a2e) (w 0x16ee06580a88b73 0x121a2dec277078d 0x33405445bf8b4a 0x170e1f384068b83)) (q (w 0xe9c1d483190b55 0x12f22e2c34d0696 0xeaa25ec5070a12 0x8ac11c45c785ce) (w 0x172e26284c28b93 0x13ac24e448b8916 0x173e0c2824c8b9b 0x127a2e8c2ef0755)))) (q (q (q (w 0x174e239849f898a 0x12ec256c50f0959 0x12d422e84808bab 0x175e256850488bb) (w 0x176603c807b0011 0x11b41278457092d 0xdcc17182568bb7 0x17761d383ab06ee)) (q (w 0x95a289c513087d 0x92a2efc37706e6 0x88421b85e1826a 0xdbc145834c8bc7) (w 0x179e1c585608bcb 0x15742f4c2df04ad 0x17b604580088bd7 0x13fc25345ef810e))) (q (q (w 0x128e28784a28be3 0x95c21282af0861 0x11d622f84748be7 0x17d6110816d0495) (w 0x12ea2fbc36f04ad 0x142428345f98946 0x17ee0b680de8a0f 0x11b22fec1c902a1)) (q (w 0x125c22bc0d708ae 0xd2a0d3c24f034e 0x5cc2fd446d80aa 0x122e24582388bf7) (w 0x222ffc08d0155 0x180e0448601810a 0x2aa302c1170295 0x5ec12346078112))))) (q (q (q (q (w 0x182e25e83a08c13 0x183603480870149 0xe72307c0870011 0x143c24c46118716) (w 0x12ba309c4bb0933 0x185625284af8a12 0x11142b346178682 0x186e22485668c33)) (q (w 0x161230ec4430b09 0x112c2c2461f888e 0x60412546218ace 0xd22312c2210c47) (w 0x9a416446278522 0x7fc0fe85408c53 0x8e42ce850c8c57 0x1676102850d887e))) (q (q (w 0x157a316c11502a1 0xeb42c0462f8602 0x18ce08a814c8c63 0x102c204827d078d) (w 0x3940b9814e8c6b 0x187e30f858e8c6f 0x18e6105819703dd 0x18ee13d82810819)) (q (w 0x15da274c45b09d1 0x18f629c858706ba 0xbe231fc2af07f1 0x1612320c25304aa) (w 0x143c26a46438716 0x191e0e080a88c8b 0x13ca324c15b0475 0xa9c14d464b89fe)))) (q (q (q (w 0x1352326c2c90596 0x143c27744d58b5a 0x102415783f689df 0x16b6080850f881a) (w 0xd2c1a782a90531 0x194607d818a8c9f 0xf32329c1af044d 0x7c226ac3ff09aa)) (q (w 0x48232ac1a9035e 0x195e0f881f5025e 0x11a432cc5010899 0x13c232dc0d70002) (w 0x1424264465d8a12 0x6440e544c989e2 0x113c226800089e3 0xb1c1398268889b))) (q (q (w 0xc148844f8596 0x1ac03480088cbf 0x83409682468cc3 0x139a092c1250242) (w 0x11b405544e78a0e 0x3ac0a8446d810e 0x198e07081ca8a0f 0x48a332c6610155)) (q (w 0x14242384667825a 0x199c0a7466988fa 0x16fc0f1466782a2 0x61411382468b7f) (w 0x19b606c80db0cd7 0x19be2ac81090a95 0x922338c08d0695 0xb9412b4673818a)))))) (q (q (q (q (q (w 0x117e22f84828ceb 0x2aa241c0630155 0xb41ec467780d2 0x10140a746798056) (w 0xf4c098811d0c7e 0x9f417a467b87b2 0xf5217ac4090816 0x4c0a7467d87ce)) (q (w 0x1a0608b814c8cff 0x352341c3e70861 0xac1a6468580fa 0xf641e9811d085e) (w 0x1a2601580a68d0f 0x10922fbc36d0bed 0x6b421a468b8642 0x1a3e27584da8d1b))) (q (q (w 0x4cc0a6469188fe 0x3d40a64693825e 0x1a5e01581508d2b 0x1a440f146998cce) (w 0x1a6e0848691879a 0x91a34ec50909ad 0x6d4212469f83aa 0xb9416446a1886e)) (q (w 0x1a9620283f48d47 0xf340fb83db086d 0x135c23e843d03c6 0x13cc27f84d889af) (w 0x10da279c4110792 0x33405246a78646 0x183e307857c8d53 0x412355c2e70749)))) (q (q (q (w 0x14aa13cc27904ee 0x574356c54902b6 0x147435646af8276 0x1ac61ee842c8d5b) (w 0xd241a680570bd9 0x95c17182c68d67 0x4c359836506ce 0x157414786b58bce)) (q (w 0xb2c1c7855f0726 0x157c1c9855d051e 0xb2c2ae46b7871e 0x157a35dc3930d73) (w 0xe4c2ae838f0d6a 0xf742b446b58d76 0x116427284d707fe 0x504237847108c2))) (q (q (w 0x10e42a1851d0212 0xb9c2b280eb087a 0x158c07082c9059a 0xe4c2ae82850d6e) (w 0x1ad41a380730026 0x2ac046854d0196 0x3c054838f0abe 0x19dc004446f8bce)) (q (w 0x11bc35bc5ef09af 0xe4c2ae86b50522 0xffa237c38f0abe 0x13fc26546b587ba) (w 0x157417185ea8997 0x17ae101853289ff 0x63a35dc31f04ad 0xf7426a46bd81ba))))) (q (q (q (q (w 0xfd411284370ad2 0x159406c80db0a3a 0xb3417182e7003a 0x11bc21c82c9002a) (w 0x15342b185430212 0x102c07f83c689ab 0xf742b286bf880e 0x116c26d83cd07b6)) (q (w 0x10f410181e308fe 0xf6c0fb86908d83 0x1b042b48431086a 0xb0c12b83a50642) (w 0x150c08484d504ca 0xa2c2a685630cce 0x2340658533051e 0x1cc01685ef068e))) (q (q (w 0x2a4063855d0abe 0x190c1c9838f0156 0x1356142846f087a 0x95a348c0c70751) (w 0xe3c2af46c184ea 0x5041d783ca8d87 0x139423884db07fa 0x11fc230845908b6)) (q (w 0xf740f1847b08fa 0x42421e84390406 0xb1c2ae43af8a3a 0x150a1fec4d50726) (w 0x19ec2b18699075e 0x1534039846f084e 0x1a1c0c7814e875f 0x4e411283f501b6)))) (q (q (q (w 0xebc2b48431086a 0xba4173831d0aca 0x157427f853305be 0xe4c045808d00fe) (w 0x13542378349069a 0x2a216fc6c307fa 0x190c1fe82df0746 0xebe08c815085bf)) (q (w 0x157416f82910cc1 0xff61c7855f0726 0x157c35980110d71 0xb7c1c9838f07fa) (w 0xd9427f82c685bf 0x179c1c7855f05be 0xb7e1fe83930aba 0x1782171c2e30bd1))) (q (q (w 0x92a1fec63f0272 0x124222cc24d035e 0x116e12780010cb2 0xe9a230c2ef04ad) (w 0x95419c83ab055a 0x14c2e0446f84a2 0x176c06b4471814e 0xea413d83a688f7)) (q (w 0x1246190843088ff 0x29a13cc27904d1 0x122c1cd44d58196 0xe0c12a83848917) (w 0xe1616e839e8707 0x10d2276c4c509d9 0x16841cd44ff86d2 0x176e25785108a87))))))) (q (q (q (q (q (q (w 0xa622f0c43f067e 0x179e1a58349005a 0x7761e781dd082d 0xe7a2f4c3dd0791) (w 0x11822fcc32b0bf2 0x13ac259446185da 0x136e1e7833f09b6 0xb1a32cc69502a1)) (q (w 0x17541cd467b805a 0x131427b46878682 0xf4a34ac4b50822 0x130a1f6c28d07da) (w 0x12fc1cd44ed89da 0x3d407644a7894e 0x1446288843e897f 0x93a359c3550a85))) (q (q (w 0x13142554497892e 0x79422f85188957 0x80c0f041e5887e 0x145628a843e8d73) (w 0xb9c16344eb89d6 0x1314285842c8d87 0x17541ce44c38986 0x16be2d7843e8a17)) (q (w 0x11f623e85090a21 0x31c1d3450983c6 0x125624a824e8bab 0xecc1db80f1077d) (w 0x12d626284b481e3 0xa5a362c091069d 0x1b1e1ea83d3005e 0xe7223ec47d03c1)))) (q (q (q (w 0x13ac24e45a18b42 0x10fc2ed8340893b 0xea418f83aa89d7 0x1b2612f82ba8bb7) (w 0x1ab2365c25f0b29 0x111c1c246ad8466 0x17e61c585f8870b 0x1aca245c44b0915)) (q (w 0xe2434346b38712 0x1b36222859c8d0f 0x222ac4550001 0x114c000445188a2) (w 0x114e23480d68003 0x8c206bc46b01ad 0x124c1274231890a 0x10fe28c843e849f))) (q (q (w 0x119a232c4c508c9 0x14041184467891e 0x93e281824e8463 0x2228c4fd08a1) (w 0x12e422a400189c6 0x11a625c849488ab 0x1a92235c0f90b79 0xc3144485855e)) (q (w 0x124e22186b2891f 0x1b2224ac2590589 0xf1c20644b98512 0x13161fb813501b2) (w 0x8da271c0750d71 0x12bc28844fd83fa 0x140e14485e08a03 0x121a28cc02b0241))))) (q (q (q (q (w 0x16bc1ff45bd8b3e 0x115622a84788b5f 0xfda23cc3f10d7d 0x1786203840d026a) (w 0x10d4314c13907e9 0x10b42eb83428d4b 0x10b6101835d00ea 0x92a2ebc07b014d)) (q (w 0x6cc03046b3843e 0x29404e809f00a2 0x18624e82bc80a3 0x10da04ec0050125) (w 0xf742d7409f8422 0xcfc25a84ce8367 0x1276144825f0766 0xd02247c48f0535))) (q (q (w 0x103e21584e3081e 0xfe2267c31d0869 0xf4c1ec84e38262 0x1ae603180a88b5f) (w 0x1b1a364c65d0821 0x1a3c25446cf87ce 0xeb419383c90da3 0x1b4e180828904be)) (q (w 0x11ea36ac06b0151 0x6321f0c3e307c2 0xf8e12682490266 0x1b5e0c0820d0495) (w 0xd32352c6a50861 0x16ba36cc28500e6 0x7fc28645af851e 0xd7403a840e8db7)))) (q (q (q (w 0x1b760da8436881f 0x10c234ac695067d 0xaa41e946a18d42 0xdf41bf82568dbf) (w 0xdfe22b84e086fb 0x1a84248c31f0921 0x1b8e0c4824a8dc3 0x1b9613b8273080d)) (q (w 0x1b9e205827d0811 0x1ba6218831d0d41 0x19ca375c18301bd 0x115c26946738446) (w 0x10ac25e839a8ddb 0x7d410c81208857 0x9ec14085c2897b 0x1bc614084068ddf))) (q (q (w 0x20608d808103e5 0xc22379c4870475 0xea237ac34d00ae 0xa042f046f788c2) (w 0x97c19346f98756 0x1bf61f886a08df7 0x15c37fc2990699 0x1c062f38309000e)) (q (w 0x138a381c45709f5 0x138e1e983d90566 0xe72382c0c3014d 0x1c1e1b182030986) (w 0x165a384c3e907a5 0xd222cbc31f055a 0x7fc11b46f58dea 0x1c360ff85c88e17)))))) (q (q (q (q (q (w 0x1c3e1f78219086d 0x10d237dc3010df5 0xab412b47118272 0x1c561f984328e27) (w 0x125238bc20d048d 0x80c2074495850a 0xc9c24a833e881f 0x1bd238cc4a3095a)) (q (w 0x138e2d784e304aa 0x4722d7c3190de9 0x68c20f471b8262 0x10ca38ec411082e) (w 0x59422b471f87de 0xc8c18e85a88e43 0x138e14784e28b53 0x1c22391c4ed07fd))) (q (q (w 0x87406f4709851a 0x94c1c047258442 0x58c0b384568e4f 0x59e180871882c7) (w 0x101a35dc2a90d75 0xb8433a47198556 0x1bbc24882568ceb 0xb405346ef87ce)) (q (w 0x131615584c48e53 0x1782395c6bf058e 0x131435f47198e32 0x11de23b8194898b) (w 0x13da396c3070695 0x95437e44f78956 0x10c415786288dfb 0x9541fa42af886a)))) (q (q (q (w 0x1cbe18083288c53 0xc9a051c0790145 0x1a405247318602 0xb22399c079014b) (w 0x11740f1473584ea 0x1cde13b82c888bb 0x1aaa364c6c90949 0x4d4219473986d2)) (q (w 0xd8c261839a8e77 0xb7439183848987 0x10ae1b1842a8e47 0x87c39ec1d501bd) (w 0x1d41a0473f835e 0x1d0e0e980de8e83 0x2523a2c11503e5 0x1234233823700e2))) (q (q (w 0x69a038c1fd098e 0x3cc09482a5062a 0x7d2094c097012a 0x56422941a7822e) (w 0x16fc38642a582aa 0xdd412b431583fe 0x73c11b437586f2 0x6ac0fa437983f2)) (q (w 0xdcc21b470d83e6 0x1c860b087208e8f 0x5323a4c3570d0d 0x5c40a6474b82fa) (w 0x1cc418086168e9b 0xd3402b83488c2f 0x1cc60be814e80af 0x1f43a7c0c7014d))))) (q (q (q (q (w 0xc7c18c834a8ea3 0xd1430a83268ea7 0xf5415582968c2b 0x184c15e475587b2) (w 0xcdc129833a8c27 0xcee0bf86b2866f 0xb1c16482a90d81 0x1b0610d82488d67)) (q (w 0x1d5e0998135086d 0x102a3acc0c90499 0x17dc1a5475b8266 0xb7430586b08ebb) (w 0xb1617282c48c17 0x18d2264c4c90821 0x17223afc0d902e2 0x6ac11445bf8b7e))) (q (q (w 0x70c0fa47618266 0xc6c389476382a2 0x9ce139834f069a 0x1722334c66903c5) (w 0x149a389c1fd016a 0x5740ad858305d6 0xf6438d83d285d7 0xb2c13982c68e37)) (q (w 0x1d9604580a684e7 0xe8635a84ed0741 0x10d421982b30701 0x1da615682f88ecf) (w 0x1c5a3b5c4750281 0x4e41fc476d8302 0x56c0ff82388edf 0x1fc1b8834c8ee3)))) (q (q (q (w 0x1dd608380308ee7 0xd3225ec4bd03e1 0x1b1636283090636 0x1a8a3bbc31b0611) (w 0x1cdc2f046a384ca 0x133c3ae45e185ca 0x9a21b6c25306da 0xe3c2be44cf85ca)) (q (w 0x4241d683ca8e6f 0x2a23bdc5790ef3 0x1cd42ef477d8cc2 0x9a23c0c5970eff) (w 0x17f4055478384ea 0xd432d45fd805e 0xeb420940338066 0xf5415583d8806b))) (q (q (w 0x1e1612f82be8cb7 0xf52133c2670029 0x26c1c343eb87d6 0x7ca3c3c3a50756) (w 0x1dbc0f94789811a 0xd0a3b7c65b07aa 0x10ec1ab850b8a16 0xc04343478b887a)) (q (w 0x1e36085814c8d0f 0x1e3e21983230849 0x1641a74791886e 0xf5409c81ee80b3) (w 0x7ba3c9c1130376 0x3dc0a54795835e 0x1e3c38740f781f6 0x10923c7c21907de)))))))) (q (q (q (q (q (q (q (w 0x1c4421846a78d4e 0x54408786668e23 0x1d7e1f9875e8f2f 0x43e08783ef07a9) (w 0x108a3cac1a90f29 0xb742b846a78d4e 0xd5c2a0479985ae 0x180c2a9479b86aa)) (q (w 0x10ec0af87228f3b 0x10ec3a4479f887a 0x154c1ab85308e93 0x1e8e34c80a68f43) (w 0x15b42b587490a69 0x14dc1b1857e8f4b 0xb5c296479b8f36 0x129c39747a78ae6))) (q (q (w 0x1ea61058248894f 0x7ba3d5c2b307e9 0x45c3aa47ad842a 0x1ebe00780a88eab) (w 0xe1a3d8c00f0b65 0x18f21c3c25104a6 0xe1c23f463d8f36 0x10cc3d584348f67)) (q (w 0x53a3dac1b10f57 0x17dc1c0400f801e 0xc8c1be82ad0bbe 0x1ede16a839c86fb) (w 0x1a0a3dcc211048d 0x10da36ec3e70dba 0x1821bec43306fa 0xe92030c3910512)))) (q (q (q (w 0xf9c21947bb88c2 0x1efe14483428f7b 0xf2a264c4c90765 0xa3c16347c18212) (w 0xba617482c68f87 0x145230ec61d0b25 0x1e8a2d3c3ad0b4e 0x1ac0e48009075e)) (q (w 0x159c06680a900d2 0x8bc2a583310b0a 0x1d023e2c1d90456 0x4e431a47c78602) (w 0x1ac07580148f93 0x1f3619885848f97 0x5cc3e7c1d50499 0x94c12a82f68fa3))) (q (q (w 0x5b411082468fa7 0x1f5e08c814c8fab 0xc0439784f7082d 0x178612885e089ef) (w 0x1f66128829b0b35 0xb2414282cd0a15 0x17e2285c38f0596 0x21405547db84be)) (q (w 0x1f7e30387dd8012 0x95a3f0c36b0b89 0x4d424247e38842 0x1ad622086b4890b) (w 0x1cba3f2c4410d61 0xe4425c472f871e 0x1bee1c886fa8973 0xde213dc27b0e69))))) (q (q (q (q (w 0x111c3db43798456 0x1e3e06e878e8f6f 0x1dc218ac22b0629 0xc7c3594771845a) (w 0x18561c786148d67 0x1b6a391c4470e45 0x111c30546db8456 0xe8622083a08c17)) (q (w 0x1c224ec3930939 0xe343db40718f8a 0xc562228314871b 0x140a3b8c4450ee1) (w 0x110c38345038722 0x1c1e12886ce8887 0x1b6a30bc38f0c2d 0xe4c36946db888a))) (q (q (w 0x1ede1c781668da7 0x1432038c07500e1 0x10415f47e783fa 0xafe1c5825f05ae) (w 0x68c0ca802708a9 0xd0419f804b00ce 0xc0439784170822 0xa6a013c43d075a)) (q (w 0x1d22025c02d068e 0x120c2fc40678602 0x1d434341958876 0x27222ac7c50876) (w 0x17e6055809d8006 0x754205813901bd 0xb34126824b08b2 0x1d26117854a8d0f)))) (q (q (q (w 0x130e21e843b0985 0x1fa60e9821d048d 0xfcc3f5c63701be 0x15d416b852e8fdb) (w 0x146c16b85348fdf 0x1fce10184c28fe3 0x1fd63e287ef0fe2 0xf4401781310245)) (q (w 0x16123fbc2c7029a 0x1d243f687f70fea 0x334062840b07b6 0x2b416681d90192) (w 0x1f143f946878d0e 0x1fce0e982468fdb 0x7543a147f581be 0xe1e1c387ba8ff3))) (q (q (w 0x2aa1fbc25107ed 0x8ac2b347fb8392 0x18d2343c6870ffb 0x17bc05547ff8262) (w 0xb1c26782ca9003 0x2ac0e4814e899f 0x18dc3ff814c9007 0x65612f81948fff)) (q (w 0x29c05680cd0a8e 0x1a1c3e2822f1006 0xf6c31a45478ffa 0x15d42b685350fda) (w 0x87405680cd018a 0x1fe406f824d048e 0x151c2a286370ffe 0x1e922a2c7fd045e)))))) (q (q (q (q (q (w 0x17042b580ad0602 0x1a403c8087049a 0x1cc3e280090ff2 0x53c07587fd0ffe) (w 0x151e2a2814d0056 0xd0425885f10df5 0x15fa2bac43d0602 0x15d429b85770886)) (q (w 0x1cc3e2843d0c7a 0x18d410e83db0bde 0x91c075868701be 0x110e05687fd037e) (w 0x15d612681bd0151 0x15d406280cd0885 0x53c31b87ff0a8e 0x92a221c5450ffa))) (q (q (w 0x1d222a2c24d0e7e 0x100c16444438886 0xf44287440388d6 0x53431a84cf0806) (w 0x53c07587ff0c6e 0x1fe406f8247043a 0x1d24201c6370ffe 0x18d2221c7fd0886)) (q (w 0xfdc1e3446b81ca 0x10f421d842a87ef 0x19343ec82688857 0x15d6017844e8a8f) (w 0x185222ac35708a9 0xb241638259050a 0x1cfe05985328d0f 0x1f6a3d2c02b0299)))) (q (q (q (w 0x1fb616a87db8876 0x53c0df824d0ff9 0x1ff40668584837f 0xd5c29247ff837e) (w 0x201616e852c9007 0x6fc3fe80c90ffe 0x21c22a857a8fff 0xbc00480690156)) (q (w 0x14ac3cc82c7029a 0xb343ff853d0b06 0x2b40a780eb0886 0x1ff406480c5019a) (w 0x21c05547ff837e 0x1e2e3c5857c900f 0x14da30bc6170aed 0xe7c3c584bb02ce))) (q (q (w 0xe04350863d0c2e 0x9a43fb825104a6 0x10f421d82590586 0x33405687c503b2) (w 0x1ffc3fe81bf018a 0x113c142808700e6 0x15d400480690156 0x59e0a780eb029a)) (q (w 0x10ec29c850b0a6d 0x142c3c585848a17 0xf441c086a10c7a 0xb2432682a70c82) (w 0x21c227828502ce 0x2403480ab00e6 0x3ac221814d0aea 0x31406680ad029e))))) (q (q (q (q (w 0x1ffc0df87fd0192 0x18c400857c82cf 0x15cc2c287db08aa 0x53c05680eb0f8a) (w 0x1ff406681670ffe 0x1ff4062853f037e 0x59e117854b037e 0xf541e9802f0239)) (q (w 0x8be3fc8248837f 0x31436044438e4a 0x6660cc81ca8a17 0x198435180ed0012) (w 0x3ac00446178cbe 0xd1c147846d0d32 0x14cc22a855f08db 0x2a405580ad0186))) (q (q (w 0x1a86115874903b2 0x1a823c5c06b0011 0x19ec2fe46a18cc2 0x157416386a10bfb) (w 0x1a863a4822b0a42 0x14922fec5fd058d 0x31428d845508da 0x198405480ab015a)) (q (w 0x5e416381d90bfa 0x5e4291874902ce 0x59c16e82d50d42 0x1702236c2cd0e92) (w 0xa3c33346a18cc2 0x149c16c856c8fb7 0x29c0e486968fef 0x5e43fb80cd0b82)))) (q (q (q (w 0x1d240b385fd0ffa 0x1a842fec46d059a 0x185618086148d2f 0xa3c2f780eb0d31) (w 0x2ac03986150aee 0xb1c3308259050a 0x5e434b87f70592 0x1d240b387c503b2)) (q (w 0x1a5e2fe846d059a 0x3ec350c19d0395 0x2a4065818f01b6 0x24075806b0f2e) (w 0x21c30a855e8fef 0x2ac12c828500e6 0xb642ae82c9058e 0x1fdc03485bb0a42))) (q (q (w 0x7642fe86970ac2 0x1d240b3822b0f8a 0x11b623682cd07f6 0xbe617c828f0b35) (w 0x10aa2fec4e30af9 0xeec10183e10836 0x10cc2c9853f077a 0x13a420083ff07b6)) (q (w 0x10f421d839f0982 0x11b40b381530f8a 0x59c05682430b0a 0x106e08c877c87c3) (w 0x10ae1ea865b07f1 0x7243d1441b8836 0x37420dc41b0152 0x7641f08249043a))))))) (q (q (q (q (q (q (w 0x142c3a4819f07f6 0x874066841a833f 0x7640cf80cd0492 0x159c06e83fb0e92) (w 0x5cc06f419f8456 0x59c2fd87fc87c3 0x72a0cfc19f0e92 0x201a20dc0eb00d6)) (q (w 0x1154307443d80d2 0x2b406680ab0b0a 0x6d428582490a7e 0x14003806901be) (w 0x59c3a4817302da 0x17ec0d6841a8d2f 0x22c0ca85728bf7 0x161422a857d0cbe))) (q (q (w 0x92429f80ad019a 0x2406f81b50a16 0x5b40b986970bf6 0x59c3e2819f0ffa) (w 0x159a0cac46d0e92 0x59c11580a9048a 0x1d0a0cac1950382 0x113a0cfc0fb02da)) (q (w 0x9ca0dac0030526 0xf7439141c18522 0x9ce39785768457 0xf3a22ac2890689) (w 0x10141e9446d8512 0x6540bd858e8bf7 0x59e3fe81670e92 0x656001802d089d)))) (q (q (q (w 0x37a0dbc1b703dd 0x7c234bc20d0416 0x82c06e86390a32 0x1d0e07681ca8a33) (w 0x1a7a04fc3e7013d 0xfcc21b469f830a 0xfcc35387148e93 0x6de0db81488e2b)) (q (w 0x15f23d1c19701bd 0x91a3e2c53f06ba 0x51e1058639028e 0x7c233fc67f0595) (w 0xca02cc08f00b2 0x25c04a805b00ba 0x16e07481ca8067 0x139c35a405d831a))) (q (q (w 0x85c3d140978fca 0x1ad2273c1f503e6 0x58c24b44ed89da 0x1ad606e87b482c7) (w 0x1eac3c886290849 0x18a409a87908c53 0x10ac09a83d48f6b 0xfde1fb850e8fcb)) (q (w 0x7c2287c2e70819 0x184c1cc47f7842a 0x1a6a1ccc0410512 0xd5c1cc461382ce) (w 0x154c2a8851f0a9e 0xe6632185550a62 0x15562b682890aed 0x92234dc21103dd))))) (q (q (q (q (w 0x174c15e47fd843a 0x1dac21f45d38286 0x153c16b83988ed7 0x14c428f80b7072a) (w 0x59c2208514816f 0x1ffe064824a8733 0x9ca23ec16708f9 0x14742b248018956)) (q (w 0x11242c7451d8d5e 0x201e0bf824a8d5f 0x53a22ec45d0685 0x33405340e781ce) (w 0xd841af84969013 0x202e14a83d886bf 0x53a406c68f0795 0x1b641e7480f81d6))) (q (q (w 0x16962d2864503c6 0x1b0a322c0b30985 0x59c2cf46d9851e 0xf7440683989023) (w 0x1b9637282c88733 0x1822409c1530b91 0x17da0d4c1ab0352 0xd5c3a046e78dce)) (q (w 0xc46188841e902b 0x107e0fe81670a19 0x150a40bc2dd07fd 0x1da4163481982ce) (w 0xb742d047698b36 0x59c1ab85a09037 0x207e0ae86da903b 0xed41db826d077d)))) (q (q (q (w 0x18ec159825684db 0xc4420b42b38816 0xf9c20543118826 0x32c17983a8876b) (w 0xace18f82b2877f 0x77a209c5df074d 0xeb41cc463b8212 0x2086235814a8733)) (q (w 0xf92411c3ad082d 0xa7c1f2437f86fe 0x144434e83ce853f 0x1a743e043e5875a) (w 0x42433485b8904b 0x16c616b85b08b73 0x4f4334c14f0a95 0x164209ec15301c2))) (q (q (w 0xd8c2c9482785ba 0xb5429548298a7e 0x163a291c7990a46 0x15aa1cec39d05ba) (w 0x44c1f5452b85ae 0x1e66072814e87d7 0x574286417582ea 0x1d2610c87489057)) (q (w 0x14be29783550a49 0x1684257829d0685 0x1fda416c3530a22 0x11ea417c0df0f46) (w 0x19bc2c5435386a6 0x20ae224882a88f7 0x167622580b90b39 0x1de228846300ed)))))) (q (q (q (q (q (w 0x114622580b90fcd 0x118e2c683550af1 0x37a17ec2fd08b5 0x20c607f87e7825a) (w 0x18a4419c18501bd 0x88438a48358422 0x20e615f851e906f 0x20ee2ac81090b15)) (q (w 0x20f606d80dd0319 0x91a41fc2950011 0xb542d148418302 0x2116198839a9087) (w 0x168a3ffc17f0ffd 0x2f428d48478a46 0x8843ff48498166 0x16441b1853c9097))) (q (q (w 0x21360bf80de8b23 0x162a2e7c1d50b9d 0x182e296858f0c16 0xe862c783a10b15) (w 0x37a427c2bf0a59 0x214610f821b8436 0x118c2bd815f0455 0x8ae21383550a5e)) (q (w 0x6fa231c0dd106d 0x214e231883787ce 0xe6c297822b104d 0x33c19d422b873e) (w 0x156c084858c8677 0x11ec1cc858e8a5f 0xe662ac85930b16 0xb5c414833b0a59)))) (q (q (q (w 0xcee2b985a30a86 0x210228cc1970a31 0x87434648278442 0x1eaa420c19d0d1b) (w 0x88438f473b8e76 0x6b60d6819c8e3f 0x8841f786a70e3d 0x1a9e3d0855087df)) (q (w 0x14b23d0c1350319 0x206e2c788291036 0x215614781b50e35 0x168c29682dd0b21) (w 0x44c3f245918a86 0x83437541138e2e 0x1c5e124824d0416 0x205e29688170b1d))) (q (q (w 0x20ca335c0d90cd5 0x142c124824d043e 0x59c2ac4857818a 0x1fbc1b187f090b3) (w 0x150a3f7c5430b46 0x21241ca87cd1052 0x215e42b885b90b2 0x217628d82dd0a79)) (q (w 0x217e16682c90a45 0x206a41cc8390a9d 0x1a2408e48619092 0x1a2609d8398823b) (w 0x92410f811d0856 0x218e42b813b018a 0x218c42488571035 0x175c004481b90b2))))) (q (q (q (q (w 0x1b54431c73310af 0x474215839890cb 0x324126817f0312 0x6a0bfc13b1036) (w 0x6e022804904fe 0x188a022c0c510b5 0x74c06f827f843e 0x216c0bf804503aa)) (q (w 0x59c43288608c47 0x11602286230ab2 0x324311c0690151 0x213400d481b808a) (w 0x206c00480a70052 0x75402280c90daa 0x15ca014c17f03a6 0x15aa022c52d0082))) (q (q (w 0xcac12f856f004e 0x12ec27784ad0946 0xaa4025417f8736 0x147609d851c8097) (w 0x7822b7c1831099 0x59c0f141e182ce 0x77e0b381de83c7 0x1e12118c1670461)) (q (w 0x6bc35a47858726 0x20561c488148d6b 0x175a1f7c0dd07dd 0x11242da45d78186) (w 0x16d60b385b88893 0x1c522dcc22d0c91 0x21433b464981ba 0x11760b3845c8e2b)))) (q (q (q (w 0x14220f2c16703c9 0xe2c1ce450982ce 0xe261c484a68717 0xca1cec167081d) (w 0x59c0134033815e 0x103e0668470804f 0x1efa224c22d0891 0x59c31d43918722)) (q (w 0x51e0e9814688e3 0x6ca1c7c38f09ed 0x59c2d241b38882 0x1b1431e817e894f) (w 0x46c01782cb0fde 0x82c06f82790012 0x71c0fa81f10486 0x31405681d90392))) (q (q (w 0x18c1ca87cd0192 0x1db4034806b0142 0x6e40f8417f8052 0xa4050817f0482) (w 0x6e6427857282ff 0x17fa13cc2d70579 0x2aa27bc02902fe 0x12640dc45a582fe)) (q (w 0xe5431e839b0976 0x18e631c80de8bff 0xb2c14283430af9 0x7ac0e580ed0026) (w 0x91c0c285ff0c72 0x12b43b6817f0192 0x13dc31e839b0976 0x4ec3e680ad018a))))))))) (q (q (q (q (q (q (q (q (w 0xa42d28073072a 0x72c07480de8597 0xb2c0f3820b0012 0x214044876d02fe) (w 0x7c20bfc0290b4a 0x1e4c06f42cb8376 0x1f6433a872a89ef 0x12ec24c84f70372)) (q (w 0xc2c02f839b064a 0x224042863d0706 0x74c21185a5011a 0x314056817f03aa) (w 0xa43e683370192 0x82c419405f872a 0x1fe436b8249049a 0xa402f817f8dae))) (q (q (w 0x1dbc08d866480bf 0xe820dcc05f0052 0x163c105c52d05ba 0x182c0fb824702a6) (w 0x164c1ca863d0617 0x49401786c4864b 0xc9403481c703ea 0x4ec1ca87cd0372)) (q (w 0x17c05680c50192 0x95437f41b98052 0xc6e32783090636 0x164a0dcc1b90155) (w 0x32405687cd0616 0xa40dc808d0c7a 0xc2e02f8395018a 0x7ac004805d048d)))) (q (q (q (w 0xc2c089842b03d2 0x6e40508089010a 0x4ec014805f0192 0x9e013858880bb) (w 0x164c105815f0a59 0xe543e68591004e 0x12ec27784ad0946 0x23431e822b0afa)) (q (w 0x2b416583950f9a 0xa402f80c9018a 0x75427b805d0482 0x9e014805d03a6) (w 0x29a02ec08d014d 0x9c01486d50c06 0x7c40e380aa804f 0x20d2014c0270422))) (q (q (w 0x84428c8791026a 0x1304274881680bf 0x185429241138736 0xa1408985b70e46) (w 0x7ac00a83d904b2 0x3f41ed81cb0012 0x20f40c6879101ea 0x1cc1ca87cd02a6)) (q (w 0xaa4210838081fb 0x27c06f83d30866 0x1e3c07e818507ce 0x234044808500be) (w 0xe5409d80290142 0x32406280ad0422 0x37a014c0270f72 0x19c29e40fd8262))))) (q (q (q (q (w 0x1e7c29640678af6 0xb74401406780ce 0x150c2d185b710ba 0x1cc1f980670227) (w 0x7bc3c481f30f46 0x1e443e683db01fa 0x32401481d503a6 0x8441ca80ad018a)) (q (w 0x1e3c06f4029804e 0x92c02f81d503a6 0x4ec10880290492 0x20f43da4029804e) (w 0x94415686be80bf 0x10dc21983230702 0x15443db80b680cf 0xe6c2a184bb02ce))) (q (q (w 0x3f63bc853a816f 0x3f607e83570ef5 0x1a9c0b385110d3a 0x19c1ed8485016e) (w 0x19e09d805f072a 0xd4405bc8590a85 0x1a40cc415f886e 0x126430b88388333)) (q (w 0xe6c2a184bb02ce 0x1a43a141b98276 0x1a3438083090d46 0x95c0dc83510696) (w 0xdb406f815f07e2 0x17c413818500ce 0x32406280ad0276 0x9c12383950f9a)))) (q (q (q (w 0x1c8c28f415f8052 0x109421a41b98aae 0x44c2a1836d06a2 0xf6c0dc81670457) (w 0xfbc429883d037e 0x4ec123815302be 0x3140568029004e 0x57e1ca87cd0192)) (q (w 0x1ba20dcc8590225 0x168c29185e507ea 0xd441a5855902ce 0x3f205bc1b9016e) (w 0x1a74166840b07b6 0x150c28885a30d4e 0x3f61ca87cd10b2 0x6740e580630651))) (q (q (w 0x3e41e08257060e 0x1bf41a582fb081a 0x168c1a885f1059a 0x15640b385430a26) (w 0x88405b824301fa 0xe543e6815f043a 0xa405680c50192 0x88410e80df004e)) (q (w 0x211a0afc02702be 0x20641a8834d051e 0x214c2ac81670226 0x8aa154c0270276) (w 0x192406f422b90b2 0x74c120822b055b 0x9c154815f03aa 0x32406280ad0052)))))) (q (q (q (q (q (w 0x220afc3950f9a 0x22c043819d00b6 0x8ae06d81b900b7 0x72c076801310bd) (w 0x168c04383511082 0x8ac42c81130a86 0x2b401480270276 0xe543e680c9018a)) (q (w 0xf62076c15f0142 0x6740e580e9107e 0x1de42c542cb81b6 0x1a7421b855907b6) (w 0x21642a1851106a2 0x1f340568029004e 0xc1e0768241072a 0xc1c185c3ef01bd))) (q (q (w 0x9c07681d503a6 0x61402d80fc81db 0x28406280ad01b6 0x9c076885302be) (w 0x1fca02dc13b0052 0x2b406f821d00ce 0xe543e680c9018a 0x209c014813b10a6)) (q (w 0x19e02d802701da 0x17dc21a86fd0fc5 0x153c24c85b081fb 0x2407e86a31072) (w 0x1a8c38043078a3e 0x1bf400480fd0842 0x59c2a18351086a 0x21c06f821d060e)))) (q (q (q (w 0x32405680670116 0x214c0af83950f9a 0x3b441380290276 0xab202dc05b004e) (w 0x16c0ea81d30482 0x6e202dc02701da 0x93433980290dd6 0x16c1248221043a)) (q (w 0x19e1ca87cd004e 0x22c043878b0455 0x19cc0148183016e 0x16c1248221049a) (w 0x87406f802700ce 0x9c02d82490442 0x19cc0c1884880cf 0x19c05bc0df049a))) (q (q (w 0x92410e82210f9a 0x19e02d8027072a 0x150c1a885e301bd 0x212c06f40ed90b2) (w 0xe543e680ec82bf 0x88c02f824a81db 0x74c076815f1092 0x9c09d806703aa)) (q (w 0xb2a02fc05b0052 0x1c6c043883f00d6 0x156433c81670226 0x19cc09d81830552) (w 0xfbc08e80df004e 0x1f34126802900be 0x92410e813b072a 0x87405b802700b6))))) (q (q (q (q (w 0x17c1f7805b0492 0xa602d8647004e 0x209c126821d1065 0x189406f405f8492) (w 0x17c0ea81d300cf 0x9c02d802900bf 0xa60c187ce804f 0x161202dc1d30ff9)) (q (w 0x3b606680b7804e 0x10941d285a90fa5 0x57e1b484ff0d16 0x1ea20c1c25f0ae5) (w 0x8ae06f81b983a6 0x95c04b82cd0bb5 0x25e2c787c50b16 0x25c215811b0ef9))) (q (q (w 0x54c23787b303ee 0x834107859300ba 0x3b405b8249049a 0x25e10680de80bb) (w 0x4b40ddc1bb03dd 0x75404b824b031a 0x4ec076805d03a6 0xeac2ed833880bb)) (q (w 0xaa623782f7041f 0x6740e5806b10ad 0x20f407a82270e66 0x92412683e30266) (w 0xab609d805d01da 0xe62165c06b0b81 0x1f92183c13b00ba 0xf52192c18d025a)))) (q (q (q (w 0xc941258653025e 0x7543d9820f07fa 0x1e8409683d4864b 0x37a19bc24b031a) (w 0xc1c1928337043e 0x4ec02e80ed016e 0x87e15681d303aa 0x4b41eb8347014d)) (q (w 0xf520c6c18d0f42 0x92c329812f0272 0xaa423f836b031a 0x2dc10f868909c6) (w 0x75402e813b01da 0x59c280405d855a 0x25c2b7824a831b 0x3b4014871703a6))) (q (q (w 0x6fc1cc409780ba 0x4cc1fc80970276 0x2dc2378249049a 0x6343a0409781da) (w 0x15f43e285590602 0x6fe3ff80de831b 0x1b5406f81370035 0x25c0e981bf047e)) (q (w 0x6e076805d0052 0x92c0e9818101bd 0x6c2e7805d8492 0x173c06f409781da) (w 0x4ce076824d0266 0x63629f818d0b25 0x5fc04b81330a16 0x63204bc0ed0036))))))) (q (q (q (q (q (q (w 0x173c0e980df04fe 0x25c076801b02fe 0x25e3b280088037 0x25a099c36508c1) (w 0x92a04bc60d0596 0x6a0dfc1810f92 0x6e07680b7012e 0x87e1d485ab0de9)) (q (w 0x8fe1fa87810dc1 0x8fc0da840f0011 0x92411082cb0bba 0x9241088558847f) (w 0x15ac3e3853484ff 0xc1e12f832a855b 0xeac02282cd0f09 0x17040318307065e))) (q (q (w 0xaa423f8351055a 0x11bc0148223047e 0x17b42e2423f8492 0x173411f83690c1a) (w 0x144428a85f1095e 0xb2c13f81670a26 0x37c076801b016e 0x6c02d82490442)) (q (w 0x1a2c21a40b781da 0xfbc39d423f874e 0x8fc1b9842501be 0x2dc0ea824b0b0a) (w 0x3b400d805b004e 0x6c05b81d50e4a 0x9c2e78066804f 0x6e076801b00b6)))) (q (q (q (w 0x9e1d58735041d 0x1142b982d90f09 0xda41d440678a5a 0x6c31b854a816f) (w 0x9fe072860481db 0x114a156c19b0011 0x82410381690462 0x14b410585910c16)) (q (w 0x16142c9858f0a7e 0x314064863d0f9a 0x5a6056801b0466 0x14b41c582dd09d9) (w 0x16142c9858f0b16 0xf743e68722840f 0x164c2c7858b0a5a 0x91c0a981790b0a))) (q (q (w 0x82600d854b015a 0x2012105c10b0f11 0x150c2d18829019e 0x37c105855902ce) (w 0x74c3e685850b1e 0x3b405681690412 0x18e2067c01b0a96 0x1f342d14169822e)) (q (w 0x163c296816705ba 0x5e40b485590b0a 0x826056824702da 0x59c19d84930bf9) (w 0x15642c2859301be 0x74c12287cd0d02 0x152c07680ad0412 0x11da067c0cf0036))))) (q (q (q (q (w 0x33406740018002 0x16441ee84c2819f 0x164c2c7858b0a7e 0x31406487cd0b0a) (w 0x10aa104c1f7015a 0x15ca105c20d022e 0x20a40c6838d09c6 0x59c2cf84bb0b1e)) (q (w 0x161442882318ab2 0x152c05682090416 0x33406780ed0036 0x37c09881b6819f) (w 0x37c098814c81db 0x18240bd81d30c6a 0x6c067869f0a96 0x152c31b8696836f))) (q (q (w 0x18d2104c1b70036 0x1914298420b87ee 0xb2e0b3855b0aa6 0xf4426787ef0b09) (w 0x106c00d854b029a 0x2b400d854b0192 0x89c0d4820b0596 0x7dc31a83db0272)) (q (w 0x1f3400d854b0486 0x6dc12082090cda 0x33e06680c5019e 0x5cc34b819f0491) (w 0x934106873c8353 0x152c0d484590496 0x81a0d4c01b019e 0x1614414853f0166)))) (q (q (q (w 0x161442482308167 0x2ce0bc81530166 0x164c2c588290d61 0x167c2c785050b0a) (w 0x4bc09c81f707aa 0x1164125822710b2 0x86c12440b38166 0x5b40b980b3033e)) (q (w 0x152c0d480b30a8a 0x152a059c0cf0036 0x25c0c641798036 0x86c06781a90166) (w 0x5b40b9819f0492 0x25e067801b0a96 0x6c2a586930e79 0x25c126824b08b2))) (q (q (w 0x116406f4097819e 0x2ce2e7854b02f6 0x152c09c812f1041 0x25c05981810496) (w 0x78a00dc01b019e 0x1b0204bc14d020e 0x75433540cf83a6 0x3b43c8418d81b6)) (q (w 0x8443dc87f303aa 0x51c05081ca81db 0x5cc3da87a30fee 0x844076824502da) (w 0x9fa076c1790036 0x51e1f7816902e6 0x3b412581b90f69 0x6c0bc81470422)))))) (q (q (q (q (q (w 0x5ec3af87f481db 0x8440bc80ed0d3e 0x3ac2f740ed8036 0x197c33386610156) (w 0x161408985a30a46 0x3243e68859028f 0x19cc0bc80ad019a 0x9320b4c0ed0036)) (q (w 0x5a40b6c05b07c2 0x5a60bc801b0faa 0x1f0c3b486410de9 0x19cc0898847051e) (w 0x21643e6801b02d2 0x3b405680cd0192 0x1f540b680cd0b0a 0x51a089c1790036))) (q (q (w 0x32442c87cd018a 0x3b40bc80ad019a 0x7540e9801b0616 0x17d406f40ed8226) (w 0x44c0e981d501da 0x15f2076c1790036 0x31429f411386ae 0x17d43e880de828f)) (q (w 0x5ec3af87ea82d3 0x6c076817902db 0xdec111823e8037 0x5ce110880681db) (w 0x205a0bcc10b01bd 0x163c2c9858b07ba 0x14b43e68384833f 0x6de05680a68353)))) (q (q (q (w 0x7d205ec0bd0a41 0x85c0f64207838e 0x19640a8818f0386 0x7b604481150c66) (w 0x18fa052c0c30149 0x5341eb82c7026a 0x20ba104c1190526 0xe2210bc1f30432)) (q (w 0x444417421b86ae 0xab40f84111842e 0x89e1808814842f 0x202a118c0ad0151) (w 0x66c0fa423f8232 0x11542ae4241822e 0x25a121c5630abe 0xa143ba409788be))) (q (q (w 0xf741d685e90796 0x2040cf858b006e 0x139434e81f70a7e 0x167c288882b0b3a) (w 0x163c0ae822d0b26 0xc441ef8702806f 0x46c2c583ad0796 0x7cc0d28191020e)) (q (w 0x19740fb844903e2 0x144441584870d3a 0x444077822d0b3e 0x163c2a58037084e) (w 0x20ac0fb8216806f 0x163c2a5822d006e 0x20640f8592806f 0xc4c1de83bb06a5))))) (q (q (q (q (w 0xb741c284010b42 0x67e2cf84e50976 0x15f40cf87050a59 0x14fc41581f903f6) (w 0x8b40ae855908a2 0x152c00d85670b1e 0xf3c1d8876a834b 0x15cc2c5847b0b2a)) (q (w 0xd341428291052a 0x1a7429f81a506e2 0x145c2888451093e 0x163c2a5815d045a) (w 0x2042ac801b0ace 0xdc2ac858f0a96 0x14b2040c01b0ace 0x7e40fd819f014a))) (q (q (w 0x1564228853f1056 0x159c2a5815d045a 0x11ec1f240a58036 0x1b2c2b9828f0b16) (w 0x15f41b88057050a 0x127c29f8593014a 0x8b428b8451103e 0x6c2b3854b02ba)) (q (w 0xdc04080090ab2 0xde00d85670b1e 0x181c03187cd0435 0x1fb42b94057872a) (w 0x181c2eb81ec8103 0xdc00d80570a7e 0xa443e6808080af 0xe5430386c500c6)))) (q (q (q (w 0x54c3194081800e 0x7cc0fb80810a1a 0x6c2b380570afa 0xde01b81150b1e) (w 0xde01b87150011 0xb6c18781a102c5 0x8dc2a1882d08fa 0x114403a881d102a)) (q (w 0x167c24381fd06ae 0x15e0b38517096a 0x12ec1ca87050351 0x15c29f81670b3e) (w 0xdc2c785590afa 0x704040c01b0ace 0xd3414286ca814b 0x2942b9838d06a2))) (q (q (w 0x145c25d849f0102 0x15640b3858f0b3e 0x22401bc4d7006e 0x15c03d853e8103) (w 0x20404585590afa 0x163c00d8567006e 0x29601b86010103 0x156402b80790a7d)) (q (w 0x6c2b3858f0afa 0x29401b80810012 0xdc0408009010e 0x2062eb8008806f) (w 0x30429f852d0e66 0x159c01b80ad0172 0xbc3b140378036 0x16f42dc40a58156)))))))) (q (q (q (q (q (q (q (w 0xb8401d40c1845a 0x58e01782c68077 0x220cfc3011045 0x11e412b41a18482) (w 0x6a60bb8798834b 0x20dc33e812f0c91 0x95417081a48383 0x5dc072814a834b)) (q (w 0x85e3a2821683db 0x29600380a50d89 0x131210dc42f0dcd 0xd8c299424184a6) (w 0x14ac29242458ad2 0x18c3e6872e84ff 0x144c2f883950156 0x6c2b3822d0afa))) (q (q (w 0x59c28b42cb8a96 0x12ac2c981110ab2 0x6a41c4872f06aa 0xb2c05580630f9a) (w 0x6dc01b83950012 0x73433141118afa 0xb2e0e0847a8353 0x56c3b881430b26)) (q (w 0xb6e2ac854b045a 0x60a088c6770221 0x18c362832b0522 0x145c25580ab0f9a) (w 0x6c2b3822d0012 0xa443b942dd8a96 0x11442c980450a7e 0x14b40ad877105b6)))) (q (q (q (w 0xb6e2ac854b045a 0xa9413183030899 0x11441bc832b0652 0x2ac29f87cd00c6) (w 0x12ac23a82db0bae 0x204428b843f090e 0xdc1ca82dd0ab2 0x2400f8111036e)) (q (w 0x152c00d8567045a 0x97418182fc854b 0xa84195832904c6 0x145c2d185430956) (w 0x7c052855902ce 0xe5405587cd00c6 0x4440db8009054a 0x32c36a401f8cee))) (q (q (w 0x2a2088c643014b 0x98e049825d818e 0x63a150c3930ae5 0x129c24342a581f6) (w 0x14fc0fe8713075a 0x164c1b484390a5a 0x156408483150c86 0xb6e356858b0a96)) (q (w 0x8940d581af0395 0x90424884ff0272 0xe9400983390642 0x1b0c173804b0592) (w 0x44442a82db0d46 0xb7c05480c7015a 0x1704055808d00e6 0x4e6150864300d6))))) (q (q (q (q (w 0x63c06d822502bd 0x199c14786c309c6 0x4e4075814f0f2e 0x170405580c7011a) (w 0x1ac08882a10152 0x199a088c0030c86 0x3ec0bc413981d6 0x1cda0afc14f02a2)) (q (w 0x66c25e41118222 0x1c04886c482f3 0xd341b283088357 0x1cb2120c643069e) (w 0xa4412042db810e 0x44421e80090116 0x1c62088c7370542 0xb1c14784c50502))) (q (q (w 0xa0608b818a8483 0xa862f382950691 0xb7605880bb0a35 0x101c07f812d0501) (w 0x29a096c40b07aa 0x2c429842818cf2 0xb86088859e85bf 0x163a17ec5010721)) (q (w 0x59c38543038882 0xc2e08886da8613 0x1172187c1110a01 0xa2408880750406) (w 0x2fc05d85268407 0x15b417e85808627 0x4442d042fd8222 0x15ac16a857a864b)))) (q (q (q (w 0x186c35785648653 0xcee1288726866f 0x2f618980bd0ac1 0x14b20ecc1d908f5) (w 0x18642c9431385b2 0xc0e18185928697 0x22073c17701cd 0x4442894353822a)) (q (w 0xbc406583aa86ab 0xd8e08884ea85e3 0xdb61f3837d0d7d 0xe7a193c111064d) (w 0x4441cd43718222 0xd0e08883428707 0xcfa1a0c1110681 0x444195433f8222))) (q (q (w 0xcb6088832c8657 0xaf21a2c1110689 0x44415d42bd8222 0xb0608882c08577) (w 0x150a1c4c1110d99 0x444245438b8222 0xe160888384871b 0x14421c9c111087d)) (q (w 0x44428b43998222 0xe7e08885148737 0x7921d0c1110d29 0x4441ce41e58222) (w 0xec6088842c873b 0x168a1ddc11109b5 0x4443a043bd8222 0xf7608885a687af)))))) (q (q (q (q (q (w 0x174a1efc111083d 0x44422e43e18222 0x6ce08881b287c7 0xf921f8c1110a19) (w 0x4443b543e58222 0xfde088850887eb 0x11421fcc1111089 0x44441543fd8222)) (q (w 0xc1e08883068803 0x6a13cc11104f1 0x444060401b8222 0x90e08882428183) (w 0x210a01bc111006d 0x44402b441f8222 0x7e088801e80af 0x152a088c4af0685))) (q (q (w 0x108e0208421829a 0x125a1f1c07507c5 0xf82199c333066a 0x139a19ac2890212) (w 0xfcc3ad40838106 0x1096246839287c3 0x792200c22d0801 0x15d40a841e58212)) (q (w 0x10ae0e4806b0cc2 0x193a216c0eb0b65 0xc202ac08f00aa 0x522018c2c70076) (w 0x3ac3ef403b8ec2 0xd8e18083628867 0x10d221cc3010689 0xeb424e443d835e)))) (q (q (q (w 0x1aac37285de887f 0xd2c19b862105ce 0x254036832c8883 0x123423385f1046a) (w 0x1d41eb84b70962 0x159c21d853f03fa 0x171c056837b06a2 0x143c0a982590afa)) (q (w 0x177c1b482c904ee 0x1884173834b0d56 0xda42be8301066e 0xcdc310834b0d56) (w 0x156430181f280db 0xb24132842f00da 0xd2c35585df0882 0x1b619b862105ce))) (q (q (w 0xf9c03681630fb1 0x1aac1b485df0882 0xd2c310833705ce 0x48c001857480db) (w 0x54c0a686ac812b 0x9ee13d806c829b 0x18841ebc2e70591 0x152c00986668883)) (q (w 0x19c42ac86130012 0xf6c18c858b05b6 0xc8421a81f70922 0x152a224c0730696) (w 0x1124220445182a2 0x17dc12b83190eba 0xa141a5827b00da 0xcdc14782910516))))) (q (q (q (q (w 0xcdc36186208517 0x1132145c28b0883 0x13e401e803f00ca 0x17c438e81430e5e) (w 0x137c26c831708ea 0xc0420883cf0776 0x694173848e807b 0xcda01fc621066e)) (q (w 0x1b41a5828d0dde 0x9ec1a5803f0882 0x14fa01fc4410516 0x6aa032c075018e) (w 0x15ca036c121005e 0xf6c36941ab807e 0x162c0d5832f0dc2 0xc6437785e70afa))) (q (q (w 0xd2c01f831f04aa 0x9ee1b487008357 0x12bc3708351067d 0x1b4c18084a507b6) (w 0x9ec2be82890df6 0x15cc310832f0696 0x1bf213dc58b007e 0x1bbc13d428b86ee)) (q (w 0x18840d5834b0516 0x1b2419341ab866e 0x32c178841284f7 0xc5e1ad845a85e3) (w 0x104a1ddc37b0ba9 0x1d5c31a44138ba2 0x1b743a3822501b2 0xe9415385e707ce)))) (q (q (q (w 0xda41a486710f76 0xd2c310857d0776 0xc04112c1ab007e 0xe8217dc33705f6) (w 0xee421f43a18512 0xeb41e483db080e 0xcfc259868f066e 0x1c1c2c582fb0512)) (q (w 0xfc1a885df0746 0xd2c0d583370826 0x1da1d1c57d0c42 0x96c0108065062e) (w 0xd1419f804f04c2 0x12d420b82bb057a 0x136426e864b093e 0xf6c14483ad0792))) (q (q (w 0x10c4166830d0b16 0xe8c1d287bb0d06 0xcdc310841305f6 0x862be834b0356) (w 0xe942e682cd0971 0xe84208835109ea 0xfc367858b075a 0x188414582fb0356)) (q (w 0x10642be834b066e 0x134407840218042 0xa1c27a824f099a 0x9ec279841104e2) (w 0x13e1d6825f0992 0x384083813f08a1 0x1a3c3c283b70796 0x19612f85cd099a))))))) (q (q (q (q (q (q (w 0x1bc27d87210469 0x68c2b3852d0e3a 0x13d41968327082e 0x13c03284890952) (w 0x109c21d825f075a 0x2b417882fb07f6 0xd2c0d583370826 0x7dc2c583db0c42)) (q (w 0xc7427f86830862 0xe943dd82cd061a 0x8419e8369044a 0x18841a581ab066e) (w 0x13e036811e8043 0x8601f80210ae5 0xd0201fc2e10de5 0xc0419640658602))) (q (q (w 0x95c2fb82da80db 0x1de212823680df 0x24227806f0535 0xf4c15386c6827f) (w 0x8960b583fe8357 0x88438f873b0495 0x93e255832c846b 0x33a12dc15d007d)) (q (w 0x841f8427181a2 0xa2e347839e84f7 0xd0a153c7cd0709 0x18bc12142bb86ae) (w 0xb6e04687da8487 0xd0a17dc6410ecd 0x1d415d430d895a 0x1d40fe83f68577)))) (q (q (q (w 0x2d40fe827a862f 0x5ac18540b58466 0x1294088857c84f7 0xadc181832b06d2) (w 0xcbc35985710572 0xeac031807306a2 0x3342e088090752 0xc0a088c021059a)) (q (w 0xc0a15bc3a906f6 0x16d42c442b986d2 0x155c08e807507aa 0x7dc108842f02a6) (w 0x37c0ea8249049a 0xea411a854900b6 0x15ec1d5805b0d16 0x14f4181805b02d2))) (q (q (w 0xb341d482b70572 0x3342c181110042 0x7d2088c0210b06 0x6bc0eb4235838a) (w 0x6ee0dd81ca856f 0x14ea15cc6b50c51 0xf3a18ec58d06ba 0x5740a0428b8516)) (q (w 0xa4c08c83d8864f 0xed407f85c28527 0xcae063847e81ff 0x37a19bc5970565) (w 0x65c0f6814b02e2 0xd061c78576832f 0xa6a036c25f00d9 0x15e21a5c36906ee))))) (q (q (q (q (w 0x8b42b34035806a 0xd06318834086ef 0xdee01083770735 0xd620a83010069) (w 0xc92183c3070ad5 0x10ec00d438586ae 0xe86009864c871f 0xe8e2a5838f06ed)) (q (w 0x180a19cc3390d55 0xede05585b301d6 0x1e0c13482530f0d 0xf560da86608777) (w 0x2ac00480870a8d 0x3ec20d44158cc2 0x199c08581eb031e 0x2ac0758151029e))) (q (q (w 0x1b0a0c7c4150cc2 0x95419c4415898a 0x1f64361829b0096 0x2ac1db808d031e) (w 0x2ac0ca81670ab2 0x454103418f8856 0xe3c0c743398112 0xce4330418f8746)) (q (w 0xce60b385590746 0x2ac054868510b1 0x10ec00d818f0672 0x1e94021867a831f) (w 0x3ac3ef85588673 0xdc3ce438f82ce 0x15f2212c43b02ce 0x18f41c184bb061a)))) (q (q (q (w 0x6c40d783b70f56 0xb6c3e681d70126 0xe3c039843b0836 0x2ac05480ad050a) (w 0xa3c04941af800a 0x1f3430a4093812a 0x2340f581af0aee 0x140a880730126)) (q (w 0x2ac142838f084a 0x5f416382c904b2 0x16ec0ba816f0086 0x2a419c80c30192) (w 0x53a049c42b0156 0x63c2158093071e 0xdf2049c5730746 0x2562cd82c7090a))) (q (q (w 0xa402d817301bd 0x34e30f830301a6 0xb8c0b7c77f0751 0x103c3c541738bba) (w 0xc7c35281b50152 0x1774237868b02e6 0xc0c30f80db019a 0x9a0b9c01b0ae6)) (q (w 0x187c1b982e3019a 0x3342f1418f8606 0x63e30f8303031e 0x63c06f80cd00b5) (w 0x6c2b9861f0606 0x33430e417382e6 0x1ecc06780de831f 0x90415986bb0302)))))) (q (q (q (q (q (w 0x63c2e383a9058e 0x5cc00d861d05ce 0x63e30e801a819f 0x33c0c685cf01a2) (w 0x189411740cf82e6 0x19da062c223018a 0x1a8c068c0090c1e 0xf42be865f01fa)) (q (w 0x1f341e784d90c96 0x109c04a8285075a 0x62429681530b16 0xf639280df048e) (w 0x9b40ab81930dd9 0x117c265814103be 0x1f0426f84d908ea 0x38407c840907b6))) (q (q (w 0x2561d680ef07f6 0x64002800d0d41 0x36c206810505ca 0x12d4113400d830a) (w 0x11c403784810afa 0x662ac8191033a 0xa142be835707c5 0x1ac09f844f0cbe)) (q (w 0xf040d280190396 0x1d642968095001a 0x61406d858b0ab2 0xb2c01e869f03ee) (w 0x3140e0854b0a7e 0x1ac350400d8ff2 0x6606d800501d2 0x15dc034865f0011)))) (q (q (q (w 0x78c03980750156 0xa141e784df08be 0x7dc3188019089e 0x16040b985530d3e) (w 0xf60ca80aa8033 0xa441e786d104e5 0x28401887cd050a 0x664004803d00c6)) (q (w 0x3f42fc4031897e 0xf610e86a300d6 0xf42c086310061 0x6406f87e90312) (w 0x1fe408f800d0a72 0x11ec02f8093018a 0x118c0b980cf0382 0x1772006c173019e))) (q (q (w 0x33400cc2e702de 0x15cc0b980cf001a 0x5ec2018572801b 0x6a006c173001a) (w 0xd1c1c040318c3e 0xf9c1e9809b0646 0x49404f87090f7a 0x37c01581d30c12)) (q (w 0x1a7c3d1869b03e2 0x15cc0c7821108c6 0x5fc0668173001a 0x157a006c173001a) (w 0x2aa015c563033e 0x1be046803d80d6 0x2561d38321043d 0x1bf204fc0d30041))))) (q (q (q (w 0x111418440a186de 0x33e086874c818b 0xa8202fc05f0041 0xd7410140d38c4e) (w 0x156003805481fb 0x13f2082c00702f1 0x8b4193410d82ce 0x4960b383fc823f)) (q (w 0x2d209fc1670669 0x8ac01040b582ce 0x15e05c80568283 0x55e11980210471) (w 0x15a0b7c447083d 0xaec0a340578896 0x14b20a3c49b095e 0x5ce14482790192))) (q (q (w 0x51c0b980c90089 0x63a0a3c289056a 0x209424d416d82da 0xeb417a82bf07b6) (w 0x51c2be82b50142 0x5b42a581c10b16 0x63c02f85850ab2 0x51e296800d0036)) (q (w 0x50c239849f057d 0x114296814702a6 0x10ec2c2800d056a 0x6c2ac81d90a96) (w 0x3240c7816d0382 0x1160c7801b00be 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2140056527769685803014),(6,1581134),(7,96768768532615),(12,1139543211977072800),(13,1581184),(15,84671388975201),(16,1572993),(19,123709018464416),(20,106114214789265),(21,13651644576717525745714),(24,16107962561),(25,703177749821736581388625387526),(26,1666460519618215986),(27,131950388969569),(29,623979815212848661163731632284),(30,1261703),(31,4722659250934043246624),(34,132506185113786),(37,128657693171867),(39,1053962721006289067),(40,8117522243524672831628),(42,8634062628076712550547),(43,4169401059854355226653),(44,986399381686542483),(45,139101174407328),(46,1085473625686212768),(47,139104395460737),(48,38689574240771459292577806),(50,190221686366234),(51,1504315534904008751),(54,188022595903510),(55,14698373255),(56,7160007530547748276417744959963165),(59,4722659250934311747616),(64,86321461862534),(65,986391134141218973),(73,639039),(74,1103505618529640608),(75,15975673097578183352346),(78,981886983818403975),(79,16107315329),(80,139104395944141),(81,87971467542675),(82,15100682375),(89,1085473624612405294),(90,292766414593564689),(91,1139534415481405600),(94,123158188392481),(96,4722659247634904252433),(98,11806479192865622130720),(103,132502896615563),(104,9262121050),(105,990912328639283339),(107,222104838832168),(115,132502896582791),(118,9335065917328144466077),(120,13283268083316704215110),(123,101716571013289),(126,37782879876059936313393181),(127,1139543212648169641),(130,9335106446425853214867),(134,96718788228419618752167965),(135,139103992930477),(136,1080934836585889873),(137,119853277749277),(142,837765199746654368),(143,11142342363015744405542),(146,436884901942657053),(148,386576056749472643801173466243810168381466),(150,72846488553444473212199056),(153,1085491220087267537),(156,1053944579131261063),(158,3288653839),(159,264946674421302480245042307086),(160,842267699593871489),(166,1080957378721488945),(171,11806208975238779502624),(175,842274847224881318),(177,114363102224523),(179,516155),(180,1139516820677845152),(182,132506185113775),(183,4169401058206027333664),(186,11745435793),(193,1687623),(199,16913268929),(202,13892804747),(203,8892172915076358291622),(207,203416832532530),(208,8670811983991410868358),(211,1058448728716075162),(212,97866601668647),(213,1062978719307145422),(214,134702658117778),(217,4612194984014522073136),(218,15772278923),(219,1261601),(220,106115422920864),(221,6936818042713054429334),(223,1085473624679579808),(224,1139543212647989422),(238,916185040805901156987932467227),(240,1414163272303001626),(242,4722848400468722704410),(246,132502896591017),(259,102815746965655),(260,9298240006266692165771),(261,9298244509314483323048),(263,123709018407072),(267,846779546028163206),(269,9335137990317962666160),(274,111225898279994890608189457),(280,1228833),(282,102815747072154),(287,129207314538635),(289,104580717454789901032095770),(290,9298023790046486437952),(295,235850747658262),(301,38689795484596856347287584),(302,15100780694),(305,68010120971493781351317642),(307,7600959369563341914247),(312,123708011618461),(317,4612194960923368357905),(319,8043708236831950323793),(320,15771893899),(325,4722848421910810181674),(329,129206509232267),(335,13429788193594314154028),(338,8855301948225745158288),(339,12987516696336972120081),(340,8855450578559863881872),(342,102816350814342),(343,9335151511563212128465),(347,105565801357480),(348,9335133493863080468652),(350,1504246261309063182),(352,1504245711217672206),(354,1085481323207401670),(366,85771571175457),(367,837755296960430113),(368,27717009470),(372,123708951314577),(373,67707557569739948162424879),(376,139103322177681),(380,594282251514012639668725186704),(381,5132053817006858182955208059093136),(382,4746638506656493238599231621021722),(385,16913399937),(387,12618554844391838253078),(389,562985691509030944),(391,23287824446),(392,13726043990878331502642),(393,79172421165135),(394,37781330205425513064038426),(395,4722776346173823598621),(397,8634062628074497917066),(398,9298212941231439978587),(402,4722803382616404246560),(404,8855419053355559501905),(405,123709823721629),(406,188021991850006),(409,224306882355276),(411,132505983983792),(413,1008927827197239452),(415,1558296054712647754),(416,70730425570638329830326294),(417,1558296054712582170),(418,1558295504352788506),(421,9335106467319728660618),(425,842269349062525062),(426,28186771518),(431,1837537373954220104),(433,576511335945715738),(438,1139543212648104124),(440,12987084341976047943712),(442,123709890822301),(443,12885418031),(444,11806492703664504217632),(445,28724166703),(447,37480832969660159670714408),(449,12987084341976316444704),(450,38689205305889983960449053),(451,623994625882480176606484177052),(452,4611978786491248934941),(453,4722803382616941117472),(454,240188176162134634838995894304),(456,12765628834750780792858),(457,28992077886),(460,27918336062),(461,28723642430),(462,940939013525417482114432458781),(463,28455206974),(464,8634058125025498710151),(465,1425471),(471,129204361674891),(472,38690238400125353480118301),(474,1139543212648169648),(475,129205167054998),(477,623989789920902258463635366022),(478,4722803380417380991008),(479,132506252443793),(490,15772278935),(491,132506252337350),(494,576519580873637926),(495,4722659249284238802973),(496,1139543210836074669),(497,27808651491857247890653213),(498,576519581142073386),(501,132506923262125),(502,139103993192653),(503,139103993077933),(504,4722659250934311682080),(506,4722645732437975711782),(507,576493741612023834),(508,1585337444088905760),(512,508942496047685664),(521,1139543211977146528),(522,76171219020331187833528520),(525,101167016566919),(528,11812552750),(529,792726998207307791),(534,129205167054983),(537,102816082616470),(540,190221619118106),(542,1139544860908789941),(545,1139516820140916896),(551,13893189766),(552,11409866798),(555,224853617901608),(556,106115020226720),(557,3099395317538511470598),(559,3547451),(560,132506252378321),(562,3514653),(563,3547421),(564,222656742391880),(565,1085497264380960935),(566,13355924648408021327914),(567,15101173920),(570,3547439),(572,1139543210836205768),(575,123709823721632),(577,1261591),(582,3547457),(586,114363101438023),(591,3514703),(597,3514711),(598,3383643),(599,3416411),(602,3514715),(614,3481959),(615,132505044336774),(618,15100756113),(625,1135039063265075407),(628,3481969),(632,101166211055667),(641,38689574245281106435366974),(643,11745443975),(652,1053948428227616942),(654,1080969473349263407),(663,9298212957725321977899),(675,1053962173464789126),(682,8265123242997524987979),(716,13893189713),(726,76171219020309195453202601),(727,990912329109102794),(729,129205167055014),(730,32340979549718945017839630),(733,15100723345),(735,2596309380213084992755351517659162),(737,1139543212648366288),(740,96718788228420168709439520),(741,3514721),(742,3481935),(743,132504104542368),(747,10537279627),(748,10537361542),(752,1135039612953682121),(755,8634067138824709456076),(757,7084252354570109820987),(758,120406926311558),(759,14698111110),(760,3449175),(761,9335043409777314562228),(762,1139516820342284448),(765,1085496716839960753),(769,12550627462),(771,12550586507),(774,14698152083),(775,85221413273690),(776,12987084341976316379168),(785,1310867),(786,1139543209829310624),(789,1134992872366907451),(790,102816082608267),(792,128657893646432),(798,1135030266030686301),(804,139104395690157),(805,3449203),(806,1053962173465280650),(808,7084382987553988771984),(810,102816753819802),(811,8633918497494601515146),(812,11745444009),(813,15772262570),(814,3416435),(815,14698537099),(816,1237130),(820,11812519982),(823,102266259202091),(827,1261715),(829,114363102093451),(830,139104396075178),(831,932356185352691847),(835,7674777829819724480538),(837,16443449524),(839,3481963),(840,123709823778973),(841,12685009069),(843,106115557187752),(844,1053944579131490459),(846,3416427),(847,132504104698025),(848,6863017556718577172626),(849,132505044328583),(852,123708011397270),(853,1085491220020134095),(854,1080959577744744497),(859,14697971846),(860,1310743),(862,8855301946026721869968),(863,132506990543048),(865,132506252337354),(871,9335137998014477091020),(874,1310855),(876,1085496717913841871),(878,1139543212648267957),(879,129758144471245),(881,1085473625686147217),(887,1139543212648243404),(888,1085497267132694729),(891,1085491220020101280),(892,623994626214553090732064317600),(894,139104395952333),(902,102816485294234),(903,1139539913106481325),(904,139104597278893),(906,1532051),(909,1058456975590146186),(916,13624410251),(919,188022595977238),(920,132502896558225),(921,10738704531),(924,9335137992516986142927),(927,864776896872185889),(932,1139543211641364653),(933,132502896590993),(934,132502896615594),(935,15100780698),(936,15101026461),(937,120411087610010),(938,8670951612624504479882),(943,139104395583661),(955,14832787602),(961,14564253830),(962,183623811194894),(963,623989789920938291659305222299),(964,120409141239978),(966,102816149790893),(967,139103993028781),(968,139104060145844),(970,102816753819818),(971,837765749569536138),(973,1135026963334570077),(977,102816351092904),(978,96768768565387),(979,113259362132049),(981,9335151511563211866284),(982,1139513522210095274),(983,11208491143),(984,1058448728514551943),(985,9298172442926029996188),(993,129207314809039),(997,108863396315271),(998,1835097),(1000,106114617516192),(1001,1080981022584717456),(1003,129204428857483),(1004,1053962173465305226),(1006,102814404657286),(1007,12550586502),(1008,1013430323420307610),(1011,98967926169768),(1016,7600761199081552486428),(1019,1139513522210095258),(1021,1368218),(1024,15828315341412536877078),(1030,1914089222441812010),(1031,11812593799),(1033,96720596293068917616107552),(1048,128105185681579),(1053,128655343083563),(1066,1058466322848366766),(1067,87971467509894),(1068,1523775),(1073,10738704518),(1074,1310877)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521109,get4 s2521109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xcea064c2110c91 0xdb41e9809b068e 0x14643fb86dd07ce 0x1a7c06480df0f46) (w 0x17c0b680450422 0xc6018801b031e 0xc0c01880cd0df1 0x17418140458036)) (q (w 0x95c099804480bb 0xda4181836706ca 0x1aa2022c0310036 0xa541a3800900d6) (w 0x5ec08e860d07b2 0x17419b86970302 0xd9423083ab0b9e 0x6c1b48303008a))) (q (q (w 0x11601880cd0062 0x183a02fc0cd0061 0xcf43a980d30daa 0x1bdc1d3831904aa) (w 0x11400d830300be 0xc4c08840c98062 0xc6437785e681a7 0x44605b86f705da)) (q (w 0x44404f87d30be5 0x2dc1d3805b08fe 0x32400d800d056a 0xc406680450062) (w 0xd6c1ac8468808b 0x116409b80de8193 0xbcc0c486e30092 0x17c018809f0052)))) (q (q (q (w 0x2cc020852c8053 0x12602f8029001a 0x104097874d0a95 0x124312852d00ba) (w 0xa402f800d0b9e 0x16c0b4854a8093 0x12429683030082 0x6c02f800d0052)) (q (w 0x14bc14483e28053 0x3f2020c5410b1a 0x10429f858b0cde 0x173c0df40418276) (w 0x1d429f404980be 0xc7402040cd8afa 0xad40d540418ab2 0xc43d9820f080a))) (q (q (w 0x156406685b50082 0xa406f845902a6 0x173c0a0805d03ee 0x2cc00d80450afa) (w 0x110c006805f0092 0x10602f80490b9e 0xc4020827101bd 0x106024805f0b9e)) (q (w 0x1e44024c3030035 0x104106824b026a 0x12202ec05f0372 0x37c0ea82490422) (w 0x10402f81b900ba 0x16c07680308093 0x17c020801b0606 0x514071803280bb))))) (q (q (q (q (w 0x12841a8847508ce 0xad4154878508fe 0x14fc03a852d0876 0x9240fb80ef00ba) (w 0xe5404f80d30ab2 0x75412681530062 0x1f442a5800d0052 0x1142be804900be)) (q (w 0x162a019c01b0082 0x152c0a9813f07de 0x37c11085f50496 0x34c02d85590066) (w 0x6c04f857d0606 0x17c01480410092 0x340188395008a 0x6e32e8034801b))) (q (q (w 0x6ac2058831080d 0xa6367865b07d2 0x18ac29882050ab5 0xce06186d48063) (w 0xd61a68777069d 0xb24020c2770d7d 0x58a022c5c307ce 0xb0c2fd404985ce)) (q (w 0x17635683f080b7 0xe0c1b882d106bd 0x27e137812880bf 0x90a059c2890579) (w 0xfda069c021061e 0xb6411240e38212 0x10dc098878881db 0x67c2c440ef8432)))) (q (q (q (w 0x5741ff40fd8af6 0xe7c32584e901fa 0x152c2b3837706aa 0xf6c00680210f1a) (w 0x4c40f78191026a 0x86421b83f30e1e 0x1c4434583a5059a 0xffa077c0ef01ba)) (q (w 0x3f4174814d0b32 0xe7c32584e90056 0x24c006802106aa 0x7bc0c8804b056a) (w 0xf6c098821903e6 0x3743c880ef06d2 0x1e4208ec78f0432 0x14b206ec21901ba))) (q (q (w 0x192c274802b01da 0xae0108355073e 0xac076c3770a95 0x2a40658573001a) (w 0x15241bb83628057 0x7140a5802b0af6 0xd440068021038e 0x7cc03981ef0322)) (q (w 0x3741ed81350262 0x1e3c07783690432 0xae10c8649023a 0x10f206ec10707e9) (w 0xd5c13f40ef8362 0x4a61c583bd0fe2 0x4be14e82a30791 0x1a42098c0b10a71)))))) (q (q (q (q (q (w 0x19ec055413786ea 0xed407f818a827f 0xf9c36f86ce81ff 0x94130845a8283) (w 0x9ac18282ff08da 0xeb41c882c1025e 0x173414480b30a06 0xe6c25a839f0d1e)) (q (w 0x2ce235814e804b 0x1b52097c00d0acd 0xf443ca4143815a 0xa6c1f5812d01be) (w 0x94413282e5058a 0x1bc00683c70006 0x40608083c50202 0xf0c132827d0591))) (q (q (w 0x60268000825b 0xeb42c5404d8346 0x1ac00a82590766 0x3e4081839f099a) (w 0x8404987d9078e 0xc1dc82b5001a 0x40c00a414580de 0x1ac35183c701f2)) (q (w 0xe2429b40f9825a 0x56c081c4390afe 0xa141cd84b50a5a 0x1f40f5867d07b2) (w 0x1b5401e80ad00e6 0x1bc097800d0042 0xad4049842d0a96 0x4c00881478396)))) (q (q (q (w 0x404096814501f2 0x14740a1803e81f3 0x4bc00680210126 0xa92080c1cd056a) (w 0x3ac0a8814f0216 0x40600681010a96 0xf200dc01b0731 0x193400881cb03d6)) (q (w 0xc0758151085a 0xb1a096c10100de 0x1eac025811d05f6 0x2b420081f7086a) (w 0x12e36a803d00fa 0xb341ff84290b25 0x10040818285058e 0xf403e80ad00e6))) (q (q (w 0x6c20c804b0daa 0x12d409786ad0a96 0x3f417084e50736 0x24c09683990cba) (w 0xad4037800d0042 0x38406e81ee8097 0x37600680210396 0x38600180110c99)) (q (w 0x64407083a10395 0x40403780030096 0x7dc0a183f08097 0x84356854b01ba) (w 0x37615a8093001a 0x10e2070c1e70079 0xf640f9828500e6 0x38401e81eb0afa))))) (q (q (q (q (w 0x34010839b096a 0x12c03782b50126 0x12c03580dc8097 0x12e0978101025a) (w 0x1f341cd83bd1001 0xb2416682e70286 0x8404980630022 0x12c15a806f001a)) (q (w 0x14fc03e803c81bb 0x1614192857d06ae 0x12c1738143059a 0xad400680210126) (w 0x3d40a340e180de 0xaac328818b0536 0xb1c2068407026a 0xc00680dd01c2))) (q (q (w 0x37602580f900de 0xfc0e687a30395 0x4bc049800d0042 0x54c0a8810b056a) (w 0x44075814f02ee 0x50c03780030c9a 0x4602580dd085a 0x15f41ab80330a7d)) (q (w 0x34010838b0022 0x161415a809300de 0x4405287cd0286 0x12e00181388023) (w 0x1cca052c0db0d79 0x7c1a040dd818e 0x6440e185b30f9a 0x1d4405581f500c6)))) (q (q (q (w 0x1f421d8003022a 0x216403e80aa81c3 0xcf442c80e10cc2 0x7d40e1803a81c3) (w 0x1ac08a8089042e 0xee07084270cc2 0x12b403240f58fba 0x2b40a9823d090e)) (q (w 0x72c0e680a9029e 0x1cc07585670876 0x3e40f5815081f3 0x3ac2b3820506ba) (w 0xec055803b01ea 0x8c20e800081eb 0x11b41968411082e 0x1a3c2f8864b0582))) (q (q (w 0xd1425984b10b9a 0x14ec1808289075a 0x1cc301800b076e 0x181c07a825f0156) (w 0x38404981670076 0x3407681670ab2 0xee03f87e08003 0x3860ac81d1007d)) (q (w 0x3b607f83e10c91 0x11e205cc0b90709 0x123440940f584a2 0xd0c1ed84b70816) (w 0x7fc1ae83b100ea 0x86006802081f3 0x3fe25780fd8732 0xc042be41018722))))))) (q (q (q (q (q (q (w 0xda40884103865a 0x782088c0190826 0xe4a08ec2010326 0x1a4c06f412d8042) (w 0x4d632c870d03e6 0x4d609a85070c05 0x842c580610af9 0x4e6010839a80c3)) (q (w 0xdc20a1c0210475 0x841c141458042 0x52e0108610828f 0x17220a6c021046d) (w 0x841c541638042 0x5b601082e082d3 0xe7a0b9c02106a9 0x841ce41798042))) (q (q (w 0x1c6010807082f7 0xef20bfc02106f1 0x841ee41818042 0x62601083de830b) (w 0xfc20c5c0210649 0x841f2418d8042 0x64e01083f6831f 0x3020ccc02107f1)) (q (w 0x8401b40c18042 0x7e010801e806f 0xfa0cec02106c5 0x84086403f8042) (w 0x68e010828a821b 0x172094c0210251 0x8418b405d8042 0x1de0108076834b)))) (q (q (q (w 0x17a0d7c02103c9 0x84070405f8042 0x38e01080e281c3 0x96a0d8c02105f9) (w 0x8401241b98042 0x6e010801a804b 0x2e20dfc0210b7d 0x8407c40b98042)) (q (w 0x3e608985848043 0x40206cc0d90b59 0x62a000c00106ba 0x131a080c55d05ae) (w 0xe340a38153012e 0x5e41d6880c812f 0x7162d783488227 0x14612b82b100a1))) (q (q (w 0x71e39785f102e5 0x14fa01dc0c70075 0x14fa058c5670162 0x4c207cc18b01f2) (w 0x1cfc2b040bf817e 0x93c09c40bf817e 0xc42f585688263 0x7461ae80648317)) (q (w 0xc60c580310a99 0x2206cc0d90415 0x3ac11f81a1011e 0x5740ac837e8317) (w 0x1e4055412b8256 0xd5c194415980d2 0x28a0d0c1690302 0x50436e40a38186))))) (q (q (q (q (w 0x5440f581ca8283 0x10cc05583a310b2 0x81a0e9c3a310b2 0x21641d1871506a6) (w 0x1ac30181d300d6 0x1320e9c85903a6 0x180c42c40238046 0xb040118410809b)) (q (w 0xa241d6846d033e 0xc04049825f02ce 0x12c42e6868f0c96 0x24c14484390966) (w 0x13400580730b16 0x216404680890eaa 0x162a005c093056a 0x129425783450512))) (q (q (w 0x1cc180800b00da 0x216404680890eaa 0x2342be8093056a 0x341bb854b10b2) (w 0x2162011c03d0017 0x57c00581d30caa 0x2e1d181d310b2 0x2c0de80230fbd)) (q (w 0x4e4005c85903a6 0x136005812c8047 0x602049c3310289 0x504014412d8016) (w 0x37c3d187ac8053 0x516005816c8273 0x55a0a1c00b0285 0x2c0a641578016)))) (q (q (q (w 0x57e0058388829b 0x5ca0b3c00b02d1 0x2c07e41698016 0x5b6005817881fb) (w 0x6ca0b9c00b0309 0x2c0c641798016 0x616005818e8303 0x6720b7c00b02dd)) (q (w 0x2c01f418d8016 0x63e00581a2807f 0x172094c00b0251 0x2c03b405d8016) (w 0x38600580e080ef 0x6e20cec00b0361 0x2c012419f8016 0x6e005801a804b))) (q (q (w 0x6fa05cc00b0171 0x2c03041a38016 0x3e600580f880c3 0x4c2080c00b0201) (w 0x2c0e341318016 0x44e00581128363 0x3fa04bc00b012d 0x2c06940ff8016)) (q (w 0x2e00581a081a7 0xc20a1c1cd0285 0x13c203dc08900f6 0x5360a681e1039a) (w 0x53c35080fb01bd 0x342dd80a481f7 0xc3cb80fb029e 0x68600280eb0b66)))))) (q (q (q (q (q (w 0x6ae17384050355 0x5614182750029 0x2aa0d9c3ab041e 0x94412980150f0e) (w 0x3ac0d0814f0356 0x6e600e8266802b 0x1e5c07d80db002a 0x140d087310006)) (q (w 0x1afa00ac0eb0b66 0x6f636186a307a2 0x6840a781ab002a 0x6f40a080eb02a2) (w 0x3ec0a781510356 0x140d080030f2e 0x1b7200ac0eb0b66 0x1bc435f414186d2))) (q (q (w 0x6ae1d281c507a2 0x5440d582ef0371 0x5436c873101b6 0x14001879701f6) (w 0x36e0d080eb0b66 0x1cc0c081930a99 0xc40d980ad0156 0x50406d813306d6)) (q (w 0x3407d81a1002a 0xc2d98797000a 0x53c0a98151020e 0x2200ac06b01d6) (w 0x18c03640db8f5e 0x4ce0fb81a280db 0xb7429080af0a65 0x5063a5854a815f)))) (q (q (q (w 0x152a0a4c1490a95 0x5c42a5414f82fa 0x42e085854a82a3 0xfa0b8c1b1060d) (w 0xd840a5403f82a6 0xccc02f417d859e 0x17e0be81cf08ae 0x2da059c0b30a95)) (q (w 0xda40888095055e 0x2de0ce8576812b 0x4462bb85550871 0x76c1e5829f031d) (w 0x115c27084fb0622 0x5a432581f903f6 0xf9c02085c282fb 0x12e025854a8083))) (q (q (w 0x10520c7c80f0a95 0xbda0cec2e70bc2 0x1a620d0c3a908fe 0x36e053862301b6) (w 0xd20d1c7cd02dd 0x1e003808b052a 0xd614782f9058d 0x15642c9817b0af9)) (q (w 0x396072854a8117 0x152a08cc1190a95 0x3ac2a54117822e 0x5de0bb854a81d7) (w 0x152a090c13b0241 0x1a642a54115822a 0x6ae1d7854a82f7 0x152a0d8c13b0e35))))) (q (q (q (q (w 0x1e5c2a541b38ebe 0x6f63e5854a8373 0x152a07bc0f70a95 0x3c2a541bf8836) (w 0x71633f854a801f 0x7020bac1750a95 0x4ec42a41c18276 0x74e0f6854a838f)) (q (w 0x152a0eac2090a95 0x4ec32b41d78fae 0x13e09d804e83b3 0x152a0edc7a50a95) (w 0x33c2a541a7834e 0x41609d8104819f 0x152a087c10f0a95 0x39c2a541df8526))) (q (q (w 0x786316854a81cf 0x1720cbc1970a95 0x4ec076405d8276 0x4ee3d8854a81db) (w 0x152a09ac1350a95 0x25c2a541e386a6 0x62e0c5854a812f 0x152a07dc0fb0a95)) (q (w 0x542a541e58e62 0x36e06d854a802b 0x1354029800f0011 0x54c0b5852d0b76) (w 0xf4c20281c4801f 0x14e14787c3099e 0x40612281010a41 0xb6016811907b1)))) (q (q (q (w 0xb9c00c80cb01d9 0x3b605d85288033 0x3ac0df80ef01f5 0x1e421a8009035a) (w 0x2ac05480990136 0x113c021818e8133 0x2a414780350f86 0x3fc21c403587aa)) (q (w 0xdc2278577050a 0x43c04c8035013a 0x2ac03981df07da 0x29407d403587aa) (w 0x24075818f0372 0x2a400680c300f2 0xdc2c240438156 0x2ac021809d0133))) (q (q (w 0xd427181d507aa 0xd40258098806b 0x12d40ee8438806b 0x1a740b4864b0046) (w 0x1ada021c30101fa 0xf54054409b8cbe 0x30e0ca80a6814b 0x15f206dc0ad01b6)) (q (w 0x12d422782850872 0x1cc00a809b0046 0xd601a83d50156 0x1142052c0ad0149) (w 0x3ee05580ef8392 0x113c2a38195005e 0xd4025809b01ff 0xdb4099812e806b)))))))) (q (q (q (q (q (q (q (w 0xb94083807302a6 0x19f405580b30ab2 0xd41ea83e7008a 0x15dc0218580808b) (w 0x65400f85530c62 0x12c2278547050a 0x2ce02580438136 0xa6c02480ef027d)) (q (w 0x2cc17386c301ea 0xd4022804b0136 0x1260298034808b 0x52c2be80710a7d) (w 0xb340104053812e 0x14c2c9857d0a7e 0xc431e812f0b0a 0x242278079050a))) (q (q (w 0xb40398035001a 0x1242ac83d50156 0xc043434021808a 0xc540de857f00b6) (w 0x54c08387cd003a 0x794073812f08a2 0x84075818f0d46 0x12403980350ab2)) (q (w 0x761ea80ab008a 0x1b0c164828d0775 0x12400e82e7002a 0x11401a83d50156) (w 0x12c0ce8042803b 0x7601a8045003a 0x36a010c2e7004d 0x14b200ec01d014a)))) (q (q (q (w 0xdc29f8033054e 0x163c2be858500ae 0x172c0e3812f0ab2 0x19da013c01d0046) (w 0x15f4004843900e6 0x71c0da844f050a 0xb600e8023096a 0x1403582630155)) (q (w 0x740e3802d0006 0x71c00e4003804e 0x9e3308230800b 0x1252001c0a50005) (w 0x17643a7402d859a 0x163c0ae81890a7e 0x742c2812f0ab2 0x6a408f4033806e))) (q (q (w 0x162c0d78191033e 0x4bc2ac858f1076 0xcc03580ab00e6 0xc00e804d08ea) (w 0xd639482e88067 0x2a403480ed0012 0xb7a021c581015a 0x175c29c40458bb2)) (q (w 0x1982024c0bd0012 0x12443182dd006a 0x1cc02280e303fa 0x2b405480a700d2) (w 0x7409780370086 0x1b540018033001a 0x1afa001c033015a 0xb1c14283cd07b6))))) (q (q (q (q (w 0x2e404f81468067 0x494086835700ea 0x8c2e5846503fa 0x176429f8145090e) (w 0x161401ac01f0afa 0xde0978559000a 0x9a43c18253070d 0x8416480c70032)) (q (w 0x34002803705ce 0xd2002c003003a 0xa140c240198136 0x862c08109089e) (w 0xd2c0818063027d 0x9643c186ab0e72 0xb9c0ce86c30592 0x8c25580030042))) (q (q (w 0x4bc00285590032 0x1b6404e4005803a 0x6635182e7026e 0x8c2e582cd0125) (w 0x5340ff85928043 0x1cc16480410026 0x1ac0558559025e 0x5142438003000a)) (q (w 0x161a009c04d08be 0x60418581f706da 0x74009802105d6 0x642ac812f0d46) (w 0xc002806b0156 0x20ec019858a8027 0x1400186a30042 0x7400980fd0d3a)))) (q (q (q (w 0x161417380328033 0x1a7400c883b0b16 0x7400986a301fa 0x9a001c0050006) (w 0xe00180ad0186 0x16142c781a30ae6 0x4e05a853e800b 0x1c01d800f0a5a)) (q (w 0x3e0978559000a 0x14b429f816b0311 0x164a00cc095018e 0x3c00c852d04f6) (w 0x3e002812f0ab2 0x135403580690bd9 0x1400780198b76 0x2d412e853e801f))) (q (q (w 0x15642dd852d02d6 0x860c18102803b 0x12ac097801d00c6 0xc002800f0046) (w 0x954028400f8b1e 0x1fc0d0832b0752 0x1200ec0c706d6 0x7429f40278032)) (q (w 0x1740fe80050006 0x4bc0138559001e 0x1b540ac8080803b 0x7f429f80278196) (w 0x3c09784010ab2 0x1b40544033800a 0x12ac01985710af6 0x32c00e80030046)))))) (q (q (q (q (q (w 0x17340334005800a 0x163c007800302da 0x1b5404c4005800a 0x6aa007c005015a) (w 0x762dd86610392 0xbc404a832f02e1 0x7240bd4033815a 0x3c2dd84d5003a)) (q (w 0x243068296803b 0xc23782810362 0x2b436a8005015a 0xde00e800f000a) (w 0x12ac05686b90065 0xce00280030046 0x1cc071807b0011 0x162c0548069014e))) (q (q (w 0x1b5400680330ab2 0x740078005015a 0x37442b401d806e 0x74007812f05ba) (w 0x1600280ad0daa 0xc2c062815500bd 0xc40c98558801f 0x2ac03980870052)) (q (w 0x75c33080090146 0x5040838003001a 0x140a7866901d6 0x48c0ed87fa803b) (w 0xc600286690366 0x2ac33080cf0415 0x19a407581750bde 0x140a0814f0062)))) (q (q (q (w 0x156401a85668063 0x3ac00e80310b0a 0x14006814f0cd2 0x1f343d3812c803b) (w 0x7600e85850006 0x15cc2c980e1001d 0x172c007c5590ace 0x514243800d06f6)) (q (w 0x161400180050382 0x4ac0b14031803a 0x5fc1e7817d050e 0x20ec1d6811301c2) (w 0x15642b385730b16 0x141fd800d084e 0x5b43478145090e 0xdec2e5800f0006))) (q (q (w 0xc0a28487001a 0x3e00e80310b0a 0x15642be80cd00c9 0xd4401184b5004e) (w 0x3c00283bf0032 0x5400380d08033 0xb4c3c24007867a 0xeb40b980f1027a)) (q (w 0x97c26980070b16 0x5940b081cf08ae 0x2d403b85cd099a 0xc2b983fb02da) (w 0x14fc0fe80190a5a 0x4bc00780050076 0x56c00940078ab2 0x156429680070076))))) (q (q (q (q (w 0x1e0078019025e 0x3e00780c710c9 0x18401282d30191 0xa421180d70b16) (w 0x41c093815301e6 0x69405a810d0116 0x141422f84b5023a 0x8c066853f090e)) (q (w 0x140078145009a 0x15cc00685670ab2 0x14b4003857d0006 0x1b5404040038032) (w 0x56409780bb0a5a 0xc0588003015a 0x1610a8003801a 0xa003c2130005))) (q (q (w 0x45c001400f8236 0x6604880028027 0xa00ec08f0005 0x2240014025811a) (w 0xc60f58002804f 0xa019c07d0005 0x7bc0014035810a 0x1060f88002806f)) (q (w 0xa021c1f50005 0x45400140458216 0x12e0cd80028093 0xa028c1e90005) (w 0x1e5400140538c06 0x16e3d1800280af 0xa02cc0590005 0x1c54001405d8c0e)))) (q (q (q (w 0x1860ec800280bf 0xa034c1a70005 0x81c001405580aa 0x1c6041800280db) (w 0xa03ac1050005 0x8d400140778376 0x1be037800280f3 0xa03dc1e10005)) (q (w 0xac001407d832e 0x1fe3a480028057 0xa008c0110005 0x4d400140818276) (w 0x2160f180028107 0xa043c18b0005 0x4e40014089855a 0x22e15c81ca8007))) (q (q (w 0xa640bb821b0699 0x4c00280a101be 0x60408040058092 0x6042b08153029e) (w 0x1a4043807c811b 0x3ac0e540698026 0x8a402b80090102 0x54402d80370cfa)) (q (w 0x1a400c801d0842 0x3400981d300e2 0xa6402c831a8033 0x760508049000a) (w 0x6cc00e80790291 0x3940e5401d8032 0x12c02a820b01b2 0x6402280490636))))))) (q (q (q (q (q (w 0x23200cc0fb003a 0x1f9c0fb8005000e 0x5dc02d80430082 0x3400c815302a2) (w 0x2c0b78534800b 0x2e0098082800f 0x63200cc01101fd 0x1404c401d86ae)) (q (w 0x1603780250136 0x7a005c00b0031 0x7429a4019807a 0x79406a401d8ad6) (w 0x3e400e82d50b1e 0xd400480eb0daa 0x640398033004e 0x142c2800b001a))) (q (q (w 0x1b5402980a6800b 0x1400ec0ad0017 0x14cc0008568800b 0x62b1855d0abe) (w 0x19200fc0eb0011 0xde01184b506a2 0x19a40e581530285 0xf402f80848083)) (q (w 0x70c03d40438086 0xf4021808900ba 0x19a401f80008087 0x440e680ad0116) (w 0x198404281bf0152 0x4c022803100a2 0xcc0128073001a 0x10c0138035003e)))) (q (q (q (w 0x9c00a80088027 0x442a34015806a 0xada01fc027004a 0x1ac0df807701ee) (w 0x4c2284045801a 0x10c0138035003e 0x2a405680408027 0xd400f80310cc2)) (q (w 0x3403980d3004e 0x5401f804d091a 0x160028043004a 0x1403e804500a5) (w 0x10c0138035003e 0x7442af40058026 0x22403040138ad2 0x2fa00ac0050cbe))) (q (q (w 0xf404c401f8066 0x16143e680068063 0x163c01880250066 0x9c01a80090022) (w 0x1612003c01d0062 0xbc03640198032 0x1f340b3401d889e 0x1c014863d0b0a)) (q (w 0xbe00c80250066 0x8c2e58199016d 0x5c0c380468063 0x3e416683970252) (w 0xd60888580802f 0xc37e8039002d 0xd43cd807f0242 0x12d4029803106a2))))) (q (q (q (q (w 0x1c002802f0046 0x94019802700e6 0x4402940078032 0x62003c019000e) (w 0x1e0068007003e 0x3c00bc06d0155 0x5a007c6770012 0x8200bc02b009e)) (q (w 0x8c25580170906 0x14b200bc007000a 0x164c29f815f02b6 0x6200fc03b0033) (w 0x7c010806304ba 0x5c01184ab0ace 0x14003800f09aa 0x4c4016833e802f))) (q (q (w 0xd740bc8063096a 0x159405580230602 0x15a42b1855f0a66 0x2400e80aa803f) (w 0x3c00b800500ea 0x7c0af8592803b 0xf5a00fc51d0a7e 0x31c081801f04b2)) (q (w 0x2405580c300c6 0x7401184ab002a 0x3c003801709aa 0x6dc01e8677000a) (w 0x3e0298009801a 0x2e00380cb0015 0xdec24f80670b1d 0x2401280050052)))) (q (q (q (w 0x4c29940158016 0x541bd84b50032 0x1cc002800b015e 0x4e00480250066) (w 0x24012807301a5 0x10d401b857c802b 0x72c0c8801b0832 0x3040ab81cd03ee)) (q (w 0x123400a852d02b6 0x1ac00180e9009a 0x1c0158121001e 0x4c012802700e6) (w 0xcc00580af000a 0x6400040038012 0x1cc0128033015e 0x14009800b0006))) (w 0x3a000c00d0012 0x10022 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h60 h61 h71 h76 h79 h91 h95 h97 h111 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u91 Z3051 91) 123) 127)
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have u107 := (R u127 (R u123 (R u91 Z3063 91) 123) 127)
  have u12 := (R (R (R Z3938 u60 60) u76 76) u124 124)
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u43 := (R (R (R Z4122 u60 60) u107 107) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have u51 := (R (R (R Z4156 u60 60) u115 115) u124 124)
  have u57 := (R (R (R Z4165 u60 60) u121 121) u124 124)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s2521109 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1506,(R Z2884 u55 55),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z652,(R u98 Z1839 98),Z3595,Z652⟩,⟨(R u82 Z1011 82),(R u57 (R u43 Z2076 43) 57),Z3866,(R u82 Z1011 82)⟩,⟨Z1223,Z2377,Z4136,Z1223⟩⟩,⟨⟨(R u1 Z205 1),Z1541,Z3010,(R u1 Z205 1)⟩,⟨(R u79 Z751 79),(R u34 Z1916 34),Z3688,(R u79 Z751 79)⟩,⟨(R Z1072 u81 81),(R u98 Z2157 98),Z3903,(R Z1072 u81 81)⟩,⟨(R u18 Z1290 18),Z2461,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z310,Z1644,(R u63 Z3266 63),Z310⟩,⟨Z797,(R Z1984 u55 55),Z3761,Z797⟩,⟨(R Z1151 u55 55),(R Z2299 u61 61),Z3960,(R Z1151 u55 55)⟩,⟨(R u123 (R u91 Z1377 91) 123),Z2692,(R u123 (R u91 Z1377 91) 123),(R u123 (R u91 Z1377 91) 123)⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R u51 Z1765 51),Z3341,(R (R Z509 u66 66) u76 76)⟩,⟨Z917,Z2040,Z3817,Z917⟩,⟨Z1196,Z2343,Z4070,Z1196⟩,⟨(R Z1470 u61 61),Z2767,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1520,(R (R Z2907 u119 119) u128 128),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u79 Z658 79),Z1866,Z3617,(R u79 Z658 79)⟩,⟨Z1038,(R (R (R Z2114 u97 97) u107 107) u121 121),Z3875,Z1038⟩,⟨Z1228,(R u63 Z2385 63),Z4158,Z1228⟩⟩,⟨⟨(R u65 Z225 65),Z1552,Z3195,(R u65 Z225 65)⟩,⟨(R (R (R u79 (R Z775 u71 71) 79) u95 95) u111 111),(R u98 Z1936 98),Z3721,(R (R (R u79 (R Z775 u71 71) 79) u95 95) u111 111)⟩,⟨(R u18 Z1088 18),(R (R u43 Z2193 43) u59 59),Z3913,(R u18 Z1088 18)⟩,⟨(R u82 Z1316 82),(R (R Z2485 u111 111) u128 128),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R Z403 u71 71),(R (R Z1655 u95 95) u128 128),(R u63 Z3273 63),(R Z403 u71 71)⟩,⟨(R u79 Z811 79),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3786,(R u79 Z811 79)⟩,⟨(R (R Z1176 u71 71) u95 95),(R (R Z2323 u111 111) u125 125),Z4030,(R (R Z1176 u71 71) u95 95)⟩,⟨(R u123 (R u91 Z1387 91) 123),(R (R Z2721 u55 55) u61 61),(R u123 (R u91 Z1387 91) 123),(R u123 (R u91 Z1387 91) 123)⟩⟩,⟨⟨(R u91 (R u79 Z550 79) 91),(R (R (R Z1796 u97 97) u107 107) u115 115),Z3488,(R u91 (R u79 Z550 79) 91)⟩,⟨(R u91 Z951 91),Z2046,Z3829,(R u91 Z951 91)⟩,⟨Z1201,Z2358,Z4078,Z1201⟩,⟨Z1481,Z2782,Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1530,(R (R (R u57 Z2933 57) u59 59) u61 61),(R u65 Z129 65)⟩,⟨Z664,Z1893,Z3632,Z664⟩,⟨Z1057,(R u34 Z2125 34),Z3882,Z1057⟩,⟨Z1235,(R u63 Z2396 63),Z4164,Z1235⟩⟩,⟨⟨(R Z244 u71 71),(R (R Z1574 u15 15) u27 27),(R (R Z3224 u125 125) u128 128),(R Z244 u71 71)⟩,⟨(R u12 Z789 12),(R u98 Z1944 98),Z3737,(R u12 Z789 12)⟩,⟨(R u82 Z1109 82),(R u43 (R u12 Z2230 12) 43),Z3945,(R u82 Z1109 82)⟩,⟨(R u82 Z1329 82),(R u51 Z2610 51),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1735 98),Z3321,(R u65 Z434 65)⟩,⟨Z819,Z2016,Z3794,Z819⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2329,Z4055,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R u12 Z1411 12),Z2736,(R u12 Z1411 12),(R u12 Z1411 12)⟩⟩,⟨⟨(R u12 Z581 12),(R u34 Z1813 34),Z3538,(R u12 Z581 12)⟩,⟨(R u18 Z974 18),Z2055,Z3835,(R u18 Z974 18)⟩,⟨Z1212,Z2365,Z4110,Z1212⟩,⟨(R (R Z1496 u95 95) u125 125),Z2793,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z1535,Z2965,(R (R Z189 u66 66) u76 76)⟩,⟨Z700,(R Z1901 u97 97),Z3680,Z700⟩,⟨Z1065,(R u98 Z2145 98),Z3886,Z1065⟩,⟨(R u91 Z1264 91),Z2457,(R u91 Z1264 91),(R u91 Z1264 91)⟩⟩,⟨⟨(R Z298 u66 66),Z1630,(R u63 Z3235 63),(R Z298 u66 66)⟩,⟨Z793,Z1965,Z3756,Z793⟩,⟨(R u82 Z1120 82),(R (R (R Z2273 u76 76) u107 107) u124 124),Z3952,(R u82 Z1120 82)⟩,⟨(R u91 Z1370 91),Z2647,(R u91 Z1370 91),(R u91 Z1370 91)⟩⟩,⟨⟨(R u65 Z452 65),Z1746,Z3331,(R u65 Z452 65)⟩,⟨(R u82 Z906 82),Z2021,Z3805,(R u82 Z906 82)⟩,⟨Z1187,Z2336,(R (R Z4063 u60 60) u124 124),Z1187⟩,⟨Z1447,(R (R (R Z2752 u113 113) u119 119) u125 125),Z1447,Z1447⟩⟩,⟨⟨(R u79 Z645 79),(R u98 Z1829 98),Z3560,(R u79 Z645 79)⟩,⟨(R u82 Z1000 82),Z2063,Z3842,(R u82 Z1000 82)⟩,⟨Z1216,Z2370,Z4128,Z1216⟩,⟨Z1501,(R Z2805 u114 114),Z1501,Z1501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1510,Z2897,(R u65 Z24 65)⟩,⟨Z654,(R u98 Z1840 98),Z3596,Z654⟩,⟨(R u82 Z1012 82),(R u57 (R u43 Z2080 43) 57),Z3868,(R u82 Z1012 82)⟩,⟨Z1225,Z2378,Z4137,Z1225⟩⟩,⟨⟨(R u1 Z206 1),Z1542,(R (R (R Z3013 u114 114) u121 121) u124 124),(R u1 Z206 1)⟩,⟨(R (R u79 (R Z772 u71 71) 79) u111 111),(R u34 Z1917 34),Z3716,(R (R u79 (R Z772 u71 71) 79) u111 111)⟩,⟨(R Z1074 u81 81),(R u98 Z2160 98),Z3906,(R Z1074 u81 81)⟩,⟨(R u18 Z1297 18),Z2476,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨Z399,Z1646,(R u63 Z3267 63),Z399⟩,⟨(R u79 Z805 79),Z1985,Z3762,(R u79 Z805 79)⟩,⟨(R Z1153 u55 55),(R Z2300 u61 61),Z4019,(R Z1153 u55 55)⟩,⟨(R u91 Z1381 91),(R (R (R Z2694 u114 114) u115 115) u124 124),(R u91 Z1381 91),(R u91 Z1381 91)⟩⟩,⟨⟨Z512,(R u51 (R u43 Z1766 43) 51),Z3445,Z512⟩,⟨(R u51 Z936 51),Z2042,Z3823,(R u51 Z936 51)⟩,⟨Z1197,Z2345,Z4074,Z1197⟩,⟨(R Z1471 u61 61),Z2768,(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩⟩,⟨⟨⟨Z88,Z1527,(R (R Z2909 u119 119) u128 128),Z88⟩,⟨(R u79 Z659 79),Z1880,Z3618,(R u79 Z659 79)⟩,⟨Z1051,(R (R (R Z2116 u97 97) u107 107) u121 121),Z3878,Z1051⟩,⟨Z1229,(R u63 (R u43 Z2388 43) 63),(R (R Z4160 u60 60) u124 124),Z1229⟩⟩,⟨⟨(R u65 Z237 65),(R u63 Z1557 63),(R Z3200 u61 61),(R u65 Z237 65)⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),(R u98 Z1937 98),Z3722,(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111)⟩,⟨(R u18 Z1089 18),(R (R u43 Z2195 43) u59 59),Z3914,(R u18 Z1089 18)⟩,⟨(R u82 Z1319 82),(R (R Z2486 u111 111) u128 128),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1656 u95 95) u128 128),(R u63 Z3274 63),(R u1 Z417 1)⟩,⟨(R u79 Z812 79),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3787,(R u79 Z812 79)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2325 u111 111) u125 125),(R (R Z4032 u60 60) u124 124),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R Z2722 u55 55) u61 61),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩⟩,⟨⟨(R u91 (R u79 Z555 79) 91),(R u34 Z1800 34),Z3495,(R u91 (R u79 Z555 79) 91)⟩,⟨(R u91 Z960 91),Z2047,Z3830,(R u91 Z960 91)⟩,⟨Z1202,Z2359,Z4104,Z1202⟩,⟨Z1490,Z2783,Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1532,(R (R (R u57 Z2934 57) u59 59) u61 61),(R u65 Z130 65)⟩,⟨Z669,Z1894,Z3633,Z669⟩,⟨Z1058,(R u34 Z2128 34),Z3883,Z1058⟩,⟨(R u57 Z1242 57),(R u63 (R u43 Z2399 43) 63),(R (R Z4167 u60 60) u124 124),(R u57 Z1242 57)⟩⟩,⟨⟨Z249,Z1606,(R (R Z3225 u125 125) u128 128),Z249⟩,⟨(R u12 Z790 12),(R u98 Z1948 98),Z3738,(R u12 Z790 12)⟩,⟨(R u82 Z1113 82),(R u12 Z2236 12),Z3946,(R u82 Z1113 82)⟩,⟨(R u82 Z1331 82),(R (R (R u51 Z2615 51) u55 55) u59 59),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1736 98),Z3323,(R u65 Z443 65)⟩,⟨Z823,Z2018,Z3800,Z823⟩,⟨Z1182,Z2331,Z4056,Z1182⟩,⟨(R u91 Z1421 91),(R (R (R Z2747 u113 113) u119 119) u125 125),(R u91 Z1421 91),(R u91 Z1421 91)⟩⟩,⟨⟨Z618,(R u98 Z1826 98),Z3542,Z618⟩,⟨(R u18 Z981 18),Z2057,Z3837,(R u18 Z981 18)⟩,⟨Z1213,Z2367,(R (R Z4112 u60 60) u124 124),Z1213⟩,⟨(R (R Z1497 u95 95) u125 125),Z2794,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z1538,(R u57 Z2971 57),(R (R Z191 u66 66) u76 76)⟩,⟨Z701,(R Z1903 u97 97),Z3682,Z701⟩,⟨Z1069,(R u98 Z2148 98),Z3896,Z1069⟩,⟨(R u91 Z1273 91),Z2458,(R u91 Z1273 91),(R u91 Z1273 91)⟩⟩,⟨⟨(R Z299 u66 66),Z1631,(R u63 Z3236 63),(R Z299 u66 66)⟩,⟨(R u12 Z794 12),(R Z1979 u55 55),Z3758,(R u12 Z794 12)⟩,⟨Z1129,(R (R (R Z2274 u76 76) u107 107) u124 124),Z3956,Z1129⟩,⟨(R u123 (R u91 Z1371 91) 123),(R u51 Z2653 51),(R u123 (R u91 Z1371 91) 123),(R u123 (R u91 Z1371 91) 123)⟩⟩,⟨⟨(R u12 Z460 12),(R u51 Z1752 51),Z3335,(R u12 Z460 12)⟩,⟨(R u82 Z907 82),Z2028,Z3806,(R u82 Z907 82)⟩,⟨Z1190,Z2338,Z4064,Z1190⟩,⟨Z1452,Z2753,Z1452,Z1452⟩⟩,⟨⟨(R u79 Z646 79),(R u98 Z1836 98),Z3589,(R u79 Z646 79)⟩,⟨(R u82 Z1007 82),Z2064,Z3849,(R u82 Z1007 82)⟩,⟨Z1217,Z2371,Z4129,Z1217⟩,⟨Z1502,Z2859,Z1502,Z1502⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1516,Z2901,(R u65 Z25 65)⟩,⟨(R u79 Z656 79),Z1852,Z3606,(R u79 Z656 79)⟩,⟨Z1021,(R u57 Z2083 57),Z3873,Z1021⟩,⟨Z1226,Z2379,(R (R Z4139 u60 60) u124 124),Z1226⟩⟩,⟨⟨(R u1 Z211 1),Z1547,(R (R (R Z3015 u114 114) u121 121) u124 124),(R u1 Z211 1)⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u34 Z1918 34),Z3718,(R (R (R u79 Z773 79) u95 95) u111 111)⟩,⟨(R Z1075 u81 81),Z2166,Z3908,(R Z1075 u81 81)⟩,⟨(R u18 Z1299 18),(R (R Z2482 u111 111) u128 128),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R Z400 u71 71),Z1649,(R u63 Z3268 63),(R Z400 u71 71)⟩,⟨(R u79 Z806 79),(R (R Z2005 u111 111) u119 119),Z3763,(R u79 Z806 79)⟩,⟨(R Z1154 u55 55),(R Z2302 u61 61),Z4022,(R Z1154 u55 55)⟩,⟨(R u123 (R u91 Z1382 91) 123),(R (R (R Z2695 u114 114) u115 115) u124 124),(R u123 (R u91 Z1382 91) 123),(R u123 (R u91 Z1382 91) 123)⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z1779,Z3456,(R u43 (R u12 Z516 12) 43)⟩,⟨(R u91 Z948 91),Z2043,Z3826,(R u91 Z948 91)⟩,⟨Z1199,Z2356,Z4075,Z1199⟩,⟨(R Z1473 u61 61),(R Z2779 u50 50),(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1528,(R (R Z2910 u119 119) u128 128),(R u65 Z116 65)⟩,⟨(R u79 Z660 79),Z1881,Z3619,(R u79 Z660 79)⟩,⟨Z1052,Z2117,Z3880,Z1052⟩,⟨Z1231,(R u63 Z2390 63),Z4161,Z1231⟩⟩,⟨⟨(R u65 Z238 65),(R u63 Z1562 63),(R Z3201 u61 61),(R u65 Z238 65)⟩,⟨Z777,(R u98 Z1942 98),Z3733,Z777⟩,⟨(R u82 Z1103 82),(R (R u43 Z2196 43) u59 59),(R (R Z3916 u60 60) u124 124),(R u82 Z1103 82)⟩,⟨(R u82 Z1323 82),(R u57 (R u51 Z2499 51) 57),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1657 u95 95) u128 128),Z3317,(R u1 Z420 1)⟩,⟨(R u79 Z813 79),Z2011,Z3789,(R u79 Z813 79)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2326 u111 111) u125 125),Z4050,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨Z1394,(R (R Z2724 u55 55) u61 61),Z1394,Z1394⟩⟩,⟨⟨(R u12 Z568 12),(R u34 Z1802 34),Z3496,(R u12 Z568 12)⟩,⟨(R (R Z966 u81 81) u115 115),Z2051,Z3831,(R (R Z966 u81 81) u115 115)⟩,⟨Z1210,Z2361,Z4105,Z1210⟩,⟨(R Z1494 u95 95),Z2787,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z1533,(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z139 u71 71)⟩,⟨Z694,Z1898,Z3639,Z694⟩,⟨Z1063,(R u34 Z2132 34),Z3884,Z1063⟩,⟨(R (R Z1256 u17 17) u27 27),Z2435,(R (R Z1256 u17 17) u27 27),(R (R Z1256 u17 17) u27 27)⟩⟩,⟨⟨Z261,Z1627,(R (R Z3226 u125 125) u128 128),Z261⟩,⟨Z791,Z1958,Z3739,Z791⟩,⟨(R u82 Z1115 82),(R u12 Z2241 12),Z3949,(R u82 Z1115 82)⟩,⟨(R u82 Z1332 82),(R (R (R u51 Z2616 51) u55 55) u59 59),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1739 98),Z3325,(R u65 Z447 65)⟩,⟨(R Z829 u76 76),Z2019,Z3801,(R Z829 u76 76)⟩,⟨Z1184,Z2332,Z4060,Z1184⟩,⟨(R u91 Z1425 91),(R (R (R Z2748 u113 113) u119 119) u125 125),(R u91 Z1425 91),(R u91 Z1425 91)⟩⟩,⟨⟨Z628,(R u98 Z1827 98),Z3543,Z628⟩,⟨(R u82 Z997 82),Z2059,Z3839,(R u82 Z997 82)⟩,⟨Z1214,Z2368,Z4113,Z1214⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z2802 u114 114),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z1539,(R u57 Z2972 57),(R (R Z193 u66 66) u76 76)⟩,⟨Z719,(R u34 Z1906 34),Z3684,Z719⟩,⟨(R Z1070 u81 81),(R u98 Z2151 98),Z3900,(R Z1070 u81 81)⟩,⟨(R (R Z1286 u81 81) u121 121),Z2459,(R (R Z1286 u81 81) u121 121),(R (R Z1286 u81 81) u121 121)⟩⟩,⟨⟨Z303,Z1632,(R u63 Z3246 63),Z303⟩,⟨(R u12 Z795 12),(R Z1982 u55 55),Z3759,(R u12 Z795 12)⟩,⟨Z1135,Z2276,Z3957,Z1135⟩,⟨(R u91 Z1375 91),(R u51 Z2654 51),(R u91 Z1375 91),(R u91 Z1375 91)⟩⟩,⟨⟨(R u12 Z471 12),(R u51 (R u43 Z1754 43) 51),Z3337,(R u12 Z471 12)⟩,⟨(R u82 Z910 82),Z2031,Z3808,(R u82 Z910 82)⟩,⟨Z1191,Z2339,Z4067,Z1191⟩,⟨Z1464,Z2755,Z1464,Z1464⟩⟩,⟨⟨(R u79 Z647 79),(R u98 Z1837 98),Z3591,(R u79 Z647 79)⟩,⟨(R u82 Z1008 82),(R u57 (R u43 Z2067 43) 57),Z3854,(R u82 Z1008 82)⟩,⟨Z1218,Z2374,(R (R Z4131 u60 60) u124 124),Z1218⟩,⟨Z1503,(R Z2881 u55 55),Z1503,Z1503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1519,(R (R Z2906 u119 119) u128 128),(R u65 Z28 65)⟩,⟨(R u79 Z657 79),Z1855,Z3614,(R u79 Z657 79)⟩,⟨Z1023,Z2097,Z3874,Z1023⟩,⟨Z1227,Z2380,Z4140,Z1227⟩⟩,⟨⟨(R u1 Z212 1),Z1551,Z3177,(R u1 Z212 1)⟩,⟨(R (R (R u79 (R Z774 u71 71) 79) u95 95) u111 111),(R u98 Z1932 98),Z3719,(R (R (R u79 (R Z774 u71 71) 79) u95 95) u111 111)⟩,⟨(R u18 Z1077 18),(R (R u43 Z2191 43) u59 59),Z3909,(R u18 Z1077 18)⟩,⟨(R u18 Z1302 18),(R (R Z2484 u111 111) u128 128),(R u18 Z1302 18),(R u18 Z1302 18)⟩⟩,⟨⟨(R Z402 u71 71),(R (R Z1654 u95 95) u128 128),(R u63 Z3272 63),(R Z402 u71 71)⟩,⟨(R u79 Z807 79),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3764,(R u79 Z807 79)⟩,⟨Z1156,Z2311,Z4025,Z1156⟩,⟨(R u123 (R u91 Z1383 91) 123),(R (R (R Z2697 u114 114) u115 115) u124 124),(R u123 (R u91 Z1383 91) 123),(R u123 (R u91 Z1383 91) 123)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R (R (R Z1793 u97 97) u107 107) u115 115),Z3458,(R u43 (R u12 Z521 12) 43)⟩,⟨Z949,Z2045,Z3827,Z949⟩,⟨Z1200,Z2357,(R (R Z4077 u60 60) u124 124),Z1200⟩,⟨Z1479,Z2781,Z1479,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1529,(R u57 Z2922 57),(R u65 Z128 65)⟩,⟨Z663,Z1892,Z3620,Z663⟩,⟨Z1053,(R u34 Z2119 34),Z3881,Z1053⟩,⟨Z1234,(R u63 (R u43 Z2394 43) 63),(R (R Z4163 u60 60) u124 124),Z1234⟩⟩,⟨⟨(R u65 Z239 65),(R u63 Z1568 63),Z3223,(R u65 Z239 65)⟩,⟨(R u12 Z788 12),(R u98 Z1943 98),Z3735,(R u12 Z788 12)⟩,⟨(R u82 Z1107 82),Z2223,Z3917,(R u82 Z1107 82)⟩,⟨(R u82 Z1325 82),(R u51 Z2598 51),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z423 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3318,(R u1 Z423 1)⟩,⟨Z817,Z2013,Z3791,Z817⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2328 u111 111) u125 125),Z4053,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R u12 Z1406 12),(R (R Z2726 u55 55) u61 61),(R u12 Z1406 12),(R u12 Z1406 12)⟩⟩,⟨⟨(R u12 Z575 12),(R u34 Z1810 34),Z3536,(R u12 Z575 12)⟩,⟨Z970,Z2054,Z3833,Z970⟩,⟨Z1211,Z2363,Z4109,Z1211⟩,⟨(R (R Z1495 u95 95) u125 125),Z2788,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z173,Z1534,(R (R (R u57 Z2938 57) u59 59) u61 61),Z173⟩,⟨Z695,(R Z1900 u97 97),Z3641,Z695⟩,⟨Z1064,(R u34 Z2134 34),Z3885,Z1064⟩,⟨(R u91 Z1262 91),Z2446,(R u91 Z1262 91),(R u91 Z1262 91)⟩⟩,⟨⟨Z275,Z1629,(R (R Z3227 u125 125) u128 128),Z275⟩,⟨Z792,Z1962,Z3741,Z792⟩,⟨(R u82 Z1119 82),(R (R (R Z2272 u76 76) u107 107) u124 124),Z3951,(R u82 Z1119 82)⟩,⟨(R u91 Z1369 91),(R (R (R u51 Z2620 51) u55 55) u59 59),(R u91 Z1369 91),(R u91 Z1369 91)⟩⟩,⟨⟨(R u65 Z450 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3328,(R u65 Z450 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2020,Z3803,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1185,Z2333,Z4061,Z1185⟩,⟨(R (R Z1446 u76 76) u124 124),(R (R Z2750 u119 119) u125 125),(R (R Z1446 u76 76) u124 124),(R (R Z1446 u76 76) u124 124)⟩⟩,⟨⟨(R Z639 u15 15),(R u98 Z1828 98),Z3559,(R Z639 u15 15)⟩,⟨(R u82 Z998 82),Z2060,Z3840,(R u82 Z998 82)⟩,⟨Z1215,Z2369,Z4124,Z1215⟩,⟨Z1500,(R Z2804 u114 114),Z1500,Z1500⟩⟩⟩,⟨⟨⟨Z194,Z1540,(R (R Z2991 u50 50) u60 60),Z194⟩,⟨Z721,(R u34 Z1911 34),Z3686,Z721⟩,⟨(R Z1071 u81 81),(R u98 Z2154 98),Z3902,(R Z1071 u81 81)⟩,⟨Z1288,Z2460,Z1288,Z1288⟩⟩,⟨⟨Z306,Z1643,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z306⟩,⟨(R u12 Z796 12),(R Z1983 u55 55),Z3760,(R u12 Z796 12)⟩,⟨Z1141,(R Z2297 u61 61),(R (R Z3959 u60 60) u124 124),Z1141⟩,⟨(R u123 (R u91 Z1376 91) 123),(R (R Z2673 u50 50) u60 60),(R u123 (R u91 Z1376 91) 123),(R u123 (R u91 Z1376 91) 123)⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),(R u51 (R u43 Z1763 43) 51),Z3339,(R (R Z506 u66 66) u76 76)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2039,Z3809,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1192,Z2341,Z4069,Z1192⟩,⟨(R Z1469 u61 61),Z2757,(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨(R u79 Z648 79),(R u98 Z1838 98),Z3594,(R u79 Z648 79)⟩,⟨(R u82 Z1009 82),(R u57 Z2070 57),Z3861,(R u82 Z1009 82)⟩,⟨Z1222,Z2375,Z4132,Z1222⟩,⟨Z1504,(R Z2883 u55 55),Z1504,Z1504⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
