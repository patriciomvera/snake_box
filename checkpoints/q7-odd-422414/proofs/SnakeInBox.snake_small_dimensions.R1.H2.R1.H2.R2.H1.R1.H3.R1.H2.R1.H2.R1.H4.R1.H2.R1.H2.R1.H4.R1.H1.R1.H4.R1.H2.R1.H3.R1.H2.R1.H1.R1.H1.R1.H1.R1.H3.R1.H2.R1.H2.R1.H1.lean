import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2514688 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 26941189349391) (lf 12617996333166656897046) (lf 105562780467216)) (node (lf 113809185431687) (lf 16443154611) (lf 136904835915945) (lf 113809185431687)) (node (lf 118209782145171) (lf 12953559221) (lf 1711438234393477180) (lf 118209782145171)) (node (lf 12081004712) (lf 1679437) (lf 3260741) (lf 12081004712))) (node (node (lf 13356032135) (lf 1450033) (lf 119311374647496) (lf 105563719991326)) (node (lf 1187857) (lf 101717107957927) (lf 892973) (lf 1187857)) (node (lf 87421711769747) (lf 869298094524989600) (lf 3350935) (lf 87421711769747)) (node (lf 127005875364007) (lf 12322848423588720623630) (lf 3391835) (lf 127005875364007))) (node (node (lf 11476885643) (lf 106114751783081) (lf 6376054863) (lf 136351656640566)) (node (lf 5570453523) (lf 66524279136297) (lf 7852548179) (lf 5570453523)) (node (lf 10551960966121102983190) (lf 56630687883271) (lf 3227941) (lf 10551960966121102983190)) (node (lf 12416589993) (lf 114912858284177) (lf 3285391) (lf 12416589993))) (node (node (lf 17043571204103) (lf 1466419) (lf 1908841) (lf 1966192)) (node (lf 3691175955) (lf 1116994424628740264) (lf 13872528070710125199448) (lf 3691175955)) (node (lf 4362346527) (lf 7047028807) (lf 3309875) (lf 4362346527)) (node (lf 4094009387) (lf 14228807826) (lf 3219847) (lf 4094009387)))) (node (node (node (lf 9799024774) (lf 1360113478899417102) (lf 119311441649815) (lf 131951059927056)) (node (lf 96217938911371) (lf 12685058197) (lf 1080992019110232232) (lf 96217938911371)) (node (lf 118209782145159) (lf 12684992669) (lf 1056881) (lf 118209782145159)) (node (lf 56628540153895) (lf 14832738507) (lf 3211591) (lf 56628540153895))) (node (node (lf 1138699) (lf 62125695688745) (lf 1558297154291384346) (lf 126454441230366)) (node (lf 97317584773263) (lf 101167352135846) (lf 1974385) (lf 97317584773263)) (node (lf 10537361547) (lf 106115221553312) (lf 3547567) (lf 10537361547)) (node (lf 1035927981531660455) (lf 114363102478534) (lf 3514795) (lf 1035927981531660455))) (node (node (lf 86321394720907) (lf 132504104607919) (lf 1892455) (lf 126456722931776)) (node (lf 10403111059) (lf 4362543145) (lf 203416228479026) (lf 10403111059)) (node (lf 88521357615255) (lf 118211393167559) (lf 3309863) (lf 88521357615255)) (node (lf 15637749897) (lf 941365585509941392) (lf 3482023) (lf 15637749897))) (node (node (lf 43433863553039) (lf 12282405043) (lf 66527500755017) (lf 136355548954736)) (node (lf 5838725143) (lf 1548467) (lf 136904835801273) (lf 5838725143)) (node (lf 4362346513) (lf 14564270279) (lf 3473719) (lf 4362346513)) (node (lf 11879686315) (lf 14564368595) (lf 3473789) (lf 11879686315)))) (node (node (node (lf 2617434119) (lf 97318524510351) (lf 118761685827734) (lf 105563585773596)) (node (lf 113810124955783) (lf 1499191) (lf 6644391979) (lf 113810124955783)) (node (lf 963870385950048390) (lf 35737953509409) (lf 8657969217) (lf 963870385950048390)) (node (lf 56628540137479) (lf 15906513101) (lf 3440975) (lf 56628540137479))) (node (node (lf 2885902347) (lf 35737416605713) (lf 761933) (lf 1425454)) (node (lf 114910844690577) (lf 1515577) (lf 13577380161131920359472) (lf 114910844690577)) (node (lf 1286173) (lf 1745101) (lf 3359007) (lf 1286173)) (node (lf 3825541159) (lf 113813011087502) (lf 3539303) (lf 3825541159))) (node (node (lf 112710479093899) (lf 132503030833297) (lf 1612345848116068390) (lf 1687630)) (node (lf 14161240211) (lf 136901614297269) (lf 958549) (lf 14161240211)) (node (lf 87971601793166) (lf 127008023109831) (lf 3408175) (lf 87971601793166)) (node (lf 1342097980676988938) (lf 696403) (lf 3506547) (lf 1342097980676988938))) (node (node (lf 43432789794823) (lf 100067639189650) (lf 66528037642281) (lf 43432789794823)) (node (lf 47830836371475) (lf 1466523) (lf 1121530463204868280) (lf 47830836371475)) (node (lf 106113677893777) (lf 15638077641) (lf 3375425) (lf 106113677893777)) (node (lf 12685025453) (lf 16443449557) (lf 3441023) (lf 12685025453)))) (node (node (node (lf 11208351879) (lf 96768768688294) (lf 66526426882121) (lf 126454307012636)) (node (lf 7600770206283894702214) (lf 1396146674501828646) (lf 199018181902378) (lf 7600770206283894702214)) (node (lf 1946378259) (lf 11806492703664302850080) (lf 3227907) (lf 1946378259)) (node (lf 127005338443943) (lf 8707854109071898132620) (lf 3408215) (lf 127005338443943))) (node (node (lf 13624254603) (lf 91882494649641645356941328) (lf 14832730268) (lf 117659958689846)) (node (lf 3422740499) (lf 35737953558569) (lf 132506990739632) (lf 3422740499)) (node (lf 8117414155484147122316) (lf 56630687899719) (lf 3490079) (lf 8117414155484147122316)) (node (lf 7046897705) (lf 62127843418129) (lf 3342697) (lf 7046897705))) (node (node (lf 918828891648401546) (lf 132504104607889) (lf 15571148966) (lf 1753174)) (node (lf 117110136348821) (lf 136902151184565) (lf 16443408564) (lf 117110136348821)) (node (lf 2214846493) (lf 963883583378350214) (lf 3522863) (lf 2214846493)) (node (lf 11745452171) (lf 679955) (lf 3424633) (lf 11745452171))) (node (node (lf 96216999387275) (lf 4094107701) (lf 136905372803303) (lf 96216999387275)) (node (lf 47832447049751) (lf 4362575925) (lf 7315628093) (lf 47832447049751)) (node (lf 160532187676712) (lf 647243) (lf 3506497) (lf 160532187676712)) (node (lf 15906218125) (lf 9003002018649834406036) (lf 85771570872336) (lf 15906218125))))) (node (node (node (node (lf 1138823) (lf 26941189316623) (lf 12617996333166656798742) (lf 113259361976336)) (node (lf 96217938927759) (lf 12685090997) (lf 136905372803273) (lf 96217938927759)) (node (lf 100615985488007) (lf 12953559213) (lf 1056863) (lf 100615985488007)) (node (lf 1368103) (lf 6241755211) (lf 3293509) (lf 1368103))) (node (node (lf 7305658333200028598407) (lf 35737416622125) (lf 136354006204616) (lf 113260301500446)) (node (lf 44532435656719) (lf 101717107957911) (lf 132507057627309) (lf 44532435656719)) (node (lf 87421711769739) (lf 106115490054320) (lf 3449251) (lf 87421711769739)) (node (lf 127005338427527) (lf 12322848423588720590862) (lf 3490139) (lf 127005338427527))) (node (node (lf 13624369291) (lf 97318524493969) (lf 6376054815) (lf 113262583201856)) (node (lf 10134659219) (lf 8120639543) (lf 203417436569682) (lf 10134659219)) (node (lf 10551960966121102983182) (lf 12027664488512367419398) (lf 3309861) (lf 10551960966121102983182)) (node (lf 15637815465) (lf 132505178595473) (lf 3375473) (lf 15637815465))) (node (node (lf 25839664226311) (lf 3691421747) (lf 66528037642343) (lf 2031736)) (node (lf 5838659603) (lf 1116998273120780456) (lf 13872528070710125199416) (lf 5838659603)) (node (lf 35736342749201) (lf 7047094345) (lf 3359031) (lf 35736342749201)) (node (lf 7315234859) (lf 14363025554) (lf 3375485) (lf 7315234859)))) (node (node (node (lf 1105927) (lf 1360113478899384334) (lf 118211661586583) (lf 136349106503696)) (node (lf 113810124955787) (lf 16443220149) (lf 1117020816129196200) (lf 113810124955787)) (node (lf 819742003734659206) (lf 106115557138589) (lf 1056833) (lf 819742003734659206)) (node (lf 30239724199943) (lf 15906480331) (lf 3342663) (lf 30239724199943))) (node (node (lf 1812062219) (lf 35737416622097) (lf 1558297154291318810) (lf 131951999451166)) (node (lf 114909770817679) (lf 101167352135830) (lf 13577380161132188991568) (lf 114909770817679)) (node (lf 10671579283) (lf 178126521466952) (lf 3383707) (lf 10671579283)) (node (lf 1035923583082487942) (lf 936862535504150670) (lf 3408231) (lf 1035923583082487942))) (node (node (lf 95117487743115) (lf 132503030849681) (lf 57731273252903) (lf 131954281152576)) (node (lf 12013723795) (lf 66524816023593) (lf 2007157) (lf 12013723795)) (node (lf 88521357615247) (lf 127007486189767) (lf 3162411) (lf 88521357615247)) (node (lf 1400875) (lf 1080978823225868432) (lf 3359091) (lf 1400875))) (node (node (lf 25840603750411) (lf 100617462112403) (lf 66527500754985) (lf 25840603750411)) (node (lf 3691175943) (lf 12684976283) (lf 136905574121688) (lf 3691175943)) (node (lf 88521357631633) (lf 15638012103) (lf 3506487) (lf 88521357631633)) (node (lf 12684992683) (lf 14832804051) (lf 3359103) (lf 12684992683)))) (node (node (node (lf 4764917767) (lf 97318524477583) (lf 118211594469526) (lf 113260167282716)) (node (lf 113811198697607) (lf 31339772796951) (lf 199018853187658) (lf 113811198697607)) (node (lf 963870386419851398) (lf 11806492703664571351088) (lf 3162371) (lf 963870386419851398)) (node (lf 10847144907794660253702) (lf 15906611405) (lf 3457359) (lf 10847144907794660253702))) (node (node (lf 5033385995) (lf 35737416572945) (lf 761885) (lf 131953073193006)) (node (lf 7674638247921714299016) (lf 35737953558581) (lf 132507057856689) (lf 7674638247921714299016)) (node (lf 6936696433977169445004) (lf 14228750536) (lf 3408159) (lf 6936696433977169445004)) (node (lf 7046766631) (lf 1712209) (lf 3178857) (lf 7046766631))) (node (node (lf 112711552835723) (lf 106114751733905) (lf 1612345298024710182) (lf 126457662455886)) (node (lf 14161436819) (lf 106115288719529) (lf 958517) (lf 14161436819)) (node (lf 87971601760398) (lf 118211393151111) (lf 3440943) (lf 87971601760398)) (node (lf 11745468587) (lf 712787) (lf 3252619) (lf 11745468587))) (node (node (lf 43433863667727) (lf 1482805) (lf 13282160193960348811304) (lf 43433863667727)) (node (lf 47832446984211) (lf 1400987) (lf 136904768684216) (lf 47832446984211)) (node (lf 88521290514576) (lf 15638143177) (lf 3408193) (lf 88521290514576)) (node (lf 11879686285) (lf 16443482325) (lf 3473791) (lf 11879686285)))) (node (node (node (lf 13355835527) (lf 96768768688270) (lf 8120901719) (lf 131951865233436)) (node (lf 7600842263877932630150) (lf 1396146674501828630) (lf 1941613) (lf 7600842263877932630150)) (node (lf 2080595987) (lf 106115557171361) (lf 3260675) (lf 2080595987)) (node (lf 100616656707719) (lf 1695823) (lf 3424599) (lf 100616656707719))) (node (node (lf 10403045515) (lf 106114751783085) (lf 778327) (lf 1490998)) (node (lf 5570224147) (lf 4362543159) (lf 132506990543024) (lf 5570224147)) (node (lf 1302559) (lf 56630687948871) (lf 3522847) (lf 1302559)) (node (lf 11879653543) (lf 132505178595533) (lf 3391851) (lf 11879653543))) (node (node (lf 1171471) (lf 7084346957107568115856) (lf 127558852591782) (lf 131955757547606)) (node (lf 116560313360530) (lf 136902151184553) (lf 2039929) (lf 116560313360530)) (node (lf 18144022470673) (lf 1035941177416278150) (lf 3244337) (lf 18144022470673)) (node (lf 95669055742090) (lf 118211795902611) (lf 3449251) (lf 95669055742090))) (node (node (lf 113809185431691) (lf 12416622771) (lf 132506789404873) (lf 113809185431691)) (node (lf 47832446984199) (lf 4362575917) (lf 1711438234930479196) (lf 47832446984199)) (node (lf 1417385) (lf 614411) (lf 3522881) (lf 1417385)) (node (lf 8707709976289488486540) (lf 1761367) (lf 86871082516496) (lf 8707709976289488486540))))) (node (node (node (node (lf 1204359) (lf 25841409253391) (lf 12617996332616565440534) (lf 1179664)) (node (lf 113810124972175) (lf 12416622741) (lf 136905372803241) (lf 113810124972175)) (node (lf 118208171532423) (lf 12953559197) (lf 25636634718) (lf 118208171532423)) (node (lf 30239724216359) (lf 7315628109) (lf 3342661) (lf 30239724216359))) (node (node (lf 109962438189190) (lf 35737416622121) (lf 6241738779) (lf 117658348077086)) (node (lf 44533509398543) (lf 101717107859607) (lf 16108069036) (lf 44533509398543)) (node (lf 10671595675) (lf 106115490054304) (lf 3482023) (lf 10671595675)) (node (lf 127005875298439) (lf 12322848423038629232654) (lf 3539291) (lf 127005875298439))) (node (node (lf 13624500363) (lf 132503030849705) (lf 6375989279) (lf 117660629778496)) (node (lf 12013707411) (lf 4362543157) (lf 203417436569650) (lf 12013707411)) (node (lf 10551960966121102950414) (lf 12027736546106405347334) (lf 3326245) (lf 10551960966121102950414)) (node (lf 12416524425) (lf 132505178579089) (lf 3408241) (lf 12416524425))) (node (node (lf 25840603766799) (lf 3691405331) (lf 62129454243913) (lf 131956831289446)) (node (lf 2080563207) (lf 1116998273120764072) (lf 13872528070710125068344) (lf 2080563207)) (node (lf 2214830097) (lf 7047159881) (lf 3408183) (lf 2214830097)) (node (lf 4094042157) (lf 6241820755) (lf 3391869) (lf 4094042157)))) (node (node (node (lf 2617368583) (lf 1360112928808026126) (lf 118761685926086) (lf 86871887822876)) (node (lf 113811198697611) (lf 16443154581) (lf 1117024664621220008) (lf 113811198697611)) (node (lf 963857191810515078) (lf 106115557073053) (lf 8658034801) (lf 963857191810515078)) (node (lf 56628540203047) (lf 13758980237) (lf 3359055) (lf 56628540203047))) (node (node (lf 2885804043) (lf 62126769446959) (lf 1558297153620230170) (lf 136350046027806)) (node (lf 97316510998665) (lf 101167352037526) (lf 13577380161132188991536) (lf 97316510998665)) (node (lf 10671579275) (lf 1679561) (lf 3244303) (lf 10671579275)) (node (lf 1035927981128999046) (lf 114363102478478) (lf 3424615) (lf 1035927981128999046))) (node (node (lf 112709673787531) (lf 106114751766673) (lf 1612345848116297798) (lf 136352327729216)) (node (lf 14161207443) (lf 8120705081) (lf 991349) (lf 14161207443)) (node (lf 88521357582479) (lf 113812943986823) (lf 3309867) (lf 88521357582479)) (node (lf 3154485291) (lf 1728595) (lf 3391859) (lf 3154485291))) (node (node (lf 43432789794827) (lf 12148170899) (lf 57731273269289) (lf 43432789794827)) (node (lf 5838921751) (lf 1548459) (lf 136905574121656) (lf 5838921751)) (node (lf 106113677910173) (lf 13490512009) (lf 3522871) (lf 106113677910173)) (node (lf 11611234445) (lf 16443416787) (lf 3383707) (lf 11611234445)))) (node (node (node (lf 13355786375) (lf 96218744414351) (lf 1777753) (lf 117658213859356)) (node (lf 113811198828687) (lf 31339772698647) (lf 199018853187626) (lf 113811198828687)) (node (lf 1269787) (lf 11806492703664571351072) (lf 3187075) (lf 1269787)) (node (lf 10847144912192706764806) (lf 14832738445) (lf 3490127) (lf 10847144912192706764806))) (node (node (lf 5033517067) (lf 62126769446953) (lf 14832795852) (lf 105565330604086)) (node (lf 1204243) (lf 3825655861) (lf 132506789224625) (lf 1204243)) (node (lf 8117414157133615939732) (lf 1630279) (lf 3440927) (lf 8117414157133615939732)) (node (lf 3825606697) (lf 44535523123217) (lf 3211625) (lf 3825606697))) (node (node (lf 95118293082253) (lf 132504104607913) (lf 128108608413863) (lf 131955220676686)) (node (lf 7748434236364146507923) (lf 136902151184567) (lf 136905641074869) (lf 7748434236364146507923)) (node (lf 87421510402190) (lf 127007486173319) (lf 3457327) (lf 87421510402190)) (node (lf 96218878664843) (lf 5839151123) (lf 3375481) (lf 96218878664843))) (node (node (lf 81605370723237347941498886) (lf 3825639475) (lf 13282196222757367775272) (lf 81605370723237347941498886)) (node (lf 30238650327047) (lf 103366039781530) (lf 7852630109) (lf 30238650327047)) (node (lf 105563922088080) (lf 15638012041) (lf 3440961) (lf 105563922088080)) (node (lf 15906250925) (lf 14832803989) (lf 3506559) (lf 15906250925)))) (node (node (node (lf 11208417415) (lf 96768768655502) (lf 136903762043093) (lf 136349911810076)) (node (lf 7600842271574581174410) (lf 1396146674501730326) (lf 925805) (lf 7600842271574581174410)) (node (lf 2080595979) (lf 106115557105825) (lf 3293443) (lf 2080595979)) (node (lf 127005875314855) (lf 44535523139655) (lf 3490135) (lf 127005875314855))) (node (node (lf 11476787339) (lf 97318524526737) (lf 778319) (lf 126456051843126)) (node (lf 3422773267) (lf 66524816023607) (lf 132506722107568) (lf 3422773267)) (node (lf 18144022454287) (lf 47834057990151) (lf 3178789) (lf 18144022454287)) (node (lf 12416524455) (lf 114912858316945) (lf 3457387) (lf 12416524455))) (node (node (lf 17043571204107) (lf 8855234388183685070992) (lf 127558852591782) (lf 136353804124246)) (node (lf 1237015) (lf 864792845495992488) (lf 66528306077785) (lf 1237015)) (node (lf 35736342749213) (lf 1035945575462789254) (lf 3162419) (lf 35736342749213)) (node (lf 1417261) (lf 14363033811) (lf 3506553) (lf 1417261))) (node (node (lf 87420906365063) (lf 12685058227) (lf 132506789404841) (lf 87420906365063)) (node (lf 100615985488019) (lf 4362575901) (lf 1711438234930479164) (lf 100615985488019)) (node (lf 1482921) (lf 113813212455051) (lf 3547567) (lf 1482921)) (node (lf 1433647) (lf 48934106488855) (lf 95667175669776) (lf 1433647))))) (node (node (node (node (lf 1204363) (lf 1360113478899417126) (lf 119311441748119) (lf 126453501706256)) (node (lf 113811198713999) (lf 16443187381) (lf 1117024664621465800) (lf 113811198713999)) (node (lf 118209782210711) (lf 12685058205) (lf 1056889) (lf 118209782210711)) (node (lf 56628003282983) (lf 14027432139) (lf 3162439) (lf 56628003282983))) (node (node (lf 109962438246537) (lf 26941189333009) (lf 1558297154291384394) (lf 1294366)) (node (lf 97316511015053) (lf 100617327796375) (lf 15906472108) (lf 97316511015053)) (node (lf 10537361555) (lf 106115489988768) (lf 3514795) (lf 10537361555)) (node (lf 819750800968704134) (lf 114912858267791) (lf 3318163) (lf 819750800968704134))) (node (node (lf 7453250302387237781643) (lf 106114751783057) (lf 843875) (lf 1572928)) (node (lf 14161191059) (lf 66524816023605) (lf 203417436438578) (lf 14161191059)) (node (lf 10551960965571011592206) (lf 12027736550504451858438) (lf 3162407) (lf 10551960965571011592206)) (node (lf 15637881001) (lf 132505178546321) (lf 3457393) (lf 15637881001))) (node (node (lf 43432789811215) (lf 1378131176279400466) (lf 62129454243881) (lf 136354877866086)) (node (lf 3691241495) (lf 12685041835) (lf 13872528070709319761976) (lf 3691241495)) (node (lf 4362346525) (lf 14027399367) (lf 3424567) (lf 4362346525)) (node (lf 7315267629) (lf 6241853525) (lf 3416479) (lf 7315267629)))) (node (node (node (lf 4764852231) (lf 97318524510375) (lf 118761685926038) (lf 100066027552796)) (node (lf 96217938911367) (lf 9002857885867424759956) (lf 7315677259) (lf 96217938911367)) (node (lf 963870386419851410) (lf 1581121) (lf 8658034753) (lf 963870386419851410)) (node (lf 56628003266567) (lf 14832771277) (lf 3408207) (lf 56628003266567))) (node (node (lf 5033287691) (lf 62125695688721) (lf 761941) (lf 105564793733166)) (node (lf 114910844559501) (lf 100617260679318) (lf 13577380161132188794928) (lf 114910844559501)) (node (lf 711654513434574986) (lf 1745097) (lf 3244315) (lf 711654513434574986)) (node (lf 1035927981531652230) (lf 114363102445710) (lf 3457383) (lf 1035927981531652230))) (node (node (lf 95118293049483) (lf 132504104607917) (lf 1612345848116297766) (lf 117661569302606)) (node (lf 12013756563) (lf 106115288719541) (lf 8121131061) (lf 12013756563)) (node (lf 87971601793174) (lf 127008023060679) (lf 3359023) (lf 87971601793174)) (node (lf 3154468875) (lf 5839167571) (lf 3424627) (lf 3154468875))) (node (node (lf 25840603750407) (lf 12282388627) (lf 66528037642313) (lf 25840603750407)) (node (lf 30238650327059) (lf 1466539) (lf 136905573990584) (lf 30238650327059)) (node (lf 106113677910161) (lf 14564335817) (lf 3350935) (lf 106113677910161)) (node (lf 15906218155) (lf 14832836821) (lf 3408255) (lf 15906218155)))) (node (node (node (lf 10134610055) (lf 792729753094504590) (lf 66526426882133) (lf 1277980)) (node (lf 6420178585566483398790) (lf 30239992635415) (lf 199018852991018) (lf 6420178585566483398790)) (node (lf 2080612379) (lf 11806492703664571285536) (lf 3195139) (lf 2080612379)) (node (lf 100617059377319) (lf 15906480269) (lf 3359063) (lf 100617059377319))) (node (node (lf 9597722763) (lf 62126769446929) (lf 14832795804) (lf 113261912113206)) (node (lf 1812127763) (lf 66524279136309) (lf 132506990739664) (lf 1812127763)) (node (lf 8117414157133615939724) (lf 47834058006599) (lf 3473695) (lf 8117414157133615939724)) (node (lf 7046832169) (lf 62127843434513) (lf 3309929) (lf 7046832169))) (node (node (lf 112711552966797) (lf 132503030800529) (lf 15571148998) (lf 136353267253326)) (node (lf 99516339626131) (lf 136901614297257) (lf 16645005524) (lf 99516339626131)) (node (lf 1318945) (lf 127008023044231) (lf 3506479) (lf 1318945)) (node (lf 11611234443) (lf 5839151123) (lf 3408249) (lf 11611234443))) (node (node (lf 87420906365067) (lf 4094074931) (lf 13282196226605859799080) (lf 87420906365067)) (node (lf 47830836371463) (lf 1548349) (lf 7852630077) (lf 47830836371463)) (node (lf 105563922071696) (lf 1663051) (lf 3473729) (lf 105563922071696)) (node (lf 15906349229) (lf 16443416725) (lf 3539327) (lf 15906349229)))) (node (node (node (lf 13355901063) (lf 96218677297294) (lf 136903762043081) (lf 100066161770526)) (node (lf 7600842271574581174406) (lf 1396146124410372118) (lf 893005) (lf 7600842271574581174406)) (node (lf 10404098780955983101962) (lf 106115288670369) (lf 3326211) (lf 10404098780955983101962)) (node (lf 100617059360903) (lf 12322848423588720623686) (lf 3359067) (lf 100617059360903))) (node (node (lf 13624270987) (lf 132503030849709) (lf 778271) (lf 131953610063926)) (node (lf 5570256915) (lf 3825655849) (lf 1085497268139327664) (lf 5570256915)) (node (lf 17044242358287) (lf 56630151012359) (lf 3195173) (lf 17044242358287)) (node (lf 15637749927) (lf 132505178595529) (lf 3539307) (lf 15637749927))) (node (node (lf 25839664226315) (lf 8855301943827363070096) (lf 15503769766) (lf 1884262)) (node (lf 2080563219) (lf 1116998273120780468) (lf 66528305946681) (lf 2080563219)) (node (lf 2214846481) (lf 5973286983) (lf 3277107) (lf 2214846481)) (node (lf 3288703019) (lf 117661972979858) (lf 3187075) (lf 3288703019))) (node (node (lf 96216999387271) (lf 12148170901) (lf 136904835915977) (lf 96216999387271)) (node (lf 118208171532435) (lf 4094009373) (lf 1711438234930348092) (lf 118208171532435)) (node (lf 1482925) (lf 13691871370) (lf 3178821) (lf 1482925)) (node (lf 26941189349415) (lf 12617996333166656897094) (lf 100065222246416) (lf 26941189349415))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19ae302822f0c61 0x19b611782370c5d 0x19b42fe822d0c01 0x19b61b783328bfb) (w 0x19be1d883670759 0x14c2338c3350899 0x504298c5710bda 0x16b42ed85528ce7)) (q (w 0x197c23186628ceb 0x19e62f685708cef 0x15e22bdc5290af5 0x15e629c83190a4e) (w 0x15d42ecc5db0bb1 0x19f618c84e30cf7 0x13822a7c5ed0a9d 0x17ac282467f88c6))) (q (q (w 0x17b42ea452b8a56 0x1a0e2f685ea8d03 0x114c342c5250b5d 0x1a0e34185d48d0f) (w 0x1a2e33f86898a0a 0x1232340c6810ac5 0xe1c336468d837e 0x170a348c3af0d1f)) (q (w 0x1a562f586938bda 0xcca34bc32d06fd 0xcca34cc3bd0782 0x149c2ee469b86fa) (w 0x14ee294853a8bbb 0xc6234ec18d040d 0x17d4282469f845a 0x1a8e29c85270d43)))) (q (q (q (w 0x1a962aa85c90a6d 0xeba353c3350761 0x10ec32c46a9866a 0x1a4634883b08d57) (w 0x1812356c43f0c4d 0x177c2ae46af82c6 0x1ac608381548abb 0x1ace1dd837d0751)) (q (w 0x1ad625e83910971 0x8a611484710959 0x1ade1b3836f0821 0xd9c1ad83bb0665) (w 0x1aee23c84b88d73 0x1162347c3e90d1d 0x192423c86bd8342 0x1934325862f0c6a))) (q (q (w 0x1b0604a81508d7f 0xca2361c5c90b25 0x16a42ca46c584aa 0x148e29185668b2b) (w 0x159e2f285e70ae5 0x16122b9c5ed0b3d 0x16162a2832b0a42 0x14122cfc3510751)) (q (w 0x14942aa45f18be2 0x1b262bb820b0d8f 0x1b2e004808b0ca1 0x1944366c0950c61) (w 0x158e2f685628d9f 0x1392368c6810539 0x158c2b845dd8bba 0x149c2b546d3853a))))) (q (q (q (q (w 0x166a36ac539053a 0x1b5e29a859b8bb6 0x17b42cb46d98806 0x14d236dc5d50b2f) (w 0x17242f946dd8a46 0x82c2aac5050aaa 0x14a629485588dbf 0x16422acc5dd0b39)) (q (w 0x75410d45dd8b36 0x1b860d082ae83ab 0x14e2371c5e70bc9 0xaf433145278a4e) (w 0x1b9631d86470a73 0x1b9e18082410301 0x1ba6096808b02a1 0xcaa375c0950435))) (q (q (w 0x14842a246ed8afe 0x2240a8452182f2 0x1bbe0ec80088a8b 0x22c00446f18c62) (w 0x4b404481548de7 0x1bce37986428deb 0x4b437bc12b0011 0x1bee04a81548df3)) (q (w 0x168237ec2490645 0x1c062cc86ff8bce 0xd441d747038852 0x1c1e28386628e0b) (w 0x25a384c24f064d 0x25e1d783a9007e 0x87a36cc6d90289 0x19e42f5470b8342)))) (q (q (q (w 0xbf42f5c505062e 0x1c360ec821e8cf3 0x185a2bcc5790289 0x76410d470f822e) (w 0x512389c08d0e23 0x103a38ac20b0d4a 0xdc4245471787b6 0x87238cc4bb0972)) (q (w 0x17d238dc1970482 0x1a8c0a245f58b52 0x1c7e13782aa8e3b 0x1c861b783730979) (w 0xec41b783870795 0x14942e34723875e 0x1c9e21986168e4b 0xb7a394c355075d))) (q (q (w 0xb8216fc2e302fa 0xc62171c17b02fe 0x1b2418c472b8456 0x173a364c5030456) (w 0xe1c1bf45cf8bb6 0x1cbe1d783b10e5b 0x12e22e5c5ed0b95 0xe4425345ed8936)) (q (w 0x96a398c4bd0972 0xd4c011425b8382 0x13fc2b383148e67 0x1cd62f385648acf) (w 0xddc35347378b9a 0x1ce621e86508d4f 0x14f439dc5df0a25 0x73c39ec1790002)))))) (q (q (q (q (q (w 0x1334316473f839a 0x17362f385cc8e83 0x198a2e5c5cb0ba9 0x1d1631d87438586) (w 0x144e28a85130001 0x171228ac36706b9 0x133426345c58dc6 0xa7434084e68e8f)) (q (w 0xec428a83ac8d03 0x1d261df83328a2b 0x13fa3a5c18d0419 0x3740aa474d899a) (w 0x1d460c684528e9f 0x15a23a9c09102a5 0xaf418c47558a4a 0x1636349858c8eaf))) (q (q (w 0x14962e385250aed 0x16f22e3c2bd0c41 0x7c410d45bd8b92 0x6ec10d469383d6) (w 0xa643aa85ae8eb3 0x179c2dd45af88a6 0x1d5616983228b77 0x1ce41cd80910d95)) (q (w 0x1d76230844c8eb7 0x18ce319822b0c11 0x18ca3afc1fd045a 0x127428046338bfa) (w 0x1d8613082aa8a03 0x103c3b1c36906b5 0x127425747658826 0x16b62ed85ac8ecf)))) (q (q (q (w 0xaaa2edc67508a5 0xec23b4c1ab037a 0x1b44271476b86a2 0x7401084128da3) (w 0x1dbe1f783328edb 0xea23b8c0950759 0x24437947738692 0x5fc12f46f38c86)) (q (w 0x1a3e34784108eeb 0x12dc25d81c30915 0x1de61a984128eef 0x1dee26185cb09c9) (w 0xb922d0c7350b41 0x2441d8473582f6 0x13cc14384d88efb 0x106c272477f89d6))) (q (q (w 0x111c3244781899a 0x118426584ea8f07 0x170c2f184ad09f6 0x71c24447858a06) (w 0x125a3c3c4eb09de 0x2541d847898b7a 0x1da63b482ae8f17 0x1e361948283064d)) (q (w 0xcac000873b0afd 0xc940e082e08aff 0x1dc0a8473b864e 0x1e4623084ec8f1f) (w 0x4422c2c58502f1 0xda41ac4793819a 0x10dc19884388f2b 0x10e602183b0886f))))) (q (q (q (q (w 0x5023cbc0650bfd 0x13923ccc44301d2 0x1334341c5050d06 0x1e7637f85ee8f37) (w 0x5123cfc505084e 0xc5236ec29b0dba 0x129a3d0c50b05fa 0x127424947a38726)) (q (w 0x541b680248f4b 0x12f21b6c1c5002b 0xf3c2bf47a788f2 0x118425e43cf87aa) (w 0xb3418c84e70442 0xde408b842a87ab 0x1eae1a884128f53 0x25a3acc759043d))) (q (q (w 0xeb204bc3af0032 0x5123d6c0430076 0x11a3d7c4010dae 0x11f422c47b18092) (w 0x1a8c0a047b3833a 0x14142fa859c8d47 0x1ed62f785048beb 0x14142f285e70bdd)) (q (w 0x5522f3c4fb0bcb 0x22c1d845ef8116 0x16762d4859c8f6f 0x15b23dcc15702a1) (w 0xa6c2fb856d8afa 0x6c1d4457d8a0a 0x17cc28247bb875a 0x13ca2e4c5c90be7)))) (q (q (q (w 0x105420647bd882a 0xea43dd835c8f7f 0x8400f82ac8f83 0xaac00e81aa8f87) (w 0x3e40a047c58552 0x1a5634a85048f8f 0x120422c81bd09e5 0x1f2e0ce84588f93)) (q (w 0x841ac47cd8902 0x117a3e7c45708b2 0x1a3422f47d186aa 0x11e4275468d88ae) (w 0x1f560df84888fa7 0x11da2c1c5830655 0x6ce22684530366 0x164a2d1c5a90b45))) (q (q (w 0x1e7421445938b92 0xd4420645a98a0a 0x1e7623c84b68b93 0x13ba033c0670e39) (w 0xc3c31947d785aa 0x1d6e3ad86ac8c67 0x8a233fc50d0cfd 0x142c33c42298a1a)) (q (w 0x147628e80008cf3 0x228fc51f0001 0x146400045178a2e 0x628d80008a33) (w 0x5e228dc53d02f1 0x15040bc453d8a7e 0x5e62a181788a7f 0x1412195c5810655))))))) (q (q (q (q (q (q (w 0x177c2c345058bee 0x150e2ef85468a83 0x145a2a3c5df0a95 0x178429e45178bc2) (w 0x14662e985188a7b 0x229fc5d30a7d 0x170419540018b82 0x14762d3851c8657)) (q (w 0x147a2a5c5a70b05 0x110c3e3451f8ade 0x106420b854a8adf 0x160619a83a88833) (w 0x10b4202813f0749 0x17cc37f859b0d86 0x12f209fc7b50be2 0x129c0fa817b0916))) (q (q (w 0x1ed22c3c7770b07 0xde43cf45a78dfe 0x174e29585708b83 0x10022efc695095d) (w 0xe922f0c4e50db6 0xfc1bf45dd8bba 0x1b6e1d783a90bef 0x12dc25e81f5094d)) (q (w 0x1f1e17d85208f3f 0x12aa3ecc30d064d 0x10cc3d444ab8d2a 0x1f762e983188fb7) (w 0x76a2c9c5930741 0x171427e47df807a 0xc6433d84e68fc3 0x177e24e85de8cf7)))) (q (q (q (w 0xc9a3f1c1bb0551 0x3fc00447e585ee 0x178607685e08fcf 0x109c261848f09f5) (w 0xd741d7448f8dc6 0x223f4c03f0006 0xb0c2f047eb8032 0x1fb62e684c28bc3)) (q (w 0x1fbe29e85b508e5 0x54a3f8c07d02a5 0x7c412e47f38206 0xc923fac329064a) (w 0x98426247f785ee 0x1fee18183268ff3 0x162c1a247fd849e 0x11e43e747ff8a3e))) (q (q (w 0x200e1e6840e9003 0x149618c85250961 0x10a2402c2d509e5 0x11ca403c1170866) (w 0x127427d48098372 0x103406683e09017 0x964193480d8822 0x20461a78456901f)) (q (w 0x1392409c2590979 0x99a404c4e11012 0x5c419342938526 0x205e29085b8902b) (w 0x116240cc4cd1015 0xc6240dc45f06d6 0x33c155481d8ae2 0x207e19d83fe819f))))) (q (q (q (q (w 0xd3e197834f1019 0x11ee196847b0f3d 0x69a410c2d50645 0x208e22c84570042) (w 0xcca412c4830665 0x115a413c41f083a 0x11fc408482988fe 0x115c1b487ce9023)) (q (w 0xfbc1c7866c9057 0xcbc241877e8cdb 0x20be26c84ee905b 0x20c619783710efd) (w 0x151e28d854703a1 0x20ce2f885cf0985 0x114241ac26f055d 0xa2c26c483788c2))) (q (q (w 0x207e1e9881e9073 0x94425f45f58bea 0xdbc23d44bf8946 0x20ee073814088f7) (w 0x42a41ec3030645 0xddc2c0483f8006 0x2140b581508b03 0xffc2c084269083)) (q (w 0x115a2b9c5970ae6 0x2140a8458186a2 0x211626a84ee9087 0x6aa423c3ed0665) (w 0x1312424c48508f2 0x2032425c4d304c6 0x113a426c32f0692 0x5120c4c46b0312)))) (q (q (q (w 0xf4c2b9446b81f2 0x213e00c81a68ae7 0xc8c23082210959 0xb54192485189da) (w 0x1dbe1c4876e90a7 0x12da42ac36b0751 0x11e42cf88578716 0xeec3a448598776)) (q (w 0x1dce1df877290b7 0xd442cf85f7075d 0xec402181508bef 0x217e1a486da90bb) (w 0x1e7a2c1c38b0b05 0x160c3bb485790ae 0x139e34484e68b07 0x1f42430c55f04cd))) (q (q (w 0xfa41f04863834a 0x104406685c890cb 0x3243d5486786a2 0xdcc346486981a2) (w 0x16742e8486b88ae 0x21b626584c68ba3 0x69a414c34b1051 0xe2c1d4486f8376)) (q (w 0x21ce1e9840090e3 0x1eba1ffc3d307fd 0x53a3d7c0e907a6 0x1c04202487581fa) (w 0x1fb42cc4701884e 0x21de23c84568fdb 0x136243cc2db09e5 0x21f6276887b87e2)))))) (q (q (q (q (q (w 0x108a43fc28b09d9 0xba4154488187d2 0x221606680089107 0xd4c2084887803a) (w 0x222e16686409113 0xef61d883bd06fd 0xd4c20883e90d21 0xbe418a488d8ef2)) (q (w 0x89428d42c7858e 0x47428e488f8446 0x8940bc48918236 0x72427948938446) (w 0x21ba00ac01506da 0x86a1b6c0190426 0x8fc10d486f8496 0x225e04683b0912b))) (q (q (w 0x22663ac81ad043d 0x1c0e1ff83d30e05 0x1b6244dc021043d 0x92c10e46d981d2) (w 0x227e0cc8458913b 0x177619d85dd103d 0x4d23ecc24d0fb1 0x19ea09ac0d7024e)) (q (w 0x6b233dc22d08c6 0x5bc194481f837e 0x228e0cc82189143 0x50a452c0070221) (w 0x22a608b88a7887e 0x13c2455c3bf0751 0xa0413848ad8996 0x130c39b829c915f)))) (q (q (q (w 0x13ac27984cb0562 0x103444384108e6f 0x11840c18680910f 0x86a340c45708be) (w 0x172c26148b1896a 0x14a410445cb8cfe 0x1ab404a87388cff 0x60c36983189167)) (q (w 0xaec389821f0442 0x3fc31d80090de2 0x140c06e8107020a 0x1ce445986ad03fa) (w 0x22d643284108da7 0x2445bc3530ef2 0x22e60aa812b025a 0x1ab40ab86ab0da6))) (q (q (w 0x1b4e32387391166 0x4b435581050011 0x1ab40a981510256 0xd3c1be83ca9177) (w 0xd44391878b075e 0x1bc438988990492 0x41c08280ff0012 0x1b4c0b7873903fa)) (q (w 0x1aac35688b31176 0x22cc35686ab1172 0x32c00446d38e72 0x1cb639683ae9167) (w 0x1a3c1d748b98f16 0x22fe0f0873c917b 0xab2460c3230c8d 0xd443c548c38342))))) (q (q (q (q (w 0x86c0de8045035a 0x22623c5c095043a 0x22c42e48c583b2 0x117c0df81a690bb) (w 0x1b2c45d48c788ae 0xe6c355810501fe 0x1d6a45dc6ad0e72 0x22ec0a9814f0256)) (q (w 0xaec31d48bb8d5a 0x232e1e186049193 0x2336116822b0cc2 0x53a3f9c0910fe5) (w 0xd4422f48cf81fe 0x234e24484ec91a3 0x191a46ac351118d 0x1ab4335822d02de))) (q (q (w 0x235e36986311176 0x61e0c781870e79 0x1ab446cc12d0011 0x52444686ad0256) (w 0x1b4246dc8bb0d5a 0x198c3a18677099a 0x18c40c684490a06 0xddc1d546d18da6)) (q (w 0x1e941d9840911bb 0x127422387670f0a 0x1c942de87858a06 0x1b4446b85690ac6) (w 0x37435681070c76 0x82c031873e91bf 0x170c3c248e1840e 0x23842a8854f0b76)))) (q (q (q (w 0x18c40c688d704ca 0x41c31d86d10da6 0x5bc30280dd0d5a 0xafc15a82bb0c8e) (w 0x63446f829d053e 0x1ab406e81070c76 0x55436986311176 0x1b4646d86ad0e4e)) (q (w 0x1e1646d81550d59 0x118426587e10959 0x1b423f0c4f309de 0xc64368c64702da) (w 0x140c14e85630ae2 0x63446b88bb02ae 0x18c446d86b10c76 0x235e35680dd0da6))) (q (q (w 0x22ec46b82bb0da1 0x1ab446d86b10c76 0x1b4635688db02aa 0x131a1c7c38f0795) (w 0x14a410343cb8b9a 0x1ac408288c691af 0x1b4c1a886ad11b6 0x18c246fc6d10cbe)) (q (w 0x1a3c3d548e18da6 0xd443b583af11be 0x1eaa347c6d10cbe 0x1b461a8876b117a) (w 0x1ace1d786b30e91 0xccc3a4c37d0759 0x1acc1a883490d72 0x1ae6127883c8d67)))))))) (q (q (q (q (q (q (q (w 0x121427784d50302 0xac415d86470e86 0x113c3428569053a 0x235432f818d088e) (w 0x1ac431d86d308c2 0x1acc06e88e111b6 0x1e1408280ff0012 0x22f634786610d5a)) (q (w 0x237e15884f30e85 0x15a4342844708a5 0x197c19a818d053a 0x23841f685c9081a) (w 0x3fc00486b301ba 0x22f446f868f0cc2 0x1ac431d8785020a 0x1172471c8db0d5a))) (q (q (w 0x60c0c6865f06a2 0x133426148e591c2 0x114c19a840d079a 0x238c2758663088e) (w 0x15942e685690d0a 0x237c06e88e5053a 0x235432f863b117a 0x236c3588785020a)) (q (w 0x139245ec6d30d5a 0xa742b185d5099a 0x3744708503031a 0x107433182c3082a) (w 0x236c358863b0d66 0x1ab408280ff0012 0x1a3c3308785117a 0x1a3c46a865e8d1f)))) (q (q (q (w 0x41446d86b10da6 0x82a347c6ad0f0a 0x1a3c39c46b380d2 0x103c00d87628d1f) (w 0x6c22f47638826 0x1d6c34747858032 0x6342ed874a8eb7 0xcb435b885e8bb7)) (q (w 0x88411588c08d6f 0x16c415885290416 0x63419a84530b5e 0x9bc069863b0826) (w 0x53402d826105d2 0x21430288e11176 0x16be356868f0e72 0x13f424284cd0cc5))) (q (q (w 0xc04181849b0302 0x198432384bd0976 0x82c110822f0456 0xbd429486e305ee) (w 0x114c0e585b10b56 0x140c19a83a70bb6 0x181445d814b00b6 0x1ab43478739010a)) (q (w 0x140e470818d0b5e 0x19841dd88710975 0x16ae4708221045e 0xac41a180eb0539) (w 0x198c37684ed0a82 0x1334268846106c2 0x130c229844f0996 0x154c2e685230b5a))))) (q (q (q (q (w 0xe042d5820b0aa2 0x10441e683e90666 0x18ec0c685030826 0x1adc22385af0ed2) (w 0x1b4c47086050cbe 0x22ec0a6805b07f6 0x1ce404880850736 0x23443ad86ad0d1e)) (q (w 0xa4446340eb8e72 0x1ce404883510da6 0x108a268c68f0d5a 0x1b2432382d50d6e) (w 0x134431d82ab0562 0x1eac43383e901a6 0x240c1805b02ae 0x534048808b01d6))) (q (q (w 0x21430288e11176 0x108e356868f0e72 0x108c0d7826f0ed1 0x22c07580090da6) (w 0x22ec356814d0122 0x22075c68f0e72 0x117a0d7c10301fa 0xc4524423803e)) (q (w 0xaa408188b289a3 0x3ac3554503855a 0x16ae0c6865e81d7 0xefc3cf836b075d) (w 0x16be23c8458877f 0xd721c4c38906fd 0x127427e45db86d6 0x1aae1b4835c8d1f)))) (q (q (q (w 0x87a356c12302a1 0x111c26246b785e6 0x1a403985fa8d93 0x188c03286028da7) (w 0xcec1d146d38da6 0x1d2e1db84b08e73 0x1c722aac5550419 0x63436f475b80e6)) (q (w 0x16ae2d5863a8dbf 0x234a3cfc2fd0c2d 0x1cc310487182fa 0x14742a648a58c86) (w 0x8ec0c041d183a2 0xec3f5454d8482 0xbd23f5c21b0432 0x74c0c048bb84e2))) (q (q (w 0x230615082f4917b 0x862469c08f0011 0x22446948db85da 0xd6640d835891a7) (w 0x237e324833b0c89 0xe7a470c33508bd 0x48446748e386f2 0x233e09588ce91cb)) (q (w 0x1db63b680211169 0xaba473c5ed0929 0x13a42c048e9833e 0x1f4004486790ce) (w 0x6c0aa48eb80ee 0x22d420948ed820a 0x23be13d82f4916b 0x22ea478c1db05e9)))))) (q (q (q (q (q (w 0x18f2479c2f50196 0xc0419248f5888e 0x23e613682f491ef 0xca202cc39500b1) (w 0x7410e439585b6 0x8fc0c048fb802e 0x1f5247fc24511fb 0x240627684ef06e6)) (q (w 0xfc419787d509e5 0x12b2481c90109b2 0x2e4149490588c6 0xde42c9429384ea) (w 0xf0c0b94593887a 0x24262238628920f 0xcca215c3790855 0x241c25d43c7878e))) (q (q (w 0x142424e84aa9217 0x24361b9848c8957 0x1782487c48108b1 0xb5441e45e18836) (w 0x244e28586469223 0x17ca48ac2d50551 0x1c02343c4470d0e 0x84443470187a6)) (q (w 0x106c33149178006 0x246e16983289233 0x122248ec2a7043d 0x1962458c3711162) (w 0xf410c491f9232 0x248e18581809243 0x602490c9210439 0x602492c255049e)))) (q (q (q (w 0x1322493c2db05b2 0x17461e988730ba2 0x24a60e181bf0439 0x176e2ed88b1075d) (w 0x19ba1dfc32d077d 0x1cc2495c32d06fe 0x56441d492d890a 0x1c7e07e871e9077)) (q (w 0x552497c0890e21 0x4b40aa49318256 0x247a499c9310012 0x189a49ac41509e6) (w 0x1cc31b49378d5e 0x18e607486389273 0x12fa49bc9370c8d 0x14243b344bf878a))) (q (q (w 0x4d618381348ecf 0x14023a6c5070e99 0x10ec43945018a12 0x23a608488e890e7) (w 0x201a3d4c43d0f51 0x10f43ed4807887e 0xb1e28382c68fb7 0x17d2235c44308d5)) (q (w 0xc3c545f5887a 0x24ee0bd892c8f17 0x1e6a345c50d0d15 0x142c2b3479b8a0e) (w 0x159e21f87ae8a17 0x4fa221c4430db1 0x14243f0413f888a 0xf5628783d48db3))))) (q (q (q (q (w 0x27604e8003013d 0x27e08780050225 0x2132087c43b07fd 0x143440c4113883e) (w 0x170621e85c087ff 0x1772381c43b0e05 0x25445c45dd8882 0x1c0621d87008f5f)) (q (w 0x176a33dc5110cf5 0x10ec2b945db8eb2 0x146429680748ae7 0x43c266855880eb) (w 0x156627484b88a5b 0x113a3f0c05b0e9d 0x115440f4819888e 0xb3c191484d8042))) (q (q (w 0x24f619684a69173 0xaaa49fc4610e61 0xb3c0c0494184fa 0x25161d3845e9287) (w 0xab21adc35b0821 0x24f42454947802e 0x25260908874927b 0x1ebc4a5c92b06b9)) (q (w 0x253e0228514929b 0x206e22c881b0919 0x13b223ac81708e9 0x67c004495188f2) (w 0x1c9c38149538a06 0x18141db86508e07 0x13b414082aa92ab 0xd661ac845e92af)))) (q (q (q (w 0x552067c0fd019d 0x21cc32c495981fa 0x25761bc842c92b7 0x924afc3790931) (w 0xc040c0402586ea 0x24424b0c30306eb 0xfc441c4963849e 0x1214410880509da)) (q (w 0x21f4402483984aa 0x23c24b2c2d510fb 0x1d52478c0070192 0xecc3b3475584aa) (w 0x25a600f810c92cf 0x6024b5c1a11035 0x8ec41e496d84d2 0x25c61f684d892df))) (q (q (w 0x151a4b9c20f0645 0x1334320497583c2 0x130626087a492ef 0x25e616d82410645) (w 0x21524bdc0e910e5 0x138a42ac48906e2 0x17143b3497d88c6 0x9a417a45c58a02)) (q (w 0x94c4b6497f860e 0x12743154981849a 0x261609382f49307 0x25b41554987860a) (w 0x224c4c01d0336 0x106c439498b8076 0x251e00c8946931b 0x25fa4c7c26909b1))))))) (q (q (q (q (q (q (w 0x220c410497f8252 0xaaa4c8c1bf0386 0x264e13782f50192 0x1cc24c5c0171315) (w 0x404155493d927a 0x265e0d082a8932b 0x266601e80450759 0xaac156819d12d9)) (q (w 0x267617383229337 0x179628385e50e99 0x1d362238463089d 0x13b443dc87b09e5) (w 0x268616d8481133f 0x268e35085950749 0x2696329818d0c6d 0x1942411c4791045))) (q (q (w 0x39c31c49a786f2 0x26a60af86048c73 0x199a46bc8d70a09 0x12f24d5c641031a) (w 0x3e414e49ad8786 0x81c01688be935f 0x5bc19349b18416 0x26d611683169367)) (q (w 0x26de15d81610629 0x256a4dcc0730ca1 0x1a430249bb8b3a 0x1d7c2fe864a937b) (w 0x26fe0b086288ebf 0x254a3eec2bd0fb9 0xc9a4e0c92f0e3e 0x5fc39a49c3849a)))) (q (q (q (w 0x14241db85de8e6b 0x1a2634484e2938b 0x1f423e3c2f90f8d 0x440c947d18346) (w 0x1164494881a8327 0x272631c8624938f 0x272e16082b70a41 0x21024e6c4cd09c5)) (q (w 0x49c0044841824a 0x1ca60408728939f 0x1c424e8c08302a1 0x16f424a471180f2) (w 0x27563c2835893a7 0x275e049819f0439 0x243a091c1230f1d 0x7bc398478f8332))) (q (q (w 0x11842f6490f8d76 0xddc1d987708bdb 0x276602d821c8ee3 0x144a4edc183042d) (w 0x91c40a49dd81ea 0x9f413d86fc902b 0x207e00c881e93bf 0xe3e337838f0759)) (q (w 0x11da337c50d12f9 0x2786227845306c2 0x12ec39083930665 0x26b612c89ac93c7) (w 0xc924eec0ef13b9 0x1ac28e49e585b2 0xfbc4f149e780de 0x12f4251882493c7))))) (q (q (q (q (w 0xf141e348258976 0x23ec45943c5904a 0x68446182a91242 0x24041408902878f) (w 0x27a622384c891f7 0x27823e5c1c70f95 0x1d1a4f5c5210b72 0xc240c049ed87a6)) (q (w 0x8ac3ab49ef860e 0x27c619a845c8eaf 0x1a960a286a50419 0xeaa4f9c21d0c61) (w 0x8cc18c49f5866a 0x2343ac49f78572 0x27ee17e861293f3 0x27f60fb81f10d75))) (q (q (w 0x87a436c86d09dd 0x120422e49ff8126 0x280e03788909403 0x1982502c3f3131d) (w 0x95c25e4a078a12 0x86a504c3c3090a 0x187a505c1d3047a 0xaec44549399272)) (q (w 0x27c60c189f09117 0x254427983f1131d 0x1cc0a24a0d88f2 0x17aa508c0e9141f) (w 0x95c0c04a13845a 0xcec343425784a2 0xaf42ff4a15831a 0xbf430d4a178c16)))) (q (q (q (w 0x286e08b861a9433 0xab250ec53b1151 0x82c18c81830562 0x288623c84f2943f) (w 0x1f12511c11b0afd 0x4a44e74a2592da 0xc5434f8a18939f 0x143c11687dc9433)) (q (w 0x284e2888a12944f 0x47a514c98f09dd 0x13ca08fc5190a5e 0x127432a45198eba) (w 0x18dc15e86568a5f 0x12e40fb87308ebb 0xeae02d83aa9457 0x10b2516c1f70971))) (q (q (w 0x2062517c11d06f6 0x28742d24a31831a 0x5fc12e45a58fb6 0x56c30b47db82fa) (w 0x270e18189c2943b 0xc94191825902e5 0x26ce12689b29467 0xb4c0be81c310f9)) (q (w 0x1b1616986c4946b 0x4cc09b83f501b5 0x4de26a842081b7 0xc860b8824d0641) (w 0x4e21fac171101d 0x203e186832303e6 0x24ea190c30d0641 0xe2c25d4a3784aa)))))) (q (q (q (q (q (w 0xf0c12c85f70b3e 0x5c449183248b3f 0x5c43ec43218642 0x1f6602580b28bef) (w 0x11e443b84091009 0xb544ab887c9247 0x10441f4885a9473 0x25e3d58351012e)) (q (w 0xd44435834f0d19 0xda4491842090d7 0x21dc155880507e2 0xda6506847912a2) (w 0x248e16a89631449 0x28363e286b912d9 0x12241978373105d 0xb543e2826910fa))) (q (q (w 0x20e61698838905f 0x1042512c2e90645 0x167c04b4a3b86a2 0x6ec191409791a2) (w 0x1cc22cfc2a90f8a 0x5ec12a847d88fa 0x248e41c8922947b 0x1e5600f84090f29)) (q (w 0x208251fc4791009 0x1b22520c7db0516 0x13343474a43899a 0x291624e85e68d1f) (w 0x291e0ce81c308b1 0xfc61f884090841 0x108643e8a4109d9 0xc9a43ec1030fe1)))) (q (q (q (w 0x1c22516c24f145a 0xda4491430d861a 0x1ae44cd436985aa 0x960e480248e13) (w 0x1ce20e4c1fd0ebd 0x10f447147398882 0x10fe21f8a2e8ebf 0x255a091c16b0245)) (q (w 0x32c47848e385a2 0x23c60be89a08197 0x241234fc5110d3d 0xa0c4a0450d8a1a) (w 0x25062208a10920b 0x2852222c4450eb5 0x10f44d144418882 0x255e064898a8eb7))) (q (q (w 0x20c2215c43d0855 0x143c3ab436f86de 0x14b6283852c887b 0x1f7221dc43b0ba1) (w 0x14242ef45d18a1e 0xf1612883c48bbf 0xc8c4a382550355 0xaac17882e902aa)) (q (w 0x290c3324757855a 0x264441747dd8cd2 0x7cc12e48318842 0xc144a480db064e) (w 0x252616782d3024a 0x76a4c5c1ef0301 0x94c48d499183d2 0x18144e286509237))))) (q (q (q (q (w 0x259a4d0c1fd0cd6 0x178c2f485730e4a 0x19ac4d0872707fe 0x5bc2b9c66303fa) (w 0x19840b686591232 0x256c1e987ec8bd3 0x1fb6223865901ba 0x177632889a70bb9)) (q (w 0x1d5c15883d30ef5 0x19640fe84470fda 0x123a3bdc4cd0cbe 0x1c22247c6ff0b9a) (w 0x13944ad82b101ba 0xf4c24785d70b32 0x1dec26686590e4e 0x196448c866302da))) (q (q (w 0xf5c3ff45998bd2 0x1004201806f00d6 0x3a44a0846f028a 0x198c48c868b09c2) (w 0x141429d852b0baa 0x13340ab85f10b36 0x3a438e43d78cc6 0x26b4302446f82ae)) (q (w 0x175e03980650ca2 0x1334270846108de 0x198448f852b0baa 0x198c32c862707ae) (w 0x1a5425643d78b32 0x108424e866b08c2 0x7f416a83690cc2 0x11ba1b4c3d702de)))) (q (q (q (w 0x1e621ebc60500ca 0x149c1eb81710e1e 0x55c1b486270d42 0x1a5428643698cb2) (w 0x252419243d7893a 0x19840fe8573060a 0x108632c8369123e 0x54443a80770011)) (q (w 0x48c004446f90fa 0x21f437c846e8247 0x60416788f688df 0x10842b9c6c50ffa) (w 0x1a82210c36908de 0x189c48f80e91376 0x9bc4c3446f8cb2 0x198c39385e48b33))) (q (q (w 0x56e0ad88a88bd3 0x602210c42108dd 0xca40f88301146a 0x1084237c85305aa) (w 0xedc39c436986d2 0x1a2e12086308843 0x85c4a3814d0219 0xaa4156826f05ce)) (q (w 0x1a2c1918631032e 0x197a173c2d306d2 0x222eec6590bba 0x111c2e5468b84de) (w 0x198432f84cd07a6 0x25ac48f86630cb2 0x172e1b4863105ce 0x2582000c00110c1))))))))) (q (q (q (q (q (q (q (q (w 0x52c17a42e785ce 0x7bc10c821b0542 0x92416787190302 0x18c434ac7550dfa) (w 0x16c04385dc8d8b 0x28cc16781811416 0xda4362863102e6 0x177648f85cb0eaa)) (q (w 0xa842cc87eb05e9 0x6040f782190bba 0x1bf412482cf0e32 0xda42e587550c62) (w 0xb3c45e82188bbb 0x18c437e81a10492 0x172c2ee83690eaa 0x25840cb88828b97))) (q (q (w 0xb9e17385ca8bbb 0xc922e5c93d0e31 0x258411d82411286 0xb4c0c046c58482) (w 0x1e3419383290606 0xda417386310d8a 0x181450e862685cf 0x1b163c6818086d3)) (q (w 0x198432f83d70cc5 0x19ac33043d78442 0x178c34786608e73 0xc8c17b86630a56) (w 0x133433b86888d1f 0x1a3c33182b10cc2 0x56430b43d787ae 0x9a40cb81808d13)))) (q (q (q (w 0x1a3e4b782ab055a 0x1dee38980930011 0x14022a3c0350a8d 0x111431347998e4e) (w 0x13343938a448fdb 0x291c1e348618cc2 0x24f64b5891985a6 0x1984302866b1389)) (q (w 0x18124a0c1710ca2 0x8843288661138a 0x250e1828941064e 0xb4c4a185f70301) (w 0x21ac4a08325059e 0x21841eb82e7060a 0x218449e83d690c3 0x41c3ab43d78cc6))) (q (q (w 0x20cc20a88028eaf 0x111c3ab82b10d06 0x41c1eb865f099a 0x122a3abc17305ce) (w 0x12f42e584a310be 0xaba2e5c9071216 0x131c1308769122e 0x1e6c20a840f079a)) (q (w 0x37450682b1099a 0x1ed403285cd0e3a 0x1d5431886270c0a 0xb9c3ab830502da) (w 0x5123abc15707ae 0xaa406e81bf0bae 0x11122ebc2ab0f8a 0x1054328840f01ba))))) (q (q (q (q (w 0xac4169879b0b96 0x13141e682610bae 0x111c29385cd0986 0x197c35087b5099a) (w 0x5c40b786310c4e 0xb9c0ab875704b2 0x198c1eb857307ae 0x1054401848e8baf)) (q (w 0xac426686830f6a 0x123e08387090e4e 0x3743d480970ca1 0x185c35086a30b46) (w 0x123c313870f0e4e 0xb9c1eb85d702ae 0x162c1da8346891f 0x269c28f85930eb6))) (q (q (w 0x50c04b811d0ca2 0x14ec06e80df01ca 0x181428280650e3a 0x123c0b8816d0c4e) (w 0x112417383fb0c62 0x198c0ab83d70bae 0x1ff204bc3d70ae6 0xb4c0c089610d2a)) (q (w 0x37e12489c1059e 0x9242e580870e35 0x10ac328414381be 0x50c169c6a10b46) (w 0x1c9c313870f02e6 0xf5c173809701be 0xb9e18d85dc8287 0x1dec04c812905e9)))) (q (q (q (w 0x86c2cc819f0542 0x50c4c581710432 0x1d5437e88b90e32 0x25c06f824905ce) (w 0x37e1eb857307ae 0x24641e382cf1179 0x92406f81a10432 0x1f1204bc3d7012e)) (q (w 0x14c1cc40df8fc6 0xb3e13789948287 0x21d2173c2cd0cf5 0xecc4fa434782d6) (w 0x9bc08087688733 0xf5e17b82f4876b 0x190a247c08302ed 0x224358457392ba))) (q (q (w 0x166607e86fa8b27 0x1caa1fbc3f70271 0xfa41ad45cb8ba6 0x21ba1adc3e1065e) (w 0xf4c4f445d380f2 0x53c24781548baf 0x17763438648891f 0x1dda1adc35b0ec9)) (q (w 0x1b6c1d4832d0716 0x9140cb82188d07 0x1c2646f86428d2b 0x14521d4c85b0751) (w 0x257a38cc0430076 0xf0c1d7471b888e 0x97a3abc3350eab 0x70445e47658382)))))) (q (q (q (q (q (w 0x22da3bbc21d043e 0xfc1d7477b800a 0x15340ea81808f53 0xcd41e687be83ab) (w 0x1f6612887d88f7f 0x1f8e1a8888711a1 0x2722401c22d0959 0x4143f8485f81da)) (q (w 0x59c0b485f88fe3 0x218626881548bf3 0x14022e2c2370b89 0x11e4415486f85fa) (w 0x11640dd893a910f 0x208e41181bb88f2 0xec245bc2630e79 0xbf42e2490786fe))) (q (q (w 0x242e04881548b8b 0x3ac2954917820a 0x24663c682e08a57 0x279249ec9a90c4d) (w 0x3ac2d349418616 0x26dc07386728b4f 0xcbc21a467381d6 0x5a43024435865a)) (q (w 0x252612a83949287 0x1556075818d0aa9 0x602169c0eb05a5 0xc364a4830d1282) (w 0xe524a0c49d0cc1 0xde43d2495d8482 0x185c0ae862692cf 0x189a4d0c647130f)))) (q (q (q (w 0x5024d1c64702c2 0x191a4d4c0eb0daa 0x94c1ca49439286 0x190408b883a872b) (w 0x26de075861d0c5a 0x184e30988070c45 0x17fa2e2c3b70b89 0x11f24e0c607031a)) (q (w 0x5d406d447d82f6 0x27260cc8a00938b 0x27961ab81a308bd 0x27a60c680e70c51) (w 0x27d6332818d0c7d 0x17c21f9c3f30f0d 0x1b5450745f181d6 0x3ac2e846d581d6))) (q (q (w 0x16a607585a88ba3 0x22500c4cd0cad 0x23a615788e90202 0x5120a0c0eb0281) (w 0x3ac0a3414581d6 0x10a60758428828f 0x100a213c0eb084d 0x3ac202440381d6)) (q (w 0x10060758400880b 0xe82216c0eb0859 0x3ac1d143a181d6 0xe7e075839e8747) (w 0x1c721d2c0eb0749 0x3ac38a471d81d6 0x15e607585788e2b 0x1b7233cc0eb0cf1))))) (q (q (q (q (w 0x3ac3cd46dd81d6 0x15f6075857c8f37 0x1ed2282c0eb0a09 0x3ac35047b581d6) (w 0x17ce07585f28d43 0x1a8a2f0c0eb0bc1 0x3ac25546a381d6 0x1a1e07586868957)) (q (w 0x20ea419c0eb1065 0x3ac2f3483b81d6 0x179607585e48bcf 0x17aa2efc0eb0bbd) (w 0x3ac46b45eb81d6 0x1b7e07586de91af 0x289a033c0eb00cd 0x3ac5094a0d81d6))) (q (q (w 0x284e0758a449423 0x1a922f4c0eb0bd1 0x3ac27346a581d6 0x25e075809689cf) (w 0x17722e5c0eb0b95 0x3ac2b945dd81d6 0x3ae0758a0e8ae7 0x21ee4a8847910f5)) (q (w 0x211243cc48510f1 0x16742014a0f85b2 0x18e442f861e8807 0x110e0af84428c73) (w 0x101242fc15f0c01 0x640d646d78dae 0x14cc37f8428835b 0x86440f821a942b)))) (q (q (q (w 0x193c1e98612903f 0x28760c189e08c27 0xb72513c1d303f5 0x9ac4ca42dd850e) (w 0x1c5e080871684d7 0x211a444c1091111 0x120e27984ef0906 0x289a0a1c4a30285)) (q (w 0x13ca423c30900aa 0x9bc4c249958812 0xc003810c930b 0xf9405f857e944f) (w 0x440d888be87cb 0x82c10480b70062 0x14ec2948145114e 0x7d43d348bf84f2))) (q (q (w 0x6e423a41f58f3a 0xc6445f831688eb 0x14a450f43178af6 0x14ec282479d8af6) (w 0x287e37187b4917f 0xbd2517c57b0a09 0x148c4d74a338396 0x2340044a458a6a)) (q (w 0x8543974a4993fe 0x261618489849497 0xaaa526c58d0741 0x68422f4a4f85ae) (w 0x24ce0d1893294a3 0x16a2529c6b702a9 0xf4c21645a987a6 0x295e105863094ab))))))) (q (q (q (q (q (q (w 0x76c3ef8003129d 0x253e07684048fbf 0x18d252cc5a30855 0x14ac40e4a5b81da) (w 0x297603288a6903b 0x101252fc3d30851 0xac440e4a6187a6 0x18ec387867294c7)) (q (w 0xc52339c9130c8e 0xc4834a2f945e 0x170a532c8490042 0x29a62588a678a56) (w 0xd9e3e7836708ad 0x1002535c75d0c85 0x1c72200c41b01d2 0x1674202415f82be))) (q (q (w 0x287e50f84fc94db 0x1ed2537c22d1039 0x10fc51143cb8796 0x1bfc218842f085a) (w 0x1ed42e0833d066e 0xcf61e98379027e 0x2052217c073028d 0x1b0c2f9443f860a)) (q (w 0x288e1e184ba902b 0x21fa3c4c7890be5 0xb742794a718506 0xb6419142dd89d6) (w 0x29d62de85f294e7 0x287e24e8509143d 0x6b610d81ad0431 0x29de22786850be5)))) (q (q (q (w 0x27fa069c0d304e1 0x60c46d4a798346 0x1fbe0db87ee91b7 0x6b440f817b0e61) (w 0x29ee49d81ac903f 0x12dc11084610cf9 0xdb41d7467d8976 0xeba22dc45b06db)) (q (w 0xde43c44a7d810a 0x22fe45f88a68f13 0x10b22b9c3d30ae5 0x18dc53fc3d306f2) (w 0x2a0e53f86229503 0xf562b885d507a9 0x1a82542c2370bd5 0x2a1e19d84038806))) (q (q (w 0x264a2f3c4cd0bcd 0x7c40c0497392e6 0x2a2e110881c9513 0x97a546c7850e15) (w 0x764490821f00f2 0x16b420a8518951f 0xcec22385f1150e 0x2a1e14581808a33)) (q (w 0x19e2548c9130f69 0x29d424c415d82ba 0x244c40e86208cf3 0x2a4e166866294eb) (w 0x81a54ac2e10645 0x9144514207845a 0x2a661b98488952f 0x4ca526ca4d095d))))) (q (q (q (q (w 0x1cc1d24a9b824e 0x2a7e0328714953b 0x1b5e07c86d708d5 0x2892336c66d13c5) (w 0x201640282a30386 0x25c441785c90219 0x25bc35c8981013a 0x1f5c4028181107a)) (q (w 0xa8c00b826904de 0x102422f882e813b 0x6044b786b9021a 0x5c153826904de) (w 0x289204ec09d0546 0x2743ebc2a3146a 0x267c0e18920813b 0x201615382a304d2))) (q (q (w 0x183431185c50bf5 0x255425845c58c42 0x17140a285370e4a 0x116406d84610e4e) (w 0x8840f8866102ea 0x3741e3887b151e 0x23401b803b00b6 0x1e404489371226)) (q (w 0xcbc1b98a2881b7 0x7c6134899f0912 0x23f410c43738546 0x201406d83730963) (w 0xa9c151826904de 0x276044809d03b2 0x36e13486950961 0x18a21b9c2ef043d)))) (q (q (q (w 0x111448986250a32 0x175c32744b19226 0x260419445198ca6 0x14de0ab893d1346) (w 0x19622e2c4470cbd 0x1114328443b8876 0x8b43b3464f8c4e 0x173c39785188d2b)) (q (w 0x244c22f84b10be2 0x251c15380dd04c2 0x40c29b801f0212 0x18c2258c2a30d16) (w 0x251c15384b106e6 0x85a258c68b0546 0x21b210bc54d133a 0x159c29984150b9a))) (q (q (w 0x18141e98065028a 0x28944c086270cb2 0x42406e82610c62 0x12c410b81030a6e) (w 0xa8c153868b128e 0x260c256421784d2 0x7b40ed44b18c56 0x8b431041ed8166)) (q (w 0xf640c3454d8c56 0x1314264844f09a6 0x17cc2e68685088e 0x36c48986311522) (w 0x6040ee81d70d72 0x21ec23084850c52 0xa9c1348261133e 0x159e15182170052)))))) (q (q (q (q (q (w 0x432402c1d901b5 0x45c30c482f904e 0x2a4435185cd0d92 0x13bc26589a11226) (w 0x248c2b380dd04c2 0xa8c402826910f6 0x1b4a364c2a7042e 0x12d40a1871d06fa)) (q (w 0x268421b83c503f6 0x20bc19880530946 0xc06e826f0d92 0x6040eb89130ace) (w 0x248c318899f090a 0x220c10b880510f6 0x14e13482a70546 0x50e50283f7131d))) (q (q (w 0x20bc19883c51389 0x14c027814309de 0x248c0c082f11106 0x9bc4cf887b090a) (w 0xa8c402800304d2 0x256a029c2a7042e 0x3740a1c5f10b36 0x20144918913020e)) (q (w 0x21ec10b8053054e 0x7ee20a82a304d2 0x173c32c83d3098d 0x248c13089130be2) (w 0x14c08382a7100a 0x132c134887b042e 0x14e15181fb09de 0x9840fdc5c50875)))) (q (q (q (w 0x1c321fbc0dd078b 0x41c1e2443b8116 0x244c35043c581ba 0xbdc33586d8898f) (w 0x28d419186611282 0x544151816f03e2 0x85c21d812d0116 0x200a2b3c053054e)) (q (w 0x244c32386611282 0x244c29585c30d93 0x105427984610db3 0x105402982a30ace) (w 0x85c21d8631078a 0x1b6431843c5854e 0x1c0432c456788c2 0xddc2b3816d0e4e))) (q (q (w 0x159e096808b02a2 0x13c025891102ed 0x159c023404b83e6 0xcd40c081d70096) (w 0xf1422f84590f9a 0x9a404581510876 0x41c02982a701ba 0x7c2025c217025a)) (q (w 0xc15382a306b2 0x1f5c10b810700a6 0xf1623086c8809f 0x18c429585c3126a) (w 0x374489835903f6 0x12c02781070006 0xa8c153821700a6 0x22410f404b84c2))))) (q (q (q (q (w 0x85c153804b03b2 0x85c0ec891c8097 0xf82027c217013a 0x13c318409d87da) (w 0xa8c025853683f7 0x194450387ec87c3 0xf840fd804b01ba 0x27427741fb80a6)) (q (w 0x1e7c32343e190ca 0x159e4aa86608a6f 0x70c0f888d10219 0xc4cf82e90646) (w 0x85c02581fb00a6 0x9bc13482a3054e 0x7ee35186268097 0x14ac38e85c30961))) (q (q (w 0x170c1e2899e842f 0x9a415189130a56 0x14c027804b0c62 0xb5c242899e8097) (w 0xab44cd88fa80a7 0x9a40c082d700a6 0x24f454f40538096 0xa8e09d86050cd6)) (q (w 0x14ec34f81410c55 0xedc1d146c98af6 0x11d61b184748db3 0x25840e989270645) (w 0x7c397470d8436 0x1f5e176821a8f3f 0x106020870b0e31 0xeba204c4090d55)))) (q (q (q (w 0x1c8a1c3c3b1070e 0x1c5431346ab88aa 0x55c0a686610cd6 0x37416a819d0fea) (w 0xca20a6c05b0306 0x215238cc91b1512 0x25a34bc7d50d2e 0x28d40f840978e0e)) (q (w 0x7c616a88210b3e 0x60415481bf12c9 0xb5418182e90602 0x1c14086459f812e) (w 0x32c0b780a90162 0x10e400440cb84ba 0x5344c982f508aa 0x5fc12681e912ca))) (q (q (w 0xaa415581a50196 0x28d40f8846f05aa 0x299c25640cb9042 0x32c0258a3908c2) (w 0x25042cf88210442 0x281c31886610ca2 0x5240fd40cb812e 0x22e410782f5022a)) (q (w 0xaa40cb81810602 0x25bc347805301ba 0xb5423781570196 0xab2065c097140e) (w 0xb5448a810d8096 0x21dc23d83f0829b 0x1bf406f8a3f12a2 0x20e40c083011172)))))))) (q (q (q (q (q (q (q (w 0xb544b180530556 0x32e04b80cb00a7 0x14ec36481410c41 0x19242eb864481bf) (w 0x43608682a883f7 0x43212ec4850979 0xed20cdc19b05ae 0x4841a343b5800a)) (q (w 0xd1e28889b48243 0x1f021f8c5070f01 0xec02044398fd2 0x11ee04a894c8083) (w 0x1492284c5091425 0x143c33e45118a22 0x102600f84088a1f 0x21ea292c9130bb9))) (q (q (w 0x141c2f345dd82fe 0x10600180408a0f 0x18c22f3c4790e61 0xc6434f82210dd6) (w 0x171e2e3861e8cfb 0x8e2347c85b0979 0x208211cc53f0ab6 0x14fe04b891106ea)) (q (w 0x156e302866b0d65 0x25c16a88fb0f89 0x1ace0be89028cd7 0x19ae04b82d50cd6) (w 0x189c222815708dd 0x19ac156850301ba 0x18c404b82d50196 0x53404b4503940e)))) (q (q (q (w 0x185c18587188cd7 0xb540ab815910a6 0x189c151864f012e 0x9bc15580dd01fa) (w 0x19ac0c181a50012 0xe6c31886610a06 0x281c04b82d50196 0x25c0d0814c82b3)) (q (w 0xa8e54c84ec829b 0x240c14589730011 0x25c0a682d51202 0x5360ac866b033e) (w 0x240a0acc8150841 0xb5441845039482 0x25fc0b9464f812e 0x7644b781970302))) (q (q (w 0x434237814d0c9e 0x14fa327c09705aa 0x13c0cb82f5063a 0xb5408686f503b2) (w 0x534096809708de 0x434480864f0a06 0x7c2027c09705aa 0x14fa0a6c0970b3e)) (q (w 0x4340a68197048e 0x13e027809705aa 0x55c06580730b49 0x19ac0d0863108de) (w 0x29320a6c097009e 0x18144aa89a700d2 0x1984065839b02de 0x684318894108de))))) (q (q (q (q (w 0x67429f8221140e 0x7c604b804f0cd6 0xc842e189550ecd 0x53410586170a9e) (w 0x8840f8862700e6 0x68431886610a7e 0x13c3358183033a 0x25c16a80cb0736)) (q (w 0x13c0298096809f 0x14e4fe85e6809f 0x29da04bc22b0c09 0xf2a065c65f0b8a) (w 0x15409c414d87a6 0x227c0e188a280ab 0x140038098833b 0x19444a0878883e3))) (q (q (w 0x171c31642d5940e 0x192c15e86688643 0x25f4316446f8c7e 0x25541d045038c52) (w 0x18ac11b85fa8a7f 0x1b522cfc6210a9f 0x26e431345a581ce 0x193e524821e8bcf)) (q (w 0x16ca335c16b10f9 0x3e431446c98a82 0xfbc1f946d58c7a 0x976122825c87df) (w 0x1dca1f9c6330bd5 0x1c161a4885b0f52 0xb0407d80f30e79 0xbd413f813281e7)))) (q (q (q (w 0x1dce2a785ea8e33 0xe822f0c3d30bc1 0x28540a043a186f2 0x244c2d385728f03) (w 0x244c3b986208ae7 0xc541a3846e8b4f 0x11ac30747739226 0x175c33247a99152)) (q (w 0x13c30847c18cb6 0x1fa616182cd0c1e 0x114a3f6c09f01a9 0x23da3fac3410322) (w 0x6c4227480385b2 0xe443d341b18372 0x59c30b46bb8d76 0x20162dc847682cf))) (q (q (w 0xde448988df0eb5 0x15fe19f857e9043 0x217a417c4631461 0x13c32346af8d5e) (w 0x55c3f989a29063 0x11843384839809e 0x214e081890a8ce3 0x21561158065062d)) (q (w 0xab40e2826905c9 0x8e0278023055e 0x71633085c50f49 0x24da0f6c99103d9) (w 0xb9602781570fe6 0xcb41a683710db5 0x22aa36dc48906e3 0xc196834d06fe)))))) (q (q (q (q (q (w 0x12ec251837e869b 0x2072251c0030f76 0x275c318486d919a 0x60454584a310da) (w 0x244c1a6848b05a2 0x71c1588831009e 0x71c36d886305ca 0x1a5c086434d90c6)) (q (w 0x121a34bc0030336 0x29921b8c69706e2 0x251c0cf8021070e 0x247c1fb4487821a) (w 0x181a1fbc2ad0552 0x6fc1fb469790aa 0xdc4243892b0916 0x251c1a6800310c6))) (q (q (w 0x1d04281434d869a 0x724172881c86e3 0xac4418804f1226 0x8740e9876487ef) (w 0x18c4049819f13fe 0x1cba1fbc04f07ee 0xfdc00180930f86 0x140e2eb8606890f)) (q (w 0x132428181631211 0x175c31446db87a6 0x1d942eb86968ecb 0x12ba34bc9130db6) (w 0xddc3dd83b309ee 0x55c08a8a1114aa 0x53434b87f310a6 0x20c431986310cb2)))) (q (q (q (w 0x170c35085a30a0a 0x1ed42e687c10a56 0x218c0278913090e 0xaac00e82a8890f) (w 0xfde1fb848704c2 0x121e30480650c55 0x1a5e00180170f3d 0x189c19a8091120d)) (q (w 0x20c43028855021e 0x167428283bb0006 0x244c1fb82e50d42 0x1d841e546db809e) (w 0x172c1e984df0562 0x13c48986050cc6 0xb9434b88310db6 0xac443644df8cb2))) (q (q (w 0xb9426f88e3133e 0xd34418804f1226 0xe2c1bf42e58d2e 0x18c417287bb096e) (w 0xb961fb834d0006 0x1cbc00f8373055d 0xc1728093033e 0xabc0e3896c85cb)) (q (w 0x18cc40e42ad855a 0x198c33d8660869b 0x197c173866286e7 0xf0c41c891f0cc2) (w 0xb9e31882e51062 0x20c433182cd06e5 0xdce32f891f1072 0xfde32e897b0c59))))) (q (q (q (q (w 0xf521b9c3730c61 0x244c41c891f0a56 0xdcc3318831009e 0x247c0a142e785ce) (w 0x8c06e804f1226 0xb9c1aa8081034a 0xb341fb402385ca 0x247c40e82b112a6)) (q (w 0xc00288311072 0x1a842ce821d0442 0x8c0cf804f1226 0x128a011c2e50102) (w 0x23ec0a1c3c304ae 0x4343e2898904d2 0x696011819b05ca 0x15ec130869f0f81))) (q (q (w 0x244c3da85cd0a0a 0x20c40a18631009e 0x60415882e51072 0x8c0cd81a505a2) (w 0xf0c12884a28287 0x37c08182ae84af 0x278405e80e30306 0x14842ae85b904ce)) (q (w 0x1f0413b8447111e 0x1a142828a2f0522 0x1ed42e682250be6 0x2074116865b0cca) (w 0x50c12b804f1226 0xac4168818103ba 0x66c26d8831034a 0xb9401188390c62)))) (q (q (q (w 0x20e453140df90c6 0x67c10e810d0442 0xb94040802301be 0x8e418804f1226) (w 0x20605880af0265 0x1de2057c8550a09 0x8c444810910ca 0x172c30240df800a)) (q (w 0x50e084877a81c7 0x23120d2c85b0d05 0x11a12bc003011a 0x1eb41be804d1332) (w 0x5f43ba404780f6 0x1e140d189c6809b 0x11640e3881a84d3 0xb9e3f483f085cb))) (q (q (w 0xdb21b9c1050fcd 0xd442c088d1096a 0x213c00e888c86db 0xcca1eac8d111aa) (w 0x1ab21fbc351070e 0x7c52944a382da 0x68452883590036 0x7643f38358896f)) (q (w 0x137e22f821f003e 0x1d2a290c33b0e01 0xe9c1e4458d8b1a 0x6b444a836f10ee) (w 0x2ac171817b03a6 0x74c3fe896f112a 0x12e425e87310722 0xd4452542e3809e))))))) (q (q (q (q (q (q (w 0x17644e6439191a2 0x18ec33187430be2 0xb8c230804f0e0e 0x1bf40e989268c67) (w 0x24ec23c8961035a 0xb8e171804f0c66 0x1e343fe81c70301 0xc141fa46338652)) (q (w 0x196e4f8829c87eb 0xb2611282c91039 0x46c35180bb0859 0x177a33dc6a10b46) (w 0x92417146838442 0x1a5e26a83f885c7 0x1ab60fa847906cd 0x1b6e1d880450e5d))) (q (q (w 0x20d2380c479121d 0x21341d7474b8342 0x115a3b0c4bd043a 0xe9e3d38479074e) (w 0x14b222bc09506b1 0xb44322864d0836 0x13c0ec88bd11d2 0x21c42f452d8562)) (q (w 0x1f2c29647758e3a 0xcd40d082ef132e 0x14b6027862f14a2 0x190c31086af00cd) (w 0x1c2c489808d0112 0x206c125860101ba 0x6842968219033a 0x110a033c04f0c5e)))) (q (q (q (w 0x3f432286210836 0x180403380090202 0xcd4326881b0496 0x6740d0821914a2) (w 0x14b4385805b151a 0x1882033c04f0c5e 0x40407e83590eea 0x16c0d0804f1226)) (q (w 0x163436c410181ba 0x1e432186010837 0x1afc0808009011a 0x244c148806709b6) (w 0xcd435e84610892 0x1c2c02d8a8d14a2 0x68429682190442 0x57a033c04f0c5e))) (q (q (w 0x2344310864501d2 0x180420d8643012a 0x60447f823d0c96 0x19c46186e104f6) (w 0x8640ce805b0442 0x118419a852d0e16 0x68448986bd14a2 0x287a033c04f0c5e)) (q (w 0xcbc38240e9899a 0x57e40a875e8203 0x256a20dc44712cd 0x98c39f444381da) (w 0x6140c5852d84ca 0x6022c6c29d0536 0x244c3fe89491006 0x116235fca070e0e))))) (q (q (q (q (w 0x148c2c647058306 0x55c03281450a6a 0x16bc32f475f8d7e 0x1c543bac183031a) (w 0x5cc18283230442 0x55c3af82b10e0e 0x244c09d8a070d7e 0x1c1a3afc0650142)) (q (w 0x208a3baca070eea 0x244c3838779809e 0xc8c12c86048f5b 0x1f0650389130602) (w 0x1f040c082551259 0x1d7c38389130d72 0xac42c647c1940e 0xd0a2c6c5230f82))) (q (q (w 0x114c4d6846d0a06 0x28c4223846113c2 0x16cc2c588230cbe 0x1a142e685130a3e) (w 0x15a42b280b504c2 0xb6414e88bb05ea 0x7f402782b10636 0x244c25481cf0396)) (q (w 0x1afc503870709b6 0xdd4191431b8ca2 0x1ae430282591412 0x1bc10281150636) (w 0x3ac0a281410ca2 0x244c383858d0a6a 0x1afc503875f02ae 0x244c027863a81d7)))) (q (q (q (w 0xc6c07380ea8637 0x11b63b1815481d7 0x11b420e84e90d1d 0xb6406988f3081e) (w 0x208c17882e90646 0x189c0e581fd009e 0x3ac4898a070e0e 0x144c2d989e089d3)) (q (w 0x82c3fa82270a07 0x554363868500b6 0x9c44798569016a 0xc8c15882d90532) (w 0x136c489804f05d2 0x111c0c682f104c2 0x12a40e788230cbe 0x18140fe81cb0636))) (q (q (w 0x1afc075862702de 0x13a432c8a070e0e 0x28c2178c913009e 0x16ec2d684930bda) (w 0x13a6223858f0b22 0x22d22c6c9611225 0x163417a812b0292 0xcd419d8659146e)) (q (w 0x13a41d2458f9226 0x19444d380690b1e 0x1afc0b786050636 0x7f402788230cbe) (w 0x281c383862705e2 0x13a60e5891301d6 0x45414e85a10851 0xc8c17a85ab0562)))))) (q (q (q (q (q (w 0x163439383d31046 0x5b402782f11276 0x3ac383862701da 0x1afc503831b1226) (w 0x1a9a214c1fd0396 0x82c229842700b6 0x15ac36386850b46 0x2c37c456b8ad2)) (q (w 0x98413282f50e7e 0x15ac14e829f057e 0x1c9c13983d30b8a 0x1dd43d681810cbe) (w 0x88418e8255049e 0x189c076816d0852 0x281c18d891301d6 0x2e0fe81cb0d7e))) (q (q (w 0x197c39389a70a41 0x3b400586510f5a 0x189c0b681fd0636 0x244c35f80eb140e) (w 0x127c1b0857e8017 0x28c4229811907a2 0x171421584270926 0x154c37f85bb0b5a)) (q (w 0x197c39389a70aa2 0x8843ba87ad0416 0x73c32884e900d2 0x5bc30281fd0636) (w 0x3ac313816d0c2e 0x4664898a070d7e 0x52c0a487330df1 0x82c3f0829e8853)))) (q (q (q (w 0x28c42d885290ada 0x60414084ed08c2 0x244c110831f049e 0x10a417a82f104c2) (w 0x163432f81a90b56 0x44c51b80271046 0x7f40e5831b0232 0x281c31386bf02de)) (q (w 0x13c005865901d6 0x28c2005c7071226 0x1e44013c69d0cea 0xa044a8865f0636) (w 0x884383818105b2 0x2c489824f04aa 0x13c39d40eb940e 0x6a619a88dc8233))) (q (q (w 0x15a434284611461 0xac4130818d0532 0x126c223849485e3 0x15a42de82f10972) (w 0xc6c32f818d0532 0x3ac19182b1140e 0x208c00582611226 0x1c1c50381fd009e)) (q (w 0x7dc0c040eb9226 0x181412c8a091446 0x189c03980650ca2 0x3aa178c9130e0e) (w 0x28dc38340eb85d2 0x269a214c58d1226 0xcd427684d50752 0x6342a985ad08a6))))) (q (q (q (q (w 0x16ec223849906ee 0x1de432f869d0aa2 0xb64191822103fa 0xc6c48984290e0e) (w 0x1184013442b8016 0x8843bc865f0856 0x2c0fe82d90646 0x10a4489831b0e0e)) (q (w 0x17c07088b68857 0xa7414c805f80c6 0x16c4294856d041a 0xac40138a31044e) (w 0x93c4d983230c0a 0x197c0c0818d03ba 0x2c2308479090a 0x10a4489831b0e0e))) (q (q (w 0x89c02f40278856 0x1a74106829d0532 0x239c2df85290ada 0x111c19186050562) (w 0x77412789b3031a 0x28dc41181810cbe 0xc6c00581fd009e 0x10ac21489130e0e)) (q (w 0x262c5114027804e 0x19408a860505ea 0x169435289a90ca2 0x55c15882d901ce) (w 0x3ac00583270646 0xc6c0c680270c4e 0x17e4898707146e 0x19449e80e70e29)))) (q (q (q (w 0x17c11082590c0a 0x189c18d8913031a 0x1de4489405f804e 0x55c186868880c7) (w 0x63448982f10d4a 0x1c1c031865f00be 0xc6c07381fd0016 0x244a005c0270c4e)) (q (w 0x197c02f800b0602 0x2e0fe870700c6 0x122c197836b0349 0x2e0058a06804f) (w 0x244a02fc27b0645 0x18cc5154063924e 0x92450340e1864e 0x244c005863101d7))) (q (q (w 0x7764fe81ac834b 0xca41938949124e 0x6943838913009e 0x89e0058631140e) (w 0x1aec3d3836f0791 0x5bc3758a7b0e0e 0x69450382270c4e 0x244c0058631009e)) (q (w 0x13c40f41a58e0e 0x244c00586310492 0xac40298322844f 0x51429a8523053a) (w 0x1c1c0ab822701ce 0x16c10c8183034a 0x2c31882490436 0x18a029c31b1226)))))))))) (q (q (q (q (q (w 0xca4193894903ba 0x924383804f00a6 0x281c00586311226 0x6960e9863080a7) (w 0x2a1a0eec0530016 0x18c19184ef10f2 0x18c450382490e0e 0x7760ee89130016)) (q (w 0x7ac0f785590df9 0x1c1c00586311226 0xc8a029c1dd00a6 0x244c02980630852) (w 0x18c40758a070e0e 0x1414005c9130016 0x18e14f856d00a7 0x124c2e084f51065))) (q (q (w 0x2c1bc85f30b7a 0x4cc02c813481d7 0x5fc093830701ae 0x192a02cc15706d2) (w 0x153c53a413581d2 0x7ae19081dd8c42 0x89e0058073117d 0x1a82127ca2d0e61)) (q (w 0x2c53442f18016 0xf4c2668832861b 0x1e43d8431b8016 0x270403489a480f3) (w 0x179c0b7880286d7 0x10a641b84f28793 0xf261e489bd0ca1 0xc4a18cc00b0631)))) (q (q (q (w 0x2c27243138016 0x122e00584e08857 0x12ba24ac00b09c5 0x2c27d44998016) (w 0x12b600584ac895f 0x13fa25cc00b09f9 0x2c18a44e18016 0x138e005871c862b)) (q (w 0x15f2272c00b0af1 0x2c09f44e98016 0x13d6005852a827f 0x17c227dc00b1011) (w 0x2c3da44fd8016 0x141600585f289ff 0x1a8a290c00b0b81 0x2c2fa452b8016))) (q (q (w 0x154600586808a9f 0x20ca2a9c00b0d0d 0x2c3ad45598016 0x15ae00585ea8ad3) (w 0x1caa2bcc00b11ad 0x2c36f457d8016 0x111600584448aff 0x11022c6c00b13ed)) (q (w 0x2c27344418016 0x163e00585ca89cf 0xc5a2aac00b0aa9 0x2c2d443178016) (w 0x1686005881c8b23 0xcf22d2c00b0f39 0x2c33c433d8016 0x16c600587888b53))))) (q (q (q (q (w 0x100a2dfc00b10a1 0x2c33e44038016 0x85e00582168b83 0x32a258c00b0961) (w 0x2c1e540cb8016 0x56600581588797 0xfca2e5c00b1431 0x2c54243f38016)) (q (w 0x17b60058a2e8bd7 0x17822f8c00b1015 0x2c16445e18016 0x2be00580ae8593) (w 0xb4a071c00b01c5 0x2c53742d38016 0xd36005834c8be7 0xdc20a6c00b0299))) (q (q (w 0x2c33d43718016 0x2e005815e8beb 0x18020afc5fd14ad 0x1c7c00445fd942e) (w 0x24c2319c08f0112 0x2614247467581fa 0x1402786f903a6 0xb5c168818101fa)) (q (w 0x1302247c6750c66 0x142429085050b7a 0x13063308651134e 0x414002876d14a5) (w 0x9240704509811e 0x16f44d381c481c3 0x95c3f346338a0a 0x18cc33ac5090df6)))) (q (q (w 0x1302319c2e3009e 0x18cc43584c18e4e 0x53a319c2e302da 0x18cc33cc54506e6) (w 0x19ee46780088c67 0xb8c33c816d0981 0x19e627a85e28983 0xfdc3918a0f03a9)) (w 0x204447883510012 0x1b0433a80ff02de 0x18cc26080950df6 0x756027850905c6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1992482575180009390086),(5,5369356358),(10,136903694803081),(17,117661637206151),(18,15637487750),(19,9150670556178675261608),(32,7896138809287613046923),(35,936862535705043083),(37,136901480046743),(38,1080969475833340048),(39,1581239),(41,432),(42,66497856833785376934101137),(44,6678433004247751671841),(47,869298094323687600),(49,30239925518358),(51,127005874454574),(58,23575750664013640577925126),(60,61057211016662830317445259),(64,63173310847859545213141137),(75,79169199677487),(78,16443400338),(79,117659959279767),(87,292759816450072593),(101,15435890726),(103,828762947421692051),(105,116010692018355),(109,8892154900677848809638),(111,13893034119),(112,132504104591520),(113,648554084227735584),(116,8121098300),(117,6577340495),(121,299607785746815195682787483658),(128,1085485721589457035),(134,136901547188390),(135,188022394642502),(137,136903627759817),(140,1116998823077904544),(143,1106930760056754487302),(144,824246153520504977),(145,716158662213771398),(154,1080969471805882428),(155,9187582049927437025461),(159,3210102807430582288415),(160,1288047087694594070),(161,118211393020039),(162,1288047087694561294),(163,1288046537603203086),(166,7785340978),(172,4169428079254035374094),(173,1288046537804488718),(174,35737349382173),(175,91280983714334314741415950),(179,10469515297),(188,222104838832168),(195,31131758528153741401669642),(196,13208413748962376736809),(201,10847144907794660253719),(205,136901479964807),(206,127005338452137),(210,11611234350),(212,936862531476611143),(214,8486322025807343861928),(215,100615985488010),(216,1612345298024603689),(217,891425031574052344718489616454),(221,136905372786857),(226,199027712639050),(228,1080969473349263407),(232,1697298636805591089158),(234,968380034502090906),(238,72542633438249964670287902),(245,614090802119094960408179769374),(246,62870562857093628412641416),(248,927828394523099279),(250,1121528813870252205),(253,13651626560119993008178),(259,11142342363015744405542),(267,72541378816405794373943310),(275,355810211233259546),(276,13577348635934796931113),(284,33852284366665173325643792),(295,1085495066498564256),(299,1035941725963935883),(301,7084382987553988771984),(302,1121528812326477993),(308,1117024664486797447),(309,968375087236817043),(329,168229104672791),(337,75264635363109005356892328),(342,1049439330035351702),(355,1441218405574549536),(356,35737282355232),(359,118209849516179),(361,13825179674),(362,16107814954),(366,9187523502581048852648),(367,136352328261814),(369,16174817455),(370,1117024664486879398),(371,1693439229919158300),(376,428),(390,62129386946608),(393,1441187618913452080),(394,1441187618913452064),(395,130868618266211813188427790),(396,1441187618644951072),(397,8120975447),(400,9150449851754554531870),(405,220457719136328),(414,5839118367),(419,11806425149670160719904),(422,8855220860884946976800),(423,127008090284233),(428,1040449175492542598),(429,8486470661086043586694),(435,1044962121505972430),(436,86871888756769),(437,69520835506133846053937167),(438,8892371093253319475377),(439,16711819465),(440,113648177664750485657550878),(441,118208171532426),(442,106115557064872),(451,113813212414094),(452,14832722058),(455,8855432564711244300430),(456,8523364149784896430218),(458,1121502421430042769),(460,932356183070220359),(463,1504246261309063238),(464,183623811194894),(465,1504246261309030414),(466,1504245711217672206),(467,9187564043225038979215),(468,1085484072322023622),(469,936862535504150543),(474,1035946124077547667),(478,7711671376794841366666),(479,132505044328590),(482,1657456619905613871),(483,1040432681274704047),(484,9187406396345614196751),(485,7785300018),(487,3210107309380807507974),(490,8523364149785366216872),(491,97867944640573),(496,136903359135890),(498,28110587807869520008265734),(503,9187559539076595622088),(504,206716306907192),(505,8855220860884947009568),(506,132504104444049),(511,208915330375772),(512,1540297598853333023),(513,48384350666774),(514,1540278906820018198),(516,126458401448087),(524,1824024375511933004),(525,199019188772943),(528,100949475365900790123339790),(529,127004734316679),(531,190221686292554),(532,108208048306936699987476518),(533,1693419988130136120),(534,190221015138330),(535,10551893420373029634070),(538,1810633),(539,1810588),(540,8486466158589753491595),(541,932341341274497163),(542,96718529974000387191210001),(543,106114617417873),(544,463918595677020207),(545,1540348726211174455),(546,355810211233259542),(555,69823362077429587453796486),(557,70126220870273081181388977),(565,10551929453568162258958),(566,69521167673662054769836182),(567,9150666030035837517881),(570,36271648864106050285371436),(573,69521130766646066038259846),(574,132506654736553),(577,9187564034978970435768),(579,8855148803294063091727),(581,1693419988130267224),(583,1121496924274548883),(586,1693419988130267192),(588,1657386792527724592),(593,869282149794168971),(597,7584153680),(598,1657386792527921200),(599,208914994790492),(600,13577884589029197217822),(603,8523359645636050149535),(604,208914994790460),(607,1085495067303846033),(611,3506368),(616,117659959222411),(623,69823066929524408101036174),(624,208914994659388),(625,17594266599438),(626,19647110820264355939139598),(627,66527433523256),(628,30790016974870),(634,413),(637,931039717331005828323848421448),(638,420),(639,416),(640,208914793332796),(641,59485386977857125768418501220448157702),(642,424),(643,8121057372),(644,118209245339783),(645,4280058992004488953888),(646,13577348635934797389872),(647,596758433233301089616807788576),(648,34155991687204313848217632),(649,213856219643910),(650,8486466158039661658246),(651,216055242899462),(652,13651626560120932646962),(653,213308745809960),(654,222652312666118),(655,224851335921670),(656,6174687311),(657,3449143),(658,1035933472109625382),(659,3514655),(660,3547439),(661,17594266632214),(662,2029371557530455834630),(663,131955220652110),(664,2629919),(667,12886179901),(668,136343804387383),(669,3547423),(670,216057524879400),(671,100952906644960378473758734),(672,3187015),(673,3186983),(674,788217906391629963),(675,2767245823528776589352),(677,222656742391880),(678,8855301933373747224606),(679,56630755123279),(680,69822771538381961003720726),(681,6912786470),(682,463901001343385614),(684,7785431122),(685,91280319496422627664584742),(686,3186995),(689,3383607),(691,131955220938833),(692,43435675926542),(693,35738154827808),(694,3547447),(695,10551929453568162258970),(697,927847082193584154),(700,26391433527334),(701,3547457),(702,11806208971939372072977),(703,463901001410535438),(704,127558852731087),(705,9150670554527931392200),(706,3099395317540793450536),(707,9150670554527931400392),(710,11806208971389213605905),(711,292764765259038737),(712,6174728218),(713,7932924206644854997131),(714,3514703),(715,3383639),(716,7637776301465502171283),(717,3449175),(718,3514711),(719,8855301933380122583070),(720,35737886392352),(721,3514715),(722,1072111387911702669827462397966),(723,72542633438249964938723358),(724,6577274922),(725,126456051392551),(726,3449191),(727,136905372786854),(728,7248404522),(733,3416427),(734,3481963),(735,911199133549191299056666550380),(736,792344193326417552523999510560),(738,1884259),(739,7084369466306188484638),(740,1040450275608510671),(741,96722920708922994317451296),(742,3416435),(743,3449203),(744,544971292731113504),(745,1085463728873414795),(747,203416564064306),(748,3449209),(749,576949579437753854169768378502),(750,1121528813870055597),(751,7583957040),(752,66528238821431),(754,8120926268),(755,113260301246479),(756,16644276284),(757,508942496047562769),(758,35738154893344),(759,932332544376094859),(760,208914994831452),(761,508942495779250208),(762,40684077965331),(763,106114483200145),(764,85771571175457),(766,9150449851753615007760),(777,12766110782587569143886),(796,117659959279639),(807,932341341542989970),(813,93700311349754512615596054),(821,824246153520488583),(822,132505983983792),(823,13872496542763753201720),(824,1612416773058781282),(825,7084369465202583011359),(827,136354877808745),(828,381),(829,968361891486318726),(831,1950085030084952078),(833,11879194704),(834,3481959),(836,10469253151),(837,100617327558790),(838,1117024664487002310),(840,977397681265098894),(841,103915594293390),(842,1657386790648553519),(843,75263749811297729922900116),(844,116562259992721),(845,954876934080757899),(846,11142297321521979711530),(847,11806425149669892284448),(852,114363101986887),(853,594281647309348241084620341390),(854,9187564043225508987053),(855,105562780213279),(856,968374535870169230),(857,9187559539074112233639),(858,132506722082992),(859,96218408771726),(860,132504104665261),(861,1121528813870227632),(862,127558852468911),(864,932341340871843994),(865,3481935),(866,869291496649851040),(867,3481903),(868,2957639),(869,716152614698401870),(870,113810124955694),(871,87420771614766),(872,1040449725315334286),(873,927828394320977935),(874,8486322015906839584791),(875,26297162157928485549760526),(876,12322933991431280402446),(877,113812742430862),(878,16926990841650492131688462),(880,1040432131183337622),(881,3416445),(882,136352328237113),(883,869298643811033260),(884,113810192195723),(885,932341891634380959),(886,213310893555784),(887,96218744242310),(888,94018043166766),(889,7084265876919165763648),(890,96217938968715),(891,87421577412742),(892,10671579270),(893,932341340804694166),(894,1085473625686343855),(895,3416411),(896,1121528813869990059),(897,702609926220464154),(898,15571148839),(900,8486466157489234174016),(901,1040432130981970062),(902,9187347840204207882382),(903,10469236763),(904,96768768483467),(905,113811266068619),(907,972895731307700371),(908,56826192008942162189435020),(909,199018517487658),(911,101167351980179),(912,132505715417264),(914,3481969),(915,1278045),(916,1040445877024596103),(918,932356736584630410),(919,113812742193290),(920,132506721845420),(922,136352328261805),(923,616564265231091863081573466134),(924,131953073455153),(926,1918659564040838266886),(927,1918673076490464280582),(928,136350046003230),(929,16643465271),(930,16644489273),(931,203417771982898),(932,936862535705018507),(933,1040432130981806227),(934,1612355194636263462),(935,87421510336535),(936,13208332681418425950255),(937,932333094467453063),(938,1085481322938507406),(939,1085481319381712967),(940,96218677321870),(942,9150512902143969075257),(944,72845455409661261185933454),(946,13651626529326620885022),(947,202317723467824),(948,8486326530506415587462),(949,1040449725315760270),(951,121510599155912),(952,932341340804096075),(953,6490985163970653630572395663581216),(955,833264898855452814),(957,118211392749703),(958,932356186828955783),(959,136904768684244),(960,3394570222326268510230),(961,126456722907200),(962,15503319175),(963,9187577558973267247304),(965,532376785629993634439898587275),(966,106115020226720),(967,136904701239465),(969,963886330949066886),(970,119310837670039),(971,6715263390866586460175),(972,208917679185980),(973,8120893496),(975,932328145524179079),(976,1441187618644819997),(977,15906611372),(978,199019188731978),(979,1121528813870252208),(980,86444911419898189041623054),(981,1040449725517127830),(983,932353986262196362),(985,132506654793897),(987,932356186828955787),(988,87421510336545),(989,114363102478471),(990,136904768421977),(991,118203473354823),(995,224854490456104),(996,136904701575337),(998,136904701305001),(999,1044962121505947848),(1000,127007485976711),(1001,1121530463808970968),(1002,1080992019110232231),(1003,103915661418638),(1004,72845455256518530608226440),(1005,1080963428250927248),(1006,13651707639209487368242),(1007,8486466158037782855851),(1009,1040450275608486026),(1010,106114684551229),(1013,792729753094414482),(1014,529901812135089096124200550547),(1015,33853797224871843798065196),(1016,968361891486376071),(1019,106115221422141),(1020,203421664575586),(1021,106114684657824),(1022,132504104575136),(1023,30830486416546749686562822),(1024,9187564043225508987080),(1025,136902151151776),(1026,15053083657681976754216),(1027,190221014786077),(1030,118761685942470),(1031,66498041350774506225090708),(1033,1085495067505336465),(1035,198465338834984),(1036,196819561537574),(1037,1117024664486740134),(1040,8486466149785069420558),(1041,1121528813870039214),(1042,9187564032779745624237),(1043,136903762043084),(1044,136904701501641),(1045,1044962121707339982),(1046,136905372664009),(1047,13208413754460270420015),(1048,1499200),(1050,100616455241875),(1051,1612416766616059942),(1053,1288059732078338074),(1054,106115221553325),(1055,819742003734659211),(1056,113810125070481),(1057,932333094467485841),(1058,1121515068766748853),(1059,8707655932544204120209),(1060,9187564044322335940742),(1061,203416228257845),(1062,128106460790951),(1065,932345738851205255),(1067,132506722107595),(1068,9187564043225576104141),(1069,132505379938511),(1070,932353985255563403),(1072,7896026206101379858571),(1074,14564352146),(1075,9187518998432672325779),(1076,1040449725315375251),(1077,1117024664487125199),(1079,1711429986982305821),(1080,75264635363109004216041653),(1081,188022394642454),(1082,824246703410593939),(1083,136905372786886),(1086,824246703410520199),(1087,1121523863249158325),(1088,136354006196424),(1090,116008611299462),(1091,9187564043225710379214),(1092,972895730905047175),(1093,136351656190009),(1094,968387729405624455),(1095,1747432393037717551),(1096,222653185220614),(1097,1819489987075645487),(1098,1085463729074946190),(1099,932356186829086859),(1100,8486322025257252274310),(1101,896312544523829383),(1102,1085463728604979342),(1104,869295894964723857),(1105,1040428282691272873),(1106,7600923336362504347663),(1107,1288047087694594062),(1108,1288047087694618638),(1110,1121523865061097589),(1111,134702389682322),(1112,70428415436174596618125454),(1113,98416425255046),(1114,118210788769938),(1117,6936795525814429106322),(1120,6936809038262578765978),(1123,1040440377788973190),(1124,12214345785),(1125,132505178595344),(1127,118208238706835),(1128,127008023109798),(1129,96217938935951),(1130,8523364149785366216838),(1132,87421577478278),(1133,103915661418535),(1136,15503507527),(1137,1121523862846480534),(1138,968361891486474387),(1140,7932924208295196278922),(1141,87420973490319),(1142,968383331963191431),(1143,846778446919319706),(1144,136904701386921),(1145,6936795525814429106327),(1146,126456051818550),(1148,846776247157735571),(1151,132503232192687),(1154,103916131229846),(1157,932332544376094855),(1158,1117024664621359272),(1163,968387730009702535),(1164,74960522092585459152912544),(1167,16644751449),(1168,96768768655499),(1170,132504104632497),(1171,136902151184556),(1172,128104850071694),(1173,113812943519882),(1175,96768768598155),(1177,8523183983808495141006),(1179,105563720646689),(1180,7600878300365559554063),(1181,136905372336297),(1182,10604380193),(1183,132502963716201),(1184,1966189),(1185,12886081569),(1186,1040446426780582031),(1188,1121528811319795872),(1189,69521130766659259036942470),(1191,1540278906820018231),(1192,1121530463808970936),(1193,6789226074074862731402),(1195,10403111055),(1196,824246153319178382),(1197,188030850367510),(1198,1121502421832769696),(1199,199018181943338),(1200,12953559208),(1204,963879732268687506),(1205,9150666051476381884584),(1206,100617327837352),(1207,106115221545133),(1208,16443400372),(1210,2250736989464842010634),(1211,136351656615990),(1212,1121502422705234089),(1215,824258249020907659),(1217,131951999426590),(1219,86871888109601),(1220,828762948294205575),(1221,130304208887976),(1222,188024609234966),(1226,9187523502031762817175),(1227,1040432681274720431),(1228,114363102224523),(1231,136904768422068),(1232,105563720744993),(1233,12886196257),(1235,1687627),(1237,9150620988537844391975),(1238,1085495067438227601),(1239,11437373169657520111647),(1240,6125438744705404038538038238920710),(1243,10552654602935614013560),(1245,235859606175766),(1247,1035914782559445025),(1248,8486322008206566809616),(1249,106114483224721),(1250,3894688163763383785316653089292428),(1251,9150666051475844939918),(1252,1121523314097250473),(1253,1842038771873669164),(1255,10537361542),(1256,788217906391629969),(1257,233653469462570),(1258,1040449175492542607),(1260,96768768655375),(1261,792729753094307879),(1262,1751930493697449994),(1263,1085473625216540847),(1264,891425031574052344718489354278),(1266,127008022847623),(1267,1823983689688825871),(1268,8486213872887242481687),(1269,7261399777570449922909246547361830),(1270,203417772023858),(1271,12684951709),(1273,96768164479022),(1274,8855473083357954695207),(1276,932341341543014539),(1277,927827290380312637),(1278,1121528813870096557),(1280,136353267228750),(1281,1823983689688899599),(1284,1121528812259319953),(1285,96218878451854),(1286,4464621008333423632416),(1288,508942496047685664),(1293,1080949679992332315),(1294,891425033308082321392344514600),(1295,7785553980),(1296,1121528813870317752),(1299,117658348609675),(1301,132506721951920),(1304,1612345848115945519),(1305,103366039650347),(1307,136905372475561),(1309,1040450275608486038),(1310,132506654875817),(1313,203417772154930),(1314,10588822942266880737311),(1315,127005875380393),(1319,1121496924475957398),(1320,127006882062511),(1321,788221204926480526),(1322,190221350682650),(1324,235851418820634),(1325,864791189852258327),(1326,10551749296938616569873),(1327,190221686333466),(1328,188022327394326),(1333,9150512907648506642489),(1334,1932092074401251350),(1336,136904768463029),(1337,1121502422705283248),(1340,1040445325121503367),(1342,936862535235395729),(1343,190221350723610),(1344,12766074740591645081626),(1345,12766074727397505351706),(1352,3408064),(1353,16643530809),(1354,74960522106096258303525032),(1355,1085494515534741673),(1357,6936696433976766783628),(1358,12322780866295170981919),(1359,14508844000472858901004305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2514688,get4 s2514688 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2514688 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfde2198a5905e1 0x1306095850911b1 0x142400441d583aa 0x19d649f84948c67) (w 0x195233ec4cd0929 0x1a062b384ab0742 0x1a02343c2bb0bd9 0xbc42ca815500b6)) (q (w 0x1b3c2e280ea8d03 0x1a0423c846d079a 0x11b623080ff02aa 0x190c3ae8a010929) (w 0x13d42ea867c8d03 0x1a8627a85d48d1f 0x11b433182bd0d1d 0x20c37d81fd08c2))) (q (q (w 0x130407f864702aa 0x111c3f7446d83aa 0x1564118823705f2 0x103c1e685d10bda) (w 0x1a04215841506ca 0x1bec3018a010d42 0x55404188cf02ae 0x130414880ff0c8e)) (q (w 0xe92118c4db03aa 0x16c208833506f2 0x10543cd468182aa 0x8c417885950d02) (w 0xe82118c4c101fe 0x165441386b50ace 0xf6c3bf43a185e2 0x8dc32a43db881e)))) (q (q (q (w 0x8841d086b50c06 0x198c1ed88270b42 0x233c0ab86fb0462 0x191c0aa808300b6) (w 0x11b40ea84c101fe 0x8c60ea86470576 0x18ca1d0c41509cd 0xbdc2f642318462)) (q (w 0x20d4158821505ea 0x18ec167883104de 0x3fc467815502ae 0x130428482310012) (w 0xf6e2b586468463 0x13040ea854502ae 0x11b6118892f0442 0x8c426085930c75))) (q (q (w 0xbdc17a826100c6 0x37410f818308da 0x8c40ec80890dea 0x222c2d042318982) (w 0x141422389d288db 0x4e2273c6530983 0x83c380450981ae 0x36409c45458b5e)) (q (w 0x16f44d3849681b3 0x164e0e5849b0a0a 0x15c2301c21506b1 0x22a4314463389ea) (w 0x111c22646198c32 0x141429d86850c32 0x142402c861980a6 0xe5c3d1825d1316))))) (q (q (q (q (w 0x24043805b066a 0x1eec04a82ed05e6 0xeb4108873108c2 0xea41dd899903b6) (w 0x7bc25383310716 0x1b941d0425d8b26 0x4e406380c3081e 0x71c19189370c32)) (q (w 0x23a412e80270cc6 0xe5c19687a306ba 0x16c19883a9066a 0x1eec0048215010e) (w 0x25417782ed05e6 0xeb4108873108c2 0xeec4cc81db0716 0x9e0f78593094e))) (q (q (w 0x185406e86e10f51 0x18ea063c8a9028a 0x101436b80dd0dc2 0x10cc25741c787a6) (w 0x166c0e38615099a 0x31c29985350dc6 0x262c28480590c4e 0xe442a2847d0cc6)) (q (w 0xbb41778095004e 0x21c108800905e6 0x1eec0ed833500b6 0xe5c4cc83a9075a) (w 0x129c19883bb0716 0x164c0f7849b0f46 0x12b2013c1ef094a 0x48a02cc49908ea)))) (q (q (q (w 0x28c431a40c78fe2 0x166c27e41c78c92 0x18e212ec87303df 0x15fa196c0dd1476) (w 0x1a14282435d80ca 0xe4611289ea8717 0x6b60bd81d30359 0x64e14d81930531)) (q (w 0x6020e9c6890c4d 0xc9c19281c1050a 0x59e0b38646872f 0x5421d0c7f10cf5) (w 0x1fc41d080770df2 0x112c22e86488743 0x1654230815f0db2 0x14c178830d0a52))) (q (q (w 0xedc31784a90392 0x6400d805b0c02 0x112e379807d11a6 0x14a4230870502bd) (w 0x12a40e48053061a 0x1dc30083b70c5e 0x1bcc469844b0012 0x15fc324430d80b6)) (q (w 0x7244188635061a 0x18bc225800900ee 0xc3602d84a911a6 0x18ea1dbc3e907b9) (w 0x196427e859b0886 0xfae1f583dc87d3 0x112e04781a3043d 0x60223ac0dd0b49)))))) (q (q (q (q (q (w 0x8fc51087d3050e 0xaec3234245848a 0x12962f98660850f 0xc5222bc457138d) (w 0x7bc53044a7857a 0x14263d784af866a 0x1bd229aca6d05e1 0x1856004859389a2)) (q (w 0x10ec0d7874b0ddd 0x2540d080230e16 0x1c06e85088c33 0x196404a812b02aa) (w 0x14243e886148a13 0x68c26f45098c32 0x54c02785930dee 0x137c529415382a2))) (q (q (w 0x23e408844df8346 0x60410789330292 0x137c120804f06b2 0x52628486e702a6) (w 0x86c0a9c1cb05a9 0xfa226fc50905ab 0x137c38083e9923e 0x52602781490436)) (q (w 0x6044ef860305e9 0x1424193814b08fa 0x258223ec249011e 0x115a23ec47d147a) (w 0x60404788f10332 0x115e0a4830108fa 0xc9c0a5805f05e9 0x66410a82130302)))) (q (q (q (w 0x52422b808f06b2 0x14241ac405f8a12 0x18cc1894149811e 0xbd413680088297) (w 0x22404786f70627 0x37412e4457842a 0x10541db800901aa 0xa2432c86f709de)) (q (w 0x9f6141828b04fa 0x184423ec4330bc9 0x179421982e689bf 0x198c32c84fd0bb2) (w 0x115c17b89ef04fa 0x2240a481990302 0x1b940a54149811e 0x52c26f864c8297))) (q (q (w 0xbac225800884fb 0x9f2173c12b025a 0xbdc18387d70442 0x87411083da84fb) (w 0x55c13e81810332 0x9f617b82e702a2 0x1162173c1350c99 0xbae0c081991252)) (q (w 0x1b9437b87b90bd9 0x88410e892f0346 0xbc079414b8296 0xd8c20183a3073e) (w 0x106427d848b066e 0xb044e581790b72 0x13f42ec84a907e2 0x4d426685050d86))))) (q (q (q (q (w 0x179425c83850942 0x190c31a864d099a 0x112427f86e30296 0x196428482eb04e6) (w 0x125414e864081e7 0x118427e85d90a46 0x132c26b832f0f9e 0x9b406182df051e)) (q (w 0x24cc37280dd0012 0x30e2c981a30306 0x13f42cd88e114c1 0xde44fd41358cb2) (w 0x454092857314aa 0x52e27f86ff02aa 0x19640a580dd0269 0x9f407982eb0186))) (q (q (w 0x30e02f81490a12 0x142410f85af02a5 0x16c427c852081e7 0x4d632c83d30ca2) (w 0x1bdc09a81cb0625 0x221c41641358346 0xd7c2c2414b9002 0x138420281e707ce)) (q (w 0xe041e9825d0972 0x1b8c27e859b0666 0x13bc26584d509fe 0x15ac2f682b1036a) (w 0x5440ab82730c8e 0x105412e427d8dee 0x4d2175c0dd05bf 0x11fc3bf413585ee)))) (q (q (q (w 0xbac09a827d065e 0x68c49980dd09a2 0x19643c7818101e6 0x52402f80c30a12) (w 0x30e3188509096e 0x1302079c6790a01 0x12743d282ff0a8e 0x111c27f85bb01e6)) (q (w 0x52624e84c0826b 0xc9a117c22f06b9 0x37c004427d860a 0x2342175c0cd144e) (w 0xc4e3c384ef054a 0x406080869b0751 0x3341d8807b0011 0x138a193c4071112))) (q (q (w 0xc9c02780dd126e 0x138a193c05b0c4e 0xc9c1d8433780ca 0x8041628318864f) (w 0x16a403785710e7e 0x138c27a82c90bea 0xcdc1bb8607088e 0xb2619b8600858b)) (q (w 0xb22162c04f058a 0x374313804f126e 0xcde1158a9e8593 0xf8430582cd0bd9) (w 0xcdc15282f505ee 0xb244688183054e 0xb143f180450086 0x101c193804f126e))))))) (q (q (q (q (q (q (w 0xb1606e80cd0c4e 0x13c40c0897f0bd1 0xf5c17a809d0d26 0xa941d789f91162) (w 0x10c385821f054e 0x101c4448009008a 0xc9c1628631019a 0x27401f8008813b)) (q (w 0xc9c2038889019a 0x101c4448008807f 0x1294323409d819a 0x87c1e186311346) (w 0xa94158804f075e 0x11404e803f00f6 0x132204ec327013a 0x98427e85cf0b8a))) (q (q (w 0xaa61e688d10552 0x198432f84630195 0x1f5427882c58cc6 0xc4c43542c98306) (w 0xfb420382a90592 0xebc34c83c30782 0x2401f807b013a 0xbac06684071112)) (q (w 0xfc2058968807f 0x1ee04f803f819a 0x33400480170e5d 0xfc41f807b0816) (w 0xc842f9403f819a 0x217203dc62b0c42 0x3341f1409d8816 0xdfa154c03f020e)))) (q (q (q (w 0xfec26883df0662 0x1702164c2a9019a 0x1e2c31842cd8c66 0x120c27584b50b1e) (w 0x25d2175c3c30c0a 0x11b42f684cf0466 0x17142c785a90ab2 0x8ce331863b0576)) (q (w 0xbac1198231118d 0xebc1f683c30c0a 0x11416686610202 0xdcc365802906fa) (w 0x196408284070816 0x18ec32382bb0592 0xfc06683cd0736 0x1cb2080c3770552))) (q (q (w 0x4442688091003e 0x336154803f019a 0x334203840b1019 0x168c3938426819b) (w 0x10c0a8816d05e2 0x334198837f0116 0xfc0808377079a 0x7c20587928087)) (q (w 0x10c3db80cd8552 0x1df44424101807e 0x334021803f0202 0x336048879e8087) (w 0x1342080c03f110a 0x10c0ab82a9013a 0x128a01fc03f0202 0xdac33f40438116))))) (q (q (q (q (w 0x1eba04ec57900a6 0x1c9c1698753003e 0x454092812d0df2 0x16544d3853e8203) (w 0x20c07082f10cc2 0x404360865100b6 0x125a080c10102a2 0x8840e585df0ee2)) (q (w 0xa740c1821d043e 0x16ec118865901da 0x250427e84ff0a46 0x198404a804f0c76) (w 0x1a0c16a409585c6 0x5bc17185670cc2 0x1b62088c0950202 0x148c230865f0cb6))) (q (q (w 0x13f425581590b2a 0x3b4328860505e2 0x19842b381d50cb2 0x2540b7804f0c76) (w 0xb8c088810100b6 0x19843938134812b 0x1c3402f82490cbe 0x185c15881d512de)) (q (w 0xad415f874302da 0x1b3c04a804f0c76 0x159c341405f83fa 0xc0437e83230cc2) (w 0x5bc158896f0302 0x17e02f839b012a 0x194419d88db0aa5 0x4464a084c08203)))) (q (q (q (w 0x404375893b0396 0x196412088f10cbe 0x2543a1897903aa 0x17e027863b00be) (w 0x40604a804f0e89 0x21fa09ac05f01c1 0x8ec256818108c2 0xca419282210482)) (q (w 0x250427a85c30202 0xac402f81350cc2 0x8ec3fd405f812a 0x25616c82db0302) (w 0xc94120823b06e9 0x138a04ac0950652 0x87c123805b127a 0x271c32f41018432))) (q (q (w 0x198411082110a1a 0x2504080878d0cc6 0x148c2e1829d0306 0x18ec07384fd09ea) (w 0x254027805f0c4e 0x1f9407441018562 0x198408081810476 0x1a22080c0950cc6)) (q (w 0x7044ec84e304fa 0x189c08080e7037a 0x406027863b00be 0x198c08087f701d1) (w 0x2560708661012a 0x13f42ec84cd0cdd 0xb8c33089270cc6 0xc7c0d682b10cbe)))))) (q (q (q (q (q (w 0x3ca080c095009e 0x3ce17b83050e4e 0x40417186610646 0x287c26585be826b) (w 0x7140a4803512ea 0x1434256866308ce 0x170c139865f1282 0x198427f85bb09ea)) (q (w 0x884120831d0302 0x7f4080896f026a 0x14aa01ac2e3012a 0x10fc2128567065a) (w 0xbfc0f286170bbe 0x15240c9826302f2 0x189c0fe83830a96 0x13f4291844902ae))) (q (q (w 0x406330804f0c76 0x3bc131811d0e79 0xa7414c88a701ea 0x86410d818300b6) (w 0x40424b81cb03c2 0x10541b283e708e2 0x141c074879b092a 0x149c0ab8627099a)) (q (w 0x13f429185d905e2 0x13c31d84ff0b76 0x40619182b10cc2 0x16c09ac0e709c5) (w 0x40433182db0e1a 0x189c027863b0646 0x1e3c331410182ae 0x40417b896101d2)))) (q (q (q (w 0xd4330809500be 0x116a080c2e31282 0x1841e78535066a 0x3e42b7846b0056) (w 0xd8c1dc85810cb2 0x18142b384610766 0x88412384ad0bbe 0x13d429385c30202)) (q (w 0x189c027863b05e2 0x198404a815700be 0xae1718941006a 0x43201ac23d108d) (w 0x17e0bf82d11312 0x1862e4803f1475 0x40642c8095904e 0x27420acc1630b41))) (q (q (w 0x66c0c0416382d6 0x474453405f80be 0x19ac091406d80da 0x39c295411d8242) (w 0x64e2b986448243 0xc620acc23702b1 0x5520cdc8a70a62 0x5a42be41bd80fa)) (q (w 0x13d42b8877282d3 0xc3c37285f28383 0x4d431f41d58cc2 0x277413b851a83c3) (w 0x80c035829d0532 0x148c111822503c2 0x18fc27e81c10ba2 0x786187846f0cd2))))) (q (q (q (q (w 0x5060a28a030281 0x11a4226835f0915 0x876118863083cb 0xe9405180a50631) (w 0x141436183790016 0x1daa005c0530af6 0x7f43b440a38e5a 0x8c62dc8472814b)) (q (w 0x8ce2a982970809 0x8320b4c2bb02d1 0x17b429482f71466 0x584315424180a6) (w 0x14c2b6829c82c3 0xa5e31f863113ea 0x19ca154c0070215 0x110c32c42b58d12))) (q (q (w 0x18443287aa857f 0x238c16889948593 0x24844268730859b 0xbae07c853485ab) (w 0x181a17fc5ab0195 0xa7a187c9c10aa6 0x3740a2431384ca 0x124c0f181d0863b)) (q (w 0x20620e8c37912be 0x21c44e41e38716 0xb2c28d431f8342 0xb1c2b585a105f6) (w 0x1922165c4f50ae2 0x4244464327937e 0x5860b0864a8213 0x1f4a196c3b701a9)))) (q (q (q (w 0x1cc219bc6bb104e 0x18c21aec4790bba 0xcfc1d24363878e 0xc5c029436b80e2) (w 0x31e47280c686eb 0xdc18287191175 0x53c0a88373007a 0x13c0ab88e5024a)) (q (w 0x5941d08604806f 0xde0ab80370c2e 0x5960ab85f70d89 0x5f416d83050231) (w 0x5960b281570652 0x18a1b9c9e702f1 0xe5c09940638b56 0xbd2024c30b0092))) (q (q (w 0x20405380ad03da 0x2406b8a9b04da 0x60418589cf0092 0x1232024c24d04a6) (w 0xd5c22e890d069e 0x15b414e81830b56 0x189c073804f00a6 0x200c02486630586)) (q (w 0x94c31882590302 0x18ec0ab8165049a 0x74c0158037009e 0x145c2c44049806e) (w 0xdc024893c814f 0x59a024c9a3006f 0x21c31840ad806e 0x74e266848a82cb)))))))) (q (q (q (q (q (q (q (w 0x18c20f6c5d30c61 0x31c4a1424b8496 0x55c01b8049015a 0x1264778324806f) (w 0xa72056c16b0741 0x8b41ba40c78576 0x1ca41aa83bc82d7 0xb8c318430b8006)) (q (w 0x1bb42a0834485c7 0xac419a8428868b 0x37401f829d081a 0x46e08d852a869f) (w 0x36006800f0aa5 0xce01880330b51 0x18c21aac0f9053d 0x27243184357847e))) (q (q (w 0xe06110831886fb 0x195a134c2690c61 0x229a1c5c62d067a 0x4dc51043978066) (w 0x2254318413792a2 0xe8e11085a0873f 0x6b21d4c1170f01 0xf4c07541ad847e)) (q (w 0xee63128447047f 0x2a021dec22b0415 0x291423543c18ade 0x86e10d8630878f) (w 0xd121ebc9dd0a35 0x51c1af800f082e 0x14ec217853504ba 0x168c216838300a6)))) (q (q (q (w 0x51e2c883d305e2 0xc2c36882a90145 0xc410640a3810e 0x294431842a9832a) (w 0x51607a81448617 0x18c21a2c07302d5 0x17d403a438393b6 0x1cbc1d8802906ee)) (q (w 0x1d602d839b03fa 0xeba10fc21f0c61 0x1fc31843db90b6 0xf7e29388a680ff) (w 0x279c28988930595 0x13d42b882c700d6 0x4ee09d89be8597 0x96a1f0c3d30801))) (q (q (w 0x221c3d38a21048a 0x96e23c83670d5a 0x8d615c82350631 0x9aa038c0710289) (w 0x25c4207414585a2 0x9ae35d8337104e 0x20b219bc46103c5 0xac3184367883e)) (q (w 0xe361c681388057 0x18439088810f55 0xec444d889887cf 0xf0c04387608763) (w 0x3bc0538342810f 0x14b2053c0f901ea 0x148c271829f00de 0xb0c14e43ed89fa))))) (q (q (q (q (w 0x100637e86308587 0x100e3298a430cad 0x18c2123c2470c61 0x7f40d34197832e) (w 0x67e0cf8630834f 0x18c2049c0930c61 0x23c31841a38346 0x26e0fe809a811f)) (q (w 0x18c210cc2190c61 0x7f40ed42498492 0x7660ec863083b7 0x18c20d0c1a10c61) (w 0x20c31840898112 0x85610a86308107 0x18c2109c2130c61 0x844318408d811a))) (q (q (w 0x6660cc86308423 0x18c2121c2430c61 0x83c318423d847a 0x8ee11d8630841f) (w 0x6aa202c7130c61 0x1a4c31841ab83fa 0x105e3ac8630880f 0x231a20cc7af0c61)) (q (w 0x7f446a441f83fa 0x10a64518630884f 0x18c2216c6b70c61 0x1fac318442f91fe) (w 0x110e4b78630887f 0x18c222bc6fb0c61 0x7f4424445b92a6 0x118e497863088bb)))) (q (q (q (w 0x18c2234c70b0c61 0x176c318447188f6 0x120e35e863088f7 0x18c2245c9df0c61) (w 0x7f43ed448d9416 0x128e4b586308927 0x18c21dac1fd0769 0x166431844a5912e)) (q (w 0x12de37a86308957 0x18c2267c1fd1045 0x279431844d78f1e 0x13ae474863089c3) (w 0x18c2278c1fd0fbd 0x2a5c31844f98dc2 0x142653c863089f7 0x18c2020c0410c61))) (q (q (w 0x265c318443b8876 0x36e06d86308a27 0x18c228bc1fd0ab5 0x193c31845318e22) (w 0xfce0fe83f28a6b 0xf520cec19d0c61 0x7f41a643d583fa 0x95e12b8630869b)) (q (w 0x18c229fc74b0c61 0x7f40af407980f2 0x916122863082bf 0x18c22a0c7d10c61) (w 0x151431841ad835a 0x112e22586308a8b 0x18c2247c48f0c61 0xd431840e181c2)))))) (q (q (q (q (q (w 0x58e0b18630806b 0x18c214bc1fd052d 0xc7c31842d585aa 0x7f60fe8738863f) (w 0x18c22a3c7770c61 0x1d43184087810e 0x28e051863080eb 0x18c21d8c3b10c61)) (q (w 0xdc32c454992ba 0xf2c23088ac8a97 0x103c19a83cd08a2 0x15b414f80dd0822) (w 0xf3627e85ad00a6 0x250a043c24b010d 0xf0c53e4411810a 0x120441587c888a3))) (q (q (w 0x12b611684ac8903 0x19922adc2f912e9 0xbec02c4573888e 0xe1c04a4059893a) (w 0xd2c199409586a2 0xe062b883808697 0x1a7223bc81708ed 0xe5a2bec1cd0446)) (q (w 0x176029853b00ba 0x14744ee826509d1 0x146c2dc89e10322 0xbe417d87c702f2) (w 0x16b427a8571062a 0xbe41c8419189fa 0x13d42b883150b42 0x27aa18ac4fd0b5a)))) (q (q (q (w 0xd5c41243978572 0xcd441b88568b0b 0xf6e42d83db075a 0x1cba118c7c70461) (w 0x211419945899296 0xcca2c9c367104e 0xd9e1b388270e2e 0x16920d4c3b30351)) (q (w 0x9e402c45998456 0xebc023834a80b3 0x215c1d6434b8d32 0x16c06789588b7f) (w 0x14c2f985a50562 0x59a067c22d01fa 0x148207ec943023a 0x21f4091452187a6))) (q (q (w 0x1662091c1571286 0x11b22ccc60500d2 0x524333446d8442 0x44432f45c18cd2) (w 0x105e20b81808223 0x18d431f85eb0bfd 0x2ec47a84c88b93 0xe0a2e9c0ef0172)) (q (w 0x3e4235829f00b6 0x4221c1c56d0a76 0x772011c0230126 0x14ec02d807f114e) (w 0x65c086407f80a6 0x17b4323409385ae 0x23d44bb84c28213 0x7762238666832f))))) (q (q (q (q (w 0x268a0cdc2bd0335 0xac49b446b81c2 0x176e0a4863c8987 0x17b22eec1cb0221) (w 0x174431045df857a 0x3e42e445eb8c3e 0x16cc0d945c989c6 0x139a0d9c9dd014e)) (q (w 0x109445344e78a5e 0xec42ad805b0a02 0x7140e5837706f6 0xac32386610222) (w 0x13d42f1853b0c4e 0x191c11a85050b7a 0x14c2bd86610056 0x17140e841c58c76))) (q (q (w 0x269c03680710bea 0x16f40e280718ca2 0x18ec02985050a76 0xac4d141c58c4e) (w 0x118433e41c5838a 0x1b942e882210e62 0x191c31d81ad0cc6 0x6b627a85d50056)) (q (w 0x171402e82bb0321 0x15ec2c681ad09b6 0xac30280530c8e 0x12a431d86270cbe) (w 0x24da0c8c1c5010e 0x21c0c8815701c2 0x1c43134191838a 0x141429d85bd0c76)))) (q (q (q (w 0x11aa038c19100a6 0x1c60e2807102ae 0xcac218849f0a0d 0xf441ec82670abe) (w 0xb1c2ac84c503ca 0x14c2bd8291099a 0x141434284f50baa 0x171432f84fd0b9e)) (q (w 0x152a0c8c04f0c8e 0x198c2e281910636 0x3403a419180e2 0x3742a984e3066a) (w 0xb4408682ab0306 0x594246818112da 0x29c203ac0930142 0x76402082f508f6))) (q (q (w 0x12340c0858912da 0x10606f809302ca 0x24da0d6c1650919 0x10602780370082) (w 0x71619883bb0b09 0xb442c983bb0e91 0x234049839f0302 0xb44086432b8de2)) (q (w 0x24c0d282150302 0x16fc33883ae86f7 0x28aa1e8c4470763 0xbd40c18213066e) (w 0x229c06e8115055e 0x16c029853b09c6 0x15ac0d8855a866f 0x1414342823702b2))))))) (q (q (q (q (q (q (w 0x13c32386610222 0x17632f85c500ba 0xcae06f832b0011 0x5141b381c50301) (w 0x6020e2c0930656 0x10144bf832b86ae 0xcda212c0090de2 0x1094003858906f6)) (q (w 0xf4c13088070c2e 0x1740e286590bae 0x168c2e780750c0a 0x189c32f82f109fa) (w 0x64404980df0082 0x17c378404180e2 0xdac0e8405d834a 0x4fa02fc379088e))) (q (q (w 0x189c19d83d306f2 0x1d62a583270ca2 0x16542de806d00bd 0xbc42fa85050a4e) (w 0x189c32f89a70ca2 0x1c4027804100ea 0x7c21684568083 0x95c20c85890042)) (q (w 0x86020821d0d9a 0xcec2eb83d30465 0x173c31d865f0ca2 0x196401084fd0b36) (w 0x972010c041043a 0x115c06e805f923e 0x87401186590df2 0x40c04781548047)))) (q (q (q (w 0x113426e855880db 0x111c34283d30a9e 0x196432f833b0a0a 0x8c038c6630ca2) (w 0x8e0108041043a 0x190a03ac12302cd 0x29c44cf41239042 0x10ec23d82f5054a)) (q (w 0x115c0d7805d0096 0x8c36680df0956 0x4fe020821d0042 0x7641bd81af02a9) (w 0x71638f845a8323 0xbdc2b587090a49 0x87c11082f50306 0x12dc04484630096))) (q (q (w 0x22044c21d009e 0x644044806d091e 0x1040118021027e 0x87406f847080db) (w 0x86c04780088113 0x2240c985a10442 0x4b408a804f043a 0x71402e82b10256)) (q (w 0x84036812d0256 0x13c07e80410046 0x18a2010c0410042 0x18e453040238292) (w 0x17ac31640418cb2 0x188c4c185b080bb 0x2262ed863e80db 0x18fa011c0230c55))))) (q (q (q (q (w 0x24da047c64101d2 0x15240c0413f8486 0x22ea0c8c1a51006 0xee431141c58606) (w 0xcf427341d18c52 0x95e2f88a1a8467 0x192432184210c01 0x29fc4fd86868607)) (q (w 0x184219bc2f10b46 0x25b219dc64307ee 0x1a2a11ec243047a 0x8f42988219033e) (w 0x8f61e982ea833f 0x117a175c6590c76 0xbac19a86db042a 0x54c010886b0c4e))) (q (q (w 0xde629c85ec86d7 0xb9c1bc89ef130d 0xbdc0ce808f12c2 0xb9e010836b05ea) (w 0x7bc02042ef85de 0xd2c197868d066a 0x9c4202808d009a 0x106010886b0012)) (q (w 0x191c33086e502b1 0x6040d681eb0c0a 0x14240ce804104da 0xac17782e70042) (w 0x18ec37282988083 0x60c029856d04c2 0xac17380211036 0x87c12181f082b3)))) (q (q (q (w 0x5f40cc842904e2 0xb9c010804102b2 0x4fc214404185de 0x84015804102b2) (w 0x85436d404185de 0x1b6a09fc35111a2 0x25120acc9f308aa 0x1cc425d8159042a)) (q (w 0xcf431b4199834a 0x18ec2ef864683d7 0x11b42ea867483df 0xaf426681a509ea) (w 0x198c01580410c8e 0x45c19d42438c76 0xfda173c6210c22 0x18dc3078117822e))) (q (q (w 0x45c30e42ef8c3e 0x190a08bc62d0cae 0x1942197c621067a 0x189c043833d867a) (w 0x55c2a580e1126e 0x90e0208243010f 0x198c0f7c2f703dd 0xdae01084fb12c2)) (q (w 0x18441e984330751 0x1834219850a86f3 0xea631083210e82 0x90c020836b05e9) (w 0x25842458a9486d7 0x8402084fb0492 0x22cc1f343b98486 0x84270836d080a)))))) (q (q (q (q (q (w 0x264336805487cf 0x1c062839f081e 0x34c0c0842f11e6 0x15601084fb04e2) (w 0x16c45a80dd0db9 0xaf41d1821b05aa 0x26633186470c76 0xf2c3cd87bf0015)) (q (w 0x18b43a086230bf6 0x7b404c86210642 0x1540bf826d0012 0xf9c27082e904c2) (w 0xdac01082430772 0x60c10c400b8082 0x17442b682210532 0xbbc08b82bd00a6))) (q (q (w 0x9841f3800b05ce 0x104121836b0772 0x18ec15e83c68017 0x16c0c186590c8e) (w 0x604217839f0432 0x156331802109f6 0xa7c2b285cd13d9 0x14d40c1863b01f2)) (q (w 0x1964130805504da 0x1d042f040558cc6 0x198c32c80550c3e 0x18d407c837880ab) (w 0x158c1c0821a8133 0xaf436e829b00b6 0xbf41d4411781f2 0x7aa0f6c6210c1a)))) (q (q (q (w 0x1d040a64117822e 0x1541c5832f022e 0x9841dc800b0cb2 0x21c121804106d6) (w 0x10cc2c8400b8082 0x156179800a8083 0x14ac043c0f90c75 0x1bfc52f41178cb2)) (q (w 0x1c9c31d856f0a66 0x344209414d8cb2 0x142400442438192 0x185a138c1270252) (w 0x196413880418082 0x2c08a802110d6 0x57419d427180aa 0x88401589cf0c2e))) (q (q (w 0x196402d84e10436 0x45401083c1114e 0x168c29380550016 0x18320aec27105e2) (w 0x19641fb84e1139e 0x168c0ae86231506 0x454010827105e2 0x5340f6415d8016)) (q (w 0x10fc4e7886905c6 0x5740108509022a 0x189a0f6c00b00aa 0xdb44e7814d829a) (w 0x2c08a850903da 0x7b6010805502ba 0x9c607080ab1025 0x9c419d82bd0f35))))) (q (q (q (q (w 0x90c2078455082a 0x32410d8219022a 0x8421f80d1024e 0x18e448f855081a3) (w 0x100413882b108aa 0x198c10c84fb12c2 0xcdc19d42438436 0xbbc06886590486)) (q (w 0x10fc331812703e2 0x2c08a80210436 0x3460f6815d00aa 0x174432b83f70c39) (w 0x7aa0f8c2ef0676 0x64c02d86630336 0x68c270821f0cb2 0x7c409381290012))) (q (q (w 0x344110824900ba 0x454010815d03da 0x268202ec0550016 0x84284802b139e) (w 0x34602e80550016 0x4a60108269139d 0x4540aeca7f0c25 0xbc42d1854b006e)) (q (w 0x2c02e80d10252 0x92c093843e81a3 0x34407089371342 0x154005805d02ae) (w 0xb9452383628017 0x8400581a10946 0x298433e865c80ab 0x15c42ba85970bb2)))) (q (q (q (w 0x24dc0cc82210632 0xd64158831f004e 0x7c28984eb01ba 0x25b423082ad066a) (w 0x7643d984590616 0x684033804f034a 0x7e010800b00aa 0x1d0425a84b30a1d)) (q (w 0x37415884e508b2 0x92c27c8513126e 0x36c02d86630442 0x13c00f84690432) (w 0x2c02a81a100ce 0xedc3f6400b8042 0x13b4279828d003f 0xcb416e402784da))) (q (q (w 0x5640138285013e 0x6041768a7304da 0x2c09f81a509ae 0x13541ee40278042) (w 0x156136828f01aa 0x18e4271859f042d 0x59402ec45908c2 0x4fc013805b042a)) (q (w 0x135c0c082ed14e6 0x54c00581a50042 0x27c02a40278de2 0xe341bf405581ae) (w 0x20406a83ad07d6 0x15416c804d013e 0x136176826d01ae 0x105427784cb04ad))))))))) (q (q (q (q (q (q (q (q (w 0x45c2ce85e3021e 0x1c9c32c82f109ea 0xb642d0809880ab 0x60431380550562) (w 0x13432c81a509ae 0x135c0c086f103b2 0x117c19a8221034a 0x8440058095041e)) (q (w 0x9e0a98021004e 0xcd4036823d03d5 0x1504270845f0cb2 0x1360e580210346) (w 0x9c0ab81911345 0x9e179800b009a 0x22026c10b0591 0x22ec0c08407011a))) (q (q (w 0x1560108027033a 0x1a4401c876f01b1 0x13b42778455094a 0x27bc17a88af04f6) (w 0x23410f8829033a 0x13b435584ee8073 0xb6412382f5115e 0xad2040c21f0602)) (q (w 0xb7c1fc409585ee 0x189c04a82f504fe 0x18e426a8659086e 0xe4040825f0696) (w 0x5fc0048405011a 0x67402683e300aa 0xe601380210016 0xbd447980d30f55)))) (q (q (q (w 0xd441be81810612 0x14c1c1863a80ab 0x16c04384e28103 0x7cc09c8389071e) (w 0x9840d686270102 0x19640ce89ef05ea 0x6044f782f5018a 0x840058055033a)) (q (w 0x15601c8007004e 0x110c31385370569 0x21e010800b10ce 0xbdc4b085c90b4d) (w 0x9840408626811b 0x86c02d808d05ea 0xac43de810e8103 0x115417885a10b3a))) (q (q (w 0x23610f872f066a 0x23402d821300b9 0x88411d86270132 0x19640d680070102) (w 0x9c0ce8181010e 0xe402a80210016 0x28c15a85a680ab 0x13bc00f802106a2)) (q (w 0xc0414482830516 0x9b417a82f7060e 0x9c005803900aa 0xe64f788ba803f) (w 0xe4c01a802b02e9 0x209c02b81330272 0xd6184800b081e 0x47a02ac35503d5))))) (q (q (q (q (w 0x2a0c14f803101f6 0x15b402a861f00da 0x60c17880530b46 0x31401a865906b2) (w 0xbd4479826101a6 0xe405a81810612 0x9c0108131033a 0x1c3c1694031803e)) (q (w 0xc401ac7270c4e 0xac12f4031803e 0x11543b7821900f2 0x42c02888b50272) (w 0x13b423f8009104e 0xe6010800b09de 0xd640c18639053d 0x18ec029856d0072))) (q (q (w 0x9b413f828104f6 0x8418382f504c2 0x9c018817f02fa 0x7e00f8035003e) (w 0x21a40264031939e 0x4540108031029a 0x1c9c1694031803e 0xc44e78115006b)) (q (w 0x1e1410f401f803e 0x59420b40318346 0x189a01cc4c3035a 0x27bc17a826100aa) (w 0x152c029856d0306 0x13401589a0809b 0xdc0ce803906b2 0x840138031003e)))) (q (q (q (w 0x168c4e7815c809b 0x13408a803905e2 0xc400f854b006e 0x268a01cc021004e) (w 0xe400581571006 0x840138031003e 0x23cc064843e803f 0xdbc1d3880104d6)) (q (w 0x7d44fe8357073e 0x842a281bb0302 0xa0413d8950804f 0x40438186588063) (w 0xbd408a89cf006a 0x1cc412284150062 0x68c013817f14e2 0x21dc22c8545066a))) (q (q (w 0x84005801f08f2 0xba40f989c4803f 0x14fc15782ad033e 0xdec10c8483009e) (w 0x68408682d10a8e 0xc600f80210016 0xc402589ef05e9 0xb442a3837b0126)) (q (w 0x8400581a1021a 0x159c2884031803e 0x14fc157819f0a6a 0x1c9425884e501ba) (w 0xc44d083190aee 0x19c027848308c2 0x864110805b0562 0x434168854706f6)))))) (q (q (q (q (q (w 0x198401081a10016 0x1fc0044031803e 0xac402781271346 0x151c018803b022a) (w 0x684005810d05a2 0x4ba01cc021003e 0xec01c89570a7e 0x43416885470062)) (q (w 0x8400f81a10016 0x151c1bd82190656 0x684049810d05a2 0x2e010800b003e) (w 0x1b3422b840711e5 0xc629b85e8803f 0x840d2844b0011 0xe6005812b025a))) (q (q (w 0x181411b89410931 0x170c0b185670cc2 0x123201dc64709ea 0x21bc30b404d8106) (w 0x191c01d87270cc2 0xe400f84f50bc6 0x30c015817f034a 0x7e010800b043a)) (q (w 0x9c0bd82e10d71 0x27b2015c01f02fe 0x173c0f782f504c2 0x694331865909fa) (w 0x137a01dc21d0186 0x23cc17b83090bf2 0xac01d8157029e 0xe402680270cc6)))) (q (q (q (w 0x84061817f034a 0x7e00f800b043a 0x69423486cd13a9 0x684005821d0186) (w 0x182a005c021003e 0x7e3168667045e 0x185c23e8305136d 0xbc429382f7060a)) (q (w 0x9e0b881188043 0x9c4db872707fd 0x8417a82610fba 0x13d42f182f10a4e) (w 0x7a010c4fd0b9e 0x56c304402781d2 0x9c31584870057 0xbdc182808f0c2e))) (q (q (w 0x1312013c2f10a4e 0xe627e85cf0b8a 0xe4266801f12ed 0x9c17a82610fba) (w 0x13f42e785dd0042 0xbdc3cc401f8016 0x20ec30d4021860a 0x84315863f1436)) (q (w 0x94c1914021860a 0x27a4274402785b6 0xe627e85230532 0x20f401dc2b10c76) (w 0x9840138181049a 0xbc4293802105ea 0x186a010c4f50bc6 0x3cc31584870056))))) (q (q (q (q (w 0x9e1788527060a 0xb6c19181c3133d 0x122426c84ec8057 0xec407843507de) (w 0xc9415880388077 0x60401d81730c76 0x22ec13080c50056 0x7c010802705ea)) (q (w 0x192a00fc00b0bba 0x11bc4d7402183c2 0x2632013c62b13ea 0x1674310864d01f2) (w 0xae31d854b098e 0x18a436a813d028d 0x81c104869d1356 0x152c28286c7045a))) (q (q (w 0xae005802b0c76 0x8450681490c91 0xe62e080230112 0x3e4015846f052d) (w 0x22401180390a96 0xae0e5801f0016 0x1924326882f0c69 0x1360dc84ac8077)) (q (w 0xee28286850075 0x13439f40518016 0x1bc05a8039093a 0xbdc13c83171176) (w 0x1440e085f3045a 0x13d4029807b0b86 0x84015801f0016 0xae005801f00f6)))) (q (q (q (w 0x13f4291803b004d 0x13619083708077 0x8b409d850d0cc5 0x13d42e1800b093a) (w 0x18ec013803b009a 0x1754291802b0a96 0x7c00584f509fa 0xfb420d80a6804f)) (q (w 0x154c2328467039e 0x19240e3818d0292 0x22ea015c5050d0a 0x1a744d881cb016a) (w 0xacc0378059031a 0x17cc11a831705ee 0x14c015822d1422 0x1b1c27a85c30ae2))) (q (q (w 0x6a449c403b8a0a 0x1e94102855300b6 0x23d4044816b0d2a 0x16ec01d863d0c6a) (w 0xee27a85c31522 0x82c1bb83ab0c45 0x1e9419a83b3073a 0x111c2a98695045a)) (q (w 0x18a430f8621031a 0x16ec2e186c70076 0x136c54884f50a0a 0x98c15982988077) (w 0x15f41cb8314809b 0x148c02680518ae6 0x141427e86c70d0a 0x18fc33289f50c96))))))) (q (q (q (q (q (q (w 0x136c00f800b0076 0x16ac0054027804e 0xa7c1a0852c8077 0x6340a4855308ce) (w 0x1cfa02ac649038e 0x82c15c826500de 0x26bc0268207053e 0x3e402a822d0076)) (q (w 0x1b1c31d854b0016 0x13f429185050d0a 0x7c4d180268077 0x223c4ee829c803f) (w 0x2294535804d0ba2 0x1ac03984fd0a46 0x10ac1b28230804f 0x15c42ea84a7092a))) (q (q (w 0xadc14c4057857a 0x6240bc405d84c6 0x73c0e684470a3a 0x138c2aa85d301ea) (w 0x1742e785050d0a 0x19e27e8523031a 0xefc19888cb0b0d 0x1b6282868507b6)) (q (w 0x13042bc81e706e5 0x111c13281890e7e 0x1cc032806d0806 0x174033805b00de) (w 0x173c29185050d0a 0x1b6005818d09fa 0x3d40db81cf0a05 0x138c2bf85550ba6)))) (q (q (q (w 0x63422784fd0b9e 0x182a03cc5050d0a 0x1cc0328657135a 0x774227846100f2) (w 0x1a14254818d00da 0x16da036c00b0a0a 0x12541b284731122 0x17540c282950f36)) (q (w 0x1ee07a84cd09ea 0x1cfc16081b70929 0x1ec02e820b041a 0x138c45385d301ea) (w 0x13d42ea82f10a4e 0x173c29185050d8e 0xeb203dc4cd09fa 0x181c1df83c30b06))) (q (q (w 0x16c03980650ca6 0x2c036866700f6 0x794053406d8952 0x174c16587830a4a) (w 0x141434284f50baa 0x13340c684fd0b9e 0x19c035807300de 0x17f43ab852480f7)) (q (w 0x1ec14e407f857a 0x16c032802700fe 0x63427e852300ce 0x1cc3aa8656804f) (w 0x1e4305833500b6 0x19340ee80af0ea2 0x141434284a9004e 0x17441128056804f))))) (q (q (q (q (w 0x9c3338649099a 0x2c27a84a900da 0x15e51582f4804f 0x34250802f0e79) (w 0xbe2aa84c10b52 0xf92013c0270c4d 0x9dc2f284b9070a 0x154a036c0c10002)) (q (w 0xcc036818f0026 0xbc429384e3114e 0x13f42e784c50bc6 0x1754282868503ca) (w 0x9c31d406d89ea 0x209c1e6407b803e 0xa7c15880f90cb2 0x13f4291818d0532))) (q (q (w 0x6e44d740818016 0x113c4f083610686 0x181a041c18d0ea2 0x1cc03286531412) (w 0x1e62238078810f 0x162c041c4470105 0x9944f3851f0b6e 0x12a41ed83310102)) (q (w 0x148c282868509b6 0x1bc02d818d09fa 0x206005806b00e6 0x6c4017c73f005d) (w 0xa7414f80bd04ea 0x154c1b081b30a56 0x1cc03584471462 0x12a40c6807900de)))) (q (q (q (w 0x148c282868509b6 0x92046c00b09fa 0x7e445d80b3000a 0x16fc25d81f71316) (w 0x181c0c083c304a2 0x1cc03280870ca6 0x2c046813500b6 0x6dc0e68476804b)) (q (w 0x189a043c57f0aaa 0x9600f807b004a 0xd840db851f1009 0x154c0f1820b0026) (w 0x2361e183d080f7 0x23e02d89390f2e 0x8e2012c0250c75 0x155418881b503be))) (q (q (w 0x4ec32440938afe 0x1abc0508092812b 0x12a42bf82210652 0x2782049c2b102ae) (w 0x29ac223807f0362 0x9540c0407f8952 0x1fa04cc6b90652 0x16dc04c86510102)) (q (w 0x16c039806513ce 0xac413282630126 0x55c0c6829d053e 0x1a142a5863b01f2) (w 0x2c27e85230a0a 0x199c15883f080ff 0x60412a89490652 0x175403f80950ffa)))))) (q (q (q (q (q (w 0x152c0ab801f09ea 0x2494127407f804a 0xa741fe879a8103 0x154c27e85230b8e) (w 0xf0c49b4099831a 0x134043805b075e 0xcd404086210132 0x154c23083610c46)) (q (w 0x1a142918a310882 0x18a40c6850509fa 0x55c2a5863b00fe 0x7c254800b004a) (w 0x984073829e803f 0x148c0a481cb05ea 0x960c6830109fa 0x624132806f005d))) (q (q (w 0x19a42b987dd00ce 0x14143428273004a 0x502012c4fd0b9e 0x73c0bc851b13ba) (w 0x12741148111039a 0x9cc01286650cce 0x13d42e182f10a4e 0x154c35483c8804b)) (q (w 0x29cc110818d0afe 0x2c432f804d8602 0x200c53984930152 0xfb2012c301004a) (w 0xac2338345014e 0x28c41b081cf0b7a 0x6342a985050d0a 0x8601c802100cf)))) (q (q (q (w 0x1b1c0158067040d 0xae0c685050b7a 0x136c01580510c95 0x1b1c139818d0042) (w 0x162010c5050d0a 0x8b4508869f057a 0x9401086650c92 0x8627a85c30ae2)) (q (w 0x124c05480b10099 0x96180880314e6 0x99414f80bb0991 0x81c2bf800d0e7e) (w 0x18b40128621045a 0x634518874d08ce 0x84314862b088e 0x141434286c704e6))) (q (q (w 0x18ec27e85cf0a46 0x15e2010c01f0016 0x1b1c104402b831a 0x3bc18940398a0a) (w 0x14615d85a0809b 0xf5a033c30114e5 0x138c0e681cf030a 0x141436380390416)) (q (w 0x20612c806680ff 0x181c04080510c91 0x9cc005807f00ca 0x80c02689e680a3) (w 0x19c3248893026a 0x9cc01380510442 0x13f42918021003e 0x20a028c6290016))))) (q (q (q (q (w 0x1cc28f858b0b72 0x634254804d00de 0x15fc313802d09b6 0x148c28286850056) (w 0x9c005805109fa 0x234300407f8042 0x1cf2040c05b114a 0x19404082250446)) (q (w 0x13403c806f00d6 0x141434284a904e6 0x1e60c684fd0a46 0x1884112822313d5) (w 0x8840338079088e 0x9cc01384db00fe 0x1a1401084a9003e 0x2c028818d0a0a))) (q (q (w 0x7342e98186804f 0xe410584e3039e 0x13f42e785050d8e 0x1414342808e80a3) (w 0x88c0c340798c3e 0x136c033807b0c6a 0x1fe11084a904e6 0x19040cb897700d9)) (q (w 0x1442e9803300fe 0x9cc03c84e3114e 0x141436382f10a4e 0x187c31e84fd0b9e) (w 0x2c010802711ea 0x96449e4021803e 0x1cfa013c1570f1a 0x13403780810572)))) (q (q (q (w 0x634015857f135e 0x152c35780950142 0x13f429185050d0a 0x29c417a40518016) (w 0x13c413084610c5a 0x7443b28a310132 0x173c01380510c52 0x2c28284fd0d0a)) (q (w 0xdc00f827302fe 0x146010863b0a96 0x1494049800f005d 0x13418881b50f06) (w 0x152c04a818d135e 0x3e00584fd0a46 0x6342be80990721 0x3c31484470c42))) (q (q (w 0x14143638685004e 0x7c139800b00a2 0x12a4010863b0a96 0x9e1808048801f) (w 0x72c01184f10465 0xc9c011c17f004e 0x55c01b854b001e 0x9e005801f0042)) (q (w 0xdc2a580230075 0x3c010801f02ae 0x99439e402f8016 0x1d942be800d08ce) (w 0x58401786210962 0x9cc015857f005a 0x141436384f50b86 0x3c01184fd0b9e)))))))) (q (q (q (q (q (q (w 0x55c01b854b0c76 0x9c005801f0042 0xc4402a864a801b 0x18ec2a580f9135e) (w 0x13f429185050d0a 0x9c0c6800d0a9a 0xdc0ab801f0046 0x3c010863b0a96)) (q (w 0x270c0c0400d8016 0x3408a8120801f 0x1314132873e803f 0x155404384cd0312) (w 0xd8427e85cf1096 0x1a14518818d0aa6 0xac435c40218a0a 0x8840098731053a))) (q (q (w 0x13f4291857f0042 0x28c4230818d0aa6 0x8625485050d0a 0x114a00fc01f0c4d) (w 0x80424c83770732 0x22424e87a5040a 0x16b427a85c30c7e 0x23d427f85bb09fa)) (q (w 0xec2011c05b0c7a 0x18dc02d80230786 0x297411388a70bfe 0x7c47a861f0c7a) (w 0x14c27e853b0b5a 0x36005800d022a 0x284411a822d1361 0x14c29484f50ae2)))) (q (q (q (w 0x2c2f38134803f 0x9e39f820c8047 0x1ffa011c0230c4d 0x974175835f0236) (w 0x6fc1ea402b8cb2 0xaa016c8d10b02 0x1ac32c80f90736 0x3e422484e300de)) (q (w 0x34011802d0cb2 0x3631d86270016 0x1cc02984750889 0x191c328822d0047) (w 0x1984005800d009e 0x14ec18e85a48057 0xbe0368558805b 0x155a015c02b0c4d))) (q (q (w 0xbd4105811507be 0x88412881e90da6 0x27f415282a104d6 0x60c1668181133e) (w 0x16bc3e688770296 0x2c015800d08f2 0xc5401981868077 0x88c05b844705f2)) (q (w 0x60c03d40498bda 0x111c1588033021a 0x111405b84db0092 0x14c2948023044e) (w 0x126254865f00e6 0x223c2a18195004d 0x1b241a14027844a 0x154c40c89e106c2))))) (q (q (q (q (w 0x136223806f0406 0x61c15784d30ff1 0x2dc019807b0306 0x13427188a701ba) (w 0x149c2238223044a 0x16b4029852905e2 0x2872026c4fd0b9e 0x6c429e810d0b6a)) (q (w 0x168417d82f90562 0x13f42d684db0ad6 0x20c4024865080a3 0xac006800b0076) (w 0x14742a182a88077 0x1261128893111e 0x2a7410684910989 0x1574009801104ce))) (q (q (w 0x1334008c88f004e 0x11241488663058e 0x173c2bd82f10b2a 0x111411380b709fa) (w 0x8c03980530a52 0x3401d88310016 0xbc42ca80108027 0x14c29484fd0b9e)) (q (w 0x2f43a3401180e6 0x138c03782cb017e 0x8e27e85cf0a56 0x9e05c80bb0795) (w 0x1942036c06f0595 0x1e0c01740138026 0x2294324864d099a 0x2c006804f0522)))) (q (q (q (w 0x17b203cc03b0026 0xbe42b084c50526 0x63c0c3851d09a6 0xc5c019822300f6) (w 0x13f42e7866703ba 0x2dc029852900e6 0xc5a019c445044e 0x2dc02980730022)) (q (w 0xba008c445044e 0x44017c4cd088e 0x1cc01984cd058e 0x1b2008c0530af6) (w 0x28040178023004e 0x1e400886530cae 0xa44005803b0026 0x189c01584a9001a))) (q (q (w 0xac427b85ec8023 0x60c0ff810d0982 0x134c29e85b513c2 0x88c27e85ad09b6) (w 0x32009c051044a 0x8b402c402b9062 0x170c26d85f31422 0xce330800b09ea)) (q (w 0xa8402b403b8892 0x45411081cb06ba 0x14a4453802d041a 0x15e2d7818308f2) (w 0x16c03288cb0b7d 0x2c01d847900ae 0x44178852700a6 0x1fe201dc02b001a)))))) (q (q (q (q (w 0x19942b980a50026 0x173c271816b01ba 0x1acc0d5405789fa 0x2c2f982b1021a) (w 0xce424f83ce80db 0x1342ac85530982 0x14400982030402 0x1bc03686650ae6)) (q (w 0xe6c005805700d6 0x1472009c0df09b6 0x17b417c889301ca 0x6ac014810d0562) (w 0x884052893b0d16 0x229c01680dd016e 0xbc4293800b09c6 0x126c24b402d80a6))) (q (q (w 0x168411082010976 0x11741bb810d0562 0x19446585bf075a 0xec009802d00b6) (w 0x2c27f85bb0056 0x4e006801101be 0x267a015c3c30fb1 0x43422e81ab02fa)) (q (w 0x19341f08644805b 0xee178859d009e 0xb2c453804906e9 0x149c01180f101ee) (w 0x15ec163852905e2 0x17540e9404980a6 0x198c030841509ea 0xec026c58108c2)))) (w 0x198c02486588077 0xa44005804d0076 0x44009800d0892 0x77)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1992482575180009390086),(5,46),(6,12215107616),(7,869293695404605585),(8,13825720352),(9,136899801120799),(10,136903694803081),(15,2292073234042394550116668582019078),(16,72844901538918501043265550),(17,4464404825654161563670),(18,75264487577460287507718191),(19,7784816659),(21,72845418363030383189123208),(22,75264524637583275776327727),(23,36573806315841937251491854),(24,16644571292),(25,1121528255456223264),(26,13825703962),(27,1761313),(28,26391433527310),(29,127004196470815),(31,14161666199),(32,10469695514),(33,932351236409368715),(35,936862535705043083),(37,136901480046743),(39,1581239),(41,432),(42,487335861681050177994891392373948454133782),(44,911160140858051884759569080368),(46,1396182408629755942),(47,136353803853846),(49,8486321959278500765718),(51,136902151151792),(54,616566683599622760963311673376),(56,136354878636238),(58,864791744440582177),(75,79169199677487),(77,7600707155339020124207),(78,69520835506133846121111594),(82,8486326530504804843567),(86,118208171581585),(99,1396151622304055318),(101,15435890726),(102,932332544174669959),(103,55314222974075996373114912),(111,13893034119),(113,648554084227735584),(117,6577340495),(126,105565398491169),(132,105557143257120),(134,136901547188390),(136,16108011562),(137,136903627759817),(142,100615985537169),(145,8486466157489234116622),(155,75264524642103369219375285),(161,118211393020039),(162,1121514516997644435),(165,1121528813870301390),(175,91280983579209279060885518),(179,12886179873),(180,1441187618577834001),(196,13208413748962376736809),(211,819747502366441519),(215,100615985488010),(222,716157013214765191),(226,58337386221991740048621714),(228,1080969473349263407),(234,9150666024530427109408),(237,94569476735023),(241,6980165670),(253,13651626560119993008178),(254,131951059410991),(259,11142342363015744405542),(287,6577381455),(288,440753200027979498089762521102),(301,75264524642103369622093968),(318,106114684551325),(323,12885368887),(337,75264635363109005356892328),(351,188030850367543),(353,1396182408629633046),(354,136355549855782),(355,1441218405574549536),(359,118209849516179),(373,117659958558751),(376,428),(383,126456051859503),(385,6774894322304493104983017079177230),(390,7084265876919166050368),(391,8486322008208110379024),(397,8120975447),(414,13825138719),(419,11806425149670160719904),(422,8855085709464812511264),(423,59489240974911546821687636308655530022),(428,1040449175492542598),(429,8486470661086043586694),(435,9187564034428744687763),(436,86871888756769),(451,113813212414094),(458,1121502421430042769),(464,118208238706833),(466,1504245711217672206),(474,1035946124077326383),(478,11142126180337421787150),(479,132505044328590),(482,1657456619905613871),(493,108207753141029769126404134),(500,16644751542),(505,8855085709465080946720),(506,132504104444049),(516,126458401448087),(520,932350686653440033),(527,1040440377788645423),(529,127004734316679),(531,8523364149785365889071),(539,1810588),(540,8486466158589753491595),(542,96718529974000387191210001),(544,463918595677020207),(552,1085481322938622097),(576,1121523315171246249),(595,11806461178467179749408),(599,13355376662),(607,1085495067303846033),(615,1121528813870039087),(616,117659959222411),(628,30790016974870),(634,413),(638,420),(639,416),(640,208914793332796),(650,8486466158039661658246),(651,11142482000994619482150),(652,13651626560120932646962),(656,6174728271),(660,3547439),(667,12886179901),(677,704545),(681,6912786470),(691,131955220938833),(692,43435675926542),(693,35738154827808),(694,3547447),(700,26391433527334),(701,3547457),(703,463901001410535438),(707,9150670554527931400392),(711,292764765259038737),(713,9187564034428744695989),(714,3514703),(716,1072111387912058471241662980128),(718,3514711),(720,35737886392352),(722,1072111387911702669827462397966),(725,126456051392551),(726,3449191),(727,136905372786854),(733,3416427),(738,1884259),(741,96722920708922994317451296),(743,3449203),(759,932332544376094859),(761,508942495779250208),(827,136354877808745),(836,10469253151),(837,100617327558790),(838,1117024664487002310),(843,75263749811297729922900116),(856,968374535870169230),(869,716152614698401870),(882,136352328237113),(884,113810192195723),(892,10671579270),(909,199018517487658),(915,1278045),(919,113812742193290),(922,136352328261805),(923,616564265231091863081573466134),(927,1918673076490464280582),(935,87421510336535),(947,202317723467824),(957,118211392749703),(962,15503319175),(970,119310837670039),(976,1441187618644819997),(979,1121528813870252208),(985,132506654793897),(998,136904701305001),(1025,136902151151776),(1043,136903762043084),(1044,136904701501641),(1048,1499200),(1056,113810125070481),(1057,932333094467485841),(1065,932345738851205255),(1072,7896026206101379858571),(1080,75264635363109004216041653),(1082,824246703410593939),(1104,869295894964723857),(1111,134702389682322),(1113,98416425255046),(1114,118210788769938),(1117,6936795525814429106322),(1120,6936809038262578765978),(1124,12214345785),(1127,118208238706835),(1137,1121523862846480534),(1141,87420973490319),(1142,968383331963191431),(1144,136904701386921),(1154,103916131229846),(1157,932332544376094855),(1163,968387730009702535),(1164,74960522092585459152912544),(1167,16644751449),(1173,113812943519882),(1182,10604380193),(1185,12886081569),(1191,1540278906820018231),(1197,188030850367510),(1228,114363102224523),(1231,136904768422068),(1233,12886196257),(1235,1687627),(1245,235859606175766),(1271,12684951709),(1277,927827290380312637),(1284,1121528812259319953),(1288,508942496047685664),(1305,103366039650347),(1307,136905372475561),(1310,132506654875817),(1319,1121496924475957398),(1325,864791189852258327),(1353,16643530809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2514688 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1bc01380010989 0xbc16384cd0046 0x20c433185c50cbe 0x15ec14880090052) (w 0xed427e85cf00a6 0x4c01d800b0286 0x1962000c00d0022 0x433185c50636)) (q (w 0x631380130076 0x360ab800f06d1 0x9f449e824d0301 0x360ab8803001a) (w 0xcf42a5400f91e2 0xfd449e40118002 0x268c00040138d12 0x55c1ca800c8047))) (q (q (w 0xc3c2892a801b 0xbac19a841f0d1a 0xdc007804f0022 0x3e011800b0002) (w 0x78a006c00d1279 0x198432f86770b56 0x3c011804f001a 0x8a006c0010016)) (q (w 0x189c000800d0026 0x53c00b809a8003 0x4140de400d82a2 0x4603b8860801f) (w 0x2c04d88b302a9 0x27ec4d383a48027 0x19840aa834700b6 0x107c19a800901fe)))) (q (q (q (w 0x1654000800b0c8e 0x8e029857b05e2 0x1e5415883c509e5 0x554323841f0b96) (w 0x15ec2e1802300ee 0x2b4005805309ea 0x3e32c8001001e 0x8e1ac8481034d)) (q (w 0x3e00783fb0016 0x3c0de801d0845 0x23242d0400f8002 0x3c00581c90c8e) (w 0x7646485ca801f 0x9e029857b015a 0x16432884410c75 0x19841168a110be6))) (q (q (w 0x432380270cb2 0x2c27a85c309b6 0x5f415184ee804f 0x1c014c8bb115e) (w 0xbdc15882f50026 0x2741f9834d0396 0x72400780010c8e 0xbd2009c00b004e)) (q (w 0x72c17b82b10052 0x191c04e83f3069a 0x9c0e48013000a 0x2842007c00b001e) (w 0x49432386610a6e 0x4005800f0027 0x16941168660801f 0x1ac4323805b020e))))) (q (q (q (q (w 0xcc323402780a6 0x1b433040298892 0xbe00780290c8e 0x169432283030c95) (w 0x5540de805b0392 0x9c2ca802f0206 0x2c01482f100a6 0x2c009800f0002)) (q (w 0x13442f7400f8002 0x15e2013c0090027 0x210400e402f8b56 0x22ec4578870803b) (w 0x72c017403385ea 0xd3417b82b10066 0x44c00e81c907e6 0x2c029857b0c8e))) (q (q (w 0x9c014800f0002 0x57a00ec00f0002 0x21402985290b56 0x198407f815500b6) (w 0x18d452d8054804f 0x16b4029856d0cc2 0xd0400f402f89fa 0x1642d5863b0aa6)) (q (w 0x284411685f304f2 0x196427a85c3005e 0x3c26d800b004e 0x7433080b50052) (w 0x334485401d8002 0x74013c003003f 0x1dea00ec00f0002 0x10432c4029820a)))) (q (q (q (w 0x4540078029005f 0x400e86f9024a 0xa9c5198206803b 0x2408685ef0306) (w 0x17cc06782f70562 0x14a406f800b1422 0x4323866100a6 0x37c37c801d001e)) (q (w 0x3e000800f003a 0x8b42bf80230cbd 0x16c31d8037061a 0x55c0a78151002e) (w 0x1cfc01c401d8cc2 0x62c1318647045a 0xa1c14e84e9030a 0x15b400e80b50cc2))) (q (q (w 0x53c06e863b00a6 0x2c0ab815100b6 0x544208800f0002 0x7600781570002) (w 0x72019c12502cd 0x3c000803301fa 0x3c0ea8646801f 0x17ca00ec8310016)) (q (w 0x74007800b1526 0x247c4ad401d8cc2 0x17c2a5403981ba 0x53c06e800f006e) (w 0x74000803302ae 0x7643a8074801f 0x31a01dc4cf0015 0x14c2b6863b0b56)))))) (q (q (q (q (q (w 0xec1ad80dd0c8e 0x8fa024c00f0016 0x4412d86510b8a 0x402486590012) (w 0x118417f4049801e 0x2a405587a7097a 0x3fc46781550136 0x110432f404d800e)) (q (w 0xec028c6510c76 0x2c024804d0cb2 0x14da024c00f0002 0x10f42538605015a) (w 0x2c33186470c76 0x124029857b0002 0x2400880e2809b 0x2c02686470dca))) (q (q (w 0x185a008c0490002 0x14c2bd86470f42 0x3fc0aa809b015a 0x441f486e5000e) (w 0x46000800b0092 0x1408288ed1169 0x197c0a583e88093 0x18ec02486590882)) (q (w 0x400580110ca2 0x23044cf4011801e 0xf40bb88e313de 0x23ac3e685af08f2) (w 0x53c358835b0012 0x12fc0c0403d820e 0xd9c04d8a4f08f2 0x1c13783b5028a)))) (q (q (q (w 0x41c007800b007a 0x15a201ec0010d62 0x22d419a8651134e 0xbd2026c05b020e) (w 0x1ecc0ed8181120a 0x9bc1da82cf0e6a 0x1ac401e804d000e 0x44000800b020e)) (q (w 0xbdc084403d801e 0x6bc0c081d705ea 0x166428c404d8096 0x984345807703f6) (w 0x173c02680a502aa 0xb4416b805309fa 0x2c0a5802d0562 0xf400780110002))) (q (q (w 0xbc42ce8038809b 0x82c04b86468073 0x14c29483590306 0x474018405580e2) (w 0xe40aa805b00aa 0x4005803d009a 0xac407140318022 0xe60a5810d0246)) (q (w 0x22d401c878500e1 0x55402d801b0032 0xc40028103037a 0x3c000800b0022) (w 0x460b4863a800b 0x6042c982850d2d 0x161c50480150056 0x2402384370666))))) (q (q (q (q (w 0xd24204840b01fe 0x2141e1845102aa 0x2c21380011082 0x6041dd8592802b) (w 0x121417a81d71332 0xbdc27784f3115e 0x8ac2c7856b0562 0xcd42048009061e)) (q (w 0x407f800b084e 0x209c36583868033 0xe6c3238019081a 0x407f800f002a) (w 0x191a00cc005007e 0x5400c86e501c6 0x66002800f0016 0x191c30285ab0779))) (q (q (w 0x16c21380530a52 0x2c00a801902aa 0x5600780050002 0x196400084af08a1) (w 0x44302401981ba 0x14c2bd800b0c8e 0x3c00a80190023 0x2140084015800a)) (q (w 0x4002801502aa 0x460028001004e 0x267a00ac1af0001 0x20a423c82a5026e) (w 0x26ec17840198b5e 0xc240bb401b923e 0xb5c1e182f50302 0xb421c804505a2)))) (q (q (q (w 0x12c00c83bf0a2a 0x54374808b0036 0x400580dd020e 0x560088005001e) (w 0x60c15882410c8d 0x1a2c02d82af0556 0x2c00a85ef02aa 0x214c00280110002)) (q (w 0x1600080050022 0x4608a81250069 0x1200ac001000a 0x1cba00cc0010df2) (w 0x4b400c809106a6 0x5600a8001000a 0x140928115005d 0x250a002c0150002))) (q (q (w 0xec1f4401580ee 0x3e0028037001e 0x3c43a80150011 0x55c0a78151002e) (w 0x152a007c001000a 0x2c007801d00a2 0xcc00281570002 0x542007c0050002)) (q (w 0x3c01981570822 0x1d9a002c001000a 0xe82007c66103fa 0x5fc0e2401582de) (w 0x170c0074017809e 0x2c00a856709ea 0x2282007c0050002 0x13c0b782591232))))))) (q (q (q (q (q (w 0x269c03483a48033 0x165400c86510c0a 0xec19a8a3d05e2 0x2c027800f083e) (w 0x2007c0050002 0x194200ac005002a 0x14a42d586610a2e 0x3c005801500a6)) (q (w 0x54200ac005009e 0x19a00cc16f11d6 0x75c0c0809d0442 0x18ea00dc04f0396) (w 0xc0417a826100c6 0x2400d80170302 0x6451b835b01ba 0x14007804f002a))) (q (q (w 0x1cfa00ac00b0002 0x624075833f07b2 0x198c2a9805d0e36 0x18ec2d5865f0b8a) (w 0x16b42dd80150ca2 0x14c27e84ff0ada 0x14005804f001e 0x5540b7809a801f)) (q (w 0x3c00380ff119e 0x1e00280010016 0xfa432c802300a1 0x1c0058005009e) (w 0x1c0248000800f 0x5bc03e8150801f 0x19443938520802b 0x196400a800d02da)))) (q (q (q (w 0x2c0038003001e 0x400880050002 0x1e0b788428007 0x72c01282f71175) (w 0x44432f86610a02 0x18ec39384f50bc6 0x13c2d582c5009e 0x260218008801b)) (q (w 0x13c00584270019 0x1400189170012 0x10741a740098002 0x16ac32f815507b6) (w 0x15b41cd863b0d96 0x109c27e85ad00a6 0xc48b804f0016 0x2600280090002))) (q (q (w 0x16ac331874f0585 0xe6c004863b0d96 0x2c21380530ada 0x140018917009e) (w 0x7f410540098002 0x3602985290b56 0x18ec32f85c50041 0x3fc0aa805b001a)) (q (w 0x245c21380070012 0x1402780010016 0xa437c40078006 0x1e0018001000e) (w 0x253a004c04f0025 0x107c19a863b07a6 0x196400582f10b3a 0x36002804f000e))))) (q (q (w 0x105448f80ed0e6d 0x32c15f846107a6 0x167431d85ab0b8a 0x13c006865905e2) (w 0x7c00280070016 0xc00280010012 0x4940204003800e 0x1c32c8003022a)) (w 0x2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h29 h31 h48 h55 h59 h61 h62 h76 h93 h95 h97 h112 h125 h128
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3931 u48 48) u76 76) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u121 := (R u127 (R u125 (R u93 Z3163 93) 125) 127)
  have u117 := (R u127 (R u125 (R u93 Z3165 93) 125) 127)
  have u109 := (R u127 (R u125 (R u93 Z3166 93) 125) 127)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have u53 := (R (R (R Z4136 u48 48) u112 112) u117 117)
  have u57 := (R (R (R Z4138 u48 48) u112 112) u121 121)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2514688 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1132,(R Z2193 u59 59),Z3903⟩,⟨Z333,(R u82 Z1323 82),Z2682,Z333⟩,⟨Z554,(R u93 Z1527 93),(R u62 (R Z3201 u61 61) 62),Z554⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1905,Z3637,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z130 65),Z1182,(R (R Z2271 u76 76) u112 112),Z3966⟩,⟨Z353,Z1369,(R u62 (R u53 Z2762 53) 62),Z353⟩,⟨Z645,(R Z1653 u95 95),Z3328,Z645⟩,⟨Z961,(R Z1982 u55 55),Z3735,Z961⟩⟩,⟨⟨(R u65 Z237 65),Z1213,(R u63 Z2399 63),Z4048⟩,⟨(R u1 Z426 1),Z1403,(R u57 Z2920 57),(R u1 Z426 1)⟩,⟨(R Z747 u31 31),Z1766,Z3491,(R Z747 u31 31)⟩,⟨(R u82 Z1007 82),Z2044,Z3823,(R u82 Z1007 82)⟩⟩,⟨⟨Z305,Z1235,Z2647,(R (R Z4137 u48 48) u112 112)⟩,⟨(R u12 Z515 12),(R Z1444 u76 76),(R Z3092 u59 59),(R u12 Z515 12)⟩,⟨(R u12 Z783 12),(R u34 Z1802 34),Z3560,(R u12 Z783 12)⟩,⟨(R u18 Z1081 18),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3868,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1153 u31 31) u55 55),Z2205,Z3914⟩,⟨Z340,(R u82 Z1331 82),(R Z2696 u114 114),Z340⟩,⟨Z558,(R u93 Z1534 93),(R u63 (R u62 Z3266 62) 63),Z558⟩,⟨Z926,(R u98 Z1936 98),Z3644,Z926⟩⟩,⟨⟨Z194,Z1189,(R (R u45 Z2299 45) u61 61),Z3975⟩,⟨Z387,(R (R Z1389 u95 95) u123 123),Z2859,Z387⟩,⟨(R u93 Z652 93),(R (R Z1657 u95 95) u128 128),Z3339,(R u93 Z652 93)⟩,⟨(R Z965 u81 81),(R (R Z2005 u111 111) u119 119),Z3763,(R Z965 u81 81)⟩⟩,⟨⟨Z275,Z1217,Z2594,Z4073⟩,⟨(R u65 Z443 65),(R u12 Z1411 12),(R (R (R u57 Z2938 57) u59 59) u61 61),(R u65 Z443 65)⟩,⟨Z751,Z1777,Z3505,Z751⟩,⟨(R u82 Z1012 82),(R Z2059 u112 112),Z3830,(R u82 Z1012 82)⟩⟩,⟨⟨Z310,(R u93 Z1262 93),Z2655,Z4163⟩,⟨(R u12 Z519 12),(R u125 (R u93 Z1480 93) 125),Z3117,(R u12 Z519 12)⟩,⟨(R u12 Z794 12),(R u98 Z1827 98),Z3577,(R u12 Z794 12)⟩,⟨(R u82 Z1103 82),(R u98 Z2145 98),Z3877,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1158,(R (R Z2221 u111 111) u123 123),Z3946⟩,⟨Z344,Z1341,(R u53 Z2719 53),Z344⟩,⟨(R Z562 u76 76),Z1623,(R u63 Z3273 63),(R Z562 u76 76)⟩,⟨Z937,(R u98 Z1943 98),Z3683,Z937⟩⟩,⟨⟨(R u1 Z211 1),Z1196,(R u62 (R u45 Z2337 45) 62),(R (R Z4025 u48 48) u112 112)⟩,⟨Z399,Z1394,(R Z2884 u55 55),Z399⟩,⟨Z671,(R u98 Z1739 98),Z3460,Z671⟩,⟨(R u18 Z972 18),(R (R Z2010 u111 111) u119 119),Z3792,(R u18 Z972 18)⟩⟩,⟨⟨Z282,Z1224,(R (R Z2619 u55 55) u59 59),(R (R Z4105 u48 48) u112 112)⟩,⟨(R u65 Z450 65),Z1424,(R u62 (R u57 Z2971 57) 62),(R u65 Z450 65)⟩,⟨(R (R Z774 u95 95) u111 111),Z1789,Z3538,(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1044 u17 17) u29 29),(R u57 (R u45 Z2070 45) 57),Z3840,(R (R Z1044 u17 17) u29 29)⟩⟩,⟨⟨Z318,(R (R Z1285 u81 81) u121 121),Z2665,Z318⟩,⟨Z525,(R u125 (R u93 Z1492 93) 125),(R Z3121 u123 123),Z525⟩,⟨Z817,(R u98 Z1837 98),Z3614,Z817⟩,⟨(R u82 Z1113 82),(R u98 Z2157 98),Z3883,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1177 u95 95) u119 119),Z2231,Z3955⟩,⟨Z348,(R (R Z1363 u31 31) u59 59),(R (R (R u53 Z2726 53) u55 55) u61 61),Z348⟩,⟨(R u45 Z625 45),(R Z1631 u31 31),Z3321,(R u45 Z625 45)⟩,⟨Z950,Z1955,Z3718,Z950⟩⟩,⟨⟨(R u65 Z227 65),Z1208,(R (R (R Z2379 u109 109) u112 112) u126 126),Z4039⟩,⟨(R u1 Z420 1),Z1399,(R (R Z2907 u119 119) u128 128),(R u1 Z420 1)⟩,⟨Z722,Z1754,Z3465,Z722⟩,⟨(R u18 Z985 18),Z2027,Z3800,(R u18 Z985 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1228,(R (R (R Z2642 u113 113) u119 119) u123 123),(R (R Z4115 u48 48) u112 112)⟩,⟨Z504,Z1433,(R (R (R Z3016 u114 114) u121 121) u126 126),Z504⟩,⟨(R u12 Z778 12),(R Z1794 u97 97),Z3543,(R u12 Z778 12)⟩,⟨(R u93 Z1063 93),(R u57 (R u45 Z2083 45) 57),Z3860,(R u93 Z1063 93)⟩⟩,⟨⟨Z329,(R u18 Z1299 18),Z2678,Z329⟩,⟨Z531,(R u62 Z1513 62),(R u62 Z3197 62),Z531⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u53 (R u45 Z1866 45) 53),Z3618,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1121 82),Z2166,Z3896,(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1135,(R Z2195 u59 59),Z3906⟩,⟨Z334,(R u82 Z1325 82),Z2690,Z334⟩,⟨Z555,(R u93 Z1528 93),(R u63 Z3235 63),Z555⟩,⟨Z917,(R u34 Z1910 34),Z3639,Z917⟩⟩,⟨⟨Z139,Z1184,(R (R Z2275 u76 76) u112 112),Z3969⟩,⟨Z362,Z1370,Z2795,Z362⟩,⟨Z646,(R (R Z1654 u95 95) u128 128),Z3333,Z646⟩,⟨Z962,(R Z1983 u55 55),Z3739,Z962⟩⟩,⟨⟨(R u65 Z238 65),Z1214,(R u63 Z2401 63),Z4067⟩,⟨(R u65 Z434 65),(R u12 Z1404 12),(R (R (R u57 Z2933 57) u59 59) u61 61),(R u65 Z434 65)⟩,⟨(R Z748 u31 31),(R Z1768 u33 33),Z3495,(R Z748 u31 31)⟩,⟨(R u82 Z1009 82),Z2047,Z3826,(R u82 Z1009 82)⟩⟩,⟨⟨Z306,(R u57 Z1239 57),Z2652,(R (R Z4139 u48 48) u112 112)⟩,⟨(R u12 Z516 12),(R Z1445 u76 76),(R Z3093 u59 59),(R u12 Z516 12)⟩,⟨Z785,(R u34 Z1811 34),Z3572,Z785⟩,⟨(R u18 Z1083 18),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3873,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1154 u31 31) u55 55),Z2211,Z3916⟩,⟨Z341,(R u82 Z1332 82),(R Z2697 u114 114),Z341⟩,⟨(R Z559 u76 76),Z1538,(R u63 (R u62 Z3268 62) 63),(R Z559 u76 76)⟩,⟨Z934,(R u98 Z1937 98),Z3651,Z934⟩⟩,⟨⟨(R u1 Z205 1),Z1190,(R (R u45 Z2300 45) u61 61),Z3977⟩,⟨Z388,(R (R Z1390 u95 95) u123 123),(R Z2880 u55 55),Z388⟩,⟨(R u93 Z656 93),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3341,(R u93 Z656 93)⟩,⟨(R Z966 u81 81),(R Z2006 u111 111),Z3786,(R Z966 u81 81)⟩⟩,⟨⟨Z276,Z1218,Z2604,Z4075⟩,⟨(R u65 Z446 65),Z1412,Z2965,(R u65 Z446 65)⟩,⟨Z752,Z1778,Z3517,Z752⟩,⟨Z1023,(R Z2063 u112 112),Z3833,Z1023⟩⟩,⟨⟨Z314,Z1264,Z2656,Z314⟩,⟨(R u12 Z520 12),(R u93 Z1481 93),(R (R Z3118 u123 123) u128 128),(R u12 Z520 12)⟩,⟨Z805,(R u98 Z1828 98),Z3578,Z805⟩,⟨(R u82 Z1107 82),(R u98 Z2148 98),Z3880,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1161,(R (R Z2222 u111 111) u123 123),Z3949⟩,⟨Z345,Z1344,(R (R (R u53 Z2721 53) u55 55) u61 61),Z345⟩,⟨(R Z563 u76 76),(R Z1628 u31 31),Z3317,(R Z563 u76 76)⟩,⟨(R Z940 u17 17),(R u98 Z1948 98),Z3684,(R Z940 u17 17)⟩⟩,⟨⟨(R u1 Z212 1),Z1199,(R u62 (R u45 Z2339 45) 62),Z4030⟩,⟨Z402,Z1395,Z2898,Z402⟩,⟨Z718,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3462,Z718⟩,⟨(R u18 Z974 18),Z2011,Z3793,(R u18 Z974 18)⟩⟩,⟨⟨Z283,Z1225,(R (R Z2620 u55 55) u59 59),Z4108⟩,⟨(R u65 Z452 65),Z1425,(R u62 (R u57 Z2972 57) 62),(R u65 Z452 65)⟩,⟨(R (R Z775 u95 95) u111 111),Z1790,Z3539,(R (R Z775 u95 95) u111 111)⟩,⟨(R u93 Z1051 93),(R u57 (R u45 Z2076 45) 57),Z3854,(R u93 Z1051 93)⟩⟩,⟨⟨Z320,Z1288,(R Z2670 u50 50),Z320⟩,⟨Z528,(R u125 (R u93 Z1493 93) 125),(R (R Z3122 u123 123) u128 128),Z528⟩,⟨(R (R Z825 u76 76) u112 112),(R u98 Z1839 98),Z3615,(R (R Z825 u76 76) u112 112)⟩,⟨(R u82 Z1114 82),(R u98 Z2160 98),Z3884,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1179 u95 95) u119 119),(R u12 Z2233 12),Z3957⟩,⟨Z349,(R (R Z1364 u31 31) u59 59),Z2753,Z349⟩,⟨(R u45 Z631 45),Z1644,Z3323,(R u45 Z631 45)⟩,⟨Z951,Z1958,Z3719,Z951⟩⟩,⟨⟨(R u65 Z231 65),Z1210,(R u63 (R u45 Z2394 45) 63),(R (R Z4041 u48 48) u112 112)⟩,⟨(R u1 Z421 1),(R u12 Z1400 12),(R (R Z2909 u119 119) u128 128),(R u1 Z421 1)⟩,⟨Z724,Z1763,Z3467,Z724⟩,⟨(R u82 Z997 82),Z2040,Z3803,(R u82 Z997 82)⟩⟩,⟨⟨Z300,Z1229,(R (R Z2643 u113 113) u119 119),Z4120⟩,⟨(R (R Z509 u66 66) u76 76),Z1438,Z3071,(R (R Z509 u66 66) u76 76)⟩,⟨Z779,(R Z1795 u97 97),Z3547,Z779⟩,⟨(R (R Z1072 u81 81) u117 117),Z2094,Z3861,(R (R Z1072 u81 81) u117 117)⟩⟩,⟨⟨Z330,(R u82 Z1316 82),Z2679,Z330⟩,⟨Z532,(R u62 Z1515 62),(R u62 (R Z3198 u61 61) 62),Z532⟩,⟨(R u82 Z906 82),(R u53 (R u45 Z1872 45) 53),Z3619,(R u82 Z906 82)⟩,⟨Z1126,Z2170,Z3897,Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1141,(R Z2196 u59 59),(R (R Z3909 u48 48) u112 112)⟩,⟨Z335,(R u82 Z1328 82),Z2691,Z335⟩,⟨Z556,(R u93 Z1529 93),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z556⟩,⟨Z922,(R u34 Z1922 34),Z3641,Z922⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1187,(R u45 Z2285 45),Z3970⟩,⟨Z363,Z1375,(R (R (R Z2801 u114 114) u117 117) u126 126),Z363⟩,⟨(R u93 Z647 93),(R (R Z1655 u95 95) u128 128),Z3335,(R u93 Z647 93)⟩,⟨Z963,(R Z1984 u55 55),Z3741,Z963⟩⟩,⟨⟨(R u65 Z239 65),Z1215,(R u63 Z2402 63),Z4068⟩,⟨(R u65 Z440 65),(R u12 Z1406 12),(R (R (R u57 Z2934 57) u59 59) u61 61),(R u65 Z440 65)⟩,⟨(R Z749 u31 31),(R Z1769 u33 33),Z3496,(R Z749 u31 31)⟩,⟨(R u82 Z1010 82),Z2053,Z3827,(R u82 Z1010 82)⟩⟩,⟨⟨Z308,(R u57 Z1251 57),Z2653,Z4154⟩,⟨(R u12 Z517 12),(R Z1446 u76 76),(R Z3094 u59 59),(R u12 Z517 12)⟩,⟨(R u12 Z788 12),(R u34 Z1813 34),Z3574,(R u12 Z788 12)⟩,⟨(R u18 Z1087 18),(R u34 Z2122 34),Z3874,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1155 u31 31) u55 55),(R (R Z2217 u111 111) u123 123),Z3940⟩,⟨Z342,(R u82 Z1334 82),(R Z2699 u114 114),Z342⟩,⟨(R Z560 u76 76),Z1540,(R u63 Z3269 63),(R Z560 u76 76)⟩,⟨Z935,(R u98 Z1938 98),Z3680,Z935⟩⟩,⟨⟨(R u1 Z206 1),Z1191,(R (R u45 Z2302 45) u61 61),Z3979⟩,⟨Z391,(R (R Z1392 u95 95) u123 123),(R Z2881 u55 55),Z391⟩,⟨(R u93 Z658 93),(R u98 Z1735 98),Z3385,(R u93 Z658 93)⟩,⟨(R Z967 u81 81),(R (R Z2008 u111 111) u119 119),Z3787,(R Z967 u81 81)⟩⟩,⟨⟨Z277,Z1222,(R (R Z2615 u55 55) u59 59),Z4077⟩,⟨(R u65 Z447 65),(R u12 Z1413 12),(R u62 (R u57 Z2966 57) 62),(R u65 Z447 65)⟩,⟨Z755,Z1779,Z3524,Z755⟩,⟨(R u53 Z1027 53),Z2064,Z3835,(R u53 Z1027 53)⟩⟩,⟨⟨Z315,(R u93 Z1267 93),Z2657,Z315⟩,⟨(R u12 Z522 12),(R u125 (R u93 Z1482 93) 125),(R (R Z3119 u123 123) u128 128),(R u12 Z522 12)⟩,⟨Z806,(R u98 Z1829 98),Z3579,Z806⟩,⟨(R u82 Z1108 82),(R u98 Z2151 98),Z3881,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1167,Z2223,Z3950⟩,⟨Z346,Z1349,(R (R (R u53 Z2722 53) u55 55) u61 61),Z346⟩,⟨Z618,(R Z1629 u31 31),Z3318,Z618⟩,⟨(R Z941 u17 17),(R u98 Z1949 98),Z3686,(R Z941 u17 17)⟩⟩,⟨⟨(R u1 Z213 1),Z1200,(R (R (R Z2376 u109 109) u112 112) u126 126),Z4035⟩,⟨Z406,(R u12 Z1397 12),Z2904,Z406⟩,⟨Z720,Z1746,Z3463,Z720⟩,⟨(R u18 Z981 18),Z2018,Z3794,(R u18 Z981 18)⟩⟩,⟨⟨Z287,Z1226,Z2630,Z4110⟩,⟨Z455,Z1427,Z3007,Z455⟩,⟨(R (R Z776 u95 95) u111 111),Z1791,Z3540,(R (R Z776 u95 95) u111 111)⟩,⟨Z1052,(R u45 Z2077 45),Z3858,Z1052⟩⟩,⟨⟨Z323,(R u18 Z1290 18),(R Z2671 u50 50),Z323⟩,⟨Z529,(R (R u93 Z1494 93) u95 95),(R u62 Z3194 62),Z529⟩,⟨(R (R Z828 u76 76) u112 112),(R u98 Z1841 98),Z3616,(R (R Z828 u76 76) u112 112)⟩,⟨(R u82 Z1115 82),(R u98 Z2161 98),Z3885,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1180 u95 95) u119 119),Z2252,Z3959⟩,⟨Z350,(R (R Z1366 u31 31) u59 59),(R u62 (R u53 Z2755 53) 62),Z350⟩,⟨(R u45 Z633 45),Z1646,Z3325,(R u45 Z633 45)⟩,⟨Z952,Z1959,Z3722,Z952⟩⟩,⟨⟨(R u65 Z232 65),Z1211,(R u63 (R u45 Z2396 45) 63),Z4044⟩,⟨(R u1 Z423 1),Z1401,(R (R Z2910 u119 119) u128 128),(R u1 Z423 1)⟩,⟨Z726,Z1764,Z3488,Z726⟩,⟨(R u82 Z998 82),Z2041,Z3806,(R u82 Z998 82)⟩⟩,⟨⟨Z302,Z1231,(R (R Z2645 u119 119) u123 123),Z4122⟩,⟨Z512,(R Z1441 u76 76),Z3085,Z512⟩,⟨Z780,(R Z1796 u97 97),Z3553,Z780⟩,⟨Z1076,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3863,Z1076⟩⟩,⟨⟨Z331,(R u82 Z1319 82),Z2680,Z331⟩,⟨Z550,(R u62 Z1516 62),(R u62 (R Z3199 u61 61) 62),Z550⟩,⟨(R u82 Z907 82),Z1882,Z3620,(R u82 Z907 82)⟩,⟨Z1129,Z2179,Z3900,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1151 u31 31) u55 55),Z2200,Z3912⟩,⟨Z336,(R u82 Z1329 82),(R Z2694 u114 114),Z336⟩,⟨Z557,(R u93 Z1532 93),(R u63 (R u62 Z3265 62) 63),Z557⟩,⟨Z924,(R u98 Z1932 98),Z3642,Z924⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),Z1188,(R (R u45 Z2297 45) u61 61),(R (R Z3972 u48 48) u112 112)⟩,⟨Z382,Z1381,(R (R (R Z2804 u114 114) u117 117) u126 126),Z382⟩,⟨(R u93 Z650 93),(R (R Z1656 u95 95) u128 128),Z3337,(R u93 Z650 93)⟩,⟨(R Z964 u81 81),Z1991,Z3756,(R Z964 u81 81)⟩⟩,⟨⟨Z244,Z1216,(R u57 (R u53 Z2499 53) 57),(R (R Z4070 u48 48) u112 112)⟩,⟨(R u65 Z441 65),Z1407,(R (R (R u57 Z2935 57) u59 59) u61 61),(R u65 Z441 65)⟩,⟨(R Z750 u31 31),(R Z1770 u33 33),Z3498,(R Z750 u31 31)⟩,⟨(R u82 Z1011 82),Z2056,Z3829,(R u82 Z1011 82)⟩⟩,⟨⟨Z309,(R (R Z1256 u17 17) u29 29),Z2654,Z4156⟩,⟨(R u12 Z518 12),(R u93 Z1478 93),(R Z3096 u59 59),(R u12 Z518 12)⟩,⟨(R u12 Z789 12),(R u98 Z1826 98),Z3575,(R u12 Z789 12)⟩,⟨(R u18 Z1089 18),(R u34 Z2128 34),Z3875,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1156,(R (R Z2219 u111 111) u123 123),Z3944⟩,⟨Z343,Z1337,(R u53 Z2706 53),Z343⟩,⟨(R Z561 u76 76),Z1606,(R u63 Z3271 63),(R Z561 u76 76)⟩,⟨Z936,(R u98 Z1942 98),Z3682,Z936⟩⟩,⟨⟨(R u1 Z207 1),Z1192,(R u62 (R u45 Z2335 45) 62),Z4019⟩,⟨Z395,(R (R Z1393 u95 95) u123 123),(R Z2883 u55 55),Z395⟩,⟨(R Z666 u109 109),(R u98 Z1736 98),Z3445,(R Z666 u109 109)⟩,⟨(R Z969 u81 81),(R (R Z2009 u111 111) u119 119),Z3789,(R Z969 u81 81)⟩⟩,⟨⟨Z281,Z1223,(R (R Z2616 u55 55) u59 59),Z4103⟩,⟨(R u65 Z449 65),Z1421,(R u57 Z2969 57),(R u65 Z449 65)⟩,⟨(R (R Z773 u95 95) u111 111),Z1780,Z3536,(R (R Z773 u95 95) u111 111)⟩,⟨(R u53 Z1039 53),(R u45 Z2065 45),Z3837,(R u53 Z1039 53)⟩⟩,⟨⟨Z317,(R u93 Z1273 93),Z2664,Z317⟩,⟨Z524,(R u125 (R u93 Z1491 93) 125),(R (R Z3120 u123 123) u128 128),Z524⟩,⟨Z811,(R u98 Z1836 98),Z3613,Z811⟩,⟨(R u82 Z1109 82),(R u98 Z2154 98),Z3882,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1176 u95 95),Z2226,(R (R Z3952 u48 48) u112 112)⟩,⟨Z347,Z1355,(R (R (R u53 Z2724 53) u55 55) u61 61),Z347⟩,⟨(R u45 Z622 45),(R Z1630 u31 31),Z3319,(R u45 Z622 45)⟩,⟨Z948,(R u98 Z1950 98),Z3716,Z948⟩⟩,⟨⟨(R u65 Z221 65),Z1202,(R (R (R Z2378 u109 109) u112 112) u126 126),Z4038⟩,⟨(R u1 Z417 1),Z1398,(R (R Z2906 u119 119) u128 128),(R u1 Z417 1)⟩,⟨Z721,Z1751,Z3464,Z721⟩,⟨(R u18 Z983 18),Z2021,Z3799,(R u18 Z983 18)⟩⟩,⟨⟨Z293,Z1227,(R (R (R Z2641 u113 113) u119 119) u123 123),Z4112⟩,⟨Z491,Z1429,(R (R (R Z3012 u114 114) u121 121) u126 126),Z491⟩,⟨Z777,Z1792,Z3542,Z777⟩,⟨(R u93 Z1057 93),(R u57 Z2080 57),Z3859,(R u93 Z1057 93)⟩⟩,⟨⟨Z328,(R u18 Z1293 18),(R Z2673 u50 50),Z328⟩,⟨Z530,Z1500,(R u62 Z3195 62),Z530⟩,⟨(R (R Z829 u76 76) u112 112),Z1852,Z3617,(R (R Z829 u76 76) u112 112)⟩,⟨(R u82 Z1120 82),(R u98 Z2163 98),Z3886,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1181 u95 95) u119 119),Z2257,Z3964⟩,⟨Z351,(R (R Z1367 u31 31) u59 59),(R u62 (R u53 Z2761 53) 62),Z351⟩,⟨(R Z639 u29 29),Z1649,Z3327,(R Z639 u29 29)⟩,⟨Z960,(R Z1979 u55 55),Z3733,Z960⟩⟩,⟨⟨(R u65 Z233 65),Z1212,(R u63 (R u45 Z2398 45) 63),Z4046⟩,⟨(R u1 Z424 1),(R u12 Z1402 12),(R Z2911 u128 128),(R u1 Z424 1)⟩,⟨Z735,Z1765,Z3489,Z735⟩,⟨(R u82 Z1000 82),Z2043,Z3809,(R u82 Z1000 82)⟩⟩,⟨⟨Z303,Z1234,(R (R (R Z2646 u113 113) u119 119) u123 123),(R (R Z4135 u48 48) u112 112)⟩,⟨(R u12 Z513 12),(R Z1443 u76 76),Z3087,(R u12 Z513 12)⟩,⟨(R u12 Z782 12),(R u34 Z1801 34),Z3559,(R u12 Z782 12)⟩,⟨(R u18 Z1077 18),(R (R Z2112 u97 97) u109 109),Z3866,(R u18 Z1077 18)⟩⟩,⟨⟨Z332,(R u82 Z1322 82),Z2681,Z332⟩,⟨Z551,(R u62 Z1520 62),(R u62 (R Z3200 u61 61) 62),Z551⟩,⟨(R u82 Z910 82),(R (R (R Z1903 u97 97) u109 109) u117 117),Z3632,(R u82 Z910 82)⟩,⟨Z1130,(R Z2191 u59 59),Z3901,Z1130⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
