import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s1871702 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 16712016057) (lf 1161964990027087878) (lf 1161964990027087878)) (node (lf 1876149) (lf 10469212184) (lf 1876149) (lf 1876149)) (node (lf 103366643826858) (lf 1876154) (lf 103366643826858) (lf 103366643826858)) (lf 1540278906820018198)) (node (node (lf 1466519) (lf 3277083) (lf 1466519) (lf 1466519)) (node (lf 102266259734699) (lf 10469531676) (lf 102266259734699) (lf 102266259734699)) (node (lf 11953940565911115726914) (lf 16644685902) (lf 11953940565911115726914) (lf 11953940565911115726914)) (lf 120410617757850)) (node (node (lf 120407194837147) (lf 3490145) (lf 120407194837147) (lf 120407194837147)) (node (lf 97318524526737) (lf 16912728188) (lf 97318524526737) (lf 97318524526737)) (node (lf 13490512009) (lf 16644833376) (lf 13490512009) (lf 13490512009)) (lf 133056343867619)) (node (node (lf 2214830105) (lf 3187075) (lf 2214830105) (lf 2214830105)) (node (lf 828762948696850582) (lf 1491011) (lf 828762948696850582) (lf 828762948696850582)) (lf 1712209) (lf 1062978719843958954))) (node (node (node (lf 1171471) (lf 1711436585126035516) (lf 1171471) (lf 1171471)) (node (lf 127005875314855) (lf 1523736) (lf 127005875314855) (lf 127005875314855)) (node (lf 1548349) (lf 2031802) (lf 1548349) (lf 1548349)) (lf 1777753)) (node (node (lf 1728691) (lf 3440975) (lf 1728691) (lf 1728691)) (node (lf 12684992683) (lf 16644276252) (lf 12684992683) (lf 12684992683)) (node (lf 1630279) (lf 126458199326806) (lf 1630279) (lf 1630279)) (lf 53332555816989)) (node (node (lf 12550660251) (lf 3441003) (lf 12550660251) (lf 12550660251)) (node (lf 12282405043) (lf 1491118) (lf 12282405043) (lf 12282405043)) (node (lf 50033081278475) (lf 2031845) (lf 50033081278475) (lf 50033081278475)) (lf 1941733)) (node (node (lf 2214797329) (lf 3506557) (lf 2214797329) (lf 2214797329)) (node (lf 100617260679318) (lf 15033876576) (lf 100617260679318) (lf 100617260679318)) (lf 6510223377) (lf 8389501035))) (node (node (node (lf 113811198713999) (lf 3162371) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416589993) (lf 1875992) (lf 12416589993) (lf 12416589993)) (node (lf 103916399599773) (lf 14630469699) (lf 103916399599773) (lf 103916399599773)) (lf 136903762043081)) (node (node (lf 47830433718279) (lf 3424599) (lf 47830433718279) (lf 47830433718279)) (node (lf 15906349229) (lf 1523870) (lf 15906349229) (lf 15906349229)) (node (lf 56630151012359) (lf 138552827412566) (lf 56630151012359) (lf 56630151012359)) (lf 1843297)) (node (node (lf 1286173) (lf 3482023) (lf 1286173) (lf 1286173)) (node (lf 16308986035) (lf 14362722390) (lf 16308986035) (lf 16308986035)) (lf 15906480331) (lf 127008828350631)) (node (node (lf 123705863954589) (lf 10604380176) (lf 123705863954589) (lf 123705863954589)) (node (lf 136351858475188) (lf 2031798) (lf 136351858475188) (lf 136351858475188)) (lf 14698602707) (lf 1990771))) (node (node (node (lf 114910844690577) (lf 3547567) (lf 114910844690577) (lf 114910844690577)) (node (lf 102816082665643) (lf 10604478492) (lf 102816082665643) (lf 102816082665643)) (node (lf 1441184869865881632) (lf 16912449603) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 1558296054712582170)) (node (node (lf 1269787) (lf 3375457) (lf 1269787) (lf 1269787)) (node (lf 96768768688270) (lf 15436333158) (lf 96768768688270) (lf 96768768688270)) (node (lf 126458200129735) (lf 15369764960) (lf 126458200129735) (lf 126458200129735)) (lf 1859683)) (node (node (lf 87971601793166) (lf 3506547) (lf 87971601793166) (lf 87971601793166)) (node (lf 12416622741) (lf 16241770610) (lf 12416622741) (lf 12416622741)) (lf 1504246261309030414) (lf 1630362445917470794)) (node (node (lf 1482921) (lf 9664225296) (lf 1482921) (lf 1482921)) (node (lf 103916399648923) (lf 14362820694) (lf 103916399648923) (lf 103916399648923)) (lf 14564368533) (lf 133605831098546)))) (node (node (node (node (lf 1543626759) (lf 16711884985) (lf 1543626759) (lf 1543626759)) (node (lf 125356406571176) (lf 1294360) (lf 125356406571176) (lf 125356406571176)) (node (lf 103366643826842) (lf 15436562534) (lf 103366643826842) (lf 103366643826842)) (lf 118761685926038)) (node (node (lf 1728663) (lf 3522881) (lf 1728663) (lf 1728663)) (node (lf 128654538801323) (lf 117658213859356) (lf 128654538801323) (lf 128654538801323)) (node (lf 1679561) (lf 119861129461846) (lf 1679561) (lf 1679561)) (lf 1810525)) (node (node (lf 12550643867) (lf 3514795) (lf 12550643867) (lf 12550643867)) (node (lf 97318524493969) (lf 1425443) (lf 97318524493969) (lf 97318524493969)) (node (lf 1663051) (lf 138553498501216) (lf 1663051) (lf 1663051)) (lf 133056612303075)) (node (node (lf 2214830097) (lf 3375485) (lf 2214830097) (lf 2214830097)) (node (lf 101167352135846) (lf 13825917006) (lf 101167352135846) (lf 101167352135846)) (lf 6510223439) (lf 129758144315562))) (node (node (node (lf 1215980696489771014) (lf 2072825) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 127005875364007) (lf 548888) (lf 127005875364007) (lf 127005875364007)) (node (lf 8389107741) (lf 16912957564) (lf 8389107741) (lf 8389107741)) (lf 53332287348761)) (node (node (lf 945853788618670228) (lf 3457359) (lf 945853788618670228) (lf 945853788618670228)) (node (lf 11611234445) (lf 138548935098396) (lf 11611234445) (lf 11611234445)) (node (lf 56630151028807) (lf 128657222615126) (lf 56630151028807) (lf 56630151028807)) (lf 68725718605853)) (node (node (lf 14698143899) (lf 3285391) (lf 14698143899) (lf 14698143899)) (node (lf 12550856883) (lf 1523886) (lf 12550856883) (lf 12550856883)) (node (lf 119860593524939) (lf 16913309820) (lf 119860593524939) (lf 119860593524939)) (lf 2007269)) (node (node (lf 6509830169) (lf 3539325) (lf 6509830169) (lf 6509830169)) (node (lf 1515577) (lf 1876150) (lf 1515577) (lf 1515577)) (lf 114912858316945) (lf 139104127639725))) (node (node (node (lf 113811198828687) (lf 3227907) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416524425) (lf 15435874328) (lf 12416524425) (lf 12416524425)) (node (lf 139100906021037) (lf 15033172035) (lf 139100906021037) (lf 139100906021037)) (lf 1794139)) (node (node (lf 12282224791) (lf 3490135) (lf 12282224791) (lf 12282224791)) (node (lf 97318524510375) (lf 13825720398) (lf 97318524510375) (lf 97318524510375)) (node (lf 127008023109831) (lf 123159932829786) (lf 127008023109831) (lf 127008023109831)) (lf 1585320401323098144)) (node (node (lf 88521357615247) (lf 3506545) (lf 88521357615247) (lf 88521357615247)) (node (lf 12416622771) (lf 14631157850) (lf 12416622771) (lf 12416622771)) (lf 1695823) (lf 127558852821158)) (node (node (lf 123705863954577) (lf 9663963152) (lf 123705863954577) (lf 123705863954577)) (node (lf 136351858475176) (lf 16912924796) (lf 136351858475176) (lf 136351858475176)) (lf 16309215443) (lf 1666395090623021106))) (node (node (node (lf 7674638247921714299016) (lf 3383707) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 129204361732267) (lf 11678220316) (lf 129204361732267) (lf 129204361732267)) (node (lf 581699) (lf 117661569302606) (lf 581699) (lf 581699)) (lf 120960977617098)) (node (node (lf 155033018785802) (lf 3408225) (lf 155033018785802) (lf 155033018785802)) (node (lf 96768768655502) (lf 15704768618) (lf 96768768655502) (lf 96768768655502)) (node (lf 14027399367) (lf 126458870415456) (lf 14027399367) (lf 14027399367)) (lf 63229100089443)) (node (node (lf 87971601760398) (lf 3539315) (lf 87971601760398) (lf 87971601760398)) (node (lf 16443187381) (lf 2031790) (lf 16443187381) (lf 16443187381)) (lf 1504245711217672206) (lf 1630362445917470762)) (node (node (lf 1876137) (lf 123154966773776) (lf 1876137) (lf 1876137)) (node (lf 103916399583387) (lf 14631256154) (lf 103916399583387) (lf 103916399583387)) (lf 1540279456911474758) (lf 2007157)))) (node (node (node (node (lf 13423149193) (lf 2072701) (lf 13423149193) (lf 13423149193)) (node (lf 1368103) (lf 1425432) (lf 1368103) (lf 1368103)) (node (lf 103366643761306) (lf 15704997994) (lf 103366643761306) (lf 103366643761306)) (lf 118761685827734)) (node (node (lf 1466523) (lf 3178821) (lf 1466523) (lf 1466523)) (node (lf 128655344124075) (lf 119857237147676) (lf 128655344124075) (lf 128655344124075)) (node (lf 1876173) (lf 123159664394326) (lf 1876173) (lf 1876173)) (lf 53332555817045)) (node (node (lf 14698127515) (lf 3424615) (lf 14698127515) (lf 14698127515)) (node (lf 1466419) (lf 1523747) (lf 1466419) (lf 1466419)) (node (lf 50033081294923) (lf 15436914790) (lf 50033081294923) (lf 50033081294923)) (lf 1876195)) (node (node (lf 53328528777233) (lf 3391869) (lf 53328528777233) (lf 53328528777233)) (node (lf 101167352135830) (lf 14362787926) (lf 101167352135830) (lf 101167352135830)) (lf 53331750412305) (lf 129207784521898))) (node (node (node (lf 96217938927759) (lf 2072801) (lf 96217938927759) (lf 96217938927759)) (node (lf 126455515512999) (lf 14362001432) (lf 126455515512999) (lf 126455515512999)) (node (lf 103916399665309) (lf 13825065027) (lf 103916399665309) (lf 103916399665309)) (lf 136903762043093)) (node (node (lf 116560313417877) (lf 3539279) (lf 116560313417877) (lf 116560313417877)) (node (lf 15906218155) (lf 1425566) (lf 15906218155) (lf 15906218155)) (node (lf 56630687948871) (lf 133055269191766) (lf 56630687948871) (lf 56630687948871)) (lf 68725987057693)) (node (node (lf 120409073901723) (lf 3408241) (lf 120409073901723) (lf 120409073901723)) (node (lf 133603213631667) (lf 1425475) (lf 133603213631667) (lf 133603213631667)) (node (lf 128656686547147) (lf 133056342933606) (lf 128656686547147) (lf 128656686547147)) (lf 1892455)) (node (node (lf 6509830161) (lf 3383707) (lf 6509830161) (lf 6509830161)) (node (lf 136901614297269) (lf 15704965226) (lf 136901614297269) (lf 136901614297269)) (lf 1728595) (lf 1135037413527748780))) (node (node (node (lf 113261375783055) (lf 3260675) (lf 113261375783055) (lf 113261375783055)) (node (lf 15637881001) (lf 16241279000) (lf 15637881001) (lf 15637881001)) (node (lf 139100906021021) (lf 15435874371) (lf 139100906021021) (lf 139100906021021)) (lf 1558296054712647754)) (node (node (lf 14429708439) (lf 3359067) (lf 14429708439) (lf 14429708439)) (node (lf 96218744414351) (lf 14631026778) (lf 96218744414351) (lf 96218744414351)) (node (lf 117661570236615) (lf 15369715802) (lf 117661570236615) (lf 117661570236615)) (lf 1585320401323032608)) (node (node (lf 88521357582479) (lf 3359091) (lf 88521357582479) (lf 88521357582479)) (node (lf 12685058227) (lf 15033811040) (lf 12685058227) (lf 12685058227)) (lf 1504246261309063238) (lf 127008761233574)) (node (node (lf 123156108116112) (lf 12214992912) (lf 123156108116112) (lf 123156108116112)) (node (lf 136351858458792) (lf 1523779) (lf 136351858458792) (lf 136351858458792)) (lf 16309248211) (lf 134156727894194))) (node (node (node (lf 7674638256168252833928) (lf 3244303) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 129205167038635) (lf 12215091228) (lf 129205167038635) (lf 129205167038635)) (node (lf 614467) (lf 123159127523406) (lf 614467) (lf 614467)) (lf 120960977617050)) (node (node (lf 10671595675) (lf 3440993) (lf 10671595675) (lf 10671595675)) (node (lf 1450033) (lf 16241639538) (lf 1450033) (lf 1450033)) (node (lf 14564270279) (lf 128657893703776) (lf 14564270279) (lf 14564270279)) (lf 133606435250403)) (node (node (lf 87421510402190) (lf 3252619) (lf 87421510402190) (lf 87421510402190)) (node (lf 101717107957927) (lf 16912859260) (lf 101717107957927) (lf 101717107957927)) (lf 114363102478478) (lf 129758144512202)) (node (node (lf 1482925) (lf 133050571571216) (lf 1482925) (lf 1482925)) (node (lf 102816351084699) (lf 15033909344) (lf 102816351084699) (lf 102816351084699)) (lf 1540279456911474710) (lf 9298276040562678857908)))) (node (node (node (node (lf 5033287691) (lf 1711436585662906428) (lf 5033287691) (lf 5033287691)) (node (lf 100617059377319) (lf 1490968) (lf 100617059377319) (lf 100617059377319)) (node (lf 102816283967642) (lf 16241868914) (lf 102816283967642) (lf 102816283967642)) (lf 118211594469526)) (node (node (lf 1728667) (lf 3359055) (lf 1728667) (lf 1728667)) (node (lf 11879686315) (lf 123155772080156) (lf 11879686315) (lf 11879686315)) (node (lf 125358554317000) (lf 15369683030) (lf 125358554317000) (lf 125358554317000)) (lf 68725987057755)) (node (node (lf 120409073885339) (lf 3359083) (lf 120409073885339) (lf 120409073885339)) (node (lf 102816619602099) (lf 15435874339) (lf 102816619602099) (lf 102816619602099)) (node (lf 58829979639883) (lf 15705350250) (lf 58829979639883) (lf 58829979639883)) (lf 1908965)) (node (node (lf 6509830173) (lf 3416479) (lf 6509830173) (lf 6509830173)) (node (lf 101167352037526) (lf 14631223386) (lf 101167352037526) (lf 101167352037526)) (lf 5436465169) (lf 1941613))) (node (node (node (lf 113810124972175) (lf 2040033) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416524455) (lf 15033171992) (lf 12416524455) (lf 12416524455)) (node (lf 139100906021045) (lf 14362001475) (lf 139100906021045) (lf 139100906021045)) (lf 136904298930391)) (node (node (lf 1237015) (lf 3359063) (lf 1237015) (lf 1237015)) (node (lf 12685025453) (lf 1491102) (lf 12685025453) (lf 12685025453)) (node (lf 47834057990151) (lf 16644751446) (lf 47834057990151) (lf 47834057990151)) (lf 123709890977949)) (node (node (lf 14698373275) (lf 3457393) (lf 14698373275) (lf 14698373275)) (node (lf 16308953267) (lf 13825851470) (lf 16308953267) (lf 16308953267)) (node (lf 14027432139) (lf 16644882534) (lf 14027432139) (lf 14027432139)) (lf 1612345298024710182)) (node (node (lf 88521357631633) (lf 9663873040) (lf 88521357631633) (lf 88521357631633)) (node (lf 136901614297257) (lf 16241836146) (lf 136901614297257) (lf 136901614297257)) (lf 63228026216531) (lf 202317387923504))) (node (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 2031640) (lf 1400875) (lf 1400875)) (node (lf 1135011022027194524) (lf 2031683) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 1558296054712647706)) (node (node (lf 118209782210711) (lf 3490139) (lf 118209782210711) (lf 118209782210711)) (node (lf 96768768688294) (lf 1876126) (lf 96768768688294) (lf 96768768688294)) (node (lf 126457663258823) (lf 138553095848026) (lf 126457663258823) (lf 126457663258823)) (lf 1585320401054597152)) (node (node (lf 87971601793174) (lf 3424627) (lf 87971601793174) (lf 87971601793174)) (node (lf 12685090997) (lf 1876142) (lf 12685090997) (lf 12685090997)) (lf 1504246261309063182) (lf 1117020815994978472)) (node (node (lf 1417385) (lf 12483428368) (lf 1417385) (lf 1417385)) (node (lf 103916399648939) (lf 13825949774) (lf 103916399648939) (lf 103916399648939)) (lf 16443416787) (lf 134156727763122))) (node (node (node (lf 1269911) (lf 3244315) (lf 1269911) (lf 1269911)) (node (lf 129205167055019) (lf 12483526684) (lf 129205167055019) (lf 129205167055019)) (node (lf 680003) (lf 133054732320846) (lf 680003) (lf 680003)) (lf 120960977551514)) (node (node (lf 102815008792731) (lf 3473761) (lf 102815008792731) (lf 102815008792731)) (node (lf 401425) (lf 2031774) (lf 401425) (lf 401425)) (node (lf 15638012103) (lf 133055940280416) (lf 15638012103) (lf 15638012103)) (lf 128658297356515)) (node (node (lf 1318945) (lf 3449251) (lf 1318945) (lf 1318945)) (node (lf 101717107859607) (lf 1523894) (lf 101717107859607) (lf 101717107859607)) (lf 113813011087502) (lf 129758144512170)) (node (node (lf 1876141) (lf 16644177936) (lf 1876141) (lf 1876141)) (node (lf 846779546229620890) (lf 1523813) (lf 846779546229620890) (lf 846779546229620890)) (lf 1540279456911376406) (lf 16712114361)))))
set_option maxRecDepth 65536 in
private def p1871702 : Prog := (q (q (q (q (q (q (q (q (w 0x4ee0af813b02b9 0x8f210cc2190445 0x23c072422384be 0x57c09d8138847b) (w 0x4ee10583088273 0x16a0afc04b0339 0xdc02e435180e6 0x36e06d81fc86a7)) (q (w 0xb8a0fec08b03a5 0x902171c2c90026 0x94411543558486 0x8d613682348457) (w 0x8d413142518472 0xd5e12f8230846b 0x8a2117c26d045d 0x22c074435786ae))) (q (q (w 0xd6e117823886b3 0x20a132c26704c9 0xd2c0414267864e 0xd7e0e581f486bb) (w 0x15a1b0c01300b9 0x89a1b1c0330096 0xd9611c822784da 0xda60da836782b2)) (q (w 0xdae14d810b05b9 0xaf615e81bb0575 0x93a1b6c0cb01c9 0x6ac1994217842e) (w 0x78a127c2a70686 0x91a153c0a90162 0x1e4078434384da 0x97c12b407981e6)))) (q (q (q (w 0x3ce136825481e3 0x40a12ac0cb0205 0xa3212bc0d301ae 0x984108426d80d6) (w 0x86c12381da8423 0x91e132824c8437 0x2e20e0c1c50381 0x1d2126c0a9015e)) (q (w 0x7a4104400f801e 0x3640bc802c84c3 0x4f409b402b8056 0x7ba016c1870306) (w 0x97c12240d983d2 0x8f611e808c82f3 0x3a20aec01302b9 0x8441124245847a))) (q (q (w 0x3a2090c1210002 0x3340834211819a 0x6fe0e281be844b 0x94a12fc169036d) (w 0x3340fc42538486 0x32606480e4851b 0x4860a281490241 0x40a0a2c14d0335)) (q (w 0x7a40ec419b809a 0x24c0a0800483b3 0x5fc1ad81b68127 0x16002801c8283) (w 0x45a00ec133030d 0x9440d94133841a 0x94c120436f832e 0x94e06681f48483))))) (q (q (q (q (w 0x1721b8c03300b9 0xd940aa4373806a 0x88c0d94375836e 0x90c11942238462) (w 0x8ce10682d48463 0x8da1b3c367036d 0x52c0ee42378486 0xdde09481588487)) (q (w 0x75a06dc1cb01b5 0x7240f641d7838e 0x48608e812083db 0x2109c2130001) (w 0x9741094001842a 0x612580008427 0x28a0e1c1c50385 0x28e08381030152))) (q (q (w 0xd5c0ad4215804e 0x7d40bb81f882b7 0x8d611a819882ef 0x92e13582190231) (w 0xab212ec03300ad 0xb5c041426b80e2 0x116022819c86f3 0x4fe0ea813f03a5)) (q (w 0x5ea1bdc02501c9 0xa410a437d825a 0x9c0a6819e842b 0x44c1bc4145828a) (w 0xdfe0b181b4829b 0x1740c2800906ed 0x6440c6812686ef 0x4040128104824f)))) (q (q (q (w 0x64606580e8831b 0x6660d982510331 0x40a1c0c16f06f9 0x35c0a64383819a) (w 0xe1605680a0829b 0x112120c24103dd 0x7c00e404582ea 0x5bc0be4175804e)) (q (w 0x5a4120825e82fb 0xe1e0c582d08483 0xbb21c4c18b050d 0x50c0f381e903c6) (w 0x85c11581ef02ae 0x85e034828683df 0xbc2115c20f05e1 0xe36179838b8416))) (q (q (w 0xba21c7c22b05d1 0xe26178820f0712 0x7a40f7809f05d9 0x2fc12f8241047e) (w 0xbc410782e902d2 0x85c17180090712 0xb24006827505be 0x40c16f4169871a)) (q (w 0xf414e41ef8212 0x19602f806500ae 0x61c0d4812906d1 0x12c013829d05ce) (w 0xb8c0b28009007a 0x5a4172803500ca 0x85e164800d04ea 0x61c0c4812906cd)))))) (q (q (q (q (q (w 0x27c083423f8306 0xbb412fc2df0483 0x8e41138157028e 0x8fc014817105ce) (w 0x3413a816500ca 0xd410b800905c6 0x85e0b482e50592 0x85c0da81a70719)) (q (w 0x19411f817105ce 0x9d4171800902ca 0xb941648035001a 0xb7a032c38f02d2) (w 0x57c17341698092 0x8ac17481a3034e 0x1940b4805d0046 0x7be0b481ee842f))) (q (q (w 0xd4143818b05c9 0x8412f82c8847f 0x97e032816900ba 0x7bc12f826105d9) (w 0x6cc11d82650042 0x8fc1c582f3042e 0x5a402c805f00ba 0x19611582e900ca)) (q (w 0xdba0b4c2eb0105 0x19415741ef8352 0x6cc1288194842f 0x4b40ad83808457) (w 0x77c0a8814a82b7 0x91c130423f83ca 0x94604580e6848f 0x15a12fc20b065d)))) (q (q (q (w 0xe140ee4287806a 0x5c03a41dd83ca 0xb9e0d18260853b 0x362175c10904a9) (w 0x8407140d9848e 0x792176c0e7048f 0x5620a8c1df02a2 0xadc0414159825a)) (q (w 0x6ac125826083cb 0x982031c10b00c6 0x36a125c147046a 0x81a06dc1f502ee) (w 0x5de0d581fb046a 0x4d2046c0130119 0x940744135827e 0x41c04e821483eb))) (q (q (w 0x69c0d482aa83f7 0x85602482fc840f 0x12411ac3010105 0x90c0a781dc8557) (w 0x5d40e88015000a 0x91405580a7015a 0x14c05a80a1014a 0x4f401280e90096)) (q (w 0xdc01381870306 0x1d40c780f4800b 0x3a402d808f00a7 0x49a050c07d006e) (w 0x28400d80f502d6 0x23c03e807f0156 0x22c09b80b30126 0x6e09e803701d2))))) (q (q (q (q (w 0x20c049c0ed0611 0x1416583010036 0x94074808f007a 0xdc01381870306) (w 0x23c04982aa800b 0x6e01b802501d2 0x6c03e80c100a5 0x3a4047803d0172)) (q (w 0x140138183004a 0x16165803700b6 0x56016808b0029 0xb2a00dc01d0119) (w 0x1400d802d0116 0x9401380e9011e 0x83c1844005806e 0xdc02b8075003b))) (q (q (w 0x14e0028353001a 0xc2203ec16506cd 0x4a403e82fd031e 0xa40c181870312) (w 0x17c004808b01d2 0x4c17b803700ae 0x2361a9800d04ee 0x694110803b06dd)) (q (w 0x55c0a481210002 0x8e4098812b044e 0x60b281b700fa 0xc1418581eb03c1) (w 0x73c0da81bb034e 0x5e411c80830296 0x8a411380ed0246 0xddc1848129026e)))) (q (q (q (w 0x5940008189030a 0xbf4042808f016a 0xbec0e0830701d2 0x5cc014805100e2) (w 0xc0c029816d02e2 0xbdc13b808d005a 0xbd418082ff058a 0x3402b805f0012)) (q (w 0xdc00283530026 0x4a403e40018596 0x160c181870312 0xa1a000c00105bd) (w 0x2d408340538092 0x23606580e9010b 0x9d2015c02b0305 0xd402e800d011a))) (q (q (w 0x1e2046c0010092 0xac06581830406 0x1d2049c001006a 0x5c12b81030266) (w 0x24c0148099011a 0x24e00080490002 0x15405a819100c9 0x4049803f06e6)) (q (w 0x202ac00100a6 0x14174409380a6 0x642002c00905c6 0x63c00240a1802a) (w 0x5c0c180a100f2 0x4c049805f011a 0xd4000804900ba 0x140148106800b))))))) (q (q (q (q (q (q (w 0x1600080550092 0x23c00d806f0029 0x32c0c8802b00ba 0x5601b804900a6) (w 0x32c0fd825706f1 0x1240c8808f0592 0x141648015006e 0x6b419b40018002)) (q (w 0x5f2002c207054a 0xaf410d40158446 0x7a413081f904c6 0x90404b82bb037e) (w 0x7c0118021020e 0x4b403e40178572 0x8604f823e8037 0xad2002c005049d))) (q (q (w 0xb0402781f702ee 0x44c01c80270532 0x40408381090222 0xd5c0aa402b819a) (w 0x1ac141403582f6 0x156023819c80a7 0x1e614b818b0681 0x1f601981f504b9)) (q (w 0xdb203cc079065d 0x12402e408d8066 0x28609681408127 0x160d1819d0009) (w 0x7ba031c0bf00c5 0xcc06440a582de 0x394014802c814f 0x354072402d8002)))) (q (q (q (w 0x2b601e825c8157 0x2ce01980cf01d1 0x3260e9813f03ad 0x28200dc01b04fd) (w 0x29c04140a182c6 0xcc1bd825c814f 0x3560d48198819f 0x7b2090c00d06a1)) (q (w 0x752091c1df02a2 0x40724127826a 0x36e06680da8253 0x20a095c1c50105) (w 0x59c18f40c7818e 0x10c07f413184fa 0x39400f81068087 0x31c07680e28267))) (q (q (w 0x3fa09ac2b703ca 0x2bc0658191003e 0xafa07fc099016e 0x21c09bc1e501da) (w 0xabc15682b10132 0xafc0778134827b 0xab404c82af027a 0x6ac12541358562)) (q (w 0x4f402782b4827b 0x42408382b10072 0x4f615881110532 0x18c15a804f020d) (w 0x4f4159801104e2 0x44414c82ad0132 0xac0e040118562 0x2c415381df0286))))) (q (q (q (q (w 0x26405780b70116 0x4415d402b8562 0x93405b80dd0056 0x35c0f28099015e) (w 0x4615680eb0562 0x26408080dd01fd 0x4dc00882ad0562 0xac409a81008023)) (q (w 0xadc07f80c68057 0x792027c2b1055a 0x13a031c0d70226 0xb04031802b01ba) (w 0x2da008c2b10022 0xab4048808f026a 0x4ca008c2af0022 0xabc00882b10196))) (q (q (w 0x3f400f80e48057 0xac15780110562 0xac412a82ae809f 0x1400b404f809e) (w 0x3ec08482bf041e 0x4340728023039a 0x21c0f2810f0582 0xabc00880f701c6)) (q (w 0x13c01582ad0132 0x22c07140058562 0x13c07b80050572 0xac15682af0022) (w 0x22406340058562 0x942008c0e501ce 0x3bc0954017806e 0x91c008402b81da)))) (q (q (q (w 0x4604481d3012a 0x13e18e81470665 0x94a031c3450105 0x632048c0db03fe) (w 0x27c0ef81230162 0xcb4048808c812b 0xb4404a832b0376 0x82c172800505f2)) (q (w 0xcba048c1b9065e 0x1dc0084099841e 0xbb2008c08b0192 0xb440fe808b0402) (w 0x24419481b905ca 0xb9400882d080ef 0x24419481b9064e 0x902008c07705f2))) (q (q (w 0x7e0658191003e 0x16203bc09b0055 0x1141514059801a 0x68c0d381ad0646) (w 0x3340248240808b 0xb44172800505f2 0x2be01981908123 0xbe417280050116)) (q (w 0x70404a40b185a2 0xb4417c80910162 0x5840ae831a8123 0x7640da837f0286) (w 0x98c134834306aa 0xb44002801104c2 0x9b410280910656 0xdc405a80e8812b)))))) (q (q (q (q (q (w 0x7cc06281070066 0x92402280f1065a 0x67c0b6814303b2 0xc8c151804700aa) (w 0x2540d181a7035a 0xb9400282f90022 0x814048832b05a2 0x4404c83248023)) (q (w 0x11605a80928023 0x42c151803f04a9 0x4408482f9000a 0x46172825f0662) (w 0x45a023c00900b5 0x15608181070152 0x2ea048c0c10171 0xbb2043c0c3010e))) (q (q (w 0x87c01d40958112 0x62c17c403b8426 0xdc09440998512 0xb601b802c8163) (w 0x55a055c0d70155 0x13c0ad40b982ca 0xa7a027c31d0666 0x2c2060c2fb0356)) (q (w 0x406740c38196 0xa601480e8818f 0x326065823d0321 0x33e04f80cb020d) (w 0x6a06dc36502b1 0x1e41908009001a 0xcc197836100ba 0xd3c0d882bf0186)))) (q (q (q (w 0xafa00dc30905b6 0x6e184801b0092 0x19c15480ad057d 0x1200dc01b00be) (w 0x1ac13740e38186 0x2fc06c40e780da 0x18414f40d98216 0x1a413d40618512)) (q (w 0x362073c0e7051e 0x34405140d982ce 0x2fe05f827c8147 0x15a021c0cb0085) (w 0xd9a068c03f00de 0x3c02b40f182c6 0x424173400f80ba 0x10e088804281ef))) (q (q (w 0xde207dc1af022d 0x22c04480ab0152 0x3f610882250706 0x2e207fc0ef01c9) (w 0x2e60b281b506ca 0x242080c02500b9 0x58c0db40918136 0x27604e81e28137)) (q (w 0x426142838705a9 0x20a04fc09f03bd 0xa6a086c08f04ae 0xb2c01c803f014a) (w 0xb2a052c2d10212 0xb2c12a810f8092 0x6c4019800e8223 0x292007c2cb022a))))) (q (q (q (q (w 0x13407c82d30162 0x45414d8067001e 0xb3c16581b10222 0x322007c23305b2) (w 0x3c165803301fa 0x12007c2cb0092 0xcc16440a5821e 0x6c044819081f3)) (q (w 0x9ac04182d501fe 0x2ac08380550152 0x3e402b82550196 0x29416482d70596) (w 0x3e00282c9001e 0x4c01980930039 0x6e0078005042e 0x85c044c0330009))) (q (q (w 0x1d401e8360814b 0x14052801300b6 0x26200dc01b001e 0xbec01280d50162) (w 0x24c0258215053e 0x17c0a180398072 0x574009836100b6 0x16c03781210032)) (q (w 0x4e200cc0330026 0xe401281430162 0x1bc00c80bb0116 0xd84090805b00be) (w 0x14009801b0066 0xbda00cc217001e 0x17400c80050092 0x214007401b800a)))) (q (q (q (w 0x32c074801905ee 0x6417b801b0092 0x85c0198217000a 0x4ac1af400f800a) (w 0x33411280a9021a 0x3a41c180d7011e 0xb2a00cc0cd01ca 0x2e4007401b829a)) (q (w 0xe6050800e804b 0xc2a02dc20d0671 0xd62042c29f0216 0x6e40e081f3018a) (w 0xd6c1be409383e2 0x4002409b8136 0xa04033828e8003 0x9c01180188143))) (q (q (w 0x95c02a4023851a 0x22c05981c2804f 0x7c18340a5800a 0x85c04580a5037a) (w 0x6f402480a2803f 0x1400f82cb05b2 0xb2c01182d8803f 0x3c0a981268047)) (q (w 0x5a052c08b0147 0x22c09380018002 0x85c00f8023002f 0x7e0078153000a) (w 0x5e0078153002d 0x8e06e8049004d 0x1400b82cb0146 0x5c165808d040a)))))))) (q (q (q (q (q (q (w 0x5c16580c3000a 0x8c0024027800a 0x27401540238596 0x8240a182db03ce) (w 0x3cc11b8263032a 0x3a406281f304b2 0xdac0dc808d0046 0x5bc0e1829b0356)) (q (w 0x9c16580e305a2 0x7c102800503e2 0x2da011c0050066 0x46405e830900ee) (w 0x5bc049825b0432 0x3ac042801100c2 0x140f881c30066 0xbb40198191040a))) (q (q (w 0x9c011808b0002 0x14032801f000a 0x8e0e18016803f 0x33c01180330421) (w 0x8a013c08b007e 0x292015c08b0166 0xc40c04077837a 0x65c0a4803b025e)) (q (w 0x9641188237032a 0x5c0b780330126 0xac1448077060e 0x9c16282f50022) (w 0x6028800f0002 0xdbc01881490075 0x560b780150456 0x17c03882d50212)))) (q (q (q (w 0x3c00c805705b2 0xa1416182cd00a2 0xcc16882cb007e 0x1400082cb01c6) (w 0x972000c217003e 0xb2c16a803f00e2 0xbf4038807c802f 0x69c00b808b004e)) (q (w 0x1400f82170002 0x5e01e80048003 0x5e00b83710009 0x59403680db0369) (w 0x2b200fc00f034e 0x7c17e802780e2 0x3413b802d0022 0x54c00280170012))) (q (q (w 0xb7c0008303001e 0x2d40218082802f 0x64403c80ff01da 0xce402780cb011a) (w 0x2419e8325067e 0x560c580148057 0x9f4137827304f2 0x440d3800f003e)) (q (w 0x2406880c300a2 0x6402b805f00ba 0xac0028017007e 0x15c0e080710042) (w 0x3c0a9801900ba 0xfc0c980010186 0x140198005002e 0x860228106803f))))) (q (q (q (q (w 0x1ac00a80190699 0x3c19d8089034e 0x416383150652 0x30c00f8293004e) (w 0x14400b803f042e 0x17200ac001000a 0x15412b80e1016a 0x12400280cb020e)) (q (w 0x2241028005002a 0xbf200bc00500ca 0x9dc1aa807306fe 0x3c13080d904d2) (w 0x64c060829f000a 0x541028017010a 0x3b4053401980be 0x24404382350612))) (q (q (w 0x1400e8075001a 0xc1400a830105be 0x3c200cc0170032 0x8bc0bf802f008e) (w 0x30403081b30472 0x440968193002a 0x26400780010606 0xb7c0028019018e)) (q (w 0x5c1844015802e 0x5c00a82fd041e 0xb2c06482c8802b 0x5404482c8802f) (w 0x600a8001002e 0x1a410c82eb0231 0x3ac0ac8295045a 0x30c046834d065a)))) (q (q (q (w 0x4c402482ef0046 0x4c006831f04fa 0x17400680bf0012 0xb6412082ef0066) (w 0xbba009c005060e 0x4e00983070196 0x4c18380490009 0x5606980f48027)) (q (w 0x25c0cf80f70209 0x7a40ec81db0286 0x28401e8058802f 0x17c073828f00a6) (w 0x54c0074019850a 0x36006805c803f 0x4a011c0010615 0x404074401384a6))) (q (q (w 0x416940278066 0x8c17d402b85ba 0xc604c82fc8047 0xdd200cc06b0031) (w 0x6c402d403b82c6 0x51407d82548087 0x640c5809a808b 0x7f4031800f0522)) (q (w 0x4c0b78339038e 0x30c13381c50396 0x1ec040807f0602 0x99400b4019866a) (w 0x8e411d835d0686 0x1ac0c581b30416 0x5140d182910692 0x49419c8019009a)))))) (q (q (q (q (q (w 0x30c133800f02a6 0x72404f83470376 0x18c18081cb0026 0x1fc0e281c703fa) (w 0x112009c08100f6 0x54c0928043009a 0x7240e2809f001e 0x5a41bc80130602)) (q (w 0x1403f808100f6 0x4106834a802f 0x140098017066a 0x20403d816906f2) (w 0xa2a000c10d00fe 0x82c18b40138316 0x661078316802f 0xc640d381710621))) (q (q (w 0xdd40c48183002e 0x1bc13c81650172 0xd4c02b800900be 0xb8401b811d0236) (w 0x16200bc00f007a 0xd40b2827900de 0xbd4166803f0026 0x5c187801f061a)) (q (w 0xc4c08f811d0236 0xc3c009803a802f 0x46c00782f50186 0xa8403382e1023a) (w 0x640028313002e 0xb7c1b180048027 0x5c09d8022802f 0x64c1058022802f)))) (q (q (q (w 0xa7400540198612 0x84c02e821d0082 0x240178003000e 0xbf407880390076) (w 0x4b400c82fb003a 0x17c1628005001e 0xe0098303002e 0x1400781530059)) (q (w 0x74018400785be 0xe00380110006 0xbf40d181430049 0x57c0d082770012) (w 0xa40068027041e 0x82c01180330096 0x22c00b805f000a 0x1e16582df0006))) (q (q (w 0xcc176801506b1 0xb7c001808b000a 0xc22003c0070596 0x2616f800701de) (w 0xc16f8095000d 0x23400240038012 0x12400140078006 0x2bc0024009800a)) (q (w 0x41c001400b8006 0x3740108004801b 0xc003800b01be 0x6c081400f8012) (w 0x37404780090006 0x4600780070016 0xac0cd80a90001 0x374007800d0022))))) (w 0x1400380090016 0x2170006 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1871702 : (runProg 5 (evenMask 217) (s1871702,get4 s1871702 0) p1871702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  intro h31 h32 h55 h56 h59 h60 h61 h67 h69 h73 h76 h95 h96 h97 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have good : Claims4 f s1871702 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u128 Z3115 128),(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,⟨(R u82 Z914 82),(R Z3918 u76 76),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z4058 u29 29),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R (R Z2196 u47 47) u59 59)⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z3446,(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,⟨(R (R Z1070 u69 69) u81 81),Z3947,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R Z4112 u60 60),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,(R (R Z2328 u111 111) u125 125)⟩,⟨⟨Z648,Z3762,Z648,Z648⟩,⟨Z1211,(R Z3980 u15 15),Z1211,Z1211⟩,⟨(R u98 Z1829 98),(R Z4139 u60 60),(R u98 Z1829 98),(R u98 Z1829 98)⟩,(R (R Z2538 u81 81) u97 97)⟩,⟨⟨(R u32 Z789 32),Z3866,(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R Z1388 u95 95),(R Z4036 u27 27),(R Z1388 u95 95),(R Z1388 u95 95)⟩,Z2011,(R Z2749 u119 119)⟩⟩,⟨⟨⟨Z300,(R (R Z3201 u61 61) u64 64),Z300,Z300⟩,⟨Z952,(R (R Z3924 u29 29) u76 76),Z952,Z952⟩,⟨Z1500,(R (R Z4063 u29 29) u60 60),Z1500,Z1500⟩,Z2223⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z3683,(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,⟨(R u82 Z1107 82),(R Z3959 u60 60),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1746,Z4118,Z1746,Z1746⟩,Z2333⟩,⟨⟨(R u73 Z656 73),Z3805,(R u73 Z656 73),(R u73 Z656 73)⟩,⟨(R u73 Z1264 73),(R (R Z4017 u23 23) u27 27),(R u73 Z1264 73),(R u73 Z1264 73)⟩,⟨Z1867,(R Z4150 u60 60),Z1867,Z1867⟩,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨(R u32 Z794 32),Z3878,(R u32 Z794 32),(R u32 Z794 32)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z4041 u27 27),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,(R u56 Z2031 56),(R u56 Z2755 56)⟩⟩,⟨⟨⟨Z336,Z3317,Z336,Z336⟩,⟨(R u82 Z1007 82),(R Z3933 u76 76),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1534,Z4083,Z1534,Z1534⟩,Z2257⟩,⟨⟨Z521,Z3719,Z521,Z521⟩,⟨(R u82 Z1120 82),(R (R Z3965 u15 15) u29 29),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1765,Z4123,Z1765,Z1765⟩,Z2435⟩,⟨⟨Z671,Z3830,Z671,Z671⟩,⟨(R u73 Z1280 73),(R Z4023 u23 23),(R u73 Z1280 73),(R u73 Z1280 73)⟩,(R u98 Z1937 98),Z2636⟩,⟨⟨Z807,(R Z3897 u15 15),Z807,Z807⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z4048 u27 27) u60 60),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,(R u73 Z2103 73),Z2912⟩⟩,⟨⟨⟨Z399,Z3339,Z399,Z399⟩,⟨Z1051,(R Z3940 u15 15),Z1051,Z1051⟩,⟨(R (R u32 Z1632 32) u64 64),Z4101,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,(R (R Z2300 u47 47) u61 61)⟩,⟨⟨Z618,Z3758,Z618,Z618⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z3975 u15 15),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1796 u67 67) u97 97),Z4134,(R (R Z1796 u67 67) u97 97),(R (R Z1796 u67 67) u97 97)⟩,Z2488⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z3840,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1328 82),(R Z4031 u23 23),(R u82 Z1328 82),(R u82 Z1328 82)⟩,(R (R Z1983 u47 47) u55 55),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u82 Z907 82),Z3904,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1479,(R Z4054 u29 29),Z1479,Z1479⟩,(R u98 Z2158 98),(R (R Z2964 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u128 Z3116 128),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z3919 u15 15) u76 76),(R u82 (R (R Z916 u66 66) u81 81) 82),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z4059 u29 29),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R (R Z2219 u111 111) u123 123)⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z3619,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,⟨(R (R Z1072 u69 69) u81 81),Z3950,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R u98 Z1735 98),Z4114,(R u98 Z1735 98),(R u98 Z1735 98)⟩,Z2329⟩,⟨⟨(R u73 Z650 73),Z3763,(R u73 Z650 73),(R u73 Z650 73)⟩,⟨Z1214,(R Z3981 u23 23),Z1214,Z1214⟩,⟨Z1852,Z4140,Z1852,Z1852⟩,(R (R Z2539 u81 81) u97 97)⟩,⟨⟨(R u32 Z791 32),Z3873,(R u32 Z791 32),(R u32 Z791 32)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z4038 u27 27),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R u56 Z2019 56),(R (R Z2750 u119 119) u125 125)⟩⟩,⟨⟨⟨(R (R Z321 u15 15) u23 23),(R u128 (R u127 Z3291 127) 128),(R (R Z321 u15 15) u23 23),(R (R Z321 u15 15) u23 23)⟩,⟨Z961,(R Z3926 u76 76),Z961,Z961⟩,⟨(R u32 Z1516 32),(R Z4064 u29 29),(R u32 Z1516 32),(R u32 Z1516 32)⟩,Z2230⟩,⟨⟨(R u73 Z455 73),Z3684,(R u73 Z455 73),(R u73 Z455 73)⟩,⟨(R u82 Z1108 82),Z3960,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1752,Z4119,Z1752,Z1752⟩,Z2339⟩,⟨⟨(R u73 Z657 73),Z3823,(R u73 Z657 73),(R u73 Z657 73)⟩,⟨(R u73 Z1273 73),(R (R Z4018 u23 23) u29 29),(R u73 Z1273 73),(R u73 Z1273 73)⟩,⟨(R (R Z1900 u69 69) u97 97),Z4152,(R (R Z1900 u69 69) u97 97),(R (R Z1900 u69 69) u97 97)⟩,(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨(R u32 Z796 32),Z3879,(R u32 Z796 32),(R u32 Z796 32)⟩,⟨Z1394,(R Z4043 u27 27),Z1394,Z1394⟩,Z2041,Z2788⟩⟩,⟨⟨⟨Z346,Z3321,Z346,Z346⟩,⟨(R u82 Z1010 82),(R Z3934 u76 76),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1535,Z4085,Z1535,Z1535⟩,Z2276⟩,⟨⟨(R u73 Z550 73),Z3722,(R u73 Z550 73),(R u73 Z550 73)⟩,⟨Z1156,(R Z3969 u15 15),Z1156,Z1156⟩,⟨Z1789,Z4124,Z1789,Z1789⟩,(R (R Z2458 u47 47) u64 64)⟩,⟨⟨Z752,Z3831,Z752,Z752⟩,⟨(R u82 Z1316 82),(R Z4024 u23 23),(R u82 Z1316 82),(R u82 Z1316 82)⟩,Z1958,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z812,Z3898,Z812,Z812⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z4049 u27 27),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,(R u73 Z2106 73),(R (R Z2938 u59 59) u61 61)⟩⟩,⟨⟨⟨Z402,Z3341,Z402,Z402⟩,⟨Z1053,(R Z3943 u23 23),Z1053,Z1053⟩,⟨(R u34 (R u1 Z1663 1) 34),Z4103,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,(R (R Z2323 u111 111) u125 125)⟩,⟨⟨(R (R (R Z639 u9 9) u15 15) u29 29),Z3759,(R (R (R Z639 u9 9) u15 15) u29 29),(R (R (R Z639 u9 9) u15 15) u29 29)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z3976 u15 15),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u98 Z1826 98),Z4135,(R u98 Z1826 98),(R u98 Z1826 98)⟩,Z2499⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z3841,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1329 82),(R (R Z4032 u23 23) u60 60),(R u82 Z1329 82),(R u82 Z1329 82)⟩,(R (R Z1984 u47 47) u55 55),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u82 Z909 82),Z3909,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1481,(R Z4055 u29 29),Z1481,Z1481⟩,(R (R Z2191 u47 47) u59 59),Z2965⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z3177,(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,⟨Z917,(R (R Z3922 u23 23) u76 76),Z917,Z917⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z4060 u29 29),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R (R Z2221 u111 111) u123 123)⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z3632,(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,⟨(R (R Z1075 u69 69) u81 81),Z3951,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R u98 Z1740 98),Z4115,(R u98 Z1740 98),(R u98 Z1740 98)⟩,Z2330⟩,⟨⟨(R u73 Z651 73),Z3787,(R u73 Z651 73),(R u73 Z651 73)⟩,⟨Z1235,(R Z3985 u29 29),Z1235,Z1235⟩,⟨Z1854,Z4142,Z1854,Z1854⟩,(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z792,Z3874,Z792,Z792⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z4039 u27 27),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,Z2020,(R (R Z2752 u119 119) u125 125)⟩⟩,⟨⟨⟨Z334,(R u128 (R u127 Z3293 127) 128),Z334,Z334⟩,⟨(R (R Z966 u67 67) u81 81),(R Z3929 u76 76),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨Z1532,Z4079,Z1532,Z1532⟩,Z2252⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z3688,(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,⟨(R u82 Z1109 82),(R (R Z3963 u15 15) u23 23),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1763,Z4121,Z1763,Z1763⟩,Z2345⟩,⟨⟨Z660,Z3827,Z660,Z660⟩,⟨Z1274,(R Z4020 u23 23),Z1274,Z1274⟩,⟨(R (R Z1901 u69 69) u97 97),Z4155,(R (R Z1901 u69 69) u97 97),(R (R Z1901 u69 69) u97 97)⟩,Z2594⟩,⟨⟨(R u32 Z797 32),Z3881,(R u32 Z797 32),(R u32 Z797 32)⟩,⟨Z1424,(R Z4045 u27 27),Z1424,Z1424⟩,Z2064,(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3323,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u82 Z1011 82),(R Z3937 u76 76),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1536,Z4091,Z1536,Z1536⟩,(R (R Z2297 u47 47) u61 61)⟩,⟨⟨(R u73 Z551 73),Z3733,(R u73 Z551 73),(R u73 Z551 73)⟩,⟨Z1167,(R Z3971 u15 15),Z1167,Z1167⟩,⟨(R (R Z1794 u67 67) u97 97),Z4126,(R (R Z1794 u67 67) u97 97),(R (R Z1794 u67 67) u97 97)⟩,(R (R Z2459 u47 47) u64 64)⟩,⟨⟨Z755,Z3833,Z755,Z755⟩,⟨(R u82 Z1319 82),(R Z4025 u23 23),(R u82 Z1319 82),(R u82 Z1319 82)⟩,(R (R Z1979 u47 47) u55 55),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R (R Z829 u76 76) u96 96),(R Z3901 u27 27),(R (R Z829 u76 76) u96 96),(R (R Z829 u76 76) u96 96)⟩,⟨(R (R Z1446 u76 76) u96 96),(R Z4051 u29 29),(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩,(R u73 Z2109 73),(R (R Z2960 u123 123) u125 125)⟩⟩,⟨⟨⟨Z405,Z3385,Z405,Z405⟩,⟨Z1058,(R Z3944 u27 27),Z1058,Z1058⟩,⟨(R u34 (R u1 Z1666 1) 34),Z4105,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,(R (R Z2325 u111 111) u125 125)⟩,⟨⟨(R u73 Z645 73),Z3760,(R u73 Z645 73),(R u73 Z645 73)⟩,⟨Z1182,(R Z3978 u15 15),Z1182,Z1182⟩,⟨(R u98 Z1827 98),Z4136,(R u98 Z1827 98),(R u98 Z1827 98)⟩,Z2525⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z3854,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1369,(R Z4033 u23 23),Z1369,Z1369⟩,(R (R Z2008 u111 111) u119 119),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u82 Z910 82),Z3915,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1490,(R Z4056 u29 29),Z1490,Z1490⟩,(R (R Z2193 u47 47) u59 59),Z3017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),(R (R Z3200 u61 61) u64 64),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z948,(R (R Z3923 u27 27) u76 76),Z948,Z948⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z4062 u29 29),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R (R Z2222 u111 111) u123 123)⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z3680,(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,⟨(R u82 Z1103 82),Z3952,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z4117,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩,Z2332⟩,⟨⟨Z654,Z3801,Z654,Z654⟩,⟨Z1262,Z4005,Z1262,Z1262⟩,⟨Z1866,Z4144,Z1866,Z1866⟩,(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨(R u32 Z793 32),Z3875,(R u32 Z793 32),(R u32 Z793 32)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z4040 u27 27),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R u56 Z2021 56),Z2753⟩⟩,⟨⟨⟨Z335,(R u128 (R u127 Z3296 127) 128),Z335,Z335⟩,⟨(R u82 Z998 82),(R Z3931 u76 76),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1533,Z4081,Z1533,Z1533⟩,Z2255⟩,⟨⟨Z512,Z3716,Z512,Z512⟩,⟨(R u82 Z1113 82),(R (R Z3964 u15 15) u27 27),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1764,(R Z4122 u60 60),Z1764,Z1764⟩,Z2359⟩,⟨⟨(R u73 Z663 73),Z3829,(R u73 Z663 73),(R u73 Z663 73)⟩,⟨(R u73 Z1277 73),(R Z4022 u23 23),(R u73 Z1277 73),(R u73 Z1277 73)⟩,⟨(R u98 Z1932 98),(R Z4156 u60 60),(R u98 Z1932 98),(R u98 Z1932 98)⟩,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z805,(R Z3895 u76 76),Z805,Z805⟩,⟨Z1429,(R Z4047 u27 27),Z1429,Z1429⟩,Z2076,(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩⟩,⟨⟨⟨Z353,Z3335,Z353,Z353⟩,⟨Z1023,(R (R Z3938 u60 60) u76 76),Z1023,Z1023⟩,⟨(R Z1552 u96 96),(R Z4099 u60 60),(R Z1552 u96 96),(R Z1552 u96 96)⟩,(R (R Z2299 u47 47) u61 61)⟩,⟨⟨Z557,Z3739,Z557,Z557⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z3974 u15 15),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1795 u67 67) u97 97),Z4132,(R (R Z1795 u67 67) u97 97),(R (R Z1795 u67 67) u97 97)⟩,(R (R Z2460 u47 47) u64 64)⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z3837,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1325 82),(R Z4027 u23 23),(R u82 Z1325 82),(R u82 Z1325 82)⟩,(R (R Z1982 u47 47) u55 55),(R Z2699 u120 120)⟩,⟨⟨(R u82 Z906 82),(R Z3902 u29 29),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1478,(R Z4053 u29 29),Z1478,Z1478⟩,(R u98 Z2151 98),(R (R Z2961 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u73 (R u65 Z443 65) 73),Z3445,(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,⟨Z1064,(R Z3945 u29 29),Z1064,Z1064⟩,⟨(R u34 (R u1 Z1668 1) 34),Z4111,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,(R (R Z2326 u111 111) u125 125)⟩,⟨⟨Z647,Z3761,Z647,Z647⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R Z3979 u15 15) u60 60),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨(R u98 Z1828 98),Z4138,(R u98 Z1828 98),(R u98 Z1828 98)⟩,(R (R Z2537 u81 81) u97 97)⟩,⟨⟨Z777,Z3861,Z777,Z777⟩,⟨Z1375,(R (R Z4034 u27 27) u29 29),Z1375,Z1375⟩,(R (R Z2010 u111 111) u119 119),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u82 Z912 82),(R Z3916 u60 60),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R Z1494 u95 95),(R Z4057 u29 29),(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R (R Z2195 u47 47) u59 59),(R u128 Z3110 128)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1871702 ok1871702)
