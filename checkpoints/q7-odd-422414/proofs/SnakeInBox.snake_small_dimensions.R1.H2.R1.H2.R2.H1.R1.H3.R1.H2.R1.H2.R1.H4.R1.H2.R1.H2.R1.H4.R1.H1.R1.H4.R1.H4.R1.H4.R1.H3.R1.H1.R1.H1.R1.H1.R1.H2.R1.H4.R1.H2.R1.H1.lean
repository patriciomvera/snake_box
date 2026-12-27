import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2577532 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 113260301500446) (lf 90119) (lf 90119)) (lf 127005875298439) (lf 44535523139655) (lf 8121131061)) (node (node (lf 43432789794823) (lf 12482797626) (lf 43432789794823) (lf 43432789794823)) (lf 62125695688749) (lf 14564368595) (lf 3178789)) (node (node (lf 84023517546404981246148614) (lf 1876088) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 66524279021593) (lf 761947) (lf 3424597)) (node (lf 1288046537603203086) (lf 118210990497927) (lf 66528037642343) (lf 3473791))) (node (node (node (lf 1543626759) (lf 1597475) (lf 1543626759) (lf 1543626759)) (lf 1400875) (lf 1712209) (lf 208914994790492)) (node (node (lf 1187857) (lf 14630469699) (lf 1187857) (lf 1187857)) (lf 92487031319405306755432466) (lf 12617996332616565440534) (lf 3457327)) (node (lf 6715326495144419672198) (lf 102816283967642) (lf 778327) (lf 3490145)) (node (lf 10537345169) (lf 7047159881) (lf 1630362445917470762) (lf 126453501706256))) (node (node (node (lf 7305658333200028598407) (lf 1335408) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1053937981860438178) (lf 63227757764691) (lf 3416479)) (node (node (lf 5570453523) (lf 119860592590926) (lf 5570453523) (lf 5570453523)) (lf 4094074931) (lf 66526426882121) (lf 3326265)) (node (lf 32437539397651) (lf 1728707) (lf 193520221225040) (lf 3457387)) (node (lf 827445) (lf 50033081278475) (lf 7584194605) (lf 119856968712216))) (node (node (node (lf 24740957921293) (lf 11677859886) (lf 24740957921293) (lf 24740957921293)) (lf 1433647) (lf 133605092909203) (lf 3277077)) (node (node (lf 10182981059645553156114) (lf 14630559834) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 30239992635415) (lf 12765570287955625001034) (lf 3342661)) (node (lf 102815008776339) (lf 1630279) (lf 1908965) (lf 3252619)) (node (lf 30239724199943) (lf 5167996941) (lf 1666395641519816786) (lf 117658213859356)))) (node (node (node (node (lf 9518817198302440800262) (lf 15369224222) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8486322024707295297670) (lf 12322848423588720623686) (lf 134705476960436)) (node (node (lf 96216999387271) (lf 119859250413626) (lf 96216999387271) (lf 96216999387271)) (lf 62125695639569) (lf 14832836821) (lf 3309861)) (node (node (lf 87421443301511) (lf 15436021862) (lf 87421443301511) (lf 87421443301511)) (lf 33539064487963) (lf 6241869853) (lf 3473751)) (node (lf 1288081172555022350) (lf 127007486173319) (lf 66527500754985) (lf 85771570872336))) (node (node (node (lf 4764917767) (lf 13825761358) (lf 4764917767) (lf 4764917767)) (lf 32438747488267) (lf 5436465169) (lf 3129438)) (node (node (lf 10035389090457605750792) (lf 1876163) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 102816485367955) (lf 118211661586583) (lf 3244337)) (node (lf 7896026205551489900678) (lf 33539064438813) (lf 6376087631) (lf 3309923)) (node (lf 86871888822416) (lf 14564270279) (lf 130307900137643) (lf 9664659472))) (node (node (node (lf 40133315338247) (lf 1335416) (lf 40133315338247) (lf 40133315338247)) (lf 3288703019) (lf 63227757748243) (lf 3547567)) (node (node (lf 10403111059) (lf 128656685744206) (lf 10403111059) (lf 10403111059)) (lf 3825639445) (lf 66526426865689) (lf 3473723)) (node (lf 50029859659795) (lf 827477) (lf 106994141352965631956762658) (lf 3408241)) (node (lf 1482915) (lf 99740291233316286277107722) (lf 62129722695761) (lf 10201464856))) (node (node (node (lf 112161729937549) (lf 12214362166) (lf 112161729937549) (lf 112161729937549)) (lf 25841409253391) (lf 8929206032956583854226) (lf 3490073)) (node (node (lf 1237015) (lf 14630649946) (lf 1237015) (lf 1237015)) (lf 1396146124410372118) (lf 121510733439179) (lf 3162443)) (node (lf 837756402579759250) (lf 56630687899719) (lf 1612345848116297798) (lf 3506553)) (node (lf 88858040197222780681601030) (lf 7315628109) (lf 133605898215603) (lf 126454307012636)))) (node (node (node (node (lf 1335443) (lf 133051511095326) (lf 1335443) (lf 1335443)) (lf 2751782921) (lf 12322848423038629232654) (lf 1693419988130267224)) (node (node (lf 113811198713999) (lf 128655343566906) (lf 113811198713999) (lf 113811198713999)) (lf 32439284441139) (lf 9003002018649834406036) (lf 3326247)) (node (node (lf 118209782161559) (lf 16241279088) (lf 118209782161559) (lf 118209782161559)) (lf 1414163272303001626) (lf 6241755165) (lf 3391835)) (node (lf 10671546511) (lf 8486466154191170060422) (lf 108807751456828358694338600) (lf 95667175669776))) (node (node (node (lf 11208302727) (lf 14631067738) (lf 11208302727) (lf 11208302727)) (lf 90067113590792198824411146) (lf 7583965257) (lf 3219847)) (node (node (lf 1543675923) (lf 15705071722) (lf 1543675923) (lf 1543675923)) (lf 133603213631667) (lf 118761685827734) (lf 3359031)) (node (lf 10330573028832560988180) (lf 11658617006051033448476) (lf 6375989279) (lf 3424615)) (node (lf 417827) (lf 15638077641) (lf 129758144315562) (lf 10939990040))) (node (node (node (lf 1006739467) (lf 13087653934) (lf 1006739467) (lf 1006739467)) (lf 4094042157) (lf 102158438020455122562727954) (lf 3244301)) (node (node (lf 14161240211) (lf 119861129461846) (lf 14161240211) (lf 14161240211)) (lf 7852171285) (lf 66526426767385) (lf 3309885)) (node (lf 50031738707987) (lf 1745091) (lf 8929260084949279064226) (lf 3506545)) (node (lf 1482925) (lf 129207314800843) (lf 1657386792527921232) (lf 10469269532))) (node (node (node (lf 17043571204103) (lf 119858981978166) (lf 17043571204103) (lf 17043571204103)) (lf 1360112928808026126) (lf 7852433491) (lf 3490077)) (node (node (lf 30238650343447) (lf 15436914790) (lf 30238650343447) (lf 30238650343447)) (lf 12282282134) (lf 990912328639266970) (lf 3359055)) (node (lf 51131384569883) (lf 56630687883271) (lf 128108608413863) (lf 3375485)) (node (lf 96218610196615) (lf 14832738507) (lf 133605831098546) (lf 10469965852)))) (node (node (node (node (lf 1006706695) (lf 12214255651) (lf 1006706695) (lf 1006706695)) (lf 11342766217) (lf 936862535504150670) (lf 7852630109)) (node (node (lf 113811198828687) (lf 13825065027) (lf 113811198828687) (lf 113811198828687)) (lf 63225878470707) (lf 48934106488855) (lf 3457325)) (node (lf 100615985488007) (lf 102816351084699) (lf 121510666338460) (lf 3375457)) (node (lf 1302685) (lf 7047028807) (lf 1925227) (lf 13087408144))) (node (node (node (lf 13355835527) (lf 15436374118) (lf 13355835527) (lf 13355835527)) (lf 129204361732267) (lf 114912858284177) (lf 3285391)) (node (node (lf 3422740499) (lf 16241942642) (lf 3422740499) (lf 3422740499)) (lf 8929043885775664726162) (lf 66526426882133) (lf 3506487)) (node (lf 17044376608787) (lf 680003) (lf 1585318752055656528) (lf 3178857)) (node (lf 1466531) (lf 1663051) (lf 62129722712109) (lf 10201096216))) (node (node (node (lf 2885902347) (lf 11677769774) (lf 2885902347) (lf 2885902347)) (lf 7315234829) (lf 120410819158163) (lf 3522833)) (node (node (lf 15944596496403) (lf 128657222615126) (lf 15944596496403) (lf 15944596496403)) (lf 134152566751380) (lf 119311240331416) (lf 3195205)) (node (lf 120407194837147) (lf 1745101) (lf 860261) (lf 3424627)) (node (lf 1368103) (lf 1053962173398212802) (lf 13577312604388730732592) (lf 102265050841116))) (node (node (node (lf 43433863553039) (lf 128655075131446) (lf 43433863553039) (lf 43433863553039)) (lf 11745443982) (lf 7852499029) (lf 3440927)) (node (node (lf 47830836371475) (lf 1876080) (lf 47830836371475) (lf 47830836371475)) (lf 31339772715033) (lf 120410617757850) (lf 3539279)) (node (lf 10478164998020038606860) (lf 118211393167559) (lf 1044962122311188646) (lf 3359103)) (node (lf 127004935774343) (lf 15906513101) (lf 66528306159669) (lf 100066161770526))))) (node (node (node (node (node (lf 155655) (lf 117658348077086) (lf 155655) (lf 155655)) (lf 6715398561535624495238) (lf 44535523139599) (lf 112434528969722038816768052)) (node (node (lf 43433863667727) (lf 13087752250) (lf 43433863667727) (lf 43433863667727)) (lf 62125695688745) (lf 14832804051) (lf 3195173)) (node (node (lf 87421443301523) (lf 128658296356966) (lf 87421443301523) (lf 87421443301523)) (lf 11511025036863824265240) (lf 6241869853) (lf 3359063)) (node (lf 10551960965571011592206) (lf 127007083520135) (lf 62129454243913) (lf 3506559))) (node (node (node (lf 2617368583) (lf 1335363) (lf 2617368583) (lf 2617368583)) (lf 32438747504683) (lf 5436465229) (lf 208914994790460)) (node (node (lf 26939175837705) (lf 14631329882) (lf 26939175837705) (lf 26939175837705)) (lf 102816619602099) (lf 119311441748167) (lf 3506479)) (node (lf 7895918115861830975622) (lf 102816283967642) (lf 778319) (lf 3514795)) (node (lf 1286297) (lf 5973286921) (lf 1630362445917274154) (lf 128652524994576))) (node (node (node (lf 1122313) (lf 16241279011) (lf 1122313) (lf 1122313)) (lf 1053944578930204834) (lf 63228026200147) (lf 3449251)) (node (node (lf 10403094675) (lf 13825253454) (lf 10403094675) (lf 10403094675)) (lf 3557187605) (lf 66526426882073) (lf 3359035)) (node (lf 32437539397643) (lf 1859779) (lf 1859683) (lf 3309933)) (node (lf 10773348927599370633250) (lf 58829979607051) (lf 110016382146554406048989228) (lf 10201374744))) (node (node (node (lf 42333143965709) (lf 133052584837166) (lf 42333143965709) (lf 42333143965709)) (lf 26941189349415) (lf 133605361344659) (lf 3211543)) (node (node (lf 86321931657363) (lf 15369715802) (lf 86321931657363) (lf 86321931657363)) (lf 1396146674501828646) (lf 12765570287955625000986) (lf 3162439)) (node (lf 120407194820755) (lf 47834058006599) (lf 1941733) (lf 3375481)) (node (lf 56628540203047) (lf 6241787981) (lf 1666395641519816754) (lf 119857237147676)))) (node (node (node (node (lf 1204359) (lf 126454441230366) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 100948774286038799349235726) (lf 66528306077785)) (node (node (lf 113809185431687) (lf 12483076154) (lf 113809185431687) (lf 113809185431687)) (lf 11215841098488869093392) (lf 16443449557) (lf 3326245)) (node (node (lf 118208171548823) (lf 15704391786) (lf 118208171548823) (lf 118208171548823)) (lf 33539064422427) (lf 761941) (lf 3490135)) (node (lf 10551960965571011592206) (lf 127008023044231) (lf 66528037642313) (lf 86871082516496))) (node (node (node (lf 4765048839) (lf 14362001443) (lf 4765048839) (lf 4765048839)) (lf 58827831894059) (lf 62127843434513) (lf 3162371)) (node (node (lf 14026940559) (lf 15435874371) (lf 14026940559) (lf 14026940559)) (lf 133603213615283) (lf 118761685926086) (lf 3162419)) (node (lf 7896026205551422750854) (lf 4094124077) (lf 6376087583) (lf 3342691)) (node (lf 1335331) (lf 15638012103) (lf 129207851638955) (lf 85772107743256))) (node (node (node (lf 9740205152083657170950) (lf 100067235512366) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 4094009387) (lf 63228026183699) (lf 3383707)) (node (node (lf 12013723795) (lf 13825343566) (lf 12013723795) (lf 12013723795)) (lf 7852204085) (lf 8120901705) (lf 3506491)) (node (lf 32437673615371) (lf 11953940565911115726914) (lf 106994141370980030466244642) (lf 3441009)) (node (lf 1417385) (lf 120410416455883) (lf 62129722695729) (lf 133051108442136))) (node (node (node (lf 1171471) (lf 13087719478) (lf 1171471) (lf 1171471)) (lf 1360113478899417126) (lf 1744981) (lf 3522841)) (node (node (lf 17044108140563) (lf 133055537627226) (lf 17044108140563) (lf 17044108140563)) (lf 100617327796375) (lf 121510733373595) (lf 3195211)) (node (lf 981871590655615122) (lf 56630687948871) (lf 1612345848116297766) (lf 3539321)) (node (lf 88859811084653856798556166) (lf 6241755149) (lf 134156727894226) (lf 128653330300956)))) (node (node (node (node (lf 1597587) (lf 10604183582) (lf 1597587) (lf 1597587)) (lf 3825606697) (lf 114912858300615) (lf 1693419988130267192)) (node (node (lf 96217938911367) (lf 12483166266) (lf 96217938911367) (lf 96217938911367)) (lf 63225610018867) (lf 1761367) (lf 3162411)) (node (node (lf 100615985488019) (lf 983152) (lf 100615985488019) (lf 100615985488019)) (lf 1414163272302936090) (lf 761885) (lf 3440987)) (node (lf 87421510402190) (lf 1646665) (lf 128108541542600) (lf 100065222246416))) (node (node (node (lf 13355786375) (lf 1876003) (lf 13355786375) (lf 13355786375)) (lf 90068884478223274941366282) (lf 5436416017) (lf 3227907)) (node (node (lf 1812111379) (lf 917571) (lf 1812111379) (lf 1812111379)) (lf 133602945163411) (lf 118211594469526) (lf 3408183)) (node (lf 10330573028832560988168) (lf 1597507) (lf 6376071249) (lf 3457383)) (node (lf 811043) (lf 15638143177) (lf 129207784521898) (lf 95667712540696))) (node (node (node (lf 1812062219) (lf 113261375242286) (lf 1812062219) (lf 1812062219)) (lf 7315267629) (lf 120410953392339) (lf 3326221)) (node (node (lf 14161436819) (lf 14362124374) (lf 14161436819) (lf 14161436819)) (lf 12148170901) (lf 119311441764505) (lf 3350935)) (node (lf 85232590957988797898440714) (lf 1679561) (lf 8929278099347788546210) (lf 3539313)) (node (lf 1876141) (lf 981897982156300482) (lf 1657386792527921200) (lf 10940022812))) (node (node (node (lf 25839664226311) (lf 12214640694) (lf 25839664226311) (lf 25839664226311)) (lf 96218744414351) (lf 6241853525) (lf 3522845)) (node (node (lf 47830836387863) (lf 15704342629) (lf 47830836387863) (lf 47830836387863)) (lf 100617260679318) (lf 120960977617050) (lf 3440975)) (node (lf 33537050976269) (lf 98530627489893313900199942) (lf 127008828350631) (lf 3391869)) (node (lf 127005338443943) (lf 15906480331) (lf 2007157) (lf 10603487262)))) (node (node (node (node (lf 1543577607) (lf 12215148598) (lf 1543577607) (lf 1543577607)) (lf 15637749927) (lf 114363102478478) (lf 7852630077)) (node (node (lf 783713206245908614) (lf 13826023502) (lf 783713206245908614) (lf 783713206245908614)) (lf 63225610002451) (lf 12617996333166656897094) (lf 3359023)) (node (lf 118208171532423) (lf 12550815914) (lf 121510666272924) (lf 3408225)) (node (lf 10671562897) (lf 5973352521) (lf 59930565173323) (lf 113259361976336))) (node (node (node (lf 11208417415) (lf 15704342563) (lf 11208417415) (lf 11208417415)) (lf 129205167038635) (lf 114912656949392) (lf 3293443)) (node (node (lf 5570224147) (lf 983107) (lf 5570224147) (lf 5570224147)) (lf 8929061900174174208146) (lf 5973401673) (lf 3522871)) (node (lf 17044376608779) (lf 811075) (lf 193520355475544) (lf 3309929)) (node (lf 1859747) (lf 50033081294923) (lf 7315742797) (lf 13087473688))) (node (node (node (lf 5033385995) (lf 15369355310) (lf 5033385995) (lf 5033385995)) (lf 90673421238059478307651596) (lf 133604958691475) (lf 3178773)) (node (node (lf 10182836931263069331474) (lf 14362214486) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1499191) (lf 1794139) (lf 3227973)) (node (lf 102814874558611) (lf 1876173) (lf 893029) (lf 3473779)) (node (lf 30239724216359) (lf 1679437) (lf 1990771) (lf 10469531676))) (node (node (node (lf 25840603750411) (lf 12214730806) (lf 25840603750411) (lf 25840603750411)) (lf 11745411214) (lf 6241820693) (lf 3473695)) (node (node (lf 30238650327047) (lf 16241279077) (lf 30238650327047) (lf 30238650327047)) (lf 66524279136297) (lf 1810525) (lf 3162451)) (node (lf 990878240020267148) (lf 127007486189767) (lf 127558852591782) (lf 3383707)) (node (lf 100617059360903) (lf 15906611405) (lf 7852679253) (lf 102265185058846))))) (node (node (node (node (node (lf 286727) (lf 119857371365406) (lf 286727) (lf 286727)) (lf 8486285992611741450374) (lf 44535523106831) (lf 134706483601589)) (node (node (lf 81605370723237347941498886) (lf 113262180548666) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 62125695688721) (lf 16443416787) (lf 3227941)) (node (node (lf 100615582834835) (lf 15435956326) (lf 100615582834835) (lf 100615582834835)) (lf 11511308765289616048152) (lf 6241869909) (lf 3408215)) (node (lf 1288081172555055126) (lf 127008023109831) (lf 62129454243881) (lf 3539327))) (node (node (node (lf 4764852231) (lf 1597603) (lf 4764852231) (lf 4764852231)) (lf 58827026571307) (lf 5436465225) (lf 208914994659388)) (node (node (lf 44531361882121) (lf 1876035) (lf 44531361882121) (lf 44531361882121)) (lf 100617462112403) (lf 119311441748119) (lf 3522863)) (node (lf 7896026205551489900690) (lf 33539064504349) (lf 778271) (lf 3539297)) (node (lf 1286289) (lf 7047028745) (lf 1630361895557480490) (lf 9664593936))) (node (node (node (lf 13745036271623) (lf 16241680498) (lf 13745036271623) (lf 13745036271623)) (lf 1053944579064422562) (lf 63228026216531) (lf 3482023)) (node (node (lf 12013707411) (lf 15369617486) (lf 12013707411) (lf 12013707411)) (lf 7852171315) (lf 8120901717) (lf 3391803)) (node (lf 50031738724379) (lf 696397) (lf 63229100089443) (lf 3285391)) (node (lf 1384611) (lf 99739700883462732043010058) (lf 130307900154029) (lf 126454038577176))) (node (node (node (lf 9887797112474236461066) (lf 11677925422) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 26941189349391) (lf 8043744303020015894674) (lf 3375385)) (node (node (lf 117108257235091) (lf 126458467762266) (lf 117108257235091) (lf 117108257235091)) (lf 1396146674501828630) (lf 12765570287955624935450) (lf 3211591)) (node (lf 120409073901723) (lf 56630151028807) (lf 2007269) (lf 3424633)) (node (lf 56628003266567) (lf 7315529805) (lf 1666395641519685682) (lf 10469810204)))) (node (node (node (node (lf 1335431) (lf 128653464518686) (lf 1335431) (lf 1335431)) (lf 3288670247) (lf 12322848423588720623630) (lf 66528306077753)) (node (node (lf 96217938927759) (lf 15369453626) (lf 96217938927759) (lf 96217938927759)) (lf 11216124826914660876304) (lf 16443482325) (lf 3211559)) (node (node (lf 100615582834823) (lf 133056611369066) (lf 100615582834823) (lf 100615582834823)) (lf 32439015923739) (lf 6241820701) (lf 3539287)) (node (lf 10671579287) (lf 7896134315035445444742) (lf 66528037642281) (lf 9663963152))) (node (node (node (lf 9597689991) (lf 14362632278) (lf 9597689991) (lf 9597689991)) (lf 58827026554891) (lf 7583965261) (lf 3187075)) (node (node (lf 936828446616682632) (lf 15436636262) (lf 936828446616682632) (lf 936828446616682632)) (lf 133602810945683) (lf 972895731106496662) (lf 3277107)) (node (lf 1253401) (lf 4094124061) (lf 6376054863) (lf 3359079)) (node (lf 319523) (lf 13490512009) (lf 129758144512202) (lf 86871619387416))) (node (node (node (lf 900812294115631238) (lf 102266258800686) (lf 900812294115631238) (lf 900812294115631238)) (lf 3020251149) (lf 102157552558725185994768402) (lf 3178761)) (node (node (lf 14161207443) (lf 133054732320846) (lf 14161207443) (lf 14161207443)) (lf 4094074901) (lf 5973286937) (lf 3522875)) (node (lf 50029859659787) (lf 1646787) (lf 133606435250403) (lf 3457393)) (node (lf 1482921) (lf 129206509478091) (lf 62129722499121) (lf 10201530392))) (node (node (node (lf 17043571204107) (lf 113261912113206) (lf 17043571204107) (lf 17043571204107)) (lf 1360113478899417102) (lf 5973385299) (lf 3162395)) (node (node (lf 30238247673875) (lf 14630715482) (lf 30238247673875) (lf 30238247673875)) (lf 12282380454) (lf 120410684874907) (lf 3244363)) (node (lf 1286173) (lf 47834057990151) (lf 1612345848116068390) (lf 3187075)) (node (lf 88859811120682653817520134) (lf 7315496973) (lf 134156727894194) (lf 10469900316)))) (node (node (node (node (lf 106663500726406) (lf 11677319203) (lf 106663500726406) (lf 106663500726406)) (lf 7046832169) (lf 113813078204559) (lf 1693419988130136120)) (node (node (lf 113810124955783) (lf 133053390143546) (lf 113810124955783) (lf 113810124955783)) (lf 63225878454323) (lf 48934106587207) (lf 3309867)) (node (node (lf 118208171532435) (lf 16241328242) (lf 118208171532435) (lf 118208171532435)) (lf 11584825526706189451290) (lf 121510733455517) (lf 3490139)) (node (lf 10671595673) (lf 5436416071) (lf 1049465172316979368) (lf 102264245534736))) (node (node (node (lf 10134610055) (lf 1335397) (lf 10134610055) (lf 10134610055)) (lf 90068884532266470469812234) (lf 7583965201) (lf 3252619)) (node (node (lf 3422724115) (lf 1597552) (lf 3422724115) (lf 3422724115)) (lf 133603213598867) (lf 1777753) (lf 3424567)) (node (lf 972861642219094152) (lf 581699) (lf 6241853521) (lf 3506535)) (node (lf 1368227) (lf 14564270217) (lf 1941613) (lf 100065759117336))) (node (node (node (lf 2885804043) (lf 117659421818926) (lf 2885804043) (lf 2885804043)) (lf 4094009357) (lf 133605092925651) (lf 3211535)) (node (node (lf 7748434236364146507923) (lf 15369683030) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443154611) (lf 119311441666201) (lf 3547567)) (node (lf 87421711769747) (lf 1745097) (lf 1876069) (lf 3359091)) (node (lf 1876149) (lf 1053955576194228418) (lf 1657386792527724592) (lf 95667980976156))) (node (node (node (lf 25840603766799) (lf 15369420854) (lf 25840603766799) (lf 25840603766799)) (lf 96218677297294) (lf 7852466261) (lf 3359007)) (node (node (lf 47832447000599) (lf 15705350250) (lf 47832447000599) (lf 47832447000599)) (lf 31339772813337) (lf 120960977551514) (lf 3457359)) (node (lf 51129237020685) (lf 98531217785703672605851654) (lf 127558852821190) (lf 3416479)) (node (lf 100616656707719) (lf 13758980237) (lf 8121131123) (lf 10940039198)))) (node (node (node (node (lf 2617319431) (lf 12482723875) (lf 2617319431) (lf 2617319431)) (lf 15637749897) (lf 114363102445710) (lf 7852499005)) (node (node (lf 927828394321764486) (lf 14362001475) (lf 927828394321764486) (lf 927828394321764486)) (lf 92484965266054652776169490) (lf 12617996333166656897046) (lf 3408175)) (node (lf 118209782210711) (lf 12550815898) (lf 121510263619740) (lf 3440993)) (node (lf 1302681) (lf 7047094345) (lf 59930565173291) (lf 117657408552976))) (node (node (node (lf 13355901063) (lf 15704809578) (lf 13355901063) (lf 13355901063)) (lf 129205167055019) (lf 1728595) (lf 3326211)) (node (node (lf 3422773267) (lf 1597560) (lf 3422773267) (lf 3422773267)) (lf 1482805) (lf 8120901719) (lf 3211577)) (node (lf 32437673631771) (lf 1630403) (lf 193520355475536) (lf 3359083)) (node (lf 434221) (lf 58829979623499) (lf 7315742765) (lf 113259898847256))) (node (node (node (lf 5033517067) (lf 126455514972206) (lf 5033517067) (lf 5033517067)) (lf 15906218155) (lf 133605361377491) (lf 3195157)) (node (node (lf 10182981046451145187346) (lf 133055269191766) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 31339772796951) (lf 51133398212635) (lf 3260741)) (node (lf 120407060603027) (lf 1876181) (lf 958565) (lf 3539315)) (node (lf 56628003282983) (lf 5436448843) (lf 64329148424243) (lf 13087506460))) (node (node (node (lf 43432789794827) (lf 133053121708086) (lf 43432789794827) (lf 43432789794827)) (lf 96218677297294) (lf 7852433429) (lf 3490079)) (node (node (lf 47830836371463) (lf 16242221170) (lf 47830836371463) (lf 47830836371463)) (lf 66524279136281) (lf 6241869909) (lf 3277139)) (node (lf 1302559) (lf 113812943986823) (lf 127008761233574) (lf 3408255)) (node (lf 127005875364007) (lf 15906480269) (lf 7852679221) (lf 10603749406))))) (node (node (node (node (node (lf 548871) (lf 10604027934) (lf 548871) (lf 548871)) (lf 8486322021408760414342) (lf 43435743043599) (lf 134706416615636)) (node (node (lf 87420906365063) (lf 117660227125306) (lf 87420906365063) (lf 87420906365063)) (lf 62125695672337) (lf 14295916693) (lf 3260709)) (node (node (lf 118207768879251) (lf 133056342933606) (lf 118207768879251) (lf 118207768879251)) (lf 1531963) (lf 6241869901) (lf 3424599)) (node (lf 1288081172555055118) (lf 118211393151111) (lf 66527500755017) (lf 83572547584016))) (node (node (node (lf 2617434119) (lf 13825064995) (lf 2617434119) (lf 2617434119)) (lf 58827831877675) (lf 7583965263) (lf 208914457788476)) (node (node (lf 10035389090457605750796) (lf 1597541) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 133602945179827) (lf 119311441649815) (lf 3178801)) (node (lf 7896026202252887867526) (lf 4094124085) (lf 6376087639) (lf 3162467)) (node (lf 1253521) (lf 14027399367) (lf 130307900334283) (lf 133050571571216))) (node (node (node (lf 22541129293831) (lf 983075) (lf 22541129293831) (lf 22541129293831)) (lf 1417261) (lf 50033618214931) (lf 3514795)) (node (node (lf 14161191059) (lf 126457662455886) (lf 14161191059) (lf 14161191059)) (lf 4094107701) (lf 5973385241) (lf 3440955)) (node (lf 32437673615379) (lf 827469) (lf 106993846205060452603936802) (lf 3375473)) (node (lf 1417379) (lf 99740291179273090748661770) (lf 130307430383788) (lf 128653061865496))) (node (node (node (lf 9887797121271134789642) (lf 102266795671606) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 26941189316623) (lf 8929188018558074372242) (lf 3424537)) (node (node (lf 954862087519248530) (lf 128657491050586) (lf 954862087519248530) (lf 954862087519248530)) (lf 1396146674501730326) (lf 12765570287405265141786) (lf 3342663)) (node (lf 120409073868947) (lf 43435608825863) (lf 1892455) (lf 3449251)) (node (lf 56628540137479) (lf 5436448781) (lf 1666395090623021106) (lf 15369207836)))) (node (node (node (node (lf 1597575) (lf 10604118046) (lf 1597575) (lf 1597575)) (lf 3825541159) (lf 12322848423588720590862) (lf 66527500640313)) (node (node (lf 113810124972175) (lf 126456320278586) (lf 113810124972175) (lf 113810124972175)) (lf 1466419) (lf 16443416725) (lf 3309863)) (node (node (lf 118207768879239) (lf 15704457322) (lf 118207768879239) (lf 118207768879239)) (lf 1414163272303001642) (lf 761933) (lf 3359067)) (node (lf 10671579279) (lf 8486430125394151096454) (lf 108807456308923179341512744) (lf 10939924496))) (node (node (node (lf 10134560903) (lf 14630469667) (lf 10134560903) (lf 10134560903)) (lf 58827831861259) (lf 5436448785) (lf 3195139)) (node (node (lf 1204243) (lf 15704342595) (lf 1204243) (lf 1204243)) (lf 102816619585683) (lf 118761685926038) (lf 3309875)) (node (lf 48929945346057) (lf 4094074909) (lf 6376054815) (lf 3408231)) (node (lf 352291) (lf 14564335817) (lf 129758144512170) (lf 10200834072))) (node (node (node (lf 900812294652502150) (lf 11677491246) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315234859) (lf 102158438002440724053245970) (lf 3178765)) (node (node (lf 12013756563) (lf 13825409102) (lf 12013756563) (lf 12013756563)) (lf 7852236853) (lf 8120901657) (lf 3277117)) (node (lf 50031738740763) (lf 1679555) (lf 8634112179769926238370) (lf 3482023)) (node (lf 1876137) (lf 129207314784459) (lf 62129454063665) (lf 86871887822876))) (node (node (node (lf 25839664226315) (lf 117659958689846) (lf 25839664226315) (lf 25839664226315)) (lf 1360113478899384334) (lf 6241820755) (lf 3244315)) (node (node (lf 17044108140551) (lf 15435874405) (lf 17044108140551) (lf 17044108140551)) (lf 12282380438) (lf 120960977617098) (lf 3342667)) (node (lf 15944730714125) (lf 56630151012359) (lf 1612345298024710182) (lf 3219847)) (node (lf 100617059377319) (lf 14027432139) (lf 134156727763122) (lf 133051376877596)))) (node (node (node (node (lf 1105927) (lf 11678277678) (lf 1105927) (lf 1105927)) (lf 7046897705) (lf 114363102478534) (lf 1693419987324829752)) (node (node (lf 113811198697607) (lf 12483231802) (lf 113811198697607) (lf 113811198697607)) (lf 32439284424723) (lf 48934106587159) (lf 3326251)) (node (lf 118209782145171) (lf 1414162721943142426) (lf 121510733389981) (lf 3318163)) (node (lf 10671595665) (lf 5973286983) (lf 128108407095464) (lf 9664225296))) (node (node (node (lf 11208351879) (lf 15435874339) (lf 11208351879) (lf 11208351879)) (lf 102816082665643) (lf 114912858316945) (lf 3260675)) (node (node (lf 1812127763) (lf 16241279043) (lf 1812127763) (lf 1812127763)) (lf 6863008549520194945170) (lf 5973401685) (lf 3473719)) (node (lf 1269787) (lf 614467) (lf 1585318752055656528) (lf 3539303)) (node (lf 1400995) (lf 15638012041) (lf 7584194667) (lf 102264782405656))) (node (node (node (lf 5033287691) (lf 119858445107246) (lf 5033287691) (lf 5033287691)) (lf 7315365933) (lf 133605361361107) (lf 3244303)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 16443154581) (lf 119311374647496) (lf 3178821)) (node (lf 102815008792731) (lf 1876169) (lf 827491) (lf 3391859)) (node (lf 1026919682631073954) (lf 1053962173263995074) (lf 1657386792259289136) (lf 100066027552796))) (node (node (node (lf 43432789811215) (lf 126456051843126) (lf 43432789811215) (lf 43432789811215)) (lf 11745444006) (lf 5973385237) (lf 3408159)) (node (node (lf 30238650327059) (lf 917605) (lf 30238650327059) (lf 30238650327059)) (lf 66524279136309) (lf 990912328639266970) (lf 3490127)) (node (lf 10478164998020038606868) (lf 98531217821732469624815622) (lf 127558852821158) (lf 3506557)) (node (lf 127005875314855) (lf 14832771277) (lf 66528306159701) (lf 95668115193886)))) (node (node (node (node (lf 4764803079) (lf 12483584058) (lf 4764803079) (lf 4764803079)) (lf 127554691580040) (lf 113813011087502) (lf 7315628093)) (node (node (lf 927837190414786694) (lf 14362894422) (lf 927837190414786694) (lf 927837190414786694)) (lf 92487031301390908245950482) (lf 12617996333166656798742) (lf 3440943)) (node (lf 118209782145159) (lf 12550750362) (lf 778331) (lf 3473761)) (node (lf 1302673) (lf 5436416009) (lf 1630362445917470794) (lf 119856431841296))) (node (node (node (lf 13356032135) (lf 917539) (lf 13356032135) (lf 13356032135)) (lf 837765199746654370) (lf 50033618231379) (lf 3350935)) (node (node (lf 5570256915) (lf 117661569302606) (lf 5570256915) (lf 5570256915)) (lf 3825639475) (lf 5973401625) (lf 3309881)) (node (lf 50029859676187) (lf 1663171) (lf 193520355442768) (lf 3391851)) (node (lf 827437) (lf 58829979639883) (lf 7584194637) (lf 117657945423896))) (node (node (node (lf 15944059559947) (lf 128654538260526) (lf 15944059559947) (lf 15944059559947)) (lf 15906218125) (lf 120410953375891) (lf 3227925)) (node (node (lf 10182981059645284720658) (lf 14362280022) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 31339772698647) (lf 50033349713947) (lf 3293509)) (node (lf 120409073885339) (lf 1026937276964864194) (lf 1876195) (lf 3309941)) (node (lf 56628540153895) (lf 6241755211) (lf 63228563054643) (lf 113260167282716))) (node (node (node (lf 25840603750407) (lf 12214796342) (lf 25840603750407) (lf 25840603750407)) (lf 26941189365777) (lf 102762974726248130400632852) (lf 3522847)) (node (node (lf 47832447049751) (lf 983141) (lf 47832447049751) (lf 47832447049751)) (lf 66524279119897) (lf 6241869901) (lf 3342675)) (node (lf 17044242358287) (lf 127008023060679) (lf 1908841) (lf 3441023)) (node (lf 127005338427527) (lf 1695823) (lf 8121131093) (lf 13087522846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x102248bc45d0955 0x246e21389198a46 0x247619a833b0ad1 0x247e0d681b30ad5) (w 0x106a490c3af06bd 0x9b2491c41f074e 0x1dec396492580ea 0x24a63bd8674924f)) (q (w 0x1f12495c7670d3d 0x133c3e4492d899e 0x32418e492f9226 0x24ce21b841a9263) (w 0x24b448449358122 0x24de3b38764925b 0x1d2e3b287670e95 0x15d249cc3af09b1))) (q (q (w 0x13541af493b8a9a 0x1a6e3bd869a927b 0x24fe3b287670e39 0x149429f49418a7e) (w 0x25162c086109287 0x251e472814f111d 0x6244a4c9290e31 0x18a24a6c9431297)) (q (w 0x19f4323894f8f06 0x18a24a9c18912a3 0x1d8c4aac64b0ef2 0x25663bd876292af) (w 0x250a4adc77b0e31 0x1dec3bc49439292 0x14fc4aec6290e32 0x2586493876292bf)))) (q (q (q (w 0x258e2c089450ad2 0x1c644b2c77b0d85 0x241421a87a092cf 0x203c21a878a92d3) (w 0x1b7c38b868892d7 0x18524b6c34b0386 0x1914399496f92ae 0x6124b9c56f12e3)) (q (w 0xacc00a49439286 0x25de4ab894492eb 0x13ba4bcc9590d61 0x86c2cb497b87a2) (w 0x25fe22e84ee92fb 0x24824c0c0350839 0x261620e898387de 0x1de44c3c77b0e8d))) (q (q (w 0x10dc21c835e9313 0x41415982ee9317 0x19fe324867e931b 0x9aa4c7c23d04f9) (w 0xac4177499183c6 0x265634d87469327 0x265e47485030fd9 0x2666350874f0cf5)) (q (w 0x18a24cdc361083d 0xd8420e499d8a42 0x192c3bc899c933f 0x267625e86150ec6) (w 0x14fa4d0c0e905dd 0x43c25849a3886a 0x147c29088d0934b 0x26a60a78186934f))))) (q (q (q (q (w 0x20124c2c985083d 0x9b24d5c51f0a4a 0x183c2eb49ad8456 0x26c60ff857a935f) (w 0x26ce0dc82b50029 0x26d6468838511c9 0x1a04355c76d0d55 0x64a4dbc1c3053e)) (q (w 0x122c2f549b9823a 0x16524ddc455095e 0x188a2b8c3ab0ae2 0x174a2cac601064e) (w 0x12c24dec2830b1a 0x1cb24dfc3a7075e 0x27062e88987930e 0x70a4e1c0f10311))) (q (q (w 0x19443438067068e 0x197c33086350c72 0x14001800101b6 0x1914350826e868f) (w 0x271629281890cf6 0x196c033834501b9 0xd1600180010c9e 0x188a327c1fd0aed)) (q (w 0x5bc1a382d1059a 0x14e24e3c045008e 0x197c06e847708f6 0xfb403386510c6a) (w 0x192c38c8771138e 0x6c00181890cea 0x5bc29280a50032 0x19e000824d008a)))) (q (q (q (w 0x189c1678255068d 0xb44312424d8c42 0x93412c8347059a 0x9541668346849b) (w 0xd140de80da84ab 0xd2a166c0030cb6 0xb0c36e8347037e 0x374330830f0c72)) (q (w 0x1c001847b07d6 0x29429e434584aa 0xd1433a864b0e32 0x62433b86410d8a) (w 0x54c00c801b0a4a 0x18b433680010006 0x11c0b78067059a 0x1b72033c0450092))) (q (q (w 0xd2c166c6610e8a 0x1dd438d40dd81ba 0x11de29e83458ee6 0x5bc0528501049a) (w 0x19c2958045008e 0x227c416801480cf 0x212c04c886c8c6b 0x21ac40d80148ca3)) (q (w 0x19b639187208cbf 0x68c4e3c1990f59 0x1bd24e4c067008a 0x6743d549cb8e9e) (w 0x1144e489cd8f9e 0x1bda033c06702de 0x1a8e351816f8e46 0x190c35a46f7881e)))))) (q (q (q (q (q (w 0x273e4a4853c9393 0x3720c1c5250306 0x1c001847b07d6 0xfae293880481bb) (w 0x1c3a4e8c15d0029 0x274e38c870f8ef6 0x6fe0df81c1068d 0x1b120e0c6470d95)) (q (w 0x275633b83478eea 0x520e0c1c10e29 0x1dc2418c8a31062 0x207c00a49d78e1e) (w 0x6c0c1481f9106 0x37403380a50032 0x1240b68047037e 0x1140d189c7008a))) (q (q (w 0xd2c16680de938f 0x1c001847d05a2 0xe1420b40078aba 0x27663bf8628859b) (w 0x4d249ec4d31279 0x6fc06e49db8222 0x191435040dd82ea 0x5ce0b9825482eb)) (q (w 0x1dc20dfc5210c69 0x148442a42558d36 0x200429788be93bb 0x14c4296880293bf) (w 0x58c00a49df93be 0xcfc1a084ee93c3 0x27960c187ce93c7 0x1ac24f3c51f11c5)))) (q (q (q (w 0x25e417349e98ef6 0xb9c32386b893d7 0x18c00349ed8cfa 0x1c1e3b3870693df) (w 0x27ce24f89f18cf2 0x1d8c4fac77b0e05 0xd2403081c293ef 0x197434180df01b6)) (q (w 0xb2418186bd0c62 0x19e206dc0050006 0xfb400349f99392 0x1e021f6c6250c4e) (w 0x18a435089fb8e9e 0x1a924fec26f0d43 0x7f417946a58c92 0x28060c1880293ff))) (q (q (w 0x14f2501c1830ff1 0x1ac4502c64b0e32 0x21bc25e887e940f 0x127c50287029413) (w 0x1dd43b94a0b9402 0x191e323867c941b 0x1892507c1831025 0x26413c49ef93de)) (q (w 0xa8431c86ac9423 0x27bc12646398d0e 0x75a126c17301ba 0xd2a416c8d5105a) (w 0x18fc34549ef8dae 0x1bc4207463f8386 0x190c38e85408d17 0x283c30a8a138eca))))) (q (q (q (q (w 0x283a4edc9db096a 0x282c00c801b097a 0x10c4ed8a010a42 0x35c00f80190036) (w 0x1dc41264007800e 0x1a33ac6750c96 0x279403182db01b6 0x12402380dd138e)) (q (w 0x640528067008a 0x15942f640078036 0x67400340638abe 0x37c1a481c2800f) (w 0x60206dc65d0d06 0x19c00c801b0cea 0x37e0228049008e 0x6063ff87f50029))) (q (q (w 0x36a06fc01701be 0x1892002c0050006 0x37a06dc6410ee6 0x10c06b8135020e) (w 0x1af425e83048087 0xb9c16480050c62 0x28042908a071416 0x7400f80190036)) (q (w 0x19043b9824c800b 0x37425a85410e36 0x2940228049008e 0x37e4ae853c81af) (w 0x280c00280d70085 0x3744f28061000e 0x29403389c7008e 0x114024801b0032)))) (q (q (q (w 0x1e28f8830800b 0x10e137869b0e31 0x64a002c19d0009 0x1484443406182ca) (w 0x6d40dc82f281af 0x5940b088308593 0xcf41a084b28693 0x1c64325868a8c63)) (q (w 0x64a33ac53d0cbb 0x33c00a468b8132 0x192c3b883ec938f 0x37403383110d86) (w 0x11402381730092 0x1edc157801482e7 0x1eec3d8801702e6 0xbbc1478005008a))) (q (q (w 0x3740c187ad023a 0x2940338049008e 0x14022801b0032 0x5ce1a386b280cf) (w 0x15020c1c3450a81 0x1c6c3a482e7135e 0x1dcc32586410d62 0x1f343e4824d0ee2)) (q (w 0x11c06e80a3003a 0x1ed400d80a50092 0x19e002804500ce 0x1efa051c54d0b5d) (w 0x12f43e6424d8a42 0x1c643258703093e 0x7c00d824d0a7a 0x12402380dd014a))))))) (q (q (q (q (q (q (w 0x1402280670f7e 0x6e3bd86f0800b 0x1dd4388401f8e32 0x1072023c705008b) (w 0x272c33d404986f2 0x29649586b480cf 0x62206ec33d0721 0x1d9c379424d93e6)) (q (w 0xfae1f58802868b 0xfac297852b11a1 0xcf41a1857c87d7 0x19062c0856c87db) (w 0x52361c9870bad 0x52379c81710a2 0x52164c6310592 0x200a382c89b1052))) (q (q (w 0x202a3a4c5210a4a 0x151440648298a4a 0x261e29288111257 0x20224d7c2d301cd) (w 0x14943fa49db8a4a 0x157c2b285ea8feb 0x8160da820493cb 0x223c405813d0fd1)) (q (w 0x1e0e391878293e7 0xabc177467d8cfa 0x1d32501c1051403 0x12f44324a078c8a) (w 0xfe42e34a0b90aa 0xd6421d4a0f8ac6 0x17d430a4a1586aa 0x1cf63bd873c942f)))) (q (q (q (w 0x1d2c30b4a198ec6 0xe2420e4a1b8ba2 0xcb41158312943b 0xee421e84f8943f) (w 0x1d663b387589443 0x12b23aac77b0ea9 0x52256c33d0682 0x78c4724a23812a)) (q (w 0x1cf43b84a2590e2 0x1d543a34a278b3e 0x1d5c3ba86b29453 0x28ae1fb851c8d67) (w 0x1072516c9650ec5 0x160450d4a2f8842 0x1db43154a318b6e 0x70c00486811467))) (q (q (w 0x28de112822d146b 0x18522fbc5f70c29 0x17d44094a39899e 0x1d5e3ba87569477) (w 0x9c251ec97905c5 0x6743de4a3f8456 0x18b431580089483 0x18b626785408c57)) (q (w 0xa3c32586b105c9 0xf420e4a438ec6 0x291e2fa85e4948b 0x292617389790c2d) (w 0x292e44b822b10c9 0x21b2526c5231199 0x148c4674a4f8a46 0x294e0b284f294a3))))) (q (q (q (q (w 0x295628f85231181 0x8fa52bc2fd0f59 0x27460af89d1012e 0x9c252cc299062d) (w 0x19243664a5b83c6 0x1b362fa86248c93 0x2976289832d0c49 0x28e252fc3d10b59)) (q (w 0x133c5098a3985fa 0x298607481929427 0x1542531c1e30add 0x1dc22a8c1bb0abe) (w 0x144c3104a6592ca 0x29a632286b694cf 0x107a535c5b50c45 0x1acc2f24a6d87a2))) (q (q (w 0x148445f46b385c6 0x148c4d383d114df 0x150449f861694e3 0x10d414285d694e7) (w 0x29de2c0861694eb 0x29e629185251001 0x9f253dc9ab07a2 0x8f413c4a7d8442)) (q (w 0x2a0629287ac94ff 0x1fe2541c06b04d9 0xa642f34a858a4a 0x2a264f084f8950f) (w 0x29ba545c5231135 0x117c27c4a6f8a46 0x14943ff4a8d82ce 0x1a023fac7f5002a)))) (q (q (q (w 0x2a3e0e186fb0eda 0x13ca548c5250fed 0x14944064a9382ce 0x1d063a78740952b) (w 0x29642d28a978d92 0xb8c53487329533 0x1dd439f4a698ade 0x2a6e29187048e7f)) (q (w 0x2a5e1898a970b41 0x9b254ec649061d 0xa1453a8995932a 0x206c5118a4e953f) (w 0x148c442481b90d6 0x2a860b283229447 0x2a8e52a8095000d 0x584552c51f1111))) (q (q (w 0x147c4724aa782c6 0x2aae28f88e69553 0x2ab619f834109f1 0x2902557c523118d) (w 0x290652882fd0a46 0x1b5c37dc76d0df5 0x10d42c08a729563 0x1ba63b686e894e7)) (q (w 0x2ace1a583c50dae 0x278647688bd13c1 0x2ad604a80990de5 0x189a55bc3d109f1) (w 0x27d43a34ab98b6e 0x2af622e84f89577 0x1cc255fc5b70ba9 0xe1420f4ac18ece)))))) (q (q (q (q (q (w 0xec01f84b29587 0x2b1e244835e958b 0x2b261fb89bf095e 0x1bc2565c0990835) (w 0xfc4279495992b2 0x2b3e0b18192959b 0x9ac2b5859d0ba5 0x2a662a28a988b3b)) (q (w 0x13ca568c3870965 0xea4569c35f0912 0x9aa56ac4b3095e 0x2b5e17380a5814a) (w 0x16720b9c17305c9 0x19143a3869f0e66 0x1ad435b864b0c86 0xbf42c082e70d62))) (q (q (w 0x190e142859d83c6 0x168a322ca270c4d 0x80c2bb464b8e82 0x9b412a86268d6b) (w 0x107a12ac22b0b6e 0x1ec400a4a278132 0xa640b947b18f76 0x28cc36b417394b2)) (q (w 0x28d2519c34b0012 0x15aa56cc291052e 0x1b0e2c081e30d86 0x2a5a0e2c1c50029) (w 0xac41794a978456 0x18042ff896c95b7 0x28b65168a7695bb 0x2b7e429852d10a9)))) (q (q (q (w 0x2b8646881450fc1 0x2960f180a505d1 0x2b8e42a852710ad 0x23222a7c55f0a9d) (w 0x148c4294ae58a46 0x14641ac851a95cf 0x146e39187508a33 0x2692574c45d095d)) (q (w 0x12342f54aeb927a 0x2bbe22b84f315db 0x1e4a578c3d1082d 0x70a579c84b00ea) (w 0x252429d46398c72 0x2b3427c4af5830a 0x14bc0798184959b 0x2be615885f095ef))) (q (q (w 0x25ba57dc7750ced 0x257429d4afd8bea 0x2c06022877c95ff 0x1404581c62909c2) (w 0xf045194b058a3e 0xe9c2bd43bb8776 0xf542774b078762 0xb944fc81889613)) (q (w 0x169418685e69617 0x2c3e2db859e961b 0x13e01983ad009d 0x1c42588c14f0309) (w 0x13945888afb95f6 0x10fc5194b13829e 0x4fc272443f888e 0x252429f4b15877e))))) (q (q (q (q (w 0x2c5e03b8429030e 0x185a58cc13d0309 0x25062c084cf1282 0x139258dc3850965) (w 0x274c29d4b1d8a02 0x19f40c34b1f89c6 0x1b4c377467d8c52 0x2c8600483c70c7a)) (q (w 0x17b228dc51b0e41 0x10c42e84b238562 0x7c2044b258b06 0x140c3ea4b278a7e) (w 0x2cae4a881849653 0x17424fcc9f905c9 0x109429f4b2d884e 0x2cc627d8afe965f))) (q (q (w 0x2cce394854b0ad1 0x1c2a59ac14f1655 0x127c3c1c6290f06 0x1dd438d853a966f) (w 0x14043108b398ee6 0x2cf63be86289677 0x213259fc51315fd 0x2cea5a0c7f7166a)) (q (w 0x7d41784b438be6 0x2d1e2808afe968b 0x2d2629d851b0ba1 0x18a43b987750ef9) (w 0x14045a5c6210ee7 0x1b841a54b4d8be6 0x15d401f85768dc3 0x171c0e58597169f)))) (q (q (q (w 0x21825a8c3590a9a 0x2d4e57c854312c6 0x2d063fb852b1681 0x1ecc267885d16a6) (w 0xd840748111023a 0x17cc24584ab095e 0x27ec3994b5390ca 0x1cce2c085690c52)) (q (w 0x25d42f749fb90c2 0x2d4e428881716a6 0x2d362da851f1699 0x16042b489610c2d) (w 0x1ac24b0c85d10c2 0x3c4172853b12b6 0x12cc1b089608d63 0x524b0c2fd12b7))) (q (q (w 0x1ecc4b08b558196 0x214440b84b509a6 0x17ac2a185ef1096 0x1e043144961969a) (w 0x21725abc74f0f03 0xd8428f89fb93f6 0x17ac2a189610956 0x215c5a98865169a)) (q (w 0x27064e0856892c3 0x107c1ac80ab0875 0x25844288391082e 0x16042138a1a8157) (w 0x16d442582fd10c2 0x4745a049618f66 0x17bc43289610562 0x3a425a848b09a6)))))))) (q (q (q (q (q (q (q (w 0x258642e84b30956 0x37a502ca050ef1 0x109c4e04a1b8a02 0x1c8c3854b418b02) (w 0x2cde07f8b368e17 0xdac5a6cb4110c1 0x150c5a64b538b6a 0xdac5a185eb169b)) (q (w 0x215450585b50a52 0x21441c7896110ca 0x217442b80ab10a6 0xc5c32487848157) (w 0x21444e349618c52 0x13bc24685ef102e 0x12ba055c0ab09f2 0x16d45a14b5596aa))) (q (q (w 0x215c2d385eb16b3 0x13ca5adcae31416 0x12345aa8b5b138e 0x205c2f585f10916) (w 0x2ae05585a710a2 0x16044a2874b0ba1 0x1aea3a5c85d10c2 0xb943c286bb8daa)) (q (w 0x2d3443249c78c52 0xd8424588530bd6 0x47c25984af15a2 0xf42574b4d8b6a) (w 0x46c4ad4b5b8956 0x212c17e86b10fee 0x134c3d9885d169a 0x17ac2a1850110ca)))) (q (q (q (w 0x2d6c24585ef051e 0x1ac65ad84b50a3e 0x256e20d8039082d 0x10845a6c95d0a6d) (w 0x21925afc95b16bb 0x150c5af885316a6 0x2b8c2808b590bd6 0x2ac42b86b110aa)) (q (w 0x1ac45054b5390ba 0x1ac642b8b530156 0x2b441c38035083d 0x107c1b089c096a7) (w 0x256c210843b0116 0x282c5a14b598b02 0x17ac2458b5b15c6 0x16d442b86b10b4e))) (q (q (w 0xdac5a046b18156 0x16d44308b5910a6 0x2d0e196831095c7 0x150c42e8ae310c9) (w 0x12345ad85eb10aa 0x2ac1ac84ef0912 0x109c3a54ae38d62 0x17cc4328a0b10c2)) (q (w 0x214c2458b5b0b6a 0x2b8c2d383d10bd6 0x8fa055c0ab0d62 0x25d410145a78632) (w 0x15340e585970aee 0x1d2e35d82e88d63 0xd6442886b10b8d 0x17c440b885b16a2))))) (q (q (q (q (w 0x12aa055c0ab0a9a 0x14f2358cb5b071e 0xb543044975884e 0x216c571c5eb0be2) (w 0xd84399886496a3 0x1cce42e8861082e 0xd845acc4b50955 0x21942c08b411692)) (q (w 0x21843998853084e 0x256c1c8473390ba 0x2d044324391882e 0x21541c8885306d6) (w 0x217443088510e66 0x205c4ad80148e67 0x147c3994b5f90a2 0x2cf2399c5430a02))) (q (q (w 0x1ccc5a84b618eea 0xd7c1fc83f30b6a 0x1cce42d88510156 0xbb4177803b0409) (w 0x1ccc277885696a3 0x2ac1af83fb07e6 0x2b8a399c85b10a2 0x2ac3998b638a9a)) (q (w 0x11dc31040ab90b6 0x11dc31347338be6 0xe442308b5e88ef 0x2d9605583f910a2) (w 0x1d343a7871f0a79 0x214c2138b678ba2 0x160428f85b516ca 0x2184280885d10ca)))) (q (q (q (w 0x174455d849a96cb 0x14fa55dc42706d6 0x17443a6874f0e3e 0xe445b5c42116d3) (w 0x21545058abb10a6 0x16045b2835f08aa 0x214442d886110ca 0x2174055843d0b6a)) (q (w 0x10f45824b658a3e 0x2d965b280ab0772 0x214a5b6c0ff0309 0x282c2c08abb0722) (w 0xfcc1fc886110ca 0x115c42a835f0a42 0x216c5b2885708ba 0x2ac21e85b510a2))) (q (q (w 0x26243144abb90ba 0x1c9c3b686d69313 0x16045b346d78696 0x2d9e2c0856896cb) (w 0x2dbe38e87070939 0x13d259dc51f1675 0xfec2e285b30b4e 0x153422b835f07e6)) (q (w 0x1b6e36d834a8b4f 0x14ea59dc5f31675 0x2dce3bd8b718e32 0x214c5bac4271699) (w 0x17b40698465059a 0x147c26d88511676 0x80a59dc5010a9a 0x15d42bb82a70716)))))) (q (q (q (q (q (w 0xada5bbc59703ae 0xe2c0fb8b799366 0x7342a685750aee 0xe2c1788b7896f7) (w 0x2dec10d857d0952 0x1ccc2f68b77039a 0x11841668853084e 0x17142808b3b1416)) (q (w 0x205c1af83f307f2 0x2ac2da885110b6 0x147c4308abb0a9a 0x15dc01f80148e67) (w 0x2cee0e585970aea 0x15dc15383890405 0x2dde2cb81d70aea 0x15d42bb803f0719))) (q (q (w 0x15f25bdc57f16f3 0x540fc8b7d8712 0x126a0fcc54d16ee 0x1d341b0874f0e12) (w 0x165c10d85d10afa 0x214c2138b790afe 0x282c2f68b3b03f2 0x116c22a848510aa)) (q (w 0x214442d88170e66 0x1534055843d0b6a 0x7e628f88611576 0x1c262ba897d0af9) (w 0x54308895b16f5 0x11742d385ed0be6 0xd7c1f983f908c6 0x1dec3b1854d08ae)))) (q (q (q (w 0x282c290849b0e06 0x7e442b845d10aa 0x2ac21e8851102e 0x1534384836110ca) (w 0x1b12055c85b1576 0x169e18981f996c2 0xc5a362c51f168d 0x1c5c5994317829e)) (q (w 0x2421f863b0b06 0x127c1e084470042 0x1c0c48d840f0936 0x1c8c3bd87350de2) (w 0x148429b87210e32 0x13921e0c42706d6 0x10dc04d4703829e 0xd842558985082e))) (q (q (w 0x1dfc3b387310ad2 0x2d4c428885b0c52 0x12cc08584d88e67 0x1cc42b483610956) (w 0x1ccc314877f0ece 0xd7c1e685ad0a86 0x1cce055885b10a2 0x12ac259811109b1)) (q (w 0x160428f87328e9b 0x744304473390ca 0x59c067823f0bde 0x1ccc42b8acd002a) (w 0x205c1e68b530b62 0x216c428835f0156 0x1b7e36f834a8e67 0x1a242b4871706ca))))) (q (q (q (q (w 0x84c2f581c30a86 0x175c2f985ff0c02 0x1cd43a889450c2e 0x170439087230ed2) (w 0x109c2c08b490a6e 0x1d461e784ee8e43 0x1c8427d850110ae 0x214c57386b1096a)) (q (w 0x216440a884f0e66 0x21441af83db10ba 0x1cce432886110b6 0xe423bfc52b0c51) (w 0x1c8442983cd16ba 0x20544278a0b0a02 0x21941ed885110b2 0xd7c42a852710ba))) (q (q (w 0x1ccc42d886110a2 0x2b7c505872092fb 0x13ec1fb839110a6 0x25f442b83cf09de) (w 0x216440a884f0e66 0x21441af83db10ba 0x1cce432886110b6 0x14da4bec93f0c21)) (q (w 0x41c3d94abb8c32 0x2b7e25a84cf095e 0x1dc206801f0a79 0x2ac41a54b338852) (w 0x197632e853e9563 0x13ba38ac7230e29 0x25844264b3b8912 0x13e411081370632)))) (q (q (q (w 0x1bd25aec28f0b62 0x3fc17246f596ae 0x2d565ad8b5496af 0xf025b0c97710c1) (w 0x21721e0c5010b7e 0x25644a24b6196c2 0x16fc5a449599236 0x1fdc0a6843e96ef)) (q (w 0xee40478b05163a 0x10b41c8841d0f22 0x1c4429b8421086a 0x1df43bd87750e32) (w 0xd841b483710ef2 0x213c43089fb0c52 0x21744288859102a 0x2d021b8c50110aa))) (q (q (w 0x20544278a0b0782 0x21541b5886510b2 0x7e60fc83108783 0x21742ed83c110c1) (w 0x1c46047843a8783 0xdc2396cb730e59 0x16641e088531416 0xdc643285eb0a86)) (q (w 0x14ea1e0c3d30b59 0x21823bac5010e3a 0x1dd43b38765128a 0x21941b885f31416) (w 0x2d9c430437190ba 0xd844fd476590ba 0x17ac2a188650956 0x1c842138b768eeb))))))) (q (q (q (q (q (q (w 0x12d45a347218b02 0x27ea3bac3710eea 0x12ac2f883610a86 0x205c3ba848b16aa) (w 0xdc4432873310a2 0x2d0430c896286e3 0x2d72390c36b0e42 0x1c84429877587a2)) (q (w 0x2ac42c8815109e 0x17ac2a185ef10ba 0xdc442b88551416 0x2182390c86110ca) (w 0x214c1b58a0b12b2 0x1234277897b0772 0x219439987210be6 0x21541b8885710ba))) (q (q (w 0x246c1a287308e43 0x1ac21a2c8610eca 0x250c3fb473192f6 0xd8425980e90236) (w 0x4dc0678345002a 0x122427784f30772 0x214c3588427096a 0x215c3908865102e)) (q (w 0x17bc428873306e2 0x1dd443085eb0a86 0x17bc1b888570156 0x122c2468730868b) (w 0xdc442b8721068a 0x2a221a2c73310a2 0x147c42b83d116a6 0x277442888171522)))) (q (q (q (w 0x1dfa1a2c34515ce 0x138a1b8c501140a 0x1022358c6291602 0xdac48d472186d6) (w 0x72c2cb86b48e63 0x26cc00a823f0566 0x15fc30846b58712 0x21944288b791416)) (q (w 0x1dec3b18b550e67 0x205c429891b0de2 0xd8443083b910a2 0x1c2435a885b0e12) (w 0x1ad6428885b102e 0x1ad23b2c3850955 0x17c42f980a30916 0x2ac2a685ad0bd6))) (q (q (w 0x5ec59446b5868a 0x2b7c06780c50a6e 0x1d8c399838b002a 0x246c378877b0e32) (w 0x205c432870906c2 0x2184213885110b6 0x17c42f585f310a6 0x1cce53286248de3)) (q (w 0xfd442b8ae70de1 0xd7c1e783f1079a 0xee4428885b0d6a 0x2ac1a2854d0b5a) (w 0xd1603b81868157 0x26ba2a8c3430aa1 0x6ec2a746b5818a 0xaee0dc82ba8a9f))))) (q (q (q (q (w 0x822101c1b50405 0x15943034209836a 0x11961a084648c0f 0xe322a9c1bb0aa5) (w 0x6e415c438d867a 0x11a61a084688573 0x90a11fc1b7047d 0x6dc1204243836e)) (q (w 0xf4e19f83d28483 0x81a233c34108cd 0x15842b84207836a 0xe3e19e838e8ae3) (w 0x182215bc1b9056d 0x6dc12246098aca 0xf5e19f83d6848b 0xf621eac33f07a9))) (q (q (w 0xcfc4c143d9867e 0x164e2b085928de3 0x171a2cbc5610b2d 0x2a8c4d545c78ac6) (w 0x8ce0d782328eeb 0xdda2c7c5590b1d 0xcdc1e44377866a 0xf1e19b83c68793)) (q (w 0x8d21e2c3370789 0x15642c84235835e 0x180e2ae86028b23 0xa7a150c1b10541) (w 0x6c414e429f8362 0x7a60d681e8853b 0x11422e1c55b0b85 0xce422644518672)))) (q (q (q (w 0x113e19c844e889b 0x7b2118c1af0461 0x6b40f541ed835a 0xdd619a837483d7) (w 0x15221b9c33506e5 0x6cc2a345498366 0x152e0d9854a8a8f 0x2a123bcc5251385)) (q (w 0x14ac588477b9036 0x1dfe0868b448efb 0x278240bc51f1639 0x290453c481b9092) (w 0x25660d889b69287 0x2b224c1c1b713a1 0xcdc59049af8c62 0x270e0d78a36936f))) (q (q (w 0x2c9a1ddc3370775 0x14c458b49d18a46 0x10fe19c843e93c3 0xdc2502c51f163d) (w 0x18ec00443718a4a 0x18f631e80088c77 0x22317c62f0011 0x18dc00446338c66)) (q (w 0x18de34081c28013 0x70a340c6830385 0x1a1c0e146838d0a 0x70e34481c28d0b) (w 0xd2a12dc69904b5 0x1b741a546878db2 0x11fe380847e8697 0x199a314c7850c51)))))) (q (q (q (q (q (w 0x1d9c23f46678ece 0x96e3a7825a88ff 0x19c2334c7230cd1 0x1b5432c46718e46) (w 0x19ae36a866a8cb3 0x1c9a339c6d50ce5 0x1db437146898eda 0x1a4e3b686928d33)) (q (w 0x18ba36ac76f0dd5 0x1dbc340462f8ede 0x1a1e3b786868d03 0x1a0a319c7610c65) (w 0x1d8436d46838ec2 0x263a280088db3 0xd2a342c7450d09 0x1c5c31d434b8e8a))) (q (q (w 0x1b6e38b86de8c77 0x1a42329c6d30ca5 0x1b4c34b46918da6 0x1b0636986c08d2f) (w 0x5231ec6d30c79 0x72400a41b5836a 0x6ee0dd80148393 0x520d5c1ab0029)) (q (w 0x6e400a41b7836e 0x71e0e380148373 0x52369c8230029 0x20e400a46dd906a) (w 0x1b8e42280148dbf 0x52375c8410029 0x212400a47018fa6 0x1c8e41e80148e2f)))) (q (q (q (w 0x75a00ac78f0029 0x440eb400d801a 0x75e41281d68023 0x151a2a4c33b0a91) (w 0xcec2a545478676 0x15262ab85488a97 0x152a2a3c5570a8d 0xd0c2a7454b8aae)) (q (w 0x154e2af85528e4f 0x6ea2b8c21b0ae1 0x20840d541bb8686 0x1b4e19986d28357) (w 0x75a36ec8a70db9 0x22b436f41d79152 0x1b8e45c86e28dbf 0x1c02375c8b50dd5))) (q (q (w 0x22f438b47018fba 0x1c8e45887228e2f 0x2db200ac7990029 0x14ac58947458a5e) (w 0x1d862978b368e9f 0x10423b3c6190ba1 0x272c27384a102fe 0x27643c080450e0e)) (q (w 0x80415b476d967a 0x6e41c584648edf 0xefc390478581a6 0x1e3e0a28b428e43) (w 0x2c0a3e9c00d0371 0x34c2f64823877e 0xe6c4b6482588ca 0x20e606682ee906b))))) (q (q (q (q (w 0x175241ec0d10639 0x18ec35748419312 0x18544fb849c8d5f 0x21261e58390908b) (w 0x2bb2454c6bb05c9 0x12142f849f78906 0x19c0c34a378bda 0x61c3fb40678822)) (q (w 0x2a261eb84169483 0x218458787410f01 0x3e431e4aa390be 0x2b7e0c48ac981fa) (w 0x51431389d709c9 0x17424ebc32d0a12 0x150c5874aed9312 0x1bd637a840c9603))) (q (q (w 0xee41df82cd10a5 0x2c4631e86fe9607 0xbba589c1d90af5 0x210258bc2b30226) (w 0x10f427948418b6e 0x127458fc137163b 0x2c9e1c584b29643 0x2112397ca0d0e5d)) (q (w 0x3a4595484581ea 0x2cde12e85c69653 0x2d0e2d68b418b66 0x12725a2c0e90961) (w 0xdc0da4b4781ea 0x2d7614789a096ab 0x1cea422c2fd1089 0x1b6c3a14b6d8db6)))) (q (q (q (w 0x19f22e1c2570b86 0x16d452f467d80ee 0x2dce1e884f48e87 0x15144a28a19161d) (w 0x1ac4cf4a198bea 0x324379499f893e 0x13cc5bbc4af16b6 0x2d7e2768b5e96ff)) (q (w 0x2e062e085bf12d9 0x17425c1c1630de5 0x1b9c1ba4b858b6e 0x4dc27a4b878c7a) (w 0xf445a14b898772 0x2e3621e84ae9717 0x12ca41cc0d31071 0x1b941bb4b8f8072))) (q (q (w 0x113e558844e9723 0x15da558c02506ed 0x2e562bf8b9383b2 0x2ac25cbc43d09c1) (w 0x1a1c20684090dca 0x184a558c4cb0a6a 0x2e662c685d70426 0x1eca5cdc5b70c41)) (q (w 0x140c26787d50346 0x253c336853d0a7e 0x11a25cec865084e 0x2e7e25884ab019a) (w 0x37a5cecb9d10c1 0x26925d0c861084e 0x15342d649a58716 0xf8c1ef84089747))))))))) (q (q (q (q (q (q (q (q (w 0x15c010863c974b 0x11425d3c40f0812 0x2ea624d849f0176 0x2eae2ea82510c45) (w 0x8c25d6c6190c21 0x109c4af4baf8b2a 0x282c5d9c8611763 0x1784060844c976b)) (q (w 0x24f45bb4bb78bc6 0x214427784f3079e 0x117c3794b7790b6 0xf225ddc4ef1773) (w 0x2ef6207840900ae 0x2c9a5dfc4270a7d 0x26945dd4bc1823e 0x216442e8ab10772))) (q (q (w 0x1ecc2628493109e 0x269627d84b5099e 0x21445bb8aeb1771 0x2eea558c3cf10b6) (w 0xd842588ab1021e 0x26942a2885f177a 0x216436c86ed0a6a 0x1ecc26584c5109e)) (q (w 0x215c27d84b5099e 0x1d640b78bb70a1e 0x27bc37d89d9129e 0x213c42c850f0bea) (w 0x269626284cb0926 0x2ed2558c3610961 0x21945d98b9d134a 0x2dde22e8b7e934b)))) (q (q (q (w 0x12d45bb89a510c5 0x215c27d8bb51766 0x2ce431249a5973a 0x2dde2fa8b9a9673) (w 0x4d24d2c9a51741 0xeac2bb4b7f8d6a 0x2dbc29d4b9b8afa 0x2e76289853a96df)) (q (w 0x12c25d0c15f0faa 0x273c0c24bb38716 0x43c08386f2976b 0x13d40688466976f) (w 0x2f0e1b5849a9773 0x171a41ec0d31079 0x2f162d985ad0476 0x17425e3c23b063d))) (q (q (w 0x3a45c64bc98b7e 0x2f2e1dc84f4971b 0x13d25e6c0e912a5 0xac41764bcf87aa) (w 0x2f4e289853c97a3 0x145e28b851506bd 0x16b42d983fb166d 0x2f5608d84b0966f)) (q (w 0x2f5e5de86e913dd 0x142c2878b6d0b21 0x14f429f82150742 0x281c33685d10baa) (w 0x11da2c8c781129e 0x80a23bc513065a 0x2db62bb8575007e 0x2f6608c820105e1))))) (q (q (q (q (w 0x1bc25edc1150de5 0x171411f46f18902 0x24822e2c5ad0b66 0x13ba490c48907ee) (w 0x4bc0c44bb99772 0x574279412f8152 0x2f7e379845f17bb 0xc6c18f80cf0571)) (q (w 0x18dc349823097c3 0x27643ac85e097c7 0x2f9e15782f297cb 0x1e425f4c1371655) (w 0x11145e14beb832e 0x118c2f847838f06 0x109c2db8b489787 0x2fbe078818497db))) (q (q (w 0x2fc61fd83f309dd 0x15225f9c0e90965 0xfdc1af4bf58dae 0x2e162138b8497ef) (w 0x17aa5fcc6d70a95 0xac45a84825904a 0x2ff60bf84e297f7 0x2ffe2a586890c6d)) (q (w 0x2e2c59b83591771 0x300e1c285749803 0x25ea559c05d1565 0x2ad45204c058902) (w 0x2e0c5204c0780d6 0x126c21e84f9026e 0x106c4ad836100d6 0x97411f4a41882e)))) (q (q (q (w 0x2f6e5ed87f69813 0x26061c389810961 0x1bca605c42101bd 0x1ba41e34c0d8116) (w 0x12144bd4c0f93de 0x12fc5a34485891a 0x30464c086f2968f 0x3002609c05b181d)) (q (w 0x4dc6034c0187a2 0x305e28d85d4982b 0x178a60cc51709e9 0x2f6a2fec5fd0526) (w 0x12cc07480350312 0x19fc38784e1087a 0x1ac29d87250e32 0xe14166841d0772))) (q (q (w 0x2f6e25a89a510a6 0x127424d802906e9 0x304406684b09837 0x2bfa60ec765070a) (w 0x12246024c1f9416 0x214c5ed8c1c980b 0x2edc3d94bdb934a 0x2ede25a84cf0962)) (q (w 0x2f6c2108b4d969a 0x21944d28853070a 0x83c2b64bdb90ae 0x2edc16383611702) (w 0x184c31084cb098a 0x21642fa8b610c4a 0x21742c08815109e 0x25543b8876310c2)))))) (q (q (q (q (q (w 0x2f6c43189d91582 0x2d344324b6190ca 0xf441668421070a 0x2d364d2885316c2) (w 0x25ec27a845f1829 0x2a343794bdb87a2 0x16cc12e895b047e 0x218260ac3d10b5a)) (q (w 0x10842da885d16ca 0x2d342a885ad182a 0x214c4328b6107a2 0x3445af4b4d934a) (w 0x2d7e1e8897b09ea 0x34424d8c071335 0x25ec27a843d026e 0x2d3460f499b87a2))) (q (q (w 0x114c08b8b1a969b 0xdc1af86f30406 0xb3420e83b30796 0xe1442d8851183a) (w 0x104c2774b618436 0x1d343878b9696cb 0xf5c1018b7106b2 0x2c0c20e83b3006e)) (q (w 0x2edc42f8c1d059a 0xe142be8c030436 0x1c22581c85710ca 0x2d845814b978762) (w 0xe14601857d172e 0x24fc29d4b0390b6 0x214c5818c1e927f 0x2d344288553134a)))) (q (q (q (w 0x1b9421686869607 0x2ede34386e4972f 0xac29e8b9706e5 0x21844fd85810ad6) (w 0x21744d2884f10b2 0x276456089550e32 0x124c57f84c50996 0x27ec5058b7093f7)) (q (w 0x2c0c42e854512aa 0x218c4328b4d10be 0x16240ef856a93f7 0x2d3607f81889607) (w 0x80a055c3790155 0x2b6c4264b71806e 0x1b6c3af860295b7 0x1d7e01283748c07))) (q (q (w 0x15ea1f8c3f1158d 0x33c2794b978afe 0x180a60fc5ef182b 0x3042301c2cf08ea) (w 0x1882608c53d0842 0x12aa301c6270c06 0x118460840ab8156 0x269442988550156)) (q (w 0x2ae57f84b513f6 0x27ee231816709f1 0x12d45058c0b1839 0x2aa605c9a510a6) (w 0x2bfc43284bd12ba 0x10d40d387908157 0x16dc4aa87470ba2 0x133c3d980ab10be))))) (q (q (q (q (w 0x2bfc605885d0b02 0x24ca055c86510c2 0x11842574791879a 0xd4c1ac84d68f67) (w 0x24ce07f877c90cb 0xa72605c2b50645 0x2dac5b0429d8d5a 0xe14601857d0afe)) (q (w 0x16845928ab296c3 0x1e04551873f140e 0x213c42c8545167a 0x217c43085b7134a) (w 0x127c3af89529567 0x61a3afc9d90e0e 0x8bc0a585a300ae 0x1a64564875e96d7))) (q (q (w 0x14d421886e113de 0x14fa3afc50f0a16 0x19fc5ed4ac9897a 0x14fc1c38725083e) (w 0x2d7c1e884211776 0x2ac280885709f6 0x21725edc9a510a6 0x154c55985b716c2)) (q (w 0x214c4288bdb10be 0x215c287850b134a 0x218443180ab0a02 0x15442e28b8a96c3) (w 0xe1c20f80351766 0xf4427a8bbb02be 0x15f401d8bde8b8b 0x2acc42e83850962)))) (q (q (q (w 0x2d8425a85c50aa6 0x143c28584fb10a2 0x140442b85130faa 0x218c4d288530156) (w 0x2d861c4841e8b8b 0x34450a86f3181a 0x300427a8bb90aa2 0x2eee5af897b07a2)) (q (w 0x213424d8ba11639 0x45b5869906ea 0x14fc218875f13de 0x13ec40a884f10b2) (w 0x140442b850f0a16 0x1c642db89a50156 0x253c385864712aa 0x2acc5058b3d0e7e))) (q (q (w 0x171442a8bbb10be 0x13ec4d2885310c2 0x140442b850f0a16 0x266a000c8630156) (w 0x1c9438c867f13ea 0x13ec5af84210a7e 0x1d7e4d288530156 0x10d44d184bd0b21)) (q (w 0x2acc2db89550e32 0x217c427885910c2 0xf442e2885517d6 0x215c27d815909ea) (w 0x43fb89a510a6 0x143c28987d510c6 0x605585010a16 0x1fdc3798b2915a1))))))) (q (q (q (q (q (q (w 0x13cc09b815902ba 0x144c3ea84fb08ba 0x215c00089a510a6 0x2a8a2c8c0ab0a02) (w 0x159c2a48a410772 0x1c2c32389a510a6 0x118c5ee45c5929e 0x10c436b85c490bf)) (q (w 0x255438c853f0842 0x1d7c427885910c2 0x21542ed850f0a16 0x140442b80010b22) (w 0x52c56d45c58156 0x1fdc07f8adf1096 0x1ac55a8c07006e 0xd841b4841d0dc2))) (q (q (w 0x216424e849b01d2 0x25821b4c815109e 0x28dc004828f00aa 0x2ec5d4835f0dfa) (w 0x6140c3836106fa 0x301c42687f7083a 0x13cc09b815f02b2 0x1bcc00b8369087a)) (q (w 0x14fc2108a410796 0x253c38c86470e16 0x21743af854f12aa 0x213c42d88510b8a) (w 0x176c287850b102a 0x442f859110aa 0x144c3ea89a510a6 0x2ac27d850110ae)))) (q (q (q (w 0x11a2000c5911416 0x3343b240ab8902 0x2c6a1b4c3850962 0x1c222c8c0d10192) (w 0x14fa2e2c5750766 0xfe41af46d792fa 0x2056222849c8ebf 0xc72426c4450935)) (q (w 0x16d45a548519366 0x21660e0831290a7 0x2c2a42dc9570c2d 0x1aec173485d81e2) (w 0x10d460b89a290c3 0x25f62898b3892af 0x266e30085ff1701 0x138a034c3f500d1))) (q (q (w 0x153438443f5828a 0x18240e885c6934b 0xec06681b49417 0x9ec0ff854e9483) (w 0x15ec43b4aa3847a 0x175c2bf8ab38b02 0x282429f871f140e 0x2b6e437852110fe)) (q (w 0x21ea585c28510f5 0x21f256dcb0b15b6 0x67c3c94b1d8bde 0x255438c89a29653) (w 0x148443d84931412 0x17ec23f4b5f9652 0xe944db8c0f000a 0x21ec4ab85d70b6e))))) (q (q (q (q (w 0x108405380a907c2 0x13841dc805b059a 0x1c7432c870f140e 0x14ec39287190e3e) (w 0x21f44388501140a 0x2c6c21e846108be 0x2bc439881910d2 0x160443f400587fe)) (q (w 0x268c38f8a070bae 0x27c0028877086a 0x2c2c130800b0142 0x1ac5af886f022a) (w 0x105427c400590f6 0x58c053c45f0966 0x27c002851f10e2 0x45400582610142))) (q (q (w 0x165948b5f10de 0x1ed21f0c2c70385 0x140ce887f099e 0x11fe08587b4800b) (w 0x2aca5b5c0050cbd 0x21ec26c85d70766 0x1c7c503819d10fe 0xdc002877b0a7e)) (q (w 0x12cc2588481096a 0xe45af886f006a 0x2c2c04a886d0852 0x165b580870f26) (w 0x12cc28183610ce9 0x58c06887d710e2 0x10a4291806b02aa 0x2d7c43781150ca2)))) (q (q (q (w 0x24c32f808d0f26 0x197233ac0051096 0x12bc25984b506c2 0x8f4191465d8a46) (w 0x51443c88670ef7 0x1c3c20684e3077e 0x140c29e87190036 0x6643eb4ab38a46)) (q (w 0x117c4388ab316d7 0x10a432e843d01a6 0x1ac328808d0f26 0x24c32f81150cea) (w 0x2d7c43780051096 0x194626786c4800b 0x19763eb815910e1 0x21fc50484cf08fd))) (q (q (w 0x19d62a685b288ff 0xee41df841f10d9 0x2d7e19686269567 0x107a5d0c22104f1) (w 0x2b441c38bbb89da 0x12c4240898497b7 0x19725eecad1070e 0x2e0232ec5130a02)) (q (w 0x1ed25efc58b0b1a 0x70c0ce863b01b2 0xb445ef85d70512 0x189412c805f08fa) (w 0xcb423b817902ee 0x197c43387d7002e 0x21a40b1816502b2 0x21fc09b88731032)))))) (q (q (q (q (q (w 0x1c7c50387250ce6 0x197429e871b141a 0x17e594887b086a 0x30416185dd12b1) (w 0xcb418a81770c4a 0x21e401f8ab281b3 0x219c0b0823d0cbe 0x9ec13c822101b2)) (q (w 0x2c2c14382891096 0x1924339800510e6 0x139438d8a0d0e4a 0x4dc02f887109c6) (w 0x10d429e87190e1e 0x36632e8b2910f6 0xcbc43e844317bd 0x266c43b86251746))) (q (q (w 0x175c2da858b0b02 0x21cc40c88690baa 0x175c2c68abf10f2 0x1c7c503887f01b2) (w 0x13941dc871b141a 0x4dc02f887109c6 0x10d429e87190e1e 0x2dac32e8b2910f6)) (q (w 0x197c08d8bdc80bf 0x1484438886f02c6 0x21ac02f8a4f0a3e 0x2c7202fc00510ea) (w 0xcb44be85f30bea 0x334065831d10ce 0x11fc0cc87d710fe 0x197c002805f0326)))) (q (q (q (w 0x21bc08a865e81b3 0x17c0c980d90a42 0x2b6c42540d9800a 0x46c01d803d04f6) (w 0x21ec3c9843501b2 0x1402f8193033e 0x3662678afe80bf 0xa260a3814b0c79)) (q (w 0xb0e0a4814d0c75 0x13e218ac3cd1269 0x57c18f447782ca 0x122c2408c1e8cbb) (w 0x2c6a339ca890912 0x136426b810708c2 0x19ce1ac867289af 0x12042f544d789ae))) (q (q (w 0x22413d497d8916 0x2ace11e831e9513 0x16c256dc54d12f9 0x15c4db4b0b87f2) (w 0x13d406884ee936f 0x936079824c963b 0xf5a594c1f30aed 0xaac18d4b6b87de)) (q (w 0x16bc1f983d297d7 0x7c2064c078b66 0x305e15a831c9823 0x2d0260ec08b0cbd) (w 0x2f0a5a0cba30a9a 0x2f0e435865f1366 0x9da60fc60b0c41 0x33c18d4c2183e6))))) (q (q (q (q (w 0x14ac0c34c23863e 0xdec1af4c25827e 0x78c1788a84984f 0x78c13d8a909853) (w 0xd8420a8a6903b2 0x5b40b480c90966 0x26ac2768a790e92 0xc1c53d8a950a8a)) (q (w 0x9f4548416d8532 0xd40b982210456 0x1fd45628ad101d2 0x4dc0b687cf02ba) (w 0x2a0440982fd09da 0x26ac53c83cb127a 0x14943ff89db0e92 0x284a0b6ca7b152a))) (q (q (w 0x204c51d8513145e 0x1fd41c38ad1006a 0x1fec0af8a930f9e 0x2a0427684eb02da) (w 0x26ac53c83cb127a 0x14943ff89db0e92 0x1dac07488a882db 0x17cc3fa8a3915a2)) (q (w 0x17c42f5828f019e 0x159c2a7816d1022 0x204c17e84ed14f6 0x29e41e5893d1502) (w 0x1ffc4ed87491356 0x290c2f7416d8a4a 0x154c2bf848b0c2e 0xd42be857b130a)))) (q (q (q (w 0xe1407487f5158a 0x5b44058b1b0b22 0x24f44098a8105fa 0x276c53d83cb09da) (w 0x1ffc4d58a790e92 0x2a7a0b6c4b50a4a 0xfe42d8880f0442 0x2a441af85530afe)) (q (w 0x26fc2be857b0f16 0x22c04b845d08a6 0x1fd45a98035006e 0xb341c2841f00d6) (w 0x29e43a489db0b22 0x5ce29287ff1356 0x2bc42d689bf0ebd 0xa14614826e8ebf))) (q (q (w 0x25c3c58a91101e 0x107c03580370116 0x14941c381731052 0x2a52454c74914f2) (w 0xa143af8747157e 0x22a440785510d36 0x13d43c58a9102e6 0x1084490808b012e)) (q (w 0x1174229895b083e 0x276c1c38ad10962 0x1ffc4d58a790e92 0x12cc4d78b648ebf) (w 0x3245ad87f49153 0x22a427784f90912 0x26ac3ff835f08a6 0x26be4ed874914f2)))))))) (q (q (q (q (q (q (q (w 0x5b43fa811f1509 0x12ac49084f30192 0x29e445489af0826 0x1ffc4ed835f08a6) (w 0x10dc21c89ab0e92 0x3243fa441394f2 0x13e2454c4f1086f 0x2d6c4d58437886e)) (q (w 0x27024d7c749095e 0x151451d89630a66 0x26ba299c8130b02 0x26ac3ff835f1676) (w 0x13bc4d5496393b6 0x26fe1968a96935f 0xe1c56880350831 0x17c44c389be9383))) (q (q (w 0x26ac0b380cf0ff6 0x2ae24dfc599026e 0x287e1968a1f14ca 0x16dc2a789bf0fe9) (w 0x26fe41487ff0b32 0xcb418985f30e65 0x59c06787fb0bde 0x16c42a88221036e)) (q (w 0x4dc4df8a95166e 0x145c1fd87cf09f2 0x24d454889af09f6 0x1ffc4d589db12c6) (w 0x104c4e0880f059a 0x12ca399c74914f2 0x27043998379086e 0x104c4d58a790e92)))) (q (q (q (w 0xe1c0458418886f 0x25943b88a5c8e67 0x8842f783130be6 0x10da49ac5b10aa2) (w 0x1fd43a489ab08be 0x104c53c87490e66 0xe1c045841c886f 0x17bc0e686088e67)) (q (w 0x15d42bd85530406 0x26fe3b18a3892c7 0x29da4e0c5f11021 0x47c3fa49eb93d6) (w 0x2a14521c749022e 0x299639987f494bb 0x12ac259816d14b9 0x14cc408416d8e92))) (q (q (w 0x16dc06785f10a67 0x2bbc2994a5d88be 0x153c3fa835f14ba 0xe141c383791052) (w 0x1ffc3a489db06c2 0x16dc53c89ab0796 0x10dc53d8a95101e 0x204c50c89c08a67)) (q (w 0x12ac25984b50196 0x159c2a78a6508be 0xee420987ff0e92 0x29ec54a8a791356) (w 0x2706299880f086e 0x19cc26b83b312c5 0x290c06585c50aa6 0x24422f83690966))))) (q (q (q (q (w 0x276c399841d0fea 0x135e4d58a790e92 0x14cc26b89c11051 0x1ffc209843714f6) (w 0x10de21a8a308827 0x22a226bc31d0ff5 0x26ac53c874916a6 0xbf421b880e8a67)) (q (w 0x104c3c58a43150a 0x204c25984b5152a 0x1d24255893d1502 0x14ca21bc7ff13b6) (w 0x10dc1e584171242 0x1d244ed84ab0966 0x10de3ff89ab14f2 0x203c21a81831571))) (q (q (w 0x2a540b387fb065a 0xde428b87cf09f6 0x26ac3a48a79086e 0x104c3c587ff13b6) (w 0x26ac25a89af09f2 0x1d2421b83870fea 0x32427c418394f2 0x26ac3fa8183095e)) (q (w 0x1d2453c8437070e 0x191419684d68307 0x261c065880f0b6e 0x12244fb87cf095e) (w 0x2a5427d84eb0a2e 0xd7c1dc85670a9e 0x1ffc4ed83790796 0xe1c4d581830fea)))) (q (q (q (w 0x60e53c8749086e 0x60c2798a5d101d 0xd842b3854f152a 0xe1c4d587f50ffe) (w 0x60e53c8749086e 0x174221bc2990bc5 0x28ec2c085e11452 0xd43af44d79026)) (q (w 0x10d42db84d68a67 0x11744088987101e 0x1d2454a8183087a 0x60e209878b1356) (w 0x29e43a483870fe9 0x104c5078af08827 0x15442d685b304ba 0x29e43a4845f08ba))) (q (q (w 0x12aa209ca7b1356 0x135e4bd8af11242 0xd7c5f889350b59 0x12bc3fd8489065a) (w 0x1fd40648167019e 0x135c1bc85170f9e 0x25ec5a984f9026e 0x276c0c18a7b0826)) (q (w 0x1ffc4d58a790e92 0x154c2e241838ace 0xe143ff89db14f6 0x117453c81831016) (w 0x12c21bcc9ab0e92 0x2182209c4ab1482 0x1844542876b05fa 0x28ec54080e91486)))))) (q (q (q (q (q (w 0xde449e8b1b1026 0x15fc0ec8413096a 0x20442a985750afa 0x202c1c287ff13b6) (w 0xf2c53d87490306 0x26fa1bcca791356 0xb9c2f789e90be6 0x15ec3fa81d90196)) (q (w 0x261417e83b3006a 0x2a042448a8506be 0x13cc0748a431026 0x245c58d816d127a) (w 0x276c1e5837908ba 0x202c1c287ff1356 0x5b63a48a790306 0x24843fa845f09e1))) (q (q (w 0x26ac4ed8413006e 0xe1420f82cd0ffe 0x5b40b98a790e92 0x1fd21bcc1831016) (w 0x154c26b853308be 0x1ffc4ed83790afa 0x2af453c8385083e 0x5b40c1880b02e6)) (q (w 0x29220b6c7491356 0x15d42be857f03b2 0x60e352826c82e7 0x8ac4ca43798442) (w 0x14940b64489957e 0x135e5668ad282db 0x13c625984af0752 0xb8a299c115159d)))) (q (q (q (w 0x296436389c91286 0x191614c82790442 0x6e2339c0ab0961 0x120c5fb47498196) (w 0xe9c3afc4f909ea 0x1fd601d827a874f 0x81c414c1cb0485 0x1472454c27b04f2)) (q (w 0xb5415b49358332 0x10724b1c5f10bd6 0x2656513898796d6 0x1074378c6f10961) (w 0xe1c5688a271357 0x26fe0ce84d8935f 0xe3a4e0c5bd0c45 0x12cc25789db8752))) (q (q (w 0x283e22e85f093d3 0x11742f582d50be1 0x286415b85f09433 0x19145264a2988ba) (w 0x9ec0ec8ac508ba 0x64c0b28885026e 0x24c29088bf0236 0x1916291816d14aa)) (q (w 0x1504518c4351195 0x88418786cb0cda 0x1f7c196851304ee 0x117c25784b50332) (w 0x2340c88a9b0f36 0x22fc0b6829904f6 0x191452a85210a46 0x117c2784a43949a))))) (q (q (q (q (w 0x1c14524c11509e3 0x5b4521888502ca 0x148429188bf118a 0x290e3228a8b14aa) (w 0x2b3454d811515a9 0x1914521845d118a 0x148c45f8a551516 0x2a6a521c16d0a42)) (q (w 0x297652a816d02c6 0x23140b68a490369 0x29542908523117e 0x191452e8a431516) (w 0x29444a18a168c8b 0x290e2678a72942f 0x2974524c1fb04f5 0x1914527816d031e))) (q (q (w 0x24c27882c894cb 0x29544628a651372 0x1914527811d1516 0x148429188bf02da) (w 0x19160fe82f089e3 0x299608981190c69 0x64c2908a69823a 0x5b4278809914e7)) (q (w 0x17d421a8a1294f3 0x1e7428988df11b6 0x23740cc819f0fc2 0x40c3df8a7910de) (w 0x13c404c81930c6a 0x24d2081c52102da 0x17bc2798acd091a 0x18d406580cd0206)))) (q (q (q (w 0x13c404c81930a42 0x6d413e410382da 0xcfc513448d836e 0x14cc2464935867a) (w 0x13c449a80990206 0x2640c987f502da 0x2372081c4f102da 0x74415b85f11532)) (q (w 0x236443782210486 0xf44276854f04f2 0x7fc51388d70772 0x35c13d81fb007e) (w 0x58c24681370a42 0x2640818165126a 0x289a121c16d09e2 0x90c1c38ad109da))) (q (q (w 0x40c0b1848d0fea 0x5b427889350132 0x26408d89ae8207 0x5b450884f08487) (w 0xbf45168a588a9f 0x1f0440d88eb11d2 0xf342d5893d0be2 0x88417788711152)) (q (w 0x222409b89350a9e 0x164455480cf0692 0x20c406884af096a 0x2640c988e30486) (w 0x40c468816d09e2 0x206a4d7c5210a3e 0x281c47485d10b02 0x29642d686c90b6a))))))) (q (q (q (q (q (q (w 0x222409b88eb0aa2 0x182240dc4210692 0x73440d85ef0916 0x26443888a9040e) (w 0x289c1c28acb0692 0x90c41880d1019e 0x153c11082ef11c6 0x33c06884af04f6)) (q (w 0x90c04c81931062 0x289c4da88e311a2 0x40c290816d135e 0x20c22a7c4f10a3e) (w 0x90c2a7881b822a 0x40c471852111a2 0x40e0b684f10a3e 0x80a121c11b1035))) (q (q (w 0x13c62ba857d0436 0x23b417e84cf13d5 0x1204258454f91d2 0x169240dc38715a2) (w 0x30242d648a98a86 0xecc2bd49af8b66 0x6ec51486e2936b 0xe142be49eb837e)) (q (w 0xf2c3af84169427 0xd842b74a2786a6 0x107c1d3841a945b 0x29661bf835e874f) (w 0x16ca53cc38509e1 0x2a063918a7b87a2 0x1b244b8856f0a8a 0xa640dd832d0622)))) (q (q (q (w 0x2eec2594a8583c6 0xe1454286de9517 0x28a43718a8b06c2 0x207c0db82c90cbe) (w 0x58c5c187010376 0x18c409b816502b2 0x73415d82ee950b 0xbc2545c2f1040a)) (q (w 0x2a140034a9183b2 0x2a560b68103031a 0x17cc2b7872f0c49 0x1cbe2f885ef0a86) (w 0x9641ce821712d9 0x189c168847d07ce 0x5e42a082e30c4a 0x27243b8856d02ee))) (q (q (w 0x25944b886710cda 0xc4436486cb0d8e 0xcb439788eb0532 0x20bc47081370a26) (w 0x147c42b81e31142 0x147c3f188710206 0x12cc2578361096a 0x33c0688aa905de)) (q (w 0x2a542c88aa702aa 0x5b40c68103150a 0x2afc28d854082ab 0x18c44f38bdc84b3) (w 0xb460b6818d02aa 0xb4228dc513143d 0x5b40c6815517b6 0xb462da85b082ab))))) (q (q (q (q (w 0x153a2a0c2fd1485 0x40c42b87c103c6 0x64c08580e90a3e 0x18da2a7c16d02aa) (w 0x2edc1b946c78d26 0x28ac20c46c9866a 0x1cbe27c84a908a6 0x64c08d81150e2d)) (q (w 0x13d24f3c16d02aa 0x190c00a472f8e5e 0xf4437987b10e46 0x40c0cc819f0e5e) (w 0x46c085811501d2 0x153c0b681550326 0x5544dc805f13ce 0x1d5c2f2410b82da))) (q (q (w 0x190e352826a8a9f 0x1f02379c51f0f3d 0x147c42b472f8a3e 0x279e14c82e290af) (w 0x157c2b08c0311e1 0xe140dd84f09487 0x46c08189b90dbe 0x5b408581930a66)) (q (w 0x4540034a8582aa 0x1e542816d0236 0x215a54ac51f10e1 0x1bc458d48578206) (w 0xe14561841d000e 0x42c5218a851552 0x2b0c4d58b1a800f 0x128c4c2410b870a)))) (q (q (q (w 0x147c47444a38902 0x26ae28f88ea8de3 0x28d619d85571469 0x15ea542c51f11d9) (w 0x1c3784a97870a 0x14cc08d86ea9533 0x5b40aa80070326 0x148c46240079532)) (q (w 0xecc1d584b082ab 0x1041c58aae9533 0x1c57381d903c6 0x13b42594a9f8206) (w 0x2b92553c38b0b62 0x232c0818ae70a36 0x40c4d78acf8a46 0x804562845d0aa2))) (q (q (w 0x2954291888505e2 0x4dc1788ac509da 0x148c3ef816514ba 0x1c52a819302b2) (w 0x28f453b4ad382da 0x293414c8a511286 0x1c55784b5110a 0x10d43618a50947b)) (q (w 0x150c0cf879b050a 0x2abc54f8a3d1452 0x12cc257838b0066 0x293c465810315ce) (w 0x297452a816515a6 0x1c291816d0326 0x11742a889ae8d87 0x4dc0ac87df159e)))))) (q (q (q (w 0x148c44286c309da 0x29540b6819302ca 0x28f62b38103000e 0x8841158aa715c9) (w 0x5d42ea826b0b6a 0x2a7c17186b7140e 0x1e6c1da8285086a 0x250c0ce819f09b2)) (q (w 0x114c465810315ce 0x1b0c22e8a4d0532 0x29540b28523110a 0x2abc5d98ad3149e) (w 0x5b40c98a5d147a 0x29540b68533000e 0xcb43f643b5800e 0x45408d8a9a8d6f))) (q (w 0x1e003816d076a 0x179a1dac61b061d 0x1cfc3ab85a51442 0x1b0e2a28a5b0d3a) (w 0x276a510c221063d 0x276e25984af0072 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(2,100066229608502),(3,14429569119),(4,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073939),(10,80274013601808),(13,3383631),(15,2892111),(33,1589797059895279630),(34,3416411),(35,2842967),(36,968388282987126926),(39,109412682498185),(47,12215115830),(48,986391133402873998),(49,16309330098),(51,28412671679812289127727118),(52,111611974123661),(81,1094504467595583658),(82,31131869222131182101413910),(83,66196621656182437750923407),(85,1089990971155439762),(107,117660227199034),(108,66526762467353),(109,229255959773244),(110,1035945575462789254),(111,6308986960),(129,1433695),(133,8523422700980246069390),(151,47525417897482564647499574857294815246),(170,15369617503),(182,1294431),(183,3514703),(185,571996609764109550677930729494),(186,3481903),(192,86871217586206),(193,1950085030084952078),(213,9798991907),(218,106663836270726),(219,106664104706182),(220,106664641577094),(221,15234908294),(223,117657543163999),(224,2842939),(225,14905419600110310195234),(226,106663970488454),(227,106664238923910),(228,106664775794822),(235,107214464712872),(244,10846928735012546469894),(245,10847144907794660253702),(246,10847144912192706764806),(252,423371354281492506),(257,819750800968704134),(258,1035923583082487942),(259,1035927981128999046),(260,1035927981531652230),(280,10994520702001000833034),(281,10994736874783114616842),(282,10994736881380184383498),(287,102266259734699),(288,128654538801323),(289,981902926938300506),(290,128655344124075),(294,28413003779752411055464462),(298,279806791038641791436639821838),(300,4169446096401928421424),(301,128452353101016640017219596),(324,123615100291544634567647238),(334,14757656497436332810258),(335,11289920813158069854226),(336,11289920815357093109778),(347,837769598330101906),(348,1089971177462849682),(349,1089973376486105234),(353,122407096840658888262115334),(356,968374535266123910),(358,1040449725382910154),(360,129206173646957),(394,1058459725644292241),(395,11584965138294637936671),(418,10551960991959626235921),(419,3416379),(420,842260551895662682),(421,14794739153262386675778),(436,1040450275608486035),(440,6107562015),(441,12027664488512367419398),(442,12027736546106405347334),(443,12027736550504451858438),(444,1950152650117210126),(454,963883583378350214),(455,1035941177416278150),(456,69521130771167260737863874),(467,68916852324294334302339214),(474,11585082259373344309290),(477,2028466290842674116885172300431366),(480,71335294344911141176180930),(482,12175256455500821782538),(483,12175328513094859710474),(484,12175328519691929477130),(489,119860593524939),(490,128656686547147),(491,128657491853515),(492,128657491869899),(496,122105197404643204859756578),(501,119861130018911),(502,15503745190),(504,8412710712439840768194),(506,104575551798932480008347677),(521,972895730301157543),(539,13651113095330338922551),(543,2028466291749516060052333485178886),(550,12470404365078758055954),(551,2312442308819152052944432278290450),(552,12470512453668838203410),(562,981902380739747986),(563,1089988771796639890),(564,1089990970819895442),(571,986403780672577695),(575,819742553490006070),(578,1103511116020621519),(580,34156102367665457033764878),(582,873794544776364166),(593,68916778573351785158164622),(598,118761685803158),(619,68916852369334729025536154),(632,8523413684433464967302),(651,8412710713539151020189),(652,14832844956),(653,4169446078257234681882),(665,986406526565638286),(672,36574175471424533738758161),(675,194620672491619),(676,194621209362531),(677,194621209395299),(679,1878064824006098994),(680,16242229475),(681,133056612294850),(696,15637995687),(711,13282160193960348811304),(712,1040449725315375251),(713,15638249672),(714,1711434386102509621),(715,15638003880),(718,2454451368833296568934630137470998),(723,423371354281426970),(737,2271899778577775247328590166507581),(738,1040456873416532166),(739,15906472108),(763,13872496542212319518776),(766,1666395090622799925),(769,63140763971218915807341201539184787522),(771,16443654356),(772,16443408564),(788,3539038),(789,14351864145614343323654),(790,1585333595462565913),(791,14499438098204019736582),(792,14430003350),(793,14647012050793696149510),(794,117657543163990),(795,14315123789751604543522),(796,2312442300355490579888528234397714),(797,14942159955973048975366),(798,15089733908562725388294),(799,15089887040847405711394),(800,13208413754460270542886),(801,1950085030084952102),(802,127005875363990),(803,3514655),(804,3547451),(805,1914089222441615402),(807,1044962122311065775),(808,8120918041),(809,3350797),(812,3547409),(814,120409073991837),(815,100065357119542),(819,3449113),(820,3514649),(821,3547417),(822,3514721),(824,3514653),(825,73148055835491134084399250),(826,1094503917571096746),(830,423381797762711569),(831,3547423),(832,14499591230488700059682),(833,14647165183078376472610),(834,14794739135668052885538),(835,14499591248083033849922),(836,3187043),(837,932341340804694166),(840,3350823),(841,3186987),(843,3350827),(844,3187015),(845,3383599),(848,2482270),(849,2744623),(850,3547439),(853,3186995),(855,11326598117525976858630),(856,423388948615282714),(857,35063091889287158724706342),(858,116560246309013),(859,85769423659067),(861,3547447),(864,3350841),(865,36390740160449585979576165363712606222),(866,745560),(867,11031603344631304355874),(868,247614002861602096447494873094),(870,1711434386572542012),(873,9798991939),(874,3219787),(875,4464634540575400067152),(876,14647165200672710262850),(877,14942313105852063088706),(878,9798991973),(879,126453636186214),(880,15052993570294320398402),(881,133050705952882),(884,3187019),(885,9798991984),(888,14630649951),(889,119856431882256),(890,423382350740144142),(891,11179150291018728390670),(893,3187027),(896,85771705958428),(897,104575551798932479471476767),(898,113259496652878),(899,3449175),(900,1040456873416392902),(901,3514711),(903,3383643),(904,7711671380097067376783),(906,3514715),(907,9798991992),(912,826976288808761382545797021775),(913,128652659441770),(915,15705358563),(918,197368646172760),(919,119856968753176),(920,12322934004626561294410),(921,968388282986668167),(926,3383659),(927,3416427),(928,3481963),(929,1058470171944542317),(930,1288077325875011610),(932,106664641618054),(933,1950088878576943126),(934,7933054830278254051511),(935,3394610777814538117142),(936,1058466873409683661),(938,3383667),(939,3416435),(940,3449203),(943,68916852333301533960061082),(944,396364600662482975),(946,1040450275608510671),(947,13577330621536019390544),(950,232760233658150531925342208031),(951,69822329082286605218234503),(953,3121246),(954,119856566493279),(956,1288059732078305294),(957,1058448728716075162),(958,1288079525166702614),(959,100616656593031),(960,3473502),(961,34760417766588171598618703),(962,69823509818040105039315123),(967,1414180314733232157),(968,1058459725644046478),(984,83572682702872),(985,1094493471136465043),(1001,68915929865480813025755282),(1018,96217402032263),(1034,103367400751576146292432918),(1035,190221619118106),(1037,968391031765778567),(1039,102264380375098),(1041,3948026620722459328591),(1042,9003105606939157643476),(1044,128655344099497),(1046,963869287847886934),(1048,119856566419546),(1050,16617155289764583561958767352223170594),(1052,14161469587),(1054,14161502355),(1056,508965588073840688),(1058,299616551824215101230518034457),(1060,569518614656042153484305891522),(1062,103367400751576146292432966),(1064,1094481374629544070),(1065,130299913289820),(1067,14630510638),(1068,1562782060006162458),(1069,544992735825428536),(1070,28411823044005510452027406),(1071,1094495670428213395),(1072,1950089428668301334),(1074,14564376781),(1108,1630427866859126826),(1163,1094495120471548102),(1164,1504246261309063238),(1165,1504264403250921542),(1166,196819561537603),(1167,196819561537571),(1168,1026942225639678146),(1169,113813011112078),(1170,11142049619144025038865),(1171,3383655),(1172,3383583),(1173,8633787858466026315806),(1174,126454038577241),(1175,10201464921),(1176,102816283811987),(1177,10551947485560669921311),(1178,113812541137055),(1179,3449209),(1180,119311240405144),(1181,1094503917638443206),(1182,8412692696941886718105),(1183,207264250822744),(1184,36574175471425634928361497),(1185,113256073470007),(1186,13872496542763753201752),(1187,8486484160886587252763),(1188,2892063),(1189,1589822347588845582),(1190,3468384246607149973518),(1191,3506270),(1192,2351198),(1193,51679127060494),(1194,3383390),(1195,4169450601101067157521),(1196,282280554095039643588122443794),(1197,114363102478471),(1198,2891870),(1199,6308954192),(1200,423370803921633306),(1201,8966135548799832473746),(1202,3383611),(1203,2892091),(1204,126453501706321),(1205,86871082934302),(1206,2028448957264014187371642338213922),(1207,544999332895195192),(1208,3481959),(1209,1914086473058533414),(1210,1585329197550370895),(1211,4464634545523806421080),(1212,3088695),(1213,1058466873409683663),(1214,133605831155925),(1215,1094495670428688586),(1216,972895730972352647),(1217,542280306276273031219602743439),(1218,68916778559838786648817806),(1219,8634058125027915120782),(1220,3022942),(1221,8412670175645416308881),(1222,133602944950419),(1223,1058448728514674830),(1224,11142297321521979711530),(1225,133603213631638),(1226,70730204160225930347012238),(1227,119857237327965),(1228,2482463),(1229,2454461274167221145002836253540386),(1230,66528238821432),(1231,846813858651195502013163159567),(1232,12282380311),(1233,1585329197550338065),(1234,8966176092744169619654),(1235,14631485535),(1236,10551960998558575091726),(1237,133055537627231),(1238,11142315338119512449038),(1239,1058470170803519662),(1240,1044962120431952007),(1241,1094481374629748870),(1242,1040450824424702118),(1243,262466865186225991416331493382),(1244,968374535870169230),(1245,1094498968695120022),(1246,13577348635934796931113),(1247,119311240331423),(1248,1711431637256339501),(1249,2170465435547780508135207559380998),(1250,1771099121151404851214),(1251,423369154989801494),(1252,3449143),(1253,3481935),(1254,85763920461848),(1255,157786227572816),(1256,396360752975921222),(1257,2892123),(1258,2580767),(1259,3984920108318981578781),(1260,3440734),(1261,8486470663288824971407),(1262,117659421892654),(1263,117661569892447),(1264,396360199998488593),(1265,14765744323),(1266,16309330130),(1267,11437499272096421175334),(1268,8486470663288824971398),(1269,66195551632431772792143967),(1270,1292563883072208918),(1271,14315123807345938333762),(1272,2810143),(1273,8486340030308973068315),(1274,3383639),(1275,133605831188693),(1276,1292563883072307222),(1277,1094495119531794579),(1278,423364756406321166),(1279,1040432131183337622),(1280,102816619348115),(1281,102816619372691),(1282,414381199403401242),(1283,3481969),(1284,117659958714422),(1285,134706080940236),(1286,3416445),(1287,1094498968963571890),(1288,113811198918815),(1289,1040455773166624934),(1290,14295900304),(1291,13872879348181115797559),(1292,1094498968963571893),(1293,6308978768),(1294,1040445877024571527),(1295,34156102421708652494954522),(1296,12550619179),(1297,113262180687930),(1298,8486484158686758821927),(1299,68916852324295983838544026),(1300,73450582456316567458594962),(1301,121510263660700),(1302,1612398074918617126),(1303,113812742193233),(1304,113255134117905),(1305,2028448957264014187361744988487686),(1306,245127845437653925773738852358),(1307,133605831123122),(1308,1693419988129865753),(1309,86869271273502),(1311,11142315338119445266446),(1312,116011497218199),(1313,125908511481958),(1314,936862532081139847),(1315,1666398390298755122),(1316,100617059156103),(1317,837765196256469035),(1318,133054732320863),(1319,113261912252470),(1320,13825409119),(1321,990912328639144095),(1322,14631419999),(1323,5829855740959857762334),(1324,69823878766432928203858114),(1325,11142297321521912561678),(1327,1062978719844098255),(1328,87421510336535),(1329,13208332681418425950255),(1330,963870936242774102),(1331,208914994790429),(1332,100615985487958),(1333,208923115028540),(1334,1058466322848465038),(1335,14362984543),(1336,129206979223647),(1337,824246153319137375),(1338,1657386792259018769),(1340,69823804979453883109982342),(1341,1058470171944542378),(1342,96218408665131),(1343,129205167054990),(1344,68312389414469424307552362),(1345,1360165705768886314),(1346,14630715487),(1347,13651108582383788974135),(1348,96218408689799),(1349,599232499111764944048062873734),(1350,986406529451647123),(1351,12507342870528068485154),(1352,12282150951),(1353,990912328639144083),(1354,119858982019126),(1355,1044962121573064870),(1356,128107534688406),(1357,113259496652895),(1358,1950091627960090666),(1360,986391134678106271),(1361,68613698442100154033094791),(1362,119859250454586),(1364,126458467762271),(1365,128657491050591),(1366,14698438810),(1367,126457662455903),(1368,118761685434439),(1369,129205167055002),(1370,932332543839166510),(1371,1058466323049865370),(1372,1711429987989159996),(1373,12987034808977619353680),(1374,1094495120404332698),(1375,1657386792460615728),(1376,3449191),(1377,1040449725315760270),(1378,118211594215559),(1379,8412710712439907877058),(1380,1585333595596841040),(1381,936862535503962271),(1382,120410617782426),(1384,968389382498336903),(1387,16926990832651539952484374),(1388,16616688732438838669006218255830958086),(1389,1094503917571219669),(1390,2454461270236994620042337027686434),(1391,8296213658008971232580548327227402),(1392,8043744272225300602907),(1393,1094500068944937170),(1395,113261375381550),(1396,1094495120471548054),(1397,68916704736828746720551047),(1398,508966138500857936),(1399,1094498968963555482),(1400,1058466322915647686),(1401,6715398548333900587023),(1402,3468402265403705999382),(1403,1288077324264357913),(1404,1094498968359362743),(1405,2842911),(1406,544998783139381304),(1407,6308986968),(1408,1630427867262050378),(1409,13208413748962376736809),(1410,6107578442),(1411,127007620407462),(1412,70730278001252019864174786),(1413,1058460825156141226),(1414,7505387856700126030729720984199195),(1415,1630365194696540234),(1416,12507189738243388162054),(1417,127558852591655),(1418,856686849419560108616812060701),(1419,133602944999571),(1420,10551960980964509982742),(1421,1040449725517127830),(1422,120960977551507),(1423,120960976576539),(1424,846817485871376203669716557846),(1425,1099011914909311159),(1426,1657386792527913033),(1427,1040449725516660871),(1428,1044962122311000233),(1429,51679127093270),(1430,1657386792527921231),(1431,1585318751787147337),(1432,14831829080),(1433,3468402260458789396497),(1434,423388396711567382),(1435,129207784677578),(1436,522469239996219452),(1438,3407966),(1439,6308954141),(1440,1094503917571113162),(1441,129207784538314),(1442,118761685827607),(1443,12617996332616565317657),(1444,34156139369259239916372048),(1445,63778922938460),(1446,10551960996359283400718),(1447,127558852821127),(1448,1035928531555958952),(1449,968389382498762887),(1450,106663836270735),(1451,11437373169657520209951),(1452,118211594469465),(1453,118761685926023),(1454,12281339927),(1455,1711427238203187229),(1456,1040445326933213319),(1457,8966176092744169717970),(1459,13208413754460270772294),(1460,4169450606599028277328),(1462,8560329705972183711912),(1463,3468402265407464554518),(1464,819750800968704143),(1465,1058466873409659034),(1466,508958441114107983),(1467,14020070494803673833564),(1468,70126220951341723301773506),(1469,69823804974949734934921321),(1470,1040455772629418119),(1471,65289816484907333759189128),(1472,2292182186367447838471540521107490),(1474,1657386792460812367),(1475,2068998919981883390543564107759622),(1476,120960976511003),(1477,1058470171944542412),(1478,118761684885527),(1479,968389378673074311),(1480,14462706768234112671750),(1481,127558852821031),(1482,127008760471591),(1483,127006881923177),(1484,113652604392412726822567977),(1485,127008761258150),(1486,193520355442717),(1487,8929206035155875692742),(1488,11745214507),(1489,1094504467595583690),(1490,12322848430735546228806),(1491,67963555842068352477073370509482319890),(1492,6937420966373282454330931436748870),(1493,114861530189507708257435693),(1494,13872496538914858442840),(1495,7708053498225039626522321135951882),(1496,62128715923535),(1497,1040450275608019079),(1498,3468402261005659488278),(1500,8929215044004330766538),(1502,6775141880085588885621298107613254),(1503,1585329197550338127),(1504,1040449725516931207),(1505,73450582456301174026977334),(1506,1058470170937868475),(1507,129205167038618),(1508,1657386792259289165),(1509,120960977158219),(1510,83019436384270),(1511,8634067138824441004186),(1512,133603213631654),(1513,193520355377181),(1514,972895730300870791),(1515,3724368744495445259213762556098501381221564482),(1516,127005875232903),(1518,68916704750337343626526855),(1519,2454451369437833468400015279292450),(1520,1089973926376145066),(1521,2028384577127457100133599765872650),(1522,522480785271013458),(1523,842273746773524627),(1524,85218459639830),(1525,133603213615274),(1526,34156102475771092497268815),(1527,10551960978765486702617),(1529,118211594469399),(1530,282281160255261593010564563010),(1532,282282369181081207639739269186),(1533,8966153550553756844200),(1534,856682920336854876226505072655),(1535,282282369181081190045405478946),(1536,8929282601847367581903),(1537,1044962122311327951),(1538,1058466323519676623),(1539,1058470171877425322),(1541,1094477525197996179),(1542,7637735753124997619758),(1543,2150183031385254387290908018622474),(1544,13023824698389683585038),(1545,2150183031385254387290908018622491),(1546,990912328639078547),(1547,133603213394067),(1548,68916852301775236653883546),(1549,6937391252185562137352696987500616),(1550,7637771781922016583734),(1551,14020070490954846142553),(1552,127005338452137),(1553,12550750355),(1554,1288079523287638030),(1555,69823878752919380542677186)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577532,get4 s2577532 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577532 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13d251ec18f063d 0x24dc50b4a5d966e 0x1ac5278a5b0d3e 0x2934557810315ce) (w 0x5b40c889db08ba 0xbc425a8a55000e 0x2a6c01b80390962 0x6444ed845f0442)) (q (w 0xc7c52a800702da 0x285e003816d031e 0x78c14c89430d65 0xbc2359c10315ce) (w 0x1aca4a1ca8b006e 0x250c5278a510bea 0x2abc0818a171446 0x1174526845f087a))) (q (q (w 0x1c0b6819113b6 0x12d455846b394aa 0x1b0e11586c293b7 0x285e01b80390af9) (w 0x12cc257837f09ad 0xdfc25844d78c62 0x26fe54c89be9447 0xe401b84530af6)) (q (w 0x135c22f8a9b1766 0x1acc52a818f02aa 0x5560b680070322 0x154a2c9ca990b25) (w 0xa6436146b388c2 0x1b7c40f89eb1502 0x2ad432f8a790646 0xb240dc81bb036e)))) (q (q (q (w 0x63c0358103014e 0x55404a81910c62 0x1bc2361c16d000e 0x185a4f5c857050a) (w 0x160417e856d13b6 0x67439786f1150a 0x1a7c56089370322 0x23c37989eb04de)) (q (w 0x215c0f1816d02aa 0x1a7e361800700d6 0x15442598415135d 0xbbc15782b301a6) (w 0x40c554869f000a 0x1dd40b681550322 0x26fa378c0070d86 0x2c6c1b4857b0902))) (q (q (w 0x5b40c886f1070a 0x1b0c003877502aa 0x2c6c359857c8de3 0xbc400246b3870a) (w 0x1bc43598aa90d3e 0x64431886c30eea 0x160b6800702aa 0x1c04789eb0de5)) (q (w 0x2a9234fc15502da 0x150c2f38299063a 0x63c08182db09e2 0x26ac069843d070a) (w 0x2540da8b1b08c2 0x5b40c8863102aa 0x1a7c137869d0eae 0x1ac42b800503b2))))) (q (q (q (q (w 0xbbc54a469f800e 0x6d458d80d30d3e 0x6443188095000a 0x1a7e0b6800702aa) (w 0x15bc2a289af1555 0x15441578aa903b2 0x10541b082b31356 0x82417780d30966)) (q (w 0x140da81030d3e 0x5b40c88631012a 0x9ba104c00702aa 0x82439b86a513d6) (w 0x23c03588570de6 0x1c0aa800503b2 0x140da80a702da 0x6443188155012a))) (q (q (w 0x160b68007031e 0x1e002810313b9 0x18b42d883790e49 0x248c21d88df07f2) (w 0x95446c8a710836 0x1f843df832d0a26 0x29bc0b68199033a 0xa140508521000a)) (q (w 0x64a047c435000e 0x35a050c163019a 0x15f2047c005011e 0xc8c3a48155807a) (w 0x78c110854311ae 0x9bc1368b0f03b2 0x1d4c3a386a50e7a 0xee41e888d9157e)))) (q (q (q (w 0x6645154209913e 0x120c31a803d0832 0x82427c84f50142 0x5940c9800714de) (w 0x21bc00289a702da 0x5940c98a65000a 0x144d3816d011e 0x10d400382850a42)) (q (w 0x82606982ee811f 0xabc443425589f2 0x9b40ec822b05e6 0x1d1c55f437984de) (w 0x23641bc862d8d36 0x63c142825507a2 0xa1431642558322 0xde629088d9086a))) (q (q (w 0x13e4316c4150af9 0xc8c60580d30aa6 0x7640f1822111ae 0x227c1bc826f04da) (w 0xc721bcc2850a42 0x29c434dc4f901a6 0x954437818f06f2 0x10d40478095037e)) (q (w 0x5b453789a7000e 0xb421bcc0050a42 0x281c13685d50442 0x179c3ae875b0d4a) (w 0x10f423188dd0532 0x29c44d784f90a86 0x35c00389a70206 0x122446c4103800a)))))) (q (q (q (q (q (w 0x21bc1bc80d70206 0x63c04a81bf04aa 0x5b41428435011e 0x1c00289a714de) (w 0x29c41d3408f8a42 0x227c46a8a6f0207 0x144d3816d02ca 0x9560cf879c837f)) (q (w 0x1484002816d011e 0xb46583843a811f 0xec5378a1d144e 0x5b40b28193007a) (w 0x237a1bcc005134e 0xc7221dc8d90b3a 0x235c1bc859d8e92 0x1efc532886f0876))) (q (q (w 0x2354003819d033e 0x3a429081bf113e 0x594047806b0326 0x6fe00289a702da) (w 0x29ca12ac28504a9 0xde60b6808f00d6 0x284093803d083d 0x6744d38a6f09f2)) (q (w 0x5b4047806b0326 0x237a21dc00506f2 0x148427d8259099e 0x29bc1688a1c84b3) (w 0x16e42d142d1800a 0xbe431d873f0386 0x2b5c14b82910d3a 0x235c0f180a504d6)))) (q (q (q (w 0x284520812705a2 0xee41e5825909e6 0x8ac1bc886f0876 0x227441589a714de) (w 0x6fc06b889f11a6 0x1cc0ce87bf04aa 0x67c3ce806f086a 0x3a400380050a42)) (q (w 0x5b4047806b0326 0x1bc08188d880df 0x227c46a89a714de 0x23c03580050a42) (w 0x235c2a0886e80df 0xfc17888df0a26 0x2364538841f0712 0x6340b186350a36))) (q (q (w 0x1efc3ce806f026e 0x6640ce819f0fc2 0x23c03589a714de 0x148412a81bf01ae) (w 0x1e002816d000e 0x1d22037c2211505 0x1ce17882ed0232 0x236a047c48308cd)) (q (w 0x1600380050a42 0xc3a003c0cd0bdd 0x2872052c291064e 0xdec4da40d7812a) (w 0x18bc34681ec8207 0x9f418c82f28233 0x6362a285e282db 0x6fe2d783f30b65))))) (q (q (q (q (w 0x95603c80830f15 0x95440080750f35 0x9661b5840e84ab 0x2da2168c6a104e1) (w 0x20c4a942f3884e 0xde60f189fc85f3 0x10ee2138c110a7d 0x127228dcb3f0fd9)) (q (w 0x4f43ef454181fe 0x1fb234ec8851002 0x1a7e449880f027a 0x18a2359c4270819) (w 0x18ec34a46c3953a 0x3437142318462 0x3440f46f191fa 0x6d413b46f3911a))) (q (q (w 0x1cbe0eb800d036e 0x1d6e13c8b5504ed 0x1d6a379c0110de5 0x4439747759846) (w 0x215e11b87748e5f 0x1cbe3ff88090e5e 0x44404800d0301 0x24fc30a49a79012)) (q (w 0x26ae5cd838c927f 0x15da4dac54d0af9 0x2641ea49bf8a9a 0x64a4eec4f9159a) (w 0x10a451849eb8126 0x1fc426787aa93fb 0x23b426787c0944f 0x28c621a89409457)))) (q (q (q (w 0x293631f872b0a91 0x27a2527c3bf0811 0xfc3394a5188c2 0x2b341ea4673958a) (w 0x46c4f543d589f2 0x117c4ee853294ab 0x5945568a55036e 0x140450249dd847a)) (q (w 0x1d2404f819294b7 0x140428987e2813f 0x29be2fa88cc94cb 0x21b2538c5f50f4d) (w 0x151443b4a7386d6 0x2a0611e8c0694ef 0x255a541c5b71019 0x7fc13d4a85899e))) (q (q (w 0x2a2254dca17152b 0xd43fa4a8983e2 0x72c0e8872e8feb 0xb1c1f188348e5f) (w 0x18842e882510426 0x12a41ac5d30c46 0x174a025c3a3003a 0xefc37a43a38b02)) (q (w 0x1d642f346f58a52 0x2cf439f85a0953b 0x2a961df8804953f 0x13ca553c3bf09c9) (w 0x16dc5764aa982be 0x2abe1d985969557 0x2012558c22b0b41 0xea449d4ab58a02))))))) (q (q (q (q (q (q (w 0x202457143b38766 0x304a567c54d15b6 0x138427184b90982 0x1dc44fa870f0936) (w 0x5ec3e785090c42 0x118c068880507d6 0x10f440188070ffa 0x118c06388250be6)) (q (w 0xfec1fe8ae30302 0xf6c1e68ba30b6a 0x15342cc880906b2 0x1f3a1e6c81307fe) (w 0x116c0c04ad382f6 0x275c12f8ad288b7 0x2db24ebc5b50b8e 0x2b4e0e582390b2e))) (q (q (w 0x269c11f81f304f5 0x1fec4eb80a315a6 0x6044d982b3019e 0xfac5a083b9082a) (w 0x25ec302848f100a 0x27dc51b845b0bd6 0xe241bd83cd06be 0x153440487ff070a)) (q (w 0x295c30940a386c2 0x25545678763026a 0x17cc05188010a52 0xf36409854d0bd6) (w 0xe341e684d71009 0x15dc5cd857f043a 0x20244d3823f03e6 0x2b4a1e6c0a30a9a)))) (q (q (q (w 0x72c11c8b6d0756 0x31406587f9079a 0x34c15682b3019e 0x2b8a1d5c54d0016) (w 0xf361e983590f0a 0x15343ff80a31012 0x181417882b688b7 0xf3c1af84570bd6)) (q (w 0xe0c01f803d08b6 0x20243ff83ab0302 0x2bbc1af43ab8a9a 0x20243ff845b879e) (w 0xc641c183cd0a9a 0x20243ff83ab1366 0x11921d5c0a30a9a 0x6021e6c38d0016))) (q (q (w 0xf323c2c38b08c2 0x6024ebc35f079e 0xe0c1e08acf88c6 0x28dc3c289d706a6) (w 0x1ffc2d483ab0be2 0xeae051854d1012 0x9ba1e0cacf07a5 0xf0457146a38d46)) (q (w 0x28c40483550706 0xf062a683ab037e 0x33c06584d70719 0x72c2cb49d78016) (w 0x6041c585c716f2 0x16bc051845713ae 0x6fc1e0835f146e 0x15343ff88090756))))) (q (q (q (q (w 0x15341d581bf07a6 0xd645a043ab8146 0x20243c28ae30783 0x2b8a3c2c3ab0a9a) (w 0x1e141e0854d079a 0xf061d580a31012 0x1b621e6c3590b8d 0x126c37684b90982)) (q (w 0x1d1c00d89f5177a 0x2b43c5842b0ba2 0xfe44078ae3087a 0xf341af83db07fa) (w 0xe342bf8a170066 0x1ffc40189df16f2 0x166440387fd1012 0x204c051880106c2))) (q (q (w 0x16cc5d1825d0b6a 0xf0426d854d0756 0x118c57143ab8f0a 0xf3626188448783) (w 0x130c42282ef0ff1 0x290406381350f5a 0x17cc571843d01a6 0x277c0c083c1104a)) (q (w 0xe0c1d68b9b1006 0xeac1aa83a906fe 0x153440487ff1026 0xd4c5a040a38146) (w 0x7fc11f43ab8b2e 0x17b406982ab0302 0x16a41d543ad8bd6 0x24ec2a6857d0436)))) (q (q (q (w 0x3b431c43ab8146 0xb9c17182810506 0x1dac35286bb04d6 0x8fc17e83070c26) (w 0x8040ff87f90fee 0x8840ec88070fe6 0x4d43d640ed9026 0xc440785c501da)) (q (w 0x24ec2bf85db09e2 0xbbc16b85f3057a 0x20243028ae31482 0x7441d682d50ffe) (w 0x3b62a680a30afa 0x184216ac50109c1 0xb543898937097a 0x1184402880307d6))) (q (q (w 0x3b40ff8181159e 0x17cc3028ae3087a 0x20240e883ad1026 0x24ec2bf854d0afa) (w 0xeac5d183b90146 0xb563b7818081db 0x28dc30443ab81a6 0x8ec1d583ad8bda)) (q (w 0x15f410d80ed134e 0xeae051893b0a9a 0xb5400582b309e1 0xeac2f842d58afa) (w 0x269c11c823b05aa 0x15342be821b01da 0xada076c0a31276 0xeae0e881fd0e5e)))))) (q (q (q (q (q (w 0xb562a680a305a9 0x8d417b82fb0d8d 0x9ac13782e300aa 0x174c3a986a50d76) (w 0x285c056878b050a 0xc1c15887f909e2 0xa3c1d587f705aa 0xec41db86090bda)) (q (w 0x1fcc409859706aa 0x7642bf8599100e 0x28c49d857d0436 0x91c0e8880f0b6a) (w 0x16bc0df85c704be 0x269216ac54d01da 0x20240698ae306aa 0x28e16a854d0146))) (q (q (w 0x28c2f68a371415 0x153407685af037e 0x3b61e8841a8147 0xbc417680890e91) (w 0x299429e42d584f6 0x15144b987808757 0xf6e1d885968783 0xfae25e84bf0f99)) (q (w 0x237c25cc4cf0f7d 0x12fc45f44c187d6 0xb2431a45a98f7a 0x18e63a385d08c0b) (w 0xbc417680cb0575 0x1b6626788128d8f 0x10d45e947138f5a 0x69c0d1878b0f9e)))) (q (q (q (w 0x1d4e05188108e5f 0x12323b5c21b04f5 0x584302476f822a 0x248a3c2c11d1372) (w 0x28021ebc35307ae 0xaa418e41138226 0x13ec2798a648fef 0x21ec213886c9013)) (q (w 0x248e09e87d6908b 0x18f24b9c08310d9 0x154a4ebc6e100f6 0xd0452045538686) (w 0x28060488c0c93bf 0xfc225cc4bd0971 0x84402543f1867e 0x84629587028097))) (q (q (w 0x1502381c0110fa5 0x149c40a45418a5e 0x20562948b148fa7 0xd12390c5290e41) (w 0x14ac4d443458a62 0x282e0078bdc9353 0xbca520c52f1699 0x6cc51a42f38a46)) (q (w 0x2b3e0078aea946b 0x2b8a569c9e31611 0xce42274ad593ca 0x2b5e19b8c0e889f) (w 0x1d7a3c1c5290f05 0x6bc118475f955a 0x128e1a084a28463 0x2fb2424c3531091))))) (q (q (q (q (w 0x156c5c04ae38a46 0x2b9e2ac8bde95cb 0x9324cdc55b1335 0x14bc56f424d8a5e) (w 0x1db6298876c8a5f 0x4a256fc523177d 0x16b2092c1250016 0x75c381412987a6)) (q (w 0x1c0e2908b4687a7 0x1aca293c5271099 0x148c4ba46b38a46 0x10ee291843a909b) (w 0x208a4bac52316e9 0x3c55148238a52 0x265604c89949547 0x212397c19d0e5d))) (q (q (w 0x1bca575c6330cae 0xd45c746f3911a 0x2c260358a6095db 0x15aa58ac4fb09e5) (w 0xac0f44b3b8a8a 0x1e2421487de83d3 0x2d360ec827a968f 0x3725aac03505e1)) (q (w 0x2e6c2cb40dd87ae 0x1af418143d78aee 0x7ec0da46bd8d02 0x25c0c0407380e6) (w 0x16bc0df85c696cb 0x241c2c0891496d3 0x240c2c0890e96d7 0x2de6008848c96eb)))) (q (q (q (w 0x240400680110e2d 0x26ae4d5857c9703 0x18c24abc5b712ad 0x29a6007863514d2) (w 0x16925c1c5f511b9 0xc044b64b8f877e 0x2eee08882ee976f 0x1f3a5dec4450bc1)) (q (w 0xf40914bbf834a 0x24042fa88fc97a7 0x1c5c2fa86f097b7 0x1bc65ed800d0022) (w 0x6d25eec2a307a5 0x10ac4664bdf8022 0x17d44884bed8f4e 0x2fde2fa887e97e3))) (q (q (w 0x184a603ca3b1021 0x59c34d4c098b02 0x2d8604b8b608d37 0x2f12606c23d0ee9) (w 0x2f161a1833f069e 0x3442f84c0f8eea 0x304e01f841c9823 0x2d6a614c45d0bd5)) (q (w 0x4e431e4c2b88ba 0x3bc31e41398276 0x30be0af84f4985b 0x9f2618c1f70aa1) (w 0x8041764c338112 0xbba61acbdd16a2 0x30de1588bd10076 0xec0fa8bdd05dd)))))))) (q (q (q (q (q (q (q (w 0x30ee213880e9873 0x12cc31883a9158d 0xdc5aa4ac7895e 0xdf61be841896ab) (w 0x13e261ec2850f15 0x45c1774c3f8772 0x2c5621e8b149883 0xbbc17881f717b9)) (q (w 0x1b363b986cc9887 0x70a3b9c36b1001 0x1c643974c458c02 0x2cb44cd8624988f) (w 0x25d43a387710996 0x8f46104c4992aa 0x313614c82e49897 0x313e008800d036d))) (q (q (w 0x314646381e310d9 0x26a4629c13d0fc5 0x15144724c55830e 0x314e0a78c5298af) (w 0x31660ec822104ed 0x316e07f80f10f7d 0x3176433822b10f1 0x36600280d90f95)) (q (w 0x317e38085031061 0x31860a2814f0f9d 0x21ba631c13f0fb1 0x316e62d87b501e6) (w 0x23c4008800d0dbd 0x319e1dc85a298cb 0x13ca321c6430c51 0x31a622e8acd158e)))) (q (q (q (w 0x31ae42680831295 0xb9a033c53100cd 0x4f45f74c6d81fe 0x31c63a484ae98df) (w 0x188a61ccc3905e1 0x1cac2f9863f0b82 0x31ce2a1854b0bda 0xc3c18880590465)) (q (w 0x41608282f098eb 0x31de159800705dd 0x171a003c749000d 0xb2c0e143fd87fa) (w 0x6da63cc55d041e 0x62263dc107021e 0x122c3034c7d8106 0x31fe2db8ab08c0f))) (q (q (w 0xd0c1a0835115a9 0x34c06584ae9903 0x1ce08980729907 0x9ea089c85909c9) (w 0x1d40c3485983e2 0x321e0028954990b 0x15b441c81e310dd 0xd541b0863515aa)) (q (w 0x22fc1c8841712b6 0x16042e88b2d0842 0x25c446d8567113e 0x321c3a380050f02) (w 0x151446e85430772 0x166c2d688d88723 0x166e1dc85430b6a 0x109c45f88491715))))) (q (q (q (q (w 0x212646d889f0842 0x2ffe2fa860117fd 0x3226312862704a6 0x2342645c50b0db5) (w 0x1dfc61a4c8d87a2 0x23542d7823b0c6a 0x17fc227477f9406 0x130246ac6cd0c4a)) (q (w 0x186c4bb8c35834e 0x2c1440b80bf11aa 0x166c468879d0a02 0x10c42168849086a) (w 0x150c46985d70ba6 0x281c46f858111b2 0x28344a787150f02 0x236c0028567167a))) (q (q (w 0x23562168bc88b37 0x131426585f517f1 0x13025e4c6170c26 0x174430c89770346) (w 0x144c46887e11092 0x150c4158c890a02 0x84c59e8a0d11b2 0x1e0450388d51792)) (q (w 0x160400289d9126e 0x234c2b388df11b6 0x1b6a424c59b113a 0x2ffc4bb84c50996) (w 0x212416382510386 0x166c46a8bc90426 0x1e044ec8a07126e 0x160441588d3113a)))) (q (q (q (w 0x166e00288df11b6 0x21262f98b231705 0x185a591c19d0981 0x10d43ce88df186a) (w 0x319a5fcc0051556 0x9e420d8bff8442 0x20f42f84c678122 0x107404586351366)) (q (w 0x8ac2b6888706c2 0x21541c885a304c6 0x22fc3ce85d318ce 0x10d450389710e82) (w 0x2aac3c08421084e 0x150c44f85b7000a 0x16042cd854511ba 0x1e721c8c8db11be))) (q (q (w 0x10d42cdc8bf18ce 0x8d2648c421191f 0x205c6464c9380aa 0x143c28586e0991b) (w 0x91c1108b68992b 0x326663a830f192f 0x324e1358c9304dd 0x2be44c989df17a1)) (q (w 0x327628088d09937 0x322a597c4cb165d 0x7445b44c8b8a1e 0x34c18782b70442) (w 0x327e2f685eb051e 0x436100810d05e1 0xe431a82b305d9 0x150c0fe857d04f6)))))) (q (q (q (q (q (w 0x1522650c39111ae 0x17d45fa4ca38e52 0x174c1ce83e308f2 0x16dc55f8ab90c46) (w 0x17d43008a4c88f3 0x2df60ff8b7c949b 0x20a61eb882904ed 0x9ac136802303d9)) (q (w 0x1fde0ad87f6994b 0x9aa5fac43117e9 0x32845c14b95972a 0x150c327857f0c26) (w 0x193e46f839111ae 0x32865e4842d0bb1 0x329e2bb876b07ad 0x328665085bf1791))) (q (q (w 0x18fa60fcc1f0a6d 0xa4446e8c730656 0x76417189e7051e 0x1cac2bf858d0aee) (w 0x150c41585471942 0x1dc431486bb11ae 0x237c64387470ec6 0x2274469839111b6)) (q (w 0x109c6474ca9800a 0x32a42db8abf0842 0x1e043a0864f10de 0x236c64387470ec6) (w 0x29344294c8f800a 0x329411082230b5e 0x162c2c68c8b0d22 0x328465487290e56)))) (q (q (q (w 0x150c41588d90a8e 0x1d1c3b1878102ea 0x234c1c888df190e 0x215400288db113a) (w 0x2e542e94853991e 0x215442985b70456 0x150c3c08175191e 0x236c002839111ae)) (q (w 0x1762429cc870e8e 0x188c645860d0862 0x176619585c10c4e 0x189e17d82f70c7d) (w 0x2e56176803d0e91 0x323e0fe86450afa 0x2e562be8b9505e1 0x16d42ca89bd0c7d))) (q (q (w 0x76413582210b5e 0x5d46478855172a 0x1764313886f0f02 0x23642a387290e56) (w 0x227c41588d3113a 0x141c888d70a86 0x1dc43a388df11b6 0x2d2a2ecc853190e)) (q (w 0x18340e18ca99916 0x174c218832b0b1a 0x16dc55f84790b2a 0x1d1c3b888530bb2) (w 0x20ac469889d190e 0x237c46d80050722 0x2d2c2df86da88f3 0x237c4248615098a))))) (q (q (q (q (w 0x176644e88d31916 0x72c5b482210c85 0x15dc0ec85d916da 0x1d8c650857f0b16) (w 0x1ca442a8c870e8e 0x227446c8547181a 0x235c2a1889f11a6 0x237c46d80050722)) (q (w 0x18d22ecc479110e 0x215413582211846 0x15d41c481d918ce 0x15fc45f879d0aee) (w 0x174c2108427086a 0x1d1c3528741157e 0x16dc4aa86290f02 0x141c888d70a86))) (q (q (w 0x185623c888711b6 0x21bc2e985c10c4d 0x234c2bb8b950afe 0x235c2a1889f1056) (w 0x214e46f88db0722 0x1a841358c971925 0x321c3a3885303b2 0x303439588550d2e)) (q (w 0x185446c85470bb2 0x150c44f8479110e 0x2f2223cc0050722 0x182c5a545d991aa) (w 0x172c2e78c8b0a6e 0x151c39485d90b16 0x141c888d3113a 0x1c6423c88df11b6)))) (q (q (q (w 0x176664387630e8e 0x17b42c585f31951 0x15241478bf90e52 0x7644f382e311ba) (w 0x234c44e88871052 0x237c1c888d70a86 0x1aec46d85b70b32 0x21bc00285d90c52)) (q (w 0x185664387630c9e 0xeaa350cbf911b5 0x18d441687f702ce 0xa3c3ba831d046e) (w 0x18540f981ff05c6 0x1c6444f864f10de 0x15dc0ec88db0b9e 0x18a435d86a10afe))) (q (q (w 0x321c3b185d9000a 0xe4446b854308f2 0x1e7461a896e8757 0x21541408285149a) (w 0x1764350858d0756 0x141c8882b11a6 0x1d8c23c88df11b6 0x31cc5c143ab990e)) (q (w 0x3264311828f0532 0xbdc31382510b82 0x221c314886f0c92 0x234c1308c0d191e) (w 0x235c2a1889f1056 0x1dc446f88db000a 0x11e41d58213190e 0x151c395869711b2))))))) (q (q (q (q (q (q (w 0x132c30845d98722 0x165464485cb1916 0x221c535877e8c2b 0xb1c17f87bf0c2a) (w 0x189c526863f10de 0x1cac2ec88550502 0x227446c85470e52 0xe442a1882b11a6)) (q (w 0x1dc43b188df11b6 0x11e41d58213190e 0x2aac5c28c908bb3 0x1e043a088db0b6e) (w 0x9441f04615800a 0x18345a586231916 0x18421f0c2130b16 0xa045268b4b0a6a))) (q (q (w 0xf84555861510aa 0x234c44e85d90b6e 0x236c00283911056 0x1dc43b1874711be) (w 0x11e41d58213190e 0xeae0d387be8723 0x221c2f98c9f1705 0x1f840af8b7288f3)) (q (w 0x13ec280851311a2 0x1074048879c8bb3 0x10da306c421086a 0x1f8221bc8dd1706) (w 0x1bc20d464f82be 0x4dc646406f8b62 0x1a5e1dc85ab063e 0x9bc350c06b0839)))) (q (q (q (w 0x2a4a3bfc1d90ae6 0x22c50e47bf88c6 0x24dc23c86128fef 0x11e631489d90c92) (w 0x16045b381e90ad5 0x285c048838c83d3 0xe3613d8b9b0afa 0x144c468885f0fc1)) (q (w 0x18d4414c4fb0a02 0x29ae28180de90a7 0x1d543b18a390755 0x237c1c88b83086e) (w 0x53c0cb88028757 0xee4468811315c2 0x9e45a08b8b0442 0x214c0028091062a))) (q (q (w 0x36a089c38d03fe 0x25d459e84790c16 0x237c0028113117e 0xeac0ff8853060e) (w 0xe3444f8c8f10de 0xcb40d287e081b7 0x25d43078c48832f 0x44c06d88bf05f6)) (q (w 0x20ac44e8853032e 0xeac0ff88df000a 0xe3444f8c8f10de 0x109c63388be81b7) (w 0x281c3a08abf0842 0x36c46c85b70f02 0x1d042d04113800a 0x16dc1108a9e832f))))) (q (q (q (q (w 0x221c60688d90eea 0x141c8889f0226 0xd8430688be8227 0x25c42eb8b67084e) (w 0x1e042c08391140e 0x14f218ac8df000a 0x20a429e438d8a02 0x15d42bb803f0c6a)) (q (w 0x19b42eb84370afe 0x2cf44a78a070eae 0x237c00283910f02 0x10d444f8c8f10de) (w 0xc5446b81130f3a 0x210446c8c0d110e 0x227c089879d086a 0x44e18a88d7000a))) (q (q (w 0x21bc14781fd05d9 0x2cf43ab84370bc6 0x2e0c60688870757 0xe4444f854d11ba) (w 0x44e08988df000a 0x109c21a87410b35 0x16dc42087810842 0x44e002811311b2)) (q (w 0x235a23cc3d11639 0x37a089c113062a 0x2df418ac6351052 0x285c4d5459b800a) (w 0x7fc18a4775994e 0x1d5c21b859b0eea 0x21bc3ce8435167a 0x141c88c8f01b6)))) (q (q (q (w 0x227c606888711be 0x23745c183aa81b7 0x303444380db0a9a 0x237c0028391113e) (w 0xc5631e8c9481b7 0x26440180df01f6 0xeae41588d3113a 0x166e31e86e706ed)) (q (w 0xeac45f840f0052 0x21bc17182e70172 0x9e40ec81fd00d6 0x162c02e822104ee) (w 0x2c3c2d085cf07c2 0x272c3a08a0d0c2a 0x1e0459e86bb140e 0x36c46c85b70c52))) (q (q (w 0xe4441588d3113a 0x159c08988df000a 0x41425c89a281b7 0x25c04886350f3a) (w 0x10da082c8df000a 0x18d406f886f1052 0x1d5c04b81050c1a 0xd844a7866d167a)) (q (w 0x15ac0ec827b16ce 0x1604002878112e2 0x36c46b839111be 0xbdc34881e8820b) (w 0x184c2628ae50dc2 0x2cb41b2899b12ee 0x8f44438105117e 0x15ac0ec820d04ee)))))) (q (q (q (q (q (w 0x25c449b88d516ce 0x22743c089d9140e 0x141c8882b11a6 0x235c2c0811304c2) (w 0x1852082c8df01b6 0x160408288d91312 0x237c00280db11ae 0xbdc2628ae481b7)) (q (w 0x10c44cd86130c22 0x15fc10585d70ba6 0x2e542bb83d710de 0x237c44f882b113a) (w 0x2b40d3804e820b 0x10d42bf879d0aea 0x97c2ea85d30842 0x16bc5b485b50396))) (q (q (w 0x9ac137822100d6 0x18a4352810503b2 0x276449b8781140e 0x13e00280db10aa) (w 0x162c57284c50a6d 0x2b62eb85d51732 0x10842da869700dd 0x22742ec80ad0c42)) (q (w 0x281c31486a51056 0x24dc50680450f02 0xa4c4a7866d13b2 0x221c46e8b830bc6) (w 0x1459e8757086e 0xe4446f80db10aa 0x2b42858ae680df 0x22fc21385d70baa)))) (q (q (q (w 0x20ac44e829300de 0x276449b8781140e 0x23742f1894f0cda 0x2e0c0028b3d0eae) (w 0x2b2037c39111be 0x234428086250582 0x22743bf8a6d0842 0x28343c08a071056)) (q (w 0x1ac2b9894f0cda 0x21bc17681d904de 0x23742f1828f00de 0x2e0c1c88b3d0eae) (w 0x237c4ec89370a9a 0x215400286290d4a 0x67c40140ad81b6 0x1e4041879d020b))) (q (q (w 0x76413780ad117e 0xa3c037886f05da 0x153446e8b830bc6 0x1a9446f8391009e) (w 0x215459e87570c52 0x2342027c00501b6 0x142d683d11436 0x300464e8b4a80df)) (q (w 0x165431f40ad9706 0x307c2ec8c95110e 0x1bc2da85d10b16 0x237c41588d3113a) (w 0x2cf45068781140e 0x1be002894f0cda 0x18d44148add0c41 0x10b421887f7015a))))) (q (q (q (q (w 0x227403784210b9a 0x283446f882b11a6 0xa041418005167a 0x36c42a82850f3a) (w 0x1acc041810480df 0x17441a98b7a815b 0x16b412e85b50b8e 0x109c05683b90b66)) (q (w 0x281c44f806f117e 0x1e7400287811396 0x36c42a804f050a 0x13142658ae480df) (w 0x172c3098611057e 0xb04547844c815b 0x2d2c31185010a16 0x2f942f180c1015a))) (q (q (w 0x1bc2a688dd1706 0x24dc02782830502 0x2cf44ec8757141a 0xe4441588d3113a) (w 0x36c42a88df000a 0x1b242628976809f 0x175c2e984311336 0x1b22037c58111aa)) (q (w 0x2c92060c4c50996 0x1b24443828f076a 0x2e0c2ff88490bda 0x98c06089770be6) (w 0x20ac469889d00de 0x237c2c088d5000a 0x78c43781dd03ca 0x1aca082c0db10aa)))) (q (q (q (w 0x16d413385ad0772 0x4142138b2d0bae 0x272c4b88b670ad6 0x18a43c08649140e) (w 0x36c42a80050722 0x1b82082c8df0b02 0x41446b41138c4e 0x175c213806e820b)) (q (w 0x2aec592406f8b02 0x25dc2ff86c90862 0xb1c18740c18182 0x13141588ae5110e) (w 0x25dc30982ed015a 0x30459683651336 0x774437806f04c6 0x15ac0ec81e303ca))) (q (q (w 0x24dc33688d516ce 0x253c3248a0712e2 0x2274314878113b2 0x141c8882b11a6) (w 0x237c2c080db10aa 0x13c46b81050aa2 0x22fc4ad8634809f 0x2342037c421084e)) (q (w 0x307c28085130c9e 0x308c18f806f1556 0x168444383b90442 0x28343368c7f161e) (w 0x1e0459e894f0e82 0x237c00283910b6e 0x2362037c0db10aa 0x9ea027c06f009e))))))))) (q (q (q (q (q (q (q (q (w 0x2d54524406f812e 0x3061e8895a815b 0x18aa027c04f11b5 0x4f43f040db8296) (w 0x7762db8a9e820b 0x7962f88a3708c9 0x1f84289842901bd 0x82e0358ba083d3)) (q (w 0xe32131cc8b0385 0x144c06f438d886a 0x18aa1c8c005086a 0xe6c51943ab81f6) (w 0x14423e80b10042 0x14ec29e862507ce 0x5e40bb8187030a 0x19c4323866d0ee2))) (q (q (w 0x144c18886cb12ca 0x146292832d027a 0x14940a785011769 0x5de28183f48163) (w 0x18da0bcc29903f1 0x10d406f43b58652 0xbec0ed82e287c3 0x9c40bf82e887cf)) (q (w 0x36e0a380da886f 0xcac0f081db0c6e 0x258418780a5086e 0x18a432486bb0d4a) (w 0xeae07b83aa8aef 0x8a40f081db15b1 0x132c29b45cd8446 0x183628086248bb3)))) (q (q (q (w 0x266a30ac22b0d85 0x1a242a3464f8506 0x17e42f146718c6e 0x17e639481c30a8e) (w 0x1a4603f807b0c75 0x200a34bc0d3056d 0x8ac18746c398b6 0xd9421284088d97)) (q (w 0xd9637786e10792 0x191417687f50e91 0x15140ee440983fa 0x1dfe5ae8b2a8eeb) (w 0x151459e873f0b49 0x20ae04189a89053 0xbc20f7c1ef0d8d 0x9c40c481d901d2))) (q (q (w 0x214e2fa87ee9093 0xa8242ac445148d 0x140447646af8d5e 0x256e362883090df) (w 0x14f425e8429119d 0x19bc0a949658a76 0x266413841538c66 0xce4250466f8312)) (q (w 0x9ec0004989866a 0x99e03581d904ce 0x1abe0d880bd0d5d 0x10624ccc0971529) (w 0x8f46194a1b86c2 0x2a3e04b827c9493 0x259429d84bd0f51 0x1fc45a38ac892cb))))) (q (q (q (q (w 0x1e924b2c9650a26 0x27f64fe879b084e 0x244a549c13f15e9 0x14f429d8435097a) (w 0x2a7e17c88ce952b 0x140455dc4291181 0x1fe2564c53b0a7e 0x3d43d6497392e6)) (q (w 0x31f256ec49318b6 0x75c6274ae181e6 0x1c5424b84e295eb 0xf7403f89d6892f) (w 0x1394612844b08da 0x1141cd867f09c6 0x2cf406f862915fe 0x2caa225c13f0a06))) (q (q (w 0x125e57f894f092e 0x23f24ebc5031525 0x6d41764a9393ca 0x2dce280879e96bb) (w 0x23a25bdc48f0d69 0x1b825c1c7ed027e 0x125a286c5110a1a 0x1a8c12c4497829e)) (q (w 0x268458c451183c6 0x7dc36346a3851e 0x15742ac86109343 0x2f2661886c6972b) (w 0x2fe646880ff10e1 0x3092618c1491465 0xf942e14c338c8e 0x15d21f2c6210c4a)))) (q (q (q (w 0x13922e1c343067a 0x2cf406f804507ba 0x53c4334c3589fe 0x313e0ae87049893) (w 0x243a639c1b916b9 0xa2464a4a4b9496 0x323602d83c69913 0x1762080c6630201)) (q (w 0xdac2b745d9884a 0x323e155831c8cc7 0x324646485b71195 0x324e00680110dd5) (w 0x20fc47b88b312d9 0x325e28088e692db 0x326618d828f05d1 0x28ca27bc43d09ed))) (q (q (w 0x8ac18b44418882 0x20562818814862f 0x32760a683c309cd 0x1faa64fc1e31675) (w 0x6744084ca18346 0x32ae0d187d89953 0x31520f4c1e90f39 0x222446088050106)) (q (w 0x224c6048896995b 0x273c6124caf911e 0x30f440749cf8a06 0x19fc1378187187b) (w 0x2cfc5a34cb18d4a 0x30946564cb392be 0x224c115890a984b 0x7a60f488be996b)))))) (q (q (q (q (q (w 0x2dfe0888b7f1775 0x32de44280830ff5 0x32e646582850f35 0x3154612cc250fb1) (w 0x1f841c8879c9977 0x4144434cbd91b6 0x32fe19f81c4820b 0x1f043db882b0f59)) (q (w 0x344184cc18f7a 0x32c5e940118022 0x324e47c8c9297a7 0x233a661c2f91195) (w 0x1e7a662c7bd099e 0x462663c7951056 0x175c137858d035a 0x20ac4744119850a))) (q (q (w 0x53c44b4cc99126 0x238c0084ccb91da 0x333626788968023 0x28ac6628cc11056) (w 0x1ea426787869983 0x14ec29e8cc50852 0x19fc32c812e999f 0x19d412e8ba2825f)) (q (w 0x19d60d2878684bb 0x2e8e3fd8cb71849 0x1eda612ca6515fd 0x6943cf4ccd999a) (w 0x334e0798b1899a3 0x1f7a66ac5130fe1 0x144c3f64cd78a26 0x336e2808cce99b3)))) (q (q (q (w 0x32163ce8c851005 0x4dc0af81871009 0x1946328881299bb 0x220444b82c31889) (w 0x61c4d480ef103a 0x24ba622c55d0312 0x14ec29e8cc5084e 0x1e7a670c95d19bf)) (q (w 0x9ba671c8c100f2 0x23a43cf8ce3050a 0x232c51888c699c7 0x33963de88cf0f36) (w 0x1ec03f81470629 0x232c4a98b2b0862 0x339e44c88271186 0x276459587071641))) (q (q (w 0x1c1c4cf4b2181e6 0x26ba4cfc9d912a6 0x17243084ce987a2 0x276449b8b4b19d7) (w 0x257c210899e99db 0x2c865988b20933f 0x2cc612a89fd1299 0x325c474828512ad)) (q (w 0x2c824abc50116e6 0xbe44604b21897e 0x267c07984bf0d8a 0x2c8607984bf1642) (w 0xbc41768bd30af9 0x2cda5e9c1f70a9a 0x33be27a84f90bd2 0x283a5e4c1cd1791))))) (q (q (q (q (w 0xf5c5b189bb05d6 0x33c622e89e50a9a 0xbc4259803f13d1 0x6144a48cde99e7) (w 0x33d6277813709f6 0x2d44679811f0e91 0x33d667a84f899ef 0x320467ccc4116b9)) (q (w 0x6e267dc45d1782 0x33f6159845d1782 0x33ea67fc97d15a9 0x136267dcc8119fa) (w 0x33ec67b4cfd92fa 0x984027845d1902 0x2c840274cf79642 0x34063a482f099f7))) (q (q (w 0x11740fb8bc105da 0x45c65f8cf49a07 0x340c67980e9023e 0x33ec65fc45d1902) (w 0x122267bc12d19ee 0x122603a8435050a 0x32041028d0116a1 0x11741e88b5319e2)) (q (w 0x45c0dd85c499e3 0x2f0458d83850eca 0x30ac3a48a0e9783 0x1c9c56a897d1376) (w 0x33c46408bc119f7 0x1822678c45d13ca 0x31dc0dd4485890a 0x25ec5a98b37090a)))) (q (q (q (w 0x2f0467d845d07a2 0x279467881cd1902 0x98467b804f08ba 0x213446d44859642) (w 0x140441589290e32 0x23464688887117e 0x19fc5d1877d1959 0x140463549e58e4a)) (q (w 0x1bcc280874e9747 0x279466f474f8022 0xa1466449e594ca 0x19fc1378bc1998e) (w 0x339429f87250d4a 0x32b2663c25513fa 0x19fc3878cbb17fa 0x279466f87250e32))) (q (q (w 0x2c45154bfd94ca 0x6944fe8b31199a 0x28ac56440b193ca 0x27966678cdb16e6) (w 0x14040a784cf1409 0x4600886f31702 0x69412a894b13c9 0x6d2379c2ef01d2)) (q (w 0x17a41eb894b8402 0x23442308c810de6 0x121421e8bfd1642 0x15cc25946f3825a) (w 0x33f2564c2f10ae7 0x12cc2578ac906fe 0x4b437980b101d2 0x1bce590848511a2))))))) (q (q (q (q (q (q (w 0x225c4498c4512ed 0x331c0a78213111e 0x33040c38ce304de 0xbc4352867f03b2) (w 0x9544f280e90e4a 0x440d282470162 0x2c2008c12d17fa 0x10f467980b181d2)) (q (w 0x9845a882a70022 0x2c8424288d1025a 0x12a42be40118de6 0x2c417842a78bd2) (w 0x2f0465c46f383ee 0x1c94352867f04de 0x2ff40d2825513ca 0xbc467981d9087a))) (q (q (w 0x44058c6f30162 0x1214590812d11a2 0x12164ab853a8023 0x28ac497838d0f51) (w 0x1d92379c12d099e 0xbac153857b155e 0x45c08f838516ba 0xa9c0dc8b50854f)) (q (w 0x98408f81171902 0xa9e5908011009e 0x17a42bdc5c50961 0x159c58d83851486) (w 0x104c49c841c91a3 0x8141c38b551036 0x18c417782f111a2 0x4b4130804f054e)))) (q (q (q (w 0x1212008c0111642 0xdc50542a78de6 0x1e7c0a78794890b 0x1bce0c4818500ea) (w 0x255e08f81170389 0x3204590804f0022 0x13661ac84d89593 0xbc415981f50369)) (q (w 0x32040088ac905de 0x326c62081ba8023 0x2b261588c37009e 0x2d7608b811f0375) (w 0x465908ac90021 0x20c43828ba30dd5 0x144c09e8a1e9747 0x2f062138cd8943f))) (q (q (w 0x211c47f80510fe1 0x23a25fec8971176 0x10d403a88931352 0x257429d853f16e6) (w 0x254661281a512a2 0x335a612cafd1221 0x311629d853f084e 0x15ea21dc0830875)) (q (w 0x1fa22bdc3851486 0x221264dc853128a 0x32b6661842719ce 0xcfc0e481c70e9d) (w 0xe141668af10772 0x14ec29f8421195a 0x1d3e38b895d099e 0xe1460183db0839))))) (q (q (q (q (w 0x19bc0358083119e 0x14fa1edc2611496 0x32b64ae853b195a 0x290c2e289df0ec9) (w 0x32e61eb8567070a 0xf6c65c84cf1959 0x1d3c2a983d703b2 0x33a44ad43db81d2)) (q (w 0x154438b84cf195a 0x1dd4489474f84c2 0x2454484890f1496 0xa9e0d282a68eeb) (w 0x1074254880909e6 0x1ac09b866d12b7 0x2cac4a7842109f6 0x32b44af8aff12a6))) (q (q (w 0xf6c3a78775099e 0x9840748117023e 0xf6e590804f0022 0x1b9c28b839306ed) (w 0x4f414484f50fe2 0x103c07788ed026e 0x6c0c4882b030e 0xee439287190cfe)) (q (w 0x20c213843b0a7e 0xdde42389011176 0x2bc4476814f14b5 0x10f425884811272) (w 0xddc4678b1b070a 0xdde2b38631025a 0x61c66f80ef1911 0x6c33f87190312)))) (q (q (q (w 0x20c213840f0df2 0x12c41b08385198a 0x244c1bb84b5099a 0x225c45d884711fe) (w 0x10944f74377825a 0x23dc465850b0c56 0x20ae1f188b3107e 0x230c41388990629)) (q (w 0xc5641584270862 0x20ae4ae853b0a7e 0x296e17882010c09 0x33c644c1a51011) (w 0x14fc4fe82ef01a6 0x296c4ae8cbb8a76 0x13c1ed8377099e 0x82423443779642))) (q (q (w 0x12c4240893915e2 0x4b41bb8b1b070a 0xf6c590804f0022 0x9c402c81868413) (w 0x1c94352867f06ef 0x20ac03d8a5b1976 0xf6c65680eb01de 0x154c1eb81d91642)) (q (w 0x15ea415c0110412 0x1bdc138457b8ace 0x292c041842706c2 0x133c4978cc50962) (w 0x7642bd882b096a 0x984104855307ae 0x2c840278011025a 0x1a941bb420987b6)))))) (q (q (q (q (q (w 0x1ec4a786290c8e 0x3bc18a8a9106ef 0x32b44af8aff01d6 0x250c6098a8a8def) (w 0x3054177482b85e2 0x13ec4a8882b1072 0x1bdc4af8aff0842 0x98410483db0022)) (q (w 0xbc401f8a8a9057 0x12d425784b11072 0x13c1ed82091056 0x8260088b2104c2) (w 0x32b21edc1cd1341 0x256a37bc6f701d2 0x6143a7806b026e 0xf6c07481170312))) (q (q (w 0x1d3e27d80110412 0x13cc4048b69054d 0x2a2c0678839047e 0x19b427d874f05de) (w 0x253c57f84210c8e 0x7d402786f712be 0x72c0e68b210d8e 0x4410483db1792)) (q (w 0x8fc5b441f584c2 0x7d42678775054f 0x8240e58bc907b6 0x25320fac01104c2) (w 0x236c45f8083084e 0x1b1e0da83d68413 0x45c08f8bc516ba 0x5ac19f8cf48def)))) (q (q (q (w 0x69418e89df036a 0x1bdc2a983d705d6 0x3a45988117023e 0x80431881b48def) (w 0x80617782af05e2 0x244a3a7c5610ae9 0x1bdc1004775984a 0x2c8400881f5009e)) (q (w 0x2d7465c46f7825a 0x804027482b809e 0x7d459086f71056 0x1d245568ba28403) (w 0x2d440748be901d2 0x3a4104811f022e 0x82613082011642 0x69407582f919ad))) (q (q (w 0x2bfc1bb89fd062a 0x764102801712be 0x804104826105e2 0x1e9453889448413) (w 0x23c218ac7a912d2 0x2e045ee86f112ee 0x6da151c2a31926 0x4dc20e831f067a)) (q (w 0x254c595842100d6 0xdde074811f12be 0xddc17884850409 0x2d4415782a303a6) (w 0x9841008209009e 0x8060fa80111642 0x694661895d1889 0xfb44ab42099662))))) (q (q (q (q (w 0x73c0e581f71886 0x30e415786048547 0x824074837785de 0x80459081cf0396) (w 0x12a4644420983ea 0x1ac03a841d062a 0x254c2108763026e 0x257c57f89551656)) (q (w 0xa8c104837701d2 0x8040e581cf009e 0x460fa80111642 0x103c1ee805b1465) (w 0x61c25883610822 0x20c07480eb01de 0x131c25a8cc5153e 0x22ec09684c1099a))) (q (q (w 0x3be26788ff108e 0x1c5a0fac3850961 0x1c5a08fc11f022e 0x12bc2588839070e) (w 0x191c0b780ef023e 0x12d426784c1129e 0x2f7a008c12d0022 0x2302077c1d7001a)) (q (w 0x6140418cb7029e 0x160442d411f8312 0x82619f89848403 0x18e2151c3851586) (w 0x25dc4ba89550c32 0x29321bbc4270b02 0x26f455c86210656 0x1cf45038a0d18fe)))) (q (q (q (w 0x14ec38c871f0e36 0x2fd40ee44858b6e 0x1214287850b12be 0x176c051880d0456) (w 0x204c40387f30ffa 0x70a051c567101e 0x322c57286230656 0xbfc218850b0ee2)) (q (w 0x257c57f89550602 0x1fcc3fe8a3b15fa 0x121640984cf100e 0x322c302c2810385) (w 0x10c43a383010746 0x255442d86010c32 0x16044bb895f15fe 0x121440880a31016))) (q (q (w 0x133c40387f30ffa 0x14da051c80f1026 0x12164a7866d19da 0x28e00880a30ff5) (w 0xc6c17780c9036d 0xac429bcc37063a 0x92c65246218ffe 0x70c311868f0502)) (q (w 0x10c42858c8b15ca 0xc0417f86a50ee2 0x18a44aa895f15fe 0x203c4098a3b15fa) (w 0x1ff409682db0e26 0x188440888070fe6 0x4b62b380110146 0x203c4098a3b12ed)))))))) (q (q (q (q (q (q (w 0x2044096880b0db2 0x4600880a30c42 0x1e1c50f81a50f55 0xa1402140a38912) (w 0xa9a021c0751346 0xa3c028412d8a9a 0x7440d283ad0f56 0x7640218787025a)) (q (w 0x1f0c130854d07ae 0x1f243db87b90f5e 0x4b405187c6825b 0x28e00887c90f6e) (w 0x2f4c5098cbf0161 0x19d2058c1f70a9a 0x1eac05887c70912 0x7dc176828f00a2))) (q (q (w 0x1ee43d787c30146 0x28e00887b70f92 0x2634640854d0d8d 0x1443f640b1821a) (w 0x224c459883f11ee 0xa3c0ec8043025b 0x1d45e682ef05e2 0x1e5450f87a48087)) (q (w 0x68c02187a30f12 0x28c0d380a30162 0x69c4cf8b308163 0xbc4088804f01d2) (w 0x28e05180b103ee 0x107a058c1051909 0x4fc44441058412 0x16dc2fc41f78fb2)))) (q (q (q (w 0xc0c0de8595052a 0x162c2c68c8b0d7e 0x1d8c3b887570c22 0x2bf44aa8b3d090a) (w 0x1f243e587cd0bea 0x1f0c3d787b90f6e 0x159c05181a30413 0x1212153c2db0022)) (q (w 0x1e243d28a710a26 0x335457f42ed8086 0x82415381a705da 0xb6c00885670146) (w 0x82603a88488147 0x8a405b80270231 0x8240c3895304de 0xb6c03a8435050a))) (q (q (w 0x191c4aa87470ace 0x19d431486a5129e 0x1f243db87b90f9a 0x1dfc02841198022) (w 0x1edc08c87ab027a 0x443e187af0f72 0xa9e6408c728233 0xbb608c898d021a)) (q (w 0x244c66a83e10f51 0x13416981348603 0x12c4641837f0576 0x12f402781111776) (w 0x68c25a810d0602 0xbb41ed80a30232 0x2ff409e877e809b 0x132051c8970fe2))))) (q (q (q (q (w 0x29d2026c119034e 0x1d1c3e481198b02 0x1f343c387c512aa 0x34c54542bb8022) (w 0x12c425782f1007e 0xaea169c1111776 0x1e22176c04d0346 0xbb40218aff0a26)) (q (w 0xbc401f82048087 0x13c08882058962 0x2d441478bfd097a 0x8645bf43db896a) (w 0x44425782f108aa 0x13c25e80a287c3 0x10c25a83db07c2 0x13415d826105da))) (q (q (w 0x2c425e83008147 0x10c25a82d30346 0x984051894f0c8e 0x142021c04d0576) (w 0x1ebc3e187ab0d46 0x253c32381a50f72 0x69c02180110f6e 0x1443f440438086)) (q (w 0x223c41b88ab11de 0x242c5f8818c809b 0x255462340a39222 0x2c600887ad101e) (w 0x69c3ca40438086 0x2c643be87e28577 0xbb600887cc85a7 0x255438c8c450a35)))) (q (q (q (w 0xf862db8b4a87b7 0xbb40d181a70601 0x82466e8a2085db 0x1c6433a8075071a) (w 0x1a944a7864712aa 0x443e480430c52 0x2b241f58afe8413 0xf4416644858086)) (q (w 0x108426087c719be 0x2bfc1f087c10e32 0x17d4225895501be 0x1eac28984850f96) (w 0x1f0c17687c90412 0x82600887b90f5e 0x25543a381190ce9 0x121600887c90f8a))) (q (q (w 0x150c1f5872d0ad5 0x7640e683ad1592 0xfae1588bd117f6 0x16d43e38a5f19bd) (w 0x2d2c1f087c10e32 0x15442fa844b12aa 0x1eac28983eb0f96 0x1f143e48581090a)) (q (w 0xbb402182610412 0x443dc87af0f86 0x2f4464081b48023 0x280c5e28c728413) (w 0xfae0218011021a 0x1c04391851316ed 0x25543b886eb0dc6 0x280c10481a307d6)))))) (q (q (q (q (q (w 0x10c1768011021a 0x1c644b281e8821b 0x6dc2d941e992aa 0xc5421a8cd88413) (w 0x25543b18aff12be 0xfac25e8cbc87d7 0x280c61b82a6890b 0x44425a8204854f)) (q (w 0xa9c0d1848507d6 0x10c1768011021a 0x68c008420584c2 0x2dfc24381348913) (w 0x12d417884af0432 0x122424283eb0222 0x4408682a7040a 0x440d3804305da))) (q (q (w 0x10e0cc80118162 0x31ca058c33f18e5 0x2c60588417067a 0x2a12086c513168d) (w 0x12fc46d41118b6e 0x10d43f642058f92 0x2ae447442a78f12 0x257c59f82a685db)) (q (w 0x1eac25f87e0890f 0x146e26084868913 0x224c44b82850221 0x4463db87951122) (w 0x28ac0bb81c10f1d 0x133c08c87868bf3 0x2bfc6748a648c43 0x252c17846399966)))) (q (q (q (w 0x18e233acb17023a 0x19d4260854d04c2 0x18e60218c810022 0x4746798ad118e5) (w 0x1a8e02184868ceb 0x2ba421e828f0bf1 0x130408e867505de 0x1a8c25a8a27199a)) (q (w 0x32040088b170c72 0x35c05845f98086 0x444af842113fa 0x1e3a058c011162e) (w 0x234451589e512ce 0x4741778ae9051e 0x12d45138ccd0982 0x2c602180110162))) (q (q (w 0x28ac3c781c107e9 0x29940888487144e 0x2b54147843d08ba 0x1c9c08e89bb05de) (w 0x10c2fc80b10a36 0x320c16440b18022 0x12d4260811d05de 0x10c0088bd9090e)) (q (w 0x24b4310892e81af 0x281c02183eb0602 0x67c05880d70f02 0x10e008819d0022) (w 0x2d92058c25f07f9 0x6b463c40d78132 0x70616d8adc8223 0x96212fc4930f09))))) (q (q (q (q (w 0x14a452742598a5a 0x5de28f81768593 0x24c216dc52b1939 0x148c59743018196) (w 0x1e005800687d7 0x2f8a1c6c51f0719 0x6c42e643fd835e 0x14ae2968ae08a37)) (q (w 0x2ed2296caad1831 0x148c63545258a4a 0x17e60d88ad88b9b 0xbe2310c51f13ad) (w 0x148454a42f98a62 0x19d628f89ce8c73 0x2592298c5310cf9 0x147c22545218a42))) (q (q (w 0x147e0098a688897 0x1762003c013000d 0x14a455345d98a46 0xd9629183648a53) (w 0x121a291c4290819 0x674260819f0332 0x28c482467d8022 0x10d418a46a39226)) (q (w 0x120c1ac8bce862b 0x6d2233c3d508ce 0xbc417782af16aa 0x26e4249851f023a) (w 0x594339825e8907 0xabc241811d031e 0x4408e82f105de 0x4744c9867d0086)))) (w 0x4600880430cfa 0x1e7c476811911d1 0x4391ca 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11677712430),(2,95),(3,134156727279763),(4,14794586003383372562438),(6,1026919682631073927),(8,12281692207),(10,80274013601808),(13,3383631),(15,2892111),(33,13577839586020957044783),(34,3416411),(35,2842967),(36,968388282987126926),(37,1188999232510689289),(38,8486340029205837135903),(39,1753174),(40,30225580726323327115976733),(47,12215115830),(48,986391133402873998),(49,16309330098),(51,2914918868503522131982),(52,111611974123661),(55,113811198886023),(57,873801144329429151),(71,1089992620221554834),(79,510089935692546074918104727686),(80,986404327542382734),(81,111834567592393714858516530),(82,1414162722278776874),(83,66196621656182437750923407),(85,1089990971155439762),(86,12282355847),(88,1941645),(96,1058466322915647623),(107,932341339932188702),(108,1089954680828477532),(109,117570471193471488694116358),(110,579425459663930110100766834822),(111,6308986960),(118,1058466322915647630),(119,1026919682631073959),(128,118477903405421912725274630),(129,1040450824827379878),(130,8412692695292820635790),(133,8523422700980246069390),(134,927827294809727057),(136,1819518574713471015),(137,20106601885204116591857456178595725346),(143,5801308950768048777618013661945878),(146,963870386419859607),(148,8707921672962785788108),(150,837755300114481183),(151,8782516118010110126727959729545230),(156,123615100178952994481725446),(169,1825580289944514897476308764278790),(170,1040455769877831815),(182,56524034363536096271450254),(183,3514703),(185,571996609764109550677930729494),(186,3481903),(187,1558295504352665629),(188,4243174508307478405146),(192,86871217586206),(193,1950085030084952078),(198,13651113095330943262770),(203,1914089222441812010),(213,9798991907),(218,106663836270726),(219,106664104706182),(220,106664641577094),(221,15234908294),(223,129207784546474),(224,711652309847171095),(225,14905419600110310195234),(226,106663970488454),(227,106664238923910),(228,106664775794822),(235,107214464712872),(238,508965588342390826),(242,8966135553199758000274),(244,963883580425109598),(245,10847144907794660253702),(246,10847144912192706764806),(247,8929061901823508865193),(250,1040450275608486038),(251,8043618171433854951451),(252,423371354281492506),(256,4464621029226762141752),(257,819750800968704134),(258,117657945636953),(259,1035927981128999046),(260,8670987639222969712774),(261,11744403471),(264,12765561280205473407007),(280,163425616307353245215308726278),(281,10994736874783114616842),(282,10994736881380184383498),(287,102266259734699),(288,128654538801323),(289,981902926938300506),(290,128655344124075),(294,3247018808625449869326),(298,927828394320977935),(300,12322888959833724805134),(301,128452353101016640017219596),(302,1094503917571096749),(305,247616118039010507887974088738),(307,51680335159311),(324,123615100291544634567647238),(334,14757656497436332810258),(335,11289920813158069854226),(336,11289920815357093109778),(337,69823878775441777262977166),(339,85771571306524),(347,837769598330101906),(348,1089971177462849682),(349,102264849514512),(353,122407096840658888262115334),(356,12322906976431257542726),(358,1040449725382910154),(360,423364206314962958),(361,86446239585475346231975958),(362,873798944769228945),(365,12765628834200420605963),(374,14020507339568072835132),(377,508966138500808783),(380,43433863667734),(384,12550594707),(394,113647956303813904561799249),(395,94904624852840169098043423),(418,1288072926217846801),(419,3416379),(420,842260551895662682),(421,14794739153262386675778),(434,555396320233986056471557229193251877568522),(436,1040450275608486035),(440,6107562015),(441,12027664488512367419398),(442,12027736546106405347334),(443,4464621029226762141775),(444,3800452647788931833870),(446,7674777890850203615367),(454,193521630535697),(455,1035941177416278150),(456,7583539217),(465,13577348635934797389872),(467,68916852324294334302339214),(469,117570471175457090184601610),(470,133605830852786),(473,1094503917571219657),(474,960671695881713977011655163933),(477,2028466290842674116885172300431366),(480,4243233078744483151910),(482,12175256455500821782538),(483,12175328513094859710474),(484,12175328519691929477130),(486,36574286111353832382849049),(489,1026919683100868776),(490,1053962723422486682),(491,127008760987814),(492,128657491869899),(493,113260167413848),(496,522479686363365468),(498,63140682836628136580608174587552268354),(499,11437526291494759424041),(501,193522167308361),(502,15503745190),(504,1026942225639629000),(506,104575551798932480008347677),(510,247605539200129040543652315146),(516,127006613627055),(521,972895730301157543),(539,6288294709540321106910483858055195),(541,4169360520861243007007),(543,2028466291749516060052333485178886),(544,156546505898354161178027518096747805097990),(549,284756435538732513787516280861),(550,12470404365078758055954),(551,282280555275775397087943393298),(552,12470512453668838203410),(557,4929207434422930674503496574189722),(562,981902380739747986),(563,73148646149317541103878290),(564,1089990970819895442),(571,986403780672577695),(572,1058466873409659027),(575,819742553490006070),(578,73148498552815063292387422),(579,85771571413080),(580,963856092365529116),(582,873794544776364166),(587,3468402267056731807775),(593,8412692696942356586638),(598,118761685803158),(604,117657945710681),(608,14362542169),(619,69823878784448976383066262),(620,119310770569368),(632,8523413684433464967302),(635,990912328102002771),(646,15052993575241854238749),(648,2089320948200596116642836349575182),(651,8412710713539151020189),(652,14832844956),(653,247607957310063223079140941863),(656,1585380329002238039),(657,12322848423038628798478),(658,414375148263784470),(659,12618090910408166268998),(660,12765628834750780792858),(661,10551929466763308425241),(662,8412701696994047139994),(663,1012721393541574235948121702410),(664,43432789884945),(665,986406526565638286),(667,1094481374629781682),(672,12617969311018801094687),(675,194620672491619),(676,194621209362531),(677,194621209395299),(679,1878064824006098994),(680,16242229475),(681,16242262243),(696,15637995687),(697,8523418197380820164758),(699,16617256657240110539194005292897812511),(701,1040455773166624918),(711,13282160193960348811304),(712,1040449725315375251),(713,128108541436054),(714,1711434386102509621),(715,15638003880),(717,2069018727022511956627962493747206),(718,873801142383075462),(723,423371354281426970),(724,963883580156223566),(737,15571148995),(738,1040456873416532166),(739,15906472108),(742,4169378535257940418582),(748,1585333595462557769),(763,13872496542212319518776),(764,2028404386284037923462673126735878),(766,1666395090622799925),(769,63140763971218915807341201539184787522),(770,1000289707586574404256400736290),(771,16443654361),(772,16443408564),(774,208914994651196),(778,3948026603128125538351),(784,409875946682949654),(787,123617129618052973334986786),(788,3539038),(789,14351864145614343323654),(790,8523413689382676512911),(791,14499438098204019736582),(792,14430003350),(793,14647012050793696149510),(794,117657543163990),(795,14315123789751604543522),(796,193520221216785),(797,14942159955973048975366),(798,15089733908562725388294),(799,15089887040847405711394),(800,13208413754460270542886),(801,423364756406353958),(802,127005875363990),(803,3514655),(804,3547451),(805,1914089222441615402),(807,2454461274167221018898747011489826),(808,86867525746713),(809,3350797),(812,3547409),(814,120409073991837),(815,100065357119542),(817,13208332681419566997542),(819,3449113),(820,3514649),(821,3547417),(822,3514721),(823,28411490944058791454490638),(824,262474119626695491017844785186),(826,409871548636438542),(831,3547423),(832,14499591230488700059682),(833,14647165183078376472610),(834,14794739135668052885538),(835,14499591248083033849922),(836,3187043),(837,932341340804694166),(840,122406174417886809864421391),(841,3186987),(843,950361788171845811),(844,3187015),(845,120410080764051),(846,7600896314770914394139),(847,837756402579406875),(848,114363102445583),(849,13651680614313188261938),(850,3547439),(853,3186995),(855,282270278373146871828672757766),(856,423388948615282714),(857,1504264403250921486),(858,116560246309013),(859,85769423659067),(861,3547447),(862,247605237042488134778759692312),(864,3350841),(865,7896026205551489368087),(866,745560),(868,247614002861602096447494873094),(869,11585037196439035723823),(870,544998783139414076),(873,9798991939),(874,3219787),(875,4464634540575400067152),(877,14942313105852063088706),(878,9798991973),(879,126453636186214),(880,15052993570294320398402),(884,3187019),(885,9798991984),(888,1089970077414260853),(889,708167595791243879978815971350),(890,481935193277063182),(893,3187027),(896,85771705958428),(897,1540278906819895321),(898,113259496652878),(899,3449175),(900,1040456873416392902),(901,3514711),(903,3383643),(904,7711671380097067376783),(905,86871619870750),(906,3514715),(907,9798991992),(912,100949254004974105169363023),(913,128652659441770),(915,15705358563),(919,1585351189058011166),(920,12322934004626561294410),(921,968388282986668167),(927,3416427),(928,3481963),(929,1058470171944542317),(930,1288077325875011610),(932,106664641618054),(933,1950088878576943126),(934,7933054830278254051511),(935,127008962789574),(936,1058466873409683661),(937,1058472916629209118),(938,3383667),(939,3416435),(940,3449203),(941,106664373338258),(943,8412701700842472407194),(944,396364600662482975),(946,1040450275608510671),(947,13577330621536019390544),(949,128104850071694),(950,27506272499040244306853919),(951,64986920929204273545330822),(953,7600770183740147687454),(954,1089932688783769656),(956,1288059732078305294),(957,1058448728716075162),(958,1288079525166702614),(960,3473502),(961,4243215057748501389391),(967,1414180314733232157),(968,1058459725644046478),(984,83572682702872),(985,1094493471136465043),(991,1094495670428459155),(1001,12618090910408166268950),(1018,11745288327),(1019,1040445877024596103),(1028,115459191160925),(1034,12765628834200219279389),(1035,190221619118106),(1037,968391031765778567),(1039,102264380375098),(1041,481935743771099215),(1042,9003105606939157643476),(1044,4243233078744483184682),(1046,963869287847886934),(1048,119856566419546),(1050,4237642502641024136902981601790237691821367330),(1054,14161502355),(1056,508965588073840688),(1058,113261912137782),(1062,193521630543951),(1064,1094481374629544070),(1065,1089956879851757596),(1066,13651135613328006242354),(1067,106665178685613),(1068,96218609991815),(1069,544992735825428536),(1070,28411823044005510452027406),(1071,1094495670428213395),(1072,1950089428668301334),(1074,14564376781),(1079,14630715485),(1108,1630427866859126826),(1128,8966158069548157657238),(1130,202317723664461),(1163,1094495120471548102),(1164,1504246261309063238),(1165,1504264403250921542),(1166,196819561537603),(1167,196819561537571),(1168,1026942225639678146),(1169,6715317436811363737627),(1170,11142049619144025038865),(1171,3383655),(1172,3383583),(1173,8633787858466026315806),(1174,126454038577241),(1175,10201464921),(1177,10551947485560669921311),(1178,113812541137055),(1179,3449209),(1180,119311240405144),(1181,1094503917638443206),(1182,8412692696941886718105),(1183,4464634535077707710520),(1184,36574175471425634928361497),(1186,13872496542763753201752),(1187,8486484160886587252763),(1188,2892063),(1191,3506270),(1193,51679127060494),(1194,3383390),(1196,282280554095039643588122443794),(1199,6308954192),(1200,423370803921633306),(1201,8966135548799832473746),(1204,126453501706321),(1205,86871082934302),(1206,33853022344527157685223464),(1207,544999332895195192),(1208,3481959),(1209,7600878300365559554063),(1210,62128581705807),(1211,4464634545523806421080),(1212,3088695),(1213,1058466873409683663),(1214,133605831155925),(1215,1094495670428688586),(1216,972895730972352647),(1217,542280306276273031219602743439),(1219,8634058125027915120782),(1220,1540282755446235158),(1221,8412670175645416308881),(1223,1058448728514674830),(1224,11142297321521979711530),(1226,8634058125027579388063),(1227,119857237327965),(1228,127007485976711),(1229,299616854756740847033538379810),(1230,66528238821432),(1231,7637375433265077542934),(1233,1585329197550338065),(1234,8966176092744169619654),(1235,810742502202261534),(1236,1288079525166702606),(1237,8523413693231168536710),(1238,11142315338119512449038),(1239,1058470170803519662),(1240,1044962120431952007),(1241,1094481374629748870),(1242,1094503917571063974),(1243,262466865186225991416331493382),(1246,13577348635934796931113),(1247,1094503917638443174),(1248,1711431637256339501),(1249,2170465435547780508135207559380998),(1250,1771099121151404851214),(1251,423369154989801494),(1252,3449143),(1253,3481935),(1254,85763920461848),(1256,396360752975921222),(1257,2892123),(1258,2580767),(1260,3440734),(1261,118207567044679),(1262,8080642281020750913695),(1263,14161338519),(1264,396360199998488593),(1265,14765744323),(1266,12987489725870190493790),(1267,11437499272096421175334),(1268,8486470663288824971398),(1269,788217356300238983),(1270,1292563883072208918),(1271,14315123807345938333762),(1272,2810143),(1273,8486340030308973068315),(1274,3383639),(1275,133605831188693),(1276,1292563883072307222),(1277,1094495119531794579),(1278,13825605713),(1279,1040432131183337622),(1280,932325396946477102),(1281,102816619372691),(1282,414381199403401242),(1283,3481969),(1284,117659958714422),(1285,8412683685340961161351),(1286,3416445),(1287,1094498968963571890),(1288,113811198918815),(1289,1040455773166624934),(1290,14295900304),(1291,127008760782983),(1292,1094498968963571893),(1293,936862535503691847),(1294,1040445877024571527),(1297,1040450275608436886),(1298,8486484158686758821927),(1299,85772108242972),(1300,73450582456316567458594962),(1301,119856968712281),(1302,1612398074918617126),(1303,113812742193233),(1304,36574175471425633317494801),(1305,2028448957264014187361744988487686),(1306,29922832695026112912244742),(1307,133605831123122),(1308,1693419988129865753),(1309,86869271273502),(1310,102815747006607),(1311,11142315338119445266446),(1312,1288077325875011598),(1313,125908511481958),(1314,936862532081139847),(1315,1666398390298755122),(1316,8670811983992216232071),(1320,73450730012249808406995078),(1321,990912328639144095),(1322,968370137823658119),(1323,5829855740959857762334),(1324,69823878766432928203858114),(1326,1058470171944501402),(1327,1062978719844098255),(1328,87421510336535),(1329,13208332681418425950255),(1330,14631010397),(1331,208914994790429),(1333,51683154067485),(1334,1058466322848465038),(1335,1089984367642452046),(1337,7600878270131204579382),(1339,8486321992267675230262),(1340,69823804979453883109982342),(1341,1058470171944542378),(1342,96218408665131),(1343,129205167054990),(1344,8670987648019868377263),(1345,1053929181807484958),(1347,13651108582383788974135),(1348,96218610016391),(1350,986406529451647123),(1351,932341341542989959),(1353,15369650290),(1355,1044962121573064870),(1356,128107534688406),(1357,127008761045127),(1358,1896078671618916402),(1360,986391134678106271),(1361,8375664078813198925959),(1362,8043492043707663343646),(1364,990912328639144093),(1365,508965588745044048),(1366,14698438810),(1367,15638143144),(1368,13355929156955920621615),(1369,129205167055002),(1370,119857371389982),(1371,1058466323049865370),(1372,1711429987989159996),(1373,981897974504890385),(1374,1094495120404332698),(1375,1657386792460615728),(1376,3449191),(1377,1040449725315760270),(1378,118211594215559),(1379,8412710711340798935190),(1381,936862535503962271),(1382,120410617782426),(1383,8412683683694915035271),(1384,968389382498336903),(1385,8634067138824709456076),(1386,133605831114962),(1387,262473514573395310948597170186),(1389,1094503917571219669),(1391,193521630511183),(1393,4169446102999266689103),(1394,279807395206457740615961870370),(1395,299615645683329272013247643682),(1396,1094495120471548054),(1397,1582191371073917348503010435743750),(1398,118211594018951),(1399,1094498968963555482),(1400,1058466322915647686),(1401,6715398548333900587023),(1402,1026919682631098536),(1403,1288077324264357913),(1404,1094498968359362743),(1405,2842911),(1406,544998783139381304),(1407,6308986968),(1408,1630427867262050378),(1409,13208413748962376736809),(1410,6107578442),(1411,127007620407462),(1412,87421509361679),(1413,1058460825156141226),(1414,7505387856700126030729720984199195),(1415,1630365194696540234),(1416,12507189738243388162054),(1417,127558852591655),(1418,120406858768467),(1420,10551960980964509982742),(1421,1040449725517127830),(1422,120960977551507),(1423,120960976576539),(1425,14362599513),(1426,1657386792527913033),(1427,1040449725516660871),(1428,1044962122311000233),(1429,51679127093270),(1430,1657386792527921231),(1433,3468402260458789396497),(1434,423388396711567382),(1435,129207784677578),(1436,522469239996219452),(1437,13208386729564038815782),(1438,3407966),(1439,6308954141),(1440,1094503917571113162),(1441,129207784538314),(1442,118761685827607),(1443,927827294809628700),(1444,34156139369259239916372048),(1445,63778922938460),(1446,11745214503),(1447,127558852821127),(1449,968389382498762887),(1451,11437373169657520209951),(1452,118211594469465),(1453,118761685926023),(1455,1711427238203187229),(1456,1040445326933483655),(1457,8966176092744169717970),(1459,13208413754460270772294),(1460,129207784276138),(1461,1089997561312190569),(1462,8560329705972183711912),(1463,3468402265407464554518),(1464,819750800968704143),(1465,119856431865872),(1466,1053968764226060393),(1467,14020070494803673833564),(1468,564559297458000805908477755526),(1469,134702188167317),(1470,1040455772629491847),(1472,98967590600824),(1473,981870488190181403),(1474,1657386792460812367),(1475,2068998919981883390543564107759622),(1476,120960976511003),(1477,1058470171944542412),(1478,118761684885527),(1479,13355924648408021327914),(1480,14462706768234112671750),(1481,127558852821031),(1482,206716307021912),(1483,127006881923177),(1484,113652604392412726822567977),(1485,127008761258150),(1486,193520355442717),(1487,8929206035155875692742),(1488,11745214507),(1490,12322848430735546228806),(1491,67963555842068352477073370509482319890),(1492,6937420966373282454330931436748870),(1493,114861530189507708257435693),(1494,13872496538914858442840),(1495,7708053498225039626522321135951882),(1496,62128715923535),(1497,1040450275608019079),(1499,164713282643592123120496281013406914592793),(1500,8929215044004330766538),(1502,13651113095330339184727),(1503,86871149625372),(1504,85768148754511),(1505,73450582456301174026977334),(1507,129205167038618),(1509,120960977158219),(1514,972895730300870791),(1515,3724368744495445259213762556098501381221564482),(1517,16242221173),(1520,1089973926376145066),(1522,522480785271013458),(1523,842273746773524627),(1525,133603213615274),(1526,8929151952371149840465),(1527,10551960978765486702617),(1528,133049028092016),(1529,118211594469399),(1531,100063410806838),(1532,8043744286519219970071),(1534,837755300651352095),(1535,1630414677014839403),(1536,8929282601847367581903),(1537,1044962122311327951),(1538,1058466323519676623),(1539,133051511119902),(1540,13872496542763753201720),(1541,1094477525197996179),(1542,129205636915375),(1543,129205167055018),(1544,1094498966211616915),(1547,133603213394067),(1549,6937391252185562137352696987500616),(1550,7637771781922016583734),(1551,940940819793613608618845503568),(1552,127005338452137),(1553,12550750355),(1555,69823878752919380542677186),(1556,1099011914909573335),(1557,1094495120471548039),(1558,1012654900665982928595003260938),(1559,990912328102273181),(1560,136128068440738034159215693611858126782470),(1561,1932094270001618958),(1562,51683154042906),(1565,86866855059486),(1566,711647909250457630),(1567,120410617364555),(1568,118209782366355),(1572,6863008500583537827867),(1573,1058472918575866025),(1574,11437499272096421175318),(1575,8080601732130087682126),(1576,8486430115490425069607),(1577,981870484633411611),(1578,86446239585475346231975950),(1579,8486484121854260568154),(1580,11744403495),(1581,963870386016215063),(1582,8633913996085943459883),(1583,981870490472726621),(1584,711654509138894875),(1585,6862891406993494630427),(1586,1035926881885814886),(1587,109415461452999943349174379),(1588,8966144560948835467414),(1590,11437373169657520111647),(1591,86441664356074460052430873),(1592,7969961829224152457350),(1593,106664910012550),(1594,777516413555760094553181634604),(1595,134156727541907),(1597,968380583989420183),(1598,10551960991960700018710),(1599,13355951674954057474095),(1600,1990851),(1601,118761685672083),(1603,413),(1605,1824012830908153922),(1606,12175328513094859710491),(1607,133603213615258),(1608,128656685768782),(1609,98967590600816),(1610,1837523629790265410),(1611,128657491050589),(1612,11437823592292419944470),(1613,931004058040897553765512183836),(1615,108203104088588605979025455),(1616,128653128974364),(1617,222109000056931),(1619,1040455770481934478),(1620,133051175551006),(1621,102264849514524),(1623,13872987473606244515896),(1624,1072103831904099753349439766542),(1626,1053944574902657067),(1627,7600896314764337471503),(1628,8523413693780991475863),(1637,981886981401468955),(1640,119857304256528),(1641,86441664482177448642060313),(1642,10469965917),(1643,113260167405646),(1644,10469900381),(1647,1585380328733392988),(1648,113259898978396),(1652,8670987648569691291822),(1653,113643491678320666631405649),(1655,8966176086145354850458),(1660,968380584794931334),(1663,133605831155922)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577532 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1a08cc7731015 0x227208ec7a90986 0xc54474425f9312 0x2bfc4af87630a02) (w 0x12f4443448392aa 0x257c0d184b88a3f 0x33520f4c9fd03d2 0x8f460744b98346)) (q (w 0xa76004829c8ce7 0x19f642d8afd16d5 0x25543b18b3f1935 0x203c66987ec8d8f) (w 0x19f43ba46d98f92 0x25a40d287e88cfb 0x202a371c95f167e 0x223c3e287e919a6))) (q (q (w 0x1b6444946f791ae 0x334c40946d991b6 0x237c3e688970fe2 0x15ac01586c88e37) (w 0x241414287a08d93 0xcf41a8874c8e3f 0x1cf61b08b448e5b 0x2cfa3a6c43516e5)) (q (w 0x193c2e84773899e 0x247448f86130bae 0x10d436b464f8b02 0x7be0e681ee8daf) (w 0x284c2bd821b1971 0x4f4188457b9806 0xc0f64775865a 0x6c434089590d1a)))) (q (q (q (w 0x155c2ad8ab08007 0x944160820d0006 0x26b418b831304e2 0xd1c39f81750456) (w 0xe0a786770cf6 0x203c40989771015 0x1c142c082f283db 0x83637586df0e2e)) (q (w 0x2e0218bc221061d 0x236a340c82d097a 0x225a3bfc913097a 0x44000451f8a3e) (w 0x1e161578c408023 0xac61588c810a6d 0x83229bc36116cd 0x24d445886eb0b6e))) (q (q (w 0x67403984c10026 0x8360568c7280e7 0x280c10684851179 0x2b433980730352) (w 0x4c064859c8353 0x1dcc380459d8246 0xbbc15787b10e2e 0x1cc0d481a70b3a)) (q (w 0x1b5a0d4c673015a 0x1b7c00a85f50b02 0x83445e88b90dd6 0x13042ce82ef055e) (w 0x1cc0d481a50346 0x1ce00880ad0ce6 0x6a61a683410e59 0x1cc0d487850419))))) (q (q (q (q (w 0x1022039c0110562 0x1cc106c1fd07da 0x301c0f640738022 0x300405141ed8e26) (w 0x257c24186e3062a 0x1d5c2a884bd03d2 0x28e4ec8937167a 0x18e4158c4b90981)) (q (w 0x28c48987a91346 0x28e027894f0cda 0x276449b831512bd 0xfb60d187c4862b) (w 0x142c17f824712d9 0x1f2464985890b0e 0xc542b683e30346 0x257c57f84870dc6))) (q (q (w 0x12d40ec83610cfa 0xa9464182f10966 0x2b4639874901a6 0x276456081a903de) (w 0x1cc008828f0146 0x12d464181b883df 0x2b40f78913062a 0xa3c05181a90022)) (q (w 0x7be26086c68147 0xf6c49c8a010839 0x12cc25a848101a6 0x2b042b683610962) (w 0xb540ec82eb13b2 0x4b42c081ef0352 0x69c0f68bfd009a 0xa3c05181a5033e)))) (q (q (q (w 0x136039801104c2 0xc540cc899f101d 0x28e25e848503d2 0xc54096c2b101bd) (w 0x28c48987a9086a 0x6a467c40a3809e 0x4405680a30353 0x28e02682ef01d2)) (q (w 0x19fc36c81ef0e35 0x324404853b0e4a 0x6a42608123019a 0x28c0d2819f034e) (w 0x2b4039804d05de 0x4b44af404d8022 0x28e48987a9086a 0x2b4096c2b30371))) (q (q (w 0x6a60268c810022 0x6643c589a3101d 0x253c243899f0cda 0xbbc07484bd03d2) (w 0x33e4051804f0352 0x320400880ad0352 0x251436c40a3809a 0x19fc49b86f70e36)) (q (w 0x202429d87250e3a 0x31dc06680c90be6 0xbbc0d384c10246 0x28c0d2819f025a) (w 0x1cc056804d1902 0x32040968cf90022 0x13600880ad009a 0x46026820d0021)))))) (q (q (q (q (q (w 0x962026c1b716d1 0x108450d4073884e 0x20ec4578ae48147 0x48e1638ae4815b) (w 0x4b61e88b371639 0x12320d4c4270591 0x55c38041e9926a 0x13ec5b741ed82c2)) (q (w 0x7be27c84f5087a 0x12d425e84af009d 0x91e05d844e841b 0x179a12cc1610e2d) (w 0x822152c1b10366 0x2aec3cf420993c6 0xace0678c108563 0x110216ac545171d))) (q (q (w 0x1d7c57842eb8892 0xf441d342ef87a2 0x206c2348ad085e3 0x2640f443158016) (w 0xd8421e8b5883d3 0xcf419f841687b7 0xd0419e84aa8813 0xd641f98bb88883)) (q (w 0x11263a785c487e7 0xda420981bb1425 0x1dd44424369870a 0x1b0a234c8010fbe) (w 0x25e462641c18382 0x2b62db80ac8907 0xd661ac845715a5 0x132242c1150f65)))) (q (q (q (w 0x7141eb404d838e 0x6ec0264487836a 0x245c2208a58809b 0x16261c38bd48957) (w 0xd0c1a0801312c5 0x171604a81928b3b 0xfe42d6467d8236 0xbb617688e68d87)) (q (w 0xe601c80350961 0x1b1e002814f09c5 0x14f236bc77d15f6 0x46c3a4453d800a) (w 0x5ce17e81728db3 0xb4600281e305a1 0x25d41f0860b1555 0x337a371c005084e))) (q (q (w 0x2a0c40746f7800a 0x37e00280de8e37 0x5238ec00515fd 0x109c474472d80f2) (w 0xe04567474f9182 0x145158afe8703 0x73c2b08b6c8ebf 0x27b40c247738abe)) (q (w 0x30ec4004785800a 0x206e11588a88f67 0x2fba29dc0050a75 0x1fc4409887f027e) (w 0x1e4a415c0050f9a 0xf4a41cc7a103c6 0xbe2424c2ab046e 0x14599488781e2))))) (q (q (q (q (w 0xc7c424831c9153 0x113e262844e9093 0x168245fc38b1361 0x15f246bc8c91922) (w 0xc6a48ec38b03fe 0x21444d9815b036e 0x24e60ab8a549263 0x255438c81a30ded)) (q (w 0x146628c84fb000a 0x3382089c2810225 0x78c43d4943800a 0x68c3db4945920a) (w 0x253600289d89297 0x1c624a8c4c512d9 0x143584955990e 0x255e552880c8d63))) (q (q (w 0x24fa4acca6f119d 0x140c2493f800a 0x6260028188830b 0x14fa24dc0050935) (w 0x140c3453f800a 0x62e002818a830f 0x13924adc0051345 0x1427144e5800a)) (q (w 0x138600284e089c7 0x127a29cc0050a71 0x14250449f800a 0x1276002849c8943) (w 0x1032273c00509cd 0x14207440d800a 0x102e002840a881f 0x254a208c0050821)))) (q (q (q (w 0x1457e4953800a 0x25960028b1892bb 0x271a4a0c0051281 0x145a44967800a) (w 0x25be002896e92f3 0x2cf2314c0050c51 0x144a74985800a 0x1e060028780929f)) (q (w 0x2e9a1e6c0050799 0x144b04989800a 0x26360028ba892c3 0x2e924c9c0051655) (w 0x145eb499f800a 0x600280009343 0x257a4d1c0051835 0x141fa495f800a))) (q (q (w 0x26c60028aaa87eb 0x2f921e0c0050781 0x1451849b9800a 0x25de00289769377) (w 0x1cba4e3c00517dd 0x145a5472f800a 0x275e0028c54939f 0x7e2366c0050d99)) (q (w 0x1463741f9800a 0x77600281dc93b3 0x210230ac0050c29 0x142bb4841800a) (w 0x27b60028c1e8aef 0x20a2500c00514d5 0x143214829800a 0x125e00284968c87))))))) (q (q (q (q (q (q (w 0x14421bcc00506f1 0x141334511800a 0x280e0028c3484cf 0x4ba2d3c0050b4d) (w 0x14658412f800a 0x2176002885c9437 0x8020bcc00502f1 0x141f04201800a)) (q (w 0xdde002837687c3 0x148a337c0050cdd 0x141694523800a 0x1bce00286f285a7) (w 0x279250fc0051739 0x1442d49e5800a 0x47e002811e90b7 0x97a510c005167d))) (q (q (w 0x14008425f800a 0x28c60028b388023 0x2cd2525c0051761 0x1463e4a4d800a) (w 0x1600281ee949f 0x253a0f7cc33129d 0x1c2c24f4a598e2a 0x316c0e087f894b7)) (q (w 0x27c64f884a08383 0x29a63f4832d111d 0x138a103c037040d 0x318a33bc677008a) (w 0x1382535c1850efa 0x1dc0c44a6f8772 0x29d603a818894e3 0x103a01cc03906d1)))) (q (q (q (w 0x252429e473d8e7a 0x131c26686e09507 0x14f41f485d4899b 0xfa621687190e8e) (w 0x14f2542c083081d 0x2a2545c42309fe 0x4f40c340a9886a 0x2a56075863c9523)) (q (w 0x2a7e49487190a7d 0x28ca552ca4f084e 0x28ca553c46f017e 0x2c6a23dc47b0166) (w 0x7c29e4aab88be 0x2aee32381849563 0x3ac09880b30309 0x253c33685388167))) (q (q (w 0x18a2567c4bd1593 0x2b660c58ad38cfe 0x258256eca0d1309 0x7c2074ae18456) (w 0x14ea00fc4270a7e 0xea45784afd899e 0xa1449243af875e 0x1d563aa85e6924b)) (q (w 0xf524c3c987083d 0x1c6257fc167019a 0x7f42be47558eaa 0x2c5e22286b083fb) (w 0x139a58cc44509cd 0x19fc0c34afb95f6 0x345bc46f98df2 0x2c8614c82e8801b))))) (q (q (q (q (w 0x26a237cc6f90819 0x61a57dc14f15f6 0x11142714b2b80ea 0xc4e4ea8312965f) (w 0x264a598c0ff12a5 0x29ac4444b33826e 0x1d644a642d385a6 0x2cd627d853c94d7)) (q (w 0x127259cca070f01 0x253a079c4c301e6 0x2aec35c4b3d8e16 0x2cfe59e84a09577) (w 0x264a5a2c6bb0c51 0x2b743114b4981fe 0x253c32381869697 0x26125aac08316a3))) (q (q (w 0xb6c618454f8a9e 0x114283850509ce 0x2614411836d06c6 0x26e21b1c3bf0eda) (w 0x16921b6c55d0aae 0xd8a282c1af0366 0x11143b6836d066a 0xefc4c2873f0a0a)) (q (w 0x62c20384a086c7 0x272c3c0418b89ce 0x1286325878086db 0x1e02282c5010a75) (w 0x16dc5a545078e82 0x9e410382768c97 0x2d2e280884c840f 0x106c20e83cb184d)))) (q (q (q (w 0x34c15c4b599316 0x2d9621a853c96bb 0x2a3a5b7c50309c9 0xbf44b74a8f83fe) (w 0x12861df84a092df 0x61c0c480fb0271 0x2de628080de8273 0x2dfe22283bf09cd)) (q (w 0x2e06438886d10f2 0x20144068b7f1021 0x6243fc4b7f9002 0x11b402b8a32973b) (w 0x280c1fa82110176 0x191c0c380210e2a 0xe6c09e8993129e 0xf121fac0df0e3a))) (q (q (w 0x12ec37043c587ba 0xdb439043dd896e 0x1dec01d87488e43 0x144c06f477b931e) (w 0x2dbe0a28b6e9467 0xdac52dca5b129d 0x2e962fa89ce9747 0x2e9e217843313dd)) (q (w 0x106c20e83a907e1 0x2ec62a289049753 0x2012283c5070b49 0x2ed6293849f17f2) (w 0x2ee6474814f1125 0x25823a5c74b0c51 0xbf43d44bbb8532 0x27543ba4bc58f0e)))))) (q (q (q (q (q (w 0x2f3608588dc9793 0x2f325e7cad31351 0x23f647e80e901fe 0x2f360b3883d07a9) (w 0x250247ec8fd120d 0x25240c24bd1884e 0x271603a89c497a7 0x27c607f89f11481)) (q (w 0x1c125ebc4271081 0x2e1440745cd8b9a 0x12725c2c80d1002 0x2534383871d162a) (w 0x2c2e1f78b0a962b 0x2ae25eccab501bd 0x8f42d74add95ba 0x2f7e0d387c497bb))) (q (q (w 0x125a5f1c4091135 0x10ac20744978a02 0xe541cc85d097cb 0x2fbe07a849e97d3) (w 0xcfc20f4bf5897e 0xfbc20e4bfb867a 0x2f244b243ef883e 0x6ec1a08af89793)) (q (w 0x69c3d34af9836e 0x301e25e853a97fb 0x64a607c4bd0a7d 0x15cc3934c118602) (w 0x104a2b9ca0f08ba 0xfec1f944138882 0xe061a9838087e7 0x3208fc17d023d)))) (q (q (q (w 0xce4553400d83ae 0xfee2498bb483af 0xe02175c33905d5 0x1d14027435786ae) (w 0x110604180008703 0x27aa553c09710b1 0x12f449f41098212 0x2ed61b589f093d7)) (q (w 0x24fa609c98b0e65 0xa8c2094c1585fa 0x29e45098a17070a 0x270619589c09833) (w 0x306e27385df171d 0x12264af8a330911 0x4364af810d0e39 0x4a257ecafd1025))) (q (q (w 0x194440241298b8e 0x3c443846518f5a 0x53c4424c1f8f82 0x81a612c8011182) (w 0x299406f42078472 0x275c0fb81868473 0x118415a85f083ef 0x309e15f86ae93af)) (q (w 0x30c64058c091025 0x244a1fac50307e9 0x2a7c0c34c339496 0x203c04188ca986b) (w 0x2f4617e8bd0986f 0x69c3cf4c3991da 0x310608380d49877 0x3242621c36b0935))))) (q (q (q (q (w 0x31162eb85d3084e 0x23e27a808f09f1 0x132426882ff176d 0x132c091860c85ff) (w 0x3fc4054123898a 0x3d43e244c990ee 0x1346621849d10ee 0x17c2306c4271125)) (q (w 0x13cc3a480c90376 0x2ede22e8b5b095e 0x24641ef83371341 0x150453984c89887) (w 0x21fa539c49d0936 0x311e43d88770746 0x29ce24d8a730231 0x14ec29f84251929))) (q (q (w 0x7042618ba298ab 0x1442631c7ad1006 0x14a2288c079050a 0xefc206452994b2) (w 0x4fc63087d898d7 0x612629cc531112 0x312443846778cee 0x1fc44bb87e89893)) (q (w 0x26041b44c6f8fda 0x1b26364856886d3 0x31ce17e80110fad 0x1462619cc33119d) (w 0x2c5284519957a 0x2d1c28182b094a3 0x1eaa158c71d12be 0xcfc2d94b4798e6)))) (q (q (q (w 0x1382639c23d0686 0x83c2b54c77887a 0x36c3264217842e 0x61c054804b004e) (w 0x1964097826f0312 0x1d414286a50cfe 0x12e2a682b2804f 0x2a622a84d3095d)) (q (w 0xdfc1d984131735 0x25f4638412f8a9a 0x193622a8351146e 0x19664488545111d) (w 0x257a51bca7710f1 0x8ac4c84a77897a 0x30141d7835e9737 0x30161cf847a875f))) (q (q (w 0x2bb211ac6950469 0x1ac4f84c7188ba 0x1d2e0ec874a93e3 0x1b3c22186c70661) (w 0xbec31386850dc2 0x184c12b82c70b7e 0x1d8c2fa86cd174a 0x95e4a78715190e)) (q (w 0xece56d83b306bd 0x139a342c501159d 0x179a367c445029e 0x1d45a84adb94d6) (w 0x23ec5de88d298f3 0x234e2ae855711c2 0x21563cf88550f51 0x203a5deca3b1861)))))))) (q (q (q (q (q (q (q (w 0x16b2618c7a500ea 0x1272034c0690162 0xd452240b18e16 0x3340648ab6948b) (w 0x320e20e87de98fb 0x109c15387330fbd 0x1f7a642c7ed0842 0x108421382a70fee)) (q (w 0x13144ba47f78fda 0x2eb45f44c898a16 0x2eb62ec84cb0b16 0x2b524f8c36113e1) (w 0x2fa6159846315de 0x1f3c2a080470d8d 0x12f43d587d9033a 0xeb453283cd191e))) (q (q (w 0xacc3f880110fae 0x1f8421e8be90fc6 0x34c2f685f308c2 0x1a1467589ce808f) (w 0x1f8c3f88a65097a 0x17cc3f6894d126e 0x182432687e117d2 0x11c2f882ad0bd6)) (q (w 0x33fc5ad40478016 0x55601d8154855b 0xadc18c845b19dd 0x1a141d68b690fc6) (w 0xf5c3f081cd0396 0x1f9c01f838b0706 0x443fb87f10fba 0x2a920e6c0470e02)))) (q (q (q (w 0x12f40c987cf01fe 0x28743f084ed0fbe 0x2a645a08ad508ca 0x1c241a983550762) (w 0x15fc4d887eb039a 0x285c3f687f10fce 0x2a6c3ea87f702aa 0x443eb80470e02)) (q (w 0x7360238701169e 0x127c5fa80ff1399 0x443eb87f1097a 0xab422e8238856f) (w 0x2cf415b804f190a 0xade023870106c2 0x43c5a389410f55 0xd563f687f1190a))) (q (q (w 0xe0e21084271905 0x1f8c5368ba30fbd 0x26c43f584bd0d0a 0xf363f885810706) (w 0x3a41e68355009d 0x2b221aac7ed0082 0x12c463884b514ca 0xadc1aa8035190a)) (q (w 0x11c38081cd0fd2 0x31bc5038766879b 0x1fa42c08781159e 0x116e3f884bd0fda) (w 0x109c153808b0fbd 0xd541e687e108b6 0x1fa43f680470e02 0x16b21aac2b7039a))))) (q (q (q (q (w 0x1c642da870f14de 0x2b8c29c89790fd6 0x1f7c25a87e314ca 0x282c258843d08ba) (w 0xe0c22d804f055a 0xadc1aa80370076 0x1f9c0e687e90b02 0x1fb402387010fe2)) (q (w 0x1f7c25a8376839b 0x116c0278a0b0962 0xbc1c1857d0fd2 0x734019802d0062) (w 0x1f9c02387010fda 0x8742cb402f8fe2 0x12f442d4031876e 0x2c7453240338b02))) (q (q (w 0x319c153404789f6 0x27b44d841cd8842 0x1f6411587d5039a 0x16dc3f880471846) (w 0x321c3b8894f0cda 0x73611087810e82 0x107c142808b0f11 0x26641c48abf0faa)) (q (w 0xee40e687010fee 0x1d1c3a08b0f0b42 0x16dc3938c870f02 0x37a045c5430b32) (w 0x9dc38085ab008e 0x2441c141cd80de 0x78c3ea81cd054e 0x2d9c2b5836103b2)))) (q (q (q (w 0x1f5c2a1894d1582 0x1fa43f885810022 0x1f7c04587eb0a9a 0x189c604408b805e) (w 0x2c0c370899b0b82 0x2b0426588d50ba2 0xddc64487470ec6 0x1fa42c08c87129a)) (q (w 0x1f6c3e887e50a9a 0x1f5c01785430fe2 0x73604584270022 0x18fc3f086011339) (w 0xee4124897f0c4e 0x299464a8b0f0b42 0x8542c5874109f6 0x21044d887810dc6))) (q (q (w 0x109c0e687eb0b6e 0x1f9400887d70116 0x150c3f887db0fa2 0x43c380402f805e) (w 0xbe01787ec8117 0x273a045c1070115 0x1f3c1b882570b92 0x6743eb885314ca)) (q (w 0x117c3f187ed0022 0x1f6c3e887e50e02 0x73601787ef0fe2 0x37c0b7850f1341) (w 0x1f3c1b8821d929e 0x1f6c3f2819d1362 0x1f7c3f88581084e 0x2ecc1c387e90fda)))))) (q (q (q (q (q (w 0x8342588361039a 0x1314265804f0116 0x12d43f884bd144e 0x7ec0b681928117) (w 0x2eac313416d8126 0x25d46448c9515ce 0x1dc43a382f7084e 0x321c3b186110b16)) (q (w 0x14e42e48ba4839b 0xa9a0fdcc870e32 0x188c12885d5034e 0x142c64a8ae70c4e) (w 0x1dc4308858b03f6 0x2d1c17b87470ec6 0x214c3f6895d190e 0x1fbc04580110fae))) (q (q (w 0x1f443f287f1005e 0x1a44651402f8fb6 0x22e11589ad1322 0x1a2434882d10a91) (w 0xa0414186370386 0x22e1158c7f0116 0x282a0fdc9b1101d 0x284c53c8b710076)) (q (w 0x95e1f7835e841b 0x2c6a13bc0f10ef9 0x2540dd8461022a 0x95a151c55f0546) (w 0x138212bc3851486 0x63c55942b793a6 0x133c487418f94fe 0x6cc5c7883a86ab)))) (q (q (q (w 0x1c406d4377835e 0x1a0a1c1c189030a 0x167c0d7805d175e 0x1a2434985490b42) (w 0x160414586a70d52 0x283412882150ab2 0x261442089b10e82 0x1682145c5b70f02)) (q (w 0x32521dbc1af0366 0xf3638e895f0862 0x67c3f783910f4d 0x23f222dc9110332) (w 0x4443e895306f2 0x22a2232c28500ea 0x13cc27c84fb0772 0x68c3f7867511d6))) (q (q (w 0x21f417c80f10f96 0x23345f680750022 0x33c408886308ca 0x2c04d87a701a6) (w 0x259a232c91108b6 0xbf448a45c981e2 0x69c3e585c98b92 0xa3c008887d08ca)) (q (w 0x21f2232c45b1022 0x116c408828f0b92 0x12f450f45c98022 0x76c13f86368c13) (w 0xeac110827104da 0x19fc0c3813b063e 0x210c4a986290d4a 0x4443e88fb116e))))) (q (q (q (q (w 0x20443d380750fde 0x17243e581a70346 0xae415e845b10c6 0x1f2a13fc01108ca) (w 0x21f44c980f1034e 0x1e9a232c1370022 0x2044431846518f2 0x9fe13f813708b6)) (q (w 0x3c44e382fd13f1 0x172621080c088cb 0x2b4c4318b2b17f9 0x1a0e09b831c8ceb) (w 0x19d6654827f0cea 0x20440788b330639 0x9fc008887d08b6 0xc7213fc6750f96))) (q (q (w 0xd84589445b82be 0x3d417e8bf505ce 0x1fbc0ca88108ceb 0x10d44ad8a33004e) (w 0x18a45fe88b71086 0x24444a7866d112a 0x192013c27f10c6 0x9b42d3825b00a6)) (q (w 0x194c2e7863f0446 0x257c1e6885b137a 0x180430c861d12b6 0x133c17e85130a1e) (w 0x9c3e580d91472 0x281c0ba866d126e 0x24543c0894f129a 0x21f413f88951222)))) (q (q (q (w 0x23ec45b88430022 0x1094370402790c6 0x133438e895f09fa 0x1964a7866d1516) (w 0x36627d8bcb0d65 0x5244c980bb09cd 0x103212dc94f0e2a 0x13cc1dc84fb1562)) (q (w 0x2cd4277427f89f2 0x1be449483b90e32 0x13be13f8137030e 0x194e01d8035131d) (w 0x2a42342c2fd05cd 0x28ca349c77513aa 0x130c5f746a9884e 0x111c07c818a8987))) (q (q (w 0x111e54a84cc8317 0x2334408807717c9 0xd8460181950516 0x15d446e87cb0c96) (w 0x2dac25e84cf0c16 0x26c43f7857f122a 0x9842a9890d1466 0x257c3c089cb004e)) (q (w 0x70c19388948517 0x172c3118251181a 0x22e447d8843042a 0x2b9c48a45cb804e) (w 0x21f444a8c750522 0x187c2e080110ce6 0x98445b88430baa 0xd1c6438747004e))))))) (q (q (q (q (q (q (w 0x2452363c599130a 0x1dc436385cb0c16 0xa2c4af8473190e 0x37c45b8c8b0d2a) (w 0xa4463a45cb91f6 0x44339887d112a 0xd1c2cc802704c2 0x2e6448a4347930a)) (q (w 0x94c30c83470c7e 0x172c2e885d70c3e 0x210c6458c950d2a 0x253449b88fb116e) (w 0xa2c06f8c870e8e 0x94c265891484a7 0x2442129c91112be 0xa2e12988cd084e))) (q (q (w 0x1d843e5819b1021 0xe1446e84bd0cea 0x15c44888641120e 0x9ec20e81d906c2) (w 0x1c1c4e480270122 0x21f4210894d1582 0xa2c12989150022 0x1e9c21a8910804f)) (q (w 0x107a013c253004e 0x94e1e88387012e 0xb22145c32d0d99 0x1cf453842c986da) (w 0x3164187434780ee 0x26d4013436d93ce 0x13f427f89ee8ae3 0x15de11585768b97)))) (q (q (q (w 0xa6414882970115 0x1e042bb86a50e82 0x283c013408b8c52 0x2eec58f854e8523) (w 0x1dc43642978532 0x1dc46745d78f26 0x18e43d4461f8f52 0x27e55b809e8c73)) (q (w 0x19e411089c91931 0x19be0f181890cde 0x19d63e480f510f5 0x23e0b2869b011d) (w 0x9a2f8c5f1004d 0x17b401343ad875a 0x10ae21585108bdb 0x204a288c06b04f1))) (q (q (w 0x22f43ad469b92a6 0x1bd447646c79846 0x2b1413e46f5921e 0x1d9e04681928df3) (w 0x9623bac8bd1819 0x117c24442598126 0x1bd41ea8199033a 0x233c38b87a90852)) (q (w 0x264049808d04b2 0x237a12cc77500d6 0x4443f845f1662 0x204c035816707aa) (w 0x1c5a3d3c77504b2 0x2e241a240898112 0x13ec4e586470a46 0x10a406f8781129e))))) (q (q (q (q (w 0x1ea4467881300d6 0x148e12c87a70112 0x233c03584290de9 0x9a3d3c5230eea) (w 0x11b438e47cb9816 0x172c4f788230fab 0x61c014814d0c56 0x108c4e586470822)) (q (w 0x1e044a78953084a 0x23fc45d806b0dea 0xefc12c8813108e 0x1dd4487852311da) (w 0x1ea404480af119e 0x294401340898f4e 0x118418084b28a47 0x1bd61598c168603))) (q (q (w 0x204c46f80ff0d35 0x275a3d3c01110fe 0x1ac3d383850e4e 0x25c38b82590eea) (w 0x96434d47a78112 0x2f9c43f469b80d6 0x1a6c3edc0e901fe 0x204c3d3830111be)) (q (w 0x1c5c363827304b2 0x244a180c089012e 0x1e043a085a10b6e 0x284c48480270a8a) (w 0x25c38b87db11be 0x154c13982591026 0x8843ba890f0602 0x204c4a980890d8e)))) (q (q (q (w 0x242a044c06b04b2 0x17d44dc425996ea 0x62e0a4818a8603 0x314234dc72d0e09) (w 0x1f7a396c83900f2 0x20c44d4775834a 0x13ec49f47a78ffe 0x117401347db8be6)) (q (w 0xaae155802688bb 0x9a2f5c5eb004d 0x153401345ef8bde 0x1f764d980268a9b) (w 0x9a2a9c5db0aa5 0x176c15c45e98bd2 0x115622a80268573 0x9a22bc457004d))) (q (q (w 0x1184013446388c6 0xad615a802688c3 0x15423f0cabd004d 0x2bbc01345518bb6) (w 0x1fbe56a80268fcb 0x2e7a3fbcb63004d 0x24ec01348118bb6 0x214e4fb80269087)) (q (w 0x9a431c917004d 0x27ec0134825904a 0x22564d2802690fb 0x3002454c97d004d) (w 0x217c01348b78bb6 0x22e6514802690bf 0x9a466ca19004d 0x305c01348dd9786)))))) (q (q (q (q (q (w 0x23ae615802691bf 0x2f6a47dcc29004d 0x176c5f848fd8bb6 0x1bc62ed86f0920f) (w 0x9a486cc81004d 0x2ba4013491192c6 0x245e6348026922b 0x9a003c007004d)) (q (w 0x1efc01341e583ca 0x24ee2ed8be08f7f 0x9a12ec25d004d 0x176c35148d191a2) (w 0xfce2ed83f28d47 0x9a18ac5db0629 0x24c401342b38566 0xd661ac80269263))) (q (q (w 0x9a4a0c97f004d 0x12ac01348499092 0x16762ce80268957 0x9a242c485004d) (w 0x176c4ac485190a2 0x119e2ed846692b3 0x2dfa4b1c9bf004d 0x176c30349758bb6)) (q (w 0x25e657c80268c0f 0x9a055c5db0155 0x18c01345738ae6 0x25f65db802680c7) (w 0x9a28cc519004d 0x4bc013497f93ae 0x263e6478026825f 0x9a4cecbeb004d)))) (q (q (q (w 0xecc013404b8096 0xa8e15180268767 0x9a469c5db11a5 0x2a4013464d8c9a) (w 0x26862ed8b5c8153 0x9a156c2ad004d 0x31c401349a597d2 0x23e2ed808e9363)) (q (w 0x23a2013c6f5004d 0x21c43e088e51872 0x1bdc38c870f09c6 0x5b608d816c89c7) (w 0x306a2edc3871329 0x2ac56246f5877e 0xfc0b2800b17aa 0x281427188c08157))) (q (q (w 0x104c21e8a65096a 0x1d6c18c80ab0be2 0x24e40ce816d026e 0x2c01f81ff0e4e) (w 0x29540b285db001e 0x3c606809304f6 0x2643b7868a8157 0xc7a0b6c0ab126a)) (q (w 0x29944a1441393ba 0x6740cc816d0826 0x104e284852882db 0x1c8c1a481ed026e) (w 0x2ac0f487050ce6 0xf52055c16d02c2 0xa644b3416d88ba 0x1e042a2819683db))))) (q (q (q (q (w 0x138e46388c9032f 0x1d042508c570b41 0x12f447645298f02 0x22441e0888e8bb7) (w 0x203c4b585d48e1f 0x1b2c167854e8edf 0xa563148649052a 0x28ba167c5811675)) (q (w 0x6943eb46cb80d6 0x224c52588849273 0x26d614c8ae09367 0x26f625a8a210fad) (w 0x13624dfc2210a0d 0x292c43d435386a6 0xa2e289828a89b3 0x2c623e9cb3d0fa5))) (q (q (w 0x23413d49cd80ae 0x12fc54f408d83e6 0xa3c2f7452b8a56 0x3a40fa81c093a7) (w 0x186630c80de93ab 0x1fe24ebc07506f1 0x27764338871179e 0x2dec07380c70be1)) (q (w 0x245a063c48f05ae 0x22e414882b30196 0xace213887a81cf 0x4dc3fc8bd3143d) (w 0x2aa42798a530fae 0x12d422e84b301d2 0xb5e43a80e710c6 0x123e429845d0fdd)))) (q (q (q (w 0xace43682b313a1 0x23744758387096a 0x250416b83b906c2 0xb5e43a80e7091e) (w 0xaca1c3caa510f5 0x11742598ad106c2 0x23ac25a89410772 0x46c4c987f88567)) (q (w 0x13cc09b82b301d2 0x9ec42542b388ba 0x15cc033806b12e6 0xd7c1e583cf10da) (w 0x17bc1b083a90916 0x33c3fc84b3122a 0xacc32f81630192 0x250427983b9026e))) (q (q (w 0x19e22e887510d6 0x28c418885f313a5 0x1c9a159c867065a 0xe2c2eb884b1492) (w 0x21b41b0801f12e6 0x2b142928bf30ff2 0x21f40b281bb0ff2 0x1f5c28c81370566)) (q (w 0xb5c22e851707e2 0x1c94324842709f6 0x21ac43a806715be 0x250a159c4b510da) (w 0x19c15984d509f6 0x17c3fc42b390f6 0x3a408a8b9c80bf 0xb5c27589170376))))))))) (q (q (q (q (q (q (q (q (w 0x21d429d87250cfe 0x1ac03384fb096a 0x58c3fc43119362 0x1f8409b81870376) (w 0x2ea403589b10622 0x1c9433f892105ae 0x12d443588750a76 0xace159806709f6)) (q (w 0x1d943938c7d0cbd 0x245447582d708ba 0x131c1f243118566 0x1dc429e853b109a) (w 0x21a44398c870e32 0x21b42cc806709f6 0x218c2a6838f0726 0x6ec08387b50622))) (q (q (w 0x1d242f785f305ae 0xacc475891510d6 0x213443d438f88ba 0x13ec31287770cda) (w 0x1f5c196831110da 0xb5c393837f0a2e 0x19c43a82b310c6 0x11fc38e43a990d6)) (q (w 0x17bc14780510ff2 0x21cc43383a90be6 0x13ec22e88691032 0xdfc28b87d7122a) (w 0xacc43182d70e4e 0xe3c435806710ea 0x19c57f865e80cf 0xacc48a88eb071e)))) (q (q (q (w 0x12ec10e40678622 0x21a4439895f096e 0x109c033804f09b6 0x136210ec87b0b32) (w 0x874033804f0932 0xace22289a2843b 0x6943c9843510f5 0xb5e25a895f137a)) (q (w 0x2572188c4d910d9 0xa641b6437f85fa 0xe3e11e855286db 0xea604981ff04f9) (w 0x58461182731821 0x1c8c1df8704879f 0x4dc0b083491632 0xe3c5be43f194b2))) (q (q (w 0x584608438f951e 0x7a604c838f03d2 0x49a1c7c3f10325 0x9ec0ff838f079e) (w 0x67453f8011009e 0x63c2a9412783d2 0x26ac1398a3c831f 0x7a40938093031e)) (q (w 0x63e222854e824f 0x297a0f4c5b7032d 0x2a4a1c7c5630abe 0xf3e0ea80630d2e) (w 0x15d446283610351 0x15842af88f11486 0x1b84313864e8353 0x1b6c368833087e3))))) (q (q (q (q (w 0x2c941de813f04a2 0x2c1435889a70746 0x209421e80ab0352 0x2ddc30085ff1526) (w 0x238c28083e115ba 0x15541ae85650abe 0x1d1c4808307114a 0x1e044e58c870ee2)) (q (w 0x7540e981cf0b6e 0x23ec603882c8353 0x73c2b2855f16ee 0x1c6448081d503a6) (w 0xc7a198cc870ee2 0x1f9c0af8c2f17fe 0x1cfc19884fb0a26 0xb8a198c5b7130a))) (q (q (w 0x2c9414788d50226 0x18c2c081e30746 0xf845bb8c650bfe 0x6a4280800116da) (w 0x157c2db833111c6 0x229441985610aaa 0x74c0e7801110ea 0x1dc43a3890103aa)) (q (w 0x18e31486bb190e 0x14e422184cb0dc1 0x14c21085eb0c7a 0x205c20e843d017e) (w 0x238c0948501160a 0x15541ad85650abe 0x1ac0e988a51066 0x32245d683f08227)))) (q (q (q (w 0x44c1c788c5084e 0x23543208361004a 0x26442c081e30502 0x8841dc8c6505a2) (w 0x16bc2d680010ee6 0x11403188f517ba 0x1d1c3b186a51582 0x18a44a689850e32)) (q (w 0x158c2aa855f190e 0x4443a88a51066 0x24040ea81d3039e 0x1bc42f1404591f2) (w 0xf3c14c8a430a8a 0x25343ac888d10ea 0x75400881d3008a 0x162c64a4063839e))) (q (q (w 0x2ddc4e086110c4e 0x240434088fd12ba 0x21d445288330aaa 0x1d8c0e781d503a6) (w 0x23e44468c870ee2 0x44e0088045079e 0x16542c589c104c5 0x155448088fd0dc6)) (q (w 0x8543b888a51066 0x18c4628b2d17ae 0x223464387470226 0x16dc0088045079e) (w 0xbec091406391f2 0x2e943b187710c26 0x290c643858112ee 0x23e443a88a51066)))))) (q (q (q (q (q (w 0x1141e788fd1202 0x2e2c47185010022 0x157c1ad806311ea 0x44c0c7882c8227) (w 0xd6c2af8b8b11c6 0xa640e781d503a6 0x18c47a888d10ea 0x4402283cf11fa)) (q (w 0x15540e6895c80c7 0x240443a88a51066 0x4402283cf11fa 0x44e47c8063118a) (w 0xbdc3078ae51659 0x322443a88a51066 0x321c3a387631732 0x4402283cf11fa))) (q (q (w 0x23e403188c5084e 0x18e48081130996 0x30244f38b9311e1 0x18a43b186bb00c6) (w 0xf3c48088fd190e 0x157c47c8045111a 0x11600888750ac2 0x1272031c28513ad)) (q (w 0xadc29e4113967a 0x4a603a89528247 0x12720c7c6a112a5 0x13c4a687070982) (w 0x1bca0d4c43d01d2 0x10f459f41cd95a6 0x12a4074804f06c2 0x203453a87a2839f)))) (q (q (q (w 0x75625c853c83a7 0x25540ea84bd0225 0x494027843d01d2 0x3340958a450842) (w 0x10d40fd41138022 0x496406878b101e 0x48a095c2851389 0x291420f84210772)) (q (w 0x1404091c035007a 0x20c41dc8b0483ab 0xd044c58c13082e 0x115425480cd087a) (w 0x4aa0fdc0450226 0x20143cf88e9144a 0xd04087804c8257 0x4aa131c113019a))) (q (q (w 0x10f400080e903aa 0x12a401d857103f6 0x33400882630242 0xe0c4f7403b8226) (w 0x228441788e11112 0x2dcc32385010a1e 0x37c4a7895f08e6 0x10840fd80e917b2)) (q (w 0xd41f7835f0726 0x26041a084550952 0xec3298113094a 0x33400882630242) (w 0x2ad4091403b808a 0x28544c04123900a 0x204406680110242 0x44c25284a90076))))) (q (q (q (q (w 0x204450a818e8257 0x3a4095810f0302 0x1294254803b019a 0xc8440f403b8226) (w 0x140433b86d7026e 0x31ec0c087491062 0x10f41a080e9021e 0x257a095c113019a)) (q (w 0x1ccc21083711456 0x4ac09081230076 0x10f408980cd0022 0x6dc0dd85b28077) (w 0xec53683d1006a 0x44c25480cd0682 0xd40c481808077 0x48e06680e900d6))) (q (q (w 0x12a44a78647083e 0xb3c3d4412b8226 0x253456080630f46 0x30c40c4418f83c6) (w 0x4a609487a083ab 0x4a40c78af312a5 0x191c074800103aa 0x2f414e4129929e)) (q (w 0x179c5868053058a 0x5c4a989931372 0x21a432f8879146e 0x1cfc4a687591032) (w 0x29f42d240bd930a 0x18f42868b64831f 0x22bc3d1890b02a6 0x6c414d8299031e)))) (q (q (q (w 0x1c644dc85e70aba 0x1cfc4a68759190e 0xd543e3418f930a 0x7542a2892c83ab) (w 0x264c029818f0a7e 0x3a400b810f12a6 0x154c5098c870e32 0x63c0db827c831f)) (q (w 0x4a420e8421017a 0x3a44a786470246 0x136c25480cd087a 0xf2c1af83930772) (w 0x277c509834108a6 0x4401d85530256 0x2f6022811308ba 0x253c32381230839))) (q (q (w 0x114c25480bd1316 0x2f602281130682 0xa64110831f0ff5 0x1d6439f85e70b4a) (w 0x202c4a689851256 0x284c05e87f9101a 0x4ac1dc84ed13be 0x4421e845d0aa6)) (q (w 0xf8205ec03b0226 0xd44c34123956a 0x2f425480cd0302 0x204a01ac03b0226) (w 0x95a094c1e3059e 0x159c4ef8039160e 0xe61a084a506d2 0x2a72095c5530af5))))))) (q (q (q (q (q (q (w 0x207c2a2894d0532 0x261a0c7c7230dbe 0x12a4074895300d6 0x44c01a803b017a) (w 0x197c18e818e806b 0x114c27680390db2 0x33421e834108ba 0xe601a811b0022)) (q (w 0x10f401dcb050485 0xe601a80390772 0x21c43eb850316c9 0x6a205ec87b0f26) (w 0xf4401d40398072 0xd421e81a90072 0xe601a819d0772 0xe40e78191083d))) (q (q (w 0x78c1e04035806a 0xe632f86df0e46 0x11425384d30209 0x1fec0f18b208077) (w 0x27240e6880b0ff2 0x190444b4105929a 0x18a439681828227 0x1141af41838c86)) (q (w 0x646022893c831f 0x1fda0d4c0450e11 0x11449041cd808a 0x7ee0228516839f) (w 0x282a121c0451129 0x1140854257808a 0x98e02283a68217 0x135a13ec04507a5)))) (q (q (q (w 0x11425142b7808a 0xd6e0228ac68663 0x2bd21aec045122d 0x114296435f808a) (w 0xbbe02282ee86d3 0x12aa1b8c0451091 0x1140064383808a 0xe3e022898a801b)) (q (w 0x3ba1d1c0451825 0x11460c40ef808a 0xf3e0228b58874f 0xeca178c04505e1) (w 0x11410643b3808a 0xebe02283ae841b 0xed2022c04501cd 0x50430a862b064a))) (q (q (w 0x7844da82990286 0x3d434240e783b6 0x50e23183d48283 0x11b405f8b1108a1) (w 0x2041b58ba3167e 0xed64a9899300a6 0xf8c0988c050265 0x227407f825e87a7)) (q (w 0xce419d830087df 0x1d9401a81f48603 0xce419d8a8683eb 0x2cf424d43f194d6) (w 0xcd45314417897a 0x272c48d44538676 0x11fe19b83350f02 0x112445d83010a99))))) (q (q (q (q (w 0x22ac45781f5070a 0x2b043a08453161e 0xcec19b894d0f02 0xcd420b43019166) (w 0xc0444e88bb0672 0x11fc44c4301909e 0xe9a180c8b30602 0xe9e2a681f51152)) (q (w 0x22ea20bc09704ad 0xcd44a68ac116ce 0x114e45988ab0676 0x11fe11e8a8f0da5) (w 0x22bc3c08741161d 0xcec19b847f091f 0x11fe18084531166 0xfc623f83f11101))) (q (q (w 0x4dc0b184e71141 0x97c3fe80e90d16 0xc0419c833707de 0x97e4a787150e16) (w 0x228444082770ff9 0x29b43bd81150f72 0xc04199810b0076 0xe140fa894f0c8e)) (q (w 0x9de229825f0b22 0x9dc048895b0f2d 0x253c33683011166 0x114c12f81f5096a) (w 0x9dc2a9844884ef 0xfc412f81f5070a 0x246c44c425f88a6 0xcdc19a825f0667)))) (q (q (q (w 0x97e4a7816f1166 0xc0413b8b7d0da5 0xccc229825f0a9a 0x5bc4598337066a) (w 0xcec19b848f129e 0x19cc022425f9166 0x4443442778a9a 0x73c166425f84be)) (q (w 0x5340c341cf83ea 0x3ac616430180fa 0x16c2cd40eb84be 0x30d405b80290732) (w 0x20c21d8aa5003e 0x302014c25f084e 0xcce5c583d10d86 0x5a2043c0870325))) (q (q (w 0x11020b4c4f5163a 0x1ac3828181091a 0xcde0d387bc866b 0xf443f043398f36) (w 0xfbe57e87ac8677 0x1e921f8c4cf0e39 0x72c103443b834a 0xc4e1898184840f)) (q (w 0x309a220c1d70939 0x29041748c6d00a6 0x97c33f86bb0e8a 0x1ffc520886a8893) (w 0xe143b0804e88a7 0x45c555447f86c2 0x288a08bc00b14f2 0x123e318818f0766)))))) (q (q (q (q (q (w 0x4be1c5812f0485 0x1c744af85030e9d 0x118432681cc8947 0x115425741cd8a9a) (w 0x115631883b3091e 0x4bc31881cd036d 0x6fe2a68455037e 0x115602780e90215)) (q (w 0x14c0a48025170d 0x254c4c98b3f0976 0x123e12f84450fa6 0xff407d821705c9) (w 0x141c2cf824f0462 0x1cfc2a285dd09be 0x253456089c9130a 0x85e12f8149029a))) (q (q (w 0x161c2b483970c21 0x1296289853c87fb 0x6b40d98663106d 0x434214811c894f) (w 0xeac2e544a98912 0x1c7432384250602 0x12ae12f894f12be 0x14d42e583970591)) (q (w 0x10945c844b984be 0x3ec20684110c5e 0x97c4a7895302de 0x308c2a289be8823) (w 0x2aec17244c791be 0x13564cb853a89a7 0x12d44af81a713f9 0x4443d44d787fe)))) (q (q (q (w 0x23dc41f805089b3 0x224c14c87ed101e 0x97c0b1816702ba 0xbec489405190f6) (w 0x18ac31b81df13ce 0x264c54880fb00aa 0x191c4e48329064a 0x253c4a681f91776)) (q (w 0x23dc41f80af0532 0x224c0b1880f026e 0x24140ae87ed02ce 0x7e612f801110f6) (w 0xebc4bd83f701d9 0xa4448a85230e4e 0x34406780c90026 0xc965a488da81db))) (q (q (w 0x203c09b806b01da 0x7e4008887b02c6 0x58c407813716a2 0x3244ff805081db) (w 0x232a028c0ed019e 0x20fcc8db0b22 0x15cc61b832984f6 0x2a4446d806b0b22)) (q (w 0x253c4c9864701fe 0x224c40780c9026e 0x58c0ae87ed02ce 0x3b4025801110f6) (w 0x2d540fc404b819e 0x1444c9800101fe 0x4dc008887b0096 0x12e0b180ed101e))))) (q (q (q (q (w 0x13ec25a8c151225 0x244c497893e80a3 0x1f2448982fd09f6 0x41c06585ef0be6) (w 0x118c02584f306ba 0x203c07f8b148197 0x3fc0258b14819f 0x3b63bf88db101e)) (q (w 0x13ec0b1c955180d 0x236c231804b09e6 0x4443d80cb1226 0x296c202895e8197) (w 0x1ac13f88ca83f3 0x1a4a1fbc19313fa 0x1fb41fb880f00ee 0x68c3d288cb1126))) (q (q (w 0x2f243f643f78096 0x3fc407828f0342 0xa3c1fb819b101e 0x34c00580130e92) (w 0x236c008887b1126 0x13ec102853a8337 0x12c643871909e6 0x27a20cdc19b01a6)) (q (w 0x1d24025819b056e 0x66e069800b0026 0x1d24566835b09e5 0x34c025800b0026) (w 0x4440f3863a856f 0x97c07f8b5705d2 0x203c0cc87ec86b7 0x20fc30a8577065a)))) (q (q (q (w 0x97c485889311ee 0x236c3bf80ce87ef 0x4345801110f6 0xa3c008887b07ee) (w 0x2adc00580130e92 0xadc069804b0336 0x66e120893a819f 0x2414065855307ad)) (q (w 0x66c0e58203098e 0x2adc48580cb0016 0x18b413d419b8096 0x131c482420383e6) (w 0x324c48583b90406 0xabc009819b10ae 0x33c15484f90772 0x34c0258ab70aa6))) (q (q (w 0x67c04f419b8196 0x27e069800b0026 0x27c4078c371481 0x27e000894f0c8e) (w 0xf54157887b047a 0x27a101c04b01a6 0x312c2a8409f8096 0x171c101809f0b5e)) (q (w 0xaa40658bc71926 0xf54157887b159a 0x33c0cd804b01a6 0x150204fc2b711b6) (w 0x80e46d843d0efe 0xade04f804b0639 0xc721ebc4210a79 0xf5c578419b8336)))))))) (q (q (q (q (q (q (q (w 0x192418b43d786f6 0xfcc3ae85b1065a 0xda40c785e70fda 0x224c67483d70a86) (w 0x116421e84fb0196 0xc5e009804b09d2 0x16c1ebc61b0b45 0x9440ed81e1146a)) (q (w 0x1d5c4d68a3f0bce 0x153c14a81750e82 0x26d430a8781130a 0x1ac18b890b196a) (w 0x4c21e84e904c6 0x224c14c804b015e 0x13c2057c0010196 0x32c55b85530016))) (q (q (w 0x78602584f9082a 0x28fc44982af0639 0x10540f0857d03b2 0x242c27c800100d6) (w 0x2adc3c081750aa6 0x1ada0f0c0cb0096 0x1084567429583f6 0xa541bd841d1226)) (q (w 0x4c27984fb03c2 0x45c46d88930096 0x13d41dc83d683c3 0x78421e80af0a9e) (w 0x321c3c087190e82 0x154c65a8615022e 0x224c14c804b1216 0x1d52057c0010196)))) (q (q (q (w 0x73c21e83170a86 0x11e41e88ab719d2 0xa640258013015e 0x2412057c0cb1126) (w 0x13a413141178af2 0x7641d8811683c3 0x179c174841d0a8a 0x2cfc3ab89c906c2)) (q (w 0x10f407f8985129a 0x1a2c407845f11b6 0xbc42a9890b019a 0x45e065804b0026) (w 0x1914482854515b5 0x33421e811710f6 0x32c02582f11216 0x116400983cb031e))) (q (q (w 0x1c643bf853e822f 0x80c20e89f50842 0x884414890506f6 0x21ec14c88930646) (w 0xf2c0c781170022 0x34c22c845f0772 0x242c066868b101e 0x12c009806b05e2)) (q (w 0x1ac0f084f50196 0x3fc4a9804b0026 0x1a2c407801110f6 0x117c46d80cd0096) (w 0xbc44f88af0822f 0x33a4057855083c3 0x80e41e81170196 0xa640578bb10bcd))))) (q (q (q (q (w 0x26143ab801110f6 0x224c08b843d1216 0x1362057c0cb107a 0x203a057c0af0406) (w 0x224c47b883f0aee 0x2c24174411784be 0x6643f680e7147e 0x4443d8299022e)) (q (w 0x1e044a681751392 0x32c47b883f0002 0x12c0578ab71216 0x9ea073c25f1126) (w 0x1a2c04c80e90e96 0x224c14c80e70096 0x7b406541178196 0x38c3e480f11126))) (q (q (w 0x12c05780cf01aa 0x244a101c117101e 0x1f24101829585fa 0x2bc02580d501c6) (w 0xa543e440af819e 0x3a40f681a3019f 0x2be44980cb015e 0x191c11085111521)) (q (w 0x224c14c894f12c2 0x203c057869f0fda 0x136407380cb022e 0x2bc025819a815f) (w 0x3562a2890a815f 0x1fb2073c0ed09b1 0x3c44ec8a710876 0x253c323880f0f92)))) (q (q (q (w 0x69c3d240ed90f6 0x38c34f8345022f 0x191c00880ed1882 0x2bc465804b129e) (w 0x27c40782b71126 0x67404fc0e708be 0x4443d80cf01c7 0x27f422f827e819f)) (q (w 0x19d453088db00d6 0x232c02580cf189a 0x25344e48893015e 0x21ec07180cb056e) (w 0x27a025c09f0022 0x1352025c04b033e 0x321c38c8199125e 0x2be025819d013f))) (q (q (w 0x21ea065c1e30281 0x2bc4078011064a 0x24a438c8504819f 0x140447440e3830a) (w 0x12ba025c71d0096 0x12c25a892f020e 0x270a025c0cf08c2 0x97c31940cf84be)) (q (w 0x2612f800881cf 0x18f2076c25f0c75 0x97c297419b84be 0x80e12f834a83db) (w 0x27ba14ac25f0db5 0x97c37042af84be 0xc5e12f8686856f 0x18ba191c25f0c55)))))) (q (q (q (q (q (w 0x97c4c4432584be 0xd2e12f8602868b 0x2b9a1ebc25f15c9 0x97c16143f384be) (w 0xfde12f899a8587 0x8c2144c25f0511 0x97c41a423184be 0x105612f8c8a880b)) (q (w 0xd9221dc25f1929 0x97c348436584be 0xeae12f83aa898f 0x36a26ac25f0bf1) (w 0x97c28d40db84be 0x13a612f850c89b3 0xf920a9c25f02a5 0x97c22543e584be))) (q (q (w 0x13ae12f86ae8897 0x11ea266c25f0999 0x97c09c447b84be 0xf7612f83dc8273) (w 0xfd2276c25f174d 0x97c57543f584be 0xbfe12f82fe8a1b 0x192288c25f18a9)) (q (w 0x97c14e406584be 0xf3612f83cc853b 0x172a045c25f0115 0x97c223451784be) (w 0x146612f8576888f 0xf4a1dac25f0769 0x2184314425f84be 0xf4e43d8001128a)))) (q (q (q (w 0x1ac228dc2f90001 0x68c4748b83132e 0x1f74341804a8a4b 0x45a025c8b50dd6) (w 0x232c47584b513c2 0x287a08bc45d15a2 0x1c6402588eb096a 0x45c3e489c71252)) (q (w 0x45e025801110f6 0x5ac08b80e91325 0x4dc025800b0fda 0x24bc071411782fa) (w 0x23a40d187c901e2 0x4443d811702be 0x59404f4117826e 0x203c0ce8117101e))) (q (q (w 0x10f4292409f822e 0x135c4658ad1022f 0x12c087819d101e 0x5ac08b84ae82d7) (w 0x12c0ce810f101e 0xc741478966822f 0x1f2448982fd01e2 0xac20b5c01110f6)) (q (w 0x66408d867d010e 0x27c497816b101e 0xb92043c1170096 0x1c942f786bb051e) (w 0x14429d81178be6 0x13ec3e4891305fa 0x13cc25a80e9021e 0x21c22e88eb06ba))))) (q (q (q (q (w 0x4443d804b013e 0x1460be8c528097 0x2102043c0ab024d 0x3fc59f409f8842) (w 0x21ec5b28792824f 0xac64b580de82d7 0x78452084211505 0x135e51987ce83c3)) (q (w 0x1f5c433832d0b4d 0x822196c00118ba 0x82658e81bb08f2 0x13ca23cc0e90311) (w 0xc8c157452588ba 0xb942fb829b0a5b 0x14d64bf80448a5f 0x14e610089db0c81))) (q (q (w 0xf72127c24f0461 0x17740584541933e 0x3d44b78967129e 0xf8c0eb40b185fa) (w 0x640a941d7872a 0x155602981330166 0xe7c00c84ff08f5 0x4cc098853b0a7e)) (q (w 0x14c35c86690cda 0x3c442e82e509a6 0x640a6825e873f 0x6143bc853b0a7e) (w 0x19a4323866d0266 0x1774502401981e2 0x80c150814d09fe 0x196c33086ab0646)))) (q (q (q (w 0x7405a847d01c2 0xb140998131074a 0xe7429784ea816b 0x14fc0a6802309fe) (w 0x1c940c287790a76 0x2d4332866b1252 0x28e430b82e7058a 0xe7c00c87690d72)) (q (w 0x1ef205ac4cf01e2 0x18da070c8cf05fa 0xf4410441318646 0x8f427840c18182) (w 0xa862ce81b68407 0x3a407f81930ffd 0xb14318804e858b 0x4dc4e482e901d2))) (q (q (w 0xa641108bbb129a 0x15f413981d9103e 0xb160dd81b7067a 0xb141cfc9af0489) (w 0xb160db833f0376 0xb1443581fd073d 0x6dc19f833d0376 0x91412e823e858b)) (q (w 0x6ec16282a103fa 0x7f60db833f067a 0x15f411b821b01dd 0x3be19e84f10b86) (w 0x147211fc42709dd 0xd4455689e302be 0x9160db81fd069e 0xba212ec2ab0be1))))))) (q (q (q (q (q (w 0x27242ef863101d2 0x208c4a685070c6a 0x1c141df825d06c6 0x1c8c0ec827317f6) (w 0x80c07784f10afa 0xcf41a081bb0442 0x4432f81fd036e 0x80e12288310a02)) (q (w 0x3be1a0825d01dd 0x80c3ff808709e1 0x6dc19e81bb01de 0x1a6a077c01103fa) (w 0xb4400087a7033e 0x1ac20f41fd8002 0x197c0fe82d10407 0x3bc36f833d0442))) (q (q (w 0x7f60db833f0002 0x9161b584bf0499 0x22d20fec01103f9 0x13ec06f424d8e62) (w 0x2f3c451825d93c6 0x2fec03589350302 0x9ce40f81fd036e 0x114c07486310c69)) (q (w 0x6044a7864712a6 0x1084035827312f2 0x226c49a8be317f6 0x2ab2139c1fd036e) (w 0x604150c187026e 0x226c49a894f0c8e 0x22d2162c1b703fa 0x220c639872303d2)))) (q (q (q (w 0x8841628831179e 0x1b7c13989350302 0x7f40db889b01de 0xcfc19e889b0406) (w 0x12dc1dd4273836e 0x11140c5876d0976 0x1c2c323836b0f06 0x21aa0c5c94f0e2a)) (q (w 0x53c5dd82c58022 0xb54458823d103e 0x6dc11087810e82 0x3bc36f827303fa) (w 0x6843dd43639062 0x96c380819b00ca 0x31cc39183bf102a 0x253c38a86dd0356))) (q (q (w 0x20c413981b703fa 0x18d425a84ac8343 0x1ab414f89330956 0x3a405c82c10012) (w 0x53c52689610b4e 0x253c32381a1103e 0x9cc36e81ab0442 0x1e641b181b71062)) (q (w 0x9cc03b808100fa 0x442ce41a1836e 0x5bc126429f836e 0x1c8c31a894f077e) (w 0x9cc14f8c730156 0x1ffc41880ef0dbe 0x9360fe81b70342 0x6540cd80650f61))))) (q (q (q (w 0x1c0453082e903ce 0x4dc0298151028a 0x4432f8bbb0532 0xb54458823d103e) (w 0x1e044a687411392 0x8840d087ff049a 0x1b7c13986dd0356 0x7f4418806b01de)) (q (w 0x213445a40ef836e 0x6dc07789e309f6 0x3be139894f0cda 0x2ab44f181590a39) (w 0x5160db834f06a2 0xa820a8c137030d 0x604077894f0c8e 0xeba0a2c1b7028a))) (q (q (w 0x15ec0fa834306a6 0x6860d187de82b3 0x264c04081490335 0x21cc03280eb12a6) (w 0x253c32383011032 0x10341ef80de81d7 0x6ae4a7816f0846 0x941cb83230a2d)) (w 0x52426e8919081a 0x1fd8602 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(1,47688366808428672603897123629693132814),(2,8080583716077814079510),(3,134150553231474),(4,1805962143481282566),(6,810744151738220686),(8,183),(10,80274013601808),(12,8701401335480732963349955216662553),(13,3383631),(15,508955141706661902),(19,124257364500594),(20,2292172283451744102246786865053727),(23,1277980),(24,1908873),(25,544997684231725112),(26,14161666199),(28,579425458335458251881205776431),(29,8006855315719552426126),(33,13577839586020957044783),(34,8338914727845095194738),(35,111061144592477),(36,968388282987126926),(37,118210050277488),(38,129205636579462),(39,1753174),(40,981886983817388059),(47,12214255646),(48,986391133402873998),(49,4169428061659701960721),(50,1837523629656104985),(51,986406528108871734),(52,1058470168789909645),(55,113811198886023),(57,12322934004626561294350),(67,1040434330005135475),(68,102816082419832),(69,279806791333785190817274806303),(70,1040427732532715665),(71,8080637785668265959539),(79,114906549280816),(80,986404327542382734),(81,932356183070220359),(82,1414162722278776874),(83,66196621656182437750923407),(84,968391028141899890),(85,118210050777247),(86,70726329902555008782991400),(87,10671513712),(88,4464630028179209642009),(89,86448526675474818955157523),(90,20106601902529836385319151595296096281),(94,12987489712676319395894),(96,1058466873409667279),(99,1103506163989913714),(101,93696215596118192817561625),(103,264949393471234821048244518918),(106,1053905542240329827),(107,932341339932188702),(108,100953386305342292135370766),(109,14351832620417824284678),(110,579425459663930110100766834822),(111,753744),(112,927825091356991543),(113,409875946682925078),(115,1787947744971800582),(117,6715024713830700933145),(118,1823976541990764550),(119,94018043166735),(121,12618117929806504124441),(128,118477903405421912725274630),(129,1040450824827379878),(130,4665494006918778561878724394213398),(132,788217356300263559),(133,1040449725315334286),(134,113260167823448),(136,1819518574713471015),(137,108205723553268118529196070),(139,106695451740485815003176982),(140,8486430102296889712670),(142,684626314170916880),(143,86446239810705904330072086),(145,8043492048657747632158),(146,1053929183887818782),(147,391858252256043039),(148,7261493861920498951963019883962398),(149,1053969320827805811),(150,1058470171944542355),(151,1058472920454586482),(152,247603725516224686323537100806),(156,123623216840922668260892686),(160,11437526309087280939033),(161,8634062628074497925234),(162,120408000053382),(168,157240564899854),(169,222846737750257574251306500102),(170,127008760848519),(172,8671010166568365187224),(177,8120926295),(180,8117553791813754798236),(181,1585367134056972342),(182,8634062633025789968498),(183,3514703),(185,571996609764109550677863374870),(186,3481903),(187,1558295504352665629),(188,517946946456313882),(192,86871217586206),(193,69520835506133846121111594),(194,157232243359766),(195,157232243359758),(196,157232243326990),(197,2332732150294538076734308196016134),(198,13651113095330943262770),(199,116561924391106),(200,977399330331181209),(203,517973337956999210),(205,1841990940500246534),(208,113259965956124),(212,127008761249990),(213,5302231054),(218,106663836270726),(219,106664104706182),(220,106664641577094),(221,15234908294),(223,1058472920454709362),(224,963870386419859479),(225,14905419600110310195234),(226,106663970488454),(227,106664238923910),(228,106664775794822),(230,8671010164364777930866),(231,8523391175782854901954),(233,86446829890320395137310742),(234,128653061865561),(235,2028471242300673572443619741220870),(238,62129588420650),(240,319901816721005922965770025938916202504206),(242,8338910223695174844530),(244,517976086736068650),(245,10847144907794660253702),(246,123623216985037856336625674),(247,50029859676174),(250,127008090284239),(251,10552519497145680912398),(252,396364601266192399),(253,995415927595483293),(254,454664764135694342648345186766440924176411),(256,544997684231733304),(257,113813011087375),(258,117657945636953),(259,1058472368484507821),(260,8670960626971927199878),(261,11744403471),(262,69823804979453883109982376),(264,12765561280205473407007),(267,10688513161489111981268767336894274006150851846171),(270,71032472395981558443851799),(280,17531121683048928624328710),(281,10994736874783114616842),(282,14905446625006609326090),(284,14631010384),(287,8080619722334240235534),(288,128654538801323),(289,1058472919448469618),(290,3800421135784538742798),(291,282280555275775397087943393303),(295,32945368614000418885812230),(297,8670956121173276352647),(298,927828394320977935),(299,968387729405624455),(300,128658296356969),(301,50032745373715),(302,14698438736),(303,3122240456195116118808366857724225041658363910),(305,8080606260471344087182),(307,3288653839),(315,71032915284528045936205938),(318,98968060395688),(319,8080619744874296107022),(324,15089702383366206349318),(325,66528171483165),(328,1017933926738837618),(330,1824012830304206920),(331,66499000275189672045895722),(334,143617366974359995321851920390),(337,571996912696964135681015406706),(338,203417369329699),(339,85771571306524),(341,102816485367922),(342,1017931727379685490),(343,1747451636638908488),(344,86871083024414),(345,6937391256114866212516770131591240),(346,102816350888050),(347,1837523629186318408),(348,819754100241612915),(349,102264849514512),(353,14942272545964605792262),(354,1597494),(356,481935193277063238),(358,1040449725382910154),(359,108203325485551235583762470),(360,463901001343385614),(361,10552519497145680912406),(363,14564114486),(365,12765628834200420605963),(373,2332724718724998253256490438705158),(374,14020579458185006104636),(375,8670956116774760267930),(376,8670956116774357254286),(377,508966138500808783),(380,43433863667734),(383,299611715936415142285970522137),(384,1288079526508879883),(392,113261912195126),(393,2213875024314985824278),(394,8043748803866770071667),(395,1769969634775760968),(401,1751918947952836614),(402,1769933346462318598),(404,11141234734),(406,70729023456002026835984410),(408,977399330801049742),(409,1058470171944542343),(410,7600932343567262728207),(411,113259429085208),(412,113254932348944),(413,8670956121173276180594),(418,1012735900393213761052850970642),(419,827030392408698227366784393233),(420,842260551895662682),(421,7707612789455434058513330266013768),(426,128649974718489),(427,118210990121095),(428,8634067138824910782578),(429,421969577030705656456758333513648002187274),(430,986406526230118514),(431,98967590625448),(434,67797402372312751034125638329254379530),(436,986399382491603098),(438,777520042879117319142489129015),(440,842269348861263986),(441,12027664488512367419398),(442,12027736546106405347334),(443,1630431714076123171),(444,463901001410535438),(446,7674777890850203615367),(447,544998782736457753),(448,1288147144863375386),(449,69823546729544850863652978),(451,55009371775236660860805142),(454,193521630535697),(455,954878033860771985),(456,7583539217),(465,7933054828628583522439),(467,71032915266509249380204658),(468,1040427732599824519),(469,14351814606019314769930),(470,124256894992498),(471,8670956122272788218050),(473,8671010165468115255410),(474,282281462117727569246540783638),(475,199018853261347),(480,517972787932479526),(482,12175256457150223441930),(483,12175328513094859710474),(484,12175328519691929477130),(486,224307956187224),(487,69823546711526053099217038),(489,8486322024703603441686),(490,1053962723422486682),(491,34156176172663297475412002),(492,128657491869899),(493,118203473354823),(494,1837523629521952844),(496,63779258589276),(498,7707602885330583078687521311957064),(499,11437526291494759424041),(500,226506979254320),(501,193522167308361),(502,126454374121496),(503,1585353940454309918),(504,8120926233),(505,36574175498453280274939938),(506,3689758674745876013085),(507,36574323090422466678685730),(509,846816880043695580120248672326),(510,113652235457531251960594505),(514,517290344560671891711789746312284874416162),(516,13960339651),(517,12322785372643846045710),(519,1504246261309030414),(520,16949401429100484787227941094998261770),(521,481935193209544730),(522,222657816272968),(523,968387731083411591),(533,34155954825249060334985233),(539,6288294709540321106910483858055195),(541,224307083714632),(543,2028466291749516060052333485178886),(544,3813563557349565451057300626683036591835922438),(547,2028461336663004930983957629059078),(548,8782565635006407006921443971874822),(549,34760307072588737579048989),(550,12470404365078758055954),(551,2454453842597238586166346861051922),(552,12470512453668838203410),(554,1040445322906222615),(555,120410819158130),(557,120409074057373),(558,120410953375858),(560,118211661160562),(561,120410684416114),(562,4464359791307088150553),(563,70730241085243671794827379),(564,94908277736063161128828978),(571,986403780672577695),(572,157240296464398),(575,8523328116583991533599),(577,13909362977973501091862),(578,972895727683526770),(579,1040455771756839046),(580,117658214400080),(582,873794544776364166),(583,284757040001736913736708644886),(587,50033618018335),(589,1540279456911474758),(590,1540279456911474710),(591,1540279456911376406),(592,486447589735653418),(593,119860592574493),(594,23622975517),(595,1612415116274950179),(596,64685132110586143599943759),(597,247615514166455059375844483095),(604,117269752556261899925921871),(608,14362542169),(609,12618117929805699014681),(611,14942074387581001416719),(612,8486322015906839584791),(614,1837523629521862681),(616,846820506821127387566534443087),(617,2066283061724846440470),(618,247605841542286926641138581510),(619,86871888232478),(620,30225322453892447301099559),(624,1558296054712647754),(625,70730646877534465519370282),(626,1558296054712582170),(627,1558295504352788506),(628,1837523629790265373),(629,34456525915544701768908806),(630,1747451636638949393),(635,990912328102002771),(642,23623065688),(643,58830449360938),(646,193132550029904561722414415878),(648,1837662168725258319),(651,1747451637243011144),(652,264949393729525270725957795871),(653,95662813470742),(655,117660227149882),(656,1585380329002238039),(657,8486470661086043594866),(658,990912328974418034),(659,12618090910408166268998),(660,69521277926230652866912298),(661,3210093800229515288601),(662,247613398103517339262421909510),(664,43432789884945),(665,986406526565638286),(666,8338914727844826472562),(667,13208765039629923311714),(668,886430053425704782943010357286),(669,23623073880),(670,23623073872),(671,23623041104),(672,1010260021052575824295135666246),(675,194620672491619),(676,194621209362531),(677,194621209395299),(678,129208120270962),(679,63779392602162),(680,15436898419),(681,15705333875),(682,26127463994133958726140578879988668452342176333839),(701,127008761372879),(708,972895730904850567),(711,13282160193960348811304),(712,1040449725315375251),(713,128108541436054),(714,1711434386102509621),(715,15638003880),(723,32989308600346),(724,963883580156223566),(738,932332544376094855),(740,1058466322847948881),(742,510075426922228976316057903126),(747,7600878292668978028559),(748,1585333595462557769),(749,119852807954519),(756,124808731189362),(757,134155586912370),(758,134155586650226),(759,134154512908402),(760,124258908258418),(766,1666395090622799925),(770,1000289707586574404256400736290),(771,16443449459),(772,193522167373853),(774,102260017848378),(778,481918149437308975),(780,7852630096),(783,927820696128839695),(784,409875946682949654),(787,123617129618052973334986786),(788,432),(792,14430003350),(795,14315123789751604543522),(796,1585346241725431895),(799,15089887040847405711394),(800,13208413754460270542886),(801,26391433527334),(803,3514655),(804,3547451),(805,63779258589244),(808,119857371873310),(812,8634112156672665083962),(814,120409073991837),(815,100065357119542),(819,3449113),(820,3514649),(822,3514721),(823,56521082343986918194331662),(824,262474119626695491017844785186),(825,15772115119),(830,968387730009702535),(831,3547423),(833,12550815771),(836,3187043),(837,932341340804694166),(844,3187015),(846,7600896314770914394139),(849,13651644583309428523058),(850,3547439),(852,7583948829),(856,50583642456090),(857,1504264403250921486),(858,116560246309013),(861,3547447),(862,247605237042488134778759692312),(864,3350841),(866,745560),(867,102816082641016),(868,59485062437019639940397353020015870024),(869,113812741693455),(870,66528171753532),(871,104576326557677776622018591),(874,3219787),(876,968380584526340247),(884,3187019),(885,9798991984),(888,810742502201925747),(890,7343088965789655503642497999257626),(891,193527872159836),(892,7933045803835532099719),(893,3187027),(896,85771705958428),(897,1540278906819895321),(898,113259496652878),(899,3449175),(901,3514711),(903,70730646787462470421659686),(904,7711671380097067376783),(905,86871619870750),(906,3514715),(907,9798991992),(909,128653464543262),(910,753752),(911,1035907085977919535),(912,3948067152569081397327),(913,128652659441770),(915,15705358563),(919,193524315070494),(926,100953275899579284265820174),(927,3416427),(928,3481963),(929,1058470171944542317),(930,1288077325875011610),(932,106664641618054),(934,981863891188031569),(935,119860592590929),(936,1058466873409683661),(937,1058472916629209118),(939,3416435),(940,3449203),(941,106664373338258),(943,119856968728666),(947,788217356300238993),(949,128104850071694),(951,13577515286163439878174),(954,113259429085212),(958,1288079525166702614),(959,14362214489),(960,424),(962,2066283055127776673814),(967,1414180314733232157),(968,1058459725644046478),(979,927848736225615887),(985,113260301525022),(991,990912327095312498),(997,842266599142613106),(1001,517963990832963606),(1002,6174711891),(1005,1103503412861534264),(1006,873801144060657778),(1010,1017933926604423282),(1015,124259042738290),(1018,11745288327),(1028,115459191160925),(1035,190221619118106),(1037,13356465085309967097903),(1039,102264380375098),(1041,481935743771099215),(1045,86444911428943329501315163),(1048,119856566419546),(1052,8486322008206566809616),(1054,14161502355),(1057,1058473471284658290),(1058,113261912137782),(1062,193521630543951),(1064,873801142382936178),(1066,111833681743350910123655184),(1067,106665178685613),(1068,96218609991815),(1069,66527433523256),(1070,2066283061724846432270),(1071,990912325082046578),(1074,14564376781),(1079,14630715485),(1086,986399381619105906),(1091,355814610286403609),(1115,8670987648570161225843),(1119,1044962121572802695),(1126,1017933926738862194),(1128,8523364149785164693618),(1129,1666451723256750181),(1130,202317723664461),(1131,13356496664934795034666),(1135,102814673166450),(1141,986407080079450226),(1155,66528306159728),(1158,1597554),(1160,8338874179505261527154),(1162,986407080079573106),(1165,1504264403250921542),(1166,1040455773166362759),(1167,196819561537571),(1169,6715317436811363737627),(1170,11142342353119804121105),(1171,3383655),(1172,3383583),(1173,8633787858466026315806),(1174,126454038577241),(1175,10201464921),(1176,873801142584262770),(1179,3449209),(1180,100065289355292),(1181,842273197957398643),(1184,990912328974811250),(1185,13825671260),(1186,1035927977369919527),(1187,8486484160886587252763),(1188,2892063),(1189,102265117949976),(1190,420),(1191,428),(1192,299615342713873994420368801832),(1193,2080555022),(1195,8634058098081557733406),(1196,113257550340174),(1197,193521630511121),(1198,66528171720760),(1199,720976),(1200,32438948806682),(1201,1058473471284396146),(1202,1288061931101593622),(1203,30790016974870),(1204,126453501706321),(1205,86871082934302),(1206,33853022344527157685223464),(1208,3481959),(1209,7600878300365559554063),(1210,7018293144695921463842028973703194),(1211,544999334170386520),(1213,1058466873409683663),(1214,8117553799512282644594),(1215,1017931725836279922),(1217,542280306276273031219602743439),(1218,416),(1219,1053962173465280654),(1222,846853145309220565352855535686),(1223,102816485163122),(1224,11142297321521979711530),(1225,2080587798),(1226,8634058125027579388063),(1228,127007485976711),(1230,102816485294194),(1231,1504253408134668358),(1232,950359589014364275),(1233,846849518089030855946956030024),(1234,124259511984242),(1236,1288079525166702606),(1238,11142315338119512449038),(1240,986406525491798130),(1241,113262180630586),(1242,4243233054552609906714),(1243,262466865186225991416331493382),(1245,4464621029224211488785),(1248,1711431637256331309),(1252,3449143),(1253,3481935),(1254,104576326557677773400432651),(1255,7785513052),(1258,69823436008529866393845783),(1262,8043618185734217187342),(1266,1585386929427513488),(1267,11437499272096421175334),(1268,8486470663288824971398),(1269,544999332760969272),(1273,8486340030308973068315),(1274,3383639),(1278,13825605713),(1280,6107562013),(1281,6107537434),(1282,414381199403401242),(1284,117659958714422),(1286,3416445),(1288,113811198918815),(1289,1040455773166624934),(1291,127008760782983),(1293,130872049792955087795208206),(1294,1040445877024571527),(1295,23623041053),(1296,720925),(1298,8486484158686758821927),(1299,85772108242972),(1302,1612398074918617126),(1305,655389),(1306,29922832695026112912244742),(1307,8634112154473641828406),(1308,1693419988129865753),(1309,86869271273502),(1311,11142315338119445266446),(1312,1288077325875011598),(1315,1666398390298755122),(1317,7584022607),(1318,50031738740758),(1319,1288072927291629590),(1321,990912328639144095),(1323,5829855740959857762334),(1325,48384350666774),(1326,1058470171944501402),(1329,13208332681418425950255),(1330,14631010397),(1331,208914994790429),(1332,1035930179346415677),(1334,1058466322848465038),(1336,1288072926217814033),(1337,846820507706706249576388157522),(1339,8120885328),(1340,69823804979453883109982342),(1341,1058470171944542378),(1343,129205167054990),(1344,8670987648019868377263),(1346,12322785372643577421855),(1348,96218610016391),(1349,193520154042445),(1350,986406529451647123),(1351,1040445325121503367),(1352,1288061931101593614),(1355,1044962121573064870),(1357,127008761045127),(1360,986391134678106271),(1361,8375664078813198925959),(1362,4169360520859430936598),(1363,113811198910599),(1364,990912328639144093),(1365,8523382168583599734931),(1366,14698438810),(1367,15638143144),(1369,129205167055002),(1370,119857371389982),(1371,1058466323049865370),(1372,1711429987989159996),(1376,3449191),(1377,1040449725315760270),(1381,936862535503962271),(1382,120410617782426),(1383,66526628208720),(1384,968389382498336903),(1385,287),(1387,262473514573395310948597170186),(1388,17044175241230),(1391,193521630511183),(1392,481917599077490714),(1398,118211594018951),(1400,1058466322915647686),(1403,1288077324264357913),(1405,3357676757270472679438),(1408,1630427867262050378),(1409,13208413748962376736809),(1410,6107578442),(1413,129206643695786),(1415,1630365194696540234),(1418,986372986695770134),(1419,517964540790104090),(1420,12765664862997775466522),(1421,1040449725517127830),(1423,120960976576539),(1425,14362599513),(1426,1657386792527913033),(1427,1040449725516660871),(1428,1044962122311000233),(1429,1288055334031802385),(1430,1657386792527921231),(1431,12765664863547799822362),(1432,47832447049742),(1435,129207784677578),(1436,369),(1437,13208386729564038815782),(1441,129207784538314),(1442,311),(1443,702645112874147868),(1444,47832447049754),(1445,193521630535759),(1446,11745214503),(1449,968389382498762887),(1450,43433863667738),(1453,118761685926023),(1455,1711427238203187229),(1456,1040445326933483655),(1458,193521630543889),(1459,13208413754460270772294),(1460,129207784276138),(1462,8560329705972183711912),(1463,1558295503815794717),(1465,119856431865872),(1467,14020070494803673833564),(1468,745552),(1472,7018293144695921571928420030791706),(1474,13577857593823336398878),(1477,1058470171944542412),(1478,118761684885527),(1482,206716307021912),(1483,127006881923177),(1485,91277847448039477437923375),(1488,11745214507),(1490,66528171884636),(1497,1040450275608019079),(1498,31133049957884130555584526),(1500,981886980864598043),(1501,517946396431958042),(1502,113647513257681019443019806),(1503,86871149625372),(1504,85768148754511),(1506,684626312023171088),(1510,1053962723153895571),(1511,50031738740750),(1512,4464621029225755238425),(1516,119857371283486),(1519,126453568815128),(1529,118211594469399),(1530,1540278906014588953),(1531,100063410806838),(1532,8043744286519219970071),(1533,13893132430),(1537,1044962122311327951),(1539,193522167414871),(1540,13872496542763753201720),(1542,129205636915375),(1543,193522167373904),(1550,7637771781922016583734),(1551,8043600154838469697559),(1552,127005338452137),(1554,8043708259925788049435),(1559,990912328102273181),(1560,711647913478316047),(1561,13825409112),(1563,927828392173494287),(1565,119857035821072),(1566,711647909250457630),(1567,120410617364555),(1569,55497419007054343473973257905663180870),(1570,13577857593820316500016),(1571,13577839566227331530800),(1572,8043618185727237677083),(1574,11437499272096421175318),(1575,8080601732130087682126),(1576,8486430115490425069607),(1581,963870386016215063),(1582,8633913996085943459883),(1583,981870490472726621),(1584,711654509138894875),(1585,529893348768790964247219265566),(1589,12322906976431257542670),(1593,129205704024239),(1595,1558361475721683018),(1603,413),(1606,12175328513094859710491),(1608,128656685768782),(1611,128657491050589),(1615,108203104088588605979025455),(1616,128653128974364),(1619,1040455770481934478),(1621,102264849514524),(1623,13872987473606244515896),(1627,7600896314764337471503),(1637,981886981401468955),(1640,119857304256528),(1642,10469965917),(1643,113260167405646),(1644,10469900381),(1652,8670987648569691291822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577532 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e92126c3250201 0x131438e42738a02 0x1314157429f855e 0x191c18083ab0956) (w 0x133c42d42a1929e 0x1c72160c7a9178a 0x57455b42d594ca 0x804407415d88be)) (q (w 0xd4e4cc800086a3 0x178c191855d0c6d 0x6bc14c82230452 0x2ab436c4229946a) (w 0xe7e19286e486c7 0x1b3216cc60705b1 0x3a4173432f865e 0x2e921d2c1e30a72))) (q (q (w 0x19c42f143bb8a26 0xec0fa440d87ce 0x6e41d6403b8216 0x12d40fa43ad8376) (w 0x9d613a8000883f 0x148a229c0910001 0xd8c550447b820e 0x11f60e483ac86c7)) (q (w 0xcc625883310965 0x10ec2e086270c25 0x96426585d10c32 0x242c479883b121e) (w 0x264c5c686b08957 0x41e0838722895b 0x184a26ec4af16b6 0xf9405683f305f6)))) (q (q (q (w 0x299c28984cb098a 0x20ec2fa8a211466 0x321c3b8876311e6 0xfce21e854e815b) (w 0x1fac289832f0159 0x243c00888790346 0xcbe52588c8815b 0x1fac022815f0a49)) (q (w 0x1c7451084fb192e 0x13c60878ad089df 0x1b2421384ab1099 0x131415786890a96) (w 0x23cc27788d50996 0x1c9c487849310f2 0x1d1c38c82591216 0x25345608c870ec6))) (q (q (w 0x96605680111206 0x1c645268a8b0541 0x117426e44ab990e 0x7d446484ab11ce) (w 0x23cc41d84b50996 0x674406801110f2 0x224412c80ad121e 0xf2c4d488e68957)) (q (w 0xec166819100d6 0x292c21088c903ea 0x203445884ab12be 0x191c4488259033a) (w 0x41a255c90b129e 0x12d41974107821e 0x117408389151636 0x41e12c80ad1216))))) (q (q (q (q (w 0x13fc0fe82a11325 0x132c06f864702de 0x23245258427129e 0xcbe48588f31076) (w 0x234421e86831409 0x11e40fa84b51636 0x325c29d87250cfe 0x7d401d84b500d6)) (q (w 0x12ac08388e7065e 0x21e448780ad04b2 0xee0ce880d0022 0x3fc47386211941) (w 0x4443c803b11b2 0x243a083c19d101a 0x23640838259897a 0x96446c41078076))) (q (q (w 0x144c65042598076 0x1d1458f849c88f3 0x1c9438c867f13ea 0x236407f82590a76) (w 0x203400888790076 0x12ae23c8107033a 0x12ac56681a30a39 0x1144235843d026e)) (q (w 0x20ec02980090dfa 0x2b424f8a41004a 0x1c9433f8745017e 0x27d424e810709b6) (w 0x3fc23c853b0e32 0x674406801110f2 0x2c5201dc03b11b2 0x96401d40ad826e)))) (q (q (q (w 0x117c08a84ae8077 0x41e01d81d4817f 0xba20eac0810511 0x1aec0358259969a) (w 0x1a228c62912a6 0x164455585250fb6 0x240c4cc837f0e46 0x242c52582011192)) (q (w 0x1f1c48782fd020e 0x1e00888790076 0x45e29d811713d5 0x13ec289885f0fd5) (w 0x26643918463022e 0x2c44858a4b1192 0x3d448782fd020e 0xec3e3800711b2))) (q (q (w 0x242a058c01110f2 0x236405889030066 0x1f1c48782fd000e 0x1e00888790076) (w 0x242a058c42112bd 0x1fac0d287a3086a 0x239c38e895f0a06 0xec3e38355000e)) (q (w 0x3d60a68ad6800f 0x3c405a814f01c5 0x23cc41d8199101a 0x133c008887905fa) (w 0x1fac01d87c7121e 0x28e430e853a816b 0x24a418989370e32 0x1e140c284d90cf2)))))) (q (q (q (q (q (w 0x3c426782fd09a6 0x41e0d281d281c7 0x14fc29d801d04bd 0x272438c813305ce) (w 0xbf433c89290cce 0x38c0a58107099e 0x1c00088f31076 0x203407887eb121e)) (q (w 0xec3e3801110f2 0x191c0598152803b 0x1ae4029807f0cd2 0xa3c23282e510ba) (w 0x3c400e889108b6 0x1c000883b101a 0x133c008887905fa 0x1fac01d87c7121e))) (q (q (w 0x1fac0cc80b511ce 0x243c2678a20800f 0x1e01d87c7000e 0xf0200ec1491325) (w 0x141a01dc023004a 0x9aa059c05900b6 0xd1205ac213041e 0x2071c0f90932)) (q (w 0x8dc000410790ae 0x4ce0fc8952822f 0x20e9ca9b0001 0x19cc00041f99566) (w 0x14c1f184408403 0x1c743858395004a 0x253c52d899312a6 0x1f4c41788e112be)))) (q (q (q (w 0x230c41381d6846f 0x94099871d12be 0x12744c9895300a6 0x1c2c24f894f0e16) (w 0x1a6428b41d7929e 0x1c2c29383950566 0x97e4a7871d12be 0x10944c686fb055d)) (q (w 0x1c1c4e5899f0a16 0x25343c0871d12be 0xace2038b0e84d7 0x1a3a103c011040d) (w 0x61a172c1eb01da 0x191c5018b19136e 0x2b62189c94f0e2a 0x1a34192807d0296))) (q (q (w 0x313417482fb03d6 0x7ae31486bb0532 0xc8c286851716c9 0x3e407e819a868b) (w 0x97c2478a0307ba 0xd5627d84f684bf 0xe5607185411099 0x9c2203c43112bd)) (q (w 0x2f3a220c1af035a 0x219c624825f139a 0x1d5c152894f0e2a 0x123a12fc445130a) (w 0x234c152825f01fe 0x13c22289850eae 0x11960d187d684bf 0x2e0223cca090621))))) (q (q (q (q (w 0x1ecc26b449d8e8a 0x233c53887a8893f 0x253c53b86471026 0x233c30f840e8957) (w 0x29dc0b784991026 0x12664a784ab12be 0x12ae07f821d10d9 0x233a269c9f514e5)) (q (w 0x233a26cc84d180e 0x211c26ec909076a 0xf72277c1d7097a 0x66c39540e381c6) (w 0x9e400044f78a96 0x13fe5ca88fe84f3 0x219c3eb83f510e1 0x13921fac8731032))) (q (q (w 0xa82281c0df0806 0x225c43382a187d6 0x253c3368a8b1116 0x61c28085028a17) (w 0xd1a281c94f0c8e 0x113c4114347896a 0x225c4488c070bb2 0x2a2c28085051116)) (q (w 0x13a0a4c14f0292 0x113e07480ff037e 0x284a20fc41f009d 0xc4d441b5836a) (w 0x12d40fa851e8007 0x108c287853c8a3b 0x8cc07686948847 0x19fc0b783468467)))) (q (q (q (w 0xd1e314894f12be 0x20421283670815 0x151c39480ed082a 0x13d421e83b90bce) (w 0xd9e2cc84fb09e6 0x1c64144842307b9 0x4cc64389930102 0xd0c0e7440b92a6)) (q (w 0x3fc20545238af6 0x149e47f884710fe 0x136660384d91225 0x2cb21a3c429068d) (w 0x1442297c5590ab6 0x108c1f582b7098a 0x13ec09b85248a23 0x3a429cc71d1326))) (q (q (w 0x7d422e84b51636 0x217c0dd87ee8a83 0x3ec0c4435986b2 0x15861ae804e8abf) (w 0x12f4056c0ad1325 0x264a2b2c0ff0ac7 0x66a0eac95303aa 0x15c60ea80fb01ee)) (q (w 0x15042b2c565009d 0x15d6292804e8ae7 0x13a271c52909c5 0xff4364457794ee) (w 0x258427e85df0bba 0x15c02a821109ce 0x253c38a8c870ec6 0xf1a108c94d1582))))))) (q (q (q (q (q (q (w 0x21412d86550daa 0x238431b44e78a1a 0x26da2bec14f01b6 0x2c5c36780f907be) (w 0x1f40c343df8042 0x1c540a785028b0f 0x132c1f24503929e 0x14045bc86c5098a)) (q (w 0x207a1f2cc870ee2 0x21320aec15d04a6 0x13a129c42703fa 0x1582079c43d01e6) (w 0x63a2b0c0e901fe 0x2a4024c38f0092 0x1e8407887910f8a 0xe3e074863110ee))) (q (q (w 0x244a2cdc4170001 0x13ec4be459d847e 0x169656f884d096a 0x13ec060c4210181) (w 0x12b22d8cc07181e 0x170e28086c5096a 0x171e2ae855b0c45 0x1c5a2e5cb49009d)) (q (w 0x2adc1788463012e 0x4dc00245d9917a 0x132c1234005830a 0x1b1450186b10bfe) (w 0x1404526849707ca 0x17762a187ee848f 0x22122efcb390a5d 0x2042af45f78c1a)))) (q (q (q (w 0x96c18083228abf 0xefc32384b906de 0x253c4af82c901be 0x223c44285f71122) (w 0x622164c88b103a 0x6c392867f0e7a 0xe54525401b8e32 0x224c2fb836b076a)) (q (w 0x321c38c888b111e 0x2b04253894f02de 0x77441d4395929a 0x38a1dac1af0366) (w 0xc44422840b0846 0x21b443988671032 0x253c0b78c870e32 0x83c0d682e481c7))) (q (q (w 0x14fc282874e841f 0x1df466882d285cb 0x75438c85108817 0x2934470882f190e) (w 0x75652688ed1182 0x321c4c987190291 0x1c542018c768293 0x254c5bc85011222)) (q (w 0x4bc44481cd129e 0x222444281490a9a 0x161a0a4c01103aa 0x238428885710512) (w 0x1c6428188ed105e 0x7364a78647190e 0x30942e141d581f6 0x5240be81d51182))))) (q (q (q (q (w 0x2224285888483ab 0x5240ea84a7903a 0x4cc46041498022 0x22120eaca4d0bb6) (w 0x3fc0ea851f0266 0x175a0a4c149009e 0x3ac5e787b5034e 0x756438886d10ce)) (q (w 0x1eda0a4c0110292 0x8c0f54503834e 0x332c6128147105e 0x264c526811f05d2) (w 0x253c323817d12a6 0x47e14c894d1392 0x30ea0f5c14f0b85 0x7ac4608c1f068e))) (q (q (w 0x4408f80ff009e 0xa7a08fc1490ace 0x142c00e83230a2e 0xfac545855f0602) (w 0x207444b8889110a 0x1c64323811f1116 0x47e0088c87129e 0x47c0a4c01103a9)) (q (w 0x2eec1058186823f 0x756000894f0c8e 0x157421285fb055d 0xa942f2840f01b6) (w 0x12bc258843d06c2 0x25343ac894f02de 0x1f440d187ae83d7 0x82c144843a8417)))) (q (q (q (w 0x257c38e84ff084a 0x4f40d581eb096a 0x3ec07481d502fe 0x321c3b1829901e2) (w 0xa342ef808a83ab 0x28fc4d681db04a2 0x1a9c20883c90c2a 0xa2406d814b0dde)) (q (w 0x20c2208b550356 0x18a41a386a503aa 0x3fc26d85670532 0x32aa06dc0fb01ee) (w 0x14440cd807d0272 0x1c64323881d1116 0x3ec07b8c87129e 0x13c06d87b7112e))) (q (q (w 0x36e078811f01fe 0x272403582590001 0xa644a6895305f2 0xb9c17e850283ab) (w 0x43ca827b03b2 0xbe44e4806b00ee 0x75444b894d12a6 0x68c234407781b6)) (q (w 0x18a432488850532 0x1dc0be80f10f7a 0x1a740d180e081b7 0xa6406d899312ce) (w 0x1de0be8077110a 0x292c27d835919b1 0xe2c48a84b50e3a 0x113c074845d0966)))))) (q (q (q (q (q (w 0x3fc0278077023e 0x313c66b871c81b7 0x12cc25a838b01b6 0x13c22e835d122a) (w 0x47c03b80e901fe 0x117413b83d481b7 0x12f429341d58022 0x4dc0ea804f0266)) (q (w 0x4ce08f80111326 0x4dc27d85250a3d 0x17dc4c980df12be 0x1dc28d811f0266) (w 0x14541c1413381b6 0x14e42928acd096a 0x1a742b1804f08ba 0x233c0be8993026e))) (q (q (w 0x47c03b80db0266 0x51c10782e880ef 0x24e206dc299189a 0xd1c3c980110516) (w 0x4ce008887f10da 0x29dc21481a70f25 0x5f4099804f0382 0x4443f886d10ce)) (q (w 0x24e42eb413380ee 0x191c099895312ca 0x4403b8867129e 0x4cc03384788267) (w 0x1de008811f00ee 0x445e781a3183d 0x47e074810b00d6 0x53427e84330a59)))) (q (q (q (w 0x24408f88890f2a 0x1d6415280fb01ee 0xf8c58d843d129a 0x61c0fb895f0e3a) (w 0x42c035894f0c8e 0x13c0fa84b501d2 0x26a048c07701fe 0x13fc0fb8091034a)) (q (w 0x321c4a787630c8e 0x7d425a817d062a 0x3fc027810b00d6 0x6d2048c07701d2) (w 0x72c4c1409b8376 0xbbc29181691616 0xf4457883af0b2e 0xdc2a98a970206))) (q (q (w 0x244555809b142e 0x7d41c286310216 0x5f407480ff009e 0x2c420e403780ee) (w 0x2460fa8385096a 0x24402784bd046d 0x254c4c9806b1996 0x4aa048c03700ee)) (q (w 0x254c1c2806b14da 0x254c365895e8163 0x2c605880768207 0x147408fc47f0205) (w 0x12095c4510532 0x4ac03b41339292 0x1afc182412b806e 0x185405a84c7058e))))) (q (q (q (q (w 0x31340a3822b108e 0x147c25e84bf0532 0xbc4003811f009e 0x1a94035813717f6) (w 0x18a44a989931392 0x2440588077129a 0xde0958001006e 0x246008825f10e1)) (q (w 0xbac0d3806d0f25 0x12442f98611073a 0x63c24d845901ca 0x197c1e5836106f6) (w 0x1ac50e841b083a 0xb5c40c887310d6 0x1192058c4210022 0x13ec1f180b11522))) (q (q (w 0x2445048a77180e 0x159c0be80fd13aa 0x321c3b1871907fe 0x253c385864710ce) (w 0x1dc16b81f5009e 0x24601b801110fe 0x282452d83610205 0xb5c0fa804f0122)) (q (w 0xde008803700ee 0x115c4d18393031d 0x13cc37383cb087a 0xffc09b828909ea) (w 0x2c630487d68123 0x1ac50e865f10be 0x108427d8091030e 0x159c53b84bd180e)))) (q (q (q (w 0x321c38c881910d6 0x444a7870b0c8e 0x219c24b88708123 0xdc03b80910022) (w 0x3f4008887f10ce 0x2d8404d4091809e 0x2bec00183b90002 0x21e4035843d08c2)) (q (w 0x6fc0858b1b10e2 0x159c074809100ce 0x219c435803700ee 0x158c62440038022) (w 0x24643f804f1326 0x2440338a4d10e1 0x4443380370006 0x150c3f283ce8007))) (q (q (w 0x8ac2b985070f52 0x98c17883b9000e 0x1d140358075026e 0x243400180771482) (w 0x4569804f006e 0xee458080068137 0x123413185d9134a 0x266439f806b026e)) (q (w 0x254c4c9811f0efe 0x243403b8573130a 0xc02780ff006e 0x40e2b1889681cb) (w 0x13c07f80e50136 0xdc2a0409b8006 0x47a04dc09b00ee 0x39607f8077097a)))))))) (q (q (q (q (q (q (q (w 0x2e5c42d412b8006 0x4ac476418f83b2 0x13c07f809b149a 0x394027412b8006) (w 0x39609588970006 0x105c50b881b0001 0x11841dc8bcf1062 0x2c6c00382cd00d6)) (q (w 0x3a422784210216 0x261408f895f0e7e 0x12d404d8003006e 0xe03b80e503ea) (w 0x3940fa84b50d89 0xc04d888900ee 0x16c425e81328007 0x117c382403787a2))) (q (q (w 0x1de0748bb3095e 0xfea04dc8650765 0x120c51c40e586c2 0x23b43e085f505fa) (w 0x68c028410b983e 0xd3419e81a88257 0x31740ee41338686 0x6a651b887910f6)) (q (w 0x6b40f188ef0a31 0x6a414c89b5086e 0x1a944a689c90456 0x1c00880030c52) (w 0x197c60e837c8353 0x13e41b484630872 0x694491832c836b 0x8ac43d89250f26)))) (q (q (q (w 0x18a43528001000e 0x23bc04541cb8022 0xc242e384d483ab 0x78c141828105d2) (w 0x52c1da81d51736 0x1afc25f830483d7 0x2c542b180b5014a 0x7ac41f83d3098e)) (q (w 0x1dc4003822b0022 0x1a944a689c9190e 0x4dc07f86290c92 0x290403f8745028e) (w 0x296000894f0c8e 0x7ae141828109a9 0x11402780a50395 0x4439380010352))) (q (q (w 0x238404540a58006 0x22e0a78bb9105e 0x7ac2ac85570ad5 0x6c44a68ac103aa) (w 0x23a20d4c22b0c86 0x1ec0d481b18b86 0x61c02780fb05c2 0x22c3a2899315c2)) (q (w 0xc0e5894f0c8e 0x22e0528001000e 0xee42f383551571 0x7a4587830d0616) (w 0x29609b8877146e 0x28240bf81ed0799 0x294022804f0122 0x206443980070296))))) (q (q (q (q (w 0x191c643877110f6 0x1cfc4a68759129e 0x440018727130a 0x1c5d081e88123) (w 0x4443d88770116 0xc0a052c06b0006 0x16541e682130d82 0x21fc5048c470066)) (q (w 0x294022804f15ee 0x1c2db8091030e 0x1d1c43d887310ee 0x253c3238c870ee2) (w 0xce00180110e4e 0x1b422381a30f69 0x840d2879312b6 0x27745268a030e32))) (q (q (w 0x21cc0be8c8707ea 0x3124438887b1032 0x27ca019c0110066 0x246001817d07da) (w 0x179c2f184710899 0x1bfc0488545014b 0x3fc07d80f10512 0x51c0a7894d0eb2)) (q (w 0x65a0d4c3b50532 0x178c08885b9044e 0x8c07680db0a8a 0x6a44a98c4d05d2) (w 0x1d644e48261076a 0xa640a3814b129a 0x25343ac82990d46 0x10b41a540238006)))) (q (q (q (w 0xee427a84fb01be 0x1dc40ee85a30aae 0x16dc4c2873f190e 0x89c1ad864a81b7) (w 0x272406d830d0616 0x158c0a3814b129a 0x4dc07f8b150976 0x2443bf8007076a)) (q (w 0x13c07f8b15097e 0x1c9c0088023008a 0xc019808b000e 0xf142d14023826e) (w 0xbb406f884d0616 0x1dc438c86ef0876 0x23844c2873f190e 0x1c420540918b6e))) (q (q (w 0x24414480fb12a6 0x2ee441785b7164a 0x53c0a58023128e 0x191c6438747000e) (w 0x8e0018033129e 0x2942a283ed14d1 0x6bc11780090dfa 0x1140bc82991776)) (q (w 0x25343ac801109b6 0x170c4724071809e 0x21345b280848123 0x39c0cd86570876) (w 0x15c02a85a2810b 0x170c59288e1010a 0x321c3a387190b6e 0x191c0c389850e7e)))))) (q (q (q (q (q (w 0x1c1da80db929e 0x264c07d80f704c2 0x3c403880910362 0x264c02780f701f6) (w 0x1c39380230e8a 0xcc4a786470116 0xd9c42640238006 0xa6452e83d1118e)) (q (w 0x51c0a581370aa2 0x1c64482883711de 0x1d644a7816f190e 0x16944634033929a) (w 0x24242b288ad0676 0x4443b8c870e32 0x241409b80330006 0xc4a3801110ee))) (q (q (w 0x187414b40338046 0xc3c0d1894309f6 0x18a432482990442 0x81c5b4813d005e) (w 0x154409b8a5d07a2 0x42a038c0230006 0x1c402880110346 0xe5c0424051829e)) (q (w 0xc4435980811236 0x29741dc83d110da 0x21cc40c887b1892 0x253c38c816f00a2) (w 0xc0088551190e 0x52c09b802304c2 0x11ec19a4051828e 0x7ec4a9894306ae)))) (q (q (q (w 0x149401780e909f6 0x2ab40be833b06ba 0x158c2ec84ee80e3 0xc038804f01fe) (w 0x132c26286c880e3 0xa2439583cd0a96 0x20bc4a68ac1039a 0x160446a814f11c2)) (q (w 0x1902042cc870e8e 0x3ec0f38953004a 0xf32012c94d1582 0x94144808507ba) (w 0x2384665858111aa 0x16640388bb9105e 0xcc0a7813d026e 0x8c0288c870e8e))) (q (q (w 0x13c2d884788067 0xcc624887f00ce 0x440288c870e32 0x92c11940338046) (w 0x2eec07b81af00aa 0x402028c02102f2 0x131417f84cb062e 0x16043088c0911aa)) (q (w 0x2064439887f17ee 0x22dc07140558022 0x2e419580550926 0x2da411089610b4e) (w 0x1d8c3a38551040e 0x21ec43b8021190e 0x253c323818700a2 0x98401980031326))))) (q (q (q (q (w 0x15600880230b32 0x25ec2d586f913d1 0x12d438e84fb1282 0x1c6022845d122a) (w 0x12ac042c5b110fd 0x1ac038804f01fe 0x1c6432380e9030e 0x154643894f1326)) (q (w 0x8c01980030022 0x8441c684e680ab 0x21fc0a4858107fe 0x21dc0108c870e32) (w 0x21c4501881910e6 0x253c323818700a2 0x166413080031326 0x62c18940718022))) (q (q (w 0x21ec438807101f2 0x14443b88731032 0x264c32381870042 0x16640018011129e) (w 0x15401982610046 0x11842ee856880a3 0x105c198883106c2 0x23b446080a90b02)) (q (w 0x2b042e180e9183e 0x61c0358993129a 0x1c6048894f0c8e 0x23dc47482471225) (w 0x3fc02781cd00e2 0x61c01080550b32 0x1444c9894f0c8e 0xcc00180110046)))) (q (q (q (w 0x125c2e1804e80a3 0xcc008805110e2 0x3144174403380aa 0xfcc2ce405185f2) (w 0x28d417b82cb119e 0xde44f382230426 0x2942a381e305a2 0x1104144872b0dfe)) (q (w 0x16640a5814702fe 0x136c31486a50eb2 0x33a402880ff01f6 0x272414c80230aa2) (w 0xc0198001129a 0x2cac19c40558022 0x144078805516aa 0x4011801119d2))) (q (q (w 0x25344e4894f0c8e 0xa6400185510066 0x1e7c0d38c1e80ab 0x2ee4512806305d2) (w 0x4008814f128e 0xa64001894d1392 0xfa41e388168117 0x8a2071c91311da)) (q (w 0x1bb416380e307ce 0x9a413280e713ce 0x3ec03d81af0446 0x61c0bc8bbb01ee) (w 0x1540458b551326 0x401185990532 0x253c38a8647190e 0xcc4a687591392))))))) (q (q (q (q (q (q (w 0xc340f5899080ab 0x231c46188cb0117 0x1ac03f82f100a2 0x2ab42b0895305f2) (w 0x25344e481370296 0x1ef2028c6290d4a 0x13ec4bd87510322 0x117425a83430e3a)) (q (w 0x3c40278915008a 0x2d544c9874501d2 0x1464a7864700a2 0xb8c2be82f71995) (w 0xde418682230506 0x27240bf80fb05a2 0xc5128947129a 0x38e0a7882f0022))) (q (q (w 0x254c174807f0115 0x2ee451288e101c6 0x440a7814b128e 0x18a4352894d1392) (w 0x6cc27b408b8006 0x15ac2c088ce81c7 0x2b0446388cb18a2 0x28b2073cb55129a)) (q (w 0x39c1c7833103c6 0x1ac03d804f01c6 0x1d1407480f701f6 0x22c5958993030e) (w 0x1664008805500a2 0x253c32380010046 0xc019894d1582 0x25cc06c884c80a3)))) (q (q (q (w 0x4dc6248ce910da 0x101a02ac00102fa 0x96c0cd408b8996 0x21fc04582b715ae) (w 0xf7c027804908d6 0x1e4467488711406 0x1e4c035807f00f6 0x2cac4c9818710da)) (q (w 0x5bc38a805516aa 0x321c4a787190c8e 0xc00085990aa2 0x21ec40c887310d6) (w 0x13ec0b540558022 0x3661e881b509ea 0x36443684ab05f1 0x19c0278c870e32))) (q (q (w 0x4dc09e8c490fae 0x321c38c808481b3 0x874027886d010b 0x21c2073c01100ce) (w 0x36407380110b86 0x8c01980550002 0x13a080c01100a2 0x39c4388101092e)) (q (w 0x8c019805100aa 0x15406c89930022 0x4011801100a2 0xd8419840238066) (w 0x146223824c8067 0x15621e84fb03c1 0x54c207839709d1 0xb242fb89b3109a))))) (q (q (q (q (w 0x321c38c888b110a 0x5fc449894f02de 0x219c07b80fb0336 0x207444886590166) (w 0x2cec1cc837281b3 0x39e448888f0e1e 0x137c0de82310a0d 0x178c2f380a5042e)) (q (w 0x3641ff80e705c2 0x2419286fd0dca 0x222c07f80fb01ee 0x2b04433888f103a) (w 0x1964059894d0eb2 0xa6c12740099122 0xee42f385070b3e 0x13ec27984f5087a))) (q (q (w 0x2214164884d1112 0x1d64643871910ce 0x224c4c2873f129a 0x444a9803b0cb2) (w 0xc011888f1122 0x2d941cc84e8814b 0x66c0a9870f1676 0x9ec14d81d90a1a)) (q (w 0x207444584db08a2 0x25345608c870e32 0x1ac32c80b304c2 0x223c44889530076) (w 0xe3428640d987fe 0xffc06c8889003a 0x244a9803b014a 0x223c40e86590166)))) (q (q (q (w 0x321c38c889110ce 0x8c44980030022 0x1eda004c13704c2 0x219c07885610256) (w 0x2409b80230022 0x22241ca8574814b 0x292c426825309f6 0x1c6440e888b110a)) (q (w 0x253c0b78647190e 0x13a06cc1371126 0x1c9c00880450206 0xd2a073c0030046) (w 0x2c94286842d004a 0xe345bc86c50a02 0x1dc43a387190b6e 0x39c444801d190e))) (q (q (w 0x254c02980d907fe 0x20744458009014a 0xc0088867111e 0x98401188931122) (w 0x221429882ba8013 0x264c07887b7014b 0x8c00888670012 0x2d34019870e81cf)) (q (w 0x13c4c980e901ce 0x61c03588670e8a 0x8c4a786470012 0x36a019c0030022) (w 0x3dc0278033008a 0x244c9874501f6 0x219c447881d04c2 0x253c32388910e4e)))))) (q (q (q (q (q (w 0x8c44980030022 0x3dc1cf83728013 0x225a019c0ff01f6 0x25345608891059e) (w 0x223c008886703c6 0x3c428140458006 0xc44780630f2a 0x24000801110ce)) (q (w 0x13aa073c0231126 0x1fc03d8101857e 0x264c4a982e905ce 0x40f1804501ce) (w 0x2724433888f0012 0x224c0018011129a 0x10fc35840098046 0x205c2808b25077a))) (q (q (w 0x1c5464387470b6e 0x4041734045929e 0x12cc1b0811281cf 0x129c1d1881e8203) (w 0x1e54080845d08c2 0x223c44181e300c6 0x2a44a68ac11126 0x3c43db80ff009e)) (q (w 0x170a054c0e910ce 0x11740718889029a 0x253456081010ad6 0x1c40a6888881c7) (w 0xadc59689150336 0x216c23a83f7096a 0x38c0ef82df1812 0x225c045858111aa)))) (q (q (q (w 0x3dc02780a90002 0x222c07480ff01f6 0x1664433888f103a 0x1d8c3a388930012) (w 0xc0088023190e 0x1fc07382e880e3 0xd12054c05303c6 0x2a444b80250116)) (q (w 0xffc1788889003a 0x4dc06c806b00a6 0x2724038899312a6 0x224c643894d0e32) (w 0x223c40e888b1106 0x8c00888670006 0x3b411a40258012 0xb441bc80590492))) (q (q (w 0x16607b80fb02fe 0x280c44b808b055d 0x33a4024888908d6 0x1ec65b87910756) (w 0x1e5402c818700d6 0x220c0be826100c6 0x1664447881d1116 0x224c01285510012)) (q (w 0x13c001894f0c8e 0x8c008886701fe 0x22c01986408093 0x1f62031c94d1582) (w 0x53409d888902ba 0x20741ff889700c6 0x13c4498003111e 0x8c008886701fe))))) (q (q (q (q (w 0x12600480490002 0x11cc02d819b06c9 0x213435981ab04a6 0x5fc02488851366) (w 0x1664447881d1116 0x321c38c88930012 0xc4a7816f0c8e 0x8c43380f701f6)) (q (w 0x1b415d40498022 0x20741ff889700c6 0x3c43db8893111e 0x191c024818710ce) (w 0xc0088023129e 0x3c43db8049014a 0x126011801110ce 0x9444b85f5195d))) (q (q (w 0xb7c0018c870ec6 0x4401188670092 0x61c02d86b28093 0x13344a5405b80fa) (w 0x14340cd83e912b6 0x207444581e704ce 0x444338003111e 0x18e13087190046)) (q (w 0x253c32381a305a5 0x1ac09b888305e2 0x8c4a989930012 0xbf444b406d8092) (w 0x18c173806d0f6e 0x2724643889310ce 0xb4c1ff8053129a 0x222400e894f0c8e)))) (q (q (q (w 0x4dc441800905e2 0x8c4a9806b1326 0x412031c0490022 0xb4c0318001034a) (w 0x24441817d05e2 0x4dc4a78647004a 0x1244c9895300d6 0xe00180110046)) (q (w 0xa6c44b819b0a21 0x32dc2af800108a2 0x254c0298003110a 0x222c0be80491326) (w 0x1c640128867103a 0x8c4a78647190e 0x2a40c440038022 0x2633f86bb030a))) (q (q (w 0x10f44bd84fb0561 0x8842d985430bce 0x25343ac82991776 0x107a011c3d10ff6) (w 0x253c336871d180e 0x12625f804e804b 0x2512029c5f507c9 0x224a031c839071a)) (q (w 0x1b64448795071a 0x4942e885430e85 0x7d440585810d92 0x12d4262850f009e) (w 0x257c06f8a770116 0x201c409896b101e 0x2b04643874707fe 0xe344074071929a))))))))) (q (q (q (q (q (q (q (q (w 0x310a045c8050f16 0x109c426836b0a5e 0x2f62052c4bb096e 0x12f417240a98f66) (w 0xa5206cc4d910de 0x151c39484150faa 0xfac51d8a470bc6 0x25343ac88071026)) (q (w 0x38e4a7866d0846 0x231c46785f50319 0x1c3435d80ca81cf 0x2960528a4a8203) (w 0x10542ca89c10385 0x21342db858d0c16 0x204c5c28a4b07d6 0x1fcc3fd8801101e))) (q (q (w 0x1d1c4a7866d100e 0x141a081cc870ee2 0x10041b587290a92 0x12f4603826b082a) (w 0x253c33683eb14ee 0x10243888bfa820b 0x8a085c34f069a 0x13d40b48137034a)) (q (w 0x122011c3d10006 0x1c742a887ad039e 0x19b427d8b370e5e 0xf44407894f0046) (w 0x110c56b40238006 0x2eec501843100ba 0x31845008b6f02ee 0x253c38a88070f9e)))) (q (q (q (w 0x1e2c389895a8093 0x19b402481a3034a 0x1fec2cc83ff129e 0x8c0018805101e) (w 0x1262608a208047 0x16b45c583f91595 0xba02ec3d119d2 0x1742a881590092)) (q (w 0x1760118199033a 0x23a2088c78f0f3d 0xa6408884350f1e 0x19b432482a700da) (w 0x29944a7862901be 0x12d40fa892c80db 0x67c02e806c8223 0x1ffa011c0230332))) (q (q (w 0x8e00180230216 0xdb202ec51316bd 0x431f832705ea 0x30f410a82870876) (w 0x1dbc5b2895b0742 0x1f3c0d2878b024a 0x1c6c39787ad00ba 0x1aec32487470ee2)) (q (w 0x253c3148c870cda 0x201c3f987fb101e 0x172089c0230006 0xe443ec405d8b6e) (w 0x1c02095c8930f2a 0x2fe05f858900ba 0x257c38e8513054d 0x321c3b880bf096a))))) (q (q (q (q (w 0x288425a8588817f 0x2fc05787ed0dd6 0x1741028a20817f 0x4ac05f8489054e) (w 0x1c643877100da 0x6640cf819d0046 0x1cbc38940238226 0x203c525894f0cda)) (q (w 0x1b601180031002 0x1e414281e304dd 0x1f7c3f687890fd2 0x3364354802e80f3) (w 0x27f40cc80df19ae 0x8c03680bf833e 0x202c17e83508047 0x1d4c40987130f5a))) (q (q (w 0x1fc45a389ba80db 0x44e3c487ab0fd2 0x253c336872f00d9 0x1b60018023101e) (w 0x1ea43c385810581 0x44c5198969086a 0x4ee4978a208227 0x67c0cc81130fda)) (q (w 0x1b60368113833a 0x124519857b13f9 0x6740cf8199005e 0x8c03687530a9a) (w 0x1745df40238006 0x321c2c08771024a 0x1fec40788131016 0x44c0118003000e)))) (q (q (q (w 0x1f3c0d280708093 0x40c012805d156a 0xc3fd880f1026 0x966438771000e) (w 0x176643877100b9 0x1b651382a712bd 0x4ac036805d0275 0x940ce819f0332)) (q (w 0x8e0248023000e 0x1eb4409871306fd 0x13ec0608a64804b 0x253c336853b12be) (w 0x43425485a88093 0x10f461f850680bb 0x1b64a687590bce 0x1c638184d10f79))) (q (q (w 0x121a060c1110981 0x8f400041038376 0x25e04b8000821b 0x2088c1ff0001) (w 0x24c000411383e2 0x4ae13082408127 0x204cc0990001 0x9845b6413b83e6)) (q (w 0x51e5518000827b 0x29e20a4c9950001 0x3084000414b84c2 0x5663ad8000829f) (w 0x20aeca810001 0x1a2c00040d781ae 0x5de3fa800082d3 0x20bcc76b0001)))))) (q (q (q (q (q (w 0xdc4000417d90b2 0x63648e80008317 0x20d4c8bf0001 0x2844000400d801a) (w 0x6c66068000835f 0x20d9ca8f0001 0x42400041b59652 0x6f655380008213)) (q (w 0x8320e5ca890001 0x29fc00041cd84c2 0x1be0378000839f 0x2044c0890001) (w 0x1b1c00041d598e6 0x77e3b3800083bb 0x20f0cca70001 0xea4000408d811a))) (q (q (w 0x2ae055800083cf 0xe9a000c0870001 0x884138408784c2 0x44001805e83d7) (w 0xd840c740038046 0x15742ab85e28047 0xccc59b820880bf 0x1ac02a418f87a2)) (q (w 0xf441788ab709ea 0x7642bf896280ab 0x258c10c813c83e3 0x17c209ec54d0062) (w 0x35448241f388c6 0x7de15181f481ab 0xbf40a080230985 0x253c38586290d76)))) (q (q (q (w 0x37606e89868047 0x50604a811b04ad 0x8fa0fdc5bd12d9 0xa417941ff88ba) (w 0x8165bc88708053 0x602103c3070005 0x546001831f02a2 0x30ba100c2010005)) (q (w 0x2e942d184fb0772 0x1b42a289090b6e 0x57c22d828f0d46 0x25343ac87810e82) (w 0x16dc1dd406d8006 0x82e0f489088413 0x2542104c2210412 0xa4c2dd85bd07fa))) (q (q (w 0x65c4838a1f1606 0x241448980d50d46 0x1b4017820910f6 0x321c3b18719000e) (w 0x25343ac878112e2 0x1aa446342098442 0x4e2107c1e9041b 0x144451985070806)) (q (w 0x23dc465880f01aa 0x1c64107887b107e 0x4e6314867f190e 0xba107c20b1225) (w 0x16dc2fa8a670cba 0xc6a108c00303ba 0x1dc410886a3051e 0xc4a68759190e))))) (q (q (q (q (w 0x2dc05982308423 0x9d4035818712a6 0x31140ec802b0492 0x16041678b67170a) (w 0x19fc64387470a8a 0x81c3c089710c52 0x7ea015c139041a 0x2c0c1498a67098a)) (q (w 0x241c21183eb143e 0x232c48280d50d46 0x1dc438c802b10f6 0x1d643c08971190e) (w 0x844003402b929a 0xa059c2010412 0xaac00141d98552 0x82611d800283f7))) (q (q (w 0xa086c10d0005 0x59c001420d8fba 0x57e0af800282cf 0xa0b2c1650005) (w 0x55c00142118632 0x5860b0800282af 0xa0adc15b0005 0xc7c00142138636)) (q (w 0x8661908002842f 0xa10ec31d0005 0xad40014117822e 0x89e1a480028447) (w 0xa114c83d0005 0x51c001422b90fa 0x8be3e58002828f 0xa0aec15d0005)))) (q (q (q (w 0x1efc00142319552 0x54e10381528467 0xa11ac9310005 0x2144001418b8316) (w 0x8f661780028477 0xa120c93b0005 0x294c00141f983f2 0x6c60d88002848f)) (q (w 0xa124cbcd0005 0x11dc0014107820e 0x93e4bf80028497 0xa128c98f0005) (w 0x81c14e4253933a 0x73e0e7800284b3 0xa12fc45b0005 0x23c0014027804e))) (q (q (w 0x2260448002811f 0xa0eac1d50005 0x19bc00141dd83ba 0x99e46f800284c3) (w 0xa055c0ab0005 0x2a3400140018002 0x186030800284d7 0xa13ac2070891)) (q (w 0x81c2aa404b8096 0xe1b1800284ef 0x2202cc20700b1 0x28dc2f34009840e) (w 0x2e607b80b90176 0x290405dc06b04f1 0x8d40de818a840f 0x8340f9418b82be))))))) (q (q (q (q (q (q (w 0x9441af81bd036e 0x2c443f41bd822e 0x204c30487ce8163 0xa4402780b10e8a) (w 0x62c0de81370422 0x321c31487190cfe 0x62e05982010e4e 0x6f6148821102d9)) (q (w 0x303c25e84d30e31 0x187c5da88ce83e7 0x7ce4fe81f31212 0x9d42b181ad09b9) (w 0x6b631484db01fe 0x200440981051019 0x51400b81ad100e 0x136c26c84fb0466))) (q (q (w 0x11e464387190442 0x62c39381bd009e 0xeb200bc2010166 0x117429a88cd055a) (w 0x62e04b8278820b 0x35c13c41ad8cbe 0x13ec11981ad040e 0x41402781dd180e)) (q (w 0x321c31487190cfe 0x5c05982010e4e 0x804393810481af 0x1d1424f40b38166) (w 0x19fc10b813702be 0x2cc027862908f2 0x5e008801701ae 0x2ce51b8bf70bc1)))) (q (q (q (w 0x25c037803f130d 0x1be0f480c0807f 0x257c38e81a50e99 0x2dda037c1a300de) (w 0x1dc403780d794ca 0x884003820f190e 0x1d6410e828f0d46 0x1be00b8201129a)) (q (w 0x21da0d6cb7316ed 0x16dc29441bd83d2 0x25343ac86a301ce 0x68c0d289e481cf) (w 0x1c6409c8207805e 0x1c1078201190e 0x5c110806f0402 0x1c64015820680df))) (q (q (w 0x1bc10b402b990e 0x5c01f823a80df 0x6e209cc06f021a 0x4e411782190316) (w 0xb410f413980de 0x44c0bb817d0b26 0xb608b825106be 0x812089c52f1185)) (q (w 0xb40db4177908a 0x1bc06c804f049e 0x43464387190e4e 0xb610b8139002e) (w 0x1ac2a28537130d 0x18a433f81870122 0x48a037c78112e2 0x1bc02741239476))))) (q (q (q (q (w 0x261c25e80e480df 0x48c0c3806b00de 0x253c38586290cfe 0x1b142e1877e80df) (w 0x83c037880f11d2 0x5c0868221000e 0x6da037c02d026e 0xe02072c24f0b36)) (q (w 0x1322091c87b0096 0x2fe41e18557008a 0xedc2d185a1009e 0x8407485b701ca) (w 0x1c9c11081871326 0x1e043a086290cfe 0x1cbc3284045821a 0x1c6409b8017008a))) (q (q (w 0x1c037802d190e 0x48c4074045821a 0x19fc037804501cb 0x11601681370c52) (w 0x1ac22981870115 0x321c33f871904f2 0xb409b80170c52 0xb3c4744045808a)) (q (w 0x39c04882e10dea 0x138c4c9804f1922 0x2a4107817701b2 0x1c640168137000e) (w 0x25c44a78715190e 0x11400b87810e82 0x2132037c10d0442 0xac48988cf10de)))) (q (q (q (w 0x1bc6438719000e 0x5c022855102ba 0x61c03581ce8057 0x5c314867f0152) (w 0x1be022802d026e 0x25c42c0891f01b5 0x264c07d80f70f02 0x22c42380da8117)) (q (w 0x22e4c980fb01ee 0x22c487832f11cd 0x5dc06c804f0122 0x19fc38c80e50152) (w 0xac0378629190e 0x1140168137002e 0x1c5458c8bf8802f 0xae027894f1326))) (q (q (w 0x66c50183dd12b5 0x3f440c887b0a1a 0x61c02b8bf901f2 0x13c01581850e8a) (w 0x321c38c86290cfe 0xae4a6875911a6 0x292c426837703f9 0x1c64314867f084e)) (q (w 0x1d044a7816f190e 0x321c3a381130f02 0x1162a8815c805b 0x1be2ae855b139d) (w 0x7b200bc011002d 0x2c5c1ee82db02fe 0x2460b281f88117 0x3a40b28b231629)))))) (q (q (q (q (q (w 0x2ac0b2804f02d2 0x65403840db802e 0x2240598521097a 0x1c1c3ac871903be) (w 0x321c21e80cd0142 0x36c1ea8467129a 0x2ac0488165009e 0x6bc0224071802e)) (q (w 0xfc06e4045821a 0x2ac03880450132 0x67c4f2403f802e 0x3640274045833a) (w 0xfc0558c870e32 0x1c5a01fc01700e2 0x2ac25e84c10212 0x24c23e407182ca))) (q (q (w 0x1c458a80e900c2 0x13c3f287ef08c6 0x5940fc87270156 0x562030c03f002e) (w 0x5c08681f902c2 0x1c9c10881e480e3 0x37401e81690016 0x6bc0a480ab0132)) (q (w 0x5c01f806100e2 0x321c38c8044807b 0x4400b8061007a 0x9440be800c802f) (w 0x6240f78c1e801b 0x203201ec94f0c8e 0x239a01fc80b03d2 0x11647488e503d2)))) (q (q (q (w 0x2004402871b0941 0x6f443d4061901a 0xfc407407190f2 0x6dc0e5835e807f) (w 0x88410b4091822e 0x2ce42a879c8143 0x191c0c380211325 0x82c4874021929e)) (q (w 0x28242228126819b 0x1c2c02783fb0bb6 0x5e42cb40db929e 0x25c20e85790762) (w 0x49204bc1110712 0x15fc03584531482 0xd7c09d81b503c2 0x8740e981b703b2))) (q (q (w 0x5c2bd804f022e 0x4344a786470aa6 0x1114279887081bb 0x2ddc52384fb087a) (w 0x1d6443f887b10f2 0x321c4a680dd0ee2 0x15ec027821d051e 0x3760868553002e)) (q (w 0x3664a7866d01b1 0x5c072c1d3036d 0xba073c10d0aa6 0x2740d3803d034a) (w 0x18409d832900d6 0x34c0ec83d506be 0x88406e80e70016 0x5c10e8117021a))))) (q (q (q (q (w 0x22457685768017 0x3404889fd0bd2 0x7ec111835303a6 0x45c00b800b041a) (w 0x1d34474400b843a 0x12f453b871d0d8a 0x2e0058216801b 0xf64098b4910fd)) (q (w 0x2464028509162d 0x59c1ff802f0056 0x13c04b81b702b6 0x4342a980170af6) (w 0x392015c00b026e 0x2c2a9801702ce 0x12d42514097821a 0x276068802f095e))) (q (q (w 0x6340db80c902b6 0xac2a9800b002e 0x25d206ec097021a 0x25c06e804f093a) (w 0xac4a786470e2a 0xae086800b026e 0x13c01e8a6502c5 0x6dc11a81670b22)) (q (w 0xac005813706a6 0x5e45574097802e 0x37647589b10352 0x3a40c3806b0081) (w 0x1064a789930c8e 0x5c0b380dd036d 0xc4020806081bb 0x88408881a90716)))) (q (q (q (w 0x32404e4031821a 0x37401881b7046a 0x25c00b800b026e 0x2b7c66c402b8056) (w 0x150c46b84d9097a 0x57c0b381b703a6 0x13c01e80170442 0x1d044a7866d026e)) (q (w 0x2c04b802b0f02 0xac02780d9021a 0x172c0c0402b812e 0x154c0d9857b0cbe) (w 0x74c19a81508063 0x59c018894f0c8e 0xac0058137002e 0xc201ec1b10aa6))) (q (q (w 0x2e92018c13702b6 0x21e443885b70a12 0xbc0488b4910f6 0x7742bd804f0062) (w 0xac0058137002e 0xc601e81b10aa6 0x10600b815b0205 0x2c09b80bb030d)) (q (w 0x1864a786470056 0x104c0c680410f9d 0x20144008975009e 0x253c38a8061101a) (w 0x6c42a9803d0062 0x2e0058137002e 0x94c083827d0425 0x2c0158017029e)))))))) (q (q (q (q (q (w 0x4fc256400b8022 0x664005402b896a 0xf640238ace8063 0x2244fe81b70286) (w 0x4ec19480930132 0x45c000835f011a 0x2ac0278017021a 0xc610b80310016)) (q (w 0x5c018800104a1 0x51c0e940018016 0x58408181e70126 0x600580170002) (w 0x30f44a289251071 0x5d412a818304e2 0x20ac476400b8f02 0xc615c821c802f))) (q (q (w 0x9c403a81ad1861 0xfc0038063041e 0x321c3b8894f0cda 0xf6022878102ea) (w 0xfbc3af87af0895 0xbc00b8a6507e2 0x253c3368647034a 0x874147805f034e)) (q (w 0x1544096894d0eb2 0x18c21b84e4802f 0x19440b5875f0772 0x5ec0d184fb166e) (w 0x5d44a7866d0e2a 0xa3c4a689c90f02 0x18c5124041843a 0x10c2e180b2808f)))) (q (q (q (w 0x30c461e828502fe 0x11c138864305d2 0x15440208a6502d6 0x321c3a3894f0cda) (w 0x1d644e4878102ea 0x10610e828f129a 0x102021c3d70809 0x5c034821d018a)) (q (w 0x8842a88209025a 0x1b44048b76802f 0x1a8c0668c870ee2 0x106003894d0eb2) (w 0x321c3b8800701ae 0x25343ac86a3019a 0x87414789a1034a 0xa3c02040618442))) (q (q (w 0x18401e821d0452 0x8840008031002e 0x28cc5e08cd6802f 0xc601781a71286) (w 0xf611081a50015 0xf411080310015 0x2e10b8001002e 0x61a00bc26905d1)) (q (w 0x1812018c95300b2 0xb4432180b5098e 0xf60f1878102ea 0x253c32384410061) (w 0xb8a018c78102ea 0x70a020c29305ee 0x327c0768b030ab2 0x3ec11682250a8a))))) (q (q (q (q (w 0x110416880310172 0x1e044b8817512a6 0x27240f180410eb2 0xb0c2264061929a) (w 0x163c39c873b0df6 0x184c2a7846d0742 0x76c16f82e112ba 0x3ec2fa8c870ec6)) (q (w 0xbec10a861280c7 0x1041378271019e 0x15c098404180c6 0x65c283803b0b7a) (w 0xf201dc0cf05a2 0x13c12b88cb104e 0xba407480f701fe 0x78c035808305c6))) (q (q (w 0xf64a689c90062 0x162c23783e30529 0x17542e98ba50e52 0x178c14085c10a8e) (w 0x1d1c2fa8a47081a 0x1d6402f89c9190e 0x24144848057929a 0x17c15e803d106e)) (q (w 0x9201ec94d0eb2 0x202c4c88c3d034e 0xa3c0ec81b9007a 0x2c10b821d0442) (w 0x1664000878102ea 0x170417f86bc807b 0x2d423684050b7e 0x16045238c0912ee)))) (q (q (w 0x21cc40c887f17ee 0x874110828f00bf 0x1d8c3a382bd042e 0x1e040ba8c870ee2) (w 0x21dc43d894d0eb2 0xf6000800b007a 0x1f32034c1e9000d 0x284034406d859e)) (q (w 0xa6c03f803a80d3 0x242c35180611606 0x20fc47b891301aa 0x1e044b882bd00d2) (w 0x1dc94d0eb2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1589294),(1,8080642271673828196503),(2,86446276686125779854286870),(3,1917034),(4,130870426294833415283007510),(5,69520392784295875684024435),(6,119856432095319),(8,183),(10,80274013601808),(11,93693780387187691868045327),(12,8701401335480732963349955216662553),(13,106695673542748772845740046),(14,50029859618835),(15,508955141706661902),(16,2080587783),(17,8522940745993075220505),(18,711652311726219294),(19,15167807602),(20,2292179711091979814528436259799071),(21,7932514332894577287197),(22,70729761014970966029361179),(23,1277980),(24,3911173644627768238094),(25,193140409412957761349448032266),(26,14161666199),(27,71032472508575397955493910),(28,579425458335458251881205776431),(29,38884584281582513041964991702662242335),(30,71032878278431764280197235),(31,8634112141279501828126),(32,85043374716911870336932422150242291685606743400086172569584635535684525998086),(33,34714767381635269648369680022214137004301450805282),(34,8634112174264851054634),(35,106393958610246057756844071),(36,129206509076568),(37,14429339760),(38,129205636579462),(39,1753174),(40,136127736174303901696204015106241329184774),(41,4464630041374624612443),(42,581898014790578459661602054175),(43,20106906193157761695868083127881949218),(44,262474420197709230964178378775),(45,12323713132859117264907),(46,7896134290843035107415),(47,284384107973716555538608134437978621267260172394684458),(49,11053888577627318611696107684871343225161551896594),(50,1837523629656104985),(51,986406528108871734),(54,886411011552737735278286127128),(55,827484),(56,8634112154473641459754),(57,12322934004626561294350),(59,69823546729544850459967511),(60,747785304563758726295350272028),(66,8670956116773551398966),(67,71032915266509249379713071),(69,258934063680649910041051212979379222571358405066481687),(71,986405979695603827),(77,8671010165468786344050),(79,114906549280816),(80,1261611),(81,932356183070220359),(82,7464798344880947003146503293952079),(83,66196621656182437750923407),(84,119860593147934),(86,986336702744485910),(87,10671513712),(88,1585367134862237750),(94,12987489712676319395894),(95,1687711),(96,113809654857817),(99,1103506163989913714),(101,93696215596118192817561625),(106,1053968764360327267),(109,65894353195202839027695647),(111,753744),(112,927825091356991543),(113,47756813103352446494064670),(117,6715024713830700933145),(119,94018043166735),(121,12618536832744187748377),(122,17614299410440977953203345825040949275),(128,103669853607938883508887577),(129,127006613323910),(130,8338914727845632065650),(133,13893132447),(140,8486430102296889712670),(142,684626314170916880),(143,8523328055558881402902),(148,7261493861920498951963019883962398),(149,128654404575279),(151,1058472920454586482),(153,1892547),(158,8671010146222164820015),(160,118211392823431),(162,120408000053382),(165,69823804979453883109654575),(169,27202085446041802861789190),(170,127008760848519),(171,10671595675),(173,10537361555),(175,14698127515),(176,10671579283),(178,14698143899),(179,14698111123),(182,8634062633025789968498),(183,3514703),(185,571996609764109550677863374870),(186,3481903),(187,119860593344566),(192,86871217586206),(194,157232243359766),(195,157232243359758),(199,129207784661199),(200,977399330331181209),(205,1841990940500246534),(208,113259965956124),(213,5302231054),(219,106664104706182),(220,106664641577094),(221,15234908294),(223,1058472920454709362),(224,963870386419859479),(225,14905419600110310195234),(226,106663970488454),(227,106664238923910),(228,106664775794822),(230,69823804979453883109933103),(234,15772180526),(235,927789907588669462),(242,8338910223695174844530),(245,1360181098864492558),(248,1058472913676345383),(249,4665464295148024386340226502942751),(250,127008090284239),(251,69823841872944780985753714),(255,66196621237325127651418126),(257,113813011087375),(262,106664641478770),(264,12013887643),(267,1392794),(270,1458330),(275,87421577379930),(276,1728659),(277,120410080436338),(280,120960977617053),(283,8043298378478862458902),(284,14631010384),(285,106662963757170),(286,120960977551517),(287,8080619722334240235534),(288,100067639115891),(289,1058472919448469618),(290,3800421135784538742798),(291,120960977617055),(292,128657558978707),(293,120410617757855),(294,212942008510136900825406062598),(295,124259243548786),(298,927828394320977935),(299,968387729405624455),(300,16322417255883433553510406),(301,50032745373715),(302,14698438736),(303,14698299549),(304,3800277003004276817934),(305,8080606260471344087182),(307,10335969394),(309,120410953302163),(313,66528171884635),(315,3189387694596430503603673022967739403349442575),(319,8080619744874296107022),(328,1017933926738837618),(336,58488486233713854094288963519931211799),(338,203417369329699),(345,109411956121223640170160143),(348,819754100241612915),(354,1597494),(360,463901001343385614),(362,14631010392),(363,14564114486),(364,977380636888301683),(376,8670956116774357254286),(380,43433863667734),(394,8043748803866770071667),(411,113259429085208),(412,113254932348944),(421,7707612789455434058513330266013768),(430,986406526230118514),(442,12027736546106405347334),(444,463901001410535438),(451,55009371775236660860805142),(463,1472695771055865862),(466,7261870225915882372859095769604143),(469,14351814606019314769930),(480,517972787932479526),(493,118203473354823),(496,63779258589276),(519,1504246261309030414),(522,222657816272968),(533,34155954825249060334985233),(544,166029410197518),(554,1040445322906222615),(555,120410819158130),(558,120410953375858),(572,117661570089014),(573,8486470661086244921458),(574,106662426886258),(578,972895727683526770),(583,284757040001736913736708644886),(588,927828394321305680),(594,23622975517),(604,117269752556261899925921871),(608,14362542169),(619,86871888232478),(624,1558296054712647754),(630,1747451636638949393),(632,968389382498361479),(642,23623065688),(656,1585380329002238039),(658,990912328974418034),(661,3210093800229515288601),(665,986406526565638286),(670,23623073872),(672,8523382168583599439903),(678,129208120270962),(680,15436898419),(681,15705333875),(689,986354844686344214),(701,127008761372879),(708,972895730904850567),(737,118203607146522),(738,932332544376094855),(740,1058466322847948881),(742,510075426922228976316057903126),(749,119852807954519),(757,134155586912370),(758,134155586650226),(759,134154512908402),(766,1666395090622799925),(772,193522167373853),(788,432),(796,1585346241725431895),(800,13208413754460270542886),(801,26391433527334),(803,3514655),(808,119857371873310),(822,3514721),(830,968387730009702535),(831,3547423),(850,3547439),(852,7583948829),(856,50583642456090),(857,1504264403250921486),(858,116560246309013),(861,3547447),(866,745560),(876,968380584526340247),(884,3187019),(885,9798991984),(888,810742502201925747),(891,193527872159836),(898,113259496652878),(899,3449175),(905,86871619870750),(906,3514715),(907,9798991992),(910,753752),(911,1035907085977919535),(912,3948067152569081397327),(915,15705358563),(919,193524315070494),(927,3416427),(928,3481963),(930,1288077325875011610),(932,106664641618054),(937,1058472916629209118),(940,3449203),(954,113259429085212),(959,14362214489),(960,424),(968,1058459725644046478),(979,927848736225615887),(985,113260301525022),(1028,115459191160925),(1035,190221619118106),(1048,119856566419546),(1057,1058473471284658290),(1091,355814610286403609),(1129,1666451723256750181),(1141,986407080079450226),(1155,66528306159728),(1162,986407080079573106),(1171,3383655),(1172,3383583),(1173,8633787858466026315806),(1190,420),(1191,428),(1193,2080555022),(1195,8634058098081557733406),(1196,113257550340174),(1198,66528171720760),(1203,30790016974870),(1208,3481959),(1209,7600878300365559554063),(1211,544999334170386520),(1214,8117553799512282644594),(1218,416),(1225,2080587798),(1234,124259511984242),(1252,3449143),(1255,7785513052),(1258,69823436008529866393845783),(1274,3383639),(1278,13825605713),(1284,117659958714422),(1286,3416445),(1289,1040455773166624934),(1291,127008760782983),(1293,130872049792955087795208206),(1295,23623041053),(1296,720925),(1305,655389),(1307,8634112154473641828406),(1309,86869271273502),(1312,1288077325875011598),(1315,1666398390298755122),(1317,7584022607),(1319,1288072927291629590),(1323,5829855740959857762334),(1329,13208332681418425950255),(1330,14631010397),(1341,1058470171944542378),(1346,12322785372643577421855),(1349,193520154042445),(1362,4169360520859430936598),(1376,3449191),(1377,1040449725315760270),(1382,120410617782426),(1391,193521630511183),(1410,6107578442),(1415,1630365194696540234),(1418,986372986695770134),(1419,517964540790104090),(1421,1040449725517127830),(1427,1040449725516660871),(1429,1288055334031802385),(1431,12765664863547799822362),(1432,47832447049742),(1441,129207784538314),(1442,311),(1445,193521630535759),(1449,968389382498762887),(1450,43433863667738),(1458,193521630543889),(1460,129207784276138),(1467,14020070494803673833564),(1468,745552),(1490,66528171884636),(1497,1040450275608019079),(1502,113647513257681019443019806),(1512,4464621029225755238425),(1519,126453568815128),(1529,118211594469399),(1530,1540278906014588953),(1537,1044962122311327951),(1551,8043600154838469697559),(1561,13825409112),(1563,927828392173494287),(1566,711647909250457630),(1581,963870386016215063),(1583,981870490472726621),(1585,529893348768790964247219265566),(1589,12322906976431257542670),(1603,413),(1606,12175328513094859710491),(1608,128656685768782),(1615,108203104088588605979025455),(1642,10469965917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577532 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xee427a82730089 0x16dc3c087410b46 0x24144818b7709f6 0x24240508c870ee2) (w 0xe64019403b8076 0x203c094880c808b 0x1e044b8803b1016 0xec05080708077)) (q (w 0x2e0058001007a 0x9b201dc1e30c85 0x1e8201ec78102ea 0x2cac078806197be) (w 0xb642574069830a 0x95c07780d10186 0x1ac0e88b690422 0x19041cb803280eb))) (q (q (w 0x233c41389770113 0x78c03a8c3712b2 0x1d14078804f00c2 0x2d543c089710aa2) (w 0x1ec4c980e91656 0x4dc4a78647030e 0x17a030c0010016 0x8841dc825b04b2)) (q (w 0x1e445b488711686 0x21b43c9887b031e 0x1ec030881910ee 0x84595818700d6) (w 0x2c09b855116aa 0x253c32382bd03a2 0x321c3b887630e8e 0x25343ac878102ea)))) (q (q (q (w 0x131402140218002 0x190417d8977072e 0x204c51d8bbd0b02 0x202c3fc880f03c6) (w 0x25c401087f3100e 0x1e043a387630ee2 0x8615e8001190e 0x34425784b50091)) (q (w 0x1ac12b80ef02b6 0x3c402783390482 0x3a45aa80210e8a 0x191c0c38b2b1326) (w 0x40058137129e 0x2d0c1dc88168087 0x1e4c0c7879110e2 0x61c035804310da))) (q (q (w 0x2d5432387151656 0x2c09b8551129e 0x295c5de40438002 0xec61e81a71026) (w 0x1d8c407880b0442 0x10c3fc8241190e 0x292010c0010042 0xee0b7866d0e8e)) (q (w 0x44a7864700d1 0x160c0194043826e 0x1e8c3c68c9f0782 0x1142b5403383c6) (w 0x25c441f80d514c6 0x1f1a022c1e30f02 0x11401981a700da 0x2cac5aa878112e2))))) (q (q (q (q (w 0x61c03d899301e2 0x78c09b894f0c8e 0x400580210086 0x173c20a853c8067) (w 0xe644a7866d06f2 0x8940e181e30782 0x24ac2fe8807007e 0x16143f9894d0eb2)) (q (w 0x25c44068c9f101e 0xcc40580210f02 0x27c20c40438002 0xee4021806b04ca) (w 0x1d04407803f161e 0xf041b0892b0f02 0x202c0f18021101a 0x10a01fc0010066))) (q (q (w 0xfc400880f0566 0xf0449587810e82 0x202c0f18021101a 0x15ba019c0010066) (w 0x9942ea83b90146 0x1c42db8b0f04d2 0x2b04643874710f6 0x28dc4c2873f129a)) (q (w 0x21b4035887910ee 0xcc3fc8b55030e 0x8409b86290cfe 0x1152005c0010016) (w 0x18a433f89930e8a 0xce598804e8043 0x2ecc257845f0205 0xbdc16e8056807f)))) (q (q (q (w 0x7ac10b404392ba 0x12d4619804300c6 0x11040c38137007e 0x1a9433f80e901ee) (w 0x159c249862912a6 0x2c01980010b32 0x5bc213840e8067 0xa3c10e4045929e)) (q (w 0x1144678a4700bf 0x12c42578361087a 0x30ca022c94d0eb2 0x166402284b50086) (w 0x1a94220895301d2 0x18a433f8187026e 0x244c02988e8808b 0x3fc027804511ee))) (q (q (w 0x16642b3803312a6 0x97a019c00b0002 0x1ecc07184d7051e 0xcc022c8010152) (w 0xce00585990ace 0xa3c4b382f700ad 0x16640c28137043a 0x14e4a78647104e)) (q (w 0x170c25a80771181 0x159c029817f0086 0x10e04188270b32 0x10c02780ff00a5) (w 0x233c0058567186e 0xce01980010106 0x2c2cc85670089 0x16c0a940338066)))))) (q (q (q (q (q (w 0x5bc32386a9005a 0x18a43528441129e 0x61c4a980fb01ee 0x10e000894f0c8e) (w 0x242c48989070081 0x1d8c35d804311ee 0x1a942208567190e 0x254c07d80f70c52)) (q (w 0x253c32381871482 0x5c40d040418002 0x233c3de8ba50c46 0x3c40208c9112b2) (w 0x253c3238953030e 0x1dd2020cc870ee2 0x10e000825502e2 0x10c4c980f1066d))) (q (q (w 0x1dc44ac862304aa 0x233c6488ba5190e 0xcc00580410106 0x255c35940418002) (w 0x135c1dc823c8087 0x5bc02187b30d66 0x13ec400880f129e 0x20344078a3b07c2)) (q (w 0x135a019c0410066 0xcc12a87b3034a 0x179a019c0010082 0x15ec21e854300be) (w 0x3a402781371636 0x191c4a98a41030e 0x1064a68759129e 0x15ec56185ab042d)))) (q (q (q (w 0xe7a021c021026e 0x125400e8375054a 0x8dc06d85db072e 0x76027894d0eb2) (w 0x4dc0bf82f10086 0x1ac1ff85670042 0xcc020807f00f6 0x168a021c00b0002)) (q (w 0x8741dc828f002e 0x1aec035800104c6 0x744c2873f0c52 0x1ec1ff85670b6e) (w 0x5fc003813700fe 0x154c2bd806b0042 0x2c01980410086 0x1dfc08f40178002))) (q (q (w 0x15ec010817f002e 0x10403580430aa6 0x14f200bc00b0066 0xdc66a87170b92) (w 0x300c10d81cc803b 0x1cbc01240219426 0x5c4078c870e32 0xb5c01f8478802f)) (q (w 0x21b417c817701d2 0x6c5a540258002 0x1fe4012800a8067 0x3d42704025802e) (w 0xe6c2168b17096e 0x2de428086c5088a 0x21cc3fc808510e2 0x13c4a7871507fe))))) (q (q (q (q (w 0xb5c005802503ea 0x275201bc599002e 0x21fc05885630346 0x13c4a7866d0ff2) (w 0x22a01fc2d703ea 0x1404222848f085a 0xfc4388b790d8a 0x21cc40c87f90ace)) (q (w 0x253c38a864707fe 0xb5c0fa804f10f6 0x9443d803710f2 0x932005c0170016) (w 0x2dc0a6819b00ca 0x2e008800a802f 0x4aa012c1b7042d 0x87410b82b903a2))) (q (q (w 0x1c145a586ea806f 0x46c18a403f9062 0x10e05385328083 0x8e2022c7490439) (w 0x2fc005405393fa 0x2c6c069821c80af 0x17e1e8826a80b7 0xf405e82d10e3d)) (q (w 0x85c4a782210cda 0x67c035805b00be 0x940cc81150326 0x15c33e80110002) (w 0x10c0dc403d8016 0x10e33e8045043a 0x2c02b867d0049 0x37c2e78c9e804b)))) (q (q (q (w 0x2f4023826f0e3e 0x1a944a7866d015e 0x29944a68ac10c52 0x66408a819300d6) (w 0x52c021819f004a 0x19f401e8553000e 0x15c008800b0002 0x1bc42da89ce804b)) (q (w 0x71c62f81bb0b5e 0x55c0db81c50392 0x504005816502c2 0xf6005802500ae) (w 0xe435883db0e39 0x55c09b822718be 0x154c010816502c2 0x940b2803d0082))) (q (q (w 0x15c008800b0002 0xe61e8808e804b 0x2cbc3748c8d1609 0x10bc3e084ed088a) (w 0x1c5406f84bf096e 0x25343ac88d3129e 0x13c1ff8049023a 0xe40ce8a650b32)) (q (w 0x66402b819f004a 0xdc00040398016 0x2ba01bc0110072 0x1c6438e811d16ca) (w 0x8a4404804f190e 0x674012819f0332 0x287a01bc00b006e 0x1c643f187c1097e))))))) (q (q (q (q (q (q (w 0x29940ce8c87162e 0xdc09b816502ae 0x2e0058025009e 0x15340df824f0241) (w 0x57c2924025825e 0x7c430b403789f6 0x27d435d876305ce 0x5cc1b08bf50e1a)) (q (w 0xa01cc4bf0a9a 0x99c1ae811b028a 0x5940b6400382ca 0x1062a6818e807b) (w 0x170a021c45d16a5 0x3c43d787c500b2 0x6dc53d4045983e 0xbc411580950376))) (q (q (w 0x11e005816507a2 0x8fa024cb450195 0x440588c70106 0x233c552891280af) (w 0x1ef455287c880b3 0x2c17e803880b7 0xe41c3886c8073 0x704260805900b6)) (q (w 0x43a98025009e 0x231a012c0110016 0x2c31482f90012 0x20c01840398002) (w 0x5da02cc7bd0f8a 0x3c401c405b80ce 0x42cc805900c3 0x2f444094059804a)))) (q (q (q (w 0x1643d688011016 0x16c005804b004a 0x21da02cc0110016 0x25cc43687b5048a) (w 0x204c0808bf480b7 0x75c3d681191016 0x16c3fc40638002 0x13c0e084c100c6)) (q (w 0x94008800100b2 0x2d2c0ff87c0804b 0x124c01484b50036 0x404187af0016) (w 0xcc438401b884e 0x13c0148067096a 0x2c00084270a56 0x70417c40299032))) (q (q (w 0x221c2db801a8067 0x1c00585670096 0x4400080330002 0x191c13b401b804a) (w 0x254c4c98a210cca 0x321c4a784cf0032 0x1ef446780e101e2 0x6600d88c3104e)) (q (w 0x21e443d85b70051 0x644b9886d0f6a 0x159c00080250022 0x1c643898ade8033) (w 0x64400880f190e 0x307c0d582a08033 0x110408287c30f9a 0x1c640ba8c5b01e2))))) (q (q (q (q (w 0x2c64387810072 0x404180110e4e 0x19c07588708037 0x6c3da82f918b6) (w 0x6400080250016 0x184436401b8022 0x4400c801b0f7a 0x318c08286508037)) (q (w 0x6c400880b1026 0x2c01280190e4e 0xec420e40198022 0xe2450b88430486) (w 0x10401381e5041a 0x4400080870a9a 0x3c408f401b8016 0x9600c85670182))) (q (q (w 0x47c3e0854118b5 0x321c38c80250a0a 0x642b380c10022 0xdc3e740258016) (w 0x8c510871d1006 0x943d688130ca2 0x2c00c85670182 0x13c0e08b148047)) (q (w 0x21c43eb806702be 0x30401186c51442 0x64008800b0ace 0x17c021804c8047) (w 0x72012c00b07a2 0x140af89290e32 0x2c1e8822b00aa 0x440e0804f0032)))) (q (q (q (w 0x1b1447240058982 0x114004401d8182 0x40128629003a 0x4401180190016) (w 0x2400e40258b32 0x6400580010c52 0x1400881c10046 0x13040564005804a)) (q (w 0x2c082804f0382 0x4401180050e4e 0x534044804a800b 0x1ebc3e685c30d8a) (w 0x2462d80f1183e 0x2b04002801d03c6 0x2c000894d0c52 0x44011801907fe))) (q (q (w 0x200c1d2804a800b 0x12417e89c91582 0x1eb44058813129a 0x8c0058001000a) (w 0x8c403380f2800b 0x1b1427d87d710e2 0x1c1c267871d1442 0x1fe43da887f129a)) (q (w 0x16008800b000a 0x13200cc19f00a5 0x50438e84b5090a 0x299400c800b000a) (w 0x1400581990006 0x6640cf805c8007 0x11c00cc005009e 0xc26082d5000a)))))) (q (q (q (q (q (w 0x52001c0050332 0x10d425a8589033e 0x2c12780df0e3a 0x12c0cc8a650e4e) (w 0x299437b40158016 0x1c640028199007a 0x17ba00ec00b190e 0x1204259848b0db2)) (q (w 0x840fa838503ee 0x140088001003a 0xc00e40218016 0x740828014803b) (w 0x4400580210e4e 0x8ea001c003000a 0x59400c80350b8a 0x1c7427d8a65048e))) (q (q (w 0x140cc80030982 0x4bc10640038016 0x16005854d0522 0x3a427d85cd0301) (w 0x1cd4493803a802b 0x23ac00a897c8033 0x560058001122a 0x1c7200ec10f164d)) (q (w 0x1e2c3cf87890056 0x8e0d380028043 0x17b42f584570d69 0x2c0d18135018e) (w 0x26c09e81550006 0x153400289a508fa 0x1600580110002 0x1174082801d0375)))) (q (q (q (w 0x1412480110006 0x27f424c40058016 0x160118005009e 0x78c2c080190ad9) (w 0x202c409880f0232 0x426d87f91002 0x1e200cc011000a 0x24a40ba8719094a)) (q (w 0x10ac407401d8cf6 0x29043c588011016 0x298a00ec255003a 0x4dc1b08a1b0e6e) (w 0x150c0878acd0966 0x41423e81e30322 0x11ec0258057002a 0xc005806708ba))) (q (q (w 0x14000802304aa 0x9fc46340158022 0x7cc0af843d04c2 0x27f412a801d01fe) (w 0x1400880010046 0x28241b5801e803b 0x74436887b10ee 0x13c2cc82550032)) (q (w 0x440008023002a 0x68c0014015800a 0x8c64387190a42 0x143938105009e) (w 0x1600880150016 0x27f400181a30471 0xc0ce80050046 0x16dc037834a800b))))) (q (q (q (q (w 0x1dfc25e84bb085a 0x13c0038a330e3a 0xbc00d8985141a 0x6ea003c00b000a) (w 0x83411d829102ce 0x2c22e84f10016 0x3fc00440158006 0x43e787e90fae)) (q (w 0x1a000c0110016 0x1400a802f0a26 0x144c3048638800f 0x253c314866d0002) (w 0x1400a804f000e 0x19b45b240018046 0x2c025894f0042 0x160008a650046))) (q (q (w 0x253c006866d0c71 0x45328005009e 0x67400181a30046 0xe00780018006) (w 0x2002c3410001 0x4c0004007867a 0x2e19f80008013 0x2006c8210001)) (q (w 0x1411f400f914e 0x4e09980008023 0x92c4a7866d007d 0x293c00b8b54802b) (w 0x2a14635836f0062 0x253c323816f00e6 0x228c006800f084e 0x22b4375889b0022)))) (q (q (q (w 0x2400180010026 0x5e00087ff0f4e 0x109c0088c6b1145 0x97400040118002) (w 0x12e41d580508033 0x2a2c016818504b6 0xefc3908a4b01be 0x1f404080191146)) (q (w 0x191c0b7866d0022 0x1bac44d8427129e 0x22c43ff8013115a 0x3c006801703aa) (w 0x5400480030002 0x2c00280090006 0x1ffc5f989528007 0x40038005113e))) (q (w 0x1ffc52082c4800b 0x4002894f0c8e 0x2c00380030406 0x40858002800b) (w 0xa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h48 h55 h59 h61 h62 h69 h80 h95 h96 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u94 := (R u128 (R u96 (R u80 Z1648 80) 96) 128)
  have u92 := (R u128 (R u96 (R u80 Z1651 80) 96) 128)
  have u88 := (R u128 (R u96 (R u80 Z1652 80) 96) 128)
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577532 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3969,(R u1 Z8 1),(R u1 Z8 1)⟩,Z963,Z1959,(R u62 Z2978 62)⟩,⟨⟨Z318,Z4051,Z318,Z318⟩,Z1186,(R u98 Z2145 98),Z3488⟩,⟨⟨Z536,(R Z4150 u124 124),Z536,Z536⟩,Z1414,(R u62 (R u48 Z2332 48) 62),Z3710⟩,⟨(R (R Z745 u16 16) u31 31),Z1781,Z2652,Z3884⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3990,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1023,Z2011,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z353,Z4083,Z353,Z353⟩,Z1260,(R Z2196 u59 59),Z3540⟩,⟨Z559,(R (R Z1498 u94 94) u125 125),(R u63 (R u48 Z2388 48) 63),Z3762⟩,⟨(R u80 Z814 80),(R u34 Z1813 34),(R (R Z2722 u55 55) u61 61),Z3912⟩⟩,⟨⟨⟨Z139,(R Z4010 u120 120),Z139,Z139⟩,(R Z1072 u69 69),Z2067,Z3331⟩,⟨⟨(R u1 Z426 1),Z4104,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1293 18),Z2231,Z3587⟩,⟨Z624,(R u98 (R u65 Z1694 65) 98),(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3806⟩,⟨(R u18 Z898 18),Z1867,(R u62 Z2768 62),Z3930⟩⟩,⟨⟨⟨Z261,(R Z4030 u120 120),Z261,Z261⟩,Z1129,Z2106,Z3417⟩,⟨⟨(R Z484 u2 2),Z4125,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1355,(R Z2297 u61 61),Z3641⟩,⟨Z656,Z1746,(R u98 (R u82 Z2583 82) 98),Z3854⟩,⟨Z934,(R u34 Z1912 34),(R (R Z2933 u59 59) u61 61),Z3950⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3974,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z969,(R Z1979 u55 55),(R (R Z3017 u124 124) u126 126)⟩,⟨⟨Z332,Z4055,Z332,Z332⟩,Z1201,(R u98 Z2154 98),Z3495⟩,⟨⟨Z543,(R Z4156 u124 124),Z543,Z543⟩,Z1453,(R u62 Z2339 62),Z3721⟩,⟨(R (R Z749 u16 16) u31 31),Z1791,Z2656,Z3896⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3994,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1037,(R u48 Z2020 48),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z378 u16 16),Z4090,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1267,Z2211,Z3547⟩,⟨Z563,Z1508,(R u63 Z2396 63),Z3773⟩,⟨(R (R u80 Z825 80) u112 112),(R u98 Z1827 98),Z2736,(R Z3916 u124 124)⟩⟩,⟨⟨⟨Z148,(R Z4014 u124 124),Z148,Z148⟩,(R u18 Z1077 18),Z2080,Z3339⟩,⟨⟨(R u65 Z443 65),Z4109,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1302 18),Z2239,Z3594⟩,⟨Z631,(R u34 Z1726 34),Z2512,Z3827⟩,⟨(R u82 Z903 82),Z1877,Z2871,(R Z3936 u120 120)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4036,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1141,Z2115,Z3437⟩,⟨⟨Z512,(R Z4129 u120 120),Z512,Z512⟩,(R (R Z1367 u31 31) u59 59),Z2307,Z3661⟩,⟨(R Z665 u69 69),Z1754,(R (R Z2615 u55 55) u59 59),Z3863⟩,⟨Z938,(R u34 Z1922 34),Z2958,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3978,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z973 18),(R Z1984 u55 55),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z336,Z4060,Z336,Z336⟩,Z1236,Z2166,Z3506⟩,⟨⟨Z548,(R Z4162 u120 120),Z548,Z548⟩,(R (R Z1470 u31 31) u61 61),(R u48 Z2344 48),Z3735⟩,⟨(R u80 Z755 80),Z1796,Z2671,Z3900⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3998,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1044,(R u48 Z2028 48),Z3320⟩,⟨⟨(R u1 Z408 1),Z4094,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1274,(R (R Z2221 u111 111) u123 123),Z3572⟩,⟨(R Z588 u16 16),(R Z1521 u32 32),(R u63 Z2402 63),Z3787⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1837 98),(R (R Z2750 u119 119) u125 125),Z3921⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4021,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1087 18),Z2089,Z3375⟩,⟨⟨(R u65 Z450 65),Z4114,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1308 18),Z2243,Z3603⟩,⟨Z637,(R u98 Z1732 98),Z2538,Z3831⟩,⟨(R u82 Z910 82),Z1892,(R (R Z2880 u55 55) u64 64),Z3941⟩⟩,⟨⟨⟨Z305,Z4040,Z305,Z305⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2125 34),Z3456⟩,⟨⟨Z518,Z4142,Z518,Z518⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2324 u111 111),Z3680⟩,⟨Z681,Z1766,Z2630,Z3873⟩,⟨Z949,(R u98 Z1936 98),(R (R Z2964 u123 123) u125 125),(R Z3959 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3983,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z999 82),(R Z2006 u111 111),(R u62 Z3194 62)⟩,⟨⟨Z346,Z4079,Z346,Z346⟩,Z1248,Z2179,Z3531⟩,⟨Z555,Z1490,(R (R Z2378 u112 112) u126 126),Z3758⟩,⟨(R u96 (R u80 Z806 80) 96),(R u34 Z1802 34),Z2700,Z3905⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4006,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1053,Z2044,Z3324⟩,⟨⟨(R u1 Z420 1),Z4098,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1285,Z2226,Z3578⟩,⟨Z619,(R u34 (R u1 Z1668 1) 34),(R u48 (R Z2457 u16 16) 48),Z3793⟩,⟨(R u82 (R u65 Z864 65) 82),Z1852,Z2757,Z3926⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4026,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1095 18),Z2097,Z3399⟩,⟨⟨Z460,Z4119,Z460,Z460⟩,(R (R Z1337 u92 92) u94 94),(R (R Z2275 u112 112) u124 124),Z3633⟩,⟨Z648,(R u98 Z1739 98),(R u34 (R u18 Z2557 18) 34),Z3837⟩,⟨Z917,(R Z1904 u69 69),(R Z2885 u64 64),Z3945⟩⟩,⟨⟨⟨Z310,Z4045,Z310,Z310⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),(R u34 Z2134 34),Z3463⟩,⟨⟨Z525,(R Z4146 u120 120),Z525,Z525⟩,Z1402,(R (R Z2328 u111 111) u125 125),Z3688⟩,⟨(R Z695 u16 16),Z1777,(R Z2643 u119 119),Z3880⟩,⟨Z953,(R u98 Z1943 98),Z2969,Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3970,(R u1 Z9 1),(R u1 Z9 1)⟩,Z964,Z1962,Z2989⟩,⟨⟨Z320,Z4052,Z320,Z320⟩,Z1189,(R u98 Z2148 98),Z3489⟩,⟨⟨Z539,Z4153,Z539,Z539⟩,(R Z1415 u32 32),(R u48 Z2333 48),Z3716⟩,⟨(R Z746 u16 16),Z1782,Z2653,Z3885⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3991,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1025,(R u48 Z2013 48),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨Z365,Z4084,Z365,Z365⟩,Z1262,Z2198,Z3542⟩,⟨Z560,(R (R Z1499 u95 95) u125 125),(R u63 (R u48 Z2390 48) 63),Z3763⟩,⟨(R u96 (R u80 Z815 80) 96),(R u34 Z1814 34),(R (R Z2724 u55 55) u61 61),Z3913⟩⟩,⟨⟨⟨Z141,Z4011,Z141,Z141⟩,(R Z1074 u69 69),Z2070,Z3333⟩,⟨⟨(R u65 Z437 65),Z4106,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1296 18),Z2233,Z3589⟩,⟨Z626,(R u98 (R u65 Z1695 65) 98),Z2488,Z3816⟩,⟨(R u18 (R Z900 u2 2) 18),Z1872,Z2776,Z3932⟩⟩,⟨⟨⟨Z262,Z4031,Z262,Z262⟩,Z1130,Z2109,Z3424⟩,⟨⟨Z486,Z4126,Z486,Z486⟩,(R (R Z1363 u31 31) u59 59),(R Z2299 u61 61),Z3642⟩,⟨Z657,Z1751,(R u98 (R u82 Z2586 82) 98),Z3858⟩,⟨Z935,(R u34 Z1916 34),(R (R Z2934 u59 59) u61 61),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3975,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,Z1980,Z3085⟩,⟨⟨Z333,Z4057,Z333,Z333⟩,(R Z1203 u32 32),(R u98 Z2157 98),Z3496⟩,⟨⟨Z545,(R Z4158 u120 120),Z545,Z545⟩,Z1455,(R u62 (R u48 Z2341 48) 62),Z3722⟩,⟨(R Z750 u31 31),Z1792,Z2664,Z3897⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3995,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1038,Z2021,Z3317⟩,⟨⟨(R u80 Z388 80),Z4091,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1268,(R (R Z2217 u111 111) u123 123),Z3553⟩,⟨Z564,(R u62 Z1509 62),(R u63 Z2398 63),Z3774⟩,⟨Z830,(R u98 Z1828 98),Z2745,Z3918⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4017,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1081 18),Z2083,Z3341⟩,⟨⟨(R u65 Z446 65),(R Z4110 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1303 18),(R u48 Z2240 48),Z3595⟩,⟨Z632,(R u34 (R Z1729 u2 2) 34),Z2513,Z3828⟩,⟨(R u82 Z906 82),Z1880,Z2872,Z3937⟩⟩,⟨⟨⟨Z300,Z4037,Z300,Z300⟩,(R (R Z1151 u31 31) u55 55),Z2117,Z3439⟩,⟨⟨Z513,Z4130,Z513,Z513⟩,Z1381,Z2311,Z3663⟩,⟨(R Z666 u69 69),Z1763,(R (R Z2616 u55 55) u59 59),Z3864⟩,⟨Z940,(R u34 Z1923 34),(R (R Z2959 u123 123) u125 125),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3979 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z981 18),Z1985,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z343,(R Z4061 u120 120),Z343,Z343⟩,Z1239,Z2170,Z3517⟩,⟨⟨Z550,(R (R Z4163 u120 120) u124 124),Z550,Z550⟩,(R (R Z1471 u31 31) u61 61),(R u62 (R u48 Z2345 48) 62),Z3737⟩,⟨(R (R Z776 u95 95) u111 111),Z1799,(R (R Z2694 u120 120) u124 124),Z3901⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4002,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1046,(R u48 Z2029 48),Z3321⟩,⟨⟨(R u1 Z411 1),(R Z4095 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1277,(R (R Z2222 u111 111) u123 123),Z3574⟩,⟨(R Z590 u16 16),Z1659,(R u48 Z2440 48),Z3789⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),(R (R Z2752 u119 119) u125 125),Z3922⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4022,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1089 18),Z2091,Z3380⟩,⟨⟨(R u65 Z452 65),Z4116,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1322 82),Z2253,Z3613⟩,⟨Z643,(R u98 Z1735 98),Z2539,Z3832⟩,⟨(R u82 Z912 82),(R Z1900 u69 69),(R (R Z2881 u55 55) u64 64),Z3942⟩⟩,⟨⟨⟨Z306,Z4042,Z306,Z306⟩,Z1167,(R u34 Z2128 34),Z3458⟩,⟨⟨Z519,Z4143,Z519,Z519⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3683⟩,⟨Z688,Z1768,Z2636,Z3874⟩,⟨Z950,(R u98 Z1937 98),Z2965,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3984,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z1000 82),(R (R Z2008 u111 111) u119 119),(R u62 Z3195 62)⟩,⟨⟨(R Z347 u69 69),Z4080,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1251,(R Z2191 u59 59),Z3536⟩,⟨Z556,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2379 u112 112) u126 126),Z3759⟩,⟨(R u80 Z808 80),(R u34 Z1810 34),Z2706,Z3906⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4007,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1058,(R (R Z2063 u112 112) u120 120),Z3325⟩,⟨⟨(R u1 Z421 1),(R Z4099 u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1286,(R u48 Z2228 48),Z3579⟩,⟨Z620,(R u34 (R u1 Z1669 1) 34),(R (R u48 (R Z2458 u16 16) 48) u64 64),Z3799⟩,⟨(R u82 (R u65 Z866 65) 82),Z1854,(R u62 Z2761 62),Z3927⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4027,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1100,Z2100,Z3412⟩,⟨⟨(R Z480 u2 2),(R Z4120 u120 120),(R Z480 u2 2),(R Z480 u2 2)⟩,Z1341,Z2276,Z3635⟩,⟨Z650,(R u98 Z1740 98),(R u34 (R u18 Z2560 18) 34),Z3839⟩,⟨Z922,Z1905,Z2912,Z3947⟩⟩,⟨⟨⟨Z314,(R Z4046 u120 120),Z314,Z314⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),(R u34 Z2135 34),Z3464⟩,⟨⟨Z529,Z4147,Z529,Z529⟩,Z1403,Z2329,Z3697⟩,⟨(R Z722 u94 94),Z1778,(R (R Z2645 u119 119) u123 123),Z3881⟩,⟨Z960,(R u98 Z1948 98),(R u62 Z2971 62),Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3971,(R u1 Z10 1),(R u1 Z10 1)⟩,Z966,Z1965,Z3001⟩,⟨⟨Z323,Z4053,Z323,Z323⟩,Z1192,(R u98 Z2151 98),Z3491⟩,⟨⟨Z541,(R Z4154 u120 120),Z541,Z541⟩,(R Z1420 u32 32),(R u62 Z2335 62),Z3718⟩,⟨(R (R Z747 u16 16) u31 31),Z1789,Z2654,Z3886⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3992,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1027,(R u48 Z2016 48),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨Z366,Z4088,Z366,Z366⟩,Z1264,Z2200,Z3543⟩,⟨Z561,Z1506,(R u63 (R u48 Z2392 48) 63),Z3764⟩,⟨(R u96 (R u80 Z817 80) 96),(R u34 Z1815 34),(R (R Z2726 u55 55) u61 61),(R Z3914 u120 120)⟩⟩,⟨⟨⟨Z146,Z4012,Z146,Z146⟩,(R Z1075 u69 69),Z2076,Z3335⟩,⟨⟨(R u65 Z440 65),Z4107,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1297 18),(R u48 Z2235 48),Z3591⟩,⟨Z628,(R u34 Z1723 34),Z2499,Z3823⟩,⟨(R u82 Z901 82),Z1874,Z2789,Z3934⟩⟩,⟨⟨⟨(R Z269 u2 2),(R Z4032 u124 124),(R Z269 u2 2),(R Z269 u2 2)⟩,Z1132,Z2112,Z3432⟩,⟨⟨Z489,Z4127,Z489,Z489⟩,(R (R Z1364 u31 31) u59 59),(R Z2300 u61 61),Z3644⟩,⟨Z660,Z1752,(R u98 (R u82 Z2587 82) 98),Z3860⟩,⟨Z936,(R u34 Z1917 34),(R (R Z2935 u59 59) u61 61),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3976,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z971 18),(R Z1982 u55 55),Z3086⟩,⟨⟨Z334,Z4058,Z334,Z334⟩,(R Z1208 u32 32),(R u98 Z2160 98),Z3500⟩,⟨⟨Z546,Z4159,Z546,Z546⟩,Z1464,(R u48 Z2342 48),Z3724⟩,⟨(R u80 Z751 80),Z1794,Z2665,Z3898⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3996,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1039,(R u48 Z2025 48),Z3318⟩,⟨⟨(R Z402 u88 88),Z4092,(R Z402 u88 88),(R Z402 u88 88)⟩,Z1271,(R Z2218 u111 111),Z3559⟩,⟨Z565,(R u62 Z1510 62),(R u63 Z2399 63),Z3784⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1829 98),(R (R Z2747 u119 119) u125 125),Z3919⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4018,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1082 18),Z2086,Z3351⟩,⟨⟨(R u65 Z447 65),Z4111,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1305 18),(R u48 Z2241 48),Z3596⟩,⟨Z633,(R u98 Z1730 98),Z2525,Z3829⟩,⟨(R u82 Z907 82),Z1881,Z2875,(R Z3938 u124 124)⟩⟩,⟨⟨⟨Z302,Z4038,Z302,Z302⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2119 34),Z3441⟩,⟨⟨Z515,(R Z4131 u124 124),Z515,Z515⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2320,Z3665⟩,⟨Z671,Z1764,(R (R Z2619 u55 55) u59 59),Z3866⟩,⟨Z941,(R u34 Z1924 34),(R (R Z2960 u123 123) u125 125),(R Z3957 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3981,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u18 Z983 18),Z1997,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z344,Z4062,Z344,Z344⟩,Z1242,Z2172,Z3524⟩,⟨⟨Z551,(R Z4165 u124 124),Z551,Z551⟩,(R Z1472 u61 61),Z2362,Z3739⟩,⟨(R u80 Z804 80),(R u34 Z1800 34),(R Z2697 u124 124),Z3902⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4003,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1048,(R u48 Z2031 48),Z3322⟩,⟨⟨(R u1 Z414 1),(R Z4096 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1280,Z2223,Z3575⟩,⟨(R Z615 u92 92),(R u34 (R u1 Z1663 1) 34),(R u48 Z2446 48),Z3791⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1840 98),Z2753,Z3923⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4023,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1093 18),Z2093,Z3384⟩,⟨⟨Z455,Z4117,Z455,Z455⟩,(R u82 Z1323 82),Z2258,Z3620⟩,⟨Z645,(R u98 Z1736 98),Z2541,Z3833⟩,⟨(R u82 Z914 82),(R Z1901 u69 69),(R (R Z2883 u55 55) u64 64),Z3943⟩⟩,⟨⟨⟨Z308,Z4043,Z308,Z308⟩,(R (R Z1176 u88 88) u95 95),(R u34 Z2131 34),Z3460⟩,⟨⟨Z522,Z4144,Z522,Z522⟩,Z1397,(R (R Z2326 u111 111) u125 125),Z3684⟩,⟨Z689,Z1769,(R (R Z2641 u119 119) u123 123),Z3875⟩,⟨Z951,(R u98 Z1938 98),(R u62 Z2966 62),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3985,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1012 82),(R (R Z2009 u111 111) u119 119),(R u62 Z3196 62)⟩,⟨⟨(R Z348 u69 69),Z4081,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1256,(R Z2193 u59 59),Z3538⟩,⟨Z557,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z2381 u112 112) u126 126),Z3760⟩,⟨(R u96 (R u80 Z809 80) 96),(R u34 Z1811 34),Z2707,Z3907⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4008,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1064,Z2064,Z3327⟩,⟨⟨(R u1 Z423 1),(R Z4100 u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1288,(R u48 Z2229 48),Z3582⟩,⟨Z621,(R u98 (R u65 Z1689 65) 98),(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3801⟩,⟨(R u18 Z894 18),Z1860,(R u62 Z2762 62),Z3928⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4028,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1109 82),Z2102,Z3413⟩,⟨⟨(R Z481 u2 2),Z4121,(R Z481 u2 2),(R Z481 u2 2)⟩,Z1344,Z2285,Z3637⟩,⟨Z651,(R u98 Z1742 98),(R u34 (R u18 Z2561 18) 34),Z3841⟩,⟨Z924,(R u34 Z1906 34),Z2922,Z3948⟩⟩,⟨⟨⟨Z315,Z4047,Z315,Z315⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2137 34),Z3465⟩,⟨⟨Z530,Z4148,Z530,Z530⟩,Z1404,(R u48 Z2330 48),Z3703⟩,⟨Z724,Z1779,(R (R Z2646 u119 119) u123 123),Z3882⟩,⟨Z961,(R u98 Z1950 98),(R u62 Z2972 62),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3973,(R u1 Z11 1),(R u1 Z11 1)⟩,Z967,Z1971,(R (R Z3012 u124 124) u126 126)⟩,⟨⟨Z331,Z4054,Z331,Z331⟩,Z1198,(R u98 Z2152 98),Z3493⟩,⟨⟨Z542,Z4155,Z542,Z542⟩,Z1447,(R u62 Z2337 62),Z3719⟩,⟨(R (R Z748 u16 16) u31 31),Z1790,Z2655,Z3895⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3993,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1032,(R u48 Z2019 48),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨(R Z377 u16 16),Z4089,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1265,Z2205,Z3545⟩,⟨Z562,(R u62 Z1507 62),(R u63 Z2394 63),Z3765⟩,⟨(R u96 (R u80 Z820 80) 96),(R u98 Z1826 98),Z2732,Z3915⟩⟩,⟨⟨⟨Z147,(R Z4013 u124 124),Z147,Z147⟩,Z1076,Z2077,Z3337⟩,⟨⟨(R u65 Z441 65),Z4108,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1299 18),(R u48 Z2236 48),Z3593⟩,⟨Z630,(R u34 Z1724 34),Z2511,Z3826⟩,⟨(R u82 Z902 82),Z1875,(R (R Z2805 u120 120) u126 126),Z3935⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4034,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1135,Z2114,Z3434⟩,⟨⟨(R Z510 u66 66),Z4128,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1366 u31 31) u59 59),(R Z2302 u61 61),Z3651⟩,⟨Z663,Z1753,Z2594,Z3861⟩,⟨Z937,(R u34 Z1918 34),(R (R Z2938 u59 59) u61 61),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3977 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z972 18),(R Z1983 u55 55),Z3091⟩,⟨⟨Z335,Z4059,Z335,Z335⟩,Z1235,(R u98 Z2163 98),Z3505⟩,⟨⟨Z547,(R Z4160 u124 124),Z547,Z547⟩,(R (R Z1469 u31 31) u61 61),(R u62 (R u48 Z2343 48) 62),Z3733⟩,⟨(R u80 Z752 80),Z1795,Z2670,Z3899⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3997,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1043,(R u48 Z2026 48),Z3319⟩,⟨⟨Z406,Z4093,Z406,Z406⟩,Z1273,(R (R Z2219 u111 111) u123 123),Z3560⟩,⟨Z574,(R u62 Z1519 62),(R u63 Z2401 63),Z3786⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1836 98),(R (R Z2748 u119 119) u125 125),Z3920⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4020,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1083 18),Z2088,Z3372⟩,⟨⟨(R u65 Z449 65),(R Z4112 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1306 18),(R u48 Z2242 48),Z3602⟩,⟨Z634,(R u98 Z1731 98),Z2537,Z3830⟩,⟨(R u82 Z909 82),Z1886,Z2878,Z3940⟩⟩,⟨⟨⟨Z303,Z4039,Z303,Z303⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2122 34),Z3445⟩,⟨⟨Z517,Z4141,Z517,Z517⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3670⟩,⟨Z676,Z1765,(R (R Z2620 u55 55) u59 59),Z3868⟩,⟨Z948,(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125),Z3958⟩⟩⟩,⟨⟨⟨⟨Z88,Z3982,Z88,Z88⟩,(R u18 Z985 18),(R (R Z2005 u111 111) u119 119),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z345,(R Z4063 u124 124),Z345,Z345⟩,Z1247,Z2174,Z3525⟩,⟨Z554,(R (R Z1473 u31 31) u61 61),Z2364,Z3756⟩,⟨(R u80 Z805 80),(R u34 Z1801 34),(R (R Z2699 u120 120) u124 124),Z3904⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4005,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1051,Z2041,Z3323⟩,⟨⟨(R u1 Z417 1),Z4097,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1282,(R u48 Z2224 48),Z3577⟩,⟨Z618,(R u34 (R u1 Z1666 1) 34),(R (R u48 Z2456 48) u64 64),Z3792⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1841 98),(R u62 Z2755 62),Z3924⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4024,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1094 18),Z2096,Z3385⟩,⟨⟨Z459,Z4118,Z459,Z459⟩,(R u82 Z1334 82),(R (R Z2270 u112 112) u124 124),Z3632⟩,⟨Z647,(R u98 Z1737 98),(R u34 (R u18 Z2551 18) 34),Z3835⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1903 u69 69),(R (R Z2884 u55 55) u64 64),Z3944⟩⟩,⟨⟨⟨Z309,Z4044,Z309,Z309⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),(R u34 Z2132 34),Z3462⟩,⟨⟨Z524,(R Z4145 u120 120),Z524,Z524⟩,Z1398,(R Z2327 u125 125),Z3686⟩,⟨(R Z694 u16 16),Z1770,(R (R Z2642 u119 119) u123 123),Z3878⟩,⟨Z952,(R u98 Z1942 98),Z2968,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3986,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1021 u88 88) u92 92),(R (R Z2010 u111 111) u119 119),(R u62 Z3197 62)⟩,⟨⟨(R Z349 u69 69),Z4082,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1259,(R Z2195 u59 59),Z3539⟩,⟨Z558,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u63 (R u48 Z2385 48) 63),Z3761⟩,⟨(R u96 (R u80 Z811 80) 96),(R u34 Z1812 34),(R (R Z2721 u55 55) u61 61),Z3908⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4009 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1070 u69 69),Z2065,Z3328⟩,⟨⟨(R u1 Z424 1),Z4103,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1290 18),(R u48 Z2230 48),Z3586⟩,⟨Z622,(R u98 (R u65 Z1692 65) 98),(R (R u48 (R Z2460 u16 16) 48) u64 64),Z3803⟩,⟨(R u18 Z896 18),Z1866,(R u62 Z2767 62),Z3929⟩⟩,⟨⟨⟨Z249,Z4029,Z249,Z249⟩,(R u82 Z1121 82),Z2103,Z3415⟩,⟨⟨(R Z483 u2 2),(R Z4122 u124 124),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1349,Z2294,Z3639⟩,⟨Z654,(R u98 (R Z1745 u66 66) 98),(R u98 (R u82 Z2577 82) 98),Z3848⟩,⟨Z926,(R u34 Z1910 34),Z2932,Z3949⟩⟩,⟨⟨⟨Z317,(R Z4048 u124 124),Z317,Z317⟩,Z1185,Z2140,Z3467⟩,⟨⟨Z531,(R Z4149 u124 124),Z531,Z531⟩,Z1410,(R u48 Z2331 48),Z3706⟩,⟨Z735,Z1780,Z2647,Z3883⟩,⟨Z962,Z1958,(R u62 Z2977 62),Z3968⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
