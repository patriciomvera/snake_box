import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1425571) (lf 155655) (lf 155655)) (lf 8486322024707362447522) (lf 5167996941) (lf 7584194609)) (node (node (lf 96216999387275) (lf 119859250413626) (lf 96216999387275) (lf 96216999387275)) (lf 133602945179827) (lf 7852433491) (lf 16980549853)) (node (node (lf 118209782145171) (lf 15033253984) (lf 118209782145171) (lf 118209782145171)) (lf 106115288719513) (lf 1558296054712647754) (lf 3506497)) (node (lf 4362346525) (lf 1441187618913452080) (lf 893029) (lf 3375485))) (node (node (node (lf 4764917767) (lf 15033720928) (lf 4764917767) (lf 4764917767)) (lf 58827831861259) (lf 13893165199) (lf 1099011914909499570)) (node (node (lf 3422724115) (lf 15369502784) (lf 3422724115) (lf 3422724115)) (lf 3825639445) (lf 1540279456911474758) (lf 3449251)) (node (node (lf 119309428007063) (lf 133056342933606) (lf 119309428007063) (lf 119309428007063)) (lf 9150449853405433495704) (lf 68725718605901) (lf 3277139)) (node (lf 53330676293649) (lf 11953940565911115726914) (lf 127558852821158) (lf 117657408552976))) (node (node (node (lf 1006739467) (lf 1425475) (lf 1006739467) (lf 1006739467)) (lf 7315365933) (lf 15101141137) (lf 9150688575524852891828)) (node (node (lf 1220629) (lf 16912449603) (lf 1220629) (lf 1220629)) (lf 1396146674501828646) (lf 66526963769431) (lf 3473695)) (node (lf 3959644171) (lf 1548349) (lf 121510733389981) (lf 3318163)) (node (lf 319523) (lf 963883583378350214) (lf 136905372803241) (lf 10201096216))) (node (node (node (lf 13624369291) (lf 113261912113206) (lf 13624369291) (lf 13624369291)) (lf 35737416605713) (lf 102158438020455122562727954) (lf 136904768684216)) (node (node (lf 954862087519248530) (lf 126458199326806) (lf 954862087519248530) (lf 954862087519248530)) (lf 35737953558569) (lf 136903762043081) (lf 3359031)) (node (lf 85837127663781805736280076) (lf 106115557187741) (lf 1585320401323098144) (lf 3482023)) (node (lf 1876141) (lf 14564270217) (lf 110016382146554406048989228) (lf 102265050841116)))) (node (node (node (node (lf 1335431) (lf 12483584058) (lf 1335431) (lf 1335431)) (lf 3825541159) (lf 1941709) (lf 16175169768)) (node (node (lf 113811198713999) (lf 126456320278586) (lf 113811198713999) (lf 113811198713999)) (lf 133602945163411) (lf 14564368595) (lf 139104664527037)) (node (node (lf 963870386017198226) (lf 138553498501216) (lf 963870386017198226) (lf 963870386017198226)) (lf 136901614297241) (lf 14832853203) (lf 3195205)) (node (lf 6509830169) (lf 106115557171361) (lf 1941733) (lf 3506557))) (node (node (node (lf 13355835527) (lf 868387) (lf 13355835527) (lf 13355835527)) (lf 102816082649227) (lf 16174932173) (lf 68727597867093)) (node (node (lf 3422773267) (lf 133053792796736) (lf 3422773267) (lf 3422773267)) (lf 12685058227) (lf 119311441748167) (lf 3178773)) (node (node (lf 6789122479188201341064) (lf 16241279082) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33539064487963) (lf 53332555767837) (lf 3408215)) (node (lf 106113677893777) (lf 1745101) (lf 127008761233574) (lf 126453501706256))) (node (node (node (lf 5033287691) (lf 15033811040) (lf 5033287691) (lf 5033287691)) (lf 15906218155) (lf 1008919579920498832) (lf 66528305946681)) (node (node (lf 10182981059645553156114) (lf 13825253454) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 101717107957927) (lf 66526426882073) (lf 3195173)) (node (lf 102814874558611) (lf 68723839311931) (lf 139103322218701) (lf 3490145)) (node (lf 1368227) (lf 5973286983) (lf 7315742819) (lf 123155503644696))) (node (node (node (lf 95118293049483) (lf 12214640694) (lf 95118293049483) (lf 95118293049483)) (lf 62126769446929) (lf 133605361361107) (lf 1990875)) (node (node (lf 5838675991) (lf 136353804124246) (lf 5838675991) (lf 5838675991)) (lf 66524279136281) (lf 123709622493337) (lf 3522871)) (node (lf 8117288054694580748428) (lf 106115557138589) (lf 15101305049) (lf 3506547)) (node (lf 56628540153895) (lf 58829979623499) (lf 1135039063399366828) (lf 117658213859356)))) (node (node (node (node (lf 89070240874630) (lf 1335363) (lf 89070240874630) (lf 89070240874630)) (lf 7046832169) (lf 15906480269) (lf 1666395641519816754)) (node (node (lf 927820697673220230) (lf 136351925076026) (lf 927820697673220230) (lf 927820697673220230)) (lf 8929061900174174208146) (lf 14832836821) (lf 3187075)) (node (node (lf 48932092846101) (lf 1876074) (lf 48932092846101) (lf 48932092846101)) (lf 106115288604825) (lf 990912328639266970) (lf 3342661)) (node (lf 35736342732825) (lf 12953551008) (lf 7047274535) (lf 85771570872336))) (node (node (node (lf 22541666230281) (lf 16241279011) (lf 22541666230281) (lf 22541666230281)) (lf 1417261) (lf 13893181585) (lf 136905641320661)) (node (node (lf 14161191059) (lf 14362001475) (lf 14161191059) (lf 14161191059)) (lf 12416622741) (lf 118761685926086) (lf 3490073)) (node (node (lf 7969822190145161560200) (lf 136355548954736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1414162721943142426) (lf 105181121531399715324264476) (lf 3211609)) (node (lf 123705863905425) (lf 98531217785703672605851654) (lf 66527500509225) (lf 136349106503696))) (node (node (node (lf 9597722763) (lf 1425514) (lf 9597722763) (lf 9597722763)) (lf 1062952877763674252) (lf 50033618231379) (lf 1693419987324829752)) (node (node (lf 99516339626131) (lf 131955220676686) (lf 99516339626131) (lf 99516339626131)) (lf 828762948696850582) (lf 103972048106303450790821912) (lf 3326245)) (node (lf 120409073885339) (lf 68723570860061) (lf 139103053652125) (lf 3309923)) (node (lf 10773348927599370633250) (lf 1646791) (lf 59930564976683) (lf 131951596797976))) (node (node (node (lf 918820095555379338) (lf 131953610063926) (lf 918820095555379338) (lf 918820095555379338)) (lf 63225878454323) (lf 120410953375891) (lf 2072701)) (node (node (lf 3691175943) (lf 126458467762266) (lf 3691175943) (lf 3691175943)) (lf 66524816023593) (lf 136904298930329) (lf 3440955)) (node (lf 8117414157133615890572) (lf 139101174472861) (lf 1859683) (lf 3375481)) (node (lf 127005338443943) (lf 99740291179273090748661770) (lf 925799) (lf 15369207836)))) (node (node (node (node (lf 1543626759) (lf 14362632278) (lf 1543626759) (lf 1543626759)) (lf 15637881001) (lf 5302181903) (lf 16443662515)) (node (node (lf 10805715081) (lf 117660629778496) (lf 10805715081) (lf 10805715081)) (lf 4094074931) (lf 14832803989) (lf 3285391)) (node (node (lf 101715631349911) (lf 16643981413) (lf 101715631349911) (lf 101715631349911)) (lf 7084382990303170461848) (lf 68725987057755) (lf 3424585)) (node (lf 53330676293661) (lf 680003) (lf 128108608643239) (lf 102264245534736))) (node (node (node (lf 92919001391241) (lf 16912769148) (lf 92919001391241) (lf 92919001391241)) (lf 7315234859) (lf 16175079629) (lf 136905641074869)) (node (node (lf 12013756563) (lf 868419) (lf 12013756563) (lf 12013756563)) (lf 9002857885867424759956) (lf 1777753) (lf 3522845)) (node (node (lf 50029725442067) (lf 138555109113976) (lf 50029725442067) (lf 50029725442067)) (lf 12685107355) (lf 123709890977949) (lf 3440987)) (node (lf 1008894837687255184) (lf 127008023109831) (lf 132506789404841) (lf 11678187544))) (node (node (node (lf 10403045515) (lf 16912859260) (lf 10403045515) (lf 10403045515)) (lf 96218677297294) (lf 63227757748243) (lf 136904835801273)) (node (node (lf 117108525703317) (lf 119861129461846) (lf 117108525703317) (lf 117108525703317)) (lf 100617260679318) (lf 119311441764505) (lf 3326251)) (node (lf 981886983818403978) (lf 68723839311901) (lf 9298167940976811278492) (lf 3309933)) (node (lf 1417385) (lf 1777865) (lf 58830516477995) (lf 10469269532))) (node (node (node (lf 1140973575) (lf 105565599039546) (lf 1140973575) (lf 1140973575)) (lf 92487031301390908245950482) (lf 1089988771796639890) (lf 1711436585662906428)) (node (node (lf 118207768879251) (lf 136354072559706) (lf 118207768879251) (lf 118207768879251)) (lf 106115288719541) (lf 9150593986187843141784) (lf 3350935)) (node (lf 157231907782670) (lf 9298023808194401697964) (lf 1089997568963535010) (lf 3506553)) (node (lf 127005875364007) (lf 119860459298954) (lf 843855) (lf 133051376877596))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214255651) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8486322021408760414342) (lf 1679563) (lf 7584161841)) (node (node (lf 113809185431691) (lf 123157785346106) (lf 113809185431691) (lf 113809185431691)) (lf 102816485367955) (lf 5704933397) (lf 16980484317)) (node (node (lf 118209782145159) (lf 131956428636256) (lf 118209782145159) (lf 118209782145159)) (lf 136902151184567) (lf 1558296054712647706) (lf 3522881)) (node (lf 6509830173) (lf 1441187618913452064) (lf 958565) (lf 3391869))) (node (node (node (lf 10134560903) (lf 1876131) (lf 10134560903) (lf 10134560903)) (lf 10994736873683535806474) (lf 113813078204559) (lf 2007157)) (node (node (lf 5570207763) (lf 126456722931776) (lf 5570207763) (lf 5570207763)) (lf 7852204085) (lf 1540279456911474710) (lf 3514795)) (node (node (lf 101715094446217) (lf 136354877866086) (lf 101715094446217) (lf 101715094446217)) (lf 9150449853405299277976) (lf 51133398229021) (lf 3293523)) (node (lf 88521223381137) (lf 1679561) (lf 1044962122311188646) (lf 119856431841296))) (node (node (node (lf 2885787659) (lf 13825851470) (lf 2885787659) (lf 2885787659)) (lf 7315234829) (lf 16174882961) (lf 9298262528114529304756)) (node (node (lf 15944596496403) (lf 117661569302606) (lf 15944596496403) (lf 15944596496403)) (lf 1396146674501828630) (lf 53332287348761) (lf 3490079)) (node (lf 6107127819) (lf 35738222026805) (lf 139103053766813) (lf 3375457)) (node (lf 352291) (lf 1035941177416278150) (lf 8855486620552901755048) (lf 113259898847256))) (node (node (node (lf 13624500363) (lf 117659958689846) (lf 13624500363) (lf 13624500363)) (lf 62126769446957) (lf 120410953392339) (lf 2072819)) (node (node (lf 1237015) (lf 14362165334) (lf 1237015) (lf 1237015)) (lf 35737953558553) (lf 119311441666201) (lf 3408183)) (node (lf 103914654638229) (lf 139101174472891) (lf 1585320401323098144) (lf 3359091)) (node (lf 1876149) (lf 15638012041) (lf 139104396091597) (lf 105563585773596)))) (node (node (node (node (lf 1204363) (lf 12885426211) (lf 1204363) (lf 1204363)) (lf 7046766631) (lf 1679501) (lf 1990771)) (node (node (lf 113811198697611) (lf 12483117114) (lf 113811198697611) (lf 113811198697611)) (lf 6863008549520194945170) (lf 14832804051) (lf 139104664395965)) (node (node (lf 963870386017198214) (lf 15435874405) (lf 963870386017198214) (lf 963870386017198214)) (lf 106115288703129) (lf 14832853195) (lf 3227973)) (node (lf 4362346513) (lf 106115490054304) (lf 2007269) (lf 3539325))) (node (node (node (lf 11208417415) (lf 1335402) (lf 11208417415) (lf 11208417415)) (lf 837765199746654370) (lf 13893214353) (lf 68727597867061)) (node (node (lf 5570453523) (lf 136352327729216) (lf 5570453523) (lf 5570453523)) (lf 12148170901) (lf 119311441748119) (lf 3277077)) (node (node (lf 7969714099905612644488) (lf 16643981418) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1414163272303001642) (lf 68725987057741) (lf 3424599)) (node (lf 123705863938193) (lf 1876181) (lf 1908841) (lf 9664544784))) (node (node (node (lf 2885902347) (lf 1425509) (lf 2885902347) (lf 2885902347)) (lf 12684992653) (lf 1080977173958426768) (lf 1693419988130267224)) (node (node (lf 86321931657363) (lf 15369617486) (lf 86321931657363) (lf 86321931657363)) (lf 101717107957911) (lf 66526963769429) (lf 3227941)) (node (lf 120407060603027) (lf 33539064504349) (lf 123709890863261) (lf 3514795)) (node (lf 1400995) (lf 7047028807) (lf 7315742795) (lf 15369175064))) (node (node (node (lf 95118293082253) (lf 15369420854) (lf 95118293082253) (lf 95118293082253)) (lf 11216124826914660876304) (lf 120410819158163) (lf 1990843)) (node (node (lf 47832447000599) (lf 138552827412566) (lf 47832447000599) (lf 47832447000599)) (lf 35737953542169) (lf 136903762026649) (lf 3211577)) (node (lf 8117414157133615939732) (lf 139101174472885) (lf 15101304993) (lf 3539315)) (node (lf 10847144904496058220550) (lf 58829979639883) (lf 1080994217999302828) (lf 119857237147676)))) (node (node (node (node (lf 1006706695) (lf 13825064995) (lf 1006706695) (lf 1006706695)) (lf 7046897705) (lf 1695823) (lf 1666395641519685682)) (node (node (lf 26939175854093) (lf 138550948364346) (lf 26939175854093) (lf 26939175854093)) (lf 8929061901273685835922) (lf 16443449557) (lf 3195139)) (node (node (lf 84628054252200188107210772) (lf 16107044965) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136902151184553) (lf 1810525) (lf 3162439)) (node (lf 53328528777241) (lf 12953518240) (lf 6913024071) (lf 10939924496))) (node (node (node (lf 40133852274697) (lf 16241680498) (lf 40133852274697) (lf 40133852274697)) (lf 3288703019) (lf 16175079631) (lf 136905641320629)) (node (node (lf 10403111059) (lf 14630469699) (lf 10403111059) (lf 10403111059)) (lf 16443187381) (lf 118761685926038) (lf 3522841)) (node (node (lf 1269787) (lf 138554572243056) (lf 1269787) (lf 1269787)) (lf 103916399648939) (lf 123709890978005) (lf 3293529)) (node (lf 123708011454617) (lf 118211393167559) (lf 108807456308923179341512744) (lf 138548129792016))) (node (node (node (lf 10403029131) (lf 16107552880) (lf 10403029131) (lf 10403029131)) (lf 96218744414351) (lf 63228026200147) (lf 136905641238745)) (node (node (lf 117108525670547) (lf 133054732320846) (lf 117108525670547) (lf 117108525670547)) (lf 101167352135846) (lf 103972048137830297449857048) (lf 3162407)) (node (lf 120409073868947) (lf 68723839311925) (lf 9298167940976811344076) (lf 3342691)) (node (lf 1384611) (lf 14564270279) (lf 7181459531) (lf 133051108442136))) (node (node (node (lf 918828891648401546) (lf 133053121708086) (lf 918828891648401546) (lf 918828891648401546)) (lf 32439284424723) (lf 133605092909203) (lf 68727329235005)) (node (node (lf 5838659591) (lf 14630600794) (lf 5838659591) (lf 5838659591)) (lf 66524816023577) (lf 136903761928345) (lf 3506491)) (node (lf 157232310468630) (lf 139100905971869) (lf 63229100089443) (lf 3408249)) (node (lf 100616656707719) (lf 120410416455883) (lf 925775) (lf 126454307012636)))) (node (node (node (node (lf 2617368583) (lf 14630469667) (lf 2617368583) (lf 2617368583)) (lf 15637749897) (lf 1504245711217672206) (lf 134706483716307)) (node (node (lf 720655664502898824) (lf 119859653066816) (lf 720655664502898824) (lf 720655664502898824)) (lf 3557187605) (lf 16443416725) (lf 3293443)) (node (node (lf 119307817394327) (lf 16644874360) (lf 119307817394327) (lf 119307817394327)) (lf 9150449853405433594024) (lf 53332555816989) (lf 3342667)) (node (lf 35736342700049) (lf 811075) (lf 128108608413863) (lf 105562780467216))) (node (node (node (lf 900812294115631238) (lf 12215238710) (lf 900812294115631238) (lf 900812294115631238)) (lf 4094042157) (lf 15101173905) (lf 139104664330421)) (node (node (lf 14161240211) (lf 16107044931) (lf 14161240211) (lf 14161240211)) (lf 1499191) (lf 53332287348821) (lf 3359007)) (node (lf 50031738724379) (lf 12550824107) (lf 139103053766869) (lf 3490139)) (node (lf 1008911880453062808) (lf 118211393151111) (lf 136904835915977) (lf 100065759117336))) (node (node (node (lf 11476787339) (lf 102266795671606) (lf 11476787339) (lf 11476787339)) (lf 11745443982) (lf 63228026183699) (lf 136905574121688)) (node (node (lf 117110136316053) (lf 123159664394326) (lf 117110136316053) (lf 117110136316053)) (lf 1515577) (lf 123709622509769) (lf 3211569)) (node (lf 981886983751221386) (lf 95509714830349899516968988) (lf 9298154428528259072156) (lf 3342701)) (node (lf 1482921) (lf 1908937) (lf 1941613) (lf 10940022812))) (node (node (node (lf 5301739535) (lf 12482797626) (lf 5301739535) (lf 5301739535)) (lf 92487031319405306755432466) (lf 1089990970819895442) (lf 1711436585126035516)) (node (node (lf 100615582834823) (lf 138553095848026) (lf 100615582834823) (lf 100615582834823)) (lf 101717107974297) (lf 1794139) (lf 3375425)) (node (lf 1318945) (lf 9298010295745849426076) (lf 133056209641634) (lf 3539321)) (node (lf 127005338427527) (lf 1679437) (lf 1648379043383132238) (lf 136349911810076))))) (node (node (node (node (node (lf 1138823) (lf 12215148598) (lf 1138823) (lf 1138823)) (lf 8486322024707295297670) (lf 15906480331) (lf 62129722695729)) (node (node (lf 96216999387271) (lf 12483076154) (lf 96216999387271) (lf 96216999387271)) (lf 102816619585683) (lf 5973385237) (lf 16980484285)) (node (node (lf 819738705199775878) (lf 133055940280416) (lf 819738705199775878) (lf 819738705199775878)) (lf 101717107875993) (lf 1558296054712582170) (lf 3547567)) (node (lf 2214797329) (lf 1441187618913386528) (lf 1876195) (lf 3416479))) (node (node (node (lf 10134610055) (lf 15435874339) (lf 10134610055) (lf 10134610055)) (lf 102816082665643) (lf 113813011087502) (lf 68727597867123)) (node (node (lf 1812127763) (lf 12885770304) (lf 1812127763) (lf 1812127763)) (lf 4094074901) (lf 1540279456911376406) (lf 3547567)) (node (node (lf 119309428007061) (lf 138553901154406) (lf 119309428007061) (lf 119309428007061)) (lf 1531963) (lf 68725718605853) (lf 3342675)) (node (lf 106113677893785) (lf 1745097) (lf 1044962122311188646) (lf 123154966773776))) (node (node (node (lf 1812062219) (lf 14362722390) (lf 1812062219) (lf 1812062219)) (lf 12684992683) (lf 16175079569) (lf 9298276040562678857908)) (node (node (lf 46731190542357) (lf 119860592590926) (lf 46731190542357) (lf 46731190542357)) (lf 1396146674501730326) (lf 66526426882121) (lf 3522847)) (node (lf 6107389979) (lf 35738222026797) (lf 139103322218709) (lf 3408225)) (node (lf 417827) (lf 1035945575462789254) (lf 9150634525732254580904) (lf 117657945423896))) (node (node (node (lf 42333143965709) (lf 119858981978166) (lf 42333143965709) (lf 42333143965709)) (lf 35737416572945) (lf 133605092925651) (lf 2072795)) (node (node (lf 1677910035) (lf 131955757547606) (lf 1677910035) (lf 1677910035)) (lf 66524816023607) (lf 136903762043033) (lf 3424567)) (node (lf 121508719730837) (lf 103916399665309) (lf 193520556802080) (lf 3391859)) (node (lf 1026919682631073954) (lf 1663051) (lf 139104396091565) (lf 10469531676)))) (node (node (node (node (lf 1335435) (lf 12886237248) (lf 1335435) (lf 1335435)) (lf 3825606697) (lf 15906611405) (lf 64329148424243)) (node (node (lf 113811198697607) (lf 131953878499386) (lf 113811198697607) (lf 113811198697607)) (lf 8929061901273753084066) (lf 16443416787) (lf 1139544861982818492)) (node (node (lf 963870385950048390) (lf 15436914790) (lf 963870385950048390) (lf 963870385950048390)) (lf 136902151184565) (lf 14698569931) (lf 3260741)) (node (lf 6509830161) (lf 12953551032) (lf 1892455) (lf 3383707))) (node (node (node (lf 13355901063) (lf 16107044899) (lf 13355901063) (lf 13355901063)) (lf 783720904639398026) (lf 15101190345) (lf 112434676557187076642734132)) (node (node (lf 10403094675) (lf 138551351017536) (lf 10403094675) (lf 10403094675)) (lf 16443154611) (lf 119311441649815) (lf 3375385)) (node (node (lf 7969822190145161576596) (lf 16912449642) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1414163272303001626) (lf 53332555702301) (lf 3490135)) (node (lf 123708011454621) (lf 125358554317000) (lf 66527500755017) (lf 131951059927056))) (node (node (node (lf 5033385995) (lf 1876142) (lf 5033385995) (lf 5033385995)) (lf 15906349229) (lf 1080987069563076752) (lf 1693419988130267192)) (node (node (lf 99516071190675) (lf 126457662455886) (lf 99516071190675) (lf 99516071190675)) (lf 101717107859607) (lf 66526963769417) (lf 3260709)) (node (lf 102814874558603) (lf 68723570860085) (lf 139103322218653) (lf 3539297)) (node (lf 1466531) (lf 7047028745) (lf 7315742763) (lf 126454038577176))) (node (node (node (lf 112710479126669) (lf 126456051843126) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 133604958691475) (lf 1794235)) (node (node (lf 3691175955) (lf 123159932829786) (lf 3691175955) (lf 3691175955)) (lf 66524816023605) (lf 136904298930377) (lf 3359035)) (node (lf 8117414157133615939724) (lf 106115557073053) (lf 15101272225) (lf 3342709)) (node (lf 100617059377319) (lf 50033081278475) (lf 1135037413527748780) (lf 123155772080156)))) (node (node (node (node (lf 2617319431) (lf 13825761358) (lf 2617319431) (lf 2617319431)) (lf 12416524455) (lf 5302214727) (lf 1666395090623021106)) (node (node (lf 9731956877) (lf 12885450816) (lf 9731956877) (lf 9731956877)) (lf 1482805) (lf 14564368533) (lf 3227907)) (node (node (lf 84628054252200188107210760) (lf 16108003440) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136902151184537) (lf 53332555817045) (lf 3211591)) (node (lf 35736342732817) (lf 581699) (lf 6912794663) (lf 11678122000))) (node (node (node (lf 40134926016521) (lf 16643981347) (lf 40134926016521) (lf 40134926016521)) (lf 4094009387) (lf 15101190289) (lf 139104933028053)) (node (node (lf 12013723795) (lf 15033172035) (lf 12013723795) (lf 12013723795)) (lf 16443220149) (lf 118761685827734) (lf 3391773)) (node (node (lf 3959660571) (lf 136355683172466) (lf 3959660571) (lf 3959660571)) (lf 12685107379) (lf 123709890977997) (lf 3359067)) (node (lf 123708011454609) (lf 127007486189767) (lf 136905372803303) (lf 85772107743256))) (node (node (node (lf 11476770955) (lf 16241770610) (lf 11476770955) (lf 11476770955)) (lf 96218677297294) (lf 63228026216531) (lf 136905641238713)) (node (node (lf 117110136283283) (lf 136353267253326) (lf 117110136283283) (lf 117110136283283)) (lf 101167352135830) (lf 123709622509781) (lf 3309863)) (node (lf 120409073868939) (lf 35738221912093) (lf 8265136760400524181660) (lf 3211625)) (node (lf 1417379) (lf 15638012103) (lf 7181459499) (lf 136349643374616))) (node (node (node (lf 1171471) (lf 136351656640566) (lf 1171471) (lf 1171471)) (lf 63225878470707) (lf 1089990970954121427) (lf 1711436585663037532)) (node (node (lf 5838921751) (lf 131956025983066) (lf 5838921751) (lf 5838921751)) (lf 66524279021593) (lf 9150593986187843240136) (lf 3522875)) (node (lf 157232310468622) (lf 139100905906333) (lf 106993846205060452603936802) (lf 3424633)) (node (lf 127005875314855) (lf 120410416439435) (lf 876647) (lf 10469851164)))) (node (node (node (node (lf 4764852231) (lf 14631067738) (lf 4764852231) (lf 4764852231)) (lf 1400875) (lf 13893198023) (lf 16309313747)) (node (node (lf 1204243) (lf 123158187999296) (lf 1204243) (lf 1204243)) (lf 7852171315) (lf 9003002018649834406036) (lf 3326211)) (node (node (lf 101715094462601) (lf 15435907174) (lf 101715094462601) (lf 101715094462601)) (lf 9150449853405433594008) (lf 68725718605909) (lf 3457359)) (node (lf 53328528744465) (lf 598083) (lf 127008828350631) (lf 9664225296))) (node (node (node (lf 900812294652502150) (lf 12483674170) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288702989) (lf 16174915729) (lf 9298276040563618513108)) (node (node (lf 14161436819) (lf 16241279043) (lf 14161436819) (lf 14161436819)) (lf 31339772796951) (lf 48934106603545) (lf 3408159)) (node (lf 3959644179) (lf 12550758555) (lf 121510733455517) (lf 3539291)) (node (lf 1008911880453062800) (lf 127007486173319) (lf 136904835915945) (lf 102264782405656))) (node (node (node (lf 13624270987) (lf 105565330604086) (lf 13624270987) (lf 13624270987)) (lf 11745411214) (lf 102157552558725185994768402) (lf 136905574121656)) (node (node (lf 117110136348821) (lf 14362124374) (lf 117110136348821) (lf 117110136348821)) (lf 35737953558581) (lf 136904298930391) (lf 3162419)) (node (lf 1286173) (lf 106115557187765) (lf 1843297) (lf 3285391)) (node (lf 1876137) (lf 1646729) (lf 68727060930667) (lf 11678220316))) (node (node (node (lf 5301723147) (lf 113262180548666) (lf 5301723147) (lf 5301723147)) (lf 102816619602099) (lf 1089990970954113170) (lf 14020088509751603462204)) (node (node (lf 118207768879239) (lf 15369764960) (lf 118207768879239) (lf 118207768879239)) (lf 136901614297269) (lf 51133398278219) (lf 3408193)) (node (lf 2214830105) (lf 1581121) (lf 827491) (lf 3187075)) (node (lf 127005875298439) (lf 6241755211) (lf 1974385) (lf 138548935098396))))) (node (node (node (node (node (lf 1204359) (lf 12482723875) (lf 1204359) (lf 1204359)) (lf 3288670247) (lf 1810637) (lf 16175177961)) (node (node (lf 113809185431687) (lf 15369453626) (lf 113809185431687) (lf 113809185431687)) (lf 133603213631667) (lf 7852433429) (lf 16980353213)) (node (node (lf 963853893275631750) (lf 136354475212896) (lf 963853893275631750) (lf 963853893275631750)) (lf 136901614297257) (lf 1558295504352788506) (lf 3178821)) (node (lf 4362346521) (lf 1441187618644951072) (lf 1908965) (lf 3441021))) (node (node (node (lf 11208351879) (lf 15436374118) (lf 11208351879) (lf 11208351879)) (lf 96218878664843) (lf 15101190349) (lf 68727329415253)) (node (node (lf 5570224147) (lf 131954281152576) (lf 5570224147) (lf 5570224147)) (lf 12416622771) (lf 1540278906820018198) (lf 3244303)) (node (node (lf 119309428072601) (lf 16107044970) (lf 119309428072601) (lf 119309428072601)) (lf 33539064487979) (lf 68725987057749) (lf 3359063)) (node (lf 123705863938201) (lf 1876169) (lf 127558852591782) (lf 15369109520))) (node (node (node (lf 2885804043) (lf 14631157850) (lf 2885804043) (lf 2885804043)) (lf 11611234445) (lf 1080987069697327304) (lf 2039929)) (node (node (lf 10182981059645284720658) (lf 123159127523406) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1396146124410372118) (lf 48934106505241) (lf 3178789)) (node (lf 50031738707979) (lf 35738222026781) (lf 123709890928797) (lf 3440993)) (node (lf 811043) (lf 1646665) (lf 9150666052578913616040) (lf 119856968712216))) (node (node (node (lf 86321394720907) (lf 123157516910646) (lf 86321394720907) (lf 86321394720907)) (lf 62126769446953) (lf 118211795902611) (lf 2072763)) (node (node (lf 3691192343) (lf 133055269191766) (lf 3691192343) (lf 3691192343)) (lf 66524279136297) (lf 136904298930389) (lf 3506487)) (node (lf 6936696433977169445004) (lf 103916399599773) (lf 193520556769312) (lf 3424627)) (node (lf 1368103) (lf 50033081294923) (lf 132507057627309) (lf 113260167282716)))) (node (node (node (node (lf 1335443) (lf 548899) (lf 1335443) (lf 1335443)) (lf 3288670217) (lf 14832738445) (lf 1666395641519816786)) (node (node (lf 783705509597364358) (lf 133053390143546) (lf 783705509597364358) (lf 783705509597364358)) (lf 8929043885775664726162) (lf 14295916693) (lf 3162371)) (node (node (lf 1253401) (lf 868453) (lf 1253401) (lf 1253401)) (lf 136901614280857) (lf 14698504347) (lf 3293509)) (node (lf 6510092321) (lf 106115490054304) (lf 7047274595) (lf 83572547584016))) (node (node (node (lf 13356032135) (lf 16107462768) (lf 13356032135) (lf 13356032135)) (lf 837764100167843978) (lf 16174932169) (lf 139104933028083)) (node (node (lf 12013707411) (lf 13825065027) (lf 12013707411) (lf 12013707411)) (lf 12685090997) (lf 118211661586583) (lf 3424537)) (node (node (lf 7969822186296669536392) (lf 133057014022256) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1414163272302936090) (lf 68725987057693) (lf 3539287)) (node (lf 106113677861009) (lf 1630279) (lf 66527500754985) (lf 133050571571216))) (node (node (node (lf 5033517067) (lf 15436464230) (lf 5033517067) (lf 5033517067)) (lf 15906218125) (lf 1728595) (lf 1693419988130136120)) (node (node (lf 117108257235091) (lf 13825294414) (lf 117108257235091) (lf 117108257235091)) (lf 100617327796375) (lf 66526963769369) (lf 3309861)) (node (lf 120407060603019) (lf 68723570860077) (lf 139103053717661) (lf 3162467)) (node (lf 1859747) (lf 12101532535098123534344) (lf 59930565173323) (lf 10201415704))) (node (node (node (lf 112711552966797) (lf 12214681654) (lf 112711552966797) (lf 112711552966797)) (lf 32439284441139) (lf 133605361377491) (lf 138554707230906)) (node (node (lf 5838659603) (lf 15369715802) (lf 5838659603) (lf 5838659603)) (lf 35737953443865) (lf 123709622395033) (lf 3391803)) (node (lf 8117414155484147122316) (lf 139101174472877) (lf 123709823844512) (lf 3252619)) (node (lf 96218610196615) (lf 58829979607051) (lf 925803) (lf 10469810204)))) (node (node (node (node (lf 4764803079) (lf 14362001443) (lf 4764803079) (lf 4764803079)) (lf 15637749927) (lf 5302214671) (lf 16443662547)) (node (node (lf 10805715087) (lf 113262583201856) (lf 10805715087) (lf 10805715087)) (lf 3825639475) (lf 16443482325) (lf 3260675)) (node (node (lf 101715094462613) (lf 16242221170) (lf 101715094462613) (lf 101715094462613)) (lf 136901614182553) (lf 53332555817037) (lf 3342663)) (node (lf 53328528777233) (lf 614467) (lf 128108608643271) (lf 100065222246416))) (node (node (node (lf 92919001325703) (lf 16644333688) (lf 92919001325703) (lf 92919001325703)) (lf 3020251149) (lf 16174932113) (lf 139104933028021)) (node (node (lf 14161207443) (lf 15435874371) (lf 14161207443) (lf 14161207443)) (lf 16443154581) (lf 118211594469526) (lf 3490077)) (node (node (lf 6107144219) (lf 138554706460786) (lf 6107144219) (lf 6107144219)) (lf 12685107371) (lf 139103322218715) (lf 3391835)) (node (lf 864779649611399312) (lf 127008023060679) (lf 132506789404873) (lf 10939990040))) (node (node (node (lf 13624254603) (lf 16644423800) (lf 13624254603) (lf 13624254603)) (lf 11745444006) (lf 50033618214931) (lf 136905641107641)) (node (node (lf 99516339658901) (lf 138552290541646) (lf 99516339658901) (lf 99516339658901)) (lf 101167352037526) (lf 136903762043093) (lf 3244331)) (node (lf 981886983818403986) (lf 68723839311917) (lf 9298167940976811344028) (lf 3309929)) (node (lf 1482915) (lf 13490512009) (lf 7181262891) (lf 138548666662936))) (node (node (node (lf 1140973579) (lf 138550679928886) (lf 1140973579) (lf 1140973579)) (lf 92484965266054652776169490) (lf 981902380739747986) (lf 1711436585663037500)) (node (node (lf 100615582834835) (lf 133055537627226) (lf 100615582834835) (lf 100615582834835)) (lf 94300641436780481642561560) (lf 8265118743802991411352) (lf 3244349)) (node (lf 157232310435854) (lf 7084401006900703232156) (lf 126459139874978) (lf 3449251)) (node (lf 100617059360903) (lf 113263389532298) (lf 876623) (lf 131951865233436)))) (node (node (node (node (lf 2617434119) (lf 15033172003) (lf 2617434119) (lf 2617434119)) (lf 58827831877675) (lf 13893197967) (lf 16309313715)) (node (node (lf 1812111379) (lf 12885729344) (lf 1812111379) (lf 1812111379)) (lf 4094107701) (lf 1761367) (lf 3350935)) (node (node (lf 119307280507017) (lf 131956831289446) (lf 119307280507017) (lf 119307280507017)) (lf 9150418326558640242840) (lf 51133398294557) (lf 3162451)) (node (lf 53330676293657) (lf 630857) (lf 127558852821190) (lf 113259361976336))) (node (node (node (lf 1138699) (lf 12886327360) (lf 1138699) (lf 1138699)) (lf 7315267629) (lf 16175079625) (lf 9298276040563618513076)) (node (node (lf 7748434236364146507923) (lf 16643981379) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339772698647) (lf 53332287348809) (lf 3440927)) (node (lf 6107127827) (lf 846779546229620890) (lf 139103053766861) (lf 3244381)) (node (lf 1008911880453030032) (lf 127008023044231) (lf 136905372803273) (lf 105563317338136))) (node (node (node (lf 11476885643) (lf 12214362166) (lf 11476885643) (lf 11476885643)) (lf 96218677297294) (lf 102158438002440724053245970) (lf 136905573990584)) (node (node (lf 954862087250813074) (lf 15369683030) (lf 954862087250813074) (lf 954862087250813074)) (lf 66524279136309) (lf 123709622509721) (lf 3277107)) (node (lf 85837127663781805736280084) (lf 106115557187757) (lf 193520556802136) (lf 3309935)) (node (lf 1482925) (lf 15638143177) (lf 68726792478765) (lf 100066027552796))) (node (node (node (lf 9961593089371192508422) (lf 117660227125306) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 100617462112403) (lf 1744981) (lf 16980549869)) (node (node (lf 118209782161559) (lf 126458870415456) (lf 118209782161559) (lf 118209782161559)) (lf 106115288719529) (lf 51133398212635) (lf 3440961)) (node (lf 2214830097) (lf 35738222010417) (lf 860261) (lf 3219847)) (node (lf 6715398561535624495238) (lf 7315497035) (lf 7584194665) (lf 1425443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24ee2f885f31199 0x109249ec3d90759 0x1e3435d493f87a2 0x5cc4a0c6fb0d77) (w 0x251626787cc9287 0x24c448184cf0fa1 0x25260a28172928f 0x23fa381c6a50e05)) (q (w 0x1c024a2c923128a 0x252e36183870d46 0x1bfc4a6c7770ee9 0x220a4a8c64d129f) (w 0x138c1d64953828a 0x255e3bb874692ab 0x25662b387758eea 0x63c2b3495b8c9e))) (q (q (w 0x23c40a2888892bb 0x258635d874292bf 0x1bb24b1c78d0ee1 0x25963a186ed8f1a) (w 0x74438787410d9d 0x258c37049678742 0x25a616d82d492c7 0x24f24b5c2170b8d)) (q (w 0x10c41d6496d8806 0x1a9436244318856 0x25be07a89488d8b 0xd1c3fb4971831e) (w 0xe0c1a387ea92e7 0x17bc2fa891e92eb 0x25e60a2817492ef 0x25b4212497b831e)))) (q (q (q (w 0x63c0c587a492fb 0x1e841dc87a892ff 0x23641dc88f09303 0x1b763be86dc9307) (w 0x26160e882790d8e 0x19124c3c2e50581 0xd3433b46458566 0x102430449898c56)) (q (w 0xf441ec84b49317 0xf0c21483ac931b 0x39c0bb498f87a2 0xa9c14549918312) (w 0x265637686fa9327 0xd241c189978656 0x16d43044999831e 0x25b6244896c9337))) (q (q (w 0xe8439f876f0e15 0x1cfe0fc85a08e17 0x5da4cec4e50cc1 0x7924cfc3851282) (w 0x1e143a249a18616 0x206400849a38f06 0x269e3a58748934b 0x1d8438e49a98e02)) (q (w 0x1a8635086e48e3b 0x1bf2372c9610ac9 0x423b0c7830f0a 0x1cd24d5c14b029e) (w 0x26b63a187358f1a 0x1bba4d7c6a30de5 0x26c635e86ef8f0a 0x22024d7c9af0e75))))) (q (q (q (q (w 0x424d5c8091356 0x5240a6881d903a 0x1e020a8c9ab02a2 0x20e400849ab8e6a) (w 0x203640680109073 0x424d9c8210021 0x1d7436648099012 0x31e06381d10d56)) (q (w 0x15144dac42d0759 0x26e62b789b78a92 0xeb24dac5351369 0x13bc27489bb884e) (w 0xeb24dcc9b9137b 0x26824dfc5490a8a 0x13644aa49a18622 0x27060fc825692ab))) (q (q (w 0x55e0ac800b02ad 0x5661d688230021 0xb12370c78d0dc1 0x253c327482392c6) (w 0x271637086fa9387 0x1a8c37349c7858a 0x272e36182c51393 0x1afc4e6c7770e55)) (q (w 0x1c9a4e8c4a5139f 0x274e3b887278f1a 0xb1a4eac6a10d7d 0x424ebc6c31392) (w 0xdbc1c84805900a 0x218c17288e893b3 0x7e416c49db9132 0x14fe29f83ac93bb)))) (q (q (q (w 0x219c43184c110e9 0x2786393874293bf 0x1b0a3c1c7850f05 0x139432f46c38d46) (w 0x2274172890693c7 0x1dfc36449e590ce 0x1592375c1d10dd6 0x1b7a351c6a30e92)) (q (w 0x1a66366827b0d32 0x1b3646f881903c9 0x1b4240cc7070741 0x197a34fc1d10d3e) (w 0x26a41c246d18c5e 0x27a623884b293cf 0x27ae0e481cd05b1 0x26fa4f6c6ef0dc5))) (q (q (w 0x1e1439b49ef887e 0x196a4f9c72913e3 0x16d4470462f8c5e 0x16e42d349f591ca) (w 0x27640f249f783e2 0x208641088fd1212 0xc044fcc1b30725 0x27f64e8817693f7)) (q (w 0x210c4ffc5f710a1 0x280e0fc85a69403 0x1ff2502c1f904bd 0x1fca503c349068e) (w 0x223a504c889068e 0x22a2505c7f9068e 0x19b4335889b08aa 0x1fd41ac892c941b)))))) (q (q (q (q (q (w 0x28464a58176941f 0x42509c8010021 0x17e447049eb93d6 0x20540084a159186) (w 0xaae15580e0902b 0x285e3f6813711d9 0x22c50cc22904b5 0x287623384b29437)) (q (w 0xf6c2e24a1f89b2 0x17c44934a218c12 0x7b412e4a238bea 0x222409a87f2944b) (w 0x161c2c5865c944f 0xf64201844c9453 0x17bc4284a2b884a 0x130442b4a2d90a6))) (q (q (w 0x14944764a2f908a 0x1132518c7ed1212 0xc72519c3a50752 0xc7a18ec32103b6) (w 0x1d9a190c1d903be 0x28d637887678eee 0x109451bc40307f1 0x1d8e3c687629473)) (q (w 0x86430484090bd9 0x77c18d478d83ba 0x8541004a3b83b2 0x19e43b083828403) (w 0x28f63c286e28ec3 0xabc1bd4a3f8eca 0x290e2c485ec9483 0xcb2522c7830ee5)))) (q (q (q (w 0x29261c18a47932a 0x1b1c525c77d0d1d 0x193a526c1d10006 0x1e143b24a4f899e) (w 0x29463b187708ecb 0x22921f0c3e10075 0xa529c92b05ca 0xf12347c6910d1e)) (q (w 0x1894309469187a2 0xcac4f682c694ab 0xb144b1865094af 0x1a46348842494b3) (w 0x296e0e481cb04bd 0x297617182e50fa9 0xe3252fc995065d 0x7640ed8a6186f6))) (q (q (w 0x20ec172883e94c7 0x299e21783ac94cb 0x19e2352c6a50de9 0xba452746f58c4a) (w 0x73c2c28578949f 0x29a637687808af3 0xb02535c7750ca1 0x14ec29f4a6d93da)) (q (w 0x14fe24986408a77 0x2002537c24504b5 0xcb252dc01114b6 0x123423c4a7184ea) (w 0x29d617f838c94e7 0x1c1c38fc77d0e3d 0x29e631288d694ef 0x19424dac5331369))))) (q (q (q (q (w 0x79c1624a7b8b56 0x29fe13682d494fb 0xeb2540c2e91155 0x12dc25983b309aa) (w 0x12cc1e983c29507 0xecc25a4a85896e 0xee42124a8789b6 0x2a2e29a83ac9513)) (q (w 0x1932546c3510fc5 0x12441d648239046 0x101c547c98d0966 0x25b64b684b49523) (w 0xeb2549c4930759 0x12da54ac4d509b6 0x13b41d64a978776 0x28f651e873689db))) (q (q (w 0x190a54cc48b0759 0x2a6e32d86610566 0x193a545c5331515 0x8642e14a9d8992) (w 0x26ea54fc65b0cbe 0x1edc00849bb885a 0xe4c15783908f6f 0xc52587069543)) (q (w 0xaa41c747078742 0x2932145c9930516 0x59a525c26f04e6 0x42034c06906da) (w 0x10fc1d641d383a6 0x196c2c58a9a9547 0x2a9e203856e954b 0x1fa2554c3d90add)))) (q (q (q (w 0x15da555c8d90276 0xf4c1e045778b0a 0x279e4f38562955b 0x155e2ab83a90ab1) (w 0x197a2acc46f0965 0x742557c65b0432 0x25842b146998d32 0x5ca559c1731563)) (q (w 0x9fc16a4ab581d2 0x2ae63c286bc956f 0x62c19689b102e9 0xbd408a4abb8692) (w 0x28f416140318062 0xbd622a82750a06 0xfb61f383ed0e0d 0x1c1e1ed83d10b4d))) (q (q (w 0x2ad451ec9b1065d 0x13742594abd826a 0xb0c4ea8176957f 0x2b0e1ac83829583) (w 0x112a4e1c9c30705 0xea41d2856f0356 0x103620685ec958b 0x12942f6c9e10acd)) (q (w 0x2b260d2838e958f 0x252439bcab90e6d 0xeb255cc1450a0a 0x13b2565c4ef09d2) (w 0x10e455144ed89ce 0x4411381e4959b 0xeb2567c1fb03e2 0x2b461ec86090bce))))))) (q (q (q (q (q (q (w 0x5d4569c9610acd 0x5ca56bc07b15ab 0x130c4e84ad9826a 0x1ed256dcab501d2) (w 0x12da56ec78f02fe 0x26b42b14adf8772 0x1be438d4ae18a06 0x2b8e00183f10d3a)) (q (w 0xb0a4e4c9c90e59 0x2b9e0b98ae593aa 0x1cae39589570ac5 0x255e25189cf02ed) (w 0x5ca574cad302e5 0x16e42d049d193a2 0x1c441d04aeb83ea 0x2bb61b88ac88e23))) (q (q (w 0x5da577c0ff0f71 0x181c32d4af180ea 0x3ac0cf8ac695e7 0x1cb63a5872c95eb) (w 0x2b0a4d0c9a10725 0x1ba257bc74d0e06 0xb425946e98e0a 0xc2432f4af98962)) (q (w 0x2bf6012842495f7 0xcb257fc349107d 0x8641c94b0186a2 0x2c160d9838e9607) (w 0x1d243a587890cf5 0x1e2637482c68e93 0x2c1e57c83c30961 0x2c262b2896102e9)))) (q (q (q (w 0x1592585c3070cc1 0x3d40b94b0d935a 0x63c1c8883e961f 0x26843dc4b1182f6) (w 0x5ec0c78189107e 0x128a400c84d1002 0x2dc16a49a1939a 0x168410a86609627)) (q (w 0x7d42d04b158b7a 0x168401783c0962f 0xef42d44b198b3e 0x167c4b585a89637) (w 0x2c762da865a92d7 0x19842e1c2170b85 0x2c863118678963f 0x157a591c1450a09))) (q (q (w 0x2c9e2528b2593c2 0xe82387c70f0741 0x13ac32f4a7794ee 0x1cee3a5873a9653) (w 0x1272595c0f50585 0x25941964b2d81b2 0xd240c781450ac6 0x2bde57b856292cb)) (q (w 0x20fc53282f315dd 0x253e4a7838295df 0x12c2597c3410719 0x1ec0ba4b318772) (w 0x2cd6181865e9667 0x15da155c0af0555 0x7341484577839e 0x7fe0e481fe8523))))) (q (q (q (q (w 0x18f2102c1c90409 0x162c320463d8b16 0x190e2c586428c83 0xa3a2bdc1cf0af5) (w 0x72c115428f839a 0x8be0e5822e8457 0x80a116c1cb0459 0x73414942038392)) (q (w 0x18fe2c5863e8527 0x1912146c1cd0519 0x16242f546458b16 0x171e2c385c68bd7) (w 0x17122f4c5890bd1 0x7344c945c58b0e 0x8060e482009327 0x88a29fc58b0a7d))) (q (q (w 0x15fc2d942238386 0xfc61cb83f08b67 0x9ea316c5830c59 0x71413c427b838a) (w 0x9de0e2827684f3 0x11822f0c5810bc1 0xe6422e44618732 0x117e1cc845e88bb)) (q (w 0xec20f5c1c103d5 0x71c2ba43b1872a 0x287e07c8a1e8aeb 0x2612145c1cd0515) (w 0x151c5624985838a 0x2b3e0e58ace958b 0xfb2571c39715c5 0x130c57a43ed872e)))) (q (q (q (w 0x1a6e34d800295eb 0xa34ec69d0005 0x1a5400146938d26 0xe34b80028d2b) (w 0x74234bc6c703a1 0x1b2c0e846c78d92 0x74636781d08d93 0xe82365c7090741)) (q (w 0x1c641e743a18e1a 0x17ee3af85fa879f 0x1aba35ac7850d69 0x1ddc1e746af8eee) (w 0x1ac63a586b0879f 0x1aca35bc74b0d6d 0x1c1435c46b38e0a 0x1b3e3be874e8d73))) (q (q (w 0x1b4a382c77d0e25 0x1dfc34946d38efa 0x1b1e3bf86c68d27 0x1a52365c77f0d95) (w 0x1dbc36446958ede 0xe3ae80028d93 0x1c8a1d0c75d0741 0x1d0439947098e82)) (q (w 0x1a6e3a0869a8e1b 0x1b62387c7410e1d 0x1be434e46d98df2 0x7260e480108d3b) (w 0x420ebc1d70021 0x72c00841cf839e 0x7360e680108397 0x420eac1d50021)))))) (q (q (q (q (q (w 0x209c00846f99022 0x1c6641980108e27 0x42391c82f0021 0x20dc00847338fb6) (w 0x1d2e41580108e83 0x792008c7930021 0x340f240098012 0x3e00781e4801b)) (q (w 0x7962be839b0ae9 0x2af22bac5850af5 0x63456b457b82fa 0x1d760c48ada8e9f) (w 0x2c023afc6ef0659 0xb2c4c9476f8276 0x1df62fa884e8eef 0x240e6477f90a2))) (q (q (w 0xd1c1c14785801a 0x16b42d789668f27 0x14142e8867c8b5b 0x1bbc4f88783065e) (w 0x193c4e984a28cfb 0x1d7e3af86bc8fb7 0x1f74408c137161d 0x19ec4d58504904f)) (q (w 0x20ae1a885250276 0xe42417c6311639 0x10cc516483386da 0x2dc23b48379402) (w 0x3c0048a1292cf 0x9b44b44993801a 0x1afc26489a09403 0x2af616d8b2e9343)))) (q (q (q (w 0x20ba56bcab50f71 0x3ac3ed4adb89ce 0xc3418989928fb7 0x1cdc2814b01909a) (w 0x183c2e78674965f 0x19e22e7c7830a02 0x9d45734b378c1a 0x268607489a09673)) (q (w 0x72259dc0eb0945 0xba43ed4b3d804e 0x3a40c289568fb7 0x1c3c3ac4b3f8992) (w 0x1d542d94b418bc2 0xec0974b438d8e 0x2d1e0c28ab4968b 0xe425a4c7830ced))) (q (q (w 0x16d458c4b4b86be 0x2d3e22784b2969b 0x19e416d86230cbd 0x2d4e181866096a3) (w 0x2d5609b85250a05 0x264a5abc7670e71 0x29dc22f4993909a 0x16ac0f385a096b3)) (q (w 0x16ce10985b296b7 0x15462a785510759 0x20fc179819f0705 0x1a343dc834106e2) (w 0xe425aec49309b2 0x2dc23d4b5f86e2 0x167a5b0c4b50962 0x2d961db8b638b6e))))) (q (q (q (q (w 0x20fa5b3c0ff03fd 0xf6c3044b6986e2 0x2b2407487b896d7 0x211a5b7c83f16db) (w 0x10141fb4b718cca 0x1016332885887ef 0x16ce32585b30c9d 0xaf45b68aff04ed)) (q (w 0x2bfe14c834105b6 0x16ca5b9c1a90721 0x2db23aac6cb0eaa 0x2ac22e4b6d86e2) (w 0x325bac6110c1e 0x6a41c94b7786d2 0x2dee4d1856296f3 0x26a42b14b7d8cf2))) (q (q (w 0x29dc5ba4b7f8706 0x2dd636a81ea94ef 0x2e062d483d50b41 0xa3a5c1c3bf0969) (w 0x1b940b94b858552 0x3f407c8a12970f 0x2e2e2cf884e9713 0x2e3656684d50add)) (q (w 0x2e3e1d283d116c1 0x2e461d283b716c1 0x2e4e35e89f116a9 0x15062a0853d0759) (w 0x19e416d86230cb9 0x1d1438187830706 0x88a5cac5650e9a 0x2e5236bc6c90dae)))) (q (q (q (w 0x1d242b24b958b6a 0x2e5e29783510e93 0x16842cf802f03fd 0xb5c15382909733) (w 0x135c1d64b9b85b2 0x16ec2cf4b9d89c2 0x167c1e98b18973f 0x13cc27583ac87a7)) (q (w 0xb5415686429743 0x1ee441d83090cba 0x2e8e07180e901ea 0x2a6a5d2c3150725) (w 0x2e9e2da8b1d092e 0x24f624884071279 0x2ea61d285bf1535 0xe0a5d5c3150cc1))) (q (q (w 0x2ebe41f8bad8692 0x2b1a5d8c3490709 0x2a6a5d9c18901d2 0x197a5dac3a507b6) (w 0xad43214bb785fa 0xdcc1ba89929773 0x279e1a489e69777 0x2eda5decbbb0d19)) (q (w 0x2c545cc4bb78c66 0x2f061a48b94977f 0xe325e1c0e702e5 0x16d44274bc586be) (w 0x2f1e42885f5145a 0xe3a5e4c3b90b3d 0x20fc18a865d1772 0x6243dc84eb031e)))))))) (q (q (q (q (q (q (q (w 0x2c942504bcb82f6 0x13ac56b4b2588aa 0x107428883ad0266 0x1284227893d0852) (w 0x1d343a186c50e4e 0xf6425c884d0ac6 0x2f2c4ff8843075e 0x12e41d78b25108e)) (q (w 0x210c5e4884510aa 0x213c2ba859f13fe 0x2f1c51688510bea 0x10a45164ad79092) (w 0x27fc421884d173a 0x15d42fa8b8a964b 0x1c9c25083af10a2 0x11545e3855f0e86))) (q (q (w 0x21544248b25108a 0x1d40ba4b258972 0x2b5c5928b709717 0x1c5c1cf83b095af) (w 0x134052869d15c6 0x128428085030042 0xd04590404d8946 0xe7e0278330814b)) (q (w 0x113c38bc1450a05 0x9ac36386da9643 0xe9431a8a9e84d7 0x17d45e4884e8d8f) (w 0x1b6e4288575178e 0x284a54fc48d0759 0x2522043c0870106 0x1b6c4214a1381c6)))) (q (q (q (w 0x2e9441f46db93fe 0x5ec0ce81a10f72 0x67c39584a0964b 0xc0c3dc883f0986) (w 0x167c5df83af0612 0x2f1c2fa8661109e 0x211422a88510aea 0x2b5c42a88490db6)) (q (w 0x2cee2618b3a96e3 0x2f2e3308309177d 0x19b441f8bc11079 0x2efc3ca8303164a) (w 0x28b45e384370cc2 0x210c2ba866510b2 0x211c56b884913fe 0x209a56bc77f16e2))) (q (q (w 0x841d848279592 0x19d2010c4a30942 0x17fe312864b0bfe 0x17fa026c4550099) (w 0x1d143a38783129a 0x2e243dc45ff8abe 0x2c9625c84cf096a 0x180e3288603070d)) (q (w 0x194253fca7f0c21 0x6e41c9496992d2 0x24f44aa8b5d15de 0x21244268b3115be) (w 0x199c41e8b2105b6 0x189442c89ff1086 0x1cd44a6864b0ca2 0x1d343a187470e06))))) (q (q (q (q (w 0x215442b88490abe 0x10dc30388470b56 0xee44b58429075a 0x15d45e483db15ae) (w 0x2bbe42689ff1086 0x12d43dc800516cd 0x2c8625c84cf164a 0x1012592c10115bd)) (q (w 0x1d1c4a6864b0c4a 0x85c5908aef0abe 0xee45e485a90b56 0x215456b88571092) (w 0x10164ff88430aea 0x9c136896903fd 0x109430a82170b56 0xf942e985a90b3e))) (q (q (w 0x128c28083af01c6 0x1cd43b1894d0942 0x157c3a187470e4e 0x210c428884708aa) (w 0x2bfc593496993fe 0x1f741d786dd08b2 0x167c34b860f0c22 0x177c2e48351069a)) (q (w 0x19e432785ab0426 0x2164312864b0cea 0x212c3368665107a 0x1d8c3c1894d0ffe) (w 0x157c3a187450e8e 0x10144228a2f12d2 0x15d456b88571092 0x158a109c85510a2)))) (q (q (q (w 0x84c3bf44058eea 0x98c133869e8427 0x116607a817684c7 0x7fa2efc2971309) (w 0x4042594775804e 0x46c1c8496988e6 0x19e427b82d50682 0x197431186310c32)) (q (w 0x1e0c5e0883f0606 0x16d442485630e8a 0x21342148b9c8c33 0x169a56bc9ff1086) (w 0x19741d782db14fa 0x13dc0758631094a 0x209a27bc8450f72 0x13dc18a865d014a))) (q (q (w 0x1b1437487270f06 0x1d0c3a2883f1076 0x158c5e086190e9a 0x20f42da88451092) (w 0x29633488470cd6 0x1ee40ce84370f29 0x262c1d644f79092 0xf6405284f709d6)) (q (w 0x2b5c4ff8843109a 0x28b42da821310b2 0x13de2148a66814b 0x1df2052c0a50efd) (w 0x21442148a67105e 0x210c42680a50c33 0x296516821313fe 0x213405284b90c31)))))) (q (q (q (q (q (w 0x215c4ff88430426 0x2961098663145a 0x211c3bf8a1315bd 0x210c3358669107a) (w 0x1194362818913fe 0x25541d6874d0f72 0x2134214842f0abe 0x210c51682131092)) (q (w 0x20fa30cc4b913fe 0x4a43ee81a512ca 0x7f4136803b0ede 0x194416d82d705aa) (w 0x2eba413c5ab0b72 0x187c16a82db0602 0x19ac41e88270b3e 0x20ea413c669108e))) (q (q (w 0x284c413896592de 0x19ac41e83d910b2 0x210c21b8669108e 0x1a94362870313fe) (w 0x157c3a3894d0e9a 0x262413c48278972 0x175c2e586df0662 0x3cc03b85050006)) (q (w 0xaec13cc979028a 0x1b1442c87ff1082 0x1d0c39a874d0d4a 0x12e42af87450f06) (w 0x2c9c25080a712ca 0x20f43058827075e 0x214433488470cd6 0x27fc42184370f2a)))) (q (q (q (w 0x1d0c393874d0d8a 0x1e540c684b90abe 0x13d427c8495086e 0x84c424877f07b2) (w 0x21144ff8843145a 0x13e605286470c32 0x13da30cc3df09e9 0x1dfc4268b3108ca)) (q (w 0xe42413c9ff1086 0x29c5704965849a 0x25bc0a2894904f2 0x29f61f284249427) (w 0x182c3ff88411425 0x210c21b8795108a 0x1d3435286c513fe 0x216442887430e6a))) (q (q (w 0x28bc2af87450f06 0x211c335883d0c8e 0x16e430447ff8cd2 0xda452189931427) (w 0x20fc3ee839106da 0x1ffc0bd81a1032e 0x210c21b87950852 0x21442fa884f13fe)) (q (w 0x84c42484f9104e 0x84c33180a5145a 0x1c9c39a804c814b 0x9da026c5630e86) (w 0x1b1457842138dbe 0x13e62da8bc884ef 0x12dc36fc4230a21 0x1ffe4ac864a8f2b))))) (q (q (q (q (w 0x17d44278bc90b56 0x214436d88570c4a 0x215442488590aea 0x2c82413c9ff1086) (w 0xee45e485a90b72 0x209c36d88570efa 0x21444ff8843108a 0x1b6e4248575145a)) (q (w 0x2e8c3dc84eb1795 0x167c1d78ac701d2 0x21442fa8bc7109e 0x269c2b348278aea) (w 0x192c1e58ac695af 0x210442589590eaa 0xd245b747558bfa 0x18442e486770682))) (q (q (w 0x193c16d82d504da 0x1d1c3b18783129a 0x38c31287430e8a 0x1d5407a883b0ace) (w 0x209c42b86250bea 0x14bc3ee852b0a4e 0x28b4428866d107a 0x21240528519108e)) (q (w 0x1d5642a86db10b2 0x17d45e38bcb109d 0x12e451784c30f72 0x15d436d849f0eaa) (w 0x109236dc84910a2 0x7f458d4755877a 0x209e1de85a683fb 0x146442386690db5)))) (q (q (q (w 0x1b6e052884910b2 0x2cc241ec48908f5 0x213e1dc84b5016e 0x1a3424684931661) (w 0x2eec2148607075a 0x16a42cf8b65042e 0x144c4268a2d0aea 0x211c28d87dd0db6)) (q (w 0x210c1dc8849014a 0x2b7a421c84513fe 0x1dfa426c0bb0166 0xf7c4b548439086) (w 0x1c140104aef8b3e 0x1cb43b440219032 0x17b62f684a095ff 0x2c862da859f075e))) (q (q (w 0x167c0fa86071779 0x188c5b68a650b52 0xf2c328864b05b6 0x128c2508021075e) (w 0x1d0c3a38727129a 0x1634420884b0ace 0x27fc5168b2110ae 0x145428b86db0a26)) (q (w 0x2124052851b0fba 0x211c42a884308aa 0x86428877d0aea 0x1df62de83170cc1) (w 0x15d45e585b51459 0x28bc26187b90efe 0x210c24f80210972 0x8636d86651092))))))) (q (q (q (q (q (q (w 0xeb23bfc3b5173d 0x198c01047b98812 0xdb440040218db6 0x5ec0c7883f0722) (w 0x294010852f0fba 0x128a36dc8591092 0x2da4588480188aa 0x211c28d87dd031e)) (q (w 0x212401086db014a 0x29622a84a08043 0x20dc36d86650041 0x1b6e31289c28043) (w 0x1f76074845512ad 0x20de28089f3094d 0x2b02421c6370cbd 0x1ba4162484781ce))) (q (q (w 0x214607582f49097 0x2a6a42bc42709d9 0xc4c33048598cd2 0xe3c24b8bb89387) (w 0x124c32149f38cbe 0x2df2517c65d13ff 0x4ec2814a658a5e 0x2c4619a82d29537)) (q (w 0x2c8601580b70391 0x21825aec3bb0969 0x2da64378b678bee 0x31a4f3c51913cd) (w 0x44424282a10146 0x57c281820d047a 0x1cd41c1838502c2 0x1d343a187030d72)))) (q (q (q (w 0x14bc57b40a3868e 0x4463908460818f 0x21da150c2f310e9 0x10ac1fc448586b2) (w 0xd4433d4721884a 0x2db610e825a95ef 0xeec25a848912f9 0xbcc5bf4b6f952e)) (q (w 0x50434e4b71899e 0xd4c1c14b7d827a 0xa8c33c4b7f85da 0xeb2151c3530706) (w 0x20121a9c54b0a8e 0x2e26435800f001a 0x183a242c4850fbd 0x17d44374b9f8c4a))) (q (q (w 0x2ebe28d8ae09747 0x9725c4c0091711 0x5143a74085810a 0x2eee1a486f48e9f) (w 0x109412d806307f1 0x199c42d897900ea 0x1b1427d84291076 0x1e5c0c685670e9a)) (q (w 0x10cc43384b9086e 0x17dc43085ef10e2 0x18943254bbd90de 0x16ac2da8875177f) (w 0x21c443985750b3e 0x21bc2fa886d0bde 0x2c8c03a8a7c9797 0x2f2c335885b12f2))))) (q (q (q (q (w 0x2f3643785f710c2 0x2f325e7c5d70661 0x25345de88770a32 0x1b143a187350e8e) (w 0x1e5c0c685670e9a 0x21c42198867086e 0x21bc2fb88610bde 0x199443b4bbd8972)) (q (w 0x1d1c4a686691796 0x10dc3cb818d0ace 0x219421988670972 0x21c42fb8861177a) (w 0x10925dec86f0bde 0x17c12d4bcb8116 0x10a41d684890a22 0x21ac045893d07b2))) (q (q (w 0x21c42f7886e979b 0x21d25e6cbcd17a3 0x63413c87bb09d6 0x1e0c25080a71766) (w 0x1b1435287270e6a 0x2c9c3a687430e8a 0x19bc28c860b0abe 0x12e4401885f10ee)) (q (w 0x21bc4328bbd075e 0x6342b3427990b6 0x29439387430943 0x9e4593c66310e6) (w 0xee4431825b0452 0x22c5de83af0972 0x1e5c219886710ca 0xf6421483ad086e)))) (q (q (q (w 0x2e8c4364bd390d6 0x2f345e88bd317ab 0x2f4e031825a979b 0x20ee41d808b179a) (w 0x25722afc5190abd 0x173433b4bcd93c2 0x17bc219887097af 0x10745de4bd990de)) (q (w 0x2f762da898a97b7 0x21ac27ac3ad09ea 0xee42f7887107b2 0x21bc2fa886d17b2) (w 0x1e0c37a4bdf977a 0x158c5d0874510ea 0x60c29783510f76 0x4cc0a587df0eba))) (q (q (w 0x2f7c1d484890a22 0x19b4439887710b6 0x21ac5ed86690cca 0xee443183af0972) (w 0x17d443683bd100a 0x219c41d8bbd10de 0x1d76435893d17b2 0x9e241dc22f04ad)) (q (w 0x1c9c05288730cd6 0x12e443b855f0e86 0x21b41dc8863075e 0x2ef43ae88650bea) (w 0x10dc3cb843310ce 0x17bc4388429075a 0x2c9c43583d910de 0x10cc21b88670f2e)))))) (q (q (q (q (q (w 0x17bc43883af0972 0x17d443683b910c6 0x1d744328bbd10de 0x157e07489fc84f3) (w 0x168213cc27916d1 0x12244b3475d83e2 0x26b64d6850092cf 0xe4a4fec86b1711)) (q (w 0xc2c1c74b278622 0x5aa5dec3691713 0x22412e4bdb8292 0xdb41b489fc97bf) (w 0x2f6e0688bda97c3 0x2b60b680ad02e1 0x95a5f1c2170405 0x92c0394be583e2))) (q (q (w 0x27f2125c16902d6 0x5d25f3c30b0622 0x1642884be9826e 0x2fae1fa8425127a) (w 0xb6c3078a3f0589 0x2fb632d86610c46 0x2fbe2588b210969 0x29625f8c5750b51)) (q (w 0x167c2d485ab03ce 0x2d401281cc97e7 0x2fde0ec8a2097eb 0xe1a52fca5f0709) (w 0x20f425a49c7938e 0x2fee05a81cc97f3 0x14425fec1f905ad 0x72412f4bff880e)))) (q (q (q (w 0xb8c4e34c018396 0x16a410b81fe938f 0x16bc52641ff8b3e 0xd1c0ca83848b5f) (w 0x2a5c24484b49807 0x29b41964c058776 0x301e1dc85a894db 0x7fa604c5430fd1)) (q (w 0x2fe425b41ff8772 0x302e13a861297f3 0x1132606ca291235 0x9d41604c0f880e) (w 0x161c5e4890c9823 0x25b456f4c138b0a 0x25f24b6c3b91512 0x2ee2254c4890952))) (q (q (w 0xa42d4468b8d16 0x18943264bb9804e 0x113260bc94d182b 0x291433b4c198e0e) (w 0x306e2da85a0948b 0x57a60ec5471375 0x128a061c1390186 0xd643f6413981ea)) (q (w 0x22740c6879a983f 0x21f409a87e69843 0x223409a87f69847 0x309e2978562984b) (w 0x1c62614c0f51581 0x30ae48b800d0012 0x30b612b8245045d 0x3400481cb04ad))))) (q (q (q (q (w 0x30be00680090392 0x221c00680091011 0x95c02c8b3c9863 0x3c6184b3d84b6) (w 0xcfc335828e9863 0x30d611481ca9867 0x1932617c00f185d 0x10245214a45948a)) (q (w 0x193a61cc609186f 0xb2418d4c3b880a 0xf0261ec215054e 0x1a8c3bc43c19702) (w 0x310610a8256987f 0x2fda621c3af0b51 0x146c3fe4c458bca 0x7dc12f4c478a32))) (q (q (w 0x20ae1f5882a9893 0x312e47c84cf0f8d 0x1f82626c421096d 0x5c2627c8830a36) (w 0x30ea628c54b0816 0x7dc16c4c538c4a 0x315e28c8ae098ab 0x316642786591791)) (q (w 0x23ea62dc4670759 0x311e62387eb0a5e 0x2fe253cca7911a5 0x2a9c2ad4bf98cd6) (w 0x2d46194c5d8ade 0x1cac4004c5f867e 0x31861ae838e8e57 0x1ca631c3371881)))) (q (q (q (w 0xe942ad440f881e 0x311c5184c658746 0x319e18983929463 0x31a62598af90209) (w 0x2ee4635c1fb04b9 0x19ac2ba85a098db 0x10ec22083ac98df 0x94015825c98e3)) (q (w 0x170a63acbfb18e7 0x170e32e865f07be 0x190c24983a5163d 0xea42244b1f8b86) (w 0x97402d822e98ef 0x31e610a81d91882 0x1a3263dc3630719 0x31f64df8af395e6))) (q (q (w 0x18dc34682af0cb9 0x32061f5850498ff 0x2fea641c4430759 0xb4c16b808b011a) (w 0x1c1e14c8584ba 0x171a643c47b16c2 0x196410c8c8987be 0x32362de85a09917)) (q (w 0x2f123edc4c90fb5 0xdd43464c8f8606 0xc0c1694c918aa2 0x325622a88369927) (w 0x325e002802f17dd 0x1f2264cc3db0b8d 0x241a64dc4c10992 0x326e64d87d50986))))))))) (q (q (q (q (q (q (q (q (w 0x23a446d84cf0f89 0x130c3e74c9d9936 0x130c4824c9f9202 0xdbc1c64ca18fa6) (w 0x329602d82569947 0xb5c16980b50521 0x15142f5868c994f 0x7e45104ca98752)) (q (w 0x764122824d04ae 0x32b61ee803a9957 0x1ca652cca504b9 0x2c446534caf8822) (w 0x200457f86149623 0x85c12e4aff88aa 0xe8c1fc893e9963 0x32d62e08c389967))) (q (q (w 0x2c1265bc17d1785 0xf543304cb9862a 0x1b6438d43d58962 0xc541b0838e9977) (w 0x32fe26a89ba997b 0x1a2a4b3c4ab12cd 0x1624206468b892e 0x21e0448086881b)) (q (w 0x30825f3c30117cd 0x6945de497f92fe 0x30860d78b26977b 0x2f6a65ec1a51979) (w 0x3c3c24bdb86ca 0x31160f08c448f0b 0x2e3a62ac10318a9 0xe9c5d44b8f87b2)))) (q (q (q (w 0xf5627083d49753 0x1b1a5acc39916b1 0x130c5d946c78756 0x170e51485c29767) (w 0x32d2648c1e11921 0x7845684cb583b2 0x16b62bf85ac95a3 0x42608480070215)) (q (w 0x2162085c66d17f1 0x7845fb48598cca 0x2dc60cf8b7097ef 0x17aa051c13b0145) (w 0x1a9c03f4bf98492 0x221c618407f8d2a 0x1a9e0fb8b9a8d2b 0x2f8a443c3210719))) (q (q (w 0x264a618c02f0b36 0xdac1c64cc1985e 0x33166178cc385f2 0x18c663c249045d) (w 0x95c6528cc69993 0x332e17c838c998f 0xbe46174ccd985e 0xe8c5214ccf85fe)) (q (w 0x33460f3825c8747 0x334e17f82f91325 0x33562c385890c11 0x335e311844f0c41) (w 0x12d266cc4210b51 0x187c5dc43c38786 0x7e40f68a2099b7 0x337e01282d699bb))))) (q (q (q (q (w 0xf121d1c3a30b89 0x17c59e45c59966 0x16845c085c69967 0x16ac1d78a0299c3) (w 0x2fd65fa82d299c7 0x1bd2672c27f05a5 0x3c3a04ce786a2 0x33a648d8009001a)) (q (w 0x33821e0c3c10b51 0x18944754ceb8aea 0x10840484ced91ce 0x1016202865099df) (w 0x412678c48d0965 0x7b41694cf38166 0x2d544d5867899eb 0x10dc21981b89357))) (q (q (w 0xd7c1ae8c2e99ef 0x33ee07f82d499f3 0x333a67ec54b1529 0x3c0e74cff8b0a) (w 0x16162c28009001a 0x1e12680c1f919c1 0x3c0e44d0384fa 0x190a683c00d1a0b)) (q (w 0x18944974d09891a 0x149447c4d0b9266 0x189443a4d0d8ff6 0x3446189838c9a1f) (w 0xcfa3aac08d0ea9 0xcfa689c36504fa 0x345e1b08d158292 0xac0f98d0305a9)))) (q (q (q (w 0x346619d82d883e7 0x337a68dc4c91001 0x2cc16a4cdf804e 0x30e268ec285067e) (w 0x40416a43a38746 0x34860fc82d29a3f 0xb5416b81f51a05 0x158c4d186f49a47)) (q (w 0x17045178b529347 0x34960a98b3c96a7 0x1974693c9ff0cc1 0x34ae18889f89a53) (w 0xba426480eb14b1 0x34b613a82c294b3 0x1f2c006800f0f6d 0x1d2a697c7cb0012))) (q (q (w 0x2444007800d0012 0x3c00481ca9a63 0x3400488149a67 0x1faa69ac8cb001e) (w 0x5d44bc8d37826a 0x34ee2da8b989a73 0xdbc3238c0d1981 0x1afa660c38d06d6)) (q (w 0x1a243044d3d8ece 0x197466085c1071a 0x34da344ccc10b82 0x95c5804cc1828a) (w 0x3c00481c90396 0xc342c485e5001a 0x15ba580c6890626 0x16fc32c8d37937e)))))) (q (q (q (q (q (w 0x1a241c486090b0e 0x16fc32c8c7c9a7f 0x34fc30485870caa 0x18d45664c7d8d12) (w 0x16242f184ed0cb6 0x31f663e860718fa 0x30ba69fc3eb1571 0xc344c98d4199aa)) (q (w 0x6e24c9c6890626 0x324412e8d43812e 0x32926a2c0070406 0x35260ea8d478406) (w 0x352457c885111c1 0x1fcc2aa813b0916 0x3244478886d0a26 0x1fb22aac9210f9a))) (q (q (w 0x1b9c09d872d1676 0x3ac22a8d2d05ea 0x79c10e825685eb 0x2cee2fa88e290a3) (w 0x1b9c26189a70ac1 0x3ac17a8d2d11da 0x130c57042f59676 0x218c43384550276)) (q (w 0xbd617a88650fbe 0x4ec2818b570c29 0x1f1422a82750ae6 0x1f1c3dd87cf0f6a) (w 0x17d449442f585ea 0xeb42458af905ea 0x7842aa8d491922 0xbd6203851316d6)))) (q (q (q (w 0x155607584c30e55 0x20222b0ca9915f1 0x21fc2b08203194a 0x1ef442d88810aaa) (w 0x351417a888f1106 0x144c203839102f6 0x199c34686650042 0x2dac32a85b50cb2)) (q (w 0xc5418182db0c12 0x78463e86890626 0x2c044c9836f0cc6 0x1f14423886285eb) (w 0x3d407387c48aab 0x26cc28d881c8ae7 0x3400780090e66 0x3c00489b28d13))) (q (q (w 0x14c0394993801a 0x2f0a54cc17102d6 0x2944314af9828a 0x21b42cf8bc9075e) (w 0x21942fb85f510c2 0x1d343748c1110de 0x2c062b387430e4e 0x21f44448bc910fd)) (q (w 0xb142fb85f501d6 0x216c2b3874d0dd2 0xb6c580888b0f7a 0x2f244734b0182f6) (w 0x17d407588d31242 0x24a43e982c50bee 0x1d343748b0110e6 0x5ec16d85750ace))))) (q (q (q (q (w 0x1f0c5e487cc9603 0x133c3e785f70bea 0x2f244a24b578aea 0x32742fb85f511aa) (w 0x2c0464e8b571256 0x231a580c1e70aea 0x80c5abcbc90bee 0x2f0e25c8c9d192e)) (q (w 0x14013822f04b5 0xebc05288da98fb 0x31f4101859f16ae 0x3044373872d1786) (w 0x240448288ed10ce 0x79c1858b011106 0x333c63c8cc7185e 0x162416d85750042))) (q (q (w 0x30444ea8cb69603 0x21f44698b57828a 0x17dc3e188610fce 0x35162fb88c49787) (w 0x4dc3f04bc39786 0x1fd45ab88f29a97 0x24a444587cf10de 0x15d42d081e71786)) (q (w 0x31f41014b5785b6 0x218a100c2150402 0x15ce2b987bb01d2 0x8045e1ccc70041) (w 0x334a100c43316ae 0x6cc0d68201199e 0x16242f283911602 0x199433382f50c12)))) (q (q (q (w 0x1a1430442018cc6 0x6140c487a49603 0x31f6006801096af 0x1c4a47ec8fd1325) (w 0x2434006800f0012 0x80658082009327 0x8061008b010719 0xb12580c00f1855)) (q (w 0x4d465b4c2b81ea 0x19162498644999f 0x334e17181870705 0x353607c80fd0395) (w 0x24046a7c5ef1205 0x59c03685529aa3 0x11546054d5382d6 0x355633288d89817))) (q (q (w 0x355e2c585870cb5 0x26ae1ac85251355 0x356643185731671 0x356e47185ef11c9) (w 0x1d642f04d5d8bca 0x357e293870e8eb3 0x358629585270e21 0x357a6b1c4cd0acd)) (q (w 0x182c6534d5f8a56 0x2c6e0fd8b1a9acb 0x7aa6b3c1491349 0x7e00f86970da6) (w 0x159250cc0811431 0x22c12d4d698a32 0x35b6046825c9ad7 0xe0c6b7c6a30e01))))))) (q (q (q (q (q (q (w 0x14ac3b18a769ae3 0x1bec26584cd0a32 0x29de1c186db0ec2 0x19726b9c1410d1d) (w 0x13c432f4d758b6a 0x32360f88c8c9aef 0x35e64cd82491871 0x35ee2c688e513ea)) (q (w 0x236a6bec6e91821 0x36060c78d7f8866 0x2b2c2b7854718e1 0x1e843f48d838876) (w 0x361e2fa88e09b0b 0x1854392862708b9 0x17540a28b7d0c22 0xcac19680ed01e2))) (q (q (w 0x1b8437687631a5a 0x9d41a483830df6 0x1c9428e845e8c4f 0x175c34e85050a0e) (w 0xcbc07680f1008e 0x1bb439a894912f2 0x2b4222fc1450d76 0x35d461c86610c62)) (q (w 0xe0c16d89db13ea 0x230c6c0845f0df6 0x17d42fb88e511c2 0x218c40b88b10bde) (w 0x182c44c83490ce2 0x361446d451d91c6 0x5ec0c7818b0302 0x147446c472591be)))) (q (q (q (w 0x1c943e2451d8cd2 0x189c4714725830e 0x218c47388171162 0x2e82313c8990e4a) (w 0x23944fa86611316 0x237c47185ef0bea 0xb8c3e289db05b6 0x226443f851d0c4e)) (q (w 0x79c163451d90c6 0x19ec2e885048c4f 0x15cc0d283908ba3 0x2b6e56d8acc9b03) (w 0x25226c2c36d0d99 0x1d45b64d819b02 0x36260ba832f16db 0xe4c1b683110d99))) (q (q (w 0x362e0d28bbd0722 0x95a6c6c07504b9 0x35a46bf4d8f83ce 0x205c458845f0e86) (w 0x17bc47285f71186 0x1d0c6b4445f91c6 0x36040d686bb11b6 0xd041a883910fd2)) (q (w 0x362222fc86308be 0x36126bfc6c50d4a 0x6b41c88aa118ce 0x19a422f88d89b03) (w 0x117e28e887f0c16 0x35fc6c8c74d0ac9 0x1fa409a852f1aff 0x79c12a4d939b16))))) (q (q (q (q (w 0x17bc471425580ea 0x8740f38a569b2b 0x361252bc25b04ba 0x32d40dc8d8586d2) (w 0xba41c6839311d2 0x1d40448ac105b6 0x364c3e2857314ae 0x218c13a867111b6)) (q (w 0x17bc47285f71186 0x230c472843311c6 0x239c47185f70bde 0x32740184a5790fe) (w 0x1a3c6bd869711d2 0x1e409e86b104b6 0x1e843738075008a 0x6a469685551ab2))) (q (q (w 0xe341c882db035a 0x238c2f785f511c2 0x1fa46c587c50ae6 0xd041a8834f069a) (w 0x205c46e88b114ae 0x218c47382750ce2 0xc628e845f10fe 0x6243f48d8b0f89)) (q (w 0x10cc472445f8306 0x15562fb85ef1186 0xc422f88db11c6 0xc3432f40318a3a) (w 0x17d44fa451d8c66 0x35ee078868e94af 0xcb46c9c6a30de5 0xd4409a852f1b2f)))) (q (q (q (w 0x366e28c8b869b33 0xa9c1c64d9d828a 0x36226d0c2a91b3f 0x23826c4c6bb0dda) (w 0x238c66385f503e2 0xc433188ea9b47 0x369e565856e9b4b 0x23826d4c02717c5)) (q (w 0x36ae0f88b3b9676 0x2a6c20080c516b1 0x27c40b0815f0186 0x5146aa40c38d6a) (w 0x57e240862c818b 0x34b42c8820b003d 0x23a44ed864d130e 0x239c13a881711ba))) (q (q (w 0x22641a1834510c6 0x23ac0628d88803f 0x238c2f78a568417 0x266c6c344018cba) (w 0x23942c8c67f11c6 0x276c200862d9b2a 0x1bec200c38305b6 0xc4475887f0416)) (q (w 0x35c15c420b9132 0x36ac60886cd05b6 0x1a346ae8cc703ce 0x18b400f4a5790fe) (w 0x1b844a68a570c46 0xc447586fb0dfe 0xd0443f886311ce 0x25e45b68330803f)))))) (q (q (q (q (q (w 0x236436186ef028a 0x295c33286e70dc6 0x230a316c87f04ea 0x18ec2fb83ad085e) (w 0x368c2f186cd11c6 0x23ac6ae8d5b11be 0x145c2b2463b8062 0x13340e889a70e1e)) (q (w 0x19344ad82650ef2 0xe1c46d87a108fe 0x10cc21b84f70b56 0x164430488e913b6) (w 0x17dc2f788c311ca 0x18ec33288e311b2 0x22c400f862d0c46 0x23ac40b88df11ba))) (q (q (w 0xd0443188e70062 0x22641058343068a 0x23aa00fcda510fe 0x1bb437d80310802) (w 0x218c4738275065a 0x22643f48347026a 0x7e6d2801f10fe 0x5bc34681a3195d)) (q (w 0x2bc0ef82ad02d6 0xa4c146800b0172 0xd041a387e90cc6 0x23ac43f801f0416) (w 0x239a00fc8990062 0x218c43f82751b4a 0x239c0628d588417 0x1b0c4a48d54818b)))) (q (q (q (w 0x36944738d2d0dce 0x7c3e2857305c6 0xc4475886310fe 0x5146cb401f9132) (w 0x150c2a688d911b6 0x4d452344018a26 0x3c4020868e8b23 0x4d456c817501da)) (q (w 0x1b0c0b0823d0d2e 0xb7419686f30d6e 0x22c41c2838305c2 0x2264431881711ba) (w 0x1fa42c881350a26 0x26bc59140418802 0x1a3c02380490662 0x5cc0ba80ed01e2))) (q (q (w 0x114c268423d828a 0x27c43a185030ac6 0x239c11e86bd0d76 0x1a5c0e8870d0da2) (w 0x276c17282e109e6 0x205c46e88b105b6 0x5141e3810f10c6 0x110c47244019132)) (q (w 0x1a5c13282670f42 0x205c46e88b1047a 0x35bc20083870dca 0x15442a688d911b6) (w 0xd1c1a187e90a86 0x218c46f8041068a 0x2e1a020c5131132 0x153446c88db028a))))) (q (q (q (q (w 0x333a11ec5130a86 0x1fa41a381350ebe 0x1043e28573047a 0x218c43f820b003e) (w 0x1c9444c803111d6 0x139c2b7401f9132 0x12540b84041959a 0x15bc2748c708417)) (q (w 0x1bec3768a70847b 0x114e49f8c0e8803 0xba41c781b30f89 0xc2c58244d185b6) (w 0x150e33188e689e7 0x198c06245919ab2 0xdc46c5838d05b6 0x117c01888eb10fe))) (q (q (w 0x1642316c01f11b6 0xdac1c682db0616 0x4d428d8d7e8c77 0xd0433288d910fe) (w 0x236c22f862d0fd2 0x1ade01888eb003e 0x1a343118c3f0c99 0x239410085e50b56)) (q (w 0x2364366851b0bde 0xb6c33288e318f2 0x4d431d86b7071a 0x21fc22f862d0fd2) (w 0x236c00f803111d6 0x3564473462d91d2 0x5f417485908c77 0x1fa469581350f8a)))) (q (q (q (w 0xdac1b783710d9a 0xc4475886310fe 0x1c3631688e9003e 0x1344018859111d5) (w 0x6cc0bd886311d2 0xe440d687e9026a 0x21fc316801f0e1a 0x333c60488d88c5b)) (q (w 0x158c3a686c51292 0x218c3e28573193a 0x2c8a386c8db0a26 0x1a9439a8275179e) (w 0x1d343a188e711c6 0x14ec46c85650cc6 0x144c46f85e516d6 0x1fa436681351ab6))) (q (q (w 0x1c346c5830b0622 0x21fc22f86b7071a 0x7c01888eb10c6 0x30a29dc8db0c5a) (w 0x5f435e8ab91ab2 0x218c46e8cb70ae6 0x1f1417487c50a26 0xdac1b786cd1a56)) (q (w 0x23a400f88630682 0x237c4df83c70fd2 0x21fc29b8aab11b2 0xc4475853b0a9a) (w 0x6cc2c840c38c5a 0x30c1c884d102f6 0x14ec2a685371556 0x23ac431887f0c5a)))))))) (q (q (q (q (q (q (q (w 0x30e474801f0062 0x198c16d83150189 0x21fc22f86b7071a 0xc447580c311b6) (w 0x29c42a140c5803e 0x23ac1a0886310fe 0x1b0c667445f8062 0x4d4431845f0de6)) (q (w 0x34ac3e28d810fd2 0xdac1b786cd018a 0x21fc01888eb0186 0xb6c31d445f803e) (w 0xe343318cb902f6 0x1fa409a845f0722 0x23ac06180c51b02 0x7e00f887f0062))) (q (q (w 0x257431184b91639 0x23944cd85db0cee 0x124c568403191c2 0x27d46ba8c390cc2) (w 0x35ca061c8e111ca 0x3b46bd40c5827a 0x134636781e488bf 0x13da00fc01f1089)) (q (w 0x57c30a45378c6a 0x1db40f2815f8c22 0x1a5c34f86cf0a77 0x14ee3a9853a8a87) (w 0x35c22c8c3151aed 0x63c33488d90a32 0x23ac46d887f0692 0x17242c781e48c5b)))) (q (q (q (w 0x357c33b864d0ea2 0x1bfc2668783129a 0x1d8436d8a770dfa 0xd24473818f0706) (w 0x22c446e887f11b6 0x23a4475862d19da 0x18ee0fc825c8c5b 0xb4c07d8ca517f5)) (q (w 0x7c59d81f917fa 0xb6c17987c5108a 0xcba316c8e90c5a 0x1c363c186b78ba2) (w 0x177a3a8c43d1905 0x2a6197832b0152 0x1e0c4d385f50061 0xd2446d86fd0e02))) (q (q (w 0xb6c2fa80c28063 0xd2447180310706 0x17f4316887f11d6 0x329463a40319ab6) (w 0x30e0fc8bfd05a6 0x2c7a018c0311131 0xc22e1c5c3055a 0xc646d8899031e)) (q (w 0x9722efc42104b9 0x177c2d4462d84ee 0x17d446188e103f2 0x198c47185750bee) (w 0x329441d45df803e 0xc23afc1ed0ea7 0x3dc4d240318bbe 0xc601888448bbf))))) (q (q (q (q (w 0xb4a40bc219162d 0xc241dc2a9055e 0x329a018c8e30aaa 0x13b42b7455583da) (w 0x8f60d8823c91bb 0xc417f8d850721 0x25760188393003e 0x26be4bb8a231239)) (q (w 0x27d649485f711a5 0x23e2523c2e50fbd 0x184a52bc9390a32 0x17d4495461388aa) (w 0xe541cc84a694ef 0x2aae12e80209537 0x31aa58bc07503ce 0x9941c34b1f811a))) (q (q (w 0x2c3a5b6c2e116b3 0x5ba604c0f515ca 0x146433c4c0f80aa 0x30fe1ac87e68cf3) (w 0x97a635c24d1335 0x1a843134c75811a 0x17bc47a46278d7e 0x17dc2f788d09907)) (q (w 0x32e61f1803a995f 0x169a559c1371565 0x14643954d558b7a 0x356e112825a9ab3) (w 0xa8652e82a10f75 0x297652e8a810f7d 0x1f3a540c49f0ae5 0x35be3e18d5d8bee)))) (q (q (q (w 0x2ac2699c00d1a65 0x2aca6b8c8110a36 0x245c5804ab38a36 0x1ec417287969603) (w 0xfde03183f69ae7 0x248a6bdc1c905a5 0x101c2244d7f94ee 0x1fdc1ac89329b03)) (q (w 0x1fdc09b88f49b0b 0x14b429487109b0f 0x365e3628be89b13 0x368e462813b0fcd) (w 0x192a653c1f5194d 0x19822c1c5830afe 0x3d44324da58b6a 0x1e243974dab91b2))) (q (q (w 0x36b628d87f88f13 0x31f26b3c14d1acd 0x56a63ec009001e 0x216a6d7c005000e) (w 0x18d432f4db1828a 0x14f406c81689b67 0x35ee0e68d7a9b6b 0x36de0a681491365)) (q (w 0x6860cc81a10f21 0x36e617284c10ca1 0x36ee46785dd11a1 0x2352523ca470ff5) (w 0x1cca6dec86105ca 0x36fe0068009001e 0x34004800f0e45 0x9d422a86149b83)))))) (q (q (q (q (q (w 0x18241268c389b87 0x24b428c88f29b8b 0xbde37582f69b8f 0x1f8a375c1830fc5) (w 0x9343044dc98a36 0x50c1f785069b97 0x373e0a6880c9b9b 0x24aa6e8c1830fc1)) (q (w 0x374e496892705ea 0x375628d86e517d1 0x375e0c1818d0f21 0x2e226ecc1af0721) (w 0x60c56c4b8986d6 0x37760bf87ec9bb7 0x36726b8c1831ae1 0x6243df4ddf831a))) (q (q (w 0x2440e4de1831e 0x1ed26f1c00f001a 0x37026f2c1890306 0x133c46a4dc1922a) (w 0x5144484de78f86 0x23bc6f14de991f2 0x378e267889091df 0x31f2421c2fd1085)) (q (w 0x133c49c4deb8f4e 0x378c3de4ded8fae 0x1f0c6118ab49bc7 0x159428c8dec9bdf) (w 0x6243c74ded8ace 0xbfc1c94df1831a 0x37d626187cc9be7 0x23ba6fbc1a90715)))) (q (q (q (w 0x2522477c36d06d2 0x12ca6fcc801139e 0x6a44ae4dfb8926 0x37b4625856692bb) (w 0x37de1b68df69897 0x222c4798d9d1259 0x37fe20385529bfb 0x73a700c1a91065)) (q (w 0x2dda701c1010206 0x53c2884b7786da 0x381e64c8bc89c0b 0x167a653c1db194d) (w 0x7d45884e098b0e 0x7d617f838d03b6 0x2d4e17f81db16a5 0xee4598848d16c1))) (q (q (w 0x38361dc84b49c17 0x341600680091a09 0x2202707c3b912f9 0x33c43204c4f989e) (w 0x16e461c4cf18a7e 0x12b45564e1183b2 0x2ef463e4e13805a 0x31f60c68dd70f4e)) (q (w 0x38563f081371101 0xaaa55bc0f7156d 0x33ec259812d091e 0x25243f542ab81fe) (w 0x1fc46df4cfb95b2 0x385e247812e9b7f 0x35ea530c1d914c1 0x130c4724e1987ea))))) (q (q (q (q (w 0x327c4714e1b8fa2 0x372e6e58390993f 0xf604d83dd0079 0xc2540c2bb1501) (w 0x355c42c495d92ba 0x2d4e17a8b5290b3 0x2ed2510ccd51441 0x16045a043a7874e)) (q (w 0x2d060d18d828b03 0x36625daccd5131d 0x7145254d838306 0x36660f087509497) (w 0x170a6a4c1d91a91 0xf641d345c39452 0x2ace0c18ab2874f 0x3752063c199018d))) (q (q (w 0xe9463b41998306 0x23946858a9c98ef 0x34ca6eac7d11262 0x4ec5d74e1d8492) (w 0x387e2fc88c6975f 0x173e4f887650b9d 0x15ea710c0e915b1 0x12242884e2386a2)) (q (w 0x345a713c56f1c4b 0x82c2b74d17850a 0x6143e3420b8a8e 0x6143c84e298f46) (w 0x38b60bf8be89c57 0x1fda717c17d0ff9 0xd746744e3182fa 0xd745804e3386be)))) (q (q (q (w 0x14cc6384e3586be 0x5f47154e37847a 0x13a45664add95ba 0x1f3a71cc56f1c57) (w 0x2c4271dc8e30992 0x76c0108e3d83da 0x23fa71fc2ff071a 0xa140e64e1f9c3e)) (q (w 0x390e2f7892a9c83 0x17c447f4e459262 0x34044d74e479206 0x38fe0108e3f0aea) (w 0x21fe43f84c11105 0x24ec48f85f911a1 0x84e00182129277 0x238647084c90f99))) (q (q (w 0x20ee0fc883b1621 0x2c463e88e210fed 0x248a710c0c30041 0xc041c64e498bea) (w 0x24b42fa89249c97 0x37bc2fc8a269c9b 0x289e3bd86c502ea 0x5dc07485670f91)) (q (w 0x1dec3bc86c5134e 0x17d44904def8c9e 0x18946f749219252 0x35fc4908e4d1676) (w 0x30bc124825b00ea 0xb6c17c8a2119aa 0x29d40bd8021071a 0x37be71f8e4b193a))))))) (q (q (q (q (q (q (w 0x2ee42d484210781 0x840fc825d0aea 0x38f467c4def9bde 0xe2471f802119aa) (w 0x2882727cdef06ba 0x288412683a38746 0xe247278e5194c6 0x30ba727ce3f1bde)) (q (w 0x393c1b4836d1c7a 0xe24010883b19aa 0x2426f7ce3f1bde 0xb2419f805919ee) (w 0x89412b825b03ee 0x29d41c68ccb185e 0x33540da81b3035a 0x31cc21980909c9f))) (q (q (w 0x95c652833305a2 0xe2467c81ed144a 0xcce66a81b51c9e 0x2445fb85751771) (w 0x97465284330492 0x289c3274a2584ae 0x28564908a150c4a 0x285471d85f511c1)) (q (w 0x1d467b8e4d1afe 0x33740fc824904b6 0x332c16d8c2f144a 0x6b40bd8a75071a) (w 0xccc66a81b50366 0x238671f8def0042 0x23841c4883b1ca1 0x37bc0d680210666)))) (q (q (q (w 0x2c0c67043339c7e 0x20ee0fc857518de 0x26ba470c5f51a61 0x20ee01083331076) (w 0x28566eb8ddd0f49 0xdec12289c1135d 0x30ba512caa10722 0x370468085f1121a)) (q (w 0xe4c1b682ff19fe 0x20ec5128aa10722 0x4c241dc3330042 0x2a846a04a25995a) (w 0x82513cdf30042 0x289c0f083911956 0x2232199c3331076 0x23aa41dc8e51622))) (q (q (w 0x2402581c9090982 0x158a588c5ef1bfa 0x240c47a8cab8a32 0x2c4664e8b111266) (w 0x222c3e78e230fe9 0x33fe6ca85ef125a 0x22343e88e230fed 0x6b467f893311ca)) (q (w 0x5dc35d87431622 0xb64071807502f6 0xc0417f8d010c3e 0x97412b80c3043a) (w 0x844d781f90cd2 0x1f42588c3330cd6 0x32946164cff9c62 0x26bc0fc8391185b))))) (q (q (q (q (w 0xccc33580211622 0x3506728838c9623 0x30e41d182170ea5 0x222c2fa88889bbb) (w 0x1fcc2fa87f49bdf 0x1e2c3628d389be7 0x17d4479478b95ee 0x14943c54dfd91e2)) (q (w 0x5ec72680751be6 0x14842d6478b9bfa 0x140c45a881f11fe 0x18a4310844f0ace) (w 0x2624328864f0c46 0x16b465589068b5b 0x27c43c1894d0e86 0x51435e86bf0d76))) (q (q (w 0x1e2c0d68c9d12f2 0xb6c1648def1bfa 0x39341c8838d02f6 0x331c12d8075049a) (w 0x8c45fb85db0492 0x19ac01086691bba 0x8c61998b110aee 0x9746398cdb05b1)) (q (w 0x101444145ad83f2 0x1b140bb44059122 0x367449c46298ef6 0x18a4328890711f2) (w 0x2cc0b78513080a 0xb6464e80d301c6 0xa242198cf709ee 0x25c2d681cb0122)))) (q (q (q (w 0x914123839102f6 0x8bc03a85ab05b6 0x329412e86090186 0x7e466a8cc704ae) (w 0x8c4334866b0042 0x3772118c3331622 0x841c68d4106da 0xc0471084058cd6)) (q (w 0x8c61998b110462 0x1fb2199ce2f0fad 0xb344f5462982fa 0x1e2e50d808d04ae) (w 0xe322aac1db0aa9 0x14642ff47d786da 0x301c10b8e068bff 0x4d4196481f9792))) (q (q (w 0x30a588c3511313 0x32947014c7385fe 0x340471f861f05b2 0x8c401081f918e6) (w 0x2d2c513461f935e 0x380e2318acc99b7 0x2a8a673c52519cd 0x2982299c5330a6a)) (q (w 0xb5229ac1db05fe 0x3fc1808e4b066a 0x17d42fb88cc94c3 0x233c2fc891c9547) (w 0x298467b8aa39546 0x33d2530c61f0462 0x33d61c48cf9066a 0x1e2c048814d067d)))))) (q (q (q (q (q (w 0x96c68b81f70592 0x298470e81a904ae 0x29d41c68ccb1442 0x187c0108cd519ea) (w 0x96a3c5c61f19b6 0x350412483011a86 0x1e2c29a8a211bba 0x2a12180c61f0042)) (q (w 0x7dc1668cf71c06 0x33543378d41198e 0xc040d985351442 0x1e2c118861f0042) (w 0x11242318c4c8603 0x96c166898d075a 0x1f5c12485e7198e 0x33543378ddd17ee))) (q (q (w 0x298617f85548a6b 0xc040d681a90a69 0x187c01082310f16 0xc044b28a268603) (w 0x843c58a611442 0x37ec31043018c3e 0xb244c683ad08ca 0x2fdc2f38cc7059a)) (q (w 0x19ac20285771bba 0x8466a82310602 0x2ee404842c98c3e 0x2c92180c575180e) (w 0x72c048840588e6 0xe4404b83010b5a 0x30c17c8c2f048a 0x95c12e8ca518e6)))) (q (q (q (w 0x8466a82c903f2 0x3332118c2310c3e 0x23f2164ca75188a 0xbe63668ce90982) (w 0x24c447284c11205 0x14d643f88908603 0x38f22d6c66511d9 0x198c61782c905fe)) (q (w 0x846228cd51986 0x3402164c231135e 0x198c333857514c2 0x179e11882c90042) (w 0x2764014809719dd 0x30bc2d48ca504ba 0x161c01081f91986 0x198c10081f50aea))) (q (q (w 0x7d611882c90bce 0x2eca118c2851a3d 0x25844bc42c9875e 0xa2468f45e79ad2) (w 0x1e2e08089e88c3f 0x259645185f1114d 0x27a643c819f0f79 0x19e24f5c0ff13d5)) (q (w 0x2e6a513c51916f6 0x249a530c2d9017a 0x1caa53ac91f0bea 0x5246e74b258a36) (w 0x177a5bdc1830fc6 0x12cc01845df81fe 0x1eda626c4b90982 0x1eda2efc0b30bbe))))) (q (q (q (q (w 0x1d0c2b349eb93d6 0xf94639c5070e6a 0x25343014cc38d22 0x159c3a687470e06) (w 0x75c08783228c07 0x33364f58d7b03a6 0x1baa66dcdc91135 0x63c44b46eb831e)) (q (w 0x33d60c788a299df 0x4a268bc18f1019 0x2dea1f0c12d07c2 0x1242d74b7b831e) (w 0x252428286510032 0x1b1439a894d12f6 0x1d0c3a383450686 0x5142b18b710e9a))) (q (q (w 0x256432845af85e6 0x6ee0dd803c92b3 0x12cc2278b0d0a05 0xac4092832292f7) (w 0x25a416c80bf03da 0x40414484730c3e 0x188433186449a83 0xe9424483c28c8b)) (q (w 0x17d445243c388f6 0x71c30a4d439146 0x17d446641c5838a 0x10545e581c7919e) (w 0x29428083af07ca 0x158c3a187270e6a 0x286c4674dc988aa 0x23326e7c5f50bf2)))) (q (q (q (w 0x373c48e85f71ad6 0x96a6e7c0210452 0x164c48e40818102 0x1d8c2e780a50c1e) (w 0x158c3a187450e4e 0x248428c862508aa 0x2cea2e7cb3b1c9a 0x1d2a2e7c5cf0982)) (q (w 0x173a389c7130bea 0x14646294ddd8cce 0x2ed2629ce4d1242 0x12e425984b508ce) (w 0x8c416d810118a6 0x7d46ee8ccd0cce 0x37f43358dcf135e 0xf0e1e18a849b9f))) (q (q (w 0x31ca6eec4c11bf1 0x3cc077814515c6 0xfc2fa85f91052 0x23340458cc298e7) (w 0x31cc48e85f7028a 0x372422a85171bba 0xc42608def1242 0x2d661788b5898e7)) (q (w 0x38c6e4c14515d1 0x24b46e38bba9bbb 0x16bc4aa87ce9777 0x2b84227845b0966) (w 0x24444878829028a 0x15412d445b9172 0x3741b985af82de 0xdce289851b1be6)))))))))) (q (q (q (q (w 0x2eec622800d08b6 0x13dc2b387450f06 0x22c2fa89110852 0x1464312867c88b7) (w 0x6fc0b5467d8692 0x255424a83411412 0x175c2598a8f065e 0x15745708b23089e)) (q (w 0x341b9890d028a 0x1cd433e8e4d188a 0x1d343a187450d4a 0x10dc21484f70ace) (w 0x51422d890d123a 0xf0c5cd808b03da 0x26bc639800b1bba 0x350c6e78def0042))) (q (q (w 0x2d121b9c92103ea 0x89c699843705f6 0x11ec24781ed04b6 0x22c4c68c4d1736) (w 0x1f3c46780ff0787 0x2c2fa85f91222 0x233222dc4cf0972 0x25142fb80ff0786)) (q (w 0x12e422d890d123a 0x15740fa8c7306e6 0x26bc0108dcf0016 0x70c2e686d686e7) (w 0x160c178823f0152 0x25341c1867b16fe 0xd2438186a50f06 0x1d343a2874713ce)))) (w 0x393428c85631a86 0xbc615d84c10153 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(15,117660227911766),(16,174),(24,117660630597718),(30,50780788066544879878111366),(32,9187564041576979857568),(38,1282437145588709876344517400990511179273355296),(52,58337054090517623562469515),(63,193138594659002634868287946758),(64,96218677125259),(66,96218408689799),(67,113809252556943),(81,58654213782778251633642296189116481565),(82,12618090910408166268998),(84,2810206986696352131899558374701325896693055498),(86,8117414157133615882380),(97,127005942538415),(98,14351864159359312551942),(99,4612122915974116999197),(132,117659959230615),(133,968382784086392978),(136,14757908718808822603794),(156,1540279456911474743),(168,707150362641645626),(171,119859250954395),(172,7822338331537795268742),(175,921139219441970303187357696050),(204,53332421091342),(208,702640713217089569),(221,4543735170973700253582035753468038),(226,203417369329699),(227,15436726350),(228,91819019944070),(229,94018043199622),(230,98416089710726),(231,124804368777350),(232,14905419600110310195234),(233,92918531571846),(234,95117554827398),(235,99515601338502),(242,194620672491619),(245,1324114368224616454),(249,68915671629080378624761991),(250,16644579511),(254,1040455772629557383),(255,69823804979453883109982342),(256,139104396050625),(257,1035927981128999046),(258,1035927981531652230),(261,8301994203254759858316),(265,1338782651207984607975840436797446),(273,1342130966025822218),(277,102266259734699),(278,95669055742090),(279,102266125508746),(280,968376736571383955),(286,1026944424863801489),(293,544755278406032920444406988938),(298,96218676256783),(305,123616834470152191827386402),(309,277328793864097631546246447120),(315,238053864243222),(316,14564114486),(317,11289920815357093109778),(325,7121280982050149761170),(326,1089973376620331187),(327,1089971177462849682),(328,1089973376486105234),(329,1089973376620322962),(336,1116992773347090489),(337,114859759342597481028821024),(341,65289927187904618030137497),(356,109407917236249),(376,2810206986697609658631283484370751725748092938),(378,139104932995265),(379,2434136759790973803798492227059736),(380,74961665921321318558793817),(384,9150666047630171045977),(398,1116998273120780440),(400,1116994424628682904),(409,1134992878205894689),(425,1026944424931295389),(441,2765621836168703635225592173868009466802954272),(463,11584893080700599877643),(464,14794739153262386675778),(465,9298276038363789492392),(467,138555177189577),(472,12027736546106405347334),(480,8523413693231168536710),(487,15532626932808100134920),(489,8560329705974532849870),(490,1121514518809747640),(496,455612715245090992391564951686),(502,2028466290842674116885172300431366),(504,12175328513094859710474),(507,130305953980587),(512,11843327642267988451354),(514,8966158069548157690003),(518,138554371711148),(519,995390085313699978),(536,125358554341521),(553,72543814313632103021019278),(556,1288077325875019790),(558,12470404365078758055954),(559,14351864157160289263626),(560,12470512453668838203410),(578,9297978754048064987190),(592,193520556769297),(596,8412692696942356586638),(616,213862125977699),(630,1121521666642092236),(633,1013416031648391321),(634,596756922814360260575678333128),(635,132506453704911),(636,9187564043226314367183),(654,1121529912375124149),(665,1085492869623161051),(666,9150593984536695742522),(667,9335174032310597877967),(669,8276139231400080858977336694308914),(671,1117027414004408500),(672,1026942225773822109),(673,4125806661722910743014263376384913609589063714),(680,1139536064882999453),(682,8929061902373466005673),(683,1135030266232520860),(684,1094495120471548054),(687,3247018808625516978190),(688,68916926151810173283926151),(697,117659959230487),(698,1982691),(699,1884387),(700,16242229475),(701,3210003717241516040217),(704,277331515939597768003812868140),(706,124806650757288),(712,1121530462734917785),(726,139103254085722),(727,544750443256156784138994696331),(729,931039717331005828323848421448),(737,623997044361407791257462661287),(738,569518312424582741825109966982),(739,1117024664621220008),(743,623994928298384454367843147808),(744,7708172341677700124820318760296474),(751,55314075418151553732362264),(752,13429734148749316948012),(755,4612122917622981591054),(756,138554573168812),(757,131957301805228),(758,3579064714901120925728),(765,1819515829223211086),(767,37783396492999085485940824),(769,36574175444400737622622240),(777,13651113095329869389874),(780,9150634522432981614804),(783,1094492919300546707),(787,1292624905967648790),(788,1008892084880678937),(790,1950154857059188758),(791,1139547611231748312),(797,127005875363982),(798,1135043461982863572),(799,1135043461982863540),(800,1117027414004367540),(801,1135041812513849524),(802,74962366951659658565591218),(828,14020088509750865256508),(836,564568365803622983227350941789),(837,134706416558269),(839,14351864145614343323654),(840,8486466158039661658246),(841,14499438098204019736582),(842,837768498281513018),(843,14315123789751604543522),(844,2312442300355490579888528234397714),(845,14942159955973048975366),(846,15089733908562725388294),(847,15089887040847405711394),(848,3449143),(849,235851754471456),(850,3547451),(851,73146875099735434166681735),(855,3449113),(856,3514649),(857,3547417),(858,3416349),(859,63145348290970494991996903881989120026),(860,3547421),(861,3383583),(865,3514655),(866,3547423),(867,9335174029561080512725),(868,14647165183078376472610),(869,14499591248083033849922),(870,963869287847886934),(871,3187043),(872,1139547611231617208),(873,3186983),(875,262473513392650549699564290058),(876,3350827),(877,309521584070535900715876286496),(878,3186995),(879,66499000698578623949652111),(880,3383607),(882,157786428899360),(884,3547447),(885,105563586043937),(886,3383611),(887,3416379),(890,14020088512500852293692),(892,80273610948675),(897,3547457),(898,3187015),(899,15503794342),(900,3318099),(901,12876277769596593307714),(902,69293027771475730904177011535785713690),(903,14942313105852063088706),(904,15052993570294320398402),(905,126453636219014),(907,1558296054712647739),(908,1089951383434608754),(910,3481935),(911,3187027),(912,8043712770121613295754),(913,1080944184179867760),(914,117653516066849),(915,3383639),(917,284755528881373903497283764246),(918,3514711),(921,702641815480746012),(922,3383643),(923,2842911),(925,3514715),(927,1044962122311065775),(928,1116972981198831736),(932,4612172460519632371744),(933,80273610948714),(935,3579078226249557434385),(936,132506453704849),(937,102266326843558),(938,1040445326933483655),(940,14905473674646081077292),(942,1044962122311000233),(943,837770147750314153),(944,37783211921949166198521888),(945,3383667),(946,3416435),(947,3449203),(951,11585118278274758623261),(954,819750800968704143),(955,837771247530205330),(958,1121523315305160857),(959,1121523315976560841),(961,3416445),(962,1026919683100868776),(964,1544764912113598486),(965,986407080079843475),(966,1135039609665061033),(969,11806208973589243494429),(970,544759813907237043329574289551),(987,684627416971264024),(988,130307430449352),(1003,106115221528733),(1005,4464634531228745654297),(1006,34759975017706602023297038),(1023,4464634540575601393696),(1024,12618090910408166268950),(1026,819735405792378934),(1028,837749804301860922),(1030,864771402066083904),(1032,10551947485560401297437),(1034,927821796849270862),(1035,1040455771153162409),(1036,14315123807345938333762),(1038,981864992377716826),(1039,9150666051479267893455),(1040,67706967152371988312326240),(1041,36574286156372784414244886),(1043,1044962121035858055),(1045,37782916841612276182507549),(1047,9187573055923462799573),(1049,106114483224733),(1051,27808651550416138681237526),(1052,1134987379708313724),(1053,708174245916458613843268861984),(1054,1089990971155439762),(1057,1139547609419407541),(1059,2066283061724913541134),(1061,1950089428668301334),(1062,1040449725315375251),(1063,1040450275608486035),(1064,11744403495),(1067,1121521666642092239),(1068,1121523865262686420),(1087,8265105217604838694970),(1091,9150454358654328348824),(1134,9187505493132220924064),(1136,98967590600807),(1143,8043649714780571410522),(1150,1008905284121591904),(1168,16242229362),(1181,16108011726),(1182,15302631641),(1183,113813011112078),(1184,2629919),(1185,176473763954710),(1186,9150621011629736509529),(1187,9150666047626010296409),(1188,1288079525166710806),(1189,1292568830941724704),(1190,3449209),(1191,1697892797673570336),(1192,1445722008624889912),(1193,1008908577555570715),(1194,1026940026482163865),(1195,3247018815222586720270),(1196,4464580493531178008608),(1197,4464634536726706454560),(1198,963872585375948886),(1199,1035947773545725979),(1200,2892063),(1201,3088695),(1202,131956831944768),(1203,119861331779735),(1204,1094493471136735379),(1205,74962256293719262832951494),(1206,8523422700980246069390),(1207,10551947485560669921312),(1208,86441775180671684853588023),(1209,8855139778499468304443),(1210,792347517355601883927392223264),(1211,16108011627),(1212,1288079525166710798),(1213,534855082268548686934924591130),(1214,8412692695292820635790),(1215,123158188392481),(1216,7637848342013284106256),(1217,8043712770668483002454),(1218,282280554095039643588122443794),(1219,11437526296992653131814),(1220,1414163272303001629),(1221,16175136973),(1222,14430052502),(1223,8892366596800853368966),(1224,1288082823433101326),(1225,1035926881885814886),(1226,2629947),(1227,1445688469694595114),(1228,37782510824073876493189162),(1229,136905372827879),(1230,1121523864993988761),(1231,2398346971950310670350),(1232,1292599619347955737),(1233,309521584070576447957808676896),(1234,963850593868234838),(1235,3514721),(1236,2892097),(1237,4612208486017445404701),(1238,1589821252104241226),(1239,1966310),(1240,2580767),(1241,1008886590141939808),(1242,1026944424931451087),(1243,1139536065151606991),(1244,9335079445721024561305),(1245,125359426797775),(1246,1026944424662917273),(1247,1139536065151606984),(1248,127005875364010),(1249,1121523865061171369),(1250,2629943),(1251,19647073926779507122053142),(1252,2810167),(1253,1292563883072208918),(1254,3449175),(1255,2810143),(1256,3247018808625516986390),(1257,3088727),(1258,2547999),(1259,1292563332980850710),(1260,139101174341792),(1261,9150548936445525671993),(1262,1040432131183337622),(1263,9150593984536427307062),(1264,2892119),(1265,1121530462063755417),(1266,9150593972441799458873),(1268,7084387477404552478753),(1269,7932924190700526944280),(1270,2580791),(1271,1139543212178546909),(1272,3416411),(1273,623997044361322215168565248160),(1274,16242032754),(1275,1085494517078286505),(1276,123708011643033),(1277,123708011634841),(1278,819754099772031030),(1279,1135041812513890484),(1280,100615380738099),(1281,1044962120432017583),(1282,1040432130981970062),(1283,1134992872366907451),(1285,8929061886975671803965),(1286,864793938631483456),(1287,1134992875118403645),(1288,2398328957551801188366),(1289,132506990731433),(1290,123155772473377),(1291,1008926173768187931),(1292,102816082436235),(1293,113812004266123),(1294,972895731307430035),(1295,118211795427475),(1296,1117025214578606248),(1297,1966183),(1298,534845713757813220527819587718),(1299,37783211944481459865616416),(1300,16711983288),(1301,72543814295617704243101838),(1302,1966254),(1303,76171514204269013099806900),(1304,1135030266030686301),(1305,131956429463696),(1306,3039547),(1307,14631395466),(1308,981898531508961418),(1309,1116998273120780461),(1310,1292566082363932698),(1311,3039543),(1312,9298010295746184970396),(1313,138554371571884),(1314,37783396497499936803749944),(1315,9150404801458388541468),(1316,19647258443769736931311642),(1317,2028404386284037923462673126735878),(1318,2028404384168011861222355525255174),(1319,13872496542762679066649),(1320,3088755),(1321,1116998267818156087),(1322,13651153631026661179442),(1323,9298276025712023183453),(1324,4464580488031405129753),(1325,80273879416966),(1326,1116998270905163831),(1327,19647258443765338347929626),(1328,8929174493463661822102),(1329,9298028310144627318940),(1330,37783211944479808718897181),(1331,1085492868750631116),(1332,3121467),(1333,1589837195895308344),(1334,18136064262251954405949466),(1335,103915594293390),(1336,11585073225236054728730),(1337,1103514963975757970),(1338,16108011632),(1339,16643981415),(1340,9298248997517256466510),(1341,1693481561116835896),(1342,113812742193227),(1343,111832427540413526741770338),(1344,83568722632727),(1345,68917073721256414755258518),(1346,8486470663288824971398),(1347,1013428127551529110),(1348,1040449725315760270),(1349,1026944424931451080),(1350,7084252354570109820987),(1351,8412710711340798935190),(1352,1026942225505468566),(1353,1103507267595632840),(1354,1026944424662982860),(1355,968389382498336903),(1356,544755279439118145865691332752),(1357,188022327369750),(1358,13872496542762007986201),(1359,1103507267192979656),(1360,12953493664),(1361,1884366),(1362,9298280542513307254996),(1363,123709555318944),(1364,123709823721632),(1365,1360014),(1366,977398780709625990),(1367,136905573990569),(1368,1292586425544015904),(1369,436899197539819542),(1370,1288077324331466777),(1371,828762948898070675),(1372,3394610777814538125334),(1373,37781330205426611501801486),(1374,12952510521),(1375,1121520016703504534),(1376,2066283061724913516558),(1377,11806479192865420607517),(1378,8855450584058294812829),(1379,3579064714900315308054),(1380,869298094524833945),(1381,1026944424662892697),(1382,132506453811412),(1383,69823878608786598065922194),(1384,1085495068109471917),(1385,157786428866592),(1386,436897544514256910),(1387,235851754438688),(1388,1288061931168702486),(1389,9187573055923462897889),(1390,85772108693537),(1391,1040449725517127830),(1392,29319845736440270149648410),(1393,262466865186225991416331452422),(1394,1292563883072307222),(1395,2066283061724913549334),(1396,436897544514256918),(1397,1085494518957400233),(1398,1139516820946133145),(1399,74962256293719262833090758),(1400,157239759601686),(1401,76473745668184817652138172),(1402,3579060201954503745561),(1403,14020088505352482938909),(1404,10551947470167238508569),(1405,1121530462130856089),(1406,932356186828890247),(1407,34760233285634986286137366),(1408,1089970077414260850),(1409,9298167937122211668057),(1410,1013416031648415897),(1411,8486475169637500305608),(1412,436899743537512462),(1413,1121523865061089449),(1414,190771777732640),(1415,1288077325875019802),(1416,1414199006430904349),(1417,950360688727310483),(1418,1121523315976634537),(1419,319503),(1420,8560329705974331457736),(1421,1040455772629491847),(1422,1121530463808970968),(1423,127007485976711),(1424,116009685147786),(1425,1558296054712582203),(1426,284755528844466903997535723542),(1427,106114214789273),(1428,1121530461929537689),(1429,1396163716999209010),(1430,73752592536779443454320793),(1431,1292583676697788442),(1432,1040450275608510671),(1433,1288072926284955665),(1434,1121530462130938039),(1435,114852565067372739238002739),(1436,34758794281953104350101526),(1437,15436791894),(1438,96218677207186),(1439,4464503924086947323918),(1440,1026944420635943057),(1441,2271889873848535090615370251567138),(1443,1288077323928805393),(1444,1878069771875745852),(1445,106115422855328),(1446,75264524642109967228846280),(1447,118761685434451),(1448,114857140314784724117061689),(1449,9187568552321285021865),(1450,1558314196654506013),(1451,123154966257689),(1452,11806461178465904492561),(1453,127008760471591),(1454,972895730904776839),(1455,139101174235293),(1456,8929206035155875692742),(1457,1085494518957547718),(1458,1085494518957662409),(1459,113261912350774),(1460,13825916982),(1461,16175169737),(1462,11806208971389213605905),(1463,8412683685340961161351),(1464,4464548965583463874585),(1465,106115489833105),(1466,1819510327235371014),(1467,8412584596254762442891),(1468,106115221397649),(1469,7084391982655930638369),(1470,15089733922307694616582),(1472,127008761258150),(1473,1040450275608019079),(1474,1089975025887764626),(1475,436899743537512470),(1476,1139516820744831129),(1477,157239759601690),(1478,8892357587952868188320),(1479,133055538454729),(1480,8929264583050610270409),(1481,1292601818639646749),(1482,5050916748228279694518374927663136),(1483,4612172460517417549853),(1484,8560329705972183711912),(1485,8929061901822569136274),(1486,1121521666105204940),(1487,13651153631026661310546),(1488,1121521666105114777),(1489,12214657078),(1490,136902150979737),(1491,623997044361412295409798979800),(1492,9298280542513911234761),(1493,1121523865061171353),(1494,11806479192865622130720),(1495,29319808829438023770046493),(1496,11806479192865622065184),(1497,53332152991769),(1498,1085493968262193286),(1499,1121529912375042229),(1500,127008760782983),(1502,106115020071065),(1503,13872514559911175979096),(1504,5050916748228279694518374927654944),(1505,15906324646),(1506,106115422945453),(1507,16712016046),(1508,1044962122311327951),(1509,932356186829086859),(1510,188572754444353),(1511,11585037204685372932122),(1512,16107618358),(1513,111612175433867),(1514,15436529718),(1515,14020088509751536091179),(1516,123708951150646),(1517,8117409665079062012051),(1518,136905372786893),(1519,113811198886033),(1520,7121294492848293650486),(1521,1049465169229701254),(1522,127005338452137),(1523,869296444452053046),(1524,1288079523354746894),(1525,68916852369334729495330955),(1526,5050894460773731803735194545209366),(1527,972895730300936330),(1528,133056410730662),(1529,571996609764109550677930729494),(1530,6789226069126523510922),(1531,1117025214578606253),(1532,131957301805227),(1533,98416425255046),(1534,1040432681274695830),(1535,986403780874027162),(1536,788210208669253766),(1537,11806208973588706598929),(1538,968391031765778567),(1539,1040455773166624934),(1540,3209985700644520198170),(1541,111829918476942290041921591),(1542,15369437304),(1543,66497856824778177679360139),(1544,11437499272096421175334),(1545,125908511481958),(1546,13872514559911175979064),(1547,15532721526545035624504),(1548,8855477610053501239440),(1549,1121528813870399654),(1550,1026944424931352733),(1551,8264843975289668640829),(1552,106114214731921),(1553,927843788289327131),(1554,1080966175620202523),(1555,12987070831177165439005),(1556,3209985700644520198158),(1557,1396163716999208998),(1558,103916332507302),(1559,1026919682832433320),(1560,128106460790951),(1561,56826413423925238221193362),(1562,842269349062525062),(1563,16913375404),(1564,138554640236716),(1565,36574286124867380446691360),(1566,1116998273120755879),(1567,7600761188634916823101),(1568,101716571013289),(1569,127008760971335),(1570,1139547061341700269),(1571,1135026963334570077),(1572,824254950485901447),(1573,106394770402113081544810528),(1574,63475689917244338323857497),(1575,8265123232005697019962),(1576,8301958174457740894356),(1577,5111766452616934247693971297337376),(1578,968374537145409671),(1579,37782510941183411468107802),(1580,75264155684704447117074579),(1581,8412683687543608770707),(1582,76170628652458287555674268),(1583,56826413423925238221193367),(1584,869297544769216672),(1585,851283146326794409),(1586,1135028616763613340),(1587,136902151053472),(1588,7969961829223346929810),(1589,1121528813870096557),(1590,127008761045127),(1591,127558852501670),(1592,125359426797713),(1594,932341341542989959),(1595,123159598186640),(1596,102266997956777),(1597,139101174456504),(1598,58337017233056073467568161),(1599,9335174027362191507637),(1600,12765628834750780792858),(1601,131956025942106),(1602,932346290217803942),(1603,4908912642396202648349303235002568),(1604,1117024664621359272),(1605,131957033476281),(1606,1121523315976298665),(1607,1121502422638190765),(1608,9335151509361906786461),(1609,1121502422369714342),(1610,34760011924705551143452694),(1611,118761685573767),(1612,136355549880488),(1613,1117015863091470423),(1614,1117015867252736089),(1615,1008923974476578905),(1616,8929233021562488823895),(1617,139101174431917),(1618,11745411211),(1619,8929264565456276480169),(1620,76473561182720885484126380),(1621,12987070831177367224352),(1622,92368641532038),(1623,16107815019),(1624,128104850071694),(1625,96217670500491),(1626,138555177181353),(1627,1288059731944095769),(1628,1049431081818857606),(1629,2711851),(1630,1121502422637977753),(1631,1026944424662982863),(1632,119857236893723),(1633,313095338614961036315551676747568732438554),(1634,76472970675218251997610152),(1635,130304611573926),(1636,130305752514731),(1637,106115490046133),(1638,74961333780850447507079302),(1639,1288061932712206361),(1640,11745214503),(1641,1441187618913443865),(1642,1974501),(1643,1094498966211305555),(1644,1040455772629418127),(1645,8043645193034236928064),(1646,74962293209725405503021223),(1647,101167351849095),(1648,9150666051479267508390),(1649,1040432130981437511),(1650,828762948898177171),(1651,114852565094406981922807837),(1652,1116991675178483832),(1653,9150675063626660118694),(1654,9298249001915302977622),(1655,927847082864787489),(1656,9150688575523980214422),(1657,819740354534367366),(1658,1035933474257379361),(1659,1085481320455569560),(1660,8412584596256037658792),(1661,10552519480646496944150),(1662,8412728729038313152669),(1663,1080949682677350433),(1664,74962256293718160435437736),(1665,8412557571359201657000),(1666,1026919682631073959),(1667,8412526040113757872262),(1668,1135041812513841332),(1669,9298249016208954138736),(1670,9150566931049000927325),(1671,9150404784419448447030),(1672,136902151209129),(1673,6899906541816393212058),(1674,6936818042713054355603),(1675,7084207325725359611937),(1676,842273747109200022),(1677,103367622207080622914215958),(1678,6936818046012461760659),(1679,968375087236792467),(1680,1040432681274720431),(1681,69823878640316744065187990),(1682,986391134476779675),(1683,76171514217785310546690228),(1684,9298280542513306992820),(1685,123708011520153),(1686,11437499272096421175318),(1687,810742502202212376),(1688,98967590600810),(1689,1026919682631098536),(1690,927840490828922958),(1691,9335079445721628868768),(1692,10552519480646496944142),(1693,75264524642109965081100456),(1694,3039519),(1695,32342160285471893740584982),(1696,614091709662054948512950599827),(1697,15436611648),(1698,119860592730202),(1699,8486322025257118032006),(1700,8486322025257453633670),(1701,837755298705260571),(1702,968367938397724810),(1703,131956428595296),(1704,16107962464),(1705,41875225666782005104206695762565955729),(1706,1121523314097201318),(1707,16711983320),(1708,309519770017737215563647942678),(1709,102816082665614),(1710,10201194520),(1711,122408351372412926619615298),(1712,123315045737123898500644930),(1713,1585333595798052896),(1714,6863017558368784269427),(1715,7896048723000072126550),(1716,1585335794821455904),(1717,113811198918795),(1718,113811198886023),(1719,13825671192),(1720,3579078226250094272541),(1721,9150404794861318774800),(1722,1121530463808970936),(1723,1121530462734844057),(1724,9298280541963551563947),(1725,828762946549137542),(1726,15975398314228970872870),(1727,16644882552),(1728,1008927826391924880),(1729,563003283695091741),(1730,9298239962829606625341),(1731,1080983767806246939),(1732,123314123386407213708361757),(1733,963876433666711638),(1734,11745411087),(1735,11745443879),(1736,237501021913120),(1737,173179591688224),(1738,14362222678),(1739,1950108668578209806),(1740,132505379643537),(1741,4612122917621169602582),(1742,4612122917622981591062),(1743,106115490029747),(1744,12953493683),(1745,8043708243427744768027),(1746,1121528813870317752),(1747,8412728728487684472985),(1748,1049465169229701263),(1749,981902378725490711),(1750,8928926755895965884507),(1751,119859250946183),(1752,837769592356388891),(1753,1139547609419653304),(1754,66196547657538609962229900),(1755,8264983604474263158880),(1756,113643491624268673533354039),(1757,1080977168656080974),(1758,9150512902143969075257),(1759,810742502202245148),(1760,1080962878159519856),(1761,111829881506892948957519927),(1762,138554640236733),(1763,1135026959979126877),(1764,3579078226248215035926),(1765,1085495066498539680),(1766,1558304301049856011),(1767,5030607100017042615578636518694944),(1768,837755299107913761),(1769,869262905857409130),(1770,7626810007715158032282968411471928),(1771,85771571437601),(1772,106115489800337),(1773,1288082823701569558),(1775,4612122917622981509137),(1776,105563317608481),(1777,9150422813660022513722),(1778,85772108308513),(1779,9150512885652569923662),(1780,1117012566838542363),(1781,810742502202146832),(1782,106394770402076793970057248),(1783,15436562490),(1784,83572548182049),(1785,15436316700),(1786,8486186877131357364311),(1787,869295894763380881),(1788,34759975017706603835293718),(1790,15436824666),(1791,1135030266232520916),(1792,106114483200145),(1794,8117553796212875042955),(1796,127008962789574),(1797,74055635715979087561023695),(1798,1040450275608486038),(1799,69823878775441777262977166),(1800,138554640228521),(1801,119310837670039),(1802,981886983817609243),(1803,65289853522526062416937096),(1804,66196326490279354777616518),(1805,8855401009271242760281),(1806,1067478468093370536),(1807,126458871267424),(1808,15503655095),(1810,8117553800061904306330),(1811,68010194907120753219731610),(1812,981868291314892833),(1813,1085492869623128217),(1814,1288079523153321998),(1817,9150454359204419666040),(1818,8929093430319905046642),(1819,1026944424796692625),(1820,8892357587952867737753),(1821,963853891262038105),(1824,842273747645841542),(1825,16643981425),(1826,16644964472),(1827,131956832206944),(1828,136354877866091),(1830,16913318012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3a054c03f0151 0x25ea1e1c9450bea 0x14641e180ff028a 0x393426784b90aba) (w 0x37bc17880310152 0x182c01f81f50576 0x2a61b98dcf0cc6 0x39343128349144d)) (q (w 0x116e569897886e7 0x5142c1ccc300ea 0x17d42fc88cf0cfb 0xc422a8def0982) (w 0x23324bdcdcf03ea 0x25ec48e85f70cfa 0x13046f7892108aa 0x19f66e781f50062))) (q (q (w 0x193c2c782db14fd 0x1d1c3b1894d0c96 0x146431285630e86 0x163e444888f1126) (w 0x7d42c783731a85 0x96a1b9c9210202 0x119c25b858f8842 0x233c4c68429075a)) (q (w 0x4042fa85f91222 0x264c63c855492f7 0x12cc24a80bf04fe 0x263421483ad08ce) (w 0x243448e85f7119a 0xdcc622822f12f6 0x333408089af1b9e 0x19f40fa80210152)))) (q (q (q (w 0x18941a4876086e7 0x7d47268d430a32 0x245c4c7497b85b6 0x12e425a89af12f6) (w 0x23844c9497b8202 0x31141e182fb11c3 0x347c0f68def12f6 0x313423380bd14c2)) (q (w 0x33340808373099e 0x373c2ae81f50cfa 0xdce4d780210152 0x1a4233ec2f31539) (w 0x25e4591807507ca 0x1d343a186c50e6a 0x17e428c88970ac6 0x2b824bdc8a3115a))) (q (q (w 0xd240a38a2719ae 0x15dc72682f11b8e 0xc42fa898f8c16 0x37bc389828912f6) (w 0xdcc3318dcf0152 0x884197499383ea 0xbc44c786a5028e 0x14641a485630e9a)) (q (w 0xa244bd8993124a 0x182c0fa80310e26 0x2a41b98def0cc6 0x350466641479b9e) (w 0xc4260814685e3 0x2a4010837305e2 0x1a32054cdcf03ea 0x51e14882ad0552))))) (q (q (q (q (w 0x3932054c0a91bf9 0x2a2148c9211346 0x68c09642ad8cda 0x1a4423184f685e3) (w 0x25ee05e8b1286e7 0x233c1b9c08b06e5 0x263e2fa85f91222 0x24742fb83731199)) (q (w 0x25ec6bd898f121a 0x9340b743738a22 0x34c44bdcbf7049e 0x233c70c80cb156e) (w 0x263e2fa85f90f9e 0x32c55b897b001d 0x1f342fb88cd1c32 0xdcc4c7890d123a))) (q (q (w 0xb6c1798df30aaa 0xa4436d85130a5e 0x350c6f789210692 0x26bc05482ad0042) (w 0x2f4a1b9ce4d03ea 0x118c5da48cd80ba 0xf0c07f8c4d096a 0x12e426084cf0062)) (q (w 0x26bc2ae81f506e6 0x2a433282ad0152 0x37ca054c0a90cd2 0xa447268d4306b2) (w 0x2a40fa814d188e 0xab62e78dfc8523 0x8c416d8c531bf9 0x7d414882ad199a)))) (q (q (q (w 0xa460058cb28463 0x12ca1b9c0210152 0x2a41b982ad0bbe 0x8c426784c10972) (w 0x11f414889ea855b 0x8c426782ad0176 0x8c633780210152 0x5560a981550e25)) (q (w 0x17c156cb3d0041 0x29922e7c00b06e7 0x350c6f98625140e 0x52c4908e4d1bde) (w 0x177e0aa85cf0e26 0x1d840de82db0555 0x18941a4852f0102 0x350c6f983c30042))) (q (q (w 0x53c4908e4d1bde 0xc4267855d00be 0x1c4c25c81f50982 0x12e426080310f16) (w 0x7d411881550bbe 0x556333814f8152 0x8c62fa85f9119d 0x554054837302b5)) (q (w 0xdce12d80208557 0xf0e45185f9112d 0x37bc55184550b05 0x4cc0188dfd1242) (w 0x7d40aa80bb189a 0x160e05482ab0166 0x163a2efc1bf1531 0x2a140108c45045e)))))) (q (q (q (q (q (w 0x2cc05d8583096e 0x2a44d782ab0016 0x1a420aac155029e 0x552155c06100b2) (w 0x19ac0a7c14f0cca 0x1c4c1558aa282ab 0x188c16d895a8557 0x2cc05d862105aa)) (q (w 0xc426082ab0172 0x15dc0a780a903ea 0xa44666415582aa 0x7d401081550152) (w 0x12de3228d1e8557 0xaac05c80bb12d2 0x15dc0a780a902aa 0x2ee1f985108153))) (q (q (w 0x2a40c781f51a85 0x1f8c0cb879a8153 0x22412d414f8342 0x65e0548d7e82ab) (w 0x1bcc1c18a010659 0x9412e41a18e02 0x1c334866d1736 0x7dc6b642ab83ee)) (q (w 0x160e0c387c283ef 0x1c602847b152d 0x2a1c62d8a8288f7 0x1e2e0f38ca48c8b) (w 0x1f9c43e852515ed 0x3824577497b918a 0x2fbc0e78c06931f 0x25ea4c9c3b9109e)))) (q (q (q (w 0x205c653497b9b76 0x16960f385a4902f 0x2b7a4f3ca3514e1 0x258c69649eb81c6) (w 0x282626487c29403 0x6460c8819b0f21 0x66e0e481d319c1 0x34ea513c5b507a5)) (q (w 0x79c6084a35996a 0x18e418c866094cb 0x29fe58e8b150b6a 0x2a0e24584970c41) (w 0xe4c1c883211481 0x2a1e48a83ac950b 0x222a54bc3510ff5 0x2c4e43e8aef8bee))) (q (q (w 0x225a5a2ca5d10b9 0x2ed64528b7f8bee 0x32bc5ddc5f3124d 0x301617487ce97a7) (w 0xa601480250969 0x311e49685f711ad 0x1fd2415c5dd1055 0xd443f387eb1902)) (q (w 0x1af437789f1065e 0x23ea629ccc119f6 0x316e49688d71a7e 0x24412e859d1505) (w 0x2f945124c7397f6 0x3206503838305b6 0xa2c541859d1949 0x87437d8c81176a))))) (q (q (q (q (w 0x31a467d8c530d76 0x144c0108c730016 0x2a9c1d585610932 0x19ac25980e3160e) (w 0x122c2588c65088a 0x16762b5866318ba 0x31ce0c581810f21 0x165c1858dcb0b09)) (q (w 0xa2c6958a83144a 0x2b7407c8c73176a 0x158424c866b0b3a 0x12cc5838aa70756) (w 0x3194222848b0962 0x311c331856b18ba 0x2f4c4bd428b8cc6 0x316c67d86bd0f06))) (q (q (w 0x1f0c41587c68757 0x165e0be8cff0f9e 0x16765e98caf119d 0x8744e0428b8516) (w 0x19ac5898c530042 0x198c2228add188e 0x25ee2fb87f49057 0xccc2cb8c538fce)) (q (w 0xa2c07f882b0756 0x2c1c25980e31626 0x31942b58c5d0916 0xa2e33586630a26) (w 0x2b3446585f71221 0x2a8a199c28b0a8e 0xf44258861d0b3e 0x2f4c46543ab87b6)))) (q (q (q (w 0xccc14583ab06a6 0xcce2fb887c8517 0xeae4a487370e2d 0x23ca2b5c5ef1221) (w 0x31dc6ff45979906 0x24462fb88f29057 0x2d5e6f88b570f91 0x20aa5e9cc7d11f9)) (q (w 0x2312415c6630516 0x240262dc8c71b3a 0x316c4888d3f1b3a 0x154c24584b301c6) (w 0xa2c3318513080e 0x244667788c68aa7 0x240462dc18f1149 0x319648885f718bb))) (q (q (w 0x1f222a9c28b0aa6 0x3784640c89d030e 0x101c54181589907 0x16140068b6b0f0a) (w 0x30e410c800f0012 0x6a466a8aa1081a 0x5663318e0116f2 0x2a0e0c78b0d1645)) (q (w 0x235c47d88ad07d6 0x5642a98909125a 0xa2c2ab85131056 0x19ac589859d0cc6) (w 0xa2e2b48dfe82b3 0xa2a2a9c1810fd5 0x5660ac84910cc6 0x2fca145c07b1321))))))) (q (q (q (q (q (q (w 0x39c4a1456985d2 0x3514479482b99a6 0x2c2e2e08b0a9287 0x1e7a3bbc0b50eed) (w 0x1fb23cfc8970316 0x1bae375889d0302 0x2c8e46385f71201 0x1a5a5bcc9cb02e5)) (q (w 0x5fc00842ed85da 0x32ce0bd8390994f 0x26fa661c1450659 0x25cc45344db89b6) (w 0x3336150838692e7 0x1f9a61fcc3f11ad 0x2d543fa4cd796aa 0xfae2808cd707d6))) (q (q (w 0x2cf2042c1fb0109 0x33be0a681490396 0x16a268fc1f11aa9 0xc7a1dfc3bf03f6) (w 0x12445834d3f834a 0x63c4834d418916 0x36ee0c788669aab 0x321a4b3c96705a9)) (q (w 0x2c1e0ac8b071a82 0x24aa53cca7911a9 0x350646a8c878bee 0x1dbe6738a690edd) (w 0x29a61a98cfd1721 0x1412584c4171611 0xb12584cb09161a 0x1b14374817704aa)))) (q (q (q (w 0x315408081ca84ab 0x9b45244b0d85b2 0x7e45fe82d905b6 0x16d42f28d269493) (w 0x312262ac99b1aea 0x27c42824c49804a 0x2c1e5458b0699cf 0x270a67ec1e7198d)) (q (w 0x17041898a2f0b82 0x18824e1c2f503b6 0x273c253496792ce 0x96612c8020939f) (w 0x28be12d80270405 0x349e189830d185d 0x36a612b8da904b5 0x235c462845519ad))) (q (q (w 0x25246a548c39186 0x1ec0bb4d4b82e6 0x377616d8d769b9f 0x34226f8c0291325) (w 0x37ee58e8da50566 0x29a2033c06702d1 0xacc18c4a698a72 0x25e44a08bac9bff)) (q (w 0x381e37d8bb09c07 0x38261c182db1c41 0x386604285750781 0x2d7250ec1011439) (w 0x16fc54f4b5d8206 0x5ba54fc6610cbe 0x4d40ba424f849e 0x34561428d149c47))))) (q (q (q (q (w 0x2c72717c47115bd 0x27c0b94e318c6a 0x2c0204fc0e50226 0xe4c072c3110616) (w 0x5ec0c187f91066 0x4aa71ec18f1152 0x6243e94e3f927a 0x17cc4694e3d9c7a)) (q (w 0x11144978e4b886a 0x1eba727ce3d120a 0x393e3e98e4f030a 0x15bc1a9817f0ff1) (w 0x111456687af09d2 0x24140bd8917087e 0xe4a274ce4f1c7a 0x392c3d74e5182f6))) (q (q (w 0xe441b687f902fe 0x24140bd8e5101ca 0x13a44978e4f1c7a 0x13a40c588a889d3) (w 0x2d043fc4e4b8f5e 0x38f448289170302 0x38f672584e91152 0x22a471e81870fa5)) (q (w 0x1a8461544e989d2 0x200444d4e3d8d7e 0x393e0c287be9c97 0x28e2729c3af1471) (w 0xd9c68a4e5584a6 0x18944e98a9c9a2b 0x7e42d44a9d9a36 0xbe0178a389a37)))) (q (q (q (w 0x302272bc9cf02f1 0x302272cc275026a 0x27242524e5b84ea 0x397e39680a49cbb) (w 0x302a730c4550a0d 0x1cdc28349e793ce 0xc5c1878d329cc7 0x39966d48020862f)) (q (w 0x14c2517ca2f04ad 0x82298c4c70e16 0x7e4010470b940a 0x39a604580209ccf) (w 0x262a735c6671119 0x21724c5c68d0ca6 0xcba736c7bf01d6 0x2d1211cc2410472))) (q (q (w 0x9d453642418542 0x15340d5856e968b 0x34de21f8d369cdf 0x170431785751629) (w 0x324431a8d988c5f 0x398c4bc4b158bca 0x17944cd4d99828a 0x2c7431b862f1a6a)) (q (w 0x2c74718858b09ee 0x39c622a85029a6b 0x39ce47f85f51201 0x39d638089a70aca) (w 0x39d473bc3831a85 0x34d421b843312fe 0xdd44704e798682 0xdde33383769cf7)))))) (q (q (q (q (q (w 0xddc0f08db309ed 0x34d473c82db1cf6 0x220c3c987ec86ef 0xd1c6f94e79913a) (w 0xb6c6f78e771a86 0x18d4333865f1cea 0x10cc4bf81e109ee 0x2bca73ac8e1086e)) (q (w 0x10bc27b85510c6a 0xddc73a8d571cef 0x18d455743779a6a 0x7761bb81dd09ee) (w 0x197a1bbcd4b1101 0xdda6a5c637055e 0x1b14333837799f6 0x15ca73ac5650e9a))) (q (q (w 0x220a73ec0e31522 0x285c41583470cce 0x22743f688670f92 0xc3c17e8e7d1cea) (w 0x1994579865f0916 0x18dc27b8d4b1cee 0x10cc4bf81dd03c6 0x162c29b41dd886e)) (q (w 0x1f2450b882a8a6f 0x196a2c5c89d10ce 0x39ec34482451cca 0x10cc33282af155e) (w 0x144c29b8af30cbe 0x39e41c18cda8d13 0x2f1c03a8a6e955f 0x2abc37d86bb1a72)))) (q (q (q (w 0x199c4708375189e 0x1a24585865b0cca 0xd0421b843312fe 0x2bcc32f82af05b6) (w 0x7746ab85130a6e 0x34d455181dd9a6a 0x1a260c3882a8a6f 0x167a415c9c51855)) (q (w 0x225a470cb1907a2 0x32ec1114aaf9b7a 0x13c1fe8af387e2 0xcb438b8507046a) (w 0x1da4352873b0662 0x1da60a286150ed6 0x1f9a585c1871569 0x4dc65b4bc78302))) (q (q (w 0x336e5fe80209977 0x33e269ac36116e5 0x5f43e24d4b964e 0x22626abc7e90622) (w 0x27ec3e247258e4a 0x7c0c1817d11b6 0x2a824aec95d0fd2 0xd846ab49fb82f6)) (q (w 0x27ec36683910726 0x1c940bd895d1696 0x62c6c588988e4b 0x1fa24aec7250f42) (w 0x1c943d0895d02fe 0x25740c287c492bb 0x38e2392c7250f42 0x16724aec43f06a6))))) (q (q (q (q (w 0x38c5c349fb8bc6 0x38624c80e09aaf 0x362e1ae835f0d99 0x37fe32d8dff0cc1) (w 0xa3a58bcb170589 0x11044df4e75817a 0x7a73cc23d1cef 0x7ec63a4e7b8cce)) (q (w 0x1c9409981749cfb 0x97421085a29cff 0x1b34740c5b903e2 0x2d0e1088b429d07) (w 0x163a742c1df1871 0x16d42cf8e83044a 0xf4c742858f91d2 0x3a0e47485b5163a))) (q (q (w 0xacc5d4858f1699 0x27fa2c7c8e90cae 0x3a0c2c78da51d0a 0x23a42da8e7b003e) (w 0xcfa2c7cd9511ca 0x1fa41a0826d1ace 0x1ba456183830582 0x276c326877b0e06)) (q (w 0x218c392801f1132 0x39fc19f49ff8c8e 0x96c03a82c104da 0x1b14374825703ce) (w 0xe3416d864d0ef6 0x23ac43189ff1b16 0x95c0f3825b004e 0x108447049ff803e)))) (q (q (q (w 0x2f944ff85ab0b3e 0x254456149ff84b6 0x191c392889913b6 0x359e3628cba92a3) (w 0xc2c32687c50ef6 0x218c4a8838d05b6 0x327428c8c3a8f8b 0xe340d682db11b6)) (q (w 0x191c3928aa1177a 0x25760d3895c92a3 0x237c3928d6911b6 0x5da46dcd9511ca) (w 0x269c46d8573162e 0x1dec3bc86c50dd2 0x1fa44a889db0c9a 0x19b419b88d90f8a))) (q (q (w 0x23ac32388630e4a 0x38443668c390b56 0x7c1128d9511ca 0x39ec2c78ced13fe) (w 0x163e42285751676 0x1b3633d85cb0a09 0x163a3e2ca6b184d 0xe3200fc01f0cd6)) (q (w 0xd94617458f8616 0x192460547e986ce 0x1ba407a81391a5a 0x1ce43b389cd0e7a) (w 0x25d444d473988aa 0x12ec25f8710908b 0x159c4f088008977 0x293246dc4c310c7)))))))) (q (q (q (q (q (q (q (w 0x83c009823b054a 0x4541c3809f0226 0x994176401382ee 0x27e1c2838304c2) (w 0x1af437789f10e19 0x249c446835112f2 0x2d3c281420f8cd6 0xa960c087928477)) (q (w 0x26ba176c1810fed 0x534391470d83f2 0x22c2ce48df8292 0x23ae386822904be) (w 0x1c3412e808d0b39 0x23ae47582850e46 0x254617d83051b81 0x23ae38688eb05b1))) (q (q (w 0x157a009c0130705 0x2c341d788e50992 0x97462085a700ea 0x229c0c38ca5135e) (w 0xb346e082ff0432 0x25443e888eb0596 0x33ac4d742ff9262 0x76c47582cd0cd6)) (q (w 0xc1c6e042ff85fe 0x95a17fc2ff05fa 0xbfc11288eb059a 0x157e50289ae85ff) (w 0x157c04585f711a1 0x312417f8d1d0e46 0xb4a2afc92711d6 0x157c19a85a78e1a)))) (q (q (q (w 0x94c5fa455f85fe 0x974475822905fe 0x1c8a17fc70d0abe 0x249a081c1010206) (w 0x1c36468855f8bee 0x226a475c4551341 0x14943fa45538aa6 0x6044524951925a)) (q (w 0x36ac25249758fea 0xb9443c49a1814a 0x154c42249db9122 0x13a422c48459102) (w 0x51444649ff90e6 0x378444e4a4d91ea 0x1e0c5eb832a962f 0xe344f24b4f8dde))) (q (q (w 0x2e4c65d4bf585b6 0x31064d88b109727 0x34b2675c275199e 0x3ac676c4a51392) (w 0x34b44e28bac9ad3 0x223c07588da9b17 0x365644088830f7a 0x239a20cc4190949)) (q (w 0xd0c0e84e7b92da 0x24d45d08da49cff 0xb6c17182e50fa6 0x3d473d4e83922e) (w 0xe0a73dc91701c6 0x81c10682c1064e 0xc9e2f78928840f 0x111a743c9e10945))))) (q (q (q (q (w 0x39c5084447958a 0x61c4234a1185c6 0x273c22c4ac585c6 0xb3c12b49cf81ea) (w 0xcec12f4e898452 0xb2c66f82cf0042 0x10ec0d588dc8597 0xbfc42942cf86a6)) (q (w 0xb2e1658e4090a7 0x1b1e4dd88570d8d 0x240a46ece4b1131 0x3a241654cdf9c36) (w 0x139c6d942cb8042 0x307e60f889c89cf 0x170618385c11a51 0x170416b8d230b85))) (q (q (w 0x9f41438785060e 0x1894309427d8596 0x224c71187fc850f 0x115428c83aa8b83) (w 0x184e0f08ada8b87 0x35d256dc9dd0041 0x2eda691c2fd0c66 0xbf4140863312ce)) (q (w 0x18ce0da83928503 0x130c4b3c0eb0949 0x1d7e3af8c2e976f 0x1fdc4998525041d) (w 0x83e33488f51b0e 0x7d418180c3135d 0x100e20184249b67 0x82620cc4115b1)))) (q (q (q (w 0x183433c4db39b66 0x27c43c1832d0e2e 0x25e40a286bd0dde 0x30c0e346798a32) (w 0x71e01081f50606 0x3312720c30303e9 0x46c67b4cc59946 0xad41b482d5166a)) (q (w 0x39041c9838d1b42 0x18c427b42d583ea 0x2cc0974e4b8cde 0x1a2c288849b167a) (w 0x392c3348d090c86 0x10a420f8ba1166a 0x2240468cf7195a 0x30bc3eb824514de))) (q (q (w 0x335466281f505aa 0xb567208393071a 0xb540ed81d90ebd 0x36cc01081c719aa) (w 0x169a16ac667038f 0x28a40108bc504fa 0x71c16a81f50606 0xb2e16582d684fb)) (q (w 0x71a16ac3031926 0xd74665441f8cd6 0x7cc20f8b531a0e 0xc0c51482d5191e) (w 0x71e0fa827d038e 0x158a0f9c2290041 0xb2c169427d8982 0x104c5ce81dc8597)))))) (q (q (q (q (q (w 0x107e046802085ab 0xe2a345c5891c39 0x5fc3cd4a298622 0x14da59acc730fc6) (w 0x6bc514453785ea 0x2ade17d8ab69453 0x28425a9c6671969 0x335449e4a11830e)) (q (w 0x20ee67f883a991f 0x2d0a36bc1c30dad 0x178c4c54b438afe 0x268624f89a09317) (w 0x2a2223c3a5088d 0x77c62a40a98c8e 0x111e1d4844698ab 0x22649cb0f003d))) (q (q (w 0x30e2656c3110616 0x130461d4cc58b6a 0x1ee649f87b89997 0x15ba30dc61b0961) (w 0x3a43e34d07835a 0x387653783909b67 0x82720c17f0fd5 0x17745cb41ed83da)) (q (w 0x2e5e6358cc48bbb 0x71c725c4131545 0x7d418180210186 0x7d64f48882838f) (w 0xc0e6f286290f91 0x32aa314c1371611 0x1cdc0ba49e994d6 0x1ac0b747378a06)))) (q (q (q (w 0x55c02981709d13 0x694419405382b6 0x23140a2887c82af 0x27064e080209d17) (w 0x3a366608a3d1a71 0x37860bd8c671bc1 0x5ec6f08c671901 0x34e470a81749903)) (q (w 0x3a3e02c815a9bc3 0x3a46003800b0121 0x216a6aacd551155 0xb9449849db93b6) (w 0x1122749c871114e 0x178c3a88e9587a2 0xb945d64e978c12 0x3a6e28c88d69d33))) (q (q (w 0x1ec43a686c50515 0x1f540c488d51896 0x312e07c80be8517 0x281c3f083591125) (w 0x144747816e940f 0x14e029816a80a3 0x129a747ce9b1189 0x277274dc2c71392)) (q (w 0x15e430a8e9d84da 0x21b22bcc60b0ae2 0x79c12c4e9f81ea 0xc40e3801e9d43) (w 0x22740ca87a48063 0x25fa0a7c14f0fda 0x1b5a0cac17b164e 0xcac02582338466))))) (q (q (q (q (w 0x6545ab404b865a 0xb3e22082ce832b 0x111e6388445088d 0x15347378aa91525) (w 0x2a5421a84469527 0xd4435b44478876 0x2aa60ac866e8d6f 0xa2430f86570c41)) (q (w 0x10142bb84b712d2 0x12de4b4828908e6 0x1dba30fc93d174d 0x11543ed465784ea) (w 0x25a61848d768edf 0x2a8a5d3c433135d 0x329c3994d778866 0x22843438390994f))) (q (q (w 0x39dc2a687f10302 0x39be1b584f28d0f 0x39bc6f5817f1b7d 0x2b7459a89d9164e) (w 0x222a343c54d0d0e 0x1f82737c88d0bde 0x385273bc137028a 0x5fc3fa4e159982)) (q (w 0x2cbc0b94ea38f56 0x1f9c1a38896965f 0x3a9e2788da49d4b 0x1bbc6968abd14e1) (w 0x3aa635f86a10d7a 0x3aae42e818b0f2d 0x3ab644d818b0f45 0x1f1a6d8cdb110c9)))) (q (q (q (w 0x236444d88f90cfa 0x2fa422c87de8cfb 0xec438286a891b3 0x120c14d80330192) (w 0x2ac3578113022a 0x13240bb8b3f0d7e 0x5c35781148067 0x211c0bb80330d7e)) (q (w 0x5e17484c901ce 0xcc428385d91b85 0x1af437789f10eca 0x1fac70a837708aa) (w 0xce3f082750fea 0xd6c17285d502bd 0x1a7c364876d0dee 0xb1c14f821f0412))) (q (q (w 0x1a8466183311a5a 0x1af435f86ef0eca 0x19c43ec87ef06ee 0x1fd43328e150fd6) (w 0x1f8433187f904ea 0x57e25c8caa8157 0x1ff451887ed0476 0x27c433487eb0cc6)) (q (w 0xa6e35d87430d7a 0x1e445d682bd1575 0xa6c0d981b10fc6 0xaec07180f5003e) (w 0x1bec70a86630ffa 0x1f843348d390d76 0x37721adc17b0cd6 0x12cc5d68a470c2e))))))) (q (q (q (q (q (q (w 0xa6c0d984df0fc6 0x1f8433187fd02f6 0x120e35d86fb0cd6 0xcbc4f1862317ad) (w 0x1f8c1a48bad148e 0x38543fa86630ffa 0x1bec35e87830dde 0x1f843348d390d76)) (q (w 0x2e1c3f645d98cd6 0x176430bc1b31462 0x5ec07180ff0232 0x19a43358e150cc6) (w 0x1f8c1a481a08bb3 0xa6c24181b30d5f 0x385433187fd0bb2 0x1f843348d390d86))) (q (q (w 0x1aba14dc17b0cd6 0x1f8433187fd038e 0x3a9c51844838cd6 0xcbc16d820f0ba2) (w 0x2eb452385ef1be6 0x198c3fe87e30692 0x1bbc70a87f50fd6 0x1bec35e878313e2)) (q (w 0x1f843348d390d76 0x1f7c1ad86170cd6 0x5ec3348e150cc6 0x335a107c7f90cd6) (w 0x8422b8d6b0bee 0x83410e821f130a 0x1ccc197832d052e 0x3dc1a48bb1175a)))) (q (q (q (w 0x71c24187e301f6 0xa6c018820f0576 0x1b0c37789f10df6 0x1fbc69c86bd0d76) (w 0x1fac33187fd02f6 0x19ac70a87e10fea 0x225a107c7f90cd2 0x42405f42978b06)) (q (w 0xd6e3058ba88537 0x277222bc30d18c1 0x12ca241c2890166 0x23f22c1c46509b2) (w 0x219a126c2af049a 0x3f440645d99812 0x86c65c461781f2 0x229c0c587ac8d5f))) (q (q (w 0x1e6c4ae8e4e8d93 0x1e9c4ae46f79142 0x1bdc0c3818b0f1e 0x115439c87168def) (w 0x1c5e66e825c8e0b 0x71c3b6c5ef1149 0x1db63b688a68f23 0x1e9e22a81450a0d)) (q (w 0x20343ecc1f70041 0xa1c3d947ef838e 0x340a143c7a30f62 0x161c16b82d90432) (w 0x161e0c387d485b3 0x1f42423c66b0ae9 0x2522450ca4d1616 0x1a9a523cbad1282))))) (q (q (q (q (w 0x2f2c01046a7800e 0x145f18ca4967f 0x28bc122822f1872 0x825d4c38d196a) (w 0x10d459a4bd78112 0x10d43f34be98dd6 0x31861be86eb18e6 0x82639c6ed0655)) (q (w 0x17dc3f34cb99436 0x168410c8ce09987 0xf8c10d85c699af 0xf8e04487e68437) (w 0x19da66ec5ef0fe9 0x15ba1c0c3810c0a 0x18043a44605937a 0x1d264d48bac8c03))) (q (q (w 0x26f63d582691149 0xeb41e8861b16c9 0x2f745ce882f163a 0x161460d461b99aa) (w 0xac5b745859a0a 0x1dd660381ff0eea 0x188269cc4030759 0x18c4259865f0eee)) (q (w 0x2e742bb8a6708ca 0xee46098d388eef 0xda41b6800e9827 0xb468c8b9a9a73) (w 0x15d45f883c1000e 0x34666fa88fe9737 0x36a234ac8330d29 0x3a526eec24518d6)))) (q (q (q (w 0x19ac2ba859f0842 0x2d2c12d8a2f012e 0x30e420481d9044a 0x30ca6fac1c70c12) (w 0x9c0488e9100b2 0x8941af825704b6 0x30ba013c1c703be 0x393e66a8cf90b1e)) (q (w 0x8646d483370719 0x71c74ace4f1c22 0xe42013c0271bea 0x2f147274d4b9a96) (w 0x21d2757ccb5062a 0x219c3ef89df0f8a 0x236435f86a11856 0x79c03a8e0d003e))) (q (q (w 0x36a416d8119024e 0x8945e2825704b6 0x5ec6fa85ab038e 0x3abc66a8d4b034a) (w 0x71c0138e950ce2 0x2cf2013c6711bea 0x27a246cc149067a 0xa2c43a49e9899e)) (q (w 0x1f0a145c741163e 0x1f3c3db85f7163e 0x13ec338828b13d2 0x231c0f38c068517) (w 0x18942fb801f1046 0x241c48280e7153a 0x15d448088670f92 0x350460a89f49d2b)))))) (q (q (q (q (q (w 0x19c46f68747129a 0x7c25c884e982b 0x1f4c3128ccb1876 0x39526f6c51913d2) (w 0x1caa72acc070772 0x39c72a801f193a 0x37b43ea8875126a 0x3a5428c828b182a)) (q (w 0xcfc114857509f6 0xe8c6d0866b11b2 0xb6c10c8321063e 0x71c0dc8361071a) (w 0x5ec0138df50b56 0x89469340278ce2 0x16d467c8a2f071a 0x33540e38027196a))) (q (q (w 0x30ba013c6711bea 0xe4c5508b4b0432 0x305c482422999aa 0x285c65b866b0d7e) (w 0x1fb443387c9120e 0x37b42fb8de68517 0x1f3c3da87b70f8a 0x213c6a047b793d2)) (q (w 0x1154559801f0972 0x1d0449a8b9301ce 0x1edc3ea88750ff6 0xe8c042866b0516) (w 0x16ac66a81c71a4e 0x6bc50c8d3502f6 0x86411482db004e 0x21633884fb1bea)))) (q (q (q (w 0x89419085b51b51 0x9c0d781c7010a 0x2163388df50452 0x384465880891545) (w 0x9c042838d19f2 0x33543388df50452 0xe8c10b8ca4804f 0x2166d48245045e)) (q (w 0x339a145c1991105 0x25e474686bd0bae 0x5140cc89010f6f 0x19bc305820f0516) (w 0x28c403a80970372 0xd0427d87d714de 0x9c1c6839302f6 0x13ec3db420f8ce2))) (q (q (w 0x8bc0318bca8f6f 0x1d412e825b1862 0xd044808b230f6e 0x51427d86711462) (w 0x96c03a81988f6f 0xcbc2e8821d0fea 0x1d1435287350f06 0x1edc2b2874d0e86)) (q (w 0x19c45188341028a 0x25b400f45d189f6 0x21f403a80e301ea 0x18a41458e77170e) (w 0x174442d88830fc2 0x5ec27d86711462 0x83c61783690726 0x37140428e1119aa))))) (q (q (q (q (w 0x19c41c681c7004e 0x83e17487c4810b 0x28bc11780051a8d 0x21465a85b51bba) (w 0x71c338838d1b8a 0x16d45514085804e 0x30c41298a390517 0x16d46d4822709f6)) (q (w 0x21466a8d27038e 0x37c203816e8ba3 0x36bc0dc8c770892 0x37e04b80071ada) (w 0x30a442d8d9d10cd 0x7c2b9862104da 0x352427b877708da 0x19c404884290cde))) (q (q (w 0xb6c01381c709f6 0x21466a8d27062a 0x25c03a817b0aee 0xe442e8825d01be) (w 0x36a46ee8227048e 0xc546938655061a 0x71c27d85b50b7e 0x216042802719aa)) (q (w 0x2c14880510b5d 0x95c0fc892280a3 0x1e406240df8bea 0x1ec22d7c17702e6) (w 0x161e6aa85871682 0x2a4c105806b1951 0x309a105c43b18e2 0xba457245d18982)))) (q (q (q (w 0x13b2314c0e7196e 0x38e23bbc56f0876 0x1023dbc43f1516 0x286c42a484f8a66) (w 0x9543a648d993ea 0x239c439827d05ca 0x2dc43e980f901ee 0x22a428c8b95126a)) (q (w 0xd0471a893711ee 0x2cc19f86670cda 0x24bc38c8bfb17ca 0x27d449085ef1cfa) (w 0x95649480e310aa 0x5dc25280751ca5 0x1d343a186c50e4e 0x24d250bc4c104fa))) (q (q (w 0x14644738a17198a 0x24dc33688f71caa 0x24842f7892f0cce 0x24a42ba80e313ea) (w 0x21542748255044a 0x10cc497425591b2 0x95448289f50bde 0xba416242559252)) (q (w 0x17bc740892e91b3 0x15d449489f51602 0x388a50dc855044a 0x1592549cb111362) (w 0x1ebc0d889050a5e 0x39ec3e988d300f6 0x269c56c8e23199e 0xcbc43986f30d86))))))))) (q (q (q (q (q (q (q (q (w 0x96c12e821d03f2 0x4d41a8817b10aa 0x223c49b87f91242 0x2b96193892e91a7) (w 0x88c2f086d90eb5 0x8dc02180650b9a 0x2412111c1610cf6 0x24bc111852f0866)) (q (w 0x1ad404487af064e 0x1af4377832f0f06 0x21547118351026a 0x5ec49b87f900ea) (w 0x178644788d313ea 0x8dc021806515e5 0x27c40b0832f0a0a 0x259a021c6b50dde))) (q (q (w 0xc3c15c40658992 0x133c3398562846f 0x1f4c0d68905149e 0x349c0728391126a) (w 0x1fe40e3838d10e6 0xd041a483511152 0x1bbc4a68743065e 0x245c35e86bf0d76)) (q (w 0x6cc30240e590aa 0xb945ee89348db3 0x1d6e06188731d06 0x234e5c58e7b02e5) (w 0x39c4cd8cfd16f1 0x55c16d87d3063e 0x3940ef81d90fae 0x21cc42a83251716)))) (q (q (q (w 0x259e193892f038e 0x55c124899b063d 0x2bce0e381df0fae 0x7c457980e511a5) (w 0x27d44b3825d04b6 0x24bc0e3887310aa 0x1b0c5c540e5864e 0xcbc1bd86f314de)) (q (w 0x17841a883911542 0x19c419280e50ff2 0x3a0a072c92110aa 0x24840fc88730852) (w 0xe0c12e8ae510aa 0x1bb436186fb1716 0x22a41a4832f0de6 0x39642a89f501ca))) (q (q (w 0xe0c16d875b1241 0x234c490432790aa 0x71c43986c313ea 0x1bb437d83271152) (w 0x21ca193c32f0de6 0x9740fc85e191a6 0x21544fa89211716 0x264c33280508eb7)) (q (w 0x13043e988e701b2 0x12e429b8935099e 0x2c7c48285510ace 0x17dc219842f09ee) (w 0x245c49489f51242 0x1aec3a1805190aa 0x1d6e1a08a0b0eb6 0x24140288dad0ac9))))) (q (q (q (q (w 0x1782028c9f50866 0x17864fa8921038e 0x1d0c028866511ed 0x1d6c45485e10d76) (w 0x24dc19283270682 0x286c490405181ca 0x24d41878da481cb 0x157425c8ca10982)) (q (w 0x178615389dc864f 0x1d6e21280631471 0x96c4b3c07513fd 0x16d46bc49ff90aa) (w 0x286e0d28b269417 0x215458f8e2f0e31 0x7e4544810c95e7 0x2c652808b00c6))) (q (q (w 0x10bc2a04b01963e 0x914123816f16e3 0x2c0438c822f0196 0x4d40a287f911ee) (w 0x245c12a888f00a2 0x27d44908b1f09d2 0x24a42f7892f10aa 0x2dc447b4255843a)) (q (w 0x914123814502de 0x245c447822f00a2 0x285a123c21d09d2 0x24d428c88e701ea) (w 0x282c43988f71caa 0x199c4ee866d126e 0x32c12380e50506 0x24a42f7892f09d2)))) (q (q (q (w 0x2c7c38c82550aea 0x91e42a89f51242 0x4dc47380f5165d 0x13a442a88f71caa) (w 0x285e49089f50aea 0x3d41938e870ba1 0x24d450b8af311ce 0x282c439844f0a5e)) (q (w 0x199c4ee80bf126e 0x13a40728283019a 0x95449485ef125e 0x27d44908b1f0e32) (w 0x33612387f910aa 0x334447813500a1 0x24bc27482470ff2 0x33610e89290bde))) (q (q (w 0xebc73d8327158d 0x25b4212887311ce 0x22c0318acf03f2 0x954066800b194a) (w 0x27d42748855122e 0x24a42f7892f1242 0x109416488e6819b 0x22c0318b0112da)) (q (w 0x24844fa8855122e 0xc27d8110848f 0x4e400e80770eb6 0x1c9c439817712ce) (w 0x1d343a18d1b0d8a 0x159c23f87af075e 0x20c427b84371766 0x13a442a8917117a)))))) (q (q (q (q (q (w 0x24bc49089f50aea 0x328407489290bde 0x91c38c809d0aba 0x27d44908b1f0fa6) (w 0x38c2b4400390aa 0x12e449a8af310e6 0x264c27c8e551a36 0x91c00188e70772)) (q (w 0x2c7c2ba80cd0fa6 0x24bc42a89f51242 0x2e5a001c9290bde 0x24d4066c38d05ea) (w 0xb6c17182e91152 0x264435f86a1058a 0x10842cf411181ce 0x130456942478b6a))) (q (q (w 0x287c47389ff04ab 0x24d4274891709ee 0x4443e98575048e 0x96c03a81e710e6) (w 0x7e458f8d6b0e32 0x24bc490885504ae 0x4464fa89290bde 0xc9c65540038006)) (q (w 0x199c07288f7126e 0x874028888f02a6 0x1d0c42688e70222 0x277443988d30d76) (w 0x2c7c38c80b30172 0x4cc27488550522 0x17bc49789210006 0x1c02001c9f51252)))) (q (q (q (w 0x3965d8805195ae 0x3222088c07b1c05 0x10cc4fa42c989ba 0xe5728003120a) (w 0x2382193c43f06a5 0x346a274c5b50866 0x20fc2ba8bb50842 0x6146e745d1838e)) (q (w 0x7e42e8825c8e33 0x229a2e8c1c7107e 0x108450147af8bde 0x338c25247d38b6a) (w 0x1f4c45584c90ca2 0x25344e68791114e 0x1efc0c281770d7e 0x226407180f705b6))) (q (q (w 0xa2425b89dd1a42 0x20fc046808b101a 0x1e6c5da85d1038e 0x20fc0fc825d038e) (w 0x20fc0fc8d8d038e 0x2245da4791838e 0x20fc3c881f904ba 0x31ac1bc4791838e)) (q (w 0x1f2c4dd87c28fa7 0x19a400147f989aa 0xd04311868c8cd3 0x20fe0d687b49063) (w 0x30e242ac66b0005 0x21ce0e38dc5110e 0x35ba443c3a509ed 0x9b4690488f8866))))) (q (q (q (q (w 0x22a62f787ce9133 0x1f4245ec54d0add 0x234e44788a99152 0x239e1a48b511759) (w 0x1a9460888510655 0x326a47bc2750dd2 0x2062482c4b91bfe 0x1f2248bc5150a2e)) (q (w 0x2b544634921831e 0x1ec40c689069253 0x1f1c26488f8925f 0x24d625284a708aa) (w 0x2e3249bc1ad0fe9 0x34da26dcd3709b6 0x1b8435649679c56 0x27d62f1868c8d5b))) (q (q (w 0x27624ffc0e711a5 0x77c0ec8ca31a7e 0x5ca50bc2f5038e 0x198c0014ad59d52) (w 0x1ed407380aa8cc7 0xd2c138832c95cb 0x370c69e817884e3 0x5da1a5c0f5028a)) (q (w 0x8a46e249cb9396 0x10d43d842298722 0x1fec0c1817f120e 0x146c219890695e7) (w 0x24c442a8455165e 0x21d407a892b0bde 0x248c42689dd11d2 0x1fec47c8af314ee)))) (q (q (q (w 0x2cc05c814902a6 0x2cdc5aa4b518266 0x19b449c88f91a1a 0x1fec0f382c70cce) (w 0x19ac00187e904ae 0x1afc4f887830d42 0x21d412d8af10d7a 0x24aa59bc3411236)) (q (w 0x28146bf4b7181be 0x2cde5b88b369717 0x1d045a88285067d 0x2cdc5c5808b011a) (w 0x1a846c782c696e3 0x21d412d8af10d7e 0x2cdc19f826d16e2 0x2340178c74966f))) (q (q (w 0x2cdc5a88b3c96e3 0x2cf661c89ae966f 0x95c0f882170cce 0x3d459b4b8b83b2) (w 0xee41b288e915e6 0x2e2c5378a3919d2 0x287c27b4b938cda 0x3d407388e90faa)) (q (w 0x17bc0c58931166e 0x21d45c980890f62 0x38cc19a88ab1a42 0x24ac0058b8b1236) (w 0x2bca5c9ca771246 0x22ac59b818b0b0e 0x33a44748bc501ea 0x2fec05e828315be))))))) (q (q (q (q (q (q (w 0x2e4c68e833f10ea 0x2e2c48d8a771246 0x161e5a8800b000e 0x1d456f8c2911d1) (w 0x352c12d8a2f02f6 0xa0c43a831b063e 0x9b41428bfb017a 0xb6c00580071236)) (q (w 0xabc06f831a94ef 0x161c53b833f1c66 0x37e4958b511716 0x19b46b58b710e81) (w 0x1a7429d40df81be 0xbec699453b81da 0x1f5414282d1060a 0x246c07a80e910ea))) (q (q (w 0x301c724428581c6 0x2343a0828511d2 0x15d412982250116 0x350406f892b0cd6) (w 0x248c7408930850b 0x129a168c5f50bde 0x23a447c84551886 0x248c001866d180e)) (q (w 0x19ac2ba892b0bea 0x1afc4e680df04a6 0xa166a0828515e2 0x2bcc497832717b5) (w 0x17bc498828502f6 0x19ac2ba82d11a66 0x224045808d0e82 0x350406f82251256)))) (q (q (q (w 0x103c5ed42859236 0x5241b280d102ce 0x352c56e42d183be 0x78c0bd82d1166a) (w 0x2cd421a8bb483c7 0x86409842fb8dd6 0x225a10cc21b0b8e 0x3374176421b978e)) (q (w 0x111417d83058302 0x1162207cb350dd6 0x1d0c36287270832 0x1b3220cc0f50e9a) (w 0xc0a2c3c9f10f06 0x171e0bd8b171066 0x19ae07589211cd9 0x1b363d4818b1145))) (q (q (w 0x2a62450c8a1114d 0xac415781710816 0x62c0c3878e91d3 0x246e06c8a988f1f) (w 0xcb2490c4551355 0x12a196c1450692 0x12e106827505ba 0x8361fa85411c09)) (q (w 0x24be53c8e8f1875 0xa4f6c9ed0661 0x1884001446f88de 0x18f6305863c8c43) (w 0x190a320c60b0c81 0x182c2ba46438c16 0x187630e80028aeb 0xa147c60b051d))))) (q (q (q (q (w 0x11a4001446588ca 0x11b6236800288d3 0x11e223ac60b08e9 0x182c23e44798c16) (w 0x11ce239800288fb 0xa4a337c60b0cdd 0x182c31f42938c16 0xa36305828c8c7f)) (q (w 0xa318c6310005 0x182c53942898512 0x14fe305853e94e7 0x2d8253bc60b1549) (w 0x20bc0014a998c16 0x2a963058b90905f 0x2e3a1d3c60b074d 0x182c4f94af18c16))) (q (q (w 0x2c5e3058d0a93e7 0x3752368c6d10005 0x182c6784b378c16 0x2d863058e0a96a3) (w 0x29822aac60b0aa9 0x182c23d4a618c16 0x51e305814688f7 0xa40bc60b102d)) (q (w 0x182c5c2415982b2 0x29e63058a7896e3 0x37ea4e1c60b1385 0x182c62a4b858c16) (w 0x147628e80029717 0x34225c7c60b1c31 0x182c6ca4b918c16 0x2e5e69180029727)))) (q (q (q (w 0xa5e3c60b1a51 0x182c41e46138c26 0xa061408002907b 0xa202c4050005) (w 0x182c30f44b7896e 0x1a9e30586a68c3f 0xa2acc5590005 0x120c00145838b06)) (q (w 0x2f6e3058e748907 0x2e6a001c61b0005 0x182c534461b8c16 0x174630585d094d3) (w 0x24ba5cdc60b17e1 0x35cc3cd460b8c16 0x25ce4b9888c925f 0x16723c6c1d90f19))) (q (q (w 0x17bc3e8428b8516 0x271c66687cf1aea 0x4ec29286b6938f 0xd1c4bd8ea48d6f) (w 0xeb24bdc27514da 0x154406e82b713ea 0x2fc602f8c0e93eb 0x9725b3ca8916cd)) (q (w 0x140ed8b670406 0x9e424e41db90de 0x76e00581db08fa 0x23e230dc1f90c35) (w 0x30e25b3c8ed0982 0x140e38ca517c6 0x14441d48478981f 0x924332840d1486)))))) (q (q (q (q (q (w 0x14ea60ac05f0016 0xb1c4c3829501e2 0x1d9c12e81e7159e 0x9d419886f10d42) (w 0x2a8c2c6821d0b12 0xfc00588291172 0x924115867100b6 0x18ea29dc6671116)) (q (w 0x305e124822b00b6 0x51460b853b10dd 0x14ee333888b1546 0x1a8465282db14c9) (w 0x51419886f1071a 0x1e44452886f04ea 0x1a14115888b0a76 0x2a8c124821d0cce))) (q (q (w 0x7cc337453b91e6 0x2c3430d453b8a76 0x10ec0134a6583f2 0x310e068816e984f) (w 0x22941728a45141e 0x18940e58091184e 0x24ac3458c6d04ba 0x168460d85ab0b72)) (q (w 0xcf447985750bb6 0x24b42f4840d066e 0x21bc3338a430822 0x8b4117833b14ca) (w 0x309e551853b0492 0xb6c172838d1149 0x19d43c3894d0c9a 0x16ac3128c4312a2)))) (q (q (q (w 0x282c61c868b1256 0x309c0f881fb0392 0x24b42088a6510de 0xcec2068a430bd2) (w 0x8b4333833d066e 0x176c479853b045e 0xcaa116caa30492 0x1ba43528c11157a)) (q (w 0x24ac208ca550ed6 0x8746528a0b03ce 0x2e1229dc275125a 0x334c6a087cf09ca) (w 0x1bb43b386fb14aa 0x22941a4832b0de2 0x113c43782750a76 0x17c60a8511182e))) (q (q (w 0x222c20685e9125a 0x19b4332822f0456 0xfdc124821d045a 0xd24589422d9546) (w 0x17dc557453b948a 0x189429d837d0ecf 0x104229dcc471a82 0x35045da886104ea)) (q (w 0x14ec6238b130bee 0x30e42d58ca503ce 0x144460b844f1416 0x176c337840d0bd2) (w 0x8b455183f7043a 0x1036124822b00be 0x1bbc19885f71b45 0x76c13a8c110dc6))))) (q (q (q (q (w 0xb6c15883ad17e2 0x1624100838d0b6e 0x8b455183f7043a 0x1994124822b00b6) (w 0x178c33f86830d0a 0x2b3c1998b7f081a 0x2c116858903ce 0x9241158aa30f22)) (q (w 0x104606e816e87ef 0x21846de8da312f5 0xc229dc37d0bee 0x27d43e18b6514b2) (w 0x218446a816f01ae 0xfdc19985f70a76 0x199402a805f045a 0x79c20686830d0a))) (q (q (w 0x15d46638acf03f2 0x2a8c124822b0b12 0x2e7447040d78016 0x178c06b85b5163a) (w 0x19fc55185750b12 0x167206bc59d081a 0x14ec5da43f78402 0x27ec5ce43338666)) (q (w 0x2fc4199865b07a6 0x1a0c332822d0562 0x162456781e70cfe 0x1cfc2d083f70016) (w 0x8ac34285751546 0x103406b85ab0492 0x16745668e9687a7 0x197415c833301ba)))) (q (q (q (w 0x79c56783f707a6 0x1cfc2cf85a10526 0x1a1433f80d70b56 0x1624115840d0cca) (w 0x8b455185750492 0x30da06bc1f30016 0x92406b822f0cce 0x1494661895081af)) (q (w 0x9243318c36845b 0x15dc14040d781ae 0x27746d54281972e 0x10a4521433381c6) (w 0x23e21e9c0d70492 0x36c3508237130e 0x2bd419587c70de2 0x226c432834704ea))) (q (q (w 0xfde44087eb11da 0x146c5d780a30ac9 0x20d448388ab0ff6 0x292051c8911232) (w 0x146c260827d13c2 0x4ec1a38b44881b 0x220c5fa889d10ce 0x2724052440d881a)) (q (w 0x1f8c13a84c1130e 0x10343f087df0fda 0x2e4a051c4550146 0x2940ed872f1afa) (w 0x12e424a8ba105b6 0xfdc05185371aea 0xc41498411029e 0x87454481f9159e)))))))) (q (q (q (q (q (q (q (w 0x1a1433286630826 0x2c2f1867f0d06 0x1ee4219805500be 0x10941d784370b12) (w 0x181c1008cc900b6 0x8bc06b8ca503ce 0x9241e986670456 0x146c6c9832e8147)) (q (w 0x37cc6f7813b068e 0x76e6a1814f1ce6 0x133c149c6ad0225 0x21bc48087cf058a) (w 0xa4c16243f79256 0x17d443687cd128a 0x12cc12080e307ee 0x125424780d902f6))) (q (q (w 0x5bc0b6875f0182 0x17d44c142938822 0xb5414981db11e6 0x79c0518691093e) (w 0x10dc3038201194a 0x16c21984250f72 0x3324002805f00aa 0x1a0c2f1822f0456)) (q (w 0xf4c33386650d0a 0x35c124821d0b12 0x17c2048bf880bf 0x28e332859680bf) (w 0x35e056815b02d9 0x11320adc9d702f1 0x38345e4898d0592 0x56c07180f50062)))) (q (q (q (w 0x2240a28bd104ea 0x96c0fc81e700ea 0x28b44d78e6f04ae 0x10242f581d90146) (w 0x198c2ba866700be 0x76e0d989fe82db 0x1a32115c6670ea5 0x32145164293927a)) (q (w 0x15d42d482d71c26 0x330428142c98cc6 0x29c216bc5130aa2 0x39bc33180a3028a) (w 0x5b434643d38cce 0x9e416b83d30682 0x19943338e6f0b3a 0x1a944f882c90146))) (q (q (w 0xebc052872f0e52 0x16842d48b810ca6 0xc422a84b90aea 0x303433180a30cce) (w 0x26ba052c9af0c8e 0x15d40528c8b0b42 0x17cc43e40a58cc6 0x21c42f9886082db)) (q (w 0x26bc603859c8593 0x2963318575014a 0x2ad216bc1830fe9 0x39e43cb43d391d6) (w 0x10260d9857287ef 0x1f7c206c37116e5 0x6740c9885d0f2e 0x5f43ef4193833e))))) (q (q (q (q (w 0x64c433854d033b 0xfdc43341938f76 0x67e435818302fe 0x63443343f78326) (w 0xfdc3ef854d089b 0x140e7008be6891f 0x36ec42e8371071e 0x1f7c2a6848f0f2e)) (q (w 0x64e0bd819307ee 0x39e46dd840d10b9 0x67c3ef43f790d6 0x6743dd419f87ee) (w 0x2d7c42e419d833e 0x67c3dd819d030e 0x494628419d82f6 0x219c2b7838f1596))) (q (q (w 0x6140c683710f76 0x64c0bd886b1d56 0x1f7a0c9c19d0f2e 0x6743cb819302fe) (w 0x1f7c0c188668327 0x10d422282c8833b 0x1f7c0ce817f0f2e 0x67e6dd885c833b)) (q (w 0x21741c58c2117c1 0x5ec0ce8b411b76 0x9440242c990d6 0x16602c80b307ef) (w 0x103642e8b411b75 0xc445f08e3f02e1 0x4840ce817b10d6 0x21ac638448f824a)))) (q (q (q (w 0x14ee42e8dbb0752 0x21ac29d8acb1b75 0x1ac247453b90ba 0xb240ce853b17ce) (w 0x1ac5f3840c891f 0x1036164819d10d6 0xde40a683f70135 0x5a40b880b3055e)) (q (w 0x21ac16785471476 0x36ec0ce819302f6 0xb2408b840d06fa 0x26c02c81668327) (w 0x6740bd831117c2 0x31c46dd4059822e 0x21740c9816790d6 0x166164840d00b2))) (q (q (w 0x16409580d902cd 0x1660ce848f02f6 0x21741888be11bb1 0x1660ce82c900b2) (w 0x672095cbe1033d 0x6720b3c86b1682 0x59c02c80390256 0x217408e838a8073)) (q (w 0xe40bd81671b76 0x140c096412b80b2 0x59c6dd885d04f2 0x4ae0bd819d0256) (w 0x4ac0bd81230715 0x59c01c8dbb10ba 0x2c9c5f0403980b2 0x6740bd8059871e)))))) (q (q (q (q (q (w 0x6346d388668247 0x2f9c1b6817100de 0x6740bd886b0246 0xe475580390f2e) (w 0x48e01c8eaa80df 0x4c4095c15717cd 0x5ec225816787ba 0x24f401c8123033a)) (q (w 0x64e037840710d6 0x64c4ae81670891 0x48c01c819d02f6 0x1bc203886b127a) (w 0x307422687968247 0xe40ce886b0246 0x4ac1c7406f80de 0x3aac0bd856f02ca))) (q (q (w 0xe43cb818d10ce 0x162091c19d00de 0x5ec7558123024a 0xe60ce806f0072) (w 0xd4c22081850f2d 0x6740bd886b0ade 0x16613c80390f76 0x1eec02c818910cd)) (q (w 0x32fc68340398072 0x38342b94059983a 0x3a44082406f81c6 0x49660e856e8247) (w 0x4ae5e8843316d1 0x4920b2cb490df9 0x5620b3c1ad10ae 0x146c62941938a72)))) (q (q (q (w 0x28fc696419d9286 0x10dc4a18b131816 0x4c407180230076 0x77c18d801f025a) (w 0x19f2011c1d90576 0x1b8439687711002 0x32743358d2d0dce 0x7c0bd802303ea)) (q (w 0x17945b540238576 0x27643328023033f 0x8e0bd81e11a6e 0xeb4648843d029d) (w 0x17940f081df0c82 0x1baa0fac17b13b2 0x7d424d82c99922 0x27642f28023033e))) (q (q (w 0x8e0bd81e11a6e 0x34dc4ec85e50591 0x8c311817b03c2 0xf646484023833e) (w 0x67e0ef853f0bca 0x1baa164cacd0c31 0x223a1bcc17b13b2 0x11145658bb50322)) (q (w 0xb241d483790866 0x784011819f0c12 0x199c0bd89d90bca 0x6461ba86ea8047) (w 0x642011c0230cc5 0x5ec0f084db06de 0x5ec0f084da8323 0x2b402942c98046))))) (q (q (q (q (w 0x2d8463b86eb00d6 0x77c346853f0936 0x153c375405382f6 0x2dac62281f500a6) (w 0x27642f286630cce 0x199401181910592 0x63c5da402382f6 0x8c4f2897f086e)) (q (w 0x259c15d817b13b2 0x5ec0f089d914ba 0x27bc02040238046 0xbd4375405382f6) (w 0x110c58a41918046 0x8c17a819112fe 0x8e0f0802300a6 0x1a3431a865315a1))) (q (q (w 0x266c72540538bca 0xdd42f280530a6e 0x646725853680a7 0x14c0c886811639) (w 0x14e0f08053127a 0xf445b14191833e 0x67c0f08550833f 0x1b0c4a441f58aea)) (q (w 0x2ed41728d2d0dce 0x2cc458980e31662 0xb262598b311286 0x2574441853512b5) (w 0x25ba1bcc9db0f7a 0xf46605876b0d8a 0x78415d876f06f2 0x188c50b86670046)))) (q (q (q (w 0xdd40fa868d00a6 0x35121bcc49f0bca 0x13044ad43dd8866 0x23cc17283dd11da) (w 0x199401183791136 0x7d43468623142e 0x7a1bcc5e506ea 0x199415d83790592)) (q (w 0x64450b86670046 0x14c0ef8641091a 0x17941ba81f50d1a 0xde65988d408593) (w 0x22441bc83d1003d 0x190424682c911f2 0xaec0fa868d0c46 0x199c332802303be))) (q (q (w 0x64402983750bca 0x14e3318053188a 0x19041d684070d19 0x17945b581e103be) (w 0x224472c87fa8323 0x9d46608c0883eb 0x220c43f8d708593 0xaec00f87e11102)) (q (w 0x7c0fa82c906eb 0x122c0c841f58576 0x7d45a884b30d1a 0xc7c0d981270232) (w 0x199c3318ca305b6 0xaec17a836f13b2 0x19942f281d903be 0x12ca0c8c0530046))))))) (q (q (q (w 0x1bec3c942c99c2e 0xb0c05586e1176a 0x2ae33182750cce 0x38c3a889550591) (w 0x26421e8b130156 0x8c0f081bd086e 0xde6333819100a6 0xb265c186af0591)) (q (w 0xb2407180ab1625 0x31143048433159a 0x7841bc84df088a 0x199c02980230bca) (w 0x76415d81df0636 0x25bc58940ab8322 0x1b8436186fb108a 0xf040f38c2b0dce))) (q (w 0xaec00f85750866 0x17945fb8c6d03ea 0x64402980230cca 0x2ac33185750cce) (w 0xab8042 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1121528813870309490),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(9,29233222134314316329596799643072931738253458063370),(11,164713615011443249617939263881648332218382),(15,14362787926),(16,174),(17,1139543208486166561),(19,72846045642423973819949147),(20,118761685377159),(23,8043712753078981705863),(24,14362820694),(25,4422025854443028421833660563685398),(28,12214255649),(30,50780788066544879878111366),(32,9187564041576979857568),(33,567608602161276519391595796357003050434577),(37,52174531574135881825911143057186021425),(38,1282437145588709876344517400990511179273355296),(40,176478126538784),(41,1139543208487002167),(44,8412728725739107000477),(47,1941675),(50,12618117929805699014681),(51,66496823744058005491163275),(52,58337054090517623562469515),(55,8523368653384993406999),(63,193138594659002634868287946758),(64,96218677125259),(66,616566985941942809087339110491),(67,113809252556943),(79,7870367244415686452791706793541649),(81,16980508762),(82,1139547611030298790),(84,1035928528602734689),(85,626472622171328380892281765943),(86,8117414157133615882380),(93,8117553796213210980506),(97,127005942538415),(98,14351864159359312551942),(99,4612122915974116999197),(102,1121528813870129336),(107,544759510679549847462585925770),(111,9150517408498885935224),(112,995394484165582994),(114,37782510927659966658904096),(129,8855405529915917942896),(132,117659959230615),(133,968382784086392978),(136,309512515798619631599745237009),(145,62266395009626398927216774),(146,8412728726288862544029),(149,15100985398),(156,1540279456911474743),(163,76473265944722270825103475),(167,1008911880117420065),(168,707150362641645626),(170,113811198918801),(171,106114483200153),(172,995415378846400626),(173,2029367048981885141006),(175,12987485177736650776608),(178,1445724207648178236),(179,9187505493131348418717),(182,113262180835386),(200,1139543209829310519),(201,8302030246898272804978),(202,123156644888609),(203,1117019163707097185),(204,53332421091342),(205,74962256293718157952106630),(206,981897978934206557),(207,132506655146185),(208,1059731987518848873676346228762),(221,4543735170973700253582035753468038),(226,203417369329699),(227,1581239),(228,91819019944070),(229,94018043199622),(230,98416089710726),(231,124804368777350),(232,14905419600110310195234),(233,92918531571846),(234,95117554827398),(235,99515601338502),(237,1013416029835419671),(238,76473745654660274002067534),(241,56523960576549355334484001),(242,194620672491619),(245,1324114368224616454),(246,12282306727),(249,12550758539),(251,113811735830663),(254,1040455772629557383),(255,69823804979453883109982342),(256,139104396050625),(257,1035927981128999046),(258,1035927981531652230),(259,6491138615640113003696900110884896),(261,626470203840308007741984841873),(262,68916852337807882366197899),(263,2535600813381616239697596120277017),(265,1338782651207984607975840436797446),(268,614090803631881119930512515220),(269,927847086824210465),(273,517276387849255355810583870719605722005521),(276,9298244486775233175712),(277,139099966374054),(278,9298086840443148673115),(279,102266125508746),(280,1687655),(281,32040223802816536584192010),(283,75264635128894884081246356),(284,1414190210337841178),(285,104580053358461655569883162),(286,1026944424863801489),(288,1116998272919207993),(291,9187564043226314301583),(293,544755278406032920444406988938),(294,8744765601171123798112),(295,71636972226331059042861204),(298,1292599620019085344),(300,11409866894),(305,123616834470152191827386402),(309,277328793864097631546246447120),(312,11585073224685896048666),(315,238053864243222),(316,14564114486),(317,11289920815357093109778),(318,12987052816778924843040),(320,9187564036076602826866),(322,1116995523670302840),(323,7505115550092362133623752429551632),(324,100617327632498),(325,16712016078),(326,837769598330101875),(327,819754100241612915),(328,11745321099),(329,9335151509363786195132),(331,927847086555775009),(333,529901812135089093925043077267),(336,1116992773347090489),(337,114859759342597481028821024),(338,1441187618846343197),(341,120408805597319),(342,11409776786),(356,4726373431238916372976269454917776),(357,102816686727334),(359,1121521666641600657),(360,56523960509000858683441290),(362,626472924403031012219519860928),(363,85769021300769),(364,8597025012095827361942),(374,1080949679992610849),(376,65288783368158364753363089),(378,139104932995265),(379,2434136759790973803798492227059736),(380,74961665921321318558793817),(381,105563585773601),(383,1080966727188471920),(384,9150666047630171045977),(385,123155772538913),(386,131951864848417),(395,9187505471138766872729),(398,1116998273120780440),(400,1116994424628682904),(403,1085492869623160989),(406,11585118278275161350194),(409,69823509827029160740732951),(421,34760233285634434651316238),(425,1026944424931295389),(429,9298280541962477576307),(441,1392782),(442,554663031953063579293235757111),(443,10552519497145680920598),(448,7708107968795989421022639869624376),(463,11584893080700599877643),(464,14794739153262386675778),(465,9298276038363789492392),(467,138555176853619),(469,3394610782212584636438),(472,12027736546106405347334),(479,1040455773166362759),(480,8523413693231168536710),(481,126457663193152),(487,15532626932808100134920),(489,36574249204354882725953561),(490,1121514518809747640),(496,455612715245090992391564951686),(497,6457063067064403083292),(501,104579684157854059468644434),(502,2028466290842674116885172300431366),(504,12175328513094859710474),(512,11843327642267988451354),(513,113813212414094),(514,8523364149785433104498),(516,8301998709604642725911),(519,12886179873),(520,66498779238556251163148428),(524,13023797680640209903648),(527,13892706439),(536,125358554341521),(547,1026944424528289937),(553,72543814313632103021019278),(555,1121502422638174368),(556,1288077325875019790),(557,3579078226248215035918),(558,12470404365078758055954),(559,14351864157160289263626),(560,12470512453668838203410),(562,118211795902578),(564,120410819158130),(566,117112149532786),(567,120410953375858),(569,118211661160562),(570,981902380739747955),(572,963886882650996851),(573,8043748803866770071667),(574,981902380672106611),(577,8523220017003292156018),(578,9297978754048064987190),(592,193520556769297),(596,8412692696942356586638),(603,968387731620257906),(605,123314123386405015691821122),(616,213862125977699),(627,1139547610023633080),(628,9187564043226314449110),(630,1121521666642092236),(633,1013416031648391321),(634,596756922814360260575678333128),(635,132506453704911),(636,9187564043226314367183),(654,1121515067424546930),(664,168796671290074395025922142542957067337753),(665,1085492869623161051),(666,9150593984536695742522),(667,1139547611097399374),(672,1026942225773822109),(673,4125806661722910743014263376384913609589063714),(680,1139536064882999453),(681,981890282352754721),(682,6863017558368448749683),(683,1135030266232520860),(684,986407080079573106),(687,16107044943),(688,68916926151810173283926151),(692,571996609764109550677863374870),(693,1876081),(697,117659959230487),(698,1859699),(699,1884387),(700,111834013960417611940257874),(701,3210003717241516040217),(704,277331515939597768003812868140),(705,968391028141899890),(706,75264524642111064458494120),(707,126035128862779262621941786),(709,4543799551110257259754182165364768),(711,106115490029721),(712,1121530462734917785),(715,16107913306),(718,1966286),(722,1044962122311188519),(723,1080965077921054895),(726,139103254085722),(727,963203791195364248659031146513),(729,931039717331005828323848421448),(736,86447494099214436525146126),(737,309519770017737215012013080598),(738,569518312424582741825109966982),(739,1008901434487865377),(743,1269899),(744,127005874872384),(748,554652147266809534891753209882),(750,37783101309056310470508573),(751,37222846517228019213326997614924824720),(752,8523229028602338467990),(755,4612122917622981591054),(758,3579064714901120925728),(765,1819515829223211086),(767,37783396492999085485940824),(768,37783101264017565484982304),(769,36574175444400737622622240),(770,8412728728487885799577),(773,343045836346250665029640582780883600605216),(777,9187564043226246914162),(779,7932964726946336424000),(781,69823362217050522825089139),(782,15235440754),(783,76171514199764864455123059),(784,1099002567986659442),(787,1292624905967648790),(788,4464359791306953932825),(790,1950154857059188758),(791,9335174030110903435433),(792,136905641074802),(793,123708011643025),(797,127005875363982),(798,1135043461982617715),(799,1135043461982355571),(801,1135041810500321395),(802,68917073721254765286047891),(811,37783396492986988307603485),(817,2072690),(820,1794162),(823,138553096355955),(828,309519770017737200168606105614),(835,1139534415615229985),(836,292766964819116057),(837,130304208887976),(839,14351864145614343323654),(840,8486466158039661658246),(841,14499438098204019736582),(842,58337533795941580274901050),(843,14315123789751604543522),(844,2312442300355490579888528234397714),(845,14942159955973048975366),(846,15089733908562725388294),(847,15089887040847405711394),(848,3449143),(849,235851754471456),(850,3547451),(851,6863013050369096867955),(855,128102769434758),(856,3514649),(857,3547417),(858,3416349),(859,940939013525403961419945697309),(860,3547421),(861,3383583),(865,3514655),(866,3547423),(867,76473745650164372365648079),(868,1080969473349779489),(869,14499591248083033849922),(870,1035933477075992609),(871,3187043),(872,1139547609419415666),(873,3186983),(875,32040223802813787805122570),(876,8412728728487886069913),(877,309521584070535900715876286496),(878,3186995),(879,66499000698578623949652111),(880,3383607),(882,157786428899360),(884,3547447),(885,123158188490785),(886,3383611),(887,3416379),(890,14020088512500852293692),(891,8892344059007815778337),(892,80273610948675),(897,3547457),(898,36574249208860685067837495),(899,15503794342),(900,3318099),(901,127005875323022),(902,16107815024),(903,14942313105852063088706),(904,15052993570294320398402),(905,126453636219014),(907,74962293209725405503021198),(908,1288072925815160849),(910,3481935),(911,3187027),(912,8043712770121613295754),(913,1080944184179867760),(914,14362001441),(915,3383639),(917,284755528881373903497283764246),(918,3514711),(921,702641815480746012),(922,3383643),(923,3394610782210772647950),(924,104878779481598909382877239),(925,3514715),(927,1044962122311065775),(928,1116972981198831736),(932,13023964301730452537376),(933,80273610948714),(935,3579078226249557434385),(936,132506453704849),(937,102266326843558),(938,1040445326933483655),(940,14905473674646081077292),(941,981898531509198990),(942,1044962122311000233),(943,8412553067759641419948),(944,37783211921949166198521888),(945,3383667),(946,3416435),(947,9150512907648506880057),(948,284758249185828961998302830642),(950,16107700288),(954,571997215260460429914624344232),(955,9187505493132220563601),(958,1121523315305160857),(959,1121523315976560841),(961,3416445),(962,1026919683100868776),(964,1544764912113598486),(965,11745189927),(966,138554639851689),(967,83572547919905),(968,15503646784),(969,11806208973589243494429),(970,544759813907237043329574289551),(975,927847086018904097),(979,12765664862997775466555),(983,131954281111616),(987,8892357587952800628889),(994,309521583664748076135027572765),(1001,623997044324473749823011897524),(1003,106115221528733),(1004,13893034119),(1005,4464634531228745654297),(1006,34759975017706602023297038),(1012,8412566580757211185309),(1015,932345737978658880),(1020,8302012232496138797080),(1023,4464634540575601393696),(1024,12618090910408166268950),(1026,819735405792378934),(1028,837749804301860922),(1030,864771402066083904),(1032,10551947485560401297437),(1034,927821796849270862),(1035,8523413677836462268531),(1036,14315123807345938333762),(1038,981864992377716826),(1039,9150666051479267893455),(1040,67706967152371988312326240),(1041,36574286156372784414244886),(1043,1044962121035858055),(1045,1445703312900284454),(1047,9187564043225643262066),(1048,1139540462861721661),(1049,106114483224733),(1051,27808651550416138681237526),(1052,1134987379708313724),(1053,86447051503473951885164656),(1054,981904029939548275),(1055,8301904116418267545624),(1057,1139547609419407541),(1059,1859771),(1061,1950089428668301334),(1062,1040449725315375251),(1063,9187564041576979849376),(1064,11744403495),(1065,131953946189936),(1066,1532018),(1067,1121521666642092239),(1068,1121523865262686420),(1073,34760196392146838866886678),(1081,9298276038363923882136),(1091,132506453663945),(1100,1040432681274695731),(1104,708174246064059604523383914583),(1108,16107372568),(1118,1139534415279685789),(1121,856730677555863171585989828686),(1126,13624533131),(1129,15100739608),(1132,11437526291493953937430),(1133,34760196392146285420027926),(1134,846816881224440323224990384150),(1135,8855279414832968810608),(1136,1044962122311319758),(1139,7708108006276379231926934898696224),(1140,66497746189357978435690640),(1143,8043649714780571410522),(1147,130872676851656352961331255),(1150,1008905284121591904),(1154,574471885158684338592804446295),(1160,1008919579114192929),(1163,117269494288334069109948482),(1165,4462657536922256616090412386558096),(1168,37783212025546253091217437),(1172,67707446353337252428595214),(1175,9150449851753615007760),(1178,846825948315481241548315213846),(1179,1013416029835837468),(1181,16108011726),(1182,15302631641),(1183,113813011112078),(1184,2629919),(1185,14631419994),(1186,9150621011629736509529),(1187,9150666047626010296409),(1188,1288079525166710806),(1189,1292568830941724704),(1190,3449209),(1191,1697892797673570336),(1193,1008908577555570715),(1194,1026940026482163865),(1195,3247018815222586720270),(1196,4464580493531178008608),(1197,4464634536726706454560),(1198,1085492869622636697),(1199,1035947773545725979),(1200,2892063),(1201,3088695),(1202,131956831944768),(1203,9335137994166655778969),(1204,1121530462734835865),(1205,74962256293719262832951494),(1206,8523422700980246069390),(1207,10551947485560669921312),(1208,86441775180671684853588023),(1209,8855301948774091194429),(1210,105563586117665),(1211,16108011627),(1212,1288079525166710798),(1214,8412692695292820635790),(1215,123158188392481),(1216,7637848342013284106256),(1218,282280554095039643588122443794),(1219,11437526296992653131814),(1220,1414163272303001629),(1221,76473745654662473696518332),(1223,9150666051479267909830),(1224,1288082823433101326),(1225,8523368657784717525126),(1226,2629947),(1227,1445688469694595114),(1228,37782510824073876493189162),(1229,136905372827879),(1230,1121523864993988761),(1231,2398346971950310670350),(1232,103371201177185291808202822),(1233,309521584070576447957808676896),(1234,963850593868234838),(1235,3514721),(1236,2892097),(1237,4612208486017445404701),(1238,1589821252104241226),(1239,1966310),(1240,2580767),(1241,1008886590141939808),(1242,1026944424931451087),(1243,1139536065151606991),(1244,9335079445721024561305),(1245,125359426797775),(1246,864770300876505137),(1247,1139536065151606984),(1248,15503646890),(1249,1121528811319795827),(1250,2629943),(1251,3568451385740205330898688794044256331059429398),(1252,2810167),(1253,2066283055127843749902),(1254,3449175),(1255,3210102802481504583694),(1256,3247018808625516986390),(1257,3088727),(1258,2547999),(1259,1292563332980850710),(1260,139101174341792),(1261,9150449853955188408377),(1262,1040432131183337622),(1263,9150593984536427307062),(1265,1121530462063755417),(1266,9150593972441799458873),(1267,287236849089221411937397956634),(1268,309521583664748077784295014425),(1269,1040449725517127703),(1270,1400651923061030938),(1272,3416411),(1273,623997043586536433429639331955),(1275,1085494517078286505),(1276,123708011643033),(1278,819754099772031030),(1279,123705259122711),(1280,13909362977973501091862),(1281,1044962120432017583),(1282,1040432130981970062),(1283,1135009371148263485),(1284,7600743172038122463310),(1285,1135044011470151851),(1286,864793938631483456),(1287,1134992875118403645),(1288,292764215570276366),(1289,132506990731433),(1290,123155772473377),(1292,102816082436235),(1293,106114214764697),(1294,972895731307700371),(1295,118211795427475),(1296,1117025214578606248),(1297,1966183),(1298,534845713757813220527819587718),(1299,75264524642109967430238414),(1300,869298093518168209),(1301,72543814295617704243101838),(1302,1966254),(1303,1035927981598785704),(1304,1135030266030686301),(1305,131956429463696),(1306,76171514199764864320585902),(1307,14631395466),(1308,981898531508961418),(1310,1292566082363932698),(1311,3039543),(1312,9298010295746184970396),(1314,37783396497499936803749944),(1315,37782289463144991978422294),(1316,4685689757393953241241532473016346),(1317,2028404386284037923462673126735878),(1318,1080983769819512859),(1319,13872496542762679066649),(1320,3088755),(1321,1116998267818156087),(1323,9298276025712023183453),(1324,4464580488031405129753),(1325,80273879416966),(1327,19647258443765338347929626),(1328,7785363769252576936051),(1329,9298028310144627318940),(1331,1085492868750631116),(1332,69823878811473873017741427),(1333,1589837195895308344),(1334,18136064262251954405949466),(1335,103915594293390),(1336,11585073225236054728730),(1337,1103499570611110003),(1338,16108011632),(1339,9298280537014675341427),(1340,9298276019114752237646),(1341,1693481561116835896),(1342,113812742193227),(1343,5050916748232006472816148891484312),(1344,83568722632727),(1345,3579082731498116751419),(1346,623996740321928747606865051800),(1347,1080980472493310064),(1348,1040449725315760270),(1349,1026944424931451080),(1350,7084252354570109820987),(1351,8412710711340798935190),(1352,1026942225505468566),(1353,4611951758295341178894),(1354,1026944424662982860),(1355,9150287690829337698363),(1356,8043753311868605218931),(1357,188022327369750),(1358,309521584070549423609117614102),(1359,75264524628593670587252920),(1360,12953493664),(1361,1884366),(1362,8523377665534265466995),(1363,123709555318944),(1364,9298154428528460415162),(1365,1360014),(1366,977398780709625990),(1367,9150512907648506642489),(1368,1292586425544015904),(1369,436899197539819542),(1371,100617461899411),(1372,3394610777814538125334),(1373,37781330205426611501801486),(1375,1121520016703504534),(1376,2066283061724913516558),(1377,11806479192865420607517),(1378,292764215704494094),(1379,3579064714900315308054),(1380,869298094524833945),(1381,1026944424662892697),(1382,132506453811412),(1383,69823878608786598065922194),(1385,157786428866592),(1386,58334913813285427608764438),(1387,235851754438688),(1388,1288061931168702486),(1389,127005875388566),(1390,85772108693537),(1391,1040449725517127830),(1392,29319845736440270149648410),(1393,262466865186225991416331452422),(1394,76471420982065823698124828),(1395,2066283061724913549334),(1396,436897544514256918),(1397,1085494518957400233),(1398,1139516820946133145),(1399,12482895930),(1400,119861197480051),(1401,1117006517511323681),(1403,14020088505352482938909),(1404,10551947470167238508569),(1405,1121530462130856089),(1406,932356186828890247),(1407,34760233285634986286137366),(1408,8523328103395422822539),(1409,9298167937122211668057),(1410,1013416031648415897),(1411,569521335145023207765188395208),(1412,3579082731498452025370),(1413,1288077326546059289),(1414,64986515114354248252702858),(1415,1288077325875019802),(1416,1414199006430904349),(1417,13825949754),(1419,9298239943588489093232),(1420,8560329705974331457736),(1421,1040455772629491847),(1422,1121530463808970968),(1423,127007485976711),(1424,116009685147786),(1425,15034073184),(1426,284755528844466903997535723542),(1427,106114214789273),(1428,1121530461929537689),(1429,1396163716999209010),(1430,73752592536779443454320793),(1431,3394610782210772647958),(1432,1040450275608510671),(1433,1288072926284955665),(1434,105563586428961),(1435,7626810007715084128178995918143544),(1436,34758794281953104350101526),(1437,15436791894),(1438,138554036240556),(1439,113813011087499),(1440,1026944420635943057),(1441,277330306866150144393750085666),(1443,1288077323928805393),(1445,106115422855328),(1446,75264524642109967228846280),(1447,126035128903319903525101618),(1448,9150688560678224183411),(1449,136905372426409),(1450,1558314196654506013),(1451,123155504037921),(1452,11806461178465904492561),(1453,127008760471591),(1454,972895730905047175),(1458,1085494518957662409),(1459,9150593986729276547159),(1460,13825916982),(1461,16175169737),(1462,11806208971389213605905),(1463,8412683685340961161351),(1464,851280397144834163),(1466,1819510327235371014),(1467,8412584596254762442891),(1468,2066283055127843782678),(1469,7084391982655930638369),(1470,15089733922307694616582),(1472,127008761258150),(1473,1040450275608019079),(1474,76171514199764863649734771),(1475,436899743537512470),(1476,1139516820744831129),(1477,9187564043223495450739),(1478,8892357587952868188320),(1479,69823362217046124174385267),(1480,1135041810433212531),(1482,5050916748228279694518374927663136),(1484,8560329705972183711912),(1485,127006881923187),(1486,1121521666105204940),(1487,13651153631026661310546),(1488,1121521666105114777),(1489,12214657078),(1490,136902150979737),(1491,15436882127),(1492,5111783787106052069563916271141039),(1493,1121523865061171353),(1494,11806479192865622130720),(1495,29319808829438023770046493),(1496,11806479192865622065184),(1497,53332152991769),(1498,13825998912),(1499,12618009843414642122777),(1500,127008760782983),(1501,16106995791),(1502,106115020071065),(1503,13872514559911175979096),(1504,5050916748228279694518374927654944),(1505,15906324646),(1506,106115422945453),(1507,9298280537012527595635),(1508,1044962122311327951),(1509,932356186829086859),(1510,188572754444353),(1511,11585037204685372932122),(1512,16107618358),(1513,554655474912249347053079101473),(1514,15436529718),(1515,13892722831),(1516,123708951150646),(1517,950359589014364275),(1518,136905372786893),(1519,113811198886033),(1521,1049465169229701254),(1522,127005338452137),(1524,113812339654689),(1525,68916852369334729495330955),(1526,5050894460773731803735194545209366),(1527,972895730300936330),(1529,571996609764109550677930729494),(1533,98416425255046),(1534,1040432681274695830),(1535,986403780874027162),(1536,788210208669253766),(1537,11806208973588706598929),(1538,684613670927802423),(1539,1040455773166624934),(1540,3209985700644520198170),(1541,111829918476942290041921591),(1543,76171219002299194923122827),(1544,11437499272096421175334),(1545,69823399137573463825432678),(1548,8855477610053501239440),(1549,1121528813870399654),(1550,1026944424931352733),(1551,8265006121920630620221),(1552,106114214731921),(1553,927843788289327131),(1554,1080966175620202523),(1556,3209985700644520198158),(1557,1396163716999208998),(1558,103916332507302),(1559,1026919682832433320),(1560,128106460790951),(1561,56826413423925238221193362),(1562,842269349062525062),(1564,138554640236716),(1565,36574286124867380446691360),(1566,1116998273120755879),(1567,9298086840439994327101),(1568,4611951758295341178902),(1569,66497856869814173953056908),(1570,1139547061341700269),(1571,16913121404),(1572,824254950485975175),(1573,64987511238522682488291475),(1574,63475689917244338323857497),(1575,8265123232005697019962),(1579,37782510941183411468107802),(1580,75264155684704447117074579),(1581,105560230600737),(1582,123158188081185),(1583,56826413423925238221193367),(1584,702604427185627164),(1585,851283146326794409),(1586,123159128309793),(1587,136902151053472),(1588,7969961829223346929810),(1589,1121528813870096557),(1590,127008761045127),(1591,127558852501670),(1592,125359426797713),(1593,1860019635412680746),(1595,123159598186640),(1596,102266997956777),(1597,139101174456504),(1598,58337017233056073467568161),(1599,9335174027362191507637),(1600,1121519463860207649),(1601,123158188458017),(1603,16643981391),(1606,1121523315976298665),(1607,16175046873),(1608,9335151509361906786461),(1609,10552501480541370187802),(1610,34760011924705551143452694),(1611,118761685573767),(1612,136355549880488),(1613,1117015863091470423),(1614,1117015867252736089),(1615,1008923974476578905),(1618,11745411211),(1619,5756041755717075517473),(1621,12987070831177367224352),(1622,8412584594056007590023),(1623,16107815019),(1624,128104850071694),(1625,12953550881),(1626,138555177181353),(1628,13893066891),(1629,1288079524898250777),(1630,1121502422637977753),(1632,119857236893723),(1633,113260167520284),(1635,130304611573926),(1637,36574286124867380379582496),(1639,1288061932712206361),(1640,11745214503),(1641,1441187618913443865),(1642,1974501),(1643,9150666051479267647654),(1644,1040455772629418127),(1645,127005942538390),(1646,10469908508),(1647,8855446079355061403737),(1648,9150666051479267508390),(1650,828762948898177171),(1653,4612203964823819755545),(1654,284752808613717738307371589654),(1655,842269348123074694),(1657,819740354534367366),(1658,1035933474257379361),(1659,1085481320455569560),(1660,8412584596256037658792),(1661,10552519480646496944150),(1663,1080949682677350433),(1664,74962256293718160435437736),(1665,8412557571359201657000),(1666,1026919682631073959),(1671,9150404784419448447030),(1672,136902151209129),(1673,6899906541816393212058),(1674,6899906537418346700947),(1675,7084207325725359611937),(1676,8486511163792654278743),(1677,1040455772025577647),(1679,1121523314097250473),(1680,1040432681274720431),(1682,986391134476779675),(1683,9187505475537685831852),(1685,123708011520153),(1686,11437499272096421175318),(1687,810742502202212376),(1688,98967590600810),(1689,1026919682631098536),(1691,9335137994166656237728),(1692,8412584596254762442899),(1693,75264524642109965081100456),(1696,16644685944),(1697,15436611648),(1700,8486322025257453633670),(1701,8412584595155720601753),(1702,968367938397724810),(1703,131956428595296),(1704,16107962464),(1705,41875225666782005104206695762565955729),(1706,1117015865776078881),(1707,680096876221169690),(1708,309519770017737215563647942678),(1709,102816082665614),(1710,10201194520),(1711,122408351372412926619615298),(1712,123315045737123898500644930),(1713,1585333595798052896),(1714,6863017558368784269427),(1715,1950108670121713689),(1716,284752808613717738307371589657),(1717,113811198918795),(1718,113811198886023),(1719,13825671192),(1720,3579078226250094272541),(1722,1121530463808970936),(1723,16175120609),(1725,828762946549137542),(1727,16644882552),(1728,1008927826391924880),(1729,563003283695091741),(1730,9298239962829606625341),(1731,1080983767806246939),(1732,123314123386407213708361757),(1733,309519768837001462063827255318),(1736,237501021913120),(1739,1950108668578209806),(1740,3357676757270472687630),(1741,4612122917621169602582),(1742,4612122917622981591062),(1743,106115490029747),(1744,12953493683),(1745,8043708243427744768027),(1746,1121528813870317752),(1748,1049465169229766826),(1752,981886985562406939),(1753,981868287690989591),(1754,66196547657538609962229900),(1755,8264983604474263158880),(1756,113643491624268673533354039),(1759,810742502202245148),(1760,1080962878159519856),(1761,111829881506892948957519927),(1762,138554640236733),(1763,1135026959979126877),(1764,3579078226248215035926),(1765,1085495066498539680),(1766,1558304301049856011),(1767,1288072926284922897),(1768,837755299107913761),(1769,869262905857409130),(1771,85771571437601),(1772,106115489800337),(1773,1288082823701569558),(1774,75264524651096823370735789),(1775,4612122917622981509137),(1776,10552519497145680920590),(1777,9150422813660022513722),(1778,85772108308513),(1779,9150512885652569923662),(1780,1117012566838542363),(1781,810742502202146832),(1783,15436562490),(1784,8523368657784717566090),(1785,15436316700),(1787,869295894763380881),(1788,34759975017706603835293718),(1790,15436824666),(1791,75264192533143952200892568),(1792,106114483200145),(1793,37782289463144991978422286),(1795,15200680102428179562528),(1796,11806956639297712128032),(1798,1040450275608486038),(1799,69823878775441777262977166),(1800,138554640228521),(1802,119859250954267),(1805,8855401009271242760281),(1806,869290946961080462),(1807,126458871267424),(1808,15503655095),(1809,1288061931168702478),(1810,8117553800061904306330),(1811,68010194907120753219731610),(1812,981868291314892833),(1814,1288079523153321998),(1815,8523382168583599734931),(1816,9335174030110903435477),(1819,1026944424796692625),(1821,963853891262038105),(1822,1292580925569687590),(1824,981870486713802769),(1825,16643981425),(1826,16644964472),(1827,131956832206944),(1830,16913318012),(1831,72844901917263208792785049),(1832,12953518113),(1834,571996610502402717420214378634),(1835,3210102802479558344718),(1836,34759827313132582266470429),(1837,34759827313132582266470426),(1838,1400667868462891030),(1839,15827824379233628250182),(1840,12765664862997775466522),(1841,1292583126337929242),(1842,128108541165738),(1843,15503646887),(1844,13892706443),(1845,139104327958586),(1847,16107651130),(1848,12765664863547799822362),(1849,15436873824),(1852,1139536065151049873),(1854,1040445325121503367),(1855,1000285777286429109445917474850),(1858,138554640236725),(1860,66497856833785376934101137),(1861,981897980947316763),(1863,9298140911124588765262),(1864,113259563843727),(1865,9150666030035837517881),(1868,96718677800160054364004384),(1869,26297162157928486757777430),(1870,1040432130981806131),(1871,1035927976699158551),(1872,11409670183),(1873,85771571511329),(1874,7600923335263932358715),(1875,9187564043226247004313),(1878,981890281547448353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226c45285d51b85 0x1d945388331068e 0x2c3c01986bd0dde 0xce660827501ea) (w 0x754071878b02b5 0x2abc50f82c900f6 0x18246368433159a 0x7c26f8021188a)) (q (w 0x6c44978cc10066 0x8c33285e503c2 0x77c18d857500a6 0x2ac4ed827503b2) (w 0x198c15d81910cce 0x2abc21b81bc82b7 0x2ac0ad8a530bee 0x2ae0c880530576))) (q (q (w 0x3a946d184010f25 0x2c4c5da815b8fce 0x8c33285f719ee 0x904331866700a6) (w 0x6c60c882bb0156 0x4ec3c983470801 0x23cc3fa88a51116 0x2ac12081b103eb)) (q (w 0x14c01186650576 0x2ae33186670322 0x2b920d8ccc114e1 0x14c33381b1068e) (w 0x6c633186650046 0x1bb437d879315c9 0x199c15d82410362 0x6c601180530322)))) (q (q (q (w 0x1f8c3df813b0c51 0x9d40d8889b1156 0x199402981910cc6 0xb263338b130363) (w 0x1d1c304894d14f5 0x313c4418de30ac6 0x6c444882c90866 0x19942f282bb0482)) (q (w 0x199c0c880530046 0x4c4070868c8363 0x7c25c8623143e 0x36e4328864d0682) (w 0x1c0c4a6803b0706 0x843a6874718da 0x10dc27b85ab0aca 0x17946228b6b0c12))) (q (q (w 0xc6c33185750046 0x21e444881d903be 0x313c15d819113b6 0x259c441866500a6) (w 0x199c0f080ab0362 0x56a055c6671626 0xaec5da87670bee 0x64402980230cca)) (q (w 0x7a070c0ab0cc6 0x1c41288e550066 0x35aa019c5750576 0x1b0c6f04071844e) (w 0x29bc53880750de6 0x8403880330682 0x38421b84291982 0x19942f280ab188a))))) (q (q (q (q (w 0x199c0c880530046 0x294c0fa40338cc6 0x14c01186650066 0xce33186670322) (w 0x2e8464782451315 0x17e40108537145e 0x7d448e82e30f9e 0x19940f081d9114a)) (q (w 0x199c0c880530046 0x179433180331336 0x194c14940238576 0x7846ee85f70a6e) (w 0x182401182bb0066 0x28ba011c0210bca 0x1932019c1d9044a 0x2ae1728053929e))) (q (q (w 0x10cc070ccf511fd 0x3a446d415b86fa 0x198c33288f10062 0x10a44868b9d0cce) (w 0x13b447f8ba10f9a 0x2a8c0ad890d0852 0x228c48e85f70a6e 0x320adc9af05ea)) (q (w 0x420d8c30b0622 0x32ca008c9b3031a 0x110456e41e186e2 0x94618189bf0606) (w 0x9443e5817d0fe1 0x15340f08c8284a3 0x5ec34341e184a2 0x17cc5434251942a)))) (q (q (q (w 0x39e421a88cb088a 0x78422085490a8a 0x1d5c2d941e184a2 0x217c4348d5f1a1e) (w 0x11d2149c94d10ea 0xaa414642c98912 0xc6e31287da8553 0x11d21bcc57511c1)) (q (w 0xdc09443d18916 0x200413a8788806f 0x37fa1eec4b904f2 0x295c48343f78c5e) (w 0x10361728382880f 0x17bc49686011201 0x112e1d4863c8887 0x1294397884b17a1))) (q (q (w 0x8b61168c46889b 0x11d650785f7187d 0x123e5a68a2706b5 0x136e5038a8d1159) (w 0x9f2281c5251ce1 0x245229dc40d1352 0x1304301453f8ad6 0x335429f454585ca)) (q (w 0x26ca2a3ce790a7f 0x19b423e454d9a2e 0x274c328447d90aa 0x1f64083454f8946) (w 0x26b42b2456b816e 0x16ce29f84f68b13 0x17a605b80870849 0x2c840e58257011d)))))) (q (q (q (q (q (w 0x2d7405b8b3f0bd7 0x17a621285e90956 0x181e4a481451cc5 0x2a7c0cbc1971ce5) (w 0x281416689af0866 0x84600806304be 0x12ac5ae85e90806 0x17aa30cc53f016e)) (q (w 0x2d7405b861900ba 0x296a02ec5e90956 0x21c05b84ab16ba 0x962043c05d016e) (w 0x21c02e8083059a 0x21e2f4808700c6 0x20c21b870b135d 0x35ec2f4806300ba))) (q (q (w 0x2dc2558b5d010e 0x3ec389405d8ad6 0x73a02ec0b700ba 0x2dc02e85a90fb2) (w 0x1840b4405d9642 0x233402e408380ae 0x17602e8b3f0042 0x1d40108b011409)) (q (w 0x25fa043c0e302ee 0x71c043817b0ade 0x3ee40b8d00810f 0x10dc2ba8a2d15f6) (w 0xf1439786c5010e 0xe94244848b094e 0xc4334847914e6 0xebc22780e308fa)))) (q (q (q (w 0x12bc05b802d020e 0x68c033408780ba 0x84045863a80cf 0x21c23b83a5078a) (w 0x17425780b7005a 0x255c03a870a810f 0x72c3a082f90152 0x75c0ea89a503a6)) (q (w 0x5a63f789b3031e 0x113c0b483091af5 0x25a424689ba82d3 0xb4083808702d2) (w 0x38c05b805d095e 0x10cc67041cb8a7e 0x73c0b481cb0e26 0x41c0438b2103a6))) (q (q (w 0x38c02e84af005a 0x1434212405d816e 0x2dc0868025005a 0x2c0c49c408780ba) (w 0x136c5038878820f 0x141fc842482d3 0x1740868025005a 0x2dc04384770752)) (q (w 0x72e5e684a2810f 0x1ef20e9c2e31b15 0x301c4d742cd8312 0x13dc23785751642) (w 0x2cfc29f808708c6 0xbe62868087095e 0x97a012c0251471 0x1c1c609425f8eb6))))) (q (q (q (q (w 0x12ac2c68b211be2 0x11be3ad8d6a878b 0x11f6432860710b5 0x7fc237c08b08dd) (w 0x11bc10241ff8aea 0x1740158bef03fe 0xbe404384ab095e 0x84045825e8057)) (q (w 0x21c01582f9095e 0xfe457e871280bb 0x2a641d480b700ba 0x301c17c84ab095e) (w 0xae2ba80870056 0x304c1ed861d1791 0x16cc4d7858d0116 0x21c015802108ca))) (q (q (w 0x7fe29f843080bb 0x12bc05b80250e25 0x119402e83c505f2 0x19a2012c0870056) (w 0x22b2015c47708f2 0x229445388790bba 0x25f202ec7e3113a 0x21e29f84ad09b2)) (q (w 0x22243d48ddf1249 0x21da102c8ff11e2 0x219c432885b1b3a 0x15dc310425f8072) (w 0xf160d2839285f3 0x71c00281050242 0x41408e83c48243 0x2dda08ec1c7000a)))) (q (q (q (w 0x1a40d844318a7e 0x4140d2811d0262 0x14fc09081c7000a 0x1a408b8ac880d3) (w 0x1a60e38005020a 0x71c0028a1b0209 0x1a62e780690862 0x30ba08bc53f088d)) (q (w 0x41a08ec53f02ae 0x48632686510c4a 0x4c629f8b9d18d1 0x22e44148dc70099) (w 0x14fc1d6443191e6 0x111e29f89b8875b 0x2552237c53f137d 0x14fc54844778a7e))) (q (q (w 0x123629f89ba88f3 0x2b3a255c53f1529 0x14fc4b544ad8a7e 0x136629f8acc895f) (w 0x13b226dc53f12f9 0x14fc56544ed8a7e 0x3e29f800e89ef 0x22006c53f0019)) (q (w 0x14fc53340098a7e 0x15ae29f8b9c8a1b 0x24f22bbc53f1719 0x14fc2a045cf8a7e) (w 0x177629f8ba08a83 0x15422f4c53f10ad 0x14fc5f545518a7e 0x186629f8b6e8bd7))))))) (q (q (q (q (q (q (w 0x1e1230ec53f12d9 0x14fc25446218a7e 0x18a629f8c708953 0x30ba31ec53f1369) (w 0x14fc68146418a7e 0x19ae29f8cf88ca7 0x158233ec53f151d 0x14fc60e45618a7e)) (q (w 0x8f629f823c8cff 0x34ca340c53f1681 0x14fc70746838a7e 0x14ce29f85328d0b) (w 0x2a2a322c53f0c89 0x14fc1a946878a7e 0xc5e29f831686a7 0x349a356c53f0ea1))) (q (q (w 0x14fc58347078a7e 0x1d4629f8d368e17 0x25723abc53f0fd1 0x14fc3af47678a7e) (w 0x1dbe29f8d048ebf 0xb52363c53f0d8d 0x14fc65642d58a7e 0xb3e29f82ce8f0b)) (q (w 0x1dd230fc53f0c3d 0x14fc6a547758a7e 0x161629f85848f0f 0x1c5a3c4c53f1a71) (w 0x14fc30247178a7e 0x1b6629f86d88c0b 0x82a3c5c53f0f6d 0x14fc427420b8a7e)))) (q (q (q (w 0x1dde29f87768f27 0x38da020c53f0081 0x14fc53447b78a7e 0xc9e29f83268f73) (w 0x221a106c53f0419 0x14fc4db47bb8a7e 0x16629f80588f97 0x59a092c53f0249)) (q (w 0x14fc0d841678a7e 0x13d629f84f48363 0x190229fc0eb11b1 0x1f6e550839318f2) (w 0x80a3f4c6b711d9 0x71c17a8cb51416 0xe441b182288fd7 0x1e9435e8e2c8453))) (q (q (w 0x28c459184370b0e 0x29b413a866911da 0xc7c08e87ed026a 0xd040e388671202) (w 0x2084338888305b6 0x95c0f38e1d00ea 0x8a463c88fd048a 0x35441c88aa10726)) (q (w 0xd8c4cd8da886c7 0x93447e8609048a 0x2a841c9822918f2 0x9360e38d510722) (w 0x272a1b1c5f511fd 0x96c12b807503ce 0x1f2407383631416 0x219c48082db062a))))) (q (q (q (q (w 0xbd4126817b038e 0x19ac2da8ba886c7 0x32d41b1838d1b8a 0x1fa21b1c1c705ea) (w 0x1bbc4f887830cd2 0x2a4c71182750d7a 0x220c3f687e980ea 0x2f143eb8a6f1212)) (q (w 0x71c43389010322 0x6461c6824d02f6 0x324a3f4c7e904b5 0x2c8c3798a890d86) (w 0x8bc197805b00c6 0x1fb409a87e9043a 0x19ac47e888306d2 0x219c48089091c22))) (q (q (w 0xd040e3824d02f6 0x16e0c88e73071a 0x23f450981f1198d 0x64402d836b18f6) (w 0x16b202dc38d1ce6 0x1d4c0f38b79028a 0x23f42c787c901ce 0xb6c0bd888318f2)) (q (w 0x8c126805b0712 0x199c0c8c1c710ce 0x9c33688ec8b5b 0x23b23f4c5ad1212) (w 0x208c0a286250cd2 0x79c3e480e716f2 0x23f43a985ab0b1e 0x71c0bd88671872)))) (q (q (q (w 0xe2416d8363120e 0x16b43c68909049a 0xe263f4888300b6 0x19a23f7ce0d1645) (w 0x219c3f7801f1cb2 0x7c35e896e8fdf 0x28c45918e0d0b0e 0xd4409a87ef11da)) (q (w 0x55c08c81270fda 0x1fa444183890642 0x219c48085ad1212 0x71c1b1824d02f6) (w 0xe8a1c4c05b05b6 0x6445108a2f0492 0x16c1b181c718f2 0x1e341d141918712))) (q (q (w 0xe240c880330cce 0x353c0e3836300b6 0x250456c405b9202 0x6460c080f5054a) (w 0x1adc66083510085 0xe6c5cf40438a4a 0x28c433a42a58732 0x55c33685db0366)) (q (w 0x16ac61c860910e6 0x1dc43c082db0c9a 0x1d8c114866b071a 0x384431282a51082) (w 0x191c42a86671182 0xe262fb88ae86c7 0x22cc01383a38866 0x21542ba866d1a76)))))) (q (q (q (q (q (w 0xbd44608e110576 0x2b1a1b1c363117e 0x20cc3ed45ad81ea 0x16b426187c08fb7) (w 0x1f943ed817b034a 0x1cbc36283951bb6 0x16b643d80f51536 0x16b43f4c43300b5)) (q (w 0x2cc40128e0c8b5b 0x15ac2b488be8fdf 0x144433483f30aea 0x181c3e08cf31166) (w 0xe5c07180250236 0x12e41dc82bb0732 0x38bc45947f18fde 0x1d40458d990df2))) (q (q (w 0xe641cb87f10c3a 0x22fc2d587c48df3 0xdbc6358dcb1182 0x1f6c16d86410fca) (w 0x9341c883931542 0xee44fb86f90866 0x22c43f78c8f0972 0xdbe58f887b0b5a)) (q (w 0x9343ed81830fc9 0xe241b7817b0866 0x1fba126c3630042 0xdbe21483638ad6) (w 0x1d9c3398cd30f81 0x1d943f288b50c1e 0x1ca429285190e06 0x3d454d88370e5e)))) (q (q (q (w 0xe641cd8397072a 0x230442a824d112a 0xe6e33688b30cce 0xb941528a510ca1) (w 0x13e425c85ab117e 0xe6c45887ef1792 0x93444a86671182 0xa9642a85750712)) (q (w 0x334c58583291655 0xca41c1439b85c6 0x1d9c45a818f161e 0x1f040c88b2b0fca) (w 0x13d2194c8950736 0x35d46d2849307b2 0xb6c17288bf1d4e 0x1ba41cd87c10652))) (q (q (w 0x2a6c39787030d8a 0x93444a849f01ea 0x11da194c2a510f6 0x22fa1cdc7ef0852) (w 0xc5a1894d0ca2 0x9bc13a82610d7e 0x2b1450889910f3a 0xe7440780750112)) (q (w 0x12e4010858d0bfa 0xe6c3e082e30fde 0xa9443d83291162 0xe7612688950712) (w 0x4cc09a824b0fc9 0x125421b8ae9037e 0x136c20185eb0922 0xee445a839d0952))))) (q (q (q (q (w 0x181c45987ef0972 0x61c1cc839701ce 0xca4458839b0f82 0x22541c482a510f6) (w 0x9361c48433049a 0xa9650d8bbd0239 0xca62a0814b02d5 0x17b2126c24d1171)) (q (w 0xe261cc83950982 0x197a1cacd5708f1 0x17d445c439d8c62 0x93612683d9916e) (w 0x136a23cc4dd0fdd 0x1862254c08d0776 0x17bc45c44f5811a 0x198c46045ad9176))) (q (q (w 0x93612685ac8bd7 0x16221cac5130729 0x17aa1cbc399072e 0xe6633488b30a32) (w 0x22541cc818f072d 0x22cc126885f038e 0xe8c45a43978cd2 0x239a1cbc8b9072e)) (q (w 0xe5c2d6415f82be 0xe661a38988872f 0x22c21d1c5cf0fdd 0x16d460388bf0712) (w 0x17bc2fb88bb115e 0x63c1cb85750e7e 0x7e445a81c7112a 0x93442f83d91082)))) (q (q (q (w 0x135426d424d9172 0x22ba1c4c3b90fde 0x17bc2fb88bb0866 0x3a72126c24d1172) (w 0x2584655439781c6 0x5cc4a0838287b3 0x16264a5817489ab 0x11622d6c2ff1119)) (q (w 0x28f40b945eb93aa 0x1efc0c2879a8bdb 0x5142f646198f1e 0x1fbc1ef8bc88ce7) (w 0x1be60808e2e87bf 0x1e3e44e8c571135 0x14423cec6631265 0x198c6e347c194c2))) (q (q (w 0x1f9626085668f8b 0x159a3f8cc7714ed 0xd444d144c38986 0x6bc5d2480f8a5e) (w 0x208e6728d649043 0x263a41bca371511 0x1a0448148418772 0x211645386c9031e)) (q (w 0x212e3f784e5103d 0x124121869b0eb1 0x19ec053801907fe 0x5cc5aa850502c2) (w 0x1aec39a86b50f06 0x93429286fb0dfa 0x167471789ae814f 0x229c4b986888487)))))))) (q (q (q (q (q (q (q (w 0x1d66332893287ff 0x213e44687f719d6 0x2c3c4688e2f11c9 0x1edc3d6817f1666) (w 0x2c4448186f30d86 0x2cc33289331b06 0x1f4444682750fee 0x4cc0a9814b109e)) (q (w 0x1edc3d6415390e2 0x33fc0c1817f1206 0x27740a948578fee 0x844d780b90166) (w 0x258c32740b98cd2 0x215c62041539656 0x2fec121485f8fee 0x21c2435c0070016))) (q (q (w 0x217c07a89af1492 0x2c5fd8c2510ae 0x229c1a48021000e 0x1b7a42fc26d111a) (w 0x16ec36fc25d0a82 0x1cfc0fc8d1b1a02 0x1f4240bc575102e 0x205c4d7486d830e)) (q (w 0x8442f8669102f 0x239427d80a31266 0x2f405c870d10d6 0x1164313875290bf) (w 0x3d403a80890d92 0x77c117825b03be 0x8442f8871051a 0x1c34005826d0cd2)))) (q (q (q (w 0x2e6a313c86b11ca 0x367c146485f875e 0x19a431381c70552 0x7e4211825c851b) (w 0x168c48f42a99a36 0x1abc2b8859303ce 0x1a840978615058e 0x1afc1d784b90eca)) (q (w 0x11644e789570d7a 0x1b64481462781ea 0x189c435c6c9031a 0x2c42278669000e) (w 0x1eb405b847111ca 0x255c2468cde8163 0x189e47287d1030a 0x2c416d886b1851))) (q (q (w 0x11ac22787ad0c4e 0x142423888e501ea 0x3a6a058c46b03fe 0x10941d7825d03ce) (w 0x3a6c1ed85a48a13 0xeb41e383b50762 0x288c38a850907e6 0x1dc3498575135e)) (q (w 0x1eb4058807500f2 0x19a4416809d03fe 0x3d4235844f0826 0x2c6126847111ca) (w 0x29d21d8c9dd135d 0x2de05b80bd13ba 0x19a444682750161 0x8433680b710e2))))) (q (q (q (q (w 0x1dfc36f85a88163 0x34b44d781e71d26 0x2c42ba86e3058e 0x9d415d80210172) (w 0x2de0718669111a 0x14441f985dd0cbd 0x2d3c3bf86230a82 0x249c16d8e93135e)) (q (w 0x24cc45383490576 0x362a1e3c88d0cca 0x9d42ba83c7108a 0x22343328933114e) (w 0x1f440c381d2878f 0x19a407180b7078e 0x2c43328933114e 0x362a05bc88d0172))) (q (q (w 0x74e17180e7030e 0x2dc05f80cb0fa2 0xa344468669114e 0x2e405886651266) (w 0x59c66f8112816f 0x1dc43d68b37030a 0x1b8412181ff0d62 0x22343348d2d0dce)) (q (w 0x34c06080b70cca 0x2fc06587d101ce 0x30605c80b1051a 0x3704688816318cd) (w 0xb6c17489310fae 0x34406587d10182 0xa3405880b9017e 0x108c12d40c1816e)))) (q (q (q (w 0x14441f9856b0962 0xf543eb8541045e 0x1f4408482e91262 0xaec05c80b10016) (w 0xb6c0608021016e 0x2b24593878882c7 0xb6c0b18243834a 0x14e436c4163816e)) (q (w 0xc0458b864e851b 0xc5412143c79262 0x3e414683c70487 0x15aa1e3c6650cd2) (w 0x264c40f85410176 0x1dc41e3810907be 0x58c69686e1135e 0x1c05b80c101c6))) (q (q (w 0x2e405885750016 0x2de15d888d0cd2 0x239407a8c410eb1 0x9d42ba89af1096) (w 0x213c3e887f7111a 0x2de33480b710ae 0x2d416982db09a9 0x26bc52481f901c6)) (q (w 0xd240108857184a 0x229c27d80a31266 0x223405b8871038e 0x8405b8871102e) (w 0x2c633480b90162 0x19f205ac84510d9 0x19b405840b781f2 0x2e656d893a8163)))))) (q (q (q (q (q (w 0x2ee6ed89b10731 0x306188830b1b81 0x16720b1c3b10041 0x13bc1a942d38162) (w 0x6864d381a0878f 0xf564728e1b158d 0x198c49986b7124d 0x11cc26f84b287b7)) (q (w 0x11621efc8e501f2 0x1eb2211c40d1282 0x28b2277c185086a 0x2de2284c8550fb6) (w 0x142445382e319a2 0x16743e889ff09de 0xb4c42a8a4d145a 0x18142e7812489df))) (q (q (w 0x13be2ce84ef0a13 0x5a1e3c3c70c09 0x2394032853f0b2a 0x109c2f484ab1262) (w 0x5dc35f86a1139a 0xf1c3e889ff030a 0x1d404487ad024a 0x16742098a2d09de)) (q (w 0x120c516401782ba 0x34c249824b05f2 0x2c213848d08da 0x19fc00b88710512) (w 0x5e2ce8125086a 0x234407484b711c9 0x23d41a4811109aa 0x2234526879d05a6)))) (q (q (q (w 0x1f440bd82d310aa 0x1eb40d688a7034e 0x19616d80170356 0x223452683490d11) (w 0x198c49988550223 0xb4c03283c790e2 0x6b445381a70fa2 0xd243ce4065802e)) (q (w 0x1942d380208907 0x1f4445383c70512 0xb4c00b81a7035a 0x196169866f002f) (w 0x1921e3c1a70a11 0xc8a032c8530ce2 0x2f413f8c79157e 0x40c0e3802113ba))) (q (q (w 0x2c0818cdb0016 0x1944998667135e 0x128c25e853084ff 0xeac30389cd07fa) (w 0x115445080e90d7e 0x1f4444688f51226 0x9fc4724323849a 0x5742ae82d30646)) (q (w 0x24cc33381c7002e 0x111c386427f80ca 0x194499827f034e 0x1f4434086c880cb) (w 0x71c4538065030e 0x9fe3b28c0a80cb 0x1ec03b85d315c5 0x370c0bc8e6100f2))))) (q (q (q (q (w 0x23d4416888d149a 0x3a4c327432381ea 0x199c0b58b1706c2 0x1d943b883230292) (w 0x1ca439386c513e2 0x152c22a81390e5e 0x13dc472893107f6 0x27425c84df09e2)) (q (w 0x19443882d311ea 0x1eb40d380cb002e 0x49446841398d02 0x4e62af81a70272) (w 0x69e25584270e19 0x15bc09287b91275 0x1c320d3c017034e 0x34c12543238cfe))) (q (q (w 0x109c246813301a7 0x1cbc46886c5168e 0x12e43ee880100f6 0x69c47283230ade) (w 0x23d400587ad030a 0x27fc3e8801705a6 0x69e03288710272 0x69e0d384350b39)) (q (w 0x2344125c7ef135d 0x2ce2191c9270bee 0x16721fec88d149a 0x211c26e89af103e) (w 0x229c17183fd0646 0x69c0bd87d1035a 0x194438813913fe 0x4a191c2d3002e)))) (q (q (q (w 0x1dc38186c50d66 0x93440087dd0e5e 0x14841f48c948027 0x28e434783af1032) (w 0x2344493807500f2 0x2d1c38c84590286 0x244c416809d0016 0xfa612682d311ea)) (q (w 0x129c4d781e710bd 0x1afc35089cd1856 0x131c25e845507d2 0x6ac3d682e30026) (w 0x69c0bd81ad114e 0x5c032887113fe 0x20b448982d311ea 0xc8c47281390fa2))) (q (q (w 0x4c33389328027 0x6b445382e307fa 0x1f444ff81a702f6 0x5c03288710272) (w 0x164c2fd401385a6 0x39aa00bc4150ba6 0x109403a80170696 0xf2420a870f11a2)) (q (w 0x147c29183e5075e 0x398440084a71266 0x244c22a85031ce2 0x1af44f887f711ea) (w 0x361c0b986bf139a 0x5e12682d30026 0x1672032c6c71275 0x137403281399326))))))) (q (q (q (q (q (q (w 0x1f42032c00b000e 0xba47498341160a 0x22341fe8a7105b6 0x1bbc15d86470cce) (w 0x4c6c381730d7a 0x19449841a785a6 0x19600b88e5034e 0x2c00384dd0271)) (q (w 0x69e2e589268273 0x2c5c4988139135d 0x149428281a70cea 0x1fdc47a80651266) (w 0x5cc35e878313e2 0x239416980131b0e 0x195c4464017802e 0x8441087871262))) (q (q (w 0x229c3d685471266 0x5ec1768cff02fe 0x4c3fb88f5002e 0x264c4d7401785a6) (w 0x2c4ff84df0b3a 0x1c00b80f511ca 0x214c169866e802f 0x582032c01710e2)) (q (w 0x16b44b98c030126 0x151c3d6802105fe 0x3a438186b90fa2 0x39c459787370e7a) (w 0x71c45382ed0fee 0x29244d7409388aa 0xbb444689730042 0x5c43881c7114e)))) (q (q (q (w 0x38c16980131b0e 0x4e600b887110a6 0x25dc5ac804f0465 0x25cc33982711806) (w 0x16b42bc8d1b09a6 0x23c08780f705fe 0x1cc421287ad036e 0x15bc36588d1086a)) (q (w 0x12e41d783c9082a 0x398440084a707ca 0x27c43b289cd0df6 0x1af435f86bb0dde) (w 0x147c291813902e6 0x1c22a80930a26 0x157447a89130016 0xbb41698d870fee))) (q (q (w 0x5c43881c7114e 0x13e12680650026 0x15d42ce8841135d 0x23e02788e509ba) (w 0x2f42a486450171 0x239400581030966 0x19400b8871009e 0x23c50e862880cb)) (q (w 0x13c472801710e2 0x6dc032856e8127 0x21c40e38013011e 0x2e2032c093002e) (w 0x287c259848d017a 0x2394081806509be 0x2c00b8871009e 0x1a62032c663009f))))) (q (q (q (q (w 0xa641aa86fb16da 0x64457384d50d76 0x21c474980f51022 0x16741ce848c811f) (w 0x3d426a82db1d26 0x229c2b7817b10e2 0xa2407b83b08127 0x1946c280210126)) (q (w 0xf7c2b781b3114e 0x13c16980131b0e 0x24e36c859c80cb 0x5fc489882d011d) (w 0x3dc0b1408f914e 0x24c04780b98512 0x13c4472823d0f5a 0x23d404e806509be))) (q (q (w 0xb4c0098d870fee 0x161c35e4065809e 0xb6c0618e92811f 0x26bc2c386fd1586) (w 0x361449987f7124e 0x103c6c388f5114e 0x144c2ce8a2d0f96 0x24e009806505a6)) (q (w 0xb6c061c0f509a9 0x40e4b4865f10e2 0x167408186310919 0x198c2e78d871b0a) (w 0xf7c453840f0126 0xb4c009804f00ca 0x1e0c1ed888c80cb 0x1af442a86ef13e2)))) (q (q (q (w 0x1eb40bf88110127 0x71c43887f711ea 0x4c02783df00ca 0x10d4386406585a6) (w 0x24c65d406580ca 0x1f4447a81c710e2 0x21c442a83fe8127 0x26141cc41039b0e)) (q (w 0x87c37782ef05d6 0x3a42bd86bd09aa 0x22344b988e51076 0x40c15d8855080a) (w 0x229c2ce89af124e 0x1943e88cff0126 0x361c3fb8913013a 0x4e02782d30026))) (q (q (w 0x229c4388e930185 0xa240808162809f 0x1d0c655879c80cb 0x337c58580938d76) (w 0x2e43e8806511ca 0x23d40e388a7031e 0x196009890305a6 0x23d405cc5190f39)) (q (w 0x239407a8903170e 0x1f4412187f68187 0x63c0c48183114e 0x4c48182d30186) (w 0x1fda061c06510e2 0x30c1808d71078a 0xb4c47a80131206 0x406472806510e2)))))) (q (q (q (q (q (w 0x2ba2081c36d0715 0x37643d6410f81ea 0xc443c4810f031a 0xc046b887f70202) (w 0x23d400989030186 0x2394032887105a6 0x229c0c7810e8203 0x624087413990e2)) (q (w 0xc0409c81010fa2 0x4c48188e50186 0x240a061c06510e2 0xb4c47a80130172) (w 0x1c6c1fd83f08173 0x1f4434e847712ee 0x3c402484b315be 0x5d428280e301ce))) (q (q (w 0x1b1439a88d102e6 0x158c3a687431612 0x240c47a882d013a 0x2e412682d30026) (w 0x194061847310e2 0x2b421581588173 0x6343d6806d05a6 0x11cc07c84b308ee)) (q (w 0x1fdc0c487d10186 0x5ec00989030306 0x3041e2406d8172 0x1f443fb806d06da) (w 0x63c0c48183114e 0x1b600989030172 0x251c056c0f90965 0x11cc009806d0972)))) (q (q (q (w 0x6246cd406d8186 0x3e433187d11266 0x23d425c84b301c6 0x30c23980131206) (w 0x24c0b940b985a6 0x2b2049c18901ce 0x2e404987d109ca 0x21c4061847300da)) (q (w 0x240c16988f500ca 0x93434d40658026 0x24e126869c80db 0x206205cc24d0741) (w 0x93438840c1849a 0x406126868e8187 0x2df2026c24d0099 0x9342c04161849a))) (q (q (w 0x69e1268d6082c7 0x292a0dbc24d08bd 0x9340624233849a 0x8f61268d88818b) (w 0x1fa121c24d0975 0x934109407f849a 0x9c612685ae8427 0x82126c24d122d)) (q (w 0x63c4534299986a 0x1c8a177c90305d7 0x187456f84731cd2 0xc8e045872285ff) (w 0x1a21a5c3250061 0x2c16840698016 0xd560e3840885a3 0x23a216ac2f505a9))))) (q (q (q (q (w 0xc9c020439d83be 0x47650d811c864f 0x162a1d0c1c71899 0x2c0f143038606) (w 0xec60e38a8483c7 0x271a1e2c1c71751 0x20f456f43c98576 0x7e465243db8fde)) (q (w 0x1a421f2c02107bf 0xfd4002849f1cd2 0x25fc37b8b3487d3 0x144409a839487e3) (w 0x37cc0108e730522 0x118c106814f1bde 0x10dc0e384330b66 0xf941f48031085e))) (q (q (w 0x26ba0a7c66d07ea 0x53e0a7802107be 0x2cf2106c1d90405 0x96c1138ca51862) (w 0xfd45448bcb0cca 0x1132113c14f0116 0x3d45e843958482 0x1a1c713848c87bf)) (q (w 0x22c1fa8291127e 0x2a843ed837a87cb 0x5ec70e83e98722 0xffe045866d0cca) (w 0x28cc229802b0a21 0x89c1fa808b0016 0x17bc64f402b8522 0x6bc2b98ac707aa)))) (q (q (q (w 0x16c015807107d2 0x19b43328bcb075e 0x53c113801f07ea 0x2b6466e43d587fe) (w 0x39bc39786c51076 0x15cc0d6844f094e 0x1a1c36c83e50a22 0x2f2c1d7893f07aa)) (q (w 0x22c1fa82910cda 0xffc0a78227003e 0xf966188c3887ab 0x53c1ea8ca500e2) (w 0xf561fa86651796 0x2f2c1f2c3e51949 0x1c41fa8665029e 0xffe2e78e2487d3))) (q (q (w 0x5ec01e8db50dd5 0x24146ff8394807b 0x150406e80670ae6 0x9d46394067803e) (w 0xe0c7378bd10df6 0x4bc04c812c81bb 0xb6c08681bb01b6 0x19c0b4805d01ba)) (q (w 0x10d40ff83ff007a 0x19b433283af127e 0x79c1f483d50cd2 0x7c45e5814f1862) (w 0x1a440058ca5095a 0x15410e8005044e 0x22c1fa829104b6 0x3a6c13a8e6e807b))))))))) (q (q (q (q (q (q (q (q (w 0x14442278bd101ea 0x79c01e802b0d0e 0x19b433483e9194a 0xebc113801f0522) (w 0xfd40458bcb127e 0x3a64495402b829e 0x24b443788a51116 0x1563c68a62807b)) (q (w 0x82015c02b0041 0x18f42b7405d94de 0x193c30682c280cf 0x16d43f8409985ca) (w 0x840fc8bde81b7 0x4364cb8bb081bb 0x2d645380b505d9 0xcc41a183450dad))) (q (q (w 0x5d435e86ef14e2 0x10041c2414f84ea 0xb8c07383fc8377 0x181c3778bce83e3) (w 0x2c3c22a82278d7a 0x15d4425801f01ea 0xa4613a82bb124e 0xe56071861d0061)) (q (w 0x223413a83fd1812 0x11c36b43d5949a 0x26bc425859c808f 0xc40f887d10aea) (w 0x223413a8a4d1812 0xfa603b81b683e3 0x8e61a782390cf5 0xb0c1facad70dcd)))) (q (q (q (w 0x2b5a1fec0e70312 0x183457043ff8312 0x2e413d81430a2e 0x1aa435586dd0202) (w 0x5405084870192 0x62408a8113079a 0x1d342b34015853a 0x194416280150d66)) (q (w 0xffc3bc86e7149e 0x133c0c480e707fa 0x235417487c2802b 0x2e655086408143) (w 0x34ba064c1010d2d 0xa9401041139542 0x20cc5938c7c822b 0x50e2ae8b5702f6))) (q (q (w 0x9ee1b683691bd5 0x25fc0a1c1431bad 0xb2405f429d8aba 0xff60c78878879b) (w 0x836117820d04b9 0x19421ffca010c9d 0x1ba43b8853f16b6 0xebc252872f0e4e)) (q (w 0xba407585750ad2 0x34b43368b128803 0x193c3128c468813 0xee420486e10ee2) (w 0x7c33282e90ad2 0x39c2ba81c70802 0x2f742b58b1c8813 0x16d45c58c38884f))))) (q (q (q (q (w 0x2f742b58da4889b 0x23142f988f488a7 0x11ce0738ae688bf 0xace22982b3084d) (w 0x11ca229c6bb02e5 0x17845fe447385d2 0x11ce13a8472890f 0x124e53889950819)) (q (w 0x1bcc4c388510661 0x27b4608449f8dce 0x97412d81e7043a 0x127c361817500ea) (w 0x9d446a8aaf112e 0x146c35144b790c2 0xb6c0f382c08977 0xd0410e838d04ae))) (q (q (w 0x1b9c3798a710662 0x393c0de44bd84ea 0x131e5018020837b 0x44a269c5190de9) (w 0x15740c4817b1902 0x44e2ae837d0b8e 0x13be0e383211bed 0x35740108bdf0f85)) (q (w 0x32cc1b48d2f042a 0x44c27781891ca2 0x44e2ae8b571bca 0x95a277c8d30f91) (w 0x122c32d84b10b36 0x10d4220870b092e 0x91426e86290eee 0xe44157837b0762)))) (q (q (q (w 0x36fa1bdc1170c66 0xdec5a5817d18c6 0xe44157811309de 0xdee08b863302f6) (w 0x1104255846f0add 0xdee0bd837b0876 0x8541b088330ea5 0x6141c8827b0726)) (q (w 0x2b7408984ef02f6 0x84089805b06f6 0x64c552893a8227 0x14e402c876706a6) (w 0x1fda0c9c4df0ade 0x17bc751427b99ba 0x9ec0bf837b8f5a 0x5ec08981930763))) (q (q (w 0x28940d88ca689ef 0x2d2c6958561016e 0x1264245843f154e 0x137c2b7819309b2) (w 0x2aa205bc17b0226 0x14cc05b843303c2 0x5ec2b784f70326 0x72205bc11309be)) (q (w 0x211c6378b991432 0x1edc6958aa9038e 0x2a9c2b084350e16 0x125c2c88219143e) (w 0x11142b786290932 0x15bc0f0844109be 0x5ec08984df016e 0x2de08980b70d02)))))) (q (q (q (q (q (w 0x64e0bd8b270225 0x44a08ec11d0041 0xda408e41b19bb2 0x820d8c1130362) (w 0x17bc48041e18c82 0x110602d80208433 0x330a24bc2d71201 0x10dc24b8b230306)) (q (w 0x9ea24bc1b1016e 0x354424b81b10306 0x820d8c0b7092e 0x21c3f740818102) (w 0x2ef408940878c3a 0x125e05b81b1142a 0x3f43c280370011 0x5ec0ca83e0806f))) (q (q (w 0x3e4034801081fb 0x2dc0d88a150226 0xdb41888bd280d3 0x3f40894195942a) (w 0x3f603480b70362 0xf5e27183d70969 0xf5c01d831101f9 0x3f603481b10226)) (q (w 0x3f409481950721 0x2dc0d8849700d2 0xda034c17b0226 0x285424b80691066) (w 0x2dc0d8811302f6 0x240068010806f 0x461db83ac8013 0x125c0bd81030011)))) (q (q (q (w 0x44c50a80370196 0x1a60c980b70362 0x1a418881570011 0x285408980370196) (w 0x2605b81b1092e 0x26a01bc2570041 0xff444140698816 0x326465880208137)) (q (w 0x3f62f78c5c816f 0x40e238814b0a21 0xb02089c4b90fdd 0x2bc41a9412985b6) (w 0x12ac092856f02b2 0xbb42f9821a82af 0x1114004811705f6 0x65600b87228327))) (q (q (w 0x2cd43b385f30d91 0x240c9879f0c32 0x6c60c587aa8327 0x64e004819318c9) (w 0xbaa160c20905ed 0x243f780e10be2 0xbb631882f885d7 0x38417585f11205)) (q (w 0x10ac21b84770fde 0x64c0048c8312fe 0x18641e38b3485d7 0x64c17582f7886a) (w 0x55401040098012 0x3842fa8c5c82ab 0x64e2f9891081c3 0xbae17987910481))))) (q (q (q (q (w 0x1932177c0fd05dd 0x62c49742f98702 0xe066108d3085f7 0xede00283bd0e41) (w 0x316c1b683690701 0xe062f988ce86d3 0x316c1b4817b0715 0xc2c7008d308717)) (q (w 0x316c1b48a290716 0xda40c487ce86d3 0xda40c687aa86d3 0x1fbc145418d85ae) (w 0x8216bc4e51756 0xb5c4d78855078a 0xb5e18a84e50da2 0x6f21b4c0270041))) (q (q (w 0xa941e28393178a 0x844e182f51042 0xc5414587ef135e 0xb5c0dec4e51756) (w 0x9c47942d78aba 0xe2e333866d125a 0x24b433284bb11e5 0x4d46c183d7897a)) (q (w 0x1fd41c5888b04ea 0x26bc1f0c021054a 0x71c437818d0aba 0x1fbc1f0859c87fb) (w 0x21bc0c6855d07fa 0x203c1eb43e1838e 0x63415287f5026a 0xb5c49581c710de)))) (q (q (q (w 0xf5e01083e10972 0x15d4493884b0701 0x222c1c580208703 0xff42ae838107ae) (w 0x28bc02f8a208703 0x8442a82a500aa 0x198c1c082d7038e 0x15648e8a230702)) (q (w 0x198c03a85e71259 0xe040c6859d010e 0xe6c02a42d780aa 0x84152819c80ab) (w 0xb5c02a88cf1612 0x63433488f3028a 0xe0442a888b0702 0x1d0c3e2856280ab))) (q (q (w 0x2154445896f0d76 0x21bc02a88e3031a 0x367216bc8f3038e 0x2154445438181ea) (w 0x1b4449683810737 0x12e4260892b062a 0x71c437818d05ae 0xb5e479805511c6)) (q (w 0x4dc4958cbd0fe9 0x371c3958b2f0982 0x21bc07a818d0cce 0x23cc16b8455038e) (w 0x1fd21c0c05511c6 0x371c28d82db15da 0x9d40a283ab1812 0xb5c22a83811116))))))) (q (q (q (q (q (q (w 0x238c07a818d11e6 0x1560e3886f00aa 0xd3416042d78cca 0x29c411c82c704fa) (w 0x1bbc3c186a10e86 0x302435e86bf0d76 0x9f613a80f5161e 0x9d46c181150fe9)) (q (w 0x24b40e3886f1116 0x90c2b342c185ae 0x6c16342d78a56 0x3d435d86e108b2) (w 0x15433682c0869b 0x97202ac0550cd2 0xa2a014cc970052 0x118c42c874b0056))) (q (q (w 0x380461c42c198d2 0x1674551828b01b6 0x150420e81028703 0x11c425883810766) (w 0x24b46c187f50582 0x19a444582750cca 0x19b401481c710de 0x327c3e784cf1256)) (q (w 0x40e25c855d00aa 0xbd45c28d4907c9 0x156425a85f3124e 0x41401588cf18d2) (w 0x15400581c7000a 0x16d41bc86688583 0x17cc2fc8927123a 0xac1608379919e)))) (q (q (q (w 0x21cc2048be28583 0x71c3328669194a 0x1f3c4378bbb000a 0xac467810300aa) (w 0xb041c0c1c71256 0x2f746a48c0e8583 0x15ac2f9892705ea 0x233c0058005038e)) (q (w 0x161c082c10056 0x141c0802b06f1 0x1b9c4d384c2800b 0xb0e16d82c30583) (w 0xde6505824704b5 0x1d40f389d71321 0x238c075825b04ae 0x71c43780550f9e))) (q (q (w 0x914161838c8703 0x140c68381045e 0x1543e788e301d6 0x21bc336888b04ea) (w 0x2ffa161c669038e 0x1d2c1f98471109a 0x233c4d78b1b06c6 0x15d400289270be6)) (q (w 0x12c21c0c2c30cd2 0xa4231820d0842 0x17c30486590b66 0x71c27c83c5145e) (w 0x270c2ba866d0cca 0x25c12d40298cd2 0x282c61c8dcb0892 0x2a8c1458b6517ba))))) (q (q (q (q (w 0x19942ba83810052 0xb0c002855d0cd2 0x249c3328872800b 0x1402a891d0be2) (w 0x17e03a89908053 0x63401485ab12b1 0x1543e7892b05d2 0x40c00281c710de)) (q (w 0x24ac08186690812 0x21bc02a87cf000a 0x10642614005838e 0x40e2d589e88053) (w 0x1f3c471818d0051 0xa60e3886f00aa 0x1d3444586c515f1 0x17f46e98cab004e))) (q (q (w 0x14479818d0aba 0x71c43780550f9e 0x1b1457c839a804f 0x19c465584310e9a) (w 0x1f3c0e3886f031a 0x288c00288f300aa 0x3722013c8e3004e 0x3ac00288f3031a)) (q (w 0x71c43780550f9e 0x9c49686671116 0x514087402791c6 0x9c1748d71002a) (w 0x23cc0c6890f1052 0x1543e788e3000a 0x9e01481c710de 0x1f3c0e3805f10dd)))) (q (q (q (w 0xdc41c6402980aa 0x1fac1018873042a 0x1d6c1dd83b91862 0x17e0e3825d04b6) (w 0x125451c81a90105 0x2a2426d8a2b0922 0x17c4d787ef0772 0x159c3a686c50052)) (q (w 0x1402a818d0aba 0x1d32014c8cf004e 0x1fd428d85631ace 0x71c437818d0052) (w 0x1447980550f9e 0x24ac2d5820e8053 0x198c001892d10e6 0x4ec2b189a7097a))) (q (q (w 0x71c43787f5033a 0x222c47980550f9e 0x9c2098aa30716 0x63401485f3124e) (w 0x1eaa013c55d000a 0x9c3ed81a90e9e 0x17cc493838b1116 0x14479855d0052)) (q (w 0x18243458a2e804f 0x19bc04280030a3a 0xbd465a838b1ba6 0x24ac47981c70bfa) (w 0x1f3c267859d0053 0x9c25c8055193e 0xa4125855d000a 0x9c25c8c9f099e)))))) (q (q (q (q (q (w 0x1402a87cf0aba 0x11c41dd874a800b 0x9e01584b3096a 0x2b4a002c0050041) (w 0xfd46964029899e 0x6340284055831a 0x2160f38bc28107 0x222a09dc18d07e9)) (q (w 0x1a3433380851822 0x256c3118625125a 0x10341a085130276 0x14452818d0106) (w 0x21621982308107 0x8209dc275058d 0x347c01041a9844a 0x85640088f8841f))) (q (q (w 0x52112c3490db5 0x5142bf847d100e 0x2c941e9854f09fe 0x34b2118c4550e56) (w 0x8c443288810582 0x92e3a48caa8463 0x22141ba815d0029 0x216a0aec85b100e)) (q (w 0xa2e17488651b92 0x1a844e680990945 0x34840104099929a 0x22046ac88928587) (w 0xe2e6fc885a8703 0x821cdc0051201 0x1b436a43ab945e 0x254c47643b383d6)))) (q (q (q (w 0x12e1bf804a8777 0x1e4442e437f9a5a 0x1bec1a6816087a7 0x9d41318bb10376) (w 0x4dc59741618692 0x273404c821484c7 0x390a10ac9cd11ba 0x2cba1ebc3010982)) (q (w 0x11540a28919049a 0x2d9c26084bf01ea 0x2ec21a5c34b13be 0x1c0c37486a506fe) (w 0x19444b18c1086ff 0x3d409d43e18b56 0xff607a8df88277 0x106674f80f51745))) (q (q (w 0x21bc45289711115 0x346c010443191e6 0x125e1a489e688fb 0x114a24cc2450c81) (w 0x382452486fb01c6 0x2242229c7ed068e 0x3a621bac85b06ea 0x17bc496405180a2)) (q (w 0x130402844a39266 0x12ae12a8dce80a3 0x1162258c3af17e5 0xd2453844bb9c7a) (w 0x12fe45588751272 0x1932261c0e31491 0x3fc74e44db9062 0xc427e87cf0c2a))))) (q (q (q (q (w 0x1ec255841b099e 0x1af43b280210e9e 0x1b3c0f286c10e3a 0x1aec3a18d630182) (w 0x145c48785151292 0x17dc2c681451612 0x8ac12280d680f7 0x25404b8257194a)) (q (w 0xe8204ac1f904ba 0x1ec07180c194c2 0x67404a87ab0e9e 0x16a458483af0a26) (w 0x104c2ba8b231a82 0x84445814503f2 0x3fc060407b8bee 0xcb416d8898812b))) (q (q (w 0x252435e86ef148e 0x2c8c6e38b088183 0x222c0a2807b01af 0x366203dc5f70826) (w 0x12cc0db844f00fa 0x12e426683ed049a 0x38c07680f10062 0x14545738c090106)) (q (w 0x2da4584827505ca 0x104c5918829121e 0x321c5da81450bee 0x1ee03d8aef0826) (w 0x2e3a03ec3490925 0x105472b419d83f2 0x3d439c8507082e 0x11540a2819d0072)))) (q (q (q (w 0x1c941f8809b1aaa 0x84209807b0012 0x26e26d84d480f7 0x34846b28ce5028d) (w 0x1dec04d414783f2 0x2d44346409b8c5a 0x292424383c10682 0xb6c04d80e30d4e)) (q (w 0x331c2d5846f028e 0x15d46a0873f1702 0x130c060409b83f2 0x19ba060c1450692) (w 0x174444581450136 0x1ec01085f70826 0x7d43b387ce828f 0x35045b48a5308e6))) (q (q (w 0x2bbc0a285f70826 0xfc20a3c07b028e 0x1ec0a3819d888a 0x2c4c0608c4680f7) (w 0x51e01087910cc6 0x35a0f2c07b0cc5 0x5140f285f70826 0x1d9c3fa40d795de)) (q (w 0x291c70189ff014e 0x198c623803d0692 0x20a45b48a53028a 0x51c06b8bb51626) (w 0x1ec2fb84130bfa 0x316c2228900807b 0x250c2fb803d07e2 0x304010403d8826)))))))) (q (q (q (q (q (q (w 0x29e089803080f7 0x23544308e9911ad 0x379a06bc89710fa 0x18ea04ac8d5012a) (w 0x254494811380ea 0x1a9a0a3c1f9118e 0x51c1e0861b1892 0x3a2c2ba802103f2)) (q (w 0x26c0104147807a 0x225c43e8e8b028e 0x108438b409b807a 0x15d40fc8d1b198e) (w 0x26e04d81478042 0xcc411082070191 0x1aec37786a10df6 0x25e42c486bd0d7e))) (q (q (w 0x32657380f101da 0x21f474584b70041 0x11dc3de41e5807a 0x2fcc07381f58852) (w 0x22443f783b90972 0x14d40e5420790b6 0x10cc01880f51106 0x276c103803108aa)) (q (w 0x26c0f2887910b6 0x39c3ea41cb8aea 0x12e44838ae908ee 0x1efc56b849e840f) (w 0x11cc25c84770f92 0x10cc2148775040e 0x2f2413c85b904ea 0x89a103c5750fde)))) (q (q (q (w 0x24ac4b8827501ea 0x51448388ab10ea 0xb942ec422788aa 0x95e4ef84c104ea) (w 0x27c5ac83451cfd 0x1dc381810100da 0x10dc3f287970e9a 0x200c07780f308b6)) (q (w 0xff46fc886710d2 0xff204fc14504ae 0x217444e81018982 0xc42198227013e) (w 0x7940e58145040e 0x8204dc66f0136 0x1d41ca409f8c76 0x25e44a4896f0397))) (q (q (w 0x21d425f86f30d86 0x72460341e5828a 0x89e04d8662840f 0xe5644b807b11ad) (w 0x1f9c7478767118d 0x1e0c46786b70b0e 0x1bf43e186ed0e6a 0x218406b86890df6)) (q (w 0x3a2c46b8349072a 0x89c01e889710fa 0x22c3ad8a0481af 0x840fb8809072b) (w 0x26c06b83b9080a 0x329414481cc8743 0x7e431680e313ba 0x220c29a8caa839b))))) (q (q (q (q (w 0x7343a6843307db 0xe84010889303ee 0xe8604d822701ae 0x7dc68d8395039d) (w 0xee42028021072b 0x242220bc09b01ae 0x1d3421989390fca 0x7dc3c880c1039a)) (q (w 0xe8420b80210062 0x30604d822701ae 0x12e4063801503e9 0x220a063c807110a) (w 0x276c06381f58866 0x21e4448889310b6 0x2ba45238908818f 0x11941208adf01c6))) (q (q (w 0x12e421485b308ee 0xe8621981450fde 0x146422789eb170d 0x1fbc25c889d0f1e) (w 0xe8421988ad028a 0x89c04d87ef018e 0x1a62063c0c101ae 0xe1c5958db90422)) (q (w 0x1c0c374894d06ae 0x1d1c29d813f0c56 0x14640878ccb0e9a 0xc4441853507da) (w 0x10cc4488807110a 0x21e4449885b13b6 0x30406b82270136 0x242408788768137)))) (q (q (q (w 0x23c4b7413f820e 0x8460a28875080e 0x146465585870e89 0xe860a289df10ce) (w 0x36744f243ed90de 0xd241f680f5148e 0x2ba209fc145027e 0x22ac44e80f50982)) (q (w 0x514219813f10ba 0x89c06380310136 0x231204dc0c101ae 0x198c01e809b028e) (w 0xee420283948183 0x23e43f288ec818f 0x31c01880d78866 0x19bc0fb81cd0e9a))) (q (q (w 0xf40608021118a 0x79c1f040c18136 0x1fbc6038bc90972 0x1b9c4d380d6818f) (w 0x15d406380311656 0x23e4172803d118a 0x30443282751136 0x35e331809b1102)) (q (w 0x12e4219856711d9 0x10cc476413f8fde 0x4fc0188051028f 0x23ec74c8701134e) (w 0x23e4060886501ae 0x26c46288811136 0x1d9c10d4051807a 0x10dc04dc2971222)))))) (q (q (q (q (w 0xf602883f1007a 0xf4010857501f5 0x21c474981f080a3 0x6ac10540c1807a) (w 0x4fe01e859c81af 0x6ae25c87ef0a69 0x16220e6c03d1cdd 0x302089c1450226)) (q (w 0x180c44140c180a2 0x7c60d5889113b6 0x1b144bc83e91291 0x9d434b85430ed6) (w 0x2b9c0e5858883ef 0xd0c0fb82e11812 0x163413481bb068a 0xd2a0e5c275028a))) (q (q (w 0x11541fe876909a2 0x21d413a89070062 0x82e72180c083ef 0x145c39a8ae31cc1) (w 0x1d0c03c807701de 0x1f9422d8df9009a 0x9e43f7803113be 0xb944f2892f1006)) (q (w 0x7c40a284130b1a 0x29e0538602809b 0x86e3cb87a50a8a 0x95c07a84a110cd) (w 0x2524071861d0062 0x1c0403a86bb134e 0x9a41c385890df6 0x7c40a2804d0436)))) (q (q (w 0x1f7c06c82f0809b 0x37e45d780e303fe 0x21c01889df08aa 0xb9415089e504f2) (w 0x38c59c421b85b6 0x89e3f7861d04f2 0x95c1fe860310cd 0x22410d82270062)) (q (w 0x7c40a2820b009a 0x4fc06085ef0042 0xb94053404d80a2 0x23d447688650a8a) (w 0x4fc01e804d11f2 0x4d80a2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1121528813870309490),(2,12952879201),(4,1761313),(6,98967590600843),(7,98967590600851),(8,1040449725651321031),(9,131956496031856),(10,20106601917395090568547027024315908121),(11,8855450546118566215735),(15,14362787926),(16,174),(17,139104395567159),(18,14161666199),(19,8080646800015688384618),(20,1292599620018634777),(21,14698537099),(23,8043712753078981705863),(24,14362820694),(25,1035930730847658157),(27,1392806),(28,12214255649),(30,9150670555078358204602),(32,1121528813467697312),(33,38094624035527350563445387791072573259206917070865),(35,32040223802813787805122575),(37,6368961373795884011951493940174897),(38,5030609577711653654454683616944160),(39,5030631850959625708466891609341978),(40,74961924193759347011412083),(41,36574286156377732552261664),(42,284758249148921950406141468694),(44,1013428127551463581),(45,123158255755360),(46,12684992654),(47,4888600521324581623594923360190606),(50,1080944732324888602),(51,1013430327178813600),(52,923325894273122440),(54,1823976541990764550),(55,8523368653384993406999),(56,113811198943371),(61,69822218154075798098108448),(62,309521584070432314625576140826),(63,23575307942155871548686342),(64,11409694859),(65,299616250035522591037837475895),(66,16175079527),(67,1040449725315358862),(71,86745039725303814443991066),(73,1841990940500246534),(74,41210429097484695157603912787048472654),(76,1042382087327481035551121268758),(77,1085480772779491361),(79,15503646862),(80,9150512885651294593079),(81,16980508762),(82,1139547611030298790),(84,1035928528602734689),(85,36574286156377732552253472),(86,972895731106128019),(88,1080984320984899696),(90,131954281152545),(91,136355549880462),(92,869290946894037152),(93,3578961116714380795926),(96,5030609575897305667280276329865248),(97,1837523629186318408),(98,1751932692922064902),(99,4685796232328693161147684136353847),(100,80076041099541893366844659886790242649859148489113614),(102,1121528813870129336),(105,4462657536921223530864991035064458),(107,9335133488915277914257),(109,5111783787106089102680146289229939),(110,127007486042257),(111,9150517408498885935224),(112,126458871152673),(114,37782510927659966658904096),(125,614090803558139171936910303347),(126,123158188138529),(128,299616249703454172812820275232),(129,576917841703399130297805307929),(131,9298276029016866521177),(132,117659959230615),(133,968382784086392978),(134,309504657079788835163043348512),(135,3579064714899308675098),(136,594277112176903336191989309465),(137,4685689757391776525440284788916256),(138,12953297049),(139,123709487816849),(142,106114952962201),(144,7626810007714493832351594782195768),(145,62266395009626398927216774),(146,1013428677307007133),(148,1396217593001820198),(149,15100985398),(152,75263565316830445381550226),(156,594269254011443333472728047642),(157,11437499287489785290790),(159,9150625511934453612730),(161,106112536551457),(163,1085487370856038490),(167,156547503082977753732427598018091509989386),(168,707150362641645626),(169,36574286084332232873795634),(170,13892927633),(171,8302016736099256500381),(172,995415378846400626),(173,139104932905062),(174,304929226564942226107381250618891893669913),(175,517287690242628605853346771535619414253600),(176,4560672553392917500983468777805583707694972960),(177,33853944816845430664527916),(178,1445724207648178236),(179,1121520016166494365),(180,1135012671697158205),(182,113262180835386),(198,7114334241),(200,3210026235240592629789),(201,1008919579114479649),(202,72543850833281343355224119),(203,1117019166458962054),(204,53332421091342),(205,74962256293718157952106630),(206,132506252214305),(207,132506655146185),(208,874040981626041832441477595162),(211,15053106169082507141192),(212,12550774955),(213,74961924220789191112073274),(216,79171951271969),(219,1751930493898776586),(221,284745856294081232413839851546),(222,9187487473234340946035),(226,203417369329699),(227,1581239),(228,91819019944070),(229,11601353052495474909730381347532284220425153222932236702318609),(230,9150625511933514039354),(231,124804368777350),(232,14905419600110310195234),(233,4612203968122623287321),(234,95117554827398),(235,99515601338502),(237,1013416029835419671),(238,76473745654660274002067534),(240,12081004712),(241,6899897531317059977249),(242,2810231493508501399291854747192895641905225760),(245,1324114368224616454),(246,12282306727),(249,12550758539),(250,1085481322132799546),(251,185596095355723900836850780346287327053759808618848288),(254,1040455772629557383),(255,14228775057),(256,139104396050625),(257,1035927981128999046),(258,623991301299582731731596001302),(259,69823804979453880693768326),(262,569508639837290073493062369414),(263,136904701427881),(264,23021416385295564674731657911215506730837109858336),(265,143617366974359995321851920390),(266,69955653855569445169670854628402978838),(268,15033311328),(273,517276387849255355810583870719605722005521),(274,309521584070535900715809177632),(276,1085473625619161248),(277,139099966374054),(278,1135020366264770651),(279,102266125508746),(280,2431034426963218461068616736891427791705415702),(281,247605841542286926641138581510),(283,75264635128894884081246356),(284,114859537981668596111482906),(285,104580053358461655569883162),(286,15052993577442286829597),(288,1116998272919207993),(289,15052993577442018517068),(291,9187564043226314301583),(293,309514329630174497402702463008),(294,14315123814493904920648),(295,71636972226331059042861204),(296,1139532212229767201),(298,1292599620019085344),(300,11409866894),(303,76170591758953645448019990),(305,3394610782210772672534),(309,277328793864097631546246447120),(312,117578587760863920963895313),(315,238053864243222),(316,14564114486),(317,16107405340),(318,11419263970625660083318307997484852527579189690392),(319,126034796857414182844719159),(320,9187564036076602826866),(322,1116995523670302840),(323,7505115550092362133623752429551632),(324,100617327632498),(325,36225235863971984632314057582285365270),(326,8302021235300099137689),(327,819754100241612915),(328,326709457901316846739336619137668313514010),(329,4694644454641154232316379653527020616353906742),(331,927847086555775009),(332,102815814008966),(333,529901812135089093925043077267),(334,9664471073),(336,1116992773347090489),(337,114859759342597481028821024),(338,106114617417881),(340,8523413689382676652207),(341,120408805597319),(342,11409776786),(345,1121528813870309557),(352,1400672816264904729),(353,127005942538418),(356,981904030141407347),(357,102816686727334),(358,837753100084658209),(359,136904298438801),(360,6899897523071393882256),(361,131956093378672),(362,9335174030109829619916),(363,1010265462141132823407740248096),(364,8597025012095827361942),(373,74961924076643762104115225),(374,9187514493733734596722),(375,131956429291553),(378,139104932995265),(379,123708951232545),(380,63145956778113885530151118148204986424),(381,74960485185565614680776737),(383,594281042256097556076757401712),(384,9150666047630171045977),(385,554663031141388825653586690108),(386,131951864848417),(395,1121498023584948377),(397,37783396492984790827851801),(398,1116998273120780440),(400,1116994424628682904),(401,72543186917134474973069424),(403,1121528813467205789),(404,66196068168295132548989075),(406,11585118278275161350194),(409,69823509827029160740732951),(422,15237402448291596337159),(425,123709890822301),(426,1013427576855863319),(429,9298280541962477576307),(433,1121523315238363340),(436,8892339555959957332059),(439,1121528813870309583),(441,1392782),(442,614085967375191324308167426106),(443,10552519497145680920598),(444,76171514199764864320790703),(445,1080949682139832336),(447,71947000857817277339220382600986361878),(448,41875103893066900871162440650368221206),(452,1040455223410811022),(453,3772978831213485594980855520165910),(459,1040432130980995095),(460,1414166021082071069),(461,15033966698),(462,8117400657879807271056),(463,11584893080700599877643),(464,337597330710339236538746142364267924865056),(465,127008425828559),(467,138555176853619),(469,126456052400296),(470,14228750536),(472,131951865495585),(473,30829084315358019092299782),(475,8523377660581765038215),(477,1008926175781453851),(479,1040455773166362759),(480,8523413693231168536710),(481,126457663193152),(482,623997044324469246772938997935),(483,123708950945945),(484,435601975798364899486815421310841001345046),(486,4422102624257213091369524367876211),(487,15532626932808100134920),(488,995415378779332723),(489,127006478434358),(490,326709458124557071363288025790395789533216),(491,74962256262186360202010711),(492,10588994101595125514272),(493,69823509831548701609443443),(494,537320987417808517285672173590),(495,131953609859095),(497,6457063067064403083292),(498,76171218862681559160684683),(501,104579684157854059468644434),(504,132504037228577),(506,170980568399904),(507,5132066196709777698117437411999896),(510,34759975017706603835482144),(511,299616552598978336931411582998),(512,69819930712773014048923673),(513,113813212414094),(516,571994493959457799185333936153),(518,11806461178467179749408),(519,12886179873),(520,66498779238556251163148428),(524,126456051720215),(527,13892706439),(529,36573216069578322816008206),(531,1121530463808970967),(536,708167596012794008430151737431),(544,15033966688),(545,76170591286023999340290080),(547,1139534414675706009),(549,1135043461982560371),(550,9298280541963484070003),(553,38386002091179614443146245989051138074),(555,1121502422638174368),(556,1288077325875019790),(558,12470404365078758055954),(559,131956026753114),(560,12470512453668838203410),(564,120410819158130),(566,117112149532786),(569,36574249060222102464053273),(570,1135020366264541245),(571,119311441690777),(572,1121523315909517519),(573,8043748803866770071667),(574,127008761233591),(577,8854950627315118743611),(578,9297978754048064987190),(582,15101231311),(583,623997044324473768516387455091),(585,299616248522722925113529073690),(587,2535588437305548024408092587778074),(588,851279297364975784),(592,193520556769297),(593,16913399932),(596,8006855318471955570823),(598,8523206506205483950226),(599,9150666051479267770566),(600,571996606923162335193107718166),(605,3209985700643714891790),(606,129362183930170934248792090),(611,127558852591799),(617,114852565094406982325723196),(618,2398346976348357214230),(620,16175079636),(627,1139547610023633080),(628,9187564043226314449110),(630,136904298930380),(631,10201333784),(633,1013416031648391321),(634,968387731083411591),(641,104576695600647841765367834),(646,132505379922124),(665,132506252452059),(667,1139547611097399374),(669,299610809352780439751368302624),(672,121510733349021),(673,4125806661722910743014263376384913609589063714),(674,36574175444400187866800160),(675,139103321661585),(678,8265006116423945207841),(680,139103053611165),(681,981890282352754721),(682,6863017558368448749683),(683,1135030266232520860),(692,571996609764109550677863374870),(693,136903762043084),(697,117659959230487),(698,1859699),(699,1085491220020125856),(705,968391028141899890),(706,9187564043223227007144),(707,126035128862779262621941786),(708,2398328957551801221134),(711,106115490029721),(715,16107913306),(718,1966286),(729,16174973135),(736,86447494099214436525146126),(737,309519770017737215012013080598),(738,569518312424582741825109966982),(739,1008901434487865377),(743,1810649),(744,127005874872384),(750,136903761952921),(751,37222846517228019213326997614924824720),(755,4612122917622981591054),(756,136904298930383),(757,1400667316559282190),(758,2213875024315052933142),(767,37783396492999085485940824),(768,37783101264017565484982304),(769,36574175444400737622622240),(773,343045836346250665029640582780883600605216),(777,9187564043226246914162),(779,7932964726946336424000),(780,105563317993505),(782,1040449725315334286),(783,9298280541963484373107),(784,98968060395688),(790,1950154857059188758),(791,9335174030110903435433),(792,136905641074802),(799,1135043461982355571),(800,98967791960232),(801,1135041810500321395),(809,842273747646120104),(817,2072690),(820,1794162),(821,869298644482121896),(823,138553096355955),(828,309519770017737200168606105614),(832,123705595469969),(833,98967590625448),(834,8523373161384681005198),(835,123709890977992),(840,8486466158039661658246),(842,58337533795941580274901050),(843,14315123789751604543522),(847,15089887040847405711394),(848,3449143),(850,3547451),(854,16174973073),(855,128102769434758),(858,3416349),(859,940939013525403961419945697309),(861,3383583),(865,3514655),(866,3547423),(868,1080969473349779489),(870,1035933477075992609),(873,3186983),(875,32040223802813787805122570),(876,1013430876330533017),(877,309521584070535900715876286496),(880,3383607),(882,157786428899360),(884,3547447),(885,123158188490785),(886,3383611),(887,3416379),(890,14020088512500852293692),(892,8523382168583600005267),(897,3547457),(898,36574249208860685067837495),(899,1121502422503907500),(900,3318099),(905,126453636219014),(911,3187027),(913,1080944184179867760),(914,14362001441),(915,3383639),(917,284755528881373903497283764246),(918,3514711),(921,702641815480746012),(922,3383643),(923,3394610782210772647950),(924,104878779481598909382877239),(925,3514715),(927,1044962122311065775),(928,1116972981198831736),(933,80273610948714),(936,1139543211977146528),(937,102266326843558),(938,1040445326933483655),(939,851283145655648413),(941,981898531509198990),(942,1044962122311000233),(943,837770148085883052),(944,37783211921949166198521888),(945,3383667),(946,3416435),(947,132506251927705),(948,284758249185828961998302830642),(950,16107700288),(951,98967590600871),(954,69823804979453883109982376),(958,1121523315305160857),(959,1121523315976560841),(961,3416445),(965,1085491219952566425),(968,15503646784),(969,1121528813467689120),(970,544759813907237043329574289551),(975,927847086018904097),(979,12765664862997775466555),(983,131954281111616),(987,123709756219537),(988,8523409193480435769459),(989,16174932169),(992,4462672391598191393412995985096819),(1001,623997044324473749823011897524),(1003,106115221528733),(1004,13893034119),(1005,869296994409250973),(1010,1585333595798167584),(1012,1085481322603208800),(1015,127008090284239),(1020,8302012232496138797080),(1023,4464634540575601393696),(1024,12618090910408166268950),(1026,819735405792378934),(1028,837749804301860922),(1030,864771402066083904),(1031,309521584070576445756839034909),(1032,10551947485560401297437),(1034,927821796849270862),(1038,981864992377716826),(1039,9150666051479267893455),(1041,6863017558367844589683),(1043,1044962121035858055),(1045,1445703312900284454),(1047,9187564043225643262066),(1049,106114483224733),(1051,8523377664983972298890),(1052,1134987379708313724),(1055,8301904116418267545624),(1057,1139547609419407541),(1059,1859771),(1061,8855477611153751400601),(1062,1040449725315375251),(1066,1532018),(1073,34760196392146838866886678),(1081,9298276038363923882136),(1108,16107372568),(1118,1139534415279685789),(1121,856730677555863171585989828686),(1129,15100739608),(1135,8855279414832968810608),(1136,1044962122311319758),(1143,8043649714780571410522),(1147,130872676851656352961331255),(1150,1008905284121591904),(1160,1008919579114192929),(1165,4462657536922256616090412386558096),(1168,37783212025546253091217437),(1178,846825948315481241548315213846),(1179,1013416029835837468),(1181,16108011726),(1185,14631419994),(1186,9150621011629736509529),(1188,1288079525166710806),(1190,3449209),(1195,3247018815222586720270),(1197,4464634536726706454560),(1199,1035947773545725979),(1202,131956831944768),(1207,10551947485560669921312),(1210,105563586117665),(1212,1288079525166710798),(1215,123158188392481),(1216,7637848342013284106256),(1219,11437526296992653131814),(1228,37782510824073876493189162),(1229,136905372827879),(1230,1121523864993988761),(1231,2398346971950310670350),(1232,103371201177185291808202822),(1233,309521584070576447957808676896),(1235,3514721),(1237,4612208486017445404701),(1239,1966310),(1240,2580767),(1241,1008886590141939808),(1246,864770300876505137),(1248,15503646890),(1250,2629943),(1252,2810167),(1255,3210102802481504583694),(1256,3247018808625516986390),(1258,2547999),(1260,139101174341792),(1261,9150449853955188408377),(1263,9150593984536427307062),(1265,1121530462063755417),(1266,9150593972441799458873),(1272,3416411),(1273,623997043586536433429639331955),(1276,123708011643033),(1278,819754099772031030),(1279,123705259122711),(1284,7600743172038122463310),(1285,1135044011470151851),(1286,864793938631483456),(1290,123155772473377),(1294,972895731307700371),(1301,72543814295617704243101838),(1302,1966254),(1303,1035927981598785704),(1304,1135030266030686301),(1306,76171514199764864320585902),(1308,981898531508961418),(1311,3039543),(1312,9298010295746184970396),(1314,37783396497499936803749944),(1315,37782289463144991978422294),(1316,4685689757393953241241532473016346),(1318,1080983769819512859),(1324,4464580488031405129753),(1325,80273879416966),(1327,19647258443765338347929626),(1333,1589837195895308344),(1335,103915594293390),(1336,11585073225236054728730),(1339,9298280537014675341427),(1340,9298276019114752237646),(1342,113812742193227),(1343,5050916748232006472816148891484312),(1344,83568722632727),(1345,3579082731498116751419),(1355,9150287690829337698363),(1358,309521584070549423609117614102),(1360,12953493664),(1361,1884366),(1363,123709555318944),(1365,1360014),(1366,977398780709625990),(1368,1292586425544015904),(1369,436899197539819542),(1371,100617461899411),(1372,3394610777814538125334),(1373,37781330205426611501801486),(1376,2066283061724913516558),(1378,292764215704494094),(1379,3579064714900315308054),(1385,157786428866592),(1386,58334913813285427608764438),(1388,1288061931168702486),(1389,127005875388566),(1390,85772108693537),(1391,1040449725517127830),(1392,29319845736440270149648410),(1395,2066283061724913549334),(1396,436897544514256918),(1397,1085494518957400233),(1401,1117006517511323681),(1403,14020088505352482938909),(1405,1121530462130856089),(1407,34760233285634986286137366),(1414,64986515114354248252702858),(1415,1288077325875019802),(1417,13825949754),(1420,8560329705974331457736),(1421,1040455772629491847),(1422,1121530463808970968),(1423,127007485976711),(1425,15034073184),(1427,106114214789273),(1428,1121530461929537689),(1429,1396163716999209010),(1430,73752592536779443454320793),(1437,15436791894),(1441,277330306866150144393750085666),(1446,75264524642109967228846280),(1447,126035128903319903525101618),(1449,136905372426409),(1452,11806461178465904492561),(1459,9150593986729276547159),(1460,13825916982),(1464,851280397144834163),(1466,1819510327235371014),(1469,7084391982655930638369),(1473,1040450275608019079),(1475,436899743537512470),(1476,1139516820744831129),(1480,1135041810433212531),(1482,5050916748228279694518374927663136),(1485,127006881923187),(1491,15436882127),(1494,11806479192865622130720),(1495,29319808829438023770046493),(1496,11806479192865622065184),(1497,53332152991769),(1498,13825998912),(1499,12618009843414642122777),(1500,127008760782983),(1502,106115020071065),(1503,13872514559911175979096),(1504,5050916748228279694518374927654944),(1505,15906324646),(1506,106115422945453),(1507,9298280537012527595635),(1508,1044962122311327951),(1512,16107618358),(1514,15436529718),(1515,13892722831),(1516,123708951150646),(1517,950359589014364275),(1518,136905372786893),(1522,127005338452137),(1524,113812339654689),(1526,5050894460773731803735194545209366),(1527,972895730300936330),(1529,571996609764109550677930729494),(1533,98416425255046),(1534,1040432681274695830),(1536,788210208669253766),(1538,684613670927802423),(1539,1040455773166624934),(1540,3209985700644520198170),(1544,11437499272096421175334),(1545,69823399137573463825432678),(1548,8855477610053501239440),(1549,1121528813870399654),(1551,8265006121920630620221),(1553,927843788289327131),(1556,3209985700644520198158),(1558,103916332507302),(1561,56826413423925238221193362),(1564,138554640236716),(1565,36574286124867380446691360),(1566,1116998273120755879),(1568,4611951758295341178902),(1569,66497856869814173953056908),(1571,16913121404),(1573,64987511238522682488291475),(1580,75264155684704447117074579),(1582,123158188081185),(1583,56826413423925238221193367),(1584,702604427185627164),(1586,123159128309793),(1587,136902151053472),(1589,1121528813870096557),(1590,127008761045127),(1596,102266997956777),(1599,9335174027362191507637),(1601,123158188458017),(1606,1121523315976298665),(1607,16175046873),(1608,9335151509361906786461),(1610,34760011924705551143452694),(1613,1117015863091470423),(1614,1117015867252736089),(1621,12987070831177367224352),(1623,16107815019),(1625,12953550881),(1626,138555177181353),(1628,13893066891),(1635,130304611573926),(1637,36574286124867380379582496),(1639,1288061932712206361),(1643,9150666051479267647654),(1644,1040455772629418127),(1647,8855446079355061403737),(1648,9150666051479267508390),(1654,284752808613717738307371589654),(1655,842269348123074694),(1659,1085481320455569560),(1661,10552519480646496944150),(1671,9150404784419448447030),(1673,6899906541816393212058),(1674,6899906537418346700947),(1676,8486511163792654278743),(1677,1040455772025577647),(1680,1040432681274720431),(1682,986391134476779675),(1685,123708011520153),(1686,11437499272096421175318),(1687,810742502202212376),(1688,98967590600810),(1696,16644685944),(1697,15436611648),(1702,968367938397724810),(1703,131956428595296),(1704,16107962464),(1705,41875225666782005104206695762565955729),(1708,309519770017737215563647942678),(1709,102816082665614),(1710,10201194520),(1713,1585333595798052896),(1714,6863017558368784269427),(1716,284752808613717738307371589657),(1718,113811198886023),(1719,13825671192),(1722,1121530463808970936),(1723,16175120609),(1725,828762946549137542),(1727,16644882552),(1728,1008927826391924880),(1729,563003283695091741),(1733,309519768837001462063827255318),(1736,237501021913120),(1739,1950108668578209806),(1742,4612122917622981591062),(1743,106115490029747),(1744,12953493683),(1746,1121528813870317752),(1752,981886985562406939),(1753,981868287690989591),(1755,8264983604474263158880),(1760,1080962878159519856),(1762,138554640236733),(1763,1135026959979126877),(1764,3579078226248215035926),(1765,1085495066498539680),(1766,1558304301049856011),(1768,837755299107913761),(1772,106115489800337),(1773,1288082823701569558),(1779,9150512885652569923662),(1780,1117012566838542363),(1783,15436562490),(1785,15436316700),(1790,15436824666),(1791,75264192533143952200892568),(1795,15200680102428179562528),(1800,138554640228521),(1802,119859250954267),(1807,126458871267424),(1808,15503655095),(1809,1288061931168702478),(1812,981868291314892833),(1815,8523382168583599734931),(1816,9335174030110903435477),(1821,963853891262038105),(1824,981870486713802769),(1825,16643981425),(1826,16644964472),(1827,131956832206944),(1830,16913318012),(1832,12953518113),(1837,34759827313132582266470426),(1838,1400667868462891030),(1839,15827824379233628250182),(1842,128108541165738),(1843,15503646887),(1844,13892706443),(1847,16107651130),(1848,12765664863547799822362),(1849,15436873824),(1854,1040445325121503367),(1858,138554640236725),(1860,66497856833785376934101137),(1861,981897980947316763),(1864,113259563843727),(1865,9150666030035837517881),(1868,96718677800160054364004384),(1869,26297162157928486757777430),(1872,11409670183),(1873,85771571511329),(1878,981890281547448353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20d448c85ef0395 0x2b9a053c8751122 0x151c12081f193fe 0x9d433880a70f62) (w 0x224443a81e5028a 0x7961728bd0814f 0x9d40f840a7814e 0x7c63f7827909be)) (q (w 0x7c40188e5b0255 0x3040e68145014e 0x134028813f007a 0x2d2026c03d0b2e) (w 0x132053c04d007a 0xbe2060c0a70326 0x1c0c3b8878105b6 0x9b43b587631a42))) (q (q (w 0x235c3b4860f0692 0x3ec2a3857114f2 0x8446a82970f3e 0x11540b685f3195e) (w 0x1340048725007a 0x1f1a0c9c0c1014e 0x64c2a98ead0d02 0x64e060804d030e)) (q (w 0x151c53c849711ad 0x5142f982970f3e 0x117c004872502da 0x29c06081930072) (w 0x240a053c04d007a 0xf4060c18f01fa 0x10d436440fd809a 0x64e21a879882db)))) (q (q (q (w 0x111c6968a3f050d 0x1c940bd861905f6 0x10d401c82750012 0x14401c80f50326) (w 0x134004818b0e4a 0x9fa026c0fd014e 0x25bc60486bd0c92 0x1db2028c03107fa)) (q (w 0x128a026c03d009a 0xf40e6807b0cc6 0x29e01e8597009a 0x21c41b800b0209) (w 0x21e04483b70c3a 0x3f643389df0c05 0x28ac071808d05fd 0xee425c80871b92))) (q (q (w 0x64e01089030fde 0x64c01883010271 0x4fc026803d1206 0x4e60e68145014e) (w 0x12e40f286030431 0x151410c41938fde 0xc40f280fd03e3 0xf409c8e430326)) (q (w 0xc8a07ec0a7027e 0x120c027408d811a 0x8404683890062 0x4fc026803d00ca) (w 0x3f40e68145014e 0x17bc04389bc809b 0x79403a85890042 0xe1a027c1450712))))) (q (q (q (q (w 0xd0437d80d7137a 0x135435d827b125a 0x25bc0c885ef148e 0xc40f28bd101ea) (w 0x3f40268e43009e 0x4fc01e81cd028a 0x1db401e8597014e 0x3744bf404d807a)) (q (w 0x17bc21a81b0809f 0xf409f80c1016a 0xf601e876d009a 0xcaa026c52b0ac9) (w 0x1aec3768177072e 0x9c2053c3830df6 0x1bcc34b86c3036e 0x994130804b05ba))) (q (q (w 0x15fc04981a6816b 0x4f40e180f1099a 0x1b6c05587610282 0x1f603e89991b16) (w 0x8f2055c3490c4a 0x25401840c1899a 0x8204ac8d50982 0x14ec43b40d781f6)) (q (w 0x362a06ec4c11346 0x26207dc90901ea 0x1d54010409981ea 0x4e6332803c81fb) (w 0x292437280e315b1 0x4fe1a481350a5e 0x358c293823f02c5 0x2ec437a8677009a)))) (q (q (q (w 0x1de43818783134e 0x18941a4877b0ee6 0x1f3c07f8030809b 0xb6c17984c117fa) (w 0x17dc026864d0c96 0x18942ba873f0b56 0x34841368b4e809b 0x89432582db0ee6)) (q (w 0x189402688cf012a 0x19942d58c470692 0x35042ba873f03f2 0x842ce85fd1626) (w 0x19940558c46809b 0x1345b4827505ca 0xf46a08b231626 0x722026cbb518ca))) (q (q (w 0x7f40158c070df2 0x9e417280c6812b 0x18943ff40ab8fde 0x19940c9c5ab1126) (w 0x220c0d580210e7e 0x1f020d3c5751122 0x52c2a08511004a 0xed449c813f0ff6)) (q (w 0x346c0fc86650552 0xac48387410042 0x962ba81a703fa 0x4fe0fc88231af5) (w 0xac16d81b18042 0x1f020e1c57503fa 0x1704071814b0a82 0x1dec03a86c50c5a)))))) (q (q (q (q (q (w 0x16ac41c812104ba 0x7e433282a9076a 0x7f40158d1b0e7e 0x8940108575012a) (w 0xc426081a70386 0x2560128575012a 0x1d452285cd014d 0x97416d83490c4a)) (q (w 0x199409f85ab1212 0x2404424873f03f2 0xac0d38025012a 0x24e2012c57503fa) (w 0x3e433282411b16 0xefc0e48e2f01c6 0x25643a802b180e 0xd340368b750275))) (q (q (w 0x6ec37d81410dc2 0x1ec2053c275070a 0x364207cc261086e 0x1b143a1813f85ae) (w 0x1a5c13582710d76 0x24642fe80f90d3e 0xb8449c80f5106a 0x29a07cc87505ba)) (q (w 0xb8407c81bb027a 0x24e41a48875106a 0x3d433289391b16 0x21d401080950062) (w 0x15d42c68891120e 0x25601e804d004a 0x1994449862512b5 0x9444181ab13b6)))) (q (q (q (w 0x3e604a803d009a 0x1b46ed80191c45 0x87c11086bb03a2 0x4d41c28a5f0df6) (w 0x130407a80548033 0x1f9202ac90110de 0xa4a036c0990e8e 0x2b1c3ff87470796)) (q (w 0x130431285fd0fca 0x10bc708803a8133 0x38c097812d0346 0x163440280cb0132) (w 0xd2406e82790056 0x130443b880f0fbe 0x27941728021163e 0x2ac01882db0542))) (q (q (w 0x25401e802501f2 0xee09c8575009a 0x1304112806d10ed 0x1b407d886680db) (w 0x2ac01881390076 0x942ba809501f2 0x1c8a01dc03d009a 0x154036c5ef0162)) (q (w 0xc458f8e4505ca 0x2f4440f8e6f145a 0xac2ba80250076 0x132012c03d009a) (w 0x353c012897f086e 0x960128c5d031e 0x31c71786170481 0xee42e88ab0056))))) (q (q (q (q (w 0x3d4260813515d1 0x1d0c1a680c480ab 0x25613a856304fa 0x68c3cd8ad304e1) (w 0x1a5c04a851302d6 0x3d42608341069e 0xba416f82e70296 0x227c02a87e30196)) (q (w 0x1d143f240559016 0x2563128275169e 0x217445580550481 0x22b4312809502a6) (w 0xec01884c10cca 0x9d40108b1f101a 0xac2ba85d110ba 0x22ac43c803d009a))) (q (q (w 0xee012889d114a 0xec02ac43712fd 0x9445287af009a 0x94334803c804b) (w 0x90c2308956804b 0x74434f80790e12 0x14b4294826b0466 0xb8410f82210032)) (q (w 0x17b4139826f0dca 0xd1c05d8ddb0322 0x136200cc0f5026a 0x137c07f84b308c6) (w 0x234c17580528077 0x16ac1a486250076 0xaac39f8c470782 0x2c4c01081f90cca)))) (q (q (q (w 0x9401e859d1a82 0xf433485d10aea 0x15d40ce80d68077 0xf4334803b004a) (w 0x13621980248077 0x19a42ba80d70076 0x2d3c3fa403b807a 0x124c31286fd026a)) (q (w 0x2da46238275081a 0x4e40b48d411626 0x362c62340538076 0x9044ff86651626) (w 0xf4029812b0ece 0x19a42ce803b004a 0x134029cbb5007a 0x13401d8bd0809b))) (q (q (w 0x2660268e6e812b 0x2ae74982e51c85 0x2640558d8b0945 0x207c018809501ea) (w 0x14c01d8575009a 0x13601e86690272 0x1354737813504f5 0x12c4676409582d2)) (q (w 0x9421987ae8133 0x13602688a500a6 0x1e0c37d877105f1 0x1b8c37086250692) (w 0x390c7378d2d0946 0x3d4055859d02da 0xec01c80090e4a 0x940268665033a))))))) (q (q (q (q (q (q (w 0x940ce876d007a 0x9601e8669009a 0x1f64054403b9546 0x1360128dee807b) (w 0xf4029c0251afd 0x39cc5ea803b004a 0x9942c440a9804a 0x30c0db869f00ee)) (q (w 0x145c04184cd049a 0x11fc21b8a830f56 0x2b9c2178429075a 0xd141a1827505ca) (w 0x514414890f0926 0xcc40f480468107 0x11e37086ed130e 0x15c03080d902dd))) (q (q (w 0x10a42a883f9075a 0xf3c37f40578f76 0x133401a8b590b62 0x1dc0db824d0d2e) (w 0x10dc1d78a831302 0x32402b8075084a 0x17d43e6890b104a 0x2b9c23981010106)) (q (w 0xd0c1a0827505ca 0x124c1a38df3068a 0x53a01acdfd028a 0x1af413286ef073e) (w 0x51413a89790b12 0x6dc5ac869680af 0x15c02380490df6 0x20a448e84370f56)))) (q (q (q (w 0xd0c1728275121e 0x11e0a28493068a 0x1a5c03f86fb16b1 0xcc40db80c90dda) (w 0x175c1f7890b104a 0x3b401a80470bea 0x2b9c1a1834501e2 0xb946fe81450926)) (q (w 0xec209802500a6 0x39cc02680a904ea 0x944d78665004a 0x11e25c823a806b) (w 0xd601280351c99 0x1f201ec03d1545 0xf45ea827505ca 0xd41a480530c4a))) (q (q (w 0x9473980251bde 0x1fcc3b387cc806b 0xd40128d7680a7 0xe0a01ac025135e) (w 0x350a02bc5db02ca 0x8201ac025006a 0xd4331406189ea 0x20e361817480fb)) (q (w 0x1f6012807d1c99 0x92c39a80e3008d 0x3a6417286fb148e 0x51428c803d17aa) (w 0x946bf8dfd1ce6 0x2f52023c04d00fa 0x39cc28c803d0a76 0x11c0188d7f1bfa))))) (q (q (q (q (w 0x13403e8349004a 0x944d7803b0866 0x946a180350cd2 0x391c21b8e1e806b) (w 0xd40c7802512fe 0x26c2fc80528077 0xf60c381811276 0x11e01e84350d99)) (q (w 0x17c40b6843507e1 0x9401d803d008e 0x10dc1f8403b806a 0xd401d89650786) (w 0x135c7184035804a 0xee2da86ad11c2 0x1cfa01ec6350759 0x195464840478aea))) (q (q (w 0x7e42298d65198e 0x16f447e88830b76 0x11c010404d8042 0xb841338386808f) (w 0x159407181a080a7 0x15ac5c884b280fb 0xd6a054cbdd084e 0xc1c2aa40ab89c2)) (q (w 0xee2ba803a818f 0xc3c4cd85e513f9 0x9e43178da51bfe 0x15c4cd40c98b6a) (w 0x2c741a482db0c46 0x15e13c88771b4a 0x20a2065c62313c5 0x122c2ad40d78bde)))) (q (q (q (w 0x12cc2b78aa702ae 0xeca06cc0e303b6 0x1f9a06ec2090382 0x190207cc8cf0d6e) (w 0x6bc59389d91712 0x12d4231801081f7 0x37416340118966 0x37613a8d2d027a)) (q (w 0x2e1a022c0450036 0x81a07fc1350a5e 0x135c609412d839e 0x19a09cc58d0fde) (w 0x18c4594414f8366 0x55e13b874c82a7 0x388c2b982a50fbd 0x8456981c702ee))) (q (q (w 0x5962ae81c713be 0x1f942d582db14d5 0x9241228609071a 0x2f44010825b045e) (w 0x277c0b28075038e 0xc401581c710ea 0x30b41c641658aba 0x1a8409d81e70042)) (q (w 0x116461486bf05b6 0x5ae0b282750062 0x326c289863f1659 0x19943fd81df0972) (w 0x1f942b3856508d6 0x16cc4d38135045e 0x4ec3738ad504b6 0x97460081e70162)))))) (q (q (q (q (q (w 0x1401085ef163e 0x1d407a855d0056 0x596018816502d6 0x5ae0e38bd910cd) (w 0x6520b6cc051255 0x1b64219816d0bde 0x2e6c1de83b50d0e 0x1afc350813b03ce)) (q (w 0x9d401584591852 0x594220803102d6 0x10b421984ae82db 0x1b9c39684a5075e) (w 0x8412e81e70276 0x11042ba816b01ea 0x5b40b2803100ea 0x1fec26487b4830f))) (q (q (w 0x4ec37386c315b2 0x840d6825d03ce 0x61c25c814f00ce 0x3d4220816d00ea) (w 0x596018816502d6 0x240425c814f1c75 0x594334414f800a 0x5b612a845882cb)) (q (w 0x92433281930c11 0x5b403a825b045e 0x71c42d802b0982 0x39bc0fa80211cde) (w 0x59444886690062 0xac717812c82cb 0xe242b3805a825b 0x1b0c4d3817700ea)))) (q (q (q (w 0x224a0c3c7ef0972 0xb1c13a8891177e 0x38c0c387790dce 0x1dd41df8665025a) (w 0x2f240f385ab042e 0x9e425c8575180e 0x19a40e381650fde 0x79c1fa82c6825b)) (q (w 0x13040b6807504ba 0x8407a82751a82 0x59658981c716d2 0xba41c989f9107d) (w 0x6cc41f416d85b6 0xcac26483410722 0x96c377821d0132 0x30a469680750dc6))) (q (q (w 0x4d40b2844102da 0x9d407a802115aa 0x3504589857516d2 0x116204cc12d038e) (w 0x269c250416595a6 0x50406e807f0dce 0x3974163407f827a 0x1e2a00ec01b003a)) (q (w 0x282446a413d8366 0x26604c803082db 0x1f9a0c3c4770021 0x199446b880f022a) (w 0x218446a80e70f86 0xa946114115838e 0x842048ad50f86 0x71c4308669022a))))) (q (q (q (q (w 0x24a08ac12d11aa 0x11c40618815007e 0x61c5c184b307f6 0x232407180ed01e2) (w 0x308c56a403f9026 0x132c01f8021054a 0x45425c8de7099a 0x2640e3886111aa)) (q (w 0x1201fc12d0cd2 0xfc43e40c38bee 0x15da01fc12d0186 0x11cc61187b9035a) (w 0x2354463813d09de 0xfc2ce81c710c2 0x30e09686690132 0x27fc2bb8c41126d))) (q (q (w 0x311c13a813d0a66 0x843328b6900b6 0x16740e380c30bee 0x4b43348099007e) (w 0x2f4201fc12d1626 0x4044984099838e 0x1fc58740c391ea 0xff400e881b15a6)) (q (w 0x9d407a841302ca 0x2d9c26081f6803b 0x26406185ef003a 0x104c2ae81c70062) (w 0x742ba881e803b 0x224a00ec03f0b1a 0x74737407f8bfe 0xf5c1ec896e803b)))) (q (q (q (w 0x30e2ae85970946 0x15741bb8a311561 0x2ecc1d785688203 0x3d46f481450f8e) (w 0x26433180c2822b 0x26600e803f0062 0x17bc51580650119 0x165c0028087028a)) (q (w 0x2643f783b9145a 0x742ae803f038e 0xdc448d401d9cde 0x16cc214843713b2) (w 0x14643ef8877034a 0x15cc5708baf0a26 0x21946d8838b08aa 0x15740e3885b13be))) (q (q (w 0xba411840878062 0x51426082a50f8e 0x71c56a8de91c2a 0x74043802101ea) (w 0x218a04cc031007e 0x3d404c88810356 0x157401f8031010e 0x4a41c64087803a)) (q (w 0x1dbc3a6836b0dd2 0x79c33780230ace 0x15d45e48c07042e 0x71c3f782790972) (w 0x2b7c24485b28133 0x9d404c40c38fde 0x1fbc13c801d007e 0x5204cc1c7010e)))))))) (q (q (q (q (q (q (q (w 0x1f8415287bd05d2 0x8406180e31566 0x221440388911102 0x1fbc25c82790132) (w 0x7401f81c7010e 0x6940378172802b 0x1d341c887df0d8a 0xe84655834106a2)) (q (w 0x36c4331800510ee 0x71c13c89df10ca 0x1be00a855d007e 0x16641c683210ea5) (w 0x43c0a2811511de 0x71c08082a510e6 0x198c70880f5007e 0x21e00e80150042))) (q (q (w 0x41c10882a5152d 0x21c5b384c11936 0x1bc0108663000a 0x542ae803f038e) (w 0xa2c0ae406f8062 0x3d401082a50f7a 0x220442d81ab06ea 0x71c018806f1122)) (q (w 0x17a037c55d007e 0x404152856702ae 0x8433180c301c6 0x5403787ef0972) (w 0x2da200ac03f003a 0x542ce401d838e 0x1f0c1b5858e80bf 0x8ac23982170ede)))) (q (q (q (w 0x5142fb80230402 0x250c6a080050cde 0x17c01f8015003a 0x17e00a8b130042) (w 0x21cc3e180a10205 0x161c3a2856480df 0x1bc15287e706a2 0x311c0a285f70a32)) (q (w 0x250c6a08b13000a 0x8400e86630b3a 0x1601f801500be 0x51440f827500a1) (w 0x165c2ba8e6f1c8a 0x5601f800502d6 0x3d456a84330775 0x2b5407180c280a3))) (q (q (w 0x1440188147028a 0x5401f800502d6 0x56002801503ea 0x1f6a028c0050881) (w 0x1be010805f835a 0x10c35b84350f55 0x1bbc2cb841304f6 0x1af4021c78313e2)) (q (w 0x128c4b7806f010f 0x198c01880510b2e 0x540e3803f17a2 0x1fe40438cce80df) (w 0x128c02c84df04f6 0x104c03787ef00b6 0x145e880210cc6 0x39bc00a81c7007e))))) (q (q (q (q (w 0x5600280210fd2 0x16606c84df13fd 0x2e200ec0150039 0x6cc695866f13b2) (w 0x3504239802109de 0x744a18145000a 0x2c4c01f801500a2 0x1bbc07c401d802a)) (q (w 0x58a028c78313e2 0x1fd44e88af7098a 0x1442fb83e7082a 0xfac55c823908a2) (w 0x1af437789f10f06 0x1be0a280f512de 0x6d419782230f55 0x17dc3fa857706a2))) (q (q (w 0x1ad4377878300a2 0x56402c89490d7a 0x17c116806f0062 0x5140108663188e) (w 0x35044a18b1316d2 0x742ce85fd0882 0x71c01f8005002a 0xe6c58f806c800b)) (q (w 0x310200ac02b0042 0x1a1c13d86d913fe 0x2f44251827502ce 0x5421686651cde) (w 0x562ce8005038e 0xa443e880e715a9 0x39bc5e881450bde 0x71c00a85970736)))) (q (q (q (w 0xfe273848c803b 0x2f440a280f515a9 0xc400a81c70b2e 0x39bc002801d08f2) (w 0xde451a40158b3a 0x5417a81c70aea 0x25c091401d800a 0x123c1df856b0022)) (q (w 0x2f745058dcb04b6 0x33418a87070aea 0x16d417a81c70042 0x19bc00e8005002a) (w 0x46002801505ea 0x10a00acd9d00b5 0x25bc35e801502ce 0x39bc334859707be))) (q (q (w 0x198c25181c717a2 0x5600880050042 0x22c2f780650e45 0x135c342839b0952) (w 0x5401887ef08f2 0x842cb8e6f028a 0x167400880050cd2 0x1d40f384ba802b)) (q (w 0x15cc12d8cc704be 0xc54219899b1416 0x84066866905b6 0x440e3836f0062) (w 0x76002801505ea 0x15cc3098d9d0881 0xc5898c471286 0x33433483150e0e)))))) (q (q (q (q (q (w 0x5417a801d0042 0xe0e380050022 0x3002002c5e900cd 0x63404485ef0162) (w 0xac02d8b1f0286 0x1f3a008c0210006 0x1f3a00ac28d0802 0x9ec751817d0f6e)) (q (w 0x6542f7814f002a 0x243928e45163e 0xac01081c70072 0x4400280030022) (w 0x2bfa002c00302f6 0xf5c39c85070ba6 0x39140a28455031a 0x1c9407a859700b6))) (q (q (w 0x71c01c82750012 0x2ef459386408023 0x1fa00ac17b1066 0x220c166814301f6) (w 0x224444081ab111a 0x1401080030022 0xc342e386408023 0x4472883150626)) (q (w 0x46010800306fa 0x1e8c1e3817f04f5 0x175436b401d9c52 0x124104829f046a) (w 0x34b453883310f4e 0x1ba435289f102f2 0x1cbc394857d0d8a 0x12e41ee880115fe)))) (q (q (q (w 0x9d4004872501ea 0x492021c1450072 0x1c14579404982f6 0x10c2b780490a26) (w 0xe4004872502f6 0xf1c3f04059838e 0x1e640c2817f0f7a 0x1402c801c80cb)) (q (w 0xc008843500ca 0x1e8c0b38e40803b 0x2b7418a89f280b3 0x10c2b7804904a2) (w 0x10d4032801d00b2 0x71c0bd80050022 0x1a52002c59d0006 0x1ef43f08b27177a))) (q (q (w 0x460bd818502fe 0xdb42d581210ff5 0x19040118dcb18d6 0xcac09a821d17ca) (w 0x1b8c3bd86ef14e2 0xb6c1a08d2d11ee 0x8472883911542 0xe407a817b04ea)) (q (w 0xc0048725038e 0x54010401d800a 0x744418dd1059a 0x5b41ff40158006) (w 0x4f446a8a790142 0x1fd200ec6650f26 0x8745f2864106da 0x1bbc538832b026a))))) (q (q (q (q (w 0xd0416d8d2d0dc6 0x841c88aa10726 0x72024c2750bee 0x24392817b0866) (w 0x230a00ec1c70072 0x1d4425e83530e76 0x84021843f0ade 0x7421988c51d16)) (q (w 0xe407a817b0092 0xc0048725038e 0x1e6200ec015000a 0x74008c011088a) (w 0x160018005002a 0x29ba00ac18d1201 0x28540c185f707c6 0x1f6c02d80151482))) (q (q (w 0x8472886630722 0x76002800302f6 0xc21a805f0761 0x10e2ce801d0042) (w 0x311c35e85f700a1 0x11140bc8ea31286 0x290453780750866 0x1f6c1c983911c2a)) (q (w 0x5ec01086690cc6 0x1c940e3803901ea 0x7400280030012 0x4402140058086) (w 0xe001801d000a 0x1854308848108b9 0x4600189ae800b 0xc4c18685c71a5d)))) (q (q (q (w 0x76728837d062a 0xa416d83c51afd 0x39c00181771582 0x1f5c098831e8053) (w 0x1c0f7846303be 0x83421485b3045e 0xa403a825b04ba 0x9d40e380310cca)) (q (w 0x5146fe8aa30056 0x4d46f982a50f9a 0xb0406e40078006 0x594073814100f2) (w 0xa943e680071a32 0x4d42fa8df30f52 0x1e00180110736 0x37cc2b380c10ac9))) (q (q (w 0x6f415280931246 0x20943d487cd00ee 0xc40ba85f51216 0x3c407386c3134e) (w 0x2b5425e80f501da 0x2f54001839b000e 0x16ca003c003038e 0x39c01887cd0b06)) (q (w 0xa600180e301ea 0xa433186690409 0xe6c00185f51546 0x71c5ea80070022) (w 0x10dc55140078006 0x840088003000e 0x126451740078882 0x39441c88aa118f2))))))) (q (q (q (q (q (q (w 0x840bd8003038e 0x10cc0018def000e 0xe0018aa30022 0x23546f380a10c15) (w 0x4623880ac800f 0xa625c87ef1289 0x3272021cb1f0e45 0x1d475040298052)) (q (w 0x1460e7819a8093 0x8202cc1fb0041 0x12b4010405b84a6 0x196335802080bf) (w 0x82033cd250041 0x33bc010406d9ab6 0x1e6646802080df 0x8203fc3bf0041))) (q (q (w 0x1d5c0104087961a 0x22e5f280208113 0x82049ce7d0041 0x1d7c01040998eba) (w 0x2b663680208143 0x82058cd6d0041 0x78c01040b9850a 0x33606f80208183)) (q (w 0x8206cc3330041 0xcc01040dd9636 0x1c603880208067 0x8206fc2290041) (w 0xf9401040ed8c5a 0x236046802081f3 0x82063c0c70041 0x44c01040438086)))) (q (q (q (w 0x3ee2df83ac8043 0xf62dd803d0cbd 0x4060bd88bd081d 0x1862081c21d1d41) (w 0x40427884ed0876 0x1d41d78a7c8203 0x1cd40bb84a70a02 0x1d343a186c50e4e)) (q (w 0x22742e1889a820f 0x25bc4d8832c821f 0x43e07a810e8227 0x269c37d878102bd) (w 0x198208ac6f30dda 0x3ee2ee815301f6 0x48e17180eb1b15 0x4961c189c51655))) (q (q (w 0xb12094c0f51881 0x14c2a1412d9392 0x177401e866080a7 0x4c622a89ce807b) (w 0x161209ec5191781 0x17746d2877d061e 0x13941d48a768287 0x1c4a0a3c5b50286)) (q (w 0x1394008414f88e2 0x62c16787aa8023 0x114587415792ea 0x11609d80f508b2) (w 0x920acc0030ed9 0x22a2012c9af0006 0x212c09c8075158a 0x4e62ba859d0efe))))) (q (q (q (q (w 0xd143b286fb00a5 0x49437186e10686 0x1eaa029c2751656 0x19942cb81cb0856) (w 0x94323859d0ce2 0x243c4d781591cde 0x1f3a0aec5ef1052 0xb6c0ae82e3007a)) (q (w 0x17bc487882900a6 0x7c32386710b1a 0x39bc13a80250272 0xf615d89af02b2) (w 0x29341fe829119bd 0x167401e86650b2e 0x9d40128139003e 0xaec4d781591cde))) (q (q (w 0xf5416d803e80a7 0x5c0ca808d0056 0x15d42ce80dd007a 0x5e02989af004a) (w 0xd40c781011aa1 0x5e0ac80170006 0x1d3405382d70885 0x1d2c1bf8161013a)) (q (w 0x35c2f7890f1202 0xd2409282e105ba 0xb4c021403d84ea 0xf1c3e7403f8056) (w 0xfc2f7803d0087 0x44c13d85970056 0x74c00f83df0252 0xaec01a80dd0272)))) (q (q (q (w 0x16744d7858d0aea 0x39bc13a80170946 0x167200bc0030eda 0xf600182ef05ee) (w 0xc01a4017802e 0x23600b866280a7 0x2761dc840306c5 0x2cb2053c4e50fdd)) (q (w 0x18c429e84eb08d2 0x23425140d783fe 0x39c52385968227 0x29c3e7866905c6) (w 0x180470341398b3a 0xc2188dc70d76 0x19a42f783490576 0x17bc09c801f011a))) (q (q (w 0x14c0ac89af0226 0x4e615d80171cde 0x16406b83f31831 0x64391827b01fa) (w 0x20b427d82d30056 0x29c00f89271226 0x23a00cc2bb0b3a 0x165c526896f0a32)) (q (w 0xaec053801f0032 0xd244d78053002e 0x16740ac8e6f0226 0x44200cc139124e) (w 0x56400c87d1007e 0x4e42ce8113135e 0x6600182ef1aa2 0x1232047c6691135)))))) (q (q (q (q (q (w 0xf1c04a82db02a6 0x165a04ac59d0006 0x1f3c1718a470cd2 0x44206bc4a30bde) (w 0x128c06b87d10cd2 0x11e400f83df012a 0x9415d89af0b3a 0x39bc00c8159011a)) (q (w 0x35d200bc03d002e 0x79c31b8c1105b6 0x15d403c85a10b0a 0x1f3a00cc5b50046) (w 0x2cac073801f09ca 0xfd413a82bb1a5a 0x17e429b84b91bde 0x14c0ad85f50cc6))) (q (q (w 0xff4479408d802e 0x1f3c272801f0cca 0x12e4331808d05c6 0x37bc2fc85f50a6e) (w 0xc6a1815b1ce6 0x23602980170576 0x1ef4075812d176d 0x397c3e340959106)) (q (w 0x25400c8d690dce 0x31fc2f1856b003e 0xb6c18786650b9e 0x18dc58e8d750972) (w 0x2640f383af0b0a 0xaec2ba85a10b3e 0x5c02985b50046 0x23604686630033)))) (q (q (q (w 0x14c00b808502b5 0x50c1fb4085811a 0x2142da843909da 0x8c15d8003011a) (w 0x56a011c053002e 0x8c02980150bea 0x2140018100810b 0x2ab2042c0530046)) (q (w 0x167c219875100b2 0x5ec2ba80190b42 0x2142da80230012 0x66331801700a6) (w 0x962011ccb50755 0xac0a785410f2a 0x2ac03081e70266 0x29c46f98dfd043a))) (q (q (w 0xcb44cc801f1822 0x106437086ed0732 0x2eb46c586fb01c6 0xd2455180170576) (w 0xc6a180191c9a 0x1860298def04ea 0x7c07184b9004d 0x37f409d82c701ca)) (q (w 0x6ec37d81450dc2 0xd2455182bb1762 0x1dc041402784ea 0x12c05a86f30282) (w 0xcac03a81028097 0xafc35d86ed02ee 0x12c5d880270df6 0xd2448788290f56))))) (q (q (q (q (w 0x32c00f402784ea 0x1a843c080450cee 0x1bcc37886ed0d86 0xaec2e485d50656) (w 0x12022c5f504ea 0x1d943a18679027e 0x1aec36280010036 0x1c7c13881eb0d7a)) (q (w 0x634b869f0da6 0xd2410f82610219 0x9d415f8000800b 0x31403b8aba8003) (w 0x9c200dc0f1036e 0x400d82c713aa 0x1ea402280050d2e 0x17d4412890b0f9a))) (q (q (w 0xb6c13a8349004e 0x18417082e305ba 0x37bc5518053086e 0xc7268e731a86) (w 0xc0708019002e 0x633480171aee 0x514197821d0045 0x46fe8dc7022a)) (q (w 0x37bc00c8e4d0692 0xaec02980031a86 0xaf44a44005802e 0x1bf435e832d175a) (w 0x257c28c8587022a 0x142fa80011bfa 0x37bc00c8e4d0692 0x602980031a86)))) (q (q (q (w 0x2a8c00084331ce5 0xbdc7394001802e 0x2a8c21b8001053a 0x2a2000c0170006) (w 0x13741598a7f0232 0x16274844d09b2 0x35042678d5d1bcd 0x8e20e85108037)) (q (w 0x1f8c0a58e9b089e 0x79c0e483af0c3e 0x3742cf8d830056 0x15d413a810f1836) (w 0x3d444e88ad0b6a 0x9e15d836f003e 0x23a022c059104d 0x227407a80271b3a))) (q (q (w 0x640018879115a 0x14c15d836f003e 0x8a013c001002e 0x2024214850d08d6) (w 0x167c27d802b02a2 0x642ba861f0b6a 0x8e000801700a6 0x115464a85d317d9)) (q (w 0xe0444084b90a32 0x224c44180f50046 0xdbc00f80191116 0xebc60d81e70576) (w 0x14c2da85750b3e 0x93a011c0170002 0x126c4cd8c391b8a 0x4cc25c8b1d14ee))))))))) (q (q (q (q (q (q (q (q (w 0x1b0c3968b0f094a 0x79c07a813b0dce 0x15d42cf83af1836 0xdbc00f80230b6a) (w 0x14c30f85b5008a 0xaec00b80190002 0x1f842978b948047 0x400b88931106)) (q (w 0xc00c816900a6 0x1ff407a80ba808b 0x17746d2404b9212 0x4a409287b505b6) (w 0x11413a804b0246 0xc214802302d2 0x14c1b7801f0032 0x9c15d8001002e))) (q (q (w 0xc640ec85de8047 0x5c15d839d0fa6 0x6fc02980010032 0x19a467d404b8006) (w 0x1141c186fb0d76 0x2a0416d804b02d2 0x124427584951aea 0x10a42d9882f0c62)) (q (w 0x10dc00f80270046 0x6415d800306de 0x8e000801700a6 0x1ac24d81a302e1) (w 0x2c7406d8a7718d6 0x9e2da84e5028e 0x36c399805f0101 0x13940088027061e)))) (q (q (q (w 0x123c02c8d6f133a 0x16d42ba81d31836 0x311c00b800100a6 0x2c4c0018bb50032) (w 0x250c289852f0cd2 0x2c8c589813d1782 0xc0118c47176a 0x14c0008019002e)) (q (w 0x5c00180548023 0x542fb89110022 0x102008c0030022 0x162ba861f000a) (w 0x4400286131871 0x6400080530b6a 0x600182bb002e 0x26ca002c0710141))) (q (q (w 0x1d440e88390bce 0x45e840119cd2 0x2f0c648827a802f 0x1cdc026851b03c2) (w 0x19540638791028a 0x39bc0238e671aca 0x1154421809f00ea 0x301c05180a50062)) (q (w 0x399c01285750efe 0x267a00cc9af002e 0xd244de87cf01d2 0x19bc01f84a30bde) (w 0x39a473781b10612 0xc404f807517ae 0x1e4400c8575180e 0xc00b87d91cce))))) (q (q (q (q (w 0x5a00cc025135e 0x128a011c9af013e 0x5dc35d86fb175a 0xb0c56d82db01c6) (w 0x8c03a80110512 0x19a43c887d91cde 0x26bc00b80190cc6 0x402780388023)) (q (w 0x444d780198006 0x8e2e28a388023 0x9e0bb89791b65 0x15d404f842108f9) (w 0xb0a01fc9af002e 0x9a4144802105b6 0x24cc47d87b31072 0x3644cf40218f22))) (q (q (w 0x20743d1828904d2 0x8403d834911ea 0x1d45eb8e690f22 0x19a43318e6f013e) (w 0x440128479007e 0xf400b87d9135e 0x5e0008bd48023 0xd413c853700ad)) (q (w 0xc42e80110826 0x5e00b800110b6 0x2ac2b58a1d0759 0x1abc067812e8043) (w 0x2adc07b8bc70c86 0x9618485dd15f6 0x1a44011806306e5 0x199401ac7d90047)))) (q (q (q (w 0xf421482d4807b 0x159c739403d8022 0xc401386bb0e86 0x12e433282d50bba) (w 0x77401e80751bde 0x14c20980110006 0x10cc0088429002e 0x1f407f40278022)) (q (w 0x350c6f981350a5e 0x34c0b48e731c9a 0x10dc01281bf1bde 0x84348850b0a1e) (w 0xac52d80030a1a 0x4402980270cde 0x4421480170fb2 0xac3ec87128063))) (q (q (w 0xf600b80270cde 0xe940a5854101a5 0x14bc3728e22807f 0x37bc7268e731be6) (w 0x143401281bf007e 0xf4214802b0006 0x1f64018807517ae 0x4402980270cde)) (q (w 0x960088433002e 0xa242d9846d05d9 0xa040028713004f 0x9402987d90cd2) (w 0x306a012c0170022 0x1084555402b8aea 0x399c02985b5098e 0x5e0088017004a)))))) (q (q (q (q (q (w 0x5c00182f701c1 0x94733802a804b 0x5c01c801100a6 0x9c2a640258002) (w 0xa0400282f70032 0x9402987d90cd2 0xc00880170072 0x10b425740058002)) (q (w 0x5e002859c8023 0x2c4a00cc0051545 0xc1e94025800a 0x11c06440278002) (w 0x5c2da80010006 0xac02380568057 0x16d40008025004e 0x9600c8053002e))) (q (q (w 0x198c5b48a0b1381 0x9400b80050002 0x123a012c01900a6 0x24002803b0aea) (w 0x5c00c8053004a 0x5c00183f0800b 0xc2421e80fa8033 0x1420783271906)) (q (w 0x940bd80390032 0x5c000800300a6 0x2001c3250003 0x62400e40058cce) (w 0x663368000802f 0x200ec2830001 0xd94000402586ba 0xae19c8000804f)))) (q (q (q (w 0x2018c14d0001 0xd840004039867a 0xf60a480008077 0x201fc33f0001) (w 0xcdc000404190aa 0x11e0d48000808b 0x2025c1f30001 0xcec000404d86be)) (q (w 0x14e19a8000809f 0x202ac3670001 0x283400040579972 0x186085800080bf) (w 0x2031cc5f0001 0x194c000406b978a 0x1de689800080e3 0x2032c0650001))) (q (q (w 0x19c000407b908e 0x1b6036800080cf 0x203ecdb70001 0x1bc000408196f6) (w 0x20e5a9800080df 0x2042cd150001 0x237c00040898112 0x23e1658000811b)) (q (w 0x204ac3690001 0xc109409985b2 0x27e16880008007 0x2050c4570001) (w 0x30400040a38172 0x2ae0668000814b 0x205ac2990001 0x37c00040338066))))) (q (q (q (q (w 0x661980008173 0x23a00bc0170881 0x25fa05dc30703da 0xbc0584017802e) (w 0xc44341402f883e 0x17d401440b18616 0x119c2d940298f9e 0x353423d84b3016a)) (q (w 0xcc7328c388183 0x12e426780290182 0xb946658c3b1676 0x25431285191a86) (w 0x15c6bf8dfd1c9a 0x2f5400c8005135e 0x12d459d40298082 0x1b14076845901c6))) (q (q (w 0x159403a84210e9a 0x32d401782031556 0x393428c8bd500ae 0x2246f940959bfa) (w 0x35403a82b90332 0x742d98aab0c72 0xbc0f087130406 0x37f402b8033196a)) (q (w 0xbc32c8094805f 0x26bc01480331872 0xa67398019000a 0xa40bd80b912fd) (w 0xa655189af086e 0x2a8c01487d9032d 0x1f645eb8022805f 0xce5eb806c8047)))) (q (q (q (w 0x71c004802312fd 0x1421480208013 0x2d473483728043 0x863ec80210e26) (w 0x8e00c80350051 0x16c34182fd011d 0x34c201ac0bb008e 0x37cc01a808500ee)) (q (w 0x1cdc3a58133026e 0x115401180751cd2 0x23cc6e3802111c6 0x26bc00287d90176) (w 0x64014802f0012 0x8601089ae8047 0x140400185d30c29 0x3bc07982a31b9a))) (q (q (w 0x1c0c39a87630f06 0x1d343a18745020e 0x20942b2800388aa 0x350c2fa8b3b0a32) (w 0x8c0108dfd1c9a 0x2400281c70576 0x39cc00c8029005e 0x24d2004c0411546)) (q (w 0x22010c01f0ae6 0x367c1474009974e 0x24551402396e2 0x28463386828013) (w 0xa1c3d04029808e 0x128c1eb8d58805f 0x1422083df0b2e 0x1b62ba881f003e))))))) (q (q (q (q (q (q (w 0x1cac28c80050945 0x1db40f889030602 0x2f4472283df0b2e 0x15d440f801f00da) (w 0x9ec01d8cb280db 0x1b417784410306 0x1a0a01dc0090032 0x2c4593838f004a)) (q (w 0x115418d87cf0366 0x39142cb85ef0946 0x11c002801917a2 0x15d4004881f003e) (w 0x23e2036c03b0026 0x2f443b68811081a 0x2174408889a80ef 0x21dc40888fa810b))) (q (q (w 0x9ec03b808506b2 0x2a74021827a80ef 0x1425186251356 0x1db42f782e508aa) (w 0x2f4472283df0b2e 0x207c00f806d0032 0xec00985750012 0x10e0c08c608077)) (q (w 0xef420f80b70b45 0x15d401d80b500b2 0xee2ce80410012 0x136012804d0edd) (w 0x1034172882b003d 0x33840f380ab103e 0x1dba036c59d0116 0xc14042c055004e)))) (q (q (q (w 0x3384026876d00da 0x1ec1a0808b17a2 0x1b6004803b007e 0x23e2cb813117a1) (w 0xf7c2518d590b2d 0xb1c5e840958982 0xebc010872f0dd2 0x1104279801106aa)) (q (w 0xa3c153838f012a 0x1b4029801904da 0x7c0558ce103ce 0x140458575103e) (w 0x1102008c03b0012 0xc8404a83910366 0x4400e800f00d6 0x15d4055881f003e))) (q (q (w 0x6400480050116 0x1674036803b00a6 0x4603680531966 0x86004805700a1) (w 0x227448181f110cd 0xf1c13483c88143 0x1bec03b802f0eda 0x1b8c37086c30eca)) (q (w 0x28407a82c70dce 0x15d440f801f012a 0x25405080130256 0x7431f800f0066) (w 0x33840f38c3d0042 0x7c00280190116 0x2404980ab103e 0x4401d806d04da))))) (q (q (q (q (w 0xbba009c59d0aea 0x1674009801105ee 0xf4414d40118082 0x16cc03984110746) (w 0x2421b8cf70852 0x4e00c804b008e 0xe6c5b485f7000d 0x5ba003c4450882)) (q (w 0x6e42248d810816 0x350452c8d6e8043 0x15b45f7801f16d2 0x2aac0f3859b0042) (w 0x2d400980071d22 0x16dc1588019015a 0xe342c78da10b56 0x2e434180651872))) (q (q (w 0x4400480051c22 0x1e2ba804b008e 0x1d6a009c82b0705 0x861dc8c0700b6) (w 0xbe555859b0eb5 0x30e4017805b19b1 0x14019c019008e 0xee00480110aea)) (q (w 0x250c623822d0de9 0x2ed420686fd0f06 0x250c2698c4680db 0x103437e87831646) (w 0x112c0394077976a 0xd4c18e8c430572 0x25606881170ece 0x350403bc07716d1)))) (q (q (q (w 0x19340e28b428143 0x1d8c4a6844f070e 0x1d0c3a38c4b0e06 0x13342b2801b0e9a) (w 0x2c8c4a1851912b6 0x17f42c6862506ae 0x147088683052a 0x2403f80b5008e)) (q (w 0x2841728c470aea 0x1140cf8095176a 0x384434180d10096 0x6403f80b5008e) (w 0x240088575000a 0x2da46a080070076 0x11d4036401b8076 0x6c050cbb5012b))) (q (q (w 0x1c01d80050032 0x6e01d8b691a82 0x1de44d387e51645 0x2b65da82e50242) (w 0x10e426c80730821 0x2da2039c353088a 0x1ce00f8073015a 0x1cc5da809516d1)) (q (w 0x6c58c85ab1a82 0x1a0c00c8045033e 0x4400480051c22 0x1c2ba804b008e) (w 0x26a003c04f0076 0x544bf84370bee 0x560bd80b9033a 0x2fca003c011000e)))))) (q (q (q (q (q (w 0x30c23b80e30482 0x12e413c804d0852 0x2ac1dc87ef180e 0x6e00485750116) (w 0x45c006809104b1 0x3602a8085004e 0x1dc006806d16d1 0x15d4004807f0682)) (q (w 0x22c032801b1a82 0x1494131400d8012 0x22b43f1889b00be 0x124009401b8032) (w 0x3d400d82e50846 0x1f7c68789208027 0x4c42e887710ca 0x2ac6a040138032))) (q (q (w 0x3400f80890026 0xfc00c834100ca 0x24008808b000a 0x12742d9400d800e) (w 0x376409385571d22 0x18fc18f81b3023a 0xe3400c80bd015e 0x8c0328da106e6)) (q (w 0x4404580050172 0x30a011c0070012 0x2403f805717f6 0x2446478e888077) (w 0x2c05783730966 0xa3c5ed862100c6 0x2b02005c0090116 0x3e403a806101c6)))) (q (q (q (w 0x2ed45b482e506e6 0x77c00e81d71a82 0x14c13680050016 0x1c011803b00fe) (w 0x442ba800d0012 0x2da404a8d408017 0x1401d800b176a 0x3401180190aea)) (q (w 0x13044ab400b8022 0x217444e805f01ea 0x12617284ba8077 0x219c65585190005) (w 0x21dc432800393be 0xec024880310de 0x90425d403b803e 0x79c01d87670256))) (q (q (w 0x7c1b9803700ea 0xc00f403b8156 0x15c0eb40039006 0x217407a801a8093) (w 0x2b0403a83728037 0x1214026c0f505ca 0x2ac01d80130036 0x2da2009c01f04da)) (q (w 0x4c6a08bb5009a 0x8c00c800b003e 0x44002800d04da 0x1040088015000e) (w 0x2e4f88502800f 0x2c3c35e84a30b2e 0x4601c8006801b 0x8544f88e7116cd))))) (q (q (q (q (w 0x2c3c07a86bd0d7e 0x2194001885c8027 0x28c4009886f10ee 0x17bc3914003803e) (w 0xf401880930e96 0x9ec0068bd08027 0x7c0098005002b 0x1c0998009103e)) (q (w 0x4e00c85750022 0x2401e803100a1 0x4e009859c8047 0x21dc432800b0fbd) (w 0x2e0ba84bb0d7a 0x4aa01dc38d05b6 0x2c001801b05ca 0xac01d801f0156))) (q (q (w 0x79c03a884d003e 0xdc1b982ad00de 0x19c00480930266 0xe0038011000a) (w 0xdcc05080970171 0x3a445b482ad007a 0x1c1b982ad0146 0x6400180130022)) (q (w 0x10d41bd4003800a 0x9ec0c1844102fe 0x4400480930046 0x1f2005c0070006) (w 0x2c5f4808105ee 0x4400380090126 0xab2005c59d0006 0x2e40ce86eb007a)))) (q (q (q (w 0x1c001817b0016 0x3882001c0410022 0xc03d8e6719ae 0xcc1e040078012) (w 0x1c404c802d010e 0x15d457585a108fa 0x1473380470096 0xdc0048003000e)) (q (w 0x10400480031cce 0x1e186838c8007 0x165c04f881104f5 0x47c08d86c500d2) (w 0x268405f872f0212 0x12e413c82c9075a 0x19743308639056e 0x37fa005c01f003a))) (q (q (w 0xc5c1588109079a 0xbc51c83af0016 0x114003801d0096 0x8402380790d06) (w 0x24001877f0032 0xebc04740078aea 0x1c03a805b0b52 0x15d400c8021003e)) (q (w 0x1e05a859d0012 0x165c13d81370019 0x3742ce400b97a2 0x8da006c5750012) (w 0x9c1948d530c72 0x1bac641897f01a2 0xc00282f70efe 0x460bd801d0012)))))))) (q (q (q (q (w 0xb3c0ab85f70085 0x2945da818f1646 0x1c0bd80290022 0x1e4341800d016a) (w 0x11c00480030aea 0x212c08240078072 0x39a40ea400d87b6 0x17bc698401180ba)) (q (w 0x22c00080111b82 0x60248009000e 0xfc0318bdb15bd 0xee4107800f00aa) (w 0xf7c2f582c68023 0xdcc0f3807517a2 0x22401f826d006e 0xc008801f0116))) (q (q (w 0x4600080070012 0x165c13d8d970e99 0x307c18140138ac6 0x1d403580131212) (w 0x29c62c8a310972 0x1423c87ef013a 0x6e2ba80090006 0x6c005c00b003d)) (q (w 0x14003808b001e 0x400c80110012 0x1d40098302801f 0x11e404e80a71462) (w 0x2c0048003000a 0xabc15a865f0972 0xfc1a08027004a 0x14000800f003a)))) (q (q (q (w 0x167400c80070006 0x2342f7874a8003 0x2e000803d0062 0x7a006c84d0019) (w 0x64005800d002a 0x4cc00480050aea 0x2ee2000c59d0002 0x2e02c825900f6)) (q (w 0xc5436c84f113e5 0x5c17b816715ba 0x5ec001800502aa 0x1c00580010b3a) (w 0xab2000c0410012 0x2d3405480630166 0x31ac1b983a7048e 0x15d450580830b0a))) (q (w 0x3a1400480050082 0xc00280010b6a 0xd401b40018012 0xc0008e671556) (w 0x12 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h15 h23 h55 h59 h61 h79 h88 h95 h97 h104 h117 h119 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3982 u23 23),(R u1 Z9 1),(R u1 Z9 1)⟩,Z965,(R u34 Z1912 34),(R u55 Z2863 55)⟩,⟨⟨Z329,Z4055,Z329,Z329⟩,Z1265,(R u34 Z2125 34),(R u125 Z3209 125)⟩,⟨⟨Z554,(R Z4136 u117 117),Z554,Z554⟩,Z1426,(R (R Z2297 u47 47) u61 61),Z3618⟩,⟨(R u15 Z780 15),(R (R Z1628 u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3873⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4000,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1043,(R u104 Z1991 104),(R Z2962 u123 123)⟩,⟨⟨(R u1 Z414 1),Z4072,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1302 18),(R (R Z2191 u47 47) u59 59),Z3333⟩,⟨⟨Z601,Z4155,Z601,Z601⟩,Z1445,Z2337,Z3703⟩,⟨Z797,(R u34 (R Z1729 u2 2) 34),(R (R Z2642 u119 119) u123 123),Z3907⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4020 u23 23),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1094 18),(R u104 Z2055 104),Z3015⟩,⟨⟨Z459,Z4101,Z459,Z459⟩,(R (R Z1363 u31 31) u59 59),Z2229,Z3464⟩,⟨(R u15 Z632 15),Z1500,Z2364,Z3756⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1794 u97 97),Z2691,Z3926⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4038,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1196,Z2089,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4118,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1399,Z2257,Z3572⟩,⟨Z695,Z1529,(R (R Z2457 u40 40) u47 47),Z3830⟩,⟨(R u82 Z912 82),(R u98 Z1840 98),Z2776,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3986,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z972 18),(R u104 (R u98 Z1943 98) 104),(R (R (R Z2907 u88 88) u119 119) u128 128)⟩,⟨⟨Z336,Z4059,Z336,Z336⟩,Z1277,(R u98 Z2145 98),Z3221⟩,⟨⟨(R Z561 u79 79),Z4140,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1430,(R u125 Z2308 125),Z3633⟩,⟨(R u15 Z784 15),Z1644,(R u98 (R u82 Z2586 82) 98),Z3878⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4007 u117 117),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1063,(R u104 Z2040 104),Z2977⟩,⟨⟨(R u1 Z423 1),Z4076,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1319 82),Z2198,Z3412⟩,⟨⟨Z612,(R Z4159 u117 117),Z612,Z612⟩,Z1453,Z2342,Z3718⟩,⟨Z817,(R u98 Z1739 98),(R (R Z2646 u119 119) u123 123),Z3912⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4025 u23 23),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1109 82),(R u104 Z2059 104),Z3087⟩,⟨⟨(R Z484 u2 2),Z4106,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1369,Z2233,Z3489⟩,⟨Z650,Z1504,Z2369,Z3762⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1801 34),(R u55 Z2701 55),Z3931⟩⟩,⟨⟨⟨Z281,Z4042,Z281,Z281⟩,Z1202,Z2096,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u15 Z519 15),Z4122,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1404,Z2262,Z3579⟩,⟨Z719,Z1538,(R u104 Z2472 104),Z3840⟩,⟨Z926,Z1860,(R Z2801 u117 117),Z3950⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3991,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z983 18),(R u98 Z1950 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z348 u79 79),Z4063,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1286,(R u98 Z2154 98),Z3318⟩,⟨⟨Z581,(R Z4144 u117 117),Z581,Z581⟩,Z1437,(R Z2324 u111 111),Z3641⟩,⟨Z789,(R (R (R Z1656 u88 88) u95 95) u128 128),(R u55 Z2601 55),Z3896⟩⟩,⟨⟨⟨Z158,Z4011,Z158,Z158⟩,Z1076,(R u104 Z2044 104),Z2994⟩,⟨⟨(R u65 Z441 65),Z4081,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1328 82),(R (R Z2217 u111 111) u123 123),Z3437⟩,⟨⟨Z617,Z4163,Z617,Z617⟩,(R (R Z1473 u31 31) u61 61),Z2355,Z3726⟩,⟨Z821,Z1769,Z2667,Z3916⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4029 u23 23) u117 117),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1126 u88 88),Z2065,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z491,Z4110,Z491,Z491⟩,(R Z1388 u95 95),Z2247,Z3496⟩,⟨Z654,Z1510,Z2375,Z3773⟩,⟨(R u18 (R Z900 u2 2) 18),(R u104 (R u98 Z1826 98) 104),Z2710,Z3936⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4046,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1242,Z2103,Z3177⟩,⟨⟨(R u15 Z529 15),Z4127,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1412,Z2268,Z3593⟩,⟨Z723,Z1542,Z2488,Z3858⟩,⟨Z950,Z1875,(R u63 (R u55 Z2811 55) 63),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3996,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1011 82),(R u55 Z1977 55),(R u125 Z2945 125)⟩,⟨⟨(R u104 Z397 104),Z4068,(R u104 Z397 104),(R u104 Z397 104)⟩,(R u18 Z1293 18),(R u98 Z2161 98),Z3324⟩,⟨⟨Z597,Z4149,Z597,Z597⟩,Z1441,Z2332,Z3654⟩,⟨Z793,(R u34 (R u1 Z1668 1) 34),Z2624,Z3902⟩⟩,⟨⟨⟨Z184,Z4016,Z184,Z184⟩,(R u18 Z1083 18),(R u104 Z2051 104),Z3007⟩,⟨⟨(R u65 Z449 65),(R Z4093 u117 117),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1337,Z2223,Z3458⟩,⟨⟨Z625,Z4167,Z625,Z625⟩,(R u125 Z1483 125),Z2359,Z3737⟩,⟨(R Z825 u79 79),Z1789,Z2680,(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4033 u23 23),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1178 u88 88) u119 119),Z2080,Z3117⟩,⟨⟨Z498,Z4114,Z498,Z498⟩,(R (R Z1393 u95 95) u123 123),Z2253,Z3525⟩,⟨(R Z668 u79 79),Z1516,Z2379,Z3816⟩,⟨(R u82 Z906 82),(R u104 (R u98 Z1836 98) 104),Z2719,Z3941⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4050,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1259,(R Z2114 u97 97),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z542,Z4131,Z542,Z542⟩,Z1421,Z2274,Z3613⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1548,(R Z2538 u97 97),Z3863⟩,⟨Z961,(R (R Z1903 u97 97) u117 117),(R u63 (R u55 Z2823 55) 63),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3983,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z967,(R u104 (R u98 Z1932 98) 104),(R u55 Z2866 55)⟩,⟨⟨Z330,Z4056,Z330,Z330⟩,Z1267,(R u34 Z2126 34),(R u125 Z3211 125)⟩,⟨⟨Z558,Z4137,Z558,Z558⟩,Z1427,(R (R Z2299 u47 47) u61 61),Z3619⟩,⟨(R u15 Z781 15),(R (R Z1629 u31 31) u64 64),(R u34 (R u18 Z2561 18) 34),Z3874⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4004,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1046 u23 23),Z1997,Z2965⟩,⟨⟨(R u1 Z415 1),Z4073,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1303 18),(R (R Z2193 u47 47) u59 59),Z3337⟩,⟨⟨Z605,Z4156,Z605,Z605⟩,Z1446,Z2338,Z3704⟩,⟨Z814,(R u98 Z1735 98),(R Z2643 u119 119),Z3908⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4022 u23 23),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1095 18),(R u104 Z2056 104),Z3016⟩,⟨⟨Z460,Z4103,Z460,Z460⟩,(R (R Z1364 u31 31) u59 59),Z2230,Z3465⟩,⟨(R u15 Z633 15),Z1501,Z2365,Z3758⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1795 u97 97),Z2696,Z3928⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4039,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1197,Z2091,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z512,(R Z4119 u117 117),Z512,Z512⟩,Z1400,Z2258,Z3574⟩,⟨Z709,Z1530,(R (R Z2458 u47 47) u64 64),Z3833⟩,⟨(R u82 Z914 82),(R u98 Z1841 98),Z2793,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3987,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z974 18),(R u104 (R u98 Z1944 98) 104),Z2912⟩,⟨⟨Z342,(R Z4060 u117 117),Z342,Z342⟩,Z1282,(R u98 Z2148 98),Z3222⟩,⟨⟨(R Z563 u79 79),Z4141,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1432,(R u125 Z2310 125),Z3635⟩,⟨(R u15 Z785 15),(R (R Z1653 u88 88) u95 95),(R u98 (R u82 Z2587 82) 98),Z3879⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4008 u117 117),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1071 u117 117),(R u104 Z2041 104),Z2978⟩,⟨⟨(R u1 Z426 1),Z4077,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1322 82),Z2200,Z3417⟩,⟨⟨Z613,(R Z4160 u117 117),Z613,Z613⟩,(R (R Z1469 u31 31) u61 61),Z2343,Z3719⟩,⟨Z818,(R u98 Z1742 98),Z2647,(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4026 u23 23),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1119 82),(R u104 Z2060 104),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z486,Z4107,Z486,Z486⟩,Z1370,Z2235,Z3491⟩,⟨Z651,Z1506,Z2370,Z3763⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1802 34),(R u55 Z2703 55),Z3933⟩⟩,⟨⟨⟨Z287,Z4043,Z287,Z287⟩,(R Z1205 u23 23),Z2097,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z522,Z4123,Z522,Z522⟩,Z1406,Z2265,Z3582⟩,⟨Z720,Z1539,(R u104 Z2476 104),Z3841⟩,⟨(R Z940 u23 23),Z1866,(R Z2802 u117 117),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3993,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z985 18),Z1958,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z356,Z4064,Z356,Z356⟩,Z1287,(R u98 Z2157 98),Z3319⟩,⟨⟨Z588,Z4145,Z588,Z588⟩,Z1438,Z2329,Z3642⟩,⟨Z790,(R (R (R Z1657 u88 88) u95 95) u128 128),(R u55 Z2606 55),Z3899⟩⟩,⟨⟨⟨Z159,Z4012,Z159,Z159⟩,(R u18 Z1077 18),(R u104 Z2045 104),Z2995⟩,⟨⟨(R u65 Z443 65),Z4083,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1329 82),(R (R Z2219 u111 111) u123 123),Z3439⟩,⟨⟨Z618,Z4164,Z618,Z618⟩,Z1478,Z2356,Z3730⟩,⟨Z822,Z1777,Z2670,Z3917⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4030 u23 23),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1167,Z2070,Z3111⟩,⟨⟨Z492,Z4111,Z492,Z492⟩,(R (R Z1389 u95 95) u123 123),Z2249,Z3498⟩,⟨Z663,Z1513,Z2376,Z3774⟩,⟨(R u82 Z901 82),(R u98 Z1827 98),(R u55 Z2712 55),Z3937⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4047,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1247,Z2106,Z3196⟩,⟨⟨(R u15 Z530 15),(R Z4128 u117 117),(R u15 Z530 15),(R u15 Z530 15)⟩,Z1413,Z2269,Z3595⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1545,Z2499,Z3859⟩,⟨Z951,Z1880,(R u63 (R u55 Z2814 55) 63),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3997,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1012 82),(R (R Z1980 u40 40) u47 47),Z2946⟩,⟨⟨(R Z400 u88 88),Z4069,(R Z400 u88 88),(R Z400 u88 88)⟩,(R u18 Z1296 18),(R u98 Z2163 98),Z3325⟩,⟨⟨Z598,Z4150,Z598,Z598⟩,Z1442,Z2333,Z3670⟩,⟨Z794,(R u34 (R u1 Z1669 1) 34),Z2630,Z3903⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4017 u23 23),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1087 18),(R u104 Z2052 104),Z3010⟩,⟨⟨(R u65 Z450 65),Z4095,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1341,Z2224,Z3460⟩,⟨Z628,(R u125 Z1491 125),Z2361,Z3739⟩,⟨(R Z826 u79 79),Z1790,Z2681,Z3923⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4034,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),Z2083,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z501,Z4115,Z501,Z501⟩,Z1394,Z2254,Z3546⟩,⟨(R Z670 u79 79),Z1526,Z2380,Z3817⟩,⟨(R u82 Z907 82),(R u104 (R u98 Z1837 98) 104),Z2753,Z3942⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4051,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1260,(R Z2115 u97 97),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z546,Z4132,Z546,Z546⟩,Z1423,Z2276,Z3614⟩,⟨Z777,Z1551,(R (R Z2539 u97 97) u117 117),Z3864⟩,⟨Z962,Z1905,(R u55 (R Z2829 u23 23) 55),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3984,(R u65 Z24 65),(R u65 Z24 65)⟩,Z969,(R u98 Z1937 98),Z2872⟩,⟨⟨Z332,Z4057,Z332,Z332⟩,Z1273,(R u34 Z2132 34),(R u125 Z3212 125)⟩,⟨⟨(R Z559 u79 79),Z4138,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1428,(R (R Z2300 u47 47) u61 61),Z3620⟩,⟨(R u15 Z782 15),(R (R Z1630 u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3875⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4005,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1051,(R (R Z2010 u111 111) u119 119),Z2966⟩,⟨⟨(R u1 Z417 1),(R Z4074 u117 117),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1305 18),(R (R Z2195 u47 47) u59 59),Z3339⟩,⟨⟨Z607,Z4157,Z607,Z607⟩,Z1447,Z2339,Z3706⟩,⟨Z815,(R u98 Z1736 98),(R Z2644 u123 123),Z3909⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4023 u23 23),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1107 82),(R u104 Z2057 104),Z3017⟩,⟨⟨Z472,Z4104,Z472,Z472⟩,(R (R Z1366 u31 31) u59 59),Z2231,Z3467⟩,⟨(R u15 Z634 15),Z1502,Z2367,Z3759⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1796 u97 97),Z2697,Z3929⟩⟩,⟨⟨⟨Z262,Z4040,Z262,Z262⟩,Z1199,Z2093,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨(R u15 Z513 15),Z4120,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1401,Z2259,Z3575⟩,⟨Z716,Z1532,(R (R (R Z2459 u40 40) u47 47) u64 64),Z3835⟩,⟨(R u82 (R Z916 u66 66) 82),Z1852,Z2794,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3988,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z981 18),(R u98 Z1948 98),Z2922⟩,⟨⟨Z345,Z4061,Z345,Z345⟩,Z1283,(R u98 Z2151 98),(R Z3229 u128 128)⟩,⟨⟨(R Z564 u79 79),Z4142,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1433,(R u125 Z2319 125),Z3637⟩,⟨(R u15 Z786 15),(R (R (R Z1654 u88 88) u95 95) u128 128),Z2594,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4009,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1072 u117 117),(R u104 Z2042 104),Z2991⟩,⟨⟨(R u65 Z437 65),Z4078,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1323 82),Z2205,Z3432⟩,⟨⟨Z614,(R Z4161 u117 117),Z614,Z614⟩,(R (R Z1470 u31 31) u61 61),Z2344,Z3722⟩,⟨Z819,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2655,Z3914⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4027 u23 23),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1120 82),(R u104 Z2063 104),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z488,Z4108,Z488,Z488⟩,Z1375,Z2240,Z3493⟩,⟨Z652,Z1507,Z2371,Z3764⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1815 34),(R u55 Z2704 55),Z3934⟩⟩,⟨⟨⟨Z288,Z4044,Z288,Z288⟩,Z1235,Z2100,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u15 Z524 15),Z4124,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1407,Z2266,Z3589⟩,⟨Z721,Z1540,(R u104 Z2479 104),Z3849⟩,⟨Z948,Z1867,(R Z2804 u117 117),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3994,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z998 82),(R u55 Z1970 55),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u104 Z383 104),Z4065,(R u104 Z383 104),(R u104 Z383 104)⟩,Z1288,(R u98 Z2158 98),Z3321⟩,⟨⟨Z590,Z4146,Z590,Z590⟩,Z1439,Z2330,Z3644⟩,⟨Z791,(R u34 (R u1 Z1663 1) 34),(R u55 Z2613 55),(R Z3900 u23 23)⟩⟩,⟨⟨⟨Z160,Z4013,Z160,Z160⟩,(R u18 Z1081 18),(R u104 Z2046 104),Z3003⟩,⟨⟨(R u65 Z446 65),Z4085,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1332 82),(R (R Z2221 u111 111) u123 123),Z3452⟩,⟨⟨(R u15 Z621 15),Z4165,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u125 Z1480 125),Z2357,Z3733⟩,⟨Z823,Z1778,Z2678,Z3918⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4031 u23 23),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1176 u88 88) u95 95),Z2076,Z3112⟩,⟨⟨Z495,Z4112,Z495,Z495⟩,(R (R Z1390 u95 95) u123 123),Z2250,Z3505⟩,⟨Z664,Z1514,Z2377,Z3794⟩,⟨(R u82 Z902 82),(R u98 Z1828 98),(R u55 Z2713 55),Z3938⟩⟩,⟨⟨⟨Z300,Z4048,Z300,Z300⟩,Z1248,(R Z2111 u97 97),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u15 Z531 15),Z4129,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1414,Z2270,Z3596⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1546,Z2511,Z3860⟩,⟨Z952,Z1893,(R u63 (R u55 Z2817 55) 63),(R Z3956 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3998,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1023,(R u104 Z1985 104),(R u125 Z2955 125)⟩,⟨⟨Z406,Z4070,Z406,Z406⟩,(R u18 Z1297 18),Z2166,Z3327⟩,⟨⟨Z599,(R Z4153 u117 117),Z599,Z599⟩,Z1443,Z2335,Z3684⟩,⟨Z795,(R u34 Z1714 34),Z2636,Z3904⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4018 u23 23),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1088 18),(R u104 Z2053 104),Z3012⟩,⟨⟨(R u65 Z452 65),Z4097,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1344,Z2227,Z3462⟩,⟨(R u15 Z630 15),(R u125 Z1493 125),Z2362,Z3741⟩,⟨(R Z827 u79 79),Z1791,Z2682,Z3924⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4035,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),Z2086,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z504,Z4116,Z504,Z504⟩,Z1395,Z2255,Z3553⟩,⟨Z671,Z1527,Z2435,Z3823⟩,⟨(R u82 Z909 82),(R u104 (R u98 Z1838 98) 104),Z2755,(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4053,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1262,(R Z2116 u97 97),(R Z3202 u61 61)⟩,⟨⟨Z547,Z4134,Z547,Z547⟩,Z1424,Z2281,Z3615⟩,⟨(R u15 Z778 15),Z1606,(R u34 (R u18 Z2551 18) 34),Z3866⟩,⟨Z963,(R u34 Z1910 34),Z2859,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3985,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z971 18),(R u104 (R u98 Z1942 98) 104),(R u104 Z2897 104)⟩,⟨⟨Z333,Z4058,Z333,Z333⟩,Z1274,(R u34 Z2137 34),(R u125 Z3213 125)⟩,⟨⟨(R Z560 u79 79),Z4139,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1429,(R (R Z2302 u47 47) u61 61),Z3632⟩,⟨(R u15 Z783 15),(R (R Z1631 u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3876⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4006,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1052,(R u104 Z2039 104),Z2971⟩,⟨⟨(R u1 Z421 1),Z4075,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1316 82),(R (R Z2196 u47 47) u59 59),Z3385⟩,⟨⟨Z610,(R Z4158 u117 117),Z610,Z610⟩,Z1452,Z2341,Z3716⟩,⟨Z816,(R u98 Z1737 98),(R (R Z2645 u119 119) u123 123),Z3911⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4024 u23 23),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1108 82),(R u104 Z2058 104),Z3071⟩,⟨⟨(R Z483 u2 2),Z4105,(R Z483 u2 2),(R Z483 u2 2)⟩,(R (R Z1367 u31 31) u59 59),Z2232,Z3488⟩,⟨Z638,Z1503,Z2368,Z3760⟩,⟨(R u18 (R u1 Z840 1) 18),Z1799,Z2699,Z3930⟩⟩,⟨⟨⟨Z275,Z4041,Z275,Z275⟩,Z1200,Z2094,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨(R u15 Z518 15),Z4121,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1403,Z2261,Z3578⟩,⟨Z718,Z1534,(R (R (R Z2460 u40 40) u47 47) u64 64),Z3837⟩,⟨Z917,Z1854,Z2795,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3989,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z982 18),(R u98 Z1949 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z347 u79 79),Z4062,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1285,(R u98 Z2152 98),Z3317⟩,⟨⟨Z565,(R Z4143 u117 117),Z565,Z565⟩,Z1436,(R u125 Z2322 125),Z3639⟩,⟨(R u15 Z787 15),(R (R Z1655 u95 95) u128 128),(R u55 Z2595 55),Z3895⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4010,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1074 u117 117),(R u104 Z2043 104),Z2992⟩,⟨⟨(R u65 Z440 65),Z4079,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1325 82),Z2211,Z3434⟩,⟨⟨Z615,Z4162,Z615,Z615⟩,(R (R Z1471 u31 31) u61 61),Z2345,Z3724⟩,⟨Z820,Z1746,Z2656,Z3915⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4028 u23 23),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1121 82),Z2064,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z489,(R Z4109 u117 117),Z489,Z489⟩,Z1381,Z2242,Z3495⟩,⟨Z653,Z1509,Z2374,Z3765⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1824 u40 40),Z2706,(R Z3935 u117 117)⟩⟩,⟨⟨⟨Z293,(R Z4045 u117 117),Z293,Z293⟩,Z1236,Z2102,(R u125 (R Z3175 u117 117) 125)⟩,⟨⟨(R u15 Z525 15),Z4126,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1411,Z2267,Z3591⟩,⟨Z722,Z1541,(R (R Z2484 u111 111) u128 128),Z3854⟩,⟨Z949,Z1872,(R u63 (R u55 Z2808 55) 63),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3995,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1000 82),(R u55 Z1974 55),(R u125 Z2944 125)⟩,⟨⟨(R u104 Z388 104),Z4067,(R u104 Z388 104),(R u104 Z388 104)⟩,(R u18 Z1290 18),(R u98 Z2160 98),Z3323⟩,⟨⟨Z594,Z4148,Z594,Z594⟩,Z1440,Z2331,Z3651⟩,⟨Z792,(R u34 (R u1 Z1666 1) 34),Z2623,Z3901⟩⟩,⟨⟨⟨Z175,Z4014,Z175,Z175⟩,(R u18 Z1082 18),(R u104 Z2047 104),Z3004⟩,⟨⟨(R u65 Z447 65),Z4091,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1334 82),(R (R Z2222 u111 111) u123 123),Z3456⟩,⟨⟨(R u15 Z622 15),Z4166,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u125 Z1482 125),Z2358,Z3735⟩,⟨(R Z824 u79 79),Z1780,Z2679,Z3921⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4032 u23 23),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2077,Z3113⟩,⟨⟨Z497,Z4113,Z497,Z497⟩,(R (R Z1392 u95 95) u123 123),Z2252,Z3521⟩,⟨(R Z667 u79 79),Z1515,Z2378,Z3799⟩,⟨(R u82 Z903 82),(R u98 Z1829 98),(R u55 Z2716 55),Z3939⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4049,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1256,(R Z2112 u97 97),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z541,Z4130,Z541,Z541⟩,Z1420,Z2271,Z3601⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1547,(R (R Z2537 u97 97) u117 117),Z3861⟩,⟨Z960,(R (R Z1901 u97 97) u117 117),(R u63 (R u55 Z2820 55) 63),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3999,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1032,(R u104 Z1988 104),(R u125 Z2956 125)⟩,⟨⟨(R u1 Z411 1),Z4071,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1299 18),Z2170,Z3328⟩,⟨⟨Z600,Z4154,Z600,Z600⟩,Z1444,Z2336,Z3697⟩,⟨Z796,(R u34 Z1719 34),(R (R Z2641 u119 119) u123 123),Z3906⟩⟩,⟨⟨⟨Z194,(R Z4019 u23 23),Z194,Z194⟩,(R u18 Z1089 18),(R u104 Z2054 104),Z3013⟩,⟨⟨Z455,Z4099,Z455,Z455⟩,Z1349,Z2228,Z3463⟩,⟨(R u15 Z631 15),(R Z1494 u95 95),Z2363,Z3745⟩,⟨(R Z828 u79 79),Z1792,Z2690,Z3925⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4036,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1181 u95 95) u119 119),Z2088,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4117,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1398,Z2256,Z3559⟩,⟨Z694,Z1528,(R (R (R Z2456 u40 40) u47 47) u64 64),Z3824⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),Z2762,Z3944⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4054,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1264,Z2117,(R u125 Z3208 125)⟩,⟨⟨Z548,Z4135,Z548,Z548⟩,Z1425,Z2285,Z3616⟩,⟨(R u15 Z779 15),Z1617,(R u34 (R u18 Z2557 18) 34),Z3868⟩,⟨Z964,(R u34 Z1911 34),(R u55 Z2860 55),(R Z3981 u23 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
